// p533_cxx.cpp — standalone FIRST-CONTACT reproduction of issues #4 and #5
// against the EXACT helper text of dialect/TimbdaCanonicalization.cpp at
// origin/main a6532be0 (lines 169-188: zOf/addZ/subZ/mulZ/divZ/negZ/ltZ;
// lines 374-391: the Gt/Lt/Geq/Leq arms).  No MLIR link: APInt alone carries
// the claim.  Correctness is judged AT THE 128-BIT MIRROR, which is what the
// consumer ops (sdiv/slt/equality) actually see - folding a result back to
// the source width is the residue coincidence issue #4 names.
//
// "kernel" = Gallina prim_total semantics (coq/Syntax.v 346, 354-357):
// PAdd [a;b] = VInt(a+b); PGEq: b<a || a=b; PLEq: a<b || a=b; on success the
// value is the FIRST operand.  Pinned by tests/corpus (prim_div_negative_floor
// -7/2 = -4 etc.).
#include <llvm/ADT/APInt.h>
#include <llvm/ADT/SmallString.h>
#include <cstdio>
#include <string>
using namespace llvm;

static std::string dec(const APInt &a) {
  SmallString<64> buf;
  a.toString(buf, 10, /*isSigned=*/true);
  return std::string(buf.str());
}

constexpr unsigned kZBits = 128;

// --- verbatim from TimbdaCanonicalization.cpp:169-188 ---
APInt zOf(const APInt &a) { return a.zext(kZBits); }
APInt addZ(const APInt &a, const APInt &b) { return zOf(a) + zOf(b); }
APInt subZ(const APInt &a, const APInt &b) { return zOf(a) - zOf(b); }
APInt mulZ(const APInt &a, const APInt &b) { return zOf(a) * zOf(b); }
APInt divZ(const APInt &a, const APInt &b) {
  APInt za = zOf(a), zb = zOf(b);
  APInt q = za.sdiv(zb), r = za.srem(zb);
  if (!r.isZero() && (r.isNegative() != zb.isNegative()))
    q -= 1; // floor correction (`Z.div_mod` signs the remainder like the divisor)
  return q;
}
APInt negZ(const APInt &a) { return -zOf(a); }
bool ltZ(const APInt &a, const APInt &b) { return zOf(a).slt(zOf(b)); }
// --- end verbatim helpers ---

// --- verbatim comparison arm from TimbdaCanonicalization.cpp:374-383 ---
enum Prim { Gt, Lt, Geq, Leq };
bool cppComparison(Prim p, const APInt &a, const APInt &b) {
  bool success = p == Prim::Gt ? ltZ(b, a)
                  : p == Prim::Lt ? ltZ(a, b)
                  : p == Prim::Geq ? (!ltZ(b, a) || zOf(a).eq(zOf(b)))
                                   : (!ltZ(a, b) || zOf(a).eq(zOf(b)));
  return success;
}
// --- end verbatim arm ---

bool kernelComparison(Prim p, long long a, long long b) {
  switch (p) {
    case Gt:  return b < a;
    case Lt:  return a < b;
    case Geq: return b < a || a == b;
    case Leq: return a < b || a == b;
  }
  return false;
}

static int fails = 0;

// Judge a 128-bit mirror value against the mathematical kernel answer.
void want(const char *name, const APInt &got, long long kernel) {
  APInt want128 = APInt(64, uint64_t(kernel), true).sext(kZBits);
  bool ok = got.eq(want128);
  printf("%-24s mirror=%-40s kernel=%-8lld %s\n", name, dec(got).c_str(),
         kernel, ok ? "ok" : "MISMATCH");
  if (!ok) ++fails;
}

int main() {
  printf("== issue #4: zOf's zext on negative literals (mirror view) ==\n");
  APInt a64(64, 7, true), b64(64, -2, true);
  want("add[7,-2] (i64)",   addZ(a64, b64), 5);
  want("mul[7,-4] (i64)",   mulZ(a64, APInt(64, -4, true)), -28);
  want("div[7,-2] (i64)",   divZ(a64, b64), -4);            // kernel floor
  want("div[-7,2] (i64)",   divZ(APInt(64, -7, true), APInt(64, 2)), -4);
  want("div[7,-2] (i32)",   divZ(APInt(32, 7), APInt(32, -2, true)), -4);
  want("neg[-9] (i64)",     negZ(APInt(64, -9, true)), 9);
  want("sub[-5,-3] (i64)",  subZ(APInt(64, -5, true), APInt(64, -3, true)), -2);
  // the residue coincidence issue #4 names, shown for the record:
  printf("   (sub agrees only because residues cancel: operands entered the\n"
         "    mirror as %s and %s)\n",
         dec(zOf(APInt(64, -5, true))).c_str(),
         dec(zOf(APInt(64, -3, true))).c_str());

  // Width invariance: i64 -2 and i128 -2 must denote the same kernel VInt.
  printf("   zOf: i64 -2  -> %s\n", dec(zOf(APInt(64, -2, true))).c_str());
  printf("   zOf: i128 -2 -> %s\n", dec(zOf(APInt(128, -2, true))).c_str());

  // Comparisons across zero (#4 consequence): kernel says -1 < 0.
  bool cppNeg = ltZ(APInt(64, -1, true), APInt(64, 0));
  printf("   ltZ(-1,0) i64: cpp=%s kernel=true %s\n", cppNeg ? "true" : "false",
         cppNeg ? "ok" : "MISMATCH");
  if (!cppNeg) ++fails;

  // dotdot[-3,1] (#4 consequence): the expansion loop's `lo <= hi` test;
  // kernel: -3 < 1 is true (5 elements).  cpp order sees -3 as 2^64-3.
  bool cppLoLtHi = ltZ(APInt(64, -3, true), APInt(64, 1));
  printf("   dotdot[-3,1] lo<hi: cpp=%s (%s) kernel=true (5 elems)\n",
         cppLoLtHi ? "true" : "false -> EMPTY TUPLE",
         cppLoLtHi ? "enumerates" : "kernel: true");
  if (!cppLoLtHi) ++fails;

  printf("\n== issue #5: Geq/Leq arms - positive-only witnesses, independent of #4 ==\n");
  struct Row { Prim p; long long a, b; };
  Row rows[] = {{Gt,2,1},{Gt,1,2},{Geq,2,1},{Geq,1,2},{Geq,2,2},
                {Leq,1,2},{Leq,2,1},{Leq,2,2},{Lt,1,2},{Lt,2,1}};
  for (auto &r : rows) {
    APInt a(64, r.a, true), b(64, r.b, true);
    bool cppv = cppComparison(r.p, a, b), kv = kernelComparison(r.p, r.a, r.b);
    const char *n = (r.p==Gt?"gt":r.p==Lt?"lt":r.p==Geq?"geq":"leq");
    printf("%s[%lld,%lld]: cpp=%-5s kernel=%-5s %s\n", n, r.a, r.b,
           cppv ? "Res" : "Fail", kv ? "Res" : "Fail",
           cppv == kv ? "ok" : "MISMATCH");
    if (cppv != kv) ++fails;
  }

  printf("\nTOTAL MISMATCHES vs kernel semantics: %d\n", fails);
  return fails == 0 ? 0 : 1;
}
