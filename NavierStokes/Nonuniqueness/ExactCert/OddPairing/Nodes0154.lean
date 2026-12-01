/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0142
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1232` to `1239` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1232` to `1239`
add?

## The idea

For each of these nodes the kernel computes the rows of the 25 residual tables and of the
weighted velocity of the eigenfunction from the stored coefficients, and tests the stored
value of the node: the form `⟨V, V⟩`, and for every field the forms `⟨R_j, V⟩` and
`⟨T_j, T_j⟩`, each against a stored number with a tolerance, with the caps of the rows. The
stored numbers are floating point values written here as literals; they prove nothing. A
node is two declarations, because the kernel keeps every value that it computes until the
end of a declaration. Each is closed by `cega`, which in the default build has the kernel
evaluate the test.

## Main results

All for one example, the November data.

* `node1232` to `node1239`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1232_first`, `_second` to `node1239_first`, `_second`: the two tests of a
  node.

## Relations

`firstCheck` and `fieldsCheck` are those of `NodeCheck.lean`. The import of an earlier module of
nodes orders the build only: nothing of that module is used here.

## What stays open

That a passed test encloses the integrals in `θ` at the node is not proved in this module.
Written by `Computation/Exact/generate-odd-pairing.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics

/-- The stored value of the node `1232`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1232 : ℕ :=
  consChunk 288 0x8000000000000011d6d0e49e8000000000000061f72507de7fffffffffffffa8b6b54f51 <|
  consChunk 288 0x800000000000000e82afe8bf7fffffffffffffec2d14667c7fffffffffffffe4af6a2e6c <|
  consChunk 288 0x7ffffffffffffff79bc0d67f8000000000000007d5ccdf577ffffffffffffff499b39714 <|
  consChunk 288 0x8000000000000004008ee3397ffffffffffffffbbefe394d80000000000000080862ee1a <|
  consChunk 288 0x7ffffffffffffffcbe6649797ffffffffffffffce5a3f9828000000000000003f6e9c817 <|
  consChunk 288 0x7fffffffffffffff0679d83d8000000000000003a96cc4df7ffffffffffffffffcad4050 <|
  consChunk 288 0x7fffffffffffffff8a66df8680000000000000022fc5495d7ffffffffffffffe1bbbcb59 <|
  consChunk 288 0x7ffffffffffffffe609e91987fffffffffffffff825ee70d7ffffffffffffffdacfbd336 <|
  consChunk 288 0x80000000000000014bf09de38000000000000001aa9c2ce57ffffffffffffffff013a8b4 <|
  consChunk 288 0x800000000000000067027417800000000000000095f889c18000000000000000adbafbab <|
  consChunk 288 0x80000000000000000f704da9800000000000000040aecc18800000000000000062d84c00 <|
  consChunk 288 0x8000000000000000445ca50e80000000000000003238c84d80000000000000003f5e9933 <|
  consChunk 288 0x8000000000000000011522a480000000000000001d77d18080000000000000000b90c977 <|
  consChunk 288 0x80000000000000000bbcf8a4800000000000000000aa8b6a80000000000000002f729936 <|
  consChunk 288 0x80000000000000001acfe9de80000000000000000119aa3180000000000000000c30c2a8 <|
  consChunk 288 0x800000000000000000a9175280000000000000000db1136c800000000000000002d596d6 <|
  consChunk 288 0x800000000000000a22e8534e80000000000000000395514f80000000000000000d614205 <|
  0x80000000000000fdab961c988000000000001019755b895f8000000000000001a80962c8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1232` pass. -/
theorem node1232_first : firstCheck 1232 node1232 = true := by
  cega

/-- The fields `13` to `24` of the node `1232` pass. -/
theorem node1232_second : fieldsCheck 13 12 1232 node1232 = true := by
  cega

/-- The stored value of the node `1233`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1233 : ℕ :=
  consChunk 288 0x8000000000000011870c7e9680000000000000603872599c7fffffffffffffaa4601827d <|
  consChunk 288 0x800000000000000e4250919c7fffffffffffffec86454e767fffffffffffffe52a472063 <|
  consChunk 288 0x7ffffffffffffff7c0739d448000000000000007b2ce07277ffffffffffffff4cc9c3938 <|
  consChunk 288 0x8000000000000003eeceb5057ffffffffffffffbd106cc7c8000000000000007e4ba6dff <|
  consChunk 288 0x7ffffffffffffffccc285cc67ffffffffffffffcf3fa86ef8000000000000003e57b6f90 <|
  consChunk 288 0x7fffffffffffffff0a6e4fec800000000000000398e5bc157ffffffffffffffffc6a350c <|
  consChunk 288 0x7fffffffffffffff8cb8cbd98000000000000002269125337ffffffffffffffe247fb321 <|
  consChunk 288 0x7ffffffffffffffe67c93ba77fffffffffffffff85045dab7ffffffffffffffdb7803a14 <|
  consChunk 288 0x8000000000000001414c48f1800000000000000138f7985e7fffffffffffffffeffa0687 <|
  consChunk 288 0x8000000000000000619ea84b8000000000000000a55d11278000000000000000a18a09b3 <|
  consChunk 288 0x80000000000000000e261e7280000000000000003ce07026800000000000000070fe746d <|
  consChunk 288 0x800000000000000040ba1ac280000000000000002aa19234800000000000000049376e01 <|
  consChunk 288 0x800000000000000000dc79f98000000000000000170097c4800000000000000009ef3697 <|
  consChunk 288 0x80000000000000000868221e800000000000000001162bfc80000000000000002a069b02 <|
  consChunk 288 0x800000000000000016be96c8800000000000000000e36b72800000000000000009450a5c <|
  consChunk 288 0x80000000000000000143453c8000000000000000090ce7d88000000000000000021857e4 <|
  consChunk 288 0x8000000000000009f45af17a8000000000000000034492628000000000000000099ea91e <|
  0x80000000000000cf90f58a958000000000000ff265825d778000000000000001a7fac11c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1233` pass. -/
theorem node1233_first : firstCheck 1233 node1233 = true := by
  cega

/-- The fields `13` to `24` of the node `1233` pass. -/
theorem node1233_second : fieldsCheck 13 12 1233 node1233 = true := by
  cega

/-- The stored value of the node `1234`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1234 : ℕ :=
  consChunk 288 0x80000000000000113804c197800000000000005e81b7251c7fffffffffffffabce25cc4b <|
  consChunk 288 0x800000000000000e0281e7647fffffffffffffecde65b7a27fffffffffffffe5a37fdc2a <|
  consChunk 288 0x7ffffffffffffff7e50534608000000000000007904305be7ffffffffffffff4ff16bff5 <|
  consChunk 288 0x8000000000000003dd270bc07ffffffffffffffbe3256a5f8000000000000007c14c242f <|
  consChunk 288 0x7ffffffffffffffcd9f9d8227ffffffffffffffd020333478000000000000003d4136f96 <|
  consChunk 288 0x7fffffffffffffff0e84a7f68000000000000003888c84a07ffffffffffffffffc4c22c5 <|
  consChunk 288 0x7fffffffffffffff8ee2156280000000000000021d513a0c7ffffffffffffffe2d122c97 <|
  consChunk 288 0x7ffffffffffffffe6edf98e77fffffffffffffff877bd8bd7ffffffffffffffdc1e781d2 <|
  consChunk 288 0x8000000000000001114da2598000000000000000d66d2b9e7fffffffffffffffeffdad52 <|
  consChunk 288 0x8000000000000000592721e680000000000000009c08e080800000000000000089e5012a <|
  consChunk 288 0x80000000000000000c70400280000000000000003adad38480000000000000007064fad4 <|
  consChunk 288 0x80000000000000003a5b0086800000000000000027b7a47380000000000000004b56569b <|
  consChunk 288 0x800000000000000000898efd8000000000000000145b171a8000000000000000099bca5b <|
  consChunk 288 0x80000000000000000617a745800000000000000001e1cfb2800000000000000023f4725e <|
  consChunk 288 0x800000000000000012c6c3d580000000000000000083bdbc80000000000000000853573c <|
  consChunk 288 0x800000000000000001f97e32800000000000000005a1b43680000000000000000210a1a5 <|
  consChunk 288 0x8000000000000009c6ba87a280000000000000000310347d8000000000000000065004c1 <|
  0x80000000000000a0b6b69a968000000000000fcbb15d396e8000000000000001a7ef04e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1234` pass. -/
theorem node1234_first : firstCheck 1234 node1234 = true := by
  cega

/-- The fields `13` to `24` of the node `1234` pass. -/
theorem node1234_second : fieldsCheck 13 12 1234 node1234 = true := by
  cega

/-- The stored value of the node `1235`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1235 : ℕ :=
  consChunk 288 0x8000000000000010e95ec37e800000000000005cd2657b1d7fffffffffffffad4f99ef75 <|
  consChunk 288 0x800000000000000dc2f8f0eb7fffffffffffffed35c5068b7fffffffffffffe61b705e06 <|
  consChunk 288 0x7ffffffffffffff809b1580e80000000000000076e105f6c7ffffffffffffff531629c9a <|
  consChunk 288 0x8000000000000003cb7eab5e7ffffffffffffffbf584f63480000000000000079de3e6a3 <|
  consChunk 288 0x7ffffffffffffffce7fa97707ffffffffffffffd0fbe08a48000000000000003c28ec35d <|
  consChunk 288 0x7fffffffffffffff12d27612800000000000000378505e9c7ffffffffffffffffc5f2a87 <|
  consChunk 288 0x7fffffffffffffff90d86d22800000000000000213ef90717ffffffffffffffe3572db2a <|
  consChunk 288 0x7ffffffffffffffe75e81bd07fffffffffffffff89b9e5797ffffffffffffffdcc3cf5c2 <|
  consChunk 288 0x8000000000000000c56e3724800000000000000084534e227ffffffffffffffff0289424 <|
  consChunk 288 0x800000000000000047187a3080000000000000007a0c97d9800000000000000065dfe91c <|
  consChunk 288 0x800000000000000009961b7480000000000000003242fe9080000000000000005c542e90 <|
  consChunk 288 0x80000000000000002dd801c5800000000000000021d9980f80000000000000003fd2487d <|
  consChunk 288 0x800000000000000000402f0e80000000000000001124ea3f800000000000000008737bc8 <|
  consChunk 288 0x8000000000000000043acb4d8000000000000000022d0b5980000000000000001b53bc2b <|
  consChunk 288 0x80000000000000000df6933d8000000000000000002f58578000000000000000072f1419 <|
  consChunk 288 0x8000000000000000022447e9800000000000000003416a47800000000000000001f60a8a <|
  consChunk 288 0x80000000000000099a01d3968000000000000000028bb0cd800000000000000003b11a5a <|
  0x800000000000008c1dcc15cb8000000000000fa5717b4fce8000000000000001a7e3798a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1235` pass. -/
theorem node1235_first : firstCheck 1235 node1235 = true := by
  cega

/-- The fields `13` to `24` of the node `1235` pass. -/
theorem node1235_second : fieldsCheck 13 12 1235 node1235 = true := by
  cega

/-- The stored value of the node `1236`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1236 : ℕ :=
  consChunk 288 0x80000000000000109b053471800000000000005b2a384af57fffffffffffffaeca92db14 <|
  consChunk 288 0x800000000000000d83a2b5657fffffffffffffed8c7855a57fffffffffffffe69235270c <|
  consChunk 288 0x7ffffffffffffff82e84eff780000000000000074c2ce1877ffffffffffffff5638ed60f <|
  consChunk 288 0x8000000000000003b9d0f1bd7ffffffffffffffc082e65f480000000000000077a758b97 <|
  consChunk 288 0x7ffffffffffffffcf63176b17ffffffffffffffd1d2c53068000000000000003b0e5aa6d <|
  consChunk 288 0x7fffffffffffffff175bacc88000000000000003682d63d37ffffffffffffffffca45bbe <|
  consChunk 288 0x7fffffffffffffff929af98080000000000000020a6749477ffffffffffffffe3da297c5 <|
  consChunk 288 0x7ffffffffffffffe7ce4cea77fffffffffffffff8bbcf36e7ffffffffffffffdd68352a8 <|
  consChunk 288 0x80000000000000007f5776e38000000000000000516a2c837ffffffffffffffff07c4891 <|
  consChunk 288 0x800000000000000032ac73c28000000000000000526a22f88000000000000000478060c5 <|
  consChunk 288 0x8000000000000000063523da800000000000000024aa17e780000000000000003f02822f <|
  consChunk 288 0x80000000000000001d6ed80f80000000000000001806b26780000000000000002b590c07 <|
  consChunk 288 0x80000000000000000023146f80000000000000000c1ce5b6800000000000000006050537 <|
  consChunk 288 0x800000000000000002d7eb0e800000000000000001a2ce3480000000000000001138ee60 <|
  consChunk 288 0x800000000000000008bf520a800000000000000000172cc3800000000000000004fdab31 <|
  consChunk 288 0x800000000000000001927319800000000000000001ea4a21800000000000000001643ce9 <|
  consChunk 288 0x80000000000000096e2bb473800000000000000001a38fba8000000000000000020551d8 <|
  0x8000000000000070d4d23cce8000000000000f7fcb0b83778000000000000001a7d3f748

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1236` pass. -/
theorem node1236_first : firstCheck 1236 node1236 = true := by
  cega

/-- The fields `13` to `24` of the node `1236` pass. -/
theorem node1236_second : fieldsCheck 13 12 1236 node1236 = true := by
  cega

/-- The stored value of the node `1237`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1237 : ℕ :=
  consChunk 288 0x80000000000000104d2a50fb80000000000000598936533a7fffffffffffffb03f013aa4 <|
  consChunk 288 0x800000000000000d44a5e2637fffffffffffffede258ad1a7fffffffffffffe707a90a32 <|
  consChunk 288 0x7ffffffffffffff8535ce26380000000000000072aa24dec7ffffffffffffff595787696 <|
  consChunk 288 0x8000000000000003a82e2ff67ffffffffffffffc1b07e54d8000000000000007571e484f <|
  consChunk 288 0x7ffffffffffffffd048bb5297ffffffffffffffd2a50a50a80000000000000039f2cb270 <|
  consChunk 288 0x7fffffffffffffff1c12013a8000000000000003582cea7e7ffffffffffffffffd11941c <|
  consChunk 288 0x7fffffffffffffff94328909800000000000000200c510417ffffffffffffffe45a36c2a <|
  consChunk 288 0x7ffffffffffffffe83d333b27fffffffffffffff8d8d92b37ffffffffffffffde0b472c2 <|
  consChunk 288 0x80000000000000005f3acb4b800000000000000048f5867c7ffffffffffffffff0f1c757 <|
  consChunk 288 0x8000000000000000298e3f3780000000000000003cb23f4f800000000000000042fa38f1 <|
  consChunk 288 0x800000000000000003c6d15380000000000000001b1c0cd980000000000000002a13dc10 <|
  consChunk 288 0x80000000000000000f98352c80000000000000000fb58d73800000000000000019ec6dfe <|
  consChunk 288 0x8000000000000000003721e780000000000000000787aa49800000000000000003b2f770 <|
  consChunk 288 0x8000000000000000024da6ad800000000000000000b5188c800000000000000008faa75a <|
  consChunk 288 0x8000000000000000049e960e8000000000000000004081ff800000000000000002a628a2 <|
  consChunk 288 0x800000000000000000b1275580000000000000000192570c80000000000000000098bf16 <|
  consChunk 288 0x8000000000000009433329b6800000000000000000ae87cd800000000000000001511339 <|
  0x800000000000005cb82c9de18000000000000f5a900d478d8000000000000001a7c527bf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1237` pass. -/
theorem node1237_first : firstCheck 1237 node1237 = true := by
  cega

/-- The fields `13` to `24` of the node `1237` pass. -/
theorem node1237_second : fieldsCheck 13 12 1237 node1237 = true := by
  cega

/-- The stored value of the node `1238`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1238 : ℕ :=
  consChunk 288 0x8000000000000010003a67578000000000000057efa523d77fffffffffffffb1ac9ea377 <|
  consChunk 288 0x800000000000000d065824a57fffffffffffffee370e2a6b7fffffffffffffe77b70f88a <|
  consChunk 288 0x7ffffffffffffff877ef29ce8000000000000007098a0d707ffffffffffffff5c6d3c927 <|
  consChunk 288 0x800000000000000396b7827e7ffffffffffffffc2ddb5f108000000000000007341d1e46 <|
  consChunk 288 0x7ffffffffffffffd12e1c2e17ffffffffffffffd372e969680000000000000038d8f999d <|
  consChunk 288 0x7fffffffffffffff20d8486d8000000000000003486305ce7ffffffffffffffffd93c9f0 <|
  consChunk 288 0x7fffffffffffffff95afa7fc8000000000000001f723db487ffffffffffffffe4d784ec0 <|
  consChunk 288 0x7ffffffffffffffe8aad13697fffffffffffffff8f3c85f27ffffffffffffffdeac2ee31 <|
  consChunk 288 0x80000000000000006b57ccdf800000000000000062f77ff27ffffffffffffffff17b2490 <|
  consChunk 288 0x800000000000000032dcb913800000000000000042fbbf7080000000000000005b7b9d5b <|
  consChunk 288 0x800000000000000003676b1f80000000000000001d49198a80000000000000002918adad <|
  consChunk 288 0x80000000000000000a2a5a7a80000000000000000f1a4e33800000000000000015afb780 <|
  consChunk 288 0x8000000000000000005ed8568000000000000000068d96d680000000000000000343d607 <|
  consChunk 288 0x800000000000000002c07adf800000000000000000331ee98000000000000000059b74e6 <|
  consChunk 288 0x800000000000000002e97cec800000000000000000803292800000000000000001c026ce <|
  consChunk 288 0x80000000000000000031c50b800000000000000001ede93180000000000000000027c654 <|
  consChunk 288 0x80000000000000091913524f80000000000000000027bf878000000000000000014131d6 <|
  0x800000000000005c81e1adf88000000000000f35a97acba38000000000000001a7b9643e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1238` pass. -/
theorem node1238_first : firstCheck 1238 node1238 = true := by
  cega

/-- The fields `13` to `24` of the node `1238` pass. -/
theorem node1238_second : fieldsCheck 13 12 1238 node1238 = true := by
  cega

/-- The stored value of the node `1239`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1239 : ℕ :=
  consChunk 288 0x800000000000000fb4c203e980000000000000565def316f7fffffffffffffb313066380 <|
  consChunk 288 0x800000000000000cc929a66a7fffffffffffffee8a258b0d7fffffffffffffe7ed1315bb <|
  consChunk 288 0x7ffffffffffffff89bdc178f8000000000000006e906ae9a7ffffffffffffff5f73e4a58 <|
  consChunk 288 0x8000000000000003859719df7ffffffffffffffc4062eb9e800000000000000711c41212 <|
  consChunk 288 0x7ffffffffffffffd21005cf07ffffffffffffffd43ca4cdf80000000000000037c473537 <|
  consChunk 288 0x7fffffffffffffff2589070f800000000000000338e9b5797ffffffffffffffffe133c12 <|
  consChunk 288 0x7fffffffffffffff972707c78000000000000001eda6b7037ffffffffffffffe5524ae98 <|
  consChunk 288 0x7ffffffffffffffe916a08ce7fffffffffffffff90df19c77ffffffffffffffdf49d50f9 <|
  consChunk 288 0x80000000000000008bcd71c38000000000000000844e3f827ffffffffffffffff206a1f4 <|
  consChunk 288 0x800000000000000047b33e1c80000000000000005a738c7b80000000000000007e1b7a8a <|
  consChunk 288 0x800000000000000004ddabbf800000000000000029fbdfdb800000000000000038b96726 <|
  consChunk 288 0x80000000000000000dc8f7ad800000000000000016f23f0180000000000000001f09255e <|
  consChunk 288 0x80000000000000000071927c800000000000000009f5dec8800000000000000005270fa3 <|
  consChunk 288 0x800000000000000003c00f3580000000000000000095165780000000000000000758e832 <|
  consChunk 288 0x800000000000000003ab59598000000000000000009cf440800000000000000002faf484 <|
  consChunk 288 0x80000000000000000077d3cb800000000000000002715cc58000000000000000006d311b <|
  consChunk 288 0x8000000000000008efc76bba8000000000000000004964f58000000000000000015673d7 <|
  0x800000000000005cae7cae618000000000000f110e37f4458000000000000001a7b1951f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1239` pass. -/
theorem node1239_first : firstCheck 1239 node1239 = true := by
  cega

/-- The fields `13` to `24` of the node `1239` pass. -/
theorem node1239_second : fieldsCheck 13 12 1239 node1239 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
