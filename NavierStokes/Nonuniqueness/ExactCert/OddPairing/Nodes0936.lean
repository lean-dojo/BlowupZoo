/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0924
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7488` to `7495` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7488` to `7495`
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

* `node7488` to `node7495`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7488_first`, `_second` to `node7495_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7488`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7488 : ℕ :=
  consChunk 288 0x7ffffffffffff8a03f5118bb7ffffffffffff70128ef6ff0800000000000089290363f73 <|
  consChunk 288 0x7ffffffffffffd1d1a0447c2800000000000033e2ad994dd80000000000004c9ab09fba0 <|
  consChunk 288 0x80000000000001ef9eaff0337fffffffffffff181e5ab9fe8000000000000291da3d14ce <|
  consChunk 288 0x7fffffffffffff6f8b9f08fa80000000000000edefc2d0d97ffffffffffffed51dc6220b <|
  consChunk 288 0x80000000000000d24b9f0656800000000000009e3e206d107fffffffffffff0b1b79f5f8 <|
  consChunk 288 0x800000000000002f71f9b2f17fffffffffffff855d902d497ffffffffffffff3fb2510e6 <|
  consChunk 288 0x80000000000000224f70b2217fffffffffffffb4346e56cd800000000000006cdc939967 <|
  consChunk 288 0x8000000000000058336085eb800000000000000302751c438000000000000096c2b84b27 <|
  consChunk 288 0x800000043b5653440128e05780000005046a5a27c41f0bfa800000000000000ef188b29d <|
  consChunk 288 0x8000000094803d77724b95c9800000011c0ebf9c47cf20e88000000291f32644f10354dd <|
  consChunk 288 0x80000000080ec210205cf81a800000004b3a2d60aff5907f800000006f4c4147afa6cd18 <|
  consChunk 288 0x800000000ca5261ca79479978000000015bf64799437f91a800000002c70de64e58c9467 <|
  consChunk 288 0x8000000004bd4e4e227c0c0780000000093e75bd0abd59a780000000042a55351dba3c9c <|
  consChunk 288 0x8000000003d4619ddd96fa72800000000015f16e95288c6e8000000006e9b4e5aba161c8 <|
  consChunk 288 0x8000000001e6d3c1d453afd98000000001f3208f8d5c824f8000000000c2e61fdea64382 <|
  consChunk 288 0x80000000001e161fea610c2a80000000037c38dc6dd2272180000000003f12251241481f <|
  consChunk 288 0x800000000000000382cc7959800000000009bb36e39a86f68000000001684b4d35f37dc1 <|
  0x80000000000963724f6b191480000000000961a7872a6a9480000000000000000dc2bebc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7488` pass. -/
theorem node7488_first : firstCheck 7488 node7488 = true := by
  cega

/-- The fields `13` to `24` of the node `7488` pass. -/
theorem node7488_second : fieldsCheck 13 12 7488 node7488 = true := by
  cega

/-- The stored value of the node `7489`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7489 : ℕ :=
  consChunk 288 0x7ffffffffffff8b4046e18fc7ffffffffffff71de37f30638000000000000872e83ac24e <|
  consChunk 288 0x7ffffffffffffd262f69599f80000000000003360df9ef4980000000000004bedc94d221 <|
  consChunk 288 0x80000000000001ebeac5b4857fffffffffffff1a6d92ab61800000000000028a886eb697 <|
  consChunk 288 0x7fffffffffffff71d0e9665c80000000000000ea4d59717c7ffffffffffffed78fd2a057 <|
  consChunk 288 0x80000000000000d12fdd465d800000000000009c8b9d8aff7fffffffffffff0e3e0340a6 <|
  consChunk 288 0x800000000000002f9b7812577fffffffffffff85bf78f5617ffffffffffffff4821feba5 <|
  consChunk 288 0x80000000000000228eef0e537fffffffffffffb6097fb3ce800000000000006b522b21f7 <|
  consChunk 288 0x80000000000000588fc760db8000000000000003780da4ec800000000000009471820778 <|
  consChunk 288 0x800000043fc96683612b08e180000005095bd454f3f8c13f800000000000000f47eff3ec <|
  consChunk 288 0x800000009568d910895e7395800000011e00535632f22b298000000295761d71ea778a5d <|
  consChunk 288 0x80000000081aba77d32e9e0b800000004b8eede076df54a8800000006fae558292306989 <|
  consChunk 288 0x800000000caa9f1fc4c493618000000015e67949c08c8a5d800000002ccebee9d51706d5 <|
  consChunk 288 0x8000000004c46490ea99b03c800000000946240de8034ea780000000042ab1c6da22a43a <|
  consChunk 288 0x8000000003dd5b97e4db37e6800000000015e354b55cf47e8000000006fc50e883b0ac7c <|
  consChunk 288 0x8000000001e505b0908900d08000000001f34a8b6f67ba318000000000c559984f4b1abd <|
  consChunk 288 0x80000000001e7e4359c58fc080000000037dab8cf967276480000000004007a05df4f576 <|
  consChunk 288 0x8000000000000003725936a680000000000a079276b2f17e80000000016ede83f35d78bd <|
  0x8000000000095f3f557216128000000000095d79fe84cb2580000000000000000d9b71d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7489` pass. -/
theorem node7489_first : firstCheck 7489 node7489 = true := by
  cega

/-- The fields `13` to `24` of the node `7489` pass. -/
theorem node7489_second : fieldsCheck 13 12 7489 node7489 = true := by
  cega

/-- The stored value of the node `7490`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7490 : ℕ :=
  consChunk 288 0x7ffffffffffff8c7d3c1d38e7ffffffffffff73a8d92643080000000000008536bde139a <|
  consChunk 288 0x7ffffffffffffd2f40009491800000000000032dec43ca6080000000000004b3fd47b469 <|
  consChunk 288 0x80000000000001e82aaf56197fffffffffffff1cbfff1eac800000000000028331f8285c <|
  consChunk 288 0x7fffffffffffff7414366fd880000000000000e6b41d6d3b7ffffffffffffeda009a26ac <|
  consChunk 288 0x80000000000000d0072a6c59800000000000009ad987f8f67fffffffffffff1165e2a3b0 <|
  consChunk 288 0x800000000000002fc959b8d97fffffffffffff8623aa3dfe7ffffffffffffff506b75081 <|
  consChunk 288 0x8000000000000022ca817a017fffffffffffffb7d0b359438000000000000069ca2ac1be <|
  consChunk 288 0x8000000000000058de19b1a18000000000000003f2d6dd4580000000000000921abaa600 <|
  consChunk 288 0x8000000444409a1cd49bdd9f800000050e4a28895c3e858d800000000000000f967bbcbe <|
  consChunk 288 0x800000009653f333b46ee8ec800000011ff58824d552ca418000000298fdb67410dfce64 <|
  consChunk 288 0x800000000826b0e027e0c11a800000004be37408de28d5828000000070117ece9e8490de <|
  consChunk 288 0x800000000cb06d9a8e5bc45580000000160e51df4a6182f7800000002d2d0d200327d937 <|
  consChunk 288 0x8000000004cb8aa5a690b8b680000000094d827eb8cc2b4780000000042b0d141b8549a9 <|
  consChunk 288 0x8000000003e688f341ff1fc8800000000015daebad7e144480000000070ee1bf70fcb5ac <|
  consChunk 288 0x8000000001e3649998086c578000000001f373a15f5662c88000000000c7dfc181db5ffd <|
  consChunk 288 0x80000000001ee5607a9b586180000000037edfbc6d124577800000000041026a25512dbe <|
  consChunk 288 0x80000000000000036233fe1f80000000000a59aa38d4d6c28000000001757c425eac7fe8 <|
  0x8000000000095b02f9e73266800000000009594302c34fe580000000000000000d74809a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7490` pass. -/
theorem node7490_first : firstCheck 7490 node7490 = true := by
  cega

/-- The fields `13` to `24` of the node `7490` pass. -/
theorem node7490_second : fieldsCheck 13 12 7490 node7490 = true := by
  cega

/-- The stored value of the node `7491`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7491 : ℕ :=
  consChunk 288 0x7ffffffffffff8dbac81c4ea7ffffffffffff757267672bf80000000000008341b62cdb2 <|
  consChunk 288 0x7ffffffffffffd384b9cad2e8000000000000325c5ec201c80000000000004a90da25a80 <|
  consChunk 288 0x80000000000001e45e8f4df67fffffffffffff1f1581c94e800000000000027bd72aee95 <|
  consChunk 288 0x7fffffffffffff76555cb39e80000000000000e3240c85f07ffffffffffffedc704e01c5 <|
  consChunk 288 0x80000000000000ced19c7cc2800000000000009927f038067fffffffffffff1492c24c99 <|
  consChunk 288 0x800000000000002ffb33683b7fffffffffffff868a5b1f677ffffffffffffff588c19cb0 <|
  consChunk 288 0x800000000000002301ff15d67fffffffffffffb98a1490d88000000000000068449ba9e0 <|
  consChunk 288 0x80000000000000591e42787f80000000000000047287a62d800000000000008fbefdf6ad <|
  consChunk 288 0x8000000448bb92c8dc3fe9918000000513350f6f05dd985d800000000000000fdd06545d <|
  consChunk 288 0x8000000097417bb6ab0581d48000000121ee423e1cbe0bb7800000029c89b9948ef711fa <|
  consChunk 288 0x800000000832a400c9ff3d53800000004c37b81d104e4731800000007075b3d277efeba1 <|
  consChunk 288 0x800000000cb691adb60757a6800000001636e9d7428c4e02800000002d8bbf2601ad4a66 <|
  consChunk 288 0x8000000004d2c060f96b746a80000000095490b7d036d15580000000042b67f5e633e892 <|
  consChunk 288 0x8000000003efe86ee9ac0293800000000015d86cb3edbe61800000000721636b93a57c9c <|
  consChunk 288 0x8000000001e1f0d500d891078000000001f39be18c47c2e48000000000ca786e6f6899bf <|
  consChunk 288 0x80000000001f4b9cf90f0e7a80000000037fd6ecfa8fa05e800000000042023564cbe6de <|
  consChunk 288 0x8000000000000003525b4d5080000000000ab12a8b73ecf980000000017c22264e846297 <|
  0x80000000000956bd49440d608000000000095502a0c1e70b80000000000000000d4dea54

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7491` pass. -/
theorem node7491_first : firstCheck 7491 node7491 = true := by
  cega

/-- The fields `13` to `24` of the node `7491` pass. -/
theorem node7491_second : fieldsCheck 13 12 7491 node7491 = true := by
  cega

/-- The stored value of the node `7492`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7492 : ℕ :=
  consChunk 288 0x7ffffffffffff8ef8ddad31a7ffffffffffff773ad6d69588000000000000814f716812b <|
  consChunk 288 0x7ffffffffffffd41520e9409800000000000031d9b2bf996800000000000049e0e2ad0b4 <|
  consChunk 288 0x80000000000001e086881ef27fffffffffffff216dfc605480000000000002747858ac94 <|
  consChunk 288 0x7fffffffffffff789435c63580000000000000df9d213ba47ffffffffffffededf20c1b7 <|
  consChunk 288 0x80000000000000cd8f4aa601800000000000009776e94c717fffffffffffff17c44ecbe9 <|
  consChunk 288 0x8000000000000030309785057fffffffffffff86f3c031da7ffffffffffffff60813b3df <|
  consChunk 288 0x8000000000000023354493567fffffffffffffbb35b43b1e8000000000000066c18a263e <|
  consChunk 288 0x8000000000000059503549ad8000000000000004f6d803ef800000000000008d5ee7edc0 <|
  consChunk 288 0x800000044d39dfbf3ad81b7380000005181c2d012d13a10180000000000000101b6c7647 <|
  consChunk 288 0x8000000098315ccef99402b68000000123ea5c9ec8c0e06580000002a019dde1275a12ce <|
  consChunk 288 0x80000000083e922a24ee904a800000004c8bae905993b5ca8000000070dae6340c568243 <|
  consChunk 288 0x800000000cbd0a9f028617448000000016603b9d7255525f800000002deac8b182290a3e <|
  consChunk 288 0x8000000004da058a46c08fa780000000095b4dc477a2d44780000000042bc2ebc8b7e909 <|
  consChunk 288 0x8000000003f9788cec536de4800000000015dc0c76796ac9800000000733d16c316ce3b3 <|
  consChunk 288 0x8000000001e0aa7d9f5410b68000000001f3c3554703fc9e8000000000cd236fdc265998 <|
  consChunk 288 0x80000000001fb120f43cb11f800000000380929807a8144a80000000004306b644d5e4a0 <|
  consChunk 288 0x800000000000000342cdaa1b80000000000b0dadd6fbfe9a800000000182cdb423033f10 <|
  0x800000000009526e08ae6cdc80000000000950b89e05d92780000000000000000d27ae3e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7492` pass. -/
theorem node7492_first : firstCheck 7492 node7492 = true := by
  cega

/-- The fields `13` to `24` of the node `7492` pass. -/
theorem node7492_second : fieldsCheck 13 12 7492 node7492 = true := by
  cega

/-- The stored value of the node `7493`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7493 : ℕ :=
  consChunk 288 0x7ffffffffffff90376e9e6417ffffffffffff79021a7898580000000000007f5ff57ddb5 <|
  consChunk 288 0x7ffffffffffffd4a531da94080000000000003156c47fdf28000000000000492ff74c17a <|
  consChunk 288 0x80000000000001dca2c3ea8d7fffffffffffff23c94dfca7800000000000026d15da9360 <|
  consChunk 288 0x7fffffffffffff7ad09a64eb80000000000000dc1f58b0d67ffffffffffffee14d3f46b9 <|
  consChunk 288 0x80000000000000cc4051825d8000000000000095c6877b427fffffffffffff1afa3202d1 <|
  consChunk 288 0x8000000000000030691a17e77fffffffffffff876009cf7e7ffffffffffffff68483ee91 <|
  consChunk 288 0x800000000000002364317d097fffffffffffffbcd3a5d912800000000000006541043f25 <|
  consChunk 288 0x800000000000005973ee08ab80000000000000057f7ea1ec800000000000008afb15474f <|
  consChunk 288 0x8000000451bb0643f0d37945800000051cff1ae40226bfba8000000000000010518f75f0 <|
  consChunk 288 0x8000000099237eb41cea3dfe8000000125e9ae8e1254aa3d80000002a3add259422e2b29 <|
  consChunk 288 0x80000000084a797e88b5076b800000004cdf49fcae2206be8000000071410571b24a6d65 <|
  consChunk 288 0x800000000cc3d760c067dd6080000000168a41448434b1f0800000002e4a1c6729e6b197 <|
  consChunk 288 0x8000000004e159e0728f796d800000000961b8710ae549f380000000042c1e4b185aeb7d <|
  consChunk 288 0x80000000040337b30bdf544f800000000015e5f879063edf8000000007462700a6768a99 <|
  consChunk 288 0x8000000001df918daf39f5318000000001f3ea02e633bf248000000000cfe09ff694fdf1 <|
  consChunk 288 0x80000000002016170f57f6268000000003811441c1de59be8000000000440fa0ad1aaabb <|
  consChunk 288 0x80000000000000033389a28980000000000b6ebc3479184f8000000001897c621961ecde <|
  0x8000000000094e14d3df0dc18000000000094c6496a4a70a80000000000000000d01cb96

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7493` pass. -/
theorem node7493_first : firstCheck 7493 node7493 = true := by
  cega

/-- The fields `13` to `24` of the node `7493` pass. -/
theorem node7493_second : fieldsCheck 13 12 7493 node7493 = true := by
  cega

/-- The stored value of the node `7494`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7494 : ℕ :=
  consChunk 288 0x7ffffffffffff91766b8da6a7ffffffffffff7ac82418dfe80000000000007d7349888dc <|
  consChunk 288 0x7ffffffffffffd534e82a059800000000000030d3994e6588000000000000487e2252386 <|
  consChunk 288 0x80000000000001d8b37a22647fffffffffffff2627513d1b8000000000000265b016a334 <|
  consChunk 288 0x7fffffffffffff7d0a5f3d3380000000000000d8aab75ee17ffffffffffffee3bacb491b <|
  consChunk 288 0x80000000000000cae4d680f4800000000000009416deb0ee7fffffffffffff1e340ef756 <|
  consChunk 288 0x8000000000000030a45469167fffffffffffff87cf630a717ffffffffffffff6fdecfe7a <|
  consChunk 288 0x80000000000000238ea575847fffffffffffffbe63fd282b8000000000000063c317f412 <|
  consChunk 288 0x80000000000000598970264a80000000000000060c2e5a1b800000000000008894238cf2 <|
  consChunk 288 0x80000004563e8f8c3d0841d18000000521dd752d8f32deb080000000000000107f575989 <|
  consChunk 288 0x800000009a17cbb89db317168000000127ec11f949ecc02d80000002a74548ecc1d9740a <|
  consChunk 288 0x8000000008565836781ad16a800000004d327d89a5c2b7fe8000000071a80238b56820b2 <|
  consChunk 288 0x800000000ccaf7276f9e3a228000000016b4f570ac537c0a800000002ea9ad70468ebb7c <|
  consChunk 288 0x8000000004e8bd2013e7a7b4800000000967cfbf29d89ad880000000042c7a77645c4140 <|
  consChunk 288 0x80000000040d24501a6d11fa800000000015f6552792424d8000000007585f7a6f365e43 <|
  consChunk 288 0x8000000001dea5fcefae7d678000000001f40ff298e52d7f8000000000d2afecd0a20d6b <|
  consChunk 288 0x8000000000207aae38d9804b8000000003815d915ab15b2d8000000000451ca4c9a5657f <|
  consChunk 288 0x8000000000000003248dcc9380000000000bd3cd7d1acc628000000001902ba5332c571e <|
  0x80000000000949b12a22598580000000000948060a44d5de80000000000000000cdc419c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7494` pass. -/
theorem node7494_first : firstCheck 7494 node7494 = true := by
  cega

/-- The fields `13` to `24` of the node `7494` pass. -/
theorem node7494_second : fieldsCheck 13 12 7494 node7494 = true := by
  cega

/-- The stored value of the node `7495`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7495 : ℕ :=
  consChunk 288 0x7ffffffffffff92b5c4097507ffffffffffff7c8ce482c8e80000000000007b8975a174a <|
  consChunk 288 0x7ffffffffffffd5c43e64b0080000000000003050377c408800000000000047cb6f1614f <|
  consChunk 288 0x80000000000001d4b8f204987fffffffffffff2887db9643800000000000025e47818412 <|
  consChunk 288 0x7fffffffffffff7f4153162f80000000000000d53f4b87437ffffffffffffee627d89de7 <|
  consChunk 288 0x80000000000000c97d09ab2c80000000000000926800ea267fffffffffffff21717f86a8 <|
  consChunk 288 0x8000000000000030e1e76b687fffffffffffff8841f194c87ffffffffffffff774302379 <|
  consChunk 288 0x8000000000000023b47e0d827fffffffffffffbfe6ccd7a2800000000000006247d171fe <|
  consChunk 288 0x800000000000005990c5851980000000000000069c94585e80000000000000862ab06df7 <|
  consChunk 288 0x800000045ac415f8a8e5a53a8000000526b6e6d8f04554b18000000000000010a4b47391 <|
  consChunk 288 0x800000009b0e33f6c176480b8000000129f16947ba726f9b80000002aae000ebb070eb81 <|
  consChunk 288 0x8000000008622ce16c8939e4800000004d853f3eae17433f80000000720fd17f5deb0e35 <|
  consChunk 288 0x800000000cd269ecca803cf28000000016e05422401c0e3e800000002f0970f78e4a07c7 <|
  consChunk 288 0x8000000004f02f09c385f5ce80000000096d935678eec06180000000042cd81787de3ddd <|
  consChunk 288 0x8000000004173cfe271cf08e8000000000160d3d1dc2f20980000000076a768e1b5aa108 <|
  consChunk 288 0x8000000001dde7d9d28706558000000001f435331e0e87a68000000000d5915f825a615a <|
  consChunk 288 0x800000000020df1c94618e7e800000000381706820f450ba8000000000462d6a2273afed <|
  consChunk 288 0x800000000000000315d8c5fa80000000000c3c4d8fab6ac9800000000196d8fd6413f00f <|
  0x80000000000945429533471a800000000009439c82f8e8e680000000000000000cb70f93

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7495` pass. -/
theorem node7495_first : firstCheck 7495 node7495 = true := by
  cega

/-- The fields `13` to `24` of the node `7495` pass. -/
theorem node7495_second : fieldsCheck 13 12 7495 node7495 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
