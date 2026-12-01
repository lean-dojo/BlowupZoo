/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0409
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3368` to `3375` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3368` to `3375`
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

* `node3368` to `node3375`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3368_first`, `_second` to `node3375_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3368`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3368 : ℕ :=
  consChunk 288 0x80000000000007c851b076ae8000000000001239d69d95b27fffffffffffee46e448b077 <|
  consChunk 288 0x80000000000004cd4bf5b2497ffffffffffffb6194ee493b7ffffffffffffd5b882c8f9a <|
  consChunk 288 0x7ffffffffffffe88beab251d80000000000000e2b9c72ccb7ffffffffffffe6cb7ddb31e <|
  consChunk 288 0x8000000000000023deb46ebd7ffffffffffffe99d2fb564f8000000000000269554fb3a5 <|
  consChunk 288 0x7fffffffffffff317754cc4f7fffffffffffff721bde396d8000000000000059e581f2d5 <|
  consChunk 288 0x7fffffffffffff719fb6cf5680000000000001319aeb0db47ffffffffffffff4a9e8189b <|
  consChunk 288 0x7fffffffffffffc8d4dc676f80000000000000295a49b70c7fffffffffffffa55c2c188e <|
  consChunk 288 0x7fffffffffffff3fc50a52b67fffffffffffffdcc29acf867fffffffffffffbd26592830 <|
  consChunk 288 0x800000032929757c3d52d66e80000003cb19537dc89b0e7b7fffffffffffffde025f675b <|
  consChunk 288 0x800000005a0ba9970dec9005800000008acf3d150498b3a0800000015c6022b192e91121 <|
  consChunk 288 0x80000000039ee286872ed75b80000000261842ccb2dc1d0d800000004b0a9a01e57141fd <|
  consChunk 288 0x8000000008e92ae961559308800000000fa654ac53b34bf28000000014b2d2817277f014 <|
  consChunk 288 0x8000000002c7b008dc9a56e18000000003f63a034a6257558000000002172e46dd355ef7 <|
  consChunk 288 0x8000000002ec584eaff5ca048000000000214e15d15c74228000000002df6b890fc4ad08 <|
  consChunk 288 0x800000000161c65d4525a9828000000001d2e35723f7e2f58000000000b792f1651143b1 <|
  consChunk 288 0x8000000000097f4672368a5f8000000001118b0ece164a648000000000316c5f59b302fc <|
  consChunk 288 0x800000000000001a3a384caa80000000000c2a4bc54251498000000000d7266a1edf7908 <|
  0x80000000000b20ed94a884ea80000000000b34d0feaca71380000000000000002a2c3a9f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3368` pass. -/
theorem node3368_first : firstCheck 3368 node3368 = true := by
  cega

/-- The fields `13` to `24` of the node `3368` pass. -/
theorem node3368_second : fieldsCheck 13 12 3368 node3368 = true := by
  cega

/-- The stored value of the node `3369`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3369 : ℕ :=
  consChunk 288 0x80000000000007cd88f4a6ff8000000000001220f93d56347fffffffffffee5640f8f6fc <|
  consChunk 288 0x80000000000004cc558799cf7ffffffffffffb69a1538e807ffffffffffffd55032fbd7d <|
  consChunk 288 0x7ffffffffffffe8cb9b8e09b80000000000000e2924f9e917ffffffffffffe6502afa1da <|
  consChunk 288 0x800000000000002789ecfaaa7ffffffffffffe9534bc4da28000000000000265232f0fed <|
  consChunk 288 0x7fffffffffffff36d426e4937fffffffffffff71690a0670800000000000005a64765e1d <|
  consChunk 288 0x7fffffffffffff6fdb4b75ee80000000000001309055b5a17ffffffffffffff5fbf85593 <|
  consChunk 288 0x7fffffffffffffc9368bb996800000000000002e26c2eaf97fffffffffffffa45545f6ea <|
  consChunk 288 0x7fffffffffffff418bb25c5a7fffffffffffffda539049217fffffffffffffc04f5df94f <|
  consChunk 288 0x800000032d1cb75bd37b754880000003cfe0f537eedfc99f7fffffffffffffdedef8011b <|
  consChunk 288 0x800000005a97a09d708b7893800000008bffe2f1caac4902800000015f6d6b1650968f1f <|
  consChunk 288 0x8000000003a7987d6518683b800000002675c58bb4eca8a6800000004b95b5f7cbeb8ddd <|
  consChunk 288 0x800000000900605329953875800000000fb69c1b2aea1cb68000000014dbaed5cab6cfb4 <|
  consChunk 288 0x8000000002cdcc7f141379fe80000000040088f5f18dd23080000000021cec043d15eda6 <|
  consChunk 288 0x8000000002ee9279f2321e6e800000000020be32308a187f8000000002e223f46b2740a1 <|
  consChunk 288 0x8000000001673470d7986cce8000000001d4b75390783c4a8000000000b966d7f2327908 <|
  consChunk 288 0x8000000000094ff33a6bc3e68000000001150a426051f15f8000000000322f992c9254ab <|
  consChunk 288 0x8000000000000019af128cc080000000000c5a9d9cab16678000000000d5d67be22424a1 <|
  0x80000000000b25e72f05e6b980000000000b399afa6c33fd800000000000000029b3072c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3369` pass. -/
theorem node3369_first : firstCheck 3369 node3369 = true := by
  cega

/-- The fields `13` to `24` of the node `3369` pass. -/
theorem node3369_second : fieldsCheck 13 12 3369 node3369 = true := by
  cega

/-- The stored value of the node `3370`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3370 : ℕ :=
  consChunk 288 0x80000000000007d2b3f804b8800000000000120865694d897fffffffffffee6585659a95 <|
  consChunk 288 0x80000000000004cb44ffb5b87ffffffffffffb7184f166547ffffffffffffd4e725f914c <|
  consChunk 288 0x7ffffffffffffe908279427280000000000000e2789397d37ffffffffffffe5d55a5dc08 <|
  consChunk 288 0x800000000000002b39b0d7927ffffffffffffe90b8c64f708000000000000260da41024b <|
  consChunk 288 0x7fffffffffffff3c18ef38c77fffffffffffff70b8bc7124800000000000005b10b7f144 <|
  consChunk 288 0x7fffffffffffff6e44809a92800000000000012f6732cb317ffffffffffffff759df38c1 <|
  consChunk 288 0x7fffffffffffffc9b062b5128000000000000032fc91801e7fffffffffffffa34f385077 <|
  consChunk 288 0x7fffffffffffff43798524697fffffffffffffd7f2dee5cb7fffffffffffffc348916e94 <|
  consChunk 288 0x8000000331197d0624c9de6780000003d4ac7aea5dd02ee87fffffffffffffdfd9ba7f50 <|
  consChunk 288 0x800000005b250657587b9ac7800000008d3394ac3dc5501d8000000162811ba0b7f6aa60 <|
  consChunk 288 0x8000000003b071180a6ad0628000000026d441ae6e0faafa800000004c213f20c1a3a7a6 <|
  consChunk 288 0x800000000917a99d4a44279d800000000fc6bd44deafaacb800000001505386a3c26c15d <|
  consChunk 288 0x8000000002d3f241aea7503c80000000040b0dad942434a1800000000222bfbe7cb7b700 <|
  consChunk 288 0x8000000002f0af780378bf6b8000000000202bca3a89bdbd8000000002e5046be6b2d568 <|
  consChunk 288 0x80000000016cbafa499d8bf98000000001d689f6afe76cef8000000000bb306783858b15 <|
  consChunk 288 0x800000000009298d267b04e0800000000118aceca8f41895800000000032ec2348b5e5d5 <|
  consChunk 288 0x8000000000000019271d29d280000000000c861533aac6bb8000000000d471add4ed70c7 <|
  0x80000000000b2adcdba9614a80000000000b3e616b24b00b8000000000000000293ac078

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3370` pass. -/
theorem node3370_first : firstCheck 3370 node3370 = true := by
  cega

/-- The fields `13` to `24` of the node `3370` pass. -/
theorem node3370_second : fieldsCheck 13 12 3370 node3370 = true := by
  cega

/-- The stored value of the node `3371`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3371 : ℕ :=
  consChunk 288 0x80000000000007d7d235e98c80000000000011f01aade7787fffffffffffee74b1ebdf31 <|
  consChunk 288 0x80000000000004ca1aa4c7867ffffffffffffb7940599a187ffffffffffffd47d6db380e <|
  consChunk 288 0x7ffffffffffffe94199e5de480000000000000e26c098faa7ffffffffffffe55b209ca31 <|
  consChunk 288 0x800000000000002eecaa7ec57ffffffffffffe8c5fea3f32800000000000025c7bb20377 <|
  consChunk 288 0x7fffffffffffff41447b843c7fffffffffffff700b0e82e9800000000000005be8f69c27 <|
  consChunk 288 0x7fffffffffffff6cdb53ef61800000000000012e206c6a747ffffffffffffff8c2aa3914 <|
  consChunk 288 0x7fffffffffffffca41a614ac8000000000000037d90f61787fffffffffffffa24a196895 <|
  consChunk 288 0x7fffffffffffff458c8c403a7fffffffffffffd5a1e7105a7fffffffffffffc61190453a <|
  consChunk 288 0x80000003351f967e393f9c5c80000003d97bbfaaa6594bf97fffffffffffffe0f19081be <|
  consChunk 288 0x800000005bb3d58b5c089408800000008e6a4ef37bd95abc80000001659b235eaac17d92 <|
  consChunk 288 0x8000000003b96c02480bb6e4800000002733b55398e14f70800000004cad2dfe051bef39 <|
  consChunk 288 0x80000000092f037b7715feef800000000fd6b8a435fa1b3080000000152f6dfbc6480248 <|
  consChunk 288 0x8000000002da211e636a76b3800000000415c7a7eb5cfe98800000000228a9bed7b8c88c <|
  consChunk 288 0x8000000002f2af748d83cd2780000000001f97515406a80a8000000002e80dfc85e3af5a <|
  consChunk 288 0x8000000001725a1dabf0d3298000000001d85b3257e542bd8000000000bcee0020801fc3 <|
  consChunk 288 0x8000000000090c29e343adb980000000011c72a3a93fa586800000000033a1a9cd4af3a6 <|
  consChunk 288 0x8000000000000018a24328a780000000000cac91dd435af48000000000d2f9609023d2c6 <|
  0x80000000000b2fce7c8ca30980000000000b432432ab5963800000000000000028c367b0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3371` pass. -/
theorem node3371_first : firstCheck 3371 node3371 = true := by
  cega

/-- The fields `13` to `24` of the node `3371` pass. -/
theorem node3371_second : fieldsCheck 13 12 3371 node3371 = true := by
  cega

/-- The stored value of the node `3372`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3372 : ℕ :=
  consChunk 288 0x80000000000007dce39823ab80000000000011d818f616cb7fffffffffffee83c682eedd <|
  consChunk 288 0x80000000000004c8d71531657ffffffffffffb80d3c611797ffffffffffffd413159c8b4 <|
  consChunk 288 0x7ffffffffffffe977f98c25780000000000000e26c43a8ac7ffffffffffffe4e18cdb05d <|
  consChunk 288 0x8000000000000032a1acb7927ffffffffffffe882ab6b3be800000000000025808ed2eea <|
  consChunk 288 0x7fffffffffffff46558382427fffffffffffff6f6018c9a4800000000000005cec0629e5 <|
  consChunk 288 0x7fffffffffffff6b9f909087800000000000012cbd08473d7ffffffffffffffa3556c858 <|
  consChunk 288 0x7fffffffffffffcae99deda0800000000000003cb9bb6f547fffffffffffffa14600128e <|
  consChunk 288 0x7fffffffffffff47c2befe6b7fffffffffffffd36207cde47fffffffffffffc8aa054e68 <|
  consChunk 288 0x80000003392ee1f943d5ac1a80000003de4ead0a35481d897fffffffffffffe2254764b3 <|
  consChunk 288 0x800000005c440bf03dc5ae2c800000008fa41162ea2c54db8000000168bb785c9c1f430c <|
  consChunk 288 0x8000000003c28919ac92299c8000000027941fe78edf9846800000004d397df8ed829809 <|
  consChunk 288 0x8000000009466b2957c64d4a800000000fe68fbb48dc2a3f80000000155a4f3bd1dec275 <|
  consChunk 288 0x8000000002e058e06d3efbe2800000000420b6b12e681f4680000000022eaa5c92b2d297 <|
  consChunk 288 0x8000000002f492d3ecbc7a6080000000001f0140dffef8218000000002eb41c8ffef16e5 <|
  consChunk 288 0x80000000017811fa94e8746f8000000001da2af7b0ebb4b48000000000be9e2710d5e04e <|
  consChunk 288 0x800000000008f7cc36c2af0f8000000001205b00dbfd39c88000000000344fdfa1d4e4c4 <|
  consChunk 288 0x80000000000000182070279880000000000cce037e331e578000000000d16f12cc99e4a0 <|
  0x80000000000b34bc0ecb2c5a80000000000b47e34dee702f8000000000000000284cfde2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3372` pass. -/
theorem node3372_first : firstCheck 3372 node3372 = true := by
  cega

/-- The fields `13` to `24` of the node `3372` pass. -/
theorem node3372_second : fieldsCheck 13 12 3372 node3372 = true := by
  cega

/-- The stored value of the node `3373`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3373 : ℕ :=
  consChunk 288 0x80000000000007e1e87e8ea480000000000011c06095547d7fffffffffffee92c2b57819 <|
  consChunk 288 0x80000000000004c77b4bd9d17ffffffffffffb883f12c0437ffffffffffffd3a82238cad <|
  consChunk 288 0x7ffffffffffffe9ab493a79980000000000000e278f193fd7ffffffffffffe468a887428 <|
  consChunk 288 0x800000000000003657b4153a7ffffffffffffe841975f0048000000000000253839f3918 <|
  consChunk 288 0x7fffffffffffff4b4aa746f87fffffffffffff6eb7f2eb3d800000000000005e18e0f671 <|
  consChunk 288 0x7fffffffffffff6a90ced009800000000000012b3e2849ce7ffffffffffffffbb0d27ecd <|
  consChunk 288 0x7fffffffffffffcba79693ab80000000000000419c3beefa7fffffffffffffa043033b63 <|
  consChunk 288 0x7fffffffffffff4a1a03192f7fffffffffffffd1349e4f4f7fffffffffffffcb11a80a72 <|
  consChunk 288 0x800000033d474acd8530ae0a80000003e3253999ad222c957fffffffffffffe37391328f <|
  consChunk 288 0x800000005cd5aa2491a0f09e8000000090e0dea2367398b2800000016be217754bf84da5 <|
  consChunk 288 0x8000000003cbc86c47da62b68000000027f58229b908f029800000004dc62d50bdeebaab <|
  consChunk 288 0x80000000095dde67a5262440800000000ff6450d8fa6ff06800000001585dcd053cc6fe0 <|
  consChunk 288 0x8000000002e69950d43e5fcb80000000042bdae4ec406c57800000000234c1ffc89693a8 <|
  consChunk 288 0x8000000002f65a30b1d77eeb80000000001e6a163af499008000000002eea10985a81e13 <|
  consChunk 288 0x80000000017de2ab70d1b3208000000001dbf937ade71ef68000000000c03f887c124c5f <|
  consChunk 288 0x800000000008ec638cc5ab5680000000012465a37a930039800000000034f67eb445dda2 <|
  consChunk 288 0x8000000000000017a19059bf80000000000cea6a1a92e1768000000000cfd45ed7fe564b <|
  0x80000000000b39a5a7ed596280000000000b4c9ed240a9c7800000000000000027d783f8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3373` pass. -/
theorem node3373_first : firstCheck 3373 node3373 = true := by
  cega

/-- The fields `13` to `24` of the node `3373` pass. -/
theorem node3373_second : fieldsCheck 13 12 3373 node3373 = true := by
  cega

/-- The stored value of the node `3374`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3374 : ℕ :=
  consChunk 288 0x80000000000007e6e1acbd7080000000000011a8f236bb417fffffffffffeea1a5b416d2 <|
  consChunk 288 0x80000000000004c60890d7237ffffffffffffb8f81cd16777ffffffffffffd33c922b538 <|
  consChunk 288 0x7ffffffffffffe9db881a2fd80000000000000e291dbffdd7ffffffffffffe3f07835896 <|
  consChunk 288 0x800000000000003a0de0fe147ffffffffffffe802c377403800000000000024eedaa8aa2 <|
  consChunk 288 0x7fffffffffffff5022761e117fffffffffffff6e12b315cf800000000000005f6ea077d6 <|
  consChunk 288 0x7fffffffffffff69ae7a675d8000000000000129a5065ec37ffffffffffffffd33ff03f8 <|
  consChunk 288 0x7fffffffffffffcc7ade3ac080000000000000467e5af7427fffffffffffff9f41395d1e <|
  consChunk 288 0x7fffffffffffff4c902f2b4f7fffffffffffffcf1b0246fb7fffffffffffffcd483e6ecd <|
  consChunk 288 0x800000034168c56203e3e76e80000003e7ff6475ad516a547fffffffffffffe4db08517c <|
  consChunk 288 0x800000005d68b3003c5d3458800000009220bbd1da57e415800000016f0f028cac3db33e <|
  consChunk 288 0x8000000003d52a2cadc5e5c0800000002857ddde18206830800000004e533c6696ff08c5 <|
  consChunk 288 0x8000000009755b579cdc8a1a800000001005dbe5bb023acb8000000015b2181dee5e4f7d <|
  consChunk 288 0x8000000002ece23728c0152180000000043734a004c447c480000000023af11db6955050 <|
  consChunk 288 0x8000000002f80651a6244b0880000000001dd25004a857f68000000002f22d02492ccce4 <|
  consChunk 288 0x800000000183cc3f09bb9ec28000000001ddc5e3b1ce1a418000000000c1d0f34c2a3971 <|
  consChunk 288 0x800000000008e9cc46ec8074800000000128923127fc588180000000003595493592fcf6 <|
  consChunk 288 0x80000000000000172590824d80000000000d01d50fd7b4028000000000ce2af68ae56467 <|
  0x80000000000b3e8b6dc2cf3980000000000b5156e53401fc80000000000000002762fabb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3374` pass. -/
theorem node3374_first : firstCheck 3374 node3374 = true := by
  cega

/-- The fields `13` to `24` of the node `3374` pass. -/
theorem node3374_second : fieldsCheck 13 12 3374 node3374 = true := by
  cega

/-- The stored value of the node `3375`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3375 : ℕ :=
  consChunk 288 0x80000000000007ebd021f6cf8000000000001191ceb56c317fffffffffffeeb06e7c3f3d <|
  consChunk 288 0x80000000000004c4805966817ffffffffffffb969b554ff77ffffffffffffd2d0607a0c0 <|
  consChunk 288 0x7ffffffffffffea08b36e47980000000000000e2b6daa9757ffffffffffffe378fd68b1a <|
  consChunk 288 0x800000000000003dc36ba6007ffffffffffffe7c62e3028b800000000000024a490f2cc7 <|
  consChunk 288 0x7fffffffffffff54db7c62fc7fffffffffffff6d706d6e118000000000000060ec6d7b85 <|
  consChunk 288 0x7fffffffffffff68f7ddc9a28000000000000127f2ec4ecd7ffffffffffffffebdb8e791 <|
  consChunk 288 0x7fffffffffffffcd62c00c1b800000000000004b5dfde7357fffffffffffff9e40b7fd93 <|
  consChunk 288 0x7fffffffffffff4f230eb13b7fffffffffffffcd167fbb477fffffffffffffcf4da150f4 <|
  consChunk 288 0x80000003459348fe25bbb28280000003ecdd2ed07c2a36637fffffffffffffe65a355bd0 <|
  consChunk 288 0x800000005dfd2a64c83a2187800000009363af611c3b252a8000000172423d933c452a67 <|
  consChunk 288 0x8000000003deae9daf3655008000000028bb353a3330c12c800000004ee0ac8d5f636624 <|
  consChunk 288 0x80000000098ce03c97abfc8a80000000101557f3b075c1678000000015df02e761b8874c <|
  consChunk 288 0x8000000002f3335a8b2d00ab800000000442c4666adbfde9800000000241382eef0bd70c <|
  consChunk 288 0x8000000002f9981a72f1d89f80000000001d3a6b3c946f128000000002f5e6f2e04f19cc <|
  consChunk 288 0x800000000189cead09a3d2448000000001df90ee3eebac6d8000000000c351509ae026c0 <|
  consChunk 288 0x800000000008efd0d73925f780000000012ce0552aa27ba68000000000362c0b95752a37 <|
  consChunk 288 0x8000000000000016ac5df00980000000000d146215eeaea48000000000cc749e31336c96 <|
  0x80000000000b436d8a78c54f80000000000b560bb0b06478800000000000000026ef62d7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3375` pass. -/
theorem node3375_first : firstCheck 3375 node3375 = true := by
  cega

/-- The fields `13` to `24` of the node `3375` pass. -/
theorem node3375_second : fieldsCheck 13 12 3375 node3375 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
