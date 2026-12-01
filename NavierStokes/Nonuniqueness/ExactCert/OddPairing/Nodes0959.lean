/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0947
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7672` to `7679` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7672` to `7679`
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

* `node7672` to `node7679`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7672_first`, `_second` to `node7679_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7672`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7672 : ℕ :=
  consChunk 288 0x80000000000000fe9bcf47908000000000000122a17d7db37ffffffffffffed6cb193ae2 <|
  consChunk 288 0x800000000000007d787033587fffffffffffff635021178b7fffffffffffff3abbf6bdf1 <|
  consChunk 288 0x7fffffffffffffb74088e7f2800000000000001f9fb364d57fffffffffffffa3bf42317b <|
  consChunk 288 0x8000000000000014c84ea8eb7fffffffffffffd758406cf8800000000000003678320390 <|
  consChunk 288 0x7fffffffffffffe3017e21fd7fffffffffffffe685ec216880000000000000206e6933f9 <|
  consChunk 288 0x7ffffffffffffff4b31d2fd5800000000000001a7164fbe980000000000000020145ec1c <|
  consChunk 288 0x7ffffffffffffffd5a3c78e68000000000000011775d8d927ffffffffffffff2aae51850 <|
  consChunk 288 0x7ffffffffffffff421517b667ffffffffffffffe4bd43dc87ffffffffffffff037764aa9 <|
  consChunk 288 0x80000005de49272474f42f88800000060744594d012b2eef8000000000000002557bc6de <|
  consChunk 288 0x800000017813231992c4175280000002878538a3285535ca8000000471e0a94ab4e5b6a0 <|
  consChunk 288 0x800000000d1bd44bbfd0f82a800000007809b38f3a7afaee80000000df99c429484906c2 <|
  consChunk 288 0x800000001c453c5f5f48cc948000000031b33a84a3b04922800000004f28f75f1c06b180 <|
  consChunk 288 0x8000000008210fbaf168ab1880000000102c256c6b7423f28000000008f49a7d79a1ed30 <|
  consChunk 288 0x800000000b967a06b594db918000000000d3662f4e095c1d800000000d5e12e7496cf8f1 <|
  consChunk 288 0x8000000003d965cd8033f5a88000000004ce1a911a6842508000000001419e26da3214e7 <|
  consChunk 288 0x800000000010195e00ade38c8000000003d45dd0721387ad80000000002139d5979e64ea <|
  consChunk 288 0x80000000000000002ebce90e80000000000e38d20bf99cbc800000000268e6eacc2be57d <|
  0x80000000000a04b536e0f5fb80000000000a044069a1576e800000000000000003251797

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7672` pass. -/
theorem node7672_first : firstCheck 7672 node7672 = true := by
  cega

/-- The fields `13` to `24` of the node `7672` pass. -/
theorem node7672_second : fieldsCheck 13 12 7672 node7672 = true := by
  cega

/-- The stored value of the node `7673`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7673 : ℕ :=
  consChunk 288 0x80000000000000feaa7bfbef80000000000001220faa8bf07ffffffffffffed8029fce27 <|
  consChunk 288 0x800000000000007de16afa717fffffffffffff62b25b69f37fffffffffffff3a2e4a9817 <|
  consChunk 288 0x7fffffffffffffb73315256f800000000000001fadd1d9b27fffffffffffffa3962fbbd9 <|
  consChunk 288 0x8000000000000014e0ee65697fffffffffffffd73492c0bd8000000000000036926ae08f <|
  consChunk 288 0x7fffffffffffffe2edba66ed7fffffffffffffe670ea1aa680000000000000208e9d9544 <|
  consChunk 288 0x7ffffffffffffff4be8bacdc800000000000001a8457819d8000000000000002128c60b1 <|
  consChunk 288 0x7ffffffffffffffd5c44039580000000000000117673903a7ffffffffffffff2946b11fb <|
  consChunk 288 0x7ffffffffffffff41cc9aa447ffffffffffffffe5e4657317ffffffffffffff03314abe2 <|
  consChunk 288 0x80000005dbfa7585f6cd9a828000000603cbcb2a21b3ba4880000000000000023e854d1f <|
  consChunk 288 0x8000000178e295b26108c9ed8000000288186806cc5a5bc08000000471550e02fa3d5eca <|
  consChunk 288 0x800000000d2075087210f2ef800000007842139d121a38ca80000000e02febe8212b4bf1 <|
  consChunk 288 0x800000001c4129e230de096a8000000031a45b69145688d5800000004f28576689c2b3db <|
  consChunk 288 0x80000000081bd419ab0b2f73800000001035e678935543208000000008f68b04a4c787ad <|
  consChunk 288 0x800000000ba170965bab2bec8000000000d2704b63232f15800000000d6912825705040c <|
  consChunk 288 0x8000000003db522cb3e9cfe18000000004d7c72063509a4f800000000141cc2b10678f94 <|
  consChunk 288 0x80000000000fcfed213b94818000000003d4b4df91b14cc28000000000220a76fd06ce11 <|
  consChunk 288 0x80000000000000002e5c84b780000000000e41eb84a0a663800000000264ceaeda42ec07 <|
  0x80000000000a013da956087680000000000a00c9204d669980000000000000000323b590

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7673` pass. -/
theorem node7673_first : firstCheck 7673 node7673 = true := by
  cega

/-- The fields `13` to `24` of the node `7673` pass. -/
theorem node7673_second : fieldsCheck 13 12 7673 node7673 = true := by
  cega

/-- The stored value of the node `7674`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7674 : ℕ :=
  consChunk 288 0x80000000000000fea1e527c280000000000001216623b8247ffffffffffffed94ea9bf44 <|
  consChunk 288 0x800000000000007e42270d427fffffffffffff62218662e57fffffffffffff39b31d7141 <|
  consChunk 288 0x7fffffffffffffb72b61eff8800000000000001fb9e073407fffffffffffffa372a8e572 <|
  consChunk 288 0x8000000000000014f75570c37fffffffffffffd71571bda58000000000000036a6b8e77b <|
  consChunk 288 0x7fffffffffffffe2db3186e27fffffffffffffe65e0d0cd88000000000000020ac7cc3c5 <|
  consChunk 288 0x7ffffffffffffff4ca0bf8b4800000000000001a95e6cb70800000000000000222b2cf7b <|
  consChunk 288 0x7ffffffffffffffd5d7a4ecd8000000000000011741507e67ffffffffffffff27edefb40 <|
  consChunk 288 0x7ffffffffffffff41a07a01f7ffffffffffffffe6fb5cf3e7ffffffffffffff030ab8a02 <|
  consChunk 288 0x80000005d99bf0c9bcee98b480000006004508731fd54786800000000000000227ba3960 <|
  consChunk 288 0x8000000179ae3095b9bf4b978000000288a3d3dbb992d0148000000470bc35290525c27a <|
  consChunk 288 0x800000000d25170f8e969c7880000000787a58ca40d6c6a880000000e0c4d0eb5c25aca8 <|
  consChunk 288 0x800000001c3c7fb1bd17a9078000000031951fedef765095800000004f27b6734052e713 <|
  consChunk 288 0x800000000816794cf45c4fe480000000103f3ed1fb234f7e8000000008f83bcb22d31c19 <|
  consChunk 288 0x800000000bac527d6dd2ef438000000000d1726ed5d9f630800000000d73ed0085a59ed6 <|
  consChunk 288 0x8000000003dd54f8e240ed078000000004e17088532a086c80000000014202f9753743ab <|
  consChunk 288 0x80000000000f894e7b4e84178000000003d53711449a93b1800000000022e4f962149cd4 <|
  consChunk 288 0x80000000000000002dfe975980000000000e46e1e0785a7e800000000260b679f14377dd <|
  0x800000000009fdb2dc7a3470800000000009fd3e9385b3f580000000000000000322499b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7674` pass. -/
theorem node7674_first : firstCheck 7674 node7674 = true := by
  cega

/-- The fields `13` to `24` of the node `7674` pass. -/
theorem node7674_second : fieldsCheck 13 12 7674 node7674 = true := by
  cega

/-- The stored value of the node `7675`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7675 : ℕ :=
  consChunk 288 0x80000000000000fe82d292fe8000000000000120a5ca49757ffffffffffffedaae5d3a39 <|
  consChunk 288 0x800000000000007e9b03f7067fffffffffffff619d335b717fffffffffffff3949db8775 <|
  consChunk 288 0x7fffffffffffffb7290f83a6800000000000001fc40150087fffffffffffffa35451c3c3 <|
  consChunk 288 0x80000000000000150b9977da7fffffffffffffd6faaf409c8000000000000036b569a431 <|
  consChunk 288 0x7fffffffffffffe2c9ca8bac7fffffffffffffe64d4866118000000000000020c81e9ded <|
  consChunk 288 0x7ffffffffffffff4d57e5f87800000000000001aa62d16c4800000000000000231b43c5e <|
  consChunk 288 0x7ffffffffffffffd5dee8c018000000000000011706ddf537ffffffffffffff26a3a6c88 <|
  consChunk 288 0x7ffffffffffffff41900d54b7ffffffffffffffe8025fc1a7ffffffffffffff0301be825 <|
  consChunk 288 0x80000005d72dd9bba531866580000005fcb053ada5eb58a38000000000000002112673dc <|
  consChunk 288 0x800000017a75ff00ad9bd895800000028927947f9ce887868000000470164e5b3f2e86cc <|
  consChunk 288 0x800000000d29bb315a14158a8000000078b288994d97f85c80000000e1587999c05b9db5 <|
  consChunk 288 0x800000001c37437d0ddb1c868000000031859112eb70768b800000004f271bf5e8565eb7 <|
  consChunk 288 0x800000000810ffe25521c4588000000010482e9d4f5792398000000008f9ae10b036c0e7 <|
  consChunk 288 0x800000000bb71f00b333e83f8000000000d06cfd5586344a800000000d7ea13ad67ae304 <|
  consChunk 288 0x8000000003df6dbc68b788328000000004eb16112b24264b80000000014242cd78ae34f4 <|
  consChunk 288 0x80000000000f4608230d9c5f8000000003d5e52e060a41a5800000000023c923cce559ab <|
  consChunk 288 0x80000000000000002da312f180000000000e47be63407fde80000000025ca11249ebe50d <|
  0x800000000009fa14df1363aa800000000009f9a0d223101880000000000000000320d3d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7675` pass. -/
theorem node7675_first : firstCheck 7675 node7675 = true := by
  cega

/-- The fields `13` to `24` of the node `7675` pass. -/
theorem node7675_second : fieldsCheck 13 12 7675 node7675 = true := by
  cega

/-- The stored value of the node `7676`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7676 : ℕ :=
  consChunk 288 0x80000000000000fe4de00c11800000000000011fcf50647c7ffffffffffffedc210df6c1 <|
  consChunk 288 0x800000000000007eec4429f27fffffffffffff612513f9d97fffffffffffff38f2161159 <|
  consChunk 288 0x7fffffffffffffb72bd37976800000000000001fcc4e17297fffffffffffffa33ae6ebf1 <|
  consChunk 288 0x80000000000000151dc862097fffffffffffffd6e42a02fa8000000000000036beb97ad2 <|
  consChunk 288 0x7fffffffffffffe2b976ca367fffffffffffffe63e9243498000000000000020e1901aa0 <|
  consChunk 288 0x7ffffffffffffff4e0c9a66b800000000000001ab53cc34480000000000000023f8de644 <|
  consChunk 288 0x7ffffffffffffffd5daf502e80000000000000116ba2ddf57ffffffffffffff2567a3381 <|
  consChunk 288 0x7ffffffffffffff419ae654b7ffffffffffffffe8f99c9727ffffffffffffff0314c308c <|
  consChunk 288 0x80000005d4b04e17f43c68f780000005f90dcf643299305b8000000000000001fad6428a <|
  consChunk 288 0x800000017b39fd56f38bcdad8000000289a3acc0c61e8070800000046f6369f26555a525 <|
  consChunk 288 0x800000000d2e6183a5529d7f8000000078eaa24d0732523f80000000e1eae22043b67742 <|
  consChunk 288 0x800000001c3178f624241390800000003175b46c2bbac3cb800000004f268aa477a44178 <|
  consChunk 288 0x80000000080b6850799c02d0800000001050b4ccbd3911df8000000008fae26acd083c87 <|
  consChunk 288 0x800000000bc1d4d5fa3288238000000000cf606eadcd9436800000000d892d1b8ec3b0fc <|
  consChunk 288 0x8000000003e19bbbc2f32ab18000000004f4b6e7d62b0c3c8000000001428bcbe483fc95 <|
  consChunk 288 0x80000000000f0699f9a9cdc28000000003d6bf9ce4b3ca68800000000024b6bc4e3cd485 <|
  consChunk 288 0x80000000000000002d49e9b280000000000e4493a66023128000000002589111f4407720 <|
  0x800000000009f663b65e37d7800000000009f5efe174d23d8000000000000000031f5457

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7676` pass. -/
theorem node7676_first : firstCheck 7676 node7676 = true := by
  cega

/-- The fields `13` to `24` of the node `7676` pass. -/
theorem node7676_second : fieldsCheck 13 12 7676 node7676 = true := by
  cega

/-- The stored value of the node `7677`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7677 : ℕ :=
  consChunk 288 0x80000000000000fe036bf35a800000000000011ee326b8da7ffffffffffffedda64eba67 <|
  consChunk 288 0x800000000000007f3600e69d7fffffffffffff60b9078d777fffffffffffff38ab924753 <|
  consChunk 288 0x7fffffffffffffb7338207ad800000000000001fd2d461d07fffffffffffffa32647b77d <|
  consChunk 288 0x80000000000000152de48ca57fffffffffffffd6d1d3c1b08000000000000036c2cbc7a6 <|
  consChunk 288 0x7fffffffffffffe2aa3654687fffffffffffffe631e41f3c8000000000000020f8ce2d86 <|
  consChunk 288 0x7ffffffffffffff4ebddf1fb800000000000001ac31d52c780000000000000024c408f7d <|
  consChunk 288 0x7ffffffffffffffd5cc98efd800000000000001165ce817b7ffffffffffffff2439f2612 <|
  consChunk 288 0x7ffffffffffffff41c0ea70c7ffffffffffffffe9e1297227ffffffffffffff0342a9151 <|
  consChunk 288 0x80000005d22342a732d19ba180000005f55d78c215d109c08000000000000001e4d72a9f <|
  consChunk 288 0x800000017bfa16faf1534698800000028a18064b31b35e3c800000046ea3739fe8b43781 <|
  consChunk 288 0x800000000d3309544b2393ed8000000079229e7bd030d79480000000e27bfb59c8051480 <|
  consChunk 288 0x800000001c2b2175a9afb7ba8000000031658bbad87bc77d800000004f2600242490c65d <|
  consChunk 288 0x800000000805b2edda0b017b800000001058cede32103e708000000008fbd8a498308670 <|
  consChunk 288 0x800000000bcc721605a604578000000000ce4d4b65aa96b4800000000d938d7efa65c24e <|
  consChunk 288 0x8000000003e3ddfe4150130a8000000004fe52153edf67fb800000000142de08ef9fd32e <|
  consChunk 288 0x80000000000ecb7c8ac1e5928000000003d7c65fe9e2aa45800000000025ad888007fdb3 <|
  consChunk 288 0x80000000000000002cf30e0280000000000e3d7ce7ccc26c80000000025488db400793ad <|
  0x800000000009f29f7064ca5b800000000009f22bcf9798d18000000000000000031dcb42

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7677` pass. -/
theorem node7677_first : firstCheck 7677 node7677 = true := by
  cega

/-- The fields `13` to `24` of the node `7677` pass. -/
theorem node7677_second : fieldsCheck 13 12 7677 node7677 = true := by
  cega

/-- The stored value of the node `7678`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7678 : ℕ :=
  consChunk 288 0x80000000000000fda393500d800000000000011de17886a17ffffffffffffedf3df5148a <|
  consChunk 288 0x800000000000007f78272b3b7fffffffffffff60591e4f8e7fffffffffffff38764ce6eb <|
  consChunk 288 0x7fffffffffffffb740109398800000000000001fd794c24d7fffffffffffffa31678fcc4 <|
  consChunk 288 0x80000000000000153be3a72b7fffffffffffffd6c3b30f5b8000000000000036c1a8979d <|
  consChunk 288 0x7fffffffffffffe29c1945727fffffffffffffe6273ac25380000000000000210dc43ec3 <|
  consChunk 288 0x7ffffffffffffff4f6b5cac0800000000000001acfcab037800000000000000257d1171a <|
  consChunk 288 0x7ffffffffffffffd5b4806e680000000000000115f0007d47ffffffffffffff231ae14dc <|
  consChunk 288 0x7ffffffffffffff420256b6d7ffffffffffffffeab8fa76b7ffffffffffffff038ad86e2 <|
  consChunk 288 0x80000005cf86865fc47d548280000005f19f2a68be50613a8000000000000001cf385c63 <|
  consChunk 288 0x800000017cb627da59107977800000028a8473995bb6af85800000046dd6351e9bcd5435 <|
  consChunk 288 0x800000000d37b147011122f980000000795a70147067838480000000e30bac291972420c <|
  consChunk 288 0x800000001c243c27b2909a43800000003155155c3add2971800000004f2575cd48520e9f <|
  consChunk 288 0x8000000007ffdfee887698a080000000106078ee9578a1eb8000000008fc8fcdfb5d8601 <|
  consChunk 288 0x800000000bd6f44e8a833fe28000000000cd3424fefe54bc800000000d9dbe4c3936f1cf <|
  consChunk 288 0x8000000003e633653a09fb46800000000507e67cc3f73dec800000000143399233369165 <|
  consChunk 288 0x80000000000e95204630826d8000000003d8f9218b2aab2e800000000026ad4ccc3b2f48 <|
  consChunk 288 0x80000000000000002c9e727d80000000000e329d936e68048000000002508a9892c09a81 <|
  0x800000000009eec81a6ee394800000000009ee54a9e581508000000000000000031c38b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7678` pass. -/
theorem node7678_first : firstCheck 7678 node7678 = true := by
  cega

/-- The fields `13` to `24` of the node `7678` pass. -/
theorem node7678_second : fieldsCheck 13 12 7678 node7678 = true := by
  cega

/-- The stored value of the node `7679`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7679 : ℕ :=
  consChunk 288 0x80000000000000fd2e3c52a0800000000000011cca36e30e7ffffffffffffee0e80e7a7a <|
  consChunk 288 0x800000000000007fb27e5e687fffffffffffff600591cac87fffffffffffff3852716399 <|
  consChunk 288 0x7fffffffffffffb75190ff38800000000000001fda84a19b7fffffffffffffa30b9f9c22 <|
  consChunk 288 0x800000000000001547b0736c7fffffffffffffd6b9e066d28000000000000036bb407db8 <|
  consChunk 288 0x7fffffffffffffe28f3d9ace7fffffffffffffe61e9577b78000000000000021204e9172 <|
  consChunk 288 0x7ffffffffffffff501550426800000000000001adb36e82e800000000000000262483f5c <|
  consChunk 288 0x7ffffffffffffffd59333e4f8000000000000011573cdf347ffffffffffffff220aee059 <|
  consChunk 288 0x7ffffffffffffff425fad3b47ffffffffffffffeb80e3cfc7ffffffffffffff03ed27715 <|
  consChunk 288 0x80000005ccd9cde40695143780000005edd2a6e53bf97c618000000000000001ba0a8f0d <|
  consChunk 288 0x800000017d6e015f0130a169800000028ae8b702dbba7394800000046cfb60658e64c5f0 <|
  consChunk 288 0x800000000d3c579803fe6d8f800000007992069c9507d39680000000e399d4fdff7925df <|
  consChunk 288 0x800000001c1cc6b7a971547e8000000031444d75cef10a8e800000004f24e25d5ab2eb99 <|
  consChunk 288 0x8000000007f9ef69b1e64bf7800000001067ae1f21204e158000000008fd067714c59e05 <|
  consChunk 288 0x800000000be158b0c08c914d8000000000cc158ba4a6ce14800000000da7bac1f619753f <|
  consChunk 288 0x8000000003e89acc8dafc1aa80000000051172e23ea0594e8000000001439e7a543c0976 <|
  consChunk 288 0x80000000000e63ecfa76e53a8000000003da57500fdcbe44800000000027b5ca9880b41c <|
  consChunk 288 0x80000000000000002c4c09f380000000000e2420fb60468880000000024c984720ae9785 <|
  0x800000000009eaddc733919b800000000009ea6a8327bf948000000000000000031a9cbe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7679` pass. -/
theorem node7679_first : firstCheck 7679 node7679 = true := by
  cega

/-- The fields `13` to `24` of the node `7679` pass. -/
theorem node7679_second : fieldsCheck 13 12 7679 node7679 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
