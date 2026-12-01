/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0847
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6872` to `6879` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6872` to `6879`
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

* `node6872` to `node6879`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6872_first`, `_second` to `node6879_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6872`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6872 : ℕ :=
  consChunk 288 0x7ffffffffffffdf176f231ac7ffffffffffffb2894f3e68880000000000000e5eb82b40a <|
  consChunk 288 0x7ffffffffffffe92865c2101800000000000012a4c020bcc8000000000000234e322cb57 <|
  consChunk 288 0x80000000000000ce16d806a47fffffffffffff56f6b07cd3800000000000009ceb97af9a <|
  consChunk 288 0x7fffffffffffffa269ade5f9800000000000007045a0ee627fffffffffffff88f7ccab20 <|
  consChunk 288 0x800000000000005d04865f63800000000000003e8ac7635e7fffffffffffffd92693ed3c <|
  consChunk 288 0x7fffffffffffffff544675587fffffffffffffc41af91388800000000000000aafd2f79a <|
  consChunk 288 0x8000000000000007d581e11f7fffffffffffffc47078f68180000000000000277fa8dc9f <|
  consChunk 288 0x8000000000000027db811884800000000000000f2e52d19d800000000000002276be1098 <|
  consChunk 288 0x80000000084e545b8640d8cd8000000001101066108b8fb18000000000000009939d432d <|
  consChunk 288 0x8000000000ca260e7a1dc5e080000000018412f3d4059c508000000002318f0aff5e36a1 <|
  consChunk 288 0x800000000013d0ea9150ea50800000000048749be3b6660c80000000009b87a942793f27 <|
  consChunk 288 0x8000000000133d9929495a9580000000001d182cc66c096f800000000037bce60cb8bde3 <|
  consChunk 288 0x800000000004f06eaf10d45580000000000ad15b8f2d39f68000000000055af41f03752b <|
  consChunk 288 0x800000000005efe8eecbbf228000000000009e09169357b880000000000850d3fdc8d860 <|
  consChunk 288 0x800000000002d6ec3edde7378000000000029d0bf37553e3800000000001be00e32dd2a6 <|
  consChunk 288 0x8000000000004431721940f88000000000034e6091a386668000000000004cbdaedeaa7f <|
  consChunk 288 0x8000000000000029efb795b58000000000005f2f9fa54ea7800000000001875f9ec11f0e <|
  0x8000000000015255ff34e696800000000000d45f689fa57d800000000000000045f933cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6872` pass. -/
theorem node6872_first : firstCheck 6872 node6872 = true := by
  cega

/-- The fields `13` to `24` of the node `6872` pass. -/
theorem node6872_second : fieldsCheck 13 12 6872 node6872 = true := by
  cega

/-- The stored value of the node `6873`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6873 : ℕ :=
  consChunk 288 0x7ffffffffffffdece0bec8107ffffffffffffb1ab6ed503b80000000000000e7b29b916d <|
  consChunk 288 0x7ffffffffffffe8e61bbd85b800000000000012cd421ea9b800000000000023b68330af2 <|
  consChunk 288 0x80000000000000d02e7af1447fffffffffffff549417ca1e800000000000009e247921f5 <|
  consChunk 288 0x7fffffffffffffa0a5aed6ee8000000000000071001298207fffffffffffff87a4d62c98 <|
  consChunk 288 0x800000000000005dd0de5870800000000000003f59e010617fffffffffffffd8fb884ea9 <|
  consChunk 288 0x7fffffffffffffff263896ce7fffffffffffffc34658e025800000000000000b30ec556c <|
  consChunk 288 0x8000000000000007a4b169627fffffffffffffc3f075dc518000000000000027fa5d4b91 <|
  consChunk 288 0x80000000000000282cffa080800000000000000f93b16b2f8000000000000022ec0f5114 <|
  consChunk 288 0x80000000086abc2417d7505780000000011586dd8528af318000000000000009cbb4eb21 <|
  consChunk 288 0x8000000000cd4c24511e8f7b80000000018904433b18f50180000000023a236a8ee56b1c <|
  consChunk 288 0x8000000000140c5056db36b5800000000049a36c0a3cfa6880000000009d77913a38c409 <|
  consChunk 288 0x800000000013757b1eccb08980000000001d90d315596e0a8000000000386de40f604f4b <|
  consChunk 288 0x800000000005023b3b6e35aa80000000000b05271f4f321f8000000000057262c7f54a38 <|
  consChunk 288 0x800000000006092efdd8db72800000000000a28df02deb878000000000086339c20d8bd0 <|
  consChunk 288 0x800000000002dbd9d9dcaa48800000000002a64e3600ab20800000000001c75ddeac2bd9 <|
  consChunk 288 0x800000000000467b00df0a048000000000035d7844d31d248000000000004ebfe8cd680a <|
  consChunk 288 0x800000000000002adb321321800000000000621689de059f8000000000018a6b3b5b1640 <|
  0x80000000000153c1df69af42800000000000d644fd2bc4d680000000000000004630e2ef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6873` pass. -/
theorem node6873_first : firstCheck 6873 node6873 = true := by
  cega

/-- The fields `13` to `24` of the node `6873` pass. -/
theorem node6873_second : fieldsCheck 13 12 6873 node6873 = true := by
  cega

/-- The stored value of the node `6874`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6874 : ℕ :=
  consChunk 288 0x7ffffffffffffde85293a06b7ffffffffffffb0cc652004680000000000000e96ddef355 <|
  consChunk 288 0x7ffffffffffffe8a37334a13800000000000012f566c7db78000000000000241f82504fc <|
  consChunk 288 0x80000000000000d24688868f7fffffffffffff522a15bfe8800000000000009f58f5a389 <|
  consChunk 288 0x7fffffffffffff9ed90dd0068000000000000071b638474f7fffffffffffff8650ecc482 <|
  consChunk 288 0x800000000000005e9b94e2ff80000000000000402b2904a97fffffffffffffd8d3127e95 <|
  consChunk 288 0x7ffffffffffffffef65d736b7fffffffffffffc26f6bac58800000000000000bb618ecc3 <|
  consChunk 288 0x800000000000000770b8f2787fffffffffffffc371f38754800000000000002876767884 <|
  consChunk 288 0x80000000000000287d87796d800000000000000ffc1a0bbd800000000000002362b74683 <|
  consChunk 288 0x8000000008879158ba1612e980000000011b1eaa4017f196800000000000000a0520ef04 <|
  consChunk 288 0x8000000000d081564457440d80000000018e06747ccdd6a5800000000242e0f7d4b2bc27 <|
  consChunk 288 0x800000000014484bd610a1bd80000000004ad7fec9ad05be80000000009f6db80f6b1775 <|
  consChunk 288 0x800000000013ae0751aeb1f680000000001e0ba4bf5766798000000000392111fe73d4e1 <|
  consChunk 288 0x8000000000051451c8c4053580000000000b3a0001023d4c8000000000058a30cecd0369 <|
  consChunk 288 0x80000000000622e7f9716f09800000000000a73755b3196f80000000000875b579be8ccd <|
  consChunk 288 0x800000000002e0c420654a09800000000002afb47654977d800000000001d0ea83b87eec <|
  consChunk 288 0x80000000000048d9706417848000000000036cd84abafa1b80000000000050da7d19816f <|
  consChunk 288 0x800000000000002bcc935e688000000000006513d7d7f34e8000000000018d7a65936c85 <|
  0x800000000001553139caaf16800000000000d8316ba041f380000000000000004668b08f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6874` pass. -/
theorem node6874_first : firstCheck 6874 node6874 = true := by
  cega

/-- The fields `13` to `24` of the node `6874` pass. -/
theorem node6874_second : fieldsCheck 13 12 6874 node6874 = true := by
  cega

/-- The stored value of the node `6875`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6875 : ℕ :=
  consChunk 288 0x7ffffffffffffde3cc7abca77ffffffffffffafec30f2da380000000000000eb1d45c1e5 <|
  consChunk 288 0x7ffffffffffffe860638b9998000000000000131d3131ce18000000000000248938d2d48 <|
  consChunk 288 0x80000000000000d45f6a988f7fffffffffffff4fb86647b680000000000000a0896050fd <|
  consChunk 288 0x7fffffffffffff9d03581f9c8000000000000072684180d47fffffffffffff84fb9ed8a4 <|
  consChunk 288 0x800000000000005f64d390038000000000000040fe9c15457fffffffffffffd8acee5993 <|
  consChunk 288 0x7ffffffffffffffec4ebbe3e7fffffffffffffc19603b1f8800000000000000c3f9f708e <|
  consChunk 288 0x800000000000000739530cbb7fffffffffffffc2f4db10de8000000000000028f3f3637e <|
  consChunk 288 0x8000000000000028cd108b048000000000000010678073418000000000000023dad7c13a <|
  consChunk 288 0x8000000008a4d9dea8d4fd2f800000000120d99efdd99155800000000000000a4007faac <|
  consChunk 288 0x8000000000d3c6eee0d5601a8000000001931b39323faf0680000000024bca92a8b6a827 <|
  consChunk 288 0x80000000001484f0330d9e3980000000004c12ef13ffd5558000000000a16afe7b412d73 <|
  consChunk 288 0x800000000013e76b597884cf80000000001e88ec7ee22653800000000039d6dcc37c1346 <|
  consChunk 288 0x80000000000526b308ec61d180000000000b7005f3dbc6dc800000000005a26aa6ff0237 <|
  consChunk 288 0x8000000000063d1f1b8b173e800000000000ac05738c3418800000000008885ad2b5ee2d <|
  consChunk 288 0x800000000002e5b271d3b199800000000002b93ef790a68f800000000001daad754c2da0 <|
  consChunk 288 0x8000000000004b4cbadbe99c8000000000037c8697def54a800000000000530dae25a70e <|
  consChunk 288 0x800000000000002cc40692d58000000000006827dd52780d800000000001908ec4115440 <|
  0x80000000000156a3f2d26b18800000000000da24cd13c699800000000000000046a09f0d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6875` pass. -/
theorem node6875_first : firstCheck 6875 node6875 = true := by
  cega

/-- The fields `13` to `24` of the node `6875` pass. -/
theorem node6875_second : fieldsCheck 13 12 6875 node6875 = true := by
  cega

/-- The stored value of the node `6876`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6876 : ℕ :=
  consChunk 288 0x7ffffffffffffddf4e7b335e7ffffffffffffaf0ad10f9ae80000000000000ecc0ca56e9 <|
  consChunk 288 0x7ffffffffffffe81ce39d80580000000000001344a4d97fc800000000000024f3b087456 <|
  consChunk 288 0x80000000000000d67992dbdf7fffffffffffff4d3ec0a7fc80000000000000a1b6137bfe <|
  consChunk 288 0x7fffffffffffff9b2415d83780000000000000731663b9c77fffffffffffff83a4734bc0 <|
  consChunk 288 0x80000000000000602cc83d918000000000000041d431d9ca7fffffffffffffd888d2a11b <|
  consChunk 288 0x7ffffffffffffffe921e21f17fffffffffffffc0b9f0571f800000000000000ccdca4410 <|
  consChunk 288 0x8000000000000006fe36d5837fffffffffffffc279131932800000000000002972d1d9cf <|
  consChunk 288 0x80000000000000291b9208528000000000000010d5d6612a80000000000000245494cd89 <|
  consChunk 288 0x8000000008c29bd6390af076800000000126b9927d931963800000000000000a7c935140 <|
  consChunk 288 0x8000000000d71e44c7d472b480000000019844529e416caa800000000254e333f0335f62 <|
  consChunk 288 0x800000000014c2514a46543180000000004d54ddc70c53568000000000a3704d059063c9 <|
  consChunk 288 0x80000000001421d643bf630c80000000001f08f7ea5514e880000000003a8fb50f3f9424 <|
  consChunk 288 0x800000000005395fb04e315f80000000000ba759ee422510800000000005bb1d47e9f030 <|
  consChunk 288 0x80000000000657e014aa7135800000000000b0f87c4bcaa88000000000089b3e1a8aa453 <|
  consChunk 288 0x800000000002eaac66f4de0b800000000002c2edfe9d9e03800000000001e4ad947d2355 <|
  consChunk 288 0x8000000000004dd4d3585f6f8000000000038c896161afd78000000000005559c1b8b8ca <|
  consChunk 288 0x800000000000002dc1b82f118000000000006b52e94f957380000000000193aa06eaa295 <|
  0x800000000001581a29076de9800000000000dc1f3fe03777800000000000000046d8af41

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6876` pass. -/
theorem node6876_first : firstCheck 6876 node6876 = true := by
  cega

/-- The fields `13` to `24` of the node `6876` pass. -/
theorem node6876_second : fieldsCheck 13 12 6876 node6876 = true := by
  cega

/-- The stored value of the node `6877`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6877 : ℕ :=
  consChunk 288 0x7ffffffffffffddad8d1c1a67ffffffffffffae2847db49c80000000000000ee5832fdd7 <|
  consChunk 288 0x7ffffffffffffe7d8ec8d1808000000000000136bc2ab6ed8000000000000255ef08ba45 <|
  consChunk 288 0x80000000000000d89555569d7fffffffffffff4abce58fef80000000000000a2df48c074 <|
  consChunk 288 0x7fffffffffffff993ada21658000000000000073c0bf46007fffffffffffff824b0a5e2f <|
  consChunk 288 0x8000000000000060f39157518000000000000042abe2b1a77fffffffffffffd86687b83e <|
  consChunk 288 0x7ffffffffffffffe5e249c837fffffffffffffbfdb08c626800000000000000d60dec686 <|
  consChunk 288 0x8000000000000006bf1f9b4e7fffffffffffffc1fe8d42568000000000000029f30f6a69 <|
  consChunk 288 0x800000000000002968ff31428000000000000011471395e98000000000000024d00d732a <|
  consChunk 288 0x8000000008e0dcd6cd5276c880000000012cc02e97d71c6e800000000000000abae81c5f <|
  consChunk 288 0x8000000000da8887d7ff64e480000000019d8345d24105e380000000025e2d87cf54f082 <|
  consChunk 288 0x800000000015007fb786631080000000004e9e57c5b5530f8000000000a57e6a161ba748 <|
  consChunk 288 0x8000000000145d6fff0e244880000000001f8c09c9b8bba580000000003b4bfa66cd42f2 <|
  consChunk 288 0x8000000000054c589d99d01980000000000be0189ac394d0800000000005d453b260cd32 <|
  consChunk 288 0x80000000000673350b70dc6b800000000000b610e39f9ce2800000000008ae70365dd1d9 <|
  consChunk 288 0x800000000002efb84492cb03800000000002ccc1eaad2dd0800000000001eef0c9433b40 <|
  consChunk 288 0x8000000000005071cf58d0498000000000039ce61d65cb9c80000000000057bf31d912ff <|
  consChunk 288 0x800000000000002ec5d621fe8000000000006e9557eabb0780000000000196cd9a3eb1de <|
  0x80000000000159939f1fed9a800000000000de20857ed14f80000000000000004710fff3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6877` pass. -/
theorem node6877_first : firstCheck 6877 node6877 = true := by
  cega

/-- The fields `13` to `24` of the node `6877` pass. -/
theorem node6877_second : fieldsCheck 13 12 6877 node6877 = true := by
  cega

/-- The stored value of the node `6878`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6878 : ℕ :=
  consChunk 288 0x7ffffffffffffdd66c2148d47ffffffffffffad449e94ac080000000000000efe2e49ce9 <|
  consChunk 288 0x7ffffffffffffe7947c31b3a800000000000013928674ff1800000000000025cafa8690e <|
  consChunk 288 0x80000000000000dab2c7ed597fffffffffffff4832ab822480000000000000a404f6c2e0 <|
  consChunk 288 0x7fffffffffffff9747511da180000000000000746747b12e7fffffffffffff80ef39d72c <|
  consChunk 288 0x8000000000000061b92c99fa800000000000004385a7beaf7fffffffffffffd845fb15ab <|
  consChunk 288 0x7ffffffffffffffe2917faab7fffffffffffffbef9350abd800000000000000df915d5e5 <|
  consChunk 288 0x80000000000000067bd366ed7fffffffffffffc18551e5ff800000000000002a74aa6447 <|
  consChunk 288 0x8000000000000029b544a2f08000000000000011bb3cc07780000000000000254d55709d <|
  consChunk 288 0x8000000008ffa14a920ba497800000000132eeca5a97f481800000000000000afb218fea <|
  consChunk 288 0x8000000000de0696ea1ef3998000000001a2d91caa723857800000000267ab996a9ecfed <|
  consChunk 288 0x8000000000153f8588353c8380000000004fefc05d4dce2c8000000000a795d73dcae173 <|
  consChunk 288 0x8000000000149a5250afb6f9800000000020124eaf76861b80000000003c0be9d2db3f8a <|
  consChunk 288 0x8000000000055f9efb2aaf0880000000000c1a55bd2621a8800000000005ee14dc3cf7e5 <|
  consChunk 288 0x8000000000068f24ee65bfb6800000000000bb4f8dcebd52800000000008c1fb55e8756e <|
  consChunk 288 0x800000000002f4d9b7c6f103800000000002d6bb49839cb5800000000001f97afe634dec <|
  consChunk 288 0x80000000000053240ae36349800000000003ada0abb48c448000000000005a3ed51cc530 <|
  consChunk 288 0x800000000000002fd08fd81880000000000071efa324614980000000000199fa67f9fe45 <|
  0x8000000000015b109229069b800000000000e02900823fb7800000000000000047497c2d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6878` pass. -/
theorem node6878_first : firstCheck 6878 node6878 = true := by
  cega

/-- The fields `13` to `24` of the node `6878` pass. -/
theorem node6878_second : fieldsCheck 13 12 6878 node6878 = true := by
  cega

/-- The stored value of the node `6879`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6879 : ℕ :=
  consChunk 288 0x7ffffffffffffdd20990b9e67ffffffffffffac5fe75c6ee80000000000000f15fc75959 <|
  consChunk 288 0x7ffffffffffffe74f9698dc8800000000000013b8e54d66580000000000002637c8edf17 <|
  consChunk 288 0x80000000000000dcd1ae20a57fffffffffffff45a006ec2b80000000000000a526bc0f97 <|
  consChunk 288 0x7fffffffffffff9549485919800000000000007509b4a7bb7fffffffffffff7f911e4ef8 <|
  consChunk 288 0x80000000000000627d6c19a48000000000000044617b9c4c7fffffffffffffd8274b299d <|
  consChunk 288 0x7ffffffffffffffdf2f232427fffffffffffffbe1473b707800000000000000e96972df6 <|
  consChunk 288 0x80000000000000063426f8a87fffffffffffffc10d877aae800000000000002af7a2a76f <|
  consChunk 288 0x800000000000002a0046cb6e80000000000000123267d31d8000000000000025cc71514e <|
  consChunk 288 0x80000000091eec0e5d53ea928000000001394657ab4a377d800000000000000b3d4d2b0b <|
  consChunk 288 0x8000000000e198e77ced95bf8000000001a84641892b41c58000000002715ea2ed5b4572 <|
  consChunk 288 0x8000000000157f6451ebb3e28000000000514944bd438c788000000000a9b6bd5ce26a46 <|
  consChunk 288 0x800000000014d884dfb3770e8000000000209bd65710032780000000003ccf93ff2f1378 <|
  consChunk 288 0x800000000005733452d3fbcf80000000000c5619830dde0480000000000608627670d22d <|
  consChunk 288 0x800000000006abb277329e54800000000000c0b5e8eb9035800000000008d5e119e4df53 <|
  consChunk 288 0x800000000002fa11225df981800000000002e0dae332caa9800000000002044d896d9d2e <|
  consChunk 288 0x80000000000055ec3ed66bfd800000000003bebad687ae848000000000005cd9f57eb45e <|
  consChunk 288 0x8000000000000030e216496080000000000075626ea75a4b8000000000019d30b6a087eb <|
  0x8000000000015c90fdb9fa87800000000000e238bd328092800000000000000047822b03

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6879` pass. -/
theorem node6879_first : firstCheck 6879 node6879 = true := by
  cega

/-- The fields `13` to `24` of the node `6879` pass. -/
theorem node6879_second : fieldsCheck 13 12 6879 node6879 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
