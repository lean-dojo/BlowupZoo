/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0349
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2888` to `2895` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2888` to `2895`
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

* `node2888` to `node2895`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2888_first`, `_second` to `node2895_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2888`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2888 : ℕ :=
  consChunk 288 0x7ffffffffffffd95b99aab517ffffffffffff9849777ecef8000000000000153b8899d32 <|
  consChunk 288 0x7ffffffffffffe0db8a1f8f7800000000000015844768b0680000000000003084703d3ae <|
  consChunk 288 0x8000000000000109a3503aa67ffffffffffffefa7307879280000000000000ac7e8e0593 <|
  consChunk 288 0x7fffffffffffff568cecfdb78000000000000078b96191fb7fffffffffffff634f365ef3 <|
  consChunk 288 0x800000000000006fe720dfa4800000000000005a80c60f177fffffffffffffde272557f4 <|
  consChunk 288 0x7ffffffffffffff47efda1ef7fffffffffffffa75992d30280000000000000261da3dd78 <|
  consChunk 288 0x7ffffffffffffff82b75dd787fffffffffffffba07b24f7a80000000000000385c332496 <|
  consChunk 288 0x800000000000002e11f618b380000000000000231be178f18000000000000032200fe701 <|
  consChunk 288 0x800000000c54bb3ff0d257b88000000006ab80e292fe50ef8000000000000014e3f79572 <|
  consChunk 288 0x800000000151fd828e7d853580000000023e32e4176fd6048000000003a887c13edc5b83 <|
  consChunk 288 0x80000000001ec01baf040557800000000079aa67478b62358000000000e6167cbb9e2ca3 <|
  consChunk 288 0x80000000001cb7316d9890b28000000000307f0d125f8fea800000000052c2a4433ffc2d <|
  consChunk 288 0x80000000000795a9d79a7dc28000000000136a4465c54ce2800000000008effdab87d1d1 <|
  consChunk 288 0x800000000009c72960a4cd5480000000000193bcb77b0f6e80000000000b67f598d09dc3 <|
  consChunk 288 0x800000000003b47952d2f57f800000000003f105c9ffb8788000000000034a38e0fe16c8 <|
  consChunk 288 0x800000000000c2939ce47eac8000000000059bf2ad3ee9a1800000000000ded047e91fa7 <|
  consChunk 288 0x800000000000005704438270800000000000f3805e267feb800000000002080534c63d7a <|
  0x8000000000017a4a2c3719988000000000010da15f3b2f04800000000000000056adb20c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2888` pass. -/
theorem node2888_first : firstCheck 2888 node2888 = true := by
  cega

/-- The fields `13` to `24` of the node `2888` pass. -/
theorem node2888_second : fieldsCheck 13 12 2888 node2888 = true := by
  cega

/-- The stored value of the node `2889`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2889 : ℕ :=
  consChunk 288 0x7ffffffffffffd95a9bcd2677ffffffffffff97827469f35800000000000015108e742fe <|
  consChunk 288 0x7ffffffffffffe09b50543c38000000000000157fa90a72b800000000000030ee889b9cb <|
  consChunk 288 0x800000000000010b0fb502177ffffffffffffef72317e6d980000000000000abfb5842f8 <|
  consChunk 288 0x7fffffffffffff534f92861e80000000000000782a838f067fffffffffffff624f9be675 <|
  consChunk 288 0x8000000000000070056813f0800000000000005b78f73dec7fffffffffffffdeafc24df0 <|
  consChunk 288 0x7ffffffffffffff4032422347fffffffffffffa65038b57380000000000000277f8c8b79 <|
  consChunk 288 0x7ffffffffffffff72bcb4b957fffffffffffffba1ad3f8498000000000000038fcdd62b5 <|
  consChunk 288 0x800000000000002e01c4caae80000000000000241352d1248000000000000032b9c386d5 <|
  consChunk 288 0x800000000c8490eda7bc70b38000000006c0355b0f530ef68000000000000015673c51cb <|
  consChunk 288 0x8000000001581474023e28578000000002464fea801ea9a68000000003b90d2508cf9421 <|
  consChunk 288 0x80000000001f1ae0820f4c7680000000007bf1d6342ef86b8000000000e94be494df40f6 <|
  consChunk 288 0x80000000001d253cdb6b6aa18000000000315d8f2ebc7cf4800000000053f36fe0a64e69 <|
  consChunk 288 0x800000000007b2a9f05762a7800000000013d098c05adead80000000000915c400a6b0d3 <|
  consChunk 288 0x800000000009f2c4a4d1448b8000000000019ffcaa4a3fea80000000000b88c4bea18d04 <|
  consChunk 288 0x800000000003bd3fde78d25d800000000003ffc098a9eddd8000000000035c4c9d06d942 <|
  consChunk 288 0x800000000000c91db9176738800000000005b669b088e051800000000000e7377abcd541 <|
  consChunk 288 0x800000000000005923ff475b800000000000faae563295bf8000000000020d61a9920462 <|
  0x8000000000017c465a54312a80000000000110a3dd86c0b5800000000000000057dcc7b5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2889` pass. -/
theorem node2889_first : firstCheck 2889 node2889 = true := by
  cega

/-- The fields `13` to `24` of the node `2889` pass. -/
theorem node2889_second : fieldsCheck 13 12 2889 node2889 = true := by
  cega

/-- The stored value of the node `2890`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2890 : ℕ :=
  consChunk 288 0x7ffffffffffffd95e87f8be87ffffffffffff96bf5c9a6dd800000000000014e0458a1a7 <|
  consChunk 288 0x7ffffffffffffe05bec5cb7e8000000000000157812b78cc8000000000000315797d125e <|
  consChunk 288 0x800000000000010c6cc44a947ffffffffffffef3cd26b09a80000000000000ab5d175501 <|
  consChunk 288 0x7fffffffffffff500169b828800000000000007786c8d89f7fffffffffffff6156ea6bd4 <|
  consChunk 288 0x80000000000000701711ee8a800000000000005c710411337fffffffffffffdf41668ca2 <|
  consChunk 288 0x7ffffffffffffff384be8f337fffffffffffffa545bac2ce8000000000000028ed155cc6 <|
  consChunk 288 0x7ffffffffffffff6202c01917fffffffffffffba3844cad980000000000000399e7413e9 <|
  consChunk 288 0x800000000000002deab004688000000000000025117d2c02800000000000003354ec2793 <|
  consChunk 288 0x800000000cb56a2da6ae02bc8000000006d55217b71117308000000000000015ee2f2707 <|
  consChunk 288 0x80000000015e53a8ec7b72a780000000024e972e7a5853f68000000003c9fd564b778c21 <|
  consChunk 288 0x80000000001f76cbbafb28fb80000000007e48ba290c179c8000000000ec92a89f85b3d9 <|
  consChunk 288 0x80000000001d96721f3f06bc80000000003241b3bddb55508000000000552b6ed5b48ab5 <|
  consChunk 288 0x800000000007d0318bc35f9080000000001439b2b7e5851f8000000000093c395e48f792 <|
  consChunk 288 0x80000000000a1f597bc3d8df800000000001ac9dc89b114480000000000baa7bee894c18 <|
  consChunk 288 0x800000000003c652395f88218000000000040ebdec77c3ad8000000000036ed81fdac47e <|
  consChunk 288 0x800000000000cfdd66863103800000000005d178a8034f6f800000000000effbeb922b80 <|
  consChunk 288 0x800000000000005b530ca0cf800000000001021001d1e91880000000000212e3838d4061 <|
  0x8000000000017e48a625d41280000000000113b3fb5491c7800000000000000059114a05

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2890` pass. -/
theorem node2890_first : firstCheck 2890 node2890 = true := by
  cega

/-- The fields `13` to `24` of the node `2890` pass. -/
theorem node2890_second : fieldsCheck 13 12 2890 node2890 = true := by
  cega

/-- The stored value of the node `2891`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2891 : ℕ :=
  consChunk 288 0x7ffffffffffffd967ad816eb7ffffffffffff960094b3feb800000000000014aa5e2e23a <|
  consChunk 288 0x7ffffffffffffe01d7d817ea8000000000000156d52e7d31800000000000031bf73a5dd5 <|
  consChunk 288 0x800000000000010db8f524de7ffffffffffffef071966ea380000000000000aaa1f18bd4 <|
  consChunk 288 0x7fffffffffffff4ca24fd8cc8000000000000076ccd7a8f17fffffffffffff60660fa9a4 <|
  consChunk 288 0x80000000000000701b2e93d7800000000000005d68c13ff57fffffffffffffdfdcb97b38 <|
  consChunk 288 0x7ffffffffffffff3039544c57fffffffffffffa43a58ede2800000000000002a66848252 <|
  consChunk 288 0x7ffffffffffffff50836560e7fffffffffffffba60ba619f800000000000003a40eac6b4 <|
  consChunk 288 0x800000000000002dcc4ee9a8800000000000002616a8bdee8000000000000033f16ee560 <|
  consChunk 288 0x800000000ce74c7da640d9828000000006ead91efda2e8a7800000000000001678d7b960 <|
  consChunk 288 0x800000000164bbcc803bdf5680000000025708f6898e140b8000000003db5a836e914652 <|
  consChunk 288 0x80000000001fd3d59fd4655f800000000080af3e2f261acc8000000000efeac74eaf78e9 <|
  consChunk 288 0x80000000001e0ad4037d36318000000000332b799378d32a8000000000566a9994e0eda2 <|
  consChunk 288 0x800000000007ee44aad34eff800000000014a595a4a431ac8000000000096358ad00c104 <|
  consChunk 288 0x80000000000a4ce818af2b5d800000000001b9a413a247ea80000000000bcd18462054c9 <|
  consChunk 288 0x800000000003cfafc7260aa68000000000041dffb2c53ceb80000000000381da8ebb91e1 <|
  consChunk 288 0x800000000000d6d4d9a238eb800000000005ed2029b11211800000000000f9226673e006 <|
  consChunk 288 0x800000000000005d91ea1d3780000000000109a6f24af762800000000002188bbb1ea558 <|
  0x800000000001805117641dbc80000000000116d203364af080000000000000005a4b5810

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2891` pass. -/
theorem node2891_first : firstCheck 2891 node2891 = true := by
  cega

/-- The fields `13` to `24` of the node `2891` pass. -/
theorem node2891_second : fieldsCheck 13 12 2891 node2891 = true := by
  cega

/-- The stored value of the node `2892`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2892 : ℕ :=
  consChunk 288 0x7ffffffffffffd976661971e7ffffffffffff95468db54348000000000000146e7ec8d96 <|
  consChunk 288 0x7ffffffffffffdfe02a16ab18000000000000155f301682780000000000003225e9782fa <|
  consChunk 288 0x800000000000010ef26260167ffffffffffffeed10ed5b2680000000000000a9c7abaa9e <|
  consChunk 288 0x7fffffffffffff493241d8ce8000000000000075fb109eb57fffffffffffff5f7e4376f1 <|
  consChunk 288 0x8000000000000070109c1b57800000000000005e600361ce7fffffffffffffe08295051c <|
  consChunk 288 0x7ffffffffffffff27f5274b97fffffffffffffa32e6badd4800000000000002bec115fd2 <|
  consChunk 288 0x7ffffffffffffff3e393bfb87fffffffffffffba950caba3800000000000003ae436d373 <|
  consChunk 288 0x800000000000002da62e9c558000000000000027232ffceb80000000000000348f20794d <|
  consChunk 288 0x800000000d1a3c4476e25df6800000000700cc0af11556538000000000000017073038e6 <|
  consChunk 288 0x80000000016b4d39d044ffc980000000025fa50c2c7e11ea8000000003ed264541b5d7b3 <|
  consChunk 288 0x80000000002031ef475e3ab280000000008325622f0bd8a58000000000f353f929a318f5 <|
  consChunk 288 0x80000000001e8257a1bfb52b8000000000341ac7950f63aa800000000057b0c5a6f869b1 <|
  consChunk 288 0x8000000000080ce7bb1f46c8800000000015143b37bdacbc8000000000098b183d632095 <|
  consChunk 288 0x80000000000a7b6d2d063801800000000001c71408e448fd80000000000bf0905f009e1c <|
  consChunk 288 0x800000000003d9557c6f8f908000000000042d88132db93c8000000000039550d73ceb34 <|
  consChunk 288 0x800000000000de06a87dd81d800000000006095f08ff825f80000000000102b03ce833aa <|
  consChunk 288 0x800000000000005fe11aec8b8000000000011174ee66c0568000000000021e5ae24cc295 <|
  0x800000000001825fc460c8c280000000000119fe3f493c6680000000000000005b8b11c2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2892` pass. -/
theorem node2892_first : firstCheck 2892 node2892 = true := by
  cega

/-- The fields `13` to `24` of the node `2892` pass. -/
theorem node2892_second : fieldsCheck 13 12 2892 node2892 = true := by
  cega

/-- The stored value of the node `2893`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2893 : ℕ :=
  consChunk 288 0x7ffffffffffffd98b12a977a7ffffffffffff9491c1c99ec8000000000000142c46dc21f <|
  consChunk 288 0x7ffffffffffffdfa41ce9ff28000000000000154d6b6e1d78000000000000328ac12a7f2 <|
  consChunk 288 0x800000000000011016ecc3dc7ffffffffffffee9abc97a9e80000000000000a8cbcdc7a3 <|
  consChunk 288 0x7fffffffffffff45b14ce5b980000000000000750fa6cb597fffffffffffff5ea0e904f8 <|
  consChunk 288 0x800000000000006ff61822f2800000000000005f569df42d7fffffffffffffe133f016fe <|
  consChunk 288 0x7ffffffffffffff1f790360c7fffffffffffffa2225a47ba800000000000002d7decc039 <|
  consChunk 288 0x7ffffffffffffff2b1f16f1a7fffffffffffffbad629d94c800000000000003b884ebdc3 <|
  consChunk 288 0x800000000000002d77d544628000000000000028377817ac80000000000000352dcbe0cb <|
  consChunk 288 0x800000000d4e3d91c6226b2a8000000007172c5dfdbd49888000000000000017992b5e94 <|
  consChunk 288 0x800000000172082f6a3d46928000000002686b06ebef454f8000000003ff6207b21cf417 <|
  consChunk 288 0x8000000000209106962e9289800000000085ab14e39807a18000000000f6cdda72e1f0f1 <|
  consChunk 288 0x80000000001efcecfdcb46de8000000000350f7a657627c4800000000058fdba7a23f712 <|
  consChunk 288 0x8000000000082c1f71d7eb73800000000015859905ab8a56800000000009b36c2ae361e6 <|
  consChunk 288 0x80000000000aaae3e184f4f3800000000001d4f262f0133e80000000000c14d85625cc95 <|
  consChunk 288 0x800000000003e33f6f7a2d028000000000043d5958885a87800000000003a936e9446efd <|
  consChunk 288 0x800000000000e575a42fa066800000000006263351807df58000000000010cab1721710c <|
  consChunk 288 0x8000000000000062412710f4800000000001197be27b667180000000000224517703e786 <|
  0x8000000000018474d202043b8000000000011d390e2b78a380000000000000005cd097e3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2893` pass. -/
theorem node2893_first : firstCheck 2893 node2893 = true := by
  cega

/-- The fields `13` to `24` of the node `2893` pass. -/
theorem node2893_second : fieldsCheck 13 12 2893 node2893 = true := by
  cega

/-- The stored value of the node `2894`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2894 : ℕ :=
  consChunk 288 0x7ffffffffffffd9a6174b5a87ffffffffffff93e2b02e670800000000000013e352d27d9 <|
  consChunk 288 0x7ffffffffffffdf6981fd4d280000000000001537c4336cf800000000000032edc0dcba2 <|
  consChunk 288 0x80000000000001112466d1f67ffffffffffffee642d0a92080000000000000a7abd202fc <|
  consChunk 288 0x7fffffffffffff421f7b17d1800000000000007408bf02997fffffffffffff5dcf680f2e <|
  consChunk 288 0x800000000000006fca56956a80000000000000604c61f3dd7fffffffffffffe1f1c389eb <|
  consChunk 288 0x7ffffffffffffff16bea32d57fffffffffffffa1168e603b800000000000002f1c4b39d8 <|
  consChunk 288 0x7ffffffffffffff172f706e87fffffffffffffbb2506dce5800000000000003c2d2913fa <|
  consChunk 288 0x800000000000002d40c5a7d7800000000000002953e751258000000000000035cd3afc04 <|
  consChunk 288 0x800000000d835504b719deb680000000072dfbe51b04b92280000000000000182ebc272d <|
  consChunk 288 0x800000000178ed0cc4697e8d8000000002715aa5b66e7c018000000004120f85856c56e4 <|
  consChunk 288 0x800000000020f10b03a0cdd58000000000884052f2383e238000000000fa581c8bb48c47 <|
  consChunk 288 0x80000000001f7a891c178db98000000000360974d3eb7d1180000000005a514a033ed071 <|
  consChunk 288 0x8000000000084bf09e5ac8da800000000015f9a734403561800000000009dc4941cc7d64 <|
  consChunk 288 0x80000000000adb48374d3ecc800000000001e343d2e3f39280000000000c39e683e2e502 <|
  consChunk 288 0x800000000003ed6aab8a7e658000000000044d75d4b877cb800000000003bd8933028d02 <|
  consChunk 288 0x800000000000ed24a88375ca800000000006439b7605ad228000000000011718bdef4726 <|
  consChunk 288 0x8000000000000064b29b91a980000000000121bdc94ec9078000000000022a704125c08f <|
  0x80000000000186905324e4c98000000000012082c1de6ee980000000000000005e1c0c1e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2894` pass. -/
theorem node2894_first : firstCheck 2894 node2894 = true := by
  cega

/-- The fields `13` to `24` of the node `2894` pass. -/
theorem node2894_second : fieldsCheck 13 12 2894 node2894 = true := by
  cega

/-- The stored value of the node `2895`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2895 : ℕ :=
  consChunk 288 0x7ffffffffffffd9c7d74b5067ffffffffffff9339d9194c8800000000000013933fc1b80 <|
  consChunk 288 0x7ffffffffffffdf308343cd38000000000000151dfb301a48000000000000334eb0a0e4c <|
  consChunk 288 0x800000000000011218c090197ffffffffffffee2d6a00dce80000000000000a66552ef9e <|
  consChunk 288 0x7fffffffffffff3e7cc060ee8000000000000072e48fa0007fffffffffffff5d0b065d2b <|
  consChunk 288 0x800000000000006f8c18afc88000000000000061411c4dda7fffffffffffffe2bcef4ed0 <|
  consChunk 288 0x7ffffffffffffff0dc0f31a67fffffffffffffa00b67829a8000000000000030c76f8eb2 <|
  consChunk 288 0x7ffffffffffffff0263d67187fffffffffffffbb828fe1e5800000000000003cd2bb043e <|
  consChunk 288 0x800000000000002d00828065800000000000002a78db4d7780000000000000366d3f4b97 <|
  consChunk 288 0x800000000db988a87d1fac4d8000000007453d127c8ec7fa8000000000000018c7dda02f <|
  consChunk 288 0x80000000017ffc8c62e9e45480000000027a742364bac7cd800000000425313cc1970b18 <|
  consChunk 288 0x80000000002151f220106a3b80000000008ae5448315ccae8000000000fdf2b47a1b64a6 <|
  consChunk 288 0x80000000001ffb2f68dfbea980000000003708af89173ba380000000005bab67e6c2fd12 <|
  consChunk 288 0x8000000000086c5ffe8ceb5c8000000000167066de0c0ea380000000000a05a7c8cd4fbd <|
  consChunk 288 0x80000000000b0c994e90b32c800000000001f20cc24acacf80000000000c5fb7e0afa646 <|
  consChunk 288 0x800000000003f7d6e2ea0e668000000000045ddfc58897b6800000000003d2460d477d4d <|
  consChunk 288 0x800000000000f5166c4ad6c580000000000661977333603980000000000121fee99dc27e <|
  consChunk 288 0x8000000000000067360ab0168000000000012a3c9284841380000000000230b8a87d4862 <|
  0x80000000000188b2709671d580000000000123dbc408b33680000000000000005f6d910c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2895` pass. -/
theorem node2895_first : firstCheck 2895 node2895 = true := by
  cega

/-- The fields `13` to `24` of the node `2895` pass. -/
theorem node2895_second : fieldsCheck 13 12 2895 node2895 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
