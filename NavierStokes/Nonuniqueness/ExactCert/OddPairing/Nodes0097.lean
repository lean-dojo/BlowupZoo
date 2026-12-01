/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0085
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `776` to `783` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `776` to `783`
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

* `node0776` to `node0783`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0776_first`, `_second` to `node0783_first`, `_second`: the two tests of a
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

/-- The stored value of the node `776`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0776 : ℕ :=
  consChunk 288 0x8000000000000488e85fa1968000000000001e334a7066207ffffffffffff4f19838a05a <|
  consChunk 288 0x8000000000000213f6d1584d7ffffffffffff6eda44a2f0c7ffffffffffffd6407bc55bb <|
  consChunk 288 0x7ffffffffffffbb41632bc3a800000000000025292ac45f97ffffffffffffe98f6d5e40d <|
  consChunk 288 0x80000000000001bf4bd59e347fffffffffffff6f4b5895c4800000000000007658435704 <|
  consChunk 288 0x800000000000005b61eb813c7fffffffffffff279de1d031800000000000023c2f8c722d <|
  consChunk 288 0x7fffffffffffff8477b4fe7a8000000000000092b9b6e203800000000000006a7c2eec3d <|
  consChunk 288 0x7fffffffffffffed86a1cc0f800000000000018caed2154c7fffffffffffff466f7018d4 <|
  consChunk 288 0x7ffffffffffffed0b165e85e7fffffffffffff5494d51329800000000000009922748a36 <|
  consChunk 288 0x8000000001d5aa74fa20c38e80000000045a49b7268b4bed7fffffffffffffd17215c626 <|
  consChunk 288 0x8000000000f473812de539448000000000b21a1d29cf929880000000000b3a38029cf2ec <|
  consChunk 288 0x800000000005facd14c31358800000000019514c7b439dfb80000000003b673a82134fb6 <|
  consChunk 288 0x800000000007861befc0b22b800000000030d39587e4655780000000004be8b98f68488c <|
  consChunk 288 0x800000000002413d4eded7898000000000130570db29147880000000002f5aa12daf14eb <|
  consChunk 288 0x80000000000e021e9e31c17880000000000ba749cfbd3a23800000000010dcfda729b886 <|
  consChunk 288 0x8000000000110884d8d1550e80000000000cf121215b1c6e800000000015cd4e2f7dc956 <|
  consChunk 288 0x80000000000a1e83e8851c0880000000001a047b7efbd3788000000000079e45ab5daef4 <|
  consChunk 288 0x800000000000027b44657f2f800000000007c847f4afc30a80000000000bcced141c5f26 <|
  0x800000000000d50ead12f257800000000000e4a5340531ec800000000000000125e63bc0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `776` pass. -/
theorem node0776_first : firstCheck 776 node0776 = true := by
  cega

/-- The fields `13` to `24` of the node `776` pass. -/
theorem node0776_second : fieldsCheck 13 12 776 node0776 = true := by
  cega

/-- The stored value of the node `777`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0777 : ℕ :=
  consChunk 288 0x80000000000004a0befb48f88000000000001ee47f8878557ffffffffffff45a3dce2927 <|
  consChunk 288 0x8000000000000223324a6ca17ffffffffffff6c8ac490ff47ffffffffffffd2deff2fdb7 <|
  consChunk 288 0x7ffffffffffffbaad14093a3800000000000026952ce228c7ffffffffffffe7b2c355209 <|
  consChunk 288 0x80000000000001c57fff1a857fffffffffffff5a23251916800000000000007dbe6595e4 <|
  consChunk 288 0x800000000000005d90a08e957fffffffffffff2235a03a06800000000000023d07281751 <|
  consChunk 288 0x7fffffffffffff7bfb454b3080000000000000a57a62af158000000000000067088821ca <|
  consChunk 288 0x7fffffffffffffe9514d211980000000000001872fe51da87fffffffffffff462c606f8e <|
  consChunk 288 0x7ffffffffffffec4ca040a687fffffffffffff560a705f438000000000000095094e795a <|
  consChunk 288 0x8000000001db50387872ecc680000000045ef4b664a417f47fffffffffffffccebbf329e <|
  consChunk 288 0x8000000000f68f610f3572e68000000000af7f88c717b4c080000000000bad92e2267e8a <|
  consChunk 288 0x800000000006281c7963f95a8000000000183430980829ba80000000003e8d3f25444662 <|
  consChunk 288 0x800000000006d3756b8a1cc98000000000329f2d81b0f45c80000000004aa9c20a61deb5 <|
  consChunk 288 0x800000000002495ff26a16ea8000000000125d4836d74c8c8000000000302f385f0c0920 <|
  consChunk 288 0x80000000000d19e254548e5e80000000000b618348e5a85f800000000011d380e7db41ed <|
  consChunk 288 0x80000000000fecc8e5d715cb80000000000d064d7bb6fc0c800000000016d518c94c4904 <|
  consChunk 288 0x80000000000a3a593cc4711480000000001a1e084f9fcd05800000000007fc037b21af64 <|
  consChunk 288 0x800000000000028d1156bf898000000000083791f38420c780000000000c816195ae8703 <|
  0x800000000000d5a04eea9ad8800000000000e89159d684b280000000000000012b8de655

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `777` pass. -/
theorem node0777_first : firstCheck 777 node0777 = true := by
  cega

/-- The fields `13` to `24` of the node `777` pass. -/
theorem node0777_second : fieldsCheck 13 12 777 node0777 = true := by
  cega

/-- The stored value of the node `778`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0778 : ℕ :=
  consChunk 288 0x80000000000004b98d4e57c28000000000001f9976d0bb857ffffffffffff3bda7583c66 <|
  consChunk 288 0x8000000000000233909b41217ffffffffffff6a37bc0f8617ffffffffffffcf625286841 <|
  consChunk 288 0x7ffffffffffffba1b40c1173800000000000028080a30b3b7ffffffffffffe5cd0a33a14 <|
  consChunk 288 0x80000000000001cb5406e7027fffffffffffff44cb8e893c80000000000000861d065d00 <|
  consChunk 288 0x800000000000005f0db6ccf37fffffffffffff1cc20f9e14800000000000023dd1f1efb7 <|
  consChunk 288 0x7fffffffffffff73ebcda0d080000000000000b89911fd1280000000000000635e8dac1a <|
  consChunk 288 0x7fffffffffffffe55a6f168a80000000000001816031d6887fffffffffffff4604560b99 <|
  consChunk 288 0x7ffffffffffffeb9641e38357fffffffffffff579b61788e800000000000009011e621f8 <|
  consChunk 288 0x8000000001e1026f2cf80d93800000000463aebac42c26897fffffffffffffc8b978ba96 <|
  consChunk 288 0x8000000000f897292d9a55028000000000acdd735821a52180000000000c2f11ea9425b5 <|
  consChunk 288 0x80000000000659e1ea66392c80000000001728a913e87478800000000041c9530b3a84b3 <|
  consChunk 288 0x800000000006384289f1846a8000000000346269139b61f880000000004953ba5b2a2244 <|
  consChunk 288 0x800000000002518d449ad03e800000000011b8f619099b85800000000030f809d6db659f <|
  consChunk 288 0x80000000000c3a6e69a2d43380000000000b1835b28f8d70800000000012c410f779103b <|
  consChunk 288 0x80000000000ed0f82f361ec880000000000d1b6658e4aebd800000000017e1ba5a2078b2 <|
  consChunk 288 0x80000000000a5966c5f6029780000000001a20fa6004213a8000000000085b137013effb <|
  consChunk 288 0x800000000000029f57cd0e42800000000008a6075fb3cab780000000000d38abae288c6d <|
  0x800000000000d631b44c5998800000000000ec8a6088f4cc80000000000000013142f4ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `778` pass. -/
theorem node0778_first : firstCheck 778 node0778 = true := by
  cega

/-- The fields `13` to `24` of the node `778` pass. -/
theorem node0778_second : fieldsCheck 13 12 778 node0778 = true := by
  cega

/-- The stored value of the node `779`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0779 : ℕ :=
  consChunk 288 0x80000000000004d35668c1cf80000000000020523518d3b57ffffffffffff31bb61d6216 <|
  consChunk 288 0x800000000000024519c10efe7ffffffffffff67e1ab221a27ffffffffffffcbca5807e7d <|
  consChunk 288 0x7ffffffffffffb98bf472fe280000000000002981a35be0f7ffffffffffffe3ded53b449 <|
  consChunk 288 0x80000000000001d0c2c332477fffffffffffff2f4ffcf137800000000000008f7862ebfc <|
  consChunk 288 0x800000000000005fd62adfb67fffffffffffff1743b8df46800000000000023e966b3371 <|
  consChunk 288 0x7fffffffffffff6c536d2ea680000000000000cc0e5c63ed800000000000005f83204875 <|
  consChunk 288 0x7fffffffffffffe1a594b26e800000000000017b493c956a7fffffffffffff45f7f53e75 <|
  consChunk 288 0x7ffffffffffffeae8926b2e07fffffffffffff593e1b4a4e800000000000008a3c07f0ce <|
  consChunk 288 0x8000000001e6c0350fa70e15800000000468787b8b4201107fffffffffffffc4dd758ed9 <|
  consChunk 288 0x8000000000fa89a1af2899dd8000000000aa347797932a6780000000000cbf040a8f1eb2 <|
  consChunk 288 0x800000000006901c72b4d6408000000000162fe76a9b64d98000000000451b1a5051b87f <|
  consChunk 288 0x800000000005b545226bbdaf8000000000361bc00ee3c0d2800000000047e72ca731948d <|
  consChunk 288 0x80000000000259bdd00fe5b08000000000111a0e5cb06db6800000000031b421cb23419f <|
  consChunk 288 0x80000000000b64a84476b49780000000000acbddf2c746b9800000000013ad26f47f0bca <|
  consChunk 288 0x80000000000db786c552a47080000000000d3067b780949c800000000018f183ebf72af8 <|
  consChunk 288 0x80000000000a7c795bcda62b80000000001a0cdae657e812800000000008bacb73967674 <|
  consChunk 288 0x80000000000002b21a4b403280000000000912f37232e22080000000000df0d1d3ce5775 <|
  0x800000000000d6c2ce720181800000000000f08fec8c1e60800000000000000137051063

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `779` pass. -/
theorem node0779_first : firstCheck 779 node0779 = true := by
  cega

/-- The fields `13` to `24` of the node `779` pass. -/
theorem node0779_second : fieldsCheck 13 12 779 node0779 = true := by
  cega

/-- The stored value of the node `780`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0780 : ℕ :=
  consChunk 288 0x80000000000004ee1fd7b7f7800000000000210ec0b51d3b7ffffffffffff27448872582 <|
  consChunk 288 0x8000000000000257d7b479137ffffffffffff6588f7401a87ffffffffffffc816d742689 <|
  consChunk 288 0x7ffffffffffffb8ff1cdd3d280000000000002b01e0b09f27ffffffffffffe1e8a8853fa <|
  consChunk 288 0x80000000000001d5c7f01d607fffffffffffff19bb3ef7478000000000000099d5ba27ea <|
  consChunk 288 0x800000000000005fe6c02c8d7fffffffffffff11bb269f65800000000000023f5c7cf705 <|
  consChunk 288 0x7fffffffffffff653b714d3380000000000000dfd2ef86e4800000000000005b7b3297ca <|
  consChunk 288 0x7fffffffffffffde36440c9f8000000000000174f5c284137fffffffffffff4607dfd818 <|
  consChunk 288 0x7ffffffffffffea441e327af7fffffffffffff5ae8e88d438000000000000083881c34a8 <|
  consChunk 288 0x8000000001ec891da653f6db80000000046d51e64e377fe47fffffffffffffc15909c349 <|
  consChunk 288 0x8000000000fc65dd74bab2388000000000a784edb03163ba80000000000d5db5a41a9dc4 <|
  consChunk 288 0x800000000006caccac8b9c608000000000154b09bed13feb800000000048820dd5630a03 <|
  consChunk 288 0x8000000000054b243a4c6ff8800000000037c9941ebd1b2f80000000004664d87f841643 <|
  consChunk 288 0x80000000000261e99e1a1f4380000000001082310bafb3e18000000000326298b7d56595 <|
  consChunk 288 0x80000000000a9965c65ffb0b80000000000a7cfea6a6f9ad8000000000148d3f608c4328 <|
  consChunk 288 0x80000000000ca2f1f4e12a2f80000000000d454dacfa8d2c80000000001a02b60427cb83 <|
  consChunk 288 0x80000000000aa455f0a4c634800000000019e1610380b36c8000000000091a7acfab912a <|
  consChunk 288 0x80000000000002c55b57ad268000000000097dafab4adf8180000000000ea7d1b9674973 <|
  0x800000000000d7538e33f527800000000000f4a1a323e59880000000000000013cd46cbc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `780` pass. -/
theorem node0780_first : firstCheck 780 node0780 = true := by
  cega

/-- The fields `13` to `24` of the node `780` pass. -/
theorem node0780_second : fieldsCheck 13 12 780 node0780 = true := by
  cega

/-- The stored value of the node `781`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0781 : ℕ :=
  consChunk 288 0x8000000000000509f2c9b0c980000000000021cf228d99b37ffffffffffff1c738ff98d0 <|
  consChunk 288 0x800000000000026bd7469fe57ffffffffffff632ddc5e1077ffffffffffffc4476dc6c6b <|
  consChunk 288 0x7ffffffffffffb8747e580e680000000000002c88b65c4a27ffffffffffffdfeaecfef9a <|
  consChunk 288 0x80000000000001da608b84e87fffffffffffff041703a53980000000000000a53be4cc15 <|
  consChunk 288 0x800000000000005f3babcbb57fffffffffffff0c28e6b6f880000000000002402de5abb0 <|
  consChunk 288 0x7fffffffffffff5eac00fbb180000000000000f3dfc8217480000000000000574b9d5548 <|
  consChunk 288 0x7fffffffffffffdb1019e244800000000000016e71f547c57fffffffffffff4634b58810 <|
  consChunk 288 0x7ffffffffffffe9a964a5f337fffffffffffff5c92198026800000000000007bf70b84ca <|
  consChunk 288 0x8000000001f25d41e7fb1ec18000000004723a0563256bbd7fffffffffffffbe2c82e106 <|
  consChunk 288 0x8000000000fe2b455f38f6c48000000000a4cee6fdb6a1ac80000000000e0b69d6a4d969 <|
  consChunk 288 0x80000000000709f61b7190068000000000147b1b680be3b080000000004bfd72ea174163 <|
  consChunk 288 0x800000000004fa6d0f671e658000000000396a2e87d90954800000000044cdb51a86736e <|
  consChunk 288 0x8000000000026a083b6096b480000000000ff307301db9518000000000330295a3ca4d68 <|
  consChunk 288 0x800000000009d96cce8de1b780000000000a2c1f1da71c3580000000001562db27ba81d5 <|
  consChunk 288 0x80000000000b95ba033093ab80000000000d5a1424f5bd4480000000001b1384f44886b1 <|
  consChunk 288 0x80000000000ad1b682ec1b3e8000000000199e732fe5a463800000000009796bac6eb3b1 <|
  consChunk 288 0x80000000000002d91d7bec15800000000009e5a6b142317780000000000f5ba5b28ec5d5 <|
  0x800000000000d7e3e4a6731e800000000000f8bf31639217800000000000000142afd4f1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `781` pass. -/
theorem node0781_first : firstCheck 781 node0781 = true := by
  cega

/-- The fields `13` to `24` of the node `781` pass. -/
theorem node0781_second : fieldsCheck 13 12 781 node0781 = true := by
  cega

/-- The stored value of the node `782`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0782 : ℕ :=
  consChunk 288 0x8000000000000526dc811d8b8000000000002293668a7da67ffffffffffff1145d8069b4 <|
  consChunk 288 0x8000000000000281287701777ffffffffffff60d066fa3077ffffffffffffc05b8931035 <|
  consChunk 288 0x7ffffffffffffb7ebaedc99380000000000002e1625c37177ffffffffffffdde5ebbc583 <|
  consChunk 288 0x80000000000001de8afbf11f7ffffffffffffeee6ba2e96380000000000000b1b38ad0da <|
  consChunk 288 0x800000000000005dd07927837fffffffffffff068d89ba2780000000000002411662c208 <|
  consChunk 288 0x7fffffffffffff58abf4203680000000000001082e4ac5348000000000000052f90f1d70 <|
  consChunk 288 0x7fffffffffffffd836cf69a88000000000000167cb8e880e7fffffffffffff467f1265b8 <|
  consChunk 288 0x7ffffffffffffe918d6c4efd7fffffffffffff5e3019c4c680000000000000738a387430 <|
  consChunk 288 0x8000000001f83d2f8ef36ce68000000004772f16232e77657fffffffffffffbb5711d313 <|
  consChunk 288 0x8000000000ffd990afa4457c8000000000a2123a42abfe9580000000000ec855c8ab9571 <|
  consChunk 288 0x8000000000074d9f92f2c329800000000013c118fb8179cb80000000004f8c5bac832ec6 <|
  consChunk 288 0x800000000004c3949a86803e80000000003afbc40c4601a080000000004322ebc6743e29 <|
  consChunk 288 0x8000000000027210c3610bee80000000000f6e3da5bff209800000000033934e8fae577c <|
  consChunk 288 0x800000000009257363b05baf800000000009d9cae4a21a738000000000162c82e225bd81 <|
  consChunk 288 0x80000000000a925ad86c75f280000000000d6eb69d37809280000000001c221c0508ded3 <|
  consChunk 288 0x80000000000b05477221c8c4800000000019442910a32e05800000000009d6e4d6fb396a <|
  consChunk 288 0x80000000000002ed6344953480000000000a4a56af8b89038000000000100a49dc89feb3 <|
  0x800000000000d873c3951395800000000000fce855932714800000000000000148a57553

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `782` pass. -/
theorem node0782_first : firstCheck 782 node0782 = true := by
  cega

/-- The fields `13` to `24` of the node `782` pass. -/
theorem node0782_second : fieldsCheck 13 12 782 node0782 = true := by
  cega

/-- The stored value of the node `783`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0783 : ℕ :=
  consChunk 288 0x8000000000000544edf875bc800000000000235b9b4184987ffffffffffff05b87f113b6 <|
  consChunk 288 0x8000000000000297de2bc2357ffffffffffff5e7078af8d07ffffffffffffbc526c20cac <|
  consChunk 288 0x7ffffffffffffb764194670e80000000000002faa3b8d6de7ffffffffffffdbd9d1e340a <|
  consChunk 288 0x80000000000001e246fa44007ffffffffffffed8c0425bcc80000000000000bf46e5f31c <|
  consChunk 288 0x800000000000005ba0322f937fffffffffffff00e9a04c0c8000000000000242238b9526 <|
  consChunk 288 0x7fffffffffffff5340dd8bfa800000000000011cb836f27c800000000000004e881c572b <|
  consChunk 288 0x7fffffffffffffd5ae244b56800000000000016111b4b94d7fffffffffffff46e78b9c30 <|
  consChunk 288 0x7ffffffffffffe892d665be97fffffffffffff5fb96ad9ff800000000000006a43924927 <|
  consChunk 288 0x8000000001fe29bd42a8fdff80000000047c2eca0ee8107e7fffffffffffffb8d6c99587 <|
  consChunk 288 0x80000000010170ac2b49a81680000000009f4e9d4dc337d680000000000f949f639a8ed5 <|
  consChunk 288 0x80000000000795d281ae4ab08000000000131df64c8d2ee18000000000532db0680de85c <|
  consChunk 288 0x800000000004a6f8a282347f80000000003c7c7e98f606e180000000004165cbfe9af8a7 <|
  consChunk 288 0x80000000000279f9f2280df180000000000ef57eb4a9e3c980000000003414072c1dbc6a <|
  consChunk 288 0x8000000000087e201b7fdb8a8000000000098691c9bcd8c3800000000016e8cc41fa3c8b <|
  consChunk 288 0x8000000000099b4423e3badb80000000000d832fed7825aa80000000001d2c9f575252e8 <|
  consChunk 288 0x80000000000b3fa51ef8a155800000000018d2cd8f37992680000000000a322bd4b86ca3 <|
  consChunk 288 0x80000000000003022f410b2680000000000aab5322c80526800000000010b1c10624e0a5 <|
  0x800000000000d9031dc05ff7800000000001011ce270c65780000000000000014ed2cecb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `783` pass. -/
theorem node0783_first : firstCheck 783 node0783 = true := by
  cega

/-- The fields `13` to `24` of the node `783` pass. -/
theorem node0783_second : fieldsCheck 13 12 783 node0783 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
