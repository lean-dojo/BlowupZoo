/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0623
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5080` to `5087` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5080` to `5087`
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

* `node5080` to `node5087`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5080_first`, `_second` to `node5087_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5080`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5080 : ℕ :=
  consChunk 288 0x8000000000000450ca93c212800000000000119e57e37e1e7fffffffffffecf3617a849f <|
  consChunk 288 0x80000000000002293dffd1ac7ffffffffffffb7b1215de1d7ffffffffffffb7ee1558659 <|
  consChunk 288 0x7ffffffffffffeca64fa164980000000000000f0753854877ffffffffffffd1527e69724 <|
  consChunk 288 0x80000000000000acaddfb2407fffffffffffffa520a1784980000000000002073f513db5 <|
  consChunk 288 0x7fffffffffffffe2cdb64eb77fffffffffffff6209f70b3a80000000000001524a129bf1 <|
  consChunk 288 0x7fffffffffffff6efe4121a280000000000000e458381f5e8000000000000015a42c297f <|
  consChunk 288 0x7fffffffffffffff68b2733f80000000000000089f8845107fffffffffffff920acd1b28 <|
  consChunk 288 0x7fffffffffffffe44b8a22167ffffffffffffff86de73dc37fffffffffffff4f55b4ed66 <|
  consChunk 288 0x80000000003bcb7d968a3819800000000571c3914a960c33800000000000001f381b5380 <|
  consChunk 288 0x80000000000e93eb0159db9d8000000000053c9d2a2f1fba80000000001faa9d056c5213 <|
  consChunk 288 0x800000000003f5a5fb06c6f380000000000bff2137fccc0e8000000000028ed120127444 <|
  consChunk 288 0x800000000001f28c9293b6058000000000056cbb192ec0e5800000000001053d39381571 <|
  consChunk 288 0x80000000000039666b22f1e2800000000005420bd9bd20238000000000018339fe1e6225 <|
  consChunk 288 0x800000000000f2b1d4a5a5e48000000000007793bb81087c80000000000293d7f0420a46 <|
  consChunk 288 0x800000000001b3ec982d6e508000000000002b7b9dfe761a8000000000026b96b1fa9b38 <|
  consChunk 288 0x800000000000922f7c85b8a5800000000001267047eae4a68000000000003e7364a1a48f <|
  consChunk 288 0x80000000000001fbb406f6f380000000000117f11f5ff44b8000000000008095b521d5a7 <|
  0x8000000000011d8ab8d197f1800000000001228bc2f447208000000000000000eed6ee96

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5080` pass. -/
theorem node5080_first : firstCheck 5080 node5080 = true := by
  cega

/-- The fields `13` to `24` of the node `5080` pass. -/
theorem node5080_second : fieldsCheck 13 12 5080 node5080 = true := by
  cega

/-- The stored value of the node `5081`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5081 : ℕ :=
  consChunk 288 0x800000000000042ddc9f8811800000000000110dd2f702ec7fffffffffffed800db9da2b <|
  consChunk 288 0x800000000000021752d5f7da7ffffffffffffb9f9314e1857ffffffffffffba3bd48505f <|
  consChunk 288 0x7ffffffffffffed4b1e615ae80000000000000e8b0286ec67ffffffffffffd2c7ed0b03e <|
  consChunk 288 0x80000000000000a838d5d0fa7fffffffffffffa944848a5080000000000001f76fde15d1 <|
  consChunk 288 0x7fffffffffffffe505f369957fffffffffffff66c8a88d7b80000000000001481acac99a <|
  consChunk 288 0x7fffffffffffff73311bac2980000000000000de06732f508000000000000014646bcdd6 <|
  consChunk 288 0x80000000000000003e731a51800000000000000726560f687fffffffffffff955c42d484 <|
  consChunk 288 0x7fffffffffffffe619d802537ffffffffffffff8512efc297fffffffffffff53f9b36aaa <|
  consChunk 288 0x80000000003b8d047b91b45580000000056a46b79722b8a5800000000000001ea43a243f <|
  consChunk 288 0x80000000000e0509eb60ff9280000000000527a1e96bcbd380000000001e6ef1451d4501 <|
  consChunk 288 0x800000000003d5894dfc908f80000000000b900afc59cb678000000000027c44d47496c8 <|
  consChunk 288 0x800000000001e47ec4dab9dd8000000000053d80c265d73d800000000000fd99827867de <|
  consChunk 288 0x80000000000038135c2593e3800000000005129dfd8c44d680000000000175071fc4c7b0 <|
  consChunk 288 0x800000000000eed8141a91b08000000000007141708928248000000000028393122a610e <|
  consChunk 288 0x800000000001abe10a7299e08000000000002a71fb63f4978000000000025639e1d01de3 <|
  consChunk 288 0x8000000000008a2dcc8ee8c38000000000012171fec2d19c8000000000003c731afe7355 <|
  consChunk 288 0x80000000000001ebc697f00b8000000000010d59a228b6508000000000007f6ce8d9b9ed <|
  0x8000000000011f5dc225f4708000000000011f8b2d0b36a78000000000000000ea77a862

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5081` pass. -/
theorem node5081_first : firstCheck 5081 node5081 = true := by
  cega

/-- The fields `13` to `24` of the node `5081` pass. -/
theorem node5081_second : fieldsCheck 13 12 5081 node5081 = true := by
  cega

/-- The stored value of the node `5082`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5082 : ℕ :=
  consChunk 288 0x800000000000040c3961eda38000000000001082ae7923507fffffffffffee07d7ff2bdb <|
  consChunk 288 0x800000000000020617676bc07ffffffffffffbc2bc4d71dd7ffffffffffffbc737d45dfe <|
  consChunk 288 0x7ffffffffffffede96ba99f580000000000000e13a77727d7ffffffffffffd42fdcdbcd6 <|
  consChunk 288 0x80000000000000a3e7fc5e397fffffffffffffad33cedabe80000000000001e82f4175a2 <|
  consChunk 288 0x7fffffffffffffe71a5f218b7fffffffffffff6b5c8ab8b5800000000000013e43bb6d87 <|
  consChunk 288 0x7fffffffffffff7743a6a2ab80000000000000d7e8ae9f60800000000000001332b7169e <|
  consChunk 288 0x8000000000000001062721e68000000000000005c912605e7fffffffffffff989088c932 <|
  consChunk 288 0x7fffffffffffffe7cd40c4c47ffffffffffffff836be95367fffffffffffff587ba87d4e <|
  consChunk 288 0x80000000003b4d2855e98741800000000562c7a5555ea468800000000000001e1063e4d8 <|
  consChunk 288 0x80000000000d7c4e144867d280000000000513912a2b4fc480000000001d40eadea493c5 <|
  consChunk 288 0x800000000003b6ab4dc2b2e080000000000b257f7061c88e8000000000026aadb3c36158 <|
  consChunk 288 0x800000000001d6d85aa0d42d8000000000050ff901286211800000000000f658fd9b88f6 <|
  consChunk 288 0x80000000000036c66ad29685800000000004e4fc5ede5b8d800000000001676549290256 <|
  consChunk 288 0x800000000000eaf7851160a78000000000006b4913148c6780000000000273a5a9c5cd01 <|
  consChunk 288 0x800000000001a3d85e08eec6800000000000296f1373ee178000000000024197eeefd442 <|
  consChunk 288 0x800000000000829a27a23c6a8000000000011c6d78bf03798000000000003a9527679873 <|
  consChunk 288 0x80000000000001dc6e154b828000000000010327b31da0a58000000000007e2ff4ab1668 <|
  0x8000000000011ee074f081328000000000011c9966c4ea2b8000000000000000e63342b7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5082` pass. -/
theorem node5082_first : firstCheck 5082 node5082 = true := by
  cega

/-- The fields `13` to `24` of the node `5082` pass. -/
theorem node5082_second : fieldsCheck 13 12 5082 node5082 = true := by
  cega

/-- The stored value of the node `5083`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5083 : ℕ :=
  consChunk 288 0x80000000000003ebd453acec8000000000000ffcb18e30857fffffffffffee8af1a1041d <|
  consChunk 288 0x80000000000001f58528dda37ffffffffffffbe49afcba3e7ffffffffffffbe95ecdf50b <|
  consChunk 288 0x7ffffffffffffee8172afab280000000000000da10e2f2f77ffffffffffffd58acc81ba0 <|
  consChunk 288 0x800000000000009fba3bb3067fffffffffffffb0f072ce2980000000000001d9787f6a45 <|
  consChunk 288 0x7fffffffffffffe90c82246f7fffffffffffff6fc7692ff38000000000000134c219050b <|
  consChunk 288 0x7fffffffffffff7b3686956780000000000000d1fd318a4a80000000000000120e4be572 <|
  consChunk 288 0x8000000000000001c0b7cd818000000000000004866486687fffffffffffff9ba8cce42a <|
  consChunk 288 0x7fffffffffffffe967298df07ffffffffffffff81ebfe36f7fffffffffffff5cdc7d0117 <|
  consChunk 288 0x80000000003b0bc1e196a2e380000000055b47cbe547f4a3800000000000001d7ca648df <|
  consChunk 288 0x80000000000cf92a93a902a8800000000005005932e0795c80000000001c1f6b707220bf <|
  consChunk 288 0x80000000000399016b568f6e80000000000abf19a6fa1e0b8000000000025a0368cadd4f <|
  consChunk 288 0x800000000001c9a260794f95800000000004e3f870b1a001800000000000ef7c54e5c653 <|
  consChunk 288 0x800000000000357fb36654ed800000000004b90430bb2d948000000000015a49be7f8f07 <|
  consChunk 288 0x800000000000e70e4503b33a80000000000065a54cb8421f8000000000026416a0cb25b8 <|
  consChunk 288 0x8000000000019bd8a6966d658000000000002872cc67e6f18000000000022da4b95b4ef8 <|
  consChunk 288 0x8000000000007b6e59f6ede7800000000001176279deb29d80000000000038d6273e07b5 <|
  consChunk 288 0x80000000000001cda4425514800000000000f957a6f557818000000000007ce0e16e03ab <|
  0x8000000000011e4c8593b1bc80000000000119b60ddae8d08000000000000000e208f061

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5083` pass. -/
theorem node5083_first : firstCheck 5083 node5083 = true := by
  cega

/-- The fields `13` to `24` of the node `5083` pass. -/
theorem node5083_second : fieldsCheck 13 12 5083 node5083 = true := by
  cega

/-- The stored value of the node `5084`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5084 : ℕ :=
  consChunk 288 0x80000000000003cca0a4057b8000000000000f7ba56e395b7fffffffffffef098aa011c4 <|
  consChunk 288 0x80000000000001e59547314a7ffffffffffffc053c6e21b57ffffffffffffc0a3ffd0829 <|
  consChunk 288 0x7ffffffffffffef13745554f80000000000000d3302512cc7ffffffffffffd6d93d14648 <|
  consChunk 288 0x800000000000009bae4bed8f7fffffffffffffb47cabce6980000000000001cb466f6636 <|
  consChunk 288 0x7fffffffffffffeade11f1cf7fffffffffffff740af7db76800000000000012b92f024d9 <|
  consChunk 288 0x7fffffffffffff7f0a8d884080000000000000cc422e44428000000000000010f69375cd <|
  consChunk 288 0x80000000000000026ee3d1e280000000000000035ce07e0d7fffffffffffff9ea62dddb9 <|
  consChunk 288 0x7fffffffffffffeae8ea6f6d7ffffffffffffff8093cc8217fffffffffffff611d30123b <|
  consChunk 288 0x80000000003ac8ae7dcf3e3f800000000553c848e6e8100b800000000000001ce91d98ed <|
  consChunk 288 0x80000000000c7b2d8c7f7927800000000004ede48aecd68980000000001b0986a1371856 <|
  consChunk 288 0x8000000000037c7fa31b44fa80000000000a5c88967643ec8000000000024a3914226f90 <|
  consChunk 288 0x800000000001bce10f28f9f3800000000004b95dce798f31800000000000e900e64feb71 <|
  consChunk 288 0x800000000000343f4af94f178000000000048e994b486d1a8000000000014dab2923e3e4 <|
  consChunk 288 0x800000000000e31b81abacbe80000000000060511357eb7180000000000254e986791aad <|
  consChunk 288 0x80000000000193e63bdce001800000000000277d0649421b8000000000021a567b0acda5 <|
  consChunk 288 0x80000000000074a4af610ebc80000000000112516b3a168c80000000000037331f7ac526 <|
  consChunk 288 0x80000000000001bf632ddffd800000000000efe5db5a447e8000000000007b817372c055 <|
  0x8000000000011db8a522ad3180000000000116e0b826d78b8000000000000000ddf7eb7c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5084` pass. -/
theorem node5084_first : firstCheck 5084 node5084 = true := by
  cega

/-- The fields `13` to `24` of the node `5084` pass. -/
theorem node5084_second : fieldsCheck 13 12 5084 node5084 = true := by
  cega

/-- The stored value of the node `5085`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5085 : ℕ :=
  consChunk 288 0x80000000000003ae91261f648000000000000eff552235847fffffffffffef83d1c74d5c <|
  consChunk 288 0x80000000000001d64095a5df7ffffffffffffc24ae12201c7ffffffffffffc29e93b3435 <|
  consChunk 288 0x7ffffffffffffef9fb7dcf7c80000000000000cc94eb0e057ffffffffffffd81bb3606a2 <|
  consChunk 288 0x8000000000000097c2b174317fffffffffffffb7db07559080000000000001bd93ab115e <|
  consChunk 288 0x7fffffffffffffec90f95e2a7fffffffffffff7828d30ccb8000000000000122b31a707c <|
  consChunk 288 0x7fffffffffffff82c0bf03e880000000000000c6b5beadda800000000000000feb238cab <|
  consChunk 288 0x8000000000000003113e005480000000000000024aff200e7fffffffffffffa189baae05 <|
  consChunk 288 0x7fffffffffffffec53d1436f7ffffffffffffff7f61e2a377fffffffffffff653ed8c559 <|
  consChunk 288 0x80000000003a83d7730cdb4a80000000054c49ccb4a5fc04800000000000001c55f8df9d <|
  consChunk 288 0x80000000000c0205ce4f26fc800000000004dc1b7473fd9b800000000019fe8c320285d8 <|
  consChunk 288 0x80000000000361180b00ce11800000000009fd9337529ae08000000000023b3d522b33e5 <|
  consChunk 288 0x800000000001b092a4e9f0968000000000049014b0b72c6d800000000000e2e074cdea13 <|
  consChunk 288 0x800000000000330538b1cf0780000000000465a78a87308b80000000000141821c276f88 <|
  consChunk 288 0x800000000000df1fe670540e8000000000005b47ab0c12da800000000002461dc0e8a20a <|
  consChunk 288 0x8000000000018c03530ec75b800000000000268d96f64e7080000000000207a6496e9874 <|
  consChunk 288 0x8000000000006e37ebc324b28000000000010d3b9c5306d080000000000035a98f6aca21 <|
  consChunk 288 0x80000000000001b1a52e4eb5800000000000e6cea12209088000000000007a131a61b0e2 <|
  0x8000000000011d24b88c7a5f8000000000011418e0c411e68000000000000000d9ff7525

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5085` pass. -/
theorem node5085_first : firstCheck 5085 node5085 = true := by
  cega

/-- The fields `13` to `24` of the node `5085` pass. -/
theorem node5085_second : fieldsCheck 13 12 5085 node5085 = true := by
  cega

/-- The stored value of the node `5086`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5086 : ℕ :=
  consChunk 288 0x80000000000003919872683c8000000000000e878d6dfd687fffffffffffeff9f49657eb <|
  consChunk 288 0x80000000000001c77fa1861b7ffffffffffffc42fd6accef7ffffffffffffc4868691387 <|
  consChunk 288 0x7fffffffffffff02689920b180000000000000c63bd811367ffffffffffffd952b711f24 <|
  consChunk 288 0x8000000000000093f5c81c1a7fffffffffffffbb0e55f3a480000000000001b05a97c50b <|
  consChunk 288 0x7fffffffffffffee275026237fffffffffffff7c2280572b800000000000011a1f459670 <|
  consChunk 288 0x7fffffffffffff865a4826c980000000000000c155ea3c09800000000000000eebb750d0 <|
  consChunk 288 0x8000000000000003a833518480000000000000014f20e8d07fffffffffffffa45472b986 <|
  consChunk 288 0x7fffffffffffffeda9229ed27ffffffffffffff7e5319ce37fffffffffffff6942a0ca4d <|
  consChunk 288 0x80000000003a3d379895a967800000000544cc95866c66b9800000000000001bc3794924 <|
  consChunk 288 0x80000000000b8d828a84e761800000000004cae643c4fada800000000018fe079ab1c59a <|
  consChunk 288 0x80000000000346bafbb977ea800000000009a2182f4bcc7e8000000000022cfb7d05ce34 <|
  consChunk 288 0x800000000001a4af8e9bd35680000000000468159e7f697d800000000000dd11b66930b1 <|
  consChunk 288 0x80000000000031d17238f53b8000000000043e22ad65ff8680000000000135c9444b6e34 <|
  consChunk 288 0x800000000000db1db13bc1378000000000005684a9fe163c80000000000237aea69bfd33 <|
  consChunk 288 0x8000000000018430086e16f580000000000025a448f5757a800000000001f5900a89ae77 <|
  consChunk 288 0x80000000000068233d186a1f80000000000108234b789ae7800000000000343773937596 <|
  consChunk 288 0x80000000000001a464ddd4ab800000000000de0e36f085848000000000007896f0417095 <|
  0x8000000000011c90bc9df140800000000001115e2124d2a58000000000000000d61ed534

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5086` pass. -/
theorem node5086_first : firstCheck 5086 node5086 = true := by
  cega

/-- The fields `13` to `24` of the node `5086` pass. -/
theorem node5086_second : fieldsCheck 13 12 5086 node5086 = true := by
  cega

/-- The stored value of the node `5087`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5087 : ℕ :=
  consChunk 288 0x8000000000000375a9328ac88000000000000e141ce452f57ffffffffffff06c1f017256 <|
  consChunk 288 0x80000000000001b94ae5d3407ffffffffffffc6037d4873b7ffffffffffffc65cb3f617b <|
  consChunk 288 0x7fffffffffffff0a837bf33680000000000000c0219316097ffffffffffffda7ed00a040 <|
  consChunk 288 0x800000000000009045da22e57fffffffffffffbe19882a0780000000000001a39587c1bc <|
  consChunk 288 0x7fffffffffffffefa343df817fffffffffffff7ff970236f8000000000000111d40a5733 <|
  consChunk 288 0x7fffffffffffff89d86d971380000000000000bc20b40f05800000000000000df8216e01 <|
  consChunk 288 0x8000000000000004341700608000000000000000679a665a7fffffffffffffa70746cb6a <|
  consChunk 288 0x7fffffffffffffeeea18dbc67ffffffffffffff7d63469237fffffffffffff6d29b95122 <|
  consChunk 288 0x800000000039f4ddb32e4ca780000000053d5080ce1af580800000000000001b31ecec0f <|
  consChunk 288 0x80000000000b1d8d4e69bfd3800000000004ba2fe53b9bd080000000001807b574fed352 <|
  consChunk 288 0x8000000000032d57c217b3238000000000094a0935d3e4038000000000021f5dc42ca581 <|
  consChunk 288 0x800000000001992bcab292498000000000044163987f2150800000000000d7898ee09b69 <|
  consChunk 288 0x80000000000030a3dc15af808000000000041804c5492c688000000000012a7d36c28769 <|
  consChunk 288 0x800000000000d7186c35ae8f8000000000005203fa7b9b248000000000022994727c8ce4 <|
  consChunk 288 0x8000000000017c6ad433c1b780000000000024c0dd425513800000000001e411e3a687c2 <|
  consChunk 288 0x8000000000006262293ed80f800000000001030b751e11bd80000000000032db36c126de <|
  consChunk 288 0x80000000000001979d16ee82800000000000d5a0d410dc9d800000000000770dc7e8811f <|
  0x8000000000011bfcc3d4f06f8000000000010eb02c236ee88000000000000000d25559f2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5087` pass. -/
theorem node5087_first : firstCheck 5087 node5087 = true := by
  cega

/-- The fields `13` to `24` of the node `5087` pass. -/
theorem node5087_second : fieldsCheck 13 12 5087 node5087 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
