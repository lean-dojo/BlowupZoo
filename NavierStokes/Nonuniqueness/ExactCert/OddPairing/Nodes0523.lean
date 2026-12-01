/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0511
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4184` to `4191` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4184` to `4191`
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

* `node4184` to `node4191`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4184_first`, `_second` to `node4191_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4184`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4184 : ℕ :=
  consChunk 288 0x7ffffffffffffc84823d95047ffffffffffffc1212feeede80000000000003e9555ffd7a <|
  consChunk 288 0x7ffffffffffffe46bd592331800000000000022857eefdb080000000000002b7768afe48 <|
  consChunk 288 0x80000000000000f96e5283ef7fffffffffffff9548e22d4080000000000001443d81334b <|
  consChunk 288 0x7fffffffffffffbbbbdd4de0800000000000007f9502bf3d7fffffffffffff4ab10a3eba <|
  consChunk 288 0x800000000000005a070916ba800000000000005038f74a307fffffffffffffa16bb56d07 <|
  consChunk 288 0x800000000000001b779843b07fffffffffffffa46fde624d7fffffffffffffe72b34b340 <|
  consChunk 288 0x8000000000000011c50ca78c7fffffffffffffc66471e8b780000000000000428f9ff127 <|
  consChunk 288 0x800000000000002f18d9f9a98000000000000008afede8948000000000000040aba2db16 <|
  consChunk 288 0x800000060d0116a0e4e91f2680000005e67f448196a097117ffffffffffffffb55a494f0 <|
  consChunk 288 0x800000020e808a13654b1503800000031b0e0255f45c530980000004e4eee609cf018ff9 <|
  consChunk 288 0x800000001699e28c24f08b3680000000cbd2f2ff562fb4d78000000162c130290541de02 <|
  consChunk 288 0x800000002405a4b6ca9ca5fe8000000047b1fba652c25b828000000080444f04658b19b3 <|
  consChunk 288 0x80000000094345be28d353a58000000013b32b1a16905f91800000000b103243fd081a08 <|
  consChunk 288 0x800000000ebb12c27f18ea8680000000013e25341041ed7b800000001051f00288910334 <|
  consChunk 288 0x8000000006262e698b21962780000000083fec5983ba3e05800000000237fe63fc7f31a0 <|
  consChunk 288 0x800000000096d0c430bb632e8000000007b924b3a88a8c3e80000000011552357b5b1924 <|
  consChunk 288 0x800000000000000016c5e28580000000004cc96d87777ded8000000004608ff23ddfc777 <|
  0x800000000006404de7c7b89f8000000000063fd1226953ba800000000000000001b93f2f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4184` pass. -/
theorem node4184_first : firstCheck 4184 node4184 = true := by
  cega

/-- The fields `13` to `24` of the node `4184` pass. -/
theorem node4184_second : fieldsCheck 13 12 4184 node4184 = true := by
  cega

/-- The stored value of the node `4185`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4185 : ℕ :=
  consChunk 288 0x7ffffffffffffc85da1a0fc37ffffffffffffc12d31bea1b80000000000003e8ff5442cc <|
  consChunk 288 0x7ffffffffffffe48e184e07980000000000002264f34d6ab80000000000002b5b2a16dd6 <|
  consChunk 288 0x80000000000000f7b70a4fd57fffffffffffff95f8262428800000000000014248effba7 <|
  consChunk 288 0x7fffffffffffffbc34114639800000000000007ec0d8eb067fffffffffffff4c015845ad <|
  consChunk 288 0x8000000000000059c2a2da36800000000000005049c7813a7fffffffffffffa1df5fe377 <|
  consChunk 288 0x800000000000001b78ab8f637fffffffffffffa4a3b5fe327fffffffffffffe732c826c2 <|
  consChunk 288 0x8000000000000011854744de7fffffffffffffc678e70e9a80000000000000423c6d329a <|
  consChunk 288 0x800000000000002ebf5ad3cc8000000000000008762c01c280000000000000405f64b024 <|
  consChunk 288 0x8000000614f9646967fe4e4b80000005eef107246e2008027ffffffffffffffb7ee336c5 <|
  consChunk 288 0x800000020f8949cefa163f38800000031d9949e17d48c02880000004ea5840985f2e17f8 <|
  consChunk 288 0x8000000016935ecdbc1e575180000000cbb1c06ed4e286588000000162ff3d9a876227eb <|
  consChunk 288 0x8000000023efa934f88f2c7d8000000047839006adcac7dc80000000800a67b8991f6347 <|
  consChunk 288 0x800000000955e1c8413affc48000000013ab8f772f8d5961800000000b07e0cad0f14706 <|
  consChunk 288 0x800000000ec58ada599b0847800000000140fa143e7f9f1280000000105354d4d19eb43c <|
  consChunk 288 0x8000000006282c550fe9b494800000000844fcde3dd9e823800000000236959a8a3fd0c9 <|
  consChunk 288 0x800000000093f80ba8ce47d88000000007ba7459447ed62a80000000011357247d1715aa <|
  consChunk 288 0x800000000000000016ee1fb080000000004a9b35d58a4e1980000000045ebb4fa8f6baef <|
  0x80000000000646b051b9c1948000000000064633b6103164800000000000000001bbd747

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4185` pass. -/
theorem node4185_first : firstCheck 4185 node4185 = true := by
  cega

/-- The fields `13` to `24` of the node `4185` pass. -/
theorem node4185_second : fieldsCheck 13 12 4185 node4185 = true := by
  cega

/-- The stored value of the node `4186`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4186 : ℕ :=
  consChunk 288 0x7ffffffffffffc875c59631c7ffffffffffffc13c0ed483780000000000003e87d1656a6 <|
  consChunk 288 0x7ffffffffffffe4b1c494c2880000000000002242a26689c80000000000002b3cc154dcb <|
  consChunk 288 0x80000000000000f5f50ce8207fffffffffffff96ac74ba0b800000000000014044810e4b <|
  consChunk 288 0x7fffffffffffffbcad882de3800000000000007de97f93dd7fffffffffffff4d57d3e103 <|
  consChunk 288 0x80000000000000597c13bfcb8000000000000050562d8e1a7fffffffffffffa25495646d <|
  consChunk 288 0x800000000000001b79da247b7fffffffffffffa4dbc1a3f87fffffffffffffe73d4acb87 <|
  consChunk 288 0x8000000000000011443301297fffffffffffffc6903c9ae28000000000000041e4bf7db4 <|
  consChunk 288 0x800000000000002e624aa5b580000000000000083c6aa02d80000000000000400ea3aba3 <|
  consChunk 288 0x800000061cddf37dae117f6d80000005f7522fc8f3c585727ffffffffffffffba7787a1c <|
  consChunk 288 0x8000000210871ed5512c6468800000032015ba048af4dca580000004efae09716d1b39e8 <|
  consChunk 288 0x80000000168c7556f077da4580000000cb8cadbbfbd2a029800000016335d27c464b9d41 <|
  consChunk 288 0x8000000023d9d7e88073321a800000004754cdeeba351a02800000007fcec8f63620b65e <|
  consChunk 288 0x8000000009684683d3e5f2a08000000013a440071677f05f800000000affaf7cab11cc59 <|
  consChunk 288 0x800000000ecfea36fcabd433800000000143ad56e854239e800000001054ece75db1c9e6 <|
  consChunk 288 0x80000000062a2c5bd8b9d368800000000849b2655ef1a2958000000002353310f59d866a <|
  consChunk 288 0x8000000000910d1e126fb0e48000000007bb9746f380fbbb8000000001113488cb9ef5a8 <|
  consChunk 288 0x8000000000000000171621718000000000486f4505cc2c2980000000045cc47e84d81618 <|
  0x8000000000064d091114fe688000000000064c8ca1e9ba65800000000000000001be6de4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4186` pass. -/
theorem node4186_first : firstCheck 4186 node4186 = true := by
  cega

/-- The fields `13` to `24` of the node `4186` pass. -/
theorem node4186_second : fieldsCheck 13 12 4186 node4186 = true := by
  cega

/-- The stored value of the node `4187`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4187 : ℕ :=
  consChunk 288 0x7ffffffffffffc89092048457ffffffffffffc14dca837e280000000000003e7ce6bfcaa <|
  consChunk 288 0x7ffffffffffffe4d6d96468f8000000000000221e8c6090280000000000002b1c2d75a08 <|
  consChunk 288 0x80000000000000f42872e8987fffffffffffff9765c4d1d8800000000000013e304bf0a7 <|
  consChunk 288 0x7fffffffffffffbd2842ebd8800000000000007d0efb22017fffffffffffff4eb46bd3c2 <|
  consChunk 288 0x800000000000005933461dd380000000000000505e2400b27fffffffffffffa2cb616a29 <|
  consChunk 288 0x800000000000001b7b07949b7fffffffffffffa51812f7677fffffffffffffe74ab0da33 <|
  consChunk 288 0x800000000000001101e94db47fffffffffffffc6aa90251a8000000000000041889e5e89 <|
  consChunk 288 0x800000000000002e01b120b5800000000000000802c336d7800000000000003fb9573e7d <|
  consChunk 288 0x8000000624ae92ed0f4d058180000005ffa28d4ceca1cc097ffffffffffffffbcf52afcf <|
  consChunk 288 0x80000002117a0baad3ecb6e180000003228346bd31d9954880000004f4f01ed98936754e <|
  consChunk 288 0x80000000168527ddc351971c80000000cb63c7e1c3f26278800000016364fa1c75adc97f <|
  consChunk 288 0x8000000023c43369345b5f6c800000004725bc7a9925d7df800000007f917e71e6dabb43 <|
  consChunk 288 0x80000000097a73099596ee7c80000000139d3c66eccbae7a800000000af79ebd2288c2bb <|
  consChunk 288 0x800000000eda2f9824f904b38000000001463e71d192269b800000001056b6d93b71f24e <|
  consChunk 288 0x80000000062c2d8dc0cd1c8e80000000084e0d0728c54c75800000000233d60ab1c6f75c <|
  consChunk 288 0x80000000008e121a8298ae9e8000000007bc8ce63f4e11a280000000010eebd0d9e41a0a <|
  consChunk 288 0x8000000000000000173de6e8800000000046475e3bfcd16580000000045aab8e3764efcc <|
  0x8000000000065357cadbb14480000000000652db8af75249800000000000000001c102fd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4187` pass. -/
theorem node4187_first : firstCheck 4187 node4187 = true := by
  cega

/-- The fields `13` to `24` of the node `4187` pass. -/
theorem node4187_second : fieldsCheck 13 12 4187 node4187 = true := by
  cega

/-- The stored value of the node `4188`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4188 : ℕ :=
  consChunk 288 0x7ffffffffffffc8ae05b47307ffffffffffffc162646f57780000000000003e6f353a8b7 <|
  consChunk 288 0x7ffffffffffffe4fd5356f8e800000000000021f8b40b4e180000000000002af9708865a <|
  consChunk 288 0x80000000000000f25170fcab7fffffffffffff9824023d1f800000000000013c0c881c0e <|
  consChunk 288 0x7fffffffffffffbda437ae4e800000000000007c3161b1dc7fffffffffffff5016f7acb2 <|
  consChunk 288 0x8000000000000058e83109c0800000000000005061a82b557fffffffffffffa343c0fcfb <|
  consChunk 288 0x800000000000001b7c1f80467fffffffffffffa558b25c177fffffffffffffe75af183e3 <|
  consChunk 288 0x8000000000000010be80f5d67fffffffffffffc6c7f5ad9d80000000000000412814bd16 <|
  consChunk 288 0x800000000000002d9d9c0bd58000000000000007c94baa8a800000000000003f5f7ef82f <|
  consChunk 288 0x800000062c6aac943ffbb76e8000000607e1914d78a77b5b7ffffffffffffffbf66369f4 <|
  consChunk 288 0x800000021261e1836b5998a48000000324e1a311bb41a6d580000004fa1e04e2f9418c1a <|
  consChunk 288 0x80000000167d751fb24a946280000000cb370274e1ce7a0080000001638c9989be5c4e94 <|
  consChunk 288 0x8000000023aeb8a81fd36ccf8000000046f6579b16608197800000007f5281ae7b079f8d <|
  consChunk 288 0x80000000098c664852d7ef11800000001396816500edac0c800000000aefad287d15b353 <|
  consChunk 288 0x800000000ee458271afa9652800000000148ad8283b03f60800000001058af40af0d90c2 <|
  consChunk 288 0x80000000062e2e76a54331a68000000008520caddb87ac6a8000000002327e21b1f2390b <|
  consChunk 288 0x80000000008b099e797f14eb8000000007bd53c40ea82f4380000000010c7f0b9e9d0286 <|
  consChunk 288 0x800000000000000017656f3a800000000044257777ed916a80000000045870140698dcf9 <|
  0x800000000006599bcb50dff0800000000006591fbd7afca5800000000000000001c39689

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4188` pass. -/
theorem node4188_first : firstCheck 4188 node4188 = true := by
  cega

/-- The fields `13` to `24` of the node `4188` pass. -/
theorem node4188_second : fieldsCheck 13 12 4188 node4188 = true := by
  cega

/-- The stored value of the node `4189`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4189 : ℕ :=
  consChunk 288 0x7ffffffffffffc8ce1c1bca27ffffffffffffc179d8c12ae80000000000003e5ec013fab <|
  consChunk 288 0x7ffffffffffffe5252cbe7d6800000000000021d11ebfec380000000000002ad48f78778 <|
  consChunk 288 0x80000000000000f07056bc697fffffffffffff98e70e35278000000000000139d98b9c1e <|
  consChunk 288 0x7fffffffffffffbe2152430c800000000000007b50da74bd7fffffffffffff517f38a72b <|
  consChunk 288 0x80000000000000589ad7f0d1800000000000005060b9c80f7fffffffffffffa3bda32797 <|
  consChunk 288 0x800000000000001b7d15859b7fffffffffffffa59d9f64f67fffffffffffffe76e07148a <|
  consChunk 288 0x80000000000000107a0de7937fffffffffffffc6e877db878000000000000040c33077f2 <|
  consChunk 288 0x800000000000002d361ee2df8000000000000007901625a1800000000000003f012224ab <|
  consChunk 288 0x80000006341161acb971c2c980000006100e6a7843323c1a7ffffffffffffffc1c9f9f18 <|
  consChunk 288 0x80000002133e4e5aa75ba1e28000000327305386c200a62b80000004ff36feefea3dda22 <|
  consChunk 288 0x80000000167559c1256fcd7180000000cb063f0e63fe6ed88000000163ac7a9a2006d3bc <|
  consChunk 288 0x80000000239960bf75f4ee0d8000000046c69386a49584c8800000007f11bf6ab2b75117 <|
  consChunk 288 0x80000000099e1f06e6c8447880000000139009f87d1ad1b0800000000ae7d82c41d8c571 <|
  consChunk 288 0x800000000eee5fe8a8049cf780000000014afb247b14a8c080000000105ad15c2c6cb13d <|
  consChunk 288 0x8000000006302d4915fa0bcc800000000855b1198a0c91518000000002312b3f11b70b76 <|
  consChunk 288 0x800000000087f695725432268000000007bde9c85a66353b800000000109f0b62e3d5aae <|
  consChunk 288 0x8000000000000000178cb9888000000000420b9a20d0728e800000000456114647adaae0 <|
  0x8000000000065fd42bc2e2a78000000000065f5852c1f59b800000000000000001c62880

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4189` pass. -/
theorem node4189_first : firstCheck 4189 node4189 = true := by
  cega

/-- The fields `13` to `24` of the node `4189` pass. -/
theorem node4189_second : fieldsCheck 13 12 4189 node4189 = true := by
  cega

/-- The stored value of the node `4190`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4190 : ℕ :=
  consChunk 288 0x7ffffffffffffc8f0ce41eb77ffffffffffffc194211876b80000000000003e4b8cf8426 <|
  consChunk 288 0x7ffffffffffffe54e5e3dce9800000000000021a7d3b61c080000000000002aad914af18 <|
  consChunk 288 0x80000000000000ee8587991a7fffffffffffff99aec22215800000000000013797c31132 <|
  consChunk 288 0x7fffffffffffffbe9f76dd3f800000000000007a6d991f907fffffffffffff52ecdf97a6 <|
  consChunk 288 0x80000000000000584b47521980000000000000505b5a2e337fffffffffffffa438ecb631 <|
  consChunk 288 0x800000000000001b7de354667fffffffffffffa5e6d332387fffffffffffffe783ee40eb <|
  consChunk 288 0x800000000000001034a19dcb7fffffffffffffc70c1a387e80000000000000405a017521 <|
  consChunk 288 0x800000000000002ccb516c8780000000000000075731a23d800000000000003e9e4deb7b <|
  consChunk 288 0x800000063ba1b793ab63bcc68000000618282dcde9542af27ffffffffffffffc41ff37d9 <|
  consChunk 288 0x80000002140ef2dded832e6f80000003296ecaf3cf6b83ed80000005043a37a59ab76bfa <|
  consChunk 288 0x80000000166cd1a090d83e5c80000000cad1589d2e90b6c68000000163c45ceffc0cd3e6 <|
  consChunk 288 0x8000000023842385e9696e5080000000469661c1686de847800000007ecf1fc44c8f207a <|
  consChunk 288 0x8000000009af9bf0b86b5af7800000001389d091ae029f20800000000ae01cd9fdb85450 <|
  consChunk 288 0x800000000ef8426ccdb0cd7480000000014d282d2d9941ee80000000105d1805ad9b6833 <|
  consChunk 288 0x800000000632281dfbb5eb3f800000000858f9efe9ae6bef80000000022fdd835ea4d206 <|
  consChunk 288 0x800000000084dbf9ed3a16b88000000007be4c92ff9299d48000000001074375669439e2 <|
  consChunk 288 0x800000000000000017b3c4fa80000000003ffbbe6227eb418000000004538e2ca47818fb <|
  0x800000000006660007c6175d8000000000066584665f736a800000000000000001c8b8d9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4190` pass. -/
theorem node4190_first : firstCheck 4190 node4190 = true := by
  cega

/-- The fields `13` to `24` of the node `4190` pass. -/
theorem node4190_second : fieldsCheck 13 12 4190 node4190 = true := by
  cega

/-- The stored value of the node `4191`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4191 : ℕ :=
  consChunk 288 0x7ffffffffffffc916142716e7ffffffffffffc1b1360516f80000000000003e35a294ec5 <|
  consChunk 288 0x7ffffffffffffe578dfbd55f8000000000000217cdaf426180000000000002a847deb489 <|
  consChunk 288 0x80000000000000ec916f5c1a7fffffffffffff9a7af41839800000000000013547a4cbc4 <|
  consChunk 288 0x7fffffffffffffbf1e86b0a7800000000000007987d661f67fffffffffffff545f96a025 <|
  consChunk 288 0x8000000000000057f98f4f2e8000000000000050518b438a7fffffffffffffa4b57e71fe <|
  consChunk 288 0x800000000000001b7e85537d7fffffffffffffa634443a7b7fffffffffffffe79ca4c7a3 <|
  consChunk 288 0x800000000000000fee4c130d7fffffffffffffc732dceccf800000000000003fec985ba5 <|
  consChunk 288 0x800000000000002c5d4d94db80000000000000071eab0b16800000000000003e37125888 <|
  consChunk 288 0x80000006431acb02186ee6e280000006202e05d41e0716ee7ffffffffffffffc667c20ac <|
  consChunk 288 0x8000000214d37b5cfafbff74800000032b9c8b697749f3e2800000050926ee972ef7dbce <|
  consChunk 288 0x800000001663d952a729159380000000ca9830216160a2058000000163d40941efa5f5b6 <|
  consChunk 288 0x80000000236efa53a718a513800000004665b69f9a9e59c0800000007e8a8f450d67b7a5 <|
  consChunk 288 0x8000000009c0dbaa0af9b60b800000001383d07905f49b96800000000ad878c5a93ea8ad <|
  consChunk 288 0x800000000f01fb963bcd995f80000000014f355cfb4774ee80000000105f7eb3b2752f1c <|
  consChunk 288 0x8000000006341d3c84a2800980000000085be6d4a45af71480000000022e9524ba3ff6d3 <|
  consChunk 288 0x800000000081bc96452c365a8000000007be79e9cbd892b180000000010479cb9107b67b <|
  consChunk 288 0x800000000000000017da90b780000000003df7a9bc27d749800000000450e5db0c8a05df <|
  0x8000000000066c1eb59a828d8000000000066ba34e9256c0800000000000000001cb478b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4191` pass. -/
theorem node4191_first : firstCheck 4191 node4191 = true := by
  cega

/-- The fields `13` to `24` of the node `4191` pass. -/
theorem node4191_second : fieldsCheck 13 12 4191 node4191 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
