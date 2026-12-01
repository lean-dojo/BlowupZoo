/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0953
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7720` to `7727` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7720` to `7727`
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

* `node7720` to `node7727`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7720_first`, `_second` to `node7727_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7720`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7720 : ℕ :=
  consChunk 288 0x80000000000000aeca7a33c980000000000000b6acfe643e7fffffffffffff54ba67463b <|
  consChunk 288 0x800000000000006f6f146d457fffffffffffff7988e46f237fffffffffffff65dd4b3865 <|
  consChunk 288 0x7fffffffffffffc6a30f7940800000000000001b22ee9a1c7fffffffffffffb05a2609d9 <|
  consChunk 288 0x800000000000000fe01a4a8a7fffffffffffffe1bfcb2cb080000000000000284aeee46b <|
  consChunk 288 0x7fffffffffffffe6ba03146d7fffffffffffffea4847a264800000000000001a887f7f2e <|
  consChunk 288 0x7ffffffffffffff61ad87f4c8000000000000017f74c02d18000000000000001dd372cb5 <|
  consChunk 288 0x7ffffffffffffffd0a910e3b800000000000000f1a02ffec7ffffffffffffff2c3a62718 <|
  consChunk 288 0x7ffffffffffffff91a6d8a4d7ffffffffffffffeb9cd57127ffffffffffffff3c9fba060 <|
  consChunk 288 0x800000052a830938db9acddc800000052483fb5d1d6ccdec8000000000000000a8bd3f38 <|
  consChunk 288 0x800000018a293542f389db57800000027d34a7460635c502800000041b2cfe05533b3a30 <|
  consChunk 288 0x800000000de7a93a27ea6f76800000008101ae5c056184c480000000f35b3b9267a8fee0 <|
  consChunk 288 0x80000000198623bb22c15c60800000002e07a940bac2bc6e800000004ef4c47a20e899f1 <|
  consChunk 288 0x8000000006b1fd8dae0d88ab800000000fdd25edac8f2da5800000000855945f46012485 <|
  consChunk 288 0x800000000ccc6f9ee6980ff480000000009744dc5d9b613f800000000e15b626fa710d5b <|
  consChunk 288 0x80000000047d99218b9695e18000000006490d824680193b80000000017991db2badeb88 <|
  consChunk 288 0x80000000001a068d30af4d5d8000000004898a2b763debe580000000005e2f1da8f0fc00 <|
  consChunk 288 0x8000000000000000246bb7fc80000000000c1837eece8bd7800000000214bd58d6889d26 <|
  0x8000000000090e934e4938828000000000090e1d8a07107a800000000000000002be1090

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7720` pass. -/
theorem node7720_first : firstCheck 7720 node7720 = true := by
  cega

/-- The fields `13` to `24` of the node `7720` pass. -/
theorem node7720_second : fieldsCheck 13 12 7720 node7720 = true := by
  cega

/-- The stored value of the node `7721`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7721 : ℕ :=
  consChunk 288 0x80000000000000abcf82295c80000000000000b33840f32c7fffffffffffff584e43ef9a <|
  consChunk 288 0x800000000000006e7b81371d7fffffffffffff7af7249c007fffffffffffff67f7dd23e1 <|
  consChunk 288 0x7fffffffffffffc7334e7f93800000000000001aec94cfb97fffffffffffffb0fa8da418 <|
  consChunk 288 0x800000000000000f9aac5e857fffffffffffffe23b3cf2b58000000000000027bfd4cc72 <|
  consChunk 288 0x7fffffffffffffe7007a59f27fffffffffffffea7ca14725800000000000001a27a776f8 <|
  consChunk 288 0x7ffffffffffffff623d133408000000000000017c55605448000000000000001d5b16808 <|
  consChunk 288 0x7ffffffffffffffd12be5067800000000000000f0c1ee6c27ffffffffffffff2dc16ac43 <|
  consChunk 288 0x7ffffffffffffff93f5bb0ac7ffffffffffffffeba7e62307ffffffffffffff3df579e5e <|
  consChunk 288 0x8000000525594fd2b0270966800000051e98994c4d4952438000000000000000ab51decc <|
  consChunk 288 0x800000018a04f3759590b58f800000027c1f279b5a8caff380000004181078f8d1d2d36b <|
  consChunk 288 0x800000000deb052a08fbafa18000000081229ddf949a2e7180000000f387854c575388ac <|
  consChunk 288 0x80000000197110d21b2f4949800000002df309b7159a6c98800000004ef30697b826bfba <|
  consChunk 288 0x8000000006a8592f89776eb0800000000fd00fc65372f8a680000000084e4d053e7a433d <|
  consChunk 288 0x800000000ccb51e4dd2b8229800000000095ed6547900dba800000000e0f07daba544594 <|
  consChunk 288 0x8000000004823ee157ae465080000000064d74735a20ce9380000000017b71a6cefa3662 <|
  consChunk 288 0x80000000001a941ecb045ee980000000048fece79e4ea57980000000005f7b326085f4fb <|
  consChunk 288 0x8000000000000000245105ff80000000000c374ee0cc6f438000000002164dcb9b67ca0e <|
  0x80000000000907d8c34b1a1b8000000000090762c47af9de800000000000000002bb4619

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7721` pass. -/
theorem node7721_first : firstCheck 7721 node7721 = true := by
  cega

/-- The fields `13` to `24` of the node `7721` pass. -/
theorem node7721_second : fieldsCheck 13 12 7721 node7721 = true := by
  cega

/-- The stored value of the node `7722`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7722 : ℕ :=
  consChunk 288 0x80000000000000a8cae6383d80000000000000afbb7b36f17fffffffffffff5be7e5521a <|
  consChunk 288 0x800000000000006d813bfed77fffffffffffff7c6e46a5127fffffffffffff6a1c52c0c2 <|
  consChunk 288 0x7fffffffffffffc7c56b2006800000000000001ab50ff1f87fffffffffffffb19ebf1b00 <|
  consChunk 288 0x800000000000000f53f86d8d7fffffffffffffe2b862c5c0800000000000002733618ae0 <|
  consChunk 288 0x7fffffffffffffe749637dc57fffffffffffffeab1eea8518000000000000019c46246f8 <|
  consChunk 288 0x7ffffffffffffff62d95db32800000000000001791839c538000000000000001ce74f47e <|
  consChunk 288 0x7ffffffffffffffd1b91b316800000000000000efdd321f17ffffffffffffff2f5830c09 <|
  consChunk 288 0x7ffffffffffffff963c16ce77ffffffffffffffebbbb8f837ffffffffffffff3f468294b <|
  consChunk 288 0x8000000520215246781aa4bc8000000518a192f8d802435f8000000000000000add9421d <|
  consChunk 288 0x8000000189da558b6e2e4913800000027affda1b568866e18000000414e6229a1655470c <|
  consChunk 288 0x800000000dee4d0e7be1860880000000814282a0bcf3902b80000000f3b078154fa1e12e <|
  consChunk 288 0x80000000195be2709bfdde65800000002dde6ded0f9501f1800000004ef11f977f079c1b <|
  consChunk 288 0x80000000069ea514e8bc15e2800000000fc296cc2140d3f6800000000846ee0f95382e18 <|
  consChunk 288 0x800000000cc9c4ae1a72ef21800000000094954152f53495800000000e07d68f06f84875 <|
  consChunk 288 0x800000000486e6b8f6ec40d2800000000651a56f80f6fba480000000017d4b099bbdfcab <|
  consChunk 288 0x80000000001b225ad2abd6c58000000004965ffcaafa0a76800000000060c5122c1c449f <|
  consChunk 288 0x80000000000000002436fa4980000000000c5800e87dbc30800000000217f915b5cce383 <|
  0x800000000009010efff32fd78000000000090098c544bd5a800000000000000002b87670

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7722` pass. -/
theorem node7722_first : firstCheck 7722 node7722 = true := by
  cega

/-- The fields `13` to `24` of the node `7722` pass. -/
theorem node7722_second : fieldsCheck 13 12 7722 node7722 = true := by
  cega

/-- The stored value of the node `7723`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7723 : ℕ :=
  consChunk 288 0x80000000000000a5bcc2200480000000000000ac36caed407fffffffffffff5f873300d0 <|
  consChunk 288 0x800000000000006c80323acd7fffffffffffff7dee4d605e7fffffffffffff6c4a9d4850 <|
  consChunk 288 0x7fffffffffffffc85973f53e800000000000001a7c586e0c7fffffffffffffb246d130f6 <|
  consChunk 288 0x800000000000000f0c01c5f97fffffffffffffe33736e4148000000000000026a5941dc9 <|
  consChunk 288 0x7fffffffffffffe794c6835f7fffffffffffffeae82c0c4880000000000000195eb0e92e <|
  consChunk 288 0x7ffffffffffffff63839587380000000000000175bcb235a8000000000000001c78b102a <|
  consChunk 288 0x7ffffffffffffffd2506d2f4800000000000000eef0ba09c7ffffffffffffff30febca43 <|
  consChunk 288 0x7ffffffffffffff98796d3217ffffffffffffffebd87afb07ffffffffffffff409352704 <|
  consChunk 288 0x800000051adb1caa8955d72080000005129ef7ebb3c0e4728000000000000000b04afe31 <|
  consChunk 288 0x8000000189a94f0e56d0f3cc8000000279d6b6673ab405a28000000411adfbc4eba0dcc9 <|
  consChunk 288 0x800000000df180668ae4f0758000000081615738c4edee3980000000f3d6085ab2b9f768 <|
  consChunk 288 0x8000000019469b06ac9cc722800000002dc9d7700a07085f800000004eef0ef03d48a8cc <|
  consChunk 288 0x800000000694e170914858ac800000000fb4bd518c04b59b80000000083f78cf4778d310 <|
  consChunk 288 0x800000000cc7c6843a1cda758000000000933c3bc6e36536800000000e002267a86298b2 <|
  consChunk 288 0x80000000048b8f3636001fe18000000006559f7bb463692580000000017f1c98324e01da <|
  consChunk 288 0x80000000001bb1305994e5db80000000049ce30578d571238000000000620ca3cfa033c0 <|
  consChunk 288 0x8000000000000000241d8eb980000000000c7a29c0170ac2800000000219be5656f2129f <|
  0x800000000008fa3616dac6c2800000000008f9bf9f094ce3800000000000000002b5a1ac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7723` pass. -/
theorem node7723_first : firstCheck 7723 node7723 = true := by
  cega

/-- The fields `13` to `24` of the node `7723` pass. -/
theorem node7723_second : fieldsCheck 13 12 7723 node7723 = true := by
  cega

/-- The stored value of the node `7724`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7724 : ℕ :=
  consChunk 288 0x80000000000000a2a574d1f880000000000000a8aa947cab7fffffffffffff632bd0b959 <|
  consChunk 288 0x800000000000006b787f48187fffffffffffff7f77087dad7fffffffffffff6e8274341b <|
  consChunk 288 0x7fffffffffffffc8ef55ee61800000000000001a4273eec57fffffffffffffb2f2b4645f <|
  consChunk 288 0x800000000000000ec2d97d847fffffffffffffe3b79d447080000000000000261687cc58 <|
  consChunk 288 0x7fffffffffffffe7e29a84df7fffffffffffffeb1f527c308000000000000018f6a7648c <|
  consChunk 288 0x7ffffffffffffff643c44bfe8000000000000017242ebc1b8000000000000001c0f8ac0b <|
  consChunk 288 0x7ffffffffffffffd2f1ba065800000000000000edfbf428d7ffffffffffffff32b4d628b <|
  consChunk 288 0x7ffffffffffffff9aace28da7ffffffffffffffebfe8558f7ffffffffffffff41dbe40ca <|
  consChunk 288 0x800000051586e7725b5a2568800000050c91001c03919c808000000000000000b29c21b8 <|
  consChunk 288 0x800000018971e7613a2b3fff8000000278a3d0637bf366f8800000040e682d67d84e3dc8 <|
  consChunk 288 0x800000000df49f84e1c5aa2180000000817f1d9caa920b7380000000f3f837e47f495a5a <|
  consChunk 288 0x8000000019313f1e41e1d72d800000002db54ae8c8f51445800000004eecd8c6e92ade41 <|
  consChunk 288 0x80000000068b0ea12a4d9d4a800000000fa687784a3c278c800000000837ef5dfeb063de <|
  consChunk 288 0x800000000cc556d76c9146b2800000000091e225d0740666800000000df7ed1960bada74 <|
  consChunk 288 0x800000000490373313c1d80780000000065961ceaf81dfc6800000000180e534e9e0ee92 <|
  consChunk 288 0x80000000001c408c927c66a88000000004a375d6e62ed8d880000000006351c9f86875f8 <|
  consChunk 288 0x80000000000000002404bd5280000000000c9d9f6fd5ba3180000000021b9cda7c983247 <|
  0x800000000008f34e2443273e800000000008f2d76e1577f4800000000000000002b2c7e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7724` pass. -/
theorem node7724_first : firstCheck 7724 node7724 = true := by
  cega

/-- The fields `13` to `24` of the node `7724` pass. -/
theorem node7724_second : fieldsCheck 13 12 7724 node7724 = true := by
  cega

/-- The stored value of the node `7725`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7725 : ℕ :=
  consChunk 288 0x800000000000009f859cc51480000000000000a5177f05117fffffffffffff66d5223038 <|
  consChunk 288 0x800000000000006a6a6a1bcf7fffffffffffff8108172aa57fffffffffffff70c358511a <|
  consChunk 288 0x7fffffffffffffc986ddf07a800000000000001a0774b97f7fffffffffffffb3a234d0b3 <|
  consChunk 288 0x800000000000000e789dd3777fffffffffffffe439649f6180000000000000258672cf4a <|
  consChunk 288 0x7fffffffffffffe832c66e077fffffffffffffeb57580d3e80000000000000188c6bf76d <|
  consChunk 288 0x7ffffffffffffff650356e168000000000000016eabbb9d18000000000000001babe7a9d <|
  consChunk 288 0x7ffffffffffffffd39d06314800000000000000ecfef60a57ffffffffffffff347a09b7d <|
  consChunk 288 0x7ffffffffffffff9cd5453ad7ffffffffffffffec2e5c9b77ffffffffffffff431fb5fec <|
  consChunk 288 0x800000051025111c724d6132800000050678062ebc4248608000000000000000b4bf4646 <|
  consChunk 288 0x80000001893436cd832675c6800000027767543549894fe6800000040b1502df9bb2bdb6 <|
  consChunk 288 0x800000000df7ab620cb8b7d080000000819bdd94ba3b5dbc80000000f41713964c35ae29 <|
  consChunk 288 0x80000000191bd4e0ed9ce0e2800000002da0cf4477c60e9b800000004eea84bb6cb9eaf4 <|
  consChunk 288 0x8000000006812d304faaa741800000000f97faebe01dc013800000000830547110e690c0 <|
  consChunk 288 0x800000000cc275e42e4316ec80000000009086df72af6f40800000000def39b88dfe2604 <|
  consChunk 288 0x800000000494ddc82064286e80000000065cebcf9aa7b19f800000000182a40d922447df <|
  consChunk 288 0x80000000001cd05f716657548000000004aa186e36ff30da800000000064946980224762 <|
  consChunk 288 0x800000000000000023ec803a80000000000cc2343eb4130180000000021d94156b53c55a <|
  0x800000000008ec5743145b9c800000000008ebe04d5cb22e800000000000000002afe928

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7725` pass. -/
theorem node7725_first : firstCheck 7725 node7725 = true := by
  cega

/-- The fields `13` to `24` of the node `7725` pass. -/
theorem node7725_second : fieldsCheck 13 12 7725 node7725 = true := by
  cega

/-- The stored value of the node `7726`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7726 : ℕ :=
  consChunk 288 0x800000000000009c5e064b1780000000000000a17e61b0f67fffffffffffff6a825d079f <|
  consChunk 288 0x800000000000006956596d937fffffffffffff82a0f54d1b7fffffffffffff730ca2ce51 <|
  consChunk 288 0x7fffffffffffffca1fc1a0948000000000000019cb7640797fffffffffffffb455041578 <|
  consChunk 288 0x800000000000000e2d76b2187fffffffffffffe4bc4c2d428000000000000024f59eedf0 <|
  consChunk 288 0x7fffffffffffffe8852523b87fffffffffffffeb9030d2038000000000000018203258c3 <|
  consChunk 288 0x7ffffffffffffff65d8408c08000000000000016af87a9f78000000000000001b4d9debc <|
  consChunk 288 0x7ffffffffffffffd45271d97800000000000000ebfa4f5507ffffffffffffff364dba2ee <|
  consChunk 288 0x7ffffffffffffff9ef129e637ffffffffffffffec68a419c7ffffffffffffff445df08c5 <|
  consChunk 288 0x800000050ab60faa5f5d74da8000000500547a3669e4c4728000000000000000b6a53bd4 <|
  consChunk 288 0x8000000188f05fe7e7f68a588000000276217d04f42dc37d8000000407b4dce6d81890b7 <|
  consChunk 288 0x800000000dfaa549c835586e8000000081b7a1e96f932bbb80000000f432aec2b99f7d59 <|
  consChunk 288 0x800000001906633f0df04add800000002d8c6c5b66cab738800000004ee81beee6e3a6b3 <|
  consChunk 288 0x8000000006773dc82c4d6869800000000f891e4801093c32800000000828ab0964983f0f <|
  consChunk 288 0x800000000cbf2470711358be80000000008f2a5d3935690e800000000de60c419cbb9316 <|
  consChunk 288 0x800000000499822be9679a718000000006603d0b4514fcef8000000001845887f078c03a <|
  consChunk 288 0x80000000001d60a12aba6e5d8000000004b0cad57660b014800000000065d46f626238b8 <|
  consChunk 288 0x800000000000000023d4d1b580000000000ce7ba291f99cd80000000021fa39291756c1c <|
  0x800000000008e551920b5722800000000008e4da5ba73a95800000000000000002ad0595

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7726` pass. -/
theorem node7726_first : firstCheck 7726 node7726 = true := by
  cega

/-- The fields `13` to `24` of the node `7726` pass. -/
theorem node7726_second : fieldsCheck 13 12 7726 node7726 = true := by
  cega

/-- The stored value of the node `7727`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7727 : ℕ :=
  consChunk 288 0x80000000000000992f8fc6cf800000000000009de026613b7fffffffffffff6e32a4ffb4 <|
  consChunk 288 0x80000000000000683cc0f4cb7fffffffffffff8441106c597fffffffffffff755d9cf972 <|
  consChunk 288 0x7fffffffffffffcab9ad684980000000000000198e97ab797fffffffffffffb50ac915f5 <|
  consChunk 288 0x800000000000000de19012f47fffffffffffffe5400cd7618000000000000024645dae77 <|
  consChunk 288 0x7fffffffffffffe8d98c2e8d7fffffffffffffebc9d03ec18000000000000017b23419cb <|
  consChunk 288 0x7ffffffffffffff66ba40825800000000000001672aba22d8000000000000001af468612 <|
  consChunk 288 0x7ffffffffffffffd51227452800000000000000eaeec06ee7ffffffffffffff382f3b4c6 <|
  consChunk 288 0x7ffffffffffffffa0ff172697ffffffffffffffecae085e37ffffffffffffff4595a0ef0 <|
  consChunk 288 0x80000005053a5d0a88ffdeb880000004fa26cfd35aa3b5388000000000000000b83e2aa6 <|
  consChunk 288 0x8000000188a686b93b134ec08000000274d28885c1ebc0568000000404481ff0364b21a8 <|
  consChunk 288 0x800000000dfd8e752a96580b8000000081d274e0c8c45c4b80000000f44b1d120ae31d90 <|
  consChunk 288 0x8000000018f0f0e969a74292800000002d78296290cee67e800000004ee5a6b1882446e3 <|
  consChunk 288 0x80000000066d4121cf353e72800000000f79f84ce0907dc4800000000820f6125338d83c <|
  consChunk 288 0x800000000cbb636e7ad2807b80000000008dcca96b5acebc800000000ddc68f538e751c3 <|
  consChunk 288 0x80000000049e2385ab27c2ac80000000066355223d352b308000000001860220d9d05f94 <|
  consChunk 288 0x80000000001df1572060cbe28000000004b78d03498f4bdb80000000006711d4ce90230b <|
  consChunk 288 0x800000000000000023bdac2880000000000d0e072b280c6e800000000221cae43462d272 <|
  0x800000000008de3d3790b7b0800000000008ddc5bf68dd72800000000000000002aa1d40

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7727` pass. -/
theorem node7727_first : firstCheck 7727 node7727 = true := by
  cega

/-- The fields `13` to `24` of the node `7727` pass. -/
theorem node7727_second : fieldsCheck 13 12 7727 node7727 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
