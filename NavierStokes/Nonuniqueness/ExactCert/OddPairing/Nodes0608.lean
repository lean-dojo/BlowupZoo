/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0596
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4864` to `4871` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4864` to `4871`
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

* `node4864` to `node4871`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4864_first`, `_second` to `node4871_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4864`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4864 : ℕ :=
  consChunk 288 0x7ffffffffffe0b6e12912f8c7ffffffffffc3b419be6b49e800000000002d4b8621b0fd5 <|
  consChunk 288 0x7fffffffffff350325aa755a8000000000015878369f19e18000000000015295232fb8c2 <|
  consChunk 288 0x8000000000008ad2e8c0958a7fffffffffffc02b991eb3a8800000000000cdb750d2e64e <|
  consChunk 288 0x7fffffffffffe56b66bd028b800000000000673c586a909d7fffffffffff94831a7a55f6 <|
  consChunk 288 0x80000000000041ef7ea0b1138000000000002ad9d4d96d027fffffffffffca84416b7a34 <|
  consChunk 288 0x8000000000000cb1f8dc86d07fffffffffffcab2f7a8c26d7ffffffffffffc3d87c9ef58 <|
  consChunk 288 0x80000000000005d21161a4627fffffffffffe128e1d78f018000000000001cde26d2408f <|
  consChunk 288 0x80000000000011f296fe2d4380000000000003d20979703d8000000000002a8b717862cf <|
  consChunk 288 0x800000149b0930378ca710288000000933caa8b8d34184c47ffffffffffff868347619e4 <|
  consChunk 288 0x80000002dd800b9c865e5a778000000382625afa97fb966f80000008acb959aae11a54ae <|
  consChunk 288 0x800000002a7e0ffee93ccc6d80000000e32d6a1b0db2218780000001b301c193e259f1d2 <|
  consChunk 288 0x800000003137c60e9ee5e6be800000005b6ac8c7b43c790880000000ab87619f560e6850 <|
  consChunk 288 0x8000000010e27663d48ef849800000001fb590785f8d2b5a80000000140460f2d9bbd2cb <|
  consChunk 288 0x8000000016391d2b99e1198780000000001a696b6a6bdc518000000012acfbccc2985fcb <|
  consChunk 288 0x80000000071209a1e4c9e1358000000008ed31e81de494348000000003817c8dd7c0eaf8 <|
  consChunk 288 0x800000000045c19864e3c9bc800000000940a5edb82d1796800000000049cd29588d4f60 <|
  consChunk 288 0x8000000000000f75e6ec726080000000002304e11876fce6800000000697d6450aadd44a <|
  0x800000000025dee67da007898000000000246ea149cd5ec580000000000000034ce79c99

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4864` pass. -/
theorem node4864_first : firstCheck 4864 node4864 = true := by
  cega

/-- The fields `13` to `24` of the node `4864` pass. -/
theorem node4864_second : fieldsCheck 13 12 4864 node4864 = true := by
  cega

/-- The stored value of the node `4865`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4865 : ℕ :=
  consChunk 288 0x7ffffffffffdfd23a19751317ffffffffffc26d37166efbd800000000002e16fb708ac54 <|
  consChunk 288 0x7fffffffffff2ed4b225d46a800000000001606791f478c38000000000015ba3748dee75 <|
  consChunk 288 0x8000000000008e61334e11927fffffffffffbe95db55920c800000000000d2889ab5732a <|
  consChunk 288 0x7fffffffffffe4a75c2448b1800000000000691e979e6e037fffffffffff91347d34c14a <|
  consChunk 288 0x800000000000437d5bd92b928000000000002bfc6f149e777fffffffffffc892719bd498 <|
  consChunk 288 0x8000000000000cee744a83c57fffffffffffc99697795d867ffffffffffffc037bbbf6ab <|
  consChunk 288 0x80000000000005decbbfe7467fffffffffffdfe9a0d1113e8000000000001dbaadd3471d <|
  consChunk 288 0x80000000000012b7debc3b788000000000000444bd2cd5708000000000002b3aa6be539f <|
  consChunk 288 0x80000015555672aebe5f44c8800000096a314e5f733f84e07ffffffffffff871b305d009 <|
  consChunk 288 0x80000002f9074628ce34311c80000003a516e7208aa7452a8000000904f95234f0ea5dc0 <|
  consChunk 288 0x800000002c747966ac3a23c880000000eb3827813acce9a480000001c456f889ef6a99bb <|
  consChunk 288 0x8000000032dc48c551b962b6800000005ede5fb510af479480000000b261b03b9b841596 <|
  consChunk 288 0x800000001190e5fcd1f8033d8000000020d8a34e59c3e59e8000000014fb9059877c6538 <|
  consChunk 288 0x8000000017232d218c994f8d80000000001a7b94aba1247b8000000013514ddd34fec5be <|
  consChunk 288 0x80000000074e897e92f7ef2580000000094131c24bd33e8e8000000003a7fac5f0848252 <|
  consChunk 288 0x800000000047e4716236678a80000000099ce65a4ce43a7d80000000004b054f21e734d9 <|
  consChunk 288 0x8000000000000fdb63c7ca908000000000222705c69d1ecc8000000006cdd2ec941cded6 <|
  0x800000000025c40c815ae114800000000024490b7c13dddb80000000000000035f680289

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4865` pass. -/
theorem node4865_first : firstCheck 4865 node4865 = true := by
  cega

/-- The fields `13` to `24` of the node `4865` pass. -/
theorem node4865_second : fieldsCheck 13 12 4865 node4865 = true := by
  cega

/-- The stored value of the node `4866`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4866 : ℕ :=
  consChunk 288 0x7ffffffffffdedba5e44672f7ffffffffffc10a12d20ab3b800000000002ef336828101f <|
  consChunk 288 0x7fffffffffff282816f5885d8000000000016900266a04e18000000000016566bfd2d0b7 <|
  consChunk 288 0x8000000000009241f41aedbe7fffffffffffbcd4099e149c800000000000d7b3783fadde <|
  consChunk 288 0x7fffffffffffe3c7b4d3ddf28000000000006b2b520224387fffffffffff8dadb35c0ff3 <|
  consChunk 288 0x8000000000004521e736d0358000000000002d37ba6900427fffffffffffc67c47131e04 <|
  consChunk 288 0x8000000000000d392f0d0daa7fffffffffffc85be1f2ad0f7ffffffffffffbc5c70e0273 <|
  consChunk 288 0x80000000000005f1fdc3b3607fffffffffffde99d9e001028000000000001ea7247ac131 <|
  consChunk 288 0x800000000000138e61cafac380000000000004ba4dba9d0f8000000000002bfb0957513a <|
  consChunk 288 0x800000161fb0959d5d465e9880000009a6b3a70bfa75f9c47ffffffffffff87dfc6105b0 <|
  consChunk 288 0x8000000316b2cc8deaf5d73080000003ca26ecdd194187568000000962dfc524dc41bd70 <|
  consChunk 288 0x800000002e8e97a55611064b80000000f3e34094526b173880000001d6bc25f87101c08b <|
  consChunk 288 0x8000000034a924c419a6572f80000000628a1be9103b44b280000000b9b33be74f8b6270 <|
  consChunk 288 0x80000000124aab61013b0c7380000000220bdf0e874b01018000000015ff5f9e086a0c83 <|
  consChunk 288 0x80000000181f09ccf237e51080000000001a984d7ad9530980000000140346d9aae3a5e7 <|
  consChunk 288 0x80000000078ebe65e36a616780000000099a080fdef723028000000003d061ff925fb2f1 <|
  consChunk 288 0x80000000004a303780ba7768800000000a020d6866da1ccd80000000004c77baa2629707 <|
  consChunk 288 0x80000000000010442372c81280000000002153e24f0e38d4800000000705b09f0aba70b6 <|
  0x800000000025a4e4658718008000000000241ef985f86ac58000000000000003721a1de8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4866` pass. -/
theorem node4866_first : firstCheck 4866 node4866 = true := by
  cega

/-- The fields `13` to `24` of the node `4866` pass. -/
theorem node4866_second : fieldsCheck 13 12 4866 node4866 = true := by
  cega

/-- The stored value of the node `4867`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4867 : ℕ :=
  consChunk 288 0x7ffffffffffddd21d1f6af947ffffffffffbf88c95a80314800000000002fe1835c47c61 <|
  consChunk 288 0x7fffffffffff20f666fd89b3800000000001724cbb4015668000000000016fe9ce4067fa <|
  consChunk 288 0x8000000000009679e34b49387fffffffffffbae383cda4e1800000000000dd3de140d523 <|
  consChunk 288 0x7fffffffffffe2cb146db1f08000000000006d65c06cf23b7fffffffffff89eb88bf23be <|
  consChunk 288 0x80000000000046defa55410a8000000000002e8d28b59da37fffffffffffc44031d8c8bd <|
  consChunk 288 0x8000000000000d92ca48990f7fffffffffffc700e0f6002c7ffffffffffffb846595ed7f <|
  consChunk 288 0x800000000000060beea6f31c7fffffffffffdd38eeff351e8000000000001fa46e97fc2d <|
  consChunk 288 0x800000000000147690dd9e928000000000000532a45da89c8000000000002cce33356220 <|
  consChunk 288 0x80000016facfb2c01e81f7c080000009e9b231d0af324ee67ffffffffffff88cd16cc43b <|
  consChunk 288 0x80000003369861bc3f269f7180000003f1a6f2a17a09500080000009c6981c8d2cd20c32 <|
  consChunk 288 0x8000000030cd6784843406b180000000fd35ff61d9aca1e280000001ea38a18c0e27063b <|
  consChunk 288 0x8000000036a061fca76ff1fe8000000066700e9049bc1f0980000000c17f679cec78f069 <|
  consChunk 288 0x800000001310167eb622351c80000000234fa96e541c54ba80000000170fc8b0d9b14618 <|
  consChunk 288 0x80000000192d37edf597765d80000000001ac04a61c6cc708000000014c3c7b6e88cc758 <|
  consChunk 288 0x8000000007d2d624db9154ab8000000009f7d2a1cf602dd48000000003faa2b91b4d20af <|
  consChunk 288 0x80000000004ca62642008f7e800000000a708e82566ed00380000000004e23cfdb49587a <|
  consChunk 288 0x80000000000010b04b8b371c8000000000208f8937a94db180000000073f6a9ab51ad2b5 <|
  0x80000000002581510dcef7a8800000000023f04d9cf1169b800000000000000384fd16ba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4867` pass. -/
theorem node4867_first : firstCheck 4867 node4867 = true := by
  cega

/-- The fields `13` to `24` of the node `4867` pass. -/
theorem node4867_second : fieldsCheck 13 12 4867 node4867 = true := by
  cega

/-- The stored value of the node `4868`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4868 : ℕ :=
  consChunk 288 0x7ffffffffffdcb499a115cf17ffffffffffbde774f43e9d08000000000030e333470b992 <|
  consChunk 288 0x7fffffffffff1938c4ca71b88000000000017c581b9be6438000000000017b375f3bf89c <|
  consChunk 288 0x8000000000009b0daee8f9187fffffffffffb8c1b08e5e27800000000000e32dd51ba6ff <|
  consChunk 288 0x7fffffffffffe1b02cc9d5098000000000006fd120b8d7c37fffffffffff85eac9600d75 <|
  consChunk 288 0x80000000000048b6793038038000000000002ffe28fe18727fffffffffffc1dca7adaa61 <|
  consChunk 288 0x8000000000000dfbdcc432d67fffffffffffc583a39169927ffffffffffffb3f52102dbe <|
  consChunk 288 0x800000000000062ce2abe1077fffffffffffdbc63e4b5fd980000000000020b36dfe7ff9 <|
  consChunk 288 0x8000000000001570d46b82e380000000000005adaddef93d8000000000002db5c07bb172 <|
  consChunk 288 0x80000017e766c0f012cdebdc8000000a338d5f5921c02e127ffffffffffff89deede6431 <|
  consChunk 288 0x8000000358ccf44a8660b4eb800000041baa5e16c2a6d6e58000000a304acf00cc99d586 <|
  consChunk 288 0x800000003331ce724a6735e78000000107377fd1f8c26fed80000001fed32b09bbf707f8 <|
  consChunk 288 0x8000000038c3fb50baa0f640800000006a923560994af8f380000000c9c955b90cb3b061 <|
  consChunk 288 0x8000000013e1702f99848f538000000024a4625d3094eaad80000000182cb7f251bc927d <|
  consChunk 288 0x800000001a4e2f86d4623fe580000000001af43d1488b042800000001593b2e08526e57e <|
  consChunk 288 0x80000000081affe1c641b3fe800000000a5aac15249584a6800000000426ab6b6405cbf3 <|
  consChunk 288 0x80000000004f4776c8b3287e800000000ae8d72bdf041efd80000000005008ed103a6dfc <|
  consChunk 288 0x8000000000001120030b4e1b80000000001fddf320f9612f80000000077afbbf0af00592 <|
  0x800000000025593411d38360800000000023bcea95b3e2b1800000000000000398100617

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4868` pass. -/
theorem node4868_first : firstCheck 4868 node4868 = true := by
  cega

/-- The fields `13` to `24` of the node `4868` pass. -/
theorem node4868_second : fieldsCheck 13 12 4868 node4868 = true := by
  cega

/-- The stored value of the node `4869`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4869 : ℕ :=
  consChunk 288 0x7ffffffffffdb8217e9612d17ffffffffffbc24302b80fac8000000000031f99b7c7a8df <|
  consChunk 288 0x7fffffffffff10e86bb705ce800000000001872d098acb00800000000001875a1a0bc446 <|
  consChunk 288 0x800000000000a001f5480f637fffffffffffb66c00eb3557800000000000e989545077d0 <|
  consChunk 288 0x7fffffffffffe075bffea1cf8000000000007270b2932bde7fffffffffff81a844cbfeb7 <|
  consChunk 288 0x8000000000004aaa50916d4a800000000000318c25141d557fffffffffffbf502553d8b4 <|
  consChunk 288 0x8000000000000e74f27436677fffffffffffc3e240aa3da87ffffffffffffaf686371347 <|
  consChunk 288 0x80000000000006551aa2d5b27fffffffffffda4121ea60ed80000000000021d500fc757f <|
  consChunk 288 0x800000000000167d8c562ef3800000000000062b5a768dba8000000000002eb34d2b3a1a <|
  consChunk 288 0x80000018e6222dc9398c7cf48000000a84a505f688ef6cb87ffffffffffff8b10e132fda <|
  consChunk 288 0x800000037d646da9f668e7a38000000448433cc99f238fa08000000aa01ce2f9a9a524de <|
  consChunk 288 0x8000000035bc973c7c19553d8000000111ee9ff9c1769414800000021491d146b904a525 <|
  consChunk 288 0x800000003b15da735e54bc1d800000006ef274bc4bb11eb180000000d293dd4f28dfe715 <|
  consChunk 288 0x8000000014bef95015cee5a280000000260a6283c7aefcf28000000019560b0caf3bb031 <|
  consChunk 288 0x800000001b825a4282fd3f7980000000001b34d3470cb485800000001673ea8b1519940e <|
  consChunk 288 0x8000000008676bd175d366b9800000000ac2ab6c20f55ae2800000000454687cdc79628b <|
  consChunk 288 0x800000000052156b6c982922800000000b6b4dcdc8f8055b80000000005226739f62fb83 <|
  consChunk 288 0x80000000000011937241076380000000001f42ecdb4d2de98000000007b85e7bd39c8049 <|
  0x8000000000252c70366b590f80000000002384b41efd64938000000000000003ab51f33b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4869` pass. -/
theorem node4869_first : firstCheck 4869 node4869 = true := by
  cega

/-- The fields `13` to `24` of the node `4869` pass. -/
theorem node4869_second : fieldsCheck 13 12 4869 node4869 = true := by
  cega

/-- The stored value of the node `4870`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4870 : ℕ :=
  consChunk 288 0x7ffffffffffda3998ae20a237ffffffffffba3d1873d34d780000000000332613a52a641 <|
  consChunk 288 0x7fffffffffff07feb9db441080000000000192d62fb84fa3800000000001945c7e7cbff8 <|
  consChunk 288 0x800000000000a55b3ede8c607fffffffffffb3dff4400810800000000000f056596aa13b <|
  consChunk 288 0x7fffffffffffdf1aa290e90f8000000000007547b3e9270b7fffffffffff7d20d1c3b371 <|
  consChunk 288 0x8000000000004cbc743b55a780000000000033387f13c1267fffffffffffbc992ff06194 <|
  consChunk 288 0x8000000000000efe8c0b91ee7fffffffffffc21ad9e022277ffffffffffffaa9fad37341 <|
  consChunk 288 0x8000000000000684d374d3d37fffffffffffd8a8f00737fc800000000000230a00b61a0f <|
  consChunk 288 0x800000000000179d0f967d0a80000000000006ab9da281348000000000002fc87296e66a <|
  consChunk 288 0x80000019f7a66249de1059748000000add57c894a501c2027ffffffffffff8c5e60716b1 <|
  consChunk 288 0x80000003a4717e04f348d66380000004778209d328f48ce58000000b162f6b655e7efda4 <|
  consChunk 288 0x80000000386e6e9e50aa12e9800000011d61ef38d06e66e3800000022b79d7a8abc94efb <|
  consChunk 288 0x800000003d97d36a06b4deec8000000073929165c306402380000000dbe17eb4d1c56aaa <|
  consChunk 288 0x8000000015a8e9d1528fd6d4800000002781f9a289e5f164800000001a8b8fc01e2450f9 <|
  consChunk 288 0x800000001cca11c8b8504d2780000000001b82b6281031938000000017654ed4600eb9b0 <|
  consChunk 288 0x8000000008b84ae185570031800000000b2fe3a5c221a043800000000483c42f0ca6a78f <|
  consChunk 288 0x800000000055115b494fa9d1800000000bf85076365b2a768000000000547bd22640ef92 <|
  consChunk 288 0x800000000000120ac2c2d4de80000000001ec2060c4349678000000007f78cbe9e805e2b <|
  0x800000000024fae97947e3a2800000000023478cc9b634a38000000000000003bec1d621

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4870` pass. -/
theorem node4870_first : firstCheck 4870 node4870 = true := by
  cega

/-- The fields `13` to `24` of the node `4870` pass. -/
theorem node4870_second : fieldsCheck 13 12 4870 node4870 = true := by
  cega

/-- The stored value of the node `4871`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4871 : ℕ :=
  consChunk 288 0x7ffffffffffd8da2291cd6997ffffffffffb8305103e9caa800000000003469f41feb3f4 <|
  consChunk 288 0x7ffffffffffefe753b3236c68000000000019f5e115db1ab800000000001a248d3f109ac <|
  consChunk 288 0x800000000000ab1df734fcb07fffffffffffb11b1caf1862800000000000f79ad0e9268f <|
  consChunk 288 0x7fffffffffffdd9dbdf50bdd80000000000078595cafb5b07fffffffffff7851528a4fd5 <|
  consChunk 288 0x8000000000004eeedc9dc61980000000000035048eb4a2077fffffffffffb9b656c03eb0 <|
  consChunk 288 0x8000000000000f991e71f9677fffffffffffc02b9ec0b3937ffffffffffffa59a7b01573 <|
  consChunk 288 0x80000000000006bc45c80a3b7fffffffffffd6fcfb08672e80000000000024533f66eaad <|
  consChunk 288 0x80000000000018cfabe5b31a800000000000072e6e0495d080000000000030f6c490a6ff <|
  consChunk 288 0x8000001b1c8e366681cfa5bc8000000b3e0271fe0d6022727ffffffffffff8dc2c58d906 <|
  consChunk 288 0x80000003ce0565fe9e935b1980000004a9757214846f42118000000b929f006528a2400e <|
  consChunk 288 0x800000003b47dfbd6de8e8b88000000129979ca5c32dcb3080000002438f9b371c198b43 <|
  consChunk 288 0x80000000404b9fcffd8baf938000000078742a1447f7255b80000000e5b457c48ba48b77 <|
  consChunk 288 0x80000000169f6fc60e31ff2480000000290b6cf1a61339a1800000001bcd02bbee6bc5e4 <|
  consChunk 288 0x800000001e259e0d4013473080000000001bde8a68acb887800000001868bbc05c6231b3 <|
  consChunk 288 0x80000000090dce5ec960abd1800000000ba26353a08adb248000000004b4a68eedce3194 <|
  consChunk 288 0x8000000000583cbc6292c8c0800000000c9033937aa39412800000000057088eff0e137e <|
  consChunk 288 0x80000000000012861f617c5280000000001e5e80cf4457f08000000008387fe16a81abbe <|
  0x800000000024c4834bc9dd998000000000230558985087bc8000000000000003d25e95ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4871` pass. -/
theorem node4871_first : firstCheck 4871 node4871 = true := by
  cega

/-- The fields `13` to `24` of the node `4871` pass. -/
theorem node4871_second : fieldsCheck 13 12 4871 node4871 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
