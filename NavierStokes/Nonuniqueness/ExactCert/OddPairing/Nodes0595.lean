/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0583
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4760` to `4767` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4760` to `4767`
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

* `node4760` to `node4767`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4760_first`, `_second` to `node4767_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4760`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4760 : ℕ :=
  consChunk 288 0x7fffffffffffdbcc52a3eb0e7fffffffffff8ce10f8ab36f80000000000056bfe4ba29e7 <|
  consChunk 288 0x7fffffffffffec3fa942900280000000000021ab17573c5c800000000000146c44b970bd <|
  consChunk 288 0x80000000000010f07d5dce2a7ffffffffffff7e543ea0827800000000000082571ac9abb <|
  consChunk 288 0x7ffffffffffffd98a327f2bb80000000000003d1bad448af7ffffffffffff761f3a39621 <|
  consChunk 288 0x80000000000003e14dc2417a800000000000031ad706a9367ffffffffffff6aed10ad080 <|
  consChunk 288 0x7fffffffffffff3b5dcfd35d7ffffffffffffbed6841e7c27ffffffffffffe856ecbfb18 <|
  consChunk 288 0x7ffffffffffffe8ee7574ce97ffffffffffffb45f8a67d0e80000000000001f3a1181ea2 <|
  consChunk 288 0x800000000000026c5795e58f80000000000002a344d23b308000000000000296e389dc71 <|
  consChunk 288 0x8000000703c3196e424e173580000003ffe7ed75996f70637ffffffffffffe5b255ec97d <|
  consChunk 288 0x80000000fbeb8e16ce79622c800000014b6691c44c2e1f068000000352bc3935c0ddc487 <|
  consChunk 288 0x800000000a1f6cec66cb06538000000051661bd499ad84e980000000ace351c6cb7ede9e <|
  consChunk 288 0x800000000edf72dc79067d3b8000000026d949df9b1107f9800000003e9a9f0b4d579bc7 <|
  consChunk 288 0x8000000005ff72b2e65a3ea2800000000d5755884a348f6d800000000504cb99d07ce544 <|
  consChunk 288 0x80000000062f7359f13c14e580000000001688c4c16265bd8000000008c371d1d75b9105 <|
  consChunk 288 0x80000000039f48b8dde54b068000000003aeb8accf7af6668000000000ce5690fb9e2194 <|
  consChunk 288 0x800000000035a4e14ac8cd0780000000033a58c76881c7a4800000000023fac5f10805d9 <|
  consChunk 288 0x800000000000010610a2899780000000002799b9f36295118000000001c122a36cc91aed <|
  0x8000000000151253e16df220800000000015272e77a561398000000000000000a987fe23

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4760` pass. -/
theorem node4760_first : firstCheck 4760 node4760 = true := by
  cega

/-- The fields `13` to `24` of the node `4760` pass. -/
theorem node4760_second : fieldsCheck 13 12 4760 node4760 = true := by
  cega

/-- The stored value of the node `4761`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4761 : ℕ :=
  consChunk 288 0x7fffffffffffda012f8fcecf7fffffffffff88e0c8e288068000000000005957dde91c1c <|
  consChunk 288 0x7fffffffffffeb7ac2dba3588000000000002311089c209880000000000015a0e36a2d1d <|
  consChunk 288 0x80000000000011a688500aed7ffffffffffff78680059ffd80000000000008bdb218cedd <|
  consChunk 288 0x7ffffffffffffd5d194332578000000000000420ca56881b7ffffffffffff71c4adb963c <|
  consChunk 288 0x80000000000003f9c50985788000000000000344c493edd07ffffffffffff657be774b9b <|
  consChunk 288 0x7fffffffffffff565b80f1577ffffffffffffbbc3d526c0f7ffffffffffffe6c0cb2f383 <|
  consChunk 288 0x7ffffffffffffe9df845ee447ffffffffffffb0cf8ab8d878000000000000206c269e494 <|
  consChunk 288 0x800000000000028d771dbab180000000000002c15bef40d180000000000002a81d9d4f5f <|
  consChunk 288 0x8000000719695fa5ac0f597d8000000408f2fe11d70a3d6c7ffffffffffffe6900eca4da <|
  consChunk 288 0x80000000fe5b133cf3e6ae1b800000014cdb54a299266d2980000003564c46cc80c36c67 <|
  consChunk 288 0x800000000a47eeb8452d77038000000051b62ae194698d8880000000ada0f3222436ccd3 <|
  consChunk 288 0x800000000ef21d309f3afe2c8000000026ee8632721fc58e800000003f3c17ef7c4d7062 <|
  consChunk 288 0x8000000006077c69ca0f8738800000000d822cbfd2ef26158000000005106cd52a22659c <|
  consChunk 288 0x8000000006395548c5fced7c80000000001811c0811302b58000000008c1cad06b9515c6 <|
  consChunk 288 0x8000000003af354e18c3489f8000000003b25c13271f7ad68000000000ce54d8f13cd9f1 <|
  consChunk 288 0x80000000003912680d6e16c5800000000338baba7ad2224980000000002282723c55f3e9 <|
  consChunk 288 0x800000000000010d4ec0761f80000000002608e454557c528000000001c68a67b5ba76cf <|
  0x80000000001531aaa665fb9580000000001546139c0752048000000000000000ac9c1768

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4761` pass. -/
theorem node4761_first : firstCheck 4761 node4761 = true := by
  cega

/-- The fields `13` to `24` of the node `4761` pass. -/
theorem node4761_second : fieldsCheck 13 12 4761 node4761 = true := by
  cega

/-- The stored value of the node `4762`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4762 : ℕ :=
  consChunk 288 0x7fffffffffffd823c8e3478d7fffffffffff84bdb27fc2ea8000000000005c07e8e7dcd0 <|
  consChunk 288 0x7fffffffffffeaaeb1dff4fa8000000000002483b51d880a80000000000016e207d713e7 <|
  consChunk 288 0x80000000000012626bdeb04f7ffffffffffff7248b307750800000000000095d22f3aec8 <|
  consChunk 288 0x7ffffffffffffd1f181e1db6800000000000047428e565327ffffffffffff6d41a4b25bd <|
  consChunk 288 0x80000000000004130644b228800000000000037076a5fd6b7ffffffffffff5fecd86cba7 <|
  consChunk 288 0x7fffffffffffff737cdb08637ffffffffffffb888fc5ff357ffffffffffffe52329dd982 <|
  consChunk 288 0x7ffffffffffffeae88ee961e7ffffffffffffad2fe993d4d800000000000021ac6b249a9 <|
  consChunk 288 0x80000000000002b0763fd32f80000000000002df75f7046580000000000002b9f10a60e8 <|
  consChunk 288 0x800000072f91ddda53d1d34480000004123a005a7094cb117ffffffffffffe7818cecb12 <|
  consChunk 288 0x8000000100da40c972c19e49800000014e5e15f566aa76378000000359f4dc1288c1d2a2 <|
  consChunk 288 0x800000000a71d0a3c8ff65cb80000000520a6c61a4acae9380000000ae6217fda8ca21a6 <|
  consChunk 288 0x800000000f06471810f73c19800000002703ec591a61143d800000003fe0c7e90306489a <|
  consChunk 288 0x80000000060fc87510b837f4800000000dad37d40c8f149980000000051ca423bbd48fea <|
  consChunk 288 0x800000000643d822b6144625800000000019ab568ff18e138000000008bffe902135d0c5 <|
  consChunk 288 0x8000000003bf33243eda577e8000000003b604e56003e2928000000000ce866596d6b224 <|
  consChunk 288 0x80000000003c85fca42e60768000000003371658a1e10b1b8000000000210f99dd07c2f3 <|
  consChunk 288 0x8000000000000114c3955e04800000000024756388760eaf8000000001cc540fc92f3eb3 <|
  0x800000000015516981b6003e800000000015655a2b7414b98000000000000000afb873dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4762` pass. -/
theorem node4762_first : firstCheck 4762 node4762 = true := by
  cega

/-- The fields `13` to `24` of the node `4762` pass. -/
theorem node4762_second : fieldsCheck 13 12 4762 node4762 = true := by
  cega

/-- The stored value of the node `4763`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4763 : ℕ :=
  consChunk 288 0x7fffffffffffd633c29f49737fffffffffff80771acac55c8000000000005ed09d1a95e9 <|
  consChunk 288 0x7fffffffffffe9db58a13b9b800000000000260359c303fb800000000000182ff256f3d5 <|
  consChunk 288 0x800000000000132438cde90c7ffffffffffff6bf5ae6254c8000000000000a03f1cf6e68 <|
  consChunk 288 0x7ffffffffffffcde98e6e00780000000000004cbf5f5ad607ffffffffffff68954f35a7f <|
  consChunk 288 0x800000000000042d1ab3e74d800000000000039df797ed6f7ffffffffffff5a40715df1c <|
  consChunk 288 0x7fffffffffffff92cf3b31447ffffffffffffb524b9b95e07ffffffffffffe37e5e27475 <|
  consChunk 288 0x7ffffffffffffec0a4f8a7ef7ffffffffffffa981ad9ccb1800000000000022fb497cbcb <|
  consChunk 288 0x80000000000002d55ddfeb9280000000000002fd817494c280000000000002cc6baaf8cd <|
  consChunk 288 0x80000007463e611fe34bf796800000041bbe30e1322644a27ffffffffffffe886da7cdd9 <|
  consChunk 288 0x800000010369510b2d51d941800000014fef2a2dfe2e9c4f800000035db68f04e8eac065 <|
  consChunk 288 0x800000000a9d15b737c5c77780000000526306f9a4856b6380000000af26cca6caec6d40 <|
  consChunk 288 0x800000000f1c01a0d09eed99800000002719814b882f08c3800000004088ab7948b9eebc <|
  consChunk 288 0x800000000618587e36f2180e800000000dd86a78b60c3f7980000000052973dbac78c6e4 <|
  consChunk 288 0x80000000064f02784e325de680000000001b54998327d1f68000000008be10c4bb21cae2 <|
  consChunk 288 0x8000000003cf38d39de3a9af8000000003b9b3567294fe588000000000ceefe1a97cee49 <|
  consChunk 288 0x80000000003ffbba9e2d57ed8000000003356f40cebbddfd80000000001fa4d6ffb94b07 <|
  consChunk 288 0x800000000000011c70b3bad7800000000022e264a915f91d8000000001d2820015b5ce0e <|
  0x800000000015719262b2c4e78000000000158503dd2ff67a8000000000000000b2ee9add

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4763` pass. -/
theorem node4763_first : firstCheck 4763 node4763 = true := by
  cega

/-- The fields `13` to `24` of the node `4763` pass. -/
theorem node4763_second : fieldsCheck 13 12 4763 node4763 = true := by
  cega

/-- The stored value of the node `4764`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4764 : ℕ :=
  consChunk 288 0x7fffffffffffd430c21dc89c7fffffffffff7c0c532b2f6580000000000061b291ee3a3f <|
  consChunk 288 0x7fffffffffffe90099c1521a800000000000279032c2fe20800000000000198ae2c663d1 <|
  consChunk 288 0x80000000000013ebff468b757ffffffffffff656e50daed78000000000000ab24cc00ab6 <|
  consChunk 288 0x7ffffffffffffc9b953f9cf08000000000000528517128a77ffffffffffff63bed33ac57 <|
  consChunk 288 0x80000000000004480ca00f9e80000000000003cd5185a0967ffffffffffff547749ae998 <|
  consChunk 288 0x7fffffffffffffb45faec7897ffffffffffffb195cb0fb277ffffffffffffe1d2c964857 <|
  consChunk 288 0x7ffffffffffffed45765f7687ffffffffffffa5c5eae3166800000000000024592b83226 <|
  consChunk 288 0x80000000000002fc35fa42e7800000000000031b6bf000a680000000000002df9c772213 <|
  consChunk 288 0x800000075d7092d60d23c5f0800000042580c7485e14b1307ffffffffffffe99ff202b2a <|
  consChunk 288 0x800000010608790b6fa0e44c80000001518ee02f265781ec800000036191e9b964c079be <|
  consChunk 288 0x800000000ac9c06cbe01aea08000000052c02058def1afbd80000000afef1af6b1f7c9e1 <|
  consChunk 288 0x800000000f335ddadb5e794280000000272f49d4e1d2606f800000004133bd2fc10e3c30 <|
  consChunk 288 0x8000000006212e193337998c800000000e03b7f359c5da1b800000000536dde2c8db668e <|
  consChunk 288 0x80000000065adadd21ed708280000000001d0c8132c70c008000000008bc0534dab935c6 <|
  consChunk 288 0x8000000003df3c9ef09411e28000000003bd6794c62c8e698000000000cf95f7dd8b2fd1 <|
  consChunk 288 0x8000000000436f96ef920543800000000333c927eabeb3a580000000001e44eb975143e0 <|
  consChunk 288 0x800000000000012457b73b8d80000000002153124f2669a88000000001d9165eb0c2bb3f <|
  0x8000000000159227313482c2800000000015a5125f9ff50b8000000000000000b65d69d9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4764` pass. -/
theorem node4764_first : firstCheck 4764 node4764 = true := by
  cega

/-- The fields `13` to `24` of the node `4764` pass. -/
theorem node4764_second : fieldsCheck 13 12 4764 node4764 = true := by
  cega

/-- The stored value of the node `4765`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4765 : ℕ :=
  consChunk 288 0x7fffffffffffd21a6d1c37e27fffffffffff777caf57d04980000000000064ae5fb579ee <|
  consChunk 288 0x7fffffffffffe81e574eda6b800000000000292a7c7dc5798000000000001af31979249b <|
  consChunk 288 0x80000000000014b9cf926fe97ffffffffffff5eb1fb9ed138000000000000b686326517e <|
  consChunk 288 0x7ffffffffffffc5606ed494b80000000000005895c3b752c7ffffffffffff5ebd410b697 <|
  consChunk 288 0x8000000000000463e7d0f98180000000000003fe8e3df0fc7ffffffffffff4e91fa91149 <|
  consChunk 288 0x7fffffffffffffd83b3383eb7ffffffffffffaddae953b627ffffffffffffe020dc577ae <|
  consChunk 288 0x7ffffffffffffee9aa542eaa7ffffffffffffa1fdbdedf7f800000000000025c67a17ea3 <|
  consChunk 288 0x800000000000032505a20de6800000000000033921c7946f80000000000002f393b221bc <|
  consChunk 288 0x800000077529fd2bf7bd1ca2800000042f82faa8f497b7e87ffffffffffffeaccbfba2a8 <|
  consChunk 288 0x8000000108b7ea3d31b9d65a80000001533d8305d63ecd178000000365876d37eea9acf7 <|
  consChunk 288 0x800000000af7d2cadb8fe5d9800000005321ddcd7203294f80000000b0bb0b859963753c <|
  consChunk 288 0x800000000f4c6cfdf1c9a2278000000027454af4aecd20c68000000041e1f660b4534525 <|
  consChunk 288 0x80000000062a4ac3fb277457800000000e2f135e86137ab6800000000544e3bba219d2eb <|
  consChunk 288 0x80000000066767f239c315df80000000001ed1e6a1c5eeec8000000008b9dfd2aa8529b8 <|
  consChunk 288 0x8000000003ef349132941dff8000000003c121ccd5db68cf8000000000d07d4f47458b66 <|
  consChunk 288 0x800000000046dd610d1dbb5180000000033227dfe4d7e2d880000000001cf2bdfb9602dd <|
  consChunk 288 0x800000000000012c7a44cd3580000000001fca8c87f1b39b8000000001e0130efcaf3438 <|
  0x800000000015b329ccbacea5800000000015c58757686f968000000000000000b9e04a6d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4765` pass. -/
theorem node4765_first : firstCheck 4765 node4765 = true := by
  cega

/-- The fields `13` to `24` of the node `4765` pass. -/
theorem node4765_second : fieldsCheck 13 12 4765 node4765 = true := by
  cega

/-- The stored value of the node `4766`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4766 : ℕ :=
  consChunk 288 0x7fffffffffffcff0694c2aad7fffffffffff72c7852e047780000000000067c49fff59c6 <|
  consChunk 288 0x7fffffffffffe7347248a55a8000000000002ad273ea5af38000000000001c68d7b62fee <|
  consChunk 288 0x800000000000158dba83fab27ffffffffffff57c010bbcd98000000000000c26661faacd <|
  consChunk 288 0x7ffffffffffffc0de7add19c80000000000005ef387a9b447ffffffffffff598f8c645be <|
  consChunk 288 0x8000000000000480b9d7ae1e8000000000000431b735bc117ffffffffffff48911a5d1b7 <|
  consChunk 288 0x7ffffffffffffffe6ed5f79f7ffffffffffffa9f2c7442a47ffffffffffffde69194e607 <|
  consChunk 288 0x7fffffffffffff00a6cf484d7ffffffffffff9e2a4893165800000000000027439cb9571 <|
  consChunk 288 0x800000000000034fd2f7384680000000000003568e1c46b98000000000000308630688a3 <|
  consChunk 288 0x800000078d6c0d518fa4c8ac8000000439c60441d52e42387ffffffffffffec0d22147b9 <|
  consChunk 288 0x800000010b77d3cca057ff488000000154fb5b9c07c34af78000000369979444c428e7b6 <|
  consChunk 288 0x800000000b274e75346a587280000000538864e3ca28142480000000b18aa6b927ef21a0 <|
  consChunk 288 0x800000000f6740919dab482180000000275b8a32908f49848000000042934fb793d421c0 <|
  consChunk 288 0x800000000633afe60bb5430a800000000e5a6fdcc1c0733580000000055386953a8b4a58 <|
  consChunk 288 0x800000000674b06dd21d6656800000000020a38134178bec8000000008b7a4d14e0a5814 <|
  consChunk 288 0x8000000003ff169888dde3d98000000003c4e22be281e45b8000000000d1aa8c027bf703 <|
  consChunk 288 0x80000000004a40c712029f008000000003308f5dcc48b17980000000001bb15276bd10c6 <|
  consChunk 288 0x8000000000000134da0aa0ae80000000001e4be2612756a48000000001e779acc7aed0b5 <|
  0x800000000015d49c0bc6a414800000000015e6645ec211f28000000000000000bda4b9e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4766` pass. -/
theorem node4766_first : firstCheck 4766 node4766 = true := by
  cega

/-- The fields `13` to `24` of the node `4766` pass. -/
theorem node4766_second : fieldsCheck 13 12 4766 node4766 = true := by
  cega

/-- The stored value of the node `4767`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4767 : ℕ :=
  consChunk 288 0x7fffffffffffcdb25c9c6f1d7fffffffffff6dec2d4436208000000000006af5ed369a5a <|
  consChunk 288 0x7fffffffffffe642caaf8bb28000000000002c88566afb408000000000001dec5f90f9f7 <|
  consChunk 288 0x8000000000001667d167dead7ffffffffffff5097f41dc6d8000000000000cec88774132 <|
  consChunk 288 0x7ffffffffffffbc331444951800000000000065a098bec907ffffffffffff54348c1c342 <|
  consChunk 288 0x800000000000049e921bd6f18000000000000466d57c77737ffffffffffff42753c51dfe <|
  consChunk 288 0x800000000000002707a19b8d7ffffffffffffa5dc1251bd27ffffffffffffdcac147b4d8 <|
  consChunk 288 0x7fffffffffffff1954bc26987ffffffffffff9a4cb151524800000000000028d0f92ff2c <|
  consChunk 288 0x800000000000037ca3105c2080000000000003739ad82427800000000000031e1d8abb10 <|
  consChunk 288 0x80000007a63811d30b9a3a6a80000004444b1f6d410814177ffffffffffffed60e909162 <|
  consChunk 288 0x800000010e48631e98cc01a88000000156c8b1e0cecea245800000036dc2d534c8fff3d6 <|
  consChunk 288 0x800000000b5834aca754af828000000053f3dbe2c2b4b82280000000b25df565ee032239 <|
  consChunk 288 0x800000000f83ea8a458fedba8000000027720dd106956cdc800000004347c17afa503f6c <|
  consChunk 288 0x80000000063d5ecf6c03bacd800000000e85c0b01418261b800000000562c75750fa1146 <|
  consChunk 288 0x800000000682bb1d012ca7708000000000227fe62c63e80d8000000008b558b243adb17c <|
  consChunk 288 0x80000000040ed899f8cb07168000000003c8a8e204ba38778000000000d32251d4ddbf40 <|
  consChunk 288 0x80000000004d955dc876c70480000000032f03bd77f1434680000000001a83c2612a30b2 <|
  consChunk 288 0x800000000000013d78c02d3b80000000001cda0cc124a74a8000000001ef4b85ecc6a3aa <|
  0x800000000015f67fbb503a1c80000000001607ab04eaa3878000000000000000c175aa39

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4767` pass. -/
theorem node4767_first : firstCheck 4767 node4767 = true := by
  cega

/-- The fields `13` to `24` of the node `4767` pass. -/
theorem node4767_second : fieldsCheck 13 12 4767 node4767 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
