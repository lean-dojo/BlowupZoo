/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0552
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4512` to `4519` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4512` to `4519`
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

* `node4512` to `node4519`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4512_first`, `_second` to `node4519_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4512`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4512 : ℕ :=
  consChunk 288 0x8000000000000081fc48eb038000000000000134c497549d7ffffffffffffdea2eb75d08 <|
  consChunk 288 0x800000000000009bb055bb2d7fffffffffffff3d6761e6c67fffffffffffff7068b70ba2 <|
  consChunk 288 0x7fffffffffffffe05bbfaf168000000000000010d98f01c17fffffffffffffc7e0e27e81 <|
  consChunk 288 0x800000000000001e9f3bac9f7fffffffffffffb9e6077137800000000000003d3d6a44d6 <|
  consChunk 288 0x7ffffffffffffffc5be2c5f27ffffffffffffff1e5d05e2b800000000000001ed42ec0b4 <|
  consChunk 288 0x8000000000000002e5bc86b2800000000000001755643bfb8000000000000012c77534f2 <|
  consChunk 288 0x8000000000000010c0ea9ba4800000000000001de0ab51507fffffffffffffea8510bdb9 <|
  consChunk 288 0x7ffffffffffffffae8b51fd7800000000000000aa5b429327fffffffffffffef708beb48 <|
  consChunk 288 0x800000038da58a013b4f2ff3800000044e6d2c97a9395c44800000000000000c28ba6277 <|
  consChunk 288 0x8000000090beb10e1e205c5a800000010c1875733053fc848000000227b5d9141d5797d4 <|
  consChunk 288 0x8000000006d1ef041d673d0f800000003daaba68defb6f1980000000603603e72da44744 <|
  consChunk 288 0x800000000b30450ca9d364a080000000162ebe16d9c5d5128000000029cecff05c039c5f <|
  consChunk 288 0x8000000004134f7029a1850c8000000006e4e8a28aed5010800000000325344623c9b62c <|
  consChunk 288 0x800000000428ad9e5dab7d3980000000002d7337080eb8838000000006000046413ec80d <|
  consChunk 288 0x8000000001ea71ccccc0d7298000000001e84471dbb3c71a8000000000f5df7d66e37e69 <|
  consChunk 288 0x800000000023b987bf188a6b80000000027b6453701b7104800000000064acf2a192ba55 <|
  consChunk 288 0x80000000000000017365433e80000000000effd81373c85d80000000012fd8662e22fcfb <|
  0x80000000000a1d5e63540ad480000000000a1b544d005aac80000000000000000818b53d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4512` pass. -/
theorem node4512_first : firstCheck 4512 node4512 = true := by
  cega

/-- The fields `13` to `24` of the node `4512` pass. -/
theorem node4512_second : fieldsCheck 13 12 4512 node4512 = true := by
  cega

/-- The stored value of the node `4513`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4513 : ℕ :=
  consChunk 288 0x800000000000006f3f5fd938800000000000011ce1aacbc37ffffffffffffe01afe0c0b8 <|
  consChunk 288 0x8000000000000093ed2ec6e67fffffffffffff4556b61c757fffffffffffff7bbeab4385 <|
  consChunk 288 0x7fffffffffffffe4fdc40527800000000000000ea26ee6c87fffffffffffffcec5feeb3a <|
  consChunk 288 0x800000000000001d1039d1fd7fffffffffffffbc2e3b3243800000000000003ab4092f12 <|
  consChunk 288 0x7ffffffffffffffe97bc529f7ffffffffffffff36124dd53800000000000001c05ec3d8b <|
  consChunk 288 0x8000000000000002feb58452800000000000001630954b888000000000000012e36721fe <|
  consChunk 288 0x80000000000000115ee706e7800000000000001d71142d597fffffffffffffebbe089294 <|
  consChunk 288 0x7ffffffffffffffbf7b4b054800000000000000a4b04fec67ffffffffffffff0fe2de705 <|
  consChunk 288 0x80000003897f95a4a64633c78000000448f80e0efbeb42e6800000000000000cc6ee82f5 <|
  consChunk 288 0x800000009038be7f7964e02a800000010b525c0b1fa731638000000225dc9a72f003b7c0 <|
  consChunk 288 0x8000000006cce63c1a18867c800000003d86803864126e8d800000005fe2c74d98a2862f <|
  consChunk 288 0x800000000b23f53eb8b9f90d8000000016155a1d09f95fd48000000029aaccc238d1afc3 <|
  consChunk 288 0x80000000040f3323400d81ec8000000006e20f9fcad0424380000000032332a38f675915 <|
  consChunk 288 0x80000000042548bdc742eb8680000000002d49b56ba8b1a88000000005fece5f151b2a1f <|
  consChunk 288 0x8000000001e7f7698ee5fbba8000000001e7c7ed884d22538000000000f370b5796c2ffc <|
  consChunk 288 0x8000000000229744db67265e800000000278556c244e8cb7800000000064acd11be05347 <|
  consChunk 288 0x80000000000000017a4697e080000000000f6aaadb4d5e2a80000000012f7c2b3b90dc48 <|
  0x80000000000a1a6fd5bab97f80000000000a185855738aa18000000000000000082cf21c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4513` pass. -/
theorem node4513_first : firstCheck 4513 node4513 = true := by
  cega

/-- The fields `13` to `24` of the node `4513` pass. -/
theorem node4513_second : fieldsCheck 13 12 4513 node4513 = true := by
  cega

/-- The stored value of the node `4514`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4514 : ℕ :=
  consChunk 288 0x800000000000005c651e78628000000000000104c2a289647ffffffffffffe197aa9362c <|
  consChunk 288 0x800000000000008c1739e7b17fffffffffffff4d520e2dff7fffffffffffff871e76f4c6 <|
  consChunk 288 0x7fffffffffffffe9a01e990a800000000000000c68a044c57fffffffffffffd5b6cf9408 <|
  consChunk 288 0x800000000000001b7ae73c417fffffffffffffbe800591e1800000000000003828ddcb36 <|
  consChunk 288 0x8000000000000000d1bfa3737ffffffffffffff4decfa03a80000000000000192fe3f4e4 <|
  consChunk 288 0x80000000000000031289e09780000000000000150e1b911f8000000000000012fc9c3f9d <|
  consChunk 288 0x8000000000000011f8e02153800000000000001cfcabf5517fffffffffffffecfb002cab <|
  consChunk 288 0x7ffffffffffffffd044ea0ff8000000000000009ea420d147ffffffffffffff2939d1db6 <|
  consChunk 288 0x800000038562ff7562bec6c58000000443869b5f7c807707800000000000000d63998f28 <|
  consChunk 288 0x800000008fb48f5544747a1d800000010a9029f0796d8ac180000002240c7abe263beae0 <|
  consChunk 288 0x8000000006c7f471be02e72b800000003d63368f3c0c92f4800000005f90dfc856d4550e <|
  consChunk 288 0x800000000b17cf49db69eb6e8000000015fc3f821aa53d948000000029873097709d6580 <|
  consChunk 288 0x80000000040b286e59e60e6d8000000006df68c22f38045180000000032149729d5c57bd <|
  consChunk 288 0x800000000421e19e25a99f3f80000000002d1db1c41eeab68000000005fda101c1bea02d <|
  consChunk 288 0x8000000001e5864190f7f0f28000000001e74e5ecef9c6228000000000f103754a4605b9 <|
  consChunk 288 0x8000000000217a6b0cc05e91800000000275594b30ded788800000000064a1cd2ffb9995 <|
  consChunk 288 0x80000000000000018148f77080000000000fd958317f71b680000000012f30746264387f <|
  0x80000000000a1763c34d4fc780000000000a153eaf7f65f780000000000000000841536a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4514` pass. -/
theorem node4514_first : firstCheck 4514 node4514 = true := by
  cega

/-- The fields `13` to `24` of the node `4514` pass. -/
theorem node4514_second : fieldsCheck 13 12 4514 node4514 = true := by
  cega

/-- The stored value of the node `4515`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4515 : ℕ :=
  consChunk 288 0x80000000000000496e940aa280000000000000ec685e89f27ffffffffffffe318e78739f <|
  consChunk 288 0x80000000000000842ed79bd47fffffffffffff5558f26ce97fffffffffffff92874a60e1 <|
  consChunk 288 0x7fffffffffffffee425a85bc800000000000000a2c52f6367fffffffffffffdcb2d22e90 <|
  consChunk 288 0x8000000000000019df590de37fffffffffffffc0db665c4880000000000000359c02c53f <|
  consChunk 288 0x800000000000000309876e107ffffffffffffff65ec4c84680000000000000165263f3c2 <|
  consChunk 288 0x80000000000000032146101f8000000000000013ee104a04800000000000001312fbf698 <|
  consChunk 288 0x80000000000000128eac0568800000000000001c832f83897fffffffffffffee3beb9a85 <|
  consChunk 288 0x7ffffffffffffffe0e21a6198000000000000009839169077ffffffffffffff430b68f7f <|
  consChunk 288 0x8000000381503a32dc766c14800000043e194bb4623a564c800000000000000dfe64e51c <|
  consChunk 288 0x800000008f3237cf65b41b648000000109d1fb517280ac3f800000022245bc585c8f9772 <|
  consChunk 288 0x8000000006c31b346ff73f46800000003d40eba0241a4c2a800000005f40619ae08dd34e <|
  consChunk 288 0x800000000b0bd6cd5bd04b768000000015e373b283376b34800000002964050c61fcb228 <|
  consChunk 288 0x8000000004072f58a1e697a88000000006dcf67b7bca104380000000031f7a39e855b318 <|
  consChunk 288 0x80000000041e791eafe4db9d80000000002cef62b5dfa2608000000005fc78b7004e24e0 <|
  consChunk 288 0x8000000001e31e84bda032978000000001e6d7c64baea6388000000000ee992157233d5b <|
  consChunk 288 0x8000000000206393721e204d800000000272718c6b479f738000000000648b8522aa2a04 <|
  consChunk 288 0x8000000000000001886cfbe38000000000104b273420297180000000012ef449325b5aae <|
  0x80000000000a143a22a1d56e80000000000a12075147561180000000000000000855d968

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4515` pass. -/
theorem node4515_first : firstCheck 4515 node4515 = true := by
  cega

/-- The fields `13` to `24` of the node `4515` pass. -/
theorem node4515_second : fieldsCheck 13 12 4515 node4515 = true := by
  cega

/-- The stored value of the node `4516`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4516 : ℕ :=
  consChunk 288 0x80000000000000365cda17b080000000000000d3d3cbc3027ffffffffffffe49eaa9e0c5 <|
  consChunk 288 0x800000000000007c346a77787fffffffffffff5d6ae80b897fffffffffffff9df84f9608 <|
  consChunk 288 0x7ffffffffffffff2e40542de8000000000000007edb6ae877fffffffffffffe3b983c1ca <|
  consChunk 288 0x80000000000000183da39f2a7fffffffffffffc3405f6ec080000000000000330d8eed6d <|
  consChunk 288 0x80000000000000053eb0a8df7ffffffffffffff7e0f5634880000000000000136db99987 <|
  consChunk 288 0x80000000000000032afc9c838000000000000012d08ba1ab800000000000001326722a7b <|
  consChunk 288 0x8000000000000013201eccea800000000000001c045a2a3a7fffffffffffffef80bb3e36 <|
  consChunk 288 0x7fffffffffffffff14ca23f58000000000000009171942df7ffffffffffffff5d5521f3e <|
  consChunk 288 0x800000037d47c5994b9fadee8000000438b0a095738c4f5b800000000000000e96fc9ef8 <|
  consChunk 288 0x800000008eb1d12a86ba54f4800000010917f45b379c6fea800000022088adf5d92bb5e0 <|
  consChunk 288 0x8000000006be5c598e5c0822800000003d1faffdf446b134800000005ef16479bc74f520 <|
  consChunk 288 0x800000000b000ff1487a75f18000000015cafd15393c6dfa800000002941557d0cf63384 <|
  consChunk 288 0x80000000040347fab1916ff48000000006dabb8fcf8bd96680000000031dc6b18d05f19d <|
  consChunk 288 0x80000000041b105a577ee56c80000000002cbf014d8278668000000005fb566795960a5a <|
  consChunk 288 0x8000000001e0c0768b0541c08000000001e66430fca2aa868000000000ec33260d12571f <|
  consChunk 288 0x80000000001f53509fdf697f80000000026f9fe71cdc2f72800000000064699ca16229cc <|
  consChunk 288 0x80000000000000018fb3422b800000000010bf5f015b67ec80000000012ec6b55baf4f95 <|
  0x80000000000a10f2f47f74ef80000000000a0eb23b1fd23e8000000000000000086a8452

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4516` pass. -/
theorem node4516_first : firstCheck 4516 node4516 = true := by
  cega

/-- The fields `13` to `24` of the node `4516` pass. -/
theorem node4516_second : fieldsCheck 13 12 4516 node4516 = true := by
  cega

/-- The stored value of the node `4517`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4517 : ℕ :=
  consChunk 288 0x800000000000002331042ccc80000000000000bb05d25ec57ffffffffffffe628e9d1fa4 <|
  consChunk 288 0x8000000000000074284cf4c17fffffffffffff65877cc1807fffffffffffffa970b81ef6 <|
  consChunk 288 0x7ffffffffffffff784b5cdeb8000000000000005acf829b87fffffffffffffeaca68f437 <|
  consChunk 288 0x800000000000001695d7fc7a7fffffffffffffc5aef9144380000000000000307d8f73c9 <|
  consChunk 288 0x800000000000000770ddd30f7ffffffffffffff96550ad468000000000000010822e059f <|
  consChunk 288 0x80000000000000032fc7bacb8000000000000011b5a20b0b800000000000001336ef7799 <|
  consChunk 288 0x8000000000000013ad0abc81800000000000001b7fe39dfc7ffffffffffffff0c95d494c <|
  consChunk 288 0x800000000000000017e43a298000000000000008a4ffbab97ffffffffffffff78144c613 <|
  consChunk 288 0x80000003794a183b485dde9a80000004334d0f93b6c0b009800000000000000f2d0fe757 <|
  consChunk 288 0x800000008e3374067cfcee37800000010862385ab0c142d7800000021ed59a69e9a5ba65 <|
  consChunk 288 0x8000000006b9b9944c77b61c800000003cff9320d37310f8800000005ea3fefad51b8517 <|
  consChunk 288 0x800000000af47ea1437360c28000000015b2e1985a0e76d080000000291f2c6a8c81b811 <|
  consChunk 288 0x8000000003ff727a8e43c7db8000000006d8ba7bd1cc65b480000000031c308260af0d02 <|
  consChunk 288 0x800000000417a86d13de2bd980000000002c8cc1f4270b708000000005fa3ada3be63a8c <|
  consChunk 288 0x8000000001de6c465929be868000000001e5f3b4e66e79bc8000000000e9d2d0f6f03e92 <|
  consChunk 288 0x80000000001e4a3523120d7480000000026ce60bdcff8b648000000000643bcce77131b5 <|
  consChunk 288 0x8000000000000001971c6a44800000000011354430cac73280000000012ea6bd15d0673b <|
  0x80000000000a0d8e24eb5f8580000000000a0b3f58985b778000000000000000087f546a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4517` pass. -/
theorem node4517_first : firstCheck 4517 node4517 = true := by
  cega

/-- The fields `13` to `24` of the node `4517` pass. -/
theorem node4517_second : fieldsCheck 13 12 4517 node4517 = true := by
  cega

/-- The stored value of the node `4518`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4518 : ℕ :=
  consChunk 288 0x800000000000000fec12112080000000000000a1ff463f717ffffffffffffe7b79c486b6 <|
  consChunk 288 0x800000000000006c0ac9bb5c7fffffffffffff6dae50008f7fffffffffffffb4efc84f46 <|
  consChunk 288 0x7ffffffffffffffc24117b2e80000000000000036a3f355e7ffffffffffffff1e51402bb <|
  consChunk 288 0x8000000000000014e8028efa7fffffffffffffc82744914b800000000000002dec044a29 <|
  consChunk 288 0x80000000000000099fb8e8fe7ffffffffffffffaebc5aead800000000000000d900418ca <|
  consChunk 288 0x80000000000000032fc9b4c180000000000000109d6226ee8000000000000013446892f2 <|
  consChunk 288 0x8000000000000014354140be800000000000001af57ec52b7ffffffffffffff215bf9bff <|
  consChunk 288 0x8000000000000001170dd85c80000000000000082d6b7cb17ffffffffffffff934627f18 <|
  consChunk 288 0x8000000375578b8e68d913d0800000042deeeeca93e959ac800000000000000fc050a9f7 <|
  consChunk 288 0x800000008db73303cccf7b378000000107b0e12b50476298800000021d2cb9714e627c32 <|
  consChunk 288 0x8000000006b53415beba852d800000003ce0a02dd4e09d66800000005e58424f9e8f39e3 <|
  consChunk 288 0x800000000ae925d94622cbfe80000000159b255fb095a1ba8000000028fd911964ff04dd <|
  consChunk 288 0x8000000003fbaf04cc3c5fc78000000006d6f4e6c3e0fea880000000031ab9089f7b6f07 <|
  consChunk 288 0x800000000414423b1228f5ce80000000002c58cf3596a64d8000000005f9263af5b370a6 <|
  consChunk 288 0x8000000001dc21ed7ddd39a38000000001e5866bdfed10488000000000e77930b9a633cd <|
  consChunk 288 0x80000000001d48d77dfa127f80000000026a45842b6862a880000000006401f1eb332799 <|
  consChunk 288 0x80000000000000019ea91745800000000011ac1613b69a8b80000000012e9350b5e983d6 <|
  0x80000000000a0a0bc43c0a7980000000000a07aeb9922f458000000000000000089449ed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4518` pass. -/
theorem node4518_first : firstCheck 4518 node4518 = true := by
  cega

/-- The fields `13` to `24` of the node `4518` pass. -/
theorem node4518_second : fieldsCheck 13 12 4518 node4518 = true := by
  cega

/-- The stored value of the node `4519`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4519 : ℕ :=
  consChunk 288 0x7ffffffffffffffc8ee77dde8000000000000088c0dd38ac7ffffffffffffe94abae5784 <|
  consChunk 288 0x8000000000000063dc1819a17fffffffffffff75df17ac6b7fffffffffffffc074dda9d4 <|
  consChunk 288 0x8000000000000000c1cd5a9f800000000000000125ae03687ffffffffffffff909270a8c <|
  consChunk 288 0x8000000000000013342b3fca7fffffffffffffcaa95c4757800000000000002b58df7eef <|
  consChunk 288 0x800000000000000bcaf398757ffffffffffffffc7444dc49800000000000000a97787ceb <|
  consChunk 288 0x80000000000000032b2c0a01800000000000000f87d3ad9680000000000000134ed4ef74 <|
  consChunk 288 0x8000000000000014b8948c32800000000000001a64d9ba577ffffffffffffff365d19f6a <|
  consChunk 288 0x800000000000000211e8730e8000000000000007b08501967ffffffffffffffaee7f7be5 <|
  consChunk 288 0x8000000371704e77dd7b6dc0800000042896686b26b7d50c80000000000000105072bb73 <|
  consChunk 288 0x800000008d3d16c0ca5fe144800000010703f8cad72d1954800000021b8e24bedce7b656 <|
  consChunk 288 0x8000000006b0cc49be4d62f3800000003cc2dbb2cbfda6ac800000005e0e3735176a2e04 <|
  consChunk 288 0x800000000ade072aa46479cc800000001583c9dcfe4a1b078000000028dc85eb66ec7501 <|
  consChunk 288 0x8000000003f7fdc45b4a6e6d8000000006d56b3f3dfad0a180000000031961272e2b5ea9 <|
  consChunk 288 0x800000000410de4600763d6180000000002c2347819309d38000000005f817c61e143108 <|
  consChunk 288 0x8000000001d9e11a5f37797a8000000001e51c6da7c075fd8000000000e527026e4d3b40 <|
  consChunk 288 0x80000000001c4fd2ae26a58a800000000267bf9a63ea9fc4800000000063bc11b02393c3 <|
  consChunk 288 0x8000000000000001a659ef6d800000000012230cbd92a26a80000000012e8b42718068d4 <|
  0x80000000000a066bc710fb5580000000000a040052358709800000000000000008a9651c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4519` pass. -/
theorem node4519_first : firstCheck 4519 node4519 = true := by
  cega

/-- The fields `13` to `24` of the node `4519` pass. -/
theorem node4519_second : fieldsCheck 13 12 4519 node4519 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
