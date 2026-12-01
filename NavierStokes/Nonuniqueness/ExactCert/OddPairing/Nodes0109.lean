/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0097
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `872` to `879` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `872` to `879`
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

* `node0872` to `node0879`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0872_first`, `_second` to `node0879_first`, `_second`: the two tests of a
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

/-- The stored value of the node `872`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0872 : ℕ :=
  consChunk 288 0x80000000000052299725c203800000000000eda0468baa907ffffffffffec3949e150635 <|
  consChunk 288 0x8000000000003c45f0a15f7c7fffffffffffca90e5a23e277fffffffffffbc398e20d45a <|
  consChunk 288 0x7fffffffffffd1189f59d430800000000000134c8cdda23b7ffffffffffff4d42979a0c0 <|
  consChunk 288 0x80000000000012d20a53d2127fffffffffffee86448d5a9880000000000006f08bcc2944 <|
  consChunk 288 0x80000000000001883f88ec567ffffffffffff60442b246bf8000000000000d2bf6bae741 <|
  consChunk 288 0x7ffffffffffff32ad4af91cc800000000000117cceeac9c1800000000000009293ec8727 <|
  consChunk 288 0x7ffffffffffffab0b3878b337ffffffffffffdad808120d27ffffffffffffb2c541acf2b <|
  consChunk 288 0x7ffffffffffffa606bc1e9bf80000000000004db2d88d0207ffffffffffff63c8aea654e <|
  consChunk 288 0x8000000002cae20f184e97ed8000000004056f5f9fdaed70800000000000014ee8e06524 <|
  consChunk 288 0x80000000001df2993d38a7d480000000002711bd8f3b4bac8000000000dcb19381bd0ff4 <|
  consChunk 288 0x80000000003499261ffa797380000000007ab7d62c9350468000000000646ceef6fd1aec <|
  consChunk 288 0x80000000000d782e60d1d605800000000044d2f839c4ce6f80000000007ff00255d3bc21 <|
  consChunk 288 0x80000000000120f108a85781800000000004062b219fbd6c800000000013fc6753a33dff <|
  consChunk 288 0x800000000011b6f01dc8333c8000000000008bcb8e3c6cd780000000001f0cf3c056a10f <|
  consChunk 288 0x80000000001526d03afc9fe2800000000008d97111f7579e80000000001a3fc316b8b0ae <|
  consChunk 288 0x80000000000b1d89bcd5025d80000000000ebdd607db34918000000000055b4ee952f9a2 <|
  consChunk 288 0x8000000000001dd37e21cde8800000000002d44d677482428000000000100a91fbbf8345 <|
  0x800000000000db3e73eb3423800000000003666659792c1680000000000000051556b8af

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `872` pass. -/
theorem node0872_first : firstCheck 872 node0872 = true := by
  cega

/-- The fields `13` to `24` of the node `872` pass. -/
theorem node0872_second : fieldsCheck 13 12 872 node0872 = true := by
  cega

/-- The stored value of the node `873`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0873 : ℕ :=
  consChunk 288 0x800000000000548ecd7ec60d800000000000f4f294a156f87ffffffffffeba76197cc81f <|
  consChunk 288 0x8000000000003d9fbe17c0477fffffffffffc898b9a551797fffffffffffba600c86c3a6 <|
  consChunk 288 0x7fffffffffffcfc64fbef98f80000000000013bfecc5f7d77ffffffffffff41de28dcd7c <|
  consChunk 288 0x80000000000013688ee5259a7fffffffffffed910c67b21c80000000000006f166fcac39 <|
  consChunk 288 0x800000000000013cf234f6ca7ffffffffffff5adcfc8d0f28000000000000d0326f0e85b <|
  consChunk 288 0x7ffffffffffff2fa19f51785800000000000120fb41a7e3c800000000000004dee1be464 <|
  consChunk 288 0x7ffffffffffffacd60dc8aff7ffffffffffffd59b7f3d4b27ffffffffffffaee73aec071 <|
  consChunk 288 0x7ffffffffffffa8bb32d6afc800000000000050f74774a137ffffffffffff59e8e6c771e <|
  consChunk 288 0x8000000002c1f3daa53cb5fc8000000003f5b50c702d91cd80000000000001b208df693e <|
  consChunk 288 0x80000000001be81741f6d5718000000000282713b1f40fb58000000000dc3ff7cee50343 <|
  consChunk 288 0x800000000034a2c3e77a807480000000007734bb68ae6a1c80000000005fe648927a16b8 <|
  consChunk 288 0x80000000000e52984f52299d800000000046bf92eccb9e4280000000007fa15d0e47a480 <|
  consChunk 288 0x80000000000124c2d8c98cec800000000003a93524f4f993800000000013fff4e682341c <|
  consChunk 288 0x800000000011b01bfa3720618000000000007b6089b0e5b980000000001d8b9a8cd2470b <|
  consChunk 288 0x8000000000162a31e1ac7118800000000008acf2f4abbe708000000000196fd588eb36a9 <|
  consChunk 288 0x80000000000b3367d5d7785080000000000ef3138c0d0f3b800000000004c2ffb72033c1 <|
  consChunk 288 0x8000000000001eb70f186b7c800000000002ef8003e4d92080000000000fdc17b852fa27 <|
  0x800000000000da520c02704780000000000373385823edb880000000000000052ca83a80

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `873` pass. -/
theorem node0873_first : firstCheck 873 node0873 = true := by
  cega

/-- The fields `13` to `24` of the node `873` pass. -/
theorem node0873_second : fieldsCheck 13 12 873 node0873 = true := by
  cega

/-- The stored value of the node `874`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0874 : ℕ :=
  consChunk 288 0x8000000000005700020052ba800000000000fc90c650b1e87ffffffffffeb11cf802a8a3 <|
  consChunk 288 0x8000000000003efe3c9f36437fffffffffffc68d788c3f1b7fffffffffffb8745437946f <|
  consChunk 288 0x7fffffffffffce70f4e8f8fa80000000000014370267ac8c7ffffffffffff35911869ff6 <|
  consChunk 288 0x80000000000013feaffab22a7fffffffffffec93c6472be980000000000006f8232e4897 <|
  consChunk 288 0x80000000000000e7efcd7b7c7ffffffffffff5555c8f82678000000000000cd754ba294d <|
  consChunk 288 0x7ffffffffffff2cf6e0b344180000000000012a40d17b59d800000000000000646c3ace2 <|
  consChunk 288 0x7ffffffffffffaeef59a290c7ffffffffffffd08e938bb877ffffffffffffaaeccaeb0d1 <|
  consChunk 288 0x7ffffffffffffabac3b1340a800000000000053f1b1e8de37ffffffffffff4fc2aefb588 <|
  consChunk 288 0x8000000002b8c523dd43efdb8000000003e5c01a5eb3039e8000000000000216efdbaff8 <|
  consChunk 288 0x800000000019fc0c9fcbccff8000000000293744a7265f8f8000000000dba866551cf9dc <|
  consChunk 288 0x800000000034a8372f871ed3800000000073a01120e1070c80000000005b74d2172f237a <|
  consChunk 288 0x80000000000f43a71cc26208800000000048901ec89ceed680000000007f263ffb799c64 <|
  consChunk 288 0x800000000001282a34872b6f8000000000036e1ff20ba4df800000000013f4aa95b2aca1 <|
  consChunk 288 0x800000000011a1cc5d6ab08480000000000074ea1421e17c80000000001c02685d5c832b <|
  consChunk 288 0x8000000000171fa0007331ac800000000008805f51124b228000000000188e3b1f20ad3a <|
  consChunk 288 0x80000000000b3a7f18fa30ec80000000000f2ebdf99297f980000000000431cab29c5c84 <|
  consChunk 288 0x8000000000001fa210febb4480000000000317c95f6c70f580000000000fb3bce45533a4 <|
  0x800000000000d9604354f63c800000000003801788abc56b80000000000000054410d5ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `874` pass. -/
theorem node0874_first : firstCheck 874 node0874 = true := by
  cega

/-- The fields `13` to `24` of the node `874` pass. -/
theorem node0874_second : fieldsCheck 13 12 874 node0874 = true := by
  cega

/-- The stored value of the node `875`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0875 : ℕ :=
  consChunk 288 0x800000000000597d12d8a605800000000001047c9b4aff937ffffffffffea788bdb5c071 <|
  consChunk 288 0x8000000000004061851935e27fffffffffffc46efbb79df47fffffffffffb675d381e719 <|
  consChunk 288 0x7fffffffffffcd18c95b8b9080000000000014b1d75173967ffffffffffff285557b3fda <|
  consChunk 288 0x80000000000014942c83e6e67fffffffffffeb8ea3f8338380000000000007053d38327c <|
  consChunk 288 0x8000000000000088ff5f2d6d7ffffffffffff4faf05a33798000000000000ca8cde8eb9a <|
  consChunk 288 0x7ffffffffffff2ab0e9cc63780000000000013399c894ee37fffffffffffffbbccfc918c <|
  consChunk 288 0x7ffffffffffffb1568fbc9277ffffffffffffcbba914ec4e7ffffffffffffa6d664133fa <|
  consChunk 288 0x7ffffffffffffaed5ff5bf748000000000000569bc64e50a7ffffffffffff455bae99a6c <|
  consChunk 288 0x8000000002af5ae5506858de8000000003d595d8c70857f8800000000000027d3065d042 <|
  consChunk 288 0x8000000000182e01ce15cc4980000000002a4182ebdcf9b68000000000daeb6faf658ecf <|
  consChunk 288 0x800000000034a9bb7aa3f0b080000000006ffd3181ea3c878000000000571a22e19a960d <|
  consChunk 288 0x80000000001049c50375669280000000004a4364cff48c3680000000007e80204a3749fa <|
  consChunk 288 0x8000000000012b1f51e7104580000000000353dd973da70d800000000013dad23ad1c257 <|
  consChunk 288 0x8000000000118bb45d94c129800000000000780603702da180000000001a741b194b236a <|
  consChunk 288 0x80000000001804ceeae7c82b80000000000853bf6a6c7e7c8000000000179d249724a941 <|
  consChunk 288 0x80000000000b32d999df7ee180000000000f6fab4a9b68d5800000000003a8ba9343c6d4 <|
  consChunk 288 0x8000000000002094a4b12df38000000000034b9c707ee28980000000000f91ce30032dd0 <|
  0x800000000000d8692fc386328000000000038d0255a7299580000000000000055b8dc20d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `875` pass. -/
theorem node0875_first : firstCheck 875 node0875 = true := by
  cega

/-- The fields `13` to `24` of the node `875` pass. -/
theorem node0875_second : fieldsCheck 13 12 875 node0875 = true := by
  cega

/-- The stored value of the node `876`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0876 : ℕ :=
  consChunk 288 0x8000000000005c05d7f59d7f8000000000010cb7b08a41ea7ffffffffffe9db90b7e9566 <|
  consChunk 288 0x80000000000041c9b0b076467fffffffffffc23d273465897fffffffffffb463ffb6ab52 <|
  consChunk 288 0x7fffffffffffcbbe073daf5e8000000000001530727445ba7ffffffffffff1a2561cfee0 <|
  consChunk 288 0x8000000000001528c41ffc097fffffffffffea81dd10f08c80000000000007192f527352 <|
  consChunk 288 0x800000000000001ff070088c7ffffffffffff49e939784de8000000000000c77e5ef450d <|
  consChunk 288 0x7ffffffffffff28d31d1e98d80000000000013d0242fc2b47fffffffffffff6eb420dbdc <|
  consChunk 288 0x7ffffffffffffb40ab37390c7ffffffffffffc728bb680307ffffffffffffa2a48b584b3 <|
  consChunk 288 0x7ffffffffffffb2342e09d4a800000000000058ef821abb27ffffffffffff3ab9ed75379 <|
  consChunk 288 0x8000000002a5ba787843349c8000000003c53b6268545f1480000000000002e458758c3c <|
  consChunk 288 0x8000000000167d709465bd7080000000002b45242d6dc6838000000000da0993fc726b13 <|
  consChunk 288 0x800000000034a799dbc27b3780000000006c4f7d8badb3f9800000000052d79d9b96e4f6 <|
  consChunk 288 0x80000000001163495ae41fb080000000004bd8781bdbbb1b80000000007db089177fdcfa <|
  consChunk 288 0x8000000000012d9bb3987649800000000003592fec60eea4800000000013b2cdc8ce56bd <|
  consChunk 288 0x8000000000116d9b23b8148f800000000000843f08e7a8fd800000000018e369a5b03731 <|
  consChunk 288 0x800000000018d7b58f3917c3800000000008271d4103c7768000000000169ed17ac91400 <|
  consChunk 288 0x80000000000b1cb201a0ba8c80000000000fb4a230f30d8980000000000328bdf48f8f56 <|
  consChunk 288 0x800000000000218ee781b055800000000003895d4ebb096880000000000f76730ccfec43 <|
  0x800000000000d76cdfbd4ac580000000000399f77de1905e8000000000000005731c182c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `876` pass. -/
theorem node0876_first : firstCheck 876 node0876 = true := by
  cega

/-- The fields `13` to `24` of the node `876` pass. -/
theorem node0876_second : fieldsCheck 13 12 876 node0876 = true := by
  cega

/-- The stored value of the node `877`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0877 : ℕ :=
  consChunk 288 0x8000000000005e9a21c69c2c80000000000115437de5a5417ffffffffffe93ada3d8801d <|
  consChunk 288 0x8000000000004336d8b820b17fffffffffffbff7eaaf7c5c7fffffffffffb23e5555f187 <|
  consChunk 288 0x7fffffffffffca60e85e1fae80000000000015b2d791ee547ffffffffffff0afc3f3256a <|
  consChunk 288 0x80000000000015bc3748fb6d7fffffffffffe96daf083d09800000000000073470e5dc64 <|
  consChunk 288 0x7fffffffffffffac9b690cb27ffffffffffff4404fdfab2c8000000000000c44f5e775ce <|
  consChunk 288 0x7ffffffffffff27605b7ff938000000000001467650d7fcf7fffffffffffff1f33b1214d <|
  consChunk 288 0x7ffffffffffffb70a573870d7ffffffffffffc2e23fbcd0c7ffffffffffff9e57d7780f8 <|
  consChunk 288 0x7ffffffffffffb5c1fb47b6680000000000005ae73d0eb437ffffffffffff2fe3cee5106 <|
  consChunk 288 0x80000000029be95501ed53258000000003b4b5ce146b935e800000000000034bf1cab6f6 <|
  consChunk 288 0x800000000014e9bea978512580000000002c419537244ca38000000000d9035d4ac7daeb <|
  consChunk 288 0x800000000034a2265525bd898000000000689a485cb2c58180000000004eae7fee3e3ce5 <|
  consChunk 288 0x8000000000128e7e4dbad36a80000000004d4ea9e3e2384f80000000007cb92690cfdf0c <|
  consChunk 288 0x8000000000012f9a39b95adf8000000000037cadda5306be8000000000137d18877873a3 <|
  consChunk 288 0x800000000011475d15065297800000000000990e999246b080000000001752f9b84fbc21 <|
  consChunk 288 0x800000000019968ec4ea78c1800000000007fa83a5583a1a800000000015958bab0e4ca2 <|
  consChunk 288 0x80000000000af871a6d9f33080000000000ffc5f902fce64800000000002b2a4ef13626f <|
  consChunk 288 0x8000000000002290f2ce3921800000000003cf675264314080000000000f61af4be5cdbe <|
  0x800000000000d66b54b1b3eb800000000003a7382dd8c9b280000000000000058ab8d235

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `877` pass. -/
theorem node0877_first : firstCheck 877 node0877 = true := by
  cega

/-- The fields `13` to `24` of the node `877` pass. -/
theorem node0877_second : fieldsCheck 13 12 877 node0877 = true := by
  cega

/-- The stored value of the node `878`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0878 : ℕ :=
  consChunk 288 0x8000000000006139b83a84318000000000011e2153203d4d7ffffffffffe89666f287ca5 <|
  consChunk 288 0x80000000000044a9168c7fb87fffffffffffbd9f425dd7367fffffffffffb004586ff415 <|
  consChunk 288 0x7fffffffffffc901a61d6dab800000000000163906bb46e57fffffffffffefad58b7492d <|
  consChunk 288 0x800000000000164e478dd4e37fffffffffffe8525d31de48800000000000075776345819 <|
  consChunk 288 0x7fffffffffffff2ee1fda26d7ffffffffffff3e0300252978000000000000c105c7c6f99 <|
  consChunk 288 0x7ffffffffffff265afac565c80000000000014ff1f9f943d7ffffffffffffecd872a729d <|
  consChunk 288 0x7ffffffffffffba539ca1bcf7ffffffffffffbef029d5b447ffffffffffff99f0f063b51 <|
  consChunk 288 0x7ffffffffffffb97a25598bf80000000000005c7db53ccd37ffffffffffff24e00ac187d <|
  consChunk 288 0x800000000291ecd7a7232a1e8000000003a40a6c85a657ce80000000000003b3826ef811 <|
  consChunk 288 0x8000000000137239b4321c1180000000002d364ccf0b44338000000000d7d97f6cffb3d9 <|
  consChunk 288 0x80000000003499bc71d45977800000000064e0c3f415f62880000000004a9ff0e0533a68 <|
  consChunk 288 0x800000000013c9a7d76ff47480000000004ea57d060a70a880000000007b9bd1e94e0099 <|
  consChunk 288 0x80000000000131172996cae5800000000003bcc7ec2237ca8000000000133a484a15472f <|
  consChunk 288 0x80000000001118ecd07e0be5800000000000b5df54288b62800000000015c556792ffc1a <|
  consChunk 288 0x80000000001a3fd975c21f1c800000000007cdfe35f99def80000000001483a2bd363d3f <|
  consChunk 288 0x80000000000ac6ae40a40a32800000000010459c1b1472a0800000000002471f7032e070 <|
  consChunk 288 0x800000000000239adb94374b8000000000041c12d04542bc80000000000f53653f08249f <|
  0x800000000000d5647c839a9e800000000003b4847f4f650e8000000000000005a260c7a9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `878` pass. -/
theorem node0878_first : firstCheck 878 node0878 = true := by
  cega

/-- The fields `13` to `24` of the node `878` pass. -/
theorem node0878_second : fieldsCheck 13 12 878 node0878 = true := by
  cega

/-- The stored value of the node `879`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0879 : ℕ :=
  consChunk 288 0x80000000000063e45a4a3948800000000001275253e663c27ffffffffffe7ee37f17c4f4 <|
  consChunk 288 0x8000000000004620836677867fffffffffffbb3337bb4bc47fffffffffffadb59584fa91 <|
  consChunk 288 0x7fffffffffffc7a0792ac8c780000000000016c2fbf82f1e7fffffffffffee9ad7f05eb0 <|
  consChunk 288 0x80000000000016deb7e236a17fffffffffffe7303081f0bf8000000000000782afade7ae <|
  consChunk 288 0x7ffffffffffffea6af8ab33b7ffffffffffff37e40130e578000000000000bda7d8e5731 <|
  consChunk 288 0x7ffffffffffff25c4bd592938000000000001597143398697ffffffffffffe79edc24ee2 <|
  consChunk 288 0x7ffffffffffffbde4356ea6a7ffffffffffffbb5b529285f7ffffffffffff95708f2bf60 <|
  consChunk 288 0x7ffffffffffffbd56fc987fc80000000000005dae1c24f787ffffffffffff19b5a313068 <|
  consChunk 288 0x800000000287ca1d42a18d918000000003933f063e86639e800000000000041a8d70c226 <|
  consChunk 288 0x8000000000121615dfc9226a80000000002e22c1047a81268000000000d68cf67885484b <|
  consChunk 288 0x8000000000348ebbc41594d780000000006125f2adfa6637800000000046ad0aa0b7fb4b <|
  consChunk 288 0x800000000015130b953b58bd80000000004fdc9bfd0cb5ef80000000007a5a9a76af0aae <|
  consChunk 288 0x80000000000132102a54f59c80000000000417cc8ce8e5c6800000000012eb0de0074f1b <|
  consChunk 288 0x800000000010e253c2041a4a800000000000da0fc88b02f38000000000143ce8d394823d <|
  consChunk 288 0x80000000001ad2584dc07bdb800000000007a19942775ac48000000000136b66a94511e5 <|
  consChunk 288 0x80000000000a8826f8d5575f8000000000108f12016c1ec1800000000001e6bc5f30d166 <|
  consChunk 288 0x80000000000024acb2014ec38000000000046dba9358819780000000000f4b5862d8479c <|
  0x800000000000d4582cfb1d72800000000003c1d8afb178448000000000000005ba10afe8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `879` pass. -/
theorem node0879_first : firstCheck 879 node0879 = true := by
  cega

/-- The fields `13` to `24` of the node `879` pass. -/
theorem node0879_second : fieldsCheck 13 12 879 node0879 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
