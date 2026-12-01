/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0637
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5192` to `5199` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5192` to `5199`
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

* `node5192` to `node5199`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5192_first`, `_second` to `node5199_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5192`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5192 : ℕ :=
  consChunk 288 0x8000000000000039cfba0f2980000000000001046f70a33a7ffffffffffffe886c3b4ecf <|
  consChunk 288 0x8000000000000024ab53ec4f7fffffffffffffc240b1fd277fffffffffffffb84608bd08 <|
  consChunk 288 0x7fffffffffffffeb6b7e9f5b80000000000000146f36b4b47fffffffffffffdb1b3b6a3b <|
  consChunk 288 0x800000000000000c354594737ffffffffffffff8442d0cff800000000000001aa37c13bf <|
  consChunk 288 0x7ffffffffffffffb79e931ba7ffffffffffffff6ab71c5d8800000000000000f3a2c4526 <|
  consChunk 288 0x7ffffffffffffffaba772515800000000000000cea940ebd7fffffffffffffff84d3e5f4 <|
  consChunk 288 0x80000000000000007c7d972a800000000000000269ccb8957ffffffffffffffa0b4d2437 <|
  consChunk 288 0x7ffffffffffffffdc184ae5e7ffffffffffffffe49a8f3467ffffffffffffff6ae1fc20d <|
  consChunk 288 0x8000000000195c608934f9c08000000002b313faf2b4be79800000000000000139d82557 <|
  consChunk 288 0x80000000000031964214a9d5800000000001550cc06bc2428000000000008b5b2a170235 <|
  consChunk 288 0x80000000000035bb3c49d9a880000000000032d328afa9d08000000000005f87f47b5af6 <|
  consChunk 288 0x8000000000000ec48865fa5c8000000000000fa9ef1f83f58000000000002827a8689510 <|
  consChunk 288 0x80000000000002745d4cea828000000000000e73a809bf9f80000000000001d342571a99 <|
  consChunk 288 0x800000000000064583b9c2f38000000000000026ff7ea74f8000000000000c44e123b2df <|
  consChunk 288 0x800000000000087f9279c054800000000000026e8a2575d4800000000000058059b21764 <|
  consChunk 288 0x8000000000000037c0c8bd2b800000000000069b6777ac7e800000000000021f2ffeb4bf <|
  consChunk 288 0x800000000000001de3a3194f80000000000001fc46355c03800000000000037bd4d7d507 <|
  0x800000000000e2ac1e9f6e398000000000007e446ab6ff3f800000000000000061ac40b9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5192` pass. -/
theorem node5192_first : firstCheck 5192 node5192 = true := by
  cega

/-- The fields `13` to `24` of the node `5192` pass. -/
theorem node5192_second : fieldsCheck 13 12 5192 node5192 = true := by
  cega

/-- The stored value of the node `5193`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5193 : ℕ :=
  consChunk 288 0x80000000000000388028662380000000000000ff3e7b28f77ffffffffffffe8f5d79bbe2 <|
  consChunk 288 0x80000000000000240cd816057fffffffffffffc3a0e073177fffffffffffffb99a950d5a <|
  consChunk 288 0x7fffffffffffffebbf389ea58000000000000014296ac5197fffffffffffffdc01798085 <|
  consChunk 288 0x800000000000000bedb289cc7ffffffffffffff848184f608000000000000019fca5be7e <|
  consChunk 288 0x7ffffffffffffffb6ae22a6f7ffffffffffffff6e0ddf09b800000000000000eccfeef2c <|
  consChunk 288 0x7ffffffffffffffae85556e0800000000000000c939d3f507fffffffffffffff8baf89db <|
  consChunk 288 0x80000000000000006c04f35180000000000000027b4f4cc47ffffffffffffffa2f6ec55e <|
  consChunk 288 0x7ffffffffffffffdbb4d138b7ffffffffffffffe55f4eb687ffffffffffffff6f328adc7 <|
  consChunk 288 0x80000000001920d2270a6f0e8000000002ae73b951f1055780000000000000012943b8b5 <|
  consChunk 288 0x8000000000002f809f4386b280000000000150c4392f5ef9800000000000878783940957 <|
  consChunk 288 0x80000000000034accd8a860780000000000030a30e246ba68000000000005e2c7e2e2595 <|
  consChunk 288 0x8000000000000e5b0f88dbb88000000000000ec61cad3c4180000000000027a39ca1773b <|
  consChunk 288 0x8000000000000260e76e8d538000000000000d8fcee173be80000000000001b40f2115de <|
  consChunk 288 0x80000000000005e8e6eca54c80000000000000231b5445628000000000000b9842b89ce2 <|
  consChunk 288 0x80000000000007f62153835d800000000000025c6d5b89e68000000000000523ab7584b8 <|
  consChunk 288 0x8000000000000034ae45775b80000000000006349f0e12a580000000000001fcc7d67191 <|
  consChunk 288 0x800000000000001d472afca080000000000001dbba17e5dc800000000000034933b09664 <|
  0x800000000000e22d8a5dbabd8000000000007d882bd40ecc800000000000000061237dbe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5193` pass. -/
theorem node5193_first : firstCheck 5193 node5193 = true := by
  cega

/-- The fields `13` to `24` of the node `5193` pass. -/
theorem node5193_second : fieldsCheck 13 12 5193 node5193 = true := by
  cega

/-- The stored value of the node `5194`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5194 : ℕ :=
  consChunk 288 0x800000000000003739e582ce80000000000000fa2c6989397ffffffffffffe9627591543 <|
  consChunk 288 0x8000000000000023722c8d567fffffffffffffc4f7a5b37d7fffffffffffffbae7105ee0 <|
  consChunk 288 0x7fffffffffffffec10dd932f8000000000000013e533fdf87fffffffffffffdce1406e30 <|
  consChunk 288 0x800000000000000ba840d5b17ffffffffffffff84c13b88880000000000000195a9ddc35 <|
  consChunk 288 0x7ffffffffffffffb5c4ef67d7ffffffffffffff71502c8f8800000000000000e62fef40a <|
  consChunk 288 0x7ffffffffffffffb14c4d7b0800000000000000c3f05cc4b7fffffffffffffff92388c67 <|
  consChunk 288 0x80000000000000005c0e849580000000000000028c6600e67ffffffffffffffa52c0d434 <|
  consChunk 288 0x7ffffffffffffffdb5527d877ffffffffffffffe621c8aab7ffffffffffffff736541cde <|
  consChunk 288 0x800000000018e5710b25b4f18000000002a9dadd4659435b800000000000000118fe1b58 <|
  consChunk 288 0x8000000000002d7cc25345198000000000014c77c454c2db80000000000083d75097345a <|
  consChunk 288 0x80000000000033a80320922a8000000000002e857b86e1c98000000000005cce7283e337 <|
  consChunk 288 0x8000000000000df560eb4d4b8000000000000deb36533f46800000000000271d73c1fbbc <|
  consChunk 288 0x800000000000024e292892898000000000000cb54c9f86d08000000000000196c26c29ae <|
  consChunk 288 0x80000000000005901f1e3df9800000000000001f8bac500e8000000000000af3c3b24518 <|
  consChunk 288 0x8000000000000773226b5cc0800000000000024ad8323df180000000000004cb000e00eb <|
  consChunk 288 0x8000000000000031d98db73880000000000005d2289cc50480000000000001dbad84952b <|
  consChunk 288 0x800000000000001cae502a7780000000000001bcc65e80958000000000000318e842b539 <|
  0x800000000000e1afc122cfba8000000000007ccdcd2061fa8000000000000000609bc79c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5194` pass. -/
theorem node5194_first : firstCheck 5194 node5194 = true := by
  cega

/-- The fields `13` to `24` of the node `5194` pass. -/
theorem node5194_second : fieldsCheck 13 12 5194 node5194 = true := by
  cega

/-- The stored value of the node `5195`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5195 : ℕ :=
  consChunk 288 0x8000000000000035fbde171b80000000000000f53778ad1a7ffffffffffffe9ccb8ba824 <|
  consChunk 288 0x8000000000000022da7f93ec7fffffffffffffc645f344e77fffffffffffffbc2c80bc7d <|
  consChunk 288 0x7fffffffffffffec6115f88a8000000000000013a24a4c7d7fffffffffffffddbb4df7af <|
  consChunk 288 0x800000000000000b64a73fa37ffffffffffffff85094cd248000000000000018bccc99ae <|
  consChunk 288 0x7ffffffffffffffb4e83d7677ffffffffffffff747e2f9ec800000000000000dfbc535ac <|
  consChunk 288 0x7ffffffffffffffb400631c5800000000000000bec99fbce7fffffffffffffff9890a6e6 <|
  consChunk 288 0x80000000000000004c7c35a380000000000000029cd960727ffffffffffffffa75444a61 <|
  consChunk 288 0x7ffffffffffffffdafa328827ffffffffffffffe6dfee6087ffffffffffffff777c716a4 <|
  consChunk 288 0x800000000018aa61589b89a28000000002a548b9798bb31c8000000000000001091fc4f9 <|
  consChunk 288 0x8000000000002b8e16a8f2d6800000000001482f74cfcdb3800000000000804f327667fb <|
  consChunk 288 0x80000000000032ac0152eb3b8000000000002c7d8678aa688000000000005b71554a1a01 <|
  consChunk 288 0x8000000000000d93837a44d68000000000000d1aa7deb9e88000000000002696f8641be9 <|
  consChunk 288 0x800000000000023c1a02e8a08000000000000be4e1ee0fff800000000000017b89c1969d <|
  consChunk 288 0x800000000000053b6b42c882800000000000001c51e6ccc08000000000000a56f3f80b4f <|
  consChunk 288 0x80000000000006f635018dbc8000000000000239c5569c2880000000000004768e359dbe <|
  consChunk 288 0x800000000000002f3766aa0080000000000005741e8d4d8b80000000000001bbf4d73932 <|
  consChunk 288 0x800000000000001c18fa89af800000000000019f496057c180000000000002ead9c62696 <|
  0x800000000000e1312877e43c8000000000007c14699b876280000000000000006015c789

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5195` pass. -/
theorem node5195_first : firstCheck 5195 node5195 = true := by
  cega

/-- The fields `13` to `24` of the node `5195` pass. -/
theorem node5195_second : fieldsCheck 13 12 5195 node5195 = true := by
  cega

/-- The stored value of the node `5196`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5196 : ℕ :=
  consChunk 288 0x8000000000000034c50d697980000000000000f05df273f27ffffffffffffea34baf903d <|
  consChunk 288 0x800000000000002245087cf37fffffffffffffc78caf17977fffffffffffffbd6be2baa9 <|
  consChunk 288 0x7fffffffffffffecb081cac380000000000000136066c17c7fffffffffffffde9056aa27 <|
  consChunk 288 0x800000000000000b22a0a1ee7ffffffffffffff8560b7f5c800000000000001822a0effb <|
  consChunk 288 0x7ffffffffffffffb41d1f08f7ffffffffffffff779811ff8800000000000000d96efb418 <|
  consChunk 288 0x7ffffffffffffffb6a560816800000000000000b9c2916027fffffffffffffff9ed72e7d <|
  consChunk 288 0x80000000000000003d327ff08000000000000002ac733f687ffffffffffffffa96f9e789 <|
  consChunk 288 0x7ffffffffffffffdaa4d88317ffffffffffffffe797cd5207ffffffffffffff7b7a42501 <|
  consChunk 288 0x8000000000186fc9eed7def48000000002a0bc99a4f01b978000000000000000f9c05b37 <|
  consChunk 288 0x80000000000029b81a0bcb9a80000000000143f46cc8f7668000000000007cf41ad469df <|
  consChunk 288 0x80000000000031b8030c61278000000000002a8e381ff4bc8000000000005a194aab0dca <|
  consChunk 288 0x8000000000000d35b7ffc1448000000000000c55c970b98a800000000000261247ee96d6 <|
  consChunk 288 0x800000000000022ab0e2fd108000000000000b1f3ec8090a80000000000001628f27930f <|
  consChunk 288 0x80000000000004eb04dcacc680000000000000196c6d643480000000000009c18b7828b7 <|
  consChunk 288 0x800000000000067f0e17265c80000000000002292f0d3da28000000000000426863a0ae9 <|
  consChunk 288 0x800000000000002cbc3bff87800000000000051a97ada9a8800000000000019dae211e4a <|
  consChunk 288 0x800000000000001b8712b4fc8000000000000183246ef3d780000000000002bef4d3b317 <|
  0x800000000000e0b32f3af45f8000000000007b5d12cd11e180000000000000005f90a1d2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5196` pass. -/
theorem node5196_first : firstCheck 5196 node5196 = true := by
  cega

/-- The fields `13` to `24` of the node `5196` pass. -/
theorem node5196_second : fieldsCheck 13 12 5196 node5196 = true := by
  cega

/-- The stored value of the node `5197`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5197 : ℕ :=
  consChunk 288 0x800000000000003394ab7a4d80000000000000eb9e5cfc137ffffffffffffea9a9230993 <|
  consChunk 288 0x8000000000000021b12c29b67fffffffffffffc8cc8cc07e7fffffffffffffbea5ffe349 <|
  consChunk 288 0x7fffffffffffffecff9a060b80000000000000131f4f2b6a7fffffffffffffdf60e565b0 <|
  consChunk 288 0x800000000000000ae1f922f27ffffffffffffff85ccc21d480000000000000178bab6001 <|
  consChunk 288 0x7ffffffffffffffb3677534c7ffffffffffffff7a9e09d18800000000000000d343416d9 <|
  consChunk 288 0x7ffffffffffffffb93e123ad800000000000000b4d8e25d97fffffffffffffffa521ea6a <|
  consChunk 288 0x80000000000000002e1eda858000000000000002bb097ba07ffffffffffffffab7e2ea8b <|
  consChunk 288 0x7ffffffffffffffda55dbea87ffffffffffffffe847f5f847ffffffffffffff7f6053f15 <|
  consChunk 288 0x80000000001835cbae5a357480000000029c35e7119d82b58000000000000000eaf1748b <|
  consChunk 288 0x80000000000027fd7f7a6e478000000000013fced6381e5a80000000000079c9f442935f <|
  consChunk 288 0x80000000000030cb7c5906ab80000000000028b9ce89483f80000000000058ca29ba07e9 <|
  consChunk 288 0x8000000000000cdc5dd698ff8000000000000b9d8983535a80000000000025915aaed3b8 <|
  consChunk 288 0x8000000000000219e5246c1b8000000000000a64d0d5f8c8800000000000014beb07c6e0 <|
  consChunk 288 0x800000000000049f0f6a08758000000000000016d67a4f7080000000000009336af406cd <|
  consChunk 288 0x800000000000060d7eaea38e80000000000002191023febc80000000000003db01b99eb7 <|
  consChunk 288 0x800000000000002a5e48af2d80000000000004c59d3037558000000000000180e2562681 <|
  consChunk 288 0x800000000000001af881f52580000000000001683fbddbdc80000000000002952bcbbe66 <|
  0x800000000000e034de0ce2378000000000007aa71412028780000000000000005f0cda88

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5197` pass. -/
theorem node5197_first : firstCheck 5197 node5197 = true := by
  cega

/-- The fields `13` to `24` of the node `5197` pass. -/
theorem node5197_second : fieldsCheck 13 12 5197 node5197 = true := by
  cega

/-- The stored value of the node `5198`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5198 : ℕ :=
  consChunk 288 0x80000000000000326a4dd7ef80000000000000e6f79dc4f17ffffffffffffeafe4e5d6af <|
  consChunk 288 0x80000000000000211e9773cd7fffffffffffffca05f1ad6f7fffffffffffffbfdb50426b <|
  consChunk 288 0x7fffffffffffffed4e9acc598000000000000012dedec4287fffffffffffffe02d440352 <|
  consChunk 288 0x800000000000000aa29786a07ffffffffffffff864ff83e88000000000000016f7b14b23 <|
  consChunk 288 0x7ffffffffffffffb2c935f5f7ffffffffffffff7d906350d800000000000000cd36d1016 <|
  consChunk 288 0x7ffffffffffffffbbcbbf2e8800000000000000b00b62a217fffffffffffffffab7815df <|
  consChunk 288 0x80000000000000001f3c31748000000000000002c885f3ac7ffffffffffffffad8019cd8 <|
  consChunk 288 0x7ffffffffffffffda0dba22e7ffffffffffffffe8efc51097ffffffffffffff832f7865e <|
  consChunk 288 0x800000000017fc7a22532f1a800000000297b44682c2dce48000000000000000dcbac3f2 <|
  consChunk 288 0x800000000000265f890985988000000000013bc414aa1ac380000000000076d293f2e8b7 <|
  consChunk 288 0x8000000000002fe62fa06ecc8000000000002701349c50ca8000000000005786a1937286 <|
  consChunk 288 0x8000000000000c87d03d354f8000000000000af23504172b800000000000251595e92b1c <|
  consChunk 288 0x8000000000000209af76331080000000000009b5a4ce3c3080000000000001379b7cc202 <|
  consChunk 288 0x80000000000004578d8120298000000000000014890daf4f80000000000008ac92880051 <|
  consChunk 288 0x80000000000005a17317155f800000000000020964a5e4418000000000000393fa54d341 <|
  consChunk 288 0x8000000000000028178509e68000000000000475242dfc9380000000000001659165522a <|
  consChunk 288 0x800000000000001a6d323b67800000000000014e8cccb2c8800000000000026d75ab6999 <|
  0x800000000000dfb721e63b9a80000000000079f262c01ba680000000000000005e8a724d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5198` pass. -/
theorem node5198_first : firstCheck 5198 node5198 = true := by
  cega

/-- The fields `13` to `24` of the node `5198` pass. -/
theorem node5198_second : fieldsCheck 13 12 5198 node5198 = true := by
  cega

/-- The stored value of the node `5199`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5199 : ℕ :=
  consChunk 288 0x800000000000003145f43ade80000000000000e269094a307ffffffffffffeb5ff8e3926 <|
  consChunk 288 0x80000000000000208d4a014c7fffffffffffffcb38ea2c3c7fffffffffffffc10bed7383 <|
  consChunk 288 0x7fffffffffffffed9d7abe8180000000000000129f0a22797fffffffffffffe0f5720301 <|
  consChunk 288 0x800000000000000a6480a1847ffffffffffffff86e9c82a9800000000000001666b4d36e <|
  consChunk 288 0x7ffffffffffffffb2421e1667ffffffffffffff806f852d2800000000000000c749fc645 <|
  consChunk 288 0x7ffffffffffffffbe4df435d800000000000000ab5a267d67fffffffffffffffb1d099fd <|
  consChunk 288 0x8000000000000000109475918000000000000002d4ea09fb7ffffffffffffffaf75992fa <|
  consChunk 288 0x7ffffffffffffffd9cc9bba97ffffffffffffffe98f801a67ffffffffffffff86e79bc47 <|
  consChunk 288 0x800000000017c3d72223758180000000029337a93523d9528000000000000000cf187b9b <|
  consChunk 288 0x80000000000024ddb2cc35ef80000000000137d5907981f6800000000000740d230410c2 <|
  consChunk 288 0x8000000000002f083105839c8000000000002563c50a0e9e800000000000564f9c42360f <|
  consChunk 288 0x8000000000000c384288ade88000000000000a53630aa233800000000000249f7bb223a8 <|
  consChunk 288 0x80000000000001fa0a5cd18380000000000009115dd29fb3800000000000012581440fee <|
  consChunk 288 0x80000000000004145d34891180000000000000127c50312d800000000000082d0fac45c0 <|
  consChunk 288 0x800000000000053aeb5a1fc880000000000001fa2a4040ae800000000000035147ca9c9c <|
  consChunk 288 0x8000000000000025e69dee3480000000000004290bb8ab34800000000000014bb2a18ab8 <|
  consChunk 288 0x8000000000000019e50e1c04800000000000013606a997ef8000000000000247cbc7ec4c <|
  0x800000000000df3a2a29c994800000000000793fce65960880000000000000005e08c0a2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5199` pass. -/
theorem node5199_first : firstCheck 5199 node5199 = true := by
  cega

/-- The fields `13` to `24` of the node `5199` pass. -/
theorem node5199_second : fieldsCheck 13 12 5199 node5199 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
