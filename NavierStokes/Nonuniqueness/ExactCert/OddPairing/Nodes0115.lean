/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0103
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `920` to `927` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `920` to `927`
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

* `node0920` to `node0927`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0920_first`, `_second` to `node0927_first`, `_second`: the two tests of a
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

/-- The stored value of the node `920`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0920 : ℕ :=
  consChunk 288 0x800000000000db3ccdcb64cc80000000000335754721b3cc7ffffffffffc7e0f64623f6b <|
  consChunk 288 0x800000000000862cd2ccf8967fffffffffff37f3e3cb1cea7fffffffffff28e9634efa70 <|
  consChunk 288 0x7fffffffffff95cf7b0ef45280000000000030874b2931c47fffffffffff9f84e4a3e0b8 <|
  consChunk 288 0x8000000000001e95d79498c17fffffffffffb29da4858a3080000000000026f6c24b024b <|
  consChunk 288 0x7fffffffffffd1ca119eec0d7fffffffffffe405aed1be4a8000000000000a5c48f1c09b <|
  consChunk 288 0x80000000000001dee64da7e28000000000002492bd4cb0a37ffffffffffff694f67c318e <|
  consChunk 288 0x800000000000065353d91d7d8000000000000ef7397340fc7fffffffffffee307d2a7e91 <|
  consChunk 288 0x7ffffffffffffdc2651890e47ffffffffffff636b1ece4657fffffffffffe0092eb55072 <|
  consChunk 288 0x80000000014b676a25e9c2128000000001ae726abf05539380000000000004add7872e15 <|
  consChunk 288 0x8000000000102314a369e60f80000000004299808cdfe060800000000092ab901e8ec57b <|
  consChunk 288 0x800000000040fed115b919c8800000000005557d9940ba648000000000018a6f0044144e <|
  consChunk 288 0x8000000000527f678ded60f18000000000400cc234d3843f80000000002c99e256c6c118 <|
  consChunk 288 0x800000000000f4199b3ca29a800000000022a7e24d8fef0780000000000cb637809c4886 <|
  consChunk 288 0x800000000000fb74ee7ac92b800000000005e42250e914858000000000121a284b67c3a1 <|
  consChunk 288 0x80000000000424f31c2458ca80000000000301a985637ec380000000000803b4299a989c <|
  consChunk 288 0x80000000000338915d8afc118000000000064c274b640503800000000008866618c59d65 <|
  consChunk 288 0x8000000000005d7bf077d81080000000000448af0822bbdc80000000000a8e0d308af4d4 <|
  0x800000000000abd694ea8938800000000005a866305be7a78000000000000009548214fd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `920` pass. -/
theorem node0920_first : firstCheck 920 node0920 = true := by
  cega

/-- The fields `13` to `24` of the node `920` pass. -/
theorem node0920_second : fieldsCheck 13 12 920 node0920 = true := by
  cega

/-- The stored value of the node `921`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0921 : ℕ :=
  consChunk 288 0x800000000000dd2a64e4cc788000000000033df871025d4c7ffffffffffc75ee40b25a4c <|
  consChunk 288 0x80000000000086d7ad7961507fffffffffff3595ebfe87537fffffffffff26ea64138b35 <|
  consChunk 288 0x7fffffffffff955df0d6ee4580000000000030cc246177de7fffffffffff9dceff9e61b2 <|
  consChunk 288 0x8000000000001e2699602d097fffffffffffb1bd37116c6580000000000027c2d171fbf2 <|
  consChunk 288 0x7fffffffffffd0b38b85c7737fffffffffffe3e72855ac3c8000000000000a7ff5e190d4 <|
  consChunk 288 0x800000000000026705220d0980000000000024725f4861ee7ffffffffffff6bac006e494 <|
  consChunk 288 0x8000000000000647bacc2c138000000000000ff2a09b484c7fffffffffffee2025ccf78c <|
  consChunk 288 0x7ffffffffffffd643820cc797ffffffffffff5bcde1be1347fffffffffffe041a0266635 <|
  consChunk 288 0x800000000149a0609dbd0cee8000000001abd7179865a4048000000000000446b1519842 <|
  consChunk 288 0x800000000010e03a2a6dcead80000000004369d57eae6661800000000092937ad9562fcd <|
  consChunk 288 0x8000000000422a54e981c885800000000004cb15fa644c8680000000000172e1bb09eb50 <|
  consChunk 288 0x800000000053f700281a38e980000000003f19c70506e72180000000002b2e21ba3681fc <|
  consChunk 288 0x800000000001005d2720f576800000000022bcb9415a59c580000000000df7eb02608f0c <|
  consChunk 288 0x800000000000e4233dd70673800000000005c9662255e7ad80000000001371c9ce72b73b <|
  consChunk 288 0x800000000003ea356edb35af800000000002ff93753cfddf8000000000089db0df84a1e1 <|
  consChunk 288 0x800000000003899863c02527800000000005ba5adbd2d76e800000000008996d8e2acc62 <|
  consChunk 288 0x8000000000005e6544f94b0480000000000438741d8f502580000000000a01966968e8ff <|
  0x800000000000ab38fca7ecd6800000000005b0c062ee55c3800000000000000965503b37

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `921` pass. -/
theorem node0921_first : firstCheck 921 node0921 = true := by
  cega

/-- The fields `13` to `24` of the node `921` pass. -/
theorem node0921_second : fieldsCheck 13 12 921 node0921 = true := by
  cega

/-- The stored value of the node `922`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0922 : ℕ :=
  consChunk 288 0x800000000000def7769bdce180000000000345c117fe4d3b7ffffffffffc6e6e29c87015 <|
  consChunk 288 0x8000000000008765595885317fffffffffff335bfc38154c7fffffffffff251ffb6c0031 <|
  consChunk 288 0x7fffffffffff9500c510ba32800000000000310592bb31d57fffffffffff9c2cbd640fc5 <|
  consChunk 288 0x8000000000001dade05981a87fffffffffffb0eac67da20f800000000000288574ea8b37 <|
  consChunk 288 0x7fffffffffffcfa63f202af97fffffffffffe3cf3cc8995c8000000000000aa31f15dd58 <|
  consChunk 288 0x80000000000002ed957dc9df8000000000002448f7c0ce5f7ffffffffffff6e55c2cd25f <|
  consChunk 288 0x80000000000006360bbe34f880000000000010ee12b0af407fffffffffffee14a1b8a22e <|
  consChunk 288 0x7ffffffffffffd00f8e09e877ffffffffffff547f5d433347fffffffffffe084d5a03308 <|
  consChunk 288 0x8000000001483648d25860b88000000001a9c08ac1d07bbc80000000000003ddaa5f4f9d <|
  consChunk 288 0x800000000011a66c407fc2338000000000444956b69790e08000000000929d4a0773b87c <|
  consChunk 288 0x8000000000435f3111e0f5068000000000045064c107b9d6800000000001671d117dcf82 <|
  consChunk 288 0x80000000005569fe83490d6580000000003e23f67cd50e9a800000000029c8b11d362c55 <|
  consChunk 288 0x8000000000010e4d03e6d30c800000000022c49a2fa076e580000000000f5a57a3597876 <|
  consChunk 288 0x800000000000d47430f65c3c800000000005afb6c1dea310800000000014d1892c77bbe1 <|
  consChunk 288 0x800000000003c31cc96addf4800000000002ff2acee6c18480000000000939ca8767e6e7 <|
  consChunk 288 0x800000000003dbb85221d1038000000000052d0853d449dc800000000008a8618db2ca8a <|
  consChunk 288 0x8000000000005f3b8692a4608000000000042df9ab9aa0d7800000000009717acb41cb63 <|
  0x800000000000aaa264601ed2800000000005b8ae7fc835e380000000000000097551d0b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `922` pass. -/
theorem node0922_first : firstCheck 922 node0922 = true := by
  cega

/-- The fields `13` to `24` of the node `922` pass. -/
theorem node0922_second : fieldsCheck 13 12 922 node0922 = true := by
  cega

/-- The stored value of the node `923`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0923 : ℕ :=
  consChunk 288 0x800000000000e0a28954754a8000000000034cc74e171d687ffffffffffc6796594d7066 <|
  consChunk 288 0x80000000000087d4af47c15c7fffffffffff3147abb2cce57fffffffffff238c50a1babd <|
  consChunk 288 0x7fffffffffff94b8b96d70918000000000003133307cb94d7fffffffffff9a9f094c588c <|
  consChunk 288 0x8000000000001d2bbadd3a5a7fffffffffffb026fe9394f6800000000000293e36b156d6 <|
  consChunk 288 0x7fffffffffffcea2d1b7571d7fffffffffffe3be176d75d88000000000000ac59e00ddcf <|
  consChunk 288 0x8000000000000372576cff9f8000000000002416756bcc467ffffffffffff714b13a94ed <|
  consChunk 288 0x800000000000061e5450264280000000000011e8f9440cdc7fffffffffffee0e058eba7b <|
  consChunk 288 0x7ffffffffffffc98de2e603b7ffffffffffff4d8504fee417fffffffffffe0d2c40d8cce <|
  consChunk 288 0x80000000014727e5417876e88000000001a82da81906792680000000000003730d81d47c <|
  consChunk 288 0x8000000000127621ea64334a8000000000453881c0c31308800000000092c977a1a6f081 <|
  consChunk 288 0x8000000000449c4b715a1d3e800000000003e4ff7f3b958380000000000166fdf71e2219 <|
  consChunk 288 0x800000000056d76252c6f7e280000000003d2ad3ee3833c5800000000028692f4cd07b82 <|
  consChunk 288 0x8000000000011df97b6412f6800000000022bf7d10c5385f800000000010de2a7edca7da <|
  consChunk 288 0x800000000000cc9287e56d3a80000000000597cfa2faeffa80000000001638444a508cc6 <|
  consChunk 288 0x800000000003b02bb3e7c7278000000000030077d3d00d13800000000009d71596bc02a2 <|
  consChunk 288 0x8000000000042e25e064ba65800000000004a504adbc3bcc800000000008b3c767af3507 <|
  consChunk 288 0x8000000000005ffddeddbe25800000000004292433259734800000000008de6df4274877 <|
  0x800000000000aa192f7b3e24800000000005c02d5a2becf38000000000000009847ebf5a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `923` pass. -/
theorem node0923_first : firstCheck 923 node0923 = true := by
  cega

/-- The fields `13` to `24` of the node `923` pass. -/
theorem node0923_second : fieldsCheck 13 12 923 node0923 = true := by
  cega

/-- The stored value of the node `924`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0924 : ℕ :=
  consChunk 288 0x800000000000e22a31861b7b8000000000035303cc9d5e247ffffffffffc616da25caed1 <|
  consChunk 288 0x8000000000008824a19b2fc87fffffffffff2f5a78c1e6d17fffffffffff223156439d91 <|
  consChunk 288 0x7fffffffffff9486842cf8078000000000003154a34614a87fffffffffff9926bb1f9aca <|
  consChunk 288 0x8000000000001ca03f9f7e927fffffffffffaf72880aae0680000000000029ecb1f50004 <|
  consChunk 288 0x7fffffffffffcda9e58811707fffffffffffe3b3de4c88d68000000000000ae755253247 <|
  consChunk 288 0x80000000000003f508c624d680000000000023dacebb66ef7ffffffffffff748a32350af <|
  consChunk 288 0x8000000000000600a7f8c52480000000000012e2be0e4b1e7fffffffffffee0c61c85021 <|
  consChunk 288 0x7ffffffffffffc2c228f93527ffffffffffff46e3ec831847fffffffffffe12b57f7ee11 <|
  consChunk 288 0x800000000146737ed049786b8000000001a71d08ef88cf49800000000000030722807533 <|
  consChunk 288 0x8000000000134fdf3628f6c180000000004637b5d20b64ec800000000093186fd9c49616 <|
  consChunk 288 0x800000000045e07a3c4b5f80800000000003887fd5ac96ef800000000001726c48569b79 <|
  consChunk 288 0x8000000000583e0f1eb49a2080000000003c2ddb7ec002318000000000270f3c23695427 <|
  consChunk 288 0x8000000000012f712f4e8b6e800000000022ad5e722419b080000000001283ee3390dfbb <|
  consChunk 288 0x800000000000cca29204b5f48000000000058273e09f6159800000000017a4c7e14989b7 <|
  consChunk 288 0x800000000003b1ca66386879800000000003038339ed19aa80000000000a74a65126e85c <|
  consChunk 288 0x800000000004801ca9723b918000000000042323eb2bf7c4800000000008bc3c09002e09 <|
  consChunk 288 0x80000000000060ab86253fe680000000000429bcbc0b28cd800000000008493351e22230 <|
  0x800000000000a99658ad5c76800000000005c7956cb8966c800000000000000992cf09c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `924` pass. -/
theorem node0924_first : firstCheck 924 node0924 = true := by
  cega

/-- The fields `13` to `24` of the node `924` pass. -/
theorem node0924_second : fieldsCheck 13 12 924 node0924 = true := by
  cega

/-- The stored value of the node `925`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0925 : ℕ :=
  consChunk 288 0x800000000000e38d123015bc800000000003586ffbf8cea77ffffffffffc5bfa63260419 <|
  consChunk 288 0x80000000000088543c15e2a67fffffffffff2d95c99a79337fffffffffff2110ca661ffe <|
  consChunk 288 0x7fffffffffff946ad0971e7780000000000031699d10d50e7fffffffffff97c499db9620 <|
  consChunk 288 0x8000000000001c0b8e37bf607fffffffffffaece09f9b2388000000000002a9091107e82 <|
  consChunk 288 0x7fffffffffffccbc1b396fa77fffffffffffe3b0b168eca68000000000000b082eaa40fb <|
  consChunk 288 0x800000000000047565ade184800000000000239601e86fa17ffffffffffff78113e9d6f9 <|
  consChunk 288 0x80000000000005dd1f3cbf8280000000000013dac9c21a237fffffffffffee0fc22baf69 <|
  consChunk 288 0x7ffffffffffffbbb044042ad7ffffffffffff40a0c5d423c7fffffffffffe18e758f5503 <|
  consChunk 288 0x800000000146171360c328fd8000000001a68cff7246fe43800000000000029a2f67e804 <|
  consChunk 288 0x800000000014342f699a46eb800000000047474046dc0c918000000000938a853827af93 <|
  consChunk 288 0x8000000000472a85da6f187e8000000000033a876dc6365d800000000001895a4ce95d54 <|
  consChunk 288 0x8000000000599cc7fcd6d00180000000003b2c89423306b3800000000025ba7543e0b581 <|
  consChunk 288 0x80000000000142c0d5dee8e08000000000228e428fb71e438000000000144c079be0734c <|
  consChunk 288 0x800000000000d4c1196c0f49800000000005706c49ed69d080000000001915ce026ab3d8 <|
  consChunk 288 0x800000000003c84524a45ea48000000000030855c181261480000000000b1192c6eec645 <|
  consChunk 288 0x800000000004d0e2e20aed0e800000000003a8370e2cb6ca800000000008c27310ffa992 <|
  consChunk 288 0x8000000000006143c506f3058000000000042f73a2283ab7800000000007b29d15ddce8c <|
  0x800000000000a91b6f276105800000000005ceb6f9f329728000000000000009a0d9c143

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `925` pass. -/
theorem node0925_first : firstCheck 925 node0925 = true := by
  cega

/-- The fields `13` to `24` of the node `925` pass. -/
theorem node0925_second : fieldsCheck 13 12 925 node0925 = true := by
  cega

/-- The stored value of the node `926`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0926 : ℕ :=
  consChunk 288 0x800000000000e4c9dd67dc808000000000035d05fb818b597ffffffffffc57427701445f <|
  consChunk 288 0x8000000000008862a3ee624a7fffffffffff2bfaece3cc0e7fffffffffff202c36d40d08 <|
  consChunk 288 0x7fffffffffff94663f3148e58000000000003171dd0149e37fffffffffff96795e4836f7 <|
  consChunk 288 0x8000000000001b6dcf9234647fffffffffffae3a2ad772888000000000002b298b666c1a <|
  consChunk 288 0x7fffffffffffcbda131835ae7fffffffffffe3b4aa07bf668000000000000b281ad46082 <|
  consChunk 288 0x80000000000004f32921d05d80000000000023481511a30e7ffffffffffff7bde3fdac68 <|
  consChunk 288 0x80000000000005b3d6f2916780000000000014d082dbc2037fffffffffffee182d5a374f <|
  consChunk 288 0x7ffffffffffffb45c56efdc67ffffffffffff3abfe091ef47fffffffffffe1fbf8836617 <|
  consChunk 288 0x800000000146108758335fb88000000001a67b947e9b67f8800000000000022c79d5b212 <|
  consChunk 288 0x800000000015239e1ebf6b23800000000048676a93d00a018000000000941fe2d3634507 <|
  consChunk 288 0x8000000000487929032c8569800000000002fac39a3a6973800000000001abc4ee0fe56b <|
  consChunk 288 0x80000000005af22ccc9ba31c80000000003a265f3889669e8000000000246a7438a1fd8e <|
  consChunk 288 0x80000000000157f2f95506e48000000000226238822395cc80000000001636b221a07cf8 <|
  consChunk 288 0x800000000000e5027081f3b180000000000562852d5f25e780000000001a89fcc0ddc859 <|
  consChunk 288 0x800000000003f3ca681d41bb8000000000030ef7be234ebb80000000000bacf4e1c0107f <|
  consChunk 288 0x8000000000051fcce0666ca5800000000003350a1cf10f35800000000008c735796532f3 <|
  consChunk 288 0x80000000000061c5f60bbc0a80000000000439e3f9d767f98000000000071b8ad85c2942 <|
  0x800000000000a8aa95198d40800000000005d56100d85af68000000000000009ae33e397

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `926` pass. -/
theorem node0926_first : firstCheck 926 node0926 = true := by
  cega

/-- The fields `13` to `24` of the node `926` pass. -/
theorem node0926_second : fieldsCheck 13 12 926 node0926 = true := by
  cega

/-- The stored value of the node `927`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0927 : ℕ :=
  consChunk 288 0x800000000000e5df55897e9880000000000360c0aac34ea37ffffffffffc534b28eabaef <|
  consChunk 288 0x800000000000884f18856dd87fffffffffff2a8b1965fac57fffffffffff1f84f033f986 <|
  consChunk 288 0x7fffffffffff947965372bcd800000000000316d3020d2877fffffffffff9545b499653f <|
  consChunk 288 0x8000000000001ac7365dc1c37fffffffffffadb790a2101c8000000000002bb763bc93cd <|
  consChunk 288 0x7fffffffffffcb046db9ba3b7fffffffffffe3bfda161e658000000000000b470ed0fa19 <|
  consChunk 288 0x800000000000056e0d5ad94780000000000022f1168913b47ffffffffffff7fef277fd47 <|
  consChunk 288 0x8000000000000584efb41dcd80000000000015c34cbfb5587fffffffffffee25a47ed777 <|
  consChunk 288 0x7ffffffffffffaccac9795817ffffffffffff35452a103cd7fffffffffffe273b3a09ab2 <|
  consChunk 288 0x8000000001465dcf3617337b8000000001a6e67f1278f28080000000000001be47fd78dc <|
  consChunk 288 0x8000000000161eb05afc036080000000004998865bd359e7800000000094d87eea2063d7 <|
  consChunk 288 0x800000000049cb0f120f8c4c800000000002c8efefc1d1da800000000001d9b47dbf3674 <|
  consChunk 288 0x80000000005c3cb9c116622f8000000000391ae96179832f8000000000231ecea3db0369 <|
  consChunk 288 0x8000000000016f0fb81f7315800000000022295ce8f188d180000000001843fb7e58aff8 <|
  consChunk 288 0x800000000000fd719f97e826800000000005598bfa5fb98a80000000001bffe558fdc2ea <|
  consChunk 288 0x8000000000043468d966542080000000000317709b6a2be380000000000c45ec4f5bccc7 <|
  consChunk 288 0x8000000000056c4058c64b2d800000000002ca62342888e0800000000008cb5fe0c285b8 <|
  consChunk 288 0x800000000000623187312b4080000000000448970eeb3f1380000000000684e7ea406d2f <|
  0x800000000000a84604f64a1e800000000005db8efaec2c358000000000000009ba9f8534

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `927` pass. -/
theorem node0927_first : firstCheck 927 node0927 = true := by
  cega

/-- The fields `13` to `24` of the node `927` pass. -/
theorem node0927_second : fieldsCheck 13 12 927 node0927 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
