/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0136
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1184` to `1191` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1184` to `1191`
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

* `node1184` to `node1191`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1184_first`, `_second` to `node1191_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1184`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1184 : ℕ :=
  consChunk 288 0x800000000000002fbf83b63a80000000000000f062b557ab7fffffffffffff1f2a90dcd9 <|
  consChunk 288 0x8000000000000021f9f317027fffffffffffffcbf51a0fec7fffffffffffffbe3c6f22b3 <|
  consChunk 288 0x7fffffffffffffec9b97dc0c8000000000000010d2ea18f67fffffffffffffe08b5c823b <|
  consChunk 288 0x800000000000000a51f5401a7ffffffffffffff7e03311b68000000000000016405e2ff6 <|
  consChunk 288 0x7ffffffffffffffae3659bf77ffffffffffffff7ebc4de05800000000000000c7c5b056a <|
  consChunk 288 0x7ffffffffffffffbdb12e954800000000000000abb8752b07fffffffffffffffb2883167 <|
  consChunk 288 0x800000000000000021235a3d8000000000000002e9e73e607ffffffffffffffac8f75295 <|
  consChunk 288 0x7ffffffffffffffd7f3cb82c7ffffffffffffffe8e4ea8677ffffffffffffff864575cb9 <|
  consChunk 288 0x8000000000000e7eef26c8c280000000000018492bcd31c28000000000000000dccc405c <|
  consChunk 288 0x80000000000003cc7755abb1800000000000045fa39577fe800000000000060c612b711a <|
  consChunk 288 0x800000000000050326737fd0800000000000058890718b38800000000000038f7ca1deda <|
  consChunk 288 0x80000000000003fe43a414e58000000000000302b86ecd5280000000000001b732d8f5fe <|
  consChunk 288 0x800000000000000dc86dbf5e80000000000004c3f432ed2280000000000000228cafcad0 <|
  consChunk 288 0x800000000000018d34a0b43d800000000000000d11d0f136800000000000063d83d0823c <|
  consChunk 288 0x80000000000004c66954f7ee800000000000002bb8cf107f80000000000002610ad50f5a <|
  consChunk 288 0x8000000000000008a2cc1884800000000000025a57525f91800000000000010ca913b466 <|
  consChunk 288 0x80000000000000196000c90080000000000000fbc3943acd80000000000001dbe210eef7 <|
  0x8000000000001fe82d96a3fa8000000000001960624393f68000000000000001b985c9b5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1184` pass. -/
theorem node1184_first : firstCheck 1184 node1184 = true := by
  cega

/-- The fields `13` to `24` of the node `1184` pass. -/
theorem node1184_second : fieldsCheck 13 12 1184 node1184 = true := by
  cega

/-- The stored value of the node `1185`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1185 : ℕ :=
  consChunk 288 0x800000000000002e9f1c39ea80000000000000ebce30f2697fffffffffffff2402f359ad <|
  consChunk 288 0x8000000000000021660277e87fffffffffffffcd21ba3f6b7fffffffffffffbf6fb2552c <|
  consChunk 288 0x7fffffffffffffececef2cc6800000000000001099b096ec7fffffffffffffe15264a923 <|
  consChunk 288 0x800000000000000a1523b6c07ffffffffffffff7ebe74f418000000000000015b1688fc3 <|
  consChunk 288 0x7ffffffffffffffadbdbad267ffffffffffffff819217035800000000000000c1dff5c37 <|
  consChunk 288 0x7ffffffffffffffc03813170800000000000000a7141a5117fffffffffffffffb8f2136f <|
  consChunk 288 0x800000000000000011f8b1018000000000000002f6189fff7ffffffffffffffae8683f80 <|
  consChunk 288 0x7ffffffffffffffd7b3bb3277ffffffffffffffe9806519d7ffffffffffffff89f87322e <|
  consChunk 288 0x8000000000000d27548471f1800000000000160d6a5ed6ec8000000000000000cf180312 <|
  consChunk 288 0x8000000000000378c459ace380000000000003f9d195a6bf80000000000005848721b015 <|
  consChunk 288 0x80000000000004982b0bc8898000000000000510d84a0480800000000000033df7528fc8 <|
  consChunk 288 0x80000000000003a3967c875a80000000000002c153981d0b800000000000018f95e17318 <|
  consChunk 288 0x800000000000000c824ba31e80000000000004607eeca047800000000000001d922d8748 <|
  consChunk 288 0x800000000000016c1f67b0d1800000000000000b5ea5fced80000000000005b81d9a62ff <|
  consChunk 288 0x8000000000000463309e3efc80000000000000284ab245a3800000000000023011d8e060 <|
  consChunk 288 0x80000000000000079219ba54800000000000022a1b3c2fb980000000000000f72fd3ce94 <|
  consChunk 288 0x8000000000000018ddf60d0a80000000000000e7c99ea94c80000000000001b5b11457ad <|
  0x8000000000001f482f207ee6800000000000190b13616b5f8000000000000001ba7be86b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1185` pass. -/
theorem node1185_first : firstCheck 1185 node1185 = true := by
  cega

/-- The fields `13` to `24` of the node `1185` pass. -/
theorem node1185_second : fieldsCheck 13 12 1185 node1185 = true := by
  cega

/-- The stored value of the node `1186`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1186 : ℕ :=
  consChunk 288 0x800000000000002d86f2c46f80000000000000e7522d5a747fffffffffffff28bbd10357 <|
  consChunk 288 0x8000000000000020d4c3724b7fffffffffffffce4643867c7fffffffffffffc09cd6dc7f <|
  consChunk 288 0x7fffffffffffffed3ce24310800000000000001061496afa7fffffffffffffe213b1b4f1 <|
  consChunk 288 0x8000000000000009da417e727ffffffffffffff7f83021ce800000000000001526b411c4 <|
  consChunk 288 0x7ffffffffffffffad53cb60d7ffffffffffffff8455841c4800000000000000bc28f57f7 <|
  consChunk 288 0x7ffffffffffffffc2a96e9af800000000000000a293918a47fffffffffffffffbef7caaf <|
  consChunk 288 0x80000000000000000372f17080000000000000030185fb577ffffffffffffffb071a0bd2 <|
  consChunk 288 0x7ffffffffffffffd77a7ef6f7ffffffffffffffea1837e447ffffffffffffff8d8ebb6bb <|
  consChunk 288 0x8000000000000be940c9a5af80000000000013f9efbe6b2d8000000000000000c1c28fba <|
  consChunk 288 0x800000000000032a2d159afb800000000000039b6d43d1298000000000000505415b6f93 <|
  consChunk 288 0x8000000000000433600f190780000000000004a0245594b380000000000002f22cf0c89f <|
  consChunk 288 0x800000000000034f1847efc68000000000000283e07e414d800000000000016ad8f2ed5c <|
  consChunk 288 0x800000000000000b528a29bf8000000000000402956fa4bd80000000000000193b58488a <|
  consChunk 288 0x800000000000014cee09bcc08000000000000009db5cccb5800000000000053aae164912 <|
  consChunk 288 0x8000000000000405927f4770800000000000002508d76e048000000000000201d4b4b3eb <|
  consChunk 288 0x80000000000000069c86fe5480000000000001fc75356b3c80000000000000e2d1453c1b <|
  consChunk 288 0x80000000000000185eda469780000000000000d4ef597e2280000000000001919ca14c7f <|
  0x8000000000001ea607c080f280000000000018b717251c818000000000000001bb72d8b0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1186` pass. -/
theorem node1186_first : firstCheck 1186 node1186 = true := by
  cega

/-- The fields `13` to `24` of the node `1186` pass. -/
theorem node1186_second : fieldsCheck 13 12 1186 node1186 = true := by
  cega

/-- The stored value of the node `1187`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1187 : ℕ :=
  consChunk 288 0x800000000000002c779b04da80000000000000e2eec28e157fffffffffffff2d55300540 <|
  consChunk 288 0x800000000000002046b46df27fffffffffffffcf62419f577fffffffffffffc1c35fafb3 <|
  consChunk 288 0x7fffffffffffffed8b00a2a9800000000000001029d30a397fffffffffffffe2ced7541d <|
  consChunk 288 0x8000000000000009a17a7b387ffffffffffffff804b7b76b8000000000000014a09bbf90 <|
  consChunk 288 0x7ffffffffffffffacf4cdfcf7ffffffffffffff870728324800000000000000b6a4ec023 <|
  consChunk 288 0x7ffffffffffffffc502533e18000000000000009e38a5cab7fffffffffffffffc47b94ed <|
  consChunk 288 0x7ffffffffffffffff5afd2aa80000000000000030c56605e7ffffffffffffffb2511dd51 <|
  consChunk 288 0x7ffffffffffffffd7479cc2f7ffffffffffffffeaadf70c77ffffffffffffff910703282 <|
  consChunk 288 0x8000000000000ac4110e4feb800000000000120bf9d86b058000000000000000b4b72195 <|
  consChunk 288 0x80000000000002e02bd2e0288000000000000344669dfcdb800000000000048dbd3d6482 <|
  consChunk 288 0x80000000000003d4ab4202828000000000000435ec64175e80000000000002ac161e5034 <|
  consChunk 288 0x8000000000000300b0002acc800000000000024a04b851c88000000000000148fb4aaac5 <|
  consChunk 288 0x800000000000000a38a0ae1680000000000003a9e813ad4580000000000000157005fcc3 <|
  consChunk 288 0x800000000000012f89f18d18800000000000000881e1284080000000000004c51aa04a5b <|
  consChunk 288 0x80000000000003ad7da66bf68000000000000021f2d86b4580000000000001d62c246f00 <|
  consChunk 288 0x8000000000000005c0adc29b80000000000001d14ef37b8980000000000000cf83dc0991 <|
  consChunk 288 0x8000000000000017e29a632780000000000000c32ffe8b1a800000000000016f9a70810a <|
  0x8000000000001e0620e2d1e180000000000018655d5dc4af8000000000000001bc59190b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1187` pass. -/
theorem node1187_first : firstCheck 1187 node1187 = true := by
  cega

/-- The fields `13` to `24` of the node `1187` pass. -/
theorem node1187_second : fieldsCheck 13 12 1187 node1187 = true := by
  cega

/-- The stored value of the node `1188`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1188 : ℕ :=
  consChunk 288 0x800000000000002b71634ad080000000000000dea3cf07e47fffffffffffff31cf58cd2a <|
  consChunk 288 0x800000000000001fbc208c3a7fffffffffffffd07579480b7fffffffffffffc2e3082ef5 <|
  consChunk 288 0x7fffffffffffffedd705b7bc800000000000000ff35cbe197fffffffffffffe38398fc3b <|
  consChunk 288 0x80000000000000096ae5923b7ffffffffffffff81146fe7580000000000000141f536f1b <|
  consChunk 288 0x7ffffffffffffffac9e636327ffffffffffffff89a784b34800000000000000b15664066 <|
  consChunk 288 0x7ffffffffffffffc740ef9478000000000000009a04489a27fffffffffffffffc96b5466 <|
  consChunk 288 0x7fffffffffffffffe8c2b9fd800000000000000316a2547f7ffffffffffffffb4253bd0c <|
  consChunk 288 0x7ffffffffffffffd71aca30d7ffffffffffffffeb42a01397ffffffffffffff9460951ee <|
  consChunk 288 0x80000000000009b6a849d5dc800000000000104164e817778000000000000000a7e8925c <|
  consChunk 288 0x800000000000029a74f6399680000000000002f478b9ace7800000000000041d8498452c <|
  consChunk 288 0x800000000000037be0e4deff80000000000003d1da7fbb6c800000000000026b811e44fd <|
  consChunk 288 0x80000000000002b825b013ff80000000000002138577f6a98000000000000129e2900902 <|
  consChunk 288 0x8000000000000009340a378a80000000000003563d4f9f3180000000000000121c8a3a95 <|
  consChunk 288 0x8000000000000113e2c5afd680000000000000074d01192480000000000004572c409f76 <|
  consChunk 288 0x800000000000035acf480ac4800000000000001f08482f5b80000000000001acf92b7a39 <|
  consChunk 288 0x8000000000000004fc7a02cc80000000000001a896783d9b80000000000000bd3fdf7b15 <|
  consChunk 288 0x80000000000000176923dabf80000000000000b2835340f7800000000000014f9cb34fb4 <|
  0x8000000000001d6722e7b93880000000000018264f8f73338000000000000001bbfee2ff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1188` pass. -/
theorem node1188_first : firstCheck 1188 node1188 = true := by
  cega

/-- The fields `13` to `24` of the node `1188` pass. -/
theorem node1188_second : fieldsCheck 13 12 1188 node1188 = true := by
  cega

/-- The stored value of the node `1189`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1189 : ℕ :=
  consChunk 288 0x800000000000002a743b786580000000000000da70dcf6197fffffffffffff362aed9d4e <|
  consChunk 288 0x800000000000001f350bd1d17fffffffffffffd17ffd84d37fffffffffffffc3fbdb28bd <|
  consChunk 288 0x7fffffffffffffee20e92e77800000000000000fbde031947fffffffffffffe431fbdaad <|
  consChunk 288 0x8000000000000009367d95157ffffffffffffff81dd165958000000000000013a2d8e12b <|
  consChunk 288 0x7ffffffffffffffac50137f17ffffffffffffff8c3702f89800000000000000ac3d911b8 <|
  consChunk 288 0x7ffffffffffffffc964f6a1a80000000000000095f64531a7fffffffffffffffcdc45b9e <|
  consChunk 288 0x7fffffffffffffffdcb144cb8000000000000003206dee127ffffffffffffffb5ee23d3f <|
  consChunk 288 0x7ffffffffffffffd6f4041de7ffffffffffffffebd663e8f7ffffffffffffff979b87565 <|
  consChunk 288 0x80000000000008bf80f4875e8000000000000e989f461c4680000000000000009b543a8b <|
  consChunk 288 0x8000000000000258f8c3076980000000000002ab33474f5580000000000003b478644494 <|
  consChunk 288 0x8000000000000328c70fe2018000000000000373cea29f1580000000000002301bb28123 <|
  consChunk 288 0x8000000000000275289dc2a780000000000001e04c60560f800000000000010d62bf5dd6 <|
  consChunk 288 0x800000000000000844196be18000000000000307748e6a6d800000000000000f33377cc3 <|
  consChunk 288 0x80000000000000f9ee45f86080000000000000063924aecd80000000000003f093d27503 <|
  consChunk 288 0x800000000000030d554d82a3800000000000001c487c43b1800000000000018627312eca <|
  consChunk 288 0x80000000000000044dcb7a8f80000000000001823db35b7c80000000000000ac00446362 <|
  consChunk 288 0x8000000000000016f264ab8f80000000000000a2de206a9280000000000001319252b35b <|
  0x8000000000001ccd36259cb380000000000017ed966cd0fc8000000000000001bb3eff72

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1189` pass. -/
theorem node1189_first : firstCheck 1189 node1189 = true := by
  cega

/-- The fields `13` to `24` of the node `1189` pass. -/
theorem node1189_second : fieldsCheck 13 12 1189 node1189 = true := by
  cega

/-- The stored value of the node `1190`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1190 : ℕ :=
  consChunk 288 0x80000000000000297fb0738580000000000000d6551b5dff7fffffffffffff3a68ee356a <|
  consChunk 288 0x800000000000001eb12f217f7fffffffffffffd28233cd6b7fffffffffffffc50e380d17 <|
  consChunk 288 0x7fffffffffffffee68e1f35c800000000000000f893fdfed7fffffffffffffe4da4a81b0 <|
  consChunk 288 0x8000000000000009042026827ffffffffffffff82a77138980000000000000132af0952f <|
  consChunk 288 0x7ffffffffffffffac0b6912d7ffffffffffffff8eb5f336e800000000000000a7582c28f <|
  consChunk 288 0x7ffffffffffffffcb6fb323f800000000000000920d3257a7fffffffffffffffd193f78f <|
  consChunk 288 0x7fffffffffffffffd172bdcd800000000000000329a77fad7ffffffffffffffb7abe6c94 <|
  consChunk 288 0x7ffffffffffffffd6d395d677ffffffffffffffec689e5cb7ffffffffffffff9ab8c45a0 <|
  consChunk 288 0x80000000000007dcc7b1c12c8000000000000d107716275280000000000000008f028eb1 <|
  consChunk 288 0x800000000000021bd0b2f966800000000000026803734ba08000000000000352ae6b6da6 <|
  consChunk 288 0x80000000000002db1b2b4fec800000000000031bd140d31380000000000001f97c502ede <|
  consChunk 288 0x800000000000023757e462de80000000000001b060ae65a980000000000000f34499eaa5 <|
  consChunk 288 0x800000000000000767d6fa8280000000000002bd81b46394800000000000000cabdcdc93 <|
  consChunk 288 0x80000000000000e1a66598a580000000000000054469cc208000000000000390f1aa1368 <|
  consChunk 288 0x80000000000002c4d30726638000000000000019b265f26c8000000000000161ab15b0e9 <|
  consChunk 288 0x8000000000000003b2e085a1800000000000015e3919a9d8800000000000009bc2971a18 <|
  consChunk 288 0x80000000000000167e4b55c680000000000000943336510b800000000000011567cb11c5 <|
  0x8000000000001c325d5865d780000000000017b52f601b178000000000000001ba86f319

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1190` pass. -/
theorem node1190_first : firstCheck 1190 node1190 = true := by
  cega

/-- The fields `13` to `24` of the node `1190` pass. -/
theorem node1190_second : fieldsCheck 13 12 1190 node1190 = true := by
  cega

/-- The stored value of the node `1191`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1191 : ℕ :=
  consChunk 288 0x800000000000002892fcc91280000000000000d24f6c602b7fffffffffffff3e8aa7165b <|
  consChunk 288 0x800000000000001e3004b3157fffffffffffffd37cc67c1e7fffffffffffffc61ac569ee <|
  consChunk 288 0x7fffffffffffffeeaf5b630a800000000000000f554ab2137fffffffffffffe57d09bb3e <|
  consChunk 288 0x8000000000000008d392c40b7ffffffffffffff8377d3adb8000000000000012b72ed8a1 <|
  consChunk 288 0x7ffffffffffffffabd39b2c17ffffffffffffff9124910a9800000000000000a2a1d78db <|
  consChunk 288 0x7ffffffffffffffcd63c36118000000000000008e46a50a17fffffffffffffffd4f4a554 <|
  consChunk 288 0x7fffffffffffffffc6f28e118000000000000003322b135c7ffffffffffffffb95e81aa5 <|
  consChunk 288 0x7ffffffffffffffd6ba0e49d7ffffffffffffffecf7fc48c7ffffffffffffff9db9e79ce <|
  consChunk 288 0x800000000000070c819a71758000000000000ba7db088fcd800000000000000083055d31 <|
  consChunk 288 0x80000000000001e32103de67800000000000022a3e6f4b1580000000000002f8441055cc <|
  consChunk 288 0x800000000000029298074b1c80000000000002c9f97abe8080000000000001c729a571bd <|
  consChunk 288 0x80000000000001fe4aaa79e78000000000000183d697581080000000000000db48bbcc63 <|
  consChunk 288 0x80000000000000069e02f51a8000000000000278627797b0800000000000000a814054fb <|
  consChunk 288 0x80000000000000cb06629d8c80000000000000046df33e628000000000000337de538017 <|
  consChunk 288 0x800000000000028106f1941b8000000000000017449baf47800000000000013f7f520598 <|
  consChunk 288 0x80000000000000032a43e2b5800000000000013c7dcd6f1c800000000000008c85e36290 <|
  consChunk 288 0x80000000000000160cc6d78e80000000000000867497eb6e80000000000000fb0890256d <|
  0x8000000000001b94e53106c5800000000000177dbd1fcadf8000000000000001b9cabbfd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1191` pass. -/
theorem node1191_first : firstCheck 1191 node1191 = true := by
  cega

/-- The fields `13` to `24` of the node `1191` pass. -/
theorem node1191_second : fieldsCheck 13 12 1191 node1191 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
