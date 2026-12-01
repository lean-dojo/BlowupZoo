/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0668
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5440` to `5447` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5440` to `5447`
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

* `node5440` to `node5447`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5440_first`, `_second` to `node5447_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5440`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5440 : ℕ :=
  consChunk 288 0x8000000000000001056713588000000000000003aeaa26157ffffffffffffff60dcdd06f <|
  consChunk 288 0x8000000000000000a0b9cb4b7fffffffffffffff02929e397ffffffffffffffedb206cf1 <|
  consChunk 288 0x7fffffffffffffffa5601ebe800000000000000078fdadef7fffffffffffffff7a652bb3 <|
  consChunk 288 0x800000000000000030dcfdf37fffffffffffffffd17ee28d800000000000000064130af1 <|
  consChunk 288 0x7fffffffffffffffda687cf47fffffffffffffffdba89957800000000000000030622e8f <|
  consChunk 288 0x7ffffffffffffffff40ef14b80000000000000002c054bc880000000000000000060f3a3 <|
  consChunk 288 0x7ffffffffffffffff92cd36c80000000000000001a20596d7fffffffffffffffeb3092b2 <|
  consChunk 288 0x7fffffffffffffffeda20c387ffffffffffffffffb1241b87fffffffffffffffe412e621 <|
  consChunk 288 0x80000000000331df41e35b31800000000089d061388776627ffffffffffffffffe86e251 <|
  consChunk 288 0x80000000000003f780711aa080000000000013052661783980000000000022ac3d951ce5 <|
  consChunk 288 0x8000000000000b6f806ea41e8000000000000038514fc7e8800000000000030bd6f325e2 <|
  consChunk 288 0x800000000000006649381ee680000000000000372d26e5dd80000000000001bc4daf083f <|
  consChunk 288 0x80000000000000030d509d7c80000000000000032173433280000000000000032bdbd7c4 <|
  consChunk 288 0x8000000000000000ffe169c18000000000000001b3868df7800000000000000e8739259d <|
  consChunk 288 0x8000000000000001011f9c43800000000000000d67c49f6980000000000000002c2a798d <|
  consChunk 288 0x8000000000000002760fbdbc8000000000000000823fbcbd80000000000000082407439c <|
  consChunk 288 0x800000000000000078d4e0c180000000000000017888ec6680000000000000057265a466 <|
  0x8000000000008e4ffa9871ad8000000000002a7bb5dc2cf88000000000000000211da0de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5440` pass. -/
theorem node5440_first : firstCheck 5440 node5440 = true := by
  cega

/-- The fields `13` to `24` of the node `5440` pass. -/
theorem node5440_second : fieldsCheck 13 12 5440 node5440 = true := by
  cega

/-- The stored value of the node `5441`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5441 : ℕ :=
  consChunk 288 0x800000000000000100eb1de080000000000000039f9005627ffffffffffffff6313d7a71 <|
  consChunk 288 0x80000000000000009dbeeef67fffffffffffffff06e648ad7ffffffffffffffee02c621a <|
  consChunk 288 0x7fffffffffffffffa73900e880000000000000007712aceb7fffffffffffffff7ce5171a <|
  consChunk 288 0x80000000000000002fec13767fffffffffffffffd28a9b0f8000000000000000622b7dbc <|
  consChunk 288 0x7fffffffffffffffdb38d95d7fffffffffffffffdc2e696980000000000000002f5ecdde <|
  consChunk 288 0x7ffffffffffffffff46df79780000000000000002b3b32c88000000000000000007eae52 <|
  consChunk 288 0x7ffffffffffffffff92aad7780000000000000001990aacf7fffffffffffffffeb7cc637 <|
  consChunk 288 0x7fffffffffffffffedf2f9687ffffffffffffffffb0a16347fffffffffffffffe4948c66 <|
  consChunk 288 0x8000000000032c475449d699800000000088f76265119f417ffffffffffffffffea29096 <|
  consChunk 288 0x80000000000003f377ba7ec980000000000012dd26bdd0008000000000002284000e50a4 <|
  consChunk 288 0x8000000000000b5ec06fb10980000000000000378c5a4d9b8000000000000304812d351d <|
  consChunk 288 0x800000000000006562e1b4f48000000000000036f1c4e44a80000000000001b89364cd16 <|
  consChunk 288 0x8000000000000002fdd8e5a580000000000000031b5e15d1800000000000000327156e52 <|
  consChunk 288 0x8000000000000000fc7f95cf8000000000000001b2a1d3ba800000000000000e5e48dfb4 <|
  consChunk 288 0x8000000000000000fcaa7b32800000000000000d43fe48f080000000000000002ae5e054 <|
  consChunk 288 0x80000000000000026f3aa42b800000000000000080982b4580000000000000081c1eb930 <|
  consChunk 288 0x8000000000000000770ae66a8000000000000001748e59d6800000000000000563ab54ee <|
  0x8000000000008e0f18a74b848000000000002a52083c75f9800000000000000020fe64e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5441` pass. -/
theorem node5441_first : firstCheck 5441 node5441 = true := by
  cega

/-- The fields `13` to `24` of the node `5441` pass. -/
theorem node5441_second : fieldsCheck 13 12 5441 node5441 = true := by
  cega

/-- The stored value of the node `5442`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5442 : ℕ :=
  consChunk 288 0x8000000000000000fc71900a800000000000000390a237a47ffffffffffffff654426031 <|
  consChunk 288 0x80000000000000009ac4591e7fffffffffffffff0b357d217ffffffffffffffee531edb4 <|
  consChunk 288 0x7fffffffffffffffa913d8568000000000000000752b13ba7fffffffffffffff7f656287 <|
  consChunk 288 0x80000000000000002efad3f97fffffffffffffffd398c51980000000000000006042f132 <|
  consChunk 288 0x7fffffffffffffffdc0ad8c87fffffffffffffffdcb2176180000000000000002e599af0 <|
  consChunk 288 0x7ffffffffffffffff4cf1d0580000000000000002a7176d78000000000000000009df06f <|
  consChunk 288 0x7ffffffffffffffff926d2ef800000000000000018ffcf117fffffffffffffffebc7b946 <|
  consChunk 288 0x7fffffffffffffffee43a1687ffffffffffffffffb0031ce7fffffffffffffffe5161600 <|
  consChunk 288 0x80000000000326bef5616c1c8000000000881f9b222a7b857ffffffffffffffffebf5ee3 <|
  consChunk 288 0x80000000000003ef630113e480000000000012b66cbabba5800000000000225b57991707 <|
  consChunk 288 0x8000000000000b4df79eb8838000000000000036f4b03ad880000000000002fda5ffd207 <|
  consChunk 288 0x800000000000006497d11bf38000000000000036be2a9d2780000000000001b52104e7f2 <|
  consChunk 288 0x8000000000000002ee82a62680000000000000031c2aff3d800000000000000325374901 <|
  consChunk 288 0x8000000000000000fb4c0ae78000000000000001b2ebcad0800000000000000e3f9659ee <|
  consChunk 288 0x8000000000000000fb8cbaf5800000000000000d2057ed2c80000000000000002c580671 <|
  consChunk 288 0x8000000000000002686b002680000000000000007fff47e6800000000000000815bd0de4 <|
  consChunk 288 0x80000000000000007547bcd3800000000000000170aa8916800000000000000555bfc47d <|
  0x8000000000008dce44297fd18000000000002a287e29a6b6800000000000000020df4df8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5442` pass. -/
theorem node5442_first : firstCheck 5442 node5442 = true := by
  cega

/-- The fields `13` to `24` of the node `5442` pass. -/
theorem node5442_second : fieldsCheck 13 12 5442 node5442 = true := by
  cega

/-- The stored value of the node `5443`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5443 : ℕ :=
  consChunk 288 0x8000000000000000f82755e68000000000000003820dfa117ffffffffffffff676b31844 <|
  consChunk 288 0x800000000000000097edab667fffffffffffffff0f5aa5447ffffffffffffffeea0898f3 <|
  consChunk 288 0x7fffffffffffffffaad2e7c08000000000000000735204457fffffffffffffff81c668ab <|
  consChunk 288 0x80000000000000002e1675ba7fffffffffffffffd4941f3380000000000000005e739b76 <|
  consChunk 288 0x7fffffffffffffffdccefcab7fffffffffffffffdd34681680000000000000002d64b813 <|
  consChunk 288 0x7ffffffffffffffff526ac6a800000000000000029b08e8f800000000000000000b7a0ef <|
  consChunk 288 0x7ffffffffffffffff9278c26800000000000000018785e2e7fffffffffffffffec121159 <|
  consChunk 288 0x7fffffffffffffffee91579d7ffffffffffffffffafae6e77fffffffffffffffe591c779 <|
  consChunk 288 0x8000000000032141106e6fac800000000087492613fc7d5f7ffffffffffffffffed81944 <|
  consChunk 288 0x80000000000003eb5eda16e480000000000012902943ca208000000000002232e423ee31 <|
  consChunk 288 0x8000000000000b3d420b24ce80000000000000366b759ba480000000000002f6f184cf93 <|
  consChunk 288 0x8000000000000063d522e740800000000000003691a266cb80000000000001b1c437ff60 <|
  consChunk 288 0x8000000000000002df45101d800000000000000320b0e40e80000000000000032528e4cb <|
  consChunk 288 0x8000000000000000fac9942d8000000000000001b3d058a7800000000000000e2473b095 <|
  consChunk 288 0x8000000000000000fbcbfc75800000000000000cfcc3491a80000000000000002f58f9d6 <|
  consChunk 288 0x80000000000000026200c5e780000000000000007f8f620580000000000000080feb9ed0 <|
  consChunk 288 0x8000000000000000738b48d980000000000000016d1aee89800000000000000547dcfd27 <|
  0x8000000000008d8d759f994080000000000029ff137696b6800000000000000020c05ee2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5443` pass. -/
theorem node5443_first : firstCheck 5443 node5443 = true := by
  cega

/-- The fields `13` to `24` of the node `5443` pass. -/
theorem node5443_second : fieldsCheck 13 12 5443 node5443 = true := by
  cega

/-- The stored value of the node `5444`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5444 : ℕ :=
  consChunk 288 0x8000000000000000f43163bc800000000000000373f891977ffffffffffffff6986dc141 <|
  consChunk 288 0x8000000000000000955836337fffffffffffffff1336d5f97ffffffffffffffeee8f0aa1 <|
  consChunk 288 0x7fffffffffffffffac5dc28f80000000000000007190abff7fffffffffffffff83ee1fbb <|
  consChunk 288 0x80000000000000002d49cbc67fffffffffffffffd56b34af80000000000000005cd30eee <|
  consChunk 288 0x7fffffffffffffffdd78899b7fffffffffffffffddb5fab080000000000000002c8f128f <|
  consChunk 288 0x7ffffffffffffffff56b0872800000000000000028ff6f6f800000000000000000c5f405 <|
  consChunk 288 0x7ffffffffffffffff931fad180000000000000001803109f7fffffffffffffffec5c52eb <|
  consChunk 288 0x7fffffffffffffffeed9e3627ffffffffffffffffaff63677fffffffffffffffe602e8b4 <|
  consChunk 288 0x8000000000031bc8d2e9d92e800000000086741eb3d9e0467ffffffffffffffffee87bc4 <|
  consChunk 288 0x80000000000003e782b5bbda800000000000126990a412db800000000000220b3d8a9a5c <|
  consChunk 288 0x8000000000000b2cbb5433f28000000000000035cdf1695c80000000000002f00cdde41f <|
  consChunk 288 0x800000000000006305786e928000000000000036677badf280000000000001ae46f64d05 <|
  consChunk 288 0x8000000000000002d033e313800000000000000323a6c2b4800000000000000324b41cee <|
  consChunk 288 0x8000000000000000f95819f48000000000000001b43e6c45800000000000000e04c8de53 <|
  consChunk 288 0x8000000000000000fac493fc800000000000000cd9602296800000000000000031ab5218 <|
  consChunk 288 0x80000000000000025bfb25a480000000000000007e79011b8000000000000008094e24b9 <|
  consChunk 288 0x800000000000000071d56fc9800000000000000169d7c804800000000000000539704fc5 <|
  0x8000000000008d4cb68d7e6b80000000000029d5cd204f68800000000000000020a19357

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5444` pass. -/
theorem node5444_first : firstCheck 5444 node5444 = true := by
  cega

/-- The fields `13` to `24` of the node `5444` pass. -/
theorem node5444_second : fieldsCheck 13 12 5444 node5444 = true := by
  cega

/-- The stored value of the node `5445`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5445 : ℕ :=
  consChunk 288 0x8000000000000000f0a4ca118000000000000003667726767ffffffffffffff6b95f903c <|
  consChunk 288 0x80000000000000009314b0d57fffffffffffffff16b8726e7ffffffffffffffef2b23240 <|
  consChunk 288 0x7fffffffffffffffada6863180000000000000006fec49bf7fffffffffffffff85cdad12 <|
  consChunk 288 0x80000000000000002c9af5117fffffffffffffffd614187280000000000000005b6d9c08 <|
  consChunk 288 0x7fffffffffffffffde003fea7fffffffffffffffde37288380000000000000002be13187 <|
  consChunk 288 0x7ffffffffffffffff596b8e3800000000000000028621000800000000000000000c5a746 <|
  consChunk 288 0x7ffffffffffffffff949026d800000000000000017a4e2177fffffffffffffffeca6c64b <|
  consChunk 288 0x7fffffffffffffffef1bfa547ffffffffffffffffb1096697fffffffffffffffe666c7cb <|
  consChunk 288 0x8000000000031652c3138966800000000085a09afa1702bf7ffffffffffffffffeee1b2e <|
  consChunk 288 0x80000000000003e3e94982c28000000000001242158f43ef80000000000021e4e7013843 <|
  consChunk 288 0x8000000000000b1c79df7f558000000000000035062dba1180000000000002e8bc8fefcb <|
  consChunk 288 0x8000000000000062198de02b80000000000000363e3e3abd80000000000001aa831881cd <|
  consChunk 288 0x8000000000000002c17e6eda800000000000000321b15bc18000000000000003228fb32c <|
  consChunk 288 0x8000000000000000f63b21a78000000000000001b34f4dda800000000000000ddaf1f0c4 <|
  consChunk 288 0x8000000000000000f6bae44b800000000000000cb6793ccd800000000000000031a714ad <|
  consChunk 288 0x8000000000000002564e270080000000000000007c829edc800000000000000800c196bc <|
  consChunk 288 0x800000000000000070261757800000000000000166cfe42a80000000000000052a5105af <|
  0x8000000000008d0c1f17ad5a80000000000029acb8100a8d80000000000000002082e0d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5445` pass. -/
theorem node5445_first : firstCheck 5445 node5445 = true := by
  cega

/-- The fields `13` to `24` of the node `5445` pass. -/
theorem node5445_second : fieldsCheck 13 12 5445 node5445 = true := by
  cega

/-- The stored value of the node `5446`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5446 : ℕ :=
  consChunk 288 0x8000000000000000ed82545f8000000000000003598a386d7ffffffffffffff6d9890123 <|
  consChunk 288 0x80000000000000009123c0887fffffffffffffff19ded7e87ffffffffffffffef67143bf <|
  consChunk 288 0x7fffffffffffffffaeacba3980000000000000006e6514127fffffffffffffff87647a9e <|
  consChunk 288 0x80000000000000002c0a17c77fffffffffffffffd68e723f80000000000000005a43c350 <|
  consChunk 288 0x7fffffffffffffffde65db7a7fffffffffffffffdeb7f46b80000000000000002b5b7202 <|
  consChunk 288 0x7ffffffffffffffff5a98b7f800000000000000027d894e4800000000000000000b6ad39 <|
  consChunk 288 0x7ffffffffffffffff96cb07b8000000000000000175e097c7fffffffffffffffecf169e0 <|
  consChunk 288 0x7fffffffffffffffef5785707ffffffffffffffffb2e95e37fffffffffffffffe6bd4871 <|
  consChunk 288 0x80000000000310dd732302fd800000000084cea63b5aba5c7ffffffffffffffffee8e489 <|
  consChunk 288 0x80000000000003e0ae190d56800000000000121988a98b0180000000000021c034c51ee3 <|
  consChunk 288 0x8000000000000b0c8a99895b80000000000000341319a36e80000000000002e0f0903be9 <|
  consChunk 288 0x80000000000000610d99110480000000000000361b1af27880000000000001a66debe77e <|
  consChunk 288 0x8000000000000002b357264380000000000000031bc61ebf80000000000000031f895ecd <|
  consChunk 288 0x8000000000000000f1e90bc88000000000000001b0d758dc800000000000000da618e152 <|
  consChunk 288 0x8000000000000000efc1f872800000000000000c945fa88380000000000000002f6bbb5a <|
  consChunk 288 0x8000000000000002513226a680000000000000007a10066c8000000000000007f5e6f0c3 <|
  consChunk 288 0x80000000000000006e7d25a680000000000000016420795e80000000000000051aada73e <|
  0x8000000000008ccbe98712b78000000000002983f3cf02e3800000000000000020642e4c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5446` pass. -/
theorem node5446_first : firstCheck 5446 node5446 = true := by
  cega

/-- The fields `13` to `24` of the node `5446` pass. -/
theorem node5446_second : fieldsCheck 13 12 5446 node5446 = true := by
  cega

/-- The stored value of the node `5447`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5447 : ℕ :=
  consChunk 288 0x8000000000000000eab698b780000000000000034d1d9ac07ffffffffffffff6f8fdccc2 <|
  consChunk 288 0x80000000000000008f7604de7fffffffffffffff1cba51357ffffffffffffffef9ddb24e <|
  consChunk 288 0x7fffffffffffffffaf7d403280000000000000006cf639f27fffffffffffffff88c02c03 <|
  consChunk 288 0x80000000000000002b916b727fffffffffffffffd6e372ad8000000000000000594a3e04 <|
  consChunk 288 0x7fffffffffffffffdeb00bf47fffffffffffffffdf380d0680000000000000002af60cda <|
  consChunk 288 0x7ffffffffffffffff5a88d2a8000000000000000275f542b8000000000000000009c2529 <|
  consChunk 288 0x7ffffffffffffffff99a43ac80000000000000001729fc617fffffffffffffffed3bf47d <|
  consChunk 288 0x7fffffffffffffffef8da2d47ffffffffffffffffb56a4077fffffffffffffffe708e250 <|
  consChunk 288 0x8000000000030b69abf6649d800000000083fe3e4e20d8887ffffffffffffffffedb191c <|
  consChunk 288 0x80000000000003ddde01a74880000000000011f013f4a84f800000000000219d289566d5 <|
  consChunk 288 0x8000000000000afcedc0adc2800000000000003303837c8580000000000002d8bf8eee1b <|
  consChunk 288 0x800000000000005fe881795080000000000000360649843080000000000001a21658f220 <|
  consChunk 288 0x8000000000000002a5d47b19800000000000000315ff072580000000000000031dd3bb58 <|
  consChunk 288 0x8000000000000000ed70d41b8000000000000001ad72a938800000000000000d69945ed7 <|
  consChunk 288 0x8000000000000000e7550345800000000000000c733ce9a180000000000000002ca63c48 <|
  consChunk 288 0x80000000000000024d1d3aa5800000000000000077b3165c8000000000000007e93cf097 <|
  consChunk 288 0x80000000000000006cda81468000000000000001621267b380000000000000050ac9b929 <|
  0x8000000000008c8bdae602ce800000000000295b5f3f3cb8800000000000000020459527

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5447` pass. -/
theorem node5447_first : firstCheck 5447 node5447 = true := by
  cega

/-- The fields `13` to `24` of the node `5447` pass. -/
theorem node5447_second : fieldsCheck 13 12 5447 node5447 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
