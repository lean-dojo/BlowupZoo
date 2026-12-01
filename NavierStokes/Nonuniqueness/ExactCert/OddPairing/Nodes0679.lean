/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0667
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5432` to `5439` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5432` to `5439`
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

* `node5432` to `node5439`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5432_first`, `_second` to `node5439_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5432`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5432 : ℕ :=
  consChunk 288 0x8000000000000001225329b1800000000000000426bafab47ffffffffffffff4e98a6da7 <|
  consChunk 288 0x8000000000000000b2d1267a7ffffffffffffffee5696cdd7ffffffffffffffeb8558472 <|
  consChunk 288 0x7fffffffffffffff9bc03f588000000000000000870a88997fffffffffffffff6b979d2d <|
  consChunk 288 0x8000000000000000362956707fffffffffffffffccf79fab80000000000000006ee8e8a9 <|
  consChunk 288 0x7fffffffffffffffd6aad9d27fffffffffffffffd707665280000000000000003547a797 <|
  consChunk 288 0x7ffffffffffffffff3515034800000000000000031030e22800000000000000000dc9b4f <|
  consChunk 288 0x7ffffffffffffffff7f10b9c80000000000000001cb9ba7d7fffffffffffffffe881fbbe <|
  consChunk 288 0x7fffffffffffffffeb7b8b537ffffffffffffffffa07555a7fffffffffffffffe0ef3fba <|
  consChunk 288 0x800000000003612e733fd6fc800000000090c4ccb1db6ccc7ffffffffffffffffeaf49a3 <|
  consChunk 288 0x800000000000040e322848b6800000000000147843a60cb580000000000023ca97470651 <|
  consChunk 288 0x8000000000000bf2ee3e7c468000000000000042b574e1c7800000000000035723eabcca <|
  consChunk 288 0x8000000000000070bc498f198000000000000037cb70c08580000000000001e3a15d1bac <|
  consChunk 288 0x80000000000000039204d90d800000000000000359e3ff36800000000000000336ae1270 <|
  consChunk 288 0x800000000000000136a8e6718000000000000001c93440958000000000000010c1620973 <|
  consChunk 288 0x8000000000000001541ff826800000000000000e942b879c80000000000000003cc58910 <|
  consChunk 288 0x8000000000000002926678bc8000000000000000a047b66a8000000000000008894fb16b <|
  consChunk 288 0x800000000000000088275e488000000000000001868db072800000000000000607ea00d3 <|
  0x800000000000905c41d0a74a8000000000002bcfff2e24808000000000000000221b7826

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5432` pass. -/
theorem node5432_first : firstCheck 5432 node5432 = true := by
  cega

/-- The fields `13` to `24` of the node `5432` pass. -/
theorem node5432_second : fieldsCheck 13 12 5432 node5432 = true := by
  cega

/-- The stored value of the node `5433`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5433 : ℕ :=
  consChunk 288 0x80000000000000011ea3baae800000000000000416ff35f87ffffffffffffff50fb1705f <|
  consChunk 288 0x8000000000000000b086109d7ffffffffffffffee9274c4f7ffffffffffffffebcd202da <|
  consChunk 288 0x7fffffffffffffff9cf125c480000000000000008538e4b87fffffffffffffff6d76354b <|
  consChunk 288 0x8000000000000000357fe6437fffffffffffffffcd82349580000000000000006d8cb1d9 <|
  consChunk 288 0x7fffffffffffffffd71ebd807fffffffffffffffd7a419ea800000000000000034ae4aa9 <|
  consChunk 288 0x7ffffffffffffffff36275f78000000000000000306058f3800000000000000000c73626 <|
  consChunk 288 0x7ffffffffffffffff81f1b4480000000000000001c68eaf87fffffffffffffffe8dd07a9 <|
  consChunk 288 0x7fffffffffffffffebc297457ffffffffffffffffa2ee21b7fffffffffffffffe1556312 <|
  consChunk 288 0x8000000000035b1ec3b2a50a80000000008fe11ad87d70c47ffffffffffffffffea663ff <|
  consChunk 288 0x800000000000040b428e63f580000000000014490233d12380000000000023a61f78ef85 <|
  consChunk 288 0x8000000000000be20a007aea800000000000004170d9dca6800000000000034dad6a0759 <|
  consChunk 288 0x800000000000006f719ef6d08000000000000037b02c3ee980000000000001deb939e2a1 <|
  consChunk 288 0x80000000000000037fd130f2800000000000000351b86898800000000000000333df1d76 <|
  consChunk 288 0x80000000000000013020c2848000000000000001c63ad89380000000000000107c041785 <|
  consChunk 288 0x80000000000000014a1f4c04800000000000000e6c1a54b6800000000000000039c1705e <|
  consChunk 288 0x80000000000000028d25f95a80000000000000009caf8e5c80000000000000087d1467a6 <|
  consChunk 288 0x80000000000000008622d50f800000000000000183e2dfee8000000000000005f4db8c93 <|
  0x800000000000901a7ee93bf48000000000002ba4f311ff4c800000000000000021fb3735

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5433` pass. -/
theorem node5433_first : firstCheck 5433 node5433 = true := by
  cega

/-- The fields `13` to `24` of the node `5433` pass. -/
theorem node5433_second : fieldsCheck 13 12 5433 node5433 = true := by
  cega

/-- The stored value of the node `5434`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5434 : ℕ :=
  consChunk 288 0x80000000000000011b48fd79800000000000000407cb6dfa7ffffffffffffff53513258a <|
  consChunk 288 0x8000000000000000ae7c5e2f7ffffffffffffffeec9b595a7ffffffffffffffec0fc784c <|
  consChunk 288 0x7fffffffffffffff9dee6e968000000000000000837fb8197fffffffffffffff6f1b711e <|
  consChunk 288 0x800000000000000034edc7a27fffffffffffffffcde922a680000000000000006c5f3480 <|
  consChunk 288 0x7fffffffffffffffd77868677fffffffffffffffd83f96ef80000000000000003433f1ae <|
  consChunk 288 0x7ffffffffffffffff360e70d80000000000000002fcd7d0c800000000000000000a70cd1 <|
  consChunk 288 0x7ffffffffffffffff8564bb280000000000000001c2a19937fffffffffffffffe937a70f <|
  consChunk 288 0x7fffffffffffffffec04415d7ffffffffffffffffa5fbe1e7fffffffffffffffe1b0e524 <|
  consChunk 288 0x8000000000035511d1b3344a80000000008eff18ab81b3677ffffffffffffffffe9574e0 <|
  consChunk 288 0x8000000000000408bc47aaa18000000000001418dd014311800000000000238344fdc93c <|
  consChunk 288 0x8000000000000bd17ba814b380000000000000400fb6088b8000000000000343d0de33fd <|
  consChunk 288 0x800000000000006e0e0a28d58000000000000037a47cf7bb80000000000001d98eab2edb <|
  consChunk 288 0x80000000000000036e62743280000000000000034a5f3a2f800000000000000332daad1c <|
  consChunk 288 0x8000000000000001296e875b8000000000000001c29cb20380000000000000102f2e126d <|
  consChunk 288 0x80000000000000013ed526d0800000000000000e45266785800000000000000036af086e <|
  consChunk 288 0x8000000000000002893896a48000000000000000992536ac80000000000000086f382600 <|
  consChunk 288 0x8000000000000000842606e880000000000000018206607b8000000000000005e1865427 <|
  0x8000000000008fd8cfc766bb8000000000002b7a0e9f743a800000000000000021db1bbd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5434` pass. -/
theorem node5434_first : firstCheck 5434 node5434 = true := by
  cega

/-- The fields `13` to `24` of the node `5434` pass. -/
theorem node5434_second : fieldsCheck 13 12 5434 node5434 = true := by
  cega

/-- The stored value of the node `5435`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5435 : ℕ :=
  consChunk 288 0x8000000000000001181840558000000000000003f8f3629b7ffffffffffffff559d9b97f <|
  consChunk 288 0x8000000000000000ac923a277ffffffffffffffeefe963137ffffffffffffffec4fb6ca4 <|
  consChunk 288 0x7fffffffffffffff9ed454a2800000000000000081d460c27fffffffffffffff70a556c2 <|
  consChunk 288 0x8000000000000000346664727fffffffffffffffce40900a80000000000000006b479a1e <|
  consChunk 288 0x7fffffffffffffffd7c688b87fffffffffffffffd8d92eb2800000000000000033c776cb <|
  consChunk 288 0x7ffffffffffffffff357b5fe80000000000000002f426dd880000000000000000082ded1 <|
  consChunk 288 0x7ffffffffffffffff890a6cd80000000000000001bf342997fffffffffffffffe9914146 <|
  consChunk 288 0x7fffffffffffffffec430e1e7ffffffffffffffffa93ef207fffffffffffffffe20736f3 <|
  consChunk 288 0x8000000000034f0b456a379380000000008e1eaf835cddab7ffffffffffffffffe816939 <|
  consChunk 288 0x80000000000004067beb713780000000000013e85af7259c80000000000023616d6d1f7a <|
  consChunk 288 0x8000000000000bc12e928a50800000000000003ea461fe938000000000000339c3a871e4 <|
  consChunk 288 0x800000000000006c9f9278888000000000000037a83c82be80000000000001d444a590a0 <|
  consChunk 288 0x80000000000000035d92921780000000000000034680071d800000000000000334981657 <|
  consChunk 288 0x800000000000000123064f6e8000000000000001bf3a2a02800000000000000fdfda8799 <|
  consChunk 288 0x800000000000000133b2db43800000000000000e1f23f1888000000000000000350f8a0e <|
  consChunk 288 0x800000000000000286bf56b5800000000000000095bd57e5800000000000000860d0c47d <|
  consChunk 288 0x80000000000000008230d4ae8000000000000001810c9dec8000000000000005ce086466 <|
  0x8000000000008f97234576058000000000002b4f47c0fed3800000000000000021bb2d1d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5435` pass. -/
theorem node5435_first : firstCheck 5435 node5435 = true := by
  cega

/-- The fields `13` to `24` of the node `5435` pass. -/
theorem node5435_second : fieldsCheck 13 12 5435 node5435 = true := by
  cega

/-- The stored value of the node `5436`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5436 : ℕ :=
  consChunk 288 0x800000000000000114e18b6c8000000000000003ea45452e7ffffffffffffff57e346380 <|
  consChunk 288 0x8000000000000000aaa1a0f47ffffffffffffffef339a4cb7ffffffffffffffec8fa3e46 <|
  consChunk 288 0x7fffffffffffffff9fc282408000000000000000802ae5bd7fffffffffffffff7235a364 <|
  consChunk 288 0x800000000000000033dba6807fffffffffffffffce9f162a80000000000000006a29f7d9 <|
  consChunk 288 0x7fffffffffffffffd81998277fffffffffffffffd97020a4800000000000000033559326 <|
  consChunk 288 0x7ffffffffffffffff3534df780000000000000002eb6212e80000000000000000062335b <|
  consChunk 288 0x7ffffffffffffffff8c785b280000000000000001bb923f27fffffffffffffffe9e92f71 <|
  consChunk 288 0x7fffffffffffffffec81d86b7ffffffffffffffffac4c4c17fffffffffffffffe25e76ad <|
  consChunk 288 0x800000000003490fd54da4ef80000000008d3fbf6610097d7ffffffffffffffffe6fc4fa <|
  consChunk 288 0x80000000000004043f8e09ce80000000000013b81cfb2a44800000000000233fb356e47c <|
  consChunk 288 0x8000000000000bb103cdb030800000000000003d39d52145800000000000032fbd7af5b8 <|
  consChunk 288 0x800000000000006b32c898138000000000000037b11baabb80000000000001cefe51102f <|
  consChunk 288 0x80000000000000034d26b5b7800000000000000344d50be7800000000000000337c174dc <|
  consChunk 288 0x80000000000000011c8a1cc68000000000000001bc757913800000000000000f91572f43 <|
  consChunk 288 0x8000000000000001290bc8d5800000000000000df9c700fe800000000000000034cfb060 <|
  consChunk 288 0x800000000000000285374c49800000000000000092244441800000000000000852bafcc5 <|
  consChunk 288 0x800000000000000080431fc98000000000000001809f6ae98000000000000005ba746a74 <|
  0x8000000000008f5572c7ae5d8000000000002b249a6045ff8000000000000000219b6e15

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5436` pass. -/
theorem node5436_first : firstCheck 5436 node5436 = true := by
  cega

/-- The fields `13` to `24` of the node `5436` pass. -/
theorem node5436_second : fieldsCheck 13 12 5436 node5436 = true := by
  cega

/-- The stored value of the node `5437`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5437 : ℕ :=
  consChunk 288 0x8000000000000001117a044c8000000000000003db94566a7ffffffffffffff5a24d80c4 <|
  consChunk 288 0x8000000000000000a8889d047ffffffffffffffef6b012337ffffffffffffffecd1fc290 <|
  consChunk 288 0x7fffffffffffffffa0d532d780000000000000007e788c647fffffffffffffff73ea7b1e <|
  consChunk 288 0x80000000000000003341054b7fffffffffffffffcf18d9ad800000000000000068ed5c4f <|
  consChunk 288 0x7fffffffffffffffd880485b7fffffffffffffffda03c61b800000000000000032cd0e21 <|
  consChunk 288 0x7ffffffffffffffff35ebfcd80000000000000002e20847a8000000000000000004bb64e <|
  consChunk 288 0x7ffffffffffffffff8f5034c80000000000000001b71aee67fffffffffffffffea3ee1da <|
  consChunk 288 0x7fffffffffffffffecc3335e7ffffffffffffffffaec4d387fffffffffffffffe2bc1c63 <|
  consChunk 288 0x80000000000343244c99f73d80000000008c6225840bab237ffffffffffffffffe657002 <|
  consChunk 288 0x8000000000000401bec58a518000000000001388c72b863b800000000000231d2a9710f9 <|
  consChunk 288 0x8000000000000ba0d9700c60800000000000003bd63821498000000000000325f373a285 <|
  consChunk 288 0x8000000000000069d1770f918000000000000037af67c81f80000000000001c9db0afb9c <|
  consChunk 288 0x80000000000000033cf00e7f80000000000000034165ec0a800000000000000339844904 <|
  consChunk 288 0x8000000000000001155b92e58000000000000001ba1aed84800000000000000f454d8e40 <|
  consChunk 288 0x80000000000000011e622aa4800000000000000dd4d010868000000000000000347fa04a <|
  consChunk 288 0x80000000000000028392db9880000000000000008e07fa6e80000000000000084564b203 <|
  consChunk 288 0x80000000000000007e5cca318000000000000001800ea3888000000000000005a703d775 <|
  0x8000000000008f13c66d76fc8000000000002afa0b1cab428000000000000000217bda90

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5437` pass. -/
theorem node5437_first : firstCheck 5437 node5437 = true := by
  cega

/-- The fields `13` to `24` of the node `5437` pass. -/
theorem node5437_second : fieldsCheck 13 12 5437 node5437 = true := by
  cega

/-- The stored value of the node `5438`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5438 : ℕ :=
  consChunk 288 0x80000000000000010dc5130c8000000000000003ccc248e67ffffffffffffff5c641dc7a <|
  consChunk 288 0x8000000000000000a63086f57ffffffffffffffefa64ade87ffffffffffffffed1860108 <|
  consChunk 288 0x7fffffffffffffffa21f29d280000000000000007cb620137fffffffffffffff75d7f8da <|
  consChunk 288 0x8000000000000000328e33707fffffffffffffffcfbb3b22800000000000000067812442 <|
  consChunk 288 0x7fffffffffffffffd9045e2a7fffffffffffffffda93b7df800000000000000032226c92 <|
  consChunk 288 0x7ffffffffffffffff381631480000000000000002d7c35b580000000000000000043ca21 <|
  consChunk 288 0x7ffffffffffffffff915401e80000000000000001b162f067fffffffffffffffea91ffc6 <|
  consChunk 288 0x7fffffffffffffffed08ddb87ffffffffffffffffb069be77fffffffffffffffe323cf27 <|
  consChunk 288 0x8000000000033d4c9577a79180000000008b85c33af981647ffffffffffffffffe65a8f2 <|
  consChunk 288 0x80000000000003fec891fddf800000000000135aee99c0d080000000000022f92979d078 <|
  consChunk 288 0x8000000000000b90930766d6800000000000003a82eb8802800000000000031c98f2ac35 <|
  consChunk 288 0x800000000000006884645db280000000000000379776962a80000000000001c4f79bd6be <|
  consChunk 288 0x80000000000000032cdec1708000000000000003392a1abd800000000000000337ab7fc2 <|
  consChunk 288 0x80000000000000010d77c54a8000000000000001b7c83521800000000000000efd74de50 <|
  consChunk 288 0x80000000000000011379e89b800000000000000db025a1e5800000000000000032b53e17 <|
  consChunk 288 0x800000000000000280bbbef08000000000000000898b5e71800000000000000838fb8f1d <|
  consChunk 288 0x80000000000000007c7db66480000000000000017ea710988000000000000005942ecd10 <|
  0x8000000000008ed2320f815c8000000000002acfa5a791438000000000000000215c68f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5438` pass. -/
theorem node5438_first : firstCheck 5438 node5438 = true := by
  cega

/-- The fields `13` to `24` of the node `5438` pass. -/
theorem node5438_second : fieldsCheck 13 12 5438 node5438 = true := by
  cega

/-- The stored value of the node `5439`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5439 : ℕ :=
  consChunk 288 0x800000000000000109ba534b8000000000000003bdc565187ffffffffffffff5ea1b0312 <|
  consChunk 288 0x8000000000000000a392bb807ffffffffffffffefe5e8ec17ffffffffffffffed634cf20 <|
  consChunk 288 0x7fffffffffffffffa3a5ca1080000000000000007ae16f357fffffffffffffff7803ff70 <|
  consChunk 288 0x800000000000000031c0d8ef7fffffffffffffffd08a0cc8800000000000000065e07186 <|
  consChunk 288 0x7fffffffffffffffd9a8a8177fffffffffffffffdb1fe5768000000000000000315255d5 <|
  consChunk 288 0x7ffffffffffffffff3bd4d4e80000000000000002cc7a1aa8000000000000000004b9d3c <|
  consChunk 288 0x7ffffffffffffffff92731d780000000000000001aa4b0477fffffffffffffffeae27af3 <|
  consChunk 288 0x7fffffffffffffffed5365117ffffffffffffffffb129bc37fffffffffffffffe396a2b4 <|
  consChunk 288 0x800000000003378ae7b85fb480000000008aaa840b2925ff7ffffffffffffffffe715773 <|
  consChunk 288 0x80000000000003fb54efd513800000000000132f0127e5ca80000000000022d37496eb8e <|
  consChunk 288 0x8000000000000b80205a52c0800000000000003950922e148000000000000313dbd2e5d5 <|
  consChunk 288 0x80000000000000675494c95a800000000000003768b807e180000000000001c06dc8fa62 <|
  consChunk 288 0x80000000000000031cfb76a580000000000000032d00abe380000000000000033254327d <|
  consChunk 288 0x800000000000000105d4e4e08000000000000001b5709c0d800000000000000ebcde89a0 <|
  consChunk 288 0x8000000000000001092a304a800000000000000d8bcb753c80000000000000002f6a251c <|
  consChunk 288 0x80000000000000027c2692ae80000000000000008559a44380000000000000082dbc10a6 <|
  consChunk 288 0x80000000000000007aa5c76980000000000000017c14850980000000000000058286ca19 <|
  0x8000000000008e90f286c5768000000000002aa58bf62c608000000000000000213cfe74

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5439` pass. -/
theorem node5439_first : firstCheck 5439 node5439 = true := by
  cega

/-- The fields `13` to `24` of the node `5439` pass. -/
theorem node5439_second : fieldsCheck 13 12 5439 node5439 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
