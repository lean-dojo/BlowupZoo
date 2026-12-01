/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0674
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5488` to `5495` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5488` to `5495`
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

* `node5488` to `node5495`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5488_first`, `_second` to `node5495_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5488`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5488 : ℕ :=
  consChunk 288 0x8000000000000000821a46828000000000000001c3aaea4d7ffffffffffffffae63e60bb <|
  consChunk 288 0x80000000000000004e07ec057fffffffffffffff837a4de17fffffffffffffff722276be <|
  consChunk 288 0x7fffffffffffffffd43478ef80000000000000003c3910717fffffffffffffffbeeb0588 <|
  consChunk 288 0x800000000000000017d19b4b7fffffffffffffffe9884cce800000000000000030ec67fe <|
  consChunk 288 0x7fffffffffffffffedc204417fffffffffffffffee31f3ec80000000000000001792474d <|
  consChunk 288 0x7ffffffffffffffffa40b7958000000000000000157e50308000000000000000004d5448 <|
  consChunk 288 0x7ffffffffffffffffc86cfe080000000000000000cb43d5f7ffffffffffffffff5d80f46 <|
  consChunk 288 0x7ffffffffffffffff70e9ce07ffffffffffffffffd8e2ee37ffffffffffffffff25cd7bc <|
  consChunk 288 0x8000000000024d76476d9c7c8000000000668f1e38fa96737fffffffffffffffff505a0a <|
  consChunk 288 0x80000000000003533f5479b48000000000000cbcb0852f2c8000000000001be88c01f92d <|
  consChunk 288 0x80000000000008b3b6aaf45d800000000000001943002d2480000000000001e4662718b3 <|
  consChunk 288 0x800000000000003f8f5ef0ba80000000000000307660a8a5800000000000011fbd921e70 <|
  consChunk 288 0x80000000000000012e0054db8000000000000002cce846618000000000000002e29522f8 <|
  consChunk 288 0x80000000000000009c46cc2d8000000000000001680c37d980000000000000079b8be647 <|
  consChunk 288 0x80000000000000004ed2204380000000000000084f4bf26180000000000000001d952dbd <|
  consChunk 288 0x8000000000000001b75ca402800000000000000049fe4b0a800000000000000663ba967a <|
  consChunk 288 0x80000000000000003afca3fd80000000000000010fe1942a8000000000000003320fb7cc <|
  0x80000000000082a3dee393c0800000000000235eb13c80c680000000000000001bb8cc4e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5488` pass. -/
theorem node5488_first : firstCheck 5488 node5488 = true := by
  cega

/-- The fields `13` to `24` of the node `5488` pass. -/
theorem node5488_second : fieldsCheck 13 12 5488 node5488 = true := by
  cega

/-- The stored value of the node `5489`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5489 : ℕ :=
  consChunk 288 0x800000000000000080ca181d8000000000000001bd6076c27ffffffffffffffaf805f27a <|
  consChunk 288 0x80000000000000004d5226bc7fffffffffffffff84d520ab7fffffffffffffff73be8ff9 <|
  consChunk 288 0x7fffffffffffffffd47b625680000000000000003b7d9efd7fffffffffffffffbf7b4638 <|
  consChunk 288 0x800000000000000017a242d47fffffffffffffffe998f80a80000000000000003088c3d9 <|
  consChunk 288 0x7fffffffffffffffedd4f8457fffffffffffffffee77ff7b800000000000000017740da0 <|
  consChunk 288 0x7ffffffffffffffffa3066b58000000000000000154854c2800000000000000000355804 <|
  consChunk 288 0x7ffffffffffffffffca813db80000000000000000ca68a607ffffffffffffffff600daac <|
  consChunk 288 0x7ffffffffffffffff727ec767ffffffffffffffffdac25e67ffffffffffffffff27de748 <|
  consChunk 288 0x800000000002497474529aee800000000065ee2af76064917fffffffffffffffff41ff7a <|
  consChunk 288 0x8000000000000350a3837cff8000000000000ca0b968f2178000000000001bc93d877730 <|
  consChunk 288 0x80000000000008a7452ea5258000000000000018c0dc6ae680000000000001df3c91d033 <|
  consChunk 288 0x800000000000003ed51aded88000000000000030753c6b31800000000000011cdef525a7 <|
  consChunk 288 0x80000000000000012879b97a8000000000000002d2d72a0e8000000000000002e6430c8d <|
  consChunk 288 0x80000000000000009ccaa63b8000000000000001659a3c2480000000000000077b218974 <|
  consChunk 288 0x80000000000000004cc81c5980000000000000083bd7483f80000000000000001efc1a2d <|
  consChunk 288 0x8000000000000001b6258ee280000000000000004a4202cb800000000000000658bd2af5 <|
  consChunk 288 0x80000000000000003a1b8f7e80000000000000010f67fb02800000000000000328dbc291 <|
  0x800000000000826844f7a9cb800000000000233c5c78186c80000000000000001b9e479d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5489` pass. -/
theorem node5489_first : firstCheck 5489 node5489 = true := by
  cega

/-- The fields `13` to `24` of the node `5489` pass. -/
theorem node5489_second : fieldsCheck 13 12 5489 node5489 = true := by
  cega

/-- The stored value of the node `5490`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5490 : ℕ :=
  consChunk 288 0x80000000000000007f5f0edd8000000000000001b70e7d437ffffffffffffffb09af33fb <|
  consChunk 288 0x80000000000000004c86165d7fffffffffffffff86455ace7fffffffffffffff7570cbe8 <|
  consChunk 288 0x7fffffffffffffffd4d62ab480000000000000003abd06277fffffffffffffffc01f960b <|
  consChunk 288 0x8000000000000000176a37237fffffffffffffffe9b853a9800000000000000030143503 <|
  consChunk 288 0x7fffffffffffffffedf285b47fffffffffffffffeebc7a10800000000000000017499560 <|
  consChunk 288 0x7ffffffffffffffffa288ffb8000000000000000150d312980000000000000000022c88c <|
  consChunk 288 0x7ffffffffffffffffcc4607e80000000000000000c91a3557ffffffffffffffff628936b <|
  consChunk 288 0x7ffffffffffffffff742b1977ffffffffffffffffdc532a97ffffffffffffffff2a27c73 <|
  consChunk 288 0x800000000002457aa60ffecf8000000000654e3330a83e1a7fffffffffffffffff3786e3 <|
  consChunk 288 0x800000000000034df62098b78000000000000c8503d756868000000000001ba9cf6bc82a <|
  consChunk 288 0x800000000000089ae4f0b15780000000000000183e0f191880000000000001da1d9575b3 <|
  consChunk 288 0x800000000000003e1daac3be80000000000000307329118b800000000000011a07e77c04 <|
  consChunk 288 0x800000000000000122fbdd708000000000000002d91abbb78000000000000002ea233107 <|
  consChunk 288 0x80000000000000009cd8d48c80000000000000016393459a80000000000000075b627417 <|
  consChunk 288 0x80000000000000004ad64a048000000000000008289004d3800000000000000020fffb69 <|
  consChunk 288 0x8000000000000001b556979080000000000000004a1b58ec80000000000000064e23b5ab <|
  consChunk 288 0x8000000000000000393dc10c80000000000000010f26a78880000000000000031f79d2cd <|
  0x800000000000822ca2f16951800000000000231a17aae86a80000000000000001b83e60b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5490` pass. -/
theorem node5490_first : firstCheck 5490 node5490 = true := by
  cega

/-- The fields `13` to `24` of the node `5490` pass. -/
theorem node5490_second : fieldsCheck 13 12 5490 node5490 = true := by
  cega

/-- The stored value of the node `5491`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5491 : ℕ :=
  consChunk 288 0x80000000000000007dc121b78000000000000001b09bfcc47ffffffffffffffb1b51cc53 <|
  consChunk 288 0x80000000000000004b90afd27fffffffffffffff87df22987fffffffffffffff774ef294 <|
  consChunk 288 0x7fffffffffffffffd554a356800000000000000039f141267fffffffffffffffc0e8db94 <|
  consChunk 288 0x8000000000000000172272be7fffffffffffffffe9f1a72b80000000000000002f80bd20 <|
  consChunk 288 0x7fffffffffffffffee22e8317fffffffffffffffeeff07248000000000000000170934d2 <|
  consChunk 288 0x7ffffffffffffffffa2f67bc800000000000000014c85f838000000000000000001960cd <|
  consChunk 288 0x7ffffffffffffffffcd86a0f80000000000000000c6fe3b37ffffffffffffffff64eeb0f <|
  consChunk 288 0x7ffffffffffffffff76061287ffffffffffffffffdd600e07ffffffffffffffff2cda794 <|
  consChunk 288 0x800000000002418b89a94582800000000064af200809f75f7fffffffffffffffff33aeed <|
  consChunk 288 0x800000000000034afea37e098000000000000c69e00225cc8000000000001b899e776df8 <|
  consChunk 288 0x800000000000088e801965ce8000000000000017b5a13ea180000000000001d51c9c5e55 <|
  consChunk 288 0x800000000000003d6ae58c02800000000000003060fe93b28000000000000117433986de <|
  consChunk 288 0x80000000000000011d7730e48000000000000002daa0f2428000000000000002eb262ffb <|
  consChunk 288 0x80000000000000009b7ef5bd800000000000000161852f9880000000000000073b399f4b <|
  consChunk 288 0x800000000000000047c6f6098000000000000008155b53dd800000000000000021b6526a <|
  consChunk 288 0x8000000000000001b406efa68000000000000000491fbf5e800000000000000643eeaf0d <|
  consChunk 288 0x800000000000000038632c4780000000000000010e82ce838000000000000003160616b3 <|
  0x80000000000081f104a99e0b80000000000022f7e91f847280000000000000001b69a25a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5491` pass. -/
theorem node5491_first : firstCheck 5491 node5491 = true := by
  cega

/-- The fields `13` to `24` of the node `5491` pass. -/
theorem node5491_second : fieldsCheck 13 12 5491 node5491 = true := by
  cega

/-- The stored value of the node `5492`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5492 : ℕ :=
  consChunk 288 0x80000000000000007be50fed8000000000000001a9fcf5f47ffffffffffffffb2cf93794 <|
  consChunk 288 0x80000000000000004a690a437fffffffffffffff89abea5d7fffffffffffffff79634a2c <|
  consChunk 288 0x7fffffffffffffffd5fe26b78000000000000000391776b77fffffffffffffffc1defe9c <|
  consChunk 288 0x800000000000000016c7b7167fffffffffffffffea4a2f6480000000000000002ec7d0e3 <|
  consChunk 288 0x7fffffffffffffffee69f42f7fffffffffffffffef3f80ce800000000000000016ae683b <|
  consChunk 288 0x7ffffffffffffffffa47ce0180000000000000001477c27d8000000000000000001ad3f3 <|
  consChunk 288 0x7ffffffffffffffffce2b04680000000000000000c3ea8837ffffffffffffffff673c1cf <|
  consChunk 288 0x7ffffffffffffffff781ae557ffffffffffffffffddd090d7ffffffffffffffff300d88e <|
  consChunk 288 0x8000000000023da91aa8082380000000006410debffe356d7fffffffffffffffff37bb87 <|
  consChunk 288 0x8000000000000347a41fd2d78000000000000c4f9d924a818000000000001b6852121569 <|
  consChunk 288 0x800000000000088206c926f780000000000000172cef377280000000000001d0551fd7bc <|
  consChunk 288 0x800000000000003cc1123f148000000000000030384cd59980000000000001149ffbc0d4 <|
  consChunk 288 0x800000000000000117f889ce8000000000000002d59b67138000000000000002e8123157 <|
  consChunk 288 0x800000000000000098dd5af080000000000000015f2f201780000000000000071b652abd <|
  consChunk 288 0x8000000000000000437250fb800000000000000802433a6080000000000000002039e6cd <|
  consChunk 288 0x8000000000000001b19125508000000000000000478aa35180000000000000063a2ad946 <|
  consChunk 288 0x8000000000000000378bc50780000000000000010d11688d80000000000000030ce2acf9 <|
  0x80000000000081b59569c24f80000000000022d5e7432cda80000000000000001b4f6ab8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5492` pass. -/
theorem node5492_first : firstCheck 5492 node5492 = true := by
  cega

/-- The fields `13` to `24` of the node `5492` pass. -/
theorem node5492_second : fieldsCheck 13 12 5492 node5492 = true := by
  cega

/-- The stored value of the node `5493`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5493 : ℕ :=
  consChunk 288 0x800000000000000079ce9d398000000000000001a334bef67ffffffffffffffb3ea2a287 <|
  consChunk 288 0x80000000000000004912249a7fffffffffffffff8ba8910c7fffffffffffffff7baa8dcd <|
  consChunk 288 0x7fffffffffffffffd6d021b18000000000000000383089117fffffffffffffffc2ff5578 <|
  consChunk 288 0x8000000000000000165b319e7fffffffffffffffeac0133280000000000000002deba5a3 <|
  consChunk 288 0x7fffffffffffffffeec6537a7fffffffffffffffef7dfff58000000000000000163ab861 <|
  consChunk 288 0x7ffffffffffffffffa70bb828000000000000000141c10d480000000000000000026768f <|
  consChunk 288 0x7ffffffffffffffffce3cb1780000000000000000bfed70b7ffffffffffffffff6972d27 <|
  consChunk 288 0x7ffffffffffffffff7a666de7ffffffffffffffffddaded97ffffffffffffffff33b95b1 <|
  consChunk 288 0x80000000000239d43246a377800000000063736448ea0ffa7fffffffffffffffff43352c <|
  consChunk 288 0x8000000000000343f288d7798000000000000c3679d251458000000000001b45eb24cc24 <|
  consChunk 288 0x8000000000000875729867248000000000000016b410180180000000000001cbe6018329 <|
  consChunk 288 0x800000000000003c2755145b800000000000002ffe7980548000000000000112303ba05b <|
  consChunk 288 0x80000000000000011296d8228000000000000002ccec542b8000000000000002e251f6a7 <|
  consChunk 288 0x800000000000000096210fa480000000000000015cd8497e8000000000000006ff0471e4 <|
  consChunk 288 0x80000000000000003f187a4a8000000000000007ef5e527e80000000000000001d729225 <|
  consChunk 288 0x8000000000000001adf09b4080000000000000004618edd38000000000000006312a8f16 <|
  consChunk 288 0x800000000000000036b77f5880000000000000010ad5610180000000000000030481f698 <|
  0x800000000000817a8d9298fa80000000000022b42efa7d0780000000000000001b352832

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5493` pass. -/
theorem node5493_first : firstCheck 5493 node5493 = true := by
  cega

/-- The fields `13` to `24` of the node `5493` pass. -/
theorem node5493_second : fieldsCheck 13 12 5493 node5493 = true := by
  cega

/-- The stored value of the node `5494`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5494 : ℕ :=
  consChunk 288 0x8000000000000000778f864780000000000000019c54fdc17ffffffffffffffb503de617 <|
  consChunk 288 0x8000000000000000479a115f7fffffffffffffff8dc641e97fffffffffffffff7e14d9a3 <|
  consChunk 288 0x7fffffffffffffffd7bec7bd80000000000000003740d5357fffffffffffffffc43d615a <|
  consChunk 288 0x800000000000000015e229b17fffffffffffffffeb4ae46180000000000000002cf69586 <|
  consChunk 288 0x7fffffffffffffffef31e2a77fffffffffffffffefbad6cb800000000000000015b54ed1 <|
  consChunk 288 0x7ffffffffffffffffaa588e2800000000000000013b8a2b4800000000000000000396c34 <|
  consChunk 288 0x7ffffffffffffffffcde427380000000000000000bb49df87ffffffffffffffff6b972e9 <|
  consChunk 288 0x7ffffffffffffffff7cd818c7ffffffffffffffffdd209aa7ffffffffffffffff37b9d85 <|
  consChunk 288 0x800000000002360c430410d5800000000062d6af0e44e7ae7fffffffffffffffff540903 <|
  consChunk 288 0x80000000000003400b60fa068000000000000c1e832c4c7e8000000000001b22accaf745 <|
  consChunk 288 0x8000000000000868c6f1758580000000000000165b5c031780000000000001c7e128d813 <|
  consChunk 288 0x800000000000003ba3c94f8a800000000000002fbf8de68e800000000000010fffaeddcd <|
  consChunk 288 0x80000000000000010d5a9edb8000000000000002c5dbf39a8000000000000002dcbe0d86 <|
  consChunk 288 0x800000000000000094a13d0580000000000000015b25e3a08000000000000006e9a91dff <|
  consChunk 288 0x80000000000000003c800bc08000000000000007dcafd59f80000000000000001b61817b <|
  consChunk 288 0x8000000000000001a9add71c800000000000000045799487800000000000000629636580 <|
  consChunk 288 0x800000000000000035e64f7180000000000000010830e9ee8000000000000002fd162f30 <|
  0x800000000000813fa198343080000000000022929a5c905180000000000000001b1af831

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5494` pass. -/
theorem node5494_first : firstCheck 5494 node5494 = true := by
  cega

/-- The fields `13` to `24` of the node `5494` pass. -/
theorem node5494_second : fieldsCheck 13 12 5494 node5494 = true := by
  cega

/-- The stored value of the node `5495`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5495 : ℕ :=
  consChunk 288 0x800000000000000075437324800000000000000195798dc07ffffffffffffffb61b160c5 <|
  consChunk 288 0x80000000000000004616c0187fffffffffffffff8fedd9387fffffffffffffff80894eb7 <|
  consChunk 288 0x7fffffffffffffffd8b7c3898000000000000000364f32607fffffffffffffffc585a885 <|
  consChunk 288 0x80000000000000001564cc837fffffffffffffffebdd8b3d80000000000000002bf8c2d6 <|
  consChunk 288 0x7fffffffffffffffefa317197fffffffffffffffeff67ef78000000000000000152953fb <|
  consChunk 288 0x7ffffffffffffffffadefdb080000000000000001352ae198000000000000000004f4dc1 <|
  consChunk 288 0x7ffffffffffffffffcd5fb4380000000000000000b6681577ffffffffffffffff6daf9d8 <|
  consChunk 288 0x7ffffffffffffffff7f55af37ffffffffffffffffdc671ae7ffffffffffffffff3bd6abc <|
  consChunk 288 0x800000000002324f623e2b298000000000623ac6b92053e27fffffffffffffffff67018e <|
  consChunk 288 0x800000000000033c0f7329ad8000000000000c078520e1828000000000001afef63c37c7 <|
  consChunk 288 0x800000000000085c0eede81f8000000000000016262321b080000000000001c43b194444 <|
  consChunk 288 0x800000000000003b361abb46800000000000002f851f7d9c800000000000010e08e5d2b6 <|
  consChunk 288 0x8000000000000001083450188000000000000002c3f47dba8000000000000002d961fabb <|
  consChunk 288 0x800000000000000094d5d50180000000000000015a8fbbea8000000000000006dc629a22 <|
  consChunk 288 0x80000000000000003c8b12aa8000000000000007ca1cc64780000000000000001b83b5bd <|
  consChunk 288 0x8000000000000001a56e8acb800000000000000045c68f1580000000000000062305ef81 <|
  consChunk 288 0x8000000000000000351829b980000000000000010598721f8000000000000002f6659119 <|
  0x8000000000008104bdd6a8cd80000000000022711fb0c7e480000000000000001b00e213

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5495` pass. -/
theorem node5495_first : firstCheck 5495 node5495 = true := by
  cega

/-- The fields `13` to `24` of the node `5495` pass. -/
theorem node5495_second : fieldsCheck 13 12 5495 node5495 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
