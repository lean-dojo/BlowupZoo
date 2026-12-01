/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0797
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6472` to `6479` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6472` to `6479`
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

* `node6472` to `node6479`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6472_first`, `_second` to `node6479_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6472`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6472 : ℕ :=
  consChunk 288 0x7ffffffffffffffcf713faa27ffffffffffffffa564aaffb8000000000000000eeb5586b <|
  consChunk 288 0x7ffffffffffffffe5c6c82018000000000000001c0d899c280000000000000028d98ba95 <|
  consChunk 288 0x8000000000000000fcdc938d7fffffffffffffff7bc8e90a8000000000000001094694a7 <|
  consChunk 288 0x7fffffffffffffffc1292c1e80000000000000009822d54e7fffffffffffffff583389a0 <|
  consChunk 288 0x8000000000000000662e2d578000000000000000487e5e367fffffffffffffffa2c9aa3f <|
  consChunk 288 0x80000000000000001d813b047fffffffffffffffb500a99f7ffffffffffffffff39fabaa <|
  consChunk 288 0x80000000000000000e6533417fffffffffffffffc46b042a80000000000000003577eb82 <|
  consChunk 288 0x80000000000000002c68714b800000000000000007a16af78000000000000000357c4c68 <|
  consChunk 288 0x80000000000a95b33f928ee980000000000092c5ae4005d77ffffffffffffffffe93d800 <|
  consChunk 288 0x800000000000f6c231c2ef43800000000002032af0b0a2d2800000000002b9e66437b951 <|
  consChunk 288 0x80000000000015b80f21f53f8000000000005660696f825f800000000000cff9682b31c7 <|
  consChunk 288 0x8000000000001ade06db2d3980000000000022dce1c5c3d98000000000004b616b65fb38 <|
  consChunk 288 0x80000000000006617f15c34e8000000000000abf6cdb22eb80000000000004fe6e592494 <|
  consChunk 288 0x80000000000006f8293ed55f800000000000002ba72d2d8d8000000000000c298745f04c <|
  consChunk 288 0x800000000000042c41541b76800000000000036cda4fde0c80000000000001137fbd98ca <|
  consChunk 288 0x80000000000000135d8874838000000000000384db8cdf46800000000000003ce4366f31 <|
  consChunk 288 0x80000000000000000f28ed478000000000000000b821ee5780000000000002550efb242b <|
  0x80000000000053168da60abc8000000000000c512cfd9a448000000000000000284f24a8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6472` pass. -/
theorem node6472_first : firstCheck 6472 node6472 = true := by
  cega

/-- The fields `13` to `24` of the node `6472` pass. -/
theorem node6472_second : fieldsCheck 13 12 6472 node6472 = true := by
  cega

/-- The stored value of the node `6473`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6473 : ℕ :=
  consChunk 288 0x7ffffffffffffffceb33607a7ffffffffffffffa3fdf3cdd8000000000000000f29d13bd <|
  consChunk 288 0x7ffffffffffffffe5610b8928000000000000001c7a0957d80000000000000029796d509 <|
  consChunk 288 0x800000000000000100a2eb527fffffffffffffff79c06d0780000000000000010d35bae7 <|
  consChunk 288 0x7fffffffffffffffc040e6e980000000000000009a6345507fffffffffffffff55bf1fd9 <|
  consChunk 288 0x800000000000000067b0e848800000000000000049a26ac17fffffffffffffffa1748c93 <|
  consChunk 288 0x80000000000000001de2575b7fffffffffffffffb3e24bb17ffffffffffffffff362cf34 <|
  consChunk 288 0x80000000000000000eaa53c97fffffffffffffffc38b799a8000000000000000364eb941 <|
  consChunk 288 0x80000000000000002d16e3a3800000000000000007ca4993800000000000000036486c22 <|
  consChunk 288 0x80000000000abed7d2280283800000000000952e6438c4ba7ffffffffffffffffe860f05 <|
  consChunk 288 0x800000000000fa5c6c7c346f8000000000020ad06fe60591800000000002c44f342d98f9 <|
  consChunk 288 0x800000000000160a99ad675f8000000000005798e5194baf800000000000d300e49ea9e0 <|
  consChunk 288 0x8000000000001b3d77c10cf980000000000023574323bb718000000000004c726a77a9f0 <|
  consChunk 288 0x800000000000067b323fa70f8000000000000ae3cdc9db9f800000000000050f4580ff37 <|
  consChunk 288 0x80000000000007118ed690ab800000000000002ca80bf10a8000000000000c54691c39a2 <|
  consChunk 288 0x800000000000043aaa8abefc800000000000037aa28f509580000000000001167766ea45 <|
  consChunk 288 0x8000000000000013dabdb1148000000000000391bad35511800000000000003e3008fdac <|
  consChunk 288 0x80000000000000000f67b9c28000000000000000c23efcf7800000000000025df1199745 <|
  0x800000000000536a5dddfada8000000000000c6a11ce072a80000000000000002850cee1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6473` pass. -/
theorem node6473_first : firstCheck 6473 node6473 = true := by
  cega

/-- The fields `13` to `24` of the node `6473` pass. -/
theorem node6473_second : fieldsCheck 13 12 6473 node6473 = true := by
  cega

/-- The stored value of the node `6474`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6474 : ℕ :=
  consChunk 288 0x7ffffffffffffffcdf2d71a77ffffffffffffffa292841748000000000000000f68f7b50 <|
  consChunk 288 0x7ffffffffffffffe4fa2491f8000000000000001ce7c51968000000000000002a1b41f60 <|
  consChunk 288 0x800000000000000104733a067fffffffffffffff77b1cb368000000000000001112f0152 <|
  consChunk 288 0x7fffffffffffffffbf56f12280000000000000009ca9344e7fffffffffffffff53452e75 <|
  consChunk 288 0x80000000000000006937365280000000000000004acab61f7fffffffffffffffa01cfd08 <|
  consChunk 288 0x80000000000000001e43494c7fffffffffffffffb2c0f4677ffffffffffffffff32433ea <|
  consChunk 288 0x80000000000000000ef143337fffffffffffffffc2aa0e5180000000000000003728a5a3 <|
  consChunk 288 0x80000000000000002dc78181800000000000000007f488ea80000000000000003716af9b <|
  consChunk 288 0x80000000000ae8792aea5558800000000000979f01919f107ffffffffffffffffe776ac3 <|
  consChunk 288 0x800000000000fdfe26a4d69f8000000000021288e0f68499800000000002ced2801035ff <|
  consChunk 288 0x800000000000165ddfce2e2880000000000058d30969f8cb800000000000d60e94e6e5c4 <|
  consChunk 288 0x8000000000001b9d4243402f80000000000023d1f4526af68000000000004d84e7b1d69d <|
  consChunk 288 0x800000000000069545b8f3b48000000000000b08263974fa800000000000052018a0fb54 <|
  consChunk 288 0x800000000000072b1b13a9e6800000000000002db4528e958000000000000c7f6b491b00 <|
  consChunk 288 0x800000000000044917a0377680000000000003889e65da7780000000000001195e1804bd <|
  consChunk 288 0x80000000000000145e61a8b6800000000000039eae88ec4b800000000000003f880d47f6 <|
  consChunk 288 0x80000000000000000fa7773b8000000000000000cd9ae0fb8000000000000266e98e01c2 <|
  0x80000000000053be3a53bef28000000000000c8312696fc480000000000000002852a9a6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6474` pass. -/
theorem node6474_first : firstCheck 6474 node6474 = true := by
  cega

/-- The fields `13` to `24` of the node `6474` pass. -/
theorem node6474_second : fieldsCheck 13 12 6474 node6474 = true := by
  cega

/-- The stored value of the node `6475`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6475 : ℕ :=
  consChunk 288 0x7ffffffffffffffcd2f0313d7ffffffffffffffa1212df008000000000000000fa9d639c <|
  consChunk 288 0x7ffffffffffffffe491310938000000000000001d57ab5138000000000000002ac00cff3 <|
  consChunk 288 0x80000000000000010859352e7fffffffffffffff7598972e8000000000000001153ed95e <|
  consChunk 288 0x7fffffffffffffffbe661c0280000000000000009efcf59d7fffffffffffffff50bb6f92 <|
  consChunk 288 0x80000000000000006ac7290880000000000000004bf7068c7fffffffffffffff9ebbe6b7 <|
  consChunk 288 0x80000000000000001ea89d647fffffffffffffffb1994f3e7ffffffffffffffff2e69692 <|
  consChunk 288 0x80000000000000000f37977c7fffffffffffffffc1c29d05800000000000000038057f3c <|
  consChunk 288 0x80000000000000002e7b60eb8000000000000000081db8da800000000000000037e9569d <|
  consChunk 288 0x80000000000b12d6ec5885838000000000009a253443aba57ffffffffffffffffe69ec90 <|
  consChunk 288 0x80000000000101b6df9dd00e8000000000021a6c73519e7c800000000002d98f9e55521d <|
  consChunk 288 0x80000000000016b33b268f218000000000005a1683b5a8da800000000000d92fe8d85732 <|
  consChunk 288 0x8000000000001c003fa3e95c8000000000002450fc4be9248000000000004e9f99cc9a72 <|
  consChunk 288 0x80000000000006afaf5585f78000000000000b2e0192966b8000000000000531ab60d548 <|
  consChunk 288 0x8000000000000745637391c6800000000000002eb88c47088000000000000cabf2eb4190 <|
  consChunk 288 0x8000000000000458177cc6e68000000000000396c7bfe9eb800000000000011c84271f2a <|
  consChunk 288 0x8000000000000014dcf13ba780000000000003abfeb3c7d08000000000000040d84c8c10 <|
  consChunk 288 0x80000000000000000fe829258000000000000000d873d822800000000000027014a89be9 <|
  0x80000000000054122dfdb6e78000000000000c9c329eed1080000000000000002854a867

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6475` pass. -/
theorem node6475_first : firstCheck 6475 node6475 = true := by
  cega

/-- The fields `13` to `24` of the node `6475` pass. -/
theorem node6475_second : fieldsCheck 13 12 6475 node6475 = true := by
  cega

/-- The stored value of the node `6476`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6476 : ℕ :=
  consChunk 288 0x7ffffffffffffffcc66bbb897ffffffffffffff9fa8e53238000000000000000fed59645 <|
  consChunk 288 0x7ffffffffffffffe425693a58000000000000001dca8e85f8000000000000002b68b3be0 <|
  consChunk 288 0x80000000000000010c5f318d7fffffffffffffff7370e847800000000000000119703e75 <|
  consChunk 288 0x7fffffffffffffffbd69d6f18000000000000000a165e26f7fffffffffffffff4e18d2ee <|
  consChunk 288 0x80000000000000006c661b3d80000000000000004d2729a77fffffffffffffff9d4b0a2c <|
  consChunk 288 0x80000000000000001f1656737fffffffffffffffb0686c087ffffffffffffffff2ac603b <|
  consChunk 288 0x80000000000000000f7b2ff27fffffffffffffffc0d17db1800000000000000038e51a84 <|
  consChunk 288 0x80000000000000002f33766880000000000000000843b397800000000000000038c25d70 <|
  consChunk 288 0x80000000000b3e29c77d58848000000000009ccc7a3279917ffffffffffffffffe5f599a <|
  consChunk 288 0x800000000001059448b7cfaa8000000000022290918411d1800000000002e4a24ac23e9d <|
  consChunk 288 0x800000000000170bdc34e57a8000000000005b6a19774b58800000000000dc70be4ce801 <|
  consChunk 288 0x8000000000001c68f1c363d680000000000024d7e5ccd9568000000000004fc86b465431 <|
  consChunk 288 0x80000000000006ca6621ab7a8000000000000b56bb311fbb8000000000000544a8bb738f <|
  consChunk 288 0x8000000000000760ebb5c687800000000000002fa2e32cd48000000000000cdb39c8073a <|
  consChunk 288 0x80000000000004682757865d80000000000003a5193dc63080000000000001202f6f05b0 <|
  consChunk 288 0x80000000000000154bc8186680000000000003b9ead4231f80000000000000420eb49bf3 <|
  consChunk 288 0x80000000000000001029d2fd8000000000000000e0ec5fc980000000000002798b4dbc0b <|
  0x800000000000546656b5060e8000000000000cb57b6ef3bf80000000000000002856aedb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6476` pass. -/
theorem node6476_first : firstCheck 6476 node6476 = true := by
  cega

/-- The fields `13` to `24` of the node `6476` pass. -/
theorem node6476_second : fieldsCheck 13 12 6476 node6476 = true := by
  cega

/-- The stored value of the node `6477`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6477 : ℕ :=
  consChunk 288 0x7ffffffffffffffcb995ad167ffffffffffffff9e28f72e88000000000000001034196a7 <|
  consChunk 288 0x7ffffffffffffffe3b64b2968000000000000001e40f7bde8000000000000002c15cc405 <|
  consChunk 288 0x8000000000000001108be2757fffffffffffffff713831bf80000000000000011dca5065 <|
  consChunk 288 0x7fffffffffffffffbc5f304a8000000000000000a3e8be827fffffffffffffff4b577a39 <|
  consChunk 288 0x80000000000000006e17850880000000000000004e5b02a77fffffffffffffff9bc65cdf <|
  consChunk 288 0x80000000000000001f8f0aa07fffffffffffffffaf2c62d77ffffffffffffffff2771cb6 <|
  consChunk 288 0x80000000000000000fbaaedb7fffffffffffffffbfd452d9800000000000000039c75db7 <|
  consChunk 288 0x80000000000000002ff0609d800000000000000008651819800000000000000039a30e26 <|
  consChunk 288 0x80000000000b6a975fb73fd18000000000009f9ba035e86b7ffffffffffffffffe58d63d <|
  consChunk 288 0x800000000001099f4cc6255e8000000000022b033dcab491800000000002f01ca49ac94b <|
  consChunk 288 0x80000000000017688867a0a18000000000005cd230e776b5800000000000dfd8ce7dcb12 <|
  consChunk 288 0x8000000000001cd8f8954a9e8000000000002568fbbece77800000000000510332a259a1 <|
  consChunk 288 0x80000000000006e5649cc11b8000000000000b8333d5e37480000000000005597e5e9392 <|
  consChunk 288 0x800000000000077e094782df80000000000000306774b99d8000000000000d0e0aa7db88 <|
  consChunk 288 0x800000000000047997ca929680000000000003b38f80f4f980000000000001248cc7ac96 <|
  consChunk 288 0x8000000000000015a3c859b580000000000003c89c14768180000000000000431f678362 <|
  consChunk 288 0x8000000000000000106c784d8000000000000000e5a733c280000000000002835d85e3cb <|
  0x80000000000054baf094421b8000000000000ccf016a7dab800000000000000028587ce8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6477` pass. -/
theorem node6477_first : firstCheck 6477 node6477 = true := by
  cega

/-- The fields `13` to `24` of the node `6477` pass. -/
theorem node6477_second : fieldsCheck 13 12 6477 node6477 = true := by
  cega

/-- The stored value of the node `6478`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6478 : ℕ :=
  consChunk 288 0x7ffffffffffffffcac6b611d7ffffffffffffff9ca12f81d800000000000000107e382aa <|
  consChunk 288 0x7ffffffffffffffe343b722e8000000000000001ebb086008000000000000002cc77ccec <|
  consChunk 288 0x800000000000000114e0dca87fffffffffffffff6eedd1b28000000000000001224ebda1 <|
  consChunk 288 0x7fffffffffffffffbb457edd8000000000000000a686a7eb7fffffffffffffff48760968 <|
  consChunk 288 0x80000000000000006fdc354c80000000000000004f9294247fffffffffffffff9a2cf1e8 <|
  consChunk 288 0x800000000000000020134d1e7fffffffffffffffade4c05a7ffffffffffffffff2471f8e <|
  consChunk 288 0x80000000000000000ff5ca1a7fffffffffffffffbeca914480000000000000003aac48fe <|
  consChunk 288 0x800000000000000030b245f5800000000000000008819b2d80000000000000003a8bb766 <|
  consChunk 288 0x80000000000b982a4265efb1800000000000a2934fba16817ffffffffffffffffe56a320 <|
  consChunk 288 0x8000000000010dda2189cbbf80000000000233c808f2266a800000000002fc03427257eb <|
  consChunk 288 0x80000000000017c96f46d5e78000000000005e4fddfac37d800000000000e36a01465cbd <|
  consChunk 288 0x8000000000001d50b88d84508000000000002604cb6178da8000000000005250de2427f2 <|
  consChunk 288 0x8000000000000700aa4c94968000000000000bb3a1db3d358000000000000570457a947f <|
  consChunk 288 0x800000000000079cd0e048888000000000000031036cde2d8000000000000d4495cff737 <|
  consChunk 288 0x800000000000048c7baa66e180000000000003c22a264c8e8000000000000129a700d75f <|
  consChunk 288 0x8000000000000015e3483b4780000000000003d81c7a25e2800000000000004407bf4c5a <|
  consChunk 288 0x800000000000000010b01ca78000000000000000e64abf45800000000000028d8f1a33b3 <|
  0x800000000000550fdd30cfc58000000000000ce8bb6781fe8000000000000000285a316c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6478` pass. -/
theorem node6478_first : firstCheck 6478 node6478 = true := by
  cega

/-- The fields `13` to `24` of the node `6478` pass. -/
theorem node6478_second : fieldsCheck 13 12 6478 node6478 = true := by
  cega

/-- The stored value of the node `6479`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6479 : ℕ :=
  consChunk 288 0x7ffffffffffffffc9ef2846b7ffffffffffffff9b11e1a9680000000000000010cb58bd1 <|
  consChunk 288 0x7ffffffffffffffe2cdf71ba8000000000000001f38726be8000000000000002d7d73853 <|
  consChunk 288 0x8000000000000001195a33a87fffffffffffffff6c933634800000000000000126f959bd <|
  consChunk 288 0x7fffffffffffffffba1e8d768000000000000000a93cd0177fffffffffffffff4577fe49 <|
  consChunk 288 0x800000000000000071b21e0d800000000000000050ce031d7fffffffffffffff988136d8 <|
  consChunk 288 0x800000000000000020a186de7fffffffffffffffac92a1e07ffffffffffffffff21b6c44 <|
  consChunk 288 0x8000000000000000102d60857fffffffffffffffbdb5a33d80000000000000003b93f916 <|
  consChunk 288 0x80000000000000003178cc4d8000000000000000089a1cb280000000000000003b7b9966 <|
  consChunk 288 0x80000000000bc6cfafb055d6800000000000a5adec6238b27ffffffffffffffffe580b61 <|
  consChunk 288 0x800000000001123fc62e95fb8000000000023cd74426b935800000000003084c2b2ead72 <|
  consChunk 288 0x800000000000182e1f6578508000000000005fe0a272a94b800000000000e71ffc76f190 <|
  consChunk 288 0x8000000000001dcf42e428fc80000000000026aa03504e5580000000000053af3c050a4b <|
  consChunk 288 0x800000000000071c3c441a6f8000000000000be78485c84e8000000000000588bcee0360 <|
  consChunk 288 0x80000000000007bd11d1828380000000000000317de15d098000000000000d7e65a3d6ae <|
  consChunk 288 0x80000000000004a0a3a6895880000000000003d0ec26e8c1800000000000012f647543ae <|
  consChunk 288 0x80000000000000160e96121a80000000000003e854bb7d828000000000000044cf187c65 <|
  consChunk 288 0x800000000000000010f4c3af8000000000000000e3a35ea0800000000000029816de7d0a <|
  0x8000000000005564f5160eae8000000000000d029b6486928000000000000000285bf96d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6479` pass. -/
theorem node6479_first : firstCheck 6479 node6479 = true := by
  cega

/-- The fields `13` to `24` of the node `6479` pass. -/
theorem node6479_second : fieldsCheck 13 12 6479 node6479 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
