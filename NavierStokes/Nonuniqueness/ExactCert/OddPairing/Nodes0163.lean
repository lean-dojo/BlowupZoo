/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0151
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1304` to `1311` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1304` to `1311`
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

* `node1304` to `node1311`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1304_first`, `_second` to `node1311_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1304`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1304 : ℕ :=
  consChunk 288 0x80000000000000053cd3c305800000000000001cc1c1451f7fffffffffffffe663039074 <|
  consChunk 288 0x8000000000000004439430907ffffffffffffffa2e0de2f07ffffffffffffff7fa5a78d0 <|
  consChunk 288 0x7ffffffffffffffd887d642180000000000000024d7796e87ffffffffffffffca721a0fb <|
  consChunk 288 0x80000000000000012cd96c687ffffffffffffffebf4b234d80000000000000025be0ac98 <|
  consChunk 288 0x7fffffffffffffff0a6701af7fffffffffffffff16ff3c4980000000000000012a0b503b <|
  consChunk 288 0x7fffffffffffffffb69c3dfe8000000000000001130ac0987ffffffffffffffffef28cdd <|
  consChunk 288 0x7fffffffffffffffdd7559f48000000000000000a4f9aebc7fffffffffffffff71f898e3 <|
  consChunk 288 0x7fffffffffffffff85d10cbe7fffffffffffffffdb66b0d27fffffffffffffff517b5f11 <|
  consChunk 288 0x80000000000000003dd1fa4780000000000000003841c54a7ffffffffffffffffb09cb90 <|
  consChunk 288 0x8000000000000000228c847680000000000000002a73883d80000000000000003828ec9e <|
  consChunk 288 0x800000000000000002842b0a8000000000000000164220c580000000000000001d15dc8c <|
  consChunk 288 0x80000000000000000857b3c080000000000000000cccfe3b800000000000000010e93929 <|
  consChunk 288 0x80000000000000000026016d800000000000000005e221ef80000000000000000308c365 <|
  consChunk 288 0x800000000000000001bac26a8000000000000000009418e680000000000000000468d381 <|
  consChunk 288 0x800000000000000002321ae680000000000000000033412280000000000000000204a9af <|
  consChunk 288 0x800000000000000000827b7d800000000000000000fd855d8000000000000000006cbb5f <|
  consChunk 288 0x8000000000000002f9767d8c8000000000000000004ae78c8000000000000000007b2505 <|
  0x800000000000008f012defac8000000000000875588fbb548000000000000001a7a56541

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1304` pass. -/
theorem node1304_first : firstCheck 1304 node1304 = true := by
  cega

/-- The fields `13` to `24` of the node `1304` pass. -/
theorem node1304_second : fieldsCheck 13 12 1304 node1304 = true := by
  cega

/-- The stored value of the node `1305`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1305 : ℕ :=
  consChunk 288 0x800000000000000525a4ff85800000000000001c4a3f42c57fffffffffffffe6cd8bd2f0 <|
  consChunk 288 0x800000000000000430bf1d567ffffffffffffffa4756889b7ffffffffffffff81cc26833 <|
  consChunk 288 0x7ffffffffffffffd93bd77358000000000000002439b9cbd7ffffffffffffffcb60dfcf7 <|
  consChunk 288 0x80000000000000012786be117ffffffffffffffec53ea8b6800000000000000251360b08 <|
  consChunk 288 0x7fffffffffffffff0eedc4ca7fffffffffffffff1ab1b12780000000000000012494d38e <|
  consChunk 288 0x7fffffffffffffffb83c011180000000000000010e50c4937fffffffffffffffff3d59b4 <|
  consChunk 288 0x7fffffffffffffffddc486398000000000000000a1eded8a7fffffffffffffff74377c24 <|
  consChunk 288 0x7fffffffffffffff87df32807fffffffffffffffdbbe21687fffffffffffffff547ed2f8 <|
  consChunk 288 0x80000000000000005cd400238000000000000000569c99767ffffffffffffffffb51980d <|
  consChunk 288 0x80000000000000002d6f8fcd80000000000000003ae562d58000000000000000522bb361 <|
  consChunk 288 0x800000000000000002ea7fdc800000000000000019ba24fc800000000000000023fb07e2 <|
  consChunk 288 0x8000000000000000081eb73880000000000000000d2928c88000000000000000129ae308 <|
  consChunk 288 0x80000000000000000053191180000000000000000577bd49800000000000000002d7bf1f <|
  consChunk 288 0x80000000000000000249fe4b800000000000000000293d2b800000000000000004428661 <|
  consChunk 288 0x800000000000000002268fff80000000000000000072de4f80000000000000000167e98d <|
  consChunk 288 0x80000000000000000029979980000000000000000185705b80000000000000000011ba32 <|
  consChunk 288 0x8000000000000002ed48ab2a8000000000000000001087ce800000000000000000e7bbf7 <|
  0x800000000000008fefbfc8cf800000000000086360c818538000000000000001a7a2c904

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1305` pass. -/
theorem node1305_first : firstCheck 1305 node1305 = true := by
  cega

/-- The fields `13` to `24` of the node `1305` pass. -/
theorem node1305_second : fieldsCheck 13 12 1305 node1305 = true := by
  cega

/-- The stored value of the node `1306`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1306 : ℕ :=
  consChunk 288 0x80000000000000050ed73c36800000000000001bd4c2e4237fffffffffffffe736435097 <|
  consChunk 288 0x80000000000000041e38de377ffffffffffffffa60346d557ffffffffffffff83e98d937 <|
  consChunk 288 0x7ffffffffffffffd9ece94bb800000000000000239e93a167ffffffffffffffcc4bc93bf <|
  consChunk 288 0x8000000000000001224ab5507ffffffffffffffecb19bf31800000000000000246b6f75b <|
  consChunk 288 0x7fffffffffffffff1362080b7fffffffffffffff1e54036280000000000000011f33fd75 <|
  consChunk 288 0x7fffffffffffffffb9d5b555800000000000000109aa9bd77fffffffffffffffff86f421 <|
  consChunk 288 0x7fffffffffffffffde12330480000000000000009eee50967fffffffffffffff766ca2a8 <|
  consChunk 288 0x7fffffffffffffff89e4e6d57fffffffffffffffdc13bb7f7fffffffffffffff5775c06b <|
  consChunk 288 0x80000000000000008878d6b180000000000000007e3deb5f7ffffffffffffffffb987dbd <|
  consChunk 288 0x8000000000000000460394988000000000000000594401e080000000000000007a3eb301 <|
  consChunk 288 0x800000000000000004d37a4380000000000000002913b4f0800000000000000038b13702 <|
  consChunk 288 0x80000000000000000e2ec927800000000000000016bf13bc80000000000000001f8973f6 <|
  consChunk 288 0x80000000000000000069c129800000000000000009c3b4e480000000000000000529ba2b <|
  consChunk 288 0x800000000000000003892242800000000000000000a7106b800000000000000007783e41 <|
  consChunk 288 0x800000000000000003aa67b0800000000000000000919b04800000000000000002fcb27e <|
  consChunk 288 0x8000000000000000008a7c07800000000000000002387cdb8000000000000000007002c6 <|
  consChunk 288 0x8000000000000002e150712f80000000000000000053e83680000000000000000134fa66 <|
  0x8000000000000090a1b0c55d80000000000008518bf8cba78000000000000001a7a23981

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1306` pass. -/
theorem node1306_first : firstCheck 1306 node1306 = true := by
  cega

/-- The fields `13` to `24` of the node `1306` pass. -/
theorem node1306_second : fieldsCheck 13 12 1306 node1306 = true := by
  cega

/-- The stored value of the node `1307`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1307 : ℕ :=
  consChunk 288 0x8000000000000004f8c96d6e800000000000001b61a553247fffffffffffffe79cd697ad <|
  consChunk 288 0x80000000000000040c4c90d17ffffffffffffffa785879957ffffffffffffff85f894db3 <|
  consChunk 288 0x7ffffffffffffffda971be7680000000000000023077c9b77ffffffffffffffcd2ea7ab9 <|
  consChunk 288 0x80000000000000011d413a0a7ffffffffffffffed0af2a4180000000000000023c9af0b9 <|
  consChunk 288 0x7fffffffffffffff17a2d8a17fffffffffffffff21e81c5b80000000000000011a0f4fa2 <|
  consChunk 288 0x7fffffffffffffffbb5067a98000000000000001052a28da7fffffffffffffffffc030ef <|
  consChunk 288 0x7fffffffffffffffde6bd66980000000000000009c115cd47fffffffffffffff7899a27f <|
  consChunk 288 0x7fffffffffffffff8bdc9ec27fffffffffffffffdc750e4e7fffffffffffffff5a53fd15 <|
  consChunk 288 0x80000000000000009cd253ef80000000000000008e8a40467ffffffffffffffffbd35a8a <|
  consChunk 288 0x800000000000000057fd650e80000000000000006c86347880000000000000008f6391ed <|
  consChunk 288 0x800000000000000006acb44f8000000000000000379706e780000000000000004a197c5f <|
  consChunk 288 0x800000000000000015812049800000000000000021a1888580000000000000002d08f8bd <|
  consChunk 288 0x800000000000000000577ac980000000000000000f363a4d8000000000000000081360c0 <|
  consChunk 288 0x80000000000000000470e97d800000000000000001a523c480000000000000000b60c90c <|
  consChunk 288 0x8000000000000000057b95a8800000000000000000765ff58000000000000000057381cf <|
  consChunk 288 0x800000000000000001545c54800000000000000002835b77800000000000000001395351 <|
  consChunk 288 0x8000000000000002d58ccce1800000000000000000dd39ce800000000000000001236329 <|
  0x800000000000009736da8f00800000000000083fd8e330bb8000000000000001a7a3e73b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1307` pass. -/
theorem node1307_first : firstCheck 1307 node1307 = true := by
  cega

/-- The fields `13` to `24` of the node `1307` pass. -/
theorem node1307_second : fieldsCheck 13 12 1307 node1307 = true := by
  cega

/-- The stored value of the node `1308`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1308 : ℕ :=
  consChunk 288 0x8000000000000004e3c3e824800000000000001af12971977fffffffffffffe80107c877 <|
  consChunk 288 0x8000000000000003fb33703a7ffffffffffffffa8f8678097ffffffffffffff87f535835 <|
  consChunk 288 0x7ffffffffffffffdb3770f8b8000000000000002275921727ffffffffffffffce0649d74 <|
  consChunk 288 0x8000000000000001187f6ea87ffffffffffffffed5dc7fc08000000000000002330c64f4 <|
  consChunk 288 0x7fffffffffffffff1b971e6c7fffffffffffffff256f7766800000000000000115444621 <|
  consChunk 288 0x7fffffffffffffffbc990dc6800000000000000100dd0aed7fffffffffffffffffdd99a7 <|
  consChunk 288 0x7fffffffffffffffdedba27e8000000000000000996849ae7fffffffffffffff7abfb052 <|
  consChunk 288 0x7fffffffffffffff8dc212e37fffffffffffffffdcec6a3f7fffffffffffffff5d103ff2 <|
  consChunk 288 0x8000000000000000891521a680000000000000007a0d3a377ffffffffffffffffbf9b607 <|
  consChunk 288 0x80000000000000005491afdf800000000000000064cdb96e8000000000000000802c7b32 <|
  consChunk 288 0x800000000000000006f0b14d8000000000000000395444ff800000000000000049e07a72 <|
  consChunk 288 0x800000000000000018100cbd800000000000000024dc8d1580000000000000002ffd8e3c <|
  consChunk 288 0x8000000000000000002b26d080000000000000001154728c8000000000000000092f5da2 <|
  consChunk 288 0x800000000000000004428b3f8000000000000000025284c580000000000000000cc51430 <|
  consChunk 288 0x8000000000000000061b7719800000000000000000376991800000000000000006c597b1 <|
  consChunk 288 0x800000000000000001e120a780000000000000000228492e800000000000000001c818cf <|
  consChunk 288 0x8000000000000002c9fcc0dc8000000000000000013b93b6800000000000000000c13cfb <|
  0x80000000000000afdcf9aceb800000000000082e4db556478000000000000001a7a683e4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1308` pass. -/
theorem node1308_first : firstCheck 1308 node1308 = true := by
  cega

/-- The fields `13` to `24` of the node `1308` pass. -/
theorem node1308_second : fieldsCheck 13 12 1308 node1308 = true := by
  cega

/-- The stored value of the node `1309`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1309 : ℕ :=
  consChunk 288 0x8000000000000004cfe8b7af800000000000001a836ba8587fffffffffffffe862bd7797 <|
  consChunk 288 0x8000000000000003eb086d537ffffffffffffffaa5a23aa87ffffffffffffff89dd8cf20 <|
  consChunk 288 0x7ffffffffffffffdbcc808ed80000000000000021e95a2417ffffffffffffffced12c855 <|
  consChunk 288 0x8000000000000001140f23727ffffffffffffffeda91849f80000000000000022a1f8ba4 <|
  consChunk 288 0x7fffffffffffffff1f32fb5c7fffffffffffffff28eae244800000000000000110e10508 <|
  consChunk 288 0x7fffffffffffffffbda692578000000000000000fcc9a9577fffffffffffffffffd9d85b <|
  consChunk 288 0x7fffffffffffffffdf666067800000000000000096fb51257fffffffffffffff7cdf687d <|
  consChunk 288 0x7fffffffffffffff8f93302a7fffffffffffffffdd7eb57f7fffffffffffffff5fa6245f <|
  consChunk 288 0x80000000000000005d6af9558000000000000000518ccbbf7ffffffffffffffffc078c11 <|
  consChunk 288 0x80000000000000003e9deefb80000000000000004873c8d58000000000000000591269fd <|
  consChunk 288 0x80000000000000000566e84780000000000000002cf23c8f8000000000000000384461e9 <|
  consChunk 288 0x800000000000000013c9631b80000000000000001dd0590e800000000000000025fc3374 <|
  consChunk 288 0x80000000000000000008da2880000000000000000e66861680000000000000000796352c <|
  consChunk 288 0x800000000000000003248aaf80000000000000000221568680000000000000000a8450c6 <|
  consChunk 288 0x8000000000000000050927218000000000000000000812fb800000000000000005df0706 <|
  consChunk 288 0x800000000000000001bdd15f80000000000000000171e0d2800000000000000001a7683a <|
  consChunk 288 0x8000000000000002be9f54ee80000000000000000121a8da8000000000000000005eee86 <|
  0x80000000000000a5356d6a97800000000000081cfa7bb7068000000000000001a7a6b31d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1309` pass. -/
theorem node1309_first : firstCheck 1309 node1309 = true := by
  cega

/-- The fields `13` to `24` of the node `1309` pass. -/
theorem node1309_second : fieldsCheck 13 12 1309 node1309 = true := by
  cega

/-- The stored value of the node `1310`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1310 : ℕ :=
  consChunk 288 0x8000000000000004bd2c677a800000000000001a185a3fa97fffffffffffffe8c2097c63 <|
  consChunk 288 0x8000000000000003dbc277007ffffffffffffffabab5acc27ffffffffffffff8bb246d39 <|
  consChunk 288 0x7ffffffffffffffdc56c43408000000000000002162a5f997ffffffffffffffcf8fcc402 <|
  consChunk 288 0x80000000000000010fecc93d7ffffffffffffffeded386c5800000000000000221ce28c1 <|
  consChunk 288 0x7fffffffffffffff227a3fcf7fffffffffffffff2c5a637580000000000000010ce1693c <|
  consChunk 288 0x7fffffffffffffffbe7baeca8000000000000000f8edd6827fffffffffffffffffb6c9cf <|
  consChunk 288 0x7fffffffffffffffe00a7c8a800000000000000094c7fbda7fffffffffffffff7ef8b978 <|
  consChunk 288 0x7fffffffffffffff91508bef7fffffffffffffffde2a72107fffffffffffffff62171883 <|
  consChunk 288 0x80000000000000003dc9ac248000000000000000365f9c327ffffffffffffffffbfe1c11 <|
  consChunk 288 0x80000000000000002855dbe580000000000000002ee11c2880000000000000003a4f97e1 <|
  consChunk 288 0x80000000000000000352d93e80000000000000001cc9fbf7800000000000000023e5ff7f <|
  consChunk 288 0x80000000000000000c40bb8f8000000000000000125912a98000000000000000174964af <|
  consChunk 288 0x8000000000000000000c6f86800000000000000008dffff28000000000000000049c3835 <|
  consChunk 288 0x800000000000000002038cd78000000000000000013afdb8800000000000000006809003 <|
  consChunk 288 0x8000000000000000032af84f8000000000000000000eebba80000000000000000380bd0b <|
  consChunk 288 0x80000000000000000108aeb9800000000000000000f65470800000000000000000f2be14 <|
  consChunk 288 0x8000000000000002b3739601800000000000000000a514078000000000000000004d5626 <|
  0x8000000000000098901434eb800000000000080be8829bed8000000000000001a7a25f35

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1310` pass. -/
theorem node1310_first : firstCheck 1310 node1310 = true := by
  cega

/-- The fields `13` to `24` of the node `1310` pass. -/
theorem node1310_second : fieldsCheck 13 12 1310 node1310 = true := by
  cega

/-- The stored value of the node `1311`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1311 : ℕ :=
  consChunk 288 0x8000000000000004ab58b2d58000000000000019afb7cb427fffffffffffffe91f264e92 <|
  consChunk 288 0x8000000000000003cd3697ef7ffffffffffffffaceee9a407ffffffffffffff8d7678aa7 <|
  consChunk 288 0x7ffffffffffffffdcd87957a80000000000000020e09bcea7ffffffffffffffd04487b04 <|
  consChunk 288 0x80000000000000010c084c667ffffffffffffffee2bc084d800000000000000219f910b7 <|
  consChunk 288 0x7fffffffffffffff257f76067fffffffffffffff2fbd4b7d800000000000000109301357 <|
  consChunk 288 0x7fffffffffffffffbf2633e88000000000000000f53f513f7fffffffffffffffff7cff62 <|
  consChunk 288 0x7fffffffffffffffe0c07494800000000000000092c1c06f7fffffffffffffff810af3cc <|
  consChunk 288 0x7fffffffffffffff92fd43c17fffffffffffffffdee827557fffffffffffffff646a074b <|
  consChunk 288 0x8000000000000000447db14180000000000000003f20126d7ffffffffffffffffbe3935d <|
  consChunk 288 0x80000000000000002450cfcb80000000000000002d5b117380000000000000003d774089 <|
  consChunk 288 0x8000000000000000026ac591800000000000000016613ca880000000000000001dc27630 <|
  consChunk 288 0x800000000000000007bc200780000000000000000bfbfaa08000000000000000100e39c3 <|
  consChunk 288 0x80000000000000000032d98c8000000000000000055a07b2800000000000000002b93469 <|
  consChunk 288 0x800000000000000001d020968000000000000000005dac5c800000000000000004111ebb <|
  consChunk 288 0x800000000000000002104282800000000000000000464c9a800000000000000001a103cd <|
  consChunk 288 0x80000000000000000057dddf8000000000000000011c6d108000000000000000003f1187 <|
  consChunk 288 0x8000000000000002a87896058000000000000000002c609e8000000000000000009ba7c8 <|
  0x800000000000009b0c70bc0880000000000007fb0057bfe68000000000000001a79e2c56

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1311` pass. -/
theorem node1311_first : firstCheck 1311 node1311 = true := by
  cega

/-- The fields `13` to `24` of the node `1311` pass. -/
theorem node1311_second : fieldsCheck 13 12 1311 node1311 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
