/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0166
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1424` to `1431` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1424` to `1431`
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

* `node1424` to `node1431`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1424_first`, `_second` to `node1431_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1424`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1424 : ℕ :=
  consChunk 288 0x8000000000000000d57affcd800000000000000490e9e58f7ffffffffffffffbeed766fb <|
  consChunk 288 0x8000000000000000add21e3c7fffffffffffffff12eff3dd7ffffffffffffffeb977144b <|
  consChunk 288 0x7fffffffffffffff9b51c5ab80000000000000005db4f1bf7fffffffffffffff777732a2 <|
  consChunk 288 0x80000000000000002ff572a67fffffffffffffffccbd6e5e800000000000000060434207 <|
  consChunk 288 0x7fffffffffffffffd8c291117fffffffffffffffdb0ac00c80000000000000002f9c097f <|
  consChunk 288 0x7ffffffffffffffff428336180000000000000002bc898fb7fffffffffffffffffb6d412 <|
  consChunk 288 0x7ffffffffffffffffa9fac2880000000000000001a5e76377fffffffffffffffe979667d <|
  consChunk 288 0x7fffffffffffffffec910fb97ffffffffffffffffa4e80427fffffffffffffffe43779b6 <|
  consChunk 288 0x800000000000000027204b11800000000000000022f738d47fffffffffffffffff21287e <|
  consChunk 288 0x800000000000000018dc4e0780000000000000001d0c51ba800000000000000024b240ec <|
  consChunk 288 0x800000000000000001f84f7e8000000000000000119c3fe5800000000000000015ddd32f <|
  consChunk 288 0x800000000000000007418be080000000000000000ad4d1a980000000000000000dbe1c0d <|
  consChunk 288 0x8000000000000000000c97618000000000000000053cede3800000000000000002b13809 <|
  consChunk 288 0x8000000000000000013c80f5800000000000000000af5248800000000000000003d5cc80 <|
  consChunk 288 0x800000000000000001e4a61f8000000000000000000f9def800000000000000002018cac <|
  consChunk 288 0x80000000000000000097f55a8000000000000000009d1db98000000000000000008607d0 <|
  consChunk 288 0x800000000000000078d4e0c18000000000000000005a388380000000000000000037e3e1 <|
  0x800000000000014f618c78b6800000000000034ecf2dc6bd8000000000000001a7856702

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1424` pass. -/
theorem node1424_first : firstCheck 1424 node1424 = true := by
  cega

/-- The fields `13` to `24` of the node `1424` pass. -/
theorem node1424_second : fieldsCheck 13 12 1424 node1424 = true := by
  cega

/-- The stored value of the node `1425`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1425 : ℕ :=
  consChunk 288 0x8000000000000000d18f882e80000000000000047ed5c3997ffffffffffffffbfefaccc9 <|
  consChunk 288 0x8000000000000000aaa569f37fffffffffffffff171512297ffffffffffffffebefb9b4d <|
  consChunk 288 0x7fffffffffffffff9d4ffdaf80000000000000005c217c997fffffffffffffff7a0536b5 <|
  consChunk 288 0x80000000000000002f0657af7fffffffffffffffcddb70fe80000000000000005e653e8f <|
  consChunk 288 0x7fffffffffffffffd99a26a97fffffffffffffffdb93959580000000000000002e996ce6 <|
  consChunk 288 0x7ffffffffffffffff487a2fd80000000000000002afe0d4d7fffffffffffffffffd6b7aa <|
  consChunk 288 0x7ffffffffffffffffa98d1a8800000000000000019cce2a17fffffffffffffffe9cbff9a <|
  consChunk 288 0x7fffffffffffffffece6365b7ffffffffffffffffa48c4707fffffffffffffffe4b987aa <|
  consChunk 288 0x8000000000000000383b75a08000000000000000348b9f687fffffffffffffffff3aef49 <|
  consChunk 288 0x80000000000000001c1646a480000000000000002404b28c800000000000000031f12c47 <|
  consChunk 288 0x800000000000000001ccf7ec800000000000000010662562800000000000000016712831 <|
  consChunk 288 0x8000000000000000054520ce8000000000000000085f1dc180000000000000000ba13475 <|
  consChunk 288 0x800000000000000000313f4d80000000000000000392f8b4800000000000000001d4210f <|
  consChunk 288 0x8000000000000000016800a980000000000000000023f0bd800000000000000002c1d187 <|
  consChunk 288 0x800000000000000001687d3280000000000000000043a6c8800000000000000000f4708f <|
  consChunk 288 0x800000000000000000262584800000000000000000eaae5e800000000000000000130b71 <|
  consChunk 288 0x8000000000000000770ae66a8000000000000000000eda4180000000000000000089c41f <|
  0x80000000000001528730f146800000000000034886b102738000000000000001a77de14f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1425` pass. -/
theorem node1425_first : firstCheck 1425 node1425 = true := by
  cega

/-- The fields `13` to `24` of the node `1425` pass. -/
theorem node1425_second : fieldsCheck 13 12 1425 node1425 = true := by
  cega

/-- The stored value of the node `1426`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1426 : ℕ :=
  consChunk 288 0x8000000000000000cda5f78580000000000000046cf860717ffffffffffffffc0eecfb7b <|
  consChunk 288 0x8000000000000000a77a79347fffffffffffffff1b3557ee7ffffffffffffffec4773714 <|
  consChunk 288 0x7fffffffffffffff9f4f02ea80000000000000005a90ad137fffffffffffffff7c92aeb8 <|
  consChunk 288 0x80000000000000002e172d1b7fffffffffffffffcefb2cc780000000000000005c86baf3 <|
  consChunk 288 0x7fffffffffffffffda72ec0b7fffffffffffffffdc1a3e5d80000000000000002d956690 <|
  consChunk 288 0x7ffffffffffffffff4e8ee8580000000000000002a3413827ffffffffffffffffff7f7fd <|
  consChunk 288 0x7ffffffffffffffffa9070a38000000000000000193a672c7fffffffffffffffea1d4418 <|
  consChunk 288 0x7fffffffffffffffed3af8047ffffffffffffffffa416a1d7fffffffffffffffe53b54c3 <|
  consChunk 288 0x80000000000000006b24d3b18000000000000000637a6a6b7fffffffffffffffff55bf9f <|
  consChunk 288 0x80000000000000003647af688000000000000000458c1d8780000000000000005fc1412b <|
  consChunk 288 0x800000000000000003aa208080000000000000001f81c8f580000000000000002baf3507 <|
  consChunk 288 0x80000000000000000a9db02c8000000000000000112188e5800000000000000017e158ff <|
  consChunk 288 0x80000000000000000056903e800000000000000007480a08800000000000000003d82a1e <|
  consChunk 288 0x800000000000000002bc69128000000000000000006c2e968000000000000000059504f0 <|
  consChunk 288 0x800000000000000002c171a3800000000000000000773800800000000000000002249a7d <|
  consChunk 288 0x8000000000000000005b9d6d800000000000000001bdfe8f80000000000000000044c4e9 <|
  consChunk 288 0x80000000000000007547bcd3800000000000000000341e23800000000000000000f8b11f <|
  0x8000000000000154e8986365800000000000034241e984068000000000000001a77ab45b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1426` pass. -/
theorem node1426_first : firstCheck 1426 node1426 = true := by
  cega

/-- The fields `13` to `24` of the node `1426` pass. -/
theorem node1426_second : fieldsCheck 13 12 1426 node1426 = true := by
  cega

/-- The stored value of the node `1427`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1427 : ℕ :=
  consChunk 288 0x8000000000000000c9eb3e9a80000000000000045b7ed5257ffffffffffffffc1e83e6dd <|
  consChunk 288 0x8000000000000000a474e92b7fffffffffffffff1f2b2edf7ffffffffffffffec9c17a17 <|
  consChunk 288 0x7fffffffffffffffa1311caf8000000000000000590daad27fffffffffffffff7efff815 <|
  consChunk 288 0x80000000000000002d352bd07fffffffffffffffd007657080000000000000005ac1ee70 <|
  consChunk 288 0x7fffffffffffffffdb3d65207fffffffffffffffdc9f7f4b80000000000000002ca218d6 <|
  consChunk 288 0x7ffffffffffffffff54060618000000000000000297321a9800000000000000000137b17 <|
  consChunk 288 0x7ffffffffffffffffa8cd196800000000000000018b19b887fffffffffffffffea6dd941 <|
  consChunk 288 0x7fffffffffffffffed8ca6e07ffffffffffffffffa3ec4ce7fffffffffffffffe5b72696 <|
  consChunk 288 0x800000000000000095e521da800000000000000089145e647fffffffffffffffff6c66c8 <|
  consChunk 288 0x800000000000000051c20c9a800000000000000065f373ed80000000000000008859a8c7 <|
  consChunk 288 0x80000000000000000606dadb8000000000000000325d6788800000000000000043fce1b7 <|
  consChunk 288 0x800000000000000012d74b4480000000000000001dd78aa48000000000000000285e6465 <|
  consChunk 288 0x8000000000000000005df3cd80000000000000000d4555d280000000000000000710e63e <|
  consChunk 288 0x80000000000000000420489d8000000000000000014b79d2800000000000000009f541c6 <|
  consChunk 288 0x800000000000000004cf8e49800000000000000000800dca800000000000000004946d6b <|
  consChunk 288 0x8000000000000000010af60b80000000000000000268e3b3800000000000000000f177cc <|
  consChunk 288 0x8000000000000000738b48d9800000000000000000aaf966800000000000000001295830 <|
  0x8000000000000156decffea4800000000000033bfe4b89f08000000000000001a77d37f8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1427` pass. -/
theorem node1427_first : firstCheck 1427 node1427 = true := by
  cega

/-- The fields `13` to `24` of the node `1427` pass. -/
theorem node1427_second : fieldsCheck 13 12 1427 node1427 = true := by
  cega

/-- The stored value of the node `1428`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1428 : ℕ :=
  consChunk 288 0x8000000000000000c68420ea80000000000000044a8e0fed7ffffffffffffffc2d9d505f <|
  consChunk 288 0x8000000000000000a1b1dc1e7fffffffffffffff22d7d8027ffffffffffffffeceb9438c <|
  consChunk 288 0x7fffffffffffffffa2de052e800000000000000057a19aa47fffffffffffffff81333071 <|
  consChunk 288 0x80000000000000002c6b19a77fffffffffffffffd0eec36d8000000000000000592c4d55 <|
  consChunk 288 0x7fffffffffffffffdbeceabe7fffffffffffffffdd23f6bc80000000000000002bce5b8e <|
  consChunk 288 0x7ffffffffffffffff584689d800000000000000028c222f2800000000000000000237c85 <|
  consChunk 288 0x7ffffffffffffffffa930f3b8000000000000000183b2b3f7fffffffffffffffeabe42b2 <|
  consChunk 288 0x7fffffffffffffffedd90cbd7ffffffffffffffffa45fbe67fffffffffffffffe6284c79 <|
  consChunk 288 0x8000000000000000954b9b5480000000000000008664be1a7fffffffffffffffff7aa7d5 <|
  consChunk 288 0x800000000000000057e1ab1580000000000000006a8b803b80000000000000008a4e8224 <|
  consChunk 288 0x800000000000000006f18bf88000000000000000396b666280000000000000004b52aaa5 <|
  consChunk 288 0x800000000000000017295f11800000000000000024075bbe80000000000000002f83eebc <|
  consChunk 288 0x800000000000000000414de38000000000000000109a4dcc800000000000000008d6930d <|
  consChunk 288 0x8000000000000000046e7f5b80000000000000000209a9a080000000000000000c46b1c6 <|
  consChunk 288 0x800000000000000005e0bc5380000000000000000056e587800000000000000006418944 <|
  consChunk 288 0x800000000000000001a353ce8000000000000000025eb60d8000000000000000018ab4e3 <|
  consChunk 288 0x800000000000000071d56fc9800000000000000001117f66800000000000000000f3b5aa <|
  0x8000000000000192d372da9d8000000000000335bdc25e9c8000000000000001a78480f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1428` pass. -/
theorem node1428_first : firstCheck 1428 node1428 = true := by
  cega

/-- The fields `13` to `24` of the node `1428` pass. -/
theorem node1428_second : fieldsCheck 13 12 1428 node1428 = true := by
  cega

/-- The stored value of the node `1429`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1429 : ℕ :=
  consChunk 288 0x8000000000000000c38554de80000000000000043a3abd377ffffffffffffffc3c264439 <|
  consChunk 288 0x80000000000000009f41bbbc7fffffffffffffff262a04477ffffffffffffffed34bdea8 <|
  consChunk 288 0x7fffffffffffffffa4481a3080000000000000005651a7147fffffffffffffff831dc051 <|
  consChunk 288 0x80000000000000002bbefba97fffffffffffffffd1a78838800000000000000057d1f1e3 <|
  consChunk 288 0x7fffffffffffffffdc7a5eaf7fffffffffffffffdda7fc9e80000000000000002b228fed <|
  consChunk 288 0x7ffffffffffffffff5afa70d80000000000000002824fc3380000000000000000024c7bc <|
  consChunk 288 0x7ffffffffffffffffaa6008d800000000000000017dbfb6c7fffffffffffffffeb0ec784 <|
  consChunk 288 0x7fffffffffffffffee1ee4d07ffffffffffffffffa59f1e17fffffffffffffffe68c20ad <|
  consChunk 288 0x800000000000000069d2b42280000000000000005d9b73307fffffffffffffffff7e22c3 <|
  consChunk 288 0x800000000000000043a7e03c80000000000000004f90698f800000000000000064030d0e <|
  consChunk 288 0x800000000000000005a8d19880000000000000002eebe49580000000000000003bb2e994 <|
  consChunk 288 0x8000000000000000140af47f80000000000000001e9f0aca80000000000000002772ef55 <|
  consChunk 288 0x80000000000000000017f77780000000000000000e8cbfa6800000000000000007b51e5b <|
  consChunk 288 0x8000000000000000036715208000000000000000020a920880000000000000000aa39d22 <|
  consChunk 288 0x80000000000000000515d0d38000000000000000001d6326800000000000000005cbfabd <|
  consChunk 288 0x800000000000000001a7af49800000000000000001a7c84980000000000000000192987f <|
  consChunk 288 0x80000000000000007026175780000000000000000113757780000000000000000083d910 <|
  0x8000000000000191095fb9ec800000000000032f8d26ec2f8000000000000001a789f07f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1429` pass. -/
theorem node1429_first : firstCheck 1429 node1429 = true := by
  cega

/-- The fields `13` to `24` of the node `1429` pass. -/
theorem node1429_second : fieldsCheck 13 12 1429 node1429 = true := by
  cega

/-- The stored value of the node `1430`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1430 : ℕ :=
  consChunk 288 0x8000000000000000c0ef373980000000000000042a84d0e97ffffffffffffffc4a1f2dfe <|
  consChunk 288 0x80000000000000009d24d0cd7fffffffffffffff29216eec7ffffffffffffffed778eb38 <|
  consChunk 288 0x7fffffffffffffffa56f2f4c8000000000000000551debe07fffffffffffffff84bf61d5 <|
  consChunk 288 0x80000000000000002b30d7257fffffffffffffffd2319179800000000000000056b31a70 <|
  consChunk 288 0x7fffffffffffffffdce5a42f7fffffffffffffffde2b922b80000000000000002a9ee4f7 <|
  consChunk 288 0x7ffffffffffffffff5c206d58000000000000000279bbcdd800000000000000000176094 <|
  consChunk 288 0x7ffffffffffffffffac5a3c28000000000000000179427b57fffffffffffffffeb5f64d6 <|
  consChunk 288 0x7fffffffffffffffee5e1f9c7ffffffffffffffffa7aace07fffffffffffffffe6e29511 <|
  consChunk 288 0x800000000000000037494b7b8000000000000000304e349d7fffffffffffffffff76d176 <|
  consChunk 288 0x800000000000000025d9918580000000000000002b49244b8000000000000000350887da <|
  consChunk 288 0x8000000000000000033ae21380000000000000001ba67b76800000000000000022188205 <|
  consChunk 288 0x80000000000000000c1a3b8b8000000000000000121fb7a6800000000000000016d6eb72 <|
  consChunk 288 0x80000000000000000003a71d800000000000000008d67b668000000000000000049e0525 <|
  consChunk 288 0x800000000000000001e405a18000000000000000014e4b888000000000000000066b87f2 <|
  consChunk 288 0x80000000000000000319d942800000000000000000028904800000000000000003976109 <|
  consChunk 288 0x800000000000000001158247800000000000000000dac911800000000000000001033317 <|
  consChunk 288 0x80000000000000006e7d25a6800000000000000000af82ee80000000000000000035d49b <|
  0x80000000000001650ecea428800000000000032987a526868000000000000001a77f34c2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1430` pass. -/
theorem node1430_first : firstCheck 1430 node1430 = true := by
  cega

/-- The fields `13` to `24` of the node `1430` pass. -/
theorem node1430_second : fieldsCheck 13 12 1430 node1430 = true := by
  cega

/-- The stored value of the node `1431`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1431 : ℕ :=
  consChunk 288 0x8000000000000000beadf35a80000000000000041b579a7e7ffffffffffffffc579bae9f <|
  consChunk 288 0x80000000000000009b4b63067fffffffffffffff2bcebc7a7ffffffffffffffedb524250 <|
  consChunk 288 0x7fffffffffffffffa6606dbc800000000000000054017d1c7fffffffffffffff862604be <|
  consChunk 288 0x80000000000000002abac2fb7fffffffffffffffd296419b800000000000000055c44053 <|
  consChunk 288 0x7fffffffffffffffdd358fc07fffffffffffffffdeae648b80000000000000002a3b6761 <|
  consChunk 288 0x7ffffffffffffffff5c0b13380000000000000002722a6db7ffffffffffffffffffe7756 <|
  consChunk 288 0x7ffffffffffffffffaef28c78000000000000000175f0b9f7fffffffffffffffebafd087 <|
  consChunk 288 0x7fffffffffffffffee97e3177ffffffffffffffffaa55f737fffffffffffffffe72e2e81 <|
  consChunk 288 0x80000000000000002777018a800000000000000023f05bd27fffffffffffffffff6700f1 <|
  consChunk 288 0x80000000000000001738216d80000000000000001bbfb9068000000000000000243acd34 <|
  consChunk 288 0x800000000000000001a7eb8d80000000000000000fae8b1e800000000000000013caba07 <|
  consChunk 288 0x800000000000000005f359cc800000000000000008e7fe9080000000000000000b6af3b3 <|
  consChunk 288 0x80000000000000000014e5fe800000000000000004386a678000000000000000022147e4 <|
  consChunk 288 0x800000000000000001263ed080000000000000000070c54e800000000000000003211773 <|
  consChunk 288 0x80000000000000000194c5ae8000000000000000001c4a6780000000000000000178455e <|
  consChunk 288 0x800000000000000000667be2800000000000000000a13a2480000000000000000053252a <|
  consChunk 288 0x80000000000000006cda814680000000000000000038244d8000000000000000004a5052 <|
  0x800000000000016bf7a40d9e800000000000032391a76e4d8000000000000001a7726c28

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1431` pass. -/
theorem node1431_first : firstCheck 1431 node1431 = true := by
  cega

/-- The fields `13` to `24` of the node `1431` pass. -/
theorem node1431_second : fieldsCheck 13 12 1431 node1431 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
