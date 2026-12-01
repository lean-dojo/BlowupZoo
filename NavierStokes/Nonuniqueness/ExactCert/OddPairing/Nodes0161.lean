/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0149
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1288` to `1295` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1288` to `1295`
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

* `node1288` to `node1295`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1288_first`, `_second` to `node1295_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1288`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1288 : ℕ :=
  consChunk 288 0x8000000000000006ce50dff98000000000000025556025347fffffffffffffdebf3b728a <|
  consChunk 288 0x80000000000000058a5cd7b47ffffffffffffff870796a647ffffffffffffff594b05e81 <|
  consChunk 288 0x7ffffffffffffffccb0254098000000000000002fd988afc7ffffffffffffffba67b1edf <|
  consChunk 288 0x80000000000000018713e2af7ffffffffffffffe5ed0f337800000000000000310ecc89a <|
  consChunk 288 0x7ffffffffffffffec08e76967ffffffffffffffed19980298000000000000001839b8577 <|
  consChunk 288 0x7fffffffffffffffa03e43ec8000000000000001655cf47b7ffffffffffffffffe50f400 <|
  consChunk 288 0x7fffffffffffffffd371b9e28000000000000000d6933f167fffffffffffffff47ae28c7 <|
  consChunk 288 0x7fffffffffffffff614d70d47fffffffffffffffd0c405f47fffffffffffffff1d3b3043 <|
  consChunk 288 0x800000000000000088b41237800000000000000079456a2b7ffffffffffffffff954d08e <|
  consChunk 288 0x8000000000000000557a40858000000000000000654137ad80000000000000007fee7391 <|
  consChunk 288 0x800000000000000006fb13b180000000000000003aa5a36f80000000000000004b0ae24b <|
  consChunk 288 0x800000000000000018bc707580000000000000002595f81f800000000000000030a30cc3 <|
  consChunk 288 0x80000000000000000026c57f800000000000000011cc515b80000000000000000961683a <|
  consChunk 288 0x8000000000000000044b791380000000000000000266ed1880000000000000000d208933 <|
  consChunk 288 0x8000000000000000064d664a800000000000000000319e25800000000000000006f800e4 <|
  consChunk 288 0x800000000000000001f589ea8000000000000000022560b2800000000000000001d83d9c <|
  consChunk 288 0x8000000000000003dc5ee0ee800000000000000001462514800000000000000000bc6597 <|
  0x80000000000000979407dced80000000000009afa0f1e9b58000000000000001a7aabebb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1288` pass. -/
theorem node1288_first : firstCheck 1288 node1288 = true := by
  cega

/-- The fields `13` to `24` of the node `1288` pass. -/
theorem node1288_second : fieldsCheck 13 12 1288 node1288 = true := by
  cega

/-- The stored value of the node `1289`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1289 : ℕ :=
  consChunk 288 0x8000000000000006b1b9f9fd8000000000000024b930ae427fffffffffffffdf4a638fb8 <|
  consChunk 288 0x800000000000000573180f5e7ffffffffffffff8903127477ffffffffffffff5c05b2cfc <|
  consChunk 288 0x7ffffffffffffffcd883a85f8000000000000002f11083ab7ffffffffffffffbb8c12927 <|
  consChunk 288 0x800000000000000180a505807ffffffffffffffe65b2de5580000000000000030408a31f <|
  consChunk 288 0x7ffffffffffffffec5d2981f7ffffffffffffffed688a88180000000000000017d3a7961 <|
  consChunk 288 0x7fffffffffffffffa1d7f1e580000000000000015f8089ed7ffffffffffffffffe5f2e96 <|
  consChunk 288 0x7fffffffffffffffd425d7f08000000000000000d30a60667fffffffffffffff4aafbaaa <|
  consChunk 288 0x7fffffffffffffff63e636777fffffffffffffffd183d33b7fffffffffffffff20f36a7a <|
  consChunk 288 0x80000000000000005d12cf6f800000000000000050f78ca27ffffffffffffffff9755378 <|
  consChunk 288 0x80000000000000003ebef3a68000000000000000486ef5f0800000000000000058a3e62e <|
  consChunk 288 0x80000000000000000565172480000000000000002d5554e680000000000000003892e0ef <|
  consChunk 288 0x800000000000000014015a2c80000000000000001df9c9d1800000000000000026197b15 <|
  consChunk 288 0x800000000000000000078b9280000000000000000e88dfd8800000000000000007a1944c <|
  consChunk 288 0x80000000000000000324ea3880000000000000000226fdc780000000000000000aa32426 <|
  consChunk 288 0x8000000000000000051b82218000000000000000000635ae800000000000000005ecb49c <|
  consChunk 288 0x800000000000000001c4ee5d8000000000000000016f72be800000000000000001ac0b40 <|
  consChunk 288 0x8000000000000003cc3adbb480000000000000000124aaf48000000000000000005dcc45 <|
  0x800000000000008c6696a395800000000000099a6824f0438000000000000001a7ac351c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1289` pass. -/
theorem node1289_first : firstCheck 1289 node1289 = true := by
  cega

/-- The fields `13` to `24` of the node `1289` pass. -/
theorem node1289_second : fieldsCheck 13 12 1289 node1289 = true := by
  cega

/-- The stored value of the node `1290`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1290 : ℕ :=
  consChunk 288 0x800000000000000694c304b980000000000000241eddae807fffffffffffffdfd3ec900c <|
  consChunk 288 0x80000000000000055b8a41e07ffffffffffffff8b0164b5e7ffffffffffffff5ec0b8768 <|
  consChunk 288 0x7ffffffffffffffce65c88df8000000000000002e488ed757ffffffffffffffbcb531606 <|
  consChunk 288 0x80000000000000017a1160847ffffffffffffffe6ce007108000000000000002f6dbab82 <|
  consChunk 288 0x7ffffffffffffffecb4c69d37ffffffffffffffedb5dbef18000000000000001769babd6 <|
  consChunk 288 0x7fffffffffffffffa3a4b2418000000000000001599418c67ffffffffffffffffe907a71 <|
  consChunk 288 0x7fffffffffffffffd4b78bec8000000000000000cf5c87367fffffffffffffff4da06967 <|
  consChunk 288 0x7fffffffffffffff66807ede7fffffffffffffffd220c90a7fffffffffffffff24b7bc43 <|
  consChunk 288 0x8000000000000000400b0a85800000000000000038705f697ffffffffffffffff9af34f5 <|
  consChunk 288 0x800000000000000028f71038800000000000000030097d3f80000000000000003c0b4af0 <|
  consChunk 288 0x8000000000000000035d62e680000000000000001cee6b2180000000000000002455049a <|
  consChunk 288 0x80000000000000000c3db16b8000000000000000125aedf48000000000000000177312e7 <|
  consChunk 288 0x800000000000000000104806800000000000000008d66fe980000000000000000498abaa <|
  consChunk 288 0x8000000000000000020c84da800000000000000001348bf880000000000000000680d6dd <|
  consChunk 288 0x8000000000000000032b6a5880000000000000000013e4d280000000000000000376a798 <|
  consChunk 288 0x80000000000000000103e05b800000000000000000ffaa37800000000000000000edb160 <|
  consChunk 288 0x8000000000000003bc5fe888800000000000000000a1eb61800000000000000000559619 <|
  0x8000000000000080b3d9f24080000000000009857d4e58e78000000000000001a7a9d43e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1290` pass. -/
theorem node1290_first : firstCheck 1290 node1290 = true := by
  cega

/-- The fields `13` to `24` of the node `1290` pass. -/
theorem node1290_second : fieldsCheck 13 12 1290 node1290 = true := by
  cega

/-- The stored value of the node `1291`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1291 : ℕ :=
  consChunk 288 0x800000000000000677a80d1f8000000000000023869794447fffffffffffffe05ba6a867 <|
  consChunk 288 0x800000000000000543e2d5327ffffffffffffff8cff763437ffffffffffffff6178dadcf <|
  consChunk 288 0x7ffffffffffffffcf46475868000000000000002d80ffc9e7ffffffffffffffbde06bf48 <|
  consChunk 288 0x8000000000000001736b0e2e7ffffffffffffffe743b284c8000000000000002e988d577 <|
  consChunk 288 0x7ffffffffffffffed0e6b1037ffffffffffffffee01a59b280000000000000016fd771fc <|
  consChunk 288 0x7fffffffffffffffa5946320800000000000000153a2e5937ffffffffffffffffedaa945 <|
  consChunk 288 0x7fffffffffffffffd52fdc328000000000000000cb980bd97fffffffffffffff50817f8f <|
  consChunk 288 0x7fffffffffffffff6918ffca7fffffffffffffffd2a3e5277fffffffffffffff28808188 <|
  consChunk 288 0x800000000000000048eb480780000000000000004359f1ad7ffffffffffffffff9fb226a <|
  consChunk 288 0x8000000000000000259e830480000000000000002fb183ba80000000000000004120b3ba <|
  consChunk 288 0x8000000000000000028b3f2d8000000000000000169714b080000000000000001e96ed2d <|
  consChunk 288 0x800000000000000007b5300180000000000000000c2006198000000000000000109371fb <|
  consChunk 288 0x80000000000000000039c76d8000000000000000054ed916800000000000000002bc70f6 <|
  consChunk 288 0x800000000000000001e3d4ee800000000000000000554ea680000000000000000410027d <|
  consChunk 288 0x8000000000000000020c32e58000000000000000004f43b5800000000000000001956c5e <|
  consChunk 288 0x8000000000000000004f3fde8000000000000000012f8b71800000000000000000389dc7 <|
  consChunk 288 0x8000000000000003accc9b0c80000000000000000028cadb800000000000000000a94864 <|
  0x8000000000000081b78149408000000000000970cd51ef108000000000000001a7a6bc12

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1291` pass. -/
theorem node1291_first : firstCheck 1291 node1291 = true := by
  cega

/-- The fields `13` to `24` of the node `1291` pass. -/
theorem node1291_second : fieldsCheck 13 12 1291 node1291 = true := by
  cega

/-- The stored value of the node `1292`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1292 : ℕ :=
  consChunk 288 0x80000000000000065ac7402c8000000000000022f0b2680c7fffffffffffffe0e1417163 <|
  consChunk 288 0x80000000000000052c6c31c47ffffffffffffff8ef8650467ffffffffffffff6428ee047 <|
  consChunk 288 0x7ffffffffffffffd025c8bb58000000000000002cbbc812a7ffffffffffffffbf099ec82 <|
  consChunk 288 0x80000000000000016cce08ed7ffffffffffffffe7b96fce38000000000000002dc4703b6 <|
  consChunk 288 0x7ffffffffffffffed68085477ffffffffffffffee4c0958980000000000000016913e87e <|
  consChunk 288 0x7fffffffffffffffa78e169780000000000000014dbea7b97fffffffffffffffff2e4f46 <|
  consChunk 288 0x7fffffffffffffffd59c74268000000000000000c7d34cbe7fffffffffffffff5354bd59 <|
  consChunk 288 0x7fffffffffffffff6baa61e57fffffffffffffffd31ad91c7fffffffffffffff2c41b170 <|
  consChunk 288 0x8000000000000000701c778e8000000000000000687e31cc7ffffffffffffffffa4de627 <|
  consChunk 288 0x8000000000000000372b79d18000000000000000476bc5538000000000000000636e4bd6 <|
  consChunk 288 0x80000000000000000399256180000000000000001f42635d80000000000000002bcbbe4d <|
  consChunk 288 0x80000000000000000a07d975800000000000000010491e4780000000000000001703d032 <|
  consChunk 288 0x8000000000000000006223ff800000000000000006c6d6b88000000000000000038cf2ee <|
  consChunk 288 0x800000000000000002c90dcb8000000000000000003ef3da80000000000000000544d952 <|
  consChunk 288 0x800000000000000002a2681180000000000000000087b7f3800000000000000001ce9b77 <|
  consChunk 288 0x800000000000000000397d1c800000000000000001d68fea800000000000000000205c50 <|
  consChunk 288 0x80000000000000039d7f8eb58000000000000000001c165d800000000000000001139c97 <|
  0x800000000000008265825199800000000000095c4c786e0e8000000000000001a7a4da79

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1292` pass. -/
theorem node1292_first : firstCheck 1292 node1292 = true := by
  cega

/-- The fields `13` to `24` of the node `1292` pass. -/
theorem node1292_second : fieldsCheck 13 12 1292 node1292 = true := by
  cega

/-- The stored value of the node `1293`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1293 : ℕ :=
  consChunk 288 0x80000000000000063e8baf7380000000000000225d905aa37fffffffffffffe164603548 <|
  consChunk 288 0x8000000000000005157af9037ffffffffffffff90e6a0cf17ffffffffffffff66cb062b8 <|
  consChunk 288 0x7ffffffffffffffd0ffd971b8000000000000002bfa8a6247ffffffffffffffc02c1393f <|
  consChunk 288 0x80000000000000016659e7787ffffffffffffffe82c0520a8000000000000002cf54b957 <|
  consChunk 288 0x7ffffffffffffffedbf4a4277ffffffffffffffee952b7338000000000000001627c741d <|
  consChunk 288 0x7fffffffffffffffa975946d800000000000000147fb88547fffffffffffffffff7a25d4 <|
  consChunk 288 0x7fffffffffffffffd60ca76c8000000000000000c427b34b7fffffffffffffff561c04e8 <|
  consChunk 288 0x7fffffffffffffff6e2e79d77fffffffffffffffd3950c3d7fffffffffffffff2fed95b2 <|
  consChunk 288 0x8000000000000000954ca07b8000000000000000894550237ffffffffffffffffa9ade16 <|
  consChunk 288 0x80000000000000004f097268800000000000000063974172800000000000000086a8173d <|
  consChunk 288 0x800000000000000005a84e6480000000000000002fa6695e800000000000000040efed25 <|
  consChunk 288 0x8000000000000000113b62c280000000000000001b574aec80000000000000002567d010 <|
  consChunk 288 0x800000000000000000686e8f80000000000000000bfd516480000000000000000659f67a <|
  consChunk 288 0x800000000000000003fe25c7800000000000000001026000800000000000000009186036 <|
  consChunk 288 0x8000000000000000046d6d048000000000000000008f24c6800000000000000003eeea81 <|
  consChunk 288 0x800000000000000000d2d32b8000000000000000026b1e7a800000000000000000b7c3cb <|
  consChunk 288 0x80000000000000038e7766988000000000000000008597068000000000000000013d2181 <|
  0x800000000000008304f346b58000000000000947f50192f38000000000000001a7a51e8c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1293` pass. -/
theorem node1293_first : firstCheck 1293 node1293 = true := by
  cega

/-- The fields `13` to `24` of the node `1293` pass. -/
theorem node1293_second : fieldsCheck 13 12 1293 node1293 = true := by
  cega

/-- The stored value of the node `1294`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1294 : ℕ :=
  consChunk 288 0x8000000000000006235596f88000000000000021cd899b807fffffffffffffe1e4b09379 <|
  consChunk 288 0x8000000000000004ff5b40f87ffffffffffffff92c528d967ffffffffffffff6959cd3a8 <|
  consChunk 288 0x7ffffffffffffffd1d07be2b8000000000000002b3ec0a387ffffffffffffffc1438c2b4 <|
  consChunk 288 0x8000000000000001602ae70b7ffffffffffffffe89893ef88000000000000002c2ea4fbd <|
  consChunk 288 0x7ffffffffffffffee1219c4a7ffffffffffffffeedd2c4e380000000000000015c383b04 <|
  consChunk 288 0x7fffffffffffffffab317f568000000000000001426ba7fc7fffffffffffffffffaec943 <|
  consChunk 288 0x7fffffffffffffffd68e23628000000000000000c0ac21797fffffffffffffff58d90018 <|
  consChunk 288 0x7fffffffffffffff709faaef7fffffffffffffffd420490b7fffffffffffffff3377d509 <|
  consChunk 288 0x800000000000000099da82bf80000000000000008ab4e7f07ffffffffffffffffad6b8e6 <|
  consChunk 288 0x8000000000000000598a5b5080000000000000006cfcc37380000000000000008dcd68ad <|
  consChunk 288 0x80000000000000000706e8c880000000000000003a398af680000000000000004c91900d <|
  consChunk 288 0x8000000000000000175d06e18000000000000000242c2db580000000000000002fe2f554 <|
  consChunk 288 0x80000000000000000047840e800000000000000010a46e91800000000000000008d40eea <|
  consChunk 288 0x8000000000000000048462c3800000000000000001fe45f280000000000000000c617786 <|
  consChunk 288 0x800000000000000005f1c0c98000000000000000005f7f86800000000000000006351f9c <|
  consChunk 288 0x8000000000000000019c70d080000000000000000272f59e80000000000000000181dd4d <|
  consChunk 288 0x80000000000000037fb2cd328000000000000000010e476980000000000000000103a120 <|
  0x8000000000000094ab892e4a8000000000000933c81449668000000000000001a7a741f6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1294` pass. -/
theorem node1294_first : firstCheck 1294 node1294 = true := by
  cega

/-- The fields `13` to `24` of the node `1294` pass. -/
theorem node1294_second : fieldsCheck 13 12 1294 node1294 = true := by
  cega

/-- The stored value of the node `1295`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1295 : ℕ :=
  consChunk 288 0x8000000000000006096547ed800000000000002140d6b3d97fffffffffffffe261fe92cb <|
  consChunk 288 0x8000000000000004ea3fe5837ffffffffffffff9490a6e867ffffffffffffff6bd1b3685 <|
  consChunk 288 0x7ffffffffffffffd295065558000000000000002a896790a7ffffffffffffffc24d2fffc <|
  consChunk 288 0x80000000000000015a53c55c7ffffffffffffffe8fd314138000000000000002b72dade8 <|
  consChunk 288 0x7ffffffffffffffee5f10b5e7ffffffffffffffef2422e0f80000000000000015661a758 <|
  consChunk 288 0x7fffffffffffffffacb0c8ef80000000000000013d1b23c97fffffffffffffffffc2029b <|
  consChunk 288 0x7fffffffffffffffd72a06288000000000000000bd6ffd147fffffffffffffff5b8cd366 <|
  consChunk 288 0x7fffffffffffffff72fa267d7fffffffffffffffd4c5ce067fffffffffffffff36d82839 <|
  consChunk 288 0x800000000000000079f19fce80000000000000006b8ac2647ffffffffffffffffaf9e1ce <|
  consChunk 288 0x80000000000000004e0cc85680000000000000005bda57ad800000000000000072ef9062 <|
  consChunk 288 0x80000000000000000694177980000000000000003650f8c680000000000000004523169c <|
  consChunk 288 0x800000000000000017650da6800000000000000023876c8480000000000000002dd62737 <|
  consChunk 288 0x8000000000000000001a3282800000000000000010eb1061800000000000000008f2867d <|
  consChunk 288 0x800000000000000003ed545480000000000000000263d5aa80000000000000000c6de09c <|
  consChunk 288 0x800000000000000005f0f8a58000000000000000001fa9d9800000000000000006c35d04 <|
  consChunk 288 0x800000000000000001f0da1c800000000000000001e75265800000000000000001d8b02b <|
  consChunk 288 0x80000000000000037130744180000000000000000145e5a38000000000000000009611c3 <|
  0x800000000000009f65079480800000000000091fd021978c8000000000000001a7a94f08

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1295` pass. -/
theorem node1295_first : firstCheck 1295 node1295 = true := by
  cega

/-- The fields `13` to `24` of the node `1295` pass. -/
theorem node1295_second : fieldsCheck 13 12 1295 node1295 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
