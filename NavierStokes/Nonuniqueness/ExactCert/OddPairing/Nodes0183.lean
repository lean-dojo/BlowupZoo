/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0171
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1464` to `1471` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1464` to `1471`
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

* `node1464` to `node1471`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1464_first`, `_second` to `node1471_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1464`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1464 : ℕ :=
  consChunk 288 0x800000000000000075ba72a4800000000000000283982b0c7ffffffffffffffdc2bcaad4 <|
  consChunk 288 0x80000000000000005fdd8a2f7fffffffffffffff7d515afe7fffffffffffffff4c10ffc3 <|
  consChunk 288 0x7fffffffffffffffc86f39d7800000000000000033a12a477fffffffffffffffb4ab7a8d <|
  consChunk 288 0x80000000000000001a77910d7fffffffffffffffe3aadb9b8000000000000000351fab8b <|
  consChunk 288 0x7fffffffffffffffea50e71c7fffffffffffffffeba9e70a80000000000000001a4e4ef1 <|
  consChunk 288 0x7ffffffffffffffff96afac880000000000000001824a0467fffffffffffffffffcddf65 <|
  consChunk 288 0x7ffffffffffffffffd132df280000000000000000e932bfa7ffffffffffffffff39b1485 <|
  consChunk 288 0x7ffffffffffffffff54a1cd37ffffffffffffffffce74ae37ffffffffffffffff0ade0cc <|
  consChunk 288 0x8000000000000000231ca1a980000000000000001f3598ef7fffffffffffffffff7e7dcc <|
  consChunk 288 0x8000000000000000171b94fe80000000000000001aa603d18000000000000000213e16ce <|
  consChunk 288 0x800000000000000001dec752800000000000000010bc08a18000000000000000148b2a03 <|
  consChunk 288 0x80000000000000000709cea980000000000000000a72d3e480000000000000000d25bcba <|
  consChunk 288 0x8000000000000000000834fc8000000000000000051a80318000000000000000029f73ea <|
  consChunk 288 0x80000000000000000125dd98800000000000000000b32bcc800000000000000003b89a14 <|
  consChunk 288 0x800000000000000001d544ef800000000000000000097e29800000000000000001feb258 <|
  consChunk 288 0x8000000000000000009ac0408000000000000000008c432880000000000000000089c906 <|
  consChunk 288 0x80000000000000004281369b8000000000000000005c70738000000000000000002c5d26 <|
  0x80000000000000021cab4d8c8000000000000273578215bd8000000000000000040d9e99

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1464` pass. -/
theorem node1464_first : firstCheck 1464 node1464 = true := by
  cega

/-- The fields `13` to `24` of the node `1464` pass. -/
theorem node1464_second : fieldsCheck 13 12 1464 node1464 = true := by
  cega

/-- The stored value of the node `1465`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1465 : ℕ :=
  consChunk 288 0x80000000000000007367f89f80000000000000027971b5367ffffffffffffffdcbcdf2d8 <|
  consChunk 288 0x80000000000000005dfcbd1a7fffffffffffffff7fbd35147fffffffffffffff4f419c25 <|
  consChunk 288 0x7fffffffffffffffc9a39267800000000000000032b847857fffffffffffffffb63107d0 <|
  consChunk 288 0x800000000000000019e7a13b7fffffffffffffffe45bbb8a8000000000000000340035a1 <|
  consChunk 288 0x7fffffffffffffffead5c53a7fffffffffffffffebf4e125800000000000000019af4a2e <|
  consChunk 288 0x7ffffffffffffffff9aa1cee800000000000000017ad2d437fffffffffffffffffe5cffa <|
  consChunk 288 0x7ffffffffffffffffd09d01e80000000000000000e3952547ffffffffffffffff3c83025 <|
  consChunk 288 0x7ffffffffffffffff57b92c47ffffffffffffffffcde82e17ffffffffffffffff0fad0db <|
  consChunk 288 0x80000000000000002ea4040380000000000000002ba166cd7fffffffffffffffff9154c5 <|
  consChunk 288 0x8000000000000000178d51b280000000000000001e068940800000000000000029804953 <|
  consChunk 288 0x8000000000000000018378bf80000000000000000df71644800000000000000012e77496 <|
  consChunk 288 0x80000000000000000488b12f800000000000000007210632800000000000000009d1423f <|
  consChunk 288 0x800000000000000000284ea780000000000000000315c964800000000000000001912bed <|
  consChunk 288 0x8000000000000000012d393f80000000000000000023058c8000000000000000025ec75e <|
  consChunk 288 0x8000000000000000013774308000000000000000003732c1800000000000000000d73e5f <|
  consChunk 288 0x800000000000000000257f23800000000000000000c2742280000000000000000013e533 <|
  consChunk 288 0x800000000000000041841a1f8000000000000000000ec8b6800000000000000000712fbf <|
  0x80000000000000021e15956b800000000000026eb53a9acc80000000000000000405d9f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1465` pass. -/
theorem node1465_first : firstCheck 1465 node1465 = true := by
  cega

/-- The fields `13` to `24` of the node `1465` pass. -/
theorem node1465_second : fieldsCheck 13 12 1465 node1465 = true := by
  cega

/-- The stored value of the node `1466`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1466 : ℕ :=
  consChunk 288 0x8000000000000000711314fd80000000000000026f654a617ffffffffffffffdd4c7d8aa <|
  consChunk 288 0x80000000000000005c1a29fe7fffffffffffffff8229517a7fffffffffffffff52708866 <|
  consChunk 288 0x7fffffffffffffffcada9ab1800000000000000031cff64f7fffffffffffffffb7b8b499 <|
  consChunk 288 0x80000000000000001956abf37fffffffffffffffe50f259d800000000000000032de79de <|
  consChunk 288 0x7fffffffffffffffeb5c74927fffffffffffffffec3ea18d8000000000000000190e1f8f <|
  consChunk 288 0x7ffffffffffffffff9eb225c8000000000000000173563f17fffffffffffffffffff01de <|
  consChunk 288 0x7ffffffffffffffffcff29a180000000000000000dde2c067ffffffffffffffff3f489cf <|
  consChunk 288 0x7ffffffffffffffff5ad09707ffffffffffffffffcd462997ffffffffffffffff1480ea9 <|
  consChunk 288 0x8000000000000000618e9b2e80000000000000005aab1d837fffffffffffffffffa51ecd <|
  consChunk 288 0x800000000000000031610fa280000000000000003f4810bc8000000000000000572c198c <|
  consChunk 288 0x80000000000000000353382b80000000000000001ca95307800000000000000027b8aaa7 <|
  consChunk 288 0x800000000000000009a1414f80000000000000000f896580800000000000000015a8fa09 <|
  consChunk 288 0x8000000000000000004f34738000000000000000069a44028000000000000000037b728a <|
  consChunk 288 0x8000000000000000027ce83e8000000000000000006077f18000000000000000050ff170 <|
  consChunk 288 0x80000000000000000280d00e8000000000000000006d0b42800000000000000001ef15e3 <|
  consChunk 288 0x80000000000000000052570b800000000000000001960e808000000000000000003ce763 <|
  consChunk 288 0x8000000000000000408aae778000000000000000002e2418800000000000000000e31857 <|
  0x80000000000000021e5004e9800000000000026a131d4e91800000000000000003fe23cb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1466` pass. -/
theorem node1466_first : firstCheck 1466 node1466 = true := by
  cega

/-- The fields `13` to `24` of the node `1466` pass. -/
theorem node1466_second : fieldsCheck 13 12 1466 node1466 = true := by
  cega

/-- The stored value of the node `1467`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1467 : ℕ :=
  consChunk 288 0x80000000000000006ede09e5800000000000000265957c437ffffffffffffffddd8a20f3 <|
  consChunk 288 0x80000000000000005a50f7647fffffffffffffff8479076d7fffffffffffffff557eec56 <|
  consChunk 288 0x7fffffffffffffffcbfdad49800000000000000030f0b8f97fffffffffffffffb92a64df <|
  consChunk 288 0x800000000000000018cec6b27fffffffffffffffe5b4eecd800000000000000031ce733c <|
  consChunk 288 0x7fffffffffffffffebd92a517fffffffffffffffec87bb4880000000000000001878a006 <|
  consChunk 288 0x7ffffffffffffffffa251ff1800000000000000016c3b71e800000000000000000140c91 <|
  consChunk 288 0x7ffffffffffffffffcf802e780000000000000000d89caab7ffffffffffffffff4209cc5 <|
  consChunk 288 0x7ffffffffffffffff5dc74267ffffffffffffffffccdbab77ffffffffffffffff1913d8c <|
  consChunk 288 0x800000000000000091d94f2580000000000000008582e0547fffffffffffffffffb5e771 <|
  consChunk 288 0x80000000000000004f2e9645800000000000000062ed89c28000000000000000848c5a13 <|
  consChunk 288 0x800000000000000005cfdde380000000000000003092f4ca800000000000000041b7accc <|
  consChunk 288 0x80000000000000001212b6bb80000000000000001caf73a6800000000000000026e07ada <|
  consChunk 288 0x8000000000000000005cfb5580000000000000000cb81519800000000000000006c69b05 <|
  consChunk 288 0x800000000000000003ff0a0b80000000000000000137c8e68000000000000000098d3076 <|
  consChunk 288 0x8000000000000000049dca088000000000000000007ed8e48000000000000000045c5ccc <|
  consChunk 288 0x800000000000000000fae9d9800000000000000002587b60800000000000000000e23a88 <|
  consChunk 288 0x80000000000000003f94e591800000000000000000a054b780000000000000000124337e <|
  0x80000000000000021db6423980000000000002656ebb9edb800000000000000003f67bff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1467` pass. -/
theorem node1467_first : firstCheck 1467 node1467 = true := by
  cega

/-- The fields `13` to `24` of the node `1467` pass. -/
theorem node1467_second : fieldsCheck 13 12 1467 node1467 = true := by
  cega

/-- The stored value of the node `1468`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1468 : ℕ :=
  consChunk 288 0x80000000000000006ce51e6d80000000000000025c1edf327ffffffffffffffde5fa453e <|
  consChunk 288 0x800000000000000058b78e677fffffffffffffff8694af207fffffffffffffff58534848 <|
  consChunk 288 0x7fffffffffffffffccfa1fc78000000000000000302198a37fffffffffffffffba72318b <|
  consChunk 288 0x800000000000000018583ccb7fffffffffffffffe63fc3af800000000000000030e0a096 <|
  consChunk 288 0x7fffffffffffffffec422d257fffffffffffffffecd0a5b8800000000000000017fa33ef <|
  consChunk 288 0x7ffffffffffffffffa50bc3b8000000000000000165d78e0800000000000000000208080 <|
  consChunk 288 0x7ffffffffffffffffcf8486c80000000000000000d42d7db7ffffffffffffffff44ccc3f <|
  consChunk 288 0x7ffffffffffffffff6081e7e7ffffffffffffffffcce80eb7ffffffffffffffff1d2c309 <|
  consChunk 288 0x800000000000000097bf4ca9800000000000000088df51407fffffffffffffffffc06d77 <|
  consChunk 288 0x800000000000000058631e2b80000000000000006b97fad880000000000000008c40c88f <|
  consChunk 288 0x800000000000000006ed544a80000000000000003943616380000000000000004b737642 <|
  consChunk 288 0x800000000000000016e4a31c800000000000000023bacfba80000000000000002f47ab1c <|
  consChunk 288 0x800000000000000000464995800000000000000010628e65800000000000000008bb2326 <|
  consChunk 288 0x800000000000000004755b23800000000000000001f737a980000000000000000c21d60d <|
  consChunk 288 0x800000000000000005cf87848000000000000000005dfc8a8000000000000000061e50d1 <|
  consChunk 288 0x80000000000000000193c4e480000000000000000269a1248000000000000000017b6318 <|
  consChunk 288 0x80000000000000003ea2b18d800000000000000001073474800000000000000000feeee9 <|
  0x8000000000000002733438d58000000000000260c96ec6e0800000000000000003eee272

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1468` pass. -/
theorem node1468_first : firstCheck 1468 node1468 = true := by
  cega

/-- The fields `13` to `24` of the node `1468` pass. -/
theorem node1468_second : fieldsCheck 13 12 1468 node1468 = true := by
  cega

/-- The stored value of the node `1469`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1469 : ℕ :=
  consChunk 288 0x80000000000000006b38910980000000000000025311d4027ffffffffffffffdee093601 <|
  consChunk 288 0x8000000000000000575ace897fffffffffffffff886eb3737fffffffffffffff5adeedf6 <|
  consChunk 288 0x7fffffffffffffffcdc5407980000000000000002f66a29e7fffffffffffffffbb84aac2 <|
  consChunk 288 0x800000000000000017f7c9707fffffffffffffffe6a8014b8000000000000000301e7d6a <|
  consChunk 288 0x7fffffffffffffffec91e92e7fffffffffffffffed19a423800000000000000017996adc <|
  consChunk 288 0x7ffffffffffffffffa69c11080000000000000001605b6f980000000000000000021d922 <|
  consChunk 288 0x7ffffffffffffffffd0234c380000000000000000d0d28a67ffffffffffffffff4794eeb <|
  consChunk 288 0x7ffffffffffffffff62f0a077ffffffffffffffffcd8f7df7ffffffffffffffff20a8c4e <|
  consChunk 288 0x80000000000000006e6438a7800000000000000061f8c3767fffffffffffffffffc2d494 <|
  consChunk 288 0x80000000000000004574b9e8800000000000000052295dba800000000000000067f2a575 <|
  consChunk 288 0x800000000000000005c06b1f80000000000000002f9f491480000000000000003cf2a914 <|
  consChunk 288 0x800000000000000014236c3880000000000000001ee3451d800000000000000027f5b5a4 <|
  consChunk 288 0x8000000000000000001d9dd480000000000000000e9811ad800000000000000007bdfc51 <|
  consChunk 288 0x8000000000000000037ed0378000000000000000020166bd80000000000000000ab01feb <|
  consChunk 288 0x8000000000000000051ba8d08000000000000000002555ca800000000000000005c36a4d <|
  consChunk 288 0x8000000000000000019f4e39800000000000000001bb5f368000000000000000018a6d7d <|
  consChunk 288 0x80000000000000003db404bf8000000000000000010e2ba380000000000000000091f10a <|
  0x8000000000000002740ffef0800000000000025c2e761f96800000000000000003e75703

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1469` pass. -/
theorem node1469_first : firstCheck 1469 node1469 = true := by
  cega

/-- The fields `13` to `24` of the node `1469` pass. -/
theorem node1469_second : fieldsCheck 13 12 1469 node1469 = true := by
  cega

/-- The stored value of the node `1470`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1470 : ℕ :=
  consChunk 288 0x800000000000000069d939cd80000000000000024a6f0c177ffffffffffffffdf5b68cff <|
  consChunk 288 0x8000000000000000563b62ae7fffffffffffffff8a0663db7fffffffffffffff5d210ec6 <|
  consChunk 288 0x7fffffffffffffffce5e8c7880000000000000002ec010647fffffffffffffffbc61364c <|
  consChunk 288 0x800000000000000017ad9d3f7fffffffffffffffe6ed48d280000000000000002f888b73 <|
  consChunk 288 0x7fffffffffffffffecc816ef7fffffffffffffffed62b8cc80000000000000001756a072 <|
  consChunk 288 0x7ffffffffffffffffa6ff9cf800000000000000015bc98c380000000000000000018017c <|
  consChunk 288 0x7ffffffffffffffffd15db5f80000000000000000ce8f2dd7ffffffffffffffff4a62449 <|
  consChunk 288 0x7ffffffffffffffff651234d7ffffffffffffffffced384c7ffffffffffffffff2387c39 <|
  consChunk 288 0x800000000000000037dd6e3c800000000000000030dc14a07fffffffffffffffffbd0775 <|
  consChunk 288 0x80000000000000002617ed7180000000000000002ba43b2b800000000000000035938eaa <|
  consChunk 288 0x800000000000000003409a0280000000000000001bb8b6a280000000000000002243d679 <|
  consChunk 288 0x80000000000000000c20147b8000000000000000123281bb800000000000000016f93421 <|
  consChunk 288 0x800000000000000000042c42800000000000000008dae170800000000000000004a2ac3b <|
  consChunk 288 0x800000000000000001e78cfb8000000000000000014ebd628000000000000000066eb4d7 <|
  consChunk 288 0x8000000000000000031a19f0800000000000000000033eed8000000000000000039934b4 <|
  consChunk 288 0x8000000000000000011504d6800000000000000000dd5457800000000000000001037cba <|
  consChunk 288 0x80000000000000003cc8d1b0800000000000000000afbdd480000000000000000036fda3 <|
  0x800000000000000226d79b3f8000000000000257ba28f049800000000000000003dfd996

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1470` pass. -/
theorem node1470_first : firstCheck 1470 node1470 = true := by
  cega

/-- The fields `13` to `24` of the node `1470` pass. -/
theorem node1470_second : fieldsCheck 13 12 1470 node1470 = true := by
  cega

/-- The stored value of the node `1471`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1471 : ℕ :=
  consChunk 288 0x800000000000000068b88d7a800000000000000242277edb7ffffffffffffffdfd10882a <|
  consChunk 288 0x8000000000000000554dc3807fffffffffffffff8b67f2407fffffffffffffff5f26bee3 <|
  consChunk 288 0x7fffffffffffffffcecfaa0f80000000000000002e2a46917fffffffffffffffbd120d89 <|
  consChunk 288 0x8000000000000000177562c57fffffffffffffffe7167b6780000000000000002f165449 <|
  consChunk 288 0x7fffffffffffffffece9b8cd7fffffffffffffffedaba6498000000000000000172bfd8e <|
  consChunk 288 0x7ffffffffffffffffa6730c68000000000000000157f5ffd800000000000000000055001 <|
  consChunk 288 0x7ffffffffffffffffd312c3280000000000000000cd2cdb07ffffffffffffffff4d31624 <|
  consChunk 288 0x7ffffffffffffffff66f43497ffffffffffffffffd09337c7ffffffffffffffff25e6b48 <|
  consChunk 288 0x8000000000000000213c065680000000000000001e20559b7fffffffffffffffffb0b603 <|
  consChunk 288 0x80000000000000001456abf4800000000000000017ebc36880000000000000001ecb45ca <|
  consChunk 288 0x8000000000000000017cf40280000000000000000e280fbf800000000000000011926892 <|
  consChunk 288 0x80000000000000000586773c800000000000000008307c3080000000000000000a5da094 <|
  consChunk 288 0x8000000000000000000eb73e800000000000000003f1e66a800000000000000001fcde98 <|
  consChunk 288 0x800000000000000001012a6e800000000000000000735836800000000000000002e81f7e <|
  consChunk 288 0x80000000000000000177778c800000000000000000139f5f8000000000000000016bdac1 <|
  consChunk 288 0x800000000000000000682a2a800000000000000000870d0d800000000000000000564f91 <|
  consChunk 288 0x80000000000000003be10b1d80000000000000000039ea6a800000000000000000395dbb <|
  0x80000000000000022de9e7b5800000000000025355ca0732800000000000000003d86a0b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1471` pass. -/
theorem node1471_first : firstCheck 1471 node1471 = true := by
  cega

/-- The fields `13` to `24` of the node `1471` pass. -/
theorem node1471_second : fieldsCheck 13 12 1471 node1471 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
