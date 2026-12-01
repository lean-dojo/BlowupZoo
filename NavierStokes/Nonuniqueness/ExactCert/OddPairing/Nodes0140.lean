/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0128
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1120` to `1127` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1120` to `1127`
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

* `node1120` to `node1127`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1120_first`, `_second` to `node1127_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1120`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1120 : ℕ :=
  consChunk 288 0x80000000000000ea75d21c6f80000000000003b142ce5e1c7ffffffffffffc0a04d36e12 <|
  consChunk 288 0x8000000000000074f763aa2e7fffffffffffff0c92f1ba227fffffffffffff0b1f58d7ac <|
  consChunk 288 0x7fffffffffffffc09397929a80000000000000322a0dc05c7fffffffffffff611a77b4ee <|
  consChunk 288 0x800000000000002f5f080a8e7ffffffffffffff623597e488000000000000071e030cb23 <|
  consChunk 288 0x8000000000000002b44888c27fffffffffffffdbfa91bfe680000000000000493dffc3af <|
  consChunk 288 0x7fffffffffffffe11e801516800000000000003848665f1b7ffffffffffffffdd43343a2 <|
  consChunk 288 0x80000000000000071ca09f2a7ffffffffffffffa13c69a9d7fffffffffffffe7cbee0640 <|
  consChunk 288 0x80000000000000008cbebee27ffffffffffffffa1f3ed4507fffffffffffffd3ceb44aeb <|
  consChunk 288 0x80000000000207fcb85b4243800000000003a20bc24711108000000000000009200ee63c <|
  consChunk 288 0x80000000000078b8b7b1961c8000000000008fae921d791b800000000000cef9682aad34 <|
  consChunk 288 0x80000000000078738f43546280000000000095e9c46d48da8000000000006b09763adcdb <|
  consChunk 288 0x800000000000694c47acd5e68000000000005214da11ff0e800000000000345513e58f76 <|
  consChunk 288 0x800000000000017e497b36ec800000000000762ea7d2616f8000000000001abff3730e30 <|
  consChunk 288 0x8000000000001d99547cc5de800000000000068ee4c910c280000000000085f34393dddb <|
  consChunk 288 0x8000000000006213479cefee8000000000000372395e1ee2800000000000405ee678a405 <|
  consChunk 288 0x8000000000000548fc7879ab8000000000002e706de2ab608000000000000fc5dc184881 <|
  consChunk 288 0x8000000000000069cc0c1f788000000000001c41804ed965800000000000254203525b8d <|
  0x80000000000048de4cfd08d58000000000003d27744d22798000000000000001951894b6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1120` pass. -/
theorem node1120_first : firstCheck 1120 node1120 = true := by
  cega

/-- The fields `13` to `24` of the node `1120` pass. -/
theorem node1120_second : fieldsCheck 13 12 1120 node1120 = true := by
  cega

/-- The stored value of the node `1121`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1121 : ℕ :=
  consChunk 288 0x80000000000000e46ca914da800000000000039a9d1bac677ffffffffffffc23645f6af6 <|
  consChunk 288 0x80000000000000724bd3f49a7fffffffffffff12be6923007fffffffffffff10dd207b9d <|
  consChunk 288 0x7fffffffffffffc2023baf548000000000000031121a55267fffffffffffff65314f85e0 <|
  consChunk 288 0x800000000000002e48908e267ffffffffffffff6485342d5800000000000006ef673fbac <|
  consChunk 288 0x80000000000000028ba4c6d17fffffffffffffdcd9397c0580000000000000474d8bc37d <|
  consChunk 288 0x7fffffffffffffe1fd7da0788000000000000036e7c7ab107ffffffffffffffdcf2f8045 <|
  consChunk 288 0x8000000000000006f8ceaa2a7ffffffffffffffa493e535c7fffffffffffffe8655d6ee0 <|
  consChunk 288 0x800000000000000081da12ea7ffffffffffffffa354c2cad7fffffffffffffd4eb7390f3 <|
  consChunk 288 0x800000000001f511e77c2541800000000003805877af3f448000000000000008e3532cb7 <|
  consChunk 288 0x800000000000746484e2ae3c8000000000008a73ec2cf73b800000000000c7671a505e97 <|
  consChunk 288 0x8000000000007450165675f880000000000090cf92340ccf800000000000674600b836ed <|
  consChunk 288 0x800000000000661d8b12c4968000000000004f6ae90c4b7f8000000000003289779ebd27 <|
  consChunk 288 0x80000000000001729d67a48a800000000000721e96d52e14800000000000197ae6ece10e <|
  consChunk 288 0x8000000000001ce30ec25c648000000000000639de32cd758000000000008204bf0cd5ee <|
  consChunk 288 0x8000000000005f2a5cdae02a8000000000000356adcd31508000000000003dfebb00d70a <|
  consChunk 288 0x80000000000004f4e1b0541c8000000000002d20375e0ca68000000000000f6c169ecad4 <|
  consChunk 288 0x8000000000000067360ab0168000000000001b1c49cf9db280000000000024312fc75ed8 <|
  0x80000000000048316f2311848000000000003c43d732d2148000000000000001955e79db

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1121` pass. -/
theorem node1121_first : firstCheck 1121 node1121 = true := by
  cega

/-- The fields `13` to `24` of the node `1121` pass. -/
theorem node1121_second : fieldsCheck 13 12 1121 node1121 = true := by
  cega

/-- The stored value of the node `1122`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1122 : ℕ :=
  consChunk 288 0x80000000000000de9155a70480000000000003849d9c103d7ffffffffffffc3c0cd8ae83 <|
  consChunk 288 0x800000000000006fb5f9efff7fffffffffffff18bb8f450b7fffffffffffff166f107de3 <|
  consChunk 288 0x7fffffffffffffc3643d81e4800000000000003003057a207fffffffffffff69297429f3 <|
  consChunk 288 0x800000000000002d391d552b7ffffffffffffff6694fe096800000000000006c224ea443 <|
  consChunk 288 0x8000000000000002619ece777fffffffffffffddb216df0380000000000000456b8e6ea1 <|
  consChunk 288 0x7fffffffffffffe2d5ad0d828000000000000035903dccb17ffffffffffffffdcae35e6c <|
  consChunk 288 0x8000000000000006d54c10ea7ffffffffffffffa7f1ae7257fffffffffffffe8faab8af8 <|
  consChunk 288 0x8000000000000000762c104e7ffffffffffffffa4bbb67677fffffffffffffd600e7bb95 <|
  consChunk 288 0x800000000001e2cbb95833658000000000035f854e433edd8000000000000008a78a5fc0 <|
  consChunk 288 0x800000000000702a1ecb19b9800000000000856bb8c9d159800000000000c004b2e32557 <|
  consChunk 288 0x800000000000704d70931f1a8000000000008bd304e19a9180000000000063a5574f006c <|
  consChunk 288 0x8000000000006302883f3f438000000000004ccd09a1ccfa80000000000030ce18d6fb41 <|
  consChunk 288 0x80000000000001673b9813828000000000006e293d19fe3a80000000000018426877431a <|
  consChunk 288 0x8000000000001c2d30cf133680000000000005e8ca487f918000000000007e2cf46ca7fa <|
  consChunk 288 0x8000000000005c5209776a80800000000000033bc8f5ebf98000000000003bb04b93dc46 <|
  consChunk 288 0x80000000000004a5cd9f59ae8000000000002bd549d353cf8000000000000f12bbe26ddd <|
  consChunk 288 0x8000000000000064b29b91a98000000000001a02503d56c2800000000000232575bbeecb <|
  0x80000000000047865a0a75018000000000003b6468dc9a75800000000000000195a4a35b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1122` pass. -/
theorem node1122_first : firstCheck 1122 node1122 = true := by
  cega

/-- The fields `13` to `24` of the node `1122` pass. -/
theorem node1122_second : fieldsCheck 13 12 1122 node1122 = true := by
  cega

/-- The stored value of the node `1123`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1123 : ℕ :=
  consChunk 288 0x80000000000000d8e1f67742800000000000036f3ea855b37ffffffffffffc54047850ae <|
  consChunk 288 0x800000000000006d34d0c6377fffffffffffff1e8c31166f7fffffffffffff1bd6e25bc5 <|
  consChunk 288 0x7fffffffffffffc4ba517d58800000000000002efc6fdc867fffffffffffff6d041e4d0e <|
  consChunk 288 0x800000000000002c306031467ffffffffffffff686b16913800000000000006962e4613a <|
  consChunk 288 0x80000000000000023672f7c77fffffffffffffde8554f4db80000000000000439773e7a6 <|
  consChunk 288 0x7fffffffffffffe3a75bdd1780000000000000344175204c7ffffffffffffffdc755e4d8 <|
  consChunk 288 0x8000000000000006b20d53197ffffffffffffffab537dcb97fffffffffffffe98bf83be2 <|
  consChunk 288 0x800000000000000069c8fd227ffffffffffffffa62776ab97fffffffffffffd70f508a81 <|
  consChunk 288 0x800000000001d11f7a18b4d08000000000033f926f67b1ec80000000000000086cbb5982 <|
  consChunk 288 0x8000000000006c0aaa20c187800000000000809205d66884800000000000b8d3c5211cae <|
  consChunk 288 0x8000000000006c6a352f571c80000000000086f4f67977d98000000000006024e5f68092 <|
  consChunk 288 0x8000000000005ffa1f43d86f8000000000004a3c0e65277f8000000000002f21b47064b2 <|
  consChunk 288 0x800000000000015c2345899a8000000000006a4e92324f0580000000000017162124e942 <|
  consChunk 288 0x8000000000001b780c16d427800000000000059b7ce706638000000000007a6af31ed6c9 <|
  consChunk 288 0x8000000000005989c3ae906e800000000000032186df4fa98000000000003973575dab3a <|
  consChunk 288 0x800000000000045b782af5198000000000002a8fcdd1011e8000000000000eb9dc25d3bd <|
  consChunk 288 0x8000000000000062412710f480000000000018f31517b450800000000000221ebe383d4e <|
  0x80000000000046dcb0ca78968000000000003a890288c1f6800000000000000195eb768d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1123` pass. -/
theorem node1123_first : firstCheck 1123 node1123 = true := by
  cega

/-- The fields `13` to `24` of the node `1123` pass. -/
theorem node1123_second : fieldsCheck 13 12 1123 node1123 = true := by
  cega

/-- The stored value of the node `1124`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1124 : ℕ :=
  consChunk 288 0x80000000000000d35c3c9d91800000000000035a7a4cec887ffffffffffffc6b51b760b1 <|
  consChunk 288 0x800000000000006ac6f9ff877fffffffffffff24327595c77fffffffffffff2116b06547 <|
  consChunk 288 0x7fffffffffffffc605787219800000000000002dfddcd3bb7fffffffffffff70c2d3f4c1 <|
  consChunk 288 0x800000000000002b2de963eb7ffffffffffffff6a11287328000000000000066b717c470 <|
  consChunk 288 0x80000000000000020a86fcb67fffffffffffffdf531afffd8000000000000041d07b7062 <|
  consChunk 288 0x7fffffffffffffe472f4d9a58000000000000032fb04c0e67ffffffffffffffdc4a1b42b <|
  consChunk 288 0x80000000000000068ef575607ffffffffffffffaeb54cdf57fffffffffffffea19600faa <|
  consChunk 288 0x80000000000000005ccac1247ffffffffffffffa795aaed77fffffffffffffd816fc914d <|
  consChunk 288 0x800000000001bfffdee81d8e80000000000320837213ec92800000000000000832fae336 <|
  consChunk 288 0x8000000000006808626cffc78000000000007be19e614398800000000000b1d78691b6aa <|
  consChunk 288 0x80000000000068a4c75f49b2800000000000823750b558798000000000005cc124793de9 <|
  consChunk 288 0x8000000000005d029672aea680000000000047b97b9a94a08000000000002d82751b33f4 <|
  consChunk 288 0x8000000000000151528762f7800000000000668f142f42bb80000000000015f5d81c5be1 <|
  consChunk 288 0x8000000000001ac410c3a0568000000000000551d3aed9c380000000000076bd54fe5b64 <|
  consChunk 288 0x80000000000056d0bfa87a038000000000000307e2a5dc418000000000003747d7f2c1a8 <|
  consChunk 288 0x80000000000004159aca752a800000000000294fffad223f8000000000000e6199c0fdce <|
  consChunk 288 0x800000000000005fe11aec8b80000000000017ee1467bbba800000000000211ce6c36340 <|
  0x8000000000004633bf6b057f80000000000039b158b0187780000000000000019634666b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1124` pass. -/
theorem node1124_first : firstCheck 1124 node1124 = true := by
  cega

/-- The fields `13` to `24` of the node `1124` pass. -/
theorem node1124_second : fieldsCheck 13 12 1124 node1124 = true := by
  cega

/-- The stored value of the node `1125`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1125 : ℕ :=
  consChunk 288 0x80000000000000cdfda3880e80000000000003464a795d597ffffffffffffc81fb185027 <|
  consChunk 288 0x80000000000000686ae76df47fffffffffffff29b0b081f37fffffffffffff2630c859ee <|
  consChunk 288 0x7fffffffffffffc746db39f6800000000000002d06bee17c7fffffffffffff74674399cc <|
  consChunk 288 0x800000000000002a3137f7b77ffffffffffffff6b92c628c80000000000000641da81461 <|
  consChunk 288 0x8000000000000001de57a5177fffffffffffffe01b8d62fe800000000000004015cbf6db <|
  consChunk 288 0x7fffffffffffffe538f225ac8000000000000031bc7913a97ffffffffffffffdc2ebe0ed <|
  consChunk 288 0x80000000000000066bde22437ffffffffffffffb21210c227fffffffffffffeaa2fd0294 <|
  consChunk 288 0x80000000000000004f4e991b7ffffffffffffffa9036f7b27fffffffffffffd91841a48f <|
  consChunk 288 0x800000000001af5f26b557d4800000000003025d2b4587c28000000000000007fa6616f8 <|
  consChunk 288 0x8000000000006425daef250e8000000000007754eefb9752800000000000ab13ad30419f <|
  consChunk 288 0x80000000000064fb823e45948000000000007d9c5ef3a929800000000000597631f0c44e <|
  consChunk 288 0x8000000000005a19f5a3e5138000000000004547174d703b8000000000002bee4894ed40 <|
  consChunk 288 0x8000000000000146c65a57fc80000000000062eb7b0a0a4480000000000014e161e0a20a <|
  consChunk 288 0x8000000000001a11b98d0b35800000000000050bb2255c2b8000000000007322850d4469 <|
  consChunk 288 0x8000000000005426176bf78b80000000000002eed743359e800000000000352de48641e8 <|
  consChunk 288 0x80000000000003d3f0da4fac800000000000281621fd16e98000000000000e0a20b85000 <|
  consChunk 288 0x800000000000005d91ea1d3780000000000016f2cb374148800000000000201fc9392eec <|
  0x800000000000458ba9d5e85180000000000038dd447ca9ca8000000000000001967ffaa8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1125` pass. -/
theorem node1125_first : firstCheck 1125 node1125 = true := by
  cega

/-- The fields `13` to `24` of the node `1125` pass. -/
theorem node1125_second : fieldsCheck 13 12 1125 node1125 = true := by
  cega

/-- The stored value of the node `1126`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1126 : ℕ :=
  consChunk 288 0x80000000000000c8c3b60aa28000000000000332a93f6af37ffffffffffffc9806e4975e <|
  consChunk 288 0x80000000000000661f0ff1dc7fffffffffffff2f0929860c7fffffffffffff2b27711097 <|
  consChunk 288 0x7fffffffffffffc87f9da5f8800000000000002c16882d117fffffffffffff77f3156d29 <|
  consChunk 288 0x800000000000002939cdc4cc7ffffffffffffff6cfb60a6e800000000000006195575275 <|
  consChunk 288 0x8000000000000001b2618cf27fffffffffffffe0deced387800000000000003e668e4bbe <|
  consChunk 288 0x7fffffffffffffe5f9cbe7e680000000000000308560d5ff7ffffffffffffffdc258d8d7 <|
  consChunk 288 0x800000000000000648a18b797ffffffffffffffb564ac9e87fffffffffffffeb28e7914e <|
  consChunk 288 0x80000000000000004171e25c7ffffffffffffffaa6ded65e7fffffffffffffda13739a9b <|
  consChunk 288 0x8000000000019f314ecd6469800000000002e52362db9df68000000000000007c31b0e02 <|
  consChunk 288 0x80000000000060653b99156480000000000072e6fdaaed07800000000000a48b4a44468e <|
  consChunk 288 0x800000000000616ce63da1fa8000000000007926173fe8938000000000005640827952e4 <|
  consChunk 288 0x800000000000573e6c8601e880000000000042e671c48b008000000000002a63417b3ca7 <|
  consChunk 288 0x800000000000013c7af294ad8000000000005f6464c7820e80000000000013d88ea465f5 <|
  consChunk 288 0x800000000000196175fa956280000000000004c8fd3bc3dd8000000000006f990dffc177 <|
  consChunk 288 0x8000000000005188f6e3ff0080000000000002d660586576800000000000332591010b22 <|
  consChunk 288 0x80000000000003963848b22e80000000000026e26efe099f8000000000000db39ca534b4 <|
  consChunk 288 0x800000000000005b530ca0cf8000000000001600bebb02888000000000001f2744080ecf <|
  0x80000000000044e401e2a1b6800000000000380caf417cc1800000000000000196ce519c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1126` pass. -/
theorem node1126_first : firstCheck 1126 node1126 = true := by
  cega

/-- The fields `13` to `24` of the node `1126` pass. -/
theorem node1126_second : fieldsCheck 13 12 1126 node1126 = true := by
  cega

/-- The stored value of the node `1127`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1127 : ℕ :=
  consChunk 288 0x80000000000000c3ac51a2c2800000000000031f9113c6b77ffffffffffffcad7aed401d <|
  consChunk 288 0x8000000000000063e223a83c7fffffffffffff343de4379a7fffffffffffff2ffcafe26e <|
  consChunk 288 0x7fffffffffffffc9b0b26ba8800000000000002b2cbb5fde7fffffffffffff7b67bcf1e8 <|
  consChunk 288 0x80000000000000284742cfaa7ffffffffffffff6e544739c800000000000005f1d10446b <|
  consChunk 288 0x8000000000000001870a0c7a7fffffffffffffe19d01967b800000000000003cc207504e <|
  consChunk 288 0x7fffffffffffffe6b5e754f1800000000000002f5559da767ffffffffffffffdc301b51c <|
  consChunk 288 0x80000000000000062523ee2c7ffffffffffffffb8a8e7fe97fffffffffffffebab37e124 <|
  consChunk 288 0x8000000000000000334eb3977ffffffffffffffabd2ee4617fffffffffffffdb08db5f22 <|
  consChunk 288 0x8000000000018f6dda5d872d800000000002c8d6e52a552180000000000000078d31707a <|
  consChunk 288 0x8000000000005cc7a46024f08000000000006e943df347018000000000009e3fdc77ae6b <|
  consChunk 288 0x8000000000005df7be98af4980000000000074d58420065a800000000000531d7aa76bd7 <|
  consChunk 288 0x800000000000546eaf5952ce800000000000409882c7cd5780000000000028dff2c6e421 <|
  consChunk 288 0x80000000000001326c3020b88000000000005bfa0dfc90e280000000000012db1c3d5c16 <|
  consChunk 288 0x80000000000018b397d35648800000000000048997933c808000000000006c1fe067264b <|
  consChunk 288 0x8000000000004ef8c2cecab680000000000002be7ab2f20b800000000000312ed0efc2cf <|
  consChunk 288 0x800000000000035c32bc58a880000000000025b50c03af5e8000000000000d5e2f78fe54 <|
  consChunk 288 0x800000000000005923ff475b800000000000151782c35d878000000000001e3340e2145f <|
  0x800000000000443d05501a0b800000000000373fc79717ad8000000000000001971d9068

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1127` pass. -/
theorem node1127_first : firstCheck 1127 node1127 = true := by
  cega

/-- The fields `13` to `24` of the node `1127` pass. -/
theorem node1127_second : fieldsCheck 13 12 1127 node1127 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
