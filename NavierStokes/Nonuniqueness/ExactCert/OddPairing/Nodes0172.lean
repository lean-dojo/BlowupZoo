/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0160
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1376` to `1383` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1376` to `1383`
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

* `node1376` to `node1383`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1376_first`, `_second` to `node1383_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1376`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1376 : ℕ :=
  consChunk 288 0x8000000000000001b24509b780000000000000095d2928277ffffffffffffff7a8fcdf08 <|
  consChunk 288 0x800000000000000161a521de7ffffffffffffffe1c9cf03c7ffffffffffffffd650c8710 <|
  consChunk 288 0x7fffffffffffffff34013a528000000000000000bf73e2047ffffffffffffffeea99ed6a <|
  consChunk 288 0x800000000000000061418ff37fffffffffffffff98c2bd918000000000000000c339b4bf <|
  consChunk 288 0x7fffffffffffffffb0e4a4b17fffffffffffffffb3fe5c8c8000000000000000600a08ce <|
  consChunk 288 0x7fffffffffffffffe8cdf43f80000000000000005922409e80000000000000000018b2fb <|
  consChunk 288 0x7ffffffffffffffff45976d580000000000000003521c8117fffffffffffffffd1a88672 <|
  consChunk 288 0x7fffffffffffffffd856114c7ffffffffffffffff3aed1e17fffffffffffffffc7789fd6 <|
  consChunk 288 0x800000000000000052d1e7418000000000000000487af1417ffffffffffffffffeb5e640 <|
  consChunk 288 0x8000000000000000378f58a980000000000000004030b9e680000000000000004f205c90 <|
  consChunk 288 0x800000000000000004c44c12800000000000000027dd49da800000000000000031d0d6fc <|
  consChunk 288 0x80000000000000001175f9f980000000000000001a5e9aea8000000000000000218a9924 <|
  consChunk 288 0x80000000000000000008587580000000000000000cbbef63800000000000000006b54ce1 <|
  consChunk 288 0x800000000000000002c96ccb800000000000000001e06dcc80000000000000000945ca66 <|
  consChunk 288 0x80000000000000000471626e80000000000000000007f0a38000000000000000052e3824 <|
  consChunk 288 0x8000000000000000018908008000000000000000014880c9800000000000000001747a58 <|
  consChunk 288 0x8000000000000000f841d340800000000000000000fdc34380000000000000000054ae24 <|
  0x8000000000000103e2e2646180000000000004c2c6e6f3c88000000000000001a7936daf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1376` pass. -/
theorem node1376_first : firstCheck 1376 node1376 = true := by
  cega

/-- The fields `13` to `24` of the node `1376` pass. -/
theorem node1376_second : fieldsCheck 13 12 1376 node1376 = true := by
  cega

/-- The stored value of the node `1377`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1377 : ℕ :=
  consChunk 288 0x8000000000000001ac6046a4800000000000000939c84e347ffffffffffffff7c8757f4f <|
  consChunk 288 0x80000000000000015cd517be7ffffffffffffffe2358c3c57ffffffffffffffd6e8118db <|
  consChunk 288 0x7fffffffffffffff36a672258000000000000000bcbb50b37ffffffffffffffeee530c3c <|
  consChunk 288 0x80000000000000005ffba6697fffffffffffffff9a02e9988000000000000000c0a8d769 <|
  consChunk 288 0x7fffffffffffffffb1dcf7b87fffffffffffffffb525954380000000000000005ed9a793 <|
  consChunk 288 0x7fffffffffffffffe8fce72f800000000000000057e9e8b67ffffffffffffffffffe350b <|
  consChunk 288 0x7ffffffffffffffff49d59008000000000000000347b75187fffffffffffffffd25d4840 <|
  consChunk 288 0x7fffffffffffffffd8e5529a7ffffffffffffffff3f53e887fffffffffffffffc83d7ea3 <|
  consChunk 288 0x800000000000000030fb1a0880000000000000002b4bbd7f7ffffffffffffffffea7fd90 <|
  consChunk 288 0x80000000000000002012fa328000000000000000251f851580000000000000002e4a3bec <|
  consChunk 288 0x8000000000000000029a291280000000000000001700325080000000000000001c7bb91f <|
  consChunk 288 0x800000000000000009b2247c80000000000000000e7acdc380000000000000001249c876 <|
  consChunk 288 0x8000000000000000000a6d0980000000000000000707291d800000000000000003a17fa8 <|
  consChunk 288 0x80000000000000000198acb9800000000000000000f64f3e800000000000000005223e15 <|
  consChunk 288 0x80000000000000000283bf238000000000000000000cabeb800000000000000002c0c46a <|
  consChunk 288 0x800000000000000000d120e3800000000000000000c396d1800000000000000000bd4493 <|
  consChunk 288 0x8000000000000000f487160f800000000000000000800c1d8000000000000000003e48f0 <|
  0x80000000000000f855852a4680000000000004b9892c6fbe8000000000000001a78aaef6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1377` pass. -/
theorem node1377_first : firstCheck 1377 node1377 = true := by
  cega

/-- The fields `13` to `24` of the node `1377` pass. -/
theorem node1377_second : fieldsCheck 13 12 1377 node1377 = true := by
  cega

/-- The stored value of the node `1378`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1378 : ℕ :=
  consChunk 288 0x8000000000000001a6ec6f4180000000000000091750884b7ffffffffffffff7e71bed0f <|
  consChunk 288 0x8000000000000001585f1a9a7ffffffffffffffe29aece3a7ffffffffffffffd777ef498 <|
  consChunk 288 0x7fffffffffffffff3906440d8000000000000000ba23ff167ffffffffffffffef1be5c23 <|
  consChunk 288 0x80000000000000005ed4d9657fffffffffffffff9b14114b8000000000000000be565c50 <|
  consChunk 288 0x7fffffffffffffffb2b2be4a7fffffffffffffffb6499cc880000000000000005dd210f1 <|
  consChunk 288 0x7fffffffffffffffe914002e800000000000000056c745e07fffffffffffffffffd64792 <|
  consChunk 288 0x7ffffffffffffffff4ec6d35800000000000000033ecc7047fffffffffffffffd310691f <|
  consChunk 288 0x7fffffffffffffffd96cedce7ffffffffffffffff446fa717fffffffffffffffc8f3dbf6 <|
  consChunk 288 0x80000000000000003abf689a8000000000000000367be3bd7ffffffffffffffffe901150 <|
  consChunk 288 0x80000000000000001eb0a69b8000000000000000267a14958000000000000000348c6b20 <|
  consChunk 288 0x800000000000000001f79b93800000000000000012b8ab7b800000000000000018eebe1a <|
  consChunk 288 0x80000000000000000644cb61800000000000000009b6b1c780000000000000000d0f130c <|
  consChunk 288 0x8000000000000000002e46458000000000000000044dffe38000000000000000022b9fba <|
  consChunk 288 0x80000000000000000186f1d88000000000000000003e50e4800000000000000003483836 <|
  consChunk 288 0x800000000000000001aec3278000000000000000004020168000000000000000013da66e <|
  consChunk 288 0x8000000000000000003e3f7e800000000000000000f46146800000000000000000272738 <|
  consChunk 288 0x8000000000000000f0db2e368000000000000000001bc9d38000000000000000008a47de <|
  0x80000000000000fc2cf681e780000000000004b059a2c3df8000000000000001a783dee9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1378` pass. -/
theorem node1378_first : firstCheck 1378 node1378 = true := by
  cega

/-- The fields `13` to `24` of the node `1378` pass. -/
theorem node1378_second : fieldsCheck 13 12 1378 node1378 = true := by
  cega

/-- The stored value of the node `1379`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1379 : ℕ :=
  consChunk 288 0x8000000000000001a1b07db28000000000000008f585fbf37ffffffffffffff805283c15 <|
  consChunk 288 0x80000000000000015415f9f97ffffffffffffffe2fceedc67ffffffffffffffd8039a6cb <|
  consChunk 288 0x7fffffffffffffff3b465edc8000000000000000b79fb2327ffffffffffffffef503f1fd <|
  consChunk 288 0x80000000000000005dbc5ae07fffffffffffffff9c11177a8000000000000000bc211f64 <|
  consChunk 288 0x7fffffffffffffffb3798eda7fffffffffffffffb7698f8f80000000000000005cdc67a4 <|
  consChunk 288 0x7fffffffffffffffe9220089800000000000000055af96a77fffffffffffffffffa9e9ae <|
  consChunk 288 0x7ffffffffffffffff53ec27b8000000000000000336862147fffffffffffffffd3c11fcf <|
  consChunk 288 0x7fffffffffffffffd9f03f557ffffffffffffffff49c0e697fffffffffffffffc9a2fdac <|
  consChunk 288 0x8000000000000000688b71348000000000000000614456367ffffffffffffffffe74b0fa <|
  consChunk 288 0x800000000000000034e0c35b80000000000000004379a6f480000000000000005d2e5bf4 <|
  consChunk 288 0x8000000000000000036430d380000000000000001ece8c1480000000000000002a5e2660 <|
  consChunk 288 0x80000000000000000a150c99800000000000000010186c07800000000000000016402fda <|
  consChunk 288 0x8000000000000000005696a1800000000000000006dcabde8000000000000000038cfa39 <|
  consChunk 288 0x800000000000000002a69c0a800000000000000000506a13800000000000000005488a85 <|
  consChunk 288 0x800000000000000002a80f73800000000000000000784ed8800000000000000001e6ff56 <|
  consChunk 288 0x8000000000000000004a515c800000000000000001b4ad038000000000000000002de4eb <|
  consChunk 288 0x8000000000000000ed3ddc8680000000000000000023718a800000000000000000fb65a8 <|
  0x80000000000000fdc16003ef80000000000004a730f9dc8f8000000000000001a7818fe1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1379` pass. -/
theorem node1379_first : firstCheck 1379 node1379 = true := by
  cega

/-- The fields `13` to `24` of the node `1379` pass. -/
theorem node1379_second : fieldsCheck 13 12 1379 node1379 = true := by
  cega

/-- The stored value of the node `1380`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1380 : ℕ :=
  consChunk 288 0x80000000000000019c6da4528000000000000008d426a48f7ffffffffffffff822d7ea6a <|
  consChunk 288 0x80000000000000014fc7eff17ffffffffffffffe35eddb717ffffffffffffffd88ea11f2 <|
  consChunk 288 0x7fffffffffffffff3d9030168000000000000000b51eb3877ffffffffffffffef84ff755 <|
  consChunk 288 0x80000000000000005c9fbc717fffffffffffffff9d178a4f8000000000000000b9e499b1 <|
  consChunk 288 0x7fffffffffffffffb446f5737fffffffffffffffb88477df80000000000000005bdf76e9 <|
  consChunk 288 0x7fffffffffffffffe93721b18000000000000000549703687fffffffffffffffff82f0cc <|
  consChunk 288 0x7ffffffffffffffff58ba9d2800000000000000032df8d0b7fffffffffffffffd46e94e1 <|
  consChunk 288 0x7fffffffffffffffda7304487ffffffffffffffff4ebbe1a7fffffffffffffffca52e83e <|
  consChunk 288 0x8000000000000000951cebd8800000000000000088d753e87ffffffffffffffffe5d0fc8 <|
  consChunk 288 0x800000000000000050a8068d8000000000000000648dd69c80000000000000008724b42e <|
  consChunk 288 0x800000000000000005b5c988800000000000000031840a83800000000000000042ac397e <|
  consChunk 288 0x8000000000000000120ff30380000000000000001c74a86e80000000000000002661e4eb <|
  consChunk 288 0x800000000000000000627bff80000000000000000ca3aa6e800000000000000006a75261 <|
  consChunk 288 0x8000000000000000040e30b68000000000000000011e167f80000000000000000985f828 <|
  consChunk 288 0x800000000000000004a757a3800000000000000000876a4f80000000000000000434264e <|
  consChunk 288 0x800000000000000000ec2df2800000000000000002680b65800000000000000000cc155a <|
  consChunk 288 0x8000000000000000e9aee30280000000000000000090a3c480000000000000000135b806 <|
  0x80000000000000fd383914c4800000000000049e0ba7ec948000000000000001a785143f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1380` pass. -/
theorem node1380_first : firstCheck 1380 node1380 = true := by
  cega

/-- The fields `13` to `24` of the node `1380` pass. -/
theorem node1380_second : fieldsCheck 13 12 1380 node1380 = true := by
  cega

/-- The stored value of the node `1381`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1381 : ℕ :=
  consChunk 288 0x800000000000000196ecd7b08000000000000008b2f827207ffffffffffffff84060fbe4 <|
  consChunk 288 0x80000000000000014b495b9a7ffffffffffffffe3c39d3c17ffffffffffffffd91c2394f <|
  consChunk 288 0x7fffffffffffffff4007f1878000000000000000b29330007ffffffffffffffefbc92372 <|
  consChunk 288 0x80000000000000005b6ee9c67fffffffffffffff9e413f0f8000000000000000b780c490 <|
  consChunk 288 0x7fffffffffffffffb52dcaf17fffffffffffffffb999872380000000000000005ac52601 <|
  consChunk 288 0x7fffffffffffffffe961911d800000000000000053732b797fffffffffffffffff69e69f <|
  consChunk 288 0x7ffffffffffffffff5cb99048000000000000000324560777fffffffffffffffd51813dd <|
  consChunk 288 0x7fffffffffffffffdaf88ca47ffffffffffffffff52e6de67fffffffffffffffcb0aa44d <|
  consChunk 288 0x80000000000000009be9bd1d80000000000000008cc6322c7ffffffffffffffffe4f74dc <|
  consChunk 288 0x80000000000000005b411a9480000000000000006e96729e80000000000000009007bacf <|
  consChunk 288 0x8000000000000000070464d480000000000000003b8508c480000000000000004debcc83 <|
  consChunk 288 0x800000000000000017a9fc94800000000000000024a67df580000000000000003034a11b <|
  consChunk 288 0x800000000000000000485324800000000000000010e5c8cd800000000000000008ee8f40 <|
  consChunk 288 0x80000000000000000496d055800000000000000001fe4d3780000000000000000c862451 <|
  consChunk 288 0x8000000000000000060980da80000000000000000061314c800000000000000006414b1f <|
  consChunk 288 0x8000000000000000019f0bd08000000000000000027b74a68000000000000000017fac82 <|
  consChunk 288 0x8000000000000000e62e04d6800000000000000001097fd9800000000000000001099d8f <|
  0x800000000000011b1ba2aa828000000000000494ecdbebd38000000000000001a78dacae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1381` pass. -/
theorem node1381_first : firstCheck 1381 node1381 = true := by
  cega

/-- The fields `13` to `24` of the node `1381` pass. -/
theorem node1381_second : fieldsCheck 13 12 1381 node1381 = true := by
  cega

/-- The stored value of the node `1382`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1382 : ℕ :=
  consChunk 288 0x8000000000000001910a7f1d800000000000000891d3d2d57ffffffffffffff85de6dbcf <|
  consChunk 288 0x8000000000000001467e04887ffffffffffffffe42d0cb287ffffffffffffffd9ae2af5e <|
  consChunk 288 0x7fffffffffffffff42c4f3f58000000000000000aff423837ffffffffffffffeff8880e0 <|
  consChunk 288 0x80000000000000005a1f940c7fffffffffffffff9f9ed0c48000000000000000b4e0ea15 <|
  consChunk 288 0x7fffffffffffffffb63a30e67fffffffffffffffbaa845fa8000000000000000597f2dd3 <|
  consChunk 288 0x7fffffffffffffffe9aa68f88000000000000000523d58f77fffffffffffffffff6435d0 <|
  consChunk 288 0x7ffffffffffffffff5f9c7f78000000000000000319186d87fffffffffffffffd5bd3422 <|
  consChunk 288 0x7fffffffffffffffdb8307b37ffffffffffffffff55f441a7fffffffffffffffcbcec050 <|
  consChunk 288 0x80000000000000007710f5168000000000000000699314ed7ffffffffffffffffe4fe38d <|
  consChunk 288 0x80000000000000004bc82ae380000000000000005920865480000000000000007045e6fe <|
  consChunk 288 0x8000000000000000063ac061800000000000000034796f48800000000000000042b7ee98 <|
  consChunk 288 0x8000000000000000163e49a4800000000000000021e3084780000000000000002b947217 <|
  consChunk 288 0x8000000000000000001d89488000000000000000101c05b28000000000000000088021bc <|
  consChunk 288 0x800000000000000003ce00f18000000000000000023876f680000000000000000bcc6372 <|
  consChunk 288 0x800000000000000005a88f3480000000000000000024dee48000000000000000065ce60c <|
  consChunk 288 0x800000000000000001cf9e02800000000000000001ddbc25800000000000000001b4e8dd <|
  consChunk 288 0x8000000000000000e2bb064e8000000000000000012a8f058000000000000000009aa197 <|
  0x80000000000001265df2f0d2800000000000048be0fc481a8000000000000001a796804e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1382` pass. -/
theorem node1382_first : firstCheck 1382 node1382 = true := by
  cega

/-- The fields `13` to `24` of the node `1382` pass. -/
theorem node1382_second : fieldsCheck 13 12 1382 node1382 = true := by
  cega

/-- The stored value of the node `1383`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1383 : ℕ :=
  consChunk 288 0x80000000000000018abdcbef800000000000000870ae3d007ffffffffffffff87b736534 <|
  consChunk 288 0x8000000000000001415eec547ffffffffffffffe49ba46697ffffffffffffffda453eac8 <|
  consChunk 288 0x7fffffffffffffff45ccccb18000000000000000ad3f312a7fffffffffffffff039441d0 <|
  consChunk 288 0x800000000000000058af53207fffffffffffffffa1342f168000000000000000b1ffed9d <|
  consChunk 288 0x7fffffffffffffffb76f0ded7fffffffffffffffbbb0b0bb8000000000000000580a0ed3 <|
  consChunk 288 0x7fffffffffffffffea13cb54800000000000000050f3e2a67fffffffffffffffff73092b <|
  consChunk 288 0x7ffffffffffffffff615303d800000000000000030c1f71f7fffffffffffffffd65df0d5 <|
  consChunk 288 0x7fffffffffffffffdc1311037ffffffffffffffff57d2c597fffffffffffffffcca0600d <|
  consChunk 288 0x8000000000000000444a5acc80000000000000003ba806747ffffffffffffffffe5f4557 <|
  consChunk 288 0x80000000000000002e976c4880000000000000003569431b800000000000000041740e1a <|
  consChunk 288 0x800000000000000003fae3f9800000000000000021e9241c800000000000000029f79c67 <|
  consChunk 288 0x80000000000000000ee2133f80000000000000001652443280000000000000001c2e79cb <|
  consChunk 288 0x8000000000000000000511a480000000000000000add4fa1800000000000000005b05d4e <|
  consChunk 288 0x8000000000000000025472968000000000000000019c1b4f800000000000000007e63850 <|
  consChunk 288 0x800000000000000003cdf0bf800000000000000000039ceb8000000000000000046c547c <|
  consChunk 288 0x800000000000000001551e5e8000000000000000010e1e018000000000000000013fb473 <|
  consChunk 288 0x8000000000000000df55acd2800000000000000000d87a79800000000000000000428f54 <|
  0x80000000000000fbdbf1b05d80000000000004830410b0a58000000000000001a7953651

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1383` pass. -/
theorem node1383_first : firstCheck 1383 node1383 = true := by
  cega

/-- The fields `13` to `24` of the node `1383` pass. -/
theorem node1383_second : fieldsCheck 13 12 1383 node1383 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
