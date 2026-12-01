/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0897
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7272` to `7279` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7272` to `7279`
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

* `node7272` to `node7279`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7272_first`, `_second` to `node7279_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7272`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7272 : ℕ :=
  consChunk 288 0x7fffffffffffa60ca2c64c247fffffffffff0f313a51693b800000000000bb257663ba62 <|
  consChunk 288 0x7fffffffffffd4ba52efd8ed8000000000004d2a14d2faac8000000000003977bb50f29f <|
  consChunk 288 0x800000000000261f6ef57a227fffffffffffec4364f0ee0e8000000000001ad4184dd8dc <|
  consChunk 288 0x7ffffffffffff77255cecd338000000000000e3e54ae7b187fffffffffffeea213908ad1 <|
  consChunk 288 0x8000000000000721ff003c378000000000000805d669251a7fffffffffffecef14b0e662 <|
  consChunk 288 0x8000000000000276d440bd1f7ffffffffffff51e06179f7b7ffffffffffffc081dc7113c <|
  consChunk 288 0x80000000000000874653f2dc7ffffffffffff59013dae6998000000000000417e31f6fb5 <|
  consChunk 288 0x800000000000066ce54a6d4080000000000005726a4766ec800000000000054cddf53bad <|
  consChunk 288 0x800000065db04751c49cc2ac80000003f1af12eb353924f3800000000000003913056633 <|
  consChunk 288 0x80000000c60c9075a9a5bdfb80000000c96945a9f170714580000001ce1891e676d35ded <|
  consChunk 288 0x800000000a20dae25237f3ff800000003547c779d21ffe7e8000000059da70f91e52f727 <|
  consChunk 288 0x800000000c87476ad9b8e98a80000000120255e5c4e052e3800000002e41e230462c93ac <|
  consChunk 288 0x80000000038ce08ea6666fb080000000090bde8653dbfe4580000000040c7b87f467e788 <|
  consChunk 288 0x8000000004c0e946edda94028000000000530bd6b1db3ba280000000041690c55fa16daf <|
  consChunk 288 0x8000000002a960a8c4e3fd2f8000000001945b56a9bbed8180000000010cdb5678bd6804 <|
  consChunk 288 0x80000000005a25f3cb3895298000000001f5b7807e36352680000000006fa3ed61ff6d33 <|
  consChunk 288 0x80000000000001974a5845c1800000000028e16d141ed77e80000000014be09ffc2df2ff <|
  0x80000000001204c2c86bd4678000000000120c5f444645cc8000000000000000e7114621

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7272` pass. -/
theorem node7272_first : firstCheck 7272 node7272 = true := by
  cega

/-- The fields `13` to `24` of the node `7272` pass. -/
theorem node7272_second : fieldsCheck 13 12 7272 node7272 = true := by
  cega

/-- The stored value of the node `7273`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7273 : ℕ :=
  consChunk 288 0x7fffffffffffa8c14e3d4c7b7fffffffffff16476453fe5d800000000000b61321a4a360 <|
  consChunk 288 0x7fffffffffffd5cbdc6d5c288000000000004ac08f8be521800000000000377db62ef02f <|
  consChunk 288 0x8000000000002501191a4da07fffffffffffecea0c42596f80000000000019b6b3773690 <|
  consChunk 288 0x7ffffffffffff7d7f99a42908000000000000d8d17ab21c37fffffffffffeef793e5fdeb <|
  consChunk 288 0x80000000000007083861101a80000000000007c12b2578477fffffffffffed5d7c281d55 <|
  consChunk 288 0x800000000000022b998beceb7ffffffffffff58999074a6b7ffffffffffffc2d3972cc1b <|
  consChunk 288 0x8000000000000051297f1b0c7ffffffffffff5cec75686eb80000000000004025f4b0f39 <|
  consChunk 288 0x800000000000062a9495b69980000000000005581f54fcaf800000000000052c710cff6b <|
  consChunk 288 0x8000000658ea7d7f07f66acc80000003ef1bb5d7524c4c2b8000000000000008b0bfab42 <|
  consChunk 288 0x80000000c5f16e3ba292ffe280000000c9c1607899c1100f80000001cfbf5e271657050f <|
  consChunk 288 0x800000000a13df440818dfed800000003538a5729a3cfc84800000005a40e7b7ade398cd <|
  consChunk 288 0x800000000c7151d1d091f52c8000000012193e1f32f19038800000002e5caec881a5a7b1 <|
  consChunk 288 0x80000000038db6f03997678b80000000091ba3a964eade1380000000040bcdb9d3e42e03 <|
  consChunk 288 0x8000000004badcf8b30de33980000000005335bb52dc3d0f80000000041c0ed9755cfba6 <|
  consChunk 288 0x8000000002b051535775b700800000000194d95bb5af797180000000010922a249ac5e97 <|
  consChunk 288 0x80000000005ab2a87ebcb2028000000001f748c9862a4d5c80000000006e10af4776de13 <|
  consChunk 288 0x800000000000018c2207c0e580000000002881430a3555a680000000014823d95677b39a <|
  0x80000000001209d17550926e80000000001214dc1c150f2b8000000000000000e28c4bd4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7273` pass. -/
theorem node7273_first : firstCheck 7273 node7273 = true := by
  cega

/-- The fields `13` to `24` of the node `7273` pass. -/
theorem node7273_second : fieldsCheck 13 12 7273 node7273 = true := by
  cega

/-- The stored value of the node `7274`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7274 : ℕ :=
  consChunk 288 0x7fffffffffffab6c2251e29a7fffffffffff1d3b78780519800000000000b11df02782fa <|
  consChunk 288 0x7fffffffffffd6db1ad86e1980000000000048621ad2d49a800000000000358d1dbd8c2a <|
  consChunk 288 0x80000000000023e5eab6d3237fffffffffffed8e08654a7280000000000018a123026992 <|
  consChunk 288 0x7ffffffffffff83c0454bb4a8000000000000ce1fdbc5b9b7fffffffffffef4c7ce2d6ae <|
  consChunk 288 0x80000000000006ef13eeb8c6800000000000077dc81263da7fffffffffffedccff14b12f <|
  consChunk 288 0x80000000000001e34bfe0d327ffffffffffff5f1c42d11b87ffffffffffffc52a2dffacc <|
  consChunk 288 0x800000000000001d7a4753e37ffffffffffff60f5005260380000000000003ed0ee7cdbb <|
  consChunk 288 0x80000000000005e998cc3f2d800000000000053bbcec835a800000000000050db7949ba3 <|
  consChunk 288 0x8000000653e5b2419213d6e580000003ec73fcb3d1ff9d4a7fffffffffffffd9a23a6600 <|
  consChunk 288 0x80000000c5cd0a889797cdc680000000ca1356aeab9874dc80000001d15ba04bbe079d1c <|
  consChunk 288 0x800000000a0699eded34fabe800000003527fae5bd8b2355800000005aa645a82aed71f3 <|
  consChunk 288 0x800000000c5b35924601a321800000001230888598a35a43800000002e7499ad587c2d6f <|
  consChunk 288 0x80000000038e6cc47701a01380000000092aaab6370ccaa180000000040ac95a9a886bcd <|
  consChunk 288 0x8000000004b4cfb77cc74b998000000000534c6a0e973707800000000421ce4a8a11656b <|
  consChunk 288 0x8000000002b6de5a3865113a80000000019558a9e73ad68980000000010561ce09938f37 <|
  consChunk 288 0x80000000005b237d1d9bca508000000001f9025011c7f31080000000006c7e2dd23690f0 <|
  consChunk 288 0x800000000000018149b63d888000000000282a66660828d780000000014451f044dd066e <|
  0x80000000001210083d69a8f08000000000121bf7dcd2c2d78000000000000000de1519dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7274` pass. -/
theorem node7274_first : firstCheck 7274 node7274 = true := by
  cega

/-- The fields `13` to `24` of the node `7274` pass. -/
theorem node7274_second : fieldsCheck 13 12 7274 node7274 = true := by
  cega

/-- The stored value of the node `7275`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7275 : ℕ :=
  consChunk 288 0x7fffffffffffae0c3331fa4a7fffffffffff240c54b5c950800000000000ac4637baad90 <|
  consChunk 288 0x7fffffffffffd7e797dfbb33800000000000460f34ace01180000000000033a6722b0da2 <|
  consChunk 288 0x80000000000022ce43716af77fffffffffffee2f2e5ecbb08000000000001793882e5090 <|
  consChunk 288 0x7ffffffffffff89e4b81f4668000000000000c3d0a67c7b27fffffffffffefa0aaf7869a <|
  consChunk 288 0x80000000000006d6886e25fc800000000000073bbfe1c0a97fffffffffffee3d57db2b71 <|
  consChunk 288 0x800000000000019dfc64390d7ffffffffffff6567fc0974c7ffffffffffffc7844505e04 <|
  consChunk 288 0x7fffffffffffffec3e40a2927ffffffffffff651732a4ca180000000000003d7fd64eb49 <|
  consChunk 288 0x80000000000005aa17bbd34b800000000000051d6b157ea080000000000004f095b58ae7 <|
  consChunk 288 0x800000064ea448849bb374e380000003e9b9487dfbfa83a77fffffffffffffac03c15c8c <|
  consChunk 288 0x80000000c59f9a684724eee480000000ca5f2ac39a48faed80000001d2ecc13a9985d9c3 <|
  consChunk 288 0x8000000009f90f441e55709f800000003515d7d6c208ec6b800000005b0a655a569453a1 <|
  consChunk 288 0x800000000c44fbff4ac7296d8000000012482e79cba8c753800000002e89a438812d8ba9 <|
  consChunk 288 0x80000000038f0204e62a24eb800000000938ecf3fa5a539b800000000409700e5023cb87 <|
  consChunk 288 0x8000000004aec51f38db1dfd800000000053501587260ef2800000000427cea3c97e9c90 <|
  consChunk 288 0x8000000002bd03078518ccc8800000000195d8a77437164a8000000001019b6c30964fc4 <|
  consChunk 288 0x80000000005b77927523939d8000000001fae4358000931880000000006aed0a3ba765bd <|
  consChunk 288 0x8000000000000176bf5ab10c800000000027dd9c7e83feea8000000001406e83f2c40faa <|
  0x80000000001214f3a3b71d6580000000001221be4605939a8000000000000000d9ac0af4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7275` pass. -/
theorem node7275_first : firstCheck 7275 node7275 = true := by
  cega

/-- The fields `13` to `24` of the node `7275` pass. -/
theorem node7275_second : fieldsCheck 13 12 7275 node7275 = true := by
  cega

/-- The stored value of the node `7276`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7276 : ℕ :=
  consChunk 288 0x7fffffffffffb0a0aed88eac7fffffffffff2ab901b0ea91800000000000a78c362449f7 <|
  consChunk 288 0x7fffffffffffd8f0e881c9e680000000000043c84a93310e80000000000031ca230b1930 <|
  consChunk 288 0x80000000000021ba79ed58297fffffffffffeecd580d2942800000000000168dfc046319 <|
  consChunk 288 0x7ffffffffffff8fea8ee06f68000000000000b9e3c4f58297fffffffffffeff3fe54e26c <|
  consChunk 288 0x80000000000006be8c6d57b880000000000006fb22e06aaf7fffffffffffeeae4486c1da <|
  consChunk 288 0x800000000000015bb7d9b4187ffffffffffff6b7c78ea00a7ffffffffffffc9e08ad76cd <|
  consChunk 288 0x7fffffffffffffbd78cc29ba7ffffffffffff694f798a4e180000000000003c334f11c05 <|
  consChunk 288 0x800000000000056c331e052b80000000000004fd51e2cd4580000000000004d4efaa83e7 <|
  consChunk 288 0x80000006492894b56f5e83be80000003e6ece657030fab247fffffffffffff7feef9fbc8 <|
  consChunk 288 0x80000000c5695155ecc7510b80000000caa4de8daf8b810580000001d47233cb61aa1ef4 <|
  consChunk 288 0x8000000009eb4377b2f6828d8000000035024ab82adfb5f7800000005b6d2291507c06b1 <|
  consChunk 288 0x800000000c2ead7f2780db1a800000001260290d43604f04800000002e9bd00eb2e8cd80 <|
  consChunk 288 0x80000000038f76c1b4ddc153800000000946641212661ef1800000000407c389b8ab857f <|
  consChunk 288 0x8000000004a8c084a02b96b680000000005341051a1e6b9a80000000042e0f202e1dda73 <|
  consChunk 288 0x8000000002c2bb04e44df76980000000019658c67c8ff1f58000000000fdd1d4253baf6f <|
  consChunk 288 0x80000000005bae3dd7f581878000000001fcee7146b630e18000000000695dd1e833a906 <|
  consChunk 288 0x800000000000016c80f4c6288000000000279b85baf4f34f80000000013c7d2bfd6db1ef <|
  0x800000000012189ed7317ac3800000000012263ad09664d38000000000000000d5517b5c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7276` pass. -/
theorem node7276_first : firstCheck 7276 node7276 = true := by
  cega

/-- The fields `13` to `24` of the node `7276` pass. -/
theorem node7276_second : fieldsCheck 13 12 7276 node7276 = true := by
  cega

/-- The stored value of the node `7277`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7277 : ℕ :=
  consChunk 288 0x7fffffffffffb328dd3d327e7fffffffffff3140b1bc3fc3800000000000a2f011322cc1 <|
  consChunk 288 0x7fffffffffffd9f6adb9ba0f800000000000418db90f2d6e8000000000002ff88edf75da <|
  consChunk 288 0x80000000000020aadb2afbcb7fffffffffffef68644dae5980000000000015908ec77e1c <|
  consChunk 288 0x7ffffffffffff95cfaf93ef08000000000000b058cd269f97ffffffffffff0465b9feafa <|
  consChunk 288 0x80000000000006a715d34dad80000000000006bbff1ed1557fffffffffffef1f875d6162 <|
  consChunk 288 0x800000000000011c878d85b27ffffffffffff7159b018d277ffffffffffffcc3db520e63 <|
  consChunk 288 0x7fffffffffffff912b6b99307ffffffffffff6d9a62c357280000000000003aebe91b359 <|
  consChunk 288 0x8000000000000530089ca3b480000000000004db99821c1480000000000004baa9b9e5bb <|
  consChunk 288 0x800000064374d3af889121d780000003e4100b6443002a947fffffffffffff557ab9b91b <|
  consChunk 288 0x80000000c52a5efb773acb0380000000cae471935710f22e80000001d5eb712ff378da8c <|
  consChunk 288 0x8000000009dd3a563a52b0d38000000034ed5ffc37431217800000005bce59168be37eb1 <|
  consChunk 288 0x800000000c18516f0904c5c680000000127870b09391882c800000002eab1e43f233889b <|
  consChunk 288 0x80000000038fcb1f44dec3c680000000095309e2e76d3fe7800000000405c57af9683e84 <|
  consChunk 288 0x8000000004a2c4e71ef63b8b8000000000531f9a222fb9648000000004348e9875100c8f <|
  consChunk 288 0x8000000002c8024811c26196800000000196d88373bf9d248000000000fa0721fd8fa552 <|
  consChunk 288 0x80000000005bc7111196a50d8000000001ff20ca415cb5ec800000000067d0fd3d019613 <|
  consChunk 288 0x80000000000001628c8cfd5e800000000027649da095cb42800000000138816f6c3ad339 <|
  0x8000000000121b14c4d0152f8000000000122978b1d79fba8000000000000000d133454c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7277` pass. -/
theorem node7277_first : firstCheck 7277 node7277 = true := by
  cega

/-- The fields `13` to `24` of the node `7277` pass. -/
theorem node7277_second : fieldsCheck 13 12 7277 node7277 = true := by
  cega

/-- The stored value of the node `7278`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7278 : ℕ :=
  consChunk 288 0x7fffffffffffb5a41ff80a7f7fffffffffff37a2bf5a51b58000000000009e71d74b126c <|
  consChunk 288 0x7fffffffffffdaf894b9d12a8000000000003f5fcbcce0e28000000000002e320320856b <|
  consChunk 288 0x8000000000001f9faa4859237ffffffffffff00036ffc7c9800000000000149b47c731b2 <|
  consChunk 288 0x7ffffffffffff9b924b7de8d8000000000000a72eff1292a7ffffffffffff097ac50fe45 <|
  consChunk 288 0x800000000000069019a014ee800000000000067e609692787fffffffffffef90e736c64a <|
  consChunk 288 0x80000000000000e070aeeb337ffffffffffff76ffd0fe3807ffffffffffffce9a7e9ec08 <|
  consChunk 288 0x7fffffffffffff67560073097ffffffffffff71f4a1f2725800000000000039aa237d6b1 <|
  consChunk 288 0x80000000000004f5b1e20d6b80000000000004b86a3971c280000000000004a1a83ece15 <|
  consChunk 288 0x800000063d8b27608891303c80000003e123d4a6ad40c5c27fffffffffffff2cbaf0ec89 <|
  consChunk 288 0x80000000c4e2ee606d6dc25980000000cb1de0c58edbcedd80000001d757f7d559babc28 <|
  consChunk 288 0x8000000009cef734814bcac18000000034d72224b02a23b9800000005c2de45b7a1adb43 <|
  consChunk 288 0x800000000c01ee3194c53c26800000001290fd19a47142b6800000002eb78f037f30e5e4 <|
  consChunk 288 0x80000000038fff54e7bf1df380000000095ed83ad7d30b9b800000000403778101636d4e <|
  consChunk 288 0x80000000049cd4ef45281004800000000052ec5271835bad80000000043b4b7e951558b5 <|
  consChunk 288 0x8000000002ccd50ac08ae22c8000000001975764e0392c248000000000f63d3c3dd98b43 <|
  consChunk 288 0x80000000005bc1df2af89ac78000000002017ad4b018a33580000000006646ed39eea0e2 <|
  consChunk 288 0x8000000000000158e034c944800000000027393c35b21bc58000000001347ebf4a64d16e <|
  0x8000000000121c601accc49f8000000000122b82deccb52d8000000000000000cd31ee97

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7278` pass. -/
theorem node7278_first : firstCheck 7278 node7278 = true := by
  cega

/-- The fields `13` to `24` of the node `7278` pass. -/
theorem node7278_second : fieldsCheck 13 12 7278 node7278 = true := by
  cega

/-- The stored value of the node `7279`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7279 : ℕ :=
  consChunk 288 0x7fffffffffffb811f125c59e7fffffffffff3ddeab08380c8000000000009a1180b59834 <|
  consChunk 288 0x7fffffffffffdbf6568b34308000000000003d3ebe4ea9208000000000002c76bcf30b92 <|
  consChunk 288 0x8000000000001e9920c36e597ffffffffffff094b8d82d4b80000000000013ae25bb404d <|
  consChunk 288 0x7ffffffffffffa130dd61e4a80000000000009e65489a73c7ffffffffffff0e7dea0675c <|
  consChunk 288 0x80000000000006798bee63e48000000000000642514c9b9b7ffffffffffff0022f822fa2 <|
  consChunk 288 0x80000000000000a7748dad547ffffffffffff7c6f4074d6a7ffffffffffffd0f5a6ffdca <|
  consChunk 288 0x7fffffffffffff3ff6eff01f7ffffffffffff765b12d1afe8000000000000386e6d35db9 <|
  consChunk 288 0x80000000000004bd44b88ce08000000000000493ec4b9c0a8000000000000489cfc74feb <|
  consChunk 288 0x80000006376d99659573957380000003de294ac629bcf2757fffffffffffff05c0af29f3 <|
  consChunk 288 0x80000000c493269e347a1b5980000000cb51279a8821afd180000001d8b74cb575bf2aa3 <|
  consChunk 288 0x8000000009c07cf745e93a5b8000000034bf9a498c5413f5800000005c8b9ff13a97674e <|
  consChunk 288 0x800000000beb89640d5757828000000012a9c5662b50abda800000002ec121c61e2e8279 <|
  consChunk 288 0x80000000039013ac8c56a05a800000000969c8f9545b1882800000000400db31d85da3bb <|
  consChunk 288 0x800000000496f2f99541371b800000000052a7c753ae68d180000000044243e7b78370e0 <|
  consChunk 288 0x8000000002d12fcfa44f7b87800000000197d4fc3f1ad1158000000000f275ddb42fd3d1 <|
  consChunk 288 0x80000000005b9ebccbc18a0f800000000203fbf5110f1434800000000064bfe8d37974e4 <|
  consChunk 288 0x800000000000014f7a06a68880000000002719981666c9048000000001307874c6a88d19 <|
  0x8000000000121c8b4b7fe0538000000000122c640f0a14f78000000000000000c93c6be0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7279` pass. -/
theorem node7279_first : firstCheck 7279 node7279 = true := by
  cega

/-- The fields `13` to `24` of the node `7279` pass. -/
theorem node7279_second : fieldsCheck 13 12 7279 node7279 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
