/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0852
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6912` to `6919` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6912` to `6919`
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

* `node6912` to `node6919`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6912_first`, `_second` to `node6919_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6912`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6912 : ℕ :=
  consChunk 288 0x7ffffffffffffd8d8cdf69e57ffffffffffff9079c8b6afd80000000000000d29bba21dd <|
  consChunk 288 0x7ffffffffffffde98157f5aa800000000000015afe196e0680000000000003461182ecb9 <|
  consChunk 288 0x80000000000001163fd8ceea7ffffffffffffee09f0cbe6d80000000000000adbc05616e <|
  consChunk 288 0x7fffffffffffff3850aaa1fd800000000000007184b0d59a7fffffffffffff5677dcf904 <|
  consChunk 288 0x800000000000006e55081722800000000000006413b89c587fffffffffffffdf6e707ca1 <|
  consChunk 288 0x7ffffffffffffff23e6291957fffffffffffff9bf1de06ec8000000000000032bc1003d0 <|
  consChunk 288 0x7fffffffffffffee303848b77fffffffffffffbcd93815ca800000000000003ed5db066f <|
  consChunk 288 0x800000000000002c4c08a72b800000000000002be93b957e80000000000000399c6f3c42 <|
  consChunk 288 0x800000000ea00b2619d913fb800000000286eff8eb5a5a758000000000000018c246f8e5 <|
  consChunk 288 0x80000000019040cf39b8f4a4800000000296715714cebb4d80000000044a0ff79acb77af <|
  consChunk 288 0x80000000001f6801f238ce25800000000093baf0864e8613800000000106eb0dbe8770a6 <|
  consChunk 288 0x8000000000203a41aee3295e80000000003a79f63401a7f980000000005ee0be90cece6d <|
  consChunk 288 0x800000000008debccd7643ef80000000001809227fbf076c80000000000a945fc975a619 <|
  consChunk 288 0x80000000000be1fec6e09b8e800000000001fd5a7403f57d80000000000c249146048cda <|
  consChunk 288 0x800000000003d0b496fafbb88000000000049ef5c2e2dd6f8000000000041b1270026575 <|
  consChunk 288 0x800000000000fef41b71c4d2800000000006e93f6b2480038000000000012547dfdefbaf <|
  consChunk 288 0x8000000000000069cc0c1f788000000000013558946c222680000000000225a439b7ceb7 <|
  0x80000000000198048b1e5b168000000000013bc3359c74c080000000000000006154f8d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6912` pass. -/
theorem node6912_first : firstCheck 6912 node6912 = true := by
  cega

/-- The fields `13` to `24` of the node `6912` pass. -/
theorem node6912_second : fieldsCheck 13 12 6912 node6912 = true := by
  cega

/-- The stored value of the node `6913`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6913 : ℕ :=
  consChunk 288 0x7ffffffffffffd901096873f7ffffffffffff8fdbeaec10780000000000000cd2f9217a7 <|
  consChunk 288 0x7ffffffffffffde61ef1495c80000000000001591f7b67fb800000000000034bf08c1486 <|
  consChunk 288 0x8000000000000116ffb276777ffffffffffffedd2dd7d8b480000000000000ac5ac9930a <|
  consChunk 288 0x7fffffffffffff3479d8e9488000000000000070124101b87fffffffffffff55a64e22ce <|
  consChunk 288 0x800000000000006de054b05a800000000000006510161ebe7fffffffffffffe038ee56af <|
  consChunk 288 0x7ffffffffffffff1b459ea0f7fffffffffffff9ad515244e80000000000000348309d00f <|
  consChunk 288 0x7fffffffffffffecc3a7f4b87fffffffffffffbd609c0f44800000000000003f82fa25e1 <|
  consChunk 288 0x800000000000002bf1e9a201800000000000002d1fec00e9800000000000003a4e164b4b <|
  consChunk 288 0x800000000eda489ad9d9c24e8000000002967c51e9cdc29f80000000000000195ee62aed <|
  consChunk 288 0x800000000197f990290ca81e8000000002a00c7d1591516c80000000045eed5a31742214 <|
  consChunk 288 0x80000000001fc37151430141800000000096ac339d3d9ee280000000010aae0257772d31 <|
  consChunk 288 0x800000000020ba8593219f5b80000000003b9859889465ab8000000000604875936e1fce <|
  consChunk 288 0x800000000009025db948c1e48000000000188e84ca4f5efd80000000000ac1df17c42423 <|
  consChunk 288 0x80000000000c19da3662bfda8000000000020d065a7ae5f580000000000c47f8363250d8 <|
  consChunk 288 0x800000000003da2bdf8b452a800000000004b0e956ced7a7800000000004326dd8536bb4 <|
  consChunk 288 0x80000000000107733c370fc18000000000070b7e372bdda28000000000013113b4bf97d9 <|
  consChunk 288 0x800000000000006c753d3f0d8000000000013e6e3f1c755e8000000000022b910c21455a <|
  0x8000000000019a307af8ec648000000000013f5307193cbc800000000000000062b4ab72

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6913` pass. -/
theorem node6913_first : firstCheck 6913 node6913 = true := by
  cega

/-- The fields `13` to `24` of the node `6913` pass. -/
theorem node6913_second : fieldsCheck 13 12 6913 node6913 = true := by
  cega

/-- The stored value of the node `6914`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6914 : ℕ :=
  consChunk 288 0x7ffffffffffffd930d70d7767ffffffffffff8f45d8916ef80000000000000c750ca034e <|
  consChunk 288 0x7ffffffffffffde2dc711bd58000000000000156f6b880df8000000000000351a5e7aeb5 <|
  consChunk 288 0x8000000000000117a1a7070b7ffffffffffffed9ba833b7080000000000000aacf0d43ed <|
  consChunk 288 0x7fffffffffffff3090aca4c9800000000000006e7dc611287fffffffffffff54e2ebd1a5 <|
  consChunk 288 0x800000000000006d55d714ab80000000000000660adc2c927fffffffffffffe111702347 <|
  consChunk 288 0x7ffffffffffffff1266eb4e47fffffffffffff99b926f3b080000000000000365815a8eb <|
  consChunk 288 0x7fffffffffffffeb479a46587fffffffffffffbdf921ce25800000000000004030b519ab <|
  consChunk 288 0x800000000000002b8d0600e6800000000000002e5fb30408800000000000003b00840a76 <|
  consChunk 288 0x800000000f15c211f6546f648000000002a67d3e5b10b5478000000000000019ff5875cb <|
  consChunk 288 0x80000000019fe4c321176f4d8000000002a9d68e4be79e4a8000000004745385238e9f5a <|
  consChunk 288 0x8000000000201fcbdd614e4f800000000099b0711cf3b8c180000000010e835f265415ed <|
  consChunk 288 0x8000000000213e2ec3f26b0f80000000003cbd4f930be29c800000000061b7a5169449f9 <|
  consChunk 288 0x80000000000926b3efe77d2f8000000000191736d7b1e35080000000000aeffcebe35a4e <|
  consChunk 288 0x80000000000c52d9147185a28000000000021d3429e500fd80000000000c6c40e0dfde81 <|
  consChunk 288 0x800000000003e3f5b208f756800000000004c3347ef6d2de8000000000044a50bf63e789 <|
  consChunk 288 0x800000000001103ad8ca3ad18000000000072e736bd2f1938000000000013d680bc60df3 <|
  consChunk 288 0x800000000000006f3241570080000000000147c67871b56080000000000231ad8d8ff487 <|
  0x8000000000019c6340bf5e9380000000000142f35cf2a9ab8000000000000000641ae1a7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6914` pass. -/
theorem node6914_first : firstCheck 6914 node6914 = true := by
  cega

/-- The fields `13` to `24` of the node `6914` pass. -/
theorem node6914_second : fieldsCheck 13 12 6914 node6914 = true := by
  cega

/-- The stored value of the node `6915`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6915 : ℕ :=
  consChunk 288 0x7ffffffffffffd96887b5e9a7ffffffffffff8eb80a27e4a80000000000000c0fae541ff <|
  consChunk 288 0x7ffffffffffffddfbb3bee2480000000000001548112708380000000000003572f5cf492 <|
  consChunk 288 0x800000000000011824bb1a8e7ffffffffffffed64541c0d580000000000000a9179cb5bf <|
  consChunk 288 0x7fffffffffffff2c947d1d84800000000000006cc6359e847fffffffffffff542de23db2 <|
  consChunk 288 0x800000000000006cb4dc20a5800000000000006703be38957fffffffffffffe1f80be469 <|
  consChunk 288 0x7ffffffffffffff094e0774c7fffffffffffff989e1a5c4180000000000000383bd512b9 <|
  consChunk 288 0x7fffffffffffffe9bb4b60867fffffffffffffbea35a45188000000000000040def1420d <|
  consChunk 288 0x800000000000002b1ce6b3c2800000000000002fa8a45f49800000000000003bb3ccd507 <|
  consChunk 288 0x800000000f5285f9fb4939238000000002b6f835baaf4a51800000000000001aa3d7d8c6 <|
  consChunk 288 0x8000000001a80556e294b4688000000002b3d2a8683863e180000000048a4993ebd7458f <|
  consChunk 288 0x8000000000207d2aedc0edd480000000009cc8ea5ec349338000000001126ca7d1b8f90f <|
  consChunk 288 0x800000000021c58fbc9f40f380000000003de96129d84a6b8000000000632f05eec02ce1 <|
  consChunk 288 0x8000000000094bc38b03fb1e800000000019a3761d2c1f7780000000000b1ec959f63445 <|
  consChunk 288 0x80000000000c8d0f681ef9168000000000022de6f1f5c0da80000000000c918c335e5fb0 <|
  consChunk 288 0x800000000003ee1fcd2e6e84800000000004d5d8eada20f780000000000462c7002a43a8 <|
  consChunk 288 0x800000000001194c4d7b4bd38000000000075229bdbe55e88000000000014a4a358780ac <|
  consChunk 288 0x800000000000007203c1d83680000000000151624ed3288480000000000237fe486e4121 <|
  0x8000000000019e9cdebd341480000000000146a46b9bb2c080000000000000006587c21d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6915` pass. -/
theorem node6915_first : firstCheck 6915 node6915 = true := by
  cega

/-- The fields `13` to `24` of the node `6915` pass. -/
theorem node6915_second : fieldsCheck 13 12 6915 node6915 = true := by
  cega

/-- The stored value of the node `6916`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6916 : ℕ :=
  consChunk 288 0x7ffffffffffffd9a86e4f4517ffffffffffff8e32fcb3d5e80000000000000ba2947f921 <|
  consChunk 288 0x7ffffffffffffddcbcb5a00c8000000000000151bbc1ce73800000000000035c8aaa3593 <|
  consChunk 288 0x800000000000011887f884437ffffffffffffed2ce41767b80000000000000a733482bbe <|
  consChunk 288 0x7fffffffffffff288496bee2800000000000006aea88e9f57fffffffffffff538752613d <|
  consChunk 288 0x800000000000006bfcb2fb948000000000000067fa69f4c47fffffffffffffe2ecce3416 <|
  consChunk 288 0x7fffffffffffffeffff8fac67fffffffffffff9783f25ad4800000000000003a2ef35528 <|
  consChunk 288 0x7fffffffffffffe81decc6687fffffffffffffbf5fd68c9280000000000000418d903568 <|
  consChunk 288 0x800000000000002aa10f8fa08000000000000030faced7d5800000000000003c680968ae <|
  consChunk 288 0x800000000f90a388bbfe5dcf8000000002c7f2e3716d8680800000000000001b4ca30542 <|
  consChunk 288 0x8000000001b05e61b11979ec8000000002be0416ec9493c08000000004a0d6fa7f67af03 <|
  consChunk 288 0x800000000020dba9c8abe25c80000000009ff6f2b92639808000000001166b7666212511 <|
  consChunk 288 0x80000000002250ff5fff089780000000003f1d1f52b3d78b800000000064af5b9c11dab0 <|
  consChunk 288 0x8000000000097190c38fde9780000000001a3383888c5efe80000000000b4e559e3b3af6 <|
  consChunk 288 0x80000000000cc8926ad1fc738000000000023f21de68c93180000000000cb7fd0e3feea9 <|
  consChunk 288 0x800000000003f8b8c5ff25f9800000000004e8d852c57cf78000000000047bdd1ec3cc40 <|
  consChunk 288 0x80000000000122a8e933457580000000000776ac7dc0234980000000000157bfb380f63f <|
  consChunk 288 0x8000000000000074ea6e9f288000000000015b42b8f1ff3e8000000000023e8805e582d2 <|
  0x800000000001a0ddb27597748000000000014a6703250401800000000000000066fb748c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6916` pass. -/
theorem node6916_first : firstCheck 6916 node6916 = true := by
  cega

/-- The fields `13` to `24` of the node `6916` pass. -/
theorem node6916_second : fieldsCheck 13 12 6916 node6916 = true := by
  cega

/-- The stored value of the node `6917`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6917 : ℕ :=
  consChunk 288 0x7ffffffffffffd9f0e4ae9707ffffffffffff8db736e1f7280000000000000b2d6eeb71f <|
  consChunk 288 0x7ffffffffffffdd9e27da03b800000000000014ea3b645a88000000000000361b53f762a <|
  consChunk 288 0x8000000000000118ca3c42617ffffffffffffecf55be022180000000000000a520aea270 <|
  consChunk 288 0x7fffffffffffff246050463b8000000000000068e998aa447fffffffffffff52ef7d737e <|
  consChunk 288 0x800000000000006b2c92ce348000000000000068ee8887bc7fffffffffffffe3efd85fca <|
  consChunk 288 0x7fffffffffffffef67f90f857fffffffffffff966abc1a21800000000000003c321a4601 <|
  consChunk 288 0x7fffffffffffffe66eaf3ed77fffffffffffffc02f39bf5a80000000000000423c70ef50 <|
  consChunk 288 0x800000000000002a18fb152c80000000000000325646b8e3800000000000003d1d4d1efa <|
  consChunk 288 0x800000000fd029c3f5c0ce248000000002d972e4fee71f1d800000000000001bf9f4a723 <|
  consChunk 288 0x8000000001b8f2dd8f3810978000000002c86df2f535ddc68000000004b802ff11b8f60d <|
  consChunk 288 0x8000000000213b60eb170ef28000000000a33bcc02d8962080000000011a8146a584991d <|
  consChunk 288 0x800000000022e0ceed3897898000000000405910464a0ecd800000000066395a29064caf <|
  consChunk 288 0x800000000009982029b5201880000000001ac79b95528cd880000000000b7eb0b0bcea80 <|
  consChunk 288 0x80000000000d0575ba8f337b80000000000250e87aa1e8e180000000000cdfb3c1f88a66 <|
  consChunk 288 0x80000000000403ce5b8f3583800000000004fc3499a3e5fb800000000004959e6d33ab0e <|
  consChunk 288 0x8000000000012c52257550f98000000000079c062ae2a8d080000000000165ce6634149f <|
  consChunk 288 0x8000000000000077e6fe39e58000000000016568bb9ce7ee800000000002454f78196003 <|
  0x800000000001a325b1786c278000000000014e3b3dc1d2048000000000000000687621cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6917` pass. -/
theorem node6917_first : firstCheck 6917 node6917 = true := by
  cega

/-- The fields `13` to `24` of the node `6917` pass. -/
theorem node6917_second : fieldsCheck 13 12 6917 node6917 = true := by
  cega

/-- The stored value of the node `6918`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6918 : ℕ :=
  consChunk 288 0x7ffffffffffffda424ff88a07ffffffffffff8d454dca74880000000000000aafe2c77a6 <|
  consChunk 288 0x7ffffffffffffdd72ea6257b800000000000014b355bbb578000000000000366abfee024 <|
  consChunk 288 0x8000000000000118ea085e997ffffffffffffecbdc123d6480000000000000a2de0d1f89 <|
  consChunk 288 0x7fffffffffffff20271df3518000000000000066c1fb39db7fffffffffffff5266ec7bbf <|
  consChunk 288 0x800000000000006a43824ceb8000000000000069dfbfc89c7fffffffffffffe5017bc007 <|
  consChunk 288 0x7fffffffffffffeecd0713707fffffffffffff95529bfad1800000000000003e45e8042b <|
  consChunk 288 0x7fffffffffffffe4accbd0367fffffffffffffc112496e128000000000000042eb713129 <|
  consChunk 288 0x80000000000000298416d7518000000000000033bb2f8312800000000000003dd39cc71e <|
  consChunk 288 0x80000000101126aa73d3fffc8000000002eb7d94f324d33f800000000000001cabfb5ae2 <|
  consChunk 288 0x8000000001c1c56df3bd29fe8000000002d312d07882afd28000000004cfd44789b8c31b <|
  consChunk 288 0x8000000000219c61f5d8d0da8000000000a69887da8f7d1380000000011eaf48f0f013eb <|
  consChunk 288 0x80000000002375418969152d8000000000419d9efa27fe26800000000067cd8fde2fffbc <|
  consChunk 288 0x800000000009bf76d5dfc6da80000000001b5fef6e17245080000000000bafe4477f1120 <|
  consChunk 288 0x80000000000d43c8e9f8f15f800000000002633ee944de8180000000000d08ca41b2fb3f <|
  consChunk 288 0x8000000000040f6c0fbc66ed8000000000050fefea2d19e7800000000004b0136fa81a10 <|
  consChunk 288 0x8000000000013649d958df7b800000000007c23f33539bc7800000000001747cb58b233d <|
  consChunk 288 0x800000000000007afa2e316e8000000000016fd58f43de9a8000000000024c58f325857c <|
  0x800000000001a5750eb3937d8000000000015221a908366b800000000000000069f7f3dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6918` pass. -/
theorem node6918_first : firstCheck 6918 node6918 = true := by
  cega

/-- The fields `13` to `24` of the node `6918` pass. -/
theorem node6918_second : fieldsCheck 13 12 6918 node6918 = true := by
  cega

/-- The stored value of the node `6919`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6919 : ℕ :=
  consChunk 288 0x7ffffffffffffda9d23be5de7ffffffffffff8cdde85cc6f80000000000000a2987cabb8 <|
  consChunk 288 0x7ffffffffffffdd4a3dac29f80000000000001476c70bdc7800000000000036b6b106063 <|
  consChunk 288 0x8000000000000118e56388fa7ffffffffffffec861c5558280000000000000a0691cf6e5 <|
  consChunk 288 0x7fffffffffffff1bd89e92a8800000000000006471ec494f7fffffffffffff51ee8b7b6a <|
  consChunk 288 0x800000000000006940464362800000000000006acdb32f757fffffffffffffe6224c627a <|
  consChunk 288 0x7fffffffffffffee2f2311827fffffffffffff943bd6c4eb80000000000000406ae7e278 <|
  consChunk 288 0x7fffffffffffffe2d789d83a7fffffffffffffc209f92ddd80000000000000439a6ec314 <|
  consChunk 288 0x8000000000000028e1c13fd4800000000000003529c2aa6d800000000000003e8ae81441 <|
  consChunk 288 0x800000001053a6ae11fb09b18000000002fe17ef09e26969800000000000001d62d40e92 <|
  consChunk 288 0x8000000001cad83c052c142e8000000002ddf48b56e21cb18000000004e850947e53c67a <|
  consChunk 288 0x800000000021feb5254de9d68000000000aa0df488da5156800000000122f646c37a311c <|
  consChunk 288 0x8000000000240e873ad72f59800000000042eb10d57fbf6d8000000000696c57b593c9bd <|
  consChunk 288 0x800000000009e79a88a5a9b380000000001bfca09fb9bfd380000000000be1f2eeb6ecce <|
  consChunk 288 0x80000000000d8395f882c876800000000002762a03452f8580000000000d3351e159eded <|
  consChunk 288 0x8000000000041b9a5371fe12800000000005240cc94b0d69800000000004cb40db03d9ab <|
  consChunk 288 0x80000000000140925bfb5ac6800000000007e95d2b372e1980000000000183d1aaf23c9a <|
  consChunk 288 0x800000000000007e24c356918000000000017a8abcb4ea7d80000000000253a844fc83b4 <|
  0x800000000001a7cbf0e677f2800000000001561ac6ff4c6380000000000000006b8115eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6919` pass. -/
theorem node6919_first : firstCheck 6919 node6919 = true := by
  cega

/-- The fields `13` to `24` of the node `6919` pass. -/
theorem node6919_second : fieldsCheck 13 12 6919 node6919 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
