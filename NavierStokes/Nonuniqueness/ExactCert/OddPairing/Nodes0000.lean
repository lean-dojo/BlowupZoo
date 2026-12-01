/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `0` to `7` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `0` to `7`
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

* `node0000` to `node0007`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0000_first`, `_second` to `node0007_first`, `_second`: the two tests of a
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

/-- The stored value of the node `0`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0000 : ℕ :=
  consChunk 288 0x800000000000000000000000800000000000000000000000800000000000000000000000 <|
  consChunk 288 0x800000000000000000000000800000000000000000000000800000000000000000000000 <|
  consChunk 288 0x800000000000000000000000800000000000000000000000800000000000000000000000 <|
  consChunk 288 0x800000000000000000000000800000000000000000000000800000000000000000000000 <|
  consChunk 288 0x800000000000000000000000800000000000000000000000800000000000000000000000 <|
  consChunk 288 0x800000000000000000000000800000000000000000000000800000000000000000000000 <|
  consChunk 288 0x800000000000000000000000800000000000000000000000800000000000000000000000 <|
  consChunk 288 0x800000000000000000000000800000000000000000000000800000000000000000000000 <|
  consChunk 288 0x800000000000c4cba2d6d2ea800000000000b3bcf84e416a800000000000000000000000 <|
  consChunk 288 0x8000000000006e15c80b59ff800000000000886fe5441ad9800000000000b4e953098ffa <|
  consChunk 288 0x8000000000000867dfb5956380000000000044479e3e732c8000000000005c6ea1abca13 <|
  consChunk 288 0x8000000000001a5de8197f4e8000000000002a3410c1e62680000000000038c3e163ecea <|
  consChunk 288 0x800000000000006c9c8fedab80000000000012cf686751aa8000000000000a349e325a6c <|
  consChunk 288 0x800000000000058db795526a80000000000002133ccb01fd8000000000000dff5d1b4f40 <|
  consChunk 288 0x80000000000006a9e71e3d408000000000000093103d517f80000000000006d044013645 <|
  consChunk 288 0x800000000000019b63a1bcf08000000000000322a7f7317a8000000000000189eac16764 <|
  consChunk 288 0x8000000000000000000000008000000000000110bdfda42c800000000000016c3abe12c5 <|
  0x80000000000002db32c7ac3d80000000000002db32c7ac3d800000000000000000000001

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `0` pass. -/
theorem node0000_first : firstCheck 0 node0000 = true := by
  cega

/-- The fields `13` to `24` of the node `0` pass. -/
theorem node0000_second : fieldsCheck 13 12 0 node0000 = true := by
  cega

/-- The stored value of the node `1`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0001 : ℕ :=
  consChunk 288 0x80000000000000000109c1178000000000000000010f34a57fffffffffffffffff0949df <|
  consChunk 288 0x800000000000000000ebaea87fffffffffffffffff117c777fffffffffffffffff07b15a <|
  consChunk 288 0x7fffffffffffffffff1d88c38000000000000000004ce4c47fffffffffffffffff1fa258 <|
  consChunk 288 0x8000000000000000009298ac7fffffffffffffffff41f546800000000000000000dd6788 <|
  consChunk 288 0x7fffffffffffffffff5af759800000000000000000a99b89800000000000000000b69ef1 <|
  consChunk 288 0x7fffffffffffffffff266e038000000000000000001e76b27fffffffffffffffff5abb99 <|
  consChunk 288 0x800000000000000000c74d03800000000000000000a38c218000000000000000005e61eb <|
  consChunk 288 0x7fffffffffffffffffbbbce6800000000000000000c68cf27fffffffffffffffffb48e6a <|
  consChunk 288 0x800000000000be056939b4b5800000000000ac76d4708e227fffffffffffffffff472123 <|
  consChunk 288 0x8000000000006d5257adab5a80000000000085ddfe707a1a800000000000af87c42f9c51 <|
  consChunk 288 0x80000000000008a0baf54ac8800000000000467c7efb13588000000000005d3237247cff <|
  consChunk 288 0x8000000000001e1edbc539ff8000000000002eaf40b22cea8000000000003c41eaca6137 <|
  consChunk 288 0x800000000000054c7071196180000000000016ca8e8757a68000000000000cf165a16541 <|
  consChunk 288 0x800000000000052f80f4a5e7800000000000069047c38230800000000000115e0fece2a6 <|
  consChunk 288 0x8000000000000a9e83d7b7f68000000000000209877f6c788000000000000e4ada3bb64b <|
  consChunk 288 0x8000000000000834683c9ad880000000000003cd429be8438000000000000831b268f13a <|
  consChunk 288 0x800000000000000000005b7f80000000000006cfcd4b6b5a8000000000000212c50807f3 <|
  0x80000000000002502d9b70b8800000000000024ebbbb316180000000000000000002645a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1` pass. -/
theorem node0001_first : firstCheck 1 node0001 = true := by
  cega

/-- The fields `13` to `24` of the node `1` pass. -/
theorem node0001_second : fieldsCheck 13 12 1 node0001 = true := by
  cega

/-- The stored value of the node `2`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0002 : ℕ :=
  consChunk 288 0x80000000000000000426e5fc8000000000000000043cbad37ffffffffffffffffc253bc0 <|
  consChunk 288 0x800000000000000003ae844c7ffffffffffffffffc461e087ffffffffffffffffc1ee988 <|
  consChunk 288 0x7ffffffffffffffffc76726f800000000000000001337b027ffffffffffffffffc7ec92c <|
  consChunk 288 0x8000000000000000024a18897ffffffffffffffffd0833a48000000000000000037540f8 <|
  consChunk 288 0x7ffffffffffffffffd6c4f32800000000000000002a631ae800000000000000002da0c15 <|
  consChunk 288 0x7ffffffffffffffffc9a522f80000000000000000079a9947ffffffffffffffffd6b5207 <|
  consChunk 288 0x8000000000000000031c9ba58000000000000000028d974d800000000000000001794f6e <|
  consChunk 288 0x7ffffffffffffffffeef56d7800000000000000003197c307ffffffffffffffffed29d6a <|
  consChunk 288 0x800000000000b2136e503d208000000000009e50801fd3f97ffffffffffffffffd1d414a <|
  consChunk 288 0x8000000000006f98c14bd12f80000000000083df9405ec73800000000000a708c2b67f62 <|
  consChunk 288 0x80000000000009a21c57c5028000000000004fdfec85e7da8000000000006347ccfecb06 <|
  consChunk 288 0x8000000000002a68dac4294c8000000000003dcb54479aed8000000000004901ae2e947b <|
  consChunk 288 0x80000000000013ee4859fab78000000000002374176659af800000000000158c1e3faf0d <|
  consChunk 288 0x800000000000044e9facb17b8000000000001416894f10418000000000001c02a578d033 <|
  consChunk 288 0x80000000000016b874dadd7c8000000000000672548db61980000000000024f432ac2bd5 <|
  consChunk 288 0x8000000000001c038f79bcd080000000000005ecaa2471418000000000001c2e95adc3eb <|
  consChunk 288 0x800000000000000000016df0800000000000180c4a94a01180000000000004147a9ee281 <|
  0x8000000000000192440d5316800000000000018f6066257580000000000000000004c8b0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2` pass. -/
theorem node0002_first : firstCheck 2 node0002 = true := by
  cega

/-- The fields `13` to `24` of the node `2` pass. -/
theorem node0002_second : fieldsCheck 13 12 2 node0002 = true := by
  cega

/-- The stored value of the node `3`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0003 : ℕ :=
  consChunk 288 0x800000000000000009566a0e800000000000000009879eab7ffffffffffffffff754b4b7 <|
  consChunk 288 0x8000000000000000084759027ffffffffffffffff79ef5f67ffffffffffffffff746ace3 <|
  consChunk 288 0x7ffffffffffffffff80c1940800000000000000002b350ea7ffffffffffffffff81ea96f <|
  consChunk 288 0x800000000000000005256ff37ffffffffffffffff95424a4800000000000000007c613c6 <|
  consChunk 288 0x7ffffffffffffffffa3595d0800000000000000005f50ac080000000000000000668b5a0 <|
  consChunk 288 0x7ffffffffffffffff85da5ca80000000000000000110e59e7ffffffffffffffffa330803 <|
  consChunk 288 0x800000000000000006fe0c1c800000000000000005bc2f00800000000000000003501e50 <|
  consChunk 288 0x7ffffffffffffffffd9c021b800000000000000006f6904e7ffffffffffffffffd5b6d8a <|
  consChunk 288 0x800000000000b594550e15558000000000009c30bfa200797ffffffffffffffff984a8fe <|
  consChunk 288 0x8000000000008016a0bf6ff0800000000000907ae9aadcda800000000000ae392e815918 <|
  consChunk 288 0x8000000000000c3f706d3c40800000000000672f7871a57980000000000077f2a02e3f21 <|
  consChunk 288 0x80000000000041b48108cdd58000000000005b8da81f34f48000000000006485f699d6fa <|
  consChunk 288 0x8000000000002c55ec0a21fe8000000000003a837a0a3e3180000000000024f351f157ac <|
  consChunk 288 0x800000000000037a8bc1c4208000000000002ac307e7f9348000000000002f327cbbb2b0 <|
  consChunk 288 0x8000000000002b82374596998000000000000dd9e34b4ebc8000000000004b4a2a098486 <|
  consChunk 288 0x8000000000003d07439a79d380000000000009cd4c47e8968000000000003d8354eba2be <|
  consChunk 288 0x80000000000000000003373480000000000034ba7600498a800000000000079307819dbb <|
  0x80000000000001cfa06a0a8280000000000001d3f6205c3a800000000000000000072cfc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3` pass. -/
theorem node0003_first : firstCheck 3 node0003 = true := by
  cega

/-- The fields `13` to `24` of the node `3` pass. -/
theorem node0003_second : fieldsCheck 13 12 3 node0003 = true := by
  cega

/-- The stored value of the node `4`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0004 : ℕ :=
  consChunk 288 0x80000000000000001096ea2e800000000000000010ee986f7ffffffffffffffff098dc71 <|
  consChunk 288 0x80000000000000000eb4808a7ffffffffffffffff11d87d37ffffffffffffffff080658a <|
  consChunk 288 0x7ffffffffffffffff1e08a33800000000000000004cbbd9f7ffffffffffffffff2010bb2 <|
  consChunk 288 0x80000000000000000922f3e97ffffffffffffffff427fabc80000000000000000dcd9deb <|
  consChunk 288 0x7ffffffffffffffff5b9454980000000000000000a94f72380000000000000000b6020c7 <|
  consChunk 288 0x7ffffffffffffffff2739b3f800000000000000001e310107ffffffffffffffff5b3ebb1 <|
  consChunk 288 0x80000000000000000c688cda80000000000000000a2c295e800000000000000005e1b58a <|
  consChunk 288 0x7ffffffffffffffffbc3bb5080000000000000000c5a1bfb7ffffffffffffffffb510a42 <|
  consChunk 288 0x800000000000dee15c16b4b3800000000000ba94798789477ffffffffffffffff4811a4c <|
  consChunk 288 0x800000000000aae80345d04a800000000000bae25e2c5bf5800000000000d97918e92b89 <|
  consChunk 288 0x800000000000115d795f4dae80000000000093b60d856410800000000000a53a69b3a52b <|
  consChunk 288 0x80000000000066a929d7a2498000000000008c4b3ddfa98280000000000094c2e1f88b0e <|
  consChunk 288 0x8000000000004e82494e814a8000000000005dcd203588ac8000000000003c25285b0247 <|
  consChunk 288 0x800000000000034f227cb3068000000000004aacd92a19b08000000000004c46bae70a14 <|
  consChunk 288 0x800000000000498636e68710800000000000184acaa2023380000000000081c4ba22fef3 <|
  consChunk 288 0x8000000000006b2a860b8d548000000000000fbed345fa658000000000006c22e68a7449 <|
  consChunk 288 0x80000000000000000005b7178000000000005cbaefaad0028000000000000caf9aeafaf4 <|
  0x8000000000000219de80396b800000000000021fa6101f81800000000000000000099139

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4` pass. -/
theorem node0004_first : firstCheck 4 node0004 = true := by
  cega

/-- The fields `13` to `24` of the node `4` pass. -/
theorem node0004_second : fieldsCheck 13 12 4 node0004 = true := by
  cega

/-- The stored value of the node `5`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0005 : ℕ :=
  consChunk 288 0x800000000000000019e73ff780000000000000001a70a8a97fffffffffffffffe7f28d57 <|
  consChunk 288 0x800000000000000016f4459e7fffffffffffffffe8c347607fffffffffffffffe7cd5818 <|
  consChunk 288 0x7fffffffffffffffe9f61b968000000000000000077c08477fffffffffffffffea27de6b <|
  consChunk 288 0x80000000000000000e408d547fffffffffffffffed866737800000000000000015892fb8 <|
  consChunk 288 0x7fffffffffffffffeffa8cab8000000000000000108452b8800000000000000011bd29df <|
  consChunk 288 0x7fffffffffffffffeae07341800000000000000002eec4547fffffffffffffffeff0ba51 <|
  consChunk 288 0x80000000000000001357f30180000000000000000fd94c248000000000000000092c9052 <|
  consChunk 288 0x7ffffffffffffffff9693c338000000000000000133f1b357ffffffffffffffff8b634ba <|
  consChunk 288 0x8000000000013b25b2d66c8c800000000001058d8a57360c7fffffffffffffffee17bb71 <|
  consChunk 288 0x800000000000f7319882d5198000000000010c0ca41b895f80000000000134cbbfce5434 <|
  consChunk 288 0x8000000000001982b71d72ad800000000000d9bd4ab04efa800000000000f108b12bbe64 <|
  consChunk 288 0x8000000000009aca8629cda8800000000000d285c4c72a2a800000000000dd33c44461c8 <|
  consChunk 288 0x8000000000007a66ca84dc9d8000000000008e53a9ac63b78000000000005bae443f0a76 <|
  consChunk 288 0x8000000000000427d1fa519b80000000000073cf133bf1db80000000000073f96283582e <|
  consChunk 288 0x80000000000070fa33c8edbe80000000000025c487394c76800000000000c8855a616a8d <|
  consChunk 288 0x800000000000a634b50f1e2080000000000017e7b452977a800000000000a7e1359d67ea <|
  consChunk 288 0x80000000000000000008ed4d8000000000008fd045c398c1800000000000137567fefce6 <|
  0x80000000000002a633a026c180000000000002ad6b3c306f8000000000000000000bf563

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5` pass. -/
theorem node0005_first : firstCheck 5 node0005 = true := by
  cega

/-- The fields `13` to `24` of the node `5` pass. -/
theorem node0005_second : fieldsCheck 13 12 5 node0005 = true := by
  cega

/-- The stored value of the node `6`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0006 : ℕ :=
  consChunk 288 0x80000000000000002546beba8000000000000000260d560b7fffffffffffffffdd621748 <|
  consChunk 288 0x80000000000000002105179e7fffffffffffffffde9167767fffffffffffffffdd2e6e34 <|
  consChunk 288 0x7fffffffffffffffe04f47c780000000000000000ac376377fffffffffffffffe0950de0 <|
  consChunk 288 0x8000000000000000147bca1a7fffffffffffffffe5727fb680000000000000001ef5ccc0 <|
  consChunk 288 0x7fffffffffffffffe8fd3b96800000000000000017c105658000000000000000197c1b97 <|
  consChunk 288 0x7fffffffffffffffe1a96c80800000000000000004325ff07fffffffffffffffe8ecd6fa <|
  consChunk 288 0x80000000000000001bc703fd800000000000000016be5cab80000000000000000d2ebe42 <|
  consChunk 288 0x7ffffffffffffffff68ff43e80000000000000001b9f3e067ffffffffffffffff58e5969 <|
  consChunk 288 0x800000000001c9277d917de38000000000017bfa5610562f7fffffffffffffffe64f0cd7 <|
  consChunk 288 0x800000000001644f9b22190b800000000001832b25bfff9b800000000001bf17e45fa104 <|
  consChunk 288 0x80000000000024a21208e88f80000000000138da635642658000000000015ad37064c651 <|
  consChunk 288 0x800000000000ddd62e4753a88000000000012de59ae0ae178000000000013d76508d8c39 <|
  consChunk 288 0x800000000000afe824b6520d800000000000cbd4e7f3272f800000000000836bb19a6487 <|
  consChunk 288 0x80000000000005fa5995d204800000000000a5fe1b8fffcc800000000000a60ed9f426dc <|
  consChunk 288 0x800000000000a195de487661800000000000363708a7fc668000000000011f2fc43d8714 <|
  consChunk 288 0x800000000000edc191c4ec75800000000000222f62bd48a3800000000000f06baf250e2a <|
  consChunk 288 0x8000000000000000000cd979800000000000cd99d859e4358000000000001bcf1f6ec60e <|
  0x80000000000003474ba94e82800000000000034ff3c405d18000000000000000000e5977

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6` pass. -/
theorem node0006_first : firstCheck 6 node0006 = true := by
  cega

/-- The fields `13` to `24` of the node `6` pass. -/
theorem node0006_second : fieldsCheck 13 12 6 node0006 = true := by
  cega

/-- The stored value of the node `7`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0007 : ℕ :=
  consChunk 288 0x800000000000000032b52354800000000000000033c49eae7fffffffffffffffd0e74b05 <|
  consChunk 288 0x80000000000000002ce577fc7fffffffffffffffd288ebaa7fffffffffffffffd0a44795 <|
  consChunk 288 0x7fffffffffffffffd4eebefa80000000000000000ea144737fffffffffffffffd54a95fb <|
  consChunk 288 0x80000000000000001bd1d4d47fffffffffffffffdbefcb6b80000000000000002a101b82 <|
  consChunk 288 0x7fffffffffffffffe0c5ca9e8000000000000000204880ce80000000000000002298a3ed <|
  consChunk 288 0x7fffffffffffffffd6d4c9de800000000000000005abffc47fffffffffffffffe0ac5011 <|
  consChunk 288 0x800000000000000025af725c80000000000000001ed51ccb800000000000000011e5e0ba <|
  consChunk 288 0x7ffffffffffffffff33c041e80000000000000002572e7017ffffffffffffffff1dd8e78 <|
  consChunk 288 0x8000000000027c21f3dfeda980000000000212238843e3967fffffffffffffffdd2ee8c0 <|
  consChunk 288 0x800000000001eb5fc97511b180000000000217993a55cb8e8000000000026cc0c03b6506 <|
  consChunk 288 0x8000000000003237cfa0a567800000000001acdaca81bbea800000000001dce2e1e31285 <|
  consChunk 288 0x8000000000012e1a5ccbf8708000000000019bc6c8ef5b49800000000001b20bcd4035cd <|
  consChunk 288 0x800000000000eede275a467380000000000115067b3e8c55800000000000b2abef3a3201 <|
  consChunk 288 0x8000000000000869f8d610d9800000000000e0ed4ceb1995800000000000e1830929b393 <|
  consChunk 288 0x800000000000daa7b2be20f980000000000049852bbce40d80000000000184fe2cc07f0d <|
  consChunk 288 0x80000000000141458658d70e8000000000002e493e389fa4800000000001454d4cba54c4 <|
  consChunk 288 0x800000000000000000117b278000000000011596c63a0755800000000000258c5c7cd3f4 <|
  0x80000000000003cf0bede5dc80000000000003d923f0549880000000000000000010bd73

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7` pass. -/
theorem node0007_first : firstCheck 7 node0007 = true := by
  cega

/-- The fields `13` to `24` of the node `7` pass. -/
theorem node0007_second : fieldsCheck 13 12 7 node0007 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
