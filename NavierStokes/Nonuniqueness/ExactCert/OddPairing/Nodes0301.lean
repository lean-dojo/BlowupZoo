/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0289
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2408` to `2415` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2408` to `2415`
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

* `node2408` to `node2415`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2408_first`, `_second` to `node2415_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2408`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2408 : ℕ :=
  consChunk 288 0x7ffffffffffffffe98352b067ffffffffffffffd72e043f58000000000000000bdb6ea7a <|
  consChunk 288 0x7fffffffffffffff40754d888000000000000000cf214a7a800000000000000129f87b23 <|
  consChunk 288 0x80000000000000007344bf517fffffffffffffffc24f7e6f800000000000000079c791de <|
  consChunk 288 0x7fffffffffffffffe35c9be580000000000000004558fdb87fffffffffffffffb2d4cf05 <|
  consChunk 288 0x80000000000000002e8a09c380000000000000002153625f7fffffffffffffffd51d964c <|
  consChunk 288 0x80000000000000000d8de8c97fffffffffffffffdd8f2d127ffffffffffffffffa227cd3 <|
  consChunk 288 0x800000000000000006b8d1b57fffffffffffffffe4e2c8fe8000000000000000188e4be1 <|
  consChunk 288 0x80000000000000001446eb5580000000000000000390b8ca8000000000000000189bf72f <|
  consChunk 288 0x8000000000057c15ec96d7b380000000002bd0d834cc1e8e7fffffffffffffffff4734de <|
  consChunk 288 0x80000000000074e69bbb16e8800000000000ec08d3f22e298000000000015791b9c42106 <|
  consChunk 288 0x8000000000000e9439bd104a8000000000002776c64b92708000000000005eb9e843a0c9 <|
  consChunk 288 0x8000000000000c32648f656b8000000000001038eac26a68800000000000224f5da78992 <|
  consChunk 288 0x80000000000002efc11205ef80000000000004f05a6de97a800000000000024a9b2ae5c3 <|
  consChunk 288 0x80000000000003345180cc0e800000000000001610317fec80000000000005851e1914b9 <|
  consChunk 288 0x80000000000001e5a9b3c8c9800000000000019229c9af3c800000000000007cbb0d1f5f <|
  consChunk 288 0x8000000000000009a70bbab4800000000000019e7847d76a8000000000000020c8b78be0 <|
  consChunk 288 0x800000000000000006d691d68000000000000000be39bc0180000000000001103018a592 <|
  0x8000000000006a521fb0892e8000000000001568ba8c867780000000000000000f8c39ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2408` pass. -/
theorem node2408_first : firstCheck 2408 node2408 = true := by
  cega

/-- The fields `13` to `24` of the node `2408` pass. -/
theorem node2408_second : fieldsCheck 13 12 2408 node2408 = true := by
  cega

/-- The stored value of the node `2409`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2409 : ℕ :=
  consChunk 288 0x7ffffffffffffffe91faa7d77ffffffffffffffd67ac7bde8000000000000000c141ae86 <|
  consChunk 288 0x7fffffffffffffff3d1c13e08000000000000000d2be198c80000000000000012f237751 <|
  consChunk 288 0x8000000000000000754d8dde7fffffffffffffffc139021380000000000000007bec3255 <|
  consChunk 288 0x7fffffffffffffffe2d6d8c08000000000000000469498937fffffffffffffffb174ab56 <|
  consChunk 288 0x80000000000000002f5f243a800000000000000021e3f2577fffffffffffffffd4584726 <|
  consChunk 288 0x80000000000000000dcfc8097fffffffffffffffdcf410537ffffffffffffffffa0da536 <|
  consChunk 288 0x800000000000000006d268527fffffffffffffffe4656ab7800000000000000018f88c9d <|
  consChunk 288 0x800000000000000014a123c28000000000000000039c20038000000000000000190a62ca <|
  consChunk 288 0x80000000000591d1e29ffafd80000000002c1deac04cfa487fffffffffffffffff477ff1 <|
  consChunk 288 0x80000000000076f7185494d8800000000000f02466918ee28000000000015d77ce53b53f <|
  consChunk 288 0x8000000000000ecc3fba2c8d800000000000282e3d12c60380000000000060697e246869 <|
  consChunk 288 0x8000000000000c6bbe49d4ac80000000000010858d9e7afd80000000000022ee1cd20dd3 <|
  consChunk 288 0x80000000000002fc71a7d78f800000000000050839bb58948000000000000255ce9bf45b <|
  consChunk 288 0x80000000000003432951d96c80000000000000164e3e6f4b800000000000059f5cfbf709 <|
  consChunk 288 0x80000000000001eed3ed16ff8000000000000198e9ac9778800000000000007f56e28f9c <|
  consChunk 288 0x8000000000000009bc2197ef80000000000001a5f0e7cfd880000000000000212f6d9e9d <|
  consChunk 288 0x800000000000000006f4e3e08000000000000000bd6d71cb8000000000000114fad011ec <|
  0x8000000000006a8c3fcf4a4d800000000000157f7670e73980000000000000000f9de52d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2409` pass. -/
theorem node2409_first : firstCheck 2409 node2409 = true := by
  cega

/-- The fields `13` to `24` of the node `2409` pass. -/
theorem node2409_second : fieldsCheck 13 12 2409 node2409 = true := by
  cega

/-- The stored value of the node `2410`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2410 : ℕ :=
  consChunk 288 0x7ffffffffffffffe8b95fc5a7ffffffffffffffd5c3ae19f8000000000000000c4ec2695 <|
  consChunk 288 0x7fffffffffffffff39a77fa28000000000000000d67804d980000000000000013472d0b9 <|
  consChunk 288 0x8000000000000000776a38ab7fffffffffffffffc019beb280000000000000007e25d43d <|
  consChunk 288 0x7fffffffffffffffe249b44e800000000000000047dd866c7fffffffffffffffb004a535 <|
  consChunk 288 0x8000000000000000303db83f8000000000000000227664c67fffffffffffffffd388b2d2 <|
  consChunk 288 0x80000000000000000e175ac07fffffffffffffffdc53342c7ffffffffffffffff9fb5ae4 <|
  consChunk 288 0x800000000000000006e9dbe37fffffffffffffffe3e1de81800000000000000019642736 <|
  consChunk 288 0x800000000000000014fdd1e7800000000000000003a526d38000000000000000197cc483 <|
  consChunk 288 0x800000000005a81a8bff98c280000000002c6ba030b721e57fffffffffffffffff49e52a <|
  consChunk 288 0x800000000000791fcd71ceac800000000000f4682b2ef2808000000000016395987480b0 <|
  consChunk 288 0x8000000000000f069693f65880000000000028f067ec3e05800000000000622d4f0605df <|
  consChunk 288 0x8000000000000ca8e241b94480000000000010d793143dad80000000000023961aaa7445 <|
  consChunk 288 0x800000000000030946e487078000000000000522130fa4ec8000000000000261f9e68675 <|
  consChunk 288 0x8000000000000352d5661f3a8000000000000016783072ba80000000000005bb7248a9fe <|
  consChunk 288 0x80000000000001f8b5e95982800000000000019fbc2838518000000000000082510894ca <|
  consChunk 288 0x8000000000000009c5dcf79080000000000001add0bb8158800000000000002181d8c6d5 <|
  consChunk 288 0x80000000000000000713af488000000000000000bb090ecd8000000000000119f4720cc4 <|
  0x8000000000006ac66221157680000000000015963f348f4180000000000000000faf9e8f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2410` pass. -/
theorem node2410_first : firstCheck 2410 node2410 = true := by
  cega

/-- The fields `13` to `24` of the node `2410` pass. -/
theorem node2410_second : fieldsCheck 13 12 2410 node2410 = true := by
  cega

/-- The stored value of the node `2411`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2411 : ℕ :=
  consChunk 288 0x7ffffffffffffffe85108e0c7ffffffffffffffd5094c5af8000000000000000c8ad4132 <|
  consChunk 288 0x7fffffffffffffff361f17168000000000000000da471d6d800000000000000139de0ac6 <|
  consChunk 288 0x8000000000000000799470c57fffffffffffffffbef40d098000000000000000806dc1b0 <|
  consChunk 288 0x7fffffffffffffffe1b804bd8000000000000000492f46d27fffffffffffffffae8a5109 <|
  consChunk 288 0x800000000000000031227c038000000000000000230ae7b57fffffffffffffffd2b2b684 <|
  consChunk 288 0x80000000000000000e621f407fffffffffffffffdbae63bc7ffffffffffffffff9ea1583 <|
  consChunk 288 0x8000000000000000070086e77fffffffffffffffe35a65c7800000000000000019d140f3 <|
  consChunk 288 0x8000000000000000155c633d800000000000000003ad29bc800000000000000019f1e6fc <|
  consChunk 288 0x800000000005bed06bd8104080000000002cb9edf5f1ebd67fffffffffffffffff4d4805 <|
  consChunk 288 0x8000000000007b587c28ae87800000000000f8c78ec6fde680000000000169da6e2085ee <|
  consChunk 288 0x8000000000000f427e838a9580000000000029b93921258a80000000000063fe4a92f9b3 <|
  consChunk 288 0x8000000000000ce84fd519f3800000000000112cd6146f8c8000000000002443cea6fdd4 <|
  consChunk 288 0x800000000000031647ccd422800000000000053d150b2060800000000000026eb4d4970e <|
  consChunk 288 0x800000000000036306bd24d08000000000000016997e091780000000000005d8a0f9d7e3 <|
  consChunk 288 0x800000000000020303ef1a8480000000000001a6a579fc2880000000000000857fbc45bd <|
  consChunk 288 0x8000000000000009caf0122f80000000000001b5f1ff5c438000000000000021cbc06a5f <|
  consChunk 288 0x80000000000000000732f5ce8000000000000000b83d513b800000000000011f0e6e458b <|
  0x8000000000006b008049811e80000000000015ad12983e8980000000000000000fc16793

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2411` pass. -/
theorem node2411_first : firstCheck 2411 node2411 = true := by
  cega

/-- The fields `13` to `24` of the node `2411` pass. -/
theorem node2411_second : fieldsCheck 13 12 2411 node2411 = true := by
  cega

/-- The stored value of the node `2412`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2412 : ℕ :=
  consChunk 288 0x7ffffffffffffffe7e75dd457ffffffffffffffd44c5a0fb8000000000000000cc79ee51 <|
  consChunk 288 0x7fffffffffffffff328c0d638000000000000000de21afb780000000000000013f5ac0c2 <|
  consChunk 288 0x80000000000000007bc481877fffffffffffffffbdcacc68800000000000000082bbc779 <|
  consChunk 288 0x7fffffffffffffffe1253f6380000000000000004a8459cd7fffffffffffffffad0c7f77 <|
  consChunk 288 0x800000000000000032096b59800000000000000023a1b2817fffffffffffffffd1db0a4e <|
  consChunk 288 0x80000000000000000ead068b7fffffffffffffffdb07cfe97ffffffffffffffff9d7f72e <|
  consChunk 288 0x800000000000000007180fb87fffffffffffffffe2d1c18280000000000000001a4006e5 <|
  consChunk 288 0x800000000000000015bc2508800000000000000003b5d17480000000000000001a68500a <|
  consChunk 288 0x800000000005d5ccd2b359f280000000002d08c1fee00c967fffffffffffffffff504d15 <|
  consChunk 288 0x8000000000007d96e5dc5efb800000000000fd330d0de5138000000000017031979ef5fa <|
  consChunk 288 0x8000000000000f7f06e864e68000000000002a83a7ef08f880000000000065d3b51690b2 <|
  consChunk 288 0x8000000000000d28298b65818000000000001182a9c5981d80000000000024f2d8bd588b <|
  consChunk 288 0x80000000000003237cde4abb800000000000055839c6c50b800000000000027b7d55076e <|
  consChunk 288 0x80000000000003735b40de848000000000000016bfa7c76c80000000000005f5fe236d42 <|
  consChunk 288 0x800000000000020d5face8dc80000000000001adaac13e4d8000000000000088adda3a4d <|
  consChunk 288 0x8000000000000009d3073a4580000000000001be25cb0ebb80000000000000221b2738e1 <|
  consChunk 288 0x80000000000000000752b9388000000000000000b6265bce800000000000012436d21a74 <|
  0x8000000000006b3a9d1d836680000000000015c3f1dd239d80000000000000000fd33f58

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2412` pass. -/
theorem node2412_first : firstCheck 2412 node2412 = true := by
  cega

/-- The fields `13` to `24` of the node `2412` pass. -/
theorem node2412_second : fieldsCheck 13 12 2412 node2412 = true := by
  cega

/-- The stored value of the node `2413`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2413 : ℕ :=
  consChunk 288 0x7ffffffffffffffe77d0f38d7ffffffffffffffd38d876168000000000000000d04791ee <|
  consChunk 288 0x7fffffffffffffff2ef739448000000000000000e1fe696a800000000000000144def6dd <|
  consChunk 288 0x80000000000000007df302f77fffffffffffffffbca0bfac800000000000000085080319 <|
  consChunk 288 0x7fffffffffffffffe094b6e080000000000000004bd7753b7fffffffffffffffab91be91 <|
  consChunk 288 0x800000000000000032eea9738000000000000000243afb887fffffffffffffffd106389d <|
  consChunk 288 0x80000000000000000ef51f0d7fffffffffffffffda6193ca7ffffffffffffffff9c333ff <|
  consChunk 288 0x800000000000000007320d2f7fffffffffffffffe24a97a780000000000000001ab0a552 <|
  consChunk 288 0x8000000000000000161c6c3f800000000000000003c0b6cf80000000000000001ade9413 <|
  consChunk 288 0x800000000005ecea669ee0cd80000000002d5806b6b7e3a27fffffffffffffffff51a575 <|
  consChunk 288 0x8000000000007fd0ff048c97800000000001019b8a9318b48000000000017686c9651a19 <|
  consChunk 288 0x8000000000000fbb423c35e98000000000002b4ac3544dc180000000000067a507c13d6f <|
  consChunk 288 0x8000000000000d669afdee2980000000000011d66b17443d800000000000259ef0c51538 <|
  consChunk 288 0x8000000000000330ee49c5d080000000000005727e4d26a28000000000000287d2f73a4c <|
  consChunk 288 0x8000000000000383729b88a28000000000000016f731f1e28000000000000612a2fc9921 <|
  consChunk 288 0x80000000000002176c33b7ce80000000000001b4d0dc3e2b800000000000008ba5f02c3c <|
  consChunk 288 0x8000000000000009e50c03b080000000000001c63df09a4680000000000000227d31bb3c <|
  consChunk 288 0x80000000000000000772fb578000000000000000b581808180000000000001295c0528f8 <|
  0x8000000000006b74cdb13beb80000000000015dae5859c3680000000000000000fe51fcc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2413` pass. -/
theorem node2413_first : firstCheck 2413 node2413 = true := by
  cega

/-- The fields `13` to `24` of the node `2413` pass. -/
theorem node2413_second : fieldsCheck 13 12 2413 node2413 = true := by
  cega

/-- The stored value of the node `2414`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2414 : ℕ :=
  consChunk 288 0x7ffffffffffffffe7129e0c77ffffffffffffffd2cd540b58000000000000000d40e67f8 <|
  consChunk 288 0x7fffffffffffffff2b6717088000000000000000e5d6736180000000000000014a635e64 <|
  consChunk 288 0x8000000000000000801a82b37fffffffffffffffbb77edb58000000000000000874ca6f7 <|
  consChunk 288 0x7fffffffffffffffe008dda880000000000000004d24b39d7fffffffffffffffaa1ee318 <|
  consChunk 288 0x800000000000000033cf5dd6800000000000000024d6ede07fffffffffffffffd0379b3c <|
  consChunk 288 0x80000000000000000f383bc67fffffffffffffffd9bd3bc67ffffffffffffffff9aa7764 <|
  consChunk 288 0x8000000000000000074fad1f7fffffffffffffffe1c6dbeb80000000000000001b233f37 <|
  consChunk 288 0x8000000000000000167cbc65800000000000000003cf089780000000000000001b53a79f <|
  consChunk 288 0x800000000006040da13958e680000000002da7a7eebd87c97fffffffffffffffff5058bc <|
  consChunk 288 0x80000000000081ff300e857f80000000000105f5b9bf89bf8000000000017ccab286dc27 <|
  consChunk 288 0x8000000000000ff67b7a6b4f8000000000002c0ace869518800000000000696bdb0a3c13 <|
  consChunk 288 0x8000000000000da242aa616f8000000000001226193300dc8000000000002644dd5c86db <|
  consChunk 288 0x800000000000033ea242347c800000000000058b1d5e4dbe8000000000000293541f2de7 <|
  consChunk 288 0x800000000000039303d179de8000000000000017492921c9800000000000062de111d042 <|
  consChunk 288 0x8000000000000220e3060ae080000000000001bc1b5cf4dc800000000000008e3eb58256 <|
  consChunk 288 0x800000000000000a05d74d2e80000000000001ce174969fe8000000000000022fb79c25e <|
  consChunk 288 0x80000000000000000793be068000000000000000b6a96bf1800000000000012e70ac4fcc <|
  0x8000000000006baf56e07f3180000000000015f2092666e180000000000000000ff6f4f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2414` pass. -/
theorem node2414_first : firstCheck 2414 node2414 = true := by
  cega

/-- The fields `13` to `24` of the node `2414` pass. -/
theorem node2414_second : fieldsCheck 13 12 2414 node2414 = true := by
  cega

/-- The stored value of the node `2415`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2415 : ℕ :=
  consChunk 288 0x7ffffffffffffffe6a83d4f37ffffffffffffffd20bf04458000000000000000d7cb5253 <|
  consChunk 288 0x7fffffffffffffff27de468f8000000000000000e9a708e280000000000000014fe50d0e <|
  consChunk 288 0x80000000000000008238c5aa7fffffffffffffffba5128858000000000000000898750e4 <|
  consChunk 288 0x7fffffffffffffffdf82b6a080000000000000004e6a798a7fffffffffffffffa8b5ec93 <|
  consChunk 288 0x800000000000000034aa5bba80000000000000002575a15f7fffffffffffffffcf70970a <|
  consChunk 288 0x80000000000000000f7572fb7fffffffffffffffd91b6a107ffffffffffffffff98d30de <|
  consChunk 288 0x80000000000000000771706b7fffffffffffffffe1475d2e80000000000000001b97e7a7 <|
  consChunk 288 0x800000000000000016dce4d9800000000000000003e1473a80000000000000001bc71d2e <|
  consChunk 288 0x8000000000061b2b621efad180000000002df7979ff595077fffffffffffffffff4bfd29 <|
  consChunk 288 0x800000000000841e22539dc08000000000010a3cc853d72d80000000000182f69c23db36 <|
  consChunk 288 0x800000000000103060dec6a78000000000002cc225b2ca278000000000006b256c0b9194 <|
  consChunk 288 0x8000000000000dda86e091e78000000000001270d107439a80000000000026e339481cb3 <|
  consChunk 288 0x800000000000034c9bc5f02d80000000000005a1bf6b6f84800000000000029dd5e832a7 <|
  consChunk 288 0x80000000000003a1eeb724328000000000000017b983afc680000000000006476c5289c2 <|
  consChunk 288 0x8000000000000229a539df5080000000000001c38bda9293800000000000009065a1c632 <|
  consChunk 288 0x800000000000000a376d4c2480000000000001d5a226618f80000000000000239a370161 <|
  consChunk 288 0x800000000000000007b503258000000000000000b9ba3b3080000000000001336ee2c6bc <|
  0x8000000000006bea27e89e0880000000000016095543061280000000000000001008c469

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2415` pass. -/
theorem node2415_first : firstCheck 2415 node2415 = true := by
  cega

/-- The fields `13` to `24` of the node `2415` pass. -/
theorem node2415_second : fieldsCheck 13 12 2415 node2415 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
