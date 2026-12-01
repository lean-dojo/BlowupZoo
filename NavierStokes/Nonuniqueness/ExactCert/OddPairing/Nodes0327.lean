/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0315
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2616` to `2623` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2616` to `2623`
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

* `node2616` to `node2623`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2616_first`, `_second` to `node2623_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2616`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2616 : ℕ :=
  consChunk 288 0x7fffffffffffffe29bd1cf267fffffffffffffc9b3cea5e88000000000000011fd991c34 <|
  consChunk 288 0x7fffffffffffffeffec9f7bf8000000000000010e4fa46f48000000000000018cc8889f8 <|
  consChunk 288 0x800000000000000997266ca27ffffffffffffffa87e57f808000000000000009cc1621d3 <|
  consChunk 288 0x7ffffffffffffffd8318ae7e8000000000000005ca4fe0987ffffffffffffff9b66b4caf <|
  consChunk 288 0x8000000000000003f8e683b38000000000000002bedfbee77ffffffffffffffc9daf903f <|
  consChunk 288 0x800000000000000104e934797ffffffffffffffd2fed13f87fffffffffffffff8f3c8a3e <|
  consChunk 288 0x800000000000000098394f657ffffffffffffffda69c90248000000000000001fcdcb83b <|
  consChunk 288 0x8000000000000001b79ff9f6800000000000000048a438fd8000000000000001f929fd6e <|
  consChunk 288 0x80000000006102f4767037d48000000000b017218f9e53217ffffffffffffffff95a581b <|
  consChunk 288 0x80000000000945cfa8bea83c800000000012aeea79930ddb80000000001ab5d7a2ace1b4 <|
  consChunk 288 0x800000000000f8ccdc23bd2c80000000000326e7c203573e8000000000079ac6acb25b45 <|
  consChunk 288 0x800000000000fb0f080b31ae8000000000014c216873828c800000000002bd5247080e0a <|
  consChunk 288 0x8000000000003c216c939fd68000000000006544d853244480000000000030cca90ba5ee <|
  consChunk 288 0x80000000000041ca639eb21180000000000001b854b85d9880000000000073a1aeb91d8b <|
  consChunk 288 0x800000000000284581954d1a8000000000001fc329dbfab68000000000000a3abc2f9750 <|
  consChunk 288 0x80000000000000b2ba75d875800000000000211d6815c883800000000000028b896e6296 <|
  consChunk 288 0x8000000000000000acf721ec8000000000000011865e5ccb800000000000160c5b2fc835 <|
  0x800000000000a53e1ec83c4d800000000000324f0f69e75b8000000000000000215ffca2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2616` pass. -/
theorem node2616_first : firstCheck 2616 node2616 = true := by
  cega

/-- The fields `13` to `24` of the node `2616` pass. -/
theorem node2616_second : fieldsCheck 13 12 2616 node2616 = true := by
  cega

/-- The stored value of the node `2617`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2617 : ℕ :=
  consChunk 288 0x7fffffffffffffe2393b14c07fffffffffffffc8f9613bd580000000000000123bb17490 <|
  consChunk 288 0x7fffffffffffffefc84843bf80000000000000111d5bb88a8000000000000019212125ed <|
  consChunk 288 0x8000000000000009b78689447ffffffffffffffa7489e65a8000000000000009ec3fde08 <|
  consChunk 288 0x7ffffffffffffffd7a88bfdd8000000000000005ddd27a847ffffffffffffff9a1b6a58c <|
  consChunk 288 0x8000000000000004067db16e8000000000000002c847dbb77ffffffffffffffc92ee6921 <|
  consChunk 288 0x800000000000000107dd83df7ffffffffffffffd26916d607fffffffffffffff8db3e87b <|
  consChunk 288 0x80000000000000009a7ce4dd7ffffffffffffffd9e8437f280000000000000020395b128 <|
  consChunk 288 0x8000000000000001bd901357800000000000000049bde0da8000000000000001ffa1ba6c <|
  consChunk 288 0x8000000000623f78ed46eae48000000000b14e8127f595f27ffffffffffffffff93f7a93 <|
  consChunk 288 0x80000000000963de70c75a49800000000012ec16ea307f5d80000000001b0ccf29c83b78 <|
  consChunk 288 0x800000000000fbfb60b91cc580000000000330fcc519a95e800000000007b3888e803da9 <|
  consChunk 288 0x800000000000fe30dc30edef800000000001503dbc1e6aa1800000000002c61fd5acf7dc <|
  consChunk 288 0x8000000000003ceaa3d2087c800000000000668198148e0680000000000031696e28868b <|
  consChunk 288 0x800000000000429df3868da380000000000001bf49d34fb8800000000000751565c999c9 <|
  consChunk 288 0x80000000000028c71d177966800000000000202cf33856dd8000000000000a59464bcbde <|
  consChunk 288 0x80000000000000b5a4c6f20c8000000000002187e924bc8f80000000000002955759ccb5 <|
  consChunk 288 0x8000000000000000af93e1b3800000000000001203a4fa1d80000000000016551e42b187 <|
  0x800000000000a59a37b90f478000000000003285852bd1e98000000000000000217cc3f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2617` pass. -/
theorem node2617_first : firstCheck 2617 node2617 = true := by
  cega

/-- The fields `13` to `24` of the node `2617` pass. -/
theorem node2617_second : fieldsCheck 13 12 2617 node2617 = true := by
  cega

/-- The stored value of the node `2618`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2618 : ℕ :=
  consChunk 288 0x7fffffffffffffe1d57d6c647fffffffffffffc83c9d8f8680000000000000127a81d6c6 <|
  consChunk 288 0x7fffffffffffffef9122e90b8000000000000011565f43bd800000000000001976be6ce3 <|
  consChunk 288 0x8000000000000009d842c3fd7ffffffffffffffa60ef9901800000000000000a0cbee091 <|
  consChunk 288 0x7ffffffffffffffd71e1681c8000000000000005f18adbb97ffffffffffffff98ccd1309 <|
  consChunk 288 0x8000000000000004143b57828000000000000002d1cf695b7ffffffffffffffc88160773 <|
  consChunk 288 0x80000000000000010ad3ad2f7ffffffffffffffd1d1be7227fffffffffffffff8c234f51 <|
  consChunk 288 0x80000000000000009ccbc6a57ffffffffffffffd96551db580000000000000020a64bb84 <|
  consChunk 288 0x8000000000000001c393303480000000000000004ade86298000000000000002062ac54b <|
  consChunk 288 0x8000000000637f8ded339aed8000000000b2880128cdb2367ffffffffffffffff9220d69 <|
  consChunk 288 0x8000000000098233690f24bc80000000001329e0e900e6d680000000001b64a563815a39 <|
  consChunk 288 0x800000000000ff3224211ff38000000000033b2583acadea800000000007cc84b20d2e60 <|
  consChunk 288 0x800000000001015849c1f27b8000000000015460b507c7a0800000000002ceff20b68e41 <|
  consChunk 288 0x8000000000003db666acb37f80000000000067bfd2cb137480000000000032071771954e <|
  consChunk 288 0x8000000000004373361d5d4580000000000001c677489765800000000000768bae2ec0be <|
  consChunk 288 0x800000000000294989e1ec53800000000000209811a127148000000000000a77b637bf5c <|
  consChunk 288 0x80000000000000b8aa2cd01780000000000021f3481e0680800000000000029f6523b7ed <|
  consChunk 288 0x8000000000000000b23af32e8000000000000012872ef8f9800000000000169ea112a5ed <|
  0x800000000000a5f6773e3afa80000000000032bc2d428b7780000000000000002199b1e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2618` pass. -/
theorem node2618_first : firstCheck 2618 node2618 = true := by
  cega

/-- The fields `13` to `24` of the node `2618` pass. -/
theorem node2618_second : fieldsCheck 13 12 2618 node2618 = true := by
  cega

/-- The stored value of the node `2619`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2619 : ℕ :=
  consChunk 288 0x7fffffffffffffe1705e3e517fffffffffffffc77d4371bd8000000000000012ba40d385 <|
  consChunk 288 0x7fffffffffffffef592c00db80000000000000119034ecdf8000000000000019cd958de8 <|
  consChunk 288 0x8000000000000009f980cc197ffffffffffffffa4d081460800000000000000a2dbae52e <|
  consChunk 288 0x7ffffffffffffffd69121f1380000000000000060593c4b97ffffffffffffff9778ddf81 <|
  consChunk 288 0x80000000000000042232fc5f8000000000000002db75e4027ffffffffffffffc7d0fff72 <|
  consChunk 288 0x80000000000000010dda01e47ffffffffffffffd1381d93c7fffffffffffffff8a935672 <|
  consChunk 288 0x80000000000000009f1e6fb87ffffffffffffffd8e01f0b4800000000000000211495a26 <|
  consChunk 288 0x8000000000000001c9ace37280000000000000004bfe80ee80000000000000020ccc4d4a <|
  consChunk 288 0x800000000064c3fcfb3a0c9e8000000000b3c3f9f7d1d19d7ffffffffffffffff9086c46 <|
  consChunk 288 0x800000000009a100b70b52f180000000001368958adfb42880000000001bbdc0e326edf4 <|
  consChunk 288 0x8000000000010275b0efc493800000000003457a838bd54e800000000007e5e5ecef1135 <|
  consChunk 288 0x800000000001048e5ddc29d8800000000001589741347531800000000002d805751f5565 <|
  consChunk 288 0x8000000000003e8497fddf5a80000000000069047c12d4b380000000000032a8147fe9f4 <|
  consChunk 288 0x800000000000444c0957cb5280000000000001cd9ea6c8af8000000000007808f8f2ddc1 <|
  consChunk 288 0x80000000000029ce8f6c386d8000000000002104733f70108000000000000a970dec02ea <|
  consChunk 288 0x80000000000000bba6fff62380000000000022606b45005d80000000000002a972dafca1 <|
  consChunk 288 0x8000000000000000b4ec819b80000000000000130beb0ff680000000000016e93e010bca <|
  0x800000000000a652e69cf15680000000000032f30d7cf204800000000000000021b6c31f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2619` pass. -/
theorem node2619_first : firstCheck 2619 node2619 = true := by
  cega

/-- The fields `13` to `24` of the node `2619` pass. -/
theorem node2619_second : fieldsCheck 13 12 2619 node2619 = true := by
  cega

/-- The stored value of the node `2620`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2620 : ℕ :=
  consChunk 288 0x7fffffffffffffe109a8a2c27fffffffffffffc6bb185af08000000000000012fb1f74aa <|
  consChunk 288 0x7fffffffffffffef203a1be18000000000000011cb080647800000000000001a25d6a644 <|
  consChunk 288 0x800000000000000a1b629b8f7ffffffffffffffa38c6348d800000000000000a4f57bc39 <|
  consChunk 288 0x7ffffffffffffffd600c07ac80000000000000061a0559127ffffffffffffff961db925c <|
  consChunk 288 0x800000000000000430763c4a8000000000000002e53ad7fc7ffffffffffffffc71c81f28 <|
  consChunk 288 0x800000000000000110fd64527ffffffffffffffd09b9a8a97fffffffffffffff890bb716 <|
  consChunk 288 0x8000000000000000a16e1c2c7ffffffffffffffd857eb196800000000000000218431a90 <|
  consChunk 288 0x8000000000000001cfe05fc180000000000000004d16eef58000000000000002138ccd2a <|
  consChunk 288 0x8000000000660d7e7d44ff678000000000b502c2b13709ca7ffffffffffffffff8f854bd <|
  consChunk 288 0x800000000009c074386bdf63800000000013a87b3014345180000000001c187faa0f99ae <|
  consChunk 288 0x80000000000105ca2f9df874800000000003501227f55a12800000000007ffd34c3289f9 <|
  consChunk 288 0x80000000000107db55d280748000000000015ced2b1811d9800000000002e14637700626 <|
  consChunk 288 0x8000000000003f551de4976a8000000000006a541822c15c800000000000334e9a79ece2 <|
  consChunk 288 0x800000000000452a218724aa80000000000001d4861e481180000000000079914fcb465e <|
  consChunk 288 0x8000000000002a57cb2372e48000000000002172083dacd48000000000000ab83827be92 <|
  consChunk 288 0x80000000000000be7a539a2080000000000022d0253dc3ce80000000000002b345dd6ebe <|
  consChunk 288 0x8000000000000000b7a8b8f880000000000000138cd82e9180000000000017354745e049 <|
  0x800000000000a6af8f5d496a800000000000332a2b0f5823800000000000000021d3f4ac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2620` pass. -/
theorem node2620_first : firstCheck 2620 node2620 = true := by
  cega

/-- The fields `13` to `24` of the node `2620` pass. -/
theorem node2620_second : fieldsCheck 13 12 2620 node2620 = true := by
  cega

/-- The stored value of the node `2621`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2621 : ℕ :=
  consChunk 288 0x7fffffffffffffe0a1382c1a7fffffffffffffc5f5f2816380000000000000133d3effab <|
  consChunk 288 0x7fffffffffffffeee630db87800000000000001206f623ab800000000000001a7fa2f8a6 <|
  consChunk 288 0x800000000000000a3dff4a507ffffffffffffffa2420e20c800000000000000a71adabc3 <|
  consChunk 288 0x7ffffffffffffffd56c51d8980000000000000062eeffe417ffffffffffffff94ba23f79 <|
  consChunk 288 0x80000000000000043f110c778000000000000002ef1e117f7ffffffffffffffc6630ccbd <|
  consChunk 288 0x8000000000000001144674c37ffffffffffffffcffbccfbb7fffffffffffffff879196a1 <|
  consChunk 288 0x8000000000000000a3b64ccb7ffffffffffffffd7cc3406680000000000000021f51bcf4 <|
  consChunk 288 0x8000000000000001d62fd2a680000000000000004e233ab280000000000000021a70ab3e <|
  consChunk 288 0x8000000000675c93de7c66c78000000000b6449f3cf1d0797ffffffffffffffff8f5a3cf <|
  consChunk 288 0x800000000009e0adae1e19c5800000000013e9c28e1ab68580000000001c75232ffe8831 <|
  consChunk 288 0x800000000001093284673eae8000000000035afbdd1464ce8000000000081a67b550debf <|
  consChunk 288 0x8000000000010b44d7d0de28800000000001616a8d0a5f4f800000000002eaceb58840fa <|
  consChunk 288 0x8000000000004027e914af438000000000006bb1c1abd24880000000000033fc2a02fd4a <|
  consChunk 288 0x800000000000460eab3a4d6e80000000000001db05a953398000000000007b2775f47c92 <|
  consChunk 288 0x8000000000002ae6571a1a3780000000000021e0c70b5b1e8000000000000adbd5e7b1ef <|
  consChunk 288 0x80000000000000c10d85bb178000000000002343078ec95b80000000000002bcb62163f3 <|
  consChunk 288 0x8000000000000000ba6fc6058000000000000014065680a38000000000001782f558b299 <|
  0x800000000000a70c8afe0e878000000000003361979b3332800000000000000021f13b72

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2621` pass. -/
theorem node2621_first : firstCheck 2621 node2621 = true := by
  cega

/-- The fields `13` to `24` of the node `2621` pass. -/
theorem node2621_second : fieldsCheck 13 12 2621 node2621 = true := by
  cega

/-- The stored value of the node `2622`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2622 : ℕ :=
  consChunk 288 0x7fffffffffffffe0370037ee7fffffffffffffc52dc06512800000000000001380aa0a6c <|
  consChunk 288 0x7fffffffffffffeeab06cabd80000000000000124408f243800000000000001adb0645e8 <|
  consChunk 288 0x800000000000000a615e2bca7ffffffffffffffa0f14e478800000000000000a94c43e0f <|
  consChunk 288 0x7ffffffffffffffd4d3a5d8980000000000000064458db6c7ffffffffffffff934dbd490 <|
  consChunk 288 0x80000000000000044e072e8d8000000000000002f91fbf5d7ffffffffffffffc5a460218 <|
  consChunk 288 0x800000000000000117b7a3947ffffffffffffffcf589406b7fffffffffffffff86265be6 <|
  consChunk 288 0x8000000000000000a5f5d0d87ffffffffffffffd73cd19f38000000000000002267551e6 <|
  consChunk 288 0x8000000000000001dc9bf6ba80000000000000004f222690800000000000000221794973 <|
  consChunk 288 0x800000000068b16d572010ff8000000000b789b279caa24c7ffffffffffffffff9017859 <|
  consChunk 288 0x80000000000a01b7e7d415c08000000000142c7c53693f6580000000001cd3c27b80ac33 <|
  consChunk 288 0x8000000000010cafb1fa041f800000000003663cbf6bf76980000000000835ac1ca1df6e <|
  consChunk 288 0x8000000000010eccb8a1ac6e80000000000166120e17531c800000000002f4a34425f288 <|
  consChunk 288 0x80000000000040fcfa05ee718000000000006d1e7ce75a2880000000000034b13bd45e73 <|
  consChunk 288 0x80000000000046fa0a235feb80000000000001e11091063e8000000000007ccc4ea1174a <|
  consChunk 288 0x8000000000002b7a8ccde1f08000000000002250af6ad0188000000000000b021bbd5d9c <|
  consChunk 288 0x80000000000000c359b758e680000000000023b94323347c80000000000002c5b7a71f8d <|
  consChunk 288 0x8000000000000000bd41d64e80000000000000147739f00c80000000000017d25af453df <|
  0x800000000000a769dd8deb23800000000000339958638f3f8000000000000000220e9483

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2622` pass. -/
theorem node2622_first : firstCheck 2622 node2622 = true := by
  cega

/-- The fields `13` to `24` of the node `2622` pass. -/
theorem node2622_second : fieldsCheck 13 12 2622 node2622 = true := by
  cega

/-- The stored value of the node `2623`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2623 : ℕ :=
  consChunk 288 0x7fffffffffffffdfcb0e21217fffffffffffffc4628b1e738000000000000013c552716f <|
  consChunk 288 0x7fffffffffffffee6ec72542800000000000001282345865800000000000001b37f4c6df <|
  consChunk 288 0x800000000000000a857550397ffffffffffffff9f9a5718f800000000000000ab890a89b <|
  consChunk 288 0x7ffffffffffffffd43706cc180000000000000065a38c39d7ffffffffffffff91d916caa <|
  consChunk 288 0x80000000000000045d5367738000000000000003034080fd7ffffffffffffffc4e0e39ec <|
  consChunk 288 0x80000000000000011b4c97437ffffffffffffffceb21d0ce7fffffffffffffff84c75236 <|
  consChunk 288 0x8000000000000000a82f1a427ffffffffffffffd6a9fe06680000000000000022dae471b <|
  consChunk 288 0x8000000000000001e323f5ee80000000000000005016208a800000000000000228a4bb4e <|
  consChunk 288 0x80000000006a0be12cdddc788000000000b8d1f7873594117ffffffffffffffff919ec35 <|
  consChunk 288 0x80000000000a23866e70b6de8000000000147095ad15cbb480000000001d34455aed7ab7 <|
  consChunk 288 0x8000000000011040a363b14580000000000371ce784d66b2800000000008519594e64ba0 <|
  consChunk 288 0x800000000001127091eaa1208000000000016ae048817791800000000002febe47a95e82 <|
  consChunk 288 0x80000000000041d462d798e08000000000006e98fc49d9a9800000000000356d25754c39 <|
  consChunk 288 0x80000000000047ebc31bc5f980000000000001e6b8ced4298000000000007e7ea9c06bb8 <|
  consChunk 288 0x8000000000002c13f0f55b5480000000000022c1cb994ded8000000000000b2ac5d1436f <|
  consChunk 288 0x80000000000000c569a8829580000000000024329da3404f80000000000002ce5daa8fac <|
  consChunk 288 0x8000000000000000c01f18348000000000000014e12ec4e4800000000000182361594198 <|
  0x800000000000a7c7767b85cc80000000000033d1621a69798000000000000000222c07ed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2623` pass. -/
theorem node2623_first : firstCheck 2623 node2623 = true := by
  cega

/-- The fields `13` to `24` of the node `2623` pass. -/
theorem node2623_second : fieldsCheck 13 12 2623 node2623 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
