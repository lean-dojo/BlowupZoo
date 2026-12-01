/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0468
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3840` to `3847` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3840` to `3847`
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

* `node3840` to `node3847`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3840_first`, `_second` to `node3847_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3840`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3840 : ℕ :=
  consChunk 288 0x7ffffffffffffccbce83868e7ffffffffffffc570ecbe3d980000000000003a8db90fc21 <|
  consChunk 288 0x7ffffffffffffe6c3c3ecd7280000000000001f5d8b460f18000000000000279ad7546e4 <|
  consChunk 288 0x80000000000000ee000565c37fffffffffffff9bf1b80371800000000000012d875b0337 <|
  consChunk 288 0x7fffffffffffffbbd7b5f6ef800000000000007ef0e9f6ec7fffffffffffff4e7835615c <|
  consChunk 288 0x800000000000005798497b428000000000000050cf61b7207fffffffffffffa2182ad0e9 <|
  consChunk 288 0x80000000000000174b3a06337fffffffffffffa9317515367fffffffffffffe64839a66a <|
  consChunk 288 0x8000000000000012658fd6cd7fffffffffffffcf7277ffe2800000000000003e29dce2bc <|
  consChunk 288 0x80000000000000240f605032800000000000000ad46272848000000000000034b6faa2c7 <|
  consChunk 288 0x800000040c3c8536bb6fc78680000003ee5785299c94f7827ffffffffffffff9e37d01fa <|
  consChunk 288 0x8000000173da73685d1e7c858000000220ed2035f281ec23800000034b35d866a266c45e <|
  consChunk 288 0x8000000011e8d01e2a9de5d3800000009e570d70f8d18fa580000001054605d77e3e963d <|
  consChunk 288 0x800000001f5ae3f3b43b1666800000003dd14d9e64cf2e8180000000696c0fcd08bd90ea <|
  consChunk 288 0x800000000600b77fe100c22280000000109ebb817c470c828000000009ee37451f415852 <|
  consChunk 288 0x8000000009f1f871481a32e48000000000d0e991f7ccb970800000000c8d25815626587a <|
  consChunk 288 0x8000000003a9f4644c4151cb80000000054c636eb7cfd766800000000189f17d2a82482d <|
  consChunk 288 0x8000000000727d2ca1212b7080000000047a16b16cd591508000000000a844179a05ccfd <|
  consChunk 288 0x800000000000000018011bf280000000004e9261a7e847a280000000028e1a4f81c7faad <|
  0x800000000006fefe008dcdae800000000006fe43262b7c658000000000000000018cf1a5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3840` pass. -/
theorem node3840_first : firstCheck 3840 node3840 = true := by
  cega

/-- The fields `13` to `24` of the node `3840` pass. -/
theorem node3840_second : fieldsCheck 13 12 3840 node3840 = true := by
  cega

/-- The stored value of the node `3841`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3841 : ℕ :=
  consChunk 288 0x7ffffffffffffccb3f6680767ffffffffffffc570bad2d7680000000000003a88d6ddb31 <|
  consChunk 288 0x7ffffffffffffe6b0e1cee9a80000000000001f6fb408359800000000000027a9e925bb1 <|
  consChunk 288 0x80000000000000eeeef473d07fffffffffffff9b938c7508800000000000012e9743441b <|
  consChunk 288 0x7fffffffffffffbb7dbf0174800000000000007f799102bc7fffffffffffff4db6b28996 <|
  consChunk 288 0x8000000000000057ed0783408000000000000050ae96afd97fffffffffffffa1b29e4842 <|
  consChunk 288 0x8000000000000017722820bf7fffffffffffffa8e9d5734f7fffffffffffffe6594943c4 <|
  consChunk 288 0x800000000000001292d8a7247fffffffffffffcf3665535d800000000000003e769efa6a <|
  consChunk 288 0x80000000000000244e1b5879800000000000000b06d7107680000000000000350bca566b <|
  consChunk 288 0x8000000408092e3da33fbb0280000003ea1df4bcef2669f67ffffffffffffff9ae2f4b37 <|
  consChunk 288 0x8000000172b1dc06317038fc800000021f066448b0a6864d800000034800a483027ffb68 <|
  consChunk 288 0x8000000011e20e0272ae6693800000009e0ba15dfec776bc8000000104976e9a22c8a2ae <|
  consChunk 288 0x800000001f6f35b591683467800000003ddf2d07935816d08000000069594c7f918b4ad6 <|
  consChunk 288 0x8000000005f91806f0e1df748000000010b3aed2feba8e798000000009f8c26b27219df5 <|
  consChunk 288 0x8000000009f52cffa26416668000000000d101db0d1dcd31800000000c9c81f0689a3bbe <|
  consChunk 288 0x8000000003af8c4c4cbfa2c680000000054901ec41eb2d90800000000190d675ed88ed80 <|
  consChunk 288 0x8000000000723f855ee45e95800000000479d5887cc17c1b8000000000a77ecc67768828 <|
  consChunk 288 0x800000000000000017da90b780000000004edd806280cba080000000028a80911cd28f51 <|
  0x800000000006f633ed8a214a800000000006f5795def334a8000000000000000018b08ae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3841` pass. -/
theorem node3841_first : firstCheck 3841 node3841 = true := by
  cega

/-- The fields `13` to `24` of the node `3841` pass. -/
theorem node3841_second : fieldsCheck 13 12 3841 node3841 = true := by
  cega

/-- The stored value of the node `3842`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3842 : ℕ :=
  consChunk 288 0x7ffffffffffffccacb7937487ffffffffffffc572668771c80000000000003a82226be9f <|
  consChunk 288 0x7ffffffffffffe69edbd308480000000000001f80c6e024e800000000000027b79fdfda9 <|
  consChunk 288 0x80000000000000efd690aea77fffffffffffff9b389371f6800000000000012f9d44764a <|
  consChunk 288 0x7fffffffffffffbb2587238c800000000000007ffed9a6d77fffffffffffff4cfa45f9b0 <|
  consChunk 288 0x80000000000000583f99406980000000000000508ac5d1107fffffffffffffa14f49f112 <|
  consChunk 288 0x800000000000001799a9b17a7fffffffffffffa8a523be6c7fffffffffffffe66c542ade <|
  consChunk 288 0x8000000000000012be13ce9c7fffffffffffffcefabe7e87800000000000003ec0414808 <|
  consChunk 288 0x80000000000000248d2afae7800000000000000b377deaeb80000000000000355fdb23bb <|
  consChunk 288 0x8000000403d13a1eaa94342180000003e5dfd1d56beb8ca47ffffffffffffff97a284977 <|
  consChunk 288 0x8000000171873a79cc4c3d21800000021d1d408ce27d27498000000344c7e1f0e73100af <|
  consChunk 288 0x8000000011db0cc186c98148800000009dbe54800c5225f88000000103e6c5883a7d81ba <|
  consChunk 288 0x800000001f82e0c3198bb4f2800000003debbef83cd01927800000006944be6bb37a3ac5 <|
  consChunk 288 0x8000000005f167bf3f1f04dd8000000010c8727daa5c3cc9800000000a031dcb1c4c9001 <|
  consChunk 288 0x8000000009f872a14062bd968000000000d11f3e47b26776800000000cabe756c3d0f649 <|
  consChunk 288 0x8000000003b56c2f52ff9dbc800000000545a2622b6bf523800000000197e35c03235ffd <|
  consChunk 288 0x800000000071ee20f73a63fc800000000479f1ff8b4147e58000000000a6b06f48a502ef <|
  consChunk 288 0x800000000000000017b3c4fa80000000004f15c759361f3a800000000287346d31634c14 <|
  0x800000000006ed65e8af7814800000000006ecaba74de98d800000000000000001891d80

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3842` pass. -/
theorem node3842_first : firstCheck 3842 node3842 = true := by
  cega

/-- The fields `13` to `24` of the node `3842` pass. -/
theorem node3842_second : fieldsCheck 13 12 3842 node3842 = true := by
  cega

/-- The stored value of the node `3843`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3843 : ℕ :=
  consChunk 288 0x7ffffffffffffcca730a125f7ffffffffffffc575f4805cd80000000000003a799785946 <|
  consChunk 288 0x7ffffffffffffe68db63980c80000000000001f90bf53953800000000000027c3f6d94e5 <|
  consChunk 288 0x80000000000000f0b6a5df257fffffffffffff9ae0e17c7a80000000000001309923c446 <|
  consChunk 288 0x7fffffffffffffbacf232e2a800000000000008080a2de7c7fffffffffffff4c431aec9a <|
  consChunk 288 0x80000000000000588fe50f17800000000000005063ee56837fffffffffffffa0ee499c3b <|
  consChunk 288 0x8000000000000017c1ad748b7fffffffffffffa8637422dc7fffffffffffffe68152f316 <|
  consChunk 288 0x8000000000000012e73f3a427fffffffffffffcebf99a94e800000000000003f06b75865 <|
  consChunk 288 0x8000000000000024cc7f5c07800000000000000b6652184c8000000000000035b315853f <|
  consChunk 288 0x80000003ff9459d3cb947f8280000003e19cd26a88c1a7fe7ffffffffffffff947726eac <|
  consChunk 288 0x80000001705a726b0f4a6077800000021b31886c803b4aba80000003418b4bf8345dba54 <|
  consChunk 288 0x8000000011d3cb44bce2c40e800000009d6f1d4baf250402800000010333f94d9e63e8fd <|
  consChunk 288 0x800000001f95de626357956a800000003df6fb9c507e4a1b80000000692e5da894c3f34d <|
  consChunk 288 0x8000000005e9a68cdd90aa3a8000000010dd008607b5eea9800000000a0d46710af08ec2 <|
  consChunk 288 0x8000000009fbc5a7f588651a8000000000d142593572eb80800000000cbb506cef131dae <|
  consChunk 288 0x8000000003bb9217dde0e0f1800000000542445ae885428f80000000019f17c110de15d6 <|
  consChunk 288 0x80000000007189fd9fdb847e80000000047a6a0b88d52f9b8000000000a5da6babfe1b1c <|
  consChunk 288 0x8000000000000000178cb98880000000004f3b3820db049d800000000284362d35ce5526 <|
  0x800000000006e493a406cdd8800000000006e3d9b44ab52a800000000000000001873022

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3843` pass. -/
theorem node3843_first : firstCheck 3843 node3843 = true := by
  cega

/-- The fields `13` to `24` of the node `3843` pass. -/
theorem node3843_second : fieldsCheck 13 12 3843 node3843 = true := by
  cega

/-- The stored value of the node `3844`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3844 : ℕ :=
  consChunk 288 0x7ffffffffffffcca3680f2017ffffffffffffc57b6b0815b80000000000003a6f3061259 <|
  consChunk 288 0x7ffffffffffffe67d766cf5f80000000000001f9f97a55f9800000000000027cee8045a5 <|
  consChunk 288 0x80000000000000f18ef0fff07fffffffffffff9a8c90c81580000000000001318a963280 <|
  consChunk 288 0x7fffffffffffffba7aae36078000000000000080fec18f0c7fffffffffffff4b916966fc <|
  consChunk 288 0x8000000000000058ddc9f5c180000000000000503a0ef2707fffffffffffffa08fc19af2 <|
  consChunk 288 0x8000000000000017ea1ce7e07fffffffffffffa824df616a7fffffffffffffe6983b7ba9 <|
  consChunk 288 0x80000000000000130e5b56d77fffffffffffffce851266a5800000000000003f49f419dd <|
  consChunk 288 0x80000000000000250c05a0d5800000000000000b935185448000000000000036055e048b <|
  consChunk 288 0x80000003fb5208350c92f18780000003dd547a67720bdd5b7ffffffffffffff91615bc0b <|
  consChunk 288 0x800000016f2b4b88e371d3ed800000021942eb12983aec3b800000033e4a6c7fc60eb48c <|
  consChunk 288 0x8000000011cc46bd4d326984800000009d1de38d0772950780000001027ee2ac67a765b8 <|
  consChunk 288 0x800000001fa8244880deddc8800000003e00d46f30b9edb780000000691617b0c7d7690b <|
  consChunk 288 0x8000000005e1d45f38fb34ed8000000010f150e59469ebab800000000a1738325633036f <|
  consChunk 288 0x8000000009ff2186622d9d588000000000d16c0af366f8b0800000000ccab662c80145f5 <|
  consChunk 288 0x8000000003c1fb954901ecd980000000053ee76632d4ba178000000001a6730d0518fe14 <|
  consChunk 288 0x8000000000711477da81ad3680000000047b3b226c7030bd8000000000a4fe848146630e <|
  consChunk 288 0x800000000000000017656f3a80000000004f4e167f99494180000000028185cc603004b7 <|
  0x800000000006dbbc6b03a4d2800000000006db02d05320ba80000000000000000185409e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3844` pass. -/
theorem node3844_first : firstCheck 3844 node3844 = true := by
  cega

/-- The fields `13` to `24` of the node `3844` pass. -/
theorem node3844_second : fieldsCheck 13 12 3844 node3844 = true := by
  cega

/-- The stored value of the node `3845`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3845 : ℕ :=
  consChunk 288 0x7ffffffffffffcca16496b4b7ffffffffffffc582d09f9a780000000000003a62e7033f1 <|
  consChunk 288 0x7ffffffffffffe66e221870480000000000001fad49daaf5800000000000027d86d17ce5 <|
  consChunk 288 0x80000000000000f25f2b1f7b7fffffffffffff9a3bbcf8e08000000000000132714ce0d8 <|
  consChunk 288 0x7fffffffffffffba2845406a800000000000008179079f137fffffffffffff4ae56d1397 <|
  consChunk 288 0x80000000000000592924cedb80000000000000500d26ed427fffffffffffffa033d8e030 <|
  consChunk 288 0x800000000000001812df72387fffffffffffffa7e97f1e447fffffffffffffe6b1021fc0 <|
  consChunk 288 0x8000000000000013336a40157fffffffffffffce4b46186c800000000000003f89eb36db <|
  consChunk 288 0x80000000000000254baa1a7f800000000000000bbe7bf539800000000000003656983020 <|
  consChunk 288 0x80000003f709a13ee2beb88a80000003d906314f3680a2147ffffffffffffff8e618903f <|
  consChunk 288 0x800000016df97d18921b1d1e80000002175102b9db1e5d7c800000033b04b138eade4c64 <|
  consChunk 288 0x8000000011c47b4a7a14731b800000009cca8610fda8b2238000000101c74d45bb259051 <|
  consChunk 288 0x800000001fb9a5b7814173d0800000003e093685f6d8de2e8000000068fbd3485537e18f <|
  consChunk 288 0x8000000005d9f12a5a85612b8000000011055a10c48e2107800000000a20ee0609a03c3d <|
  consChunk 288 0x800000000a02811fb5ff30a58000000000d19d3f86ec1c2f800000000cda1147234f98bc <|
  consChunk 288 0x8000000003c8a5d18ff7211680000000053b8b12b913fc938000000001adf463c4f02917 <|
  consChunk 288 0x8000000000708f2b318f70fa80000000047c625bcea290948000000000a41eabedce56e4 <|
  consChunk 288 0x8000000000000000173de6e880000000004f4eda3d09dbd980000000027f2303d67a04f3 <|
  0x800000000006d2df5de0f11a800000000006d2261b9c2400800000000000000001834efc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3845` pass. -/
theorem node3845_first : firstCheck 3845 node3845 = true := by
  cega

/-- The fields `13` to `24` of the node `3845` pass. -/
theorem node3845_second : fieldsCheck 13 12 3845 node3845 = true := by
  cega

/-- The stored value of the node `3846`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3846 : ℕ :=
  consChunk 288 0x7ffffffffffffcca12bc26267ffffffffffffc58c2a81cb380000000000003a54b6ad7b9 <|
  consChunk 288 0x7ffffffffffffe65fbe2f8ad80000000000001fb9d0cde1f800000000000027e080c561c <|
  consChunk 288 0x80000000000000f3271511f87fffffffffffff99ee7e95e980000000000001334d021e01 <|
  consChunk 288 0x7fffffffffffffb9d80288c58000000000000081ef4bac227fffffffffffff4a3f5b5ef4 <|
  consChunk 288 0x800000000000005971d5e6c6800000000000004fdd372b797fffffffffffff9fdab295ca <|
  consChunk 288 0x80000000000000183bddee3b7fffffffffffffa7b169fe167fffffffffffffe6cb9b33ad <|
  consChunk 288 0x8000000000000013566eac217fffffffffffffce12500593800000000000003fc692522e <|
  consChunk 288 0x80000000000000258b5a7024800000000000000be7d1c18e8000000000000036a6a9a94e <|
  consChunk 288 0x80000003f2ba7ff7d65466a280000003d4b15dfa688e81fc7ffffffffffffff8b780a9ed <|
  consChunk 288 0x800000016cc4bd11573474e680000002155b687a886beb258000000337b986d745fb4bb7 <|
  consChunk 288 0x8000000011bc64ddb3cbac95800000009c74e25218e828b380000001010d0342c44c8439 <|
  consChunk 288 0x800000001fca55317ef4652d800000003e100de4714640158000000068df75ef34014e26 <|
  consChunk 288 0x8000000005d1fcdf2839764980000000111911d5a2a24fbd800000000a2a62918b81a85d <|
  consChunk 288 0x800000000a05df35ff4f9fa48000000000d1d6b6204228ce800000000ce958ad89e7e175 <|
  consChunk 288 0x8000000003cf8db8ed02a0cc8000000005382ee65986ef0e8000000001b59a94fcb9c44d <|
  consChunk 288 0x80000000006ffbc853af224880000000047ddc9ea338e8458000000000a33cd0992f1a99 <|
  consChunk 288 0x80000000000000001716217180000000004f3e192da0a2ce80000000027d0d5bb0b21b5a <|
  0x800000000006c9fba0eb49ac800000000006c942ba6c648a800000000000000001815b43

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3846` pass. -/
theorem node3846_first : firstCheck 3846 node3846 = true := by
  cega

/-- The fields `13` to `24` of the node `3846` pass. -/
theorem node3846_second : fieldsCheck 13 12 3846 node3846 = true := by
  cega

/-- The stored value of the node `3847`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3847 : ℕ :=
  consChunk 288 0x7ffffffffffffcca2c0c49487ffffffffffffc5977b6c9df80000000000003a449d09559 <|
  consChunk 288 0x7ffffffffffffe6524e1ea7080000000000001fc529134de800000000000027e71fba21f <|
  consChunk 288 0x80000000000000f3e681678e7fffffffffffff99a4e72c4280000000000001341d847449 <|
  consChunk 288 0x7fffffffffffffb989f966a98000000000000082616fb1b27fffffffffffff499f5af9c0 <|
  consChunk 288 0x8000000000000059b7c5d524800000000000004faa42e1177fffffffffffff9f84688ab7 <|
  consChunk 288 0x80000000000000186505d4d57fffffffffffffa77cb0693e7fffffffffffffe6e7fc7867 <|
  consChunk 288 0x8000000000000013776acf437fffffffffffffcdda45fb66800000000000003fffe1e0ea <|
  consChunk 288 0x8000000000000025cb074ee9800000000000000c0f529d838000000000000036f57ca153 <|
  consChunk 288 0x80000003ee641c5bb61aebaf80000003d055824e75f170447ffffffffffffff88a5425ab <|
  consChunk 288 0x800000016b8ccf6dddc4de00800000021361c8381919d7078000000334687452adbc6f9c <|
  consChunk 288 0x8000000011b4002a595c0ae9800000009c1cdc7707ccccb380000001004fd94a6fddecb5 <|
  consChunk 288 0x800000001fda2661b5c4e12a800000003e1549216e7cec958000000068c0e9acb11af7e7 <|
  consChunk 288 0x8000000005c9f764613b82b380000000112c6e63070a8ee8800000000a3390cb28808c0b <|
  consChunk 288 0x800000000a0936defb0dc5788000000000d218cf3909ce15800000000cf8846e5ed67599 <|
  consChunk 288 0x8000000003d6b02ae0ce2ef5800000000534d256a9b5edf98000000001bd641a09119026 <|
  consChunk 288 0x80000000006f5be9c29523f580000000047fa6d24e834e8d8000000000a25aabb0e7e7f1 <|
  consChunk 288 0x800000000000000016ee1fb080000000004f1c6e710c76a180000000027b443d4053b96a <|
  0x800000000006c1108ddf217e800000000006c058067a7d138000000000000000017f657c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3847` pass. -/
theorem node3847_first : firstCheck 3847 node3847 = true := by
  cega

/-- The fields `13` to `24` of the node `3847` pass. -/
theorem node3847_second : fieldsCheck 13 12 3847 node3847 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
