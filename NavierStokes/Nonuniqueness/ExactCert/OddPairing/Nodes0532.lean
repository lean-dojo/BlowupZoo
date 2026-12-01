/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0520
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4256` to `4263` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4256` to `4263`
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

* `node4256` to `node4263`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4256_first`, `_second` to `node4263_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4256`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4256 : ℕ :=
  consChunk 288 0x7ffffffffffffe62e1732b767ffffffffffffdf2e0d8eada800000000000022cc98862f8 <|
  consChunk 288 0x7fffffffffffff87b0f3af1080000000000000b3528234fc80000000000001108364fc04 <|
  consChunk 288 0x800000000000003d28ab4bcd7fffffffffffffe6e1f23c49800000000000004d61f6a88d <|
  consChunk 288 0x7fffffffffffffe8af6cef7b800000000000002cfd452fed7fffffffffffffcd1cc7467c <|
  consChunk 288 0x800000000000002640c45aeb800000000000002ae004e7747fffffffffffffd77d58624a <|
  consChunk 288 0x800000000000000d43982f277fffffffffffffdfda8b5e0b7ffffffffffffffa99cccc00 <|
  consChunk 288 0x8000000000000000c9b744487fffffffffffffef2df0065a800000000000000c6cb197a7 <|
  consChunk 288 0x8000000000000006ffa561f180000000000000008f0abe02800000000000000b22c49fdd <|
  consChunk 288 0x800000076cc319ae2ccf344480000007858f9a408800a1007ffffffffffffffef42cb39e <|
  consChunk 288 0x80000001f75f25a585487c7980000003408fe297ecf6e34c800000059ae0187251be5414 <|
  consChunk 288 0x80000000125deab39739fa6d80000000a8aa7586061da6808000000138e02ccae5107079 <|
  consChunk 288 0x8000000020526388b2b95ec4800000003ba0fee19858422380000000682b29400f231dce <|
  consChunk 288 0x800000000bdd820aecae7b5b800000001372e4d676291a758000000009d71ca5c48a5818 <|
  consChunk 288 0x800000000f81ae37a0f1b9078000000000ead361d5fa8cd780000000113cfe823a5e3744 <|
  consChunk 288 0x800000000627d131764b776b8000000006b2eb3e6f970538800000000218bb787ef5f96f <|
  consChunk 288 0x80000000002d9db4f67bf25f8000000006113124bdc488af8000000000535c1a334faac9 <|
  consChunk 288 0x80000000000000001f4e4c76800000000022fba6ced74a238000000002dea8ff241bee6d <|
  0x80000000000795e4df2cb481800000000007958e968f8f9d8000000000000000025c3919

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4256` pass. -/
theorem node4256_first : firstCheck 4256 node4256 = true := by
  cega

/-- The fields `13` to `24` of the node `4256` pass. -/
theorem node4256_second : fieldsCheck 13 12 4256 node4256 = true := by
  cega

/-- The stored value of the node `4257`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4257 : ℕ :=
  consChunk 288 0x7ffffffffffffe6e0caf00687ffffffffffffdfee0966e6780000000000002213cc85ee0 <|
  consChunk 288 0x7fffffffffffff8da0e430de80000000000000abe1176c02800000000000010762ac0876 <|
  consChunk 288 0x800000000000003a10ea11657fffffffffffffe840ebd14280000000000000492230c8c5 <|
  consChunk 288 0x7fffffffffffffe989d989eb800000000000002b7b701bce7fffffffffffffcf43ddead9 <|
  consChunk 288 0x8000000000000024f2e833418000000000000029da57d3e37fffffffffffffd8b560d8fa <|
  consChunk 288 0x800000000000000cc04a40be7fffffffffffffe13d6e55d47ffffffffffffffaedc4d603 <|
  consChunk 288 0x8000000000000000a5eb1c277ffffffffffffff0200e63b3800000000000000b7a2656cb <|
  consChunk 288 0x8000000000000006875061b28000000000000000875ac935800000000000000a4356567d <|
  consChunk 288 0x800000076e88df94c567329c80000007888e0f59c557f9687ffffffffffffffefa6323f9 <|
  consChunk 288 0x80000001f600d182eb1219e3800000033f4fb5244ac57b44800000059aa49a07a3da01d9 <|
  consChunk 288 0x80000000124c5b7aae1fc28e80000000a806b01fe2861c198000000137c4f07dd8fddd43 <|
  consChunk 288 0x80000000204d7dd81bcb6d10800000003b8445b513f42e6f8000000067d946dc272f3d29 <|
  consChunk 288 0x800000000bdd46e8d69db5ce800000001373bc4ac0307d598000000009d5482db8aa6981 <|
  consChunk 288 0x800000000f797c54455a28428000000000e7d4cfc1ccf23e80000000113d0b61a9df2955 <|
  consChunk 288 0x8000000006233a8b8d06eded8000000006a69eba37db3e1d80000000021996610bab2d48 <|
  consChunk 288 0x80000000002d7abf5bbae87b800000000605a104fc2cfc3180000000005281666d1e64dd <|
  consChunk 288 0x80000000000000001f623d03800000000022815db1e8dd5c8000000002d9a5b3a6481a37 <|
  0x80000000000798f0c00d622c800000000007989b5d071c308000000000000000025dfdcc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4257` pass. -/
theorem node4257_first : firstCheck 4257 node4257 = true := by
  cega

/-- The fields `13` to `24` of the node `4257` pass. -/
theorem node4257_second : fieldsCheck 13 12 4257 node4257 = true := by
  cega

/-- The stored value of the node `4258`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4258 : ℕ :=
  consChunk 288 0x7ffffffffffffe794da502af7ffffffffffffe0afc66970c80000000000002159262d219 <|
  consChunk 288 0x7fffffffffffff9394096dfb80000000000000a4686b05fa80000000000000fe349c9af9 <|
  consChunk 288 0x8000000000000036f85393b87fffffffffffffe9a01a7ccb8000000000000044e17ea2ed <|
  consChunk 288 0x7fffffffffffffea664791de8000000000000029f6ade5f87fffffffffffffd16cca77f1 <|
  consChunk 288 0x8000000000000023a16eaa608000000000000028d243efec7fffffffffffffd9f127d853 <|
  consChunk 288 0x800000000000000c3b767d047fffffffffffffe2a2620d097ffffffffffffffb4139ce03 <|
  consChunk 288 0x80000000000000008283caa47ffffffffffffff1126b11a2800000000000000a8808f520 <|
  consChunk 288 0x800000000000000610bd334980000000000000007f6146358000000000000009659bb15a <|
  consChunk 288 0x8000000770386135a7bd0914800000078b781e6bb2c416687fffffffffffffff0128a1ca <|
  consChunk 288 0x80000001f49d00640296daac800000033e04c13f023fede5800000059a568b3b3e5db0f1 <|
  consChunk 288 0x80000000123ad0687b5f583d80000000a762b56b5e5d5c3c8000000136a79627634c9f63 <|
  consChunk 288 0x80000000204896ba615cb94a800000003b67cc14eae788b8800000006787c2aa300c70f3 <|
  consChunk 288 0x800000000bdcd45647d3a9ed8000000013746a83aeb42c5c8000000009d36d2ae3104111 <|
  consChunk 288 0x800000000f70ea9a4e92c1d98000000000e4dfd8c37a5aa780000000113cd33234c84ac9 <|
  consChunk 288 0x80000000061e6a82c1f803bf80000000069a4618ce2fac5a80000000021a6e7ed328089f <|
  consChunk 288 0x80000000002d507d2d524a428000000005fa0b9ded6a8f26800000000051aff1c66a2384 <|
  consChunk 288 0x80000000000000001f75f086800000000021ffd3dd0833408000000002d4cc74989e1ffe <|
  0x8000000000079c58d8feee418000000000079c0d9a3b28608000000000000000025fbdb5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4258` pass. -/
theorem node4258_first : firstCheck 4258 node4258 = true := by
  cega

/-- The fields `13` to `24` of the node `4258` pass. -/
theorem node4258_second : fieldsCheck 13 12 4258 node4258 = true := by
  cega

/-- The stored value of the node `4259`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4259 : ℕ :=
  consChunk 288 0x7ffffffffffffe84a372d96f7ffffffffffffe173365e9be8000000000000209cb2a2620 <|
  consChunk 288 0x7fffffffffffff9989d7baa9800000000000009ce927957780000000000000f4f9fcf24d <|
  consChunk 288 0x8000000000000033df2bc9687fffffffffffffeaff5eaca08000000000000040a04352d5 <|
  consChunk 288 0x7fffffffffffffeb44a0f6a580000000000000286f2002527fffffffffffffd3975ffed0 <|
  consChunk 288 0x80000000000000224c86cd708000000000000027c7db88d47fffffffffffffdb308879dc <|
  consChunk 288 0x800000000000000bb541601b7fffffffffffffe4093746c37ffffffffffffffb94303d4d <|
  consChunk 288 0x80000000000000005f74bdef7ffffffffffffff204d56bcc8000000000000009966e107a <|
  consChunk 288 0x80000000000000059becefdb800000000000000077113d8b800000000000000889b2181a <|
  consChunk 288 0x8000000771d154ba26ac50be800000078e4d7d49c0e716267fffffffffffffff08830dab <|
  consChunk 288 0x80000001f333a1df270cd3fd800000033caeeae099da49488000000599f5b67dadbca64d <|
  consChunk 288 0x80000000122948207791a5c480000000a6be7af391f0dfa7800000013588113c25080c82 <|
  consChunk 288 0x800000002043a890cce3b91f800000003b4b893ef7959032800000006736921f2ec12c78 <|
  consChunk 288 0x800000000bdc2ab716d481fe800000001374ebd6006e28058000000009d189c8463f9882 <|
  consChunk 288 0x800000000f67f78b3ffe5e7b8000000000e1f53fb747f0af80000000113c5276f30dda8b <|
  consChunk 288 0x8000000006195fb53f83471080000000068de269aeaa8b2980000000021b42123bbb4993 <|
  consChunk 288 0x80000000002d1e83dddfdb2c8000000005ee72b57f3f0339800000000050e6e4394dae56 <|
  consChunk 288 0x80000000000000001f8968218000000000217773fdd871718000000002d01e0b43fab0bc <|
  0x8000000000079fe6f6480dd88000000000079f9c88360bd98000000000000000026178c2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4259` pass. -/
theorem node4259_first : firstCheck 4259 node4259 = true := by
  cega

/-- The fields `13` to `24` of the node `4259` pass. -/
theorem node4259_second : fieldsCheck 13 12 4259 node4259 = true := by
  cega

/-- The stored value of the node `4260`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4260 : ℕ :=
  consChunk 288 0x7ffffffffffffe900d6a2b7e7ffffffffffffe2384e778d380000000000001fde7bc41a5 <|
  consChunk 288 0x7fffffffffffff9f81e7c1bb800000000000009563cfaee280000000000000ebb3667fce <|
  consChunk 288 0x8000000000000030c59b56967fffffffffffffec5ea3881a800000000000003c5ec32b24 <|
  consChunk 288 0x7fffffffffffffec24d9f3d18000000000000026e4d6c6bb7fffffffffffffd5c38831bf <|
  consChunk 288 0x8000000000000020f453ae5c8000000000000026bb2e72357fffffffffffffdc736b92eb <|
  consChunk 288 0x800000000000000b2dc7c2f27fffffffffffffe571c77a7e7ffffffffffffffbe6a9d04a <|
  consChunk 288 0x80000000000000003cb3ced77ffffffffffffff2f7261a148000000000000008a566f871 <|
  consChunk 288 0x800000000000000528da82de80000000000000006e60f4d78000000000000007afaebee7 <|
  consChunk 288 0x800000077353dc408505b66a80000007910e463ae51c18467fffffffffffffff10757ff9 <|
  consChunk 288 0x80000001f1c4d4603771b956800000033b4e5741aff418778000000599824467ef3bff84 <|
  consChunk 288 0x800000001217c39283a0941c80000000a61a0ab6d089c29380000001346676eb1eff23a7 <|
  consChunk 288 0x80000000203eb1de4106c186800000003b2f7c2cf14fd63d8000000066e5b807705c5f6c <|
  consChunk 288 0x800000000bdb4a8edc156ef58000000013753f4101cc7d6d8000000009cf9d8e98c299cb <|
  consChunk 288 0x800000000f5ea38bae1ef8008000000000df154adefa858980000000113b884c79a7bdb4 <|
  consChunk 288 0x8000000006141a452187a83580000000068174ddc55c5a6580000000021c0ff7d6f6297b <|
  consChunk 288 0x80000000002ce497c59cfcfc8000000005e2d901054e99998000000000502564131109d3 <|
  consChunk 288 0x80000000000000001f9ca507800000000020e8d05ac52ef28000000002cb9b80bcf91e69 <|
  0x800000000007a369863f7cfb800000000007a31feaf67bb6800000000000000002632ee4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4260` pass. -/
theorem node4260_first : firstCheck 4260 node4260 = true := by
  cega

/-- The fields `13` to `24` of the node `4260` pass. -/
theorem node4260_second : fieldsCheck 13 12 4260 node4260 = true := by
  cega

/-- The stored value of the node `4261`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4261 : ℕ :=
  consChunk 288 0x7ffffffffffffe9b8b1c505c7ffffffffffffe2ff081239280000000000001f1e876cf1a <|
  consChunk 288 0x7fffffffffffffa57bfeab13800000000000008dd8b4ec6480000000000000e2613bd136 <|
  consChunk 288 0x800000000000002daba9544e7fffffffffffffedbde1580780000000000000381d1cca08 <|
  consChunk 288 0x7fffffffffffffed06f3a02f800000000000002557cd45737fffffffffffffd7f148ad6e <|
  consChunk 288 0x800000000000001f98e955828000000000000025ac499bdb7fffffffffffffddb9cb3028 <|
  consChunk 288 0x800000000000000aa51cd4977fffffffffffffe6dbf6df507ffffffffffffffc38a469be <|
  consChunk 288 0x80000000000000001a39fbe97ffffffffffffff3e94138348000000000000007b5012777 <|
  consChunk 288 0x8000000000000004b779a20e8000000000000000654abb768000000000000006d79d1493 <|
  consChunk 288 0x8000000774c0826fc28b2be48000000793baf4a4966df3047fffffffffffffff18ffa558 <|
  consChunk 288 0x80000001f050e3cf96f5ae6d8000000339e36b009f6790b68000000598fcb8f47867843b <|
  consChunk 288 0x80000000120645e38aea5a9480000000a5758263355b8768800000013342fd0a8f4546af <|
  consChunk 288 0x800000002039b514fa59cb2c800000003b13ab306ab80f8d80000000669543ec3ae5bec2 <|
  consChunk 288 0x800000000bda348c4c93ce82800000001375665a70ebcf328000000009cda955f06dc07f <|
  consChunk 288 0x800000000f54f0dbb1ff56a78000000000dc3fd40429bfd480000000113a765b961ca71e <|
  consChunk 288 0x80000000060e9bd3c9af7fe6800000000674fed22bf2644180000000021cd7b1629b8029 <|
  consChunk 288 0x80000000002ca2afe15ff0038000000005d7421f16e0520280000000004f6aa12b5af475 <|
  consChunk 288 0x80000000000000001fafa87a80000000002054a02dd137c78000000002c7461d68852e23 <|
  0x800000000007a6e0fd2e9ed1800000000007a69836c4039580000000000000000264e00b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4261` pass. -/
theorem node4261_first : firstCheck 4261 node4261 = true := by
  cega

/-- The fields `13` to `24` of the node `4261` pass. -/
theorem node4261_second : fieldsCheck 13 12 4261 node4261 = true := by
  cega

/-- The stored value of the node `4262`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4262 : ℕ :=
  consChunk 288 0x7ffffffffffffea71c57d7c17ffffffffffffe3c7608efa280000000000001e5cd79d9ad <|
  consChunk 288 0x7fffffffffffffab780c975e800000000000008647f9ad8780000000000000d903aa9b9b <|
  consChunk 288 0x800000000000002a913c60d97fffffffffffffef1d1d17ca8000000000000033db4a5534 <|
  consChunk 288 0x7fffffffffffffedeafb8ca38000000000000023c7e9f3307fffffffffffffda20c219e4 <|
  consChunk 288 0x800000000000001e3a4d303980000000000000249b374bca7fffffffffffffdf03b21475 <|
  consChunk 288 0x800000000000000a1b4a44d37fffffffffffffe847b40d2c7ffffffffffffffc8a1a2080 <|
  consChunk 288 0x7ffffffffffffffff80379c57ffffffffffffff4db16111e8000000000000006c5468136 <|
  consChunk 288 0x800000000000000447b71cdd80000000000000005bccefec8000000000000006017f1481 <|
  consChunk 288 0x8000000776182036302f82aa8000000796544c7ba37adf407fffffffffffffff221dbe24 <|
  consChunk 288 0x80000001eed83e43e9ce97b980000003386eba6e58911456800000059865dcc5e7426c97 <|
  consChunk 288 0x8000000011f4d3d9ad6118d280000000a4d10e3d810ab9ae80000001321df1d8e5ea733b <|
  consChunk 288 0x800000002034b788cbadd7b8800000003af821f2b0b8a3658000000066454eab53ed1c77 <|
  consChunk 288 0x800000000bd8e98b58cf700b80000000137564a9bfbf6dae8000000009cbaeee8cbd3530 <|
  consChunk 288 0x800000000f4ae329c42cb4c18000000000d9746dfddcab43800000001139203cf8d55d43 <|
  consChunk 288 0x800000000608e72dcdf1068580000000066881d032fb662880000000021d994884850f28 <|
  consChunk 288 0x80000000002c58f132b967cc8000000005cbb25f505d8b9280000000004eb5de188075e0 <|
  consChunk 288 0x80000000000000001fc273cf80000000001fbbb5f68953198000000002c31f54e3226b7f <|
  0x800000000007aa4df2e74ac1800000000007aa06036ead54800000000000000002668c24

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4262` pass. -/
theorem node4262_first : firstCheck 4262 node4262 = true := by
  cega

/-- The fields `13` to `24` of the node `4262` pass. -/
theorem node4262_second : fieldsCheck 13 12 4262 node4262 = true := by
  cega

/-- The stored value of the node `4263`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4263 : ℕ :=
  consChunk 288 0x7ffffffffffffeb2c11869647ffffffffffffe491584074780000000000001d996b837af <|
  consChunk 288 0x7fffffffffffffb17621c06d800000000000007eb19d36a380000000000000cf9ab97c78 <|
  consChunk 288 0x80000000000000277622c2a57ffffffffffffff07c654624800000000000002f992a9d22 <|
  consChunk 288 0x7fffffffffffffeed108861e80000000000000223503f83d7fffffffffffffdc52294f14 <|
  consChunk 288 0x800000000000001cd879e4d4800000000000002387fff02f7fffffffffffffe051375555 <|
  consChunk 288 0x80000000000000099052959d7fffffffffffffe9b4f549127ffffffffffffffcdb0227d0 <|
  consChunk 288 0x7fffffffffffffffd60f16507ffffffffffffff5cc9c7e788000000000000005d63e4923 <|
  consChunk 288 0x8000000000000003d97a74ea800000000000000051e93d4e80000000000000052d4f6af2 <|
  consChunk 288 0x80000007775bb180f5ccf0d48000000798db31e7a6c370607fffffffffffffff2bc941a4 <|
  consChunk 288 0x80000001ed5b61462d2581868000000336f0ef80b9d00adf8000000597be978482e0d893 <|
  consChunk 288 0x8000000011e372ed87e9393080000000a42ce0da2a3102f38000000130f7ae6d5f36b69f <|
  consChunk 288 0x80000000202fbfc1085f6c62800000003adcee4bbbe58d458000000065f5f50675944dc4 <|
  consChunk 288 0x800000000bd76a8d9efa54648000000013753e953fb22eb98000000009c9b093743a05fb <|
  consChunk 288 0x800000000f407ed7fa58340a8000000000d6b296bdde75398000000011378a6eb2463a0c <|
  consChunk 288 0x800000000602ffba1cae0d8080000000065bff82ba89cfb680000000021e5510ccb75d73 <|
  consChunk 288 0x80000000002c07a2ca5a5e978000000005c02e64b6201d6780000000004e06753425ef72 <|
  consChunk 288 0x80000000000000001fd5086880000000001f1ef0f55f0e9f8000000002bf28a2ed3b00d3 <|
  0x800000000007adb105a3cd4b800000000007ad69ef2ef8e3800000000000000002683321

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4263` pass. -/
theorem node4263_first : firstCheck 4263 node4263 = true := by
  cega

/-- The fields `13` to `24` of the node `4263` pass. -/
theorem node4263_second : fieldsCheck 13 12 4263 node4263 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
