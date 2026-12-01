/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0313
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2600` to `2607` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2600` to `2607`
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

* `node2600` to `node2607`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2600_first`, `_second` to `node2607_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2600`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2600 : ℕ :=
  consChunk 288 0x7fffffffffffffe8349f6ed77fffffffffffffd43524709d800000000000000e7598595a <|
  consChunk 288 0x7ffffffffffffff3172efd27800000000000000dae3b2eb380000000000000140264bf51 <|
  consChunk 288 0x8000000000000007bde046167ffffffffffffffb9f33cdbd8000000000000007f32914c6 <|
  consChunk 288 0x7ffffffffffffffe00fffb848000000000000004ac42e54d7ffffffffffffffae801bd2a <|
  consChunk 288 0x80000000000000033205537d800000000000000237cda2b97ffffffffffffffd3e6f950b <|
  consChunk 288 0x8000000000000000d67bc5227ffffffffffffffdb909d69d7fffffffffffffffa3afa317 <|
  consChunk 288 0x8000000000000000799a90fb7ffffffffffffffe1d3a0cf580000000000000019c226439 <|
  consChunk 288 0x800000000000000161cbc30380000000000000003a9111f480000000000000019a2b3bde <|
  consChunk 288 0x80000000004f003ed5a55d2b80000000009dc48f84d125207ffffffffffffffff9b1fdd3 <|
  consChunk 288 0x80000000000788cb5be932b480000000000f2b5728cb58ae800000000015b7363f1f0a36 <|
  consChunk 288 0x800000000000ca0e63462ddd8000000000028fe4a5c548c88000000000062c2812c594c0 <|
  consChunk 288 0x800000000000cbdccc1dc7ac8000000000010dec577a8f2f8000000000023993e4e42493 <|
  consChunk 288 0x80000000000030d00407c88f80000000000052513052a1758000000000002775e4dca128 <|
  consChunk 288 0x8000000000003572bff5e2bd800000000000016282da4eb88000000000005dba66d7fde6 <|
  consChunk 288 0x80000000000020980185de7680000000000019cf6c55fe28800000000000084b12b1b79b <|
  consChunk 288 0x8000000000000090a900f03a8000000000001ae91621bb94800000000000020cf2e95665 <|
  consChunk 288 0x800000000000000088275e48800000000000000c37fc3e0080000000000011dfc21c4d0f <|
  0x8000000000009f9dde4e411f8000000000002f0a3fcf788780000000000000001fa1422d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2600` pass. -/
theorem node2600_first : firstCheck 2600 node2600 = true := by
  cega

/-- The fields `13` to `24` of the node `2600` pass. -/
theorem node2600_second : fieldsCheck 13 12 2600 node2600 = true := by
  cega

/-- The stored value of the node `2601`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2601 : ℕ :=
  consChunk 288 0x7fffffffffffffe7e31f142b7fffffffffffffd39cc08b16800000000000000ea8ec39b1 <|
  consChunk 288 0x7ffffffffffffff2ea374e8b800000000000000ddd12a99b800000000000001447f35fd1 <|
  consChunk 288 0x8000000000000007d8c614e47ffffffffffffffb8f71348380000000000000080e284fd9 <|
  consChunk 288 0x7ffffffffffffffdf9dd9c178000000000000004bc86b44a7ffffffffffffffad6918184 <|
  consChunk 288 0x80000000000000033d4d520d80000000000000023f7522f97ffffffffffffffd35356cc7 <|
  consChunk 288 0x8000000000000000d93082977ffffffffffffffdb13a5d6e7fffffffffffffffa2882edb <|
  consChunk 288 0x80000000000000007b4ee5ca7ffffffffffffffe168177788000000000000001a1a05e4f <|
  consChunk 288 0x800000000000000166a73de880000000000000003b58242b80000000000000019f97e82e <|
  consChunk 288 0x800000000050071221f0ca8580000000009ed9d45f80b3637ffffffffffffffff9ae0262 <|
  consChunk 288 0x800000000007a2447abe83f080000000000f5eb938cc80ea800000000016004ee192459e <|
  consChunk 288 0x800000000000ccb866acbcf7800000000002988f7128ba868000000000064120be0cff4a <|
  consChunk 288 0x800000000000ce9298423ca080000000000111803f14b0908000000000024121d41f52c8 <|
  consChunk 288 0x8000000000003174cc35881a8000000000005368eeb12b4380000000000027ff2005f471 <|
  consChunk 288 0x8000000000003627ef207d8880000000000001672c79542c8000000000005efc208c600d <|
  consChunk 288 0x8000000000002108ca5b254a8000000000001a2621dde35d8000000000000867ef4d9e31 <|
  consChunk 288 0x80000000000000927f4299fb8000000000001b44280e13308000000000000213f004cc94 <|
  consChunk 288 0x80000000000000008a33c247800000000000000c79846a57800000000000121cbab233de <|
  0x8000000000009ff625d9d2478000000000002f3cc04ccebc80000000000000001fbc6d50

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2601` pass. -/
theorem node2601_first : firstCheck 2601 node2601 = true := by
  cega

/-- The fields `13` to `24` of the node `2601` pass. -/
theorem node2601_second : fieldsCheck 13 12 2601 node2601 = true := by
  cega

/-- The stored value of the node `2602`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2602 : ℕ :=
  consChunk 288 0x7fffffffffffffe790ffa3587fffffffffffffd302cb63a4800000000000000edc8739f1 <|
  consChunk 288 0x7ffffffffffffff2bcfcfc6e800000000000000e0c29d91080000000000000148e0a9ce6 <|
  consChunk 288 0x8000000000000007f3bf9e897ffffffffffffffb7f9136e080000000000000082933ab09 <|
  consChunk 288 0x7ffffffffffffffdf2c145a38000000000000004cccef04f7ffffffffffffffac526248d <|
  consChunk 288 0x800000000000000348978c518000000000000002473799be7ffffffffffffffd2c09153d <|
  consChunk 288 0x8000000000000000dbd198407ffffffffffffffda965463e7fffffffffffffffa14ce350 <|
  consChunk 288 0x80000000000000007d17e1717ffffffffffffffe0fca629a8000000000000001a7318821 <|
  consChunk 288 0x80000000000000016b8ce83080000000000000003c30943e8000000000000001a5086bf4 <|
  consChunk 288 0x8000000000510fbd4562152c80000000009ff08de002ff967ffffffffffffffff99e34d3 <|
  consChunk 288 0x800000000007bbafe487a28680000000000f922f3abe9064800000000016498ed185720b <|
  consChunk 288 0x800000000000cf62a672cd59800000000002a1272909a849800000000006560bb9aad6fe <|
  consChunk 288 0x800000000000d13fd6a96d1b8000000000011506e2fad4a7800000000002489f77b9acb9 <|
  consChunk 288 0x800000000000321be58c1df9800000000000547ab3b5e7ff80000000000028857bfa1b28 <|
  consChunk 288 0x80000000000036dbd4607c0a800000000000016c5e0679a5800000000000603978b2c3b1 <|
  consChunk 288 0x8000000000002177a1769aad8000000000001a7e1295b72580000000000008833bdd5656 <|
  consChunk 288 0x80000000000000949f86993c8000000000001b9ea74cafa8800000000000021b7fac32e4 <|
  consChunk 288 0x80000000000000008c48214d800000000000000cc63f718d8000000000001259cfa18aac <|
  0x800000000000a04ebeca0ace8000000000002f6f8bf4496180000000000000001fd7a6ab

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2602` pass. -/
theorem node2602_first : firstCheck 2602 node2602 = true := by
  cega

/-- The fields `13` to `24` of the node `2602` pass. -/
theorem node2602_second : fieldsCheck 13 12 2602 node2602 = true := by
  cega

/-- The stored value of the node `2603`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2603 : ℕ :=
  consChunk 288 0x7fffffffffffffe73e2e06167fffffffffffffd2672e5b8d800000000000000f107abceb <|
  consChunk 288 0x7ffffffffffffff28f71971f800000000000000e3b8fb9d18000000000000014d4bba995 <|
  consChunk 288 0x80000000000000080ed868d47ffffffffffffffb6f8f3133800000000000000844572758 <|
  consChunk 288 0x7ffffffffffffffdeba5fb258000000000000004dd23a39d7ffffffffffffffab3b5e2f8 <|
  consChunk 288 0x800000000000000353e9e56480000000000000024f15262d7ffffffffffffffd22e3fdbb <|
  consChunk 288 0x8000000000000000de631e837ffffffffffffffda187502a7fffffffffffffffa0002953 <|
  consChunk 288 0x80000000000000007ef378427ffffffffffffffe0910cc9b8000000000000001acd5f354 <|
  consChunk 288 0x8000000000000001707dfd7e80000000000000003d183f988000000000000001aa7ef550 <|
  consChunk 288 0x8000000000521a7c643be92a8000000000a108c9a9f4800c7ffffffffffffffff98459ff <|
  consChunk 288 0x800000000007d51b0b13c2bf80000000000fc5ce9aee25be8000000000169311f5ef2e49 <|
  consChunk 288 0x800000000000d20e5dd4b4c7800000000002a9b24ea5e1fa8000000000066af4bdd4b548 <|
  consChunk 288 0x800000000000d3e6f54b4c528000000000011883ac393ee280000000000250129295985a <|
  consChunk 288 0x80000000000032c54cac83548000000000005587c9fc2dc28000000000002909a2458881 <|
  consChunk 288 0x800000000000378eeed6ef4a800000000000017208685bb18000000000006173a2410a49 <|
  consChunk 288 0x80000000000021e5021c60b78000000000001ad73bbd6a16800000000000089d3abcca5f <|
  consChunk 288 0x800000000000009700cdb8918000000000001bf8d03b9c41800000000000022391a28fb5 <|
  consChunk 288 0x80000000000000008e649c28800000000000000d1d39f47380000000000012971a41721b <|
  0x800000000000a0a7924cc91f8000000000002fa2923bbd7180000000000000001ff2f9cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2603` pass. -/
theorem node2603_first : firstCheck 2603 node2603 = true := by
  cega

/-- The fields `13` to `24` of the node `2603` pass. -/
theorem node2603_second : fieldsCheck 13 12 2603 node2603 = true := by
  cega

/-- The stored value of the node `2604`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2604 : ℕ :=
  consChunk 288 0x7fffffffffffffe6ea837fc27fffffffffffffd1c9be98ce800000000000000f44eac79f <|
  consChunk 288 0x7ffffffffffffff261770827800000000000000e6b63c1e880000000000000151c298a7e <|
  consChunk 288 0x80000000000000082a29075c7ffffffffffffffb5f619e5580000000000000085faca3d0 <|
  consChunk 288 0x7ffffffffffffffde480f6908000000000000004ed962d157ffffffffffffffaa22b7d7e <|
  consChunk 288 0x80000000000000035f510d388000000000000002570d91627ffffffffffffffd19b7a2dc <|
  consChunk 288 0x8000000000000000e0ee506b7ffffffffffffffd999987147fffffffffffffff9ea7856f <|
  consChunk 288 0x800000000000000080dcdd827ffffffffffffffe024c0dfc8000000000000001b28d68fd <|
  consChunk 288 0x8000000000000001757ce57980000000000000003e0a3d078000000000000001b00032d1 <|
  consChunk 288 0x80000000005327d0d3dfc6f68000000000a222b73fc769f67ffffffffffffffff9648150 <|
  consChunk 288 0x800000000007eea56e4d131a80000000000ff9c82db3e502800000000016dd18d20d01ee <|
  consChunk 288 0x800000000000d4be688890fe800000000002b240474bae9b8000000000067ff6e0458044 <|
  consChunk 288 0x800000000000d68daa17fc6d8000000000011bfeb948f84780000000000257889953c4da <|
  consChunk 288 0x8000000000003370f0ec30c680000000000056934ba1876f800000000000298d1f05495a <|
  consChunk 288 0x80000000000038426ac05a66800000000000017805be837a80000000000062ad6c3cce56 <|
  consChunk 288 0x80000000000022520cd70e5a8000000000001b3192c5914b80000000000008b68d9a68f2 <|
  consChunk 288 0x80000000000000998d4cf0a78000000000001c5332c5effb800000000000022bfe6096f4 <|
  consChunk 288 0x80000000000000009089542f800000000000000d7bc585fe80000000000012d4d3fb8a31 <|
  0x800000000000a1008bb4ba4f8000000000002fd5c7fdfa7e8000000000000000200e6eb4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2604` pass. -/
theorem node2604_first : firstCheck 2604 node2604 = true := by
  cega

/-- The fields `13` to `24` of the node `2604` pass. -/
theorem node2604_second : fieldsCheck 13 12 2604 node2604 = true := by
  cega

/-- The stored value of the node `2605`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2605 : ℕ :=
  consChunk 288 0x7fffffffffffffe695cd2e287fffffffffffffd12a44acf7800000000000000f7a06d614 <|
  consChunk 288 0x7ffffffffffffff232e584f4800000000000000e9bcf9eac800000000000001564825171 <|
  consChunk 288 0x800000000000000845d227b27ffffffffffffffb4efbf09280000000000000087b569ceb <|
  consChunk 288 0x7ffffffffffffffddd43dd558000000000000004fe3dba277ffffffffffffffa906a918a <|
  consChunk 288 0x80000000000000036addee1280000000000000025f206b537ffffffffffffffd10708ec7 <|
  consChunk 288 0x8000000000000000e37f9bd67ffffffffffffffd9192ab0e7fffffffffffffff9d4a6b99 <|
  consChunk 288 0x800000000000000082cd8bb37ffffffffffffffdfb709c848000000000000001b85780e7 <|
  consChunk 288 0x80000000000000017a8cbd7180000000000000003effe8628000000000000001b5926102 <|
  consChunk 288 0x8000000000543867ec05e8028000000000a33e9f012043587ffffffffffffffff94429ea <|
  consChunk 288 0x800000000008087a2094d4f38000000000102e5e40f3ba3a80000000001727fb6fc72edc <|
  consChunk 288 0x800000000000d776ad5b10fe800000000002bae626a4c7b68000000000069536fee9597c <|
  consChunk 288 0x800000000000d93bc059edd98000000000011f83292bb3bc8000000000025f13e3e05e96 <|
  consChunk 288 0x800000000000341eb931182d80000000000057a17a434dca8000000000002a120cfce52d <|
  consChunk 288 0x80000000000038f7e30709d2800000000000017e20f3863680000000000063eaaaab186d <|
  consChunk 288 0x80000000000022c04a9895ff8000000000001b8d084081eb80000000000008d0126e6702 <|
  consChunk 288 0x800000000000009c26ac88cd8000000000001cae948d1ff180000000000002348f20b5ff <|
  consChunk 288 0x800000000000000092b66b46800000000000000dddcc0e2f80000000000013134aaa857c <|
  0x800000000000a159a65ae03d80000000000030092a15b72e8000000000000000202a07e1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2605` pass. -/
theorem node2605_first : firstCheck 2605 node2605 = true := by
  cega

/-- The fields `13` to `24` of the node `2605` pass. -/
theorem node2605_second : fieldsCheck 13 12 2605 node2605 = true := by
  cega

/-- The stored value of the node `2606`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2606 : ℕ :=
  consChunk 288 0x7fffffffffffffe63fd64ad97fffffffffffffd0888712c8800000000000000fb000164f <|
  consChunk 288 0x7ffffffffffffff20393b496800000000000000eccfea1c08000000000000015adf5d850 <|
  consChunk 288 0x800000000000000861f5c7367ffffffffffffffb3e511a5f80000000000000089778f7a4 <|
  consChunk 288 0x7ffffffffffffffdd5dfc4df80000000000000050f326f8a7ffffffffffffffa7e55907c <|
  consChunk 288 0x800000000000000376a224808000000000000002674d34e37ffffffffffffffd06fa78e2 <|
  consChunk 288 0x8000000000000000e623f7a07ffffffffffffffd89691d127fffffffffffffff9bf0a270 <|
  consChunk 288 0x800000000000000084beb1097ffffffffffffffdf47275d48000000000000001be33c410 <|
  consChunk 288 0x80000000000000017fb0b8c980000000000000003ff252dc8000000000000001bb3bfdb6 <|
  consChunk 288 0x8000000000554cf7d98b8b298000000000a45cd38d4810017ffffffffffffffff9291462 <|
  consChunk 288 0x80000000000822c6a8de9fa280000000001063d6b320b1408000000000177416ee505ebe <|
  consChunk 288 0x800000000000da3b4c4c1287800000000002c3ba2e9fcd43800000000006aadbf12a84c2 <|
  consChunk 288 0x800000000000dbf96d7df389800000000001231cb891919180000000000266c7c3339b6a <|
  consChunk 288 0x80000000000034ce8aa9dbb980000000000058b6d45303c28000000000002a9aa17ae908 <|
  consChunk 288 0x80000000000039b10994cfad800000000000018420ee8bd9800000000000652f647ee391 <|
  consChunk 288 0x8000000000002331583e61c08000000000001be98bd76d8b80000000000008eab31286c2 <|
  consChunk 288 0x800000000000009eac5cd09b8000000000001d0bc6b835a0800000000000023d09862e7d <|
  consChunk 288 0x800000000000000094ec03e0800000000000000e3e8de35b8000000000001352d02d45e8 <|
  0x800000000000a1b2f139937f800000000000303cc180a51480000000000000002045bfc7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2606` pass. -/
theorem node2606_first : firstCheck 2606 node2606 = true := by
  cega

/-- The fields `13` to `24` of the node `2606` pass. -/
theorem node2606_second : fieldsCheck 13 12 2606 node2606 = true := by
  cega

/-- The stored value of the node `2607`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2607 : ℕ :=
  consChunk 288 0x7fffffffffffffe5e872f7917fffffffffffffcfe4554030800000000000000fe6ff2424 <|
  consChunk 288 0x7ffffffffffffff1d35f4758800000000000000eff14b5da8000000000000015f8abfa4f <|
  consChunk 288 0x80000000000000087eb008c17ffffffffffffffb2d563b168000000000000008b431656d <|
  consChunk 288 0x7ffffffffffffffdce4860ab800000000000000520884b8e7ffffffffffffffa6bd40cb1 <|
  consChunk 288 0x800000000000000382ac447e80000000000000026f938e067ffffffffffffffcfd44a1af <|
  consChunk 288 0x8000000000000000e8e612b07ffffffffffffffd8114e6fc7fffffffffffffff9aa08ed6 <|
  consChunk 288 0x800000000000000086aab17f7ffffffffffffffded47ac678000000000000001c421d30e <|
  consChunk 288 0x800000000000000184eb7a93800000000000000040dbc8a98000000000000001c10268ab <|
  consChunk 288 0x800000000056661a18fac86d8000000000a57da0c153302c7ffffffffffffffff9180212 <|
  consChunk 288 0x8000000000083db1447055b98000000000109a6c1c77e541800000000017c1b9bff53231 <|
  consChunk 288 0x800000000000dd0fbe3e013c800000000002cccf042ee16b800000000006c10637d77e25 <|
  consChunk 288 0x800000000000decd8c0d5ea580000000000126d5390813b88000000000026eb459107817 <|
  consChunk 288 0x80000000000035804ffbede880000000000059d71c49c3b68000000000002b28b2258656 <|
  consChunk 288 0x8000000000003a6f49daaef68000000000000189d5375ef2800000000000667ef54177d5 <|
  consChunk 288 0x80000000000023a68d6103088000000000001c47107934be800000000000090732a3bda5 <|
  consChunk 288 0x80000000000000a102d1cbe58000000000001d6b78d2cd4380000000000002453c897f3d <|
  consChunk 288 0x8000000000000000972a4103800000000000000e99c0d4e88000000000001393a8de13d5 <|
  0x800000000000a20c791df34080000000000030709623fdf280000000000000002061918e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2607` pass. -/
theorem node2607_first : firstCheck 2607 node2607 = true := by
  cega

/-- The fields `13` to `24` of the node `2607` pass. -/
theorem node2607_second : fieldsCheck 13 12 2607 node2607 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
