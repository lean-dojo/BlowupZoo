/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0352
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2912` to `2919` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2912` to `2919`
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

* `node2912` to `node2919`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2912_first`, `_second` to `node2919_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2912`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2912 : ℕ :=
  consChunk 288 0x7ffffffffffffe18da9ee58c7ffffffffffff8dd512eabdc8000000000000087b4c48c0f <|
  consChunk 288 0x7ffffffffffffdce42eb3ef48000000000000100cec28a41800000000000037c13566be8 <|
  consChunk 288 0x800000000000010d0dc01d407ffffffffffffea86f63de1280000000000000723df12973 <|
  consChunk 288 0x7ffffffffffffef506288f3780000000000000483529d3867fffffffffffff5ab9a49316 <|
  consChunk 288 0x800000000000005c5ef97864800000000000006fb96d94e77ffffffffffffffa0ccdc244 <|
  consChunk 288 0x7fffffffffffffe4d4730cad7fffffffffffff8f7f48f5848000000000000056c066b86a <|
  consChunk 288 0x7fffffffffffffcf477fe7c57fffffffffffffcd92e4ede38000000000000047dc8628d2 <|
  consChunk 288 0x80000000000000212ff214428000000000000043cf7a243580000000000000413980fa84 <|
  consChunk 288 0x80000000122a8deacb58b33d800000000926fbd1e1c81f8680000000000000258b0961eb <|
  consChunk 288 0x8000000002197c5d08796559800000000335ee02a89df16d8000000005c4a9a1176f74f7 <|
  consChunk 288 0x800000000028769cd38d8ef28000000000c44a16decaa5b280000000014878011a031daa <|
  consChunk 288 0x80000000002b2743d65f01bd80000000004c38b0a6380ab48000000000782fd9278565b5 <|
  consChunk 288 0x80000000000b04abeec5547680000000002072f3379caa0480000000000d2596adafff5b <|
  consChunk 288 0x80000000000f09db2bc237a080000000000343dc3de46a7c80000000000fa4e675b215bb <|
  consChunk 288 0x800000000004f2eeb25b28f2800000000005ab0f149811df800000000005868f72dd60d6 <|
  consChunk 288 0x800000000001ac0f94f0c099800000000008cdc2551bee6a8000000000023a40f2812549 <|
  consChunk 288 0x800000000000009f4f68e745800000000001e4dbcd9d364c800000000002c29af2a74f23 <|
  0x800000000001b167c18dc6e980000000000167771866093e80000000000000007a0e4609

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2912` pass. -/
theorem node2912_first : firstCheck 2912 node2912 = true := by
  cega

/-- The fields `13` to `24` of the node `2912` pass. -/
theorem node2912_second : fieldsCheck 13 12 2912 node2912 = true := by
  cega

/-- The stored value of the node `2913`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2913 : ℕ :=
  consChunk 288 0x7ffffffffffffe2741d9b9aa7ffffffffffff8e05ba4ad618000000000000075efec1ce4 <|
  consChunk 288 0x7ffffffffffffdce375e301380000000000000f7c135285c800000000000037d5f4e2038 <|
  consChunk 288 0x800000000000010af84306f17ffffffffffffea5265b3b88800000000000006cc376b6a4 <|
  consChunk 288 0x7ffffffffffffeeff32abc978000000000000043daff2d197fffffffffffff5b7e8419aa <|
  consChunk 288 0x800000000000005a0703919a8000000000000070619da7727ffffffffffffffc2ba53515 <|
  consChunk 288 0x7fffffffffffffe3f594ef2c7fffffffffffff8eada3e7498000000000000059abb556b8 <|
  consChunk 288 0x7fffffffffffffcc8bee07017fffffffffffffcf95b8c43680000000000000487b73f025 <|
  consChunk 288 0x800000000000001fe487eb738000000000000045b5a969a98000000000000041d7079835 <|
  consChunk 288 0x80000000127d18c7bc1442be8000000009499877a039e4358000000000000026763ebf38 <|
  consChunk 288 0x800000000224f7cf6ac6458e8000000003434fa7d3d6d2d48000000005e3b951f1f53fac <|
  consChunk 288 0x800000000028ee7f8ed5e81a8000000000c891a2818b2f3480000000014dcf64573c99f6 <|
  consChunk 288 0x80000000002c0268bbd6853b80000000004dc537274462e580000000007a450de46c68e6 <|
  consChunk 288 0x80000000000b33c7fe327d56800000000021304dafc600e180000000000d5a7552118486 <|
  consChunk 288 0x80000000000f52ae075205d78000000000035df70005712a80000000000fe5967e777557 <|
  consChunk 288 0x800000000005080aa437a2f9800000000005c26e5a2e1cc2800000000005a5ec00629bc6 <|
  consChunk 288 0x800000000001ba3d6990917a800000000008f9cd302abfe680000000000252110ebcc7f9 <|
  consChunk 288 0x80000000000000a39571f669800000000001f2b68ad2a068800000000002ce6db6ac66df <|
  0x800000000001b417ed1301d98000000000016c2d2c9b65dd80000000000000007be8f21d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2913` pass. -/
theorem node2913_first : firstCheck 2913 node2913 = true := by
  cega

/-- The fields `13` to `24` of the node `2913` pass. -/
theorem node2913_second : fieldsCheck 13 12 2913 node2913 = true := by
  cega

/-- The stored value of the node `2914`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2914 : ℕ :=
  consChunk 288 0x7ffffffffffffe36b2e2e6ed7ffffffffffff8e4a9f0ae37800000000000006319f66589 <|
  consChunk 288 0x7ffffffffffffdce802e2c9f80000000000000ee13f24a40800000000000037e36689c69 <|
  consChunk 288 0x80000000000001089e48f97b7ffffffffffffea1e74c5b588000000000000066f0664db9 <|
  consChunk 288 0x7ffffffffffffeeac843e420800000000000003f3ceca63f7fffffffffffff5c658265b8 <|
  consChunk 288 0x80000000000000578182972a800000000000007100e8272d7ffffffffffffffe64a6b578 <|
  consChunk 288 0x7fffffffffffffe3125ae4867fffffffffffff8de31b511d800000000000005caece04fa <|
  consChunk 288 0x7fffffffffffffc9b3c565f97fffffffffffffd1bbdfee6780000000000000491855c3b8 <|
  consChunk 288 0x800000000000001e82c1a30d8000000000000047a8f9d4078000000000000042731e4e5a <|
  consChunk 288 0x8000000012d1d26d7f98891980000000096d15714017ad0d800000000000002766d2b0de <|
  consChunk 288 0x800000000230cc6865f4f8cd80000000035106a5f6b98b8f800000000603b8446868703d <|
  consChunk 288 0x800000000029682d9b1ddd228000000000ccfa145f9270808000000001534a3f989e639e <|
  consChunk 288 0x80000000002ce52d4763321080000000004f5cd96fe1189c80000000007c6996a77c2b9d <|
  consChunk 288 0x80000000000b63f71af57cb1800000000021f318ffaa780180000000000d9016c1b93a17 <|
  consChunk 288 0x80000000000f9d480057712880000000000378e5de52f1e280000000001028c005e5ca48 <|
  consChunk 288 0x8000000000051e37524a4673800000000005da4b93692f9d800000000005c613712d474a <|
  consChunk 288 0x800000000001c8dd4d7fd09d80000000000926dee77632778000000000026aeb971868ab <|
  consChunk 288 0x80000000000000a7fd9b734980000000000200edfe58748b800000000002dac332c124b8 <|
  0x800000000001b6d1631bfea680000000000170fb738c9cc180000000000000007dcd1d34

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2914` pass. -/
theorem node2914_first : firstCheck 2914 node2914 = true := by
  cega

/-- The fields `13` to `24` of the node `2914` pass. -/
theorem node2914_second : fieldsCheck 13 12 2914 node2914 = true := by
  cega

/-- The stored value of the node `2915`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2915 : ℕ :=
  consChunk 288 0x7ffffffffffffe47398277ed7ffffffffffff8ea4dca7ecf800000000000004f26f65053 <|
  consChunk 288 0x7ffffffffffffdcf2196ea6080000000000000e3c03e138e800000000000037e925f2291 <|
  consChunk 288 0x8000000000000105fcd3954f7ffffffffffffe9eb3322e378000000000000060c16371c6 <|
  consChunk 288 0x7ffffffffffffee584df1983800000000000003a584e8f237fffffffffffff5d6fd840fa <|
  consChunk 288 0x8000000000000054cc93154880000000000000719696f7ab8000000000000000b86e65aa <|
  consChunk 288 0x7fffffffffffffe22b0f73427fffffffffffff8d20193e5e800000000000005fca942be5 <|
  consChunk 288 0x7fffffffffffffc6bdd735e87fffffffffffffd406d06d268000000000000049b2e16600 <|
  consChunk 288 0x800000000000001d099e95398000000000000049a988948b80000000000000430db11cf5 <|
  consChunk 288 0x800000001328d2c50fa338a88000000009917c42c69713dc80000000000000285cee03c6 <|
  consChunk 288 0x80000000023cfe5e18a2a46a80000000035f173c416ed0e1800000000624b131de87929d <|
  consChunk 288 0x800000000029e3c63c5552f18000000000d1850de55ac32b800000000158ea894159858a <|
  consChunk 288 0x80000000002dd00519d049eb80000000005100341d033e7980000000007e9e5e49ff06b9 <|
  consChunk 288 0x80000000000b9541d9584de9800000000022bb9aa6bb2d1980000000000dc68637a4597b <|
  consChunk 288 0x80000000000fe9bfb1c22d7f80000000000394aecd8673638000000000106e91e49b1b8a <|
  consChunk 288 0x800000000005358a7fe57169800000000005f2a9fd31def3800000000005e71056d742f7 <|
  consChunk 288 0x800000000001d7f1873bc5368000000000095502f1cf2cbd80000000000284db2d3dd66f <|
  consChunk 288 0x80000000000000ac891f01cf8000000000020f8369a87388800000000002e7a3ba135686 <|
  0x800000000001b9948496134780000000000175e2e92dd40280000000000000007fbb0431

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2915` pass. -/
theorem node2915_first : firstCheck 2915 node2915 = true := by
  cega

/-- The fields `13` to `24` of the node `2915` pass. -/
theorem node2915_second : fieldsCheck 13 12 2915 node2915 = true := by
  cega

/-- The stored value of the node `2916`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2916 : ℕ :=
  consChunk 288 0x7ffffffffffffe58e29c02587ffffffffffff8f15a66d610800000000000003a09e892e1 <|
  consChunk 288 0x7ffffffffffffdd02081e01280000000000000d8be945525800000000000037e6c10a771 <|
  consChunk 288 0x8000000000000103105cd7087ffffffffffffe9b8b3a798d800000000000005a3283b532 <|
  consChunk 288 0x7ffffffffffffee02891a1a080000000000000352a1d5d3e7fffffffffffff5e9f236cba <|
  consChunk 288 0x8000000000000051e6078ecf800000000000007221ec6384800000000000000327d8c98b <|
  consChunk 288 0x7fffffffffffffe13fdc61357fffffffffffff8c6529a1448000000000000062ffdb5fbe <|
  consChunk 288 0x7fffffffffffffc3a8fe23b67fffffffffffffd678349a19800000000000004a4ac9e8b1 <|
  consChunk 288 0x800000000000001b780a155e800000000000004bb78560718000000000000043a6978889 <|
  consChunk 288 0x80000000138230c90761deb18000000009b6d5f98d665146800000000000002958a80c65 <|
  consChunk 288 0x8000000002499188528386fe80000000036d850f6094bf3d800000000646ae2f939f70de <|
  consChunk 288 0x80000000002a615fd4cedb238000000000d633f9cb64e39780000000015eb1de3abb59a5 <|
  consChunk 288 0x80000000002ec3528dd8c533800000000052afc3fca725f6800000000080e4225e7472c6 <|
  consChunk 288 0x80000000000bc7b19ca073d58000000000238a0af477bde180000000000dfdc89f4185b4 <|
  consChunk 288 0x80000000001038271b05e1e5800000000003b1588fcf4645800000000010b732ec801bad <|
  consChunk 288 0x8000000000054e171d19083d8000000000060b8d358ee62380000000000608e9fd281447 <|
  consChunk 288 0x800000000001e77cc811107480000000000984426e5b14438000000000029feb4c70bba2 <|
  consChunk 288 0x80000000000000b1394314fb8000000000021e783f5a4aad800000000002f5173be4889d <|
  0x800000000001bc61666ca0288000000000017ae3fd4e89fa800000000000000081b2e5cd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2916` pass. -/
theorem node2916_first : firstCheck 2916 node2916 = true := by
  cega

/-- The fields `13` to `24` of the node `2916` pass. -/
theorem node2916_second : fieldsCheck 13 12 2916 node2916 = true := by
  cega

/-- The stored value of the node `2917`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2917 : ℕ :=
  consChunk 288 0x7ffffffffffffe6bbc595f837ffffffffffff8f9e4a7f80d8000000000000023b48b3da3 <|
  consChunk 288 0x7ffffffffffffdd182a5bb9880000000000000cd0685c654800000000000037dbb5d7329 <|
  consChunk 288 0x80000000000000ffd4bcad607ffffffffffffe9870d1c3d280000000000000533f33f624 <|
  consChunk 288 0x7ffffffffffffedab32500cd800000000000002faed953c27fffffffffffff5ff57bb1a3 <|
  consChunk 288 0x800000000000004ecb5a1a038000000000000072a223ae058000000000000005b4110679 <|
  consChunk 288 0x7fffffffffffffe050c1ba187fffffffffffff8bb301f9ee80000000000000664f61f717 <|
  consChunk 288 0x7fffffffffffffc07422b75a7fffffffffffffd911f465a8800000000000004adfc0e47a <|
  consChunk 288 0x8000000000000019ccd9ebdc800000000000004dd337be6980000000000000443d8f0436 <|
  consChunk 288 0x8000000013de023c2b12a7fe8000000009dd2b1700e7cfdd800000000000002a5a0278a1 <|
  consChunk 288 0x800000000256894d581a7d5080000000037c530cc8b43292800000000669b88bf9ff65ae <|
  consChunk 288 0x80000000002ae1065eb699988000000000db0801459d2175800000000164a172ac0b00fe <|
  consChunk 288 0x80000000002fbf641356982c8000000000546be0154b6a6f8000000000833b6bc03a7dd0 <|
  consChunk 288 0x80000000000bfb50afced4838000000000245e92857d0c3680000000000e35db6e90f584 <|
  consChunk 288 0x800000000010888ac0607724800000000003ceeac142a75780000000001102c0b320e5d3 <|
  consChunk 288 0x80000000000567ecd5267ec280000000000624f948cfd2128000000000062ba3d6d17b08 <|
  consChunk 288 0x800000000001f7824659cc81800000000009b4a3b22692c9800000000002bc285a52acee <|
  consChunk 288 0x80000000000000b60f5b85a98000000000022dce3c6cc0bc80000000000303252fbf9d4e <|
  0x800000000001bf3826dfb8cd8000000000017fff3e9ef514800000000000000083b502a8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2917` pass. -/
theorem node2917_first : firstCheck 2917 node2917 = true := by
  cega

/-- The fields `13` to `24` of the node `2917` pass. -/
theorem node2917_second : fieldsCheck 13 12 2917 node2917 = true := by
  cega

/-- The stored value of the node `2918`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2918 : ℕ :=
  consChunk 288 0x7ffffffffffffe7fd63200217ffffffffffff9040329331b800000000000000c1756bc9d <|
  consChunk 288 0x7ffffffffffffdd34e8935b480000000000000c08eb326fb800000000000037c772391da <|
  consChunk 288 0x80000000000000fc45266cf97ffffffffffffe9565a69d24800000000000004be2370a9d <|
  consChunk 288 0x7ffffffffffffed52496bbd68000000000000029e28758f27fffffffffffff617572f009 <|
  consChunk 288 0x800000000000004b79aa861b80000000000000731670ea7380000000000000085e90858c <|
  consChunk 288 0x7fffffffffffffdf5d964a117fffffffffffff8b0a824fa28000000000000069b9d12307 <|
  consChunk 288 0x7fffffffffffffbd1e3ace9e7fffffffffffffdbd636045c800000000000004b71771485 <|
  consChunk 288 0x800000000000001806ced692800000000000004ffcff21ff8000000000000044d239fb73 <|
  consChunk 288 0x80000000143c5bda888fcd1e800000000a0483b02ddb2630800000000000002b60e95b74 <|
  consChunk 288 0x800000000263e8afe2e1f4ad80000000038b837d9ba3094580000000068dd8ee9e1d8db1 <|
  consChunk 288 0x80000000002b62bc5b5e7ed38000000000e002123c39ec0080000000016aba1ce18ba577 <|
  consChunk 288 0x800000000030c476c256d1a880000000005634bcb493401b800000000085a49428af1bbd <|
  consChunk 288 0x80000000000c302a44f30328800000000025394b7cf52f3780000000000e6eb510a6b3cf <|
  consChunk 288 0x800000000010daf21a330335800000000003ed6dbe7485478000000000115150c1a1c87f <|
  consChunk 288 0x8000000000058318872887398000000000063ef2af2ffa188000000000064f3dc4189c1b <|
  consChunk 288 0x8000000000020805bcdd2b63800000000009e62a7e2fe3a8800000000002d99f9cb05533 <|
  consChunk 288 0x80000000000000bb0cca310b8000000000023d87723defd780000000000311d4b1f83d92 <|
  0x800000000001c218ff6771c280000000000185356ae631c8800000000000000085c19d5b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2918` pass. -/
theorem node2918_first : firstCheck 2918 node2918 = true := by
  cega

/-- The fields `13` to `24` of the node `2918` pass. -/
theorem node2918_second : fieldsCheck 13 12 2918 node2918 = true := by
  cega

/-- The stored value of the node `2919`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2919 : ℕ :=
  consChunk 288 0x7ffffffffffffe9540ce62497ffffffffffff90fce24e0bd7ffffffffffffff32198a0b2 <|
  consChunk 288 0x7ffffffffffffdd58b6904ff80000000000000b34ce6d273800000000000037a955c38fd <|
  consChunk 288 0x80000000000000f85c3e7d017ffffffffffffe926ba3b01a800000000000004415be04b0 <|
  consChunk 288 0x7ffffffffffffecf7d0dd2238000000000000023c0bf85d37fffffffffffff63220021f8 <|
  consChunk 288 0x8000000000000047edc954ab80000000000000737dfffef2800000000000000b290feffd <|
  consChunk 288 0x7fffffffffffffde661198c77fffffffffffff8a6caf4f54800000000000006d3fc2993d <|
  consChunk 288 0x7fffffffffffffb9a6442e867fffffffffffffdec755f9a4800000000000004bff9c2261 <|
  consChunk 288 0x80000000000000162496db678000000000000052354db58780000000000000456423b310 <|
  consChunk 288 0x80000000149d51fee4bd417b800000000a2ce7bd09fa65f4800000000000002c6d3778bd <|
  consChunk 288 0x800000000271b27c2facaf9180000000039b18460260eaf38000000006b317b5a50ac6bb <|
  consChunk 288 0x80000000002be67e0d509ac38000000000e522f5978c24af800000000170fc787d98d05f <|
  consChunk 288 0x800000000031d2bdaf3bbe608000000000580a770947d7d08000000000881fd7cdfa3e5c <|
  consChunk 288 0x80000000000c664a5c11028d8000000000261a464acd175a80000000000ea846ce4d2199 <|
  consChunk 288 0x8000000000112f614172554b8000000000040cea6af06d4f800000000011a2f3f2f85e98 <|
  consChunk 288 0x8000000000059fa593852dbf800000000006597e3b8792f980000000000673b528ec55d9 <|
  consChunk 288 0x800000000002190b4f3581cf80000000000a18d8d51c0198800000000002f85f17938cbd <|
  consChunk 288 0x80000000000000c032ff9f3c8000000000024da63ea50530800000000003212ccbb78a22 <|
  0x800000000001c5041959a96a8000000000018a872770993a800000000000000087d8fa86

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2919` pass. -/
theorem node2919_first : firstCheck 2919 node2919 = true := by
  cega

/-- The fields `13` to `24` of the node `2919` pass. -/
theorem node2919_second : fieldsCheck 13 12 2919 node2919 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
