/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0880
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7136` to `7143` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7136` to `7143`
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

* `node7136` to `node7143`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7136_first`, `_second` to `node7143_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7136`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7136 : ℕ :=
  consChunk 288 0x800000000007094fb1a323e480000000000da410279d83747ffffffffff5fad36ca4a5bb <|
  consChunk 288 0x800000000002c93193222dbb7ffffffffffb2086f0399c5b7ffffffffffb79d11fb088a9 <|
  consChunk 288 0x7ffffffffffe1755c0129670800000000000f0c25a7257597ffffffffffd2bd389431cd9 <|
  consChunk 288 0x8000000000002af860bd17bf7ffffffffffe8761651e128f800000000001829a3ad38017 <|
  consChunk 288 0x7ffffffffffefbe6efc00e1f7fffffffffff798df4564df6800000000000d2cdec1a43af <|
  consChunk 288 0x7fffffffffffdcd67a09d561800000000000a08bbe231136800000000000382639cfcb9a <|
  consChunk 288 0x7fffffffffffc144928fbbb0800000000000a1fac7351f977fffffffffffb34d0fb34ae2 <|
  consChunk 288 0x7fffffffffffb42e342224147ffffffffffff57502a6baf77fffffffffff86964fca47dc <|
  consChunk 288 0x800000de8bd140a39a674d008000005ce8d040fd7994e760800000000000087be377e5a8 <|
  consChunk 288 0x8000001e9e7d581eaf8292e080000020c6d62c8f3a839470800000520bbffb3de11f1130 <|
  consChunk 288 0x800000019b3306e6e0d3b1d88000000981b26cb4217a84348000000edb8a960f6e979a70 <|
  consChunk 288 0x800000025c9e6d4ea5731192800000034c67b39189180e9680000006585817a2ecc8f532 <|
  consChunk 288 0x8000000092f0a279648337848000000104e376f7804fdc95800000007b32fb9adba7ba33 <|
  consChunk 288 0x80000000d077dee3812949208000000002c08bc17f17dae180000000f5ec15b57b57f40c <|
  consChunk 288 0x8000000051481f34f9a9e0fc8000000041994da24e7c7b8f8000000015297209495cf7e6 <|
  consChunk 288 0x8000000002458a005c7455f280000000683ec66e3cd40316800000000537b6a3dc4f04f7 <|
  consChunk 288 0x8000000000003b57cb31b84a8000000000a2a037f4aeb471800000002779ee87d65b94ef <|
  0x8000000000944e1f377d824e800000000095b0684a5fe1d880000000000000078607638c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7136` pass. -/
theorem node7136_first : firstCheck 7136 node7136 = true := by
  cega

/-- The fields `13` to `24` of the node `7136` pass. -/
theorem node7136_second : fieldsCheck 13 12 7136 node7136 = true := by
  cega

/-- The stored value of the node `7137`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7137 : ℕ :=
  consChunk 288 0x800000000007b75801711ae880000000000eb65bd95e6ec67ffffffffff55b882a9263a8 <|
  consChunk 288 0x8000000000031558a1f135ee7ffffffffffaba0160e6099e7ffffffffffb0b63129392a8 <|
  consChunk 288 0x7ffffffffffde5d5ff763f0a8000000000010baec2ff730a7ffffffffffcf496c418e568 <|
  consChunk 288 0x8000000000003c2f77e04e407ffffffffffe6b28c0876f21800000000001a3f4d48496de <|
  consChunk 288 0x7ffffffffffeeac1767deab67fffffffffff6a387344f510800000000000e45efc06cda5 <|
  consChunk 288 0x7fffffffffffd755090cd72c800000000000b38325c1cdae800000000000377058fe82b7 <|
  consChunk 288 0x7fffffffffffc0dbd6d30417800000000000aa41f40836367fffffffffffa8fe1e6ffd03 <|
  consChunk 288 0x7fffffffffffae0c2127afd27ffffffffffff2b8c71fd2f97fffffffffff78a9368852cf <|
  consChunk 288 0x800000dc1f3a3656a4d366808000005b8da052e2b2c0e9c08000000000000939c52c7edf <|
  consChunk 288 0x8000001e5486f9e3f25aee88800000207cecf979378910f88000005171e9ec8667e9a9c0 <|
  consChunk 288 0x8000000198c2799ef1e03f4b8000000967154a8a31a1ad2a8000000ec09f6ba86c80ea60 <|
  consChunk 288 0x8000000256b3a7e14037aaec8000000343ddb8dfc983c99e800000064ce4de0d1237fca6 <|
  consChunk 288 0x8000000091f607da3f9e6c7d800000010222ea6964a118ce800000007b502ee3a8d7d224 <|
  consChunk 288 0x80000000cf380a7dd739f7238000000002a172f7b08dc3ca80000000f3051dd70e84d38b <|
  consChunk 288 0x800000004ff9bb93b246a8be8000000041330d15a541014180000000151d94e04560dc3b <|
  consChunk 288 0x80000000023a9d6461e8a9608000000067ae43fc55b75c70800000000515501def076598 <|
  consChunk 288 0x80000000000039d0125f68ea8000000000a49fd07be8cac980000000270cc39e4745055d <|
  0x8000000000934079239f8d5b800000000094ab06d5b8b29b80000000000000076de83069

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7137` pass. -/
theorem node7137_first : firstCheck 7137 node7137 = true := by
  cega

/-- The fields `13` to `24` of the node `7137` pass. -/
theorem node7137_second : fieldsCheck 13 12 7137 node7137 = true := by
  cega

/-- The stored value of the node `7138`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7138 : ℕ :=
  consChunk 288 0x8000000000085bd19e6a81a780000000000fb76a5cacafca7ffffffffff4c823e9098b6e <|
  consChunk 288 0x8000000000035d84b413622b7ffffffffffa59b2f2a1faeb7ffffffffffaa327783c4344 <|
  consChunk 288 0x7ffffffffffdb6fc31c86a5380000000000125450530d9e17ffffffffffcc0e5cb8be761 <|
  consChunk 288 0x8000000000004ce2dc27dc217ffffffffffe50c3d1aa46ef800000000001c3532159c717 <|
  consChunk 288 0x7ffffffffffedad89e701b857fffffffffff5ba8cee68c84800000000000f4e480c7a5b7 <|
  consChunk 288 0x7fffffffffffd20219b11961800000000000c58c915e6927800000000000369860a33f2c <|
  consChunk 288 0x7fffffffffffc0985b426e0b800000000000b1d0ed87beb87fffffffffff9f2b63c33c0f <|
  consChunk 288 0x7fffffffffffa845713f4c397ffffffffffff029903f22147fffffffffff6b6f5ea59a67 <|
  consChunk 288 0x800000d9824bcad7cd94cea08000005a1fdafa26add00ff080000000000009f8b083630a <|
  consChunk 288 0x8000001e03b41a5de17d4e40800000202bb81bd75468bdd880000050c57db36488b1f6b0 <|
  consChunk 288 0x8000000195f9ed3283061614800000094a5389e88ee47e3c8000000ea2694b1d2a255d5c <|
  consChunk 288 0x80000002503f11e7a97d1e54800000033a97abc31e277144800000064009bd7879a97967 <|
  consChunk 288 0x8000000090da14d4f89e721b80000000ff2ebb80cad818ef800000007b53a591e5950520 <|
  consChunk 288 0x80000000cdcac76a326e717d800000000282d695347beed480000000efe232baf8dea671 <|
  consChunk 288 0x800000004e99cd5514769e558000000040bd9acf5d20c5c380000000150e6c4ab053d9d5 <|
  consChunk 288 0x80000000022f2990d2d4a1838000000067058b72ee4533d38000000004f2eb88d00a37b3 <|
  consChunk 288 0x800000000000384cd521788e8000000000a67d2230f36514800000002698d26bab9ac8e6 <|
  0x80000000009219c6438730e68000000000938c4d13c27bb9800000000000000755954b95

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7138` pass. -/
theorem node7138_first : firstCheck 7138 node7138 = true := by
  cega

/-- The fields `13` to `24` of the node `7138` pass. -/
theorem node7138_second : fieldsCheck 13 12 7138 node7138 = true := by
  cega

/-- The stored value of the node `7139`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7139 : ℕ :=
  consChunk 288 0x800000000008f68a0c838ed3800000000010a6ff8b507ae87ffffffffff440b3d14f8dbd <|
  consChunk 288 0x800000000003a19d4b31b9337ffffffffff9ffb3cf61392a7ffffffffffa413e19d27bfe <|
  consChunk 288 0x7ffffffffffd8ad788421c848000000000013d7a92bc652e7ffffffffffc90cb82257b04 <|
  consChunk 288 0x8000000000005d07c99498cd7ffffffffffe383828d1a0fe800000000001e0ad08fea76c <|
  consChunk 288 0x7ffffffffffecc2eabf555a27fffffffffff4de49059f5e3800000000001045b55eb24cc <|
  consChunk 288 0x7fffffffffffcce00438ead1800000000000d6a0a4f0fef580000000000035a165693246 <|
  consChunk 288 0x7fffffffffffc077de0209f1800000000000b8a8f3b0681a7fffffffffff95d8f9e66dda <|
  consChunk 288 0x7fffffffffffa2da5e7004b27fffffffffffedc8421d5f577fffffffffff5eeecc9ab885 <|
  consChunk 288 0x800000d6b6952b476f2691e080000058a06d34137612da208000000000000ab768ad7a31 <|
  consChunk 288 0x8000001dac337a553541b9c08000001fd3652a59233b80688000005006d9b5934666bc90 <|
  consChunk 288 0x8000000192da3639ade4b01c800000092b7ec377e274980e8000000e80f86b6b4dd32418 <|
  consChunk 288 0x800000024944084df602327980000003309b5f6ff35cf3128000000631cd7253bbc546cb <|
  consChunk 288 0x800000008f9d5d57ff87b8d780000000fc08f3cc84cae187800000007b3d207f051c7254 <|
  consChunk 288 0x80000000cc309f1a05bab8dd800000000264c9fd28913c0a80000000ec85349b3063e054 <|
  consChunk 288 0x800000004d296af6e8a3b7c98000000040393b50a2c2488e8000000014fc05ae57e64f6d <|
  consChunk 288 0x80000000022333742309bc6e800000006644a53048c4e48d8000000004d09f8f7ad7eb1f <|
  consChunk 288 0x80000000000036ce9504ea308000000000a8332e5827dc6480000000261e8533b3a9aeff <|
  0x800000000090db0b77ce35d1800000000092553ffa00b12780000000000000073d142f2a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7139` pass. -/
theorem node7139_first : firstCheck 7139 node7139 = true := by
  cega

/-- The fields `13` to `24` of the node `7139` pass. -/
theorem node7139_second : fieldsCheck 13 12 7139 node7139 = true := by
  cega

/-- The stored value of the node `7140`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7140 : ℕ :=
  consChunk 288 0x800000000009875b1f8caf9180000000001184f45976e9287ffffffffff3c537d69cf275 <|
  consChunk 288 0x800000000003e18f3fc2e6ba7ffffffffff9ac147edb18137ffffffffff9e5beaf9e41b6 <|
  consChunk 288 0x7ffffffffffd6173bec8d1b78000000000015446c3a63a6d7ffffffffffc644e86e29b62 <|
  consChunk 288 0x8000000000006c9487bdba137ffffffffffe218930b58186800000000001fbfcf8a04058 <|
  consChunk 288 0x7ffffffffffebec46ffab2f67fffffffffff40f02df2fad580000000000112c1966b6620 <|
  consChunk 288 0x7fffffffffffc7f0e541884b800000000000e6b94e8053c0800000000000348e75d062c3 <|
  consChunk 288 0x7fffffffffffc078206778e8800000000000becc0b7ac7a17fffffffffff8d0a444ae391 <|
  consChunk 288 0x7fffffffffff9dcabf28593b7fffffffffffeb956c1bb6987fffffffffff532c892ce42b <|
  consChunk 288 0x800000d3bdcb25ed14d55a8080000057104f40b4360d8dd08000000000000b74ac288262 <|
  consChunk 288 0x8000001d4e3910ab951586308000001f74278d1ad1dc2ea08000004f366aa1cef6d83eb0 <|
  consChunk 288 0x800000018f6466c71302502d800000090aaa47d713b2ec228000000e5c5f801574fcde08 <|
  consChunk 288 0x8000000241c64f018d318a748000000325ef411622db2a34800000062237b3f4696e487a <|
  consChunk 288 0x800000008e408eddd684a93880000000f8b3c130c407495b800000007b0c6b14d23a5087 <|
  consChunk 288 0x80000000ca6a360f1bc5fd3f8000000002475f5ad53eda2180000000e8f03b8908a23f05 <|
  consChunk 288 0x800000004ba9bbfeaf4695ea800000003fa63f20c8309b968000000014e66e333150b80f <|
  consChunk 288 0x800000000216c178c346d66080000000656ba8945ff0f5408000000004ae81d63c0d227d <|
  consChunk 288 0x8000000000003555c87f3b858000000000a9bcbfc813c3e880000000259e4a9d5f7b0d1d <|
  0x80000000008f855286444b6080000000009106e96f297c988000000000000007246a2f79

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7140` pass. -/
theorem node7140_first : firstCheck 7140 node7140 = true := by
  cega

/-- The fields `13` to `24` of the node `7140` pass. -/
theorem node7140_second : fieldsCheck 13 12 7140 node7140 = true := by
  cega

/-- The stored value of the node `7141`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7141 : ℕ :=
  consChunk 288 0x80000000000a0e2a92b9d19d8000000000125135f94c9f297ffffffffff355a35e8dcd9f <|
  consChunk 288 0x8000000000041d4c958c0d1a7ffffffffff95ede312067867ffffffffff990b929de1e87 <|
  consChunk 288 0x7ffffffffffd3ad938b0469a80000000000169a2ca4f25fd7ffffffffffc3b7162f14dac <|
  consChunk 288 0x8000000000007b80695cc0c67ffffffffffe0cb84461f7eb800000000002153fc952dab5 <|
  consChunk 288 0x7ffffffffffeb299588586407fffffffffff34cf12ed0b3d80000000000120168d9852ca <|
  consChunk 288 0x7fffffffffffc3369f06a8e0800000000000f5d1be182b39800000000000336295b385d0 <|
  consChunk 288 0x7fffffffffffc096eab2cf96800000000000c43cf18623857fffffffffff84c1f43dd351 <|
  consChunk 288 0x7fffffffffff99160d7764987fffffffffffe9914c434add7fffffffffff482ca5c537c4 <|
  consChunk 288 0x800000d099c6e661b5000ca0800000557083c6e8b69a00208000000000000c2f38502cfe <|
  consChunk 288 0x8000001ce9fdeb509faa10688000001f0e386315526a0eb88000004e54ab26e7c10a2090 <|
  consChunk 288 0x800000018b99cfffb8f90f0c80000008e7eb14c6ed9084368000000e34b3b127c68f0528 <|
  consChunk 288 0x8000000239ca105e85ef76d2800000031a9a54f5826d3914800000061151322f09f30fd8 <|
  consChunk 288 0x800000008cc46ffd7bec505280000000f531740d22162977800000007ac15c648248732e <|
  consChunk 288 0x80000000c8784c6404d91b9380000000022aa7740db0cc9e80000000e52596be7f3bf364 <|
  consChunk 288 0x800000004a1bf7a08bd64347800000003f05029afa2879e18000000014cdb2a01f0ae621 <|
  consChunk 288 0x800000000209db8a720c1d0e80000000647abd180e82fc3080000000048ca6c00d0e9266 <|
  consChunk 288 0x80000000000033e2db12ff0d8000000000ab146e252c575680000000251894f6e571e544 <|
  0x80000000008e19a79fd70ee980000000008fa255dd0990fd80000000000000070b9c7bc4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7141` pass. -/
theorem node7141_first : firstCheck 7141 node7141 = true := by
  cega

/-- The fields `13` to `24` of the node `7141` pass. -/
theorem node7141_second : fieldsCheck 13 12 7141 node7141 = true := by
  cega

/-- The stored value of the node `7142`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7142 : ℕ :=
  consChunk 288 0x80000000000a8ae994bda9358000000000130bc4eaa111177ffffffffff2f1ddf1315e7c <|
  consChunk 288 0x80000000000454cc4a7d52af7ffffffffff91813100d10cf7ffffffffff9423602637255 <|
  consChunk 288 0x7ffffffffffd170d20a7ed508000000000017d89a55c81457ffffffffffc1632bbb7c17e <|
  consChunk 288 0x80000000000089c3ca50a33b7ffffffffffdf9c4c6a97a1a8000000000022c74a3551023 <|
  consChunk 288 0x7ffffffffffea7ab82972d5b7fffffffffff2983a83ea95b8000000000012c5aa68005e5 <|
  consChunk 288 0x7fffffffffffbeb2dae8945980000000000103e65c81e9f08000000000003220ba12e24d <|
  consChunk 288 0x7fffffffffffc0d20f6a79f4800000000000c8ff0be0c4ae7fffffffffff7d020e66abd1 <|
  consChunk 288 0x7fffffffffff94bb6ec4be717fffffffffffe7bbd3369fbc7fffffffffff3df241a5356a <|
  consChunk 288 0x800000cd4c844971924221a080000053c2170d90b47aadd08000000000000ce5cd282664 <|
  consChunk 288 0x8000001c7fc00f41eba83fa08000001ea1d65a40b18b9e488000004d6223ad4669dad260 <|
  consChunk 288 0x80000001877c045c0ae3a1b380000008c357c73f4814deaa8000000e0a0c924fe6703482 <|
  consChunk 288 0x800000023153ddafa99176e7800000030ea431d32c87353080000005ff2394eb553d1202 <|
  consChunk 288 0x800000008b29dfcf4d4a58fc80000000f1847cf05657bab3800000007a5bd8c59200f23b <|
  consChunk 288 0x80000000c65bbeb9a9e42cbf80000000020eb17aeb6ac2cd80000000e127cbd1015d7434 <|
  consChunk 288 0x8000000048816317342bdbe2800000003e55ed9844a5d3438000000014b1df5336e1edda <|
  consChunk 288 0x8000000001fc8b07a4028afd8000000063721bba08fd931680000000046b21343f70e0c9 <|
  consChunk 288 0x80000000000032762d81414f8000000000ac34a960aa67f580000000248dd94c1ab32de9 <|
  0x80000000008c991969c381b580000000008e289426bc3d098000000000000006f2b01f33

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7142` pass. -/
theorem node7142_first : firstCheck 7142 node7142 = true := by
  cega

/-- The fields `13` to `24` of the node `7142` pass. -/
theorem node7142_second : fieldsCheck 13 12 7142 node7142 = true := by
  cega

/-- The stored value of the node `7143`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7143 : ℕ :=
  consChunk 288 0x80000000000afd9449fa5040800000000013b4b3fa4688557ffffffffff299c3ef4620e9 <|
  consChunk 288 0x800000000004880a20eb10c97ffffffffff8d7ae967f3c2d7ffffffffff8fa36954ab30b <|
  consChunk 288 0x7ffffffffffcf6118b4f85cc8000000000018ff80fbeb6b47ffffffffffbf48d884243ea <|
  consChunk 288 0x80000000000097580c50f22d7ffffffffffde8ac3af045b0800000000002419cdef24d63 <|
  consChunk 288 0x7ffffffffffe9df7cd31a9617fffffffffff1f0f5e696d7c800000000001378f5a55f2a0 <|
  consChunk 288 0x7fffffffffffba670b06df8380000000000110f4c0e5d56c80000000000030cbc5288912 <|
  consChunk 288 0x7fffffffffffc1276e58d00b800000000000cd165b3697207fffffffffff75cbf100d395 <|
  consChunk 288 0x7fffffffffff90b9bbc9ba0d7fffffffffffe614a8b00d3b7fffffffffff347f8ff40dad <|
  consChunk 288 0x800000c9d81fc2cb30a9070080000052061e3e4ee5abf3308000000000000d9731386e85 <|
  consChunk 288 0x8000001c0fc2529d51acc9f48000001e2f4576edd2930f888000004c5f6a08f3dd852950 <|
  consChunk 288 0x80000001830cda27ac8b0f14800000089d08887a77887c568000000ddc8416978fbfe99e <|
  consChunk 288 0x800000022868afea46cfc26d800000030214f9f78e027fea80000005ebb97c2ae0ec8fed <|
  consChunk 288 0x800000008971d52944aea0a480000000edaf69a040c267f78000000079dbd3c8a1e084a5 <|
  consChunk 288 0x80000000c415875cd54c75668000000001f38ae43809e5bd80000000dcf995603a1440b1 <|
  consChunk 288 0x8000000046db4f94fac171f3800000003d9972f7ab89691b800000001493004c4f420c61 <|
  consChunk 288 0x8000000001eedaa19c2d479080000000625210a41ac8758680000000044a026aedd1f636 <|
  consChunk 288 0x8000000000003110160689688000000000ad17ce751f409c8000000023fe8e527fbc9281 <|
  0x80000000008b04b8c3369d1280000000008c9ab57aa784a98000000000000006d9a9fd60

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7143` pass. -/
theorem node7143_first : firstCheck 7143 node7143 = true := by
  cega

/-- The fields `13` to `24` of the node `7143` pass. -/
theorem node7143_second : fieldsCheck 13 12 7143 node7143 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
