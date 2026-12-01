/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0645
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5256` to `5263` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5256` to `5263`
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

* `node5256` to `node5263`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5256_first`, `_second` to `node5263_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5256`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5256 : ℕ :=
  consChunk 288 0x8000000000000010661235cf800000000000004b945002d87fffffffffffff7e740f71eb <|
  consChunk 288 0x800000000000000bb42c0e3a7fffffffffffffeea97a51067fffffffffffffea241b24ce <|
  consChunk 288 0x7ffffffffffffff955e97be18000000000000007a7d6dc877ffffffffffffff67cdb3147 <|
  consChunk 288 0x8000000000000003706407b87ffffffffffffffca21960478000000000000006ee6112b3 <|
  consChunk 288 0x7ffffffffffffffd55ade76c7ffffffffffffffd661afe1a80000000000000035d99d765 <|
  consChunk 288 0x7fffffffffffffff3009adf880000000000000031b8f96468000000000000000013ea22c <|
  consChunk 288 0x7fffffffffffffff8ec757a18000000000000001d497d4e77ffffffffffffffe78c933b8 <|
  consChunk 288 0x7ffffffffffffffeabf3fb4f7fffffffffffffff9b1b2cca7ffffffffffffffe08ec6efb <|
  consChunk 288 0x80000000000dc029d5656fa88000000001be5541db4a87907fffffffffffffffec7ecf07 <|
  consChunk 288 0x80000000000008ee7541742b8000000000008f7da6e963678000000000003f4bb2702d84 <|
  consChunk 288 0x8000000000001df27ceafe5a800000000000075dbd29ab90800000000000239812aa2689 <|
  consChunk 288 0x80000000000004c0efd8ec77800000000000010f11e7223e800000000000105bf54d686f <|
  consChunk 288 0x800000000000008046ef9ffe8000000000000075e1507fa98000000000000027d68a16f4 <|
  consChunk 288 0x800000000000005816fe3091800000000000000322cf68ff8000000000000155621930f1 <|
  consChunk 288 0x800000000000004af0eaa04e8000000000000097a9d50aa7800000000000000eb7a2dd39 <|
  consChunk 288 0x800000000000000c268654c0800000000000002ece3706f78000000000000011366caa5a <|
  consChunk 288 0x8000000000000008c74ad12780000000000000057864efc88000000000000051da6fcf9a <|
  0x800000000000c6f11d7a44c18000000000005a8d32bc584880000000000000004645f4ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5256` pass. -/
theorem node5256_first : firstCheck 5256 node5256 = true := by
  cega

/-- The fields `13` to `24` of the node `5256` pass. -/
theorem node5256_second : fieldsCheck 13 12 5256 node5256 = true := by
  cega

/-- The stored value of the node `5257`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5257 : ℕ :=
  consChunk 288 0x80000000000000101e4b5945800000000000004a3121bbbc7fffffffffffff8066861bd5 <|
  consChunk 288 0x800000000000000b7de0a1567fffffffffffffeef78fef287fffffffffffffea897a427d <|
  consChunk 288 0x7ffffffffffffff9753ee1da800000000000000786b068597ffffffffffffff6a8b86ebe <|
  consChunk 288 0x800000000000000360965f137ffffffffffffffcb20f375e8000000000000006cea98b72 <|
  consChunk 288 0x7ffffffffffffffd622895b77ffffffffffffffd71cfa74080000000000000034dfadffc <|
  consChunk 288 0x7fffffffffffffff34034a7580000000000000030d56d87c8000000000000000017b1939 <|
  consChunk 288 0x7fffffffffffffff907c4dbf8000000000000001cc1040bf7ffffffffffffffe7fbab075 <|
  consChunk 288 0x7ffffffffffffffeb20e9bdc7fffffffffffffff9cc2209b7ffffffffffffffe11ebfc7e <|
  consChunk 288 0x80000000000d9fa4ed36d1a68000000001bb51bb627f6a2a7fffffffffffffffecf36c32 <|
  consChunk 288 0x80000000000008d2e30be5078000000000008d9c23d87eb68000000000003f08fb31dd17 <|
  consChunk 288 0x8000000000001dce15fe4add800000000000073b535361f8800000000000230e41b25b0a <|
  consChunk 288 0x80000000000004af9cc0f11b8000000000000109e97e41f3800000000000102277972cca <|
  consChunk 288 0x800000000000007d940065198000000000000073795887568000000000000027033468bb <|
  consChunk 288 0x80000000000000562aab2ff980000000000000031b3f45b2800000000000014fe349170a <|
  consChunk 288 0x8000000000000049a252f3188000000000000095397c387a800000000000000e7bfadc8c <|
  consChunk 288 0x800000000000000bfcfa4447800000000000002dc36afb9f80000000000000112d048281 <|
  consChunk 288 0x80000000000000089f98faa680000000000000056785230c80000000000000508f89dfd2 <|
  0x800000000000c692031804f18000000000005a236e0203d5800000000000000045edeeb0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5257` pass. -/
theorem node5257_first : firstCheck 5257 node5257 = true := by
  cega

/-- The fields `13` to `24` of the node `5257` pass. -/
theorem node5257_second : fieldsCheck 13 12 5257 node5257 = true := by
  cega

/-- The stored value of the node `5258`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5258 : ℕ :=
  consChunk 288 0x800000000000000fd9190da28000000000000048d650bd4b7fffffffffffff824f7ca7af <|
  consChunk 288 0x800000000000000b499ddf617fffffffffffffef431d01537fffffffffffffeaebbfc652 <|
  consChunk 288 0x7ffffffffffffff99325429c8000000000000007666e30d57ffffffffffffff6d2db7edf <|
  consChunk 288 0x80000000000000035173b02a7ffffffffffffffcc1202d168000000000000006b044dc48 <|
  consChunk 288 0x7ffffffffffffffd6dfa83277ffffffffffffffd7d4ee04480000000000000033f27faf5 <|
  consChunk 288 0x7fffffffffffffff379801ed8000000000000002ffa1e7dc800000000000000001830ea1 <|
  consChunk 288 0x7fffffffffffffff925723b68000000000000001c3fb28d27ffffffffffffffe868d75ca <|
  consChunk 288 0x7ffffffffffffffeb7f8e7477fffffffffffffff9e8b5e197ffffffffffffffe1a957db9 <|
  consChunk 288 0x80000000000d7f40554e38938000000001b85473ac7d513b7fffffffffffffffed423b4f <|
  consChunk 288 0x80000000000008b721b80a5f8000000000008bb67749c0b68000000000003ec7afa56b29 <|
  consChunk 288 0x8000000000001daa12a902318000000000000717f64a0b8680000000000022817a7b7c6b <|
  consChunk 288 0x800000000000049d341c290480000000000001047ffa2aee8000000000000fe6de9b3591 <|
  consChunk 288 0x800000000000007af5bdf8df8000000000000070e5b1a0cb800000000000002621e54b16 <|
  consChunk 288 0x80000000000000543613879a8000000000000003141251a78000000000000149f276b4a5 <|
  consChunk 288 0x80000000000000482c902c2a8000000000000092d4fc3bdf800000000000000e331d5d6e <|
  consChunk 288 0x800000000000000bd85fb0c3800000000000002cb75cd86780000000000000111ff7fb44 <|
  consChunk 288 0x800000000000000878ad7c63800000000000000559ef4451800000000000004f389dcca6 <|
  0x800000000000c6333cde538f80000000000059ba77677766800000000000000045967b9f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5258` pass. -/
theorem node5258_first : firstCheck 5258 node5258 = true := by
  cega

/-- The fields `13` to `24` of the node `5258` pass. -/
theorem node5258_second : fieldsCheck 13 12 5258 node5258 = true := by
  cega

/-- The stored value of the node `5259`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5259 : ℕ :=
  consChunk 288 0x800000000000000f966e02d9800000000000004783b4b1447fffffffffffff842f234cf8 <|
  consChunk 288 0x800000000000000b175acd817fffffffffffffef8c2e1ef07fffffffffffffeb4af90a33 <|
  consChunk 288 0x7ffffffffffffff9afa3cbf38000000000000007470e89967ffffffffffffff6fb4d1c0f <|
  consChunk 288 0x800000000000000342f7da437ffffffffffffffccf5013028000000000000006932d19f3 <|
  consChunk 288 0x7ffffffffffffffd7925f2337ffffffffffffffd8899e4e28000000000000003311d9039 <|
  consChunk 288 0x7fffffffffffffff3ac9bff08000000000000002f26dac66800000000000000001586153 <|
  consChunk 288 0x7fffffffffffffff94563f798000000000000001bc575f897ffffffffffffffe8d42427e <|
  consChunk 288 0x7ffffffffffffffebdb34a8f7fffffffffffffffa07675697ffffffffffffffe22eae856 <|
  consChunk 288 0x80000000000d5efb8c23b19a8000000001b55d8fdab62f647fffffffffffffffed6bb6fd <|
  consChunk 288 0x800000000000089ac7769db080000000000089cc03b5c2b18000000000003e8732fc8178 <|
  consChunk 288 0x8000000000001d869bf2701b80000000000006f34c924fa280000000000021f163688253 <|
  consChunk 288 0x8000000000000489af55245e80000000000000feb270e5c68000000000000fa901ef7ec7 <|
  consChunk 288 0x80000000000000786bcc26eb800000000000006e1627065780000000000000252b17f3d8 <|
  consChunk 288 0x8000000000000052324d42ee80000000000000030da914cd80000000000001438b1105b6 <|
  consChunk 288 0x80000000000000468d7f581580000000000000907d980969800000000000000dd98813f5 <|
  consChunk 288 0x800000000000000bb9cb4395800000000000002ba63e8aa480000000000000110f43aa19 <|
  consChunk 288 0x8000000000000008528405e880000000000000054fd4d9de800000000000004dd761d151 <|
  0x800000000000c5d4d8e1b473800000000000595252fc39638000000000000000453f9564

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5259` pass. -/
theorem node5259_first : firstCheck 5259 node5259 = true := by
  cega

/-- The fields `13` to `24` of the node `5259` pass. -/
theorem node5259_second : fieldsCheck 13 12 5259 node5259 = true := by
  cega

/-- The stored value of the node `5260`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5260 : ℕ :=
  consChunk 288 0x800000000000000f55f9c6d1800000000000004638e07a537fffffffffffff8605e92c63 <|
  consChunk 288 0x800000000000000ae6d8dc117fffffffffffffefd308271f7fffffffffffffeba7705f11 <|
  consChunk 288 0x7ffffffffffffff9caee6a7e8000000000000007287edabe7ffffffffffffff722453897 <|
  consChunk 288 0x8000000000000003350b2c177ffffffffffffffcdcc2fe0b800000000000000677355ef7 <|
  consChunk 288 0x7ffffffffffffffd83c4b1f87ffffffffffffffd93b0bc9b800000000000000323bd255b <|
  consChunk 288 0x7fffffffffffffff3dabbaa18000000000000002e5aa719c800000000000000001077dbc <|
  consChunk 288 0x7fffffffffffffff966ebf0e8000000000000001b513a0bf7ffffffffffffffe93d8c26c <|
  consChunk 288 0x7ffffffffffffffec3423e977fffffffffffffffa2798da87ffffffffffffffe2af6bcd2 <|
  consChunk 288 0x80000000000d3ee1afcc92bb8000000001b26d031e4e67747fffffffffffffffed783dfe <|
  consChunk 288 0x800000000000087dc8ffe57880000000000087dea08e8c798000000000003e4711af934e <|
  consChunk 288 0x8000000000001d63b3a308cb80000000000006cd7ebc6a43800000000000215ecdf77be4 <|
  consChunk 288 0x80000000000004754d7f821080000000000000f8859b893e8000000000000f6960b70d03 <|
  consChunk 288 0x8000000000000075f4e13a5f800000000000006b0fd7400280000000000000241fcd2464 <|
  consChunk 288 0x80000000000000501ff79cc7800000000000000308b82e08800000000000013cc57940a4 <|
  consChunk 288 0x8000000000000044cceedc89800000000000008e33c0c688800000000000000d716879e6 <|
  consChunk 288 0x800000000000000ba1631d83800000000000002a8fc9fc9a8000000000000010fc09962b <|
  consChunk 288 0x80000000000000082d18616c8000000000000005490fa9df800000000000004c6f860c8e <|
  0x800000000000c576aa27588e80000000000058eadaff4a62800000000000000044e95620

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5260` pass. -/
theorem node5260_first : firstCheck 5260 node5260 = true := by
  cega

/-- The fields `13` to `24` of the node `5260` pass. -/
theorem node5260_second : fieldsCheck 13 12 5260 node5260 = true := by
  cega

/-- The stored value of the node `5261`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5261 : ℕ :=
  consChunk 288 0x800000000000000f17393ef38000000000000044f532506c7fffffffffffff87d46c89ac <|
  consChunk 288 0x800000000000000ab7b0e7a37ffffffffffffff0181a90327fffffffffffffec019e86e6 <|
  consChunk 288 0x7ffffffffffffff9e55ab8ba80000000000000070a9f75067ffffffffffffff7481f89c7 <|
  consChunk 288 0x8000000000000003278759047ffffffffffffffce9b555b680000000000000065c1325cd <|
  consChunk 288 0x7ffffffffffffffd8e025f587ffffffffffffffd9e928810800000000000000316d3c9e9 <|
  consChunk 288 0x7fffffffffffffff405e3eeb8000000000000002d93f0373800000000000000000a49d11 <|
  consChunk 288 0x7fffffffffffffff988ede478000000000000001ae126ef07ffffffffffffffe9a4fd632 <|
  consChunk 288 0x7ffffffffffffffec8ad59197fffffffffffffffa483b68f7ffffffffffffffe32c9f262 <|
  consChunk 288 0x80000000000d1f0706c853d88000000001af8292e41a37ae7fffffffffffffffed761f71 <|
  consChunk 288 0x80000000000008606aec43e380000000000085f22302aed08000000000003e0702bd8098 <|
  consChunk 288 0x8000000000001d413645834e80000000000006a7213675ba80000000000020cb7d2091a4 <|
  consChunk 288 0x800000000000046082d6335680000000000000f21d7c2a928000000000000f28fece102e <|
  consChunk 288 0x80000000000000738eea1c7c8000000000000067e89c65c18000000000000023078d461c <|
  consChunk 288 0x800000000000004e0612de25800000000000000305c399a68000000000000135cff915b7 <|
  consChunk 288 0x8000000000000042fa0bd827800000000000008bf705789a800000000000000d00e2c6b9 <|
  consChunk 288 0x800000000000000b8e125ba4800000000000002976c53fdf8000000000000010e8086ba1 <|
  consChunk 288 0x800000000000000808667327800000000000000544ea6722800000000000004b06175b29 <|
  0x800000000000c518a0ac99818000000000005883fab96a5d80000000000000004493cac1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5261` pass. -/
theorem node5261_first : firstCheck 5261 node5261 = true := by
  cega

/-- The fields `13` to `24` of the node `5261` pass. -/
theorem node5261_second : fieldsCheck 13 12 5261 node5261 = true := by
  cega

/-- The stored value of the node `5262`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5262 : ℕ :=
  consChunk 288 0x800000000000000ed991e03a8000000000000043b7ef252d7fffffffffffff899b60d761 <|
  consChunk 288 0x800000000000000a8968c9e67ffffffffffffff05be8aae17fffffffffffffec5a1259fd <|
  consChunk 288 0x7ffffffffffffff9ff4dd6048000000000000006ed4a2a2d7ffffffffffffff76d487aeb <|
  consChunk 288 0x80000000000000031a3f84fd7ffffffffffffffcf66ec85a8000000000000006416dee14 <|
  consChunk 288 0x7ffffffffffffffd9812eb547ffffffffffffffda93dfc9580000000000000030a24de45 <|
  consChunk 288 0x7fffffffffffffff4307b4b68000000000000002cd0dd16d800000000000000000476064 <|
  consChunk 288 0x7fffffffffffffff9aa1d1a18000000000000001a7307f547ffffffffffffffea0a6039b <|
  consChunk 288 0x7ffffffffffffffecdfdb8907fffffffffffffffa680b87b7ffffffffffffffe3a788045 <|
  consChunk 288 0x80000000000cff84ae96cdae8000000001ac9de4eca1ee0e7fffffffffffffffed766957 <|
  consChunk 288 0x800000000000084328bccd4d800000000000840b84d15de78000000000003dc6ee034936 <|
  consChunk 288 0x8000000000001d1ee59a21d580000000000006810a2257518000000000002039bdb6d72b <|
  consChunk 288 0x800000000000044bddc7a7c280000000000000ebaf85f9648000000000000ee9281a966a <|
  consChunk 288 0x8000000000000071376a1b108000000000000064bf36581a8000000000000021ed34ff41 <|
  consChunk 288 0x800000000000004befcfa9428000000000000003048b7e1c800000000000012ee37aa72c <|
  consChunk 288 0x8000000000000041276f0de28000000000000089c64c5a93800000000000000c8f75668c <|
  consChunk 288 0x800000000000000b7d6b736e80000000000000286021efca8000000000000010d4da9bef <|
  consChunk 288 0x8000000000000007e46a38a8800000000000000541fb97bd8000000000000049a0c9148e <|
  0x800000000000c4baab87eae9800000000000581da57820da8000000000000000443efa0c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5262` pass. -/
theorem node5262_first : firstCheck 5262 node5262 = true := by
  cega

/-- The fields `13` to `24` of the node `5262` pass. -/
theorem node5262_second : fieldsCheck 13 12 5262 node5262 = true := by
  cega

/-- The stored value of the node `5263`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5263 : ℕ :=
  consChunk 288 0x800000000000000e9c71a9af80000000000000428063448c7fffffffffffff8b5b704895 <|
  consChunk 288 0x800000000000000a5b8cbb4d7ffffffffffffff09eeeda217fffffffffffffecb153f4ab <|
  consChunk 288 0x7ffffffffffffffa1927238a8000000000000006d05a31457ffffffffffffff79226b7e2 <|
  consChunk 288 0x80000000000000030d09a2da7ffffffffffffffd0333035e800000000000000626f1bb4c <|
  consChunk 288 0x7ffffffffffffffda2277d4f7ffffffffffffffdb3b1f2998000000000000002fd76d604 <|
  consChunk 288 0x7fffffffffffffff45cc64a08000000000000002c0faf76980000000000000000005bd9d <|
  consChunk 288 0x7fffffffffffffff9c943e898000000000000001a04c4a7a7ffffffffffffffea6d9f5c3 <|
  consChunk 288 0x7ffffffffffffffed33c23ef7fffffffffffffffa85d8b9d7ffffffffffffffe42154747 <|
  consChunk 288 0x80000000000ce0735cac6a3b8000000001a9be93e01ee02d7fffffffffffffffed892d64 <|
  consChunk 288 0x80000000000008269a6635b2800000000000822fdb61e9cd8000000000003d86f7366d33 <|
  consChunk 288 0x8000000000001cfc795fc4b8800000000000065c207067978000000000001fabebbffc5a <|
  consChunk 288 0x8000000000000437e9f52ddb80000000000000e575a6a4888000000000000eab2b689dac <|
  consChunk 288 0x800000000000006eebf1f6b58000000000000061b3be563e8000000000000020dc2ea697 <|
  consChunk 288 0x8000000000000049e9fad22d800000000000000303f0efd1800000000000012837d59db9 <|
  consChunk 288 0x800000000000003f6746c8cc8000000000000087a02f5a4e800000000000000c23f27078 <|
  consChunk 288 0x800000000000000b6c11be25800000000000002751e19fae8000000000000010c37aa316 <|
  consChunk 288 0x8000000000000007c11fc83280000000000000053e569b4b8000000000000048452ad87c <|
  0x800000000000c45cceba42ad80000000000057b7d8ca481d800000000000000043eae2d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5263` pass. -/
theorem node5263_first : firstCheck 5263 node5263 = true := by
  cega

/-- The fields `13` to `24` of the node `5263` pass. -/
theorem node5263_second : fieldsCheck 13 12 5263 node5263 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
