/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0946
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7664` to `7671` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7664` to `7671`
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

* `node7664` to `node7671`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7664_first`, `_second` to `node7671_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7664`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7664 : ℕ :=
  consChunk 288 0x80000000000000fa9943fa9b800000000000012387a87d617ffffffffffffed042570ed2 <|
  consChunk 288 0x8000000000000078ea4e53767fffffffffffff6a32ad27fb7fffffffffffff41f502c241 <|
  consChunk 288 0x7fffffffffffffb89c49194a800000000000001ed8fd3b797fffffffffffffa5edda1410 <|
  consChunk 288 0x8000000000000013aeb6df247fffffffffffffd92608f47d8000000000000034b805db9b <|
  consChunk 288 0x7fffffffffffffe3d254baee7fffffffffffffe78069f0e1800000000000001f14a8bdc9 <|
  consChunk 288 0x7ffffffffffffff46605c80480000000000000199eb2409880000000000000014f83c685 <|
  consChunk 288 0x7ffffffffffffffd27aaf0718000000000000011399952747ffffffffffffff38276f5a9 <|
  consChunk 288 0x7ffffffffffffff48749b2957ffffffffffffffd956a2c877ffffffffffffff0ac4290e3 <|
  consChunk 288 0x80000005ee68b5d307f92b1f8000000620ec16b39254281d80000000000000030b594039 <|
  consChunk 288 0x800000017107e5bb572a09a88000000281c9d2c686c0b6b680000004744c939821a4c85a <|
  consChunk 288 0x800000000cf67fec5049115a80000000763f591a8796c4f580000000dab73f2e66d9fb47 <|
  consChunk 288 0x800000001c4e10f3f3d6c48b800000003218da782eb04310800000004f29aaea97a876b9 <|
  consChunk 288 0x800000000846548f28d02886800000000fcf87c1fc553ed08000000008dba5235b2dbf29 <|
  consChunk 288 0x800000000b3c1e18b61858118000000000d9d0f02370b19e800000000d01509fb2b72bd0 <|
  consChunk 288 0x8000000003cd4256b3fe8c1a8000000004809ff6b30d276f800000000141406313d6a334 <|
  consChunk 288 0x800000000012886585b9c68d8000000003d72cb5d540c07380000000001c2bf525a94136 <|
  consChunk 288 0x8000000000000000321fac4b80000000000d653b8554905780000000028868959f6439eb <|
  0x80000000000a1db0a90e6ff880000000000a1d391c12ff3b8000000000000000032eb467

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7664` pass. -/
theorem node7664_first : firstCheck 7664 node7664 = true := by
  cega

/-- The fields `13` to `24` of the node `7664` pass. -/
theorem node7664_second : fieldsCheck 13 12 7664 node7664 = true := by
  cega

/-- The stored value of the node `7665`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7665 : ℕ :=
  consChunk 288 0x80000000000000fb73b084d28000000000000123c8592da07ffffffffffffed0c154b6e7 <|
  consChunk 288 0x80000000000000799b8388ae7fffffffffffff6925ef570c7fffffffffffff40c7bdd3be <|
  consChunk 288 0x7fffffffffffffb858d19fa6800000000000001efa5205617fffffffffffffa5916fee81 <|
  consChunk 288 0x8000000000000013d9b3a8dd7fffffffffffffd8db81902c80000000000000350787237d <|
  consChunk 288 0x7fffffffffffffe3b3a95dbf7fffffffffffffe758e1b91f800000000000001f47b6dcf2 <|
  consChunk 288 0x7ffffffffffffff46dd6fb7f8000000000000019bee3335d800000000000000169af81e5 <|
  consChunk 288 0x7ffffffffffffffd31838d6f800000000000001148b3b66d7ffffffffffffff364170720 <|
  consChunk 288 0x7ffffffffffffff47472eb297ffffffffffffffdaf374e797ffffffffffffff09572996a <|
  consChunk 288 0x80000005ec9ef13f4bc6d4f0800000061debffeb35b56ce98000000000000002f59d74ec <|
  consChunk 288 0x8000000171f6d6fb7703fd4280000002829cf0fc949dbdb080000004742f0a47cd6ceed4 <|
  consChunk 288 0x800000000cfb32e10812839f80000000767957208733551180000000db5821b4cf5800be <|
  consChunk 288 0x800000001c4f52ed59aa57ed80000000320dfcbfff00cbb6800000004f2a17a4fee81adb <|
  consChunk 288 0x800000000842206d41cb1edc800000000fdc6e3a3680f5c68000000008dfac1bcc54cfd2 <|
  consChunk 288 0x800000000b47a07278b869b78000000000d926ba5a17eb88800000000d0d4b74913be7d9 <|
  consChunk 288 0x8000000003ce71ab2071c8ff80000000048a48b03a4912e780000000014133d9cc0c64c3 <|
  consChunk 288 0x8000000000123c346ebf20418000000003d6527e6077bb3280000000001ca877d89813b3 <|
  consChunk 288 0x800000000000000031a978da80000000000d8b62ba90ef3f800000000284acf35fb7e665 <|
  0x80000000000a1ad6875981ff80000000000a1a5f626c0b818000000000000000032da5fb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7665` pass. -/
theorem node7665_first : firstCheck 7665 node7665 = true := by
  cega

/-- The fields `13` to `24` of the node `7665` pass. -/
theorem node7665_second : fieldsCheck 13 12 7665 node7665 = true := by
  cega

/-- The stored value of the node `7666`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7666 : ℕ :=
  consChunk 288 0x80000000000000fc349cb8f48000000000000123ee75ee237ffffffffffffed157af90b3 <|
  consChunk 288 0x800000000000007a4432abed7fffffffffffff68268697ae7fffffffffffff3fae1c0f69 <|
  consChunk 288 0x7fffffffffffffb81c0e23ab800000000000001f194e48987fffffffffffffa53b329a4b <|
  consChunk 288 0x800000000000001402ad422b7fffffffffffffd89581d74a80000000000000355082d2d1 <|
  consChunk 288 0x7fffffffffffffe39616c1367fffffffffffffe733b4b3b9800000000000001f78d7fa38 <|
  consChunk 288 0x7ffffffffffffff4763260568000000000000019dd7a524b800000000000000182af4244 <|
  consChunk 288 0x7ffffffffffffffd3a565115800000000000001155a6357d7ffffffffffffff346a4b445 <|
  consChunk 288 0x7ffffffffffffff46336b6e97ffffffffffffffdc847c2d97ffffffffffffff080f21901 <|
  consChunk 288 0x80000005eac4fc4080e3fe73800000061add232738bf31df8000000000000002df64d75a <|
  consChunk 288 0x8000000172e22f44807c31d08000000283688500fea3143480000004740445e6211c8614 <|
  consChunk 288 0x800000000cffe5626de326f08000000076b33516d81ac0d580000000dbf7e0430c87b9f3 <|
  consChunk 288 0x800000001c4fec2e5b7296148000000032029ae1094cc9bc800000004f2a6787d6f0a715 <|
  consChunk 288 0x80000000083dcae654c1d832800000000fe8fd39bbeac95e8000000008e373b389ef5bbf <|
  consChunk 288 0x800000000b5316fbd38f31668000000000d87179beb57820800000000d1930f5c10bf392 <|
  consChunk 288 0x8000000003cfbb061ac57792800000000493f570d9404ca68000000001412e1be8bab48d <|
  consChunk 288 0x800000000011ee7151d05e6a8000000003d59b742e39827f80000000001d2f9ed7fbc1db <|
  consChunk 288 0x8000000000000000313635e280000000000daebed99ad044800000000280de6653bd5bf7 <|
  0x80000000000a17e86f2f821280000000000a1771ad8ecefc8000000000000000032c8cb5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7666` pass. -/
theorem node7666_first : firstCheck 7666 node7666 = true := by
  cega

/-- The fields `13` to `24` of the node `7666` pass. -/
theorem node7666_second : fieldsCheck 13 12 7666 node7666 = true := by
  cega

/-- The stored value of the node `7667`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7667 : ℕ :=
  consChunk 288 0x80000000000000fcdbc8df148000000000000123f9cc4b777ffffffffffffed20594a2d2 <|
  consChunk 288 0x800000000000007ae40c9a947fffffffffffff6734cb04ed7fffffffffffff3ea86c9a4a <|
  consChunk 288 0x7fffffffffffffb7e620c74d800000000000001f35e219b27fffffffffffffa4eb5624b8 <|
  consChunk 288 0x8000000000000014298297887fffffffffffffd854368b45800000000000003592d42f92 <|
  consChunk 288 0x7fffffffffffffe379bd3a747fffffffffffffe710e4620b800000000000001fa7dc980a <|
  consChunk 288 0x7ffffffffffffff47f1808018000000000000019fa69d22d80000000000000019a88a79d <|
  consChunk 288 0x7ffffffffffffffd42244476800000000000001160720ae47ffffffffffffff32a2937fe <|
  consChunk 288 0x7ffffffffffffff453ab244f7ffffffffffffffde08a4cb67ffffffffffffff06ecb1bb5 <|
  consChunk 288 0x80000005e8da7f049600adfe8000000617bf381b123309438000000000000002c8ca5cb6 <|
  consChunk 288 0x8000000173c9be844ed550b480000002842c4b7d77f4ef838000000473cbed8f18e630fd <|
  consChunk 288 0x800000000d0495c8a16326dd8000000076ece3a1ddd6556c80000000dc965c5de07d314e <|
  consChunk 288 0x800000001c4fd8bd8f67a0698000000031f6b09d5ef839d4800000004f2a91db214e72b8 <|
  consChunk 288 0x80000000083953f65c64cde1800000000ff52ef2d5b8a53f8000000008e6f9b9a938dc71 <|
  consChunk 288 0x800000000b5e7f515f7f92058000000000d7b1c5bf8a923a800000000d24fcf8c9fb169f <|
  consChunk 288 0x8000000003d11d3de27818ac80000000049da519576e9e3b8000000001412f0c2147df8d <|
  consChunk 288 0x8000000000119fa6694d02888000000003d5083305dc2e2480000000001dc177ff63e672 <|
  consChunk 288 0x800000000000000030c5d33e80000000000dcefa80da71a080000000027cfeab45786a39 <|
  0x80000000000a14e674fbe63680000000000a147011fb41aa8000000000000000032b68b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7667` pass. -/
theorem node7667_first : firstCheck 7667 node7667 = true := by
  cega

/-- The fields `13` to `24` of the node `7667` pass. -/
theorem node7667_second : fieldsCheck 13 12 7667 node7667 = true := by
  cega

/-- The stored value of the node `7668`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7668 : ℕ :=
  consChunk 288 0x80000000000000fd68fbb4cb8000000000000123ea30ab8f7ffffffffffffed2cb2a61b9 <|
  consChunk 288 0x800000000000007b7ac514987fffffffffffff66511095107fffffffffffff3db6f94483 <|
  consChunk 288 0x7fffffffffffffb7b72a1e96800000000000001f4ffe1f527fffffffffffffa4a20cd3cf <|
  consChunk 288 0x80000000000000144e1334c97fffffffffffffd817cb12208000000000000035ce582eba <|
  consChunk 288 0x7fffffffffffffe35ebd545c7fffffffffffffe6f0713665800000000000001fd495a1ab <|
  consChunk 288 0x7ffffffffffffff48888e521800000000000001a15a4432b8000000000000001b1427529 <|
  consChunk 288 0x7ffffffffffffffd48ee5ad980000000000000116918f0757ffffffffffffff30eacc6a2 <|
  consChunk 288 0x7ffffffffffffff445e489d97ffffffffffffffdf7ee248e7ffffffffffffff05f05ef17 <|
  consChunk 288 0x80000005e6df3236932e4c1a80000006149205689605fc568000000000000002b1e8fdd3 <|
  consChunk 288 0x8000000174ad5bca1fa1b0c58000000284e80b1f06a90119800000047385b6d5288b6194 <|
  consChunk 288 0x800000000d0942d238056e1080000000772656e4a3baa28f80000000dd337ccfa34ca22a <|
  consChunk 288 0x800000001c4f15a2c721406e8000000031ea3b662d57f13a800000004f2a907659a73feb <|
  consChunk 288 0x800000000834bb9e8c9ae82a800000001000fe269c1322028000000008ea3c59911f11bd <|
  consChunk 288 0x800000000b69d75258f43e038000000000d6e825c3c7be06800000000d30abba9fa2148f <|
  consChunk 288 0x8000000003d297605bdcc7438000000004a7568b374c453180000000014136b5af07540f <|
  consChunk 288 0x800000000011505e6ff2e9118000000003d49963d1c6c93080000000001e5e05a0e8f8c8 <|
  consChunk 288 0x80000000000000003058410e80000000000debcbcff0994b8000000002790f9e2bdf64d7 <|
  0x80000000000a11d0b1a8de2080000000000a115aa8afdff18000000000000000032a3a0f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7668` pass. -/
theorem node7668_first : firstCheck 7668 node7668 = true := by
  cega

/-- The fields `13` to `24` of the node `7668` pass. -/
theorem node7668_second : fieldsCheck 13 12 7668 node7668 = true := by
  cega

/-- The stored value of the node `7669`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7669 : ℕ :=
  consChunk 288 0x80000000000000fddc1f5fbf8000000000000123bf9ce1cb7ffffffffffffed3a8736265 <|
  consChunk 288 0x800000000000007c0826568e7fffffffffffff657b9147117fffffffffffff3cd9edc8aa <|
  consChunk 288 0x7fffffffffffffb78f3a8a25800000000000001f67994aca7fffffffffffffa45f76af41 <|
  consChunk 288 0x8000000000000014704522c27fffffffffffffd7e05fd996800000000000003602f9ca60 <|
  consChunk 288 0x7fffffffffffffe34530ce387fffffffffffffe6d2592713800000000000001ffedc6a2f <|
  consChunk 288 0x7ffffffffffffff49282843f800000000000001a2f2179b78000000000000001c6e2dad6 <|
  consChunk 288 0x7ffffffffffffffd4eb69b0680000000000000116fa1e9837ffffffffffffff2f434db05 <|
  consChunk 288 0x7ffffffffffffff439f2aec37ffffffffffffffe0e6467dd7ffffffffffffff051a54761 <|
  consChunk 288 0x80000005e4d2ee74f758190b8000000611556ebc5cda098680000000000000029ada7d0f <|
  consChunk 288 0x80000001758ceb569634696d80000002859b9defb437285f80000004733173a2d0c063ad <|
  consChunk 288 0x800000000d0debe5591fd69b80000000775f88a1b8ba22ef80000000ddcf316f09001391 <|
  consChunk 288 0x800000001c4da1d49e38b7b88000000031dd3bbf73c24cc2800000004f2a617249aa7c5f <|
  consChunk 288 0x80000000083001f41a73f86a80000000100c66b711a717428000000008ed3a6bb6993325 <|
  consChunk 288 0x800000000b751d5010f1273b8000000000d6150bb6e57e04800000000d3c3a34ae6a622e <|
  consChunk 288 0x8000000003d428c4ecf2a15c8000000004b108b72efa4dc2800000000141454b483a8650 <|
  consChunk 288 0x80000000001101254cb9e0e18000000003d44fd7cf25ad6a80000000001f053de7760c9e <|
  consChunk 288 0x80000000000000002fed6fb980000000000e04f4f8acbd55800000000275134d82fb135d <|
  0x80000000000a0ea73777a31380000000000a0e318401fb348000000000000000032900ea

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7669` pass. -/
theorem node7669_first : firstCheck 7669 node7669 = true := by
  cega

/-- The fields `13` to `24` of the node `7669` pass. -/
theorem node7669_second : fieldsCheck 13 12 7669 node7669 = true := by
  cega

/-- The stored value of the node `7670`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7670 : ℕ :=
  consChunk 288 0x80000000000000fe3556c00680000000000001237a469e107ffffffffffffed49d38e5ee <|
  consChunk 288 0x800000000000007c8c1fc9137fffffffffffff64b45ce1eb7fffffffffffff3c11457815 <|
  consChunk 288 0x7fffffffffffffb76e471acb800000000000001f7cb52b767fffffffffffffa4239516d7 <|
  consChunk 288 0x800000000000001490096e287fffffffffffffd7ae02f67e800000000000003630bb6c9a <|
  consChunk 288 0x7fffffffffffffe32d25387e7fffffffffffffe6b696c78180000000000000202698d8b9 <|
  consChunk 288 0x7ffffffffffffff49cfba7e2800000000000001a46e2362f8000000000000001db6dfa45 <|
  consChunk 288 0x7ffffffffffffffd53812f698000000000000011741cec8c7ffffffffffffff2dac31e12 <|
  consChunk 288 0x7ffffffffffffff42fdec53f7ffffffffffffffe23e15abf7ffffffffffffff046a36e9c <|
  consChunk 288 0x80000005e2b5b4f456930df7800000060e097cb2be9a79f2800000000000000283b65272 <|
  consChunk 288 0x80000001766861d747cbf547800000028646f68c5640c8498000000472cf1a0d78d204f1 <|
  consChunk 288 0x800000000d12912becc9614c8000000077987920983960f180000000de6974f0661eb477 <|
  consChunk 288 0x800000001c4b7ec0760be4ee8000000031cfb5f5b103ca08800000004f2a07e778373242 <|
  consChunk 288 0x80000000082b272b11d722b280000000101765ff49d69a868000000008eff3a4141ed410 <|
  consChunk 288 0x800000000b805023b8c2975f8000000000d538d3c64e6667800000000d47a6486604eae3 <|
  consChunk 288 0x8000000003d5d10ce08ebbdf8000000004babaa79e34d0d38000000001415b1fc4e3c34d <|
  consChunk 288 0x800000000010b288648ec4cc8000000003d42c948437d59480000000001fb70aee60930a <|
  consChunk 288 0x80000000000000002f854fed80000000000e1a44b275274c8000000002710c05899c4b90 <|
  0x80000000000a0b6a169432f180000000000a0af4b431755880000000000000000327bd61

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7670` pass. -/
theorem node7670_first : firstCheck 7670 node7670 = true := by
  cega

/-- The fields `13` to `24` of the node `7670` pass. -/
theorem node7670_second : fieldsCheck 13 12 7670 node7670 = true := by
  cega

/-- The stored value of the node `7671`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7671 : ℕ :=
  consChunk 288 0x80000000000000fe75066a7180000000000001231aa8c0da7ffffffffffffed5a901fc59 <|
  consChunk 288 0x800000000000007d06cc84937fffffffffffff63fb51df327fffffffffffff3b5cc362e2 <|
  consChunk 288 0x7fffffffffffffb7542476cf800000000000001f8f5fe6fa7fffffffffffffa3ee45277c <|
  consChunk 288 0x8000000000000014ad5e56b17fffffffffffffd780aca411800000000000003657bb565f <|
  consChunk 288 0x7fffffffffffffe31699610e7fffffffffffffe69d21199a80000000000000204bc4642c <|
  consChunk 288 0x7ffffffffffffff4a7e28b03800000000000001a5cf1bbd98000000000000001eee4fc4e <|
  consChunk 288 0x7ffffffffffffffd57551d83800000000000001176a498277ffffffffffffff2c25525a5 <|
  consChunk 288 0x7ffffffffffffff427aaa6997ffffffffffffffe385d32f37ffffffffffffff03df11ecc <|
  consChunk 288 0x80000005e087af665f8c22ac800000060aae5cc75767995c80000000000000026c90f986 <|
  consChunk 288 0x80000001773fc41402ef0e338000000286ea200dad78a37680000004725ec45e9ee4606b <|
  consChunk 288 0x800000000d17338499635a208000000077d12ea432f62ee280000000df024c583549ff50 <|
  consChunk 288 0x800000001c48b04e5db68d088000000031c1b1fd865269d5800000004f298b8f95d8ec7d <|
  consChunk 288 0x8000000008262b9acb0a7ec9800000001021fadd955545f98000000008f26893d643c3de <|
  consChunk 288 0x800000000b8b6f258528960d8000000000d453c94026e319800000000d52eeb723925c96 <|
  consChunk 288 0x8000000003d79012d5f6455b8000000004c46b84acb7ea72800000000141789a0e280a56 <|
  consChunk 288 0x800000000010651653fca4618000000003d430cdf0125a0d800000000020734baa23142c <|
  consChunk 288 0x80000000000000002f1fd2a080000000000e2b9668bca65480000000026cfc506a61bca7 <|
  0x80000000000a081964073c1b80000000000a07a44e5aad32800000000000000003266f91

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7671` pass. -/
theorem node7671_first : firstCheck 7671 node7671 = true := by
  cega

/-- The fields `13` to `24` of the node `7671` pass. -/
theorem node7671_second : fieldsCheck 13 12 7671 node7671 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
