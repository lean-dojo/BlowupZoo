/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0957
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7752` to `7759` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7752` to `7759`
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

* `node7752` to `node7759`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7752_first`, `_second` to `node7759_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7752`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7752 : ℕ :=
  consChunk 288 0x800000000000004437fbba4380000000000000404fafb71a7fffffffffffffcb40f7679e <|
  consChunk 288 0x80000000000000468d366aab7fffffffffffffb45f7692367fffffffffffffb672702e93 <|
  consChunk 288 0x7fffffffffffffdac7a11637800000000000001295a118827fffffffffffffca4a82eab3 <|
  consChunk 288 0x800000000000000626e67be37ffffffffffffff24641a355800000000000001656c28bc2 <|
  consChunk 288 0x7ffffffffffffff32ad846ad7ffffffffffffff22eeaa91c800000000000000b939f8018 <|
  consChunk 288 0x7ffffffffffffff922996ca7800000000000000e8b49b2f08000000000000001a1e82b80 <|
  consChunk 288 0x7fffffffffffffff0c705eb5800000000000000bf2d1c6007ffffffffffffff76b5c5c55 <|
  consChunk 288 0x7ffffffffffffffc03aa21f8800000000000000010af9a5b7ffffffffffffff61d9a0ae4 <|
  consChunk 288 0x800000046d34aab8d7cfbdf0800000045415e341ca64173d800000000000000031ed871a <|
  consChunk 288 0x80000001797fd454005480f4800000024898d561f55d545b800000039f560e3515989424 <|
  consChunk 288 0x800000000e280ed4b982e34b8000000082ea7b5cb0ec63ae80000000f22ec5ef1081dc6f <|
  consChunk 288 0x8000000016e7ed8ae3e43eb8800000002ba13a81ffcd4c30800000004e73c1303439821f <|
  consChunk 288 0x800000000566ab0e682af2af800000000dc39b222f4d74b980000000075cb4bfc26aadc9 <|
  consChunk 288 0x800000000bccd47757a8daa180000000006af05af9b6509e800000000c6adf3418872316 <|
  consChunk 288 0x8000000004f3d88d057f61e98000000006619d277a996d268000000001959fc9fdb75c5b <|
  consChunk 288 0x80000000002e84f59c75514a8000000005685cc09450e68880000000008266bc3b4bf170 <|
  consChunk 288 0x800000000000000021f00bd48000000000121e2625f54c1f800000000270c912c7a26117 <|
  0x80000000000826d266258cf1800000000008264405d0972380000000000000000291b15b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7752` pass. -/
theorem node7752_first : firstCheck 7752 node7752 = true := by
  cega

/-- The fields `13` to `24` of the node `7752` pass. -/
theorem node7752_second : fieldsCheck 13 12 7752 node7752 = true := by
  cega

/-- The stored value of the node `7753`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7753 : ℕ :=
  consChunk 288 0x8000000000000040b6589a8c800000000000003c8dc41f997fffffffffffffcee9e6a0b7 <|
  consChunk 288 0x8000000000000044fb40fd417fffffffffffffb68a136fce7fffffffffffffb93fe10935 <|
  consChunk 288 0x7fffffffffffffdb77370cd68000000000000012438181547fffffffffffffcb47ce1b9e <|
  consChunk 288 0x8000000000000005d99a5dfa7ffffffffffffff2c6aee6318000000000000015cb2772ad <|
  consChunk 288 0x7ffffffffffffff3a420883c7ffffffffffffff27663e453800000000000000b116c03b3 <|
  consChunk 288 0x7ffffffffffffff94e2ea5b5800000000000000e28574a5d8000000000000001a6a2d3d5 <|
  consChunk 288 0x7fffffffffffffff205a960c800000000000000bc5cb76197ffffffffffffff79be9419e <|
  consChunk 288 0x7ffffffffffffffc0c6c8f6780000000000000002402c9877ffffffffffffff63423ae9f <|
  consChunk 288 0x800000046693af47a2894c7e800000044d07a9de50d7f5b180000000000000002486972c <|
  consChunk 288 0x800000017890d42ae76461e780000002465f706fda204bb7800000039ab713a56201e591 <|
  consChunk 288 0x800000000e282ef4f9a2b63d8000000082e2c09dd4bf113f80000000f1e6b1ae6baaacca <|
  consChunk 288 0x8000000016d43298256fc4ff800000002b8fa2ba5db1b13c800000004e6ba9877ec23ada <|
  consChunk 288 0x80000000055bc9711d6c8817800000000db0f48aebeed98780000000075516c29f8badb8 <|
  consChunk 288 0x800000000bbdaf99da8dfc248000000000698dd849d0eb13800000000c580f2cd58a4db1 <|
  consChunk 288 0x8000000004f4ea5f24d73c7e80000000065e33bfe474bd67800000000194de2eb4c7cb8c <|
  consChunk 288 0x80000000002f5696cef5f93a80000000056f01bcf458bbf88000000000834a65d49fcebf <|
  consChunk 288 0x800000000000000021e046a5800000000012708fb0fc8901800000000274dcf8fd7a512f <|
  0x8000000000081f2beab7b8398000000000081e9d30616ac480000000000000000290dc3e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7753` pass. -/
theorem node7753_first : firstCheck 7753 node7753 = true := by
  cega

/-- The fields `13` to `24` of the node `7753` pass. -/
theorem node7753_second : fieldsCheck 13 12 7753 node7753 = true := by
  cega

/-- The stored value of the node `7754`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7754 : ℕ :=
  consChunk 288 0x800000000000003d35b4dbbf8000000000000038ceaf32437fffffffffffffd28ec9da3a <|
  consChunk 288 0x800000000000004366324b327fffffffffffffb8b774d7ef7fffffffffffffbc0e9fdf71 <|
  consChunk 288 0x7fffffffffffffdc273fc3188000000000000011f0c0aaf67fffffffffffffcc473349ae <|
  consChunk 288 0x80000000000000058d01bc187ffffffffffffff345fc07188000000000000015406b6a12 <|
  consChunk 288 0x7ffffffffffffff41dd23f1f7ffffffffffffff2be23efc8800000000000000a8faa61ef <|
  consChunk 288 0x7ffffffffffffff97ad5d0a3800000000000000dc47487f08000000000000001aba606d6 <|
  consChunk 288 0x7fffffffffffffff342f7b1c800000000000000b974ebb5c7ffffffffffffff7cced90a1 <|
  consChunk 288 0x7ffffffffffffffc148a2ff5800000000000000037940b4b7ffffffffffffff64b5f8878 <|
  consChunk 288 0x800000045fe9cefc401ef6fb8000000445f323c30290d70080000000000000001685d579 <|
  consChunk 288 0x80000001779ba1edb20e7e0780000002441dcede3093c01880000003960e0d49e5feaca0 <|
  consChunk 288 0x800000000e282d2f9d7f7e748000000082d97832cd957cd180000000f19ab2ca18aef475 <|
  consChunk 288 0x8000000016c09d8d1f6bb241800000002b7e2d753d10ca43800000004e6346aaee3e757c <|
  consChunk 288 0x800000000550e3d0036695f9800000000d9e55e04c40838780000000074d865a4b1796d4 <|
  consChunk 288 0x800000000bae2ac052dc06ff8000000000682c9e838b23cc800000000c451042104cee52 <|
  consChunk 288 0x8000000004f5ba7c6a15bb4480000000065a87c58ad1a67280000000019400b122187e44 <|
  consChunk 288 0x8000000000302b6dcd9378fe8000000005758b8fc1ee977e800000000084283da8ccb385 <|
  consChunk 288 0x800000000000000021d094bb800000000012c7338b79cc5080000000027902a3a0af5741 <|
  0x80000000000817768b8396ee80000000000816e7771903ed8000000000000000028fff78

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7754` pass. -/
theorem node7754_first : firstCheck 7754 node7754 = true := by
  cega

/-- The fields `13` to `24` of the node `7754` pass. -/
theorem node7754_second : fieldsCheck 13 12 7754 node7754 = true := by
  cega

/-- The stored value of the node `7755`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7755 : ℕ :=
  consChunk 288 0x8000000000000039b6c670c18000000000000035132b36067fffffffffffffd62ef38eb0 <|
  consChunk 288 0x8000000000000041ce72e1957fffffffffffffbae717e2fe7fffffffffffffbede108264 <|
  consChunk 288 0x7fffffffffffffdcd77fb43c80000000000000119d7790e67fffffffffffffcd48679122 <|
  consChunk 288 0x8000000000000005413e637f7ffffffffffffff3c3f714f68000000000000014b6c3a1d8 <|
  consChunk 288 0x7ffffffffffffff497bd61767ffffffffffffff306215057800000000000000a0e8e9d69 <|
  consChunk 288 0x7ffffffffffffff9a877bfe1800000000000000d5fc161d58000000000000001b0e66ddd <|
  consChunk 288 0x7fffffffffffffff47ec807d800000000000000b676bf1e07ffffffffffffff7fe5de448 <|
  consChunk 288 0x7ffffffffffffffc1c04a0f980000000000000004b5f6ac17ffffffffffffff6634a7af3 <|
  consChunk 288 0x80000004593777ef2860efe4800000043ed8b80d2d3cff16800000000000000007eb7507 <|
  consChunk 288 0x8000000176a05f69396e03bf8000000241d42a5f06a507b180000003915b576df12b269b <|
  consChunk 288 0x800000000e280a11ebb0429e8000000082cea7aba28368e580000000f14ad9cd8b194f8c <|
  consChunk 288 0x8000000016ad30ded5e3d328800000002b6cdd21ad4e9562800000004e5a9b83fa58be86 <|
  consChunk 288 0x800000000545fadb8ff4b8e3800000000d8bc3567d1c6b8d8000000007460498c40562dd <|
  consChunk 288 0x800000000b9e4953d26cde26800000000066ccf0db840922800000000c31e7bb5e082ac9 <|
  consChunk 288 0x8000000004f64811cc01424080000000065699b1108de4a08000000001930863889a8575 <|
  consChunk 288 0x8000000000310381ffbc045d80000000057bf7eef48441298000000000850031a1f90bea <|
  consChunk 288 0x800000000000000021c0f2e7800000000013225a3347da2780000000027d3a049709f8aa <|
  0x8000000000080fb26e5dd9438000000000080f22ffd57bdc8000000000000000028f1b21

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7755` pass. -/
theorem node7755_first : firstCheck 7755 node7755 = true := by
  cega

/-- The fields `13` to `24` of the node `7755` pass. -/
theorem node7755_second : fieldsCheck 13 12 7755 node7755 = true := by
  cega

/-- The stored value of the node `7756`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7756 : ℕ :=
  consChunk 288 0x80000000000000363a0f34cb80000000000000315bbb6f447fffffffffffffd9c9eb1d06 <|
  consChunk 288 0x8000000000000040344887d87fffffffffffffbd18a086f97fffffffffffffc1adc3189f <|
  consChunk 288 0x7fffffffffffffdd87d5deb4800000000000001149b4f65f7fffffffffffffce4b3d614f <|
  consChunk 288 0x8000000000000004f66733c77ffffffffffffff44080048e80000000000000142e4e86ad <|
  consChunk 288 0x7ffffffffffffff511be5bfb7ffffffffffffff34e550a3f80000000000000098e3e0e6b <|
  consChunk 288 0x7ffffffffffffff9d70482b1800000000000000cfa555c308000000000000001b65bb0d2 <|
  consChunk 288 0x7fffffffffffffff5b8cfa44800000000000000b362b78627ffffffffffffff83031aec5 <|
  consChunk 288 0x7ffffffffffffffc22e2e4f480000000000000005f5e1ab17ffffffffffffff67be807a2 <|
  consChunk 288 0x80000004527cf1f617a393638000000437b8aacf06a7a6547ffffffffffffffff8ba5937 <|
  consChunk 288 0x80000001759f1c73a2effe75800000023f82a4084658c89f800000038c9f2bf49251561c <|
  consChunk 288 0x800000000e27c546a55d24928000000082c24cd231b6598880000000f0f72a52a6b276eb <|
  consChunk 288 0x800000001699ed22f6a6bb7c800000002b5bb117c50aa85e800000004e51a5e85dfb3020 <|
  consChunk 288 0x80000000053b0f20518a977a800000000d793fa6f65b2a1380000000073e91e104cba4ce <|
  consChunk 288 0x800000000b8e0e06b8c5ec318000000000656f15989c27af800000000c1e999e5930f25c <|
  consChunk 288 0x8000000004f691deceec8de580000000065269de9636bc00800000000191f60f771981e6 <|
  consChunk 288 0x800000000031ded64adfde68800000000582442c9942132a800000000085d230702aca93 <|
  consChunk 288 0x800000000000000021b15e0a800000000013824f483fd52f80000000028182d721d39423 <|
  0x80000000000807dfab96fe0c800000000008074fe2f0a0ff8000000000000000028e2f4e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7756` pass. -/
theorem node7756_first : firstCheck 7756 node7756 = true := by
  cega

/-- The fields `13` to `24` of the node `7756` pass. -/
theorem node7756_second : fieldsCheck 13 12 7756 node7756 = true := by
  cega

/-- The stored value of the node `7757`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7757 : ℕ :=
  consChunk 288 0x8000000000000032bfcee6e6800000000000002da89d60697fffffffffffffdd5f7afaa1 <|
  consChunk 288 0x800000000000003e97ccb14b7fffffffffffffbf4be436a67fffffffffffffc47d80205c <|
  consChunk 288 0x7fffffffffffffde3842f0f68000000000000010f57a97df7fffffffffffffcf4fac8863 <|
  consChunk 288 0x8000000000000004ac8536967ffffffffffffff4bb8d6cd98000000000000013a70db022 <|
  consChunk 288 0x7ffffffffffffff58bc18b6a7ffffffffffffff396bb477080000000000000090ecb6c83 <|
  consChunk 288 0x7ffffffffffffffa0675910c800000000000000c943d20a68000000000000001bc015e5e <|
  consChunk 288 0x7fffffffffffffff6f097d12800000000000000b038b4e0b7ffffffffffffff86264003f <|
  consChunk 288 0x7ffffffffffffffc2932afea80000000000000007385ba777ffffffffffffff6954425ac <|
  consChunk 288 0x800000044bba57edf11d7b0d80000004309316e23076a55b7fffffffffffffffe8f8afd2 <|
  consChunk 288 0x800000017497d3d7bbe228e5800000023d2940027442d08a8000000387d99c4aa22f1c7b <|
  consChunk 288 0x800000000e275d7c9b6079ec8000000082b45cba516b283580000000f09f98fc0f23dcf1 <|
  consChunk 288 0x800000001686d111185007f1800000002b4aa597afacdfce800000004e485e498ad3da8e <|
  consChunk 288 0x80000000053020fa421d9814800000000d66cbf91556160a8000000007372ded3fd76b8b <|
  consChunk 288 0x800000000b7d7aad47eee8cb8000000000641350b1529f02800000000c0b288700bed5bc <|
  consChunk 288 0x8000000004f69613f9ee26b680000000064df881121bfc45800000000190ca1f47100fbe <|
  consChunk 288 0x800000000032bd5d82f7589b8000000005886d29712b80b38000000000869e1f75d035f8 <|
  consChunk 288 0x800000000000000021a1d30f800000000013e75b4af071ad800000000285dc9951f8d7be <|
  0x800000000007fffe5da1f9ab800000000007ff6e3ae69e0c8000000000000000028d3c16

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7757` pass. -/
theorem node7757_first : firstCheck 7757 node7757 = true := by
  cega

/-- The fields `13` to `24` of the node `7757` pass. -/
theorem node7757_second : fieldsCheck 13 12 7757 node7757 = true := by
  cega

/-- The stored value of the node `7758`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7758 : ℕ :=
  consChunk 288 0x800000000000002f480388f08000000000000029f9c931ab7fffffffffffffe0efb05457 <|
  consChunk 288 0x800000000000003cf8ecbc117fffffffffffffc180e99d057fffffffffffffc74d481fab <|
  consChunk 288 0x7fffffffffffffdee8e9168e8000000000000010a0bd3bf97fffffffffffffd055d1fcc6 <|
  consChunk 288 0x80000000000000046393ae9b7ffffffffffffff5352c6a0c800000000000001320e608db <|
  consChunk 288 0x7ffffffffffffff605c32f5d7ffffffffffffff3df53519380000000000000089036df78 <|
  consChunk 288 0x7ffffffffffffffa36cdc405800000000000000c2d7a895b8000000000000001c1d6ebe6 <|
  consChunk 288 0x7fffffffffffffff8257e364800000000000000acf7f21e77ffffffffffffff894f38029 <|
  consChunk 288 0x7ffffffffffffffc2f085451800000000000000087c85e9e7ffffffffffffff6af732c9b <|
  consChunk 288 0x8000000444ef9ae4144c151b800000042967f0c2958c36707fffffffffffffffd8afeaa2 <|
  consChunk 288 0x80000001738a6ce5277af30d800000023ac7e799ba4530bd80000003830a9441c6176b65 <|
  consChunk 288 0x800000000e26d0837a4a5be88000000082a4c4b4cd681f2180000000f0440cb87d707093 <|
  consChunk 288 0x800000001673d9eaaf1533c4800000002b39b47250ea0a58800000004e3eb88a7883c17e <|
  consChunk 288 0x8000000005253092a88be1b4800000000d5468201771c2ac80000000072fd7f910ad1420 <|
  consChunk 288 0x800000000b6c904b3a7b027c800000000062b9df68c26ea4800000000bf795cfe43005a5 <|
  consChunk 288 0x8000000004f6525687814b3380000000064945a0912e3a0280000000018f84a13bb7d6d1 <|
  consChunk 288 0x8000000000339ef055b2c55280000000058e6f5c6537795180000000008763d2a29f7c20 <|
  consChunk 288 0x800000000000000021924eed80000000001451bcb84bd83580000000028a468ea4bade3a <|
  0x800000000007f80e9fbf70f2800000000007f77e2301357e8000000000000000028c418f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7758` pass. -/
theorem node7758_first : firstCheck 7758 node7758 = true := by
  cega

/-- The fields `13` to `24` of the node `7758` pass. -/
theorem node7758_second : fieldsCheck 13 12 7758 node7758 = true := by
  cega

/-- The stored value of the node `7759`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7759 : ℕ :=
  consChunk 288 0x800000000000002bd278078880000000000000264f0122f67fffffffffffffe47acc38e5 <|
  consChunk 288 0x800000000000003b5773eca67fffffffffffffc3b7dd88137fffffffffffffca1d4718fb <|
  consChunk 288 0x7fffffffffffffdf9a0471ac80000000000000104b679f387fffffffffffffd15de771ed <|
  consChunk 288 0x80000000000000041b83197a7ffffffffffffff5ad7baee980000000000000129ba6270f <|
  consChunk 288 0x7ffffffffffffff67fcbdbe47ffffffffffffff4281ee1dd8000000000000008127211cc <|
  consChunk 288 0x7ffffffffffffffa68171cff800000000000000bc6071b538000000000000001c7decdae <|
  consChunk 288 0x7fffffffffffffff956bf96a800000000000000a99f2d0e17ffffffffffffff8c7e19b9c <|
  consChunk 288 0x7ffffffffffffffc347d533d80000000000000009c155d4d7ffffffffffffff6ca8fd6d6 <|
  consChunk 288 0x800000043e1c8e72c061816a80000004223711d67fee2dea7fffffffffffffffc7ec189b <|
  consChunk 288 0x800000017276c1531f55a58180000002385e7141a3ff83b9800000037e31e53873ed6e93 <|
  consChunk 288 0x800000000e261b990acebd978000000082936cf4cceac96080000000efe4630e7a61b4ab <|
  consChunk 288 0x80000000166104319f0ee5d4800000002b28d6364fdac27e800000004e34a5cf65060d15 <|
  consChunk 288 0x80000000051a3de91301d43f800000000d42131f358920a18000000007288f059dd6772f <|
  consChunk 288 0x800000000b5b4f5362f9f2c180000000006162f5a2c42c2b800000000be3e2002313011c <|
  consChunk 288 0x8000000004f5c3e9b89a00df8000000006445123dd3b5f8c80000000018e25637e2a3c0c <|
  consChunk 288 0x80000000003483474acc494c80000000059446ee39eebba180000000008823084a56da20 <|
  consChunk 288 0x80000000000000002182ceaa800000000014c1a228d429f080000000028ebfcb1668c450 <|
  0x800000000007f0108e007f5c800000000007ef7fb75a87f98000000000000000028b3fcf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7759` pass. -/
theorem node7759_first : firstCheck 7759 node7759 = true := by
  cega

/-- The fields `13` to `24` of the node `7759` pass. -/
theorem node7759_second : fieldsCheck 13 12 7759 node7759 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
