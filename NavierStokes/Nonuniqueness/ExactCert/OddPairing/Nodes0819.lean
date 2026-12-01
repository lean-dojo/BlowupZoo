/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0807
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6552` to `6559` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6552` to `6559`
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

* `node6552` to `node6559`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6552_first`, `_second` to `node6559_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6552`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6552 : ℕ :=
  consChunk 288 0x7ffffffffffffff621cb512c7fffffffffffffed84f68f84800000000000000370e8f28a <|
  consChunk 288 0x7ffffffffffffffaa3d7b3078000000000000005b1f2e529800000000000000856e58cee <|
  consChunk 288 0x8000000000000003398127937ffffffffffffffe4661451d80000000000000035962604e <|
  consChunk 288 0x7fffffffffffffff305536a58000000000000001f131c4d47ffffffffffffffddfa9abba <|
  consChunk 288 0x80000000000000015029d0838000000000000000ec4efed47ffffffffffffffed49d97ba <|
  consChunk 288 0x80000000000000005d433e3a7fffffffffffffff0c749a317fffffffffffffffd86c63f0 <|
  consChunk 288 0x8000000000000000305198a47fffffffffffffff3b1f6b3c8000000000000000ad55aaab <|
  consChunk 288 0x800000000000000091d959ce800000000000000018c0e6b98000000000000000acc43639 <|
  consChunk 288 0x8000000000221f0f0f78bf498000000000022fbfd67001e47ffffffffffffffffc0205fd <|
  consChunk 288 0x8000000000031da28c8b390380000000000680d30ec46761800000000008d2f9e1e1596b <|
  consChunk 288 0x80000000000047cbf26f7a4480000000000116578463d26b800000000002a0c6877396fa <|
  consChunk 288 0x80000000000056dc9680a701800000000000708b6fed4e89800000000000f3861013262b <|
  consChunk 288 0x80000000000014a1c81a37c1800000000000229e03fd11c8800000000000104890d18f97 <|
  consChunk 288 0x800000000000167f8d51845e800000000000008e8ee9e134800000000000277c22ad9e6c <|
  consChunk 288 0x8000000000000d9820de3faf8000000000000b0b9d3135da800000000000037885081954 <|
  consChunk 288 0x800000000000003e99f45bdb8000000000000b586057121f80000000000000ca4d9dbdaa <|
  consChunk 288 0x8000000000000000344d02bd8000000000000003184dc25c8000000000000790823f974b <|
  0x8000000000006fffdcdd5cf7800000000000166038cc52338000000000000000294079ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6552` pass. -/
theorem node6552_first : firstCheck 6552 node6552 = true := by
  cega

/-- The fields `13` to `24` of the node `6552` pass. -/
theorem node6552_second : fieldsCheck 13 12 6552 node6552 = true := by
  cega

/-- The stored value of the node `6553`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6553 : ℕ :=
  consChunk 288 0x7ffffffffffffff5fe963d627fffffffffffffed4226d5ab80000000000000037e1a7925 <|
  consChunk 288 0x7ffffffffffffffa90b21bdf8000000000000005c61d1ae2800000000000000874d26659 <|
  consChunk 288 0x800000000000000344e771967ffffffffffffffe40111f4f800000000000000365106b38 <|
  consChunk 288 0x7fffffffffffffff2d7cdbf78000000000000001f807a4b07ffffffffffffffdd848f1ba <|
  consChunk 288 0x800000000000000154cf6c978000000000000000efabfebf7ffffffffffffffed0a71f82 <|
  consChunk 288 0x80000000000000005e668c917fffffffffffffff091ca5187fffffffffffffffd7cb62d0 <|
  consChunk 288 0x8000000000000000311982f77fffffffffffffff386775c38000000000000000afc94795 <|
  consChunk 288 0x800000000000000093e84fd08000000000000000192d3a588000000000000000af201580 <|
  consChunk 288 0x80000000002297ba93fa03708000000000023834667827767ffffffffffffffffbe73b41 <|
  consChunk 288 0x800000000003285e200dc040800000000006977d6286dd53800000000008f1c569ef3fc3 <|
  consChunk 288 0x80000000000048c9d7be8b038000000000011a022c4e0331800000000002a9d54a0701da <|
  consChunk 288 0x80000000000057ff382d6c1f80000000000072009bb0df6b800000000000f6be10a03c5b <|
  consChunk 288 0x80000000000014ec45c8b83c800000000000230e324f61a9800000000000107de917a8ec <|
  consChunk 288 0x80000000000016cbdcd513948000000000000091297ffa0f80000000000028002a8b8ce8 <|
  consChunk 288 0x8000000000000dc530fe13808000000000000b336669d7108000000000000382973fe528 <|
  consChunk 288 0x800000000000003fd21d7f728000000000000b7ee7c7fefe80000000000000cdd21d533f <|
  consChunk 288 0x8000000000000000351829b980000000000000033469b1aa80000000000007aafa7134dc <|
  0x8000000000007066351ee09980000000000016892e9193fa800000000000000029450f0d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6553` pass. -/
theorem node6553_first : firstCheck 6553 node6553 = true := by
  cega

/-- The fields `13` to `24` of the node `6553` pass. -/
theorem node6553_second : fieldsCheck 13 12 6553 node6553 = true := by
  cega

/-- The stored value of the node `6554`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6554 : ℕ :=
  consChunk 288 0x7ffffffffffffff5daf50cda7fffffffffffffecfe7e32d280000000000000038b737303 <|
  consChunk 288 0x7ffffffffffffffa7d53559d8000000000000005da825e308000000000000008931bd8ab <|
  consChunk 288 0x8000000000000003506db0a57ffffffffffffffe39ad320b800000000000000370ddfc11 <|
  consChunk 288 0x7fffffffffffffff2a9d89fb8000000000000001feefe2fe7ffffffffffffffdd0d58da1 <|
  consChunk 288 0x8000000000000001598186b88000000000000000f31499247ffffffffffffffecca7e702 <|
  consChunk 288 0x80000000000000005f8ab05d7fffffffffffffff05bb64f77fffffffffffffffd726b7c8 <|
  consChunk 288 0x800000000000000031e5ab5e7fffffffffffffff35a870dc8000000000000000b2454b5b <|
  consChunk 288 0x800000000000000095fdcedf8000000000000000199c72d58000000000000000b1827604 <|
  consChunk 288 0x80000000002311cb833fbf2b80000000000240c4c832032e7ffffffffffffffffbcaeccd <|
  consChunk 288 0x8000000000033332c2419e5f800000000006ae62a4cf253880000000000910e1ce5c6a32 <|
  consChunk 288 0x80000000000049ca4a7e33348000000000011db3b0535d63800000000002b2f92abb2a43 <|
  consChunk 288 0x8000000000005923b6e798758000000000007377e44f1521800000000000f9fc4154ce1e <|
  consChunk 288 0x8000000000001537c18dc678800000000000237ec5489b2980000000000010b37967d798 <|
  consChunk 288 0x8000000000001718c3b094b78000000000000093db254f018000000000002885017a25b2 <|
  consChunk 288 0x8000000000000df27c9330708000000000000b5bb6eaa11f800000000000038c943b3eb4 <|
  consChunk 288 0x800000000000004116ae6c9c8000000000000ba5bcb8616980000000000000d170218dd6 <|
  consChunk 288 0x800000000000000035e64f71800000000000000352cf943b80000000000007c5b8b3bae7 <|
  0x80000000000070ccb7dea83580000000000016b259c7fed280000000000000002949c4d5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6554` pass. -/
theorem node6554_first : firstCheck 6554 node6554 = true := by
  cega

/-- The fields `13` to `24` of the node `6554` pass. -/
theorem node6554_second : fieldsCheck 13 12 6554 node6554 = true := by
  cega

/-- The stored value of the node `6555`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6555 : ℕ :=
  consChunk 288 0x7ffffffffffffff5b6c6b6917fffffffffffffecb9d97272800000000000000399129487 <|
  consChunk 288 0x7ffffffffffffffa69a175de8000000000000005ef3df24c8000000000000008b1dfb927 <|
  consChunk 288 0x80000000000000035c294c0d7ffffffffffffffe332d5ece80000000000000037ce1c51a <|
  consChunk 288 0x7fffffffffffffff27add231800000000000000205f9b67c7ffffffffffffffdc93cc9ef <|
  consChunk 288 0x80000000000000015e4b35678000000000000000f6886efb7ffffffffffffffec8930d5f <|
  consChunk 288 0x800000000000000060b7eb287fffffffffffffff024ac6427fffffffffffffffd6835789 <|
  consChunk 288 0x800000000000000032b1b4957fffffffffffffff32dacb9b8000000000000000b4c96254 <|
  consChunk 288 0x8000000000000000981bd57a80000000000000001a0a252d8000000000000000b3ef728d <|
  consChunk 288 0x8000000000238db6f3f870cc800000000002498bcebcece57ffffffffffffffffbb0c01c <|
  consChunk 288 0x8000000000033e3cd29b7ba6800000000006c5af219b7c81800000000009308894b6c104 <|
  consChunk 288 0x8000000000004acfc4784020800000000001217a189d5988800000000002bc4abd48b9db <|
  consChunk 288 0x8000000000005a4f4782be2e80000000000074f8a5220214800000000000fd4ce6588890 <|
  consChunk 288 0x80000000000015842982f9fb80000000000023f28f8c9d9480000000000010eaa615e312 <|
  consChunk 288 0x800000000000176752e93c608000000000000096805d3615800000000000290d33ce2843 <|
  consChunk 288 0x8000000000000e2108669abb8000000000000b8483dfc24a80000000000003970eed9138 <|
  consChunk 288 0x800000000000004252c36fcb8000000000000bcd62b433a780000000000000d50365a7b6 <|
  consChunk 288 0x800000000000000036b77f5880000000000000037053caee80000000000007e0f0a97a64 <|
  0x800000000000713367a09a3080000000000016dbbc0aa1048000000000000000294e98c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6555` pass. -/
theorem node6555_first : firstCheck 6555 node6555 = true := by
  cega

/-- The fields `13` to `24` of the node `6555` pass. -/
theorem node6555_second : fieldsCheck 13 12 6555 node6555 = true := by
  cega

/-- The stored value of the node `6556`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6556 : ℕ :=
  consChunk 288 0x7ffffffffffffff591ee12347fffffffffffffec741944238000000000000003a712c7ac <|
  consChunk 288 0x7ffffffffffffffa5585a06e80000000000000060467e2ca8000000000000008d1386496 <|
  consChunk 288 0x8000000000000003682d20b57ffffffffffffffe2c8a79788000000000000003892fc774 <|
  consChunk 288 0x7fffffffffffffff24a5699d80000000000000020d3289617ffffffffffffffdc16e2b1d <|
  consChunk 288 0x800000000000000163363e7c8000000000000000fa072e167ffffffffffffffec45d3a60 <|
  consChunk 288 0x800000000000000061f581577ffffffffffffffefec56e3f7fffffffffffffffd5e59d46 <|
  consChunk 288 0x80000000000000003379c77d7fffffffffffffff2ff7dc1d8000000000000000b75542a5 <|
  consChunk 288 0x80000000000000009a44232f80000000000000001a726ed28000000000000000b66aa982 <|
  consChunk 288 0x8000000000240be5a84caa0b80000000000252a00ebbedd47ffffffffffffffffb9bec7a <|
  consChunk 288 0x800000000003499583dfe483800000000006dd8a3f96a5e380000000000950ece1ad3d02 <|
  consChunk 288 0x8000000000004bdc75f8ba4e8000000000012561d90e1268800000000002c5dfd0d44fe3 <|
  consChunk 288 0x8000000000005b86861d268b8000000000007689617c02b780000000000100bade143eae <|
  consChunk 288 0x80000000000015d16e14f755800000000000246c10e4a3758000000000001124a8b8ac36 <|
  consChunk 288 0x80000000000017b87ca42eff8000000000000098f8fe1b50800000000000299b021671b4 <|
  consChunk 288 0x8000000000000e51ba734dd98000000000000badc3ddb65a80000000000003a288cf75bb <|
  consChunk 288 0x8000000000000043735bef5c8000000000000bf64e94ca4b80000000000000d86b68935e <|
  consChunk 288 0x8000000000000000378bc507800000000000000389cc040980000000000007fcd004cab6 <|
  0x800000000000719a59e2f97780000000000017055e5bbad5800000000000000029537b18

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6556` pass. -/
theorem node6556_first : firstCheck 6556 node6556 = true := by
  cega

/-- The fields `13` to `24` of the node `6556` pass. -/
theorem node6556_second : fieldsCheck 13 12 6556 node6556 = true := by
  cega

/-- The stored value of the node `6557`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6557 : ℕ :=
  consChunk 288 0x7ffffffffffffff56c57f7c07fffffffffffffec2d2882838000000000000003b5855c8e <|
  consChunk 288 0x7ffffffffffffffa40f0e63e80000000000000061a0fe1af8000000000000008f137347e <|
  consChunk 288 0x8000000000000003748570fc7ffffffffffffffe25bfcd30800000000000000395d5013e <|
  consChunk 288 0x7fffffffffffffff217ef6e0800000000000000214a312a57ffffffffffffffdb95f0398 <|
  consChunk 288 0x80000000000000016848f9ab8000000000000000fd90ab777ffffffffffffffebfff181f <|
  consChunk 288 0x8000000000000000634820cb7ffffffffffffffefb27e2497fffffffffffffffd55052b3 <|
  consChunk 288 0x8000000000000000343b6eb07fffffffffffffff2cfb51c28000000000000000b9e8c254 <|
  consChunk 288 0x80000000000000009c77dac580000000000000001ad2d2b68000000000000000b8f6755a <|
  consChunk 288 0x8000000000248c9e03f7690b8000000000025c0ef44edc427ffffffffffffffffb8e84d9 <|
  consChunk 288 0x800000000003554d67cf06a8800000000006f60e03e0ed80800000000009723075e13ce5 <|
  consChunk 288 0x8000000000004cf1ccfc87e880000000000129731d81b4f6800000000002cfc6b7e52dcf <|
  consChunk 288 0x8000000000005ccc76575a62800000000000782e5b0ad9db800000000001044d45eb1d73 <|
  consChunk 288 0x800000000000161f8615f1a780000000000024ecebb2f1ab80000000000011624c54c6aa <|
  consChunk 288 0x800000000000180cdf8fefa8800000000000009b2fb24f448000000000002a2fe42e3d21 <|
  consChunk 288 0x8000000000000e8528155de58000000000000bd771420b4c80000000000003af563b80a4 <|
  consChunk 288 0x80000000000000446bdc0e8f8000000000000c20cd12413680000000000000db92f1815c <|
  consChunk 288 0x800000000000000038632c4780000000000000039cf5da278000000000000819749b4b5b <|
  0x8000000000007201ad43b036800000000000172f4fafa8e98000000000000000295851ee

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6557` pass. -/
theorem node6557_first : firstCheck 6557 node6557 = true := by
  cega

/-- The fields `13` to `24` of the node `6557` pass. -/
theorem node6557_second : fieldsCheck 13 12 6557 node6557 = true := by
  cega

/-- The stored value of the node `6558`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6558 : ℕ :=
  consChunk 288 0x7ffffffffffffff545ff42777fffffffffffffebe50053a08000000000000003c46e40c4 <|
  consChunk 288 0x7ffffffffffffffa2bdf784180000000000000063039e88a800000000000000911e0db66 <|
  consChunk 288 0x8000000000000003813539157ffffffffffffffe1ecc1bfa8000000000000003a2d4962d <|
  consChunk 288 0x7fffffffffffffff1e39416780000000000000021c4d6ce77ffffffffffffffdb10cce7c <|
  consChunk 288 0x80000000000000016d84ec3280000000000000010124f5927ffffffffffffffebb76f47b <|
  consChunk 288 0x800000000000000064b0d30e7ffffffffffffffef77149da7fffffffffffffffd4c40c9d <|
  consChunk 288 0x800000000000000034f6279c7fffffffffffffff29e428968000000000000000bc83e6c2 <|
  consChunk 288 0x80000000000000009eb7459080000000000000001b2acb088000000000000000bb93696c <|
  consChunk 288 0x8000000000250ff5536fc4b180000000000265d9db4848e97ffffffffffffffffb88ff34 <|
  consChunk 288 0x8000000000036168d55e11248000000000070f417397328c800000000009945c659a80d5 <|
  consChunk 288 0x8000000000004e1025efb2d68000000000012db001e52123800000000002da032b5f63d1 <|
  consChunk 288 0x8000000000005e21db28253e80000000000079e8a491d2de8000000000010805ed3def90 <|
  consChunk 288 0x800000000000166e718c08f580000000000025758a16065980000000000011a3c16c0e25 <|
  consChunk 288 0x8000000000001864a45c385a800000000000009d1f3b5ef78000000000002acc376cf78b <|
  consChunk 288 0x8000000000000ebb759eadfb8000000000000c018be282e680000000000003bd8c92a4e3 <|
  consChunk 288 0x8000000000000045393bd39c8000000000000c4cf21ad8e580000000000000de7538747c <|
  consChunk 288 0x8000000000000000393dc10c8000000000000003a930a7468000000000000836e602bd2b <|
  0x80000000000072696229875980000000000017598ff32f588000000000000000295d1eb3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6558` pass. -/
theorem node6558_first : firstCheck 6558 node6558 = true := by
  cega

/-- The fields `13` to `24` of the node `6558` pass. -/
theorem node6558_second : fieldsCheck 13 12 6558 node6558 = true := by
  cega

/-- The stored value of the node `6559`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6559 : ℕ :=
  consChunk 288 0x7ffffffffffffff51eedce227fffffffffffffeb9ba933418000000000000003d3c3197a <|
  consChunk 288 0x7ffffffffffffffa1659744a800000000000000646dd604d8000000000000009332c7ba1 <|
  consChunk 288 0x80000000000000038e35830b7ffffffffffffffe17b1df198000000000000003b02717a5 <|
  consChunk 288 0x7fffffffffffffff1ad77cdb8000000000000002242c99f07ffffffffffffffda87dc84d <|
  consChunk 288 0x800000000000000172e66e7c800000000000000104c45a4f7ffffffffffffffeb6c92b89 <|
  consChunk 288 0x8000000000000000662cb84e7ffffffffffffffef3a39f447fffffffffffffffd43f0115 <|
  consChunk 288 0x800000000000000035ab88497fffffffffffffff26b4e6c28000000000000000bf26ea13 <|
  consChunk 288 0x8000000000000000a101c5bd80000000000000001b7beea58000000000000000be4030c4 <|
  consChunk 288 0x80000000002595cba5abcdf28000000000026ff5c34cd6407ffffffffffffffffb8a14d3 <|
  consChunk 288 0x8000000000036ddeee40fe1980000000000729170a768609800000000009b75f1f4c09a5 <|
  consChunk 288 0x8000000000004f36b6f5882f800000000001321415606a6c800000000002e48d7295c28c <|
  consChunk 288 0x8000000000005f850905271d8000000000007bb5e17a62e58000000000010be0e9c22ed5 <|
  consChunk 288 0x80000000000016be3a92c6f0800000000000260504df568380000000000011e892986978 <|
  consChunk 288 0x80000000000018bf7476a104800000000000009ed3f280a08000000000002b6f28b22ace <|
  consChunk 288 0x8000000000000ef44dd20abc8000000000000c2c19a1010480000000000003ccfd3d9ae6 <|
  consChunk 288 0x8000000000000045e2e912378000000000000c7a9466b60680000000000000e11f46e804 <|
  consChunk 288 0x80000000000000003a1b8f7e8000000000000003afb3c47b8000000000000855140edbae <|
  0x80000000000072d15877a4e6800000000000178410c8a3b880000000000000002961fbda

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6559` pass. -/
theorem node6559_first : firstCheck 6559 node6559 = true := by
  cega

/-- The fields `13` to `24` of the node `6559` pass. -/
theorem node6559_second : fieldsCheck 13 12 6559 node6559 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
