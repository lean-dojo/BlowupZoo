/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0568
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4640` to `4647` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4640` to `4647`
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

* `node4640` to `node4647`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4640_first`, `_second` to `node4647_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4640`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4640 : ℕ :=
  consChunk 288 0x7ffffffffffff94d1928bcda7ffffffffffff26eccfcbdc28000000000000f8c60a32895 <|
  consChunk 288 0x7ffffffffffffc6dc10bc91c80000000000002c1493debd780000000000002796264d789 <|
  consChunk 288 0x80000000000000e74c13efe77fffffffffffff77023609dc8000000000000202cc78ddc9 <|
  consChunk 288 0x7fffffffffffff9fea62d312800000000000015d40638dc27ffffffffffffe9c0780e92a <|
  consChunk 288 0x800000000000003039e41bcc8000000000000098adff15127fffffffffffff7ae7758bb5 <|
  consChunk 288 0x80000000000000641f94233f7fffffffffffff6410a98f71800000000000002df795e06d <|
  consChunk 288 0x800000000000001c1b5c2fc77fffffffffffff72c993ce4980000000000000ac545aee58 <|
  consChunk 288 0x8000000000000037971046287ffffffffffffffc97ae33d57ffffffffffffffb7a395c6d <|
  consChunk 288 0x80000003242f4fa71541005b80000002a6f759640b0b04db800000000000000675a3334a <|
  consChunk 288 0x800000008a66b274cecf5c20800000010c830a75c269281c80000002554a2687790efee3 <|
  consChunk 288 0x80000000067ac1b64e7dc70d800000004560b840780274c7800000006d290e437e948e35 <|
  consChunk 288 0x800000000d95730968fd9d58800000001638fc8e2cf6c8378000000023d6d0fe3f31111c <|
  consChunk 288 0x80000000043c8c2dc883f02680000000070fdf76a316ce128000000004b239e24b0cf2ce <|
  consChunk 288 0x8000000003fc377b7f54f9668000000000289f7625db057a8000000004fc67d09f14a658 <|
  consChunk 288 0x80000000029675cf489f2cd480000000023557246548062780000000010a889da26bfe08 <|
  consChunk 288 0x8000000000207fdac25f2427800000000249e759b968f86c800000000034c879f831e5a0 <|
  consChunk 288 0x80000000000000100f04ed998000000000047d7178b8cac28000000000e396c031b213be <|
  0x80000000000b922c0d1ef97b80000000000b9e862d3bec718000000000000000207c6df9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4640` pass. -/
theorem node4640_first : firstCheck 4640 node4640 = true := by
  cega

/-- The fields `13` to `24` of the node `4640` pass. -/
theorem node4640_second : fieldsCheck 13 12 4640 node4640 = true := by
  cega

/-- The stored value of the node `4641`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4641 : ℕ :=
  consChunk 288 0x7ffffffffffff94fefbe552a7ffffffffffff25395512f2e8000000000000fb5096b8c4d <|
  consChunk 288 0x7ffffffffffffc69cf9584a280000000000002c3ac2a46fb800000000000027233ce7572 <|
  consChunk 288 0x80000000000000e597522e6f7fffffffffffff784c0c6a6f80000000000001fee884d0fc <|
  consChunk 288 0x7fffffffffffffa2ad150c00800000000000015dc34e0d837ffffffffffffe9829bf2e8b <|
  consChunk 288 0x800000000000003057f52d9a8000000000000098a37a457e7fffffffffffff7d55b847da <|
  consChunk 288 0x8000000000000065601ef1fc7fffffffffffff619504ec57800000000000003004f8f969 <|
  consChunk 288 0x800000000000001c5fdec0007fffffffffffff74c5b2e5dc80000000000000ad458558c6 <|
  consChunk 288 0x800000000000003aaaba207b7ffffffffffffffbad3f5fc07ffffffffffffff8e1e8f35d <|
  consChunk 288 0x80000003272e27170e6d519680000002a6ad1801be19630380000000000000071bd7ed00 <|
  consChunk 288 0x800000008ace6c35fb9133b1800000010cf4d6ce615a394b8000000257427af14866d55d <|
  consChunk 288 0x80000000067bb946b9791fe6800000004584cab0d315f67a800000006da635b3dd2d6861 <|
  consChunk 288 0x800000000da2cfacb609499080000000165bdd4a64bb60948000000023e06f6a7d4f30f2 <|
  consChunk 288 0x80000000044036e91626c85f80000000070d5a78a55ffed08000000004b3446b5469952c <|
  consChunk 288 0x8000000004031c584f3727668000000000281c0a3739b6ac8000000004fec6f7ac25700d <|
  consChunk 288 0x800000000295ed49793dc50b8000000002378e63ade0cf3b80000000010e41a107e5bade <|
  consChunk 288 0x8000000000202761b32b06ac8000000002488f1a79283742800000000035d96a2995ef64 <|
  consChunk 288 0x800000000000001061fb908080000000000495735594a44d8000000000e599c0607cefd9 <|
  0x80000000000ba2199a591d1580000000000bae96493a2aa0800000000000000020e7ccce

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4641` pass. -/
theorem node4641_first : firstCheck 4641 node4641 = true := by
  cega

/-- The fields `13` to `24` of the node `4641` pass. -/
theorem node4641_second : fieldsCheck 13 12 4641 node4641 = true := by
  cega

/-- The stored value of the node `4642`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4642 : ℕ :=
  consChunk 288 0x7ffffffffffff95333300fd77ffffffffffff238614b5c6d8000000000000fddc098c196 <|
  consChunk 288 0x7ffffffffffffc65feb2795f80000000000002c5f93a39aa800000000000026abaeb066e <|
  consChunk 288 0x80000000000000e3da28418a7fffffffffffff79a1242e2980000000000001fad00c733e <|
  consChunk 288 0x7fffffffffffffa589f4f051800000000000015e2661a9077ffffffffffffe944b6243d7 <|
  consChunk 288 0x8000000000000030849f722c80000000000000988e5ffaa27fffffffffffff7fcbfe3000 <|
  consChunk 288 0x800000000000006690a6b6697fffffffffffff5f188d9d2380000000000000321e1cbf56 <|
  consChunk 288 0x800000000000001c9cb76c1b7fffffffffffff76e19a5ef080000000000000ae30e162bf <|
  consChunk 288 0x800000000000003dcf7457587ffffffffffffffab0ee85687ffffffffffffff6507632ba <|
  consChunk 288 0x800000032a3bae66944ccd8380000002a66f8c7451ab77b58000000000000007bef4ac9b <|
  consChunk 288 0x800000008b37be99ff70cdc2800000010d66e90f47299e2a80000002593d2d2059f3fa3c <|
  consChunk 288 0x80000000067cb009c3dbbaad8000000045a89ebaba0c3d65800000006e242edffb5d6801 <|
  consChunk 288 0x800000000daff09683d6fc5680000000167f4ad9adee14c28000000023ea7798b03e1369 <|
  consChunk 288 0x800000000443e3e1ed5d745d80000000070adedb91d6d79c8000000004b43339d2397041 <|
  consChunk 288 0x80000000040a1eca2fa309cf8000000000279a3cd25b2a698000000005015c65e5ea2baf <|
  consChunk 288 0x8000000002953a2849f55f7c800000000239cd36a78023b6800000000111effe0a58c999 <|
  consChunk 288 0x80000000001fc5711728c4f4800000000247448bd54e16f5800000000036ef8fb1d87257 <|
  consChunk 288 0x8000000000000010b6c6aea3800000000004b33ce72777658000000000e7c05848400614 <|
  0x80000000000bb210d46e765380000000000bbeb0628fcb80800000000000000021543803

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4642` pass. -/
theorem node4642_first : firstCheck 4642 node4642 = true := by
  cega

/-- The fields `13` to `24` of the node `4642` pass. -/
theorem node4642_second : fieldsCheck 13 12 4642 node4642 = true := by
  cega

/-- The stored value of the node `4643`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4643 : ℕ :=
  consChunk 288 0x7ffffffffffff956e4680a3d7ffffffffffff21d2f5cb4a980000000000010068641e1af <|
  consChunk 288 0x7ffffffffffffc624efe8b5c80000000000002c8305a2dcf8000000000000262f7197544 <|
  consChunk 288 0x80000000000000e2149c2f9c7fffffffffffff7b017fe58980000000000001f6823e353b <|
  consChunk 288 0x7fffffffffffffa88162046c800000000000015e68b354377ffffffffffffe906ceb56b9 <|
  consChunk 288 0x8000000000000030c002907180000000000000986ea499447fffffffffffff8249ed3bc8 <|
  consChunk 288 0x8000000000000067b01c9a947fffffffffffff5c9bbcffd8800000000000003442b3df24 <|
  consChunk 288 0x800000000000001cd16c62ff7fffffffffffff791d6b16f080000000000000af1664a025 <|
  consChunk 288 0x800000000000004104b7a7fb7ffffffffffffff9a2b2c7897ffffffffffffff3c6ab1bc5 <|
  consChunk 288 0x800000032d57a9c3b8e6171380000002a63e7649879574b280000000000000085e180e4b <|
  consChunk 288 0x800000008ba29df75e771b4e800000010dd92d14fae78741800000025b3a053ce80458c4 <|
  consChunk 288 0x80000000067da5836598b1b48000000045cc2c9ab667384c800000006ea2e8fab01aecbb <|
  consChunk 288 0x800000000dbcd1e7ee8caa788000000016a34011e910580f8000000023f4e80adec31296 <|
  consChunk 288 0x80000000044792b1bd92391a8000000007086cdc5a4bbb6c8000000004b5064c0bd8a258 <|
  consChunk 288 0x8000000004113d0d74a7b3068000000000271a58630fad7b80000000050428d69cc710ca <|
  consChunk 288 0x8000000002945d783b51a64f80000000023c13839b62243e8000000001159185df42bdea <|
  consChunk 288 0x80000000001f5a736ae4c45380000000024607ffd73e1fa58000000000380a42aaa818b6 <|
  consChunk 288 0x80000000000000110d71e3e4800000000004d6978314fcd18000000000ea0a7426d4af74 <|
  0x80000000000bc211bf35de8080000000000bced47ceb89bc800000000000000021c1b0d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4643` pass. -/
theorem node4643_first : firstCheck 4643 node4643 = true := by
  cega

/-- The fields `13` to `24` of the node `4643` pass. -/
theorem node4643_second : fieldsCheck 13 12 4643 node4643 = true := by
  cega

/-- The stored value of the node `4644`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4644 : ℕ :=
  consChunk 288 0x7ffffffffffff95b0450ec7c7ffffffffffff201fde12c43800000000000102f5a7fc33a <|
  consChunk 288 0x7ffffffffffffc5ec11c537280000000000002ca51747bfb800000000000025ae7b4882d <|
  consChunk 288 0x80000000000000e046aebfaf7fffffffffffff7c6d22696180000000000001f1fe3f8a9e <|
  consChunk 288 0x7fffffffffffffab93bea4af800000000000015e894f41fd7ffffffffffffe8c8ee47420 <|
  consChunk 288 0x80000000000000310a36ee8c8000000000000098443efac87fffffffffffff84cf2c8f7c <|
  consChunk 288 0x8000000000000068bd6a8e7b7fffffffffffff5a1f1127e88000000000000036726a0422 <|
  consChunk 288 0x800000000000001cfd8437367fffffffffffff7b79421d5e80000000000000aff6061395 <|
  consChunk 288 0x800000000000004449f57bf37ffffffffffffff8828c8ec47ffffffffffffff14550da24 <|
  consChunk 288 0x800000033081e0abf6c159d880000002a6199be21b4fc5fe8000000000000008f8585508 <|
  consChunk 288 0x800000008c0efddd1d17030c800000010e4b8cb4edbd70d4800000025d38c9a0c359974f <|
  consChunk 288 0x80000000067e992d53c5b4278000000045ef6c5ed058bc26800000006f2253277d41ff6c <|
  consChunk 288 0x800000000dc96fed18d005df8000000016c7b793ca69361a8000000023ffbee703e0c732 <|
  consChunk 288 0x80000000044b42ece45a1c4e80000000070604b6fa3450958000000004b5bd9ebb9e96b5 <|
  consChunk 288 0x8000000004187549a0b125e98000000000269ca8e538981a8000000005072ce28f00abe4 <|
  consChunk 288 0x8000000002935860f9f0402880000000023e612a0d9c00e3800000000119240d66879255 <|
  consChunk 288 0x80000000001ee6e375e71593800000000244d9bd6132480a80000000003928d77ced09d1 <|
  consChunk 288 0x800000000000001166091ea4800000000004ff3ecd5e75608000000000ec77ddf8bf4db6 <|
  0x80000000000bd21c5d8843c480000000000bdf029af38a8d800000000000000022303862

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4644` pass. -/
theorem node4644_first : firstCheck 4644 node4644 = true := by
  cega

/-- The fields `13` to `24` of the node `4644` pass. -/
theorem node4644_second : fieldsCheck 13 12 4644 node4644 = true := by
  cega

/-- The stored value of the node `4645`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4645 : ℕ :=
  consChunk 288 0x7ffffffffffff95f93a0b16e7ffffffffffff1e6caea72c280000000000010583da09942 <|
  consChunk 288 0x7ffffffffffffc5b558a687180000000000002cc5c9e9b4980000000000002528c42270f <|
  consChunk 288 0x80000000000000de707ff44a7fffffffffffff7de400c8dc80000000000001ed435306a5 <|
  consChunk 288 0x7fffffffffffffaec15f32f5800000000000015e87530a897ffffffffffffe88b1c06a07 <|
  consChunk 288 0x80000000000000316360a8fd80000000000000980f26e4357fffffffffffff875b4dfd25 <|
  consChunk 288 0x8000000000000069b78233677fffffffffffff57a302bc558000000000000038aced62aa <|
  consChunk 288 0x800000000000001d207d57767fffffffffffff7df52ba35a80000000000000b0cfbcad7d <|
  consChunk 288 0x80000000000000479e9a93367ffffffffffffff7507d47117fffffffffffffeecd364132 <|
  consChunk 288 0x8000000333ba27133092387680000002a600d300e0d8063680000000000000098cca4094 <|
  consChunk 288 0x800000008c7cd343ff557fc3800000010ebdf2c0043a2ec0800000025f3944db8c83e71e <|
  consChunk 288 0x80000000067f8a92f2fa98b7800000004612570f8314f594800000006fa25e7e8c64fd09 <|
  consChunk 288 0x800000000dd5c77efc5c36918000000016ecac6235e97dbd80000000240afa9bdf1c7d6f <|
  consChunk 288 0x80000000044ef427a4d691b0800000000703a6cdaa0ca8ce8000000004b659469d630311 <|
  consChunk 288 0x80000000041fc5aa2e68edbf800000000026217c339184aa80000000050a69199bf54290 <|
  consChunk 288 0x8000000002922c36a2199798800000000240b606f2b5dc1380000000011ca57f2cfbf73e <|
  consChunk 288 0x80000000001e6b4a0e9ffdfd800000000243ba08b0066a7a80000000003a4a9df8218bda <|
  consChunk 288 0x8000000000000011c098a24c8000000000052ce14f1d8d568000000000ef0842ceffa69f <|
  0x80000000000be230b19d8b4780000000000bef3abea1cc628000000000000000229fcfd5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4645` pass. -/
theorem node4645_first : firstCheck 4645 node4645 = true := by
  cega

/-- The fields `13` to `24` of the node `4645` pass. -/
theorem node4645_second : fieldsCheck 13 12 4645 node4645 = true := by
  cega

/-- The stored value of the node `4646`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4646 : ℕ :=
  consChunk 288 0x7ffffffffffff96492a919bd7ffffffffffff1cb94107dc980000000000010813055c3c2 <|
  consChunk 288 0x7ffffffffffffc580c7d48f180000000000002ce524182b78000000000000249e49d8eaf <|
  consChunk 288 0x80000000000000dc926fa1e67fffffffffffff7f65f5c29780000000000001e850fa5403 <|
  consChunk 288 0x7fffffffffffffb20a7b2f3b800000000000015e620519ef7ffffffffffffe84d5be417e <|
  consChunk 288 0x8000000000000031cbc081118000000000000097cf539eb27fffffffffffff89edb9fe88 <|
  consChunk 288 0x800000000000006a9d6a27007fffffffffffff5527fbe894800000000000003af1f731d4 <|
  consChunk 288 0x800000000000001d39c674317fffffffffffff809117567080000000000000b1a37deb37 <|
  consChunk 288 0x800000000000004b021153b07ffffffffffffff60c8006517fffffffffffffec5f35a881 <|
  consChunk 288 0x80000003370063d45fb23be380000002a5f405d91911fda4800000000000000a1a872ee0 <|
  consChunk 288 0x800000008cec166e0f5e108a800000010f304dcca4978dce80000002613b4ac61441df82 <|
  consChunk 288 0x80000000068079696ae52727800000004634e7a23fe8ac74800000007022ff9eb7b751e1 <|
  consChunk 288 0x800000000de1d64a027a50288000000017121a5dfbbcfa078000000024169a759cbcabc9 <|
  consChunk 288 0x800000000452a5fb60433f0280000000070153c6d99a82ad8000000004b6d9857fa3abf5 <|
  consChunk 288 0x8000000004272c737229f419800000000025a9215384a57080000000050dde1d557e7ae8 <|
  consChunk 288 0x800000000290da8473f73d6080000000024311f9460ba92d80000000012013ea4192eb37 <|
  consChunk 288 0x80000000001de83ba06d5444800000000242a92c9299b7f680000000003b6ee005cc9a6e <|
  consChunk 288 0x80000000000000121d2d09ee8000000000055f21a6dedfe98000000000f1bb381cc14b88 <|
  0x80000000000bf24ebdab0cd880000000000bff7ce9e22b6f800000000000000023107839

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4646` pass. -/
theorem node4646_first : firstCheck 4646 node4646 = true := by
  cega

/-- The fields `13` to `24` of the node `4646` pass. -/
theorem node4646_second : fieldsCheck 13 12 4646 node4646 = true := by
  cega

/-- The stored value of the node `4647`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4647 : ℕ :=
  consChunk 288 0x7ffffffffffff96a01389f9c7ffffffffffff1b05652096d80000000000010aa33d157de <|
  consChunk 288 0x7ffffffffffffc54e5c6a41180000000000002d03334058f8000000000000240f112c713 <|
  consChunk 288 0x80000000000000daad32ad5e7fffffffffffff80f2b9a1e980000000000001e3270c3824 <|
  consChunk 288 0x7fffffffffffffb56f23a59c800000000000015e18e4045d7ffffffffffffe80fad6e457 <|
  consChunk 288 0x800000000000003243bed994800000000000009784bb05a67fffffffffffff8c85a2bd17 <|
  consChunk 288 0x800000000000006b6e46a13e7fffffffffffff52ae527550800000000000003d41511d83 <|
  consChunk 288 0x800000000000001d48b992c57fffffffffffff834cd0cd8280000000000000b2713ce56b <|
  consChunk 288 0x800000000000004e73c332407ffffffffffffff4b684d7527fffffffffffffe9fc38c804 <|
  consChunk 288 0x800000033a549316c728dcad80000002a5f33394288586d5800000000000000aa0b12387 <|
  consChunk 288 0x800000008d5cc40fde474b26800000010fa29233a7ffc0a680000002633ebb97e265a649 <|
  consChunk 288 0x800000000681659f0109c2b38000000046571b8437a7ae028000000070a42f79f9589538 <|
  consChunk 288 0x800000000ded9aeaff463feb800000001737fe8b7c8e5e108000000024229f03b1857466 <|
  consChunk 288 0x800000000456580af06a741b8000000006ff0c9c59f4de5d8000000004b73ed6abf02b86 <|
  consChunk 288 0x80000000042ea80f2991e26980000000002533e6be29d9f28000000005118cb6a3b93490 <|
  consChunk 288 0x80000000028f650e94c7e24980000000024574e5ffe7192a8000000001236d8ae656d06d <|
  consChunk 288 0x80000000001d5e55d648cc35800000000241a782a606f61880000000003c94e06d6115b3 <|
  consChunk 288 0x80000000000000127bd34af6800000000005959822b8917f8000000000f4903fa7ef62a8 <|
  0x80000000000c027684a1e6b880000000000c0fc91f503a17800000000000000023823291

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4647` pass. -/
theorem node4647_first : firstCheck 4647 node4647 = true := by
  cega

/-- The fields `13` to `24` of the node `4647` pass. -/
theorem node4647_second : fieldsCheck 13 12 4647 node4647 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
