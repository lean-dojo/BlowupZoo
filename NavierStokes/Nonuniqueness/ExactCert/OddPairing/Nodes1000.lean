/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0988
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `8000` to `8007` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `8000` to `8007`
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

* `node8000` to `node8007`: the stored value of a node, `54` signed slots of
  width `96`.
* `node8000_first`, `_second` to `node8007_first`, `_second`: the two tests of a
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

/-- The stored value of the node `8000`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8000 : ℕ :=
  consChunk 288 0x80000000000000011a1228d680000000000000012d64892d7fffffffffffffff02cf7877 <|
  consChunk 288 0x800000000000000123c134417ffffffffffffffee7c73de17ffffffffffffffee76c000b <|
  consChunk 288 0x7ffffffffffffffeb618451680000000000000005fef427e7ffffffffffffffecf8e8f34 <|
  consChunk 288 0x80000000000000012067f7f47ffffffffffffffec6e474cb800000000000000161848355 <|
  consChunk 288 0x7ffffffffffffffedee732a9800000000000000254039c7e80000000000000013bd9e182 <|
  consChunk 288 0x7ffffffffffffffdfd862daf7fffffffffffffffc073e5147ffffffffffffffe4c594698 <|
  consChunk 288 0x8000000000000002117b011a80000000000000014143fafc80000000000000012fa8d071 <|
  consChunk 288 0x7fffffffffffffff83538e998000000000000001edb95fa27fffffffffffffff9527a4e0 <|
  consChunk 288 0x80000000002b0ce9d42708f4800000000026d278fec5d2be7ffffffffffffffe3b3ca92a <|
  consChunk 288 0x800000000018937a29a512eb80000000001e08d47b69246380000000002751e9d0b66413 <|
  consChunk 288 0x800000000001f43ad2503cf5800000000010be369b1c760380000000001532fe1542d88f <|
  consChunk 288 0x80000000000924a6797774c080000000000d25e93426469480000000000f2b30e583fefd <|
  consChunk 288 0x80000000000fea75cd018ec0800000000007f8b7570f36c98000000000058513859b2c96 <|
  consChunk 288 0x8000000000018be00e9101b9800000000008c2e50b70d12180000000000686cd289b459d <|
  consChunk 288 0x80000000000660bcb1e4f7ff8000000000043ffceb0a350e80000000000d2a2ae8f80263 <|
  consChunk 288 0x80000000000b646ae1787eaf8000000000019e6456fcb7af80000000000cd01d6d5b26c3 <|
  consChunk 288 0x800000000000000001611d5580000000000999c54634f7b980000000000165d3d5cea1c3 <|
  0x800000000000551dedae1dc08000000000000e286ec129438000000000000000057daceb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8000` pass. -/
theorem node8000_first : firstCheck 8000 node8000 = true := by
  cega

/-- The fields `13` to `24` of the node `8000` pass. -/
theorem node8000_second : fieldsCheck 13 12 8000 node8000 = true := by
  cega

/-- The stored value of the node `8001`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8001 : ℕ :=
  consChunk 288 0x80000000000000012e2add268000000000000001405949007ffffffffffffffeef4ff5db <|
  consChunk 288 0x80000000000000013102554d7ffffffffffffffed8aaf24b7ffffffffffffffed6771994 <|
  consChunk 288 0x7ffffffffffffffeaef8ca31800000000000000064216a1c7ffffffffffffffec5efc071 <|
  consChunk 288 0x80000000000000011cb644797ffffffffffffffec5129313800000000000000164fc9480 <|
  consChunk 288 0x7ffffffffffffffedf664ef080000000000000023396136c80000000000000013bda606d <|
  consChunk 288 0x7ffffffffffffffe0c7aeffd7fffffffffffffffccc3e6db7ffffffffffffffe5c6c16b6 <|
  consChunk 288 0x8000000000000001fd95396080000000000000013cea5fa0800000000000000120ae344c <|
  consChunk 288 0x7fffffffffffffff8434a4328000000000000001dd79ac337fffffffffffffff92d9554c <|
  consChunk 288 0x800000000025a80e499459dc800000000021c7ba6108d95a7ffffffffffffffe499ff332 <|
  consChunk 288 0x800000000015dc9132ea575480000000001a834dc124d4fb80000000002273cafb870a74 <|
  consChunk 288 0x800000000001c5cd7be10d4a80000000000f4775078780c68000000000130c0b34bd9a5a <|
  consChunk 288 0x800000000008b767b2e47f7780000000000c692ee3a2128a80000000000e0f36db4a60dd <|
  consChunk 288 0x80000000000f1d58c13c5dba800000000007b1eeab025e938000000000055d1845995933 <|
  consChunk 288 0x800000000001483d3e4a955a80000000000896f86a4c8f338000000000064ee243aff201 <|
  consChunk 288 0x800000000006426cc7eecdfd80000000000410ffc786ec0280000000000cf7f1420a171f <|
  consChunk 288 0x80000000000b3dd3f2aaa3318000000000018193d06ab06280000000000c9068a19f4a9d <|
  consChunk 288 0x8000000000000000014c128e8000000000097e05c3fd16b68000000000015323115e623f <|
  0x80000000000051ad1da3773d8000000000000d0951873bc0800000000000000005c5a7bc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8001` pass. -/
theorem node8001_first : firstCheck 8001 node8001 = true := by
  cega

/-- The fields `13` to `24` of the node `8001` pass. -/
theorem node8001_second : fieldsCheck 13 12 8001 node8001 = true := by
  cega

/-- The stored value of the node `8002`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8002 : ℕ :=
  consChunk 288 0x80000000000000013da1597880000000000000014eb4b7617ffffffffffffffee02baeab <|
  consChunk 288 0x80000000000000013a87c2cb7ffffffffffffffecd7b77df7ffffffffffffffec9b2799c <|
  consChunk 288 0x7ffffffffffffffeaaf4617d8000000000000000672102ed7ffffffffffffffebf9e1e4a <|
  consChunk 288 0x800000000000000117ae672b7ffffffffffffffec57eb91c800000000000000165b6e63d <|
  consChunk 288 0x7ffffffffffffffee1a4c960800000000000000213b71108800000000000000139dbd40d <|
  consChunk 288 0x7ffffffffffffffe1cabc9057fffffffffffffffd7dab6477ffffffffffffffe6d196a19 <|
  consChunk 288 0x8000000000000001e903048680000000000000013725e1b1800000000000000111c71344 <|
  consChunk 288 0x7fffffffffffffff85bc116f8000000000000001cc4ce9327fffffffffffffff917f70c6 <|
  consChunk 288 0x800000000020f4d7a1f7028580000000001d62c4d1da3afd7ffffffffffffffe58ed8d62 <|
  consChunk 288 0x8000000000138440d212c2948000000000177644145eb68e80000000001e396984ad74b9 <|
  consChunk 288 0x8000000000019dffb2ded0a180000000000e0438fa0c6f68800000000011311e3c668973 <|
  consChunk 288 0x8000000000085724e43fd65580000000000bc4376fc2467380000000000d19afc5c41606 <|
  consChunk 288 0x80000000000e51f6f30e2c27800000000007723e9021ffaf8000000000053704e6fd9756 <|
  consChunk 288 0x8000000000010d6e114ef5e680000000000865311224941e8000000000061c10c7932d03 <|
  consChunk 288 0x80000000000623e897dddbd6800000000003e197ca62c30180000000000cbdb6905eff4b <|
  consChunk 288 0x80000000000b0e656b90c026800000000001683a9fe98d3580000000000c47dd32bc8de0 <|
  consChunk 288 0x800000000000000001379e8c8000000000095a7d1c2c3d9a8000000000014205b5948340 <|
  0x8000000000004e296e57c28b8000000000000bf049a08207800000000000000006182f46

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8002` pass. -/
theorem node8002_first : firstCheck 8002 node8002 = true := by
  cega

/-- The fields `13` to `24` of the node `8002` pass. -/
theorem node8002_second : fieldsCheck 13 12 8002 node8002 = true := by
  cega

/-- The stored value of the node `8003`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8003 : ℕ :=
  consChunk 288 0x800000000000000148bb4c3f800000000000000158bc411a7ffffffffffffffed521ea73 <|
  consChunk 288 0x8000000000000001408ac41f7ffffffffffffffec5fcc9527ffffffffffffffec0de5b61 <|
  consChunk 288 0x7ffffffffffffffea9daa044800000000000000069001d9a7ffffffffffffffebc666e79 <|
  consChunk 288 0x80000000000000011167cd847ffffffffffffffec80592a7800000000000000163dee5c7 <|
  consChunk 288 0x7ffffffffffffffee5878b8d8000000000000001f4700a3a800000000000000135fda7f1 <|
  consChunk 288 0x7ffffffffffffffe2dfe0f807fffffffffffffffe1c3c6dd7ffffffffffffffe7e4f06f4 <|
  consChunk 288 0x8000000000000001d3d9236b8000000000000001300d82e7800000000000000102fad168 <|
  consChunk 288 0x7fffffffffffffff87e064b58000000000000001ba4952557fffffffffffffff910dcd44 <|
  consChunk 288 0x80000000001cd6b9c230ce6e80000000001989683763ed8c7ffffffffffffffe69107d87 <|
  consChunk 288 0x8000000000117a35dee3c5e0800000000014cd98af3b20c780000000001a88347528b991 <|
  consChunk 288 0x8000000000017b8c35662ed780000000000cea6b3c03723d80000000000f9479ea7e8748 <|
  consChunk 288 0x800000000007ffe985e50d2b80000000000b30d046bd900480000000000c423ac796f086 <|
  consChunk 288 0x80000000000d88999278835680000000000736b07d84479980000000000511711a2ba7eb <|
  consChunk 288 0x800000000000da4ae8e760338000000000082d8566a4fb9f800000000005ec0874e493a2 <|
  consChunk 288 0x80000000000603cb47edf324800000000003b1d1806587ad80000000000c7a9bbb004a33 <|
  consChunk 288 0x80000000000ad5e434bba4cc800000000001518eca41a61480000000000bf681fe51a094 <|
  consChunk 288 0x80000000000000000123c2ff8000000000092ef1f3a249d38000000000013210f8000869 <|
  0x8000000000004a83e577799d8000000000000ad9c1735f328000000000000000067a0e34

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8003` pass. -/
theorem node8003_first : firstCheck 8003 node8003 = true := by
  cega

/-- The fields `13` to `24` of the node `8003` pass. -/
theorem node8003_second : fieldsCheck 13 12 8003 node8003 = true := by
  cega

/-- The stored value of the node `8004`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8004 : ℕ :=
  consChunk 288 0x80000000000000014fc4ebb380000000000000015ebc225c7ffffffffffffffecdeb5c5a <|
  consChunk 288 0x800000000000000143496ae97ffffffffffffffec1edbd0a7ffffffffffffffebbb54f09 <|
  consChunk 288 0x7ffffffffffffffeab771a26800000000000000069d24c127ffffffffffffffebc113c8d <|
  consChunk 288 0x800000000000000109fbd3127ffffffffffffffecc80c90880000000000000015fa39ed3 <|
  consChunk 288 0x7ffffffffffffffeeaf0fab08000000000000001d5ca3b54800000000000000130620718 <|
  consChunk 288 0x7ffffffffffffffe405523ee7fffffffffffffffea8c35c27ffffffffffffffe8ff9baf7 <|
  consChunk 288 0x8000000000000001be2d6d44800000000000000127ba64ed8000000000000000f450a8b2 <|
  consChunk 288 0x7fffffffffffffff8a97111d8000000000000001a78675e47fffffffffffffff9176bd59 <|
  consChunk 288 0x8000000000193d6eca948ef38000000000162cd4ad515bf47ffffffffffffffe79f28915 <|
  consChunk 288 0x80000000000fb461e48b18f98000000000127d2c43ee0b6d8000000000175092d5365583 <|
  consChunk 288 0x8000000000015da562ef776980000000000bf3be11bc63c580000000000e2d8a63827f3a <|
  consChunk 288 0x800000000007af64a8ab4a4480000000000aab3f198430cb80000000000b83a97d386367 <|
  consChunk 288 0x80000000000cc195592c751c800000000006fd9bb31a6cf6800000000004eb9d4d23e11f <|
  consChunk 288 0x800000000000ae2692a0372f800000000007f018c4d3fb03800000000005bd8bfba5dc0c <|
  consChunk 288 0x800000000005e165295f697e80000000000381c94ea4817180000000000c2e6390e875ad <|
  consChunk 288 0x80000000000a945aa62b028f8000000000013d26818744d880000000000b9c945cf6758f <|
  consChunk 288 0x800000000000000001108194800000000008fb6420c9328b800000000001230e41125db0 <|
  0x80000000000046b48d353f5380000000000009c4f84f1abd800000000000000006f0a213

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8004` pass. -/
theorem node8004_first : firstCheck 8004 node8004 = true := by
  cega

/-- The fields `13` to `24` of the node `8004` pass. -/
theorem node8004_second : fieldsCheck 13 12 8004 node8004 = true := by
  cega

/-- The stored value of the node `8005`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8005 : ℕ :=
  consChunk 288 0x8000000000000001530dd6d7800000000000000161042c207ffffffffffffffeca3d3a51 <|
  consChunk 288 0x800000000000000143044a897ffffffffffffffec10a7e447ffffffffffffffeb9eef459 <|
  consChunk 288 0x7ffffffffffffffeaf93327f800000000000000069abef547ffffffffffffffebe64d44f <|
  consChunk 288 0x80000000000000010184f7b37ffffffffffffffed2c84519800000000000000159362712 <|
  consChunk 288 0x7ffffffffffffffef1c1e6668000000000000001b7ceb4778000000000000001292cc905 <|
  consChunk 288 0x7ffffffffffffffe53931bef7ffffffffffffffff24236be7ffffffffffffffea205b60f <|
  consChunk 288 0x8000000000000001a8167ef880000000000000011e471e738000000000000000e5cfba17 <|
  consChunk 288 0x7fffffffffffffff8dd4b79a8000000000000001941cdd3a7fffffffffffffff92ab8136 <|
  consChunk 288 0x80000000001621ed2c0354f480000000001346c3f09084167ffffffffffffffe8b7c7ffd <|
  consChunk 288 0x80000000000e2d884c822c1d8000000000107efa237fd3be8000000000148b3a71985beb <|
  consChunk 288 0x80000000000143dabaeb27f580000000000b1cd51e2457f680000000000cf7ba13461d1d <|
  consChunk 288 0x800000000007648b0df1ec3780000000000a31b5aa9f850380000000000adb4ac736b0dd <|
  consChunk 288 0x80000000000bfd4731aab272800000000006c6597a45fb11800000000004c54cdfee1278 <|
  consChunk 288 0x80000000000088aeeee1029a800000000007ad32e1dfabcc8000000000059030d9ba4740 <|
  consChunk 288 0x800000000005bc917dce4e9e80000000000351a705975f8180000000000bd94f92e9d17b <|
  consChunk 288 0x80000000000a4a0c365170dc8000000000012adf6f84b32f80000000000b3a7e5aabfe8b <|
  consChunk 288 0x800000000000000000fddbf0800000000008c0033f6db66580000000000114edb92ec725 <|
  0x800000000000434712c67eab80000000000008fd277a2e19800000000000000007447c9f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8005` pass. -/
theorem node8005_first : firstCheck 8005 node8005 = true := by
  cega

/-- The fields `13` to `24` of the node `8005` pass. -/
theorem node8005_second : fieldsCheck 13 12 8005 node8005 = true := by
  cega

/-- The stored value of the node `8006`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8006 : ℕ :=
  consChunk 288 0x800000000000000152e5dfa280000000000000015fe46d807ffffffffffffffec9cc73cc <|
  consChunk 288 0x80000000000000013ffc2d4c7ffffffffffffffec30f0e007ffffffffffffffebb42c392 <|
  consChunk 288 0x7ffffffffffffffeb5f7e85c800000000000000068a1866e7ffffffffffffffec3273a1e <|
  consChunk 288 0x8000000000000000f81e1b317ffffffffffffffedab369db800000000000000150c8111f <|
  consChunk 288 0x7ffffffffffffffef9da728f80000000000000019a866e4b80000000000000012082660a <|
  consChunk 288 0x7ffffffffffffffe679965d17ffffffffffffffff8f47ea67ffffffffffffffeb45edc02 <|
  consChunk 288 0x800000000000000191ab7360800000000000000113cf12788000000000000000d77f27eb <|
  consChunk 288 0x7fffffffffffffff918d778f80000000000000018025bce37fffffffffffffff949cbcd9 <|
  consChunk 288 0x800000000013814b897b6719800000000010d4b941aff5167ffffffffffffffe9d9681a2 <|
  consChunk 288 0x80000000000ce2b525922a0280000000000ecfd347bd137580000000001234a88c1ee488 <|
  consChunk 288 0x8000000000012de97b4f589080000000000a63c45b1783c880000000000bf06024271759 <|
  consChunk 288 0x8000000000071ef3e15121a3800000000009c35a8b2dce3e80000000000a47a8419ceaa4 <|
  consChunk 288 0x80000000000b3c0f94b7e2d880000000000690c477b002d18000000000049e855399f810 <|
  consChunk 288 0x80000000000069b9f033dd9f8000000000076531fe4bd15980000000000563f4cd59415e <|
  consChunk 288 0x8000000000059573259dafe4800000000003219777205c2280000000000b7be75029dc9d <|
  consChunk 288 0x800000000009f7627aef5d658000000000011ab82fe0d51180000000000ad0c7dc0e6c53 <|
  consChunk 288 0x800000000000000000ebd3b48000000000087d201c6165f380000000000107b1aef0a400 <|
  0x80000000000042f1fd1c3d6580000000000008e581fc47f180000000000000000710ccb0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8006` pass. -/
theorem node8006_first : firstCheck 8006 node8006 = true := by
  cega

/-- The fields `13` to `24` of the node `8006` pass. -/
theorem node8006_second : fieldsCheck 13 12 8006 node8006 = true := by
  cega

/-- The stored value of the node `8007`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8007 : ℕ :=
  consChunk 288 0x80000000000000014f9a798080000000000000015baa849d7ffffffffffffffecc504b1a <|
  consChunk 288 0x80000000000000013a7049bf7ffffffffffffffec7b93c027ffffffffffffffebf6a4323 <|
  consChunk 288 0x7ffffffffffffffebe6f38fd800000000000000066c725757ffffffffffffffeca1fb24a <|
  consChunk 288 0x8000000000000000ede1e7697ffffffffffffffee41a04ef8000000000000001468a3c1e <|
  consChunk 288 0x7fffffffffffffff031acb8280000000000000017dfa600a800000000000000116872acc <|
  consChunk 288 0x7ffffffffffffffe7c49445f7ffffffffffffffffeb1cbaf7ffffffffffffffec6f0fe52 <|
  consChunk 288 0x80000000000000017b03afd28000000000000001086debb48000000000000000c96630ff <|
  consChunk 288 0x7fffffffffffffff95b535c580000000000000016bbab8f37fffffffffffffff973ada71 <|
  consChunk 288 0x8000000000115739585b7d0980000000000ed2e03a92b13f7ffffffffffffffeb02831b0 <|
  consChunk 288 0x80000000000bd0719ff8925980000000000d6bc9ee72a9658000000000104834aeaec61d <|
  consChunk 288 0x8000000000011b87cc3b12f4800000000009c663add382bc80000000000b1475a137f71a <|
  consChunk 288 0x800000000006de23be9f34fd8000000000095f35fa1e7531800000000009c71ed68a1477 <|
  consChunk 288 0x80000000000a7e4df5514b2f8000000000065cab0f2987438000000000047746c1140e13 <|
  consChunk 288 0x800000000000510ea9ff936c800000000007187bebfcfb0d80000000000538c99e1aea0f <|
  consChunk 288 0x8000000000056c2c5cd7d46d800000000002f1c5ffdf352e80000000000b16bb29c97929 <|
  consChunk 288 0x8000000000099cd8e32ed5a18000000000010ca7996aab0780000000000a6006d82c200a <|
  consChunk 288 0x800000000000000000da6a7a800000000008331d239e1423800000000000fb59117a944f <|
  0x800000000000429cef3981ec80000000000008cdf8fb279f800000000000000006dc157c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8007` pass. -/
theorem node8007_first : firstCheck 8007 node8007 = true := by
  cega

/-- The fields `13` to `24` of the node `8007` pass. -/
theorem node8007_second : fieldsCheck 13 12 8007 node8007 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
