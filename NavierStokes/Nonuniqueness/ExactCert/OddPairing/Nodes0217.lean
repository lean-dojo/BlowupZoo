/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0205
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1736` to `1743` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1736` to `1743`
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

* `node1736` to `node1743`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1736_first`, `_second` to `node1743_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1736`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1736 : ℕ :=
  consChunk 288 0x800000000000000000d7f4c18000000000000000052706747ffffffffffffffffb6a5d87 <|
  consChunk 288 0x800000000000000000b1997f7fffffffffffffffff06caa77ffffffffffffffffea2259c <|
  consChunk 288 0x7fffffffffffffffff9ff20e800000000000000000645a567fffffffffffffffff761e21 <|
  consChunk 288 0x8000000000000000002ea5d97fffffffffffffffffd247798000000000000000005dec9c <|
  consChunk 288 0x7fffffffffffffffffdc92297fffffffffffffffffd4ef4f8000000000000000002b6886 <|
  consChunk 288 0x7ffffffffffffffffff9f2958000000000000000002cf2f3800000000000000000044aba <|
  consChunk 288 0x7ffffffffffffffffff5b3e280000000000000000017dd957fffffffffffffffffe5a35b <|
  consChunk 288 0x7fffffffffffffffffeb5ca37ffffffffffffffffff5897f7fffffffffffffffffe3d084 <|
  consChunk 288 0x80000000000000006b430c6680000000000000005ff43de7800000000000000000027ba4 <|
  consChunk 288 0x8000000000000000405bd9bc80000000000000004d82b901800000000000000063de8cc1 <|
  consChunk 288 0x8000000000000000052a6f9380000000000000002a99768a8000000000000000378d0420 <|
  consChunk 288 0x800000000000000011723fa580000000000000001b18be7c80000000000000002387f4dc <|
  consChunk 288 0x8000000000000000002983a080000000000000000c91ded1800000000000000006b2b70f <|
  consChunk 288 0x8000000000000000033e9d6c8000000000000000019b532a80000000000000000941a781 <|
  consChunk 288 0x8000000000000000046c5deb80000000000000000036b09d800000000000000004d166be <|
  consChunk 288 0x8000000000000000014a3193800000000000000001b1e96580000000000000000138dbae <|
  consChunk 288 0x8000000000000000008b9d4b800000000000000000d73b79800000000000000000a5023c <|
  0x80000000000000021c79b6278000000000000039d19bc71a8000000000000000005e46a0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1736` pass. -/
theorem node1736_first : firstCheck 1736 node1736 = true := by
  cega

/-- The fields `13` to `24` of the node `1736` pass. -/
theorem node1736_second : fieldsCheck 13 12 1736 node1736 = true := by
  cega

/-- The stored value of the node `1737`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1737 : ℕ :=
  consChunk 288 0x800000000000000000db65438000000000000000051124a87ffffffffffffffffb7d6809 <|
  consChunk 288 0x800000000000000000b42d8c7fffffffffffffffff057e4d7ffffffffffffffffea2a545 <|
  consChunk 288 0x7fffffffffffffffff9c9b2a800000000000000000641e937fffffffffffffffff735f13 <|
  consChunk 288 0x800000000000000000300ff47fffffffffffffffffcf5e7880000000000000000060a8b2 <|
  consChunk 288 0x7fffffffffffffffffda7f0a7fffffffffffffffffd60f6a8000000000000000002dcba6 <|
  consChunk 288 0x7ffffffffffffffffff7e66f8000000000000000002d7f0e80000000000000000002dc53 <|
  consChunk 288 0x7ffffffffffffffffff71d5b800000000000000000194bac7fffffffffffffffffe65b14 <|
  consChunk 288 0x7fffffffffffffffffeb542c7ffffffffffffffffff6f6177fffffffffffffffffe365e5 <|
  consChunk 288 0x80000000000000002971d03c800000000000000024bda262800000000000000000017664 <|
  consChunk 288 0x80000000000000001afd38bf80000000000000001f63e24a8000000000000000274cf66b <|
  consChunk 288 0x8000000000000000023b38e38000000000000000131b24e5800000000000000017e814a8 <|
  consChunk 288 0x8000000000000000081f64d580000000000000000c456b5a80000000000000000fa1cc4b <|
  consChunk 288 0x80000000000000000008b8be800000000000000005e70d6980000000000000000317b79e <|
  consChunk 288 0x80000000000000000159ba55800000000000000000d3ab668000000000000000044ddbe1 <|
  consChunk 288 0x8000000000000000021518218000000000000000000a68be800000000000000002572f5f <|
  consChunk 288 0x800000000000000000afa0c6800000000000000000a5d193800000000000000000a2fb0f <|
  consChunk 288 0x8000000000000000008864de8000000000000000006e499e80000000000000000032d223 <|
  0x8000000000000001cf5796138000000000000039313e96b98000000000000000005d2f1b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1737` pass. -/
theorem node1737_first : firstCheck 1737 node1737 = true := by
  cega

/-- The fields `13` to `24` of the node `1737` pass. -/
theorem node1737_second : fieldsCheck 13 12 1737 node1737 = true := by
  cega

/-- The stored value of the node `1738`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1738 : ℕ :=
  consChunk 288 0x800000000000000000e33ad48000000000000000050043fc7ffffffffffffffffb8bd235 <|
  consChunk 288 0x800000000000000000ba3d917fffffffffffffffff007ca07ffffffffffffffffe9f1abe <|
  consChunk 288 0x7fffffffffffffffff96646280000000000000000065008a7fffffffffffffffff6d8afa <|
  consChunk 288 0x80000000000000000032c2687fffffffffffffffffca6bfd80000000000000000065f069 <|
  consChunk 288 0x7fffffffffffffffffd6eeed7fffffffffffffffffd73b7480000000000000000031ee5d <|
  consChunk 288 0x7ffffffffffffffffff4bcad8000000000000000002edf2180000000000000000000c27c <|
  consChunk 288 0x7ffffffffffffffffff91d828000000000000000001bbedc7fffffffffffffffffe71da8 <|
  consChunk 288 0x7fffffffffffffffffeb064e7ffffffffffffffffff8fa987fffffffffffffffffe26c39 <|
  consChunk 288 0x80000000000000000960efd9800000000000000008f2eb2c7ffffffffffffffffffff3b8 <|
  consChunk 288 0x8000000000000000067556b080000000000000000713e5c1800000000000000008e1b8a5 <|
  consChunk 288 0x8000000000000000006f94c88000000000000000050ee495800000000000000005b8aaec <|
  consChunk 288 0x800000000000000001f5ae6c800000000000000002b018e480000000000000000327e4b1 <|
  consChunk 288 0x80000000000000000003489580000000000000000166582d800000000000000000a88329 <|
  consChunk 288 0x8000000000000000004f2a5180000000000000000029b9b380000000000000000104f348 <|
  consChunk 288 0x8000000000000000008bcaac8000000000000000000417558000000000000000007ed011 <|
  consChunk 288 0x8000000000000000002ad79480000000000000000026411f8000000000000000001f44ad <|
  consChunk 288 0x800000000000000000853cdc80000000000000000013cad48000000000000000000f70bc <|
  0x8000000000000001d7be73348000000000000038a5a1e9348000000000000000005c19ed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1738` pass. -/
theorem node1738_first : firstCheck 1738 node1738 = true := by
  cega

/-- The fields `13` to `24` of the node `1738` pass. -/
theorem node1738_second : fieldsCheck 13 12 1738 node1738 = true := by
  cega

/-- The stored value of the node `1739`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1739 : ℕ :=
  consChunk 288 0x800000000000000000ec7634800000000000000004f154e57ffffffffffffffffb98792c <|
  consChunk 288 0x800000000000000000c16a367ffffffffffffffffefa471f7ffffffffffffffffe9a392c <|
  consChunk 288 0x7fffffffffffffffff8f47918000000000000000006641bf7fffffffffffffffff66bc6c <|
  consChunk 288 0x80000000000000000035db1f7fffffffffffffffffc4d8248000000000000000006c057b <|
  consChunk 288 0x7fffffffffffffffffd2e89e7fffffffffffffffffd867a3800000000000000000369c81 <|
  consChunk 288 0x7ffffffffffffffffff13c168000000000000000003082f87ffffffffffffffffffe75da <|
  consChunk 288 0x7ffffffffffffffffffb49e68000000000000000001e833a7fffffffffffffffffe7e14a <|
  consChunk 288 0x7fffffffffffffffffeaa18a7ffffffffffffffffffb2bec7fffffffffffffffffe144d1 <|
  consChunk 288 0x800000000000000025dea141800000000000000023d5aefc7ffffffffffffffffffe4b4d <|
  consChunk 288 0x800000000000000014032533800000000000000018eb83b68000000000000000220ddb5e <|
  consChunk 288 0x800000000000000001448d4b80000000000000000c4f65d380000000000000001045c6cc <|
  consChunk 288 0x80000000000000000422a6928000000000000000065daa0c8000000000000000087ecabd <|
  consChunk 288 0x8000000000000000001db566800000000000000002d780188000000000000000016debe0 <|
  consChunk 288 0x800000000000000000fe4de18000000000000000002b012980000000000000000228e5ac <|
  consChunk 288 0x8000000000000000011c015e800000000000000000290819800000000000000000d2f668 <|
  consChunk 288 0x8000000000000000002b1dc28000000000000000009df0e98000000000000000001b3ee6 <|
  consChunk 288 0x8000000000000000008224fb80000000000000000012c07080000000000000000058dd96 <|
  0x8000000000000001da94e33380000000000000380f6579c38000000000000000005b0714

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1739` pass. -/
theorem node1739_first : firstCheck 1739 node1739 = true := by
  cega

/-- The fields `13` to `24` of the node `1739` pass. -/
theorem node1739_second : fieldsCheck 13 12 1739 node1739 = true := by
  cega

/-- The stored value of the node `1740`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1740 : ℕ :=
  consChunk 288 0x800000000000000000f3e2aa800000000000000004e110207ffffffffffffffffba66c9b <|
  consChunk 288 0x800000000000000000c729ab7ffffffffffffffffef58c2c7ffffffffffffffffe96e478 <|
  consChunk 288 0x7fffffffffffffffff8961b380000000000000000067163b7fffffffffffffffff6133bf <|
  consChunk 288 0x8000000000000000003868857fffffffffffffffffc0241d800000000000000000710a56 <|
  consChunk 288 0x7fffffffffffffffffcf85447fffffffffffffffffd987578000000000000000003a8c44 <|
  consChunk 288 0x7fffffffffffffffffee394380000000000000000031d04f7ffffffffffffffffffc7740 <|
  consChunk 288 0x7ffffffffffffffffffd30da80000000000000000020d83a7fffffffffffffffffe89b8a <|
  consChunk 288 0x7fffffffffffffffffea57b17ffffffffffffffffffd179d7fffffffffffffffffe057d5 <|
  consChunk 288 0x800000000000000067d0ce6280000000000000005f981c257ffffffffffffffffffcdaec <|
  consChunk 288 0x800000000000000038c655018000000000000000468108b180000000000000005e6f80b4 <|
  consChunk 288 0x8000000000000000040c90d48000000000000000231fdda680000000000000002f1efe4a <|
  consChunk 288 0x80000000000000000cf0414b8000000000000000146003a580000000000000001b581343 <|
  consChunk 288 0x80000000000000000042582f80000000000000000918db72800000000000000004cb1ea7 <|
  consChunk 288 0x800000000000000002da2bf6800000000000000000d76875800000000000000006d3cdf7 <|
  consChunk 288 0x800000000000000003550e928000000000000000005afecc8000000000000000031262c6 <|
  consChunk 288 0x800000000000000000b193d9800000000000000001abd6de8000000000000000009ad1cb <|
  consChunk 288 0x8000000000000000007f1cf58000000000000000006c37b1800000000000000000d3839b <|
  0x8000000000000001e240739d80000000000000376987813f80000000000000000059f68a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1740` pass. -/
theorem node1740_first : firstCheck 1740 node1740 = true := by
  cega

/-- The fields `13` to `24` of the node `1740` pass. -/
theorem node1740_second : fieldsCheck 13 12 1740 node1740 = true := by
  cega

/-- The stored value of the node `1741`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1741 : ℕ :=
  consChunk 288 0x800000000000000000f6c8d1800000000000000004ccad197ffffffffffffffffbb8446e <|
  consChunk 288 0x800000000000000000c955347ffffffffffffffffef491867ffffffffffffffffe979029 <|
  consChunk 288 0x7fffffffffffffffff867d0780000000000000000066d0f67fffffffffffffffff5ed976 <|
  consChunk 288 0x800000000000000000399e267fffffffffffffffffbd963a800000000000000000736a28 <|
  consChunk 288 0x7fffffffffffffffffcdb3157fffffffffffffffffda8fe38000000000000000003ca612 <|
  consChunk 288 0x7fffffffffffffffffec684f8000000000000000003244707ffffffffffffffffffb339f <|
  consChunk 288 0x7ffffffffffffffffffe7233800000000000000000221aa67fffffffffffffffffe94397 <|
  consChunk 288 0x7fffffffffffffffffea530c7ffffffffffffffffffe5cc97fffffffffffffffffdffd8f <|
  consChunk 288 0x800000000000000099207aee80000000000000008b38ea747ffffffffffffffffffbf207 <|
  consChunk 288 0x800000000000000056a13a6c80000000000000006a7308b180000000000000008c8195b3 <|
  consChunk 288 0x8000000000000000067dcf9c800000000000000036d6e411800000000000000048ff4fef <|
  consChunk 288 0x80000000000000001528ab8b80000000000000002139844280000000000000002c380b8e <|
  consChunk 288 0x80000000000000000053283c80000000000000000f0a7883800000000000000007fd6374 <|
  consChunk 288 0x8000000000000000045cac60800000000000000001a11d3f80000000000000000b32b702 <|
  consChunk 288 0x80000000000000000565647f80000000000000000071093f80000000000000000564b6f0 <|
  consChunk 288 0x8000000000000000014ffc82800000000000000002729e4880000000000000000134f2a1 <|
  consChunk 288 0x8000000000000000007c2486800000000000000000d663c88000000000000000011b062b <|
  0x80000000000000020c5ca91d8000000000000036b448bfea80000000000000000058e84e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1741` pass. -/
theorem node1741_first : firstCheck 1741 node1741 = true := by
  cega

/-- The fields `13` to `24` of the node `1741` pass. -/
theorem node1741_second : fieldsCheck 13 12 1741 node1741 = true := by
  cega

/-- The stored value of the node `1742`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1742 : ℕ :=
  consChunk 288 0x800000000000000000f38218800000000000000004b2789f7ffffffffffffffffbcf946b <|
  consChunk 288 0x800000000000000000c69dfe7ffffffffffffffffef8b8f17ffffffffffffffffe9dba5c <|
  consChunk 288 0x7fffffffffffffffff87afdb8000000000000000006508887fffffffffffffffff60d6a5 <|
  consChunk 288 0x80000000000000000039000d7fffffffffffffffffbdf4b8800000000000000000722ec1 <|
  consChunk 288 0x7fffffffffffffffffce02d27fffffffffffffffffdb7ad68000000000000000003c3fe4 <|
  consChunk 288 0x7fffffffffffffffffec369d800000000000000000318fec7ffffffffffffffffffaece2 <|
  consChunk 288 0x7ffffffffffffffffffed3b580000000000000000021e73e7fffffffffffffffffe9d429 <|
  consChunk 288 0x7fffffffffffffffffeaad637ffffffffffffffffffec0af7fffffffffffffffffe06bb8 <|
  consChunk 288 0x80000000000000009136bc5c800000000000000082d0cb4a7ffffffffffffffffffbc0dd <|
  consChunk 288 0x800000000000000054fe1e6d8000000000000000672873ff800000000000000086572edd <|
  consChunk 288 0x80000000000000000694ccd2800000000000000037377b4b80000000000000004896aaaa <|
  consChunk 288 0x80000000000000001605725080000000000000002252c00d80000000000000002d35c554 <|
  consChunk 288 0x8000000000000000004263f580000000000000000fc60bc9800000000000000008621bad <|
  consChunk 288 0x800000000000000004478247800000000000000001e195e480000000000000000bab6128 <|
  consChunk 288 0x800000000000000005999d4c800000000000000000591c30800000000000000005dfac82 <|
  consChunk 288 0x800000000000000001839bf78000000000000000024ead938000000000000000016a5765 <|
  consChunk 288 0x800000000000000000793b6a800000000000000000f98ddc800000000000000000f4acca <|
  0x80000000000000023ba797278000000000000035f413445c80000000000000000057dc5b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1742` pass. -/
theorem node1742_first : firstCheck 1742 node1742 = true := by
  cega

/-- The fields `13` to `24` of the node `1742` pass. -/
theorem node1742_second : fieldsCheck 13 12 1742 node1742 = true := by
  cega

/-- The stored value of the node `1743`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1743 : ℕ :=
  consChunk 288 0x800000000000000000e9cdb3800000000000000004922c087ffffffffffffffffbec9b5f <|
  consChunk 288 0x800000000000000000bed06b7fffffffffffffffff0239167ffffffffffffffffea99ef5 <|
  consChunk 288 0x7fffffffffffffffff8d249480000000000000000061ac547fffffffffffffffff675932 <|
  consChunk 288 0x800000000000000000367baf7fffffffffffffffffc15dda8000000000000000006d321c <|
  consChunk 288 0x7fffffffffffffffffd08aa97fffffffffffffffffdc4748800000000000000000393f73 <|
  consChunk 288 0x7fffffffffffffffffedb4d48000000000000000002fa6907ffffffffffffffffffbacb5 <|
  consChunk 288 0x7ffffffffffffffffffe4cc8800000000000000000202eb07fffffffffffffffffea4c8a <|
  consChunk 288 0x7fffffffffffffffffeb6acd7ffffffffffffffffffe3a867fffffffffffffffffe1aaa4 <|
  consChunk 288 0x8000000000000000566c0d1f80000000000000004d24ac847ffffffffffffffffffc4ec7 <|
  consChunk 288 0x80000000000000003511edef80000000000000003f340bb6800000000000000050d9fed6 <|
  consChunk 288 0x8000000000000000043d725d800000000000000023d3d7e780000000000000002e1b1b63 <|
  consChunk 288 0x80000000000000000ec5ef21800000000000000016b693e980000000000000001d738487 <|
  consChunk 288 0x8000000000000000001dd91e80000000000000000aa979fd800000000000000005a334d6 <|
  consChunk 288 0x800000000000000002aa7dbd800000000000000001631263800000000000000007d4de65 <|
  consChunk 288 0x800000000000000003c38a1580000000000000000026df618000000000000000041ba560 <|
  consChunk 288 0x80000000000000000121262b8000000000000000015ce6278000000000000000010e93f2 <|
  consChunk 288 0x800000000000000000766161800000000000000000b884f38000000000000000007fab15 <|
  0x8000000000000001f900ae1a80000000000000353636ba9480000000000000000056d2af

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1743` pass. -/
theorem node1743_first : firstCheck 1743 node1743 = true := by
  cega

/-- The fields `13` to `24` of the node `1743` pass. -/
theorem node1743_second : fieldsCheck 13 12 1743 node1743 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
