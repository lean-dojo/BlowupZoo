/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0216
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1824` to `1831` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1824` to `1831`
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

* `node1824` to `node1831`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1824_first`, `_second` to `node1831_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1824`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1824 : ℕ :=
  consChunk 288 0x8000000000000000001a13098000000000000000007ae7d87fffffffffffffffff9255c1 <|
  consChunk 288 0x8000000000000000001572937fffffffffffffffffe3f9f57fffffffffffffffffdad420 <|
  consChunk 288 0x7ffffffffffffffffff2e1cc8000000000000000000a84727fffffffffffffffffee8b8f <|
  consChunk 288 0x800000000000000000063da67ffffffffffffffffff874568000000000000000000c82d4 <|
  consChunk 288 0x7ffffffffffffffffffa52647ffffffffffffffffffc5b8480000000000000000006d4ce <|
  consChunk 288 0x7ffffffffffffffffffd8d9b800000000000000000054f527fffffffffffffffffff3866 <|
  consChunk 288 0x800000000000000000001dff80000000000000000003e4c47ffffffffffffffffffdca57 <|
  consChunk 288 0x7ffffffffffffffffffdbec88000000000000000000028897ffffffffffffffffffca00a <|
  consChunk 288 0x800000000000000017361f2d800000000000000014eb62c87fffffffffffffffffff65c8 <|
  consChunk 288 0x80000000000000000f54d129800000000000000011a6daad8000000000000000160c157d <|
  consChunk 288 0x8000000000000000013efe4180000000000000000b10051b80000000000000000d9e4ef6 <|
  consChunk 288 0x800000000000000004aab466800000000000000006f526ea800000000000000008c5fe51 <|
  consChunk 288 0x80000000000000000004c8eb80000000000000000362f60b800000000000000001c0eb3e <|
  consChunk 288 0x800000000000000000c35d5e8000000000000000007815cc80000000000000000277a134 <|
  consChunk 288 0x80000000000000000135879a80000000000000000005827280000000000000000154a2c2 <|
  consChunk 288 0x80000000000000000066255a8000000000000000005cdb2c8000000000000000005c4380 <|
  consChunk 288 0x8000000000000000000c3d8e8000000000000000003de51a8000000000000000001c8e91 <|
  0x80000000000001bfc3b8265b8000000000000011904815a9800000000000000198775823

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1824` pass. -/
theorem node1824_first : firstCheck 1824 node1824 = true := by
  cega

/-- The fields `13` to `24` of the node `1824` pass. -/
theorem node1824_second : fieldsCheck 13 12 1824 node1824 = true := by
  cega

/-- The stored value of the node `1825`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1825 : ℕ :=
  consChunk 288 0x800000000000000000150a0a8000000000000000007299c87fffffffffffffffff99ede0 <|
  consChunk 288 0x8000000000000000001170f47fffffffffffffffffe862987fffffffffffffffffdfd000 <|
  consChunk 288 0x7ffffffffffffffffff610f580000000000000000009222c7ffffffffffffffffff20aef <|
  consChunk 288 0x80000000000000000004ce7f7ffffffffffffffffffaa85280000000000000000009ac62 <|
  consChunk 288 0x7ffffffffffffffffffbef877ffffffffffffffffffc6a0880000000000000000004eed4 <|
  consChunk 288 0x7ffffffffffffffffffeb6aa8000000000000000000459d77fffffffffffffffffffe6a2 <|
  consChunk 288 0x7fffffffffffffffffff892180000000000000000002ca067ffffffffffffffffffdcf95 <|
  consChunk 288 0x7ffffffffffffffffffe12b97fffffffffffffffffff929e7ffffffffffffffffffd4417 <|
  consChunk 288 0x800000000000000006e6dda380000000000000000763a8677fffffffffffffffffffe4d1 <|
  consChunk 288 0x800000000000000003d9c6be8000000000000000049491858000000000000000063f650b <|
  consChunk 288 0x8000000000000000003cee15800000000000000002b20fbf8000000000000000032f9cac <|
  consChunk 288 0x800000000000000000e294d880000000000000000138d86a800000000000000001895879 <|
  consChunk 288 0x80000000000000000005e2d28000000000000000009b070980000000000000000046778f <|
  consChunk 288 0x8000000000000000002fa9928000000000000000000922a3800000000000000000743b35 <|
  consChunk 288 0x80000000000000000041eac980000000000000000007bc2c8000000000000000002a8b59 <|
  consChunk 288 0x8000000000000000000d46168000000000000000001cfcc480000000000000000005cf4b <|
  consChunk 288 0x8000000000000000000bd64c8000000000000000000398dd80000000000000000010c65b <|
  0x80000000000001c191a9bb1880000000000000115d71412c80000000000000019652d518

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1825` pass. -/
theorem node1825_first : firstCheck 1825 node1825 = true := by
  cega

/-- The fields `13` to `24` of the node `1825` pass. -/
theorem node1825_second : fieldsCheck 13 12 1825 node1825 = true := by
  cega

/-- The stored value of the node `1826`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1826 : ℕ :=
  consChunk 288 0x80000000000000000010247c8000000000000000006a852c7fffffffffffffffffa14fad <|
  consChunk 288 0x8000000000000000000d8b4a7fffffffffffffffffecac747fffffffffffffffffe4a973 <|
  consChunk 288 0x7ffffffffffffffffff929a780000000000000000007c9687ffffffffffffffffff5720c <|
  consChunk 288 0x8000000000000000000369ad7ffffffffffffffffffccce480000000000000000006e99a <|
  consChunk 288 0x7ffffffffffffffffffd81687ffffffffffffffffffc78198000000000000000000315f4 <|
  consChunk 288 0x7fffffffffffffffffffd79c800000000000000000036b16800000000000000000008fe2 <|
  consChunk 288 0x7ffffffffffffffffffef87680000000000000000001b6e97ffffffffffffffffffdd4ad <|
  consChunk 288 0x7ffffffffffffffffffe64697fffffffffffffffffff00dc7ffffffffffffffffffde3b2 <|
  consChunk 288 0x8000000000000000331dd7cd8000000000000000300d3c55800000000000000000006067 <|
  consChunk 288 0x80000000000000001b216e5680000000000000002228047780000000000000002e408c7b <|
  consChunk 288 0x800000000000000001f19a5c8000000000000000106a10be80000000000000001649132b <|
  consChunk 288 0x800000000000000005e5a65480000000000000000962bb2980000000000000000cd2d6bb <|
  consChunk 288 0x80000000000000000023f5158000000000000000041eac328000000000000000022ed1ae <|
  consChunk 288 0x8000000000000000015dfe148000000000000000005880708000000000000000031c00ec <|
  consChunk 288 0x8000000000000000018565a4800000000000000000311c0a80000000000000000158bf5f <|
  consChunk 288 0x800000000000000000493cab800000000000000000d36a428000000000000000003e6245 <|
  consChunk 288 0x8000000000000000000b71ef8000000000000000002ccf548000000000000000006ca271 <|
  0x80000000000001c4e937355f80000000000000112a17fab180000000000000019441b9fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1826` pass. -/
theorem node1826_first : firstCheck 1826 node1826 = true := by
  cega

/-- The fields `13` to `24` of the node `1826` pass. -/
theorem node1826_second : fieldsCheck 13 12 1826 node1826 = true := by
  cega

/-- The stored value of the node `1827`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1827 : ℕ :=
  consChunk 288 0x8000000000000000000c495a8000000000000000006395327fffffffffffffffffa79f9e <|
  consChunk 288 0x8000000000000000000a78707ffffffffffffffffff016777fffffffffffffffffe8905a <|
  consChunk 288 0x7ffffffffffffffffffb93ac80000000000000000006b3817ffffffffffffffffff81eb9 <|
  consChunk 288 0x8000000000000000000253267ffffffffffffffffffe75aa80000000000000000004c0e3 <|
  consChunk 288 0x7ffffffffffffffffffeb8eb7ffffffffffffffffffc894780000000000000000001a700 <|
  consChunk 288 0x80000000000000000000b49980000000000000000002ae78800000000000000000010fec <|
  consChunk 288 0x7ffffffffffffffffffe8bf980000000000000000000e1a17ffffffffffffffffffddc8c <|
  consChunk 288 0x7ffffffffffffffffffea5cc7ffffffffffffffffffe93797ffffffffffffffffffe618e <|
  consChunk 288 0x8000000000000000771c3d4b80000000000000006d1c8cfa80000000000000000000be2a <|
  consChunk 288 0x800000000000000041bb0ceb800000000000000051c1e67e80000000000000006cca83f4 <|
  consChunk 288 0x800000000000000004f30df7800000000000000028b328b0800000000000000036f32430 <|
  consChunk 288 0x80000000000000000f7edc248000000000000000189fec068000000000000000213da8a6 <|
  consChunk 288 0x800000000000000000462fdd80000000000000000afaac1c800000000000000005e1be2d <|
  consChunk 288 0x80000000000000000352452d800000000000000001239cf080000000000000000834a72d <|
  consChunk 288 0x800000000000000003efb2148000000000000000005f77ca800000000000000003e1f0b1 <|
  consChunk 288 0x800000000000000000e73211800000000000000001e883ac800000000000000000d693d2 <|
  consChunk 288 0x8000000000000000000b1067800000000000000000973536800000000000000000e3c9eb <|
  0x80000000000001e9f73bd8998000000000000010f15c78bc800000000000000192b813d5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1827` pass. -/
theorem node1827_first : firstCheck 1827 node1827 = true := by
  cega

/-- The fields `13` to `24` of the node `1827` pass. -/
theorem node1827_second : fieldsCheck 13 12 1827 node1827 = true := by
  cega

/-- The stored value of the node `1828`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1828 : ℕ :=
  consChunk 288 0x8000000000000000000a1f908000000000000000005e73f97fffffffffffffffffac3f48 <|
  consChunk 288 0x80000000000000000008bc917ffffffffffffffffff2150e7fffffffffffffffffeaee2e <|
  consChunk 288 0x7ffffffffffffffffffce1088000000000000000000609f77ffffffffffffffffff99bb5 <|
  consChunk 288 0x80000000000000000001bbf77fffffffffffffffffff545080000000000000000003936c <|
  consChunk 288 0x7fffffffffffffffffff5ce07ffffffffffffffffffca02880000000000000000000e51c <|
  consChunk 288 0x800000000000000000012262800000000000000000024358800000000000000000014c9d <|
  consChunk 288 0x7ffffffffffffffffffe5abe80000000000000000000715e7ffffffffffffffffffde94e <|
  consChunk 288 0x7ffffffffffffffffffeccb67ffffffffffffffffffe61b77ffffffffffffffffffea877 <|
  consChunk 288 0x80000000000000009aa59c0b80000000000000008c11bbd080000000000000000000eb07 <|
  consChunk 288 0x800000000000000057ae7eeb80000000000000006bfe34bd80000000000000008e20aee1 <|
  consChunk 288 0x800000000000000006c544688000000000000000376930a280000000000000004a1e52bb <|
  consChunk 288 0x800000000000000015b8e38980000000000000002251063c80000000000000002de4dd6e <|
  consChunk 288 0x800000000000000000505d0c80000000000000000f7f27908000000000000000084ee791 <|
  consChunk 288 0x8000000000000000046e544d800000000000000001c237d380000000000000000b84a011 <|
  consChunk 288 0x8000000000000000057fd84f8000000000000000006c9890800000000000000005ac31a2 <|
  consChunk 288 0x80000000000000000164124a800000000000000002771960800000000000000001505bd2 <|
  consChunk 288 0x8000000000000000000ab1a1800000000000000000eac4c080000000000000000113b36f <|
  0x800000000000020b7a47943e8000000000000010b03c85dd8000000000000001920227a1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1828` pass. -/
theorem node1828_first : firstCheck 1828 node1828 = true := by
  cega

/-- The fields `13` to `24` of the node `1828` pass. -/
theorem node1828_second : fieldsCheck 13 12 1828 node1828 = true := by
  cega

/-- The stored value of the node `1829`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1829 : ℕ :=
  consChunk 288 0x80000000000000000009ec068000000000000000005b67da7fffffffffffffffffaeedb0 <|
  consChunk 288 0x800000000000000000088e4d7ffffffffffffffffff26e8e7fffffffffffffffffeb84a2 <|
  consChunk 288 0x7ffffffffffffffffffce45780000000000000000005ddf97ffffffffffffffffff9b87d <|
  consChunk 288 0x80000000000000000001b84e7fffffffffffffffffff487980000000000000000003896b <|
  consChunk 288 0x7fffffffffffffffffff55a47ffffffffffffffffffcbdd180000000000000000000ec13 <|
  consChunk 288 0x800000000000000000010f168000000000000000000236aa800000000000000000013b37 <|
  consChunk 288 0x7ffffffffffffffffffe6e468000000000000000000076587ffffffffffffffffffdfbd1 <|
  consChunk 288 0x7ffffffffffffffffffed4f07ffffffffffffffffffe752f7ffffffffffffffffffeafa9 <|
  consChunk 288 0x8000000000000000806173918000000000000000735efe8980000000000000000000df1b <|
  consChunk 288 0x80000000000000004adec05280000000000000005b33f339800000000000000076bc1301 <|
  consChunk 288 0x800000000000000005e6f9638000000000000000306ab8ff80000000000000003ff9b324 <|
  consChunk 288 0x80000000000000001370fc9180000000000000001e766ee180000000000000002855589a <|
  consChunk 288 0x8000000000000000003a15d380000000000000000df23cb1800000000000000007759d89 <|
  consChunk 288 0x800000000000000003c7b44c800000000000000001b1769580000000000000000a507484 <|
  consChunk 288 0x800000000000000004ebf5078000000000000000004daabb8000000000000000053d6830 <|
  consChunk 288 0x80000000000000000158f365800000000000000002096fec8000000000000000014741cc <|
  consChunk 288 0x8000000000000000000a558d800000000000000000e28337800000000000000000d4d786 <|
  0x800000000000020d74679c838000000000000010661cf63b8000000000000001923766c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1829` pass. -/
theorem node1829_first : firstCheck 1829 node1829 = true := by
  cega

/-- The fields `13` to `24` of the node `1829` pass. -/
theorem node1829_second : fieldsCheck 13 12 1829 node1829 = true := by
  cega

/-- The stored value of the node `1830`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1830 : ℕ :=
  consChunk 288 0x8000000000000000000b85ff8000000000000000005a47687fffffffffffffffffafd252 <|
  consChunk 288 0x80000000000000000009cd7b7ffffffffffffffffff144f07fffffffffffffffffea782d <|
  consChunk 288 0x7ffffffffffffffffffbb8758000000000000000000625837ffffffffffffffffff89186 <|
  consChunk 288 0x800000000000000000023c137ffffffffffffffffffe6536800000000000000000048b51 <|
  consChunk 288 0x7ffffffffffffffffffeb11c7ffffffffffffffffffce1ac80000000000000000001aba6 <|
  consChunk 288 0x80000000000000000000853a8000000000000000000280c880000000000000000000e232 <|
  consChunk 288 0x7ffffffffffffffffffec0e280000000000000000000e7127ffffffffffffffffffe1395 <|
  consChunk 288 0x7ffffffffffffffffffec0ee7ffffffffffffffffffec82f7ffffffffffffffffffe7c46 <|
  consChunk 288 0x80000000000000003e0f23f38000000000000000377ae195800000000000000000009f05 <|
  consChunk 288 0x800000000000000025fa962580000000000000002d52faf6800000000000000039ffb423 <|
  consChunk 288 0x8000000000000000030fa3b98000000000000000199a6027800000000000000020fec1c2 <|
  consChunk 288 0x80000000000000000a93aefd80000000000000001049e21e8000000000000000152d6d37 <|
  consChunk 288 0x80000000000000000015abbe800000000000000007a30d4d8000000000000000040beb45 <|
  consChunk 288 0x800000000000000001e9092e800000000000000000ffea168000000000000000059bdd77 <|
  consChunk 288 0x800000000000000002b159b28000000000000000001c242e800000000000000002f35c30 <|
  consChunk 288 0x800000000000000000d003f0800000000000000000fa57a5800000000000000000c34ec7 <|
  consChunk 288 0x80000000000000000009fc198000000000000000008575728000000000000000005b3faa <|
  0x80000000000001d69110704f80000000000000101b66876b8000000000000001929225ae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1830` pass. -/
theorem node1830_first : firstCheck 1830 node1830 = true := by
  cega

/-- The fields `13` to `24` of the node `1830` pass. -/
theorem node1830_second : fieldsCheck 13 12 1830 node1830 = true := by
  cega

/-- The stored value of the node `1831`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1831 : ℕ :=
  consChunk 288 0x8000000000000000000e63868000000000000000005a85fd7fffffffffffffffffaf713e <|
  consChunk 288 0x8000000000000000000c0d017fffffffffffffffffef0b737fffffffffffffffffe844eb <|
  consChunk 288 0x7ffffffffffffffffff9b84980000000000000000006be677ffffffffffffffffff68785 <|
  consChunk 288 0x800000000000000000031e977ffffffffffffffffffceb308000000000000000000648ff <|
  consChunk 288 0x7ffffffffffffffffffd9e797ffffffffffffffffffd09a580000000000000000002ec87 <|
  consChunk 288 0x7fffffffffffffffffffa87e8000000000000000000307c7800000000000000000005741 <|
  consChunk 288 0x7fffffffffffffffffff3f7480000000000000000001a3417ffffffffffffffffffe2ee0 <|
  consChunk 288 0x7ffffffffffffffffffe99107fffffffffffffffffff477d7ffffffffffffffffffe1fc9 <|
  consChunk 288 0x80000000000000000a9703f9800000000000000009fefb22800000000000000000003a7e <|
  consChunk 288 0x800000000000000007a892bf80000000000000000863717480000000000000000a3ab822 <|
  consChunk 288 0x800000000000000000983767800000000000000005fe68a1800000000000000006ef61bb <|
  consChunk 288 0x800000000000000002843be88000000000000000039305178000000000000000044c725a <|
  consChunk 288 0x80000000000000000001172a800000000000000001d3a648800000000000000000e7d7f1 <|
  consChunk 288 0x8000000000000000005f90dd80000000000000000041536d800000000000000001525f0b <|
  consChunk 288 0x800000000000000000ac794b80000000000000000000d16b800000000000000000b5c79c <|
  consChunk 288 0x8000000000000000003be0488000000000000000002a4941800000000000000000324320 <|
  consChunk 288 0x80000000000000000009a53480000000000000000020c2b58000000000000000000ba22b <|
  0x80000000000001d6260b4788800000000000000fedb20ada800000000000000190276a09

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1831` pass. -/
theorem node1831_first : firstCheck 1831 node1831 = true := by
  cega

/-- The fields `13` to `24` of the node `1831` pass. -/
theorem node1831_second : fieldsCheck 13 12 1831 node1831 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
