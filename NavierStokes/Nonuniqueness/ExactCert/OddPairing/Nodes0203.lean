/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0191
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1624` to `1631` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1624` to `1631`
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

* `node1624` to `node1631`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1624_first`, `_second` to `node1631_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1624`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1624 : ℕ :=
  consChunk 288 0x8000000000000000095353db8000000000000000323e7a187fffffffffffffffd33d4fcf <|
  consChunk 288 0x80000000000000000799b7777ffffffffffffffff5af23347ffffffffffffffff1d91127 <|
  consChunk 288 0x7ffffffffffffffffb915fd38000000000000000040e41ad7ffffffffffffffffa0194b3 <|
  consChunk 288 0x8000000000000000021c47287ffffffffffffffffdb588288000000000000000043c418a <|
  consChunk 288 0x7ffffffffffffffffe400ea77ffffffffffffffffe6bde198000000000000000021eddd3 <|
  consChunk 288 0x7fffffffffffffffff711c31800000000000000001e92e847ffffffffffffffffff4ff4b <|
  consChunk 288 0x7fffffffffffffffffcc003b8000000000000000012dc1967fffffffffffffffff09cffe <|
  consChunk 288 0x7fffffffffffffffff27f7807fffffffffffffffffc9345a7ffffffffffffffffec97e32 <|
  consChunk 288 0x80000000000000001bb1e67980000000000000001872f79a7ffffffffffffffffff10458 <|
  consChunk 288 0x8000000000000000133be7d4800000000000000015bed47380000000000000001aa458db <|
  consChunk 288 0x8000000000000000019a267680000000000000000e586ffa8000000000000000115946fe <|
  consChunk 288 0x800000000000000006331ba680000000000000000925b9fc80000000000000000b62bf4a <|
  consChunk 288 0x8000000000000000000283e2800000000000000004859d0280000000000000000253f003 <|
  consChunk 288 0x800000000000000000f45506800000000000000000a86b3b8000000000000000034760d9 <|
  consChunk 288 0x8000000000000000019bf35d80000000000000000001c30f800000000000000001d07a47 <|
  consChunk 288 0x800000000000000000905f3a8000000000000000006de6f0800000000000000000825738 <|
  consChunk 288 0x8000000000000000052cb3248000000000000000005705238000000000000000001bce2b <|
  0x80000000000001f22f87f14d80000000000000afab47077f8000000000000001a61789c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1624` pass. -/
theorem node1624_first : firstCheck 1624 node1624 = true := by
  cega

/-- The fields `13` to `24` of the node `1624` pass. -/
theorem node1624_second : fieldsCheck 13 12 1624 node1624 = true := by
  cega

/-- The stored value of the node `1625`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1625 : ℕ :=
  consChunk 288 0x800000000000000008ff183d80000000000000003131d8d97fffffffffffffffd42e8d90 <|
  consChunk 288 0x8000000000000000075611e37ffffffffffffffff600da6c7ffffffffffffffff23ebc69 <|
  consChunk 288 0x7ffffffffffffffffbc13ffc800000000000000003f1862f7ffffffffffffffffa3a3644 <|
  consChunk 288 0x800000000000000002064fa27ffffffffffffffffdd3b999800000000000000004109578 <|
  consChunk 288 0x7ffffffffffffffffe5670697ffffffffffffffffe7247c6800000000000000002045237 <|
  consChunk 288 0x7fffffffffffffffff7e9cf6800000000000000001d8a3857ffffffffffffffffffbdfbf <|
  consChunk 288 0x7fffffffffffffffffc702e58000000000000000011e879f7fffffffffffffffff0d90ca <|
  consChunk 288 0x7fffffffffffffffff2e4e0a7fffffffffffffffffc43cfa7ffffffffffffffffed450f1 <|
  consChunk 288 0x800000000000000014e6875f800000000000000013d0a42e7ffffffffffffffffff62527 <|
  consChunk 288 0x80000000000000000b21357b80000000000000000dc23df3800000000000000012c51a0c <|
  consChunk 288 0x800000000000000000b7165c8000000000000000071d23db8000000000000000091bf500 <|
  consChunk 288 0x8000000000000000026317ce8000000000000000039108e6800000000000000004b57886 <|
  consChunk 288 0x800000000000000000112bb4800000000000000001a438a0800000000000000000cd628f <|
  consChunk 288 0x8000000000000000008cac4180000000000000000019d00f8000000000000000013de024 <|
  consChunk 288 0x800000000000000000a82405800000000000000000171a94800000000000000000794620 <|
  consChunk 288 0x8000000000000000001d83e380000000000000000057016580000000000000000010cd38 <|
  consChunk 288 0x800000000000000005157aa88000000000000000000b29a3800000000000000000310bf2 <|
  0x80000000000001f369de7b1080000000000000ae329e80038000000000000001a5eaf878

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1625` pass. -/
theorem node1625_first : firstCheck 1625 node1625 = true := by
  cega

/-- The fields `13` to `24` of the node `1625` pass. -/
theorem node1625_second : fieldsCheck 13 12 1625 node1625 = true := by
  cega

/-- The stored value of the node `1626`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1626 : ℕ :=
  consChunk 288 0x800000000000000008a944238000000000000000302660647fffffffffffffffd51ec239 <|
  consChunk 288 0x800000000000000007112b007ffffffffffffffff653bc037ffffffffffffffff2a57a9f <|
  consChunk 288 0x7ffffffffffffffffbf248ae800000000000000003d4814a7ffffffffffffffffa740344 <|
  consChunk 288 0x800000000000000001efd9dc7ffffffffffffffffdf2cea6800000000000000003e3e424 <|
  consChunk 288 0x7ffffffffffffffffe6d77a47ffffffffffffffffe788ceb800000000000000001e9034b <|
  consChunk 288 0x7fffffffffffffffff8ca795800000000000000001c7ceb18000000000000000000314ef <|
  consChunk 288 0x7fffffffffffffffffc1b5f78000000000000000010eda817fffffffffffffffff113a1e <|
  consChunk 288 0x7fffffffffffffffff34ba367fffffffffffffffffbef39a7ffffffffffffffffedf57e6 <|
  consChunk 288 0x800000000000000043cff45b80000000000000003f3ca1137ffffffffffffffffffb85db <|
  consChunk 288 0x800000000000000022aaa3d280000000000000002c39a6f980000000000000003cbe32fb <|
  consChunk 288 0x8000000000000000025a42f78000000000000000145d7f9080000000000000001c00d0f3 <|
  consChunk 288 0x800000000000000006ea3f8480000000000000000b1685db80000000000000000f5da7cc <|
  consChunk 288 0x800000000000000000360aad800000000000000004c2359f800000000000000002808130 <|
  consChunk 288 0x800000000000000001be9dd08000000000000000004b8a79800000000000000003a276f4 <|
  consChunk 288 0x800000000000000001cd385c8000000000000000004a2f008000000000000000016b9f69 <|
  consChunk 288 0x80000000000000000041530680000000000000000119ea3d800000000000000000310ad4 <|
  consChunk 288 0x800000000000000004fe9fdb800000000000000000244d578000000000000000009bd86b <|
  0x80000000000001f47d69d97780000000000000acb5e53ab28000000000000001a5ce4e0d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1626` pass. -/
theorem node1626_first : firstCheck 1626 node1626 = true := by
  cega

/-- The fields `13` to `24` of the node `1626` pass. -/
theorem node1626_second : fieldsCheck 13 12 1626 node1626 = true := by
  cega

/-- The stored value of the node `1627`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1627 : ℕ :=
  consChunk 288 0x8000000000000000085bc11480000000000000002f26243e7fffffffffffffffd60486f7 <|
  consChunk 288 0x800000000000000006d2dcfa7ffffffffffffffff69f7da47ffffffffffffffff3045d42 <|
  consChunk 288 0x7ffffffffffffffffc1def30800000000000000003b9a9847ffffffffffffffffaa803f7 <|
  consChunk 288 0x800000000000000001dbd1137ffffffffffffffffe0e1dbe800000000000000003bbf3fd <|
  consChunk 288 0x7ffffffffffffffffe81bd557ffffffffffffffffe7ed606800000000000000001d0eea3 <|
  consChunk 288 0x7fffffffffffffffff98a917800000000000000001b88d34800000000000000000090f77 <|
  consChunk 288 0x7fffffffffffffffffbd7a39800000000000000001010ea87fffffffffffffffff14ed96 <|
  consChunk 288 0x7fffffffffffffffff3aa2b67fffffffffffffffffbabb677ffffffffffffffffee950c3 <|
  consChunk 288 0x8000000000000000818d9f12800000000000000076ba05aa80000000000000000000033b <|
  consChunk 288 0x8000000000000000463af65e800000000000000057d8248b800000000000000075bfd2c6 <|
  consChunk 288 0x80000000000000000529134980000000000000002afb044180000000000000003a42e5bd <|
  consChunk 288 0x80000000000000000ffabb6e8000000000000000196d7df7800000000000000022805c6a <|
  consChunk 288 0x80000000000000000052c49680000000000000000b40d9fb800000000000000006018495 <|
  consChunk 288 0x8000000000000000038ba05a800000000000000001136ea980000000000000000872d2f4 <|
  consChunk 288 0x800000000000000004142c9f80000000000000000070ed7d800000000000000003dbba69 <|
  consChunk 288 0x800000000000000000dcc01d80000000000000000215180b800000000000000000c7abbb <|
  consChunk 288 0x800000000000000004e821628000000000000000008d5feb80000000000000000103bfc0 <|
  0x8000000000000201a68c8c9580000000000000ab326c728c8000000000000001a5c886f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1627` pass. -/
theorem node1627_first : firstCheck 1627 node1627 = true := by
  cega

/-- The fields `13` to `24` of the node `1627` pass. -/
theorem node1627_second : fieldsCheck 13 12 1627 node1627 = true := by
  cega

/-- The stored value of the node `1628`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1628 : ℕ :=
  consChunk 288 0x8000000000000000081ea26080000000000000002e395d177fffffffffffffffd6d83598 <|
  consChunk 288 0x800000000000000006a18dc57ffffffffffffffff6dd5df67ffffffffffffffff3541b7f <|
  consChunk 288 0x7ffffffffffffffffc3edff2800000000000000003a3012b7ffffffffffffffffad08ac3 <|
  consChunk 288 0x800000000000000001cc94df7ffffffffffffffffe21daf58000000000000000039d79d7 <|
  consChunk 288 0x7ffffffffffffffffe907c0a7ffffffffffffffffe8543e6800000000000000001bf54d5 <|
  consChunk 288 0x7fffffffffffffffffa088fa800000000000000001ac63c28000000000000000000c8b0a <|
  consChunk 288 0x7fffffffffffffffffbb6e34800000000000000000f70a307fffffffffffffffff18c64a <|
  consChunk 288 0x7fffffffffffffffff3f8a347fffffffffffffffffb8b53c7ffffffffffffffffef134c8 <|
  consChunk 288 0x80000000000000009b2614a580000000000000008c7723c680000000000000000002b03f <|
  consChunk 288 0x8000000000000000586854e080000000000000006c941f1f80000000000000008eb5918a <|
  consChunk 288 0x800000000000000006d2792e80000000000000003838c0b180000000000000004ad94043 <|
  consChunk 288 0x8000000000000000161237c7800000000000000022b8d4da80000000000000002e4e3fd3 <|
  consChunk 288 0x8000000000000000004fb03f80000000000000000fbecf338000000000000000086a4365 <|
  consChunk 288 0x800000000000000004769d7a800000000000000001cbf5bb80000000000000000bb23a0d <|
  consChunk 288 0x80000000000000000599aefd8000000000000000006b72d7800000000000000005c4da18 <|
  consChunk 288 0x8000000000000000016ebb6880000000000000000279293780000000000000000157f906 <|
  consChunk 288 0x800000000000000004d1fde7800000000000000000ef87b7800000000000000001130106 <|
  0x800000000000021e1e6da73c80000000000000a9a833c21e8000000000000001a5da32c6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1628` pass. -/
theorem node1628_first : firstCheck 1628 node1628 = true := by
  cega

/-- The fields `13` to `24` of the node `1628` pass. -/
theorem node1628_second : fieldsCheck 13 12 1628 node1628 = true := by
  cega

/-- The stored value of the node `1629`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1629 : ℕ :=
  consChunk 288 0x800000000000000007f66d0180000000000000002d64a65d7fffffffffffffffd7958b5b <|
  consChunk 288 0x80000000000000000680d2637ffffffffffffffff70994ee7ffffffffffffffff3909f99 <|
  consChunk 288 0x7ffffffffffffffffc5220b680000000000000000391a8be7ffffffffffffffffaea699d <|
  consChunk 288 0x800000000000000001c377ee7ffffffffffffffffe2be6ca8000000000000000038b1886 <|
  consChunk 288 0x7ffffffffffffffffe9826d67ffffffffffffffffe8be8c8800000000000000001b60858 <|
  consChunk 288 0x7fffffffffffffffffa31b48800000000000000001a42bd38000000000000000000cd35f <|
  consChunk 288 0x7fffffffffffffffffbc3152800000000000000000f1dd737fffffffffffffffff1cd31a <|
  consChunk 288 0x7fffffffffffffffff432a0e7fffffffffffffffffb982387ffffffffffffffffef670b4 <|
  consChunk 288 0x80000000000000007b7e107d80000000000000006e85bd22800000000000000000030877 <|
  consChunk 288 0x80000000000000004a38c4fb80000000000000005955cfb88000000000000000730a8aa4 <|
  consChunk 288 0x800000000000000005f77d008000000000000000312f079b8000000000000000401934a8 <|
  consChunk 288 0x8000000000000000142ba9ba80000000000000001f4f4fe68000000000000000290b4276 <|
  consChunk 288 0x8000000000000000002f437980000000000000000e886d78800000000000000007be45c3 <|
  consChunk 288 0x800000000000000003bde95c800000000000000001dcedfa80000000000000000ab388ca <|
  consChunk 288 0x8000000000000000051ce5998000000000000000003e35a180000000000000000593bd74 <|
  consChunk 288 0x8000000000000000017eda2c800000000000000001f39b808000000000000000016ae8ea <|
  consChunk 288 0x800000000000000004bc3415800000000000000000f9d244800000000000000000bd0f98 <|
  0x80000000000002242cc1270480000000000000a81bd01e948000000000000001a5f86edc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1629` pass. -/
theorem node1629_first : firstCheck 1629 node1629 = true := by
  cega

/-- The fields `13` to `24` of the node `1629` pass. -/
theorem node1629_second : fieldsCheck 13 12 1629 node1629 = true := by
  cega

/-- The stored value of the node `1630`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1630 : ℕ :=
  consChunk 288 0x800000000000000007e32c6780000000000000002ca80c2d7fffffffffffffffd83c8883 <|
  consChunk 288 0x80000000000000000670b4757ffffffffffffffff72418ba7ffffffffffffffff3b9dbdf <|
  consChunk 288 0x7ffffffffffffffffc57ab6680000000000000000385a42a7ffffffffffffffffaf5977d <|
  consChunk 288 0x800000000000000001c07b3e7ffffffffffffffffe2c3c7b80000000000000000384d7b5 <|
  consChunk 288 0x7ffffffffffffffffe98b9ea7ffffffffffffffffe92c4bf800000000000000001b50ec3 <|
  consChunk 288 0x7fffffffffffffffffa05d6f8000000000000000019fe77180000000000000000009e8bd <|
  consChunk 288 0x7fffffffffffffffffbfc395800000000000000000f18bba7fffffffffffffffff2113bc <|
  consChunk 288 0x7fffffffffffffffff4580b67fffffffffffffffffbd231f7ffffffffffffffffef902b3 <|
  consChunk 288 0x80000000000000003cbe10a4800000000000000035a293ba800000000000000000010ae3 <|
  consChunk 288 0x80000000000000002779f56e80000000000000002e0e00ca800000000000000039a04efc <|
  consChunk 288 0x8000000000000000034ca09f80000000000000001bc8163e800000000000000022f9f2dd <|
  consChunk 288 0x80000000000000000be290008000000000000000120c5be4800000000000000017153518 <|
  consChunk 288 0x8000000000000000000c0e6e800000000000000008a4e9bf8000000000000000048df7cd <|
  consChunk 288 0x800000000000000001fae3b480000000000000000138fb398000000000000000064df79f <|
  consChunk 288 0x80000000000000000307e1788000000000000000000e58c08000000000000000037318c1 <|
  consChunk 288 0x80000000000000000100a34c800000000000000000f2cc6e800000000000000000f14953 <|
  consChunk 288 0x800000000000000004a6c29a800000000000000000a3f3d980000000000000000048e5b0 <|
  0x80000000000001f8ea33ad9680000000000000a6a54a65c38000000000000001a5e6a7ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1630` pass. -/
theorem node1630_first : firstCheck 1630 node1630 = true := by
  cega

/-- The fields `13` to `24` of the node `1630` pass. -/
theorem node1630_second : fieldsCheck 13 12 1630 node1630 = true := by
  cega

/-- The stored value of the node `1631`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1631 : ℕ :=
  consChunk 288 0x800000000000000007e0838c80000000000000002bff1a6b7fffffffffffffffd8d15f9a <|
  consChunk 288 0x8000000000000000066dbfa47ffffffffffffffff7308fa77ffffffffffffffff3d3bc55 <|
  consChunk 288 0x7ffffffffffffffffc5262618000000000000000037ddeb27ffffffffffffffffaf5248c <|
  consChunk 288 0x800000000000000001c253b37ffffffffffffffffe24e9be800000000000000003882dbb <|
  consChunk 288 0x7ffffffffffffffffe93b4987ffffffffffffffffe99c61a800000000000000001baa78d <|
  consChunk 288 0x7fffffffffffffffff9971a58000000000000000019ec46e800000000000000000047cb8 <|
  consChunk 288 0x7fffffffffffffffffc58864800000000000000000f50f2f7fffffffffffffffff257921 <|
  consChunk 288 0x7fffffffffffffffff46d0e77fffffffffffffffffc2fb007ffffffffffffffffef97849 <|
  consChunk 288 0x800000000000000012ce49fd800000000000000010dca8f77ffffffffffffffffffd37e0 <|
  consChunk 288 0x80000000000000000d06f65e80000000000000000e97121e800000000000000011fbb71d <|
  consChunk 288 0x8000000000000000010573eb800000000000000009dca8d380000000000000000bafb527 <|
  consChunk 288 0x8000000000000000041e34e3800000000000000005f40d718000000000000000074afa98 <|
  consChunk 288 0x80000000000000000002f053800000000000000002fc36c18000000000000000017f4986 <|
  consChunk 288 0x800000000000000000a3a25680000000000000000068661a8000000000000000022aedcd <|
  consChunk 288 0x80000000000000000117adda800000000000000000032f3380000000000000000127eb38 <|
  consChunk 288 0x8000000000000000005d9af08000000000000000004b318b800000000000000000501f20 <|
  consChunk 288 0x80000000000000000491a82d8000000000000000003509aa80000000000000000016a754 <|
  0x80000000000001fd2af8994580000000000000a5476612f98000000000000001a59c87ba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1631` pass. -/
theorem node1631_first : firstCheck 1631 node1631 = true := by
  cega

/-- The fields `13` to `24` of the node `1631` pass. -/
theorem node1631_second : fieldsCheck 13 12 1631 node1631 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
