/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0716
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5824` to `5831` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5824` to `5831`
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

* `node5824` to `node5831`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5824_first`, `_second` to `node5831_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5824`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5824 : ℕ :=
  consChunk 288 0x8000000000000000003c084f800000000000000000a1a0c97ffffffffffffffffdf58580 <|
  consChunk 288 0x8000000000000000002513897fffffffffffffffffc923257fffffffffffffffffc453ce <|
  consChunk 288 0x7fffffffffffffffffe8e33e80000000000000000018fd4f7fffffffffffffffffe00b7e <|
  consChunk 288 0x8000000000000000000c0e537ffffffffffffffffff22626800000000000000000189d91 <|
  consChunk 288 0x7ffffffffffffffffff536127ffffffffffffffffffa01dc8000000000000000000d7f35 <|
  consChunk 288 0x7ffffffffffffffffffaadc780000000000000000009e2e77ffffffffffffffffffe2684 <|
  consChunk 288 0x800000000000000000007b9e800000000000000000078e0c7ffffffffffffffffffcaa66 <|
  consChunk 288 0x7ffffffffffffffffffc21ee8000000000000000000107fa7ffffffffffffffffff9aa3f <|
  consChunk 288 0x8000000000002da0ec7bd2c6800000000008794fc0414c717ffffffffffffffffffe55ce <|
  consChunk 288 0x8000000000000059cc88aeee80000000000000d86c59d7b880000000000002b290fb89e7 <|
  consChunk 288 0x80000000000000c0825789468000000000000000a40512e7800000000000001b39e2e813 <|
  consChunk 288 0x80000000000000039c5901d58000000000000005cd96110f8000000000000011d1202b82 <|
  consChunk 288 0x8000000000000000021ac7238000000000000000810d6f458000000000000000691789c2 <|
  consChunk 288 0x800000000000000021cc58c58000000000000000265345e980000000000000004c95f88e <|
  consChunk 288 0x80000000000000000680ebc1800000000000000076f533dd80000000000000000ac2e11c <|
  consChunk 288 0x800000000000000021819d0f8000000000000000105cbd4080000000000000009715ee27 <|
  consChunk 288 0x8000000000000000001475f7800000000000000016533a4d800000000000000028865733 <|
  0x80000000000041b67953c6f280000000000008826b0c83e8800000000000000004411ea1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5824` pass. -/
theorem node5824_first : firstCheck 5824 node5824 = true := by
  cega

/-- The fields `13` to `24` of the node `5824` pass. -/
theorem node5824_second : fieldsCheck 13 12 5824 node5824 = true := by
  cega

/-- The stored value of the node `5825`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5825 : ℕ :=
  consChunk 288 0x8000000000000000003a197e8000000000000000009c91c77ffffffffffffffffe055286 <|
  consChunk 288 0x80000000000000000023dd627fffffffffffffffffcae42d7fffffffffffffffffc63de8 <|
  consChunk 288 0x7fffffffffffffffffe9ab028000000000000000001834b37fffffffffffffffffe1159d <|
  consChunk 288 0x8000000000000000000ba78d7ffffffffffffffffff29e5b80000000000000000017ceb2 <|
  consChunk 288 0x7ffffffffffffffffff592ff7ffffffffffffffffffa306a8000000000000000000d0c31 <|
  consChunk 288 0x7ffffffffffffffffffade2a8000000000000000000990a87ffffffffffffffffffe39cc <|
  consChunk 288 0x8000000000000000000073af800000000000000000074d9c7ffffffffffffffffffcc426 <|
  consChunk 288 0x7ffffffffffffffffffc41a080000000000000000000fc597ffffffffffffffffff9df1d <|
  consChunk 288 0x8000000000002d22de2c388e800000000008621419d8dd397ffffffffffffffffffe65ed <|
  consChunk 288 0x8000000000000058d64a764a80000000000000d5f52a204480000000000002ab3fedf0a8 <|
  consChunk 288 0x80000000000000be770ce63b80000000000000009aeaf2a2800000000000001adf0ab37a <|
  consChunk 288 0x80000000000000038f0b58ce8000000000000005bc39de97800000000000001196eb5e94 <|
  consChunk 288 0x800000000000000001fde75480000000000000007ea675468000000000000000677c344d <|
  consChunk 288 0x800000000000000020eae9f0800000000000000025cd89c880000000000000004a69d922 <|
  consChunk 288 0x800000000000000005ea4e518000000000000000758df1cd80000000000000000a553c8c <|
  consChunk 288 0x8000000000000000212e66dc80000000000000000fcff13b800000000000000095570755 <|
  consChunk 288 0x80000000000000000013d6538000000000000000161a68c0800000000000000027d0c60d <|
  0x8000000000004186958d22358000000000000875d8a24c4580000000000000000436c00c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5825` pass. -/
theorem node5825_first : firstCheck 5825 node5825 = true := by
  cega

/-- The fields `13` to `24` of the node `5825` pass. -/
theorem node5825_second : fieldsCheck 13 12 5825 node5825 = true := by
  cega

/-- The stored value of the node `5826`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5826 : ℕ :=
  consChunk 288 0x80000000000000000035b5de8000000000000000009515cc7ffffffffffffffffe171ad5 <|
  consChunk 288 0x80000000000000000020b3567fffffffffffffffffceb2037fffffffffffffffffca5d94 <|
  consChunk 288 0x7fffffffffffffffffec145f80000000000000000016d1e87fffffffffffffffffe3db5b <|
  consChunk 288 0x8000000000000000000a86af7ffffffffffffffffff4407c800000000000000000158fe0 <|
  consChunk 288 0x7ffffffffffffffffff6c9417ffffffffffffffffffa53e98000000000000000000b9a54 <|
  consChunk 288 0x7ffffffffffffffffffbb37880000000000000000008c7fa7ffffffffffffffffffeb132 <|
  consChunk 288 0x8000000000000000000013298000000000000000000678507ffffffffffffffffffcd522 <|
  consChunk 288 0x7ffffffffffffffffffc87858000000000000000000097977ffffffffffffffffffa6407 <|
  consChunk 288 0x8000000000002ca4cb8490e48000000000084b005de7b0a17ffffffffffffffffffebee2 <|
  consChunk 288 0x8000000000000057d54db07680000000000000d350c2398980000000000002a3fdaee759 <|
  consChunk 288 0x80000000000000bc73006cb5800000000000000081181ff5800000000000001a696a190b <|
  consChunk 288 0x800000000000000379dd0ec48000000000000005a2b5d74f80000000000000114b39cb5a <|
  consChunk 288 0x800000000000000001d45be2800000000000000077d724a2800000000000000063980c71 <|
  consChunk 288 0x80000000000000001ee858508000000000000000248b17e88000000000000000446f8f9c <|
  consChunk 288 0x800000000000000003ab083d8000000000000000741a2b3080000000000000000813c911 <|
  consChunk 288 0x80000000000000002070ffb580000000000000000ead23d3800000000000000092f03d78 <|
  consChunk 288 0x800000000000000000133ad3800000000000000015986d28800000000000000026d57ae0 <|
  0x8000000000004156b587f63a800000000000086950f0f18b8000000000000000042c6aae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5826` pass. -/
theorem node5826_first : firstCheck 5826 node5826 = true := by
  cega

/-- The fields `13` to `24` of the node `5826` pass. -/
theorem node5826_second : fieldsCheck 13 12 5826 node5826 = true := by
  cega

/-- The stored value of the node `5827`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5827 : ℕ :=
  consChunk 288 0x8000000000000000002f95418000000000000000008be72c7ffffffffffffffffe2a315a <|
  consChunk 288 0x8000000000000000001c26d87fffffffffffffffffd3f3237fffffffffffffffffd00d94 <|
  consChunk 288 0x7fffffffffffffffffefa6148000000000000000001502637fffffffffffffffffe7dbc9 <|
  consChunk 288 0x80000000000000000008e1fc7ffffffffffffffffff6b63e800000000000000000124bf0 <|
  consChunk 288 0x7ffffffffffffffffff899e27ffffffffffffffffffa6f30800000000000000000097366 <|
  consChunk 288 0x7ffffffffffffffffffcfe0e80000000000000000007ab687fffffffffffffffffff6fb8 <|
  consChunk 288 0x7fffffffffffffffffff739c80000000000000000005393e7ffffffffffffffffffcdfb3 <|
  consChunk 288 0x7ffffffffffffffffffce87a7ffffffffffffffffffff3677ffffffffffffffffffb21b2 <|
  consChunk 288 0x8000000000002c271d242504800000000008340f9d5923927fffffffffffffffffff4bb0 <|
  consChunk 288 0x8000000000000056e2e41a5180000000000000d0ad41a589800000000000029cea07ff30 <|
  consChunk 288 0x80000000000000ba75bb456f800000000000000069dfcbce8000000000000019f5651724 <|
  consChunk 288 0x800000000000000364ba37ac80000000000000058bd5a1e38000000000000010ff9de830 <|
  consChunk 288 0x800000000000000001bc0c56800000000000000071b03fba8000000000000000601c9b1c <|
  consChunk 288 0x80000000000000001d4685dd800000000000000023288d4c80000000000000003eac7b88 <|
  consChunk 288 0x8000000000000000019cecd8800000000000000072c18499800000000000000005dd4d13 <|
  consChunk 288 0x80000000000000001fb2b1af80000000000000000dd026428000000000000000905f2472 <|
  consChunk 288 0x80000000000000000012a36380000000000000001514be8f800000000000000025fdb0e1 <|
  0x800000000000412777ce9564800000000000085cfc4a7070800000000000000004220a72

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5827` pass. -/
theorem node5827_first : firstCheck 5827 node5827 = true := by
  cega

/-- The fields `13` to `24` of the node `5827` pass. -/
theorem node5827_second : fieldsCheck 13 12 5827 node5827 = true := by
  cega

/-- The stored value of the node `5828`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5828 : ℕ :=
  consChunk 288 0x80000000000000000028cbeb800000000000000000821ec77ffffffffffffffffe3d90ca <|
  consChunk 288 0x8000000000000000001712917fffffffffffffffffd9c0b47fffffffffffffffffd6553b <|
  consChunk 288 0x7ffffffffffffffffff3a9f9800000000000000000130a9a7fffffffffffffffffec5506 <|
  consChunk 288 0x800000000000000000070ade7ffffffffffffffffff97df88000000000000000000ea38a <|
  consChunk 288 0x7ffffffffffffffffffaa6427ffffffffffffffffffa868080000000000000000007065a <|
  consChunk 288 0x7ffffffffffffffffffe7654800000000000000000066edb8000000000000000000049ea <|
  consChunk 288 0x7ffffffffffffffffffebb5b80000000000000000003d12f7ffffffffffffffffffce75b <|
  consChunk 288 0x7ffffffffffffffffffd53b97fffffffffffffffffff36587ffffffffffffffffffbf517 <|
  consChunk 288 0x8000000000002baa4a37aa1c8000000000081d3dba3cda2d7fffffffffffffffffffecc8 <|
  consChunk 288 0x800000000000005611ac671a80000000000000ce3401e7f3800000000000029615860df6 <|
  consChunk 288 0x80000000000000b87dd9dd118000000000000000662ca05a80000000000000199c3a23ea <|
  consChunk 288 0x800000000000000357219e5d8000000000000005810bfcb58000000000000010c46991f7 <|
  consChunk 288 0x800000000000000001c518d1800000000000000070dd240280000000000000005f812aca <|
  consChunk 288 0x80000000000000001d3fbe77800000000000000022540c4f80000000000000003ce157c4 <|
  consChunk 288 0x800000000000000001727ae58000000000000000719826208000000000000000058c8fbc <|
  consChunk 288 0x80000000000000001f661ed980000000000000000ddf2bd680000000000000008e34f2c4 <|
  consChunk 288 0x800000000000000000120feb800000000000000014dd516380000000000000002590ca1e <|
  0x80000000000040f8653b99c48000000000000850bbef17af80000000000000000417aee8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5828` pass. -/
theorem node5828_first : firstCheck 5828 node5828 = true := by
  cega

/-- The fields `13` to `24` of the node `5828` pass. -/
theorem node5828_second : fieldsCheck 13 12 5828 node5828 = true := by
  cega

/-- The stored value of the node `5829`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5829 : ℕ :=
  consChunk 288 0x800000000000000000228c0380000000000000000078f44d7ffffffffffffffffe501742 <|
  consChunk 288 0x8000000000000000001268dd7fffffffffffffffffdf1ad47fffffffffffffffffdc20c1 <|
  consChunk 288 0x7ffffffffffffffffff7563d8000000000000000001136837ffffffffffffffffff07021 <|
  consChunk 288 0x800000000000000000055b767ffffffffffffffffffc07fb8000000000000000000b48cc <|
  consChunk 288 0x7ffffffffffffffffffc85837ffffffffffffffffffa9e9280000000000000000004ce35 <|
  consChunk 288 0x7fffffffffffffffffffccf8800000000000000000054bdb800000000000000000010fb4 <|
  consChunk 288 0x7ffffffffffffffffffe14d28000000000000000000287f67ffffffffffffffffffceffb <|
  consChunk 288 0x7ffffffffffffffffffdb6a47ffffffffffffffffffe8b217ffffffffffffffffffcb75d <|
  consChunk 288 0x8000000000002b2ea4c4022480000000000806882d53de2a800000000000000000007f32 <|
  consChunk 288 0x80000000000000555a307d4a80000000000000cbee0af2e2800000000000028f65e51624 <|
  consChunk 288 0x80000000000000b6881b2290800000000000000076d3c8448000000000000019615260f2 <|
  consChunk 288 0x8000000000000003526675f2800000000000000581f00aa580000000000000109c9dd060 <|
  consChunk 288 0x800000000000000001e47469800000000000000075a857db800000000000000061e0f11b <|
  consChunk 288 0x80000000000000001ebbedba80000000000000002245c75480000000000000003f898176 <|
  consChunk 288 0x8000000000000000034fc50f8000000000000000708d364f8000000000000000076c3e5e <|
  consChunk 288 0x80000000000000001fa1d35980000000000000000ebe92de80000000000000008caca93e <|
  consChunk 288 0x800000000000000000118056800000000000000015024b7d8000000000000000257d5dac <|
  0x80000000000040c929c4a5cb80000000000008447adaffda8000000000000000040d6280

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5829` pass. -/
theorem node5829_first : firstCheck 5829 node5829 = true := by
  cega

/-- The fields `13` to `24` of the node `5829` pass. -/
theorem node5829_second : fieldsCheck 13 12 5829 node5829 = true := by
  cega

/-- The stored value of the node `5830`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5830 : ℕ :=
  consChunk 288 0x8000000000000000001de2788000000000000000007179d77ffffffffffffffffe60c63a <|
  consChunk 288 0x8000000000000000000efeaf7fffffffffffffffffe320ac7fffffffffffffffffe07db9 <|
  consChunk 288 0x7ffffffffffffffffff9f99d8000000000000000000fc8e87ffffffffffffffffff37037 <|
  consChunk 288 0x8000000000000000000422e37ffffffffffffffffffdd60e80000000000000000008d83e <|
  consChunk 288 0x7ffffffffffffffffffddb817ffffffffffffffffffabb8e800000000000000000033717 <|
  consChunk 288 0x80000000000000000000bc498000000000000000000474f38000000000000000000196e9 <|
  consChunk 288 0x7ffffffffffffffffffda53d800000000000000000019cb37ffffffffffffffffffcfcfd <|
  consChunk 288 0x7ffffffffffffffffffe00e17ffffffffffffffffffe17437ffffffffffffffffffd4661 <|
  consChunk 288 0x8000000000002ab44ac2594d800000000007efee8c2d511a80000000000000000000e434 <|
  consChunk 288 0x80000000000000549d06fc3880000000000000c9c34c3c9280000000000002889dfa4d95 <|
  consChunk 288 0x80000000000000b490095eae80000000000000008c2a325c80000000000000193194e47f <|
  consChunk 288 0x80000000000000035108bd6a800000000000000583db1da280000000000000107cd701b8 <|
  consChunk 288 0x800000000000000001fcccc380000000000000007b9c510b800000000000000064cb4f60 <|
  consChunk 288 0x8000000000000000205cbc058000000000000000229a2e2c8000000000000000438ceeab <|
  consChunk 288 0x800000000000000005abdffb80000000000000006f77c329800000000000000009f4ecfc <|
  consChunk 288 0x80000000000000002006ab7380000000000000000fa4444180000000000000008b891f67 <|
  consChunk 288 0x80000000000000000010f48e800000000000000015449e868000000000000000256ba303 <|
  0x8000000000004099b3f635b8800000000000083834c109a980000000000000000403271a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5830` pass. -/
theorem node5830_first : firstCheck 5830 node5830 = true := by
  cega

/-- The fields `13` to `24` of the node `5830` pass. -/
theorem node5830_second : fieldsCheck 13 12 5830 node5830 = true := by
  cega

/-- The stored value of the node `5831`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5831 : ℕ :=
  consChunk 288 0x8000000000000000001b7e088000000000000000006c61b77ffffffffffffffffe6ef8d9 <|
  consChunk 288 0x8000000000000000000d5e747fffffffffffffffffe540147fffffffffffffffffe2ce6f <|
  consChunk 288 0x7ffffffffffffffffffb20f08000000000000000000eed3e7ffffffffffffffffff4da75 <|
  consChunk 288 0x8000000000000000000394787ffffffffffffffffffe962680000000000000000007b7ac <|
  consChunk 288 0x7ffffffffffffffffffe6c567ffffffffffffffffffae02c800000000000000000028754 <|
  consChunk 288 0x8000000000000000000116fc800000000000000000040af980000000000000000001c42f <|
  consChunk 288 0x7ffffffffffffffffffd84c38000000000000000000138747ffffffffffffffffffd1096 <|
  consChunk 288 0x7ffffffffffffffffffe27c77ffffffffffffffffffdf3177ffffffffffffffffffd8bee <|
  consChunk 288 0x8000000000002a3b3cda442b800000000007d972b061d8238000000000000000000107d4 <|
  consChunk 288 0x8000000000000053b995abb980000000000000c793d137648000000000000281858d0317 <|
  consChunk 288 0x80000000000000b29220a51c80000000000000009326734c8000000000000018f4d76cf7 <|
  consChunk 288 0x80000000000000034b96ddbf80000000000000057a206c8e800000000000001055ccc2cc <|
  consChunk 288 0x800000000000000001f675c080000000000000007d1689d9800000000000000065332658 <|
  consChunk 288 0x800000000000000020985b83800000000000000022ab1da7800000000000000044e04f1e <|
  consChunk 288 0x80000000000000000694546680000000000000006e37ada680000000000000000b0ca956 <|
  consChunk 288 0x80000000000000002008b09980000000000000000fbb7d6c80000000000000008a53cb23 <|
  consChunk 288 0x800000000000000000106c7c80000000000000001546c4b780000000000000002509326f <|
  0x8000000000004069ff22fd53800000000000082be82c02b9800000000000000003f8fd64

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5831` pass. -/
theorem node5831_first : firstCheck 5831 node5831 = true := by
  cega

/-- The fields `13` to `24` of the node `5831` pass. -/
theorem node5831_second : fieldsCheck 13 12 5831 node5831 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
