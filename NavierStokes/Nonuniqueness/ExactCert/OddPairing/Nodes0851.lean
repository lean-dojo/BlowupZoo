/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0839
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6808` to `6815` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6808` to `6815`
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

* `node6808` to `node6815`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6808_first`, `_second` to `node6815_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6808`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6808 : ℕ :=
  consChunk 288 0x7ffffffffffffef6c981552f7ffffffffffffdce2a2d660a8000000000000073f43c9340 <|
  consChunk 288 0x7fffffffffffff5b79ece06180000000000000978443393c80000000000000fd71dea549 <|
  consChunk 288 0x8000000000000060930a26c77fffffffffffffbdab5f2f2e8000000000000053144a3104 <|
  consChunk 288 0x7fffffffffffffe13a0ffb83800000000000003a3515c69b7fffffffffffffc7cdbbb9e4 <|
  consChunk 288 0x800000000000002c2520d279800000000000001b188e9e627fffffffffffffe7ac7a18fb <|
  consChunk 288 0x80000000000000042588775d7fffffffffffffe6466860a47ffffffffffffffe8ad6a027 <|
  consChunk 288 0x8000000000000006f0b6b3e97fffffffffffffe43c7f435380000000000000122cf799fc <|
  consChunk 288 0x80000000000000132271fe9d8000000000000003a0812d35800000000000000ffb8e9e7c <|
  consChunk 288 0x8000000003a2bb12ecdd900680000000005b131eba04dec280000000000000021511a728 <|
  consChunk 288 0x8000000000532adedd8a69648000000000ae272b243db04d8000000000ea14c7e89b8247 <|
  consChunk 288 0x800000000008e7c06eae24da80000000001ceb61da698740800000000046718a8149b30d <|
  consChunk 288 0x8000000000090ed6e99da1db80000000000bb1966f7be6e18000000000194df68b985bc8 <|
  consChunk 288 0x80000000000222cca41fbb7b800000000003d0bc80061430800000000001f7660073ebf3 <|
  consChunk 288 0x800000000002569f8743f8b48000000000001cf88ba584698000000000044576d1f50677 <|
  consChunk 288 0x8000000000018aa8b26c05b980000000000120503f9edb3c8000000000007efc5b921580 <|
  consChunk 288 0x8000000000000a4ca791a1ca80000000000136738d634fd18000000000001a5c8de8dec2 <|
  consChunk 288 0x800000000000000bbb4b372f8000000000000d20775fa74e800000000000d066559479fb <|
  0x8000000000010943e6d39e478000000000007f50c3522e5e80000000000000003a597f0f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6808` pass. -/
theorem node6808_first : firstCheck 6808 node6808 = true := by
  cega

/-- The fields `13` to `24` of the node `6808` pass. -/
theorem node6808_second : fieldsCheck 13 12 6808 node6808 = true := by
  cega

/-- The stored value of the node `6809`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6809 : ℕ :=
  consChunk 288 0x7ffffffffffffef3b2eaf13c7ffffffffffffdc6c83f7e398000000000000075464eec95 <|
  consChunk 288 0x7fffffffffffff594b195a2b800000000000009941504b268000000000000100ca535c8c <|
  consChunk 288 0x8000000000000061d32ecd0f7fffffffffffffbca5541f378000000000000053f5641edd <|
  consChunk 288 0x7fffffffffffffe0bca8a27f800000000000003af3b98e037fffffffffffffc729029fe6 <|
  consChunk 288 0x800000000000002cc53d29ed800000000000001b72921e367fffffffffffffe77d5cc712 <|
  consChunk 288 0x80000000000000041d266dbb7fffffffffffffe5f8ab69367ffffffffffffffe91dce023 <|
  consChunk 288 0x800000000000000709b49c797fffffffffffffe3d2507bcb8000000000000012646a5f10 <|
  consChunk 288 0x800000000000001368e5b1db8000000000000003b1b41d7180000000000000102399cba9 <|
  consChunk 288 0x8000000003aea2cc8ae0b10580000000005c70d88f449483800000000000000225fc5c69 <|
  consChunk 288 0x8000000000543ae73a8f53588000000000b055003ab0e0ca8000000000ed0e62bb4f0e94 <|
  consChunk 288 0x8000000000090723250b0fd180000000001d4ac70ea283f38000000000475242eb85c9a7 <|
  consChunk 288 0x8000000000092b77ffdf58cc80000000000bd79a6e4a4c268000000000199e2c659c1358 <|
  consChunk 288 0x80000000000229aa9bc998be800000000003de85b74f0be0800000000001fe829aadeadb <|
  consChunk 288 0x8000000000025e3d81d790878000000000001da90ce02d1a80000000000453184d1ae8b8 <|
  consChunk 288 0x8000000000018fbdc3b8562480000000000123eda7c5c457800000000000814c82fe22c1 <|
  consChunk 288 0x8000000000000a8b940e51938000000000013aa9dca317408000000000001ac2cad381d7 <|
  consChunk 288 0x800000000000000bf3314ed88000000000000d9c45ee4775800000000000d304d08135ae <|
  0x8000000000010a3484182b7b800000000000803f58d0705580000000000000003a803813

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6809` pass. -/
theorem node6809_first : firstCheck 6809 node6809 = true := by
  cega

/-- The fields `13` to `24` of the node `6809` pass. -/
theorem node6809_second : fieldsCheck 13 12 6809 node6809 = true := by
  cega

/-- The stored value of the node `6810`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6810 : ℕ :=
  consChunk 288 0x7ffffffffffffef09392fb287ffffffffffffdbf4d08741480000000000000769be4cd04 <|
  consChunk 288 0x7fffffffffffff5714104f87800000000000009b0368892080000000000001042ef24949 <|
  consChunk 288 0x8000000000000063180b7a357fffffffffffffbb9ab9d6698000000000000054d8e0875a <|
  consChunk 288 0x7fffffffffffffe03ca70452800000000000003bb51d07c17fffffffffffffc6820d0681 <|
  consChunk 288 0x800000000000002d67ff3e82800000000000001bcdba9ac47fffffffffffffe74e04a9dd <|
  consChunk 288 0x80000000000000041469b6407fffffffffffffe5a9e052567ffffffffffffffe9986e9ff <|
  consChunk 288 0x800000000000000722cee3f77fffffffffffffe36641573380000000000000129c74d0bc <|
  consChunk 288 0x8000000000000013b06fba818000000000000003c326a65c80000000000000104c031e34 <|
  consChunk 288 0x8000000003bab72fbb7a908580000000005dd5909a9c7904800000000000000237842c1c <|
  consChunk 288 0x8000000000554fc07a50ad228000000000b28b8e84c1ccd88000000000f014905d628ef9 <|
  consChunk 288 0x800000000009270be2bfac9980000000001dac0ed4225f4080000000004836b5a5f52c6b <|
  consChunk 288 0x80000000000948a4276f8ead80000000000bfe6a52131946800000000019efd6295dc6b3 <|
  consChunk 288 0x800000000002309ec419a4f5800000000003eca6691534e380000000000205c8c962094c <|
  consChunk 288 0x8000000000026600a2157ebe8000000000001e5d7e44155480000000000460f9e36241ab <|
  consChunk 288 0x80000000000194eb6607ee998000000000012796e8e7352780000000000083afcdf3d7b7 <|
  consChunk 288 0x8000000000000acbd0b4347a8000000000013ef64718c57c8000000000001b2983537dcf <|
  consChunk 288 0x800000000000000c2c40f6b18000000000000e1c57e8b75c800000000000d5acdec1d270 <|
  0x8000000000010b26a8310baf8000000000008130736fe07380000000000000003aa712d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6810` pass. -/
theorem node6810_first : firstCheck 6810 node6810 = true := by
  cega

/-- The fields `13` to `24` of the node `6810` pass. -/
theorem node6810_second : fieldsCheck 13 12 6810 node6810 = true := by
  cega

/-- The stored value of the node `6811`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6811 : ℕ :=
  consChunk 288 0x7ffffffffffffeed6b0c915a7ffffffffffffdb7b80a66bf8000000000000077f5698374 <|
  consChunk 288 0x7fffffffffffff54d487b999800000000000009ccae4b9598000000000000107a0194104 <|
  consChunk 288 0x800000000000006461d8b3267fffffffffffffba8b7e57398000000000000055bf0d3666 <|
  consChunk 288 0x7fffffffffffffdfb9e6af6e800000000000003c795c6f4b7fffffffffffffc5d8982e92 <|
  consChunk 288 0x800000000000002e0d74d8ac800000000000001c2a0bcc1f7fffffffffffffe71e405795 <|
  consChunk 288 0x80000000000000040b725fef7fffffffffffffe559e9350d7ffffffffffffffea1e7cbf5 <|
  consChunk 288 0x80000000000000073beeaa7e7fffffffffffffe2f84d139d8000000000000012d51aa2d7 <|
  consChunk 288 0x8000000000000013f90a96418000000000000003d4d037f8800000000000001074e3e5b1 <|
  consChunk 288 0x8000000003c6f9ec6fd5385c80000000005f41a966b45648800000000000000249acc32a <|
  consChunk 288 0x80000000005669ca2d6b0afb8000000000b4cb5ddd0055988000000000f3281c54336a49 <|
  consChunk 288 0x800000000009477f2f19a18a80000000001e0f6723ee18dd8000000000491f299159ff8b <|
  consChunk 288 0x8000000000096669189c7db780000000000c261d4968e44980000000001a43168a5f030c <|
  consChunk 288 0x80000000000237a95061ea88800000000003fb276fd6852d8000000000020d3cb78b0b22 <|
  consChunk 288 0x8000000000026deca28864f88000000000001f15ad968e968000000000046f20b864ebaa <|
  consChunk 288 0x8000000000019a33099de6268000000000012b4c29f8b5928000000000008627beacb30a <|
  consChunk 288 0x8000000000000b0d3bcad707800000000001435a9ef4452f8000000000001b90530c3fee <|
  consChunk 288 0x800000000000000c668123038000000000000ea07a506829800000000000d85e7e533065 <|
  0x8000000000010c1a6a9a909d800000000000822433a124f680000000000000003ace0501

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6811` pass. -/
theorem node6811_first : firstCheck 6811 node6811 = true := by
  cega

/-- The fields `13` to `24` of the node `6811` pass. -/
theorem node6811_second : fieldsCheck 13 12 6811 node6811 = true := by
  cega

/-- The stored value of the node `6812`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6812 : ℕ :=
  consChunk 288 0x7ffffffffffffeea393468437ffffffffffffdb0091b491c800000000000007953054f78 <|
  consChunk 288 0x7fffffffffffff528c75174b800000000000009e97e0077f800000000000010b1dddf502 <|
  consChunk 288 0x8000000000000065b09aa0a07fffffffffffffb977a76b108000000000000056a805d99c <|
  consChunk 288 0x7fffffffffffffdf3459effd800000000000003d406cdc537fffffffffffffc52c8b6368 <|
  consChunk 288 0x800000000000002eb58ce088800000000000001c878b04ad7fffffffffffffe6edf951f0 <|
  consChunk 288 0x8000000000000004024f711f7fffffffffffffe508b44c917ffffffffffffffeab06de2b <|
  consChunk 288 0x800000000000000755055b747fffffffffffffe288852b4c80000000000000130e6184b3 <|
  consChunk 288 0x800000000000001442a9ad978000000000000003e6b35a0780000000000000109e4e8ee2 <|
  consChunk 288 0x8000000003d36ba3e06c76e8800000000060b53f9e34f45080000000000000025c6ef69b <|
  consChunk 288 0x800000000057891f7ef62ddc8000000000b7148c6f6e16198000000000f649483a7abce0 <|
  consChunk 288 0x800000000009687afdb7fce280000000001e74dbca4b09db80000000004a0baa84bfe11f <|
  consChunk 288 0x80000000000984c7feb81eb180000000000c4eb890b070f780000000001a97f2c02c8d2e <|
  consChunk 288 0x8000000000023ecaaa778deb8000000000040a0a8da1510d80000000000214df2fa980b7 <|
  consChunk 288 0x8000000000027602af65e3ef8000000000001fd1c579cab28000000000047d8b8bb9f33c <|
  consChunk 288 0x8000000000019f93747f2d938000000000012f0db77a7d0680000000000088b44b6a048f <|
  consChunk 288 0x8000000000000b4fea11579280000000000147d770844f808000000000001bf72c8116d6 <|
  consChunk 288 0x800000000000000ca1f8f6bf8000000000000f2873d94e5f800000000000db191dcfcc8d <|
  0x8000000000010d0fdefacbd9800000000000831ab6be3e8e80000000000000003af505f6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6812` pass. -/
theorem node6812_first : firstCheck 6812 node6812 = true := by
  cega

/-- The fields `13` to `24` of the node `6812` pass. -/
theorem node6812_second : fieldsCheck 13 12 6812 node6812 = true := by
  cega

/-- The stored value of the node `6813`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6813 : ℕ :=
  consChunk 288 0x7ffffffffffffee6fe341a537ffffffffffffda840677f46800000000000007ab49a657f <|
  consChunk 288 0x7fffffffffffff503c0f5b2480000000000000a06a34fef9800000000000010ea80ba963 <|
  consChunk 288 0x8000000000000067041f3c0b7fffffffffffffb85f5279e3800000000000005793b11679 <|
  consChunk 288 0x7fffffffffffffdeac0a5dd3800000000000003e0a1b08057fffffffffffffc47dfa3127 <|
  consChunk 288 0x800000000000002f60170732800000000000001ce63f4f0c7fffffffffffffe6bd361442 <|
  consChunk 288 0x8000000000000003f8fd75a07fffffffffffffe4b63cf4847ffffffffffffffeb4df4b94 <|
  consChunk 288 0x80000000000000076e0d8dee7fffffffffffffe217113e858000000000000013485121b1 <|
  consChunk 288 0x80000000000000148d39ceb28000000000000003f8de24698000000000000010c84d9d2d <|
  consChunk 288 0x8000000003e00bddb64f11c1800000000062302c3fd017da80000000000000026fb8c9f1 <|
  consChunk 288 0x800000000058ad94e10a82348000000000b966cafa0f7cd08000000000f977c754f7b546 <|
  consChunk 288 0x80000000000989f6a48bae0a80000000001edc5536b155f980000000004afc074ecf76d0 <|
  consChunk 288 0x800000000009a3b507b935d780000000000c782ed7ba4fa180000000001aee517dabe305 <|
  consChunk 288 0x800000000002460374bc451b800000000004194a393e639b8000000000021cad8516ca5d <|
  consChunk 288 0x8000000000027e414e32e50d80000000000020925060f8a48000000000048c32926e3b1b <|
  consChunk 288 0x800000000001a508bbd66e2380000000000132dc03a22b7e8000000000008b53d9e9600f <|
  consChunk 288 0x8000000000000b9428b6b6dd8000000000014c6bf901bcb18000000000001c5e5ceaf1c8 <|
  consChunk 288 0x800000000000000cdeafc4da8000000000000fb40a7bc69b800000000000dddb9f945dc2 <|
  0x8000000000010e070f7a1571800000000000841410eaf70c80000000000000003b1c116a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6813` pass. -/
theorem node6813_first : firstCheck 6813 node6813 = true := by
  cega

/-- The fields `13` to `24` of the node `6813` pass. -/
theorem node6813_second : fieldsCheck 13 12 6813 node6813 = true := by
  cega

/-- The stored value of the node `6814`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6814 : ℕ :=
  consChunk 288 0x7ffffffffffffee3ba7463277ffffffffffffda05e628d8c800000000000007c19d21517 <|
  consChunk 288 0x7fffffffffffff4de3c3097f80000000000000a24188dfcf80000000000001123e30a799 <|
  consChunk 288 0x80000000000000685c07f5937fffffffffffffb742afc26e800000000000005881c99ad2 <|
  consChunk 288 0x7fffffffffffffde21144692800000000000003ed6125ac07fffffffffffffc3cd1ca251 <|
  consChunk 288 0x80000000000000300cc9a2cb800000000000001d46313c5f7fffffffffffffe68c15637e <|
  consChunk 288 0x8000000000000003ef695fc37fffffffffffffe4628982d97ffffffffffffffebf625245 <|
  consChunk 288 0x80000000000000078709a1aa7fffffffffffffe1a42aae60800000000000001382f2ce1d <|
  consChunk 288 0x8000000000000014d8a2ca4380000000000000040b6844498000000000000010f2e4b2eb <|
  consChunk 288 0x8000000003ecd93a5fcbeecd800000000063b216003e8ecf8000000000000002836f9e12 <|
  consChunk 288 0x800000000059d6c53b131fab8000000000bbc170c82a470e8000000000fcb2d973076fb2 <|
  consChunk 288 0x800000000009abe42dd811c780000000001f459f08b847fc80000000004befdceb756331 <|
  consChunk 288 0x800000000009c319bf62be4b80000000000ca263b46821a480000000001b46008332e8a1 <|
  consChunk 288 0x8000000000024d5480b5840f80000000000428db0091ff6680000000000224a23dfa9248 <|
  consChunk 288 0x80000000000286a4db73587d800000000000215826c69c608000000000049b08b11e6413 <|
  consChunk 288 0x800000000001aa8ccbbfbb2280000000000136b79f2867118000000000008e038f75dd77 <|
  consChunk 288 0x8000000000000bda7313048280000000000151166737d3358000000000001cc67be9f597 <|
  consChunk 288 0x800000000000000d1cad11c080000000000010430801cd55800000000000e0a478d4eb9b <|
  0x8000000000010efffe467d3c80000000000085104e5c47ae80000000000000003b4326c8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6814` pass. -/
theorem node6814_first : firstCheck 6814 node6814 = true := by
  cega

/-- The fields `13` to `24` of the node `6814` pass. -/
theorem node6814_second : fieldsCheck 13 12 6814 node6814 = true := by
  cega

/-- The stored value of the node `6815`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6815 : ℕ :=
  consChunk 288 0x7ffffffffffffee06e812de97ffffffffffffd9863a8c6ce800000000000007d82372fe9 <|
  consChunk 288 0x7fffffffffffff4b841ad6b380000000000000a41d62ebbd8000000000000115dfb8cd54 <|
  consChunk 288 0x8000000000000069b7dcf07f7fffffffffffffb621f9c915800000000000005971f133d4 <|
  consChunk 288 0x7fffffffffffffdd939dded7800000000000003fa3eaef337fffffffffffffc31a3f2bf0 <|
  consChunk 288 0x8000000000000030bb4cb1d4800000000000001da76a69bf7fffffffffffffe65ac3f236 <|
  consChunk 288 0x8000000000000003e5770fa57fffffffffffffe40da67d527ffffffffffffffeca7bc720 <|
  consChunk 288 0x8000000000000007a0006ed47fffffffffffffe13014ab3d8000000000000013be50e9f3 <|
  consChunk 288 0x800000000000001524c9f2bc80000000000000041e6ef41880000000000000111e135c7b <|
  consChunk 288 0x8000000003f9d1d888c53ad78000000000653a8e2e6e7dc480000000000000029774296a <|
  consChunk 288 0x80000000005b042bea592b338000000000be23a36450cbf58000000000fff97f9babbd2a <|
  consChunk 288 0x800000000009ce32c6c74cd780000000001fb075066723fe80000000004ce6acaf2cbee2 <|
  consChunk 288 0x800000000009e2d9bf49fad280000000000ccd32706710fd80000000001b9ebfaec8e00c <|
  consChunk 288 0x80000000000254bebbe5e4d580000000000438ae3a448ec48000000000022cb65c452399 <|
  consChunk 288 0x8000000000028f28846dd33d80000000000022244ca1ed1f800000000004a9fddada40db <|
  consChunk 288 0x800000000001b018646231df8000000000013aa12bf0672480000000000090bfe6e08f93 <|
  consChunk 288 0x8000000000000c235e7e05a180000000000155d458c7fd308000000000001d304ab755bd <|
  consChunk 288 0x800000000000000d5bf894c880000000000010d53d5eb5f2800000000000e371e70507ca <|
  0x8000000000010ffaab9ff9ff800000000000860f7970e0a180000000000000003b6a4667

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6815` pass. -/
theorem node6815_first : firstCheck 6815 node6815 = true := by
  cega

/-- The fields `13` to `24` of the node `6815` pass. -/
theorem node6815_second : fieldsCheck 13 12 6815 node6815 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
