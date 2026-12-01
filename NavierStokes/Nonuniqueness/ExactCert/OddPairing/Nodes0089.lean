/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0077
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `712` to `719` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `712` to `719`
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

* `node0712` to `node0719`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0712_first`, `_second` to `node0719_first`, `_second`: the two tests of a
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

/-- The stored value of the node `712`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0712 : ℕ :=
  consChunk 288 0x8000000000000264be34d6a48000000000000755be5ce92f80000000000002c71ba2d0e3 <|
  consChunk 288 0x80000000000001d9a10699347ffffffffffffd9ee95d940f80000000000002248d91a05e <|
  consChunk 288 0x7fffffffffffff0cbd4b4e407fffffffffffff9d8be6dd108000000000000149d20226f9 <|
  consChunk 288 0x7fffffffffffffc0ba346df38000000000000114b28a31f3800000000000018430871488 <|
  consChunk 288 0x7ffffffffffffeaf6db4195b7fffffffffffffe670fefaf880000000000000348caab643 <|
  consChunk 288 0x800000000000008fa4bffc307fffffffffffffaac95e42ef7fffffffffffffc9e6608a33 <|
  consChunk 288 0x80000000000000324463eb1b7fffffffffffffb7d87bc6917fffffffffffffb617590544 <|
  consChunk 288 0x8000000000000061dfc0a99c8000000000000098a9718df97fffffffffffff3e28a8a3e1 <|
  consChunk 288 0x8000000000d72f177affbec88000000003afbf22f2f05e22800000000000006a5ea3ec91 <|
  consChunk 288 0x80000000003e241cda038a4a800000000105690d39a854678000000000401bc9bbdd7910 <|
  consChunk 288 0x800000000010380746993cf8800000000050006c09499e3d80000000002790a7aa706201 <|
  consChunk 288 0x800000000030779597eeacb3800000000023e0d05266632180000000001010a6af788b02 <|
  consChunk 288 0x800000000001786e7a4ef48e80000000000152f8e333d05a800000000009803772e661f4 <|
  consChunk 288 0x800000000019821b6565847b8000000000044a48f4edffe480000000002ab28ad9fb8f9c <|
  consChunk 288 0x8000000000062e7489e40eee8000000000084aedeb801d628000000000098616fb9c162e <|
  consChunk 288 0x80000000000851c9a05832408000000000140e5bf2fcad19800000000001d7422f45f86d <|
  consChunk 288 0x800000000000007141ab40ae800000000004f946431c6a3c80000000000fce1a88ca96a6 <|
  0x8000000000012f02b353f0d680000000000090b000e8fb0080000000000000009f2aafdf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `712` pass. -/
theorem node0712_first : firstCheck 712 node0712 = true := by
  cega

/-- The fields `13` to `24` of the node `712` pass. -/
theorem node0712_second : fieldsCheck 13 12 712 node0712 = true := by
  cega

/-- The stored value of the node `713`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0713 : ℕ :=
  consChunk 288 0x8000000000000267850f2300800000000000077d44f331a080000000000002be0e013ab2 <|
  consChunk 288 0x80000000000001d89c59c65d7ffffffffffffd8ddcd4ddfa8000000000000224146ebf8c <|
  consChunk 288 0x7ffffffffffffeff9a3c2f527fffffffffffff9ffa3d42b4800000000000014c5ec69004 <|
  consChunk 288 0x7fffffffffffffc3cc04ad58800000000000011a9f24ffbf800000000000018198f180d7 <|
  consChunk 288 0x7ffffffffffffeaedb2f12337fffffffffffffe5ca1b0b89800000000000003f6e299e3f <|
  consChunk 288 0x80000000000000959d75cd9f7fffffffffffffa53e5833b97fffffffffffffccfa558944 <|
  consChunk 288 0x80000000000000376c87b0d37fffffffffffffc0cfd422ac7fffffffffffffb432247fc9 <|
  consChunk 288 0x80000000000000678e7fd94c80000000000000950b30b0477fffffffffffff3d57c9a773 <|
  consChunk 288 0x8000000000d9e7dc7811daff8000000003b09170213858f18000000000000070710b92a9 <|
  consChunk 288 0x8000000000408640164cb6538000000001056348d7459cd780000000003e682ad13fb8bd <|
  consChunk 288 0x8000000000100326322d85ae800000000050ad26af442e75800000000025e9e6025f24b2 <|
  consChunk 288 0x8000000000318edb2fdc63238000000000225b00bb4c044d800000000011364eda0ed06b <|
  consChunk 288 0x8000000000017a8a26d1b9a18000000000015dfb597967328000000000097f273642c172 <|
  consChunk 288 0x80000000001a25d7faf5c021800000000004458dc9613c8b800000000029e87010ecbc7c <|
  consChunk 288 0x8000000000059c61d5ca87078000000000085a556fbcb4f180000000000a20f30412fde8 <|
  consChunk 288 0x800000000007c9955c3c8f8d800000000013dd92e6d95921800000000002029bc83855d0 <|
  consChunk 288 0x800000000000007422c856ac8000000000055258b5ba7edc80000000001061bb9b5dc4aa <|
  0x8000000000012f6596e23ff680000000000090c3c3dae24e8000000000000000a19cce01

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `713` pass. -/
theorem node0713_first : firstCheck 713 node0713 = true := by
  cega

/-- The fields `13` to `24` of the node `713` pass. -/
theorem node0713_second : fieldsCheck 13 12 713 node0713 = true := by
  cega

/-- The stored value of the node `714`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0714 : ℕ :=
  consChunk 288 0x800000000000026a5143adcb80000000000007a5b02e41c180000000000002b46f3800dd <|
  consChunk 288 0x80000000000001d77986a6e17ffffffffffffd7c909f9a9480000000000002235e80eae1 <|
  consChunk 288 0x7ffffffffffffef254e0556c7fffffffffffffa291f51b91800000000000014eb6a5bc6d <|
  consChunk 288 0x7fffffffffffffc7178853ff80000000000001205b7d55f7800000000000017ec03e0af9 <|
  consChunk 288 0x7ffffffffffffeaea13b31e17fffffffffffffe516576aaa800000000000004a71e0cf27 <|
  consChunk 288 0x800000000000009b62d1a5a37fffffffffffff9fb8a965e27fffffffffffffd0315b7a46 <|
  consChunk 288 0x800000000000003c7fd6fc777fffffffffffffca1ae416917fffffffffffffb248b8352d <|
  consChunk 288 0x800000000000006d14bd045280000000000000911cd5e5bf7fffffffffffff3ce40d5071 <|
  consChunk 288 0x8000000000dca5c6fdb734848000000003b173c490daee9780000000000000765a7824c1 <|
  consChunk 288 0x800000000042f1e92c18f3c78000000001055575f9b235aa80000000003cb89e6058179d <|
  consChunk 288 0x80000000000fcc955fe777688000000000514cccd2cda35c80000000002448adc6e803d9 <|
  consChunk 288 0x8000000000329adf63c4d573800000000020d53d0d3738fb8000000000126a34893cfa5b <|
  consChunk 288 0x8000000000017c988a5ec16580000000000179f7514d504b8000000000097e59ecc0b6be <|
  consChunk 288 0x80000000001acbb2efae22718000000000044365e7b3fe3c8000000000290d8d1a73cb81 <|
  consChunk 288 0x8000000000051886a2a53a3d80000000000869d7c987ab7d80000000000ab8d46dddab70 <|
  consChunk 288 0x80000000000740b37ec544f3800000000013a16af0e8eb5f8000000000023018b1a0291c <|
  consChunk 288 0x800000000000007718f09d9a800000000005aa7e0765583a800000000010f2c6715bd666 <|
  0x8000000000012fc8d656e90480000000000090d86f6a2c268000000000000000a41332cd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `714` pass. -/
theorem node0714_first : firstCheck 714 node0714 = true := by
  cega

/-- The fields `13` to `24` of the node `714` pass. -/
theorem node0714_second : fieldsCheck 13 12 714 node0714 = true := by
  cega

/-- The stored value of the node `715`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0715 : ℕ :=
  consChunk 288 0x800000000000026d2431d73080000000000007cf06e6171780000000000002aa38b688ab <|
  consChunk 288 0x80000000000001d639863c337ffffffffffffd6b0386a961800000000000022268a142ef <|
  consChunk 288 0x7ffffffffffffee4ee0433c87fffffffffffffa554502bdd8000000000000150d6e289d4 <|
  consChunk 288 0x7fffffffffffffca9d6be6408000000000000125e448ce91800000000000017ba719b623 <|
  consChunk 288 0x7ffffffffffffeaec0fb1b517fffffffffffffe45545193f800000000000005595ac1652 <|
  consChunk 288 0x80000000000000a0f11069ea7fffffffffffff9a3b6adc3b7fffffffffffffd38a7017ff <|
  consChunk 288 0x80000000000000417b7b1e337fffffffffffffd3b740a6277fffffffffffffb05b2f2977 <|
  consChunk 288 0x80000000000000726d0aecd9800000000000008cdf955bdd7fffffffffffff3ccf82c119 <|
  consChunk 288 0x8000000000df6961836301b18000000003b2655e57d3aa02800000000000007c16b136b3 <|
  consChunk 288 0x80000000004567067c32c6d98000000001053f1e505621fd80000000003b0d7eb438c165 <|
  consChunk 288 0x80000000000f94638d6f7d9b800000000051dee793784fb9800000000022adb1cd857aab <|
  consChunk 288 0x8000000000339abdd6b9b84e80000000001f50a919e09d61800000000013abd660df7db4 <|
  consChunk 288 0x8000000000017e98efccd854800000000001a698f33e3e8f8000000000097e20dc678477 <|
  consChunk 288 0x80000000001b732cdf45377f80000000000443ff38dbce0580000000002822a7e0847f9d <|
  consChunk 288 0x800000000004a3d909495fbd800000000008797642ac3b3180000000000b4cd374a687c7 <|
  consChunk 288 0x800000000006b80ff75b05b28000000000135a429d0826ff8000000000025f452c6df05d <|
  consChunk 288 0x800000000000007a24ca9d1780000000000600dee628eb1f8000000000118034830e5774 <|
  0x800000000001302c71875e9780000000000090edd005a8738000000000000000a68de97e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `715` pass. -/
theorem node0715_first : firstCheck 715 node0715 = true := by
  cega

/-- The fields `13` to `24` of the node `715` pass. -/
theorem node0715_second : fieldsCheck 13 12 715 node0715 = true := by
  cega

/-- The stored value of the node `716`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0716 : ℕ :=
  consChunk 288 0x8000000000000270007019e780000000000007f951427bcc800000000000029f6288dacc <|
  consChunk 288 0x80000000000001d4de495ade7ffffffffffffd59335aa3e280000000000002212e8d8435 <|
  consChunk 288 0x7ffffffffffffed765be62517fffffffffffffa842de26cb8000000000000152bbe9197c <|
  consChunk 288 0x7fffffffffffffce5ea3e6dc800000000000012b35ae4d8580000000000001784ef44f99 <|
  consChunk 288 0x7ffffffffffffeaf3b0f9db77fffffffffffffe386787fc28000000000000060d7c5cf4f <|
  consChunk 288 0x80000000000000a6442ab5fb7fffffffffffff94ca02d70a7fffffffffffffd7044d447f <|
  consChunk 288 0x80000000000000465cc53a257fffffffffffffdda2891e687fffffffffffffae69a84737 <|
  consChunk 288 0x800000000000007791e2acaf80000000000000885501adbc7fffffffffffff3d1be306da <|
  consChunk 288 0x8000000000e2338ef0dee2958000000003b364c965f1f51f8000000000000081a16a84ce <|
  consChunk 288 0x800000000047e5b074376ec38000000001051f766a86353a800000000039674d86efb28d <|
  consChunk 288 0x80000000000f5a9d9fd7b89280000000005262ddbb61e28980000000002119bbd1af70c4 <|
  consChunk 288 0x8000000000348d8816f9901b80000000001dce78b4690e07800000000014fabaa6cd0ca1 <|
  consChunk 288 0x800000000001808ab55393f5800000000001e3811655a6448000000000097ecb35b62ab4 <|
  consChunk 288 0x80000000001c1bbd84bdaade8000000000044784b0c7caae80000000002728a10c67e391 <|
  consChunk 288 0x8000000000043f380859c7c58000000000088931c3a3843e80000000000bdc0c2b080501 <|
  consChunk 288 0x8000000000063096b2dabf2d800000000013089109cb30dd8000000000028faec6ba0e64 <|
  consChunk 288 0x800000000000007d47020cb380000000000654a7b84ea7ea80000000001208fd66ccbef7 <|
  0x800000000001309068f58f428000000000009103a35ee0518000000000000000a90d0f88

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `716` pass. -/
theorem node0716_first : firstCheck 716 node0716 = true := by
  cega

/-- The fields `13` to `24` of the node `716` pass. -/
theorem node0716_second : fieldsCheck 13 12 716 node0716 = true := by
  cega

/-- The stored value of the node `717`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0717 : ℕ :=
  consChunk 288 0x8000000000000272e97277e680000000000008249860ed9e8000000000000293e3ab7de7 <|
  consChunk 288 0x80000000000001d36a71b4887ffffffffffffd471d3efb7a800000000000021fab38b933 <|
  consChunk 288 0x7ffffffffffffec9bbaabd687fffffffffffffab5f65af018000000000000154618e3b3a <|
  consChunk 288 0x7fffffffffffffd25c50b90980000000000001304b7004ee8000000000000174b9cbe1d6 <|
  consChunk 288 0x7ffffffffffffeb00fb4ac9e7fffffffffffffe2a9885dc4800000000000006c36a2785e <|
  consChunk 288 0x80000000000000ab57eeb5f27fffffffffffff8f681378d87fffffffffffffda9d773622 <|
  consChunk 288 0x800000000000004b2123abc57fffffffffffffe7da51a7657fffffffffffffac74457801 <|
  consChunk 288 0x800000000000007c7dad885780000000000000837eff62f07fffffffffffff3dca98f2ea <|
  consChunk 288 0x8000000000e50560b54dda1a8000000003b4703c7c5fb65f8000000000000086f651632f <|
  consChunk 288 0x80000000004a6e190f030d54800000000104f589927d1e89800000000037c69a7aa25a92 <|
  consChunk 288 0x80000000000f1f5088bc1166800000000052d8069b65360480000000001f8d9ce7a30006 <|
  consChunk 288 0x800000000035724decd2fddd80000000001c4fe460261ce0800000000016566b8df93362 <|
  consChunk 288 0x800000000001826d3eab05d38000000000023045ce5a525880000000000980a871107604 <|
  consChunk 288 0x80000000001cc4d5af24cb338000000000044e1d71f3d851800000000026206d323dc68c <|
  consChunk 288 0x800000000003eb6bca58b6d6800000000008990a8342f92480000000000c65a1ac53a076 <|
  consChunk 288 0x800000000005ab3077b2827e800000000012ace44ce6ff64800000000002c0e4e1ba2857 <|
  consChunk 288 0x80000000000000808047f7f9800000000006a50b2992abe88000000000128c19796612b5 <|
  0x80000000000130f4bddce8de80000000000091199d2987178000000000000000ab90d026

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `717` pass. -/
theorem node0717_first : firstCheck 717 node0717 = true := by
  cega

/-- The fields `13` to `24` of the node `717` pass. -/
theorem node0717_second : fieldsCheck 13 12 717 node0717 = true := by
  cega

/-- The stored value of the node `718`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0718 : ℕ :=
  consChunk 288 0x8000000000000275e2ff91548000000000000850e5cb651c8000000000000287b2910eec <|
  consChunk 288 0x80000000000001d1e0e52c677ffffffffffffd34be1d8afb800000000000021dd94657f1 <|
  consChunk 288 0x7ffffffffffffebbef451c387fffffffffffffaeabc144268000000000000155c3700ec8 <|
  consChunk 288 0x7fffffffffffffd6979412598000000000000135212be1088000000000000170e9dcebf9 <|
  consChunk 288 0x7ffffffffffffeb13eee81ed7fffffffffffffe1be0c438b8000000000000077b0b9b6f8 <|
  consChunk 288 0x80000000000000b028263a317fffffffffffff8a19602a997fffffffffffffde54524ae7 <|
  consChunk 288 0x800000000000004fc610e60e7ffffffffffffff25c031d027fffffffffffffaa7b2a65a7 <|
  consChunk 288 0x80000000000000812ad1d4ff800000000000007e5fb1b9a67fffffffffffff3edccf4597 <|
  consChunk 288 0x8000000000e7dfe2686bccb48000000003b586082cc8fbdb800000000000008c111f53ae <|
  consChunk 288 0x80000000004d007491977faf800000000104c06e5b9bf11d8000000000362be769d3bd34 <|
  consChunk 288 0x80000000000ee28b3aae8d8f8000000000533dc16214b52c80000000001e0a1d2dac8572 <|
  consChunk 288 0x8000000000364827edc731b880000000001ad61d94501fd0800000000017be7024a40c28 <|
  consChunk 288 0x800000000001843feec1624c8000000000028c716bcf0a6d800000000009840afcf55e2f <|
  consChunk 288 0x80000000001d6de19810d68d80000000000457ec1ac57a5c8000000000250b0d42b9bfa6 <|
  consChunk 288 0x800000000003a92585a5b974800000000008a8ffe0c8a76580000000000ce8c2308e3c2d <|
  consChunk 288 0x80000000000528bfe133eaee80000000001247df78e08db6800000000002f278bb42df73 <|
  consChunk 288 0x8000000000000083d152e2e3800000000006f144f2255d038000000000130884befe58c8 <|
  0x8000000000013159721bb5a5800000000000912f872e56c68000000000000000ae75e96f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `718` pass. -/
theorem node0718_first : firstCheck 718 node0718 = true := by
  cega

/-- The fields `13` to `24` of the node `718` pass. -/
theorem node0718_second : fieldsCheck 13 12 718 node0718 = true := by
  cega

/-- The stored value of the node `719`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0719 : ℕ :=
  consChunk 288 0x8000000000000278f0910429800000000000087e42dc618e800000000000027ac5bdcef9 <|
  consChunk 288 0x80000000000001d04451f76d7ffffffffffffd22132ae142800000000000021bb3965cd3 <|
  consChunk 288 0x7ffffffffffffeae0050f33f7fffffffffffffb229b757a18000000000000156dd640371 <|
  consChunk 288 0x7fffffffffffffdb11609bf58000000000000139b2a5489a800000000000016ce147fd0f <|
  consChunk 288 0x7ffffffffffffeb2c8bd50007fffffffffffffe0c39af0b2800000000000008344483e7c <|
  consChunk 288 0x80000000000000b4b0c19cf27fffffffffffff84e1af13577fffffffffffffe2273bfc15 <|
  consChunk 288 0x800000000000005448ffbd6a7ffffffffffffffd24b6d2d57fffffffffffffa87e7b2d7b <|
  consChunk 288 0x800000000000008593c119bb8000000000000078f964c0007fffffffffffff405381ace6 <|
  consChunk 288 0x8000000000eac3e65ea36b0b8000000003b6a4ff7106e1c98000000000000090edaea485 <|
  consChunk 288 0x80000000004f9ce093377a228000000001047f783d5e7e398000000000349790a35823c1 <|
  consChunk 288 0x80000000000ea46039adefbd800000000053938bc206395480000000001c8fee63e0e8b6 <|
  consChunk 288 0x8000000000370e42176761cc80000000001962451f35a8df80000000001932437ce1a23b <|
  consChunk 288 0x80000000000186022a5a3d1d800000000002f7803dd4f348800000000009894a89cf1cc3 <|
  consChunk 288 0x80000000001e164b32093d25800000000004650e58f71fef800000000023e987d6451148 <|
  consChunk 288 0x80000000000378fea0d62f33800000000008b91070212d8880000000000d64ab5894baaa <|
  consChunk 288 0x800000000004aa1ecf21aa94800000000011da3899f29a8180000000000323fd2c95f4bb <|
  consChunk 288 0x80000000000000873adeeebb800000000007389c97b962278000000000137d41d4ff78f4 <|
  0x80000000000131be87e76c2d80000000000091453d0108028000000000000000b16cf538

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `719` pass. -/
theorem node0719_first : firstCheck 719 node0719 = true := by
  cega

/-- The fields `13` to `24` of the node `719` pass. -/
theorem node0719_second : fieldsCheck 13 12 719 node0719 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
