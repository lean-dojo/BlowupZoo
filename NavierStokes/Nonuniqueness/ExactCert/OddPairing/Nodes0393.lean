/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0381
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3144` to `3151` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3144` to `3151`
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

* `node3144` to `node3151`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3144_first`, `_second` to `node3151_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3144`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3144 : ℕ :=
  consChunk 288 0x8000000000121e58452f33fb80000000001e80cd3d8c57d47fffffffffec0b8a83d804ab <|
  consChunk 288 0x800000000007ca3cee0a826f7ffffffffff4d4dd7819ce4b7ffffffffff46c0264e720c3 <|
  consChunk 288 0x7ffffffffffadc9f747421a4800000000002a4c5b12396b27ffffffffff9db834dbcaac6 <|
  consChunk 288 0x8000000000016d7d3f07f2de7ffffffffffce08eeb4e785b80000000000398dd13415023 <|
  consChunk 288 0x7ffffffffffe137768897d847ffffffffffe76fed4116bf580000000000201730e834d47 <|
  consChunk 288 0x7fffffffffff65beb1fa5b13800000000001e20e49fab9ea800000000000248c6315145c <|
  consChunk 288 0x7fffffffffffbc537d2cd2a08000000000010f70f85c33867ffffffffffeffaaee9299b3 <|
  consChunk 288 0x7fffffffffff3e7b9ae803de7fffffffffffd4d3a816db507ffffffffffea83c16cf422d <|
  consChunk 288 0x800000b4feba4d1d8c346f808000004c26f8634e18e6dc5080000000000019b0b021a4c4 <|
  consChunk 288 0x800000192b2104b2a174d5708000001b357f40189c6f2e208000004552867ea860dded30 <|
  consChunk 288 0x8000000162c3f4014661bd838000000791074bf8008409988000000cb65b430a692d3cc8 <|
  consChunk 288 0x80000001f14d2cfa717e7c7b80000002a5c149dd9d72a388800000057a091838e01594ed <|
  consChunk 288 0x800000007d6ce2f3c2fc809680000000d94d528791e1878680000000743a7aa04aa911c6 <|
  consChunk 288 0x80000000b7d4dbff2efe290980000000014b62c7235e7ad280000000baad438b463fee0f <|
  consChunk 288 0x8000000039edcb2d36b045e88000000037f1a104db09bf6780000000159ced64e4ea1a0f <|
  consChunk 288 0x80000000015647c615f3fc6e800000005b52392812f1bef38000000003c72a70f3c2d25c <|
  consChunk 288 0x8000000000001dd37e21cde88000000000aa5d4a582bb2b3800000002148d5e386a0ab81 <|
  0x80000000006c807389e88bac80000000006e69ae4257136d80000000000000051556b8af

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3144` pass. -/
theorem node3144_first : firstCheck 3144 node3144 = true := by
  cega

/-- The fields `13` to `24` of the node `3144` pass. -/
theorem node3144_second : fieldsCheck 13 12 3144 node3144 = true := by
  cega

/-- The stored value of the node `3145`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3145 : ℕ :=
  consChunk 288 0x800000000011c556255418b780000000001dd42dd9ec1b1f7fffffffffec8c44cbf960a6 <|
  consChunk 288 0x800000000007a5a7c53353697ffffffffff5119bd00a60ee7ffffffffff4a6d4ff574244 <|
  consChunk 288 0x7ffffffffffaf57005836cb1800000000002988dfda6c5a37ffffffffff9fea24575dbdb <|
  consChunk 288 0x80000000000169a8c13168507ffffffffffcf2bf80ad607180000000000385e20aafcd31 <|
  consChunk 288 0x7ffffffffffe1faef88865a77ffffffffffe7e25ee503a70800000000001f77eebef932e <|
  consChunk 288 0x7fffffffffff6785d2960b2c800000000001d9425517488a80000000000022ec8de12005 <|
  consChunk 288 0x7fffffffffffbe278bb9d044800000000001089ea759f6767fffffffffff04099399e2e3 <|
  consChunk 288 0x7fffffffffff419443f7ce4a7fffffffffffd5e5a782b1cb7ffffffffffeaf2b42c8e928 <|
  consChunk 288 0x800000b19ab8b610b3fcc1408000004a9af7a068d2324d50800000000000192f1adc9f1a <|
  consChunk 288 0x80000018b2ef18a92f7761108000001abca2e69c8f8d44ac80000044254abc3f0295fc90 <|
  consChunk 288 0x800000015da01b193748ca00800000076967b6032869cdde8000000c836affcbb5008d60 <|
  consChunk 288 0x80000001e72936416b4ea8bc80000002991ff1ba7588d3368000000563df89bf73f61a67 <|
  consChunk 288 0x800000007b7825ecd76c599880000000d5ca44ebbfc3f0ef800000007349d3a2e8cd004a <|
  consChunk 288 0x80000000b522dc16be4c040c80000000013babb3face3f9580000000b62637c5c8487266 <|
  consChunk 288 0x800000003882a99e2346525280000000371871c0b3240e1480000000157aed7f1b1774a0 <|
  consChunk 288 0x80000000014d829f077e9dff8000000059c225c4d0ca515f8000000003b153f5a723e420 <|
  consChunk 288 0x8000000000001cf73a19e0ec8000000000a61f609899f49b8000000020dfcb47919286bc <|
  0x80000000006a60bcc2a4355e80000000006c43b433750da88000000000000004fe1efa9e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3145` pass. -/
theorem node3145_first : firstCheck 3145 node3145 = true := by
  cega

/-- The fields `13` to `24` of the node `3145` pass. -/
theorem node3145_second : fieldsCheck 13 12 3145 node3145 = true := by
  cega

/-- The stored value of the node `3146`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3146 : ℕ :=
  consChunk 288 0x80000000001168dff38ac92380000000001d22eef462867b7fffffffffed0ef67fee3517 <|
  consChunk 288 0x8000000000077f82b3c962897ffffffffff5502fb9249acd7ffffffffff4e3c763112d75 <|
  consChunk 288 0x7ffffffffffb0f40e0bf0ffc8000000000028bc1caf5df137ffffffffffa22ad2138b1ad <|
  consChunk 288 0x800000000001655b0c4ad2547ffffffffffd0569fa47edef800000000003724da2c7f936 <|
  consChunk 288 0x7ffffffffffe2c238cc4cece7ffffffffffe859f52d31414800000000001ed38d2d42987 <|
  consChunk 288 0x7fffffffffff69763358105a800000000001d00c88825db5800000000000215c43c64786 <|
  consChunk 288 0x7fffffffffffbff8bef76fc080000000000101ba79c58c547fffffffffff08a10250a35d <|
  consChunk 288 0x7fffffffffff44ca894118037fffffffffffd6fd4f243e687ffffffffffeb666dbc8924b <|
  consChunk 288 0x800000ae21d6cf81b18b060080000049067a5965e7541a0080000000000018a4426fbe5f <|
  consChunk 288 0x8000001837ea72150e81f8348000001a40b23d098f5b814080000042f0470e99f1b786a0 <|
  consChunk 288 0x800000015849678e30b0ff2780000007410abbbb8830ed708000000c4eff88632fcd9472 <|
  consChunk 288 0x80000001dcc8f37bba295ac7800000028c41eee66eb9d35a800000054d05d5888b72b975 <|
  consChunk 288 0x80000000797386f880e45dbc80000000d2373c18cadaa326800000007246f028b35b2011 <|
  consChunk 288 0x80000000b254749c4a1e386b80000000012cc9867996699480000000b18fd40433a6e5b8 <|
  consChunk 288 0x800000003718964a7e5d8c32800000003638d3a9fdd6b185800000001555c5b6fe6cdda0 <|
  consChunk 288 0x800000000144e1e1f507bbf4800000005820cc796474ecce80000000039bc9f6b5a1cdb5 <|
  consChunk 288 0x8000000000001c221c3d34028000000000a19ba60d0eb28a800000002075f87594a7b081 <|
  0x8000000000683ebdf9f96d0580000000006a1b63c343ac738000000000000004e7038b20

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3146` pass. -/
theorem node3146_first : firstCheck 3146 node3146 = true := by
  cega

/-- The fields `13` to `24` of the node `3146` pass. -/
theorem node3146_second : fieldsCheck 13 12 3146 node3146 = true := by
  cega

/-- The stored value of the node `3147`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3147 : ℕ :=
  consChunk 288 0x800000000011096073d9260480000000001c6dc2953a4c9e7fffffffffed93301ae96db9 <|
  consChunk 288 0x80000000000757fb7bf8ea697ffffffffff590579d61e6a07ffffffffff52295154aafb6 <|
  consChunk 288 0x7ffffffffffb29f3ff5b0e5b8000000000027e71425ea1587ffffffffffa477fa0ddd833 <|
  consChunk 288 0x800000000001609d13ab88787ffffffffffd187b9295cc6e8000000000035e34e6098750 <|
  consChunk 288 0x7ffffffffffe38c923ada3787ffffffffffe8d61d31f1367800000000001e2ab646dec98 <|
  consChunk 288 0x7fffffffffff6b8d1a4f5584800000000001c678468d45b68000000000001fdb7be88989 <|
  consChunk 288 0x7fffffffffffc1c69873ce3d800000000000faca2e4837b57fffffffffff0d6b3494c10f <|
  consChunk 288 0x7fffffffffff481b41c2c9517fffffffffffd819053d92ad7ffffffffffebde5fb50429a <|
  consChunk 288 0x800000aa95dc362e7dd3d420800000476a747a64968ea0208000000000001810f5ecbc65 <|
  consChunk 288 0x80000017ba5081a44fb115b880000019c1e5dd6a423515f880000041b40960f2f1a8d260 <|
  consChunk 288 0x8000000152c1f28c8df8d5e0800000071804c9f326b989688000000c192f6ebd27a02002 <|
  consChunk 288 0x80000001d2323ef253f98576800000027f2d1b12223dd15e80000005358667476f7f0ad7 <|
  consChunk 288 0x80000000775fe05804739a3780000000ce9588e663674328800000007131a780a99da1c0 <|
  consChunk 288 0x80000000af6ad76082c4e13780000000011eb703b4faefd980000000acecd7a338aca09a <|
  consChunk 288 0x8000000035b03be19700761a8000000035531fc5bbd34a6480000000152d6109ec68e745 <|
  consChunk 288 0x80000000013c6c35e41cc03c80000000566f1e4893bf99558000000003868975c1cc3eb3 <|
  consChunk 288 0x8000000000001b53fb63f43480000000009cd76e452e629f80000000200b61f0089ec4cc <|
  0x8000000000661b21d2628247800000000067f169777bc9c48000000000000004d006d75c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3147` pass. -/
theorem node3147_first : firstCheck 3147 node3147 = true := by
  cega

/-- The fields `13` to `24` of the node `3147` pass. -/
theorem node3147_second : fieldsCheck 13 12 3147 node3147 = true := by
  cega

/-- The stored value of the node `3148`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3148 : ℕ :=
  consChunk 288 0x800000000010a73e9815a78380000000001bb55360b939927fffffffffee1887998ff51f <|
  consChunk 288 0x8000000000072f3e4f7212247ffffffffff5d1d481176c967ffffffffff562fc22b54252 <|
  consChunk 288 0x7ffffffffffb456c64a3142980000000000270ac0ba367277ffffffffffa6cf70c7cb9ef <|
  consChunk 288 0x8000000000015b77aac24eb67ffffffffffd2be24b1a6b0980000000000349ac0678b660 <|
  consChunk 288 0x7ffffffffffe45944f5fb15e7ffffffffffe95648d630723800000000001d7e0d40cc4a2 <|
  consChunk 288 0x7fffffffffff6dc7d1d3fa36800000000001bc909af6fc568000000000001e6a1aa7c43a <|
  consChunk 288 0x7fffffffffffc390a6404cd4800000000000f3d32618030a7fffffffffff12625483799f <|
  consChunk 288 0x7fffffffffff4b8367d70fed7fffffffffffd9374dca13767ffffffffffec59ffdfc58ba <|
  consChunk 288 0x800000a6f8a1be29bd08988080000045c7dd7a16dd3ceb40800000000000177608ff951c <|
  consChunk 288 0x800000173a60ff77082d611c8000001940796052381e291c800000407126d02bcb4b9a20 <|
  consChunk 288 0x800000014d0c17b9a1e12a3f80000006ee6ac9ddf56062888000000be212ca45ab785daa <|
  consChunk 288 0x80000001c76b1bdae237e3a78000000271e780366781debb800000051d6c560b3b8aaf66 <|
  consChunk 288 0x80000000753e1e6c6832076680000000cae6862a4b62e4a7800000007009f01e5e0b6909 <|
  consChunk 288 0x80000000ac6759137f85e9dd8000000001116e558c17c2e680000000a840033390dc135f <|
  consChunk 288 0x80000000344a3c85162ede5d800000003467b6aa606aa152800000001501ae2eadda7844 <|
  consChunk 288 0x80000000013427e86219bad38000000054ae229e37a5cc818000000003718f33680a4b42 <|
  consChunk 288 0x8000000000001a8cac5bab26800000000097d8a0eba9fc61800000001fa00b7390f38e35 <|
  0x800000000063f68b9e4e6cfe800000000065c66a76ae3be38000000000000004b99a926d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3148` pass. -/
theorem node3148_first : firstCheck 3148 node3148 = true := by
  cega

/-- The fields `13` to `24` of the node `3148` pass. -/
theorem node3148_second : fieldsCheck 13 12 3148 node3148 = true := by
  cega

/-- The stored value of the node `3149`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3149 : ℕ :=
  consChunk 288 0x80000000001042dd51cb29a280000000001afa445fa1438c7fffffffffee9e988e7a7c77 <|
  consChunk 288 0x8000000000070575ba75d5ae7ffffffffff6146a1a7479167ffffffffff5a4bd3af1b2dd <|
  consChunk 288 0x7ffffffffffb618e2b9d9b3d80000000000262814440f8137ffffffffffa92f23f89cd15 <|
  consChunk 288 0x80000000000155f37d1f74727ffffffffffd3f8cf2dc3e7380000000000334c6566b79ec <|
  consChunk 288 0x7ffffffffffe527a38a5c0f57ffffffffffe9d9ef0fd76cd800000000001cce2e42e5721 <|
  consChunk 288 0x7fffffffffff7023aaa21b0c800000000001b2603493588c8000000000001d07f3c03c17 <|
  consChunk 288 0x7fffffffffffc55681a90e51800000000000ecda65ba91ce7fffffffffff1780bfa8ccf3 <|
  consChunk 288 0x7fffffffffff4f001914f4cc7fffffffffffda56ca5ea1717ffffffffffecd8c891ae35c <|
  consChunk 288 0x800000a34c0da7343b9f57c0800000441fae8853fa4260d080000000000016d45222c770 <|
  consChunk 288 0x80000016b85d6829818a9ee880000018bcaadcdd89dbbdcc8000003f283a655b4f0cd6c0 <|
  consChunk 288 0x80000001472a6df535ce13ff80000006c451fa1010728b358000000ba9c300a3a13238fc <|
  consChunk 288 0x80000001bc79aa8538b16ca28000000264774cee2f528fcb8000000504c34b0b5e0bbb3f <|
  consChunk 288 0x80000000730f3d697a7cb64e80000000c72b9683ce53d6c4800000006ecfde93d57dad23 <|
  consChunk 288 0x80000000a94b6db20b19aedc800000000104e9238fe8131480000000a38c1382f60b77ef <|
  consChunk 288 0x8000000032e7312262ea6890800000003376ff8fbf64f7378000000014d29fc492bf80ba <|
  consChunk 288 0x80000000012c1adde5d656558000000052def487f8b7b93680000000035cd7c282be0b2a <|
  consChunk 288 0x80000000000019cc023c84d0800000000092a5a517cab8ec800000001f33f814b4e5fb8c <|
  0x800000000061d198de002d8d8000000000639b05ffbc2ca28000000000000004a36d6efa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3149` pass. -/
theorem node3149_first : firstCheck 3149 node3149 = true := by
  cega

/-- The fields `13` to `24` of the node `3149` pass. -/
theorem node3149_second : fieldsCheck 13 12 3149 node3149 = true := by
  cega

/-- The stored value of the node `3150`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3150 : ℕ :=
  consChunk 288 0x80000000000fdc9b6c97649880000000001a3d30d5fe395b7fffffffffef25042e253a65 <|
  consChunk 288 0x800000000006daca929635057ffffffffff657dee3bdf1647ffffffffff5e79bc6659510 <|
  consChunk 288 0x7ffffffffffb7e3e9251531480000000000253ff780526d27ffffffffffab951b0ec6423 <|
  consChunk 288 0x8000000000015019074667a07ffffffffffd536b2b6220168000000000031f96432e672e <|
  consChunk 288 0x7ffffffffffe5f70a0e518827ffffffffffea608c244d88b800000000001c1bae47477ea <|
  consChunk 288 0x7fffffffffff729dfdd5cdfc800000000001a7f15fd2b3cd8000000000001bb4cc5397ec <|
  consChunk 288 0x7fffffffffffc717ce09b8c9800000000000e5e49659c9087fffffffffff1cc109aac6d7 <|
  consChunk 288 0x7fffffffffff528e95f5d2c07fffffffffffdb7639c466387ffffffffffed5a38f9136e3 <|
  consChunk 288 0x8000009f920ff7e9721da5c08000004272e0d61f214ca400800000000000162ca8d34391 <|
  consChunk 288 0x8000001634887f63ce5810148000001836ba6db95c07cbe88000003dd9e3d7dadb82e9a0 <|
  consChunk 288 0x80000001411fc020142fcd908000000699cfca43022e47168000000b705a9010eb2de5c4 <|
  consChunk 288 0x80000001b1641d194e93a0788000000256e2c9f0c1020c7380000004eb97691ad18aa228 <|
  consChunk 288 0x8000000070d447055100607580000000c366228389ca5656800000006d83a46a233d1a03 <|
  consChunk 288 0x80000000a618a4e4211586de8000000000f920a9bf0c7a7f800000009ed3bd1e48418a6f <|
  consChunk 288 0x800000003187a90912cc839f800000003281675f0deed8448000000014a02c824a443043 <|
  consChunk 288 0x8000000001244a850bb060ea800000005102bfdcbdc215448000000003485f987c504801 <|
  consChunk 288 0x8000000000001911ceb9fb3f80000000008d45496ec07036800000001ec72a6de9efbf77 <|
  0x80000000005face11a7635fe8000000000616fd549a245e880000000000000048d611f72

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3150` pass. -/
theorem node3150_first : firstCheck 3150 node3150 = true := by
  cega

/-- The fields `13` to `24` of the node `3150` pass. -/
theorem node3150_second : fieldsCheck 13 12 3150 node3150 = true := by
  cega

/-- The stored value of the node `3151`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3151 : ℕ :=
  consChunk 288 0x80000000000f74d370e406548000000000197eac271c23487fffffffffefab7152681931 <|
  consChunk 288 0x800000000006af63e90c23ca7ffffffffff69bfc286ca3b67ffffffffff62b5df6d3e212 <|
  consChunk 288 0x7ffffffffffb9b6402a928ea80000000000245349afc10207ffffffffffadff7783b9fbc <|
  consChunk 288 0x80000000000149f09054ae077ffffffffffd676d6c2e7f468000000000030a2d515ba3ce <|
  consChunk 288 0x7ffffffffffe6c6de2fce1a87ffffffffffeae9a1d9a1fb3800000000001b671b05f21ef <|
  consChunk 288 0x7fffffffffff75342ec3c65a8000000000019d4e022e5ea68000000000001a705ccb76de <|
  consChunk 288 0x7fffffffffffc8d437c6676d800000000000def6079649817fffffffffff221dfe785225 <|
  consChunk 288 0x7fffffffffff562c414f74e47fffffffffffdc94775ff62e7ffffffffffedddd5605a7d8 <|
  consChunk 288 0x8000009bcc9efeb2259018a080000040c26bfbf487aeeb80800000000000157fe3d69abe <|
  consChunk 288 0x80000015af25d8849b43fb1480000017aee9ba40c6c311a88000003c86c65a126ad13980 <|
  consChunk 288 0x800000013aef06033e805928800000066ef9b97fee58b1838000000b35f4db2a650a16c4 <|
  consChunk 288 0x80000001a630acfcaf15e576800000024930505895ae319b80000004d1f534db50ece0b5 <|
  consChunk 288 0x800000006e8e502b62d734fa80000000bf979706671ca592800000006c258eda2b8d0e90 <|
  consChunk 288 0x80000000a2d0a658b7c62a4a8000000000ee0dcce68665c9800000009a19a847a7dc9f02 <|
  consChunk 288 0x80000000302c29b014f497ac8000000031875fc4250f75f180000000146a4f5dda4519bc <|
  consChunk 288 0x80000000011cbbcc5662b439800000004f1abe6187e45977800000000334231b03171bfc <|
  consChunk 288 0x800000000000185de26ed22b800000000087beaaefd1a635800000001e59a4d586cf23ea <|
  0x80000000005d88f5cab5a05880000000005f456b67d1da1080000000000000047777b432

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3151` pass. -/
theorem node3151_first : firstCheck 3151 node3151 = true := by
  cega

/-- The fields `13` to `24` of the node `3151` pass. -/
theorem node3151_second : fieldsCheck 13 12 3151 node3151 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
