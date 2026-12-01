/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0570
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4656` to `4663` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4656` to `4663`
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

* `node4656` to `node4663`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4656_first`, `_second` to `node4663_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4656`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4656 : ℕ :=
  consChunk 288 0x7ffffffffffff9adc0618a877ffffffffffff0b7334812df800000000000121fa489cd69 <|
  consChunk 288 0x7ffffffffffffc3e04522ef680000000000002de8698befb80000000000001e3bec272fe <|
  consChunk 288 0x80000000000000c9325df1ae7fffffffffffff90746cbae780000000000001ab2bbbbd21 <|
  consChunk 288 0x7fffffffffffffd8b0df44ab80000000000001552457ac117ffffffffffffe5e2b072847 <|
  consChunk 288 0x8000000000000039a709ab178000000000000092fa1601bb7fffffffffffffa40f4ad4dc <|
  consChunk 288 0x800000000000006ea31dcefe7fffffffffffff3cc73f2d0a8000000000000053c6175fbc <|
  consChunk 288 0x800000000000001b7b13237a7fffffffffffffa12d63406680000000000000b893db1e91 <|
  consChunk 288 0x800000000000006f8aaa59a67fffffffffffffe577e9f4217fffffffffffffd7192b576e <|
  consChunk 288 0x800000035aca0692e1c6287a80000002a80e5ffbfacd7e60800000000000000d790460d3 <|
  consChunk 288 0x8000000091955a2a5c1e517a8000000113a36f61d02a71b58000000275967fe0340d3d27 <|
  consChunk 288 0x80000000068976a0d1abd41880000000477b8ed4a2746a0d80000000754729747c4734cd <|
  consChunk 288 0x800000000e4a6173d90004898000000018a0d8b2725d0f098000000024a27b02aa4b7a4f <|
  consChunk 288 0x8000000004777ac67338a6d48000000006ed9293e6955b638000000004b6a579ac52a2c2 <|
  consChunk 288 0x800000000474c02b709689e4800000000021c6db0fb1ae2880000000053d8f17527fc5aa <|
  consChunk 288 0x80000000027d499d113add7f80000000025c23ab6046551e80000000013d03770281727f <|
  consChunk 288 0x800000000017c2df38651aaf80000000023ba142a408458a800000000046b3ef3478ab4c <|
  consChunk 288 0x800000000000001635e678f5800000000007ed868ec504278000000001138c5c62260d18 <|
  0x80000000000c9597a18a3e9f80000000000ca43fbc593ea3800000000000000027b26c0c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4656` pass. -/
theorem node4656_first : firstCheck 4656 node4656 = true := by
  cega

/-- The fields `13` to `24` of the node `4656` pass. -/
theorem node4656_second : fieldsCheck 13 12 4656 node4656 = true := by
  cega

/-- The stored value of the node `4657`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4657 : ℕ :=
  consChunk 288 0x7ffffffffffff9b74de839ae7ffffffffffff09ac213aee38000000000001249c13d7d22 <|
  consChunk 288 0x7ffffffffffffc3c0a2e2ad680000000000002dfef666d4580000000000001d80c792323 <|
  consChunk 288 0x80000000000000c7499097e07fffffffffffff9250ffbf0e80000000000001a3e785925c <|
  consChunk 288 0x7fffffffffffffdd2054ce4f800000000000015369ce98277ffffffffffffe5a4565fdc9 <|
  consChunk 288 0x800000000000003adc3cc7558000000000000092423fcbbf7fffffffffffffa69e73744a <|
  consChunk 288 0x800000000000006e798bf1b57fffffffffffff3a687c48a8800000000000005672fda038 <|
  consChunk 288 0x800000000000001af7c3d28d7fffffffffffffa50c6c317980000000000000b92246fdc6 <|
  consChunk 288 0x800000000000007365c682bf7fffffffffffffe36bf5beb27fffffffffffffd55b9bd076 <|
  consChunk 288 0x800000035eac004914179aaf80000002a88589f1e05bb79b800000000000000d832a19d0 <|
  consChunk 288 0x800000009214dd32afdac1ae800000011414c95b5d7266538000000277a5221fee07d1dc <|
  consChunk 288 0x80000000068a598a18407c3380000000479a52121105d7268000000075cd579a634d7737 <|
  consChunk 288 0x800000000e532b6a1ebaa39e8000000018caedf3c97dc22c8000000024b30c983750ecb3 <|
  consChunk 288 0x80000000047b215a8b2d1eeb8000000006ec0db6da22f4b08000000004b62cd56a8e5ad5 <|
  consChunk 288 0x80000000047cb8e02faefc228000000000217b3e5833fc67800000000543b9ded07d9259 <|
  consChunk 288 0x80000000027adb7e05df9ebc80000000025eca57b56e19c680000000013f40a3b3cee46c <|
  consChunk 288 0x8000000000171b714a4ee97580000000023b57f70f105329800000000047bebe0f40b6a3 <|
  consChunk 288 0x8000000000000016ac5df00980000000000832820f6c591280000000011784d83aa96ed5 <|
  0x80000000000ca622be11da6680000000000cb4f241caf4e68000000000000000282f01fb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4657` pass. -/
theorem node4657_first : firstCheck 4657 node4657 = true := by
  cega

/-- The fields `13` to `24` of the node `4657` pass. -/
theorem node4657_second : fieldsCheck 13 12 4657 node4657 = true := by
  cega

/-- The stored value of the node `4658`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4658 : ℕ :=
  consChunk 288 0x7ffffffffffff9c14177da087ffffffffffff07e1a01595c800000000000127402daf6b1 <|
  consChunk 288 0x7ffffffffffffc3a2cc3d1c080000000000002e152742c7280000000000001cc16b8a8b7 <|
  consChunk 288 0x80000000000000c564dbde8c7fffffffffffff94336f8f88800000000000019c6c481f32 <|
  consChunk 288 0x7fffffffffffffe1aace1ff7800000000000015186ff46847ffffffffffffe565f415434 <|
  consChunk 288 0x800000000000003c25ddc20780000000000000917fac5bda7fffffffffffffa927b34699 <|
  consChunk 288 0x800000000000006e317426a77fffffffffffff380eb6f24480000000000000592708a0ed <|
  consChunk 288 0x800000000000001a621b90cd7fffffffffffffa9063b9e6280000000000000b9aa3c1fbd <|
  consChunk 288 0x800000000000007746e3607d7fffffffffffffe14f1209db7fffffffffffffd3b39bdc8f <|
  consChunk 288 0x80000003629b9eb0ff7a123f80000002a907db74a12dca29800000000000000d7b066596 <|
  consChunk 288 0x800000009295c390f8b47b83800000011485da3e12ada35f8000000279b428100241689b <|
  consChunk 288 0x80000000068b3b6f24dbb77f8000000047b8ad275462113c800000007653cc60cf827ee6 <|
  consChunk 288 0x800000000e5ba0e069ccf5828000000018f554fa65b9fdaf8000000024c4173d03aa02e3 <|
  consChunk 288 0x80000000047ec545f81518e78000000006eaa122549f1eaa8000000004b5a147b36e3bdf <|
  consChunk 288 0x800000000484b32ad59c73d3800000000021341cccf74e9b80000000054a2744f6c08b9e <|
  consChunk 288 0x8000000002785dfa61f07c738000000002617746a9ca4f4d8000000001415a06f9b96fe2 <|
  consChunk 288 0x800000000016754df5bda50380000000023b24648f53e831800000000048c28938c58695 <|
  consChunk 288 0x80000000000000172590824d80000000000875d8589e71d180000000011b928857bb0773 <|
  0x80000000000cb6b80e2f473f80000000000cc5af42b3105c800000000000000028acb020

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4658` pass. -/
theorem node4658_first : firstCheck 4658 node4658 = true := by
  cega

/-- The fields `13` to `24` of the node `4658` pass. -/
theorem node4658_second : fieldsCheck 13 12 4658 node4658 = true := by
  cega

/-- The stored value of the node `4659`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4659 : ℕ :=
  consChunk 288 0x7ffffffffffff9cb9a1e11277ffffffffffff06135ccdeb8800000000000129e6b4bceff <|
  consChunk 288 0x7ffffffffffffc386bc7b44180000000000002e2b1198caf80000000000001bfde2e343f <|
  consChunk 288 0x80000000000000c3851f505f7fffffffffffff961b47b3e18000000000000194b9c68dd1 <|
  consChunk 288 0x7fffffffffffffe650579d99800000000000014f7b3d32fd7ffffffffffffe5278c58f91 <|
  consChunk 288 0x800000000000003d841cdcd58000000000000090b273713e7fffffffffffffabaa1055af <|
  consChunk 288 0x800000000000006dc9c3058e7fffffffffffff35ba64796f800000000000005be1b3612b <|
  consChunk 288 0x8000000000000019b96e78d07fffffffffffffad1a44245580000000000000ba2bbbf540 <|
  consChunk 288 0x800000000000007b2d1225d27fffffffffffffdf21a79bb47fffffffffffffd22211eb14 <|
  consChunk 288 0x800000036698cb682b710ae480000002a995369a8b90cf14800000000000000d5f6b8401 <|
  consChunk 288 0x800000009318053d61142bf38000000114f691a09bb50b70800000027bc36668b7b70599 <|
  consChunk 288 0x80000000068c1c16e04048c98000000047d69b8cec5894618000000076da7b89a6742037 <|
  consChunk 288 0x800000000e63c08e0ca2e6208000000019200819055fca758000000024d59a35385f324a <|
  consChunk 288 0x800000000482663a73ae6b238000000006e94d865612ab9e8000000004b503393e6e378b <|
  consChunk 288 0x80000000048cace12f27bd2e800000000020f17abd42143b800000000550d7274feab5ff <|
  consChunk 288 0x800000000275d2b2569d0efa8000000002642a4d6406cab68000000001434e9cb41cffc3 <|
  consChunk 288 0x800000000015d13e8b00633480000000023b070e8add49f8800000000049bea0eaa76756 <|
  consChunk 288 0x8000000000000017a19059bf800000000008b6f61be3464d80000000011fb3830576669a <|
  0x80000000000cc7579e0f95e180000000000cd676ca2c83878000000000000000292b7685

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4659` pass. -/
theorem node4659_first : firstCheck 4659 node4659 = true := by
  cega

/-- The fields `13` to `24` of the node `4659` pass. -/
theorem node4659_second : fieldsCheck 13 12 4659 node4659 = true := by
  cega

/-- The stored value of the node `4660`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4660 : ℕ :=
  consChunk 288 0x7ffffffffffff9d65636c09f7ffffffffffff0440f5a395080000000000012c8fd26c358 <|
  consChunk 288 0x7ffffffffffffc36c66fab0d80000000000002e40d3eeecc80000000000001b3641c2646 <|
  consChunk 288 0x80000000000000c1aba7283c7fffffffffffff9807e6ba47800000000000018cd0306bf8 <|
  consChunk 288 0x7fffffffffffffeb10ccfb40800000000000014d4621e58b7ffffffffffffe4e91c8a044 <|
  consChunk 288 0x800000000000003ef75a60a4800000000000008fdaad5ea07fffffffffffffae244ce0e3 <|
  consChunk 288 0x800000000000006d4189d6797fffffffffffff336bdf6e46800000000000005ea28b42e0 <|
  consChunk 288 0x8000000000000018fcf9d5f87fffffffffffffb147caed0080000000000000baa6c695da <|
  consChunk 288 0x800000000000007f176582357fffffffffffffdce41491d17fffffffffffffd0a7f68031 <|
  consChunk 288 0x800000036aa38413370f1efe80000002aa2d917114fe8561800000000000000d2f37b917 <|
  consChunk 288 0x80000000939b9df70cb47c9e800000011566e385739c8003800000027dd2bc1163534328 <|
  consChunk 288 0x80000000068cfb72fbb0698e8000000047f41aa57faac5688000000077615c9cae4f927c <|
  consChunk 288 0x800000000e6b89f7308b872980000000194b02b1355fcae48000000024e795bd9b35cb17 <|
  consChunk 288 0x80000000048603f2bb9ab0438000000006e813d12d367dbc8000000004b45333948ce3c1 <|
  consChunk 288 0x800000000494a4069b2baded800000000020b35da8ffedc7800000000557c97571086b77 <|
  consChunk 288 0x8000000002733b59da0e6b60800000000266e34603223f508000000001451d9ab4d227db <|
  consChunk 288 0x8000000000153007bc02bbfd80000000023b00829eaab00b80000000004ab259ed4c17e7 <|
  consChunk 288 0x800000000000001820702798800000000008f54d60c3012d800000000123e5d3d0a76f81 <|
  0x80000000000cd8017ac6ec6880000000000ce748e42565e7800000000000000029ab5519

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4660` pass. -/
theorem node4660_first : firstCheck 4660 node4660 = true := by
  cega

/-- The fields `13` to `24` of the node `4660` pass. -/
theorem node4660_second : fieldsCheck 13 12 4660 node4660 = true := by
  cega

/-- The stored value of the node `4661`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4661 : ℕ :=
  consChunk 288 0x7ffffffffffff9e1735c47cd7ffffffffffff0269fa43f4880000000000012f3bbbe54b4 <|
  consChunk 288 0x7ffffffffffffc353b670c1e80000000000002e5696a9b4480000000000001a6aa6785ba <|
  consChunk 288 0x80000000000000bfda3698817fffffffffffff99f87a45698000000000000184b02c2198 <|
  consChunk 288 0x7fffffffffffffefebd4cb75800000000000014ae79462a67ffffffffffffe4aa9c1b811 <|
  consChunk 288 0x8000000000000040802ba9ad800000000000008ef872aced7fffffffffffffb094e14870 <|
  consChunk 288 0x800000000000006c9802946f7fffffffffffff312364c99f800000000000006169326135 <|
  consChunk 288 0x80000000000000182be1f3347fffffffffffffb58de3fa6080000000000000bb1b5a4d23 <|
  consChunk 288 0x800000000000008304f238eb7fffffffffffffda96aa77b37fffffffffffffcf46560b26 <|
  consChunk 288 0x800000036ebbda39df5ff76580000002aad0f3e3e2bbbca1800000000000000ce9574fcc <|
  consChunk 288 0x8000000094208de7c39938a08000000115d6c9b785245b39800000027fe213d6a18bec81 <|
  consChunk 288 0x80000000068dd9aa5f9737238000000048112a09bd6983f38000000077e86b30b2ce7b60 <|
  consChunk 288 0x800000000e72fd6f28432a6f800000001976415012dec14d8000000024fa0b5352c27bb0 <|
  consChunk 288 0x8000000004899e358bbdb0ec8000000006e6f53a1e49dc878000000004b391e966aafb94 <|
  consChunk 288 0x80000000049c96d19860163d80000000002079c9f0fcea9c80000000055efe43391afd6c <|
  consChunk 288 0x80000000027099b6d8de761f800000000269a2128b5417f2800000000146c672600c13e5 <|
  consChunk 288 0x8000000000149267a99d5a1380000000023b115fb3233e3680000000004b9d0cc836713a <|
  consChunk 288 0x8000000000000018a24328a78000000000093057b5b3f911800000000128277f9a2456d8 <|
  0x80000000000ce8b5b30fe12c80000000000cf8259e1d8f5380000000000000002a2c4bad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4661` pass. -/
theorem node4661_first : firstCheck 4661 node4661 = true := by
  cega

/-- The fields `13` to `24` of the node `4661` pass. -/
theorem node4661_second : fieldsCheck 13 12 4661 node4661 = true := by
  cega

/-- The stored value of the node `4662`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4662 : ℕ :=
  consChunk 288 0x7ffffffffffff9ecee7927ca7ffffffffffff008decc0e57800000000000131eab0ed445 <|
  consChunk 288 0x7ffffffffffffc33c8dd895180000000000002e6c8b1b66a8000000000000199b387c232 <|
  consChunk 288 0x80000000000000be12fb8e897fffffffffffff9bec03bcd2800000000000017c5ac9ab42 <|
  consChunk 288 0x7ffffffffffffff4e0e662c880000000000001485fc07dc97ffffffffffffe46bfd4eb8d <|
  consChunk 288 0x80000000000000421f547105800000000000008e0bdc87c07fffffffffffffb2fa03c4f3 <|
  consChunk 288 0x800000000000006bcc8adbca7fffffffffffff2ee1176fd38000000000000064355c214e <|
  consChunk 288 0x8000000000000017453505c77fffffffffffffb9eb7670f280000000000000bb8973ded7 <|
  consChunk 288 0x8000000000000086f4cde0cd7fffffffffffffd839b170937fffffffffffffcdfe4e8692 <|
  consChunk 288 0x8000000372e1ef2823a8923d80000002ab7f71e7bc87cb21800000000000000c8cc290f8 <|
  consChunk 288 0x8000000094a6d95c0c9e8b9f80000001164643f6d5e500818000000281f163b1b5bcde14 <|
  consChunk 288 0x80000000068eb71929dbce2b80000000482dcb627c0c49b580000000786fa65b739b9923 <|
  consChunk 288 0x800000000e7a1bf475e8b92a8000000019a1c186a7f385a880000000250cfdb93f1ecc3b <|
  consChunk 288 0x80000000048d34d67d7d0bbd8000000006e5f33e961075c58000000004b2c036d1ef187f <|
  consChunk 288 0x8000000004a483a642e0f24380000000002044bf577ddc0f80000000056675ce999bf42f <|
  consChunk 288 0x80000000026def99e791612880000000026c669df5ebbcbb80000000014848cafff655dd <|
  consChunk 288 0x800000000013f9140f79354b80000000023b3a5a38d1069180000000004c7e15be7beca2 <|
  consChunk 288 0x8000000000000019271d29d28000000000096797f4bfbfe980000000012c7685a5ff07dd <|
  0x80000000000cf97457e93a2680000000000d090d07c391b680000000000000002aae59f7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4662` pass. -/
theorem node4662_first : firstCheck 4662 node4662 = true := by
  cega

/-- The fields `13` to `24` of the node `4662` pass. -/
theorem node4662_second : fieldsCheck 13 12 4662 node4662 = true := by
  cega

/-- The stored value of the node `4663`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4663 : ℕ :=
  consChunk 288 0x7ffffffffffff9f8c3f7b9127fffffffffffefeac44602018000000000001349cf8f42a2 <|
  consChunk 288 0x7ffffffffffffc326cae120780000000000002e82e8fd691800000000000018c825bb84b <|
  consChunk 288 0x80000000000000bc586e25047fffffffffffff9de164bf9d8000000000000173d15ff42e <|
  consChunk 288 0x7ffffffffffffff9ef58fe148000000000000145aeff92657ffffffffffffe42d2f0ba52 <|
  consChunk 288 0x8000000000000043d5b575d9800000000000008d1505e8b37fffffffffffffb551bc87fe <|
  consChunk 288 0x800000000000006ade96a93c7fffffffffffff2ca50970c7800000000000006706c48e07 <|
  consChunk 288 0x800000000000001647f2b7817fffffffffffffbe5f4812cb80000000000000bbf10f77e9 <|
  consChunk 288 0x800000000000008ae60c06d17fffffffffffffd5cd6ff8bb7fffffffffffffccd1094042 <|
  consChunk 288 0x800000037715ecc5b313057080000002ac39233a460ebeb5800000000000000c18780f4b <|
  consChunk 288 0x80000000952e87a1d616eccd8000000116b556eff2276716800000028400a9d1eb238d9e <|
  consChunk 288 0x80000000068f94467205e2fb80000000484a01db71641e2a8000000078f70f6a443ef471 <|
  consChunk 288 0x800000000e80e6ef22680b998000000019cd818705f3828980000000252070ba5960e35a <|
  consChunk 288 0x800000000490c7b4a258217d8000000006e50f92dc3bfa078000000004b1df19c7a0783e <|
  consChunk 288 0x8000000004ac69074141a1af800000000020143507264e8d80000000056e307751657f13 <|
  consChunk 288 0x80000000026b3ed322884c4080000000026f30db2bac49fa800000000149a4764d2ae0c1 <|
  consChunk 288 0x80000000001364b897fa6dde80000000023b7c3c8350b69a80000000004d54d5c1babd57 <|
  consChunk 288 0x8000000000000019af128cc08000000000099a9b7ea720bf800000000130d0ddcc7b926b <|
  0x80000000000d0a3d7cf2905480000000000d19ff3350909780000000000000002b317f8c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4663` pass. -/
theorem node4663_first : firstCheck 4663 node4663 = true := by
  cega

/-- The fields `13` to `24` of the node `4663` pass. -/
theorem node4663_second : fieldsCheck 13 12 4663 node4663 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
