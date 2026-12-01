/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0966
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7824` to `7831` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7824` to `7831`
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

* `node7824` to `node7831`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7824_first`, `_second` to `node7831_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7824`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7824 : ℕ :=
  consChunk 288 0x7fffffffffffff7f8e1146c87fffffffffffff7845e7ff548000000000000086e2473e4e <|
  consChunk 288 0x7fffffffffffffcedb024b4f80000000000000481d04b02a80000000000000626940417b <|
  consChunk 288 0x8000000000000011d011553e7ffffffffffffff7637d6ff1800000000000001ccddac6f4 <|
  consChunk 288 0x7ffffffffffffff9a0de04e4800000000000000ac73ee3967ffffffffffffff3c4692edb <|
  consChunk 288 0x800000000000000bd4348bf18000000000000005e8b601fc7ffffffffffffff4647733c2 <|
  consChunk 288 0x80000000000000069695b0f27ffffffffffffff52779d4eb8000000000000001c60c68f4 <|
  consChunk 288 0x800000000000000100b216467ffffffffffffff7562c5f3b8000000000000005147c42f1 <|
  consChunk 288 0x8000000000000002f3e231ef8000000000000001426d6cc0800000000000000665446012 <|
  consChunk 288 0x800000025dcb845ef2ed905b800000023d89fc0d946c63437ffffffffffffffd8ee84181 <|
  consChunk 288 0x80000000fd7817a70930ab168000000165e37e3291a1f57e800000020cb8269f9cc7fee0 <|
  consChunk 288 0x800000000c1c127535308296800000006ba6217fd69b903f80000000b4178236f7f2fe9f <|
  consChunk 288 0x80000000128778f11a11721e80000000263171d59c6046658000000044b6c1439f830e48 <|
  consChunk 288 0x800000000276ac184e915e908000000009abbc38684cd1618000000005c64ed3bbb6d7de <|
  consChunk 288 0x8000000005f9cad30aade2c380000000002a0bd4a1e2dc9f8000000007553d1fc77d2ba3 <|
  consChunk 288 0x8000000002f57f81d65b3e5880000000036bbb8f53f5c61e80000000011573cf3ab5693a <|
  consChunk 288 0x800000000045fa6d190c942f80000000044569642994be9c8000000000751f656768d4fd <|
  consChunk 288 0x80000000000000001c3f6b528000000000347ee1e750bf8e8000000002db235be2cfd798 <|
  0x8000000000058a6222c37a1880000000000589c0e39261738000000000000000021b1ced

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7824` pass. -/
theorem node7824_first : firstCheck 7824 node7824 = true := by
  cega

/-- The fields `13` to `24` of the node `7824` pass. -/
theorem node7824_second : fieldsCheck 13 12 7824 node7824 = true := by
  cega

/-- The stored value of the node `7825`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7825 : ℕ :=
  consChunk 288 0x7fffffffffffff7e2ae7973a7fffffffffffff76fafe2946800000000000008803b3a110 <|
  consChunk 288 0x7fffffffffffffcd855e49cc8000000000000049861c992b8000000000000063d11f3f07 <|
  consChunk 288 0x800000000000001298f1d8f37ffffffffffffff705487ac5800000000000001ddea5a20e <|
  consChunk 288 0x7ffffffffffffff98cdf9fc3800000000000000b045a08147ffffffffffffff34c18ba14 <|
  consChunk 288 0x800000000000000bef34518d800000000000000620f351747ffffffffffffff446b05a4e <|
  consChunk 288 0x8000000000000006a624818b7ffffffffffffff4fb38e0de8000000000000001b9bf1c4b <|
  consChunk 288 0x8000000000000000ffc65b187ffffffffffffff7212fd7d98000000000000005337f7c9f <|
  consChunk 288 0x800000000000000327e0ddd580000000000000013365c3588000000000000006a8153754 <|
  consChunk 288 0x80000002566f398a1ea5d57280000002365b2c6e3eacf3577ffffffffffffffd9a807dd5 <|
  consChunk 288 0x80000000fb1e43120ad24e528000000162244e1cee622ff08000000206b567bf7bab3274 <|
  consChunk 288 0x800000000c0b402b85ea94d8800000006afbeda216b29c5780000000b2adb2c5b42c2ff9 <|
  consChunk 288 0x800000001279c8bf52f242aa80000000261362fc26b73877800000004469025bb0cc16de <|
  consChunk 288 0x80000000026db293aae670128000000009a223715b8bd9458000000005c246ec0f788882 <|
  consChunk 288 0x8000000005e6d12aea790d038000000000299af2d9310e2d800000000747dd072d229993 <|
  consChunk 288 0x8000000002ec731027d1072e80000000035db14186675fb4800000000114f6cfd11dbee9 <|
  consChunk 288 0x800000000045866ce4787fdd800000000436ad1b564b49de80000000007405eb59d652be <|
  consChunk 288 0x80000000000000001c22108c8000000000345522e2de53d68000000002d42b236348d3a4 <|
  0x8000000000057fec319a05288000000000057f4add15702380000000000000000218d9ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7825` pass. -/
theorem node7825_first : firstCheck 7825 node7825 = true := by
  cega

/-- The fields `13` to `24` of the node `7825` pass. -/
theorem node7825_second : fieldsCheck 13 12 7825 node7825 = true := by
  cega

/-- The stored value of the node `7826`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7826 : ℕ :=
  consChunk 288 0x7fffffffffffff7cd3b091327fffffffffffff75bc793c6e8000000000000089194d011b <|
  consChunk 288 0x7fffffffffffffcc351219ee800000000000004ae7821a4a80000000000000652f26e492 <|
  consChunk 288 0x800000000000001360ec913c7ffffffffffffff6a7d65c68800000000000001eecaea8a1 <|
  consChunk 288 0x7ffffffffffffff978f2dbf1800000000000000b416e36477ffffffffffffff2d3bd3103 <|
  consChunk 288 0x800000000000000c08cbaec48000000000000006587497af7ffffffffffffff429a150c7 <|
  consChunk 288 0x8000000000000006b45ec08c7ffffffffffffff4d0a67db88000000000000001ad3e40be <|
  consChunk 288 0x8000000000000000fefce4a37ffffffffffffff6ee098800800000000000000551a0b568 <|
  consChunk 288 0x80000000000000035bd4504980000000000000012447776f8000000000000006e9af24b8 <|
  consChunk 288 0x800000024f17db2323ede264800000022f32a88b1db51ad57ffffffffffffffda698d766 <|
  consChunk 288 0x80000000f8c1f1058ee46e30800000015e64078a89d1dcfd8000000200b4604aeb988890 <|
  consChunk 288 0x800000000bfa24b2f42b7f9b800000006a4f59b1a71e28f380000000b140e79246b6494d <|
  consChunk 288 0x80000000126bfff39ca72b488000000025f4adedb9bc6487800000004419af22fc9b976d <|
  consChunk 288 0x800000000264ca1d9c9950eb800000000998a44863b606348000000005be40e48c75afbb <|
  consChunk 288 0x8000000005d403f360a2f8148000000000292ccdaa3116cf80000000073aa0e08d80228b <|
  consChunk 288 0x8000000002e3865938a0973680000000034fb0008121167880000000011481b2445ebaf0 <|
  consChunk 288 0x80000000004511d9014707a4800000000427e27db1a99260800000000072e6f2ebc6c5a8 <|
  consChunk 288 0x80000000000000001c04678d80000000003427fe08f7e6fe8000000002ccf56f85cc8ad2 <|
  0x8000000000057571e643ec5780000000000574d07e2d292b8000000000000000021693f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7826` pass. -/
theorem node7826_first : firstCheck 7826 node7826 = true := by
  cega

/-- The fields `13` to `24` of the node `7826` pass. -/
theorem node7826_second : fieldsCheck 13 12 7826 node7826 = true := by
  cega

/-- The stored value of the node `7827`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7827 : ℕ :=
  consChunk 288 0x7fffffffffffff7b87f4328b7fffffffffffff7489d4f9e3800000000000008a23961507 <|
  consChunk 288 0x7fffffffffffffcae9e143a7800000000000004c417fb77f800000000000006683b55733 <|
  consChunk 288 0x8000000000000014283228057ffffffffffffff64b15ec2f800000000000001ff82708fc <|
  consChunk 288 0x7ffffffffffffff964f68d11800000000000000b7eab9cf87ffffffffffffff25b2422fa <|
  consChunk 288 0x800000000000000c21264fc980000000000000068f3c72c67ffffffffffffff40d19b64a <|
  consChunk 288 0x8000000000000006c15dc3cb7ffffffffffffff4a7a879298000000000000001a097f947 <|
  consChunk 288 0x8000000000000000fe5190907ffffffffffffff6bca758ef80000000000000056ee4c41b <|
  consChunk 288 0x80000000000000038fb80b1880000000000000011512108680000000000000072a14f228 <|
  consChunk 288 0x8000000247c539c617c09de48000000228104197695f3ae67ffffffffffffffdb3311dcd <|
  consChunk 288 0x80000000f66308eeda3e9bfe800000015aa28dc103179f7b80000001fab4e8f14d10e5e3 <|
  consChunk 288 0x800000000be8bd597dc3360c8000000069a05148c722107680000000afd10905ba9e16db <|
  consChunk 288 0x80000000125e1828afea909a8000000025d5455f54b058868000000043c8b49c17771c4e <|
  consChunk 288 0x80000000025bf2692531dea080000000098f3c656b81c6908000000005ba3b2859e15af7 <|
  consChunk 288 0x8000000005c161d0af565dac800000000028c1ff33d858c480000000072d872795611268 <|
  consChunk 288 0x8000000002dab8d486d73096800000000341b88d48b1a15780000000011414424ac9c6e7 <|
  consChunk 288 0x8000000000449cb554bc10f88000000004190bc32b62f099800000000071c28da29c6a42 <|
  consChunk 288 0x80000000000000001be6705b800000000033f79aef47710b8000000002c5842060ab279a <|
  0x8000000000056af36c46074a8000000000056a51f26266c5800000000000000002144b12

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7827` pass. -/
theorem node7827_first : firstCheck 7827 node7827 = true := by
  cega

/-- The fields `13` to `24` of the node `7827` pass. -/
theorem node7827_second : fieldsCheck 13 12 7827 node7827 = true := by
  cega

/-- The stored value of the node `7828`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7828 : ℕ :=
  consChunk 288 0x7fffffffffffff7a474e492d7fffffffffffff7362a1e5e2800000000000008b22fdab73 <|
  consChunk 288 0x7fffffffffffffc9a39d9b3e800000000000004d945086c58000000000000067cf179716 <|
  consChunk 288 0x8000000000000014eee78de57ffffffffffffff5eefa6c8180000000000000210133685f <|
  consChunk 288 0x7ffffffffffffff950ce7c8d800000000000000bbc3a53617ffffffffffffff1e225621d <|
  consChunk 288 0x800000000000000c386a83498000000000000006c54ce7597ffffffffffffff3f0efb778 <|
  consChunk 288 0x8000000000000006cd37aea47ffffffffffffff48027dac7800000000000000193d8bd33 <|
  consChunk 288 0x8000000000000000fdc161437ffffffffffffff68cfa487f80000000000000058b4fd65e <|
  consChunk 288 0x8000000000000003c385c426800000000000000105c66fa6800000000000000769473658 <|
  consChunk 288 0x800000024077371b558487f28000000220f3d84bf62e22167ffffffffffffffdc047cec4 <|
  consChunk 288 0x80000000f4017b4819f3ee2b8000000156dfcfa485385ccf80000001f4b6e9fcb95beb82 <|
  consChunk 288 0x800000000bd707fa3f0752038000000068eec4c1dfa988d280000000ae5e06abc80b1e68 <|
  consChunk 288 0x8000000012500bf94f7c39148000000025b51dfedcfce1cd800000004376031dd764f964 <|
  consChunk 288 0x8000000002532b34ba18ccbe800000000985ea12a0ea6a7d8000000005b6347c9466ca88 <|
  consChunk 288 0x8000000005aee9ba042a1c3a8000000000285b226c665c568000000007208eeb7ad0dfb3 <|
  consChunk 288 0x8000000002d20a38acb14e77800000000333cbb2390d0d0c800000000113ae855604079d <|
  consChunk 288 0x8000000000442705201f63e380000000040a2b4e28a9043980000000007098d0e418747f <|
  consChunk 288 0x80000000000000001bc82afe800000000033c4231c10defd8000000002bdd94c7045e1a5 <|
  0x8000000000056070f8265e868000000000055fcf6e3f261180000000000000000211ff52

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7828` pass. -/
theorem node7828_first : firstCheck 7828 node7828 = true := by
  cega

/-- The fields `13` to `24` of the node `7828` pass. -/
theorem node7828_second : fieldsCheck 13 12 7828 node7828 = true := by
  cega

/-- The stored value of the node `7829`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7829 : ℕ :=
  consChunk 288 0x7fffffffffffff791185c1bd7fffffffffffff72469dcfb8800000000000008c17c7053a <|
  consChunk 288 0x7fffffffffffffc862371a07800000000000004ee00e9146800000000000006911758f7a <|
  consChunk 288 0x8000000000000015b51a11777ffffffffffffff593803093800000000000002207de8a80 <|
  consChunk 288 0x7ffffffffffffff93c683730800000000000000bfa3282d87ffffffffffffff168ad1376 <|
  consChunk 288 0x800000000000000c4eb383828000000000000006faa6494d7ffffffffffffff3d5069499 <|
  consChunk 288 0x8000000000000006d7fbe1837ffffffffffffff45a14de6680000000000000018709e088 <|
  consChunk 288 0x8000000000000000fd4b86b37ffffffffffffff65efa5c798000000000000005a6e42150 <|
  consChunk 288 0x8000000000000003f73333588000000000000000f66804d68000000000000007a7413d67 <|
  consChunk 288 0x80000002392dd8091eceaf468000000219dd6dc2f6159d227ffffffffffffffdcdd91a6e <|
  consChunk 288 0x80000000f19d4a9458007d4180000001531bd370997dcd2880000001eeba6b80dc8b3712 <|
  consChunk 288 0x800000000bc503851ce1320480000000683aadb9b5e9abfe80000000ace7de2c868268c7 <|
  consChunk 288 0x800000001241d7a8ac866e1e800000002594300beedd5242800000004321915539e25a4d <|
  consChunk 288 0x80000000024a7463fb8692f080000000097cac72331a9b258000000005b22c1fa5570363 <|
  consChunk 288 0x80000000059c9b41f56e1a74800000000027f8b976101a2e800000000713b7f2ac0dd9c8 <|
  consChunk 288 0x8000000002c97a9a33c88765800000000325ea603137d7a8800000000113509b027d0a78 <|
  consChunk 288 0x800000000043b0cc7f1587108000000003fb43e1847a319780000000006f69c9fd8bd71d <|
  consChunk 288 0x80000000000000001ba9978d8000000000338dcaaabd1c548000000002b5f7609e7c4af3 <|
  0x80000000000555eaaf65388d80000000000555491747943c8000000000000000020fb0be

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7829` pass. -/
theorem node7829_first : firstCheck 7829 node7829 = true := by
  cega

/-- The fields `13` to `24` of the node `7829` pass. -/
theorem node7829_second : fieldsCheck 13 12 7829 node7829 = true := by
  cega

/-- The stored value of the node `7830`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7830 : ℕ :=
  consChunk 288 0x7fffffffffffff77e69a31087fffffffffffff7135c21b6a800000000000008d01fc0558 <|
  consChunk 288 0x7fffffffffffffc725c4effe800000000000005024a8afe2800000000000006a4ac69002 <|
  consChunk 288 0x80000000000000167ab8a2187ffffffffffffff538af410a80000000000000230c11b91d <|
  consChunk 288 0x7ffffffffffffff927bdbdee800000000000000c389800497ffffffffffffff0eec15a85 <|
  consChunk 288 0x800000000000000c640e3f0d80000000000000072f4687d97ffffffffffffff3b95249a4 <|
  consChunk 288 0x8000000000000006e1b105a67ffffffffffffff435693fb580000000000000017a30d48b <|
  consChunk 288 0x8000000000000000fcf1dc3d7ffffffffffffff632a8db558000000000000005c1a10aa1 <|
  consChunk 288 0x80000000000000042ab0c5468000000000000000e6fd67c48000000000000007e3f73d4f <|
  consChunk 288 0x8000000231e94f30a431c8808000000212cd2d3d7a12bf3c7ffffffffffffffddbde67f9 <|
  consChunk 288 0x80000000ef36907c79a56bba800000014f56bd626dfedad280000001e8bf9e9c220c8823 <|
  consChunk 288 0x800000000bb2b04d21bc1e6a80000000678411a4359f7f8880000000ab6e9f4944d6138e <|
  consChunk 288 0x800000001233797128c398478000000025727834365f79228000000042cb5dfa08258e7d <|
  consChunk 288 0x800000000241ce1110e6a2ca80000000097383856a72dbeb8000000005ae21ceb71db9d2 <|
  consChunk 288 0x80000000058a76bad37e93c58000000000279b19b8918a8c80000000070702b6c1da6a31 <|
  consChunk 288 0x8000000002c10a6e6decfaf980000000031815c26e6b7296800000000112fa97123b02fe <|
  consChunk 288 0x8000000000433a0e524704ae8000000003ec58bc4e991f7680000000006e3572b78215b5 <|
  consChunk 288 0x80000000000000001b8ab62880000000003354d4b1d95dda8000000002ade1325a632f24 <|
  0x8000000000054b60bb1f1b6d8000000000054abf169c0ffe8000000000000000020d5f62

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7830` pass. -/
theorem node7830_first : firstCheck 7830 node7830 = true := by
  cega

/-- The fields `13` to `24` of the node `7830` pass. -/
theorem node7830_second : fieldsCheck 13 12 7830 node7830 = true := by
  cega

/-- The stored value of the node `7831`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7831 : ℕ :=
  consChunk 288 0x7fffffffffffff76c6c4ae8c7fffffffffffff703044ba7e800000000000008de16c2ef7 <|
  consChunk 288 0x7fffffffffffffc5ee85d9b4800000000000005161e2122b800000000000006b7ad0aa7f <|
  consChunk 288 0x80000000000000173f93b2567ffffffffffffff4de9b6d7580000000000000240d948f2d <|
  consChunk 288 0x7ffffffffffffff912d58623800000000000000c775a477c7ffffffffffffff07482678d <|
  consChunk 288 0x800000000000000c7879512a8000000000000007632903927ffffffffffffff39dd78fd0 <|
  consChunk 288 0x8000000000000006ea55200f7ffffffffffffff41228596d80000000000000016d4f4941 <|
  consChunk 288 0x8000000000000000fcb8bfe77ffffffffffffff608104ffd8000000000000005db82f837 <|
  consChunk 288 0x80000000000000045de97c648000000000000000d79031a280000000000000081f563a46 <|
  consChunk 288 0x800000022aa9fd689d9137a3800000020bc36cacbc1bd8547ffffffffffffffdea4e764b <|
  consChunk 288 0x80000000eccd7dec9d226900800000014b90cfddcf4f99fb80000001e2c6ddc33a4e8560 <|
  consChunk 288 0x800000000ba0100bd4f5b2d18000000066cb01df12aeebcc80000000a9f26bf9922fe0ed <|
  consChunk 288 0x800000001224f16652199f1980000000254ff77f8fd41e9b8000000042736fd232bd00c1 <|
  consChunk 288 0x8000000002393891d3da7a9980000000096a7002efba97968000000005aa15af78b6b3fd <|
  consChunk 288 0x8000000005787d2f3a87576b80000000002742623ab3b9ae8000000006fa7039e88ce468 <|
  consChunk 288 0x8000000002b8ba72dfadc15680000000030a4f449d931429800000000112ac5e4691343c <|
  consChunk 288 0x800000000042c2c76f64f81d8000000003dd6d94fbfd7acc80000000006cfba9758e9c5c <|
  consChunk 288 0x80000000000000001b6b86fb800000000033199274657cc18000000002a599ff1a041eec <|
  0x80000000000540d34c02d00c80000000000540319cef2ccc8000000000000000020b0b49

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7831` pass. -/
theorem node7831_first : firstCheck 7831 node7831 = true := by
  cega

/-- The fields `13` to `24` of the node `7831` pass. -/
theorem node7831_second : fieldsCheck 13 12 7831 node7831 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
