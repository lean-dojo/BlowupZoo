/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0043
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `440` to `447` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `440` to `447`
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

* `node0440` to `node0447`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0440_first`, `_second` to `node0447_first`, `_second`: the two tests of a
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

/-- The stored value of the node `440`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0440 : ℕ :=
  consChunk 288 0x800000000000002983c3e8b87fffffffffffffe453dfcc28800000000000005aae631e46 <|
  consChunk 288 0x7fffffffffffffe303c1283d8000000000000003b64649127fffffffffffffdbf4fee38b <|
  consChunk 288 0x7ffffffffffffff145afa03e7fffffffffffffff1dfca3a0800000000000000e4cd00062 <|
  consChunk 288 0x7ffffffffffffffcf96ac5e07ffffffffffffffce252392c80000000000000154d7b0652 <|
  consChunk 288 0x800000000000000bd529052e8000000000000003b19fbb0a7ffffffffffffff09211249f <|
  consChunk 288 0x7ffffffffffffffd28956388800000000000000537c5711680000000000000088816f639 <|
  consChunk 288 0x8000000000000009e7f8b86b800000000000000d6907a9977ffffffffffffffeae86d3b3 <|
  consChunk 288 0x8000000000000006b840cdab800000000000000366c868657ffffffffffffffe94874e9e <|
  consChunk 288 0x800000000091fe335d39775180000000047ca513a0d9f1908000000000000006b7f1817a <|
  consChunk 288 0x80000000000847e012a4dd8680000000009fba116b00f5928000000000d5521e813f9720 <|
  consChunk 288 0x800000000000e945ec0c7b08800000000021ac7ed77cb73880000000007266606f871de8 <|
  consChunk 288 0x80000000000468d8ec77f8ef8000000000389f275b2f16fc80000000001c41fdbd0417ce <|
  consChunk 288 0x800000000009e719e5a1325a80000000001e45da1699fd318000000000030663d25b78db <|
  consChunk 288 0x800000000008f5b64b7ef753800000000009930d292ed397800000000018c1f4ff43b6ab <|
  consChunk 288 0x80000000001aa8c0579a2225800000000008c22db86d9e9e800000000001f5fbf2052d23 <|
  consChunk 288 0x8000000000026f13352e23c680000000000796d4d2bb61ed80000000000d56ff3b274c34 <|
  consChunk 288 0x800000000000000087edeb6380000000000671978b26795780000000000edebaf4d800da <|
  0x80000000000105ea0703a42a800000000000840800048b5d800000000000000008e4ac72

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `440` pass. -/
theorem node0440_first : firstCheck 440 node0440 = true := by
  cega

/-- The fields `13` to `24` of the node `440` pass. -/
theorem node0440_second : fieldsCheck 13 12 440 node0440 = true := by
  cega

/-- The stored value of the node `441`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0441 : ℕ :=
  consChunk 288 0x800000000000002a8863ec7f7fffffffffffffe416f11c8e800000000000005c5a300baa <|
  consChunk 288 0x7fffffffffffffe267e9e41b800000000000000432b8e91e7fffffffffffffdb82aff385 <|
  consChunk 288 0x7ffffffffffffff09d3bc35b7fffffffffffffff453def94800000000000000e27488775 <|
  consChunk 288 0x7ffffffffffffffca47b55e97ffffffffffffffd4c4f65da8000000000000015871e05cd <|
  consChunk 288 0x800000000000000bbc9b8e518000000000000003b0fcd7ab7ffffffffffffff01b838391 <|
  consChunk 288 0x7ffffffffffffffca5623eb9800000000000000595ae155f80000000000000087c541ee3 <|
  consChunk 288 0x8000000000000009f59c4035800000000000000daf46cc267ffffffffffffffecb64c5e1 <|
  consChunk 288 0x800000000000000701be782c8000000000000003047d1b6a7ffffffffffffffee8e88e5a <|
  consChunk 288 0x80000000008f970b1b08b5c280000000047c6bb288ae59f380000000000000071fddb173 <|
  consChunk 288 0x800000000008c76a418c4f9e80000000009dc3ee3d5305c68000000000d805ea5e5bc863 <|
  consChunk 288 0x800000000000df0440640b948000000000202cdf1967ae8680000000007344543dae7f9e <|
  consChunk 288 0x8000000000040ec974dbd7cf800000000037e683526cae6080000000001db2df1f5aa20d <|
  consChunk 288 0x800000000009de48f661ed1b80000000001f0b22c6ca3fcc8000000000034db058e437b7 <|
  consChunk 288 0x8000000000096e690e0b244e8000000000093e3d718f840d800000000017de480aa5d034 <|
  consChunk 288 0x80000000001ad7ab9521ce91800000000008a0b3732c5b508000000000023a5232c90505 <|
  consChunk 288 0x800000000002191622771f9b8000000000079aa92ef3b0b180000000000d0f97bff2aac3 <|
  consChunk 288 0x80000000000000008a47771b800000000006e17710e29ae580000000000f2723f02465aa <|
  0x8000000000010616b279b31a800000000000842ee9f4d51b800000000000000008fbe0a9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `441` pass. -/
theorem node0441_first : firstCheck 441 node0441 = true := by
  cega

/-- The fields `13` to `24` of the node `441` pass. -/
theorem node0441_second : fieldsCheck 13 12 441 node0441 = true := by
  cega

/-- The stored value of the node `442`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0442 : ℕ :=
  consChunk 288 0x800000000000002b8fdbe6727fffffffffffffe3db862a69800000000000005e093976aa <|
  consChunk 288 0x7fffffffffffffe1cb893e5c8000000000000004b3902b067fffffffffffffdb1285a969 <|
  consChunk 288 0x7fffffffffffffeff29da71d7fffffffffffffff6e180609800000000000000dfdacb8b7 <|
  consChunk 288 0x7ffffffffffffffc4dca733c7ffffffffffffffdbb20f5118000000000000015bceafa35 <|
  consChunk 288 0x800000000000000b9edeebfa8000000000000003b0b2397d7fffffffffffffefa5f8c907 <|
  consChunk 288 0x7ffffffffffffffc1fdf04ed8000000000000005f5e7e8b080000000000000086dd1b644 <|
  consChunk 288 0x8000000000000009ff51e8b5800000000000000df16db4dc7ffffffffffffffee8ee3b8f <|
  consChunk 288 0x800000000000000749ffa1ec80000000000000029e34683b7fffffffffffffff41e722a2 <|
  consChunk 288 0x80000000008d312f47324ee580000000047c257758cae9eb800000000000000786b29a86 <|
  consChunk 288 0x800000000009533506fc256180000000009bcbdefa53950e8000000000dabcdfaf6cf434 <|
  consChunk 288 0x800000000000d6982557ba6580000000001eb1219cda399f80000000007411d3a08fb211 <|
  consChunk 288 0x800000000003c2fba0d607cc8000000000372057294042d080000000001f2923b1556b26 <|
  consChunk 288 0x800000000009d5c3a65e455080000000001fc5219ab5768380000000000398e8df051544 <|
  consChunk 288 0x800000000009ec77c8f23dbc800000000008e9dd44a4aaba800000000016f551e550aefb <|
  consChunk 288 0x80000000001af640e50d4f0a8000000000087f34b19a5ce18000000000028a3e338e462d <|
  consChunk 288 0x800000000001ce6c84e4df91800000000007a6db706a0e4080000000000cc307f78e3498 <|
  consChunk 288 0x80000000000000008cad32728000000000074fdf4a41d7bc80000000000f6a749464141b <|
  0x8000000000010642740bf69a8000000000008454e00b7ecf8000000000000000091345b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `442` pass. -/
theorem node0442_first : firstCheck 442 node0442 = true := by
  cega

/-- The fields `13` to `24` of the node `442` pass. -/
theorem node0442_second : fieldsCheck 13 12 442 node0442 = true := by
  cega

/-- The stored value of the node `443`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0443 : ℕ :=
  consChunk 288 0x800000000000002c99a2498f7fffffffffffffe3a1175cf8800000000000005fbc0aea0e <|
  consChunk 288 0x7fffffffffffffe12e5578d18000000000000005393aa6277fffffffffffffdaa507221a <|
  consChunk 288 0x7fffffffffffffef4638d9297fffffffffffffff98706e42800000000000000dd03c2644 <|
  consChunk 288 0x7ffffffffffffffbf54e1fc37ffffffffffffffe2ef809c38000000000000015ee7a613c <|
  consChunk 288 0x800000000000000b7bf822968000000000000003b0c9f07f7fffffffffffffef317a37d3 <|
  consChunk 288 0x7ffffffffffffffb9852312080000000000000065849c05180000000000000085c98755a <|
  consChunk 288 0x800000000000000a04f84aef800000000000000e2f1e52357fffffffffffffff07251a32 <|
  consChunk 288 0x800000000000000790cdb07a8000000000000002340569c67fffffffffffffff9f8d7655 <|
  consChunk 288 0x80000000008acd629ad58bb580000000047bd434060e79f18000000000000007ec32de72 <|
  consChunk 288 0x800000000009eb218bbe1152800000000099d171feda55818000000000dd76159e420623 <|
  consChunk 288 0x800000000000d00c868f448180000000001d3a19d22d1921800000000074cf1d9658bf36 <|
  consChunk 288 0x800000000003859e049758988000000000364cd6a39d6aaa800000000020a3ee0eb5e159 <|
  consChunk 288 0x800000000009cd877de0b72d800000000020733f5ffc4ac8800000000003e7c52e34ef2a <|
  consChunk 288 0x80000000000a6faabf6c172f800000000008963e9f9abc118000000000160826b66f6bcd <|
  consChunk 288 0x80000000001b043f7d47c3848000000000085db6898ec155800000000002e51899beb555 <|
  consChunk 288 0x8000000000018f4078144c14800000000007bbcd00e520e880000000000c71b700020ce3 <|
  consChunk 288 0x80000000000000008f1f55bf800000000007bbe91664ad3080000000000fa8142f36557f <|
  0x800000000001066d75146f0a800000000000847a0c2835278000000000000000092ad950

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `443` pass. -/
theorem node0443_first : firstCheck 443 node0443 = true := by
  cega

/-- The fields `13` to `24` of the node `443` pass. -/
theorem node0443_second : fieldsCheck 13 12 443 node0443 = true := by
  cega

/-- The stored value of the node `444`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0444 : ℕ :=
  consChunk 288 0x800000000000002da56a6e367fffffffffffffe3675dbc6e800000000000006172f2b915 <|
  consChunk 288 0x7fffffffffffffe0902eea078000000000000005c3f865697fffffffffffffda3a872454 <|
  consChunk 288 0x7fffffffffffffee98527f437fffffffffffffffc438a2b4800000000000000d9f13a0a2 <|
  consChunk 288 0x7ffffffffffffffb9b0a03327ffffffffffffffea7efab1c80000000000000161b7f769a <|
  consChunk 288 0x800000000000000b53dea1288000000000000003b14b2cbe7fffffffffffffeebe22f2fe <|
  consChunk 288 0x7ffffffffffffffb0efaf8de8000000000000006bcb33dff800000000000000848ae7bac <|
  consChunk 288 0x800000000000000a067276e1800000000000000e6805783d7fffffffffffffff2607d3e4 <|
  consChunk 288 0x8000000000000007d5eafc098000000000000001c60d83e8800000000000000001daac01 <|
  consChunk 288 0x8000000000886cecad444f5d80000000047b7b721007fcf28000000000000008501dbda8 <|
  consChunk 288 0x80000000000a8f370d949161800000000097d39a2bb5d0068000000000e02fb5a851bc80 <|
  consChunk 288 0x800000000000cb6a4c504c4380000000001bc8cb934eab788000000000757cf9babeb2a4 <|
  consChunk 288 0x80000000000356d16b2191a08000000000356c00fe46152280000000002222246c93df92 <|
  consChunk 288 0x800000000009c591cb54c139800000000021150f0c246f9a8000000000043a04dcef0a43 <|
  consChunk 288 0x80000000000af7bf14a0ccd680000000000843b24037785d80000000001517f71b95097d <|
  consChunk 288 0x80000000001b016dcf400f088000000000083c3e2e486a6a8000000000034a26e49edc4d <|
  consChunk 288 0x8000000000015ba9583439d8800000000007d9cf8dd8c4b780000000000c1c0f0a85e7d4 <|
  consChunk 288 0x8000000000000000919e1a5d80000000000824b917078dca80000000000fdf73932d2f80 <|
  0x8000000000010697fb876eef800000000000849eb59f662e8000000000000000094296fe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `444` pass. -/
theorem node0444_first : firstCheck 444 node0444 = true := by
  cega

/-- The fields `13` to `24` of the node `444` pass. -/
theorem node0444_second : fieldsCheck 13 12 444 node0444 = true := by
  cega

/-- The stored value of the node `445`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0445 : ℕ :=
  consChunk 288 0x800000000000002eb335755d7fffffffffffffe32e64707180000000000000632df14494 <|
  consChunk 288 0x7fffffffffffffdff12c4515800000000000000653cd91817fffffffffffffd9d3155c44 <|
  consChunk 288 0x7fffffffffffffede907a7337ffffffffffffffff171c85a800000000000000d6a22a1e2 <|
  consChunk 288 0x7ffffffffffffffb3f1389517fffffffffffffff260625f1800000000000001643d09f96 <|
  consChunk 288 0x800000000000000b267785a28000000000000003b239dd5a7fffffffffffffee4c258680 <|
  consChunk 288 0x7ffffffffffffffa840dec9f8000000000000007230fceac800000000000000832159af4 <|
  consChunk 288 0x800000000000000a03a972ef800000000000000e9bde5a1d7fffffffffffffff4590ee8d <|
  consChunk 288 0x80000000000000081911975280000000000000015471dc89800000000000000068c05f10 <|
  consChunk 288 0x8000000000861151be1c355080000000047b1faa666335c68000000000000008b22e0af5 <|
  consChunk 288 0x80000000000b3f9d5f07cca0800000000095d0fa27cc04308000000000e2e759d403b225 <|
  consChunk 288 0x800000000000c8b742bd21b880000000001a5e4d07f0f0a48000000000761c808b510ea7 <|
  consChunk 288 0x80000000000336b0061ebf178000000000347dbf806a91aa800000000023a283b3214bc4 <|
  consChunk 288 0x800000000009bddfc6950fa5800000000021aa412508c1548000000000048f6dbc8203b9 <|
  consChunk 288 0x80000000000b8467c5c64709800000000007f285092c04f28000000000142602493d90d5 <|
  consChunk 288 0x80000000001aeda1a87fb1888000000000081ad0ea30f035800000000003b89c35e7dc1c <|
  consChunk 288 0x80000000000133ad708298c38000000000080125c87a5bd580000000000bc27f64aa3c74 <|
  consChunk 288 0x80000000000000009429baa7800000000008897fdfc47296800000000010100dc5c6a610 <|
  0x80000000000106c25db7de2380000000000084c334c24f058000000000000000095a78f2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `445` pass. -/
theorem node0445_first : firstCheck 445 node0445 = true := by
  cega

/-- The fields `13` to `24` of the node `445` pass. -/
theorem node0445_second : fieldsCheck 13 12 445 node0445 = true := by
  cega

/-- The stored value of the node `446`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0446 : ℕ :=
  consChunk 288 0x800000000000002fc3525b727fffffffffffffe2f68885128000000000000064ecb915dd <|
  consChunk 288 0x7fffffffffffffdf519b3d5d8000000000000006e881f4cd7fffffffffffffd96e7e171b <|
  consChunk 288 0x7fffffffffffffed384c6e238000000000000000202cf700800000000000000d312a94c5 <|
  consChunk 288 0x7ffffffffffffffae19267c77fffffffffffffffa91c4ba480000000000000166768527c <|
  consChunk 288 0x800000000000000af39525ff8000000000000003b39701657fffffffffffffeddbcc889f <|
  consChunk 288 0x7ffffffffffffff9f7b4524a80000000000000078b56c5bc800000000000000818cad368 <|
  consChunk 288 0x8000000000000009fc8cd749800000000000000eca730d2f7fffffffffffffff65b76281 <|
  consChunk 288 0x800000000000000859f3a9b58000000000000000df5fce238000000000000000d422a30d <|
  consChunk 288 0x800000000083bbfe0e18f5ec80000000047ac548cb27e3d680000000000000091219f5c0 <|
  consChunk 288 0x80000000000bfc8d6f70e1ce800000000093c83f77f8ccd58000000000e59a8aa28e8cb3 <|
  consChunk 288 0x800000000000c7f5b87fbc89800000000018fba57a0b6e5c800000000076aed23c851e9f <|
  consChunk 288 0x80000000000325525dcb8981800000000033820a1c726a4e80000000002523bc94419a8d <|
  consChunk 288 0x800000000009b66ebaffa30380000000002232929253649b800000000004e7c7bdacb99d <|
  consChunk 288 0x80000000000c154fab19d54b800000000007a2fdf2d22bda8000000000133386402ca017 <|
  consChunk 288 0x80000000001ac8ca797ce8e8800000000007f9740ff849ef8000000000042f9c3c030aae <|
  consChunk 288 0x8000000000011742e70aefcf80000000000832040abf402e80000000000b657e7ff4b3cc <|
  consChunk 288 0x800000000000000096c27202800000000008e97923149ffd80000000001039683af58550 <|
  0x80000000000106ecea7a31fc80000000000084e7da6956cf8000000000000000097279a7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `446` pass. -/
theorem node0446_first : firstCheck 446 node0446 = true := by
  cega

/-- The fields `13` to `24` of the node `446` pass. -/
theorem node0446_second : fieldsCheck 13 12 446 node0446 = true := by
  cega

/-- The stored value of the node `447`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0447 : ℕ :=
  consChunk 288 0x8000000000000030d64d272e7fffffffffffffe2c066f3178000000000000066aebfd7c6 <|
  consChunk 288 0x7fffffffffffffdeb1f554f1800000000000000781ad81507fffffffffffffd90c589c12 <|
  consChunk 288 0x7fffffffffffffec85f439c280000000000000005087fe32800000000000000cf3c82d29 <|
  consChunk 288 0x7ffffffffffffffa82bd6872800000000000000030fabfbc8000000000000016865e3f71 <|
  consChunk 288 0x800000000000000abafb02678000000000000003b56197c07fffffffffffffed6d76260b <|
  consChunk 288 0x7ffffffffffffff96a0e5ffa8000000000000007f5888bce8000000000000007fcc721dd <|
  consChunk 288 0x8000000000000009f11264e2800000000000000ef399fd487fffffffffffffff866fbb97 <|
  consChunk 288 0x8000000000000008983d51d38000000000000000670c363d800000000000000143da4044 <|
  consChunk 288 0x8000000000816df7f878491c80000000047a6fb2cf3ca7ee80000000000000096f93c27c <|
  consChunk 288 0x80000000000cc63b5e87963b800000000091b8795bd364498000000000e847414f47bb63 <|
  consChunk 288 0x800000000000c924f5e491cf800000000017a1b0d4b7af6b80000000007734ccade5bc0c <|
  consChunk 288 0x80000000000322d0d0544f738000000000327909d37e2ae5800000000026a4946e3cea51 <|
  consChunk 288 0x800000000009af3c2eb4826c800000000022adbaf171e88e80000000000542d74bcb861c <|
  consChunk 288 0x80000000000caa1c23bf66bb800000000007555cf5322f9f80000000001241b190336741 <|
  consChunk 288 0x80000000001a92fb6726dc9f800000000007d82ce6dbd5e5800000000004ae3fd9dc0505 <|
  consChunk 288 0x800000000001064fb40c73508000000000086c90851bf17b80000000000b058b4d9cc869 <|
  consChunk 288 0x800000000000000099687cdc80000000000943ea6eb4894d8000000000105b12e079c3a8 <|
  0x8000000000010717d6ce294e800000000000850cdd157d0a8000000000000000098a954b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `447` pass. -/
theorem node0447_first : firstCheck 447 node0447 = true := by
  cega

/-- The fields `13` to `24` of the node `447` pass. -/
theorem node0447_second : fieldsCheck 13 12 447 node0447 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
