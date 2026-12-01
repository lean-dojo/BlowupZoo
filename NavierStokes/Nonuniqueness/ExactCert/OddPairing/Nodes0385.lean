/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0373
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3080` to `3087` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3080` to `3087`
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

* `node3080` to `node3087`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3080_first`, `_second` to `node3087_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3080`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3080 : ℕ :=
  consChunk 288 0x7fffffffffe6ea710d4363917fffffffffd8d1f3effbd07d800000000016ebdf1b16da76 <|
  consChunk 288 0x7ffffffffff54f5933dc64ba80000000000ee2ef0718f3f480000000000fb2ea67330945 <|
  consChunk 288 0x800000000006ed37ed1815997ffffffffffc6c39bd6125618000000000083ebdbcca8e0f <|
  consChunk 288 0x7ffffffffffe0b2ebf99402f8000000000042e4be802ce117ffffffffffb162ce0438c35 <|
  consChunk 288 0x800000000002b3de1174de06800000000002152f419bc61f7ffffffffffd570675013672 <|
  consChunk 288 0x800000000000b15c456ba7727ffffffffffd852969fdf2d87fffffffffffd85f19515933 <|
  consChunk 288 0x800000000000461fea100a2a7ffffffffffe74c883fa9b7d80000000000160f0a40137e9 <|
  consChunk 288 0x800000000001081fa2f3009e80000000000060878096a213800000000001c2864337debb <|
  consChunk 288 0x800000e869f9d786df43614080000062d247fb0e4567c5007ffffffffffffaad1154bb94 <|
  consChunk 288 0x8000001f6fd633f473ec98f8800000213f5b6bbc5288a92080000051553b076efeb9e210 <|
  consChunk 288 0x8000000199bed2502665a1e28000000a0909ffb44d31516c8000000e910d680d9959a940 <|
  consChunk 288 0x800000026dad76d96f0058a78000000376aaa1e79e62041c800000062d56032d3f6a764b <|
  consChunk 288 0x800000008d5c2709f032d2dc800000011762f2ceb6501001800000006274287bff8586c4 <|
  consChunk 288 0x80000000c5583a4df799d2af8000000005deca17a4ef81a880000001084323ffb1867f54 <|
  consChunk 288 0x8000000061202b6453206e26800000003cf7ad9301cc95cc80000000130fcfa1dccd0cd7 <|
  consChunk 288 0x80000000030c1a0659447293800000006053c48167535769800000000891cc1f384796bd <|
  consChunk 288 0x80000000000061cdaefc629d800000000079a9e6acf9f55b800000002bd40ed232765ef7 <|
  0x800000000070cc2f04690d9280000000006b066c9debab828000000000000009fe88f87f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3080` pass. -/
theorem node3080_first : firstCheck 3080 node3080 = true := by
  cega

/-- The fields `13` to `24` of the node `3080` pass. -/
theorem node3080_second : fieldsCheck 13 12 3080 node3080 = true := by
  cega

/-- The stored value of the node `3081`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3081 : ℕ :=
  consChunk 288 0x7fffffffffe7838c5a730ce57fffffffffda010f4f396e31800000000015f673b0cb5cc0 <|
  consChunk 288 0x7ffffffffff58ac5607c8f0580000000000e76e6d4aabf0680000000000f50c2336e3769 <|
  consChunk 288 0x800000000006c444d12441cb7ffffffffffc7c70ecb310f7800000000007fe233782998a <|
  consChunk 288 0x7ffffffffffe0a7339bd8ca28000000000040e05f2d5d7ac7ffffffffffb38839134b8b5 <|
  consChunk 288 0x8000000000029df981e345258000000000020a8e629c65aa7ffffffffffd6c5eb342612b <|
  consChunk 288 0x800000000000ad04b3ac7c937ffffffffffd9170b109626d7fffffffffffdff1cb452255 <|
  consChunk 288 0x8000000000003e2f7a8c976d7ffffffffffe846ced20008c8000000000015adfd3c278eb <|
  consChunk 288 0x800000000000ff2167b639b6800000000000614566d28782800000000001ba672579419e <|
  consChunk 288 0x800000ec2ca27cb178a4314080000063fcb600111e5ada507ffffffffffffb921f40796d <|
  consChunk 288 0x8000001ffa60e7ca716bc17080000021e4a0aec1440c389880000052f36d1f723b95b070 <|
  consChunk 288 0x80000001a30d135ff393819a8000000a32369318a6d7f7dc8000000ee01f4555208b6acc <|
  consChunk 288 0x8000000277b288b66404cc358000000386568f6b44bf52f9800000064db5643867b9801a <|
  consChunk 288 0x80000000908e7bb1cb6aa2ad800000011bbeacdd15fa6c968000000066593c5d7f201f46 <|
  consChunk 288 0x80000000c9e0d79272125de78000000005d2e4d798a2f9f8800000010c2f0c32a9dc100b <|
  consChunk 288 0x800000006221e32d5e7ad74b800000003e81b0ea6906a3b4800000001373a23ebf7444c7 <|
  consChunk 288 0x800000000326664e77892df18000000062a5d8791d5e5d38800000000883be5b36aa29a2 <|
  consChunk 288 0x80000000000062385f4e317d8000000000795dbe3139f323800000002c71058962c9f33b <|
  0x80000000006f96ddb7ada5ae800000000069d5af717871098000000000000009fad3f787

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3081` pass. -/
theorem node3081_first : firstCheck 3081 node3081 = true := by
  cega

/-- The fields `13` to `24` of the node `3081` pass. -/
theorem node3081_second : fieldsCheck 13 12 3081 node3081 = true := by
  cega

/-- The stored value of the node `3082`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3082 : ℕ :=
  consChunk 288 0x7fffffffffe8311f928aa1f17fffffffffdb51bf038713fe800000000014ec91d5b338a0 <|
  consChunk 288 0x7ffffffffff5cf10af6b095a80000000000dfe7e5d1e143080000000000ee175b84c73ff <|
  consChunk 288 0x800000000006958acac7e5197ffffffffffc8fb9190ac557800000000007b6b703980bac <|
  consChunk 288 0x7ffffffffffe0b70c6e8a673800000000003ea39c71004d17ffffffffffb5ee0f1ae03a8 <|
  consChunk 288 0x80000000000285c55b821f30800000000001fe2ca122ada77ffffffffffd83c86df7c343 <|
  consChunk 288 0x800000000000a8364f51ab9a7ffffffffffd9fd143aa768a7fffffffffffe78904d0e72b <|
  consChunk 288 0x800000000000362700a95c007ffffffffffe955507aa12a980000000000153a6281d2a1e <|
  consChunk 288 0x800000000000f55fc003cb71800000000000618f04c8045b800000000001b0c08bda05a1 <|
  consChunk 288 0x800000ef891b81b4c33f758080000064fe03a775a57f8a807ffffffffffffc6865c40fc6 <|
  consChunk 288 0x800000207794ee6f52972dd8800000227b64943827e3d080800000546f9d1f9aa48abbd0 <|
  consChunk 288 0x80000001ab9c659ecf1e43568000000a572d5239365723748000000f28ecf4f3ae7d1b6c <|
  consChunk 288 0x8000000280ae4232719b751d80000003948abe091118b6bf800000066b6f64126fa366a7 <|
  consChunk 288 0x80000000938352c15005fad2800000011fada070af963b2b800000006a1764cd770b8883 <|
  consChunk 288 0x80000000ce12ee64cc0f3e0b8000000005c743b6c6b8ae3c800000010fa6acc34d5a13ca <|
  consChunk 288 0x8000000062fbbbfb23ee7115800000003ff1ebb94c1b608c8000000013d1fe2a0cd6de7c <|
  consChunk 288 0x80000000033e40f53e1487d38000000064cc6656e8685fba80000000087524ff15981260 <|
  consChunk 288 0x800000000000628b8512aeeb8000000000792f39b9034cb5800000002cfdc081a098ba65 <|
  0x80000000006e28597e92f1778000000000686c58a44d80148000000000000009f5f52e9b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3082` pass. -/
theorem node3082_first : firstCheck 3082 node3082 = true := by
  cega

/-- The fields `13` to `24` of the node `3082` pass. -/
theorem node3082_second : fieldsCheck 13 12 3082 node3082 = true := by
  cega

/-- The stored value of the node `3083`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3083 : ℕ :=
  consChunk 288 0x7fffffffffe8f26ddc166d827fffffffffdcc28a3e1ae17e800000000013cf6990b5f64f <|
  consChunk 288 0x7ffffffffff61bf0f94428e280000000000d7a3ace045bca80000000000e657f5ab49f35 <|
  consChunk 288 0x800000000006613cfa3aab767ffffffffffca5fe9e605d6080000000000768c8f056887c <|
  consChunk 288 0x7ffffffffffe0e2922ec384a800000000003c3105cf192a07ffffffffffb891ae704035a <|
  consChunk 288 0x8000000000026b5e5ab5d456800000000001f016ea14a55c7ffffffffffd9d29f05f4450 <|
  consChunk 288 0x800000000000a2f50ef936637ffffffffffdb03cd0738c247fffffffffffef1b4259e6bb <|
  consChunk 288 0x8000000000002e1048142a7b7ffffffffffea76b8e4324a98000000000014b4ae4d85f13 <|
  consChunk 288 0x800000000000eae69942fe9a8000000000006164d74fbd85800000000001a59b59517166 <|
  consChunk 288 0x800000f2805a8971dc57bdc080000065d797b8ddc361bde07ffffffffffffd30b2cc274a <|
  consChunk 288 0x80000020e7860030bb970e388000002303947c614398c36080000055c99834295eafb700 <|
  consChunk 288 0x80000001b36857284ddc4e328000000a77f9c4764995ae628000000f6b62f0295dc013d8 <|
  consChunk 288 0x8000000288a46fc6c29a8baa80000003a1478948b58d3dac80000006867eedef5ad9b47c <|
  consChunk 288 0x80000000963979786a78f389800000012330e4717a5798b2800000006daa1d7eef052b9c <|
  consChunk 288 0x80000000d1ec9b9fb63d24cc8000000005bc08225758a0eb8000000112ac4af7a0975486 <|
  consChunk 288 0x8000000063af50beb5ba8fc88000000041478cee67c7037580000000142ac3c3702191f5 <|
  consChunk 288 0x8000000003537c26bc6f6f2e8000000066c643a508737cb98000000008663956e45d0b7a <|
  consChunk 288 0x80000000000062c6cfc353358000000000791f2a4f5e8f1b800000002d7a960cc3873372 <|
  0x80000000006c81e1ada54a4180000000006ac18be82977238000000000000009f05c71b6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3083` pass. -/
theorem node3083_first : firstCheck 3083 node3083 = true := by
  cega

/-- The fields `13` to `24` of the node `3083` pass. -/
theorem node3083_second : fieldsCheck 13 12 3083 node3083 = true := by
  cega

/-- The stored value of the node `3084`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3084 : ℕ :=
  consChunk 288 0x7fffffffffe9c69f14e836737fffffffffde51cc0dedf9d0800000000012a044603ecaaa <|
  consChunk 288 0x7ffffffffff6711007f5241a80000000000ceab18625981880000000000ddd6b2e0017e6 <|
  consChunk 288 0x8000000000062796451334a17ffffffffffcbf29743c363680000000000714b192ad767d <|
  consChunk 288 0x7ffffffffffe129b3c5cb51780000000000398b733dd636e7ffffffffffbb7020c58df10 <|
  consChunk 288 0x8000000000024ee4375d4a37800000000001e05c9fbf92c87ffffffffffdb86701ceaf04 <|
  consChunk 288 0x8000000000009d456ab536347ffffffffffdc2a21074c98d7ffffffffffff69f4c6ebae0 <|
  consChunk 288 0x80000000000025f4de108bf67ffffffffffeba99c3faff2780000000000141d6f8d735a9 <|
  consChunk 288 0x800000000000dfc2b110a09a80000000000060c83e96c6798000000000019902ac0c0aa7 <|
  consChunk 288 0x800000f5143c21aae2d48b00800000668b2d3c012e4044b07ffffffffffffdebfe7e94ec <|
  consChunk 288 0x800000214a65f7e952f8d1f8800000237d4022be77cb44c080000057017ba9be35135330 <|
  consChunk 288 0x80000001ba6e639d2e4711258000000a94b095614bb527348000000fa77cf9187a4afc28 <|
  consChunk 288 0x800000028f9b3006f1c2235880000003ac9094147706c518800000069ee557729911cd77 <|
  consChunk 288 0x8000000098b058ae6aaaa29880000001264a68897205cf0d80000000710d5eac2e8730bd <|
  consChunk 288 0x80000000d56cdb5e4923a8018000000005b14b9eff71e39e8000000115432b345edd687a <|
  consChunk 288 0x80000000643e815f66898c0f80000000428206fe09fd82a780000000147dddb577916e5a <|
  consChunk 288 0x800000000365f44b16d0df56800000006892bcb1c3722df48000000008572d5b888d2360 <|
  consChunk 288 0x80000000000062ea0ac644518000000000792e4c42b6c60b800000002de7f75371eff6d9 <|
  0x80000000006bebe3f5641c9c80000000006dec16ec29a3778000000000000009ea090a02

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3084` pass. -/
theorem node3084_first : firstCheck 3084 node3084 = true := by
  cega

/-- The fields `13` to `24` of the node `3084` pass. -/
theorem node3084_second : fieldsCheck 13 12 3084 node3084 = true := by
  cega

/-- The stored value of the node `3085`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3085 : ℕ :=
  consChunk 288 0x7fffffffffeaacc1f8c523c07fffffffffdffdb76c7b6cb18000000000116082384fd0f7 <|
  consChunk 288 0x7ffffffffff6ce0c7a77d04480000000000c5086a4f3130f80000000000d49d58bf96231 <|
  consChunk 288 0x800000000005e8d8bc51dcbc7ffffffffffcdb1d70de6910800000000006bad16e38a8ef <|
  consChunk 288 0x7ffffffffffe18c34423bb6a8000000000036b5fe1f900e17ffffffffffbe862281bca10 <|
  consChunk 288 0x8000000000023079563cc92c800000000001cf0f704b8d447ffffffffffdd56127f1214c <|
  consChunk 288 0x800000000000972c52a286b07ffffffffffdd6ecf668655f7ffffffffffffe0c479b3615 <|
  consChunk 288 0x8000000000001dde0143b5a67ffffffffffecec7aa3e3fdc8000000000013754e4c94bb5 <|
  consChunk 288 0x800000000000d4017774c1bf8000000000005fbb745227598000000000018b03be5dacb3 <|
  consChunk 288 0x800000f7477379a422b23bc0800000671ac99e09fd5288507ffffffffffffe9b646ae3b8 <|
  consChunk 288 0x80000021a082d93fff22569880000023e897f2dea11761788000005817b10f08d56ecd20 <|
  consChunk 288 0x80000001c0adec972d3f29428000000aad6ee30aad16053e8000000fdd4585b2a48c9298 <|
  consChunk 288 0x80000002959ac3f1cb13e6f080000003b66c978cf306b20880000006b4aa178459772646 <|
  consChunk 288 0x800000009ae7f09b9b22387f8000000128fce4530844773780000000743da77cd1e1b97c <|
  consChunk 288 0x80000000d893848cf87bfeaf8000000005a71fc349b3fe0080000001176f79661537ec37 <|
  consChunk 288 0x8000000064ab67ce4e4e012d8000000043a10efa0803a8868000000014cb40da72fd7ecf <|
  consChunk 288 0x800000000375904bda84b798800000006a319362432e17128000000008482b6d2321088b <|
  consChunk 288 0x80000000000062f51d2d73158000000000795d43731b6f31800000002e466d12e94f6ef4 <|
  0x80000000006ef230b789a6048000000000710417d681ea338000000000000009e29b58d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3085` pass. -/
theorem node3085_first : firstCheck 3085 node3085 = true := by
  cega

/-- The fields `13` to `24` of the node `3085` pass. -/
theorem node3085_second : fieldsCheck 13 12 3085 node3085 = true := by
  cega

/-- The stored value of the node `3086`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3086 : ℕ :=
  consChunk 288 0x7fffffffffeba3ce6b3c2bf37fffffffffe1c45b7ccb483080000000001011966abcb9bc <|
  consChunk 288 0x7ffffffffff7327ab80a3cd780000000000bac6b8789c01580000000000cab699727a905 <|
  consChunk 288 0x800000000005a54cf90355087ffffffffffcf9ba935bfef98000000000065b9015c31c40 <|
  consChunk 288 0x7ffffffffffe209ac2ad75a88000000000033b3f9fa262ed7ffffffffffc1d02a7009bbf <|
  consChunk 288 0x800000000002104277edb072800000000001bc43285c9b087ffffffffffdf3f7eaac7fef <|
  consChunk 288 0x80000000000090af2567c6b07ffffffffffded06e24463b48000000000000559c2c57098 <|
  consChunk 288 0x80000000000015d492ecc5527ffffffffffee3dc37049b308000000000012bd09f1b580a <|
  consChunk 288 0x800000000000c7b0f0fd129a8000000000005e417fe055ef8000000000017badc41081ed <|
  consChunk 288 0x800000f91d7798a7fdc5dd808000006788b2229ff220aef07fffffffffffff401cf360af <|
  consChunk 288 0x80000021ea448282602258c08000002445eaf4d96424a8f8800000590ce964bc4cf45320 <|
  consChunk 288 0x80000001c6282b47255593b88000000ac259743e3e7e5116800000100cd4fa7eac8858e8 <|
  consChunk 288 0x800000029aad594802dfde3480000003bee5287b4aa95f2780000006c7da69986c4ab171 <|
  consChunk 288 0x800000009ce0d2942705efcd800000012b4bc48daae640028000000077380628bdba3f41 <|
  consChunk 288 0x80000000db61417e7e52b09180000000059d8e5aeb1636138000000119362eeaf9939ff0 <|
  consChunk 288 0x8000000064f84cc33388bbe78000000044a49ab730ca7b54800000001512ec0ba43483c0 <|
  consChunk 288 0x800000000382419e0fcfcba2800000006ba2fc5456d8348e8000000008395637791e0915 <|
  consChunk 288 0x80000000000062e8093f719e800000000079ac9725c1b54c800000002e969438f22087c0 <|
  0x800000000071e56826c2582d800000000074080f674f37378000000000000009da1a12d5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3086` pass. -/
theorem node3086_first : firstCheck 3086 node3086 = true := by
  cega

/-- The fields `13` to `24` of the node `3086` pass. -/
theorem node3086_second : fieldsCheck 13 12 3086 node3086 = true := by
  cega

/-- The stored value of the node `3087`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3087 : ℕ :=
  consChunk 288 0x7fffffffffecaaa7dd3a551b7fffffffffe3a3a7efaf53ee80000000000eb5048289357f <|
  consChunk 288 0x7ffffffffff79de5efc6fd3d80000000000aff1d37fd576e80000000000c02dfac274ed7 <|
  consChunk 288 0x8000000000055d4171977e357ffffffffffd1add53bcff00800000000005f75b45e8283b <|
  consChunk 288 0x7ffffffffffe2a18b23de63e800000000003088ed02f221d7ffffffffffc54a71b05fae3 <|
  consChunk 288 0x800000000001ee666650a174800000000001a80d827f1f647ffffffffffe140919006378 <|
  consChunk 288 0x80000000000089d3a6a9b1d97ffffffffffe04d6d87b6f0a8000000000000c7fc40a0362 <|
  consChunk 288 0x8000000000000de1098f43097ffffffffffef9bd8aa66d018000000000011f57758f73f5 <|
  consChunk 288 0x800000000000badf98ffa19f8000000000005c5e289ee1ac8000000000016b11c498e049 <|
  consChunk 288 0x800000fa9a6e842b37f7588080000067d760d0c588bc4fe07fffffffffffffdb770e7885 <|
  consChunk 288 0x80000022282a16720baff8908000002495a45ef9fefad6a080000059e21777c796285f30 <|
  consChunk 288 0x80000001cae01b7dc3b111978000000ad39bdb04a2482650800000103650ba26adef3428 <|
  consChunk 288 0x800000029edecfdd53cfbd9480000003c60674b6251540ae80000006d888df6e846e85af <|
  consChunk 288 0x800000009e9c18e6ab3a215d800000012d3b16b8698841748000000079fa1dc07843389a <|
  consChunk 288 0x80000000ddd785b11f368f7080000000059499b2cdf73629800000011a9cf67f43d2a342 <|
  consChunk 288 0x8000000065279c5b17ac5aa980000000458cde1697131c5c800000001554e7d8a221029c <|
  consChunk 288 0x80000000038c041527f6aba7800000006ce79a5f094c8af780000000082ac8bf20cbf051 <|
  consChunk 288 0x80000000000062c2ebce3e9c80000000007a1cad72a59e83800000002ed91a730afc8373 <|
  0x800000000074c41ecc158f2f800000000076f690ed530c7f8000000000000009d08c3b6c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3087` pass. -/
theorem node3087_first : firstCheck 3087 node3087 = true := by
  cega

/-- The fields `13` to `24` of the node `3087` pass. -/
theorem node3087_second : fieldsCheck 13 12 3087 node3087 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
