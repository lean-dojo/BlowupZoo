/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0369
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3048` to `3055` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3048` to `3055`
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

* `node3048` to `node3055`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3048_first`, `_second` to `node3055_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3048`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3048 : ℕ :=
  consChunk 288 0x7ffffffffff66d08f22a248f7fffffffffef959e517cbe7080000000000bed1cb176f5ed <|
  consChunk 288 0x7ffffffffffc538304652e4780000000000643f29392e2d6800000000005cc180ad2c749 <|
  consChunk 288 0x80000000000273ded356c6d57ffffffffffef9a71c295239800000000003b618e0bec53c <|
  consChunk 288 0x7fffffffffffdb8ab913621d800000000001bde7071f7d117ffffffffffdeb189d7ccf68 <|
  consChunk 288 0x8000000000011da75e6e2775800000000000ace8925700917ffffffffffea80d53696dbe <|
  consChunk 288 0x800000000000642f1a3e156a7fffffffffff32ea41e2f5f57fffffffffff9708974025ea <|
  consChunk 288 0x800000000000720fee248ee17fffffffffff3940428aa3fb8000000000006a5a284530ff <|
  consChunk 288 0x800000000000869800a5a81e7fffffffffffe12b3a5377c880000000000089cb0c4ea087 <|
  consChunk 288 0x8000002200a8294aa1eed7488000001161ffe2ea5715a4247fffffffffffd927e2bb038d <|
  consChunk 288 0x800000048c38e98c13d93ee9800000044645cd57ea2320e88000000a99e510d28f6f63b2 <|
  consChunk 288 0x800000002bf749fffc76f975800000018b7b75e933d38a3f80000001bce3d736825936c3 <|
  consChunk 288 0x800000005a0ae0d15a9179a080000000814b3a05a2a5c49880000000c19e356911478c2c <|
  consChunk 288 0x800000000fcae83ffa367fd080000000303e26d8938be5a3800000000485f11e46c64d94 <|
  consChunk 288 0x8000000015bc5ac042e244cd8000000003627eb316f48c3b8000000026e4a53d6862eb75 <|
  consChunk 288 0x8000000011a06af21fcc1bd8800000000620a8171426f2458000000003bc7305c97697b2 <|
  consChunk 288 0x80000000008119b56cab04298000000009d77761565f74db8000000004441673b24be4ff <|
  consChunk 288 0x8000000000003a5ff176aace8000000000878b7d393b18108000000007d64e8fef95dc18 <|
  0x80000000003448a62bca096580000000002f5af5e365013a80000000000000083173f09c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3048` pass. -/
theorem node3048_first : firstCheck 3048 node3048 = true := by
  cega

/-- The fields `13` to `24` of the node `3048` pass. -/
theorem node3048_second : fieldsCheck 13 12 3048 node3048 = true := by
  cega

/-- The stored value of the node `3049`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3049 : ℕ :=
  consChunk 288 0x7ffffffffff59a9909c0a1b07fffffffffee334448509c8480000000000cd75567b1ee18 <|
  consChunk 288 0x7ffffffffffbfbaac2a020ba800000000006c75bf507635a800000000006510e0e25e3b7 <|
  consChunk 288 0x800000000002adf49138af677ffffffffffedded20db0c92800000000004008a670b6941 <|
  consChunk 288 0x7fffffffffffd0809445c02b800000000001e45f01db06337ffffffffffdc0a9eeeca02e <|
  consChunk 288 0x800000000001372e427d8885800000000000bd6cff5b83cf7ffffffffffe9026a0f836e9 <|
  consChunk 288 0x8000000000006998d9738ca87fffffffffff1f95508d3a167fffffffffff92efc80f1cf1 <|
  consChunk 288 0x800000000000773b11056c3a7fffffffffff2917ffbbdb1880000000000074c4b9994e38 <|
  consChunk 288 0x80000000000090c1cb3a8fe17fffffffffffe329ea3aacb180000000000097082aa13ddc <|
  consChunk 288 0x80000025bff68f1a08eb20608000001333854601d4fb80007fffffffffffd90d46973e3e <|
  consChunk 288 0x800000050c303077aaa7f9d580000004c38afe90f5e733198000000bcd7a215e090cdc20 <|
  consChunk 288 0x800000003142c284b60f079780000001b5e84be47c1c3d4580000001f10cd193532d5b9d <|
  consChunk 288 0x80000000641ea52292853989800000008f42e6e9c83219f080000000d83ef6935b1c2010 <|
  consChunk 288 0x8000000011ae1f2a3c34898680000000350d8761d4efc0918000000005306aecf2ad33e9 <|
  consChunk 288 0x800000001856b87c4c30aa47800000000398378d0f69fb5f800000002b41a02a341ed24e <|
  consChunk 288 0x800000001378cbc897e7b6f38000000006e2075f448aa7b880000000040c420258665ffa <|
  consChunk 288 0x800000000081bc9c492fb933800000000b0c80750e2169c680000000048ce13af1944a91 <|
  consChunk 288 0x8000000000003bb0e7bb31dd800000000089e45ecf672c758000000008a31b3f8f03fa9b <|
  0x8000000000377100c0afa56e80000000003271668e25d61f80000000000000085027df46

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3049` pass. -/
theorem node3049_first : firstCheck 3049 node3049 = true := by
  cega

/-- The fields `13` to `24` of the node `3049` pass. -/
theorem node3049_second : fieldsCheck 13 12 3049 node3049 = true := by
  cega

/-- The stored value of the node `3050`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3050 : ℕ :=
  consChunk 288 0x7ffffffffff4c15e2821a7f87fffffffffecc68b2d00f00e80000000000dc6813a49c6c4 <|
  consChunk 288 0x7ffffffffffba09f3d99dc748000000000074e89d45e3083800000000006da86f631e2fa <|
  consChunk 288 0x800000000002ea12ba98905e7ffffffffffec0fae96bc4128000000000044cecab995dad <|
  consChunk 288 0x7fffffffffffc486fa53a1018000000000020beb0ca35ac87ffffffffffd950103e1f465 <|
  consChunk 288 0x800000000001516dbe826727800000000000ce99896b50677ffffffffffe77c0b8db4d79 <|
  consChunk 288 0x8000000000006f15013883b67fffffffffff0b780d367e017fffffffffff8f0bb2c128da <|
  consChunk 288 0x8000000000007c37681d769d7fffffffffff189e698a384b8000000000007fa406063f16 <|
  consChunk 288 0x8000000000009b195b96c8797fffffffffffe57d342a2d0d800000000000a4da8a52442e <|
  consChunk 288 0x80000029d102847c8815b5888000001527fe49e7ec56fc247fffffffffffd913911e04f1 <|
  consChunk 288 0x80000005970dfc634b358a80800000054c5f030fd1efb82e8000000d1cffe794fe01442c <|
  consChunk 288 0x8000000037197b36e5aa2f4980000001e3cc9b6e2e3397c9800000022a3d3d4634b647bd <|
  consChunk 288 0x800000006f11da861c3750b6800000009e68567f7c47a9b180000000f1068dcac21c9557 <|
  consChunk 288 0x8000000013c169442ad5e433800000003a384d22fac2ec568000000005f5adfeb49432e8 <|
  consChunk 288 0x800000001b33ab337beee56c8000000003ce10f5e5aaf1ea800000002fffb92db50c144b <|
  consChunk 288 0x800000001574f518fd8c4f238000000007b7a4b790e72347800000000461206decaa1bab <|
  consChunk 288 0x80000000008286679a130baf800000000c61bf18ff092a348000000004d6a5879332a685 <|
  consChunk 288 0x8000000000003d06eb2af9c980000000008be3a5bb4f5f0380000000097ede05451b797a <|
  0x80000000003aa5a1b298f6dc80000000003594a4f3062a6780000000000000086e003887

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3050` pass. -/
theorem node3050_first : firstCheck 3050 node3050 = true := by
  cega

/-- The fields `13` to `24` of the node `3050` pass. -/
theorem node3050_second : fieldsCheck 13 12 3050 node3050 = true := by
  cega

/-- The stored value of the node `3051`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3051 : ℕ :=
  consChunk 288 0x7ffffffffff3e23905faa5bd7fffffffffeb511226aa9e2780000000000eb9683487cf88 <|
  consChunk 288 0x7ffffffffffb42bac9cffdd4800000000007d8e5f4a44e3480000000000767f39cc79ef6 <|
  consChunk 288 0x80000000000327fbf2825fab7ffffffffffea2e9ee0314db8000000000049ae7b6bb4fe0 <|
  consChunk 288 0x7fffffffffffb7a0db726b16800000000002345d77b554ac7ffffffffffd684d7f42abe4 <|
  consChunk 288 0x8000000000016c46cf234ee5800000000000e05e2c9238797ffffffffffe5ef875cb1e2a <|
  consChunk 288 0x800000000000749db2ebf3e77ffffffffffef6a4b1f580ff7fffffffffff8b6594539ba0 <|
  consChunk 288 0x80000000000080fa74cfc4037fffffffffff07e98091728b8000000000008aeec22ca190 <|
  consChunk 288 0x800000000000a591445b1d577fffffffffffe8257c7637a6800000000000b3369444d455 <|
  consChunk 288 0x8000002e356a7c59d3edf758800000173f7803cf2e0d0dd87fffffffffffd93b3c3945af <|
  consChunk 288 0x800000062d0b853f5e71eb2380000005e11c074c43247c008000000e894611f73c2b5408 <|
  consChunk 288 0x800000003d81f854de3a3443800000021535f9b48e08792a8000000268a37f4b9b12854b <|
  consChunk 288 0x800000007ae8940a8b64db9880000000aec2055b002d07bb800000010c075944e34e3d59 <|
  consChunk 288 0x800000001606c9997ef5e8c9800000003fbf1930b9bf475d8000000006d8b03bd373343c <|
  consChunk 288 0x800000001e5616c5b4854e5d800000000403a7d72150974b80000000352093ec94e6b25d <|
  consChunk 288 0x800000001794bff9c2f1b09f8000000008a2820f850ed6fd8000000004bb1573982b6dbb <|
  consChunk 288 0x800000000083a4dab4ee327d800000000dd8cdde60b4032d800000000520e8981cbc0599 <|
  consChunk 288 0x8000000000003e620655571180000000008d88fdce0fd409800000000a6989b186ddd9f9 <|
  0x80000000003de366100b6c63800000000038c3de65c1fa0b80000000000000088b19f9c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3051` pass. -/
theorem node3051_first : firstCheck 3051 node3051 = true := by
  cega

/-- The fields `13` to `24` of the node `3051` pass. -/
theorem node3051_second : fieldsCheck 13 12 3051 node3051 = true := by
  cega

/-- The stored value of the node `3052`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3052 : ℕ :=
  consChunk 288 0x7ffffffffff2fe262b495e967fffffffffe9d4a6f6cc623e80000000000faeb62d29a17a <|
  consChunk 288 0x7ffffffffffae26413c8f63d80000000000865c94dd80575800000000007f8b296f81d25 <|
  consChunk 288 0x800000000003676ad6d6591d7ffffffffffe83d7f74cb508800000000004ea1a60250ee2 <|
  consChunk 288 0x7fffffffffffa9d3b1901b508000000000025d83b4bb95847ffffffffffd3ac472851cda <|
  consChunk 288 0x800000000001879728363eb5800000000000f2a8729253727ffffffffffe45ed55998fba <|
  consChunk 288 0x8000000000007a2c9f0ac2297ffffffffffee1305aa910a67fffffffffff880689b8f805 <|
  consChunk 288 0x8000000000008579c7378f197ffffffffffef71114a8a661800000000000969a020b40c2 <|
  consChunk 288 0x800000000000b01b112fd61f7fffffffffffeb223e0f079d800000000000c20e9c085141 <|
  consChunk 288 0x80000032ee06f3c027056f2080000019799da79a7f894d987fffffffffffd9846a68817a <|
  consChunk 288 0x80000006ce485769dc1eac7f80000006820311cac0902dce8000001012e0074f8c28799c <|
  consChunk 288 0x800000004481c4c0b022e3b2800000024a297f32259aa8f280000002ac63b197837db3ef <|
  consChunk 288 0x8000000087a4b453acf2192180000000c053be2d069d689380000001294f24dbe465d765 <|
  consChunk 288 0x80000000187fe8bd874a2fab8000000045a1abe81d6952768000000007dc6d960d6b4495 <|
  consChunk 288 0x8000000021c0662510172d0c80000000043896b5e831a685800000003aa4d5f302b80b0e <|
  consChunk 288 0x8000000019d7990761a69af88000000009a38004f631f1dc80000000051a1ea2511e3d10 <|
  consChunk 288 0x8000000000854a2fd9b153a2800000000f7312392bc90efd80000000056b29ef92d1488b <|
  consChunk 288 0x8000000000003fc22b6e186d80000000008ed56b65d11cae800000000b62e7ccaf1c3ec3 <|
  0x80000000004128a7792e4f7b80000000003c0089167a08ea8000000000000008a7510ec5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3052` pass. -/
theorem node3052_first : firstCheck 3052 node3052 = true := by
  cega

/-- The fields `13` to `24` of the node `3052` pass. -/
theorem node3052_second : fieldsCheck 13 12 3052 node3052 = true := by
  cega

/-- The stored value of the node `3053`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3053 : ℕ :=
  consChunk 288 0x7ffffffffff2163c7e35c3627fffffffffe853430021808c800000000010a4fd5110b105 <|
  consChunk 288 0x7ffffffffffa800d946bd9e3800000000008f47d1996e2c98000000000088c11217f97e2 <|
  consChunk 288 0x800000000003a812635adc827ffffffffffe63e7010724358000000000053a1af3182c5d <|
  consChunk 288 0x7fffffffffff9b27941224428000000000028726ad9483737ffffffffffd0ca00aa06310 <|
  consChunk 288 0x800000000001a3397124ffd18000000000010563884b0c2d7ffffffffffe2cc140a18929 <|
  consChunk 288 0x8000000000007fbb0fdd142c7ffffffffffecb32eeac3c2c7fffffffffff84f772576e23 <|
  consChunk 288 0x80000000000089ab1eff76af7ffffffffffee62e935742e4800000000000a29942d1fd61 <|
  consChunk 288 0x800000000000baa765937ccf7fffffffffffee7201181f78800000000000d152ea3db1ba <|
  consChunk 288 0x80000037fad73983cb8d3e108000001bd5b2a40ad6ac02f07fffffffffffd9eee495c8cf <|
  consChunk 288 0x800000077ac7d1284cbe32e2800000072f38e7f5977e5b1080000011ba1dbddaeac3dd74 <|
  consChunk 288 0x800000004c1d437bb11581958000000282a30d55843d63d480000002f596332dfe90e5f2 <|
  consChunk 288 0x800000009545bb35e5345a0280000000d31e54025d44b66a8000000148e69176439cc99c <|
  consChunk 288 0x800000001b2e05fcdc434968800000004bded5f53bee8a9e800000000903da52f6507f2a <|
  consChunk 288 0x8000000025747680db6a88bc80000000046c778ce56def8080000000408c1090cc6c0767 <|
  consChunk 288 0x800000001c3c7b83b3ba2a42800000000abb57323459189b80000000057e2f6040c00255 <|
  consChunk 288 0x800000000087ac075bd8c368800000001131b18fd91e73e68000000005b4e58828ef5682 <|
  consChunk 288 0x8000000000004127321aaddc80000000008fcb3a97ec672e800000000c6a96f42119c23b <|
  0x80000000004477acd225631180000000003f4028d946468a8000000000000008c28658fe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3053` pass. -/
theorem node3053_first : firstCheck 3053 node3053 = true := by
  cega

/-- The fields `13` to `24` of the node `3053` pass. -/
theorem node3053_second : fieldsCheck 13 12 3053 node3053 = true := by
  cega

/-- The stored value of the node `3054`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3054 : ℕ :=
  consChunk 288 0x7ffffffffff12bab6305b4617fffffffffe6cf078fc49a218000000000119ab92589f732 <|
  consChunk 288 0x7ffffffffffa1c34d4de64e6800000000009843c239bebbb800000000009214c55b42ed9 <|
  consChunk 288 0x800000000003e99e746110de7ffffffffffe433d0bc096c18000000000058a77f7b4c99a <|
  consChunk 288 0x7fffffffffff8ba7426aa2c8800000000002b10b2ebb74097ffffffffffcde1f2773117f <|
  consChunk 288 0x800000000001bf058eac222e80000000000118785cd227af7ffffffffffe139846bf6d84 <|
  consChunk 288 0x8000000000008541f58af7fd7ffffffffffeb4c6ff5aa3e17fffffffffff8240d28fbaaf <|
  consChunk 288 0x8000000000008d848c5f40e37ffffffffffed55cceb2de84800000000000aede7b1acd28 <|
  consChunk 288 0x800000000000c5261ff20f6c7ffffffffffff2125552a5b1800000000000e0f1ceffc091 <|
  consChunk 288 0x8000003d5af176c95ca215b08000001e528e91dbdcd38e307fffffffffffda7a19655523 <|
  consChunk 288 0x80000008326f0a08d28901e280000007e8c35293085d60c6800000137f05770ed5e7c058 <|
  consChunk 288 0x80000000545783b5f5ac0a4680000002be94b8a4d6cf4cbc8000000344465cd10709bbb6 <|
  consChunk 288 0x80000000a3c89d006b8defde80000000e71f6755ad821545800000016ad08d74e5412fc3 <|
  consChunk 288 0x800000001e11e9a3660e2bb78000000052746d3327e05f96800000000a51d41e8a8e575b <|
  consChunk 288 0x80000000297383c46362cd1d80000000049ee5b8778e94e58000000046d4af431ce753a9 <|
  consChunk 288 0x800000001ec1eeaddf4c088a800000000bea91ca4a4c5b988000000005e73080427c572a <|
  consChunk 288 0x80000000008b0224c8dd6bc580000000131586b8d439f9508000000005fd962ac75bbc75 <|
  consChunk 288 0x8000000000004290d5c223c48000000000906de5fa39d263800000000d800a0739421164 <|
  0x800000000047c562974fc1888000000000427f1db65301c28000000000000008dcaeae0e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3054` pass. -/
theorem node3054_first : firstCheck 3054 node3054 = true := by
  cega

/-- The fields `13` to `24` of the node `3054` pass. -/
theorem node3054_second : fieldsCheck 13 12 3054 node3054 = true := by
  cega

/-- The stored value of the node `3055`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3055 : ℕ :=
  consChunk 288 0x7ffffffffff03fb8731ff1e17fffffffffe54a3975868e9d8000000000128e51f6e850ff <|
  consChunk 288 0x7ffffffffff9b761841a629480000000000a143459a47ef2800000000009b792a321f932 <|
  consChunk 288 0x8000000000042bb4676c4b347ffffffffffe2203de2672f1800000000005dab91ebdb65f <|
  consChunk 288 0x7fffffffffff7b6025068f81800000000002daf263e27d257ffffffffffcaf84deeb7ea4 <|
  consChunk 288 0x800000000001dad0f8f0843b8000000000012bcdc9e99a4c7ffffffffffdfa9852ba52be <|
  consChunk 288 0x8000000000008ab9f3755e877ffffffffffe9e099bb04f8f7fffffffffff7feab6e2ec93 <|
  consChunk 288 0x80000000000090fc9096bcd87ffffffffffec4b7bd84aafd800000000000bb5a316670e0 <|
  consChunk 288 0x800000000000cf868074b8e77ffffffffffff5ffd08b8b23800000000000f0d7bc35a2a0 <|
  consChunk 288 0x800000430c768f7d5eae391080000020ee9b2ac1bb2058a87fffffffffffdb251e0d3bc8 <|
  consChunk 288 0x80000008f50337c96bcb951280000008ae86d90a8e37ba9880000015614e95e17d0d976c <|
  consChunk 288 0x800000005d3218c54c824bb580000002fde65d18e7594ddb80000003987164d3e23e2e28 <|
  consChunk 288 0x80000000b327a50be322a30c80000000fc513801c748613c800000018f09e29cb1391d77 <|
  consChunk 288 0x80000000212bd8c2e0e192a480000000595f45d6c4af8679800000000bc91237e138ef90 <|
  consChunk 288 0x800000002dbe1700a43b92eb8000000004cf7fe5e000848d800000004d7beb60ff830ced <|
  consChunk 288 0x800000002166057d8d3c940e800000000d3185b2cc8329e3800000000654fffcd08bab42 <|
  consChunk 288 0x80000000008f85035681b60b80000000151f18342df295a9800000000644b7d9745a6fcc <|
  consChunk 288 0x80000000000043feb4698bb7800000000090c1f62674be9f800000000ea2883006d9b88e <|
  0x80000000004b0e09cb6b5d98800000000045b9adc36429d68000000000000008f606b794

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3055` pass. -/
theorem node3055_first : firstCheck 3055 node3055 = true := by
  cega

/-- The fields `13` to `24` of the node `3055` pass. -/
theorem node3055_second : fieldsCheck 13 12 3055 node3055 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
