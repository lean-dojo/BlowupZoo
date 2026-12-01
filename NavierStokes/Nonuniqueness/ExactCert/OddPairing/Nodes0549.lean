/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0537
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4392` to `4399` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4392` to `4399`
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

* `node4392` to `node4399`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4392_first`, `_second` to `node4399_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4392`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4392 : ℕ :=
  consChunk 288 0x800000000000042251a73a1480000000000004dfb94a67647ffffffffffffb059fdbec5d <|
  consChunk 288 0x80000000000001f510579dce7ffffffffffffd945ef2671e7ffffffffffffce65a3702e5 <|
  consChunk 288 0x7ffffffffffffecf7d7e5190800000000000007e59cfed757ffffffffffffe84788c367b <|
  consChunk 288 0x800000000000005ac01ea3007fffffffffffff5900f2676b80000000000000e58509a4bd <|
  consChunk 288 0x7fffffffffffff89121e29617fffffffffffffa261ef5d098000000000000080579346da <|
  consChunk 288 0x7fffffffffffffd32e10990d8000000000000069fca183bd800000000000000faac86c33 <|
  consChunk 288 0x7ffffffffffffff13d7d667f8000000000000044e614eaf17fffffffffffffbe6ca856f6 <|
  consChunk 288 0x7fffffffffffffcbabd425897ffffffffffffff544f3891a7fffffffffffffb9f039dfe9 <|
  consChunk 288 0x80000006151d4fd14708227880000006ddf6969142d29c12800000000000000894a84f81 <|
  consChunk 288 0x8000000109eccf3f413a17a380000001e5042a000016da5180000003de0c966f3cf13960 <|
  consChunk 288 0x800000000b3de7cf129e9b27800000006332c8658c471f4b80000000a762a8dde82b77f2 <|
  consChunk 288 0x8000000016937d6648b0c64a800000002a36dd490ca082f68000000045f4143cdc991026 <|
  consChunk 288 0x8000000007b965980858d47e800000000c081e40fb648b94800000000633b3b34dcc5df6 <|
  consChunk 288 0x8000000006faced3c89096c98000000000450437fe87d24d800000000983eb178d0dd3dc <|
  consChunk 288 0x80000000035bc5687c5477c580000000029379ae22bb5ace80000000017f7e956d6e3ecc <|
  consChunk 288 0x800000000020841db01e76b88000000004086dc06161acab80000000002c126279242b4c <|
  consChunk 288 0x80000000000000003642ff6e800000000024454c78cce9998000000002d1097ea301c05a <|
  0x8000000000088547e4ca37df800000000008866510ea91ad8000000000000000033592c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4392` pass. -/
theorem node4392_first : firstCheck 4392 node4392 = true := by
  cega

/-- The fields `13` to `24` of the node `4392` pass. -/
theorem node4392_second : fieldsCheck 13 12 4392 node4392 = true := by
  cega

/-- The stored value of the node `4393`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4393 : ℕ :=
  consChunk 288 0x80000000000004267b4ce41a80000000000004e6a09d614c7ffffffffffffafd25ee9597 <|
  consChunk 288 0x80000000000001f69a6e4d937ffffffffffffd92d3c45fb67ffffffffffffce432cd303a <|
  consChunk 288 0x7ffffffffffffece73751a99800000000000007ecfff741e7ffffffffffffe83241d7427 <|
  consChunk 288 0x800000000000005aede303c57fffffffffffff588be4d7fc80000000000000e6251d345f <|
  consChunk 288 0x7fffffffffffff88a8742aa87fffffffffffffa20a123edc8000000000000080cadb4ba2 <|
  consChunk 288 0x7fffffffffffffd2f84208fc800000000000006a464ae439800000000000000f854c0ffd <|
  consChunk 288 0x7ffffffffffffff10bbebc48800000000000004517ea6acf7fffffffffffffbe399e29fd <|
  consChunk 288 0x7fffffffffffffcb87b1a0617ffffffffffffff519a7337b7fffffffffffffb9b8a388f4 <|
  consChunk 288 0x800000060fa76dfb4af2208380000006d96fb6eed131672380000000000000089fea40cb <|
  consChunk 288 0x800000010869c304364329d580000001e24acc1b828c60b980000003d95364ee4899bbf1 <|
  consChunk 288 0x800000000b328b06af40ad848000000062cb6c141602f93f80000000a68fc59c5d7e5fa1 <|
  consChunk 288 0x8000000016719fd7194f5ea0800000002a04ab060e9754f48000000045ae8b3ae4c11eed <|
  consChunk 288 0x8000000007af137bef7eea08800000000bf41f113549a804800000000628a4fd960a62d7 <|
  consChunk 288 0x8000000006f0d29c94c76b37800000000044b8d611c76f25800000000976498708a19cc4 <|
  consChunk 288 0x8000000003588f1874753d53800000000290dbe822b2b6cc80000000017f02da11d02072 <|
  consChunk 288 0x800000000021575d6673ab1480000000040747f6b129889480000000002c550d089f7c53 <|
  consChunk 288 0x800000000000000036d6a8e4800000000024a23e51dc58938000000002cf193c917a94cb <|
  0x8000000000088e09fb8dbd7a8000000000088f24c9d864a3800000000000000003363a1c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4393` pass. -/
theorem node4393_first : firstCheck 4393 node4393 = true := by
  cega

/-- The fields `13` to `24` of the node `4393` pass. -/
theorem node4393_second : fieldsCheck 13 12 4393 node4393 = true := by
  cega

/-- The stored value of the node `4394`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4394 : ℕ :=
  consChunk 288 0x800000000000042a761a653080000000000004ed553cc68e7ffffffffffffaf4dab8550e <|
  consChunk 288 0x80000000000001f81402484c7ffffffffffffd915fd0a3ed7ffffffffffffce22d99b5c8 <|
  consChunk 288 0x7ffffffffffffecd76db4262800000000000007f4171c9c87ffffffffffffe81dd2a99d7 <|
  consChunk 288 0x800000000000005b1856233b7fffffffffffff581dea1d8280000000000000e6b9f3c665 <|
  consChunk 288 0x7fffffffffffff88423991e17fffffffffffffa1b6b76cfc80000000000000813a899cd2 <|
  consChunk 288 0x7fffffffffffffd2c5015f1b800000000000006a8c5526f1800000000000000f5ec298dc <|
  consChunk 288 0x7ffffffffffffff0d941f6468000000000000045459163e57fffffffffffffbe07e64438 <|
  consChunk 288 0x7fffffffffffffcb65d35ea27ffffffffffffff4eedef2117fffffffffffffb984d40215 <|
  consChunk 288 0x800000060a2b8c0b8b91f63480000006d4dfdb9bc06103be8000000000000008a94ca47f <|
  consChunk 288 0x8000000106e876ca96650f7c80000001df93a6532601f60c80000003d499f6931a3a377d <|
  consChunk 288 0x800000000b2729c4288f3c4c80000000626416b6388cfaf480000000a5bda972d76a5d5e <|
  consChunk 288 0x80000000164faf1f5a6cefee8000000029d23ccfec087a78800000004568b97ed38c5896 <|
  consChunk 288 0x8000000007a4c5e197d0c373800000000be0498d4066ee1a80000000061d9b07efdf927e <|
  consChunk 288 0x8000000006e6e9ce7464bbd68000000000446f2745bb5656800000000968d13801a179bb <|
  consChunk 288 0x8000000003555655d29b194e80000000028e45d544b6b26a80000000017e7bf7abdeda23 <|
  consChunk 288 0x8000000000222bbfc4a6a8268000000004061f59002853b880000000002c9cbaddfbc1d2 <|
  consChunk 288 0x8000000000000000376df32f800000000024f8b7e0b1bea78000000002cd044d08956df7 <|
  0x80000000000896b9fb79a51680000000000897d25ff894cd80000000000000000336d560

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4394` pass. -/
theorem node4394_first : firstCheck 4394 node4394 = true := by
  cega

/-- The fields `13` to `24` of the node `4394` pass. -/
theorem node4394_second : fieldsCheck 13 12 4394 node4394 = true := by
  cega

/-- The stored value of the node `4395`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4395 : ℕ :=
  consChunk 288 0x800000000000042e420addf680000000000004f3d6f9f4b47ffffffffffffaecbe773aad <|
  consChunk 288 0x80000000000001f97d34d7a17ffffffffffffd9002e5ebfa7ffffffffffffce04a78953e <|
  consChunk 288 0x7ffffffffffffecc87acaacb800000000000007fae286b9b7ffffffffffffe80a3ab29fd <|
  consChunk 288 0x800000000000005b3f92f89e7fffffffffffff57b6ddae0580000000000000e743a5896c <|
  consChunk 288 0x7fffffffffffff87df64e38f7fffffffffffffa167e171558000000000000081a6bb6e9f <|
  consChunk 288 0x7fffffffffffffd2945aef13800000000000006acec00943800000000000000f37330b0f <|
  consChunk 288 0x7ffffffffffffff0a61699d080000000000000456f0629457fffffffffffffbdd7806b40 <|
  consChunk 288 0x7fffffffffffffcb462334fc7ffffffffffffff4c4b987997fffffffffffffb954c145ec <|
  consChunk 288 0x8000000604aa5b4fbf68aa1a80000006d047a8c22d8724bd8000000000000008b0b7c594 <|
  consChunk 288 0x80000001056918e6f2843c7280000001dcdf0ad7e2e10c8580000003cfe0dbd63afe59f2 <|
  consChunk 288 0x800000000b1bc66fd226ae0c8000000061fcdc0a2611740080000000a4ec71b6cacf7906 <|
  consChunk 288 0x80000000162db4beb9f8044f80000000299fa0edd779e423800000004522b12af0fc881b <|
  consChunk 288 0x80000000079a7d0da7a8e5c3800000000bcca3070348de5c80000000061299136db7fafe <|
  consChunk 288 0x8000000006dd1516d3509e9c80000000004426bb1292d19780000000095b8449c525a79f <|
  consChunk 288 0x8000000003521d0f1afebe4c80000000028bb756cb63950980000000017dea8ed0fbd23a <|
  consChunk 288 0x80000000002300b02df3c0b7800000000404f3fd8dc4fc4b80000000002ce95f535a9651 <|
  consChunk 288 0x80000000000000003808f1a9800000000025489def34c4cd8000000002cacb1e62fdd8e7 <|
  0x8000000000089f57b962d765800000000008a06da80024a0800000000000000003376473

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4395` pass. -/
theorem node4395_first : firstCheck 4395 node4395 = true := by
  cega

/-- The fields `13` to `24` of the node `4395` pass. -/
theorem node4395_second : fieldsCheck 13 12 4395 node4395 = true := by
  cega

/-- The stored value of the node `4396`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4396 : ℕ :=
  consChunk 288 0x8000000000000431df441fcc80000000000004fa25d361e77ffffffffffffae4d13e4462 <|
  consChunk 288 0x80000000000001fad641f4d07ffffffffffffd8ebcb414c47ffffffffffffcde8921bbc2 <|
  consChunk 288 0x7ffffffffffffecba5d159738000000000000080162c73497ffffffffffffe7f7780aebc <|
  consChunk 288 0x800000000000005b63bbeca77fffffffffffff57568e2c4180000000000000e7c25bb20d <|
  consChunk 288 0x7fffffffffffff877fe4a78f7fffffffffffffa11d8fe5c680000000000000820f976db1 <|
  consChunk 288 0x7fffffffffffffd2665628d3800000000000006b0d91c225800000000000000f0ea39282 <|
  consChunk 288 0x7ffffffffffffff0724db8108000000000000045944c3e617fffffffffffffbda8696516 <|
  consChunk 288 0x7fffffffffffffcb288644de7ffffffffffffff49b574b687fffffffffffffb9285a8b5a <|
  consChunk 288 0x80000005ff24a6b4187096df80000006cba7d9b4cd4066f38000000000000008b613b9df <|
  consChunk 288 0x8000000103ebe1a4d95cd85f80000001da2d5ae75eb4263b80000003cb28bbe1ae6b2bd6 <|
  consChunk 288 0x800000000b1063ede790b043800000006195d3f1fd66606c80000000a41c4260717453db <|
  consChunk 288 0x80000000160bbb8e875fe32080000000296ce800fcb5e36a8000000044dc87a207cd7b1f <|
  consChunk 288 0x800000000790395c385005ce800000000bb931751b170ecc800000000607a2d0af4486fb <|
  consChunk 288 0x8000000006d3557e39893731800000000043df15b549c26e80000000094e654d487ae27c <|
  consChunk 288 0x80000000034ee56882e5533580000000028930663527d05780000000017d4f5eeae4ba30 <|
  consChunk 288 0x800000000023d59c9b93255b800000000403c62dbe0f7cd180000000002d3ae892519d07 <|
  consChunk 288 0x800000000000000038a7b80780000000002591dd7c9875de8000000002c86e594f72bf25 <|
  0x800000000008a7e30c6e7edf800000000008a8f678f407c080000000000000000337e735

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4396` pass. -/
theorem node4396_first : firstCheck 4396 node4396 = true := by
  cega

/-- The fields `13` to `24` of the node `4396` pass. -/
theorem node4396_second : fieldsCheck 13 12 4396 node4396 = true := by
  cega

/-- The stored value of the node `4397`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4397 : ℕ :=
  consChunk 288 0x80000000000004354dfbcd37800000000000050041d838907ffffffffffffadd131088c1 <|
  consChunk 288 0x80000000000001fc1f6e0fd37ffffffffffffd8d8ce067537ffffffffffffcdce940005c <|
  consChunk 288 0x7ffffffffffffecad12b1af080000000000000807989456c7ffffffffffffe7e58860a37 <|
  consChunk 288 0x800000000000005b84f55cab7fffffffffffff56fcc6640880000000000000e83644f79d <|
  consChunk 288 0x7fffffffffffff8723a5ec447fffffffffffffa0d7c0ba878000000000000082754648fe <|
  consChunk 288 0x7fffffffffffffd23af99405800000000000006b48d279e0800000000000000ee51b1e25 <|
  consChunk 288 0x7ffffffffffffff03df8c9578000000000000045b569df9c7fffffffffffffbd7a9c8303 <|
  consChunk 288 0x7fffffffffffffcb0cdfa4917ffffffffffffff472d8bfc67fffffffffffffb8ff8bdffc <|
  consChunk 288 0x80000005f99b2e03584384ee80000006c7011d8e5cec1fcc8000000000000008b949915e <|
  consChunk 288 0x80000001027107594ad129cf80000001d77ef43b526faf6c80000003c67236b743dd1963 <|
  consChunk 288 0x800000000b0504ff417caad680000000612f1530ea63c8b880000000a34d3deb248a1b67 <|
  consChunk 288 0x8000000015e9cdd083086c3980000000293a21d0a800827b8000000044965137b1b0a074 <|
  consChunk 288 0x800000000785fb3a9a4cd7f4800000000ba5fa4eb46ce69b8000000005fcbbb9e575d405 <|
  consChunk 288 0x8000000006c9ac081b21739780000000004397c1c53e7307800000000941767abe377e9a <|
  consChunk 288 0x80000000034bb17564d1b3ac800000000286b10b829ec0bb80000000017cab1b38df5bba <|
  consChunk 288 0x800000000024a9fa2040b95f800000000402962b29cca50180000000002d9140fe43ce8d <|
  consChunk 288 0x8000000000000000394a5a51800000000025d4712594f26b8000000002c5eebf4bc81447 <|
  0x800000000008b05bcfc5f821800000000008b16caddd126f800000000000000003385d84

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4397` pass. -/
theorem node4397_first : firstCheck 4397 node4397 = true := by
  cega

/-- The fields `13` to `24` of the node `4397` pass. -/
theorem node4397_second : fieldsCheck 13 12 4397 node4397 = true := by
  cega

/-- The stored value of the node `4398`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4398 : ℕ :=
  consChunk 288 0x80000000000004388e59652280000000000005062b0896e37ffffffffffffad583ffa458 <|
  consChunk 288 0x80000000000001fd58f2095a7ffffffffffffd8c731bfe5a7ffffffffffffcdb6a8aa9de <|
  consChunk 288 0x7ffffffffffffeca09a453128000000000000080d846c61e7ffffffffffffe7d46a03287 <|
  consChunk 288 0x800000000000005ba35fba917fffffffffffff56a956f2b680000000000000e89f892507 <|
  consChunk 288 0x7fffffffffffff86ca9b456c7fffffffffffffa09671cb768000000000000082d7eab616 <|
  consChunk 288 0x7fffffffffffffd2124ef84a800000000000006b80874827800000000000000ebaa2e894 <|
  consChunk 288 0x7ffffffffffffff00928a7e38000000000000045d26331ee7fffffffffffffbd4e158a77 <|
  consChunk 288 0x7fffffffffffffcaf3136c9c7ffffffffffffff44b5d3c8b7fffffffffffffb8da423279 <|
  consChunk 288 0x80000005f40e83d699c616c680000006c253f6b7703408ca8000000000000008ba4474e4 <|
  consChunk 288 0x8000000100f8b30040f872a380000001d4d41f62540afb2180000003c1bdc91d9cce359f <|
  consChunk 288 0x800000000af9abab1be7e83e8000000060c8b07363c4210e80000000a27f7d9ef43d4aad <|
  consChunk 288 0x8000000015c7f3635a5e1c948000000029075a4ac876e3538000000044501d229e410f0d <|
  consChunk 288 0x80000000077bc31d60176e0d800000000b9301841a66826f8000000005f1e67a5c2237e0 <|
  consChunk 288 0x8000000006c01956dbaba6c3800000000043506055db7576800000000934b8fc1a34fbfd <|
  consChunk 288 0x80000000034882f3847844c68000000002843950d2c1246380000000017bfe4545cc884a <|
  consChunk 288 0x8000000000257d486582c9c280000000040163f43c8cb24180000000002dec50583b7683 <|
  consChunk 288 0x800000000000000039f0ece28000000000261065a13b17498000000002c34d094cbcba7c <|
  0x800000000008b8c1e2d8129d800000000008b9d02609395180000000000000000338c742

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4398` pass. -/
theorem node4398_first : firstCheck 4398 node4398 = true := by
  cega

/-- The fields `13` to `24` of the node `4398` pass. -/
theorem node4398_second : fieldsCheck 13 12 4398 node4398 = true := by
  cega

/-- The stored value of the node `4399`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4399 : ℕ :=
  consChunk 288 0x800000000000043ba05bd12a800000000000050be1396f587fffffffffffface2446b7cf <|
  consChunk 288 0x80000000000001fe82e9c92b7ffffffffffffd8b6f375b527ffffffffffffcda0cdbddbf <|
  consChunk 288 0x7ffffffffffffec94f3cb410800000000000008132645b737ffffffffffffe7c41cca7e1 <|
  consChunk 288 0x800000000000005bbf1294b97fffffffffffff565c1e7adc80000000000000e8fe3e7cd1 <|
  consChunk 288 0x7fffffffffffff8674c2bb0b7fffffffffffffa059a26bec8000000000000083379ab1bd <|
  consChunk 288 0x7fffffffffffffd1ec66c380800000000000006bb4add460800000000000000e8f479553 <|
  consChunk 288 0x7fffffffffffffefd3ece4fe8000000000000045eb362c787fffffffffffffbd22d29177 <|
  consChunk 288 0x7fffffffffffffcadb0983057ffffffffffffff42501f7827fffffffffffffb8b86ee9b8 <|
  consChunk 288 0x80000005ee7ef59dc8c324c680000006bda0a4655e5c56628000000000000008b8f277d1 <|
  consChunk 288 0x80000000ff82f7dc8ed139db80000001d22d02d592fb431f80000003bd0bb86c7d26a9f2 <|
  consChunk 288 0x800000000aee58d2a2a03f29800000006062acb7197a51ce80000000a1b30bef9ffc1684 <|
  consChunk 288 0x8000000015a63080973136ee8000000028d49760111cbcdc800000004409f29310bd2db4 <|
  consChunk 288 0x8000000007719174e1c85b84800000000b8048ccc1d185998000000005e724847a0d8ec9 <|
  consChunk 288 0x8000000006b69d67d7cba99d80000000004308b42d69bd3a8000000009282c739bac55b3 <|
  consChunk 288 0x8000000003455b16dd840960800000000281c9360be9e57280000000017b4914caf4d4ff <|
  consChunk 288 0x8000000000264f1384500f668000000004002f15c23f2bb780000000002e4bfc5a094ebd <|
  consChunk 288 0x80000000000000003a9b846880000000002645dc471028bd8000000002c089cddf48ec43 <|
  0x800000000008c11525c7c78c800000000008c220c17a46ea80000000000000000339244e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4399` pass. -/
theorem node4399_first : firstCheck 4399 node4399 = true := by
  cega

/-- The fields `13` to `24` of the node `4399` pass. -/
theorem node4399_second : fieldsCheck 13 12 4399 node4399 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
