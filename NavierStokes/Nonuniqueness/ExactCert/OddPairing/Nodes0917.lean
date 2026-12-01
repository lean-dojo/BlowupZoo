/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0905
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7336` to `7343` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7336` to `7343`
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

* `node7336` to `node7343`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7336_first`, `_second` to `node7343_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7336`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7336 : ℕ :=
  consChunk 288 0x7ffffffffffff2497588ff3a7fffffffffffdc1687a913c28000000000002a385b2b7380 <|
  consChunk 288 0x7ffffffffffff6fd3b410e6e80000000000008a084d5a9a480000000000005b228de8011 <|
  consChunk 288 0x800000000000034e678552227ffffffffffffea667485a5b800000000000029b4ffa0215 <|
  consChunk 288 0x80000000000000969ab5009380000000000001be8a9dd5407ffffffffffffafedc0cbb18 <|
  consChunk 288 0x800000000000022b2381ed90800000000000012ca92683047ffffffffffffea7d705310b <|
  consChunk 288 0x7fffffffffffffff49ee49d27ffffffffffffe0983400adb8000000000000100b1fd5e17 <|
  consChunk 288 0x7fffffffffffff876117c8968000000000000037e25d176b80000000000001910a31bcdc <|
  consChunk 288 0x800000000000019aad016b347fffffffffffff27c98d9a7080000000000000c701f0e394 <|
  consChunk 288 0x80000004661d7648b7801188800000034046db5b914f9a337fffffffffffff414f022c57 <|
  consChunk 288 0x8000000095e4d8b5e4abbf1880000000bb62a9f2e356230c80000001d76d0bc0c858395a <|
  consChunk 288 0x800000000655c5c89f05c726800000002ce33d064be641268000000062c1bf433f16fc1d <|
  consChunk 288 0x8000000008c1c9557765f6ca8000000016ff12778a9f667d800000002434815dcb4c2663 <|
  consChunk 288 0x80000000032b9948e9a0460b8000000007070d17482598888000000002a1543fc4272754 <|
  consChunk 288 0x80000000042aa79668befc7980000000002bf6b9d32ad3bc8000000005b7d9dde8068dfe <|
  consChunk 288 0x80000000019f145b4bb2481c8000000001a900c526ea3e70800000000076f8dcbb38d294 <|
  consChunk 288 0x8000000000227325e5d458fe800000000288c144f96334df800000000018f9aa791683c2 <|
  consChunk 288 0x800000000000004c916f811b80000000001666c74f87fdbc80000000010b23da84d9013f <|
  0x80000000000e783e268a69f880000000000e90180e6eecab80000000000000004c0c9991

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7336` pass. -/
theorem node7336_first : firstCheck 7336 node7336 = true := by
  cega

/-- The fields `13` to `24` of the node `7336` pass. -/
theorem node7336_second : fieldsCheck 13 12 7336 node7336 = true := by
  cega

/-- The stored value of the node `7337`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7337 : ℕ :=
  consChunk 288 0x7ffffffffffff271dc665ee97fffffffffffdcca88c89f42800000000000299bf1a46ed2 <|
  consChunk 288 0x7ffffffffffff71d1ce6b7b0800000000000086ec8c7feb480000000000005a01ca1f152 <|
  consChunk 288 0x8000000000000333ef8e5a457ffffffffffffeb0509a243c800000000000029d7738b780 <|
  consChunk 288 0x8000000000000090eff2f0f180000000000001c44c1894c57ffffffffffffb131525cbf2 <|
  consChunk 288 0x800000000000021c5cf0e959800000000000012a79d0e0947ffffffffffffeb88a296eb7 <|
  consChunk 288 0x800000000000000bd0f95f297ffffffffffffe0e6b3bb42280000000000000ffabf920f0 <|
  consChunk 288 0x7fffffffffffff92293a654c800000000000003921b1df32800000000000018e648cc705 <|
  consChunk 288 0x800000000000019996655d987fffffffffffff28540fcf7280000000000000baabb3d1fd <|
  consChunk 288 0x800000045ebafbfbdf2959d4800000033ef237b566fe58997fffffffffffff4e50cf4615 <|
  consChunk 288 0x8000000094f709e105280b7880000000baecd626900e82e980000001d6a3e17b376ddbd0 <|
  consChunk 288 0x8000000006494254c9f7a832800000002ccb1e0901f4f4ec8000000062ad3826319e868a <|
  consChunk 288 0x8000000008c075681d77cb518000000017047d79c21bd7058000000023ee46d28ed546e0 <|
  consChunk 288 0x800000000329e8344589e6308000000006f2a57786d7810c80000000029c45add122ead4 <|
  consChunk 288 0x80000000042c843a6c79afc080000000002bc024b991e62b8000000005b661ed1f70ac7d <|
  consChunk 288 0x800000000198559bb3c810ce8000000001a952fe405ae49e80000000007713ded509da0d <|
  consChunk 288 0x800000000022324f8997c248800000000285a7a7852049258000000000185db5bea251a7 <|
  consChunk 288 0x800000000000004ac3ad548880000000001548b4d1c30dd880000000010e3fb103b6f47c <|
  0x80000000000e61a7d963b2a380000000000e795e912b44f880000000000000004ae8ecc4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7337` pass. -/
theorem node7337_first : firstCheck 7337 node7337 = true := by
  cega

/-- The fields `13` to `24` of the node `7337` pass. -/
theorem node7337_second : fieldsCheck 13 12 7337 node7337 = true := by
  cega

/-- The stored value of the node `7338`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7338 : ℕ :=
  consChunk 288 0x7ffffffffffff297615d5f797fffffffffffdd76d79283dc80000000000029045a359835 <|
  consChunk 288 0x7ffffffffffff73ba48cc5cd800000000000083faebb63d9800000000000058ff907ae5f <|
  consChunk 288 0x800000000000031b0241f53b7ffffffffffffeb979951b8480000000000002a045baec8d <|
  consChunk 288 0x800000000000008af59e407f80000000000001ca29a0a6f67ffffffffffffb26d54235a4 <|
  consChunk 288 0x800000000000020de03fb7f180000000000001288284773a7ffffffffffffec8308eba35 <|
  consChunk 288 0x800000000000001808017c557ffffffffffffe133e15bd9880000000000000fe52b6957a <|
  consChunk 288 0x7fffffffffffff9ca3d786528000000000000039a7753763800000000000018bce900034 <|
  consChunk 288 0x800000000000019840df505e7fffffffffffff29604733b880000000000000aeb5b375d4 <|
  consChunk 288 0x80000004576f90f424fbbff3800000033dafef30ed1044c07fffffffffffff5af692fa51 <|
  consChunk 288 0x80000000940af73715f5f29280000000ba7815d11e9fee8380000001d5daf0cefb0d7a2d <|
  consChunk 288 0x80000000063cef0406bfe8c2800000002cb400ba2ea5fbb5800000006297ffb9e67a27d4 <|
  consChunk 288 0x8000000008bfa3ae0b48ea4880000000170937d5a98f565f8000000023a85ff87d67b82d <|
  consChunk 288 0x80000000032844f023ef34838000000006de631464a856c58000000002975e3a9a1c8c1e <|
  consChunk 288 0x80000000042e6c24d700d11480000000002b8c948390ff618000000005b47b02486e2116 <|
  consChunk 288 0x800000000191c98c885822b38000000001a9a6e1bf8790f58000000000774bf83611dfc3 <|
  consChunk 288 0x800000000021f2df841003b18000000002824b8f9dd9682d800000000017d22fad301284 <|
  consChunk 288 0x80000000000000490224756c8000000000143015129edb1a800000000111687efc6b5376 <|
  0x80000000000e4b0ee16d40ef80000000000e62a198bc398b800000000000000049c84606

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7338` pass. -/
theorem node7338_first : firstCheck 7338 node7338 = true := by
  cega

/-- The fields `13` to `24` of the node `7338` pass. -/
theorem node7338_second : fieldsCheck 13 12 7338 node7338 = true := by
  cega

/-- The stored value of the node `7339`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7339 : ℕ :=
  consChunk 288 0x7ffffffffffff2ba2b057cbe7fffffffffffde1bc9f858698000000000002871616972fa <|
  consChunk 288 0x7ffffffffffff758e0e5dfe78000000000000813183413ec8000000000000581a38a17f4 <|
  consChunk 288 0x80000000000003038f875f787ffffffffffffec1eb70cc7580000000000002a3aea96a7b <|
  consChunk 288 0x8000000000000084b29ee01880000000000001d01ca3a78d7ffffffffffffb3a1f034eea <|
  consChunk 288 0x80000000000001ffaed1f2d78000000000000126bf7a846e7ffffffffffffed6d36772ff <|
  consChunk 288 0x8000000000000023ec478c227ffffffffffffe17fe719bac80000000000000fcaaf43f47 <|
  consChunk 288 0x7fffffffffffffa6cf0321ab80000000000000397d9a63fb8000000000000189472471a2 <|
  consChunk 288 0x8000000000000196ab35e2277fffffffffffff2ae6292d6980000000000000a321d34bb6 <|
  consChunk 288 0x80000004503bcc4611ae9c37800000033c8036637b13d31e7fffffffffffff673d65261c <|
  consChunk 288 0x800000009320c2e0f913f04780000000ba0493a9a6a78eb180000001d512a29f04405127 <|
  consChunk 288 0x800000000630cd61ea1b8b10800000002c9deec35207792b8000000062822b16782759ea <|
  consChunk 288 0x8000000008bf54f3c0e2c7fd80000000170d437e229f691d800000002362dc1a773894d0 <|
  consChunk 288 0x800000000326afe3863210948000000006ca4bf3b2568e588000000002929f0d8eae2286 <|
  consChunk 288 0x8000000004305dd22b156a0b80000000002b5ba850435bb08000000005b2269608f71de5 <|
  consChunk 288 0x80000000018b71be28a4810b8000000001a9fc838d028e42800000000077a1a0f2bbc1f4 <|
  consChunk 288 0x800000000021b40282bfecd280000000027eaef1699d7343800000000017576df69343a7 <|
  consChunk 288 0x80000000000000474c792e048000000000131df72f0861928000000001149c43addda675 <|
  0x80000000000e34748c7e113580000000000e4be27f3fd38d800000000000000048aaacbb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7339` pass. -/
theorem node7339_first : firstCheck 7339 node7339 = true := by
  cega

/-- The fields `13` to `24` of the node `7339` pass. -/
theorem node7339_second : fieldsCheck 13 12 7339 node7339 = true := by
  cega

/-- The stored value of the node `7340`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7340 : ℕ :=
  consChunk 288 0x7ffffffffffff2da5d68cc397fffffffffffdeb9b1aab54780000000000027e2d6ec0305 <|
  consChunk 288 0x7ffffffffffff774df4d267780000000000007e8e8b86c55800000000000057503a8335c <|
  consChunk 288 0x80000000000002ed88755f9e7ffffffffffffec9aecead5d80000000000002a7a68e3935 <|
  consChunk 288 0x800000000000007e2d3f7a0f80000000000001d61f7ce1ba7ffffffffffffb4cf45a4189 <|
  consChunk 288 0x80000000000001f1ca44a78280000000000001252d14d0b27ffffffffffffee47b559dab <|
  consChunk 288 0x800000000000002f7baf0ece7ffffffffffffe1cae80a6d780000000000000fab97ce4b1 <|
  consChunk 288 0x7fffffffffffffb0a8fcc0cc8000000000000038ada6288a8000000000000186cd3f59e5 <|
  consChunk 288 0x8000000000000194d4a580b27fffffffffffff2cddabd46d8000000000000097f1dd26d3 <|
  consChunk 288 0x8000000449204103c26b8815800000033b6341789de4d3a47fffffffffffff7322e860e6 <|
  consChunk 288 0x8000000092388e0f5da7b42780000000b992784f8f0b9e3980000001d44b5ccd239765b3 <|
  consChunk 288 0x800000000624dedeb03a6c89800000002c88f0f8f2499d7480000000626bcf34914d9d2f <|
  consChunk 288 0x8000000008bf89bd817a5671800000001710a2c36695d08080000000231dc9f07ca646a3 <|
  consChunk 288 0x8000000003252970ccdd85f88000000006b665d3e3e4194180000000028e092673625624 <|
  consChunk 288 0x80000000043257bb3e11e96f80000000002b2d07c44349508000000005af665feb97efc4 <|
  consChunk 288 0x8000000001854f8c9be155558000000001aa53f7a0c8f21c800000000078153b71bcb403 <|
  consChunk 288 0x80000000002174f4cfa646c180000000027ad3eb080d3491800000000016edbf1a56acdc <|
  consChunk 288 0x8000000000000045a252a5db800000000012135a4c824ec5800000000117d8f335b56355 <|
  0x80000000000e1dda14eeb58480000000000e35228ae98bd4800000000000000047902784

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7340` pass. -/
theorem node7340_first : firstCheck 7340 node7340 = true := by
  cega

/-- The fields `13` to `24` of the node `7340` pass. -/
theorem node7340_second : fieldsCheck 13 12 7340 node7340 = true := by
  cega

/-- The stored value of the node `7341`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7341 : ℕ :=
  consChunk 288 0x7ffffffffffff2f81aa18df37fffffffffffdf50dcc27c7780000000000027588ce82cc0 <|
  consChunk 288 0x7ffffffffffff78fac3dac0c80000000000007c1054e5f1c800000000000056a0259bc30 <|
  consChunk 288 0x80000000000002d8deeefd837ffffffffffffed0cbe006eb80000000000002ac22e73ca7 <|
  consChunk 288 0x80000000000000776b5b2f3780000000000001dc2d2b31047ffffffffffffb5f56de4ea3 <|
  consChunk 288 0x80000000000001e4343ca2d08000000000000123c7de8fcc7ffffffffffffef130a41d78 <|
  consChunk 288 0x800000000000003ab49320617ffffffffffffe215021a08580000000000000f8830f6e97 <|
  consChunk 288 0x7fffffffffffffba30400321800000000000003740cdf69480000000000001845fe33adf <|
  consChunk 288 0x8000000000000192bcd19ea57fffffffffffff2f3ede0d6a800000000000008d276f0765 <|
  consChunk 288 0x80000004421d74a1bffeffd1800000033a593c4e1f5bfccf7fffffffffffff7ea534df5e <|
  consChunk 288 0x800000009152768b4d11420d80000000b921e791471bbe6080000001d3857d0291c34810 <|
  consChunk 288 0x80000000061924ac9e99a7f6800000002c750e75e034a31a800000006254ff096ad0dcd3 <|
  consChunk 288 0x8000000008c04207776c778a80000000171357aba4a8ba4c8000000022d936ce3af3d467 <|
  consChunk 288 0x800000000323b1f27003406c8000000006a2b5f41cccd5e68000000002899d51d21529f7 <|
  consChunk 288 0x800000000434583e3dc0c6c180000000002b00615c909adc8000000005ac3c26e65a3492 <|
  consChunk 288 0x80000000017f6416c4bcfd578000000001aaad4e93d3ca1c800000000078a71133af4d8f <|
  consChunk 288 0x80000000002135027fb680f0800000000276bcb5ea4c00a28000000000169567b279f029 <|
  consChunk 288 0x8000000000000044035acae6800000000011112f36a8ccf380000000011b1c715188eebb <|
  0x80000000000e0740a20058bc80000000000e1e62ee6c5b3d8000000000000000469ed94c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7341` pass. -/
theorem node7341_first : firstCheck 7341 node7341 = true := by
  cega

/-- The fields `13` to `24` of the node `7341` pass. -/
theorem node7341_second : fieldsCheck 13 12 7341 node7341 = true := by
  cega

/-- The stored value of the node `7342`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7342 : ℕ :=
  consChunk 288 0x7ffffffffffff313838a3bd07fffffffffffdfe1967d45a080000000000026d257536443 <|
  consChunk 288 0x7ffffffffffff7a953d893fd800000000000079b53e98e4e800000000000056089727336 <|
  consChunk 288 0x80000000000002c585344ca37ffffffffffffed74a90b3d880000000000002b119ac077d <|
  consChunk 288 0x80000000000000707290e76080000000000001e240fee7d87ffffffffffffb71482e0b67 <|
  consChunk 288 0x80000000000001d6ee2eb46680000000000001228c8d63ae7ffffffffffffefcfb87accd <|
  consChunk 288 0x80000000000000459596d45a7ffffffffffffe25e503740b80000000000000f60c441e2c <|
  consChunk 288 0x7fffffffffffffc3639795178000000000000035401bd3e38000000000000181fe210038 <|
  consChunk 288 0x800000000000019063b495767fffffffffffff320201cf7f8000000000000082c3e704ac <|
  consChunk 288 0x800000043b33d7110d23011b80000003396243c4b38198747fffffffffffff89c2c14ad8 <|
  consChunk 288 0x80000000906e94d63a342d5b80000000b8b2fe97b0cdfef480000001d2c154d11a18a3b1 <|
  consChunk 288 0x80000000060d9fa9f3c3bf7f800000002c624c0745433cff80000000623dca01d880eb80 <|
  consChunk 288 0x8000000008c17d1c04006fee8000000017156362b1b5298d8000000022952e1008a25d5e <|
  consChunk 288 0x80000000032249b8189f22d880000000068f40ef6b204c348000000002855c2676020196 <|
  consChunk 288 0x8000000004365d8babe5b3b780000000002ad5670a38071a8000000005a8a99a21459612 <|
  consChunk 288 0x800000000179b03d0417993a8000000001ab0892b7adc7e58000000000795751249477fe <|
  consChunk 288 0x800000000020f38625f63f3f8000000002726b9ba5f46d508000000000164e9f1832acee <|
  consChunk 288 0x80000000000000426f3e3b478000000000101859dc3222e480000000011e648c94b12308 <|
  0x80000000000df0a949337f9a80000000000e07a4ca547777800000000000000045b3a1b4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7342` pass. -/
theorem node7342_first : firstCheck 7342 node7342 = true := by
  cega

/-- The fields `13` to `24` of the node `7342` pass. -/
theorem node7342_second : fieldsCheck 13 12 7342 node7342 = true := by
  cega

/-- The stored value of the node `7343`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7343 : ℕ :=
  consChunk 288 0x7ffffffffffff32cb85b01857fffffffffffe06c27e7a64680000000000026500b4be2ce <|
  consChunk 288 0x7ffffffffffff7c1e25ca7098000000000000777bae8e18880000000000005588315d3c9 <|
  consChunk 288 0x80000000000002b36d7f8e9f7ffffffffffffedd32ad943480000000000002b680e0b52a <|
  consChunk 288 0x80000000000000694871321580000000000001e85650d99b7ffffffffffffb82ca4627c0 <|
  consChunk 288 0x80000000000001c9f92e65838000000000000121780203657fffffffffffff07e458c743 <|
  consChunk 288 0x80000000000000501d7a7c497ffffffffffffe2a6ec4458980000000000000f35974e82d <|
  consChunk 288 0x7fffffffffffffcc422d83028000000000000032b48e5fee800000000000017fa718e122 <|
  consChunk 288 0x800000000000018dc9908b597fffffffffffff351fa370d28000000000000078c851eb46 <|
  consChunk 288 0x800000043463be52ab4f325380000003387e61c39db8afa17fffffffffffff947a4db373 <|
  consChunk 288 0x800000008f8cfb44993a001580000000b845d35eb4a9825580000001d1ff28079cf3021c <|
  consChunk 288 0x800000000602505c4725fa03800000002c50ac0a540290d88000000062263b3234ed3cb3 <|
  consChunk 288 0x8000000008c33989379ad1ce800000001716c5e110d8df35800000002251b8e7251113e1 <|
  consChunk 288 0x800000000320f104c431f3c880000000067c0ab3594c030c800000000281460c790768ca <|
  consChunk 288 0x800000000438659bb948e25280000000002aabc9fbe34ea58000000005a4b03ab17bac3c <|
  consChunk 288 0x80000000017434a7d9c796e98000000001ab65c65972d67380000000007a260f7d10f7b6 <|
  consChunk 288 0x800000000020afe6ac99655780000000026de2f051bec9ec800000000016198c0e4c2c18 <|
  consChunk 288 0x8000000000000040e5ac2fb280000000000f29b1fb7dfac1800000000121aefb66bef389 <|
  0x80000000000dda15106dd08380000000000df0e92f3004b2800000000000000044ca3eb5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7343` pass. -/
theorem node7343_first : firstCheck 7343 node7343 = true := by
  cega

/-- The fields `13` to `24` of the node `7343` pass. -/
theorem node7343_second : fieldsCheck 13 12 7343 node7343 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
