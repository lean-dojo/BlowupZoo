/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0075
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `696` to `703` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `696` to `703`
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

* `node0696` to `node0703`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0696_first`, `_second` to `node0703_first`, `_second`: the two tests of a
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

/-- The stored value of the node `696`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0696 : ℕ :=
  consChunk 288 0x800000000000023c705bfa0a80000000000005488c9bf87c8000000000000317f4121eae <|
  consChunk 288 0x80000000000001dba668a70e7ffffffffffffe8d67e52b0080000000000002101b3f0451 <|
  consChunk 288 0x7fffffffffffffc77f8943937fffffffffffff8a28d7bb1f80000000000001096f71eb24 <|
  consChunk 288 0x7fffffffffffffacd897603e80000000000000a3e79c9928800000000000018d44e5f7b1 <|
  consChunk 288 0x7ffffffffffffee0d673a5e97fffffffffffffeb77c3348f7fffffffffffffa03a3a81b5 <|
  consChunk 288 0x800000000000001f6f6df5ec7ffffffffffffffebf27518f7fffffffffffffac7f464ef7 <|
  consChunk 288 0x7fffffffffffffde0737b53e7fffffffffffff5a83af61847fffffffffffffd1f818d57d <|
  consChunk 288 0x8000000000000001316e301980000000000000a7df9a51127fffffffffffff735af84bbf <|
  consChunk 288 0x8000000000af00ab5c5d140c8000000003a8640030e025cd80000000000000004ae28a73 <|
  consChunk 288 0x80000000001e1b3041566b9e80000000010091e05d51469d80000000005dcd8476553979 <|
  consChunk 288 0x80000000001262f01937e61f80000000003ef7201542393780000000004393477b525dca <|
  consChunk 288 0x80000000001bb8a1ddf957ac80000000003965de665bc8fb8000000000069a7dd61ce33a <|
  consChunk 288 0x80000000000154ae7c3a7090800000000009b254ddb62c72800000000008c79754b59733 <|
  consChunk 288 0x80000000001172ce21dbe22c8000000000054ca9d2d99ad080000000002d6217f9756ff7 <|
  consChunk 288 0x800000000012da063d4ab6ed80000000000764e02a82218b80000000000145a7c8962489 <|
  consChunk 288 0x80000000000dea6267f967a28000000000113c540949ae208000000000017a56f6ac0786 <|
  consChunk 288 0x800000000000004c916f811b8000000000017049f35b3105800000000007f17955268f4b <|
  0x800000000000ac4ce73678ab8000000000008fba74a185de800000000000000046a166f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `696` pass. -/
theorem node0696_first : firstCheck 696 node0696 = true := by
  cega

/-- The fields `13` to `24` of the node `696` pass. -/
theorem node0696_second : fieldsCheck 13 12 696 node0696 = true := by
  cega

/-- The stored value of the node `697`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0697 : ℕ :=
  consChunk 288 0x800000000000023ed6cd8e068000000000000564407dbf728000000000000315b699ef0f <|
  consChunk 288 0x80000000000001dc5871f28e7ffffffffffffe80424d8ef5800000000000021298ce1b69 <|
  consChunk 288 0x7fffffffffffffbd383777827fffffffffffff8a742fce13800000000000010e6f5967c0 <|
  consChunk 288 0x7fffffffffffffaca21c30f380000000000000ab835a79a9800000000000018e7065461e <|
  consChunk 288 0x7ffffffffffffedbd977cf067fffffffffffffeb629a49427fffffffffffffa7d6a42b0d <|
  consChunk 288 0x8000000000000026d0aca1137ffffffffffffffa1ad156a17fffffffffffffad332b061a <|
  consChunk 288 0x7fffffffffffffe2fcf98be47fffffffffffff5d7c4788347fffffffffffffd05edf977d <|
  consChunk 288 0x8000000000000006d8a2e40180000000000000a93054d29a7fffffffffffff6e51858924 <|
  consChunk 288 0x8000000000b15b3b6fe1471f8000000003a88860e08b7c248000000000000006cadae570 <|
  consChunk 288 0x80000000001fc02b73ee074d800000000101241eb34a0a6480000000005bd49150ec5f4e <|
  consChunk 288 0x800000000012522eeaf697ba8000000000404da537ca00e2800000000041d2bf36e137ed <|
  consChunk 288 0x80000000001d0d55098bf8db8000000000385a08f42791d1800000000006ab038bc043a3 <|
  consChunk 288 0x80000000000156ba1689b073800000000008b6e1bb32ce0f800000000008e5c7a566dd52 <|
  consChunk 288 0x800000000011cd16ac6413838000000000053b40b0bfb4cc80000000002dc5bd7459c66a <|
  consChunk 288 0x8000000000121360914da6a38000000000077228572ea598800000000001900f3649254e <|
  consChunk 288 0x80000000000dd38c9f66c591800000000011ada17b7d67b48000000000015482d01ab0de <|
  consChunk 288 0x800000000000004e6bc9a5c280000000000171c8cd1ba3e180000000000842d4f32c66c7 <|
  0x800000000000acb97d797f5a8000000000008fc53ef52710800000000000000047ae62ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `697` pass. -/
theorem node0697_first : firstCheck 697 node0697 = true := by
  cega

/-- The fields `13` to `24` of the node `697` pass. -/
theorem node0697_second : fieldsCheck 13 12 697 node0697 = true := by
  cega

/-- The stored value of the node `698`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0698 : ℕ :=
  consChunk 288 0x80000000000002413ea27fbd80000000000005808ddd144e80000000000003132b923c90 <|
  consChunk 288 0x80000000000001dcee0a4b777ffffffffffffe72e4735a368000000000000214f5d4f410 <|
  consChunk 288 0x7fffffffffffffb2bf0513fb7fffffffffffff8ada6077bd800000000000011356f386d5 <|
  consChunk 288 0x7fffffffffffffac97fa296380000000000000b318217bcd800000000000018f6328fed6 <|
  consChunk 288 0x7ffffffffffffed712c5aa057fffffffffffffeb477333057fffffffffffffafb12c4802 <|
  consChunk 288 0x800000000000002e3524c4977ffffffffffffff55930e7ab7fffffffffffffae0dce9091 <|
  consChunk 288 0x7fffffffffffffe808049a3a7fffffffffffff60d61b270a7fffffffffffffcec087be41 <|
  consChunk 288 0x800000000000000c9fbdda7d80000000000000aa392b024e7fffffffffffff69724eaaf2 <|
  consChunk 288 0x8000000000b3ba44916b60198000000003a8b7fc92620cbe800000000000000d6094b870 <|
  consChunk 288 0x80000000002171e9a97daf7c800000000101ade14d718713800000000059ded8f1188786 <|
  consChunk 288 0x8000000000123ee4ea3a08408000000000419d3257997d358000000000400fb2c227e714 <|
  consChunk 288 0x80000000001e654149c68d30800000000037402c506a0c8a800000000006ce033b7ee5bb <|
  consChunk 288 0x80000000000158d4ad9f9ea7800000000007c8d603e6f5ff80000000000900f3f574d708 <|
  consChunk 288 0x8000000000122ceb1a4db7d1800000000005290331c9cc6280000000002e175e463e4004 <|
  consChunk 288 0x80000000001145eecc8d52c08000000000077f976eb548a7800000000001e6179412b168 <|
  consChunk 288 0x80000000000db1d2a2494e2980000000001218abb5c766f78000000000013528e4611ce0 <|
  consChunk 288 0x8000000000000050531d7a298000000000017ccefcbd68d68000000000089bdb9919c164 <|
  0x800000000000ad269137279d8000000000008fd0ed7f9f37800000000000000048bde136

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `698` pass. -/
theorem node0698_first : firstCheck 698 node0698 = true := by
  cega

/-- The fields `13` to `24` of the node `698` pass. -/
theorem node0698_second : fieldsCheck 13 12 698 node0698 = true := by
  cega

/-- The stored value of the node `699`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0699 : ℕ :=
  consChunk 288 0x8000000000000243a6779837800000000000059d770b78d480000000000003105156253e <|
  consChunk 288 0x80000000000001dd65b5d2887ffffffffffffe654f1a0acb80000000000002173245caa7 <|
  consChunk 288 0x7fffffffffffffa815850c4b7fffffffffffff8b5bdb9a57800000000000011825bf3c72 <|
  consChunk 288 0x7fffffffffffffacbae05f6880000000000000baa45ecb8580000000000001901b62535b <|
  consChunk 288 0x7ffffffffffffed28565c1617fffffffffffffeb25e4606e7fffffffffffffb7c8348e72 <|
  consChunk 288 0x80000000000000359a2014c67ffffffffffffff07b76598d7fffffffffffffaf0fb0aeb1 <|
  consChunk 288 0x7fffffffffffffed25ffa6bb7fffffffffffff64916b40347fffffffffffffcd1d167fe1 <|
  consChunk 288 0x8000000000000012836897e980000000000000aaf836ac507fffffffffffff64c12a0bdb <|
  consChunk 288 0x8000000000b61d31c965d0a28000000003a8f47d44d29f36800000000000001408dd6d48 <|
  consChunk 288 0x800000000023300cdfe1de9a8000000001022fd745ec63b3800000000057ebfe040af87c <|
  consChunk 288 0x800000000012292063263a34800000000042e59424e4a2a980000000003e4a51f5965504 <|
  consChunk 288 0x80000000001fbf9a3e4d0ac380000000003618c5c3a481fe800000000007037b1c89f1e4 <|
  consChunk 288 0x8000000000015afc6bf516e6800000000006e8e6dd76a2cf80000000000919360cd621c6 <|
  consChunk 288 0x800000000012925295736c80800000000005161fc15d6e3f80000000002e566d634f8d19 <|
  consChunk 288 0x80000000001072ff56da86f58000000000078d2d33db9471800000000002470d712035b4 <|
  consChunk 288 0x80000000000d8562ed08ba0b8000000000127ca92627eb4c8000000000011c43b39d75d7 <|
  consChunk 288 0x800000000000005247cfdbeb800000000001911b344a731b800000000008fc6cb162b496 <|
  0x800000000000ad942274aecb8000000000008fdda36e6726800000000000000049cfd728

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `699` pass. -/
theorem node0699_first : firstCheck 699 node0699 = true := by
  cega

/-- The fields `13` to `24` of the node `699` pass. -/
theorem node0699_second : fieldsCheck 13 12 699 node0699 = true := by
  cega

/-- The stored value of the node `700`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0700 : ℕ :=
  consChunk 288 0x80000000000002460da7c41580000000000005baff33c665800000000000030d256f734d <|
  consChunk 288 0x80000000000001ddbe921b637ffffffffffffe578269e67480000000000002194d5e9088 <|
  consChunk 288 0x7fffffffffffff9d3cdc1b727fffffffffffff8bf944de08800000000000011cdaafea8c <|
  consChunk 288 0x7fffffffffffffad0baee50580000000000000c2261d8f4b800000000000019097bbc7a8 <|
  consChunk 288 0x7ffffffffffffece341a191f7fffffffffffffeafd84dfd67fffffffffffffc01a528ca0 <|
  consChunk 288 0x800000000000003cfca6fdca7fffffffffffffeb830c6d687fffffffffffffb03925038a <|
  consChunk 288 0x7ffffffffffffff2549603907fffffffffffff68ae7967977fffffffffffffcb74934fa8 <|
  consChunk 288 0x800000000000001880130bb780000000000000ab6bcca9d07fffffffffffff6041d345dc <|
  consChunk 288 0x8000000000b883c6ed0db3e58000000003a93eb6cdfc04bc800000000000001ac050ec1c <|
  consChunk 288 0x800000000024fa4e1cd08ffe800000000102aa4c7d6f27a1800000000055fbe996859691 <|
  consChunk 288 0x80000000001210eba60531fd80000000004426743364fc4e80000000003c82fbc4816dd7 <|
  consChunk 288 0x8000000000211b84939e3bca800000000034e479afd6a0918000000000074b5c9e85fd8b <|
  consChunk 288 0x8000000000015d2f9f04eba680000000000617b3ba81c3818000000000092ea6e9cc365f <|
  consChunk 288 0x800000000012fd4b325497bd80000000000502c8ff0d835380000000002e827c0fd4c931 <|
  consChunk 288 0x80000000000f9be4be4422168000000000079aea17090084800000000002b2305b75e619 <|
  consChunk 288 0x80000000000d4e82b09be513800000000012d8db7b03921180000000000109c286039883 <|
  consChunk 288 0x80000000000000544a48e819800000000001ae5975b77b8d8000000000096453d49dafec <|
  0x800000000000ae02311c86348000000000008feb681fc1d880000000000000004ae4383b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `700` pass. -/
theorem node0700_first : firstCheck 700 node0700 = true := by
  cega

/-- The fields `13` to `24` of the node `700` pass. -/
theorem node0700_second : fieldsCheck 13 12 700 node0700 = true := by
  cega

/-- The stored value of the node `701`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0701 : ℕ :=
  consChunk 288 0x800000000000024874892e1b80000000000005d92a9413288000000000000309a457089f <|
  consChunk 288 0x80000000000001ddf884d46e7ffffffffffffe497dbe3359800000000000021b4574bd09 <|
  consChunk 288 0x7fffffffffffff923599f2937fffffffffffff8cb3809e81800000000000012174049d2b <|
  consChunk 288 0x7fffffffffffffad8b880ebb80000000000000c99aeb81068000000000000190d77b2e46 <|
  consChunk 288 0x7ffffffffffffeca21491a4d7fffffffffffffeacded103b7fffffffffffffc8a66641e1 <|
  consChunk 288 0x80000000000000445972b3267fffffffffffffe671a3d1c67fffffffffffffb18a491f52 <|
  consChunk 288 0x7ffffffffffffff7918072f77fffffffffffff6d2d93a1927fffffffffffffc9c70864fa <|
  consChunk 288 0x800000000000001e91f134cf80000000000000ab9286bab47fffffffffffff5bf7e10329 <|
  consChunk 288 0x8000000000baee336d80c7e08000000003a9968387cd88b680000000000000218354fb43 <|
  consChunk 288 0x800000000026d087c7ef804b8000000001031d17233ce7fa8000000000540ed1cda7c5db <|
  consChunk 288 0x800000000011f64c828e6a738000000000455f4fce20044780000000003aba42fe4ce0d5 <|
  consChunk 288 0x80000000002278125c404359800000000033a416a36a1dac800000000007a5904d57886d <|
  consChunk 288 0x8000000000015f6ca471fd0680000000000555c75de21a5d800000000009415d3d3613e3 <|
  consChunk 288 0x8000000000136dc99b85159e800000000004ef359a1944ee80000000002e9b3cb9472b9a <|
  consChunk 288 0x80000000000ec1f384217bfc800000000007a8ced72247fc80000000000326b21dd28061 <|
  consChunk 288 0x80000000000d0d8dbf41aecf8000000000132c91e3324f3d800000000000fd8a640ba9fc <|
  consChunk 288 0x80000000000000565af41570800000000001d42342f07b49800000000009d348751dff7a <|
  0x800000000000ae70bd69e7e18000000000008ffa1e862ad180000000000000004bfaf745

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `701` pass. -/
theorem node0701_first : firstCheck 701 node0701 = true := by
  cega

/-- The fields `13` to `24` of the node `701` pass. -/
theorem node0701_second : fieldsCheck 13 12 701 node0701 = true := by
  cega

/-- The stored value of the node `702`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0702 : ℕ :=
  consChunk 288 0x800000000000024adc773f2b80000000000005f7fe84933a8000000000000305c966e0ef <|
  consChunk 288 0x80000000000001de1442400b7ffffffffffffe3b3f9dd456800000000000021d17eeab09 <|
  consChunk 288 0x7fffffffffffff86ffb3b7547fffffffffffff8d8bb61b418000000000000125ef42c5da <|
  consChunk 288 0x7fffffffffffffae3bd2641e80000000000000d0ffd4e6718000000000000190da86032e <|
  consChunk 288 0x7ffffffffffffec64ef99e8f7fffffffffffffea96b6b9117fffffffffffffd16b9c5a85 <|
  consChunk 288 0x800000000000004bacec78cf7fffffffffffffe14935181c7fffffffffffffb3030293ad <|
  consChunk 288 0x7ffffffffffffffcda8720737fffffffffffff720f1474cb7fffffffffffffc81482cd19 <|
  consChunk 288 0x8000000000000024b4fc3cf280000000000000ab6b463c667fffffffffffff57e6c1055f <|
  consChunk 288 0x8000000000bd5d0dc9dc1f678000000003a9fad80806242280000000000000284e1a567d <|
  consChunk 288 0x800000000028b2b88471af43800000000103879f69187bb3800000000052252fb5253c9b <|
  consChunk 288 0x800000000011d944fd19f83a8000000000468f7933b0d560800000000038f0e7d8b3a372 <|
  consChunk 288 0x800000000023d442e56714608000000000325890e49849bb80000000000811f9d56c4942 <|
  consChunk 288 0x80000000000161b1d3d61985800000000004a39a6cb27bc5800000000009516db3ed849e <|
  consChunk 288 0x800000000013e3b908495d5a800000000004db9fa725011680000000002ea0824224bcae <|
  consChunk 288 0x80000000000de68199810216800000000007b6dc12de2f7b800000000003a3b6984c64b7 <|
  consChunk 288 0x80000000000cc2f5632315e7800000000013772aa811f28c800000000000f77720f0e25f <|
  consChunk 288 0x80000000000000587a404f2a80000000000202000e3104ec80000000000a48edc49c99d1 <|
  0x800000000000aedfc8425d8780000000000090098ca30d6e80000000000000004d14062d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `702` pass. -/
theorem node0702_first : firstCheck 702 node0702 = true := by
  cega

/-- The fields `13` to `24` of the node `702` pass. -/
theorem node0702_second : fieldsCheck 13 12 702 node0702 = true := by
  cega

/-- The stored value of the node `703`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0703 : ℕ :=
  consChunk 288 0x800000000000024d47a59f59800000000000061781486db680000000000003018f022f96 <|
  consChunk 288 0x80000000000001de1328cd537ffffffffffffe2cc5e15b44800000000000021ec16d6835 <|
  consChunk 288 0x7fffffffffffff7b9aa232647fffffffffffff8e8343fe43800000000000012a4956cde3 <|
  consChunk 288 0x7fffffffffffffaf1e2a269580000000000000d85179a8508000000000000190a14658c5 <|
  consChunk 288 0x7ffffffffffffec2bee14a5b7fffffffffffffea577c83067fffffffffffffda695ada36 <|
  consChunk 288 0x8000000000000052f33afd947fffffffffffffdc0bf861957fffffffffffffb4a305aa52 <|
  consChunk 288 0x80000000000000022d7c2eab7fffffffffffff7753567a8f7fffffffffffffc65d120174 <|
  consChunk 288 0x800000000000002ae4f7303d80000000000000aaf52f45c17fffffffffffff5411baf33e <|
  consChunk 288 0x8000000000bfd1388075e4f18000000003aa6a0939ff89af800000000000002f1ca3d291 <|
  consChunk 288 0x80000000002aa0fd75218bc1800000000103e8ff898bee378000000000503fa6da7c6ad4 <|
  consChunk 288 0x800000000011b9d50d372684800000000047b623177d8fb880000000003727c80c87e467 <|
  consChunk 288 0x8000000000252f06621b29f780000000003102f78d8fcf44800000000008907acce592df <|
  consChunk 288 0x80000000000163fd6abb7e6580000000000401969afe7aee8000000000095eecf2546367 <|
  consChunk 288 0x8000000000145efb8af9b064800000000004c8438b12eca980000000002e923bfce8d50d <|
  consChunk 288 0x80000000000d0ae71bff3005800000000007c511e338ea7680000000000428549b9a7ca0 <|
  consChunk 288 0x80000000000c6f3e41f20c70800000000013b814133a680c800000000000f75c3b812356 <|
  consChunk 288 0x800000000000005aa8a0107980000000000237660da84f4080000000000ac4d2e7fa5221 <|
  0x800000000000af4f5369571980000000000090197392ac0780000000000000004e2f55eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `703` pass. -/
theorem node0703_first : firstCheck 703 node0703 = true := by
  cega

/-- The fields `13` to `24` of the node `703` pass. -/
theorem node0703_second : fieldsCheck 13 12 703 node0703 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
