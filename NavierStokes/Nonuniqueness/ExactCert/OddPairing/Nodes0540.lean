/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0528
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4320` to `4327` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4320` to `4327`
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

* `node4320` to `node4327`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4320_first`, `_second` to `node4327_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4320`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4320 : ℕ :=
  consChunk 288 0x8000000000000188c46e40a5800000000000017fe851adc47ffffffffffffea88d7e1a04 <|
  consChunk 288 0x80000000000000f989e5dce37ffffffffffffed26e504bab7ffffffffffffea2d5f168e3 <|
  consChunk 288 0x7fffffffffffff75a0623ca1800000000000003bf5d9ff887fffffffffffff4768e5e680 <|
  consChunk 288 0x800000000000002ad26f06c07fffffffffffffb91f939b23800000000000006470260e74 <|
  consChunk 288 0x7fffffffffffffc790700bf67fffffffffffffdf7f599ef28000000000000037ffaa554c <|
  consChunk 288 0x7fffffffffffffeb9840864480000000000000377049d179800000000000000b9c19b99a <|
  consChunk 288 0x7ffffffffffffff8f215fc0780000000000000224b2c14517fffffffffffffd98eab3be5 <|
  consChunk 288 0x7fffffffffffffeb9bfd301e7ffffffffffffffc9aa50cee7fffffffffffffdfe4a126c5 <|
  consChunk 288 0x8000000748aefdc29dd3a54c80000007b8715aafff9640a0800000000000000257945014 <|
  consChunk 288 0x80000001882817d445b8ca2b80000002b5735aa140079e798000000517b316e7ebb67413 <|
  consChunk 288 0x800000000e8a567d9a71759180000000832bebcab9648e3f80000000edd2a1e00693ec6d <|
  consChunk 288 0x800000001e2d4075c1208e1280000000356c593d278eedc18000000057617ab4dc7ae1d0 <|
  consChunk 288 0x800000000a8ca97e1ab691178000000011ea2dbccd5ff3538000000008f0c4dfb10a236a <|
  consChunk 288 0x800000000b553027212a1bc4800000000078f83392d94441800000000ee34674518ef133 <|
  consChunk 288 0x800000000431df7c0e44c1d78000000003ee39b85067ea4f8000000001d18c2b533022e9 <|
  consChunk 288 0x800000000015c046a5b4e4038000000004539c0a6fb5430280000000002f74bb59de05e9 <|
  consChunk 288 0x800000000000000023a70a1080000000000d8b3436948ada8000000002babd3ff4b1dbf9 <|
  0x8000000000082cd0fa81dab08000000000082cc67ab0afe5800000000000000002a7303d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4320` pass. -/
theorem node4320_first : firstCheck 4320 node4320 = true := by
  cega

/-- The fields `13` to `24` of the node `4320` pass. -/
theorem node4320_second : fieldsCheck 13 12 4320 node4320 = true := by
  cega

/-- The stored value of the node `4321`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4321 : ℕ :=
  consChunk 288 0x800000000000019560d65f0b800000000000018ee1b5a33b7ffffffffffffe99476a58a4 <|
  consChunk 288 0x80000000000000fea1202ef37ffffffffffffecbafb2aae47ffffffffffffe99acf127cd <|
  consChunk 288 0x7fffffffffffff72995ef5e1800000000000003d2ed6f2e67fffffffffffff43b93e1236 <|
  consChunk 288 0x800000000000002be28a49b17fffffffffffffb731490e5b8000000000000066e576b3ef <|
  consChunk 288 0x7fffffffffffffc637bcb2a77fffffffffffffde4fea838b800000000000003985764bf5 <|
  consChunk 288 0x7fffffffffffffeb2d58527d80000000000000388d697be5800000000000000bd1c40f5f <|
  consChunk 288 0x7ffffffffffffff8d8970d1e8000000000000022e48b10687fffffffffffffd8fa0b73f0 <|
  consChunk 288 0x7fffffffffffffeb10a353b87ffffffffffffffc8c7e41717fffffffffffffdf4d06420e <|
  consChunk 288 0x800000074601e1d611b5608480000007b72cbc4fac60a88c800000000000000262d5e36a <|
  consChunk 288 0x800000018642dd5f11fb0a8480000002b2a58e512aa428d08000000514268397d287817a <|
  consChunk 288 0x800000000e7d8914b83048e08000000082aac700aec8e2ed80000000ecb2b15ba1e3a695 <|
  consChunk 288 0x800000001e1ccab48e2ad77f8000000035508ea68cc1bea3800000005728494e3a4918f9 <|
  consChunk 288 0x800000000a83e0abb34ded548000000011daf0c74f1bfd0d8000000008ea3bfdc25a98fe <|
  consChunk 288 0x800000000b4070d74f919fc8800000000077f2dfcad3c6aa800000000ed03f1b3353d664 <|
  consChunk 288 0x80000000042bfbc3fbbc4e8b8000000003e63269f2d53c608000000001ce8dfc470e71f1 <|
  consChunk 288 0x800000000015b4ce83b9b63a800000000452936e0459782580000000002f34e8ac152056 <|
  consChunk 288 0x800000000000000023bdac2880000000000d747c93375d728000000002bba8dacbf85b53 <|
  0x8000000000082de91cd66f4e8000000000082ddfded8935f800000000000000002aa1d40

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4321` pass. -/
theorem node4321_first : firstCheck 4321 node4321 = true := by
  cega

/-- The fields `13` to `24` of the node `4321` pass. -/
theorem node4321_second : fieldsCheck 13 12 4321 node4321 = true := by
  cega

/-- The stored value of the node `4322`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4322 : ℕ :=
  consChunk 288 0x80000000000001a1f1eaf998800000000000019dd4ce15007ffffffffffffe8a036c30bf <|
  consChunk 288 0x8000000000000103afd8e5687ffffffffffffec4fcce0d267ffffffffffffe9090e2ecd0 <|
  consChunk 288 0x7fffffffffffff6f941f4ddb800000000000003e669ff5777fffffffffffff400e200d53 <|
  consChunk 288 0x800000000000002cf14ad2327fffffffffffffb54445d5ae800000000000006959d307b2 <|
  consChunk 288 0x7fffffffffffffc4e20f73607fffffffffffffdd21a1b250800000000000003b08faaf00 <|
  consChunk 288 0x7fffffffffffffeac35d81348000000000000039a7835d85800000000000000c06d816d0 <|
  consChunk 288 0x7ffffffffffffff8bf7d6c4480000000000000237d16120c7fffffffffffffd86724da6b <|
  consChunk 288 0x7fffffffffffffea8406be9b7ffffffffffffffc7ea0aa117fffffffffffffdeb4d8fd08 <|
  consChunk 288 0x800000074346e4a033f176d680000007b5d9d22156d2bd6e80000000000000026e1302fc <|
  consChunk 288 0x80000001845dfdca0ab890db80000002afd560859d84eeb0800000051091696258d960e9 <|
  consChunk 288 0x800000000e70ccee9a7bbf6a80000000822a5480ab2bab4280000000eb93d262b14505e9 <|
  consChunk 288 0x800000001e0c04929c08c57d80000000353480c18e60383b8000000056ef3201d9753182 <|
  consChunk 288 0x800000000a7b07adf7d031ee8000000011cb6b99c9965edf8000000008e397cb83f6ee95 <|
  consChunk 288 0x800000000b2bc1e57d046af9800000000076ee937e90449a800000000ebd057dec72fe0b <|
  consChunk 288 0x8000000004264900a0325d1c8000000003de4916c063bd378000000001cb9486bdf70e1f <|
  consChunk 288 0x800000000015a943bb11305e800000000451a03cc33185a680000000002ef92eec178524 <|
  consChunk 288 0x800000000000000023d4d1b580000000000d5ce1673134088000000002bc8c858df8f431 <|
  0x8000000000082ef72f51d5718000000000082eef34aa445f800000000000000002ad0595

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4322` pass. -/
theorem node4322_first : firstCheck 4322 node4322 = true := by
  cega

/-- The fields `13` to `24` of the node `4322` pass. -/
theorem node4322_second : fieldsCheck 13 12 4322 node4322 = true := by
  cega

/-- The stored value of the node `4323`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4323 : ℕ :=
  consChunk 288 0x80000000000001ae769b18fc80000000000001acc071f84c7ffffffffffffe7ac2a05063 <|
  consChunk 288 0x8000000000000108b595f8207ffffffffffffebe564332297ffffffffffffe87829b020b <|
  consChunk 288 0x7fffffffffffff6c90fe7ad9800000000000003f9d1460a27fffffffffffff3c67e9d4ae <|
  consChunk 288 0x800000000000002dfe8032a17fffffffffffffb358d922b6800000000000006bcce0265b <|
  consChunk 288 0x7fffffffffffffc38f963b147fffffffffffffdbf493cc66800000000000003c89f8acf9 <|
  consChunk 288 0x7fffffffffffffea5a5c5a33800000000000003abe7ee2c0800000000000000c3b58c6a0 <|
  consChunk 288 0x7ffffffffffffff8a6c3d9b0800000000000002414c3cb547fffffffffffffd7d5fc392e <|
  consChunk 288 0x7fffffffffffffe9f642e9607ffffffffffffffc7101da927fffffffffffffde1c25dca6 <|
  consChunk 288 0x80000007407d53d10e6871e280000007b477ecb0840ac626800000000000000279586e72 <|
  consChunk 288 0x8000000182793601e07c528780000002ad0274e164e578b7800000050cf33a3c65d23a9a <|
  consChunk 288 0x800000000e641e11b6a0f83c8000000081aa7237ab96a36280000000ea75d19d3fbeff31 <|
  consChunk 288 0x800000001dfae3e50eb371428000000035181ecb056a47f78000000056b61b7c3b216c15 <|
  consChunk 288 0x800000000a721eb06d5967af8000000011bb978dbfd6cf438000000008dcd49e4d3bc27b <|
  consChunk 288 0x800000000b17221e7d03db44800000000075eb92ff7dc44a800000000ea9958fab032a02 <|
  consChunk 288 0x800000000420c5290f6c02a48000000003d67d5b3788a8bf8000000001c89f6b0266a3b6 <|
  consChunk 288 0x8000000000159d5e8e685bea800000000450bf748faa728380000000002ec1679ecf784c <|
  consChunk 288 0x800000000000000023ec803a80000000000d44978df5cf398000000002bd67fd716a67b2 <|
  0x8000000000082ffac52775aa8000000000082ff40f562c8b800000000000000002afe928

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4323` pass. -/
theorem node4323_first : firstCheck 4323 node4323 = true := by
  cega

/-- The fields `13` to `24` of the node `4323` pass. -/
theorem node4323_second : fieldsCheck 13 12 4323 node4323 = true := by
  cega

/-- The stored value of the node `4324`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4324 : ℕ :=
  consChunk 288 0x80000000000001baedc7e72580000000000001bba36924fd7ffffffffffffe6b8632191b <|
  consChunk 288 0x800000000000010db1d470397ffffffffffffeb7bcbca53a7ffffffffffffe7e82f9160c <|
  consChunk 288 0x7fffffffffffff69905f31488000000000000040d210c2757fffffffffffff38c701503e <|
  consChunk 288 0x800000000000002f09f7785c7fffffffffffffb16f56ae1c800000000000006e3e3cdc1f <|
  consChunk 288 0x7fffffffffffffc2408156ca7fffffffffffffdac8d634cc800000000000003e082e684c <|
  consChunk 288 0x7fffffffffffffe9f262bf6f800000000000003bd241adeb800000000000000c6f498484 <|
  consChunk 288 0x7ffffffffffffff88e6453218000000000000024ab88664a7fffffffffffffd746972b41 <|
  consChunk 288 0x7fffffffffffffe96775cc327ffffffffffffffc639659d27fffffffffffffdd82fc54a5 <|
  consChunk 288 0x800000073da492b0cd9437c280000007b30671ab9fff5468800000000000000284b39524 <|
  consChunk 288 0x80000001809449c8ade9960a80000002aa2c798cdcad29e080000005094b792c42f72aa9 <|
  consChunk 288 0x800000000e5778dd99ca785780000000812b0117585c293280000000e958807862755c60 <|
  consChunk 288 0x800000001de95f87c3eaed6a8000000034fb599ab757d5fd80000000567ceeb43fc44622 <|
  consChunk 288 0x800000000a6925ca58910b978000000011ab6ec8135e113e8000000008d5ef293fabf865 <|
  consChunk 288 0x800000000b029093931e9233800000000074ea10396f5f12800000000e95ebfc36138bd6 <|
  consChunk 288 0x80000000041b6e582d74461b8000000003cecec172e7ad3f8000000001c5ae7cf5fbe665 <|
  consChunk 288 0x80000000001590e2d2d20f5b80000000044fee2ba3ac2bd080000000002e8d6dc3ead246 <|
  consChunk 288 0x80000000000000002404bd5280000000000d2bdd91666e328000000002be3b0fc444c9ae <|
  0x80000000000830f396904acc80000000000830ee27124ac3800000000000000002b2c7e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4324` pass. -/
theorem node4324_first : firstCheck 4324 node4324 = true := by
  cega

/-- The fields `13` to `24` of the node `4324` pass. -/
theorem node4324_second : fieldsCheck 13 12 4324 node4324 = true := by
  cega

/-- The stored value of the node `4325`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4325 : ℕ :=
  consChunk 288 0x80000000000001c75664b15780000000000001ca7c8e16a67ffffffffffffe5c4f3b2f0e <|
  consChunk 288 0x8000000000000112a41e14517ffffffffffffeb130d69b217ffffffffffffe7592ccdf97 <|
  consChunk 288 0x7fffffffffffff66929b636a8000000000000042057533ac7fffffffffffff352bc21950 <|
  consChunk 288 0x80000000000000301381b47b7fffffffffffffaf880c075d8000000000000070ad8f5dc6 <|
  consChunk 288 0x7fffffffffffffc0f4fbb37b7fffffffffffffd99e7d884c800000000000003f835fd529 <|
  consChunk 288 0x7fffffffffffffe98b7b676a800000000000003ce2b50002800000000000000ca2ac3709 <|
  consChunk 288 0x7ffffffffffffff876596fb28000000000000025415ad97c7fffffffffffffd6b8fa4915 <|
  consChunk 288 0x7fffffffffffffe8d7bcc2087ffffffffffffffc565344b17fffffffffffffdce96a8677 <|
  consChunk 288 0x800000073abc42e897fb768a80000007b18502289dea3668800000000000000290313933 <|
  consChunk 288 0x800000017eaf1396e87f2e6f80000002a7533e77a42e34ed800000050599dd276f0fa73b <|
  consChunk 288 0x800000000e4adac2bfdcf8b78000000080abeb79aa19e5ae80000000e83bbffea6c32180 <|
  consChunk 288 0x800000001dd7715022462f378000000034de26a594d6ea828000000056439b53e10ff4f3 <|
  consChunk 288 0x800000000a601d0ee91d180680000000119aedac4801304b8000000008cee5363cc88318 <|
  consChunk 288 0x800000000aee0d3c6f3c6f36800000000073ea1cb51e20c3800000000e82075efb697dda <|
  consChunk 288 0x8000000004164328c000a3d28000000003c73cd404675f448000000001c2c211c09ff728 <|
  consChunk 288 0x800000000015839c736ec3c580000000044f29c4189dc5f180000000002e5d1efec51e28 <|
  consChunk 288 0x8000000000000000241d8eb980000000000d12f5aa4453188000000002bf05b2fd15e7aa <|
  0x80000000000831e193495c5280000000000831dd6b98b408800000000000000002b5a1ac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4325` pass. -/
theorem node4325_first : firstCheck 4325 node4325 = true := by
  cega

/-- The fields `13` to `24` of the node `4325` pass. -/
theorem node4325_second : fieldsCheck 13 12 4325 node4325 = true := by
  cega

/-- The stored value of the node `4326`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4326 : ℕ :=
  consChunk 288 0x80000000000001d3af92fdeb80000000000001d94aeb904f7ffffffffffffe4d1ea6fccb <|
  consChunk 288 0x80000000000001178c1c5ed97ffffffffffffeaab309cf657ffffffffffffe6cb2be20bd <|
  consChunk 288 0x7fffffffffffff6397f611078000000000000043372adf717fffffffffffff31966d8cda <|
  consChunk 288 0x80000000000000311af9ac907fffffffffffffada33743c380000000000000731a914076 <|
  consChunk 288 0x7fffffffffffffbfad241e067fffffffffffffd8759c3ebb8000000000000040fb5e7194 <|
  consChunk 288 0x7fffffffffffffe925a9bbe5800000000000003defca7477800000000000000cd57fa07c <|
  consChunk 288 0x7ffffffffffffff85e9f851d8000000000000025d6398c3c7fffffffffffffd62d278522 <|
  consChunk 288 0x7fffffffffffffe84731c5967ffffffffffffffc492fb37d7fffffffffffffdc4f79835a <|
  consChunk 288 0x8000000737c45f7ea4d2a9ec80000007aff393c7a16d8dae80000000000000029bdc4468 <|
  consChunk 288 0x800000017cc98f5add974c9080000002a476c50a5624809d8000000501de686867f9f0f3 <|
  consChunk 288 0x800000000e3e42bd4d07199a80000000802d296663b9e21580000000e71f88265a84337a <|
  consChunk 288 0x800000001dc5175d155320078000000034c082019f44e0ae80000000560a1aa71f10d82f <|
  consChunk 288 0x800000000a57049ddbc1e00f80000000118a13d52632c5a18000000008c7b623395ae7c6 <|
  consChunk 288 0x800000000ad999624b0ac8f5800000000072eba38e4feb10800000000e6de90e3d9dcb09 <|
  consChunk 288 0x80000000041142ec4d385e358000000003bfc72fb567880a8000000001bfdb2deea7ef85 <|
  consChunk 288 0x800000000015755b027a3f7580000000044e70108806464d80000000002e305b0207119a <|
  consChunk 288 0x80000000000000002436fa4980000000000cfa207261027e8000000002bfc81a650e6b73 <|
  0x80000000000832c4d5d32cfa80000000000832c1f76705e1800000000000000002b87670

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4326` pass. -/
theorem node4326_first : firstCheck 4326 node4326 = true := by
  cega

/-- The fields `13` to `24` of the node `4326` pass. -/
theorem node4326_second : fieldsCheck 13 12 4326 node4326 = true := by
  cega

/-- The stored value of the node `4327`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4327 : ℕ :=
  consChunk 288 0x80000000000001dff8b48bfa80000000000001e80dcfa1eb7ffffffffffffe3df5206b9e <|
  consChunk 288 0x800000000000011c69a493657ffffffffffffea4439e05687ffffffffffffe63e33d4d48 <|
  consChunk 288 0x7fffffffffffff60a09245c08000000000000044672785847fffffffffffff2e0720aaa9 <|
  consChunk 288 0x8000000000000032204774137fffffffffffffabc1011793800000000000007585170f9d <|
  consChunk 288 0x7fffffffffffffbe6908ff727fffffffffffffd74e41c1f88000000000000042700e2615 <|
  consChunk 288 0x7fffffffffffffe8c0e7479b800000000000003ef97f04c0800000000000000d07be6081 <|
  consChunk 288 0x7ffffffffffffff8473554e780000000000000266a2d42a87fffffffffffffd5a31d14d9 <|
  consChunk 288 0x7fffffffffffffe7b5e9a0e37ffffffffffffffc3c25936b7fffffffffffffdbb52ae4b9 <|
  consChunk 288 0x8000000734bd442f289eed8880000007ae52774183e855228000000000000002a7bd0f48 <|
  consChunk 288 0x800000017ae3ddcac8281b9280000002a19744e992c0698680000004fe196f340083db1d <|
  consChunk 288 0x800000000e31b1786c347ab0800000007faec1d12395396080000000e603ea0766d0ac84 <|
  consChunk 288 0x800000001db25479cb5028118000000034a26efa2324e6db8000000055d0706ef5fdf20e <|
  consChunk 288 0x800000000a4ddcb0fa52e100800000001178e45bf33506ea8000000008c0630826cf1f46 <|
  consChunk 288 0x800000000ac537bd71ffe156800000000071ee6c76c806cd800000000e59954e4e698cb7 <|
  consChunk 288 0x80000000040c6db2018adb6b8000000003b86d9056b75bda8000000001bcfb8a2fe7ccf4 <|
  consChunk 288 0x80000000001565eda902a3fc80000000044dbf627f35f71280000000002e07018c7ce360 <|
  consChunk 288 0x8000000000000000245105ff80000000000ce199818e82c38000000002c082bfb7cbc461 <|
  0x800000000008339dac687275800000000008339c18b51e60800000000000000002bb4619

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4327` pass. -/
theorem node4327_first : firstCheck 4327 node4327 = true := by
  cega

/-- The fields `13` to `24` of the node `4327` pass. -/
theorem node4327_second : fieldsCheck 13 12 4327 node4327 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
