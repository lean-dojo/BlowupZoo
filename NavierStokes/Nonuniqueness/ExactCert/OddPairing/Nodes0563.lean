/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0551
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4504` to `4511` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4504` to `4511`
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

* `node4504` to `node4511`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4504_first`, `_second` to `node4511_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4504`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4504 : ℕ :=
  consChunk 288 0x80000000000001136a43041180000000000001eb29709ba67ffffffffffffd389fd728c9 <|
  consChunk 288 0x80000000000000d70dc9fe167ffffffffffffeffbc7afca77fffffffffffff175e42aa29 <|
  consChunk 288 0x7fffffffffffffbb80efd44a8000000000000022219906127fffffffffffff9287f33cc1 <|
  consChunk 288 0x800000000000002a304239657fffffffffffffa8f4ac38dd800000000000005144fd99f6 <|
  consChunk 288 0x7fffffffffffffea6470bc907fffffffffffffe66168cc5d80000000000000341317e8d0 <|
  consChunk 288 0x8000000000000001604166e08000000000000020c770d8f0800000000000001192868c03 <|
  consChunk 288 0x800000000000000b54da10a68000000000000020d2e99af17fffffffffffffe14e8cfea5 <|
  consChunk 288 0x7ffffffffffffff2430098fd800000000000000c9255eda87fffffffffffffe4231ff1da <|
  consChunk 288 0x80000003b02014cecea24ada800000047a91938b8ede3aaf8000000000000007286e0d96 <|
  consChunk 288 0x800000009530d2aa9444158a8000000112dc6f7727782d9d8000000237cc744c905d65ce <|
  consChunk 288 0x8000000006fd95ebc2ccb674800000003eef3428618bc44b8000000063005e9ae0fc57ff <|
  consChunk 288 0x800000000b98ae5192cdd15b800000001704d66841c3b3a2800000002afe8fafd925e5d8 <|
  consChunk 288 0x800000000436b4a66e8153a6800000000702cb4979bacd27800000000338880b767a7343 <|
  consChunk 288 0x800000000443a66bd7ee634380000000002e5d20a5ca823280000000060b101d4d884a37 <|
  consChunk 288 0x8000000001ffcf66a6db71b98000000001ec9d3807ca10bf80000000010933036d535534 <|
  consChunk 288 0x80000000002d2f8056921ee18000000002960d006e5cbcb68000000000633e68b77ef3bc <|
  consChunk 288 0x800000000000000140bba6c680000000000c896abb1c39638000000001358aeb7a533090 <|
  0x80000000000a30b25141db7b80000000000a2f0de58742a68000000000000000077bd168

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4504` pass. -/
theorem node4504_first : firstCheck 4504 node4504 = true := by
  cega

/-- The fields `13` to `24` of the node `4504` pass. -/
theorem node4504_second : fieldsCheck 13 12 4504 node4504 = true := by
  cega

/-- The stored value of the node `4505`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4505 : ℕ :=
  consChunk 288 0x8000000000000101b0e8519b80000000000001d538312e1f7ffffffffffffd4dcc3b4508 <|
  consChunk 288 0x80000000000000cfe69e48467fffffffffffff0743ad25e47fffffffffffff2252f6bb9c <|
  consChunk 288 0x7fffffffffffffc014d48ce680000000000000200476cb097fffffffffffff9903cc8015 <|
  consChunk 288 0x8000000000000028d462cee97fffffffffffffaaf388c6f8800000000000004eca202325 <|
  consChunk 288 0x7fffffffffffffeca30827d57fffffffffffffe7c973d09e80000000000000318a804746 <|
  consChunk 288 0x8000000000000001a3d3ccdc800000000000001f9251d3348000000000000011c0840abe <|
  consChunk 288 0x800000000000000c0ca00ac980000000000000207f206a7e7fffffffffffffe267392f20 <|
  consChunk 288 0x7ffffffffffffff359370170800000000000000c6c0ff8097fffffffffffffe570d1b53d <|
  consChunk 288 0x80000003abaef662c083c50c8000000474ff70a1a288e3f48000000000000007c6e974c1 <|
  consChunk 288 0x80000000949b5f3ebf4a005c8000000111f45f43877c52498000000235a787a41521f04b <|
  consChunk 288 0x8000000006f7c0b14bfe09d3800000003ec2e5aa5808f8a98000000062a1eaf6fe6b8b2d <|
  consChunk 288 0x800000000b8af97db897d7978000000016e8d21526833932800000002ad6bd328c0ddc85 <|
  consChunk 288 0x80000000043209001e9096788000000006fe504d4879d7ae800000000335c96f820609b6 <|
  consChunk 288 0x80000000044043c99c89dfa580000000002e48e869c053518000000006096bcec14c4c08 <|
  consChunk 288 0x8000000001fcf4ba63aabd088000000001ec0611d81df64e800000000106ceea1c93647b <|
  consChunk 288 0x80000000002bffc24b827a4f80000000029286b70ec3fdc78000000000638f2ba693ea52 <|
  consChunk 288 0x800000000000000146a8f81380000000000cbc4d82d9a5a58000000001348560e7256c4d <|
  0x80000000000a2eae4259bc5780000000000a2cfda9d9df538000000000000000078ef353

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4505` pass. -/
theorem node4505_first : firstCheck 4505 node4505 = true := by
  cega

/-- The fields `13` to `24` of the node `4505` pass. -/
theorem node4505_second : fieldsCheck 13 12 4505 node4505 = true := by
  cega

/-- The stored value of the node `4506`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4506 : ℕ :=
  consChunk 288 0x80000000000000efd5463dc380000000000001bf07b29fa67ffffffffffffd6343702444 <|
  consChunk 288 0x80000000000000c8abd767717fffffffffffff0ed83e05827fffffffffffff2d55253fb9 <|
  consChunk 288 0x7fffffffffffffc4ab46eb38800000000000001de3c6a5c27fffffffffffff9f8d892777 <|
  consChunk 288 0x80000000000000277240c0787fffffffffffffacfafb1906800000000000004c4dac62bc <|
  consChunk 288 0x7fffffffffffffeee242431b7fffffffffffffe933f99c9c800000000000002ef8c107bd <|
  consChunk 288 0x8000000000000001e1e700ca800000000000001e5f0c04bf8000000000000011ec91d61e <|
  consChunk 288 0x800000000000000cc1e756d8800000000000002028fdd9917fffffffffffffe383f63752 <|
  consChunk 288 0x7ffffffffffffff46fa01a7a800000000000000c3f11912a7fffffffffffffe6c6774336 <|
  consChunk 288 0x80000003a747db6c1e1297a4800000046f7190bc87a330be8000000000000008666f8573 <|
  consChunk 288 0x8000000094081c3b888184a1800000011110fef1ed553cee80000002338cb19048f86ace <|
  consChunk 288 0x8000000006f209856dd115e8800000003e97bcf5f072f7e4800000006245074b9eab371d <|
  consChunk 288 0x800000000b7d791656ecad068000000016cd33abde3ba024800000002aaf83fbed4a948b <|
  consChunk 288 0x80000000042d6f4a7f93f21c8000000006fa0e80e93db6af800000000333235971d80150 <|
  consChunk 288 0x80000000043ce3c1f05985cf80000000002e32536a5a261f800000000607e078622a12f6 <|
  consChunk 288 0x8000000001fa2947142807608000000001eb7267ec55189e80000000010468768e05b7ae <|
  consChunk 288 0x80000000002ace58b1c5474b80000000028f0d66fe61a8c8800000000063d6276aef7399 <|
  consChunk 288 0x80000000000000014cb2e8c780000000000cf850ac9d3d6380000000013398109eda00ba <|
  0x80000000000a2c8d025258f880000000000a2ad016dcfd1f800000000000000007a237cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4506` pass. -/
theorem node4506_first : firstCheck 4506 node4506 = true := by
  cega

/-- The fields `13` to `24` of the node `4506` pass. -/
theorem node4506_second : fieldsCheck 13 12 4506 node4506 = true := by
  cega

/-- The stored value of the node `4507`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4507 : ℕ :=
  consChunk 288 0x80000000000000ddd7f1277980000000000001a898528bb27ffffffffffffd790553f3c8 <|
  consChunk 288 0x80000000000000c15d814a5f7fffffffffffff167a0b1a6e7fffffffffffff386461a1e6 <|
  consChunk 288 0x7fffffffffffffc9440ca689800000000000001bbf9ed8627fffffffffffffa624f3be05 <|
  consChunk 288 0x800000000000002609ce431c7fffffffffffffaf0b309e5c8000000000000049cf92f8a4 <|
  consChunk 288 0x7ffffffffffffff121d9f9d27fffffffffffffeaa0f03c84800000000000002c5df40388 <|
  consChunk 288 0x80000000000000021a8600ac800000000000001d2db25a108000000000000012169c48ae <|
  consChunk 288 0x800000000000000d74737b71800000000000001fd031069b7fffffffffffffe4a4bd0e8a <|
  consChunk 288 0x7ffffffffffffff585e9e8ec800000000000000c0b5b89327fffffffffffffe8241723f7 <|
  consChunk 288 0x80000003a2eab384d63826b68000000469e7dd79d8e987e2800000000000000906b78876 <|
  consChunk 288 0x800000009377014e86ce2f038000000110323eac9a7e1f2880000002317bde94f8688491 <|
  consChunk 288 0x8000000006ec6fbbec045907800000003e6db5375ec120078000000061e9aef55c2846d2 <|
  consChunk 288 0x800000000b702bd79fa7d3378000000016b1f8366ae78221800000002a88def20d6d4bf1 <|
  consChunk 288 0x800000000428e7a19d04cb7e8000000006f60567e814f8f780000000033095e713ea3530 <|
  consChunk 288 0x80000000043985e3fa9f82be80000000002e1945d726b9588000000006066bd8781bb2a0 <|
  consChunk 288 0x8000000001f76c6699aa7d0e8000000001eae2439ad81ba2800000000102001b92f7aa45 <|
  consChunk 288 0x8000000000299c378c95b83e80000000028ba1bf66b6a725800000000064132992c3cf85 <|
  consChunk 288 0x800000000000000152d9fd3380000000000d3cf4817c6696800000000132c26325bef3b7 <|
  0x80000000000a2a4e7bfd20ef80000000000a288516f94506800000000000000007b59f0e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4507` pass. -/
theorem node4507_first : firstCheck 4507 node4507 = true := by
  cega

/-- The fields `13` to `24` of the node `4507` pass. -/
theorem node4507_second : fieldsCheck 13 12 4507 node4507 = true := by
  cega

/-- The stored value of the node `4508`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4508 : ℕ :=
  consChunk 288 0x80000000000000cbb96375188000000000000191ea5161de7ffffffffffffd8f11e0b1f1 <|
  consChunk 288 0x80000000000000b9fb994d457fffffffffffff1e290445097fffffffffffff4380555d81 <|
  consChunk 288 0x7fffffffffffffcddef500c28000000000000019981219dc7fffffffffffffacc9e14896 <|
  consChunk 288 0x80000000000000249afc09027fffffffffffffb1245b701380000000000000474fbc3032 <|
  consChunk 288 0x7ffffffffffffff3618d3acb7fffffffffffffec105141c38000000000000029ba318f67 <|
  consChunk 288 0x80000000000000024dbf1fd0800000000000001bfe52263680000000000000123e8eb27d <|
  consChunk 288 0x800000000000000e240ae7df800000000000001f74651f177fffffffffffffe5c98a628e <|
  consChunk 288 0x7ffffffffffffff69bc4e979800000000000000bd0f3b6627fffffffffffffe989b8c271 <|
  consChunk 288 0x800000039e97472b59dac2ca8000000464621b3a7eda599c8000000000000009a7762e32 <|
  consChunk 288 0x8000000092e7fb06e3b5e28b800000010f57fcb6a1318922800000022f74dc2cf9c77e4f <|
  consChunk 288 0x8000000006e6f1e6e5767d5c800000003e44c32b8c2d4c1780000000618fd4cce41cf007 <|
  consChunk 288 0x800000000b630f24d4c8ee2a8000000016971a0159a4fab0800000002a62c41f37a1a1e5 <|
  consChunk 288 0x8000000004247210809474428000000006f2336bceeeab9680000000032e20c17b705746 <|
  consChunk 288 0x800000000436294e6fd3a98680000000002dfd9ece949d5e8000000006050ab88829e3f8 <|
  consChunk 288 0x8000000001f4bd1e3bdb35ed8000000001ea55a172cac7028000000000ff96091ccb222f <|
  consChunk 288 0x8000000000286a606cfbc644800000000288443c56151cd1800000000064461e8da9e840 <|
  consChunk 288 0x8000000000000001591ebc2580000000000d89a7d247b081800000000132038ef344c348 <|
  0x80000000000a27f2b050770580000000000a261caabc45d1800000000000000007c92954

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4508` pass. -/
theorem node4508_first : firstCheck 4508 node4508 = true := by
  cega

/-- The fields `13` to `24` of the node `4508` pass. -/
theorem node4508_second : fieldsCheck 13 12 4508 node4508 = true := by
  cega

/-- The stored value of the node `4509`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4509 : ℕ :=
  consChunk 288 0x80000000000000b97a0bb454800000000000017afde14ee57ffffffffffffda5691e587e <|
  consChunk 288 0x80000000000000b286184fa07fffffffffffff25e520c4e97fffffffffffff4ea8b3b049 <|
  consChunk 288 0x7fffffffffffffd27bd0f5f280000000000000176d32935a7fffffffffffffb37c28a6a6 <|
  consChunk 288 0x800000000000002325bc84f87fffffffffffffb346acee568000000000000044ce0eb23f <|
  consChunk 288 0x7ffffffffffffff5a1192e327fffffffffffffed82195f0380000000000000270d94ec10 <|
  consChunk 288 0x80000000000000027ba1743a800000000000001ad0f591908000000000000012645222c2 <|
  consChunk 288 0x800000000000000ed078136a800000000000001f15442a567fffffffffffffe6f25e1967 <|
  consChunk 288 0x7ffffffffffffff7b0e3069c800000000000000b8fe616227fffffffffffffeaf7627024 <|
  consChunk 288 0x800000039a4d4a027a9ade2e800000045edffc3db018763d800000000000000a485ccd97 <|
  consChunk 288 0x80000000925aef0e09fa9665800000010e820c19fcc680e7800000022d77657253c207f0 <|
  consChunk 288 0x8000000006e18e2a13610ec0800000003e1cd7dedaafd6df80000000613766aed559230c <|
  consChunk 288 0x800000000b561fab7d01ed1380000000167c91d4fdbc1fd2800000002a3d26d3d0d2e1b9 <|
  consChunk 288 0x8000000004200e901f526c028000000006ee965247229f2f80000000032bc34dd1e627dd <|
  consChunk 288 0x800000000432ccdaed612b8280000000002ddf3f0132bec9800000000603b9540625e8b3 <|
  consChunk 288 0x8000000001f21a45e0b4eb028000000001e9cc71373347908000000000fd2a50c44195b9 <|
  consChunk 288 0x80000000002739d7771d7654800000000284f53f8f8c3eef8000000000646f03b9299bc4 <|
  consChunk 288 0x80000000000000015f81aef080000000000dddc9ad6ac7318000000001315aa0d199c690 <|
  0x80000000000a25799dbc84a980000000000a2396d02aa28a800000000000000007dcd6d9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4509` pass. -/
theorem node4509_first : firstCheck 4509 node4509 = true := by
  cega

/-- The fields `13` to `24` of the node `4509` pass. -/
theorem node4509_second : fieldsCheck 13 12 4509 node4509 = true := by
  cega

/-- The stored value of the node `4510`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4510 : ℕ :=
  consChunk 288 0x80000000000000a71a5dda168000000000000163d338e0407ffffffffffffdbc0b117693 <|
  consChunk 288 0x80000000000000aafcfdfc1f7fffffffffffff2dae5287e67fffffffffffff59dd2af0ea <|
  consChunk 288 0x7fffffffffffffd71a6b188a80000000000000153f150e6d7fffffffffffffba3b994130 <|
  consChunk 288 0x8000000000000021aa0706027fffffffffffffb57250773780000000000000424a764716 <|
  consChunk 288 0x7ffffffffffffff7e03681a17fffffffffffffeef64750bf800000000000002458408815 <|
  consChunk 288 0x8000000000000002a43ab8f38000000000000019a5a66a0c800000000000001287ccd7ff <|
  consChunk 288 0x800000000000000f7989e935800000000000001eb279cea07fffffffffffffe81f3a091f <|
  consChunk 288 0x7ffffffffffffff8c4f5f375800000000000000b484550177fffffffffffffec6d16f069 <|
  consChunk 288 0x80000003960c7162bad2440980000004596137833a357948800000000000000ae9192139 <|
  consChunk 288 0x8000000091cfc1cff6a64473800000010db03da3db2e4a55800000022b8333898ecdd859 <|
  consChunk 288 0x8000000006dc42a48e18dfec800000003df5e42e9c7c20f68000000060e0520ffc962f2f <|
  consChunk 288 0x800000000b495a2e0082a6e1800000001662587c029ba792800000002a17fa55c751856e <|
  consChunk 288 0x80000000041bbd0a3ca59c5d8000000006eb2bd36455952c8000000003297cece393b2d0 <|
  consChunk 288 0x80000000042f6f590deebdc980000000002dbe0fdd53ab3c80000000060273dc564d95f6 <|
  consChunk 288 0x8000000001ef82b621ef6f098000000001e94698a257b4e18000000000fabd0fe5a3270a <|
  consChunk 288 0x8000000000260b983afede76800000000281b530b159f3fb8000000000648dd73b3cc86e <|
  consChunk 288 0x80000000000000016603618680000000000e38ac80678d0b800000000130c688e903e0d6 <|
  0x80000000000a22e336f5ea1880000000000a20f3798dbbdc800000000000000007f0a7d9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4510` pass. -/
theorem node4510_first : firstCheck 4510 node4510 = true := by
  cega

/-- The fields `13` to `24` of the node `4510` pass. -/
theorem node4510_second : fieldsCheck 13 12 4510 node4510 = true := by
  cega

/-- The stored value of the node `4511`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4511 : ℕ :=
  consChunk 288 0x80000000000000949ae3b5b5800000000000014c6aa527d67ffffffffffffdd2f7aa2dd7 <|
  consChunk 288 0x80000000000000a3605aadfb7fffffffffffff35847ab09a7fffffffffffff651d56e13e <|
  consChunk 288 0x7fffffffffffffdbba80fc4980000000000000130dd3985f7fffffffffffffc107f32bc7 <|
  consChunk 288 0x800000000000002027d9f40b7fffffffffffffb7a7676d0b800000000000003fc4e918cd <|
  consChunk 288 0x7ffffffffffffffa1e96aad67ffffffffffffff06cda4ef280000000000000219a6115df <|
  consChunk 288 0x8000000000000002c796264780000000000000187c70adcf8000000000000012a8e27e70 <|
  consChunk 288 0x80000000000000101f136a06800000000000001e4bb5742e7fffffffffffffe950202d34 <|
  consChunk 288 0x7ffffffffffffff9d7ad5356800000000000000afa2a7a577fffffffffffffedead31465 <|
  consChunk 288 0x8000000391d48a4d783be4a18000000453e59e7300c03220800000000000000b89559ee4 <|
  consChunk 288 0x8000000091465c55bcd03fa7800000010ce269375320c39f8000000229980e38b5499976 <|
  consChunk 288 0x8000000006d70dd9f1a43e9d800000003dcfdc48f3cf8e1780000000608a889d5b3c0d4e <|
  consChunk 288 0x800000000b3cbc498bf4cb168000000016486841d85f6a9c8000000029f33487040aa177 <|
  consChunk 288 0x8000000004177d5f9cdd99018000000006e7f22f4af1ebfa8000000003274d3b8f995e16 <|
  consChunk 288 0x80000000042c0fcc2b867a8d80000000002d9a09a4e6551a80000000060136fd686e5c4c <|
  consChunk 288 0x8000000001ecf5735d1e70558000000001e8c3f8547c84b98000000000f84e95c783f31c <|
  consChunk 288 0x800000000024e08ca6a3d6e380000000027e849d889d6ce7800000000064a289599595f6 <|
  consChunk 288 0x80000000000000016ca4628280000000000e999a251e49378000000001304629c2bd1bcf <|
  0x80000000000a202f8065f7ef80000000000a1e32aae1dda9800000000000000008049c90

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4511` pass. -/
theorem node4511_first : firstCheck 4511 node4511 = true := by
  cega

/-- The fields `13` to `24` of the node `4511` pass. -/
theorem node4511_second : fieldsCheck 13 12 4511 node4511 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
