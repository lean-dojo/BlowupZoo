/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0378
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3120` to `3127` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3120` to `3127`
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

* `node3120` to `node3127`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3120_first`, `_second` to `node3127_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3120`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3120 : ℕ :=
  consChunk 288 0x800000000011b2b1466989bd80000000002109646a31a3017fffffffffe7c299e4b14189 <|
  consChunk 288 0x800000000007651419a7c6fd7ffffffffff446dac36a8c097ffffffffff472959b99f7a4 <|
  consChunk 288 0x7ffffffffffb05fd9d9c0c9f8000000000026c7b6c8408c27ffffffffff9547b3737ee36 <|
  consChunk 288 0x800000000000e8d3dc45e45b7ffffffffffc98cdfe82d569800000000003b69619c498cc <|
  consChunk 288 0x7ffffffffffdca024fcb97167ffffffffffe90c110408a848000000000021290ab3711de <|
  consChunk 288 0x7fffffffffff843ef8e1d995800000000001bece6228992e800000000000561c8862680e <|
  consChunk 288 0x7fffffffffff97776b5a74148000000000014eb43296c6317fffffffffff1aa8abc3dbe0 <|
  consChunk 288 0x7fffffffffff3e7535e063287fffffffffffd7c41b8f27147ffffffffffeb9f8dbb5438d <|
  consChunk 288 0x800000e5cae96eb741384a00800000616fe6c49f2559b3508000000000001654d8b33f63 <|
  consChunk 288 0x80000020006aead32b95fde88000002224f9e07294ea378080000056505e187ca4c07a80 <|
  consChunk 288 0x80000001a5bf154dbe66182e80000009f787cfb8af2f62a08000000f8684629fcc62d598 <|
  consChunk 288 0x800000027e86073589477cdb8000000371220012305edf6180000006a24e10018c0233e1 <|
  consChunk 288 0x80000000985e087aaaa428648000000114361aeac9b4967e800000007ea575fd94d123ca <|
  consChunk 288 0x80000000d7c59d9e8bcebc048000000003a4309b6305999380000001023046df6376838d <|
  consChunk 288 0x800000005639b9a35cc84f0b80000000443960664aa0759f80000000169dfbb93af579ef <|
  consChunk 288 0x8000000002214e3bd7aa9f4f800000006ba80b326e21c32580000000061d4d1df1847d87 <|
  consChunk 288 0x8000000000003b57cb31b84a8000000000b610b2606f1eb98000000029eaa13e31b54f0c <|
  0x800000000094b9b5789d0ee18000000000971ac630f2108c80000000000000075d776553

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3120` pass. -/
theorem node3120_first : firstCheck 3120 node3120 = true := by
  cega

/-- The fields `13` to `24` of the node `3120` pass. -/
theorem node3120_second : fieldsCheck 13 12 3120 node3120 = true := by
  cega

/-- The stored value of the node `3121`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3121 : ℕ :=
  consChunk 288 0x80000000001235aa0ea3fad3800000000021beafa2f8adcb7fffffffffe76f4efbbdfa28 <|
  consChunk 288 0x8000000000079fa708ff66ff7ffffffffff3ffbbbd7bfe7d7ffffffffff4218180db5444 <|
  consChunk 288 0x7ffffffffffae0b0220311f980000000000281caf6b7e3b07ffffffffff92fa844423548 <|
  consChunk 288 0x800000000000f8f97c3d711d7ffffffffffc85ff653f1e5d800000000003ce3d9656f146 <|
  consChunk 288 0x7ffffffffffdbf38c75189307ffffffffffe84d8cfb919478000000000021ed30701ab67 <|
  consChunk 288 0x7fffffffffff7f84bb86ba3a800000000001cd911ac8a0c2800000000000543f81e00466 <|
  consChunk 288 0x7fffffffffff98231c5680c080000000000153254b3cfab57fffffffffff1268ef6bc026 <|
  consChunk 288 0x7fffffffffff3a16d35b82417fffffffffffd5b83a7bda267ffffffffffeaf430587bc48 <|
  consChunk 288 0x800000e4dddaf1cda06e77c0800000612b57d0947e148690800000000000170cf276f16d <|
  consChunk 288 0x8000001fded0a537ef93ca4880000021fe9da7e2755c492880000055f919c8c180290530 <|
  consChunk 288 0x80000001a42f780e9c2a7cf780000009ea95661790c786f68000000f7775c9d1ede5bac4 <|
  consChunk 288 0x800000027c60158ca79a7903800000036c2f8c0ee9341051800000069d1af3b1c637e960 <|
  consChunk 288 0x8000000097cdb3e8e750d45b8000000112adf706fb0c233a800000007e35c8ef7841b383 <|
  consChunk 288 0x80000000d741655bdf66b7f2800000000386f4da4f4971a08000000100ce3b1727b00333 <|
  consChunk 288 0x800000005572a7a5230c5bc38000000043f08b3991784c64800000001699aab035b13d87 <|
  consChunk 288 0x800000000218eb76f6776795800000006b85a0320d6adc858000000006042f898010a05c <|
  consChunk 288 0x80000000000039d0125f68ea8000000000b8032292b401f480000000299ddfce372ecd43 <|
  0x800000000093c6f53cf2f5718000000000961eb20d167ab5800000000000000744e93baf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3121` pass. -/
theorem node3121_first : firstCheck 3121 node3121 = true := by
  cega

/-- The fields `13` to `24` of the node `3121` pass. -/
theorem node3121_second : fieldsCheck 13 12 3121 node3121 = true := by
  cega

/-- The stored value of the node `3122`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3122 : ℕ :=
  consChunk 288 0x800000000012ab2065d2359e8000000000225cdc78949f3a7fffffffffe72b15eeb9d601 <|
  consChunk 288 0x800000000007d47c2aa3c0307ffffffffff3c10f4f1b7d027ffffffffff3d91ed7aeaba2 <|
  consChunk 288 0x7ffffffffffabf293a7a01cd80000000000295249afd540a7ffffffffff90f9049fb9053 <|
  consChunk 288 0x8000000000010826ffb3f85a7ffffffffffc759c2e9f6188800000000003e32a81791810 <|
  consChunk 288 0x7ffffffffffdb6050ea9d5ed7ffffffffffe7a12653e84a280000000000229a6450fff7c <|
  consChunk 288 0x7fffffffffff7b1e23f2816e800000000001daf538c8be19800000000000524a8ac3179e <|
  consChunk 288 0x7fffffffffff98f31ede8b2180000000000156b7672d4cde7fffffffffff0ae55867db00 <|
  consChunk 288 0x7fffffffffff36375bcaee8b7fffffffffffd3e5370fe9e87ffffffffffea592b9df3a7a <|
  consChunk 288 0x800000e3e351cd4e8d9e2c8080000060dd23e6c29102391080000000000017bc54350785 <|
  consChunk 288 0x8000001fbb375a80930f174080000021d6c233edc7fc9100800000559d6e9874f50ca560 <|
  consChunk 288 0x80000001a2a2f8b4bfe98cf180000009dce5ec6f2ccf00668000000f67d9e844aa652f9c <|
  consChunk 288 0x800000027a04dbe313fe91ea80000003670dba42a7d976988000000697a0481ac7b114bf <|
  consChunk 288 0x8000000097392059446ac5dc800000011117d2c340e9a9c9800000007dcf175d7580cd73 <|
  consChunk 288 0x80000000d6b9f87eb1f1358080000000036978d625a5fa8580000000ff50f368c2c94085 <|
  consChunk 288 0x8000000054a195e4a9b0c1908000000043a5ce9239ca2abe800000001695b5ca1f4696fd <|
  consChunk 288 0x800000000210c50e22a2de32800000006b60d13db26136a58000000005eab64fe8b34861 <|
  consChunk 288 0x800000000000384cd521788e8000000000b9e0e2417541de80000000294f945973fbcf4e <|
  0x800000000092bd5d1809d4ea8000000000950f961f33a3d080000000000000072c2c4cb0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3122` pass. -/
theorem node3122_first : firstCheck 3122 node3122 = true := by
  cega

/-- The fields `13` to `24` of the node `3122` pass. -/
theorem node3122_second : fieldsCheck 13 12 3122 node3122 = true := by
  cega

/-- The stored value of the node `3123`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3123 : ℕ :=
  consChunk 288 0x80000000001313428c4bd5f3800000000022e45bd4bd51af7fffffffffe6f587732e0579 <|
  consChunk 288 0x80000000000803a47c694af37ffffffffff38aafea8ea3947ffffffffff3994dc19da326 <|
  consChunk 288 0x7ffffffffffaa15ce1ee53fe800000000002a68c34a82e6c7ffffffffff8f41b6e99bef5 <|
  consChunk 288 0x8000000000011658ede1b1e87ffffffffffc679879ed8cc6800000000003f568d65a01ff <|
  consChunk 288 0x7ffffffffffdae5dc91d458d7ffffffffffe706b03effc63800000000002331185515ead <|
  consChunk 288 0x7fffffffffff770b6507fc67800000000001e6fd5f5ea2ea80000000000050412259261f <|
  consChunk 288 0x7fffffffffff99e486abfa68800000000001597212db997d7fffffffffff041c840573eb <|
  consChunk 288 0x7fffffffffff32d397e693537fffffffffffd24a0e92aafc7ffffffffffe9ce670e7bcab <|
  consChunk 288 0x800000e2d8ee073e9fdecd80800000608435663b8bae53b0800000000000186204f16568 <|
  consChunk 288 0x8000001f955242e5eb045e8080000021ad1917a999e5a2b0800000553ca437bc3f69b340 <|
  consChunk 288 0x80000001a114faa6aa6e00d980000009ce63086b045860e48000000f578f0b7e9faafea0 <|
  consChunk 288 0x80000002776d90fc7b1a5d508000000361b5aa33ab157e1d8000000691ce6cbaa58ffb69 <|
  consChunk 288 0x80000000969ef11317f84d67800000010f72280ee83c0ef9800000007d70ba15e701cb56 <|
  consChunk 288 0x80000000d62d0e4feda0d92080000000034bd88207a484dd80000000fdb5d81154fa8dee <|
  consChunk 288 0x8000000053c62e1ff882119b800000004358a8becc2b1ad78000000016920f7afbf54ad7 <|
  consChunk 288 0x800000000208ca9bb1b01c57800000006b38153156d5f80b8000000005d0f242c801c126 <|
  consChunk 288 0x80000000000036ce9504ea2f8000000000bba63e12bd089f8000000028ffba98dfd10dc7 <|
  0x8000000000919dcb15af58e9800000000093ed6f96b2717a800000000000000713461515

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3123` pass. -/
theorem node3123_first : firstCheck 3123 node3123 = true := by
  cega

/-- The fields `13` to `24` of the node `3123` pass. -/
theorem node3123_second : fieldsCheck 13 12 3123 node3123 = true := by
  cega

/-- The stored value of the node `3124`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3124 : ℕ :=
  consChunk 288 0x8000000000136e4a1f463e6680000000002355b0b2b252f47fffffffffe6ce32447241bf <|
  consChunk 288 0x8000000000082d36002f83127ffffffffff35c714fea6b1f7ffffffffff361e7046cdec3 <|
  consChunk 288 0x7ffffffffffa873bde78467c800000000002b607762857247ffffffffff8dd2e30eef63d <|
  consChunk 288 0x800000000001238d00f103c17ffffffffffc5be68f7569888000000000040506cc3aabff <|
  consChunk 288 0x7ffffffffffda838688f5e6c7ffffffffffe67ded8260adb8000000000023b1cfacdabf7 <|
  consChunk 288 0x7fffffffffff734c6c9a9a07800000000001f1ad72cd88b08000000000004e26a6a589c7 <|
  consChunk 288 0x7fffffffffff9af47e7212758000000000015b5d6520cd9c7ffffffffffefe0c5c418c16 <|
  consChunk 288 0x7fffffffffff2fe8023b22077fffffffffffd0e5775c75f27ffffffffffe953ba935481a <|
  consChunk 288 0x800000e1bc66e55b3f83e940800000601f89cedd6c6a89e080000000000018fd167f61f0 <|
  consChunk 288 0x8000001f6cd700db5a0db638800000218155306dadb590a880000054d6043e80b01044f0 <|
  consChunk 288 0x800000019f80b616620fc73c80000009bef78edfa9693d4a8000000f46736b2e6a44f74c <|
  consChunk 288 0x800000027493b21a30ec67f7800000035c20c2a519567a63800000068b95c17964b1c93a <|
  consChunk 288 0x8000000095fdc460248c0b73800000010dbb87053d57c064800000007d19d647ea0c6804 <|
  consChunk 288 0x80000000d5984b12c2aed26580000000032e2f805726f4fc80000000fbfa86c35cb42eb8 <|
  consChunk 288 0x8000000052e03522e655afc580000000430894bed768e79880000000168ea5c1a8cb13d5 <|
  consChunk 288 0x800000000200eccf8fcead34800000006b09d719925549538000000005b6f43ca52670ec <|
  consChunk 288 0x8000000000003555c87f3b868000000000bd4ef0352f15ec8000000028ae52580c75b4c8 <|
  0x800000000090692349994c10800000000092b5e903c779398000000000000006fa3bea49

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3124` pass. -/
theorem node3124_first : firstCheck 3124 node3124 = true := by
  cega

/-- The fields `13` to `24` of the node `3124` pass. -/
theorem node3124_second : fieldsCheck 13 12 3124 node3124 = true := by
  cega

/-- The stored value of the node `3125`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3125 : ℕ :=
  consChunk 288 0x800000000013bc7b3412e3fc800000000023b16e784933187fffffffffe6b49c3f67b5fc <|
  consChunk 288 0x800000000008514b59d60abb7ffffffffff3362120fadef47ffffffffff332bca3a3e64d <|
  consChunk 288 0x7ffffffffffa70b400a734f4800000000002c39dc91793597ffffffffff8caa9bdc747da <|
  consChunk 288 0x8000000000012fc218c11e667ffffffffffc527709f8344d8000000000041214a4c37680 <|
  consChunk 288 0x7ffffffffffda3894ab92b897ffffffffffe60691a9c9bb180000000000241d1d11d27dd <|
  consChunk 288 0x7fffffffffff6fe0e7610ac0800000000001fb0a82d1710f8000000000004bfe50ea405e <|
  consChunk 288 0x7fffffffffff9c204b047ce88000000000015c81ec44bf857ffffffffffef8b22448a0fa <|
  consChunk 288 0x7fffffffffff2d70d195521b7fffffffffffcfb5e739cc927ffffffffffe8e8ef6c40354 <|
  consChunk 288 0x800000e08b925e399ee1eea08000005fae346b408a6b3180800000000000198ca801ceee <|
  consChunk 288 0x8000001f417ea95d9da09a7880000021532bc9b89cbf1d908000005468dcec389d0c66d0 <|
  consChunk 288 0x800000019de14badaf4dd31880000009ae8fd08ec415b3d08000000f3465ae5cf0030b24 <|
  consChunk 288 0x8000000271711948df241832800000035648cc6e2a4fdd648000000684e6e0aa1083294a <|
  consChunk 288 0x800000009554390345867ed0800000010bf29b4261e91d2d800000007cc9632b95e5c3d9 <|
  consChunk 288 0x80000000d4f948f5e46572b480000000031098cda8e081ac80000000fa1cdb9e81080680 <|
  consChunk 288 0x8000000051ef8bb05623cf9e8000000042b50c9e3230f30c80000000168b623cc3597a5b <|
  consChunk 288 0x8000000001f91dc25c75f232800000006ad47c28935ac6a680000000059cccd3a1e31cf1 <|
  consChunk 288 0x80000000000033e2db12ff0e8000000000bed6237e493b7a80000000285b5f758cf576ab <|
  0x80000000008f204d51981a4880000000009169ed723ba2c98000000000000006e112fb30

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3125` pass. -/
theorem node3125_first : firstCheck 3125 node3125 = true := by
  cega

/-- The fields `13` to `24` of the node `3125` pass. -/
theorem node3125_second : fieldsCheck 13 12 3125 node3125 = true := by
  cega

/-- The stored value of the node `3126`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3126 : ℕ :=
  consChunk 288 0x800000000013fe2372913372800000000023f8374cac8d8d7fffffffffe6a843776b8159 <|
  consChunk 288 0x80000000000870036baf93657ffffffffff317877563970b7ffffffffff30b9a7cdc6c20 <|
  consChunk 288 0x7ffffffffffa5db063089385800000000002cf582db8bdae7ffffffffff8bc6c4649889e <|
  consChunk 288 0x8000000000013af82cc3d7997ffffffffffc4b38ffa600258000000000041ca478d29062 <|
  consChunk 288 0x7ffffffffffda043d68aba3f7ffffffffffe5a0423def968800000000002473a11248383 <|
  consChunk 288 0x7fffffffffff6cc84512c725800000000002031ab4e133db80000000000049cb328e7eab <|
  consChunk 288 0x7fffffffffff9d654df80ddc8000000000015ce89ab23f707ffffffffffef40a854d9795 <|
  consChunk 288 0x7fffffffffff2b6a03b16fa57fffffffffffceb99a28b3317ffffffffffe88dc11fa1483 <|
  consChunk 288 0x800000df446b855fe03502c08000005f2f60b8fb92a980808000000000001a0fe8c756a9 <|
  consChunk 288 0x8000001f1306b6a044e20ee08000002122559e360ed37c1880000053f483c436bd2eb020 <|
  consChunk 288 0x800000019c31d82122d0b08f800000099d19db4b584749d68000000f2145672a5696051c <|
  consChunk 288 0x800000026e0012d5e46b3d4f80000003502808507c6b058c800000067db2d7383b57928c <|
  consChunk 288 0x8000000094a0f35c63d74e4e800000010a162fa9fd17921e800000007c7e3020b5d532ce <|
  consChunk 288 0x80000000d44da11cbbaa38168000000002f32e6d250f804780000000f81af8eb6bb09cdd <|
  consChunk 288 0x8000000050f42e9612b39a4b80000000425d8b9b469ae8348000000016882a46c6db494e <|
  consChunk 288 0x8000000001f151312bf2a9a2800000006a9669f02762ad6e8000000005828c0fcde28e8c <|
  consChunk 288 0x80000000000032762d81414f8000000000c03683e56a68a3800000002806e989f3fecf8c <|
  0x80000000008dc4344a63b1328000000000900a6b5642c3df8000000000000006c7d05122

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3126` pass. -/
theorem node3126_first : firstCheck 3126 node3126 = true := by
  cega

/-- The fields `13` to `24` of the node `3126` pass. -/
theorem node3126_second : fieldsCheck 13 12 3126 node3126 = true := by
  cega

/-- The stored value of the node `3127`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3127 : ℕ :=
  consChunk 288 0x800000000014339930153fb88000000000242aba707beb227fffffffffe6a89f43b626a9 <|
  consChunk 288 0x8000000000088980f2583e237ffffffffff300676e2361bc7ffffffffff2ec46e53d7ca1 <|
  consChunk 288 0x7ffffffffffa4e19a98a8c5e800000000002d9411a18edd77ffffffffff8b25156a4c734 <|
  consChunk 288 0x80000000000145303d23deb77ffffffffffc461a2a9490c980000000000424ca0469c7d1 <|
  consChunk 288 0x7ffffffffffd9e5a999a9ee47ffffffffffe54a97fcc78698000000000024b6085875916 <|
  consChunk 288 0x7fffffffffff6a01bc8a500e80000000000209e52e64fd3080000000000047903274d8d1 <|
  consChunk 288 0x7fffffffffff9ec107b130dc8000000000015c9ab38a65707ffffffffffef0119b93b9c6 <|
  consChunk 288 0x7fffffffffff29cf67f2fb7b7fffffffffffcdee9961dd177ffffffffffe841de6ada0ad <|
  consChunk 288 0x800000dde517efe8f18604a08000005ea2548407370668008000000000001a861b5cc316 <|
  consChunk 288 0x8000001ee131e0d4dbf1f41880000020ee8fb485e1e3b1b8800000537857fb04b0570bd0 <|
  consChunk 288 0x800000019a6d8737fe5d97f0800000098a85aea59bebf51a8000000f0cf3838e2f2418c8 <|
  consChunk 288 0x800000026a3b7137d8fc77028000000349b93fa72b11280d8000000675eb59dced0d9c5d <|
  consChunk 288 0x8000000093e2a23154658f8280000001082530b238b433a7800000007c36eb20969c6068 <|
  consChunk 288 0x80000000d392f492c32b1d778000000002d6091ad94826f580000000f5f34d58bed570cd <|
  consChunk 288 0x800000004fee35ef1804009880000000420190176cf1d565800000001684df1c01a5586f <|
  consChunk 288 0x8000000001e97ca23e9e498c800000006a4e0cb8bb3018f38000000005684129eee9b98b <|
  consChunk 288 0x8000000000003110160689678000000000c16a5bec31adf38000000027b0fb436994832d <|
  0x80000000008c55c67a7e49b380000000008e9854432795698000000000000006ae78cc82

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3127` pass. -/
theorem node3127_first : firstCheck 3127 node3127 = true := by
  cega

/-- The fields `13` to `24` of the node `3127` pass. -/
theorem node3127_second : fieldsCheck 13 12 3127 node3127 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
