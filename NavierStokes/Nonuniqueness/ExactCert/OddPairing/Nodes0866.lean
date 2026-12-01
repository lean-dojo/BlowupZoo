/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0854
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6928` to `6935` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6928` to `6935`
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

* `node6928` to `node6935`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6928_first`, `_second` to `node6935_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6928`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6928 : ℕ :=
  consChunk 288 0x7ffffffffffffdfd70a7e47a7ffffffffffff8b9de35ab8a8000000000000038c099405c <|
  consChunk 288 0x7ffffffffffffdc78fc605c08000000000000111add7fab38000000000000388cb932ea6 <|
  consChunk 288 0x80000000000001105dba86217ffffffffffffea995092be9800000000000007f44dc70f9 <|
  consChunk 288 0x7ffffffffffffef14c322ff08000000000000046db4131977fffffffffffff51a647dd15 <|
  consChunk 288 0x800000000000005a5d27d98f800000000000007255decb767ffffffffffffff3a953520c <|
  consChunk 288 0x7fffffffffffffe7f0d99b017fffffffffffff8b055ee5b58000000000000057036735b1 <|
  consChunk 288 0x7fffffffffffffce85d234d17fffffffffffffcf3f73e2c98000000000000049aaea653a <|
  consChunk 288 0x80000000000000205119c4498000000000000044005c22ea800000000000004501052a65 <|
  consChunk 288 0x8000000012f51d603eafe7628000000003c1f09a37251e7c8000000000000024a55e8af8 <|
  consChunk 288 0x800000000228cbc00fde0a4580000000034b20390fc3f9218000000005e5d0aed7799409 <|
  consChunk 288 0x800000000025aaf79e7e67228000000000cdcd2cd69dd9ba80000000014dfb5cb086806d <|
  consChunk 288 0x80000000002a59817c81d2328000000000503c2c3445b6e0800000000079e7d51fcf8f0a <|
  consChunk 288 0x80000000000b798b9fec59c080000000002249cd90c82c9280000000000dc4df4eb69bc2 <|
  consChunk 288 0x8000000000100527ea03355d8000000000033e7d2b364b6280000000000ef68a7ba92fd1 <|
  consChunk 288 0x800000000004a58fcc37e29b800000000005ec4a4be21cce800000000005df7e9e634f8f <|
  consChunk 288 0x800000000001ad75f9677e4e800000000009726b44946aa380000000000230999f408fdb <|
  consChunk 288 0x800000000000009f4f68e745800000000001e912eda2d575800000000002a3ebbf2423fe <|
  0x800000000001be43f474fa4f8000000000017d733564757b80000000000000007abaae54

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6928` pass. -/
theorem node6928_first : firstCheck 6928 node6928 = true := by
  cega

/-- The fields `13` to `24` of the node `6928` pass. -/
theorem node6928_second : fieldsCheck 13 12 6928 node6928 = true := by
  cega

/-- The stored value of the node `6929`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6929 : ℕ :=
  consChunk 288 0x7ffffffffffffe0b133defbb7ffffffffffff8bcf26b22de8000000000000028f87e28c4 <|
  consChunk 288 0x7ffffffffffffdc77f14c894800000000000010913d9b745800000000000038a28839b1f <|
  consChunk 288 0x800000000000010e43f5b9167ffffffffffffea649af2895800000000000007a1d3d3bf3 <|
  consChunk 288 0x7ffffffffffffeec2286faea800000000000004266d85f487fffffffffffff522c32603f <|
  consChunk 288 0x8000000000000057eec442c180000000000000730b83f95c7ffffffffffffff59c1e9f6f <|
  consChunk 288 0x7fffffffffffffe7293ca9827fffffffffffff8a19c83a2f8000000000000059edc1b173 <|
  consChunk 288 0x7fffffffffffffcbc8a552457fffffffffffffd1512dbb38800000000000004a51ea14d7 <|
  consChunk 288 0x800000000000001efcf273918000000000000045e3f1f29e8000000000000045b553faf2 <|
  consChunk 288 0x80000000134951890a1db3098000000003db513f6e899a3580000000000000258bdbe365 <|
  consChunk 288 0x800000000234c678a4ba617b800000000358a3bd5dead6ac800000000606262d874d9a72 <|
  consChunk 288 0x80000000002619eb53744a8d8000000000d258c190f7ce2480000000015351a68ae63944 <|
  consChunk 288 0x80000000002b29f12e58686c800000000051e8c10ce6cba680000000007bf8e429b24020 <|
  consChunk 288 0x80000000000bab457eac671b80000000002315d4ed27976180000000000dfdee337d4adf <|
  consChunk 288 0x8000000000105489704903e4800000000003588391e18d5d80000000000f31984c4a403f <|
  consChunk 288 0x800000000004b8bd5c1741a680000000000604e8583dfb9c80000000000601f1dedaf963 <|
  consChunk 288 0x800000000001bb98bbc8f414800000000009a2fcf28b6914800000000002485331143564 <|
  consChunk 288 0x80000000000000a39571f669800000000001f71435847bf0800000000002aecd22ec721b <|
  0x800000000001c0ee09d889638000000000018241ec49496880000000000000007c975ad9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6929` pass. -/
theorem node6929_first : firstCheck 6929 node6929 = true := by
  cega

/-- The fields `13` to `24` of the node `6929` pass. -/
theorem node6929_second : fieldsCheck 13 12 6929 node6929 = true := by
  cega

/-- The stored value of the node `6930`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6930 : ℕ :=
  consChunk 288 0x7ffffffffffffe19ba46628e7ffffffffffff8c14ffced4780000000000000184065008d <|
  consChunk 288 0x7ffffffffffffdc7c372413e80000000000000ffdd403738800000000000038b0f85ea75 <|
  consChunk 288 0x800000000000010be520d3aa7ffffffffffffea3081ddc0980000000000000749f298a3c <|
  consChunk 288 0x7ffffffffffffee6e0a8bbd1800000000000003dadbe2f9f7fffffffffffff52d293da39 <|
  consChunk 288 0x8000000000000055524609178000000000000073b87192e17ffffffffffffff7a7dbf0de <|
  consChunk 288 0x7fffffffffffffe65e0250e87fffffffffffff8934e51dd7800000000000005cefae0075 <|
  consChunk 288 0x7fffffffffffffc8ef0370a67fffffffffffffd3868b4960800000000000004af6fbcfbc <|
  consChunk 288 0x800000000000001d9243fbb18000000000000047d4629d558000000000000046689d9aec <|
  consChunk 288 0x80000000139fb1f4cb540ec98000000003f589edb7339d90800000000000002677ace733 <|
  consChunk 288 0x8000000002411e66348035608000000003667bd2349369c68000000006277588dc7b9668 <|
  consChunk 288 0x8000000000268a87e005c3518000000000d707600b7b45a0800000000158cad15ea9accc <|
  consChunk 288 0x80000000002c01b6308662b8800000000053a178f3b4cc1780000000007e18fa85313176 <|
  consChunk 288 0x80000000000bde1eeca050d3800000000023e7cf83bb67af80000000000e37d39d938020 <|
  consChunk 288 0x800000000010a5d89feaa497800000000003735ee06c9f8e80000000000f6f01528d4b89 <|
  consChunk 288 0x800000000004ccf383d18d518000000000061e0ad260c1d78000000000062550b7099581 <|
  consChunk 288 0x800000000001ca2c3f004a2f800000000009d4b3225668b38000000000026117fbcee440 <|
  consChunk 288 0x80000000000000a7fd9b73498000000000020572f9074544800000000002ba2d4c1e1096 <|
  0x800000000001c3a14271104e8000000000018728ee6d715580000000000000007e7d8d33

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6930` pass. -/
theorem node6930_first : firstCheck 6930 node6930 = true := by
  cega

/-- The fields `13` to `24` of the node `6930` pass. -/
theorem node6930_second : fieldsCheck 13 12 6930 node6930 = true := by
  cega

/-- The stored value of the node `6931`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6931 : ℕ :=
  consChunk 288 0x7ffffffffffffe29716cfd177ffffffffffff8c708ffb8fc80000000000000068dd3ba14 <|
  consChunk 288 0x7ffffffffffffdc8612df8e480000000000000f6035d9880800000000000038b7a3563e8 <|
  consChunk 288 0x80000000000001093e3020e67ffffffffffffe9fd1526291800000000000006ec74cd3c7 <|
  consChunk 288 0x7ffffffffffffee18608e4668000000000000038ad46a8917fffffffffffff539aa05552 <|
  consChunk 288 0x800000000000005285c3f2de80000000000000745bf0c9b47ffffffffffffff9cd220b4f <|
  consChunk 288 0x7fffffffffffffe58f7980057fffffffffffff885722101e80000000000000600a09d34b <|
  consChunk 288 0x7fffffffffffffc5f7c203ce7fffffffffffffd5e105d7c9800000000000004b99d5988b <|
  consChunk 288 0x800000000000001c100d2b468000000000000049d1c8378380000000000000471acd5f08 <|
  consChunk 288 0x8000000013f8563c3aac7458800000000410a4002488c6c9800000000000002768f951bc <|
  consChunk 288 0x80000000024dd7e65d7b469b800000000374aca40b143459800000000649c9db5341700b <|
  consChunk 288 0x800000000026fcea1a0e54c78000000000dbdac122a30d5f80000000015e68c90a3834d4 <|
  consChunk 288 0x80000000002ce14085d948bd80000000005566fb9f6cbe2580000000008048fe7225cb19 <|
  consChunk 288 0x80000000000c1220a066fe4e800000000024c009334ea6ec80000000000e729b11ea102d <|
  consChunk 288 0x800000000010f92d3227f21f8000000000038f15309e3eaf80000000000faef28ca6a8de <|
  consChunk 288 0x800000000004e24745de3e6d80000000000637b522595d8380000000000649a7b4feb1bd <|
  consChunk 288 0x800000000001d932be21153980000000000a079a44eb77b38000000000027af2c241397e <|
  consChunk 288 0x80000000000000ac891f01cf800000000002143069ef6e17800000000002c61469d2a4c4 <|
  0x800000000001c65dfd8e8c8c8000000000018c2937facb278000000000000000806d8262

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6931` pass. -/
theorem node6931_first : firstCheck 6931 node6931 = true := by
  cega

/-- The fields `13` to `24` of the node `6931` pass. -/
theorem node6931_second : fieldsCheck 13 12 6931 node6931 = true := by
  cega

/-- The stored value of the node `6932`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6932 : ℕ :=
  consChunk 288 0x7ffffffffffffe3a4581899d7ffffffffffff8ce31144cbd7ffffffffffffff3d54233a6 <|
  consChunk 288 0x7ffffffffffffdc95d4dbac180000000000000eb7eb3ff4c800000000000038b61489817 <|
  consChunk 288 0x80000000000001064b895e357ffffffffffffe9ca67eec55800000000000006891bdebef <|
  consChunk 288 0x7ffffffffffffedc124623888000000000000033625d182b7fffffffffffff5485f64a93 <|
  consChunk 288 0x800000000000004f870748138000000000000074f54346037ffffffffffffffc0ccbc301 <|
  consChunk 288 0x7fffffffffffffe4bdce21e57fffffffffffff87810f934a80000000000000633da154db <|
  consChunk 288 0x7fffffffffffffc2e1c17eed7fffffffffffffd8624d4170800000000000004c3a2aeef3 <|
  consChunk 288 0x800000000000001a7538792b800000000000004bdc50611d8000000000000047cbb89c57 <|
  consChunk 288 0x80000000145354dc5dc1da0980000000042ca89a8450b13380000000000000285fd61ac3 <|
  consChunk 288 0x80000000025af6ea7c5b762880000000038339b74299547680000000066d2d8219f00595 <|
  consChunk 288 0x80000000002771262c5859e98000000000e0d45ddc7b4b208000000001642d19e5f79971 <|
  consChunk 288 0x80000000002dc8ef80dca10f80000000005739cb999cd98880000000008289a67180b9fa <|
  consChunk 288 0x80000000000c47542c6380b98000000000259ebe1aa740b080000000000eae48971f7019 <|
  consChunk 288 0x8000000000114e9958db0f10800000000003abad5d3918af80000000000ff191a9cddeff <|
  consChunk 288 0x800000000004f8cb3e37d41680000000000651eb1c8ab3b58000000000066eff57b0869c <|
  consChunk 288 0x800000000001e8aee7b59fb080000000000a3bbbec2f886280000000000295ef01b8f978 <|
  consChunk 288 0x80000000000000b1394314fb800000000002234e08b9baf3800000000002d28a593c15f9 <|
  0x800000000001c92450a4bef3800000000001914338ddff7680000000000000008267793b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6932` pass. -/
theorem node6932_first : firstCheck 6932 node6932 = true := by
  cega

/-- The fields `13` to `24` of the node `6932` pass. -/
theorem node6932_second : fieldsCheck 13 12 6932 node6932 = true := by
  cega

/-- The stored value of the node `6933`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6933 : ℕ :=
  consChunk 288 0x7ffffffffffffe4c449f842a7ffffffffffff8d6dd953a8a7fffffffffffffe009f618e5 <|
  consChunk 288 0x7ffffffffffffdcabdaaa1d180000000000000e046d563f7800000000000038abc6fc63e <|
  consChunk 288 0x800000000000010308eb47587ffffffffffffe998915d4588000000000000061f9e66e0c <|
  consChunk 288 0x7ffffffffffffed685359d07800000000000002dc97125067fffffffffffff5596b1d4a7 <|
  consChunk 288 0x800000000000004c537e7adb800000000000007583a3a5477ffffffffffffffe6804e9ac <|
  consChunk 288 0x7fffffffffffffe3e900f9457fffffffffffff86b369465680000000000000668b2a2e1b <|
  consChunk 288 0x7fffffffffffffbfabf153137fffffffffffffdb0c506c6c800000000000004cd7adf791 <|
  consChunk 288 0x8000000000000018c09ab7e9800000000000004df4411c7580000000000000487b196f94 <|
  consChunk 288 0x8000000014b0c2f2389743bb800000000449a0a2841e7f1f80000000000000295c41a3d9 <|
  consChunk 288 0x8000000002687ee56c5f38ea80000000039225cdf1837e1e800000000691a9fc99151283 <|
  consChunk 288 0x800000000027e7464c8181cd8000000000e5f564ed15214c80000000016a18e2fc156473 <|
  consChunk 288 0x80000000002eb90f8c69782a8000000000591a40768bf351800000000084db7297c389a7 <|
  consChunk 288 0x80000000000c7dc4152d1d9e800000000026841822858dd680000000000eead797b9e0f8 <|
  consChunk 288 0x800000000011a628e43e8afb800000000003c92f0dadadb580000000001036fc0dcda777 <|
  consChunk 288 0x800000000005108f48b47e008000000000066cb10d2620ce800000000006955b78b1138f <|
  consChunk 288 0x800000000001f8a3f48e6b2880000000000a711e5875fead800000000002b2190188b05b <|
  consChunk 288 0x80000000000000b60f5b85a980000000000232cdbe863e04800000000002df969690bbc7 <|
  0x800000000001cbf45a460f7e80000000000196777ff4bb348000000000000000846bb27b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6933` pass. -/
theorem node6933_first : firstCheck 6933 node6933 = true := by
  cega

/-- The fields `13` to `24` of the node `6933` pass. -/
theorem node6933_second : fieldsCheck 13 12 6933 node6933 = true := by
  cega

/-- The stored value of the node `6934`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6934 : ℕ :=
  consChunk 288 0x7ffffffffffffe5f7e30e4567ffffffffffff8e1259dbabb7fffffffffffffcb1e019444 <|
  consChunk 288 0x7ffffffffffffdcc88f051eb80000000000000d452629405800000000000038982557992 <|
  consChunk 288 0x80000000000000ff716e060b7ffffffffffffe967acbc54a800000000000005afa84b694 <|
  consChunk 288 0x7ffffffffffffed0dee171348000000000000027de75d1d27fffffffffffff56cf6a04b6 <|
  consChunk 288 0x8000000000000048e83ce3af8000000000000076064536458000000000000000e048027b <|
  consChunk 288 0x7fffffffffffffe310e9531f7fffffffffffff85ef1605208000000000000069f3444276 <|
  consChunk 288 0x7fffffffffffffbc554ed4947fffffffffffffdde13cdb5e800000000000004d720ffe35 <|
  consChunk 288 0x8000000000000016f0f3da31800000000000005019f8425a8000000000000049288e5d23 <|
  consChunk 288 0x800000001510b478ca14868680000000046794dded725f44800000000000002a5e24555f <|
  consChunk 288 0x80000000027672dda579c76e8000000003a172ff7e0afb328000000006b7481451c4254e <|
  consChunk 288 0x8000000000285f4bcad234c18000000000eb3ec35bbdb3968000000001702ce356ca48a3 <|
  consChunk 288 0x80000000002fb1dcf188daf180000000005b088b47f40e968000000000873eb33ce19131 <|
  consChunk 288 0x80000000000cb57bcbdd4c5a8000000000277030dce3eaa280000000000f283b925bfcfa <|
  consChunk 288 0x800000000011ffe1e9ea8084800000000003e7a29f6609a08000000000107f48050b8aab <|
  consChunk 288 0x80000000000529a0f48a89b2800000000006880bb23c13f8800000000006bcbbc034e343 <|
  consChunk 288 0x8000000000020915a25cfbd480000000000aa7c4cc4f2f9c800000000002cf7dceb75d4e <|
  consChunk 288 0x80000000000000bb0cca310b80000000000242b1e12aca99800000000002ed40594f7c90 <|
  0x800000000001cece537bf5bc8000000000019bc6cb27d2198000000000000000867a70da

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6934` pass. -/
theorem node6934_first : firstCheck 6934 node6934 = true := by
  cega

/-- The fields `13` to `24` of the node `6934` pass. -/
theorem node6934_second : fieldsCheck 13 12 6934 node6934 = true := by
  cega

/-- The stored value of the node `6935`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6935 : ℕ :=
  consChunk 288 0x7ffffffffffffe7402cc82317ffffffffffff8ed21ea62bc7fffffffffffffb5026425b0 <|
  consChunk 288 0x7ffffffffffffdcec67ee1ab80000000000000c797291ffe8000000000000387a8c09f58 <|
  consChunk 288 0x80000000000000fb7f9c3fd87ffffffffffffe937d90966280000000000000538dc7e155 <|
  consChunk 288 0x7ffffffffffffecb1f7cdedf80000000000000219cf28d807fffffffffffff583318dd4b <|
  consChunk 288 0x80000000000000454207883780000000000000767c52dd5d8000000000000003774d1a88 <|
  consChunk 288 0x7fffffffffffffe235405beb7fffffffffffff8535211065800000000000006d76801206 <|
  consChunk 288 0x7fffffffffffffb8dcdf226c7fffffffffffffe0e3757e51800000000000004e09012452 <|
  consChunk 288 0x800000000000001504f187ea80000000000000524de5969f8000000000000049d39ee142 <|
  consChunk 288 0x8000000015733d003eec90d18000000004868e312ce8c6ed800000000000002b655593d2 <|
  consChunk 288 0x800000000284d5a0c71fd4758000000003b122fdde7128928000000006de10469f34fe21 <|
  consChunk 288 0x800000000028d93248c063eb8000000000f0b13ee209ca40800000000176699ff92968bd <|
  consChunk 288 0x800000000030b38b1486f0bd80000000005d04c48e64add5800000000089b39bcec4f3eb <|
  consChunk 288 0x80000000000cee878e346d9080000000002863176c90d75380000000000f6662786090ca <|
  consChunk 288 0x8000000000125bc6d0746e7c8000000000040710f1d05cb4800000000010ca87ee29be42 <|
  consChunk 288 0x800000000005440caf88b4dc800000000006a40025b4b0c6800000000006e51d1167fc83 <|
  consChunk 288 0x8000000000021a08133e14f380000000000adfb098503f29800000000002ee2b25e76653 <|
  consChunk 288 0x80000000000000c032ff9f3c80000000000252fd1ffea8c4800000000002fb8ed6ff230e <|
  0x800000000001d1b265a5b866800000000001a131bfde708080000000000000008893f917

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6935` pass. -/
theorem node6935_first : firstCheck 6935 node6935 = true := by
  cega

/-- The fields `13` to `24` of the node `6935` pass. -/
theorem node6935_second : fieldsCheck 13 12 6935 node6935 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
