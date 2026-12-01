/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0415
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3416` to `3423` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3416` to `3423`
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

* `node3416` to `node3423`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3416_first`, `_second` to `node3423_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3416`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3416 : ℕ :=
  consChunk 288 0x800000000000088dd69625c18000000000000eb9ac4b04607ffffffffffff0bee86d3e0d <|
  consChunk 288 0x8000000000000458856ac85e7ffffffffffffc40deca4b5c7ffffffffffffc0f2ee641ed <|
  consChunk 288 0x7ffffffffffffe8fa937af7e80000000000000fee74180997ffffffffffffd451774a413 <|
  consChunk 288 0x80000000000000aff22ae1187ffffffffffffe5540be7d2c8000000000000192335e7a32 <|
  consChunk 288 0x7fffffffffffff9a0cb42ece7fffffffffffff5e075ac4fc80000000000000e3d02538d0 <|
  consChunk 288 0x7fffffffffffffae7a5cac9e80000000000000c3b1b48581800000000000002eea46d02d <|
  consChunk 288 0x800000000000000832109ca780000000000000c018f28aa67fffffffffffff7cc4a387f6 <|
  consChunk 288 0x7fffffffffffffbc338b963e7fffffffffffffd27f9e43cf7fffffffffffffa3d4656cb0 <|
  consChunk 288 0x800000040689756ebd3ba3f980000004b9fbd2caef9c3501800000000000002dfafc36aa <|
  consChunk 288 0x800000007a11410788a836f480000000d136be58466c8d8c8000000207c83c2ba2a4f2ba <|
  consChunk 288 0x8000000005cfb05a9a78988f800000003b73a8b1276e04c38000000065de2133e4646c36 <|
  consChunk 288 0x800000000cd70e482c5cbbe580000000129d1ef0b76a6f46800000001f5733241e5cbd4c <|
  consChunk 288 0x800000000408d741c53106318000000006d6b51a00ef6b6f800000000380636629ff48f6 <|
  consChunk 288 0x8000000003198b19449cdc898000000000118e7aa988a1f480000000043583851a7dee77 <|
  consChunk 288 0x800000000280c60fbb2a0b2880000000022254f1ac0d1b6e8000000000bbdf66bd7dc38d <|
  consChunk 288 0x80000000000fdf43f67d26b180000000024a5bc0aa9f73eb80000000003cb945a873bafa <|
  consChunk 288 0x800000000000000a09d43d0680000000000e1c637830fa508000000000a7e8f93382fffc <|
  0x80000000000bfb46f4c4b77180000000000c07d4617832178000000000000000181c060c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3416` pass. -/
theorem node3416_first : firstCheck 3416 node3416 = true := by
  cega

/-- The fields `13` to `24` of the node `3416` pass. -/
theorem node3416_second : fieldsCheck 13 12 3416 node3416 = true := by
  cega

/-- The stored value of the node `3417`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3417 : ℕ :=
  consChunk 288 0x800000000000089090a0f6798000000000000eac23229ee57ffffffffffff0ca44f288c4 <|
  consChunk 288 0x80000000000004553fbe6bdc7ffffffffffffc42af9419967ffffffffffffc089f676e27 <|
  consChunk 288 0x7ffffffffffffe8d016e425580000000000000ffb8bca4b77ffffffffffffd412803cb66 <|
  consChunk 288 0x80000000000000b14acbfbb07ffffffffffffe56a97adcac800000000000018ed03a0745 <|
  consChunk 288 0x7fffffffffffff98eb45e5ff7fffffffffffff5ddf99a0d380000000000000e72c4c9f68 <|
  consChunk 288 0x7fffffffffffffb11e7bfa9580000000000000c19af362e3800000000000002f2b8f9d4f <|
  consChunk 288 0x800000000000000914489bd180000000000000c015dfe9f47fffffffffffff7c34fc6803 <|
  consChunk 288 0x7fffffffffffffbd54b8d9e57fffffffffffffd45c8839227fffffffffffffa13c5d1509 <|
  consChunk 288 0x800000040b9379eae21e2d1b80000004bef4a065edbb052a800000000000002e9ad5b2dd <|
  consChunk 288 0x800000007ad8237fdceb64d980000000d2f47730777b34bc800000020bca82c77efa0fe6 <|
  consChunk 288 0x8000000005de156cbe9eff93800000003bf52e9d5b3d0a2d80000000666a507cf71facaa <|
  consChunk 288 0x800000000ce5adc10817cd988000000012afef4912f64587800000001fa08cd60ef1834d <|
  consChunk 288 0x80000000040fe2f1dd6a23d38000000006eb077095cd1b4a8000000003888d1bd3844fc2 <|
  consChunk 288 0x80000000031b2f112cc04f038000000000119e6c9497749a8000000004415ceda5648379 <|
  consChunk 288 0x800000000283dac809b8ac01800000000223c55f7de358f28000000000badb4a04c904ca <|
  consChunk 288 0x80000000000fd1b95130bfbd800000000253fb20dcd6041c80000000003cd1d302f61ca6 <|
  consChunk 288 0x8000000000000009d8e66d5380000000000e35eda47699838000000000a902d3a7ab14f4 <|
  0x80000000000bff4332c5103780000000000c0bb17da3191e800000000000000017e03823

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3417` pass. -/
theorem node3417_first : firstCheck 3417 node3417 = true := by
  cega

/-- The fields `13` to `24` of the node `3417` pass. -/
theorem node3417_second : fieldsCheck 13 12 3417 node3417 = true := by
  cega

/-- The stored value of the node `3418`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3418 : ℕ :=
  consChunk 288 0x80000000000008933a8f5f478000000000000e9ec03104e07ffffffffffff0d5945c1c78 <|
  consChunk 288 0x8000000000000451f81130a57ffffffffffffc446a16a7547ffffffffffffc02199c55b9 <|
  consChunk 288 0x7ffffffffffffe8a499bda6680000000000001008834d2c27ffffffffffffd3d51db42d7 <|
  consChunk 288 0x80000000000000b2906d1a617ffffffffffffe582550ce37800000000000018b82d4b17c <|
  consChunk 288 0x7fffffffffffff97b01c7ecb7fffffffffffff5db9abf9a280000000000000ea7b995e61 <|
  consChunk 288 0x7fffffffffffffb3bbcb9dd180000000000000bf92ae5822800000000000002f5edfc5d0 <|
  consChunk 288 0x8000000000000009e683ab2380000000000000bff1f6a6187fffffffffffff7ba9234b05 <|
  consChunk 288 0x7fffffffffffffbe59eacd4b7fffffffffffffd6425d12dc7fffffffffffff9ea6631ae0 <|
  consChunk 288 0x80000004109f4d420b920ca580000004c3eb482bfffa8fa4800000000000002f23551a0f <|
  consChunk 288 0x800000007ba011530cd07c7880000000d4b4e581253720cf800000020fd03668ba86d1ef <|
  consChunk 288 0x8000000005ec91dbc3afbc68800000003c770af24ea030df8000000066f62dd719316f23 <|
  consChunk 288 0x800000000cf3f43e6e3885f98000000012c3092fa3cf6d17800000001fea9c714b8193d8 <|
  consChunk 288 0x800000000416f075888e48ee8000000006ff800c64de6db4800000000390a94b62fe630c <|
  consChunk 288 0x80000000031cf11c883aea09800000000011b0232f5b012e80000000044d69bff50e7d8b <|
  consChunk 288 0x800000000286ac5d5403172d800000000225332de52a091f8000000000b9df88ed02c8a6 <|
  consChunk 288 0x80000000000fc36cd21dc03480000000025db4a566914d5d80000000003cec835ac8c6e2 <|
  consChunk 288 0x8000000000000009a8f6791980000000000e4cae41e306ac8000000000aa3a0440581efe <|
  0x80000000000c0338af5ad32c80000000000c0f8821242297800000000000000017a4dda5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3418` pass. -/
theorem node3418_first : firstCheck 3418 node3418 = true := by
  cega

/-- The fields `13` to `24` of the node `3418` pass. -/
theorem node3418_second : fieldsCheck 13 12 3418 node3418 = true := by
  cega

/-- The stored value of the node `3419`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3419 : ℕ :=
  consChunk 288 0x8000000000000895d480d95d8000000000000e9182c5c8ca7ffffffffffff0e0d6daf33c <|
  consChunk 288 0x800000000000044eaed60b8e7ffffffffffffc460e986b997ffffffffffffbfb9d9995ae <|
  consChunk 288 0x7ffffffffffffe87826adc9b80000000000001015586e59d7ffffffffffffd3994ccb320 <|
  consChunk 288 0x80000000000000b3c33dc66a7ffffffffffffe59b365fbb380000000000001884b8d5254 <|
  consChunk 288 0x7fffffffffffff965c14fa0a7fffffffffffff5d957c94a380000000000000edbd5d651d <|
  consChunk 288 0x7fffffffffffffb65133cf1a80000000000000bd99502e34800000000000002f844bf09c <|
  consChunk 288 0x800000000000000aa87c5fe880000000000000bfae1149d07fffffffffffff7b211d65b7 <|
  consChunk 288 0x7fffffffffffffbf433c99437fffffffffffffd8300130a57fffffffffffff9c13b9b4ad <|
  consChunk 288 0x8000000415acae7162c7a80b80000004c8df8fcac065e6f9800000000000002f946c7d48 <|
  consChunk 288 0x800000007c6904f61d6f697280000000d67800758968525d8000000213d935a968e27999 <|
  consChunk 288 0x8000000005fb24d8e8a464af800000003cf934f8fd241521800000006781b2686c666245 <|
  consChunk 288 0x800000000d01e0df2cd55a3b8000000012d66db8b6f8311780000000203560d5af8ed2af <|
  consChunk 288 0x80000000041dffc755b072cf8000000007141c3ac840c5eb800000000398b64e7c6898ff <|
  consChunk 288 0x80000000031ed21a200900d6800000000011c35a1b463dd0800000000459aa24f92804a0 <|
  consChunk 288 0x80000000028939ca11c87ee58000000002269e5a63317b978000000000b8ed49b9d84e61 <|
  consChunk 288 0x80000000000fb4f9123ae40e80000000026786ac28d2895380000000003d0957663e91ef <|
  consChunk 288 0x800000000000000979feae8780000000000e603002924fea8000000000ab8e913e1f970b <|
  0x80000000000c07273505ef5280000000000c135815d14b4380000000000000001769f658

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3419` pass. -/
theorem node3419_first : firstCheck 3419 node3419 = true := by
  cega

/-- The fields `13` to `24` of the node `3419` pass. -/
theorem node3419_second : fieldsCheck 13 12 3419 node3419 = true := by
  cega

/-- The stored value of the node `3420`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3420 : ℕ :=
  consChunk 288 0x80000000000008985e2e7cd58000000000000e8469c7f8f87ffffffffffff0ec0d02ea84 <|
  consChunk 288 0x800000000000044b643061f27ffffffffffffc479db29cd57ffffffffffffbf52bcdb5fd <|
  consChunk 288 0x7ffffffffffffe84acc2a6a78000000000000102207927537ffffffffffffd35f0eb675c <|
  consChunk 288 0x80000000000000b4e35669367ffffffffffffe5b530b221380000000000001852a8505fe <|
  consChunk 288 0x7fffffffffffff94f02fd40e7fffffffffffff5d72f6e60080000000000000f0f0cd6894 <|
  consChunk 288 0x7fffffffffffffb8ddbc9ada80000000000000bbaf28f6dc800000000000002f9bfb3807 <|
  consChunk 288 0x800000000000000b59ebfd4880000000000000bf4aff1e277fffffffffffff7a9cf06c9e <|
  consChunk 288 0x7fffffffffffffc010e11a037fffffffffffffda244d87ad7fffffffffffff9985a67e2b <|
  consChunk 288 0x800000041abb4e650270470280000004cdd12f046752613b800000000000002fee25e8c5 <|
  consChunk 288 0x800000007d32f598967ea26580000000d83dbab6c49782598000000217e55612524546b2 <|
  consChunk 288 0x800000000609cd52b66ae57c800000003d7ba1cbbbf52ed180000000680cd433c323f899 <|
  consChunk 288 0x800000000d0f72365ef0678f8000000012ea1d0ade6509f4800000002080d7997b608305 <|
  consChunk 288 0x80000000042510e5ebaeec6a800000000728d8bb08684b388000000003a0b24cd08fe004 <|
  consChunk 288 0x800000000320d2c21658a510800000000011d7d0b95b094e8000000004661e12d5a536bc <|
  consChunk 288 0x80000000028b82146839e42780000000022806e3ac36f7918000000000b805940999e824 <|
  consChunk 288 0x80000000000fa6fd91a17cc98000000002716f5c8334396480000000003d284e7ce47451 <|
  consChunk 288 0x80000000000000094bf9806380000000000e7004723b32aa8000000000ad0081b6780603 <|
  0x80000000000c0b0e7809aed980000000000c17210f447b718000000000000000172f81fd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3420` pass. -/
theorem node3420_first : firstCheck 3420 node3420 = true := by
  cega

/-- The fields `13` to `24` of the node `3420` pass. -/
theorem node3420_second : fieldsCheck 13 12 3420 node3420 = true := by
  cega

/-- The stored value of the node `3421`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3421 : ℕ :=
  consChunk 288 0x800000000000089ad6efdef78000000000000e7773ba98dd7ffffffffffff0f737c5ff4e <|
  consChunk 288 0x800000000000044817f8d4017ffffffffffffc49184c7fa97ffffffffffffbeec4fc7d2e <|
  consChunk 288 0x7ffffffffffffe81c9c304088000000000000102e8bccac97ffffffffffffd326687d8d8 <|
  consChunk 288 0x80000000000000b5f0ba84d27ffffffffffffe5d03b8fd5780000000000001821fa36c0e <|
  consChunk 288 0x7fffffffffffff936d8e29cd7fffffffffffff5d5207a55380000000000000f41503ec08 <|
  consChunk 288 0x7fffffffffffffbb608bea8580000000000000b9d46f27f9800000000000002fa62567de <|
  consChunk 288 0x800000000000000bfa8be0c180000000000000bec985296a7fffffffffffff7a1ca33ef3 <|
  consChunk 288 0x7fffffffffffffc0c322633f7fffffffffffffdc1e11bee57fffffffffffff96fd718283 <|
  consChunk 288 0x800000041fcad74ce69b160280000004d2bfd764ebbe6e9b800000000000003030a20211 <|
  consChunk 288 0x800000007dfdd88743b730ae80000000da0604282828964b800000021bf468370eef6ac3 <|
  consChunk 288 0x8000000006188a10d79eb8f4800000003dfe453e0bf7376980000000689787899f326cbd <|
  consChunk 288 0x800000000d1ca69d87c05d268000000012fe16c15373614c8000000020ccfd8c726ce271 <|
  consChunk 288 0x80000000042c23d2a225d82780000000073db1edca1ab5828000000003a89b52c28bbb69 <|
  consChunk 288 0x800000000322f3b3746e663d800000000011ed4abbc5cd9b800000000472c55f2932f069 <|
  consChunk 288 0x80000000028d8461b8d1e4b68000000002296cc8af7c5ee78000000000b7295804981505 <|
  consChunk 288 0x80000000000f9a1c1156476680000000027b6cae1562e35480000000003d4966480926f2 <|
  consChunk 288 0x80000000000000091ee1850d80000000000e7bc3e26056b48000000000ae8fdfe83aebdd <|
  0x80000000000c0eee248c86b980000000000c1ae2b8fb69f2800000000000000016f5804e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3421` pass. -/
theorem node3421_first : firstCheck 3421 node3421 = true := by
  cega

/-- The fields `13` to `24` of the node `3421` pass. -/
theorem node3421_second : fieldsCheck 13 12 3421 node3421 = true := by
  cega

/-- The stored value of the node `3422`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3422 : ℕ :=
  consChunk 288 0x800000000000089d3dd4bd4a8000000000000e6a9ed6c7c97ffffffffffff102585b9af9 <|
  consChunk 288 0x8000000000000444c9d184807ffffffffffffc4a7f85fc367ffffffffffffbe86a27d2de <|
  consChunk 288 0x7ffffffffffffe7edab34a268000000000000103adf4342d7ffffffffffffd2ef61dac28 <|
  consChunk 288 0x80000000000000b6eb604f9e7ffffffffffffe5ec504b03c800000000000017f2aa5d181 <|
  consChunk 288 0x7fffffffffffff91d568959f7fffffffffffff5d329d205980000000000000f7290b988d <|
  consChunk 288 0x7fffffffffffffbdd8df1b5580000000000000b809447720800000000000002fa30ed283 <|
  consChunk 288 0x800000000000000c8a18f20080000000000000be2a638b1d7fffffffffffff79a03e3ecf <|
  consChunk 288 0x7fffffffffffffc15a5f9fde7fffffffffffffde1c1863dc7fffffffffffff947c61a735 <|
  consChunk 288 0x8000000424daf5904c546f0c80000004d7ab3d7a1d135bff80000000000000305c14e2e8 <|
  consChunk 288 0x800000007ec9a300de3107d480000000dbd0cc4715a8ab6c8000000220063cf8308bf503 <|
  consChunk 288 0x80000000062759d84ad51db2800000003e81130e871c48e4800000006921c0e288ef6710 <|
  consChunk 288 0x800000000d297c9bc035ca108000000013125a6c083c3afd800000002119cf687792d4b1 <|
  consChunk 288 0x800000000433388fd782db0f800000000752a4146d41246d8000000003b06f6fdbaec2cc <|
  consChunk 288 0x8000000003253585206c62cc80000000001203902803efcd80000000047f9fd9f60d8cfa <|
  consChunk 288 0x80000000028f400eeb80141c80000000022ad007897b62b58000000000b659774b727216 <|
  consChunk 288 0x80000000000f8ef5f443979c8000000002857c7299925d2380000000003d6c9a28c1acfd <|
  consChunk 288 0x8000000000000008f2b1758280000000000e830cf71ac3b88000000000b03cbbfb72c2b5 <|
  0x80000000000c12c6073f415580000000000c1e9cc55a0554800000000000000016bbf0fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3422` pass. -/
theorem node3422_first : firstCheck 3422 node3422 = true := by
  cega

/-- The fields `13` to `24` of the node `3422` pass. -/
theorem node3422_second : fieldsCheck 13 12 3422 node3422 = true := by
  cega

/-- The stored value of the node `3423`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3423 : ℕ :=
  consChunk 288 0x800000000000089f91cdf23f8000000000000e5de935fa577ffffffffffff10d70193c98 <|
  consChunk 288 0x800000000000044179457e807ffffffffffffc4bd496169d7ffffffffffffbe21c6b2c87 <|
  consChunk 288 0x7ffffffffffffe7be0e8bddb80000000000001046fbcb1617ffffffffffffd2ba038084e <|
  consChunk 288 0x80000000000000b7d33c05b77ffffffffffffe60968e3654800000000000017c4b35fffb <|
  consChunk 288 0x7fffffffffffff902901a7f57fffffffffffff5d14a7391680000000000000fa2beea58d <|
  consChunk 288 0x7fffffffffffffc04601945f80000000000000b64dbd6ca4800000000000002f93029d0c <|
  consChunk 288 0x800000000000000d0858524e80000000000000bd6e5de7657fffffffffffff7927cb41ad <|
  consChunk 288 0x7fffffffffffffc1d709a5587fffffffffffffe01d2c70977fffffffffffff9203b725b0 <|
  consChunk 288 0x8000000429eb60679d45660880000004dc932187f5ff81c4800000000000003070c1d13a <|
  consChunk 288 0x800000007f964c15cc422df580000000dd9e04a971a4f8ac80000002241aaac41e3a91c3 <|
  consChunk 288 0x8000000006363b8ffee93f73800000003f04001fefc415368000000069ab76ba67fab27c <|
  consChunk 288 0x800000000d35f34b17ede9cf800000001326e811385623b48000000021674a88ddd78299 <|
  consChunk 288 0x80000000043a4f1f61a8ab2e800000000767ab9290e66e3c8000000003b82cd6805e8eba <|
  consChunk 288 0x80000000032798d689d22b5c8000000000121a6cdfd251d780000000048cad6b2de699d4 <|
  consChunk 288 0x800000000290b4c81e46531780000000022c309c9ae498ae8000000000b596cd7b1b1717 <|
  consChunk 288 0x80000000000f8629f53d60c580000000028f9c60bfe7e72880000000003d91e28caa22a0 <|
  consChunk 288 0x8000000000000008c7642c6e80000000000e858435c97df78000000000b2072ec67e6ae3 <|
  0x80000000000c1695d696147c80000000000c224f1e149ed480000000000000001682d3b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3423` pass. -/
theorem node3423_first : firstCheck 3423 node3423 = true := by
  cega

/-- The fields `13` to `24` of the node `3423` pass. -/
theorem node3423_second : fieldsCheck 13 12 3423 node3423 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
