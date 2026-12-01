/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0379
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3128` to `3135` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3128` to `3135`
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

* `node3128` to `node3135`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3128_first`, `_second` to `node3135_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3128`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3128 : ℕ :=
  consChunk 288 0x8000000000145d3a8bdc975f80000000002449b29b2bd36c7fffffffffe6b52144b90d29 <|
  consChunk 288 0x8000000000089dea20dcd2587ffffffffff2f07fc7a505627ffffffffff2d483465db0ec <|
  consChunk 288 0x7ffffffffffa41d640649496800000000002e16459004a4d7ffffffffff8ac322c2dcb9f <|
  consChunk 288 0x8000000000014e6c435cf9597ffffffffffc430710b0791d8000000000042a9a728c6548 <|
  consChunk 288 0x7ffffffffffd9dbf657b6e567ffffffffffe5052011137aa8000000000024e509f5c0ef3 <|
  consChunk 288 0x7fffffffffff678c4fc509c08000000000020f71fef601c180000000000045500ad20ac7 <|
  consChunk 288 0x7fffffffffffa03118dad39f8000000000015ba1b7660ffe7ffffffffffeecc303883d81 <|
  consChunk 288 0x7fffffffffff289ca9db3e807fffffffffffcd52c2976ded7ffffffffffe804ea33e2afe <|
  consChunk 288 0x800000dc6bec1b13b57ad1808000005e0671a730dd7656108000000000001aee989c636a <|
  consChunk 288 0x8000001eabc8d92f514e42c080000020b79c1897fe5ace9880000052f3c4a871a43f1550 <|
  consChunk 288 0x80000001988fa5c6941640188000000976c56407974edda88000000ef752b1fa76bb2d24 <|
  consChunk 288 0x80000002661e9ea675e415778000000342f7d038bde2a5b2800000066d82f61c50813fc6 <|
  consChunk 288 0x8000000093180314043dc7fd80000001061ead6ab9da62b3800000007bf22758d873a77d <|
  consChunk 288 0x80000000d2c6f4f012a39f3d8000000002b94008512890c380000000f3a49888ba0e8370 <|
  consChunk 288 0x800000004eddd3aae97db8af8000000041a09d53aab16ee68000000016815e0d67c202dd <|
  consChunk 288 0x8000000001e19774cbbed3218000000069f9ddc09453eafe80000000054dfa56bb445210 <|
  consChunk 288 0x8000000000002fb0e0a245278000000000c26bbcbd4e8ff4800000002759a18cc4a7458c <|
  0x80000000008ad5f4fb9af13b80000000008d149c8da09c0c800000000000000695112638

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3128` pass. -/
theorem node3128_first : firstCheck 3128 node3128 = true := by
  cega

/-- The fields `13` to `24` of the node `3128` pass. -/
theorem node3128_second : fieldsCheck 13 12 3128 node3128 = true := by
  cega

/-- The stored value of the node `3129`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3129 : ℕ :=
  consChunk 288 0x8000000000147b6c8e0e4e0e80000000002455e4617723ae7fffffffffe6cd3661435f94 <|
  consChunk 288 0x800000000008ad683e18165f7ffffffffff2e78b6988bdc17ffffffffff2c40cb8c38317 <|
  consChunk 288 0x7ffffffffffa38ca9a3a3620800000000002e7cee8ddce907ffffffffff8a9e609fdc900 <|
  consChunk 288 0x80000000000156af226a3eb37ffffffffffc41eb2b240a938000000000042e2c29ef1ac1 <|
  consChunk 288 0x7ffffffffffd9e636cc176f77ffffffffffe4cf5d472f87080000000000250165bb1d1e3 <|
  consChunk 288 0x7fffffffffff6566cf9fdd7f80000000000213ca0ab542a1800000000000430d479254ad <|
  consChunk 288 0x7fffffffffffa1b34348afa38000000000015a0751a3e3567ffffffffffeea19e6c9cd03 <|
  consChunk 288 0x7fffffffffff27cd5af2ea677fffffffffffcce3cf4b3e007ffffffffffe7d67c7d70380 <|
  consChunk 288 0x800000dad76ee7786e381ac08000005d5b3763821cf634f08000000000001b48d278b4f8 <|
  consChunk 288 0x8000001e729ae44a992e5cc8800000207d427452f863ced0800000526642b2dcc18f9a30 <|
  consChunk 288 0x800000019693b21bff3065e28000000961cd4aefc7d0c6308000000ee047b944d1b4b1d0 <|
  consChunk 288 0x8000000261a5abafa930edc4800000033bdfb3d9e5e5142680000006646d3de33aee3380 <|
  consChunk 288 0x80000000923fe65ee791ed67800000010401d79457d3ab2a800000007bae63c3cabe92a4 <|
  consChunk 288 0x80000000d1e76c72b6c7c7da80000000029ce8a6e5437ea280000000f12dedda6d7a0e43 <|
  consChunk 288 0x800000004dc35180de700d5080000000413a3cfe4178c08d80000000167d80c377832e77 <|
  consChunk 288 0x8000000001d99adf535e82608000000069986928f51baa66800000000533c4a10b677e6d <|
  consChunk 288 0x8000000000002e58cf6774718000000000c334ad50b2985e800000002700ea9ca1246fe5 <|
  0x80000000008945af41c283f480000000008b8036debf0e7d80000000000000067b9df0c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3129` pass. -/
theorem node3129_first : firstCheck 3129 node3129 = true := by
  cega

/-- The fields `13` to `24` of the node `3129` pass. -/
theorem node3129_second : fieldsCheck 13 12 3129 node3129 = true := by
  cega

/-- The stored value of the node `3130`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3130 : ℕ :=
  consChunk 288 0x8000000000148e9a4a32d89f800000000024501ca860805d7fffffffffe6f047bb48c355 <|
  consChunk 288 0x800000000008b827441387857ffffffffff2e541f35892427ffffffffff2ba9c9a5faaba <|
  consChunk 288 0x7ffffffffffa32d96d365303800000000002ec8edad77f127ffffffffff8ab428b28d886 <|
  consChunk 288 0x8000000000015dfc96a750467ffffffffffc42b10d2923228000000000042f969b5143cf <|
  consChunk 288 0x7ffffffffffda0375f79de1e7ffffffffffe4a8c93d62acd80000000000250be2a6a9611 <|
  consChunk 288 0x7fffffffffff638fdf3c307f80000000000216f6f4c2f95a80000000000040ca45564099 <|
  consChunk 288 0x7fffffffffffa3456a4f57f480000000000157d546a32b0d7ffffffffffee81108ffd75e <|
  consChunk 288 0x7fffffffffff275cfbe2b8957fffffffffffcc9f5c1858a97ffffffffffe7b6235efbe76 <|
  consChunk 288 0x800000d9265c415e7e5f02a08000005ca0434355a48c22808000000000001b9456426447 <|
  consChunk 288 0x8000001e357e527e97e11100800000203f508b8327fe036880000051cf5a6ac488e52bc0 <|
  consChunk 288 0x8000000194756a7a7e62782b800000094b93fa9c6587dab28000000ec7b9c3c46deff224 <|
  consChunk 288 0x800000025ccd5a45f4cfd59880000003346d84d525f98eff800000065a9eecdbfe67b9be <|
  consChunk 288 0x80000000915932c142693a728000000101ce032e143c1df4800000007b6a11969976bea2 <|
  consChunk 288 0x80000000d0f2455546ff11988000000002811681c4c7754e80000000ee8eb5788695e7b2 <|
  consChunk 288 0x800000004c9f0e814f7e53978000000040ce00962d8c65528000000016791d942aa1822f <|
  consChunk 288 0x8000000001d181e0a1f81277800000006928535941808b29800000000519abd3b513bd48 <|
  consChunk 288 0x8000000000002d081ad56cc28000000000c3bf5bfb68581e8000000026a6e50a3a90f4cd <|
  0x800000000087a5e53b436bb6800000000089dc1640187fcd800000000000000662239618

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3130` pass. -/
theorem node3130_first : firstCheck 3130 node3130 = true := by
  cega

/-- The fields `13` to `24` of the node `3130` pass. -/
theorem node3130_second : fieldsCheck 13 12 3130 node3130 = true := by
  cega

/-- The stored value of the node `3131`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3131 : ℕ :=
  consChunk 288 0x8000000000149734060b0a09800000000024392f27b32fa97fffffffffe71dbb9c110d89 <|
  consChunk 288 0x800000000008be55821426717ffffffffff2e958456587bc7ffffffffff2b7e91fa5f5ec <|
  consChunk 288 0x7ffffffffffa2fe3eee5ff05800000000002efb33227ad9f7ffffffffff8b01bf1bf54a5 <|
  consChunk 288 0x8000000000016459257adb967ffffffffffc45428a3099d58000000000042ef212322092 <|
  consChunk 288 0x7ffffffffffda32b86d11d547ffffffffffe490d58e2aef48000000000025054d6caf344 <|
  consChunk 288 0x7fffffffffff6205f708b072800000000002190309df2e878000000000003e893108ffcd <|
  consChunk 288 0x7fffffffffffa4e592a281ee80000000000155156340b5ef7ffffffffffee6a2d467c940 <|
  consChunk 288 0x7fffffffffff2747048805ff7fffffffffffcc82efc84e037ffffffffffe7a364018334c <|
  consChunk 288 0x800000d757a7104f5bf050408000005bd55182fbfd7950e08000000000001bd0ce363b4b <|
  consChunk 288 0x8000001df450d6567970a7c08000001ffd9a9f8fd4e1ede0800000512ea4d15e59c8b8e0 <|
  consChunk 288 0x800000019230d9569100a4b78000000934125ae58a7344ee8000000ead929e0d740fcd24 <|
  consChunk 288 0x800000025793250606c823f1800000032c9e80282823878780000006500e06efa091ce0b <|
  consChunk 288 0x800000009062e855cd770bb380000000ff82a5db68e905ed800000007b239a656618adba <|
  consChunk 288 0x80000000cfe590371705ccfd800000000265db2819275b9e80000000ebc6abd53fa2bc71 <|
  consChunk 288 0x800000004b717c7a7a2f448480000000405b82a91b94d2e280000000167407ee1b23e228 <|
  consChunk 288 0x8000000001c94927c3a56c088000000068a85da9fc3c93878000000004ffba71ed2da48e <|
  consChunk 288 0x8000000000002bbef23794c48000000000c4064da4a06f1480000000264b9f02c77f893b <|
  0x800000000085f785b10b866c800000000088292c888ed76580000000000000064943b868

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3131` pass. -/
theorem node3131_first : firstCheck 3131 node3131 = true := by
  cega

/-- The fields `13` to `24` of the node `3131` pass. -/
theorem node3131_second : fieldsCheck 13 12 3131 node3131 = true := by
  cega

/-- The stored value of the node `3132`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3132 : ℕ :=
  consChunk 288 0x80000000001495ae65b1335d80000000002411f4fe3850de7fffffffffe754f657686636 <|
  consChunk 288 0x800000000008c02341d141957ffffffffff2f381051c12b07ffffffffff2bba5de4987af <|
  consChunk 288 0x7ffffffffffa2fca0ea0277a800000000002f14bc3f063d17ffffffffff8b84571fb7c5c <|
  consChunk 288 0x80000000000169ca0cdbcbee7ffffffffffc4988db3d8c728000000000042c57885dae60 <|
  consChunk 288 0x7ffffffffffda72fdfa9cd347ffffffffffe486ecf32684b8000000000024ee771f68bb7 <|
  consChunk 288 0x7fffffffffff60c76779a10680000000000219f92b3e253a8000000000003c4c080b0b73 <|
  consChunk 288 0x7fffffffffffa691e1ce0cc880000000000151d16dd494a47ffffffffffee5c9660349f6 <|
  consChunk 288 0x7fffffffffff2786eae9b6c67fffffffffffcc8c020df0db7ffffffffffe79dbba10b05e <|
  consChunk 288 0x800000d56a7a85c4071a48608000005afa3cff60fc61ceb08000000000001bfe02343716 <|
  consChunk 288 0x8000001daef7badec58c68b08000001fb7fbbf24847b8a008000005083cc8949ffb50f60 <|
  consChunk 288 0x800000018fc25f44fa6b9893800000091b43a6263a6d00d28000000e91beea0884014c10 <|
  consChunk 288 0x8000000251f542ba62dd1c578000000324708696822492d28000000644b1efd16bbf9488 <|
  consChunk 288 0x800000008f5c233f9288765980000000fd1f567777345334800000007ad965e76254a897 <|
  consChunk 288 0x80000000cebf897b0819eb4380000000024b46261115ae4580000000e8d5dfd1b62be3c9 <|
  consChunk 288 0x800000004a3b1d6343b31a5f800000003fe267eec9a29b6180000000166e10d9828b95d4 <|
  consChunk 288 0x8000000001c0eef6a88c987e8000000068176a38af6d26208000000004e5f9bb89dcf891 <|
  consChunk 288 0x8000000000002a7d7c0b00db8000000000c40486702bdc228000000025ef25b34a87cdd1 <|
  0x8000000000843b7dda5a29098000000000866869e928791a8000000000000006311f1ca4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3132` pass. -/
theorem node3132_first : firstCheck 3132 node3132 = true := by
  cega

/-- The fields `13` to `24` of the node `3132` pass. -/
theorem node3132_second : fieldsCheck 13 12 3132 node3132 = true := by
  cega

/-- The stored value of the node `3133`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3133 : ℕ :=
  consChunk 288 0x8000000000148a819df8a34e800000000023db4b590a21297fffffffffe7955b25282734 <|
  consChunk 288 0x800000000008bdc270295ff47ffffffffff3036d1c3139847ffffffffff2c5845109c022 <|
  consChunk 288 0x7ffffffffffa326aae496628800000000002f16917afcad07ffffffffff8c391793486a8 <|
  consChunk 288 0x8000000000016e5532c0a2277ffffffffffc4f6cc345eeb280000000000427e07c8da6d0 <|
  consChunk 288 0x7ffffffffffdac3433ecb9fd7ffffffffffe48a745f5b0ca8000000000024c833f61a6fb <|
  consChunk 288 0x7fffffffffff5fd25b89641280000000000219e4b9a03e6c8000000000003a1498e42cf7 <|
  consChunk 288 0x7fffffffffffa8489d6020768000000000014e1318d2d8ff7ffffffffffee57e9957c047 <|
  consChunk 288 0x7fffffffffff2818290b430e7fffffffffffccb801c481a47ffffffffffe7a4a091f26dc <|
  consChunk 288 0x800000d35e3add8d2ca8ac808000005a0efeb1ebb69d9d408000000000001c1bd799efb7 <|
  consChunk 288 0x8000001d655ffcb6248d65d08000001f6e5604fbef84e2a08000004fce8e74a62bd93950 <|
  consChunk 288 0x800000018d26baaabc815c5e80000009012565ea8157bd1a8000000e742e47493981afdc <|
  consChunk 288 0x800000024bf2a6671f3c520d800000031be21d577a34d4eb8000000638837bd415057a11 <|
  consChunk 288 0x800000008e441dcaa872ba1880000000faa3cd0b0cc84fe7800000007a89df4f0002e446 <|
  consChunk 288 0x80000000cd7e9d944e2cc462800000000231650a63ae279b80000000e5bcafdb5bb5f666 <|
  consChunk 288 0x8000000048fc80f3a0aa9441800000003f626042ae466f24800000001667078da027c22b <|
  consChunk 288 0x8000000001b873025d51975a8000000067747ed7d400402f8000000004cc71b98b7290ff <|
  consChunk 288 0x8000000000002943d668e3ec8000000000c3b5a8ea90addf80000000259184f18581280d <|
  0x80000000008272b78f0250fb8000000000849abb2b4c9217800000000000000618f39aaa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3133` pass. -/
theorem node3133_first : firstCheck 3133 node3133 = true := by
  cega

/-- The fields `13` to `24` of the node `3133` pass. -/
theorem node3133_second : fieldsCheck 13 12 3133 node3133 = true := by
  cega

/-- The stored value of the node `3134`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3134 : ℕ :=
  consChunk 288 0x8000000000147628ae0980a680000000002396122eaea9137fffffffffe7de4cf031bc89 <|
  consChunk 288 0x800000000008b766498719aa7ffffffffff318cc321db4087ffffffffff2d534545cf73c <|
  consChunk 288 0x7ffffffffffa37a3d9415c6b800000000002f01c4882fa7a7ffffffffff8d1d1f068127e <|
  consChunk 288 0x80000000000172011489bc607ffffffffffc56d6b25e615880000000000421a6cc1f139e <|
  consChunk 288 0x7ffffffffffdb2283266aead7ffffffffffe49acc0fb40f08000000000024935a317efb0 <|
  consChunk 288 0x7fffffffffff5f24db21596c80000000000218d180c3c23f80000000000037e48469714c <|
  consChunk 288 0x7fffffffffffaa0829da745180000000000149e3f7133aa97ffffffffffee5bc13b442ac <|
  consChunk 288 0x7fffffffffff28f641b38d0d7fffffffffffcd045a9b86627ffffffffffe7b783481cd49 <|
  consChunk 288 0x800000d132859bbe4d86ec808000005913acc6b4339b32008000000000001c2a50533ba4 <|
  consChunk 288 0x8000001d177e49811caf3ea88000001f2092c7880367a6c08000004f0eba0738d659ff50 <|
  consChunk 288 0x800000018a5b0d648b38f5e180000008e5b76bb09fa4f4308000000e54d3717949fea404 <|
  consChunk 288 0x80000002458afc5a744c141c8000000312f26ecd2ebc81b5800000062b7cfa91fdfa4e4d <|
  consChunk 288 0x800000008d1a3210a0a9ce8780000000f80fe336475ef805800000007a337a325f1a3a3f <|
  consChunk 288 0x80000000cc216c496a1f659380000000021843752156d92a80000000e27bc64aff2d3097 <|
  consChunk 288 0x8000000047b642835cd1967d800000003edb277aa5b4ba2780000000165eba16a2b2391a <|
  consChunk 288 0x8000000001afd652af741b508000000066bec71f8e6ecfed8000000004b3294f0fd70579 <|
  consChunk 288 0x80000000000028121774d33c8000000000c3160a6653c235800000002532c7248f7fdabb <|
  0x8000000000809e1931a5963f800000000082c109878db76e8000000000000006012d56d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3134` pass. -/
theorem node3134_first : firstCheck 3134 node3134 = true := by
  cega

/-- The fields `13` to `24` of the node `3134` pass. -/
theorem node3134_second : fieldsCheck 13 12 3134 node3134 = true := by
  cega

/-- The stored value of the node `3135`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3135 : ℕ :=
  consChunk 288 0x8000000000145920a13b88db800000000023432b0e05f8267fffffffffe82f2f19c5a3a3 <|
  consChunk 288 0x800000000008ad430a10f5297ffffffffff3334d1f6fd6727ffffffffff2ea649c102149 <|
  consChunk 288 0x7ffffffffffa3f52f941df9a800000000002ed76e7670b6e7ffffffffff8e2d87a5a3ba2 <|
  consChunk 288 0x80000000000174d4b67b5f447ffffffffffc5faee76f73d080000000000419c48fad4a6a <|
  consChunk 288 0x7ffffffffffdb8fb85154a987ffffffffffe4b75090a8406800000000002450c119b5852 <|
  consChunk 288 0x7fffffffffff5ebccd8bb0df80000000000216cba34e2e1280000000000035bd3f3eb4a1 <|
  consChunk 288 0x7fffffffffffabcf097ebde8800000000001454d71a8d0c77ffffffffffee67b4ef74845 <|
  consChunk 288 0x7fffffffffff2a1cc44f76397fffffffffffcd6e7a234a467ffffffffffe7d5cf5d1dc27 <|
  consChunk 288 0x800000cee7314d085adee2208000005808795e3fa47533408000000000001c2989484c73 <|
  consChunk 288 0x8000001cc54ee98a17c8b6608000001ecea2b9a1b4ace8108000004e443155977f7bef30 <|
  consChunk 288 0x80000001875ce0b01990fe7680000008c8fbc67d6a2bcff28000000e33a45578e701e76e <|
  consChunk 288 0x800000023ebea4da9a1ae7858000000309a14b50d858a632800000061d9a3c1c5e47f3f0 <|
  consChunk 288 0x800000008bdddb22d278e8ba80000000f56394f8bf233c408000000079d4b70514d2451c <|
  consChunk 288 0x80000000caa6cb02a8cf71098000000001ffeb2c7cffeb8680000000df1415471c551b9a <|
  consChunk 288 0x80000000466907371ba27580800000003e4c8617c0240d86800000001654f605d098ecaf <|
  consChunk 288 0x8000000001a71b22158fea638000000065f595b2e7cd90c580000000049a264b3dbef494 <|
  consChunk 288 0x80000000000026e84dcde9378000000000c222bcf4042cbf8000000024d2f5642cbccd36 <|
  0x80000000007ebe86366115c1800000000080dc3b39044fb08000000000000005e97a92e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3135` pass. -/
theorem node3135_first : firstCheck 3135 node3135 = true := by
  cega

/-- The fields `13` to `24` of the node `3135` pass. -/
theorem node3135_second : fieldsCheck 13 12 3135 node3135 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
