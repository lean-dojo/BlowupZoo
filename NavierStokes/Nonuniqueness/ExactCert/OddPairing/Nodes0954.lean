/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0942
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7632` to `7639` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7632` to `7639`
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

* `node7632` to `node7639`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7632_first`, `_second` to `node7639_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7632`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7632 : ℕ :=
  consChunk 288 0x80000000000000a3c15fc53680000000000000db6ab3cafa7ffffffffffffef9e55eb88f <|
  consChunk 288 0x800000000000004f79159d537fffffffffffffa8ced0c0527fffffffffffff939b38ae75 <|
  consChunk 288 0x7fffffffffffffd236856eea8000000000000014a93823cf7fffffffffffffc11fd82b7a <|
  consChunk 288 0x800000000000000abf5f25fd7fffffffffffffeb7db5925c800000000000001bc31c3c54 <|
  consChunk 288 0x7fffffffffffffeab30847277ffffffffffffff1c3a7d32e8000000000000015588ad054 <|
  consChunk 288 0x7ffffffffffffff6bf4747848000000000000011003f51ef7ffffffffffffffc39eb7652 <|
  consChunk 288 0x7ffffffffffffff9e4efca6e800000000000000910add46f7ffffffffffffff941155e59 <|
  consChunk 288 0x7ffffffffffffff91c7ca4b77ffffffffffffffa92e160607ffffffffffffff85e10cbf9 <|
  consChunk 288 0x8000000606ccedee10a7a8af80000006623b204ac8854a248000000000000002be705f76 <|
  consChunk 288 0x800000014d0b152aa84e4a118000000259663f0a30d64ec5800000045e1ba87988389fee <|
  consChunk 288 0x800000000c61a064195db99e800000006ef47240b1ffbe6c80000000c50128d84ff04981 <|
  consChunk 288 0x800000001ac8203da72d290a800000003214f16614ed1cd4800000004eb8ec88b4b842ee <|
  consChunk 288 0x800000000882ed709e33171a800000000dc161c2f3c34b128000000007ec176cbed64608 <|
  consChunk 288 0x8000000009cd1b9e64b54c268000000000d0691c0eecea97800000000b8124667cc73e03 <|
  consChunk 288 0x8000000003e0f12b36b24e44800000000363fcdd0367d737800000000158bc88c9d11e4d <|
  consChunk 288 0x800000000011a8b9c056373880000000040f10278af784cf80000000001bf7af49991f83 <|
  consChunk 288 0x800000000000000048ab8e8a80000000001077135f569de18000000002bb69952fc10c15 <|
  0x80000000000a4e32cd727a9980000000000a4da2627cb026800000000000000003373cac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7632` pass. -/
theorem node7632_first : firstCheck 7632 node7632 = true := by
  cega

/-- The fields `13` to `24` of the node `7632` pass. -/
theorem node7632_second : fieldsCheck 13 12 7632 node7632 = true := by
  cega

/-- The stored value of the node `7633`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7633 : ℕ :=
  consChunk 288 0x80000000000000a86127998280000000000000dfc813b48e7ffffffffffffef6aa697e0e <|
  consChunk 288 0x80000000000000515f6971247fffffffffffffa5fa72a1927fffffffffffff8fb230b943 <|
  consChunk 288 0x7fffffffffffffd0d4efaad980000000000000152f9fb4cf7fffffffffffffbfbd5b81ee <|
  consChunk 288 0x800000000000000b1c00ced97fffffffffffffeaade924d5800000000000001d0040426b <|
  consChunk 288 0x7fffffffffffffea5c4f24bf7ffffffffffffff1475148588000000000000015bc1fd554 <|
  consChunk 288 0x7ffffffffffffff683eb59dd800000000000001171a324b47ffffffffffffffc69d5931a <|
  consChunk 288 0x7ffffffffffffffa089762c38000000000000009884b06b67ffffffffffffff903e352ea <|
  consChunk 288 0x7ffffffffffffff8ef7c0dc87ffffffffffffffa98f1f69f7ffffffffffffff80141e891 <|
  consChunk 288 0x8000000606faf5f9d1039e1f800000066117c016fd0045048000000000000002e3d73fb6 <|
  consChunk 288 0x800000014e50690c6489d003800000025b0773e9d4cde143800000045f84a2e062fe5cc4 <|
  consChunk 288 0x800000000c663eb835fbc707800000006f2e42b10278adfa80000000c5b6821be9c1eaa8 <|
  consChunk 288 0x800000001ade087c34e9464c800000003221633b9b74b2c6800000004ec0f747c64c85a6 <|
  consChunk 288 0x80000000088349857f0969b4800000000dd364e21676fa778000000007f61da0f006040f <|
  consChunk 288 0x8000000009d7fc9494c28ad88000000000d1b44e42b95798800000000b8c47fb5a391ef4 <|
  consChunk 288 0x8000000003df05aea12114f680000000036bceb3d3b56eff8000000001570dbc6982cd36 <|
  consChunk 288 0x800000000011effe9432f69980000000040ddebddaad189380000000001bcab71f887a1c <|
  consChunk 288 0x800000000000000047aee61980000000000fbf6b1cf815f38000000002bbfe68d4279278 <|
  0x80000000000a4dfc6a7da8bf80000000000a4d6d2f6e2ffb80000000000000000337cb2e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7633` pass. -/
theorem node7633_first : firstCheck 7633 node7633 = true := by
  cega

/-- The fields `13` to `24` of the node `7633` pass. -/
theorem node7633_second : fieldsCheck 13 12 7633 node7633 = true := by
  cega

/-- The stored value of the node `7634`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7634 : ℕ :=
  consChunk 288 0x80000000000000acdf26e32a80000000000000e3ff3172297ffffffffffffef392ebc275 <|
  consChunk 288 0x80000000000000533b1fb7247fffffffffffffa334b0f0d07fffffffffffff8be05fec36 <|
  consChunk 288 0x7fffffffffffffcf7e05e8078000000000000015b226831f7fffffffffffffbe64f03002 <|
  consChunk 288 0x800000000000000b779452f67fffffffffffffe9e1869522800000000000001e35c860a6 <|
  consChunk 288 0x7fffffffffffffea086e7c657ffffffffffffff0cdbdac3280000000000000161e527f3f <|
  consChunk 288 0x7ffffffffffffff64c17e6908000000000000011df87f0f77ffffffffffffffc99d02e6e <|
  consChunk 288 0x7ffffffffffffffa2c394a6f8000000000000009fc53140b7ffffffffffffff8c7b94cbf <|
  consChunk 288 0x7ffffffffffffff8c2985e2e7ffffffffffffffaa1434f347ffffffffffffff7a5e25178 <|
  consChunk 288 0x80000006071a32100d697bad800000065fe5d2333c28fc29800000000000000306835a7a <|
  consChunk 288 0x800000014f93f6f02ee6f39b800000025ca3797ae8e4c6c18000000460e2cccd7f5b00c3 <|
  consChunk 288 0x800000000c6adec6df65c103800000006f6835149465f6f080000000c66bb3d52138c328 <|
  consChunk 288 0x800000001af3655456e51f3c80000000322cf775dcb59963800000004ec8a5fdaef61f1a <|
  consChunk 288 0x800000000883803e6da75166800000000de569cf5f1b89e88000000008000813cb3b8653 <|
  consChunk 288 0x8000000009e2ef7aa072d4148000000000d2ef411f82f25c800000000b97873fd8ee0623 <|
  consChunk 288 0x8000000003dd22de706fbf0b800000000373b68d4f6104ab800000000155741186875a15 <|
  consChunk 288 0x80000000001237fe8b45f84980000000040c902ede18308680000000001b9c44a19b4004 <|
  consChunk 288 0x800000000000000046b7db8780000000000f1618e57212fe8000000002bc75d695a24e59 <|
  0x80000000000a4dafb5d7e28480000000000a4d21a2df970d800000000000000003384afc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7634` pass. -/
theorem node7634_first : firstCheck 7634 node7634 = true := by
  cega

/-- The fields `13` to `24` of the node `7634` pass. -/
theorem node7634_second : fieldsCheck 13 12 7634 node7634 = true := by
  cega

/-- The stored value of the node `7635`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7635 : ℕ :=
  consChunk 288 0x80000000000000b13c0966d280000000000000e810dfe9fd7ffffffffffffef09e10c4bf <|
  consChunk 288 0x80000000000000550c9a78957fffffffffffffa07d2f12947fffffffffffff88255167f8 <|
  consChunk 288 0x7fffffffffffffce3174b99f800000000000001630ef953a7fffffffffffffbd163201b0 <|
  consChunk 288 0x800000000000000bd22ac3557fffffffffffffe9187690ef800000000000001f63e11e0f <|
  consChunk 288 0x7fffffffffffffe9b72fbbde7ffffffffffffff056e79df980000000000000167f47f3f6 <|
  consChunk 288 0x7ffffffffffffff617a7b85580000000000000124a11d29d7ffffffffffffffcc9c522d1 <|
  consChunk 288 0x7ffffffffffffffa4fc4363a800000000000000a6cd1639e7ffffffffffffff88c8d7b36 <|
  consChunk 288 0x7ffffffffffffff895cb58767ffffffffffffffaabbe74157ffffffffffffff74bf58b4d <|
  consChunk 288 0x80000006072acd9c7c98ec3e800000065ea58736f3e5553c8000000000000003267374ee <|
  consChunk 288 0x8000000150d5c68902bd978f800000025e3a5e91b9d8193180000004623644931369cefc <|
  consChunk 288 0x800000000c6f81a915a47362800000006fa250c18666580280000000c720c4e19490ea1b <|
  consChunk 288 0x800000001b08379e647cb328800000003237b5b83b5520eb800000004ed003136c1f4c4a <|
  consChunk 288 0x80000000088391b6184e1d58800000000df76fd39e89dc9d800000000809d66485e084d1 <|
  consChunk 288 0x8000000009edf46854e7a0388000000000d41997db0f2c9b800000000ba2e217cef67e2e <|
  consChunk 288 0x8000000003db4b5c74dee26780000000037bb4507dcb6b36800000000153ef4a8a44bac5 <|
  consChunk 288 0x8000000000127fe7cd78721880000000040b26af820cd8b780000000001b6cbd94a010cb <|
  consChunk 288 0x800000000000000045c6537e80000000000e7b07dbe79abc8000000002bccee5b9992827 <|
  0x80000000000a4d4cc0523eb680000000000a4cbfcdbe970d80000000000000000338bc1c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7635` pass. -/
theorem node7635_first : firstCheck 7635 node7635 = true := by
  cega

/-- The fields `13` to `24` of the node `7635` pass. -/
theorem node7635_second : fieldsCheck 13 12 7635 node7635 = true := by
  cega

/-- The stored value of the node `7636`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7636 : ℕ :=
  consChunk 288 0x80000000000000b5785684f180000000000000ebfdca736f7ffffffffffffeedcb2a4012 <|
  consChunk 288 0x8000000000000056d4241bac7fffffffffffff9dd3aae4627fffffffffffff8480aeac27 <|
  consChunk 288 0x7fffffffffffffcceef891028000000000000016ac17677b7fffffffffffffbbd0cffb91 <|
  consChunk 288 0x800000000000000c2bcedd4f7fffffffffffffe852abe63380000000000000208aaa6174 <|
  consChunk 288 0x7fffffffffffffe96864766e7fffffffffffffefe2cca5f88000000000000016df1c2143 <|
  consChunk 288 0x7ffffffffffffff5e678a3808000000000000012b15efd967ffffffffffffffcf99f21a0 <|
  consChunk 288 0x7ffffffffffffffa7327a5f7800000000000000ad9cdabaf7ffffffffffffff852597b91 <|
  consChunk 288 0x7ffffffffffffff86913f28f7ffffffffffffffab84baa0c7ffffffffffffff6f383cb04 <|
  consChunk 288 0x80000006072cd2aedd260d90800000065d56f15b1fd17702800000000000000343a84615 <|
  consChunk 288 0x800000015215d249b50d619a800000025fcc1e3cb63d206180000004637f0b16131ff12a <|
  consChunk 288 0x800000000c7427c4ee6c437f800000006fdc972965dff20680000000c7d5b2fcedafd86c <|
  consChunk 288 0x800000001b1c7e75a5646e44800000003241a27a5c03cc6c800000004ed71442af669577 <|
  consChunk 288 0x8000000008837df6077e28fc800000000e09752b7dcab928800000000813879c759beee4 <|
  consChunk 288 0x8000000009f90af2dc010e668000000000d53310cc0ff8a0800000000bae57a22d972671 <|
  consChunk 288 0x8000000003d98152129deff5800000000383c7cd4884dbe28000000001527eef86f7b537 <|
  consChunk 288 0x800000000012c6f2f2b714c2800000000409a442841eddeb80000000001b3c8ecd4ec631 <|
  consChunk 288 0x800000000000000044da331880000000000dee160d66919b8000000002bd0888a661a82e <|
  0x80000000000a4cd395b2e67f80000000000a4c47bbeda697800000000000000003391ea0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7636` pass. -/
theorem node7636_first : firstCheck 7636 node7636 = true := by
  cega

/-- The fields `13` to `24` of the node `7636` pass. -/
theorem node7636_second : fieldsCheck 13 12 7636 node7636 = true := by
  cega

/-- The stored value of the node `7637`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7637 : ℕ :=
  consChunk 288 0x80000000000000b9945f0ebd80000000000000efc661d0967ffffffffffffeeb19c27873 <|
  consChunk 288 0x800000000000005891e2b4857fffffffffffff9b380ab57c7fffffffffffff80f24f4924 <|
  consChunk 288 0x7fffffffffffffcbb6677b2f800000000000001723b02b5f7fffffffffffffba949728cd <|
  consChunk 288 0x800000000000000c84810c337fffffffffffffe79029f7238000000000000021aa2f2c0d <|
  consChunk 288 0x7fffffffffffffe91beb234b7fffffffffffffef716dba5480000000000000173ddc5c08 <|
  consChunk 288 0x7ffffffffffffff5b86eaab080000000000000131584983d7ffffffffffffffd294b20c6 <|
  consChunk 288 0x7ffffffffffffffa9652d35b800000000000000b4348ac747ffffffffffffff8191b2cec <|
  consChunk 288 0x7ffffffffffffff83c77eea77ffffffffffffffac6d14f047ffffffffffffff69c9c521d <|
  consChunk 288 0x8000000607202477006ebad7800000065bf9ff6190df090180000000000000035e256589 <|
  consChunk 288 0x80000001535405af1d7c190a8000000261589ca60da533ba8000000464bcfed02decccc8 <|
  consChunk 288 0x800000000c78d0bc264ecd48800000007017035da11cc2a680000000c88a71e8f32e856c <|
  consChunk 288 0x800000001b3036e276c632f280000000324abe76df8c9292800000004eddda01015f96d5 <|
  consChunk 288 0x80000000088344f0ad7ef338800000000e1b76e8b65cfb8280000000081d1a17c2935787 <|
  consChunk 288 0x800000000a04322661bc724f8000000000d63b87b709f75e800000000bb9e634e23f2766 <|
  consChunk 288 0x8000000003d7c667fd5e31d380000000038bf0b5a06829a18000000001512255f725170a <|
  consChunk 288 0x8000000000130c623aa8c8798000000004080aa774f4c72180000000001b0c293cb5e0ed <|
  consChunk 288 0x800000000000000043f35fdb80000000000d6f1665430a158000000002bd219410fc69e0 <|
  0x80000000000a4c44490a1cf680000000000a4bb9809909e68000000000000000033972a0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7637` pass. -/
theorem node7637_first : firstCheck 7637 node7637 = true := by
  cega

/-- The fields `13` to `24` of the node `7637` pass. -/
theorem node7637_second : fieldsCheck 13 12 7637 node7637 = true := by
  cega

/-- The stored value of the node `7638`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7638 : ℕ :=
  consChunk 288 0x80000000000000bd90373bda80000000000000f36ad6145f7ffffffffffffee889a1e219 <|
  consChunk 288 0x800000000000005a45d342907fffffffffffff98aa62506a7fffffffffffff7d7a3e4e2a <|
  consChunk 288 0x7fffffffffffffca87b51b91800000000000001797c04b6e7fffffffffffffb96176d7a5 <|
  consChunk 288 0x800000000000000cdc35a1a77fffffffffffffe6d10780868000000000000022c2621c96 <|
  consChunk 288 0x7fffffffffffffe8d1b1304c7fffffffffffffef02cf010b80000000000000179b850332 <|
  consChunk 288 0x7ffffffffffffff58d759ed98000000000000013768d99767ffffffffffffffd58b952bb <|
  consChunk 288 0x7ffffffffffffffab933df2d800000000000000ba93ac6af7ffffffffffffff7e0d49ed5 <|
  consChunk 288 0x7ffffffffffffff810042efd7ffffffffffffffad73315b17ffffffffffffff6475625fc <|
  consChunk 288 0x800000060704824e0afd03db800000065a8e7f49b1f47a7e800000000000000375f1ec23 <|
  consChunk 288 0x8000000154903ec7873d7cfd8000000262dfa8f322df48b58000000465efde5e2de5d9b0 <|
  consChunk 288 0x800000000c7d7b856d463e428000000070518af6fa6b765580000000c93eecbd96ded155 <|
  consChunk 288 0x800000001b435bfc65aec7ba80000000325306f1e0d36960800000004ee45011bedba87f <|
  consChunk 288 0x800000000882e68107ab9a7a800000000e2d7110463343838000000008268b939316d74e <|
  consChunk 288 0x800000000a0f689bead5cc448000000000d732f32ac6a80c800000000bc58b82bf9ad8be <|
  consChunk 288 0x8000000003d61bd5f9ccbb1d8000000003942e9c236c363480000000014fd8b1c408d748 <|
  consChunk 288 0x8000000000134f8095e4f36a8000000004065b5d91afc41380000000001adbff73e99b26 <|
  consChunk 288 0x80000000000000004311bfb480000000000cfdd108d3b0078000000002bd18c02f4e81b7 <|
  0x80000000000a4b9ef004944e80000000000a4b15318928f880000000000000000339b83a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7638` pass. -/
theorem node7638_first : firstCheck 7638 node7638 = true := by
  cega

/-- The fields `13` to `24` of the node `7638` pass. -/
theorem node7638_second : fieldsCheck 13 12 7638 node7638 = true := by
  cega

/-- The stored value of the node `7639`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7639 : ℕ :=
  consChunk 288 0x80000000000000c16bbe266380000000000000f6eb1edfaf7ffffffffffffee61ac710d2 <|
  consChunk 288 0x800000000000005befcdf35d7fffffffffffff962aedeb727fffffffffffff7a18b432e9 <|
  consChunk 288 0x7fffffffffffffc962effab1800000000000001808438b757fffffffffffffb8377d4bdc <|
  consChunk 288 0x800000000000000d32d5addd7fffffffffffffe6156d0cfc8000000000000023d31f888d <|
  consChunk 288 0x7fffffffffffffe889b1efef7fffffffffffffee96f6d85d8000000000000017f802b394 <|
  consChunk 288 0x7ffffffffffffff56580de8c8000000000000013d47bec6a7ffffffffffffffd87dd716e <|
  consChunk 288 0x7ffffffffffffffadbb76e2e800000000000000c0b94c0ca7ffffffffffffff7a98b1e5b <|
  consChunk 288 0x7ffffffffffffff7e3cbadf07ffffffffffffffae951cfd27ffffffffffffff5f3cef4c2 <|
  consChunk 288 0x8000000606d992aa4e14686d8000000659142841b7b9321c80000000000000038b189e96 <|
  consChunk 288 0x8000000155ca52a7d6ce6a7c80000002646103c06babedd7800000046717521399f26bab <|
  consChunk 288 0x800000000c8226aae60cdc2580000000708c202d82e0a72480000000c9f3091aa9be0387 <|
  consChunk 288 0x800000001b55e77e29637f4680000000325a76c804e0141b800000004eea6f1e3baa6d56 <|
  consChunk 288 0x80000000088262701bab85f7800000000e3f5ef02f6b750a80000000082fd95f3388d779 <|
  consChunk 288 0x800000000a1aaca6b66182198000000000d8195d6fcaaa90800000000bd144e364c2b9b6 <|
  consChunk 288 0x8000000003d482867890f61e80000000039c80f8a0dba2ee80000000014ea12b8dec405a <|
  consChunk 288 0x8000000000138fa1111d9a6a80000000040497b97d5c5d8b80000000001aac840529e1af <|
  consChunk 288 0x8000000000000000423538f980000000000c9a0253b3d4188000000002bcecb43362ba08 <|
  0x80000000000a4ae3a49a087580000000000a4a5ae8d12b1780000000000000000339ef8d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7639` pass. -/
theorem node7639_first : firstCheck 7639 node7639 = true := by
  cega

/-- The fields `13` to `24` of the node `7639` pass. -/
theorem node7639_second : fieldsCheck 13 12 7639 node7639 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
