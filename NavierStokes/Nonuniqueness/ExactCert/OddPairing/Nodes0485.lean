/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0473
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3880` to `3887` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3880` to `3887`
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

* `node3880` to `node3887`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3880_first`, `_second` to `node3887_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3880`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3880 : ℕ :=
  consChunk 288 0x7ffffffffffffd0a0e38d7867ffffffffffffcb200d6f46b8000000000000344150c6072 <|
  consChunk 288 0x7ffffffffffffe6b04748a4480000000000001eab17f3f1f800000000000025a66f62cac <|
  consChunk 288 0x80000000000000f958496e2a7fffffffffffff98619a93c18000000000000135ed87a504 <|
  consChunk 288 0x7fffffffffffffb4ac93e72d8000000000000087a7f159897fffffffffffff42d9aee66d <|
  consChunk 288 0x800000000000005c52d14b3980000000000000432a2b11a67fffffffffffff9b081a87c8 <|
  consChunk 288 0x800000000000001d5d5f19fa7fffffffffffffa84cf9b3a27fffffffffffffedecfb45d0 <|
  consChunk 288 0x8000000000000013578a25407fffffffffffffc9a26a2a36800000000000003fd37aa929 <|
  consChunk 288 0x800000000000002c7ed7989f800000000000000d17806a16800000000000003cef4ad11f <|
  consChunk 288 0x800000034e2ea82f8a0b3ccf80000003300e921c6b9803c47ffffffffffffff64062f3d9 <|
  consChunk 288 0x800000013c8ddade8395e9dc80000001c90d25dc6e9d8b6780000002b91732acbf6197cc <|
  consChunk 288 0x8000000010069281b8f2d9d9800000008c234a0372d363a580000000e22ca76391a49251 <|
  consChunk 288 0x800000001fbfbc9d78f60ab5800000003b45efe01e2b5b1e800000006073ebf7f8ecf5ab <|
  consChunk 288 0x800000000496f3209bcf7dc080000000127194c456995a03800000000a9e2ef4473a6d0e <|
  consChunk 288 0x800000000a20dae41183f74f8000000000db34a991a81276800000000e3a0f5db6b2132c <|
  consChunk 288 0x8000000004fa3be6686f6ae58000000004af53804a0fc6f08000000002d52adc3297031c <|
  consChunk 288 0x80000000005e5caaef91821580000000051b797e939b0e9c8000000000969ffeeb00f8df <|
  consChunk 288 0x8000000000000000115b179180000000003b5d76231909eb8000000002c26c69951a4177 <|
  0x8000000000058ebaddf247e08000000000058e15586082a48000000000000000013af36e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3880` pass. -/
theorem node3880_first : firstCheck 3880 node3880 = true := by
  cega

/-- The fields `13` to `24` of the node `3880` pass. -/
theorem node3880_second : fieldsCheck 13 12 3880 node3880 = true := by
  cega

/-- The stored value of the node `3881`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3881 : ℕ :=
  consChunk 288 0x7ffffffffffffd0dc435f90e7ffffffffffffcb69192e177800000000000033f5c5905c7 <|
  consChunk 288 0x7ffffffffffffe6c3c7becc980000000000001e8e9a8721b8000000000000257d42aece7 <|
  consChunk 288 0x80000000000000f8e3b88e327fffffffffffff989afc288480000000000001353094a8ac <|
  consChunk 288 0x7fffffffffffffb4b3bdf1db8000000000000087810304b07fffffffffffff43196a36b9 <|
  consChunk 288 0x800000000000005c3097671b8000000000000042a0f2591b7fffffffffffff9b1e65f824 <|
  consChunk 288 0x800000000000001d7a2f2eac7fffffffffffffa89087148c7fffffffffffffee37cf0d57 <|
  consChunk 288 0x800000000000001337b43d537fffffffffffffc9a230b987800000000000003f97109d4b <|
  consChunk 288 0x800000000000002c981d3f54800000000000000d033fbff7800000000000003cf077034b <|
  consChunk 288 0x8000000348b94cb7f23f073b800000032aa039522bdef97a7ffffffffffffff648d1c0ff <|
  consChunk 288 0x800000013ae5589af7ab455180000001c6785437e196223680000002b4dab18f16dfc958 <|
  consChunk 288 0x800000000ff51cb524f96c04800000008b842940ed0b12f880000000e113c2affd210d9f <|
  consChunk 288 0x800000001fad077afeeec2e1800000003b156cdcca456fb980000000601337e08bc3523f <|
  consChunk 288 0x80000000048c49a20d5bfdff80000000126f00282e72e009800000000a9a7e9e4e69f3a4 <|
  consChunk 288 0x800000000a1ccf6f5b40af038000000000dadca559aab573800000000e3af51777fb7005 <|
  consChunk 288 0x800000000502103fd095beef8000000004a9e01b7e6a5dd58000000002dc3f734c191ae3 <|
  consChunk 288 0x80000000005eca628137f1f8800000000520474eee231e8c8000000000970430f1ac226c <|
  consChunk 288 0x8000000000000000112d7bf080000000003b32e297b3541a8000000002c6a821e08585b0 <|
  0x800000000005851dbefb96cd8000000000058478fd050c7d80000000000000000138c87d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3881` pass. -/
theorem node3881_first : firstCheck 3881 node3881 = true := by
  cega

/-- The fields `13` to `24` of the node `3881` pass. -/
theorem node3881_second : fieldsCheck 13 12 3881 node3881 = true := by
  cega

/-- The stored value of the node `3882`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3882 : ℕ :=
  consChunk 288 0x7ffffffffffffd1192e730077ffffffffffffcbb3c1c90ce800000000000033a8b166b9d <|
  consChunk 288 0x7ffffffffffffe6d83d9984d80000000000001e70fcddad780000000000002552c5fa1b4 <|
  consChunk 288 0x80000000000000f865acdb9b7fffffffffffff98d856a679800000000000013467b7d976 <|
  consChunk 288 0x7fffffffffffffb4bdaab5ab8000000000000087553d18fc7fffffffffffff43602d374e <|
  consChunk 288 0x800000000000005c0b1cf6e1800000000000004215c8cebb7fffffffffffff9b382a91b2 <|
  consChunk 288 0x800000000000001d96213f297fffffffffffffa8d7957bb67fffffffffffffee8380fc00 <|
  consChunk 288 0x8000000000000013164958497fffffffffffffc9a438d7eb800000000000003f57517f44 <|
  consChunk 288 0x800000000000002caef6e75c800000000000000ced9bc46a800000000000003cee6bd2ca <|
  consChunk 288 0x80000003433a8619a218763a80000003252903883ff1b72f7ffffffffffffff65291b645 <|
  consChunk 288 0x80000001393941d87bfd257080000001c3de5153b599863680000002b0964a63b8e970de <|
  consChunk 288 0x800000000fe36d94c6982fd2800000008ae3377fd9c18f4880000000dff83c41d856b4d0 <|
  consChunk 288 0x800000001f9957140bbc80d4800000003ae38f45ba0ecfa0800000005fb0eac33444b4b8 <|
  consChunk 288 0x8000000004818b98cba83a9a80000000126ba028a2d54261800000000a966700ae563808 <|
  consChunk 288 0x800000000a1866383360a65d8000000000da6fdc7c2da2a9800000000e3b3546594c2191 <|
  consChunk 288 0x800000000509aa0297707aa18000000004a44c7918283fbb8000000002e31ccca500b529 <|
  consChunk 288 0x80000000005f4952801b0f22800000000524ea7ca0cbba408000000000976d4539aa1aaa <|
  consChunk 288 0x800000000000000010ffcb2980000000003b18ac3b0a0c878000000002cae056cdfea07d <|
  0x8000000000057b7e5580a1688000000000057ada59bd4cbf800000000000000001369c6b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3882` pass. -/
theorem node3882_first : firstCheck 3882 node3882 = true := by
  cega

/-- The fields `13` to `24` of the node `3882` pass. -/
theorem node3882_second : fieldsCheck 13 12 3882 node3882 = true := by
  cega

/-- The stored value of the node `3883`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3883 : ℕ :=
  consChunk 288 0x7ffffffffffffd157a5e00097ffffffffffffcc0007e149b8000000000000335a13e7761 <|
  consChunk 288 0x7ffffffffffffe6edab06cf080000000000001e523d17fc480000000000002526f7c4cec <|
  consChunk 288 0x80000000000000f7de0201ea7fffffffffffff9919b73d8f800000000000013392cd886c <|
  consChunk 288 0x7fffffffffffffb4ca6aa69f80000000000000872485be647fffffffffffff43ae18e518 <|
  consChunk 288 0x800000000000005be251609d800000000000004188b52fc17fffffffffffff9b557d8053 <|
  consChunk 288 0x800000000000001db1257ab87fffffffffffffa9222c402f7fffffffffffffeed0053b99 <|
  consChunk 288 0x8000000000000012f3525d7e7fffffffffffffc9a89312ab800000000000003f143ed7c8 <|
  consChunk 288 0x800000000000002cc34ccab5800000000000000cd69f11ff800000000000003ce9174c6a <|
  consChunk 288 0x800000033db20643e97d4115800000031fa8ab74492192557ffffffffffffff65d98cded <|
  consChunk 288 0x8000000137896b39de33bf6b80000001c13ee3b0c3a9167380000002ac49b11f1f0f4358 <|
  consChunk 288 0x800000000fd1834c98e6c4c0800000008a406368dee4077080000000ded9f51ceb0b872a <|
  consChunk 288 0x800000001f84a9b19f08ddf8800000003ab05359c47fa55e800000005f4cfb816df0c10f <|
  consChunk 288 0x800000000476b93bcd5e81b780000000126772c90a6e155a800000000a91e76dd49833de <|
  consChunk 288 0x800000000a139d01bab95ab78000000000d9ee1ae20a52fb800000000e3accf6ec732443 <|
  consChunk 288 0x800000000511054cd21c72ed80000000049e97dbf7e8303d8000000002e9c0898676e8b2 <|
  consChunk 288 0x80000000005fd98463782d818000000005295eff56ab8ec5800000000097dac28a8fd071 <|
  consChunk 288 0x800000000000000010d2069a80000000003b0f8558598add8000000002cf1196a1fd18bc <|
  0x80000000000571dc1f798de88000000000057138ec7bfe6f800000000000000001346f3c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3883` pass. -/
theorem node3883_first : firstCheck 3883 node3883 = true := by
  cega

/-- The fields `13` to `24` of the node `3883` pass. -/
theorem node3883_second : fieldsCheck 13 12 3883 node3883 = true := by
  cega

/-- The stored value of the node `3884`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3884 : ℕ :=
  consChunk 288 0x7ffffffffffffd197ac03fa27ffffffffffffcc4ded68dae80000000000003309eb6dca7 <|
  consChunk 288 0x7ffffffffffffe7041323c1f80000000000001e325854860800000000000024f9d572c67 <|
  consChunk 288 0x80000000000000f74c879dcd7fffffffffffff995f2fb7df8000000000000132b1a5013e <|
  consChunk 288 0x7fffffffffffffb4da1375688000000000000086eebab6db7fffffffffffff440358c860 <|
  consChunk 288 0x800000000000005bb61e016b8000000000000040f9bdda907fffffffffffff9b767b0cfd <|
  consChunk 288 0x800000000000001dcb27ec1d7fffffffffffffa9705648317fffffffffffffef1d4da91a <|
  consChunk 288 0x8000000000000012ceda17d37fffffffffffffc9af53d2e5800000000000003ecdd9ef5c <|
  consChunk 288 0x800000000000002cd505f520800000000000000cbe5634df800000000000003ce065504a <|
  consChunk 288 0x80000003381f53f1b4b3e880800000031a1ec422d6452d747ffffffffffffff669db5b87 <|
  consChunk 288 0x8000000135d59160a65b57d880000001be99b3b3a1a524c380000002a7f471b0d184236a <|
  consChunk 288 0x800000000fbf5a620729a05a80000000899b8ddf96d62df080000000ddb8baaef36502f5 <|
  consChunk 288 0x800000001f6ef9c61f7ef3fb800000003a7bae546f3bb12a800000005ee7566f3ad4b14c <|
  consChunk 288 0x80000000046bd2cda728571a80000000126273d9bf1afe6f800000000a8cfde2c0d0d558 <|
  consChunk 288 0x800000000a0e70d4ef050e1d8000000000d95752511da078800000000e39b7b1013e604d <|
  consChunk 288 0x8000000005181dc270c58320800000000498c197415b49648000000002f02807602dcd29 <|
  consChunk 288 0x8000000000607b23be14c81480000000052da07fdc7c50818000000000984c5e84946cc9 <|
  consChunk 288 0x800000000000000010a42fa780000000003b18355c8e2fad8000000002d3384e4b9c6f02 <|
  0x80000000000568361f95b1748000000000056793b7eaf3648000000000000000013240f7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3884` pass. -/
theorem node3884_first : firstCheck 3884 node3884 = true := by
  cega

/-- The fields `13` to `24` of the node `3884` pass. -/
theorem node3884_second : fieldsCheck 13 12 3884 node3884 = true := by
  cega

/-- The stored value of the node `3885`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3885 : ℕ :=
  consChunk 288 0x7ffffffffffffd1d9435bac97ffffffffffffcc9d746cfbc800000000000032b8363cd08 <|
  consChunk 288 0x7ffffffffffffe71b7935ed280000000000001e114b8d159800000000000024cb5c46790 <|
  consChunk 288 0x80000000000000f6b10a86627fffffffffffff99a8d2d9cd8000000000000131c40af8c5 <|
  consChunk 288 0x7fffffffffffffb4ecbc59de8000000000000086b3b7705e7fffffffffffff44601b23a7 <|
  consChunk 288 0x800000000000005b866a9657800000000000004068e9b61c7fffffffffffff9b9b419672 <|
  consChunk 288 0x800000000000001de41331a57fffffffffffffa9c21eec3d7fffffffffffffef6b4ae7fc <|
  consChunk 288 0x8000000000000012a8ec74e87fffffffffffffc9b8904a74800000000000003e8424e545 <|
  consChunk 288 0x800000000000002ce40a19b9800000000000000ca4cec0d8800000000000003cd4420ed8 <|
  consChunk 288 0x800000033281e034d0155a8480000003148accd25ce41ac97ffffffffffffff6774cce52 <|
  consChunk 288 0x80000001341d6490c02ddcf080000001bbee5a82464d784180000002a39603fb4d957bf0 <|
  consChunk 288 0x800000000facee70b5ce808e8000000088f49046ad0d678880000000dc94500bcd93f53c <|
  consChunk 288 0x800000001f583f6f8c12f07c800000003a4591541c02d2e2800000005e7fe1ead8ea1393 <|
  consChunk 288 0x800000000460d8979dbbe3f780000000125c9dc0c2c8da1d800000000a87a787a0446412 <|
  consChunk 288 0x800000000a08de552f10dde18000000000d8ab73b5e4bad2800000000e37f0029d936f55 <|
  consChunk 288 0x80000000051eeea49cfdd4cf800000000492c908295d29428000000002f6505324e0abe5 <|
  consChunk 288 0x8000000000612e4b14e6fcdd800000000531aa79aea11ffb800000000098c1cbb6a195e6 <|
  consChunk 288 0x8000000000000000107647b680000000003b3373b73376a48000000002d750d5b4ac4813 <|
  0x8000000000055e8b2c31dc108000000000055de9926171b18000000000000000013011a0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3885` pass. -/
theorem node3885_first : firstCheck 3885 node3885 = true := by
  cega

/-- The fields `13` to `24` of the node `3885` pass. -/
theorem node3885_second : fieldsCheck 13 12 3885 node3885 = true := by
  cega

/-- The stored value of the node `3886`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3886 : ℕ :=
  consChunk 288 0x7ffffffffffffd21c6d546f57ffffffffffffccee9dd86fe80000000000003264f3b18b9 <|
  consChunk 288 0x7ffffffffffffe733dfdac0380000000000001def147d9868000000000000249b8a64f0a <|
  consChunk 288 0x80000000000000f60b5eb2a47fffffffffffff99f6b089078000000000000130c9d4960f <|
  consChunk 288 0x7fffffffffffffb5027a0dba8000000000000086735b91107fffffffffffff44c4888fc5 <|
  consChunk 288 0x800000000000005b5321fe31800000000000003fd64101087fffffffffffff9bc3ec1d43 <|
  consChunk 288 0x800000000000001dfbd3845e7fffffffffffffaa178eb75d7fffffffffffffefb9edb211 <|
  consChunk 288 0x800000000000001281958c1f7fffffffffffffc9c45b2671800000000000003e3723a936 <|
  consChunk 288 0x800000000000002cf043602b800000000000000c8a163227800000000000003cc49c92c0 <|
  consChunk 288 0x800000032cd920b2e0ee0dc3800000030eec491bb6f191687ffffffffffffff685e09e0b <|
  consChunk 288 0x80000001326096f3124f2f5c80000001b93c742290dddc67800000029f2de41c7995e720 <|
  consChunk 288 0x800000000f9a3b194e6b841f80000000884b445c58c1e10080000000db6c7959db6c5747 <|
  consChunk 288 0x800000001f40728816f8e2f9800000003a0ded2e2d5f3c43800000005e16843fd0f80e7c <|
  consChunk 288 0x800000000455cae494bf3109800000001255eaa0fa240c84800000000a81e165a28ef682 <|
  consChunk 288 0x800000000a02e230ca61f8d08000000000d7ea4c7ed505e3800000000e35704efe6ff1ec <|
  consChunk 288 0x800000000525730380da8f9480000000048cad8f2f80dab58000000002fc3635258b570a <|
  consChunk 288 0x800000000061f2ce2733ec88800000000535786a496eb9838000000000993a85ebdfca36 <|
  consChunk 288 0x80000000000000001048502c80000000003b61bfa02c5b588000000002db578128984abb <|
  0x80000000000554da2e35249d800000000005543964c113448000000000000000012de13d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3886` pass. -/
theorem node3886_first : firstCheck 3886 node3886 = true := by
  cega

/-- The fields `13` to `24` of the node `3886` pass. -/
theorem node3886_second : fieldsCheck 13 12 3886 node3886 = true := by
  cega

/-- The stored value of the node `3887`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3887 : ℕ :=
  consChunk 288 0x7ffffffffffffd26129567157ffffffffffffcd416873128800000000000032102539639 <|
  consChunk 288 0x7ffffffffffffe74d485a60f80000000000001dcbb2623b88000000000000246a5faa4d7 <|
  consChunk 288 0x80000000000000f55b67930c7fffffffffffff9a48d29106800000000000012fc2e8aeac <|
  consChunk 288 0x7fffffffffffffb51b5b585180000000000000862d908fba7fffffffffffff4530bcd98e <|
  consChunk 288 0x800000000000005b1c364a43800000000000003f41cddbb37fffffffffffff9bf08d941a <|
  consChunk 288 0x800000000000001e125964ba7fffffffffffffaa70a8ba117ffffffffffffff009281a17 <|
  consChunk 288 0x800000000000001258e0a4197fffffffffffffc9d2c1bfb1800000000000003de6dca1dc <|
  consChunk 288 0x800000000000002cf99fc721800000000000000c6e38d79b800000000000003cb168caee <|
  consChunk 288 0x800000032724a8c6fb51638d800000030942d810e57599f07ffffffffffffff6958b2f24 <|
  consChunk 288 0x80000001309eea4ede42d64d80000001b683b0d7960c9753800000029abba9a813b926df <|
  consChunk 288 0x800000000f873ced46f939dc80000000879f8bf09ee474b280000000da4106e69a653473 <|
  consChunk 288 0x800000001f278ccf6d21fbd38000000039d4b656eb95a98d800000005dab29865eb89027 <|
  consChunk 288 0x80000000044aa9fcfd0d9cec80000000124e559e6d836f65800000000a7ba9298c5eea46 <|
  consChunk 288 0x8000000009fc7994ca6804418000000000d7136fe7333687800000000e3233b3f73b4f5a <|
  consChunk 288 0x80000000052ba60030a3cc628000000004866e8a5983811a800000000301d6537202ec95 <|
  consChunk 288 0x800000000062c80e03abee5d80000000053906042a325121800000000099b5a89ffe4ef5 <|
  consChunk 288 0x8000000000000000101a4a6f80000000003ba33dd91083598000000002df48b44e4da907 <|
  0x8000000000054b225eab53b88000000000054a82681042c28000000000000000012bafd3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3887` pass. -/
theorem node3887_first : firstCheck 3887 node3887 = true := by
  cega

/-- The fields `13` to `24` of the node `3887` pass. -/
theorem node3887_second : fieldsCheck 13 12 3887 node3887 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
