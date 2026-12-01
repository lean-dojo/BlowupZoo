/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0471
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3864` to `3871` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3864` to `3871`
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

* `node3864` to `node3871`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3864_first`, `_second` to `node3871_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3864`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3864 : ℕ :=
  consChunk 288 0x7ffffffffffffcdc92b6a6387ffffffffffffc779571fc8d8000000000000381a508fbec <|
  consChunk 288 0x7ffffffffffffe5fe5c246a880000000000001fd3ebeb5278000000000000277e1285069 <|
  consChunk 288 0x80000000000000fb890406647fffffffffffff96f0525641800000000000013b4926e0af <|
  consChunk 288 0x7fffffffffffffb5b264261a80000000000000877f4bec6d7fffffffffffff42a08ea874 <|
  consChunk 288 0x800000000000005cb3014e82800000000000004a948cebed7fffffffffffff9b80a2295d <|
  consChunk 288 0x800000000000001b2712c55f7fffffffffffffa6028146847fffffffffffffe9caf3d2db <|
  consChunk 288 0x80000000000000146d8262807fffffffffffffcacb8a41f48000000000000041c4b4398d <|
  consChunk 288 0x8000000000000029d7e27c2e800000000000000d8b3690a3800000000000003b440ab99b <|
  consChunk 288 0x80000003a056f88bfb9702c680000003820e8cef339a84a17ffffffffffffff67f019569 <|
  consChunk 288 0x800000015513f4ac369ecc8b80000001ef7f2f894478067480000002f88c0a0cc078397c <|
  consChunk 288 0x8000000010fac2df418051a58000000094fb8c807e9dc82b80000000f23340ff42227ef9 <|
  consChunk 288 0x800000002058d38363e75c4a800000003d7b51e6723f51c28000000065824e3031a39950 <|
  consChunk 288 0x80000000053681f2303b8dab80000000122db4180bdddb78800000000a9f0637b1f4d06f <|
  consChunk 288 0x800000000a33b9ed0c285e8a8000000000d901ef53294ec2800000000dd8961c5670fda6 <|
  consChunk 288 0x8000000004697f12d2aa6a248000000004f86a51b05927e980000000024fc078a8539b53 <|
  consChunk 288 0x8000000000618fb33b672cf88000000004c39466aaf95f97800000000096347ab1183472 <|
  consChunk 288 0x8000000000000000142579ac800000000045043f539f002d800000000286e5d8feaa7cc5 <|
  0x800000000006260541edf67d8000000000062554f3d034178000000000000000015cf60b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3864` pass. -/
theorem node3864_first : firstCheck 3864 node3864 = true := by
  cega

/-- The fields `13` to `24` of the node `3864` pass. -/
theorem node3864_second : fieldsCheck 13 12 3864 node3864 = true := by
  cega

/-- The stored value of the node `3865`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3865 : ℕ :=
  consChunk 288 0x7ffffffffffffcdea24a53e07ffffffffffffc7a67fb8d83800000000000037e978e1313 <|
  consChunk 288 0x7ffffffffffffe60224a322580000000000001fca283c5f18000000000000276b0961b75 <|
  consChunk 288 0x80000000000000fbabca2f147fffffffffffff96e9d6e252800000000000013b4ccc7cfc <|
  consChunk 288 0x7fffffffffffffb58e5a6c488000000000000087a4d6a7937fffffffffffff427118a277 <|
  consChunk 288 0x800000000000005cc4ecab91800000000000004a2faac34f7fffffffffffff9b601755aa <|
  consChunk 288 0x800000000000001b4eb873507fffffffffffffa60c136b537fffffffffffffea04013f75 <|
  consChunk 288 0x800000000000001469ed939a7fffffffffffffcaaa8bb1488000000000000041bfe3f066 <|
  consChunk 288 0x800000000000002a0e33e831800000000000000d90adcbab800000000000003b72e8ca92 <|
  consChunk 288 0x800000039b7720e78921b141800000037d2e0ff2d81ee7347ffffffffffffff66f3286ac <|
  consChunk 288 0x8000000153a4ef3a3cb01e2580000001ed3bf6b287d1285a80000002f4cba7521cd80a1b <|
  consChunk 288 0x8000000010ed6324244284e480000000947ceb2bd7abfca180000000f146b0659a581178 <|
  consChunk 288 0x8000000020572646ca62dc3a800000003d639a463a7be54a80000000653f3f60e91cd43f <|
  consChunk 288 0x80000000052d2515b8603e558000000012377e32a4039576800000000aa20b264d43e8bb <|
  consChunk 288 0x800000000a34ae69301d1aa88000000000d96de3fff4ae10800000000de2a327a7110c7d <|
  consChunk 288 0x800000000472f83a83cbaeb38000000004f47a7d9f4f7adf800000000258b380ad07efa9 <|
  consChunk 288 0x800000000060e3b9e8038d638000000004c90b18b1e0743d800000000095dae994ddf8ff <|
  consChunk 288 0x800000000000000013f9de058000000000443317a325eb5a800000000289ad0812718dc5 <|
  0x8000000000061cb27df3b6938000000000061c02c72e80ea8000000000000000015ae057

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3865` pass. -/
theorem node3865_first : firstCheck 3865 node3865 = true := by
  cega

/-- The fields `13` to `24` of the node `3865` pass. -/
theorem node3865_second : fieldsCheck 13 12 3865 node3865 = true := by
  cega

/-- The stored value of the node `3866`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3866 : ℕ :=
  consChunk 288 0x7ffffffffffffce0cc99c82d7ffffffffffffc7d5705e84c800000000000037b6ea8a38f <|
  consChunk 288 0x7ffffffffffffe606e1baae380000000000001fbf3cd5e01800000000000027569ddb336 <|
  consChunk 288 0x80000000000000fbc5a9c3397fffffffffffff96e7266174800000000000013b44ed656c <|
  consChunk 288 0x7fffffffffffffb56cc1d8128000000000000087c5fdd6687fffffffffffff42481329b8 <|
  consChunk 288 0x800000000000005cd3d74ce18000000000000049c84aa39a7fffffffffffff9b42a7c094 <|
  consChunk 288 0x800000000000001b7604dccd7fffffffffffffa6192952997fffffffffffffea3e6d3471 <|
  consChunk 288 0x80000000000000146466ed547fffffffffffffca8b3435d88000000000000041b79655fd <|
  consChunk 288 0x800000000000002a435d638b800000000000000d94530d5a800000000000003b9f7022e5 <|
  consChunk 288 0x80000003968f3218d03d8db8800000037845d0dae22dc9a17ffffffffffffff661115bc7 <|
  consChunk 288 0x800000015232e1503332a06180000001eaf47c012a9cbb1880000002f104b39a8506f4f9 <|
  consChunk 288 0x8000000010dfc41bba489aac8000000093fc5e20b2a1031580000000f057abf93e51e077 <|
  consChunk 288 0x80000000205471618e87f2f2800000003d4a55ac5939439d8000000064fa5900cfa98f28 <|
  consChunk 288 0x800000000523b3922af76b8880000000124099b99a6ec74a800000000aa4abb2d27d002f <|
  consChunk 288 0x800000000a3566a2607cdf0d8000000000d9d395ad2400f2800000000dec3c2efdef7ea6 <|
  consChunk 288 0x80000000047c74537a05ac648000000004f07993360fbc1c8000000002619ebacfd26c0a <|
  consChunk 288 0x80000000006042f349c6938b8000000004ce956c4fbcf8da8000000000958da6baa8be82 <|
  consChunk 288 0x800000000000000013ce193180000000004362c5de54e9d980000000028ca1f2e23ccd91 <|
  0x800000000006135bb8ce0e1b80000000000612ac9c4dd8e680000000000000000158c920

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3866` pass. -/
theorem node3866_first : firstCheck 3866 node3866 = true := by
  cega

/-- The fields `13` to `24` of the node `3866` pass. -/
theorem node3866_second : fieldsCheck 13 12 3866 node3866 = true := by
  cega

/-- The stored value of the node `3867`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3867 : ℕ :=
  consChunk 288 0x7ffffffffffffce31161fa937ffffffffffffc80624210d780000000000003782aa8d070 <|
  consChunk 288 0x7ffffffffffffe60c91cd21780000000000001fb32bf06ee80000000000002740d2fe569 <|
  consChunk 288 0x80000000000000fbd6b071557fffffffffffff96e83b1e0c800000000000013b319b4175 <|
  consChunk 288 0x7fffffffffffffb54d953f518000000000000087e2cab66f7fffffffffffff4225731e70 <|
  consChunk 288 0x800000000000005cdfc84bbb80000000000000495e7548537fffffffffffff9b284b7d51 <|
  consChunk 288 0x800000000000001b9cf78fe97fffffffffffffa629bd62f17fffffffffffffea7a34c3f6 <|
  consChunk 288 0x80000000000000145cef5dbd7fffffffffffffca6d8706e48000000000000041abcc9c44 <|
  consChunk 288 0x800000000000002a774d83f8800000000000000d9627bb7d800000000000003bc995967f <|
  consChunk 288 0x80000003919f6e8347e68ba78000000373560e3173a604617ffffffffffffff6549e2b00 <|
  consChunk 288 0x8000000150bdf37f4b99f5b880000001e8a8ee5556a6839d80000002ed376b4d0546106f <|
  consChunk 288 0x8000000010d1e959f721d72680000000937a0246d941253680000000ef6658b0ec56f187 <|
  consChunk 288 0x800000002050bb4efc9f610b800000003d2f9313c22f12b08000000064b3b29ca67d3d5a <|
  consChunk 288 0x80000000051a2d3dddbee4e9800000001249079c0357e73d800000000aa6e975f97890fd <|
  consChunk 288 0x800000000a35e18439f3391e8000000000da31b7633ae229800000000df560076a8bb93e <|
  consChunk 288 0x800000000485f09d5d9573938000000004ec668000ace64f80000000026a7fada005f3ac <|
  consChunk 288 0x80000000005fadfb9eb786368000000004d43034ea691ec68000000000954c5555ae7da2 <|
  consChunk 288 0x800000000000000013a22c5680000000004294472281f81a80000000028fc229677d79d9 <|
  0x8000000000060a01bad5250580000000000609533b81316780000000000000000156b06e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3867` pass. -/
theorem node3867_first : firstCheck 3867 node3867 = true := by
  cega

/-- The fields `13` to `24` of the node `3867` pass. -/
theorem node3867_second : fieldsCheck 13 12 3867 node3867 = true := by
  cega

/-- The stored value of the node `3868`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3868 : ℕ :=
  consChunk 288 0x7ffffffffffffce57089fe877ffffffffffffc83898d71778000000000000374cbb3dd67 <|
  consChunk 288 0x7ffffffffffffe6133506da180000000000001fa5f5c7f0180000000000002729a998688 <|
  consChunk 288 0x80000000000000fbded63e0f7fffffffffffff96ed17ced2800000000000013b12cf8796 <|
  consChunk 288 0x7fffffffffffffb530d82e858000000000000087fb38420b7fffffffffffff42093fb4d9 <|
  consChunk 288 0x800000000000005ce8bc82e68000000000000048f23173a67fffffffffffff9b11066ada <|
  consChunk 288 0x800000000000001bc389bd1d7fffffffffffffa63dd10f427fffffffffffffeab7525a0d <|
  consChunk 288 0x80000000000000145389d1d97fffffffffffffca518e668a80000000000000419c85bbc0 <|
  consChunk 288 0x800000000000002aa9ee8769800000000000000d962fb093800000000000003bf14862dd <|
  consChunk 288 0x800000038ca7e5f7cab14d45800000036e5ed7d7a170b7907ffffffffffffff649d6cf6c <|
  consChunk 288 0x800000014f46337361e268bb80000001e65959f0fc1db00b80000002e963dc142b3c7aa3 <|
  consChunk 288 0x8000000010c3d4d05f19d5fb8000000092f5e67b3fb5debf80000000ee72c66cbd32d49a <|
  consChunk 288 0x80000000204c079381a772dc800000003d135b7450f3064c80000000646b59c825226687 <|
  consChunk 288 0x80000000051091fef20409fe800000001250c75dc504975a800000000aa8c51865362cce <|
  consChunk 288 0x800000000a361d4ca6d9e9688000000000da875e9519a7d0800000000dfe0c8249aaac43 <|
  consChunk 288 0x80000000048f6a1b425de73d8000000004e840400ac094658000000002735400f15a46d9 <|
  consChunk 288 0x80000000005f25c2d67744928000000004d9d7f704bcde4f80000000009516f02f618665 <|
  consChunk 288 0x8000000000000000137618a1800000000041c8d79d1905b68000000002930b109c7804e9 <|
  0x80000000000600a4e0fee1a6800000000005fff701b91e97800000000000000001549645

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3868` pass. -/
theorem node3868_first : firstCheck 3868 node3868 = true := by
  cega

/-- The fields `13` to `24` of the node `3868` pass. -/
theorem node3868_second : fieldsCheck 13 12 3868 node3868 = true := by
  cega

/-- The stored value of the node `3869`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3869 : ℕ :=
  consChunk 288 0x7ffffffffffffce7ea2316d17ffffffffffffc86ccf1bb13800000000000037151c4620b <|
  consChunk 288 0x7ffffffffffffe61acd6829380000000000001f979894536800000000000027112032b09 <|
  consChunk 288 0x80000000000000fbddfcbdfe7fffffffffffff96f5c7db92800000000000013ae86ace05 <|
  consChunk 288 0x7fffffffffffffb51697602080000000000000880f3280fa7fffffffffffff41f3933f30 <|
  consChunk 288 0x800000000000005ceea60e1d8000000000000048838434837fffffffffffff9afce8d6e8 <|
  consChunk 288 0x800000000000001be9adb22c7fffffffffffffa6556cf1867fffffffffffffeaf5bd459c <|
  consChunk 288 0x8000000000000014483ba6817fffffffffffffca375beff2800000000000004189bec7fb <|
  consChunk 288 0x800000000000002adb268d9a800000000000000d9471a152800000000000003c167240fa <|
  consChunk 288 0x8000000387a86bea671659a5800000036960060888869d357ffffffffffffff640b699cc <|
  consChunk 288 0x800000014dcb8e8f5e2dc9bd80000001e405a1be4a7902be80000002e589dbe89aa0545b <|
  consChunk 288 0x8000000010b58668d59726a9800000009270085356c4281780000000ed7ceb7c9d6254e8 <|
  consChunk 288 0x80000000204655a84cd91dcf800000003cf5afec312ae9108000000064214f84dd17dc19 <|
  consChunk 288 0x800000000506e1cc2a91b66e800000001257d6664c38061c800000000aaa3ded4b4d14ee <|
  consChunk 288 0x800000000a36175666c8cce58000000000dad4004b8e6f8d800000000e063df0099cffd0 <|
  consChunk 288 0x800000000498dd67bfe470eb8000000004e405dfd9ae97b880000000027c195821636612 <|
  consChunk 288 0x80000000005eab951c8c1cea8000000004df88d042765e6f800000000094edd1b3a452ea <|
  consChunk 288 0x80000000000000001349df4680000000004101fa16b2aadf80000000029679da76b45a7d <|
  0x800000000005f7450ab0f406800000000005f697ce55db99800000000000000001527aae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3869` pass. -/
theorem node3869_first : firstCheck 3869 node3869 = true := by
  cega

/-- The fields `13` to `24` of the node `3869` pass. -/
theorem node3869_second : fieldsCheck 13 12 3869 node3869 = true := by
  cega

/-- The stored value of the node `3870`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3870 : ℕ :=
  consChunk 288 0x7ffffffffffffcea7e5f54457ffffffffffffc8a2c9ad9ab800000000000036dbcb40b8a <|
  consChunk 288 0x7ffffffffffffe6235e66b5780000000000001f8810f5b0c800000000000026f7338ff75 <|
  consChunk 288 0x80000000000000fbd3f342767fffffffffffff97025db55e800000000000013ab2399fc0 <|
  consChunk 288 0x7fffffffffffffb4fee7303480000000000000881e991fed7fffffffffffff41e497c4ef <|
  consChunk 288 0x800000000000005cf16e2c0c8000000000000048127193d67fffffffffffff9aec0d6569 <|
  consChunk 288 0x800000000000001c0f4fd9f37fffffffffffffa6709f45177fffffffffffffeb3569ea73 <|
  consChunk 288 0x80000000000000143b0c9c4a7fffffffffffffca1f073e7580000000000000417373c026 <|
  consChunk 288 0x800000000000002b0ad8b3c5800000000000000d90f6f31b800000000000003c38f8ba47 <|
  consChunk 288 0x8000000382a09af5ab41b5988000000364593ca49dab9ea67ffffffffffffff639367610 <|
  consChunk 288 0x800000014c4dd393abbeda3080000001e1ad81a1afd719ea80000002e1a90c57663e888f <|
  consChunk 288 0x8000000010a6fc1217a71c4c8000000091e854a58babd4a780000000ec84a5b78e2b3177 <|
  consChunk 288 0x80000000203fa0d4221bf26e800000003cd689abb67010ea8000000063d5886df93dcc0c <|
  consChunk 288 0x8000000004fd1caab800fa1a80000000125e2fce1f7e8607800000000aab51dc99eda90e <|
  consChunk 288 0x800000000a35cc186d3308578000000000db17583c98b198800000000e0deefc734c72cf <|
  consChunk 288 0x8000000004a2469bc93d5f418000000004dfb67aaeea6d49800000000284cd29a9c092e9 <|
  consChunk 288 0x80000000005e4109a98c10518000000004e53e7425d2c176800000000094d1a1782179b5 <|
  consChunk 288 0x8000000000000000131d817f800000000040416e0ade6a4d80000000029a0b84fcdd265d <|
  0x800000000005ede1a37fd42e800000000005ed350ce64dd4800000000000000001505dad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3870` pass. -/
theorem node3870_first : firstCheck 3870 node3870 = true := by
  cega

/-- The fields `13` to `24` of the node `3870` pass. -/
theorem node3870_second : fieldsCheck 13 12 3870 node3870 = true := by
  cega

/-- The stored value of the node `3871`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3871 : ℕ :=
  consChunk 288 0x7ffffffffffffced2d80df3b7ffffffffffffc8da8c542ec800000000000036a0c4cb7dd <|
  consChunk 288 0x7ffffffffffffe62cec3c09880000000000001f775abb455800000000000026dbdf8f8d1 <|
  consChunk 288 0x80000000000000fbc07f068c7fffffffffffff9712efa270800000000000013a6ffdbd69 <|
  consChunk 288 0x7fffffffffffffb4e9e0671f80000000000000882944b80f7fffffffffffff41dc802e06 <|
  consChunk 288 0x800000000000005cf0f914d080000000000000479efd82077fffffffffffff9ade94b6f7 <|
  consChunk 288 0x800000000000001c345906cc7fffffffffffffa68f7918ca7fffffffffffffeb764a906e <|
  consChunk 288 0x80000000000000142c06514c7fffffffffffffca08ab3b4c800000000000004159a0ad36 <|
  consChunk 288 0x800000000000002b38e6d4e8800000000000000d8bcb0c5e800000000000003c58bf7535 <|
  consChunk 288 0x800000037d8fe4d3d8ad7249800000035f49f9fa3fef4c647ffffffffffffff6334d7dca <|
  consChunk 288 0x800000014accbaedc988c87280000001df50994c964f35bb80000002ddc0e93d9187aa56 <|
  consChunk 288 0x800000001098323b5ee7262f80000000915eabb9fda9381980000000eb89c0e5305870e5 <|
  consChunk 288 0x800000002037e0fc91d965de800000003cb5dbab28474709800000006387efa1bc8d2414 <|
  consChunk 288 0x8000000004f342a99567beb4800000001263ccb8e067bc3a800000000aabfda2a64c13df <|
  consChunk 288 0x800000000a35375aa04cb3a48000000000db514020810871800000000e1518ee210e2c7c <|
  consChunk 288 0x8000000004aba14ea0e480878000000004db51359944d71a80000000028d6c9e41226e4d <|
  consChunk 288 0x80000000005de7db3a1a27fd8000000004eaf43eae587be1800000000094c32b648255df <|
  consChunk 288 0x800000000000000012f1008a80000000003f8915cc50c43580000000029dbce0f8987d62 <|
  0x800000000005e479b12f9ddd800000000005e3cdc328ed468000000000000000014e3f4a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3871` pass. -/
theorem node3871_first : firstCheck 3871 node3871 = true := by
  cega

/-- The fields `13` to `24` of the node `3871` pass. -/
theorem node3871_second : fieldsCheck 13 12 3871 node3871 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
