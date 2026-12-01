/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0386
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3184` to `3191` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3184` to `3191`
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

* `node3184` to `node3191`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3184_first`, `_second` to `node3191_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3184`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3184 : ℕ :=
  consChunk 288 0x8000000000041c250c3657eb8000000000060c361d6505677ffffffffffc6d9edb610197 <|
  consChunk 288 0x800000000001d6aac80f771c7ffffffffffdb473385df8bf7ffffffffffd75a6e8fbe583 <|
  consChunk 288 0x7ffffffffffed48066344300800000000000982b435d18307ffffffffffecaefa01a5608 <|
  consChunk 288 0x800000000000678b0440bc997fffffffffff6c5085d4570a800000000000cad386fdc55f <|
  consChunk 288 0x7fffffffffffa8774b80a5137fffffffffffa5233e74e8818000000000007d1008fd8337 <|
  consChunk 288 0x7fffffffffffd4a0d5f0fa7a80000000000068949fd65bfb80000000000005fb3bb86a33 <|
  consChunk 288 0x7ffffffffffff3801f4d8bc18000000000003b320f97789c7fffffffffffc02360cddb38 <|
  consChunk 288 0x7fffffffffffc580751945317ffffffffffff49be3d1a47a7fffffffffffc10fce01f79b <|
  consChunk 288 0x8000002e82915e3c89e14c08800000129cb59d446efea088800000000000034169fcfb97 <|
  consChunk 288 0x800000068653ae45bfb4641e80000007b4d985702198f25a800000144bf82ef0da7b7ee0 <|
  consChunk 288 0x800000006a4befea0a1abc3980000001d0806e1ae1f3e66b800000040221be02407596e5 <|
  consChunk 288 0x800000006d0e191a9afe7ba780000000c389f1caa00c0a3180000001a36d6e60607d2921 <|
  consChunk 288 0x8000000025afbe56047ef753800000004c1f98d620459eae800000002c990257d37dc53e <|
  consChunk 288 0x800000003413c53193438c8180000000005adca6b246a7bc800000002566f0afc7624fbc <|
  consChunk 288 0x8000000011488af4a9fc3c4480000000125f042a429e4a2780000000088f78068115dddd <|
  consChunk 288 0x8000000000c2abecf1c38be58000000013bddf079ea30f3e8000000000f25253fa5145cb <|
  consChunk 288 0x8000000000000a76a088616980000000000cc456bb40579e800000000f3e437178c52b73 <|
  0x800000000035c55cc207c9a68000000000366d3020d91a678000000000000002a236e5c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3184` pass. -/
theorem node3184_first : firstCheck 3184 node3184 = true := by
  cega

/-- The fields `13` to `24` of the node `3184` pass. -/
theorem node3184_second : fieldsCheck 13 12 3184 node3184 = true := by
  cega

/-- The stored value of the node `3185`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3185 : ℕ :=
  consChunk 288 0x800000000003e63609e9454b800000000005b5cafdea0d747ffffffffffca28245b0bdc7 <|
  consChunk 288 0x800000000001bf274318da837ffffffffffdd49cac0d855f7ffffffffffd97b7ba26b740 <|
  consChunk 288 0x7ffffffffffee3fdaa5d9ce98000000000009010a37d59ca7ffffffffffedc2e19efe7ca <|
  consChunk 288 0x800000000000628a54a792387fffffffffff75116576a3d7800000000000c07db7914cd6 <|
  consChunk 288 0x7fffffffffffad779e50ed647fffffffffffa9cc2bb8edeb800000000000771371a93aa5 <|
  consChunk 288 0x7fffffffffffd6d41fe6880e80000000000062c6db99ca6380000000000005b5dfb80007 <|
  consChunk 288 0x7ffffffffffff44db73222b98000000000003875c2d13e8f7fffffffffffc330ec2aca29 <|
  consChunk 288 0x7fffffffffffc7f955a6a06e7ffffffffffff4fa51758d987fffffffffffc4fcd39ac8af <|
  consChunk 288 0x8000002c5cdc21834a8686a880000011c4f2632d52c5499c800000000000030aeeb69c43 <|
  consChunk 288 0x80000006393409c5983f5780800000076021be3e924ab52e800000137323747ba8eef46c <|
  consChunk 288 0x80000000659d3f99d7c9fa2780000001ba52af72c6d4c33480000003d9b80e307995efa6 <|
  consChunk 288 0x800000006749d3542252809e80000000bbc73235a692c5f68000000191a1be68a1ea5383 <|
  consChunk 288 0x8000000024181ff4e4f055da8000000049804fbaf00d78a9800000002ace552783458a6f <|
  consChunk 288 0x8000000031a3ae5027e1a500800000000058ded1220e2c9e800000002389f9efa28f0a78 <|
  consChunk 288 0x8000000010bdb79454fce5718000000011af17420a7e904780000000082e948ecb826678 <|
  consChunk 288 0x8000000000c2fc66caaccd4380000000129fa2aaeb54da3f8000000000e4a61aa332ed51 <|
  consChunk 288 0x8000000000000a374505329880000000000c69b31ae77f60800000000ecb137041315ae6 <|
  0x800000000034bab36da7c7318000000000355b2f91d6c7bb80000000000000029c0f6833

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3185` pass. -/
theorem node3185_first : firstCheck 3185 node3185 = true := by
  cega

/-- The fields `13` to `24` of the node `3185` pass. -/
theorem node3185_second : fieldsCheck 13 12 3185 node3185 = true := by
  cega

/-- The stored value of the node `3186`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3186 : ℕ :=
  consChunk 288 0x800000000003b26280d9cd2f800000000005630bc3667bfe7ffffffffffcd4ff34b40e08 <|
  consChunk 288 0x800000000001a8887dc7ae4a7ffffffffffdf3700e3c40737ffffffffffdb86b9edded7b <|
  consChunk 288 0x7ffffffffffef2e18fe07a92800000000000884768c682db7ffffffffffeecaecd3719f1 <|
  consChunk 288 0x8000000000005db430cb75bd7fffffffffff7d6e83c971ce800000000000b69207043f6c <|
  consChunk 288 0x7fffffffffffb23b920d20cf7fffffffffffae46f3fe8d9b800000000000714deb42bfb1 <|
  consChunk 288 0x7fffffffffffd8f5d3dd60af8000000000005d349079697f8000000000000572c0e77351 <|
  consChunk 288 0x7ffffffffffff513eca96a8e80000000000035d4c0e955777fffffffffffc6215599ed23 <|
  consChunk 288 0x7fffffffffffca60f90b4cf67ffffffffffff555dd08639e7fffffffffffc8bb971e49e0 <|
  consChunk 288 0x8000002a4b6d77234f68942080000010f5f2f7b6d9e767d080000000000002d980c0fa08 <|
  consChunk 288 0x80000005eedbb87ff48681e3800000070e42dcaed2eda42c80000012a152f3edc021c9e0 <|
  consChunk 288 0x80000000611419d38ae6fab880000001a501df3e4292a0c580000003b286c743611e5313 <|
  consChunk 288 0x8000000061c31f41f437fab280000000b44842752760fc3a8000000180637e6a71ef4e83 <|
  consChunk 288 0x80000000228d5a96fa0a9c3c8000000046f19aa4defb5f7680000000290da622fbc6b214 <|
  consChunk 288 0x800000002f48987d7c77c85a800000000056e1692963786f8000000021c39d54dbdb7707 <|
  consChunk 288 0x8000000010370a76fd44dff1800000001104740aee09e6188000000007cf72e9700bb8cc <|
  consChunk 288 0x8000000000c34f253d6e0d9980000000118e4414b009ea308000000000d75f6ae8b6f039 <|
  consChunk 288 0x80000000000009f96ae6b13980000000000c324b6f8ff85a800000000e58e814f6a6db2b <|
  0x800000000033b053b962c87480000000003449a4284f46d1800000000000000295c681f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3186` pass. -/
theorem node3186_first : firstCheck 3186 node3186 = true := by
  cega

/-- The fields `13` to `24` of the node `3186` pass. -/
theorem node3186_second : fieldsCheck 13 12 3186 node3186 = true := by
  cega

/-- The stored value of the node `3187`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3187 : ℕ :=
  consChunk 288 0x80000000000380a002d0462a80000000000513e2854b18ef7ffffffffffd0526bedb7514 <|
  consChunk 288 0x80000000000192ca57e16de97ffffffffffe10f4e658e7d57ffffffffffdd7c9b3fc72fa <|
  consChunk 288 0x7fffffffffff012edb15b20a80000000000080ce2b1f46557ffffffffffefc7649d7298b <|
  consChunk 288 0x800000000000590866881a587fffffffffff856a48cb57ae800000000000ad0e19e73012 <|
  consChunk 288 0x7fffffffffffb6c4f9c7efa27fffffffffffb2946a91399a8000000000006bbe7d2d85b8 <|
  consChunk 288 0x7fffffffffffdb05dea11d0a80000000000057dcbcf360798000000000000531bedebdc6 <|
  consChunk 288 0x7ffffffffffff5d2cf19931a800000000000334e32bc1a287fffffffffffc8f51e19a347 <|
  consChunk 288 0x7fffffffffffccb7679cc17c7ffffffffffff5aebd4ea8e77fffffffffffcc4d2331d255 <|
  consChunk 288 0x800000284dfc36eb5c6389f8800000102f8a4e0a87d8476880000000000002aceacada1b <|
  consChunk 288 0x80000005a741689b8b29a45980000006bf3576136f21052280000011d676a8b841704ac0 <|
  consChunk 288 0x800000005cb0744c749ac4d280000001908a01b1ef7ee71d800000038c8c2f0cc92c7574 <|
  consChunk 288 0x800000005c78dfb05626b41e80000000ad0c158e15a4f618800000016fb20bcf5abfc98b <|
  consChunk 288 0x80000000210f5f6209ff28138000000044736a11cb7fce7580000000275749269e6f23f2 <|
  consChunk 288 0x800000002d027961ffb2845d800000000054e36d3d2094df80000000201325095f63f069 <|
  consChunk 288 0x800000000fb4586730095a3680000000105f137c0554003b800000000772344fbecc1b21 <|
  consChunk 288 0x8000000000c3a02dd418dea38000000010898b6d8e7dd87a8000000000ca826f4b108334 <|
  consChunk 288 0x80000000000009bd040b185f80000000000c1b595ece9579800000000de7d960f62f8497 <|
  0x800000000032a68a1064a8b480000000003338d9d48a5e2380000000000000028f5dfe26

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3187` pass. -/
theorem node3187_first : firstCheck 3187 node3187 = true := by
  cega

/-- The fields `13` to `24` of the node `3187` pass. -/
theorem node3187_second : fieldsCheck 13 12 3187 node3187 = true := by
  cega

/-- The stored value of the node `3188`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3188 : ℕ :=
  consChunk 288 0x80000000000350e38969b8e3800000000004c838960b75e27ffffffffffd330a412502e1 <|
  consChunk 288 0x8000000000017de86bdc4ad57ffffffffffe2d330b699e6e7ffffffffffdf5d9739ee804 <|
  consChunk 288 0x7fffffffffff0ee87de3f3d680000000000079a3678190557fffffffffff0b89462c2430 <|
  consChunk 288 0x8000000000005486abb4b2917fffffffffff8d073163a483800000000000a3ef7c8e204d <|
  consChunk 288 0x7fffffffffffbb15af68139e7fffffffffffb6b57164061080000000000066642112ea4f <|
  consChunk 288 0x7fffffffffffdd043819937080000000000052be4ac9edc780000000000004f2bc58c8cd <|
  consChunk 288 0x7ffffffffffff68a6f7623cb80000000000030e1427d4a847fffffffffffcbacd05a72aa <|
  consChunk 288 0x7fffffffffffcefcafa9f7db7ffffffffffff60525fff2237fffffffffffcfb2911028b2 <|
  consChunk 288 0x800000266436ce35f8b29d008000000f71888f335863499c8000000000000284f528efb9 <|
  consChunk 288 0x80000005625a9ce1690b3d5f8000000672f0caa7367176d480000011127b4665936d3bf0 <|
  consChunk 288 0x8000000058722cdb5c51cc7b800000017ce6cc255a2a2c2d8000000367c5e8dd780a2e57 <|
  consChunk 288 0x800000005769def6d3fdfc2c80000000a61184c006b69989800000015f8c78f658265343 <|
  consChunk 288 0x800000001f9e1860f6e5a8fc800000004205a804ff27a3ff8000000025ab874cc1b2208b <|
  consChunk 288 0x800000002ad1389b01f52ba1800000000052e4100b32b9f4800000001e77d76f6a810202 <|
  consChunk 288 0x800000000f35777488ca5a46800000000fbeebb85a683162800000000716f791a826aece <|
  consChunk 288 0x8000000000c3eb9bfec508da800000000f91396363aed7898000000000be1319b1371fbd <|
  consChunk 288 0x8000000000000982032e33e380000000000c2234a46c23d8800000000d77ff1a39b0ea44 <|
  0x8000000000319d9e9b6957fe8000000000322918480b1139800000000000000288d7a139

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3188` pass. -/
theorem node3188_first : firstCheck 3188 node3188 = true := by
  cega

/-- The fields `13` to `24` of the node `3188` pass. -/
theorem node3188_second : fieldsCheck 13 12 3188 node3188 = true := by
  cega

/-- The stored value of the node `3189`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3189 : ℕ :=
  consChunk 288 0x8000000000032321887cf00e8000000000047ff6a306200d7ffffffffffd5ebb4de9f601 <|
  consChunk 288 0x80000000000169de162f6ecc7ffffffffffe483299678d577ffffffffffe12a2a987f210 <|
  consChunk 288 0x7fffffffffff1c11935779be80000000000072c582a4d49c7fffffffffff19ec9997cee2 <|
  consChunk 288 0x800000000000502e9f6fbbdf7fffffffffff9447ccce2b028000000000009b33a5e5084c <|
  consChunk 288 0x7fffffffffffbf2f922a89087fffffffffffbaaaf737fc4a800000000000613dc4002d97 <|
  consChunk 288 0x7fffffffffffdef0e33559178000000000004dd810f8510e80000000000004b59f680d03 <|
  consChunk 288 0x7ffffffffffff73adfeeb6598000000000002e8d1bff27f17fffffffffffce48ff8575b7 <|
  consChunk 288 0x7fffffffffffd130e53a948e7ffffffffffff6594756c6297fffffffffffd2ed06cd065b <|
  consChunk 288 0x800000248dc421335917f6d08000000ebbbb77f870d8c83c800000000000026166659d66 <|
  consChunk 288 0x80000005201bca9c7fcb113380000006296ae5f1e3391f0c80000010554a821857c8566c <|
  consChunk 288 0x8000000054590b1795503591800000016a13aeec9035132f8000000344310330b5b0468a <|
  consChunk 288 0x800000005294d1bff19324d3800000009f5752c5a3d80195800000014ff1930dd41629b3 <|
  consChunk 288 0x800000001e3969098b3f83fb800000003fa838ba5eaced5e80000000240a9f42b28172d3 <|
  consChunk 288 0x8000000028b4b0a79ad46dae800000000050e2b60ffe7a8c800000001cf0f84279704d85 <|
  consChunk 288 0x800000000eba3f1d9a8c844b800000000f23f047c70cfb188000000006bdd90d9aae9ef0 <|
  consChunk 288 0x8000000000c42da35384105a800000000ea507f7807522ec8000000000b2151a573e0ac5 <|
  consChunk 288 0x80000000000009485bdddeb480000000000c445a1322eac2800000000d0970b5f39c8e18 <|
  0x80000000003095d540c364e08000000000311aa2e2a0371f800000000000000282352909

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3189` pass. -/
theorem node3189_first : firstCheck 3189 node3189 = true := by
  cega

/-- The fields `13` to `24` of the node `3189` pass. -/
theorem node3189_second : fieldsCheck 13 12 3189 node3189 = true := by
  cega

/-- The stored value of the node `3190`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3190 : ℕ :=
  consChunk 288 0x800000000002f74dffbbed7f8000000000043b04d2a7e9f77ffffffffffd884b9cac9eba <|
  consChunk 288 0x80000000000156a67c75443c7ffffffffffe61fbe6ff020d7ffffffffffe2e2d67f02788 <|
  consChunk 288 0x7fffffffffff28ad5b459a0d8000000000006c32cb959a0e7fffffffffff27a53730ee66 <|
  consChunk 288 0x8000000000004bffcb79c66c7fffffffffff9b2eba0aa15380000000000092d7fa4610bc <|
  consChunk 288 0x7fffffffffffc314852493e67fffffffffffbe75f5de40318000000000005c4a47907ad1 <|
  consChunk 288 0x7fffffffffffe0cbedbc88ae8000000000004928d59d919f800000000000047a519546b0 <|
  consChunk 288 0x7ffffffffffff7e433b092038000000000002c50ed009f447fffffffffffd0ca4614b4c9 <|
  consChunk 288 0x7fffffffffffd35421cc7d5f7ffffffffffff6ab4db5b22d7fffffffffffd5fdb5a591e2 <|
  consChunk 288 0x80000022ca4465020b8b63e88000000e0deeb2607b3ff6ec800000000000024203bf0d60 <|
  consChunk 288 0x80000004e07876d8b13a378480000005e298bec4c86676198000000f9ecb5af3ca533f64 <|
  consChunk 288 0x800000005064c1ff1ba7025080000001580bdefd21be5a418000000321ca055c45918725 <|
  consChunk 288 0x800000004df859be6c1a406a8000000098dc2f1cfb55283f8000000140dfe7ebb5633f9f <|
  consChunk 288 0x800000001ce12ec014a268b8800000003d5afb603e7e89ba800000002274c5abf4ff94ea <|
  consChunk 288 0x8000000026acafd8369c159b80000000004edef3262866c2800000001b7dc9ad1e63a0c7 <|
  consChunk 288 0x800000000e42887ae28dac48800000000e8e124ebc7ba83e800000000666f2abdb385b85 <|
  consChunk 288 0x8000000000c4629197c83f88800000000dc4ab48e74368c88000000000a68bd76addd38e <|
  consChunk 288 0x8000000000000910026ea42480000000000c7f71574b9273800000000c9c45454e0fe795 <|
  0x80000000002f8f6e08a08f9b8000000000300db9453356f880000000000000027b864deb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3190` pass. -/
theorem node3190_first : firstCheck 3190 node3190 = true := by
  cega

/-- The fields `13` to `24` of the node `3190` pass. -/
theorem node3190_second : fieldsCheck 13 12 3190 node3190 = true := by
  cega

/-- The stored value of the node `3191`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3191 : ℕ :=
  consChunk 288 0x800000000002cd5c8c059cb2800000000003f94ae122ed387ffffffffffdafccfa613015 <|
  consChunk 288 0x800000000001443c94ae48f97ffffffffffe7a977b5c058c7ffffffffffe4881fc70bb3a <|
  consChunk 288 0x7fffffffffff34bf35b8675880000000000065e97e57bd4b7fffffffffff34b828504980 <|
  consChunk 288 0x80000000000047f9a5bfa8ff7fffffffffffa1bea52017ce8000000000008ad9ce861754 <|
  consChunk 288 0x7fffffffffffc6c66da4ad8e7fffffffffffc2177095f59980000000000057888346786f <|
  consChunk 288 0x7fffffffffffe2956ff3161c80000000000044af4ff13de38000000000000440bfd770ee <|
  consChunk 288 0x7ffffffffffff8867ec860968000000000002a2be596f1587fffffffffffd33144bdcc64 <|
  consChunk 288 0x7fffffffffffd566840ae75d7ffffffffffff6fb6170f2077fffffffffffd8e5d84fc1be <|
  consChunk 288 0x800000211951f073b38401188000000d67ec2b05a018f3d28000000000000226918de3d2 <|
  consChunk 288 0x80000004a36352a81d9c956c800000059e6e561a89f433258000000eeee260ace1d45c44 <|
  consChunk 288 0x800000004c94f19d3f3582c38000000146ca5f287a56637880000003008cfce999dc236b <|
  consChunk 288 0x800000004993084934fa942380000000929eb9328a4ae954800000013255cbc3ca2ad097 <|
  consChunk 288 0x800000001b954158a41ac6ac800000003b1dcac83d158e4c8000000020ea258e34b62e0e <|
  consChunk 288 0x8000000024b8f93dfa24029680000000004cd8883e348a9c800000001a1d8d4df51d38fa <|
  consChunk 288 0x800000000dce2e66224e9a3a800000000dfd40c4c8a649d18000000006125bdb5fac2e80 <|
  consChunk 288 0x8000000000c486d101e91c1c800000000cefd259792b0fc680000000009b7a658e1e1539 <|
  consChunk 288 0x80000000000008d8ebf0903580000000000cd15165ac8774800000000c3093628d4f9d2d <|
  0x80000000002e8aa4f62adcd280000000002f0296da4073d3800000000000000274d06b31

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3191` pass. -/
theorem node3191_first : firstCheck 3191 node3191 = true := by
  cega

/-- The fields `13` to `24` of the node `3191` pass. -/
theorem node3191_second : fieldsCheck 13 12 3191 node3191 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
