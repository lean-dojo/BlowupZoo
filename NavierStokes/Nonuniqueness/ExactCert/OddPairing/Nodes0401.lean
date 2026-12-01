/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0389
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3208` to `3215` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3208` to `3215`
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

* `node3208` to `node3215`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3208_first`, `_second` to `node3215_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3208`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3208 : ℕ :=
  consChunk 288 0x800000000000f304ce1553718000000000012bd323c4e3027fffffffffff5541eb86c549 <|
  consChunk 288 0x80000000000071b792625b0b7fffffffffff8996937369c77fffffffffff6f7d393f0a6e <|
  consChunk 288 0x7fffffffffffbd306e4a77738000000000001fa1310384b07fffffffffffc30d816ee143 <|
  consChunk 288 0x80000000000018f3692c2eb97fffffffffffe77bce0c8d998000000000003099e01dd236 <|
  consChunk 288 0x7fffffffffffede437ea97e17fffffffffffeb22dfdb5af98000000000001fc1f3520869 <|
  consChunk 288 0x7ffffffffffff7600863ee5b800000000000135883157b88800000000000015456ff6347 <|
  consChunk 288 0x7fffffffffffff7fae991a8c80000000000010d2569476077fffffffffffeee6ad5c0558 <|
  consChunk 288 0x7fffffffffffef495f80fab47ffffffffffffb7c641b2cce7ffffffffffff6f118cb8152 <|
  consChunk 288 0x8000000db423545191125b8c80000006317c2cd30460330f80000000000001cdb91ba4c7 <|
  consChunk 288 0x80000001e1082fc7ce6842628000000275ccea1658a2139280000006ac7b13555c57dc93 <|
  consChunk 288 0x800000001f35f9c03b44d33c8000000083844a37c9b594a88000000168e5f8dba3a5548d <|
  consChunk 288 0x8000000019d5b1ba96510ec88000000047a8a252167ca7d180000000830c6658252327ed <|
  consChunk 288 0x800000000c07404a38f662d7800000001de2bac28a128b48800000000d78088328972275 <|
  consChunk 288 0x800000000e32be758db4d84680000000002aa236d9785454800000000b66b9ab19e3f918 <|
  consChunk 288 0x8000000007acee40d18abfae8000000007090984ab759c738000000002001a51f02364e8 <|
  consChunk 288 0x8000000000b2c8ae2b88cad180000000044ff2f797e5f6ce80000000002b28d4b7059cef <|
  consChunk 288 0x80000000000005d2c0aa8e5580000000001b6b754dfb0f3b800000000631204eacd0420c <|
  0x80000000001ed4a6c9c21a6b80000000001ef72ab73af5658000000000000001fa5912a5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3208` pass. -/
theorem node3208_first : firstCheck 3208 node3208 = true := by
  cega

/-- The fields `13` to `24` of the node `3208` pass. -/
theorem node3208_second : fieldsCheck 13 12 3208 node3208 = true := by
  cega

/-- The stored value of the node `3209`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3209 : ℕ :=
  consChunk 288 0x800000000000e24d4daee56a80000000000113f63ea775c47fffffffffff62d53de60556 <|
  consChunk 288 0x8000000000006a2c670459357fffffffffff92ba287107607fffffffffff79bca5c4d2d3 <|
  consChunk 288 0x7fffffffffffc1f86e609dc68000000000001d379122ed1f7fffffffffffc7c8f7bba888 <|
  consChunk 288 0x800000000000173e386285367fffffffffffe9b1a995070c8000000000002d671372f408 <|
  consChunk 288 0x7fffffffffffef28873867bb7fffffffffffec93c4a8b4288000000000001daf8606d691 <|
  consChunk 288 0x7ffffffffffff81b5e21e4fb80000000000011b224f4338c8000000000000134f2ad783d <|
  consChunk 288 0x7fffffffffffffb6fe03e5cf8000000000000fd8eda4c7157fffffffffffefe90832415d <|
  consChunk 288 0x7ffffffffffff050eecc95f07ffffffffffffbb64a51c1e67ffffffffffff7d8c17f28e7 <|
  consChunk 288 0x8000000d01d66a9d48b9da1280000005f1d441d4ecf57c7b80000000000001d2a744408c <|
  consChunk 288 0x80000001c75fb12c1578a0598000000257423932de621c2a800000065b1ec3876ad24c7a <|
  consChunk 288 0x800000001d831873489de678800000007c9948bb0b5616ea8000000158c7330e34c20e6a <|
  consChunk 288 0x800000001842bc16cb4d7ca68000000044bce2914ba6883b800000007c557b4745c38b66 <|
  consChunk 288 0x800000000b6f70cbc530d7e1800000001ca2084c659cece3800000000cb2d1d10b769e82 <|
  consChunk 288 0x800000000d650098afe5464b800000000028db9ccafd0430800000000ae862807fc59ad5 <|
  consChunk 288 0x8000000007644f831eb715de8000000006c24492b880b6978000000001da05d2e65b9a33 <|
  consChunk 288 0x8000000000b03a6c8b67745a80000000040c3367855adee6800000000028ca395376918d <|
  consChunk 288 0x80000000000005ad6ceef54980000000001cbdbed94a82cb8000000005eafdc6b5f852f4 <|
  0x80000000001e06b0296b301d80000000001e25600c4e1f6d8000000000000001f30e8135

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3209` pass. -/
theorem node3209_first : firstCheck 3209 node3209 = true := by
  cega

/-- The fields `13` to `24` of the node `3209` pass. -/
theorem node3209_second : fieldsCheck 13 12 3209 node3209 = true := by
  cega

/-- The stored value of the node `3210`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3210 : ℕ :=
  consChunk 288 0x800000000000d287fe5c6ebe800000000000fd9ca3ac7d067fffffffffff6f81923929bb <|
  consChunk 288 0x800000000000630af134a5327fffffffffff9b4d17fbd0e97fffffffffff83638e0313ce <|
  consChunk 288 0x7fffffffffffc679aab911408000000000001af33f355f257fffffffffffcc384b22d580 <|
  consChunk 288 0x80000000000015a122d7f7f77fffffffffffebc0708a91248000000000002a616359cf24 <|
  consChunk 288 0x7ffffffffffff0584859324f7fffffffffffedef833dae1f8000000000001bb84936d226 <|
  consChunk 288 0x7ffffffffffff8cb36c0631c8000000000001026aa6d054a8000000000000116f3141ec5 <|
  consChunk 288 0x7fffffffffffffe9bc72274b8000000000000eeaf9051d1e7ffffffffffff0ddcf79ec13 <|
  consChunk 288 0x7ffffffffffff14c542402fc7ffffffffffffbef10c3d8937ffffffffffff8af1e8a6713 <|
  consChunk 288 0x8000000c59427643c10ada9280000005b5e3fe278674d53280000000000001d79e200f20 <|
  consChunk 288 0x80000001af1602a206eb05e3800000023a364ce27f20a914800000060d95507db6326451 <|
  consChunk 288 0x800000001be67a5208e4d0c88000000076102f8e763417c680000001495e9aa2b52cee2a <|
  consChunk 288 0x8000000016c96acb864f0f2c8000000041f2409acd7b8a288000000075f1d906f54e895c <|
  consChunk 288 0x800000000adf010d95f5865c800000001b6cfe50ab5e00e3800000000bf6fb1aaf4e6816 <|
  consChunk 288 0x800000000ca2dc3a946eca468000000000272419e3117a83800000000a714ebdb269e9b2 <|
  consChunk 288 0x80000000071d93138445e42980000000067e8fa5074171c48000000001b64754ba766e40 <|
  consChunk 288 0x8000000000ad80e9b3dac6678000000003cd37bbb2601b02800000000026d0e3affb20a3 <|
  consChunk 288 0x8000000000000588e63dbee780000000001e1e1ae4d5f6178000000005a73ecc3e452c60 <|
  0x80000000001d3c8a7c6d87a080000000001d57848c1684cd8000000000000001ebce2c74

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3210` pass. -/
theorem node3210_first : firstCheck 3210 node3210 = true := by
  cega

/-- The fields `13` to `24` of the node `3210` pass. -/
theorem node3210_second : fieldsCheck 13 12 3210 node3210 = true := by
  cega

/-- The stored value of the node `3211`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3211 : ℕ :=
  consChunk 288 0x800000000000c3aa2582280d800000000000e8b3bbf9ff8a7fffffffffff7b52bf2b80f9 <|
  consChunk 288 0x8000000000005c4ea72cf5317fffffffffffa3562e0a4f887fffffffffff8c78e512e5df <|
  consChunk 288 0x7fffffffffffcab734d9242880000000000018d28f8b32197fffffffffffd05f3d84a93b <|
  consChunk 288 0x800000000000141b3b5c171d7fffffffffffedaa293001808000000000002786c2cb021b <|
  consChunk 288 0x7ffffffffffff174a18f56447fffffffffffef370ad3d72e80000000000019db35a90382 <|
  consChunk 288 0x7ffffffffffff96ffd6f250c8000000000000eb4d1bad0a480000000000000fa57bfa1c7 <|
  consChunk 288 0x800000000000001814d277138000000000000e080ec556117ffffffffffff1c5983203f4 <|
  consChunk 288 0x7ffffffffffff23be220e8597ffffffffffffc26afd8d1d67ffffffffffff9752dad7164 <|
  consChunk 288 0x8000000bb9fb2cbd8dfb9454800000057d7ddc74dbe2008180000000000001dc7d101edd <|
  consChunk 288 0x80000001981c5842d76c58f7800000021e9a12a8aaed0afc80000005c3b9fe4566a89748 <|
  consChunk 288 0x800000001a5f482ac0829757800000006fe47b2c0b9f388c800000013aa5d6cec53325a9 <|
  consChunk 288 0x80000000156869678e19b363800000003f476c9c4c4aadb2800000006fde890d03cd4382 <|
  consChunk 288 0x800000000a55aa7ce2de7df8800000001a435a0d5ba6ac36800000000b444321e1abeae1 <|
  consChunk 288 0x800000000bebd0f32b99c8458000000000257d16ed20c04d800000000a0112eb32bfbcb6 <|
  consChunk 288 0x8000000006d8b282112055d280000000063dcef54e31cbee800000000194cd6ac4825880 <|
  consChunk 288 0x8000000000aa9da59ec04e09800000000392b603c6f6ab4b80000000002538111b94581e <|
  consChunk 288 0x80000000000005652913b80780000000001f8cb44b696b01800000000565e233de6dcb79 <|
  0x80000000001c763c4f797f5b80000000001c8d9e4dda882c8000000000000001e48cd324

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3211` pass. -/
theorem node3211_first : firstCheck 3211 node3211 = true := by
  cega

/-- The fields `13` to `24` of the node `3211` pass. -/
theorem node3211_second : fieldsCheck 13 12 3211 node3211 = true := by
  cega

/-- The stored value of the node `3212`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3212 : ℕ :=
  consChunk 288 0x800000000000b5a9594efc8f800000000000d52988d1999f7fffffffffff86542ab25a1a <|
  consChunk 288 0x80000000000055f3217dd4167fffffffffffaadbfec67afa7fffffffffff95036708e56c <|
  consChunk 288 0x7fffffffffffceb40733013780000000000016d3e28e63cc7fffffffffffd4416e7f1af0 <|
  consChunk 288 0x80000000000012ab994330417fffffffffffef70c706588180000000000024d537e91750 <|
  consChunk 288 0x7ffffffffffff27eab13030e7ffffffffffff06b446d670180000000000018174bfa7834 <|
  consChunk 288 0x7ffffffffffffa0a1c73c75d8000000000000d5b62050bf880000000000000df1f4342b7 <|
  consChunk 288 0x8000000000000042331398e68000000000000d2fca19db467ffffffffffff2a0f36bfa5b <|
  consChunk 288 0x7ffffffffffff31febfa51f17ffffffffffffc5d1fe71a087ffffffffffffa2be322e63c <|
  consChunk 288 0x8000000b2396f2fe7a073d50800000054875cb5cc70dcc3a80000000000001e125c128c0 <|
  consChunk 288 0x8000000182643e19919bd14f80000002045ec6549d36a30d800000057d68c086c0911797 <|
  consChunk 288 0x8000000018ecad69bc33dd2b800000006a11c9badf9d9628800000012c96a6adea5aed66 <|
  consChunk 288 0x80000000141e6e28a21d856c800000003cbb1f640155f2cb800000006a189e3cd3ad89b2 <|
  consChunk 288 0x8000000009d3279714ac7407800000001924d8b0dccbff03800000000a9a6710b477220c <|
  consChunk 288 0x800000000b3f606e7008cbf4800000000023e7f3cdbedd1e80000000099748a0ed87d64a <|
  consChunk 288 0x800000000695a81a523173928000000005ffe733f75ba28080000000017585a824e3dc84 <|
  consChunk 288 0x8000000000a7926df88f530880000000035c675ac5410ad6800000000023fabd3c09bb98 <|
  consChunk 288 0x8000000000000542320cd88c80000000002109a16724ac1e800000000526e56ea81b748a <|
  0x80000000001bb3cb8e55fb1f80000000001bc7b2cf1aa2458000000000000001dd4b8c1d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3212` pass. -/
theorem node3212_first : firstCheck 3212 node3212 = true := by
  cega

/-- The fields `13` to `24` of the node `3212` pass. -/
theorem node3212_second : fieldsCheck 13 12 3212 node3212 = true := by
  cega

/-- The stored value of the node `3213`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3213 : ℕ :=
  consChunk 288 0x800000000000a87b80be7ca6800000000000c2eca33612fa7fffffffffff9090cbfb3b26 <|
  consChunk 288 0x8000000000004ff41ac441617fffffffffffb1e4e7168e847fffffffffff9d09994ae09d <|
  consChunk 288 0x7fffffffffffd2730579635980000000000014f5a4c3d77d7fffffffffffd7e25c21a1c7 <|
  consChunk 288 0x8000000000001151586dff357ffffffffffff1162b3bac87800000000000224adb6b5208 <|
  consChunk 288 0x7ffffffffffff3776f9ecb687ffffffffffff18d12ae5288800000000000166b9445c129 <|
  consChunk 288 0x7ffffffffffffa99fd2bee778000000000000c192b6c15c280000000000000c5475b7342 <|
  consChunk 288 0x800000000000006843e174208000000000000c61cae5da827ffffffffffff3706e34a056 <|
  consChunk 288 0x7ffffffffffff3f8c570e6c77ffffffffffffc925939c6907ffffffffffffad429a63af7 <|
  consChunk 288 0x8000000a95aef780e92b8f6e8000000516a13201b4ecde7380000000000001e57c4c6c9a <|
  consChunk 288 0x800000016ddf9bf76496577c80000001eb75f6a3649cd88c800000053a7e46245ed63f94 <|
  consChunk 288 0x80000000178dd885752ab666800000006493dbbd6bec914a800000011f2ae3ab0733a710 <|
  consChunk 288 0x8000000012ea3a44b0d232e5800000003a4c1a85d910d8ae80000000649d3636ef8687c0 <|
  consChunk 288 0x8000000009573408060ceb8b800000001811376e9dabc1268000000009f922c2c75eb1fd <|
  consChunk 288 0x800000000a9d0eb48f8e77b98000000000226603d8d239f68000000009338e66c6dc2b37 <|
  consChunk 288 0x8000000006546ecc062a00458000000005c4bd92fc23d2138000000001585cc278748eca <|
  consChunk 288 0x8000000000a4615a8c25e96f80000000032a07f015da581a80000000002313a87d4efe65 <|
  consChunk 288 0x800000000000051ffde0c59180000000002294e0aa2374d98000000004ea4493ed5a02f6 <|
  0x80000000001af53b80a323dc80000000001b05c4768faebe8000000000000001d60b67a2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3213` pass. -/
theorem node3213_first : firstCheck 3213 node3213 = true := by
  cega

/-- The fields `13` to `24` of the node `3213` pass. -/
theorem node3213_second : fieldsCheck 13 12 3213 node3213 = true := by
  cega

/-- The stored value of the node `3214`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3214 : ℕ :=
  consChunk 288 0x8000000000009c16d28584eb800000000000b1ec3a6e4f027fffffffffff9a132e65583f <|
  consChunk 288 0x8000000000004a4d6ead714f7fffffffffffb8770dedf0be7fffffffffffa491cbb27757 <|
  consChunk 288 0x7fffffffffffd5f6fd81facc80000000000013364e8c96d27fffffffffffdb456431af10 <|
  consChunk 288 0x800000000000100b990e73e07ffffffffffff29c257a873b8000000000001fe5d796196a <|
  consChunk 288 0x7ffffffffffff45fed3ea8947ffffffffffff29d51bc460580000000000014d71d8044b8 <|
  consChunk 288 0x7ffffffffffffb200840c1b78000000000000aed06e7cd2c80000000000000accd2f4407 <|
  consChunk 288 0x800000000000008a7449f83e8000000000000b9db51f11e77ffffffffffff434918113c4 <|
  consChunk 288 0x7ffffffffffff4c6c2c5b7117ffffffffffffcc653f989147ffffffffffffb6ee29be67a <|
  consChunk 288 0x8000000a0fdf47e3e7f242e080000004e7d6f1eafa608c9f80000000000001e96763268d <|
  consChunk 288 0x800000015a80b8bd781a406e80000001d3d189adc1aa48ee80000004fad803b49e0d7b9a <|
  consChunk 288 0x800000001641fb60c68bfc98800000005f6694b3a3bd37d680000001125c83e3454bb23f <|
  consChunk 288 0x8000000011ca9a219076429d8000000037f92897782af87c800000005f697a90eb1bbf88 <|
  consChunk 288 0x8000000008e18cc46110ba1f800000001708339ce0a5c9a5800000000960310e3df14923 <|
  consChunk 288 0x800000000a04626a7b076fdc800000000020f88a961925e18000000008d58798c66c9b59 <|
  consChunk 288 0x8000000006150218849bd42480000000058c37cf17aeb3e280000000013d3eb3ee3adc3b <|
  consChunk 288 0x8000000000a10cc8cfdf3dec8000000002fb570b9bd8b8df8000000000227d5f5cff4793 <|
  consChunk 288 0x80000000000004fe895f9f198000000000242e553dfd09448000000004affa6d97a99c7d <|
  0x80000000001a3a8e4356971d80000000001a47d4f2fc1bd78000000000000001cecd6ea0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3214` pass. -/
theorem node3214_first : firstCheck 3214 node3214 = true := by
  cega

/-- The fields `13` to `24` of the node `3214` pass. -/
theorem node3214_second : fieldsCheck 13 12 3214 node3214 = true := by
  cega

/-- The stored value of the node `3215`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3215 : ℕ :=
  consChunk 288 0x8000000000009071d35ee8b9800000000000a21811d10a0c7fffffffffffa2e5750dadda <|
  consChunk 288 0x80000000000044fb189cf7e97fffffffffffbe986609074d7fffffffffffaba21a1f392e <|
  consChunk 288 0x7fffffffffffd942a86f8c3b800000000000119463c31f9e7fffffffffffde6dc5b602ca <|
  consChunk 288 0x8000000000000ed97f4ac8757ffffffffffff40474e7b0e28000000000001da466fcf0b5 <|
  consChunk 288 0x7ffffffffffff539163d37917ffffffffffff39cd725b9498000000000001358fcb568ad <|
  consChunk 288 0x7ffffffffffffb9ca5f1a28080000000000009d5d60d40778000000000000095ad9f5705 <|
  consChunk 288 0x80000000000000a8f1591dcf8000000000000ae33022cf777ffffffffffff4ede21fd3d7 <|
  consChunk 288 0x7ffffffffffff58a38b5a0147ffffffffffffcf908073dbb7ffffffffffffbfce64cd938 <|
  consChunk 288 0x8000000991c6e1ed6558eb6a80000004bbef6677220dea9580000000000001ecd07ace2a <|
  consChunk 288 0x80000001483a3d11b760bc0f80000001bd63c0ffe374d15780000004be543ccecfff4b87 <|
  consChunk 288 0x8000000015084ba2f727b0dc800000005a85fba694236c128000000106259c71626ec5a0 <|
  consChunk 288 0x8000000010be6579f34ad54a8000000035c11d7c5327e778800000005a7aa1edecc11ae0 <|
  consChunk 288 0x800000000871f02070ff81b38000000016098ad72292f7ec8000000008cf4c0b6c862572 <|
  consChunk 288 0x800000000974e50a9f6d378a80000000001fa0b926b4934380000000087cdc4dfe76c5fa <|
  consChunk 288 0x8000000005d75e03aec114c28000000005563c376dc2fdbd80000000012416dbecfda2db <|
  consChunk 288 0x80000000009d9756eaf2a2b58000000002d0170d08f452be8000000000223242b007ba2b <|
  consChunk 288 0x80000000000004ddd16f15f5800000000025d5c37b659fff8000000004780086898fd5c3 <|
  0x80000000001983c5863d343a8000000000198de58e87e2f68000000000000001c792a190

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3215` pass. -/
theorem node3215_first : firstCheck 3215 node3215 = true := by
  cega

/-- The fields `13` to `24` of the node `3215` pass. -/
theorem node3215_second : fieldsCheck 13 12 3215 node3215 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
