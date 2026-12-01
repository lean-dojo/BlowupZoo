/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0414
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3408` to `3415` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3408` to `3415`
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

* `node3408` to `node3415`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3408_first`, `_second` to `node3415_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3408`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3408 : ℕ :=
  consChunk 288 0x80000000000008758c88ccc18000000000000f2b8293208c7ffffffffffff0623bd54e7b <|
  consChunk 288 0x8000000000000472129087697ffffffffffffc2f35f39a517ffffffffffffc452016955c <|
  consChunk 288 0x7ffffffffffffea26f4ad37c80000000000000f81bbcfc6c7ffffffffffffd684fb0f692 <|
  consChunk 288 0x80000000000000a264a435227ffffffffffffe4d2296c1c280000000000001b00e953f96 <|
  consChunk 288 0x7fffffffffffff9f25f157567fffffffffffff5f903ad7a380000000000000c76ba55227 <|
  consChunk 288 0x7fffffffffffff98fc923b8c80000000000000d62d380335800000000000002aedb2212e <|
  consChunk 288 0x7fffffffffffffff07dd76f780000000000000bb3365a58e7fffffffffffff81c6f14b72 <|
  consChunk 288 0x7fffffffffffffaf4660d8d97fffffffffffffc5561cea467fffffffffffffb841a359e4 <|
  consChunk 288 0x80000003de8716dbe155a9cd8000000491f0f40a560787cd8000000000000025d2606547 <|
  consChunk 288 0x8000000073fed7c91efc79cf80000000c3a9fcba058654e080000001e8368507b1bf45c4 <|
  consChunk 288 0x80000000055fe64f36c887388000000037754f1bb192f716800000006170ca499ee5f3c5 <|
  consChunk 288 0x800000000c555796fc9210e780000000120f6b52c7117ecf800000001d252553dddb0366 <|
  consChunk 288 0x8000000003d0c384e34409ff80000000063a282b6371d27580000000033dbfbf10bb76e9 <|
  consChunk 288 0x8000000003100ebde184ca7d8000000000116f95106095ea8000000003ddb3a11b7ddb00 <|
  consChunk 288 0x80000000025f3a8077ab04988000000002167661bbe1ec628000000000c4803a21ea9357 <|
  consChunk 288 0x80000000000ff30b6ba97dc180000000020192983d0a0b0980000000003c3da60402619f <|
  consChunk 288 0x800000000000000bb7d379da80000000000d273943e45d2c8000000000a335b5136e06ed <|
  0x80000000000bda6d6046e88580000000000be7fe66ec358880000000000000001a15cabf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3408` pass. -/
theorem node3408_first : firstCheck 3408 node3408 = true := by
  cega

/-- The fields `13` to `24` of the node `3408` pass. -/
theorem node3408_second : fieldsCheck 13 12 3408 node3408 = true := by
  cega

/-- The stored value of the node `3409`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3409 : ℕ :=
  consChunk 288 0x8000000000000878d400da4c8000000000000f1cb63c68ac7ffffffffffff06dfff24631 <|
  consChunk 288 0x800000000000046ef4eeb95b7ffffffffffffc31bbfa5fa37ffffffffffffc3e3f0f89ce <|
  consChunk 288 0x7ffffffffffffea05a636f9e80000000000000f8f9bd64357ffffffffffffd638a83f20b <|
  consChunk 288 0x80000000000000a45c8a84f37ffffffffffffe4dcff8ba5580000000000001ac1347429f <|
  consChunk 288 0x7fffffffffffff9eec1c05567fffffffffffff5f57396e6080000000000000cb16280854 <|
  consChunk 288 0x7fffffffffffff9ba98cef4180000000000000d3b7037dc5800000000000002b9d31c26d <|
  consChunk 288 0x80000000000000005d2c4c0d80000000000000bc51fb743b7fffffffffffff811a271843 <|
  consChunk 288 0x7fffffffffffffb142c43d867fffffffffffffc6c633beed7fffffffffffffb5c952c810 <|
  consChunk 288 0x80000003e37f19b8213342f68000000496f8963429c7bbe5800000000000002722c66d07 <|
  consChunk 288 0x8000000074bdad4d2e44ee3e80000000c552380f7ba9adb980000001ec1bf80c767b37e1 <|
  consChunk 288 0x80000000056d8b0d12c5158d8000000037f3a733abaa03e48000000061ffab0443997270 <|
  consChunk 288 0x800000000c66cf301f7b9cf880000000122067d7c9533aaa800000001d6912726b1b5bde <|
  consChunk 288 0x8000000003d7bdfec485d46e80000000064d1aa4c6399be18000000003462a7043c6792c <|
  consChunk 288 0x800000000310f0b750e007dd800000000011679ba8cd01018000000003e8044d7be6b4db <|
  consChunk 288 0x8000000002643b4e36e12fd1800000000217fac0415a833d8000000000c36e16f8e4f39b <|
  consChunk 288 0x80000000000ffd2a93e32a1280000000020a3bdbe5ddaca480000000003c46c97ee0c4ed <|
  consChunk 288 0x800000000000000b7e173ce680000000000d454e953100b78000000000a36658c0e89397 <|
  0x80000000000bdea178a970af80000000000bec10ff607a11800000000000000019cb5416

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3409` pass. -/
theorem node3409_first : firstCheck 3409 node3409 = true := by
  cega

/-- The fields `13` to `24` of the node `3409` pass. -/
theorem node3409_second : fieldsCheck 13 12 3409 node3409 = true := by
  cega

/-- The stored value of the node `3410`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3410 : ℕ :=
  consChunk 288 0x800000000000087c0ab30a028000000000000f0e164220347ffffffffffff079b5391f2a <|
  consChunk 288 0x800000000000046bd174c7bb7ffffffffffffc342957d52d7ffffffffffffc3766ab74fe <|
  consChunk 288 0x7ffffffffffffe9e3007f50d80000000000000f9d7139b3f7ffffffffffffd5edfb0f64f <|
  consChunk 288 0x80000000000000a6408dea317ffffffffffffe4e9739416e80000000000001a829ba99a7 <|
  consChunk 288 0x7fffffffffffff9e9264e6597fffffffffffff5f2098d2f580000000000000ceba46da04 <|
  consChunk 288 0x7fffffffffffff9e59ad6fd580000000000000d14ad69da1800000000000002c3f0f5a6e <|
  consChunk 288 0x8000000000000001a5e3a6ef80000000000000bd4ab127487fffffffffffff8070d2e0a2 <|
  consChunk 288 0x7fffffffffffffb324b1f2387fffffffffffffc8479e49717fffffffffffffb347d6be2c <|
  consChunk 288 0x80000003e879bda3908e3600800000049bfe9c991c0ec36d80000000000000285e7ee685 <|
  consChunk 288 0x80000000757d81f15c61e01180000000c6fd251cee17d0aa80000001f00530944067cf2a <|
  consChunk 288 0x80000000057b4883430b4d0580000000387272f2ea0b1a3380000000628e36caee21f38d <|
  consChunk 288 0x800000000c77ec1fcaa235488000000012319419bd577b87800000001dada858a363dfa4 <|
  consChunk 288 0x8000000003debaef655be0f38000000006603d0050802ecd80000000034e918fbdd19b98 <|
  consChunk 288 0x800000000311e62b2c0c6d3e8000000000116380a80411bf8000000003f284ee80bb7930 <|
  consChunk 288 0x80000000026904ca6f74c4078000000002197cbc6f29a1148000000000c2585cf1eb401c <|
  consChunk 288 0x80000000001002f649804b9680000000021306634617cb0180000000003c5176f770d13c <|
  consChunk 288 0x800000000000000b458c13e080000000000d6473b3def1188000000000a3b3f1b5269fa7 <|
  0x80000000000be2ce6ffcf03280000000000bf01cc4e23c558000000000000000198c5a5c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3410` pass. -/
theorem node3410_first : firstCheck 3410 node3410 = true := by
  cega

/-- The fields `13` to `24` of the node `3410` pass. -/
theorem node3410_second : fieldsCheck 13 12 3410 node3410 = true := by
  cega

/-- The stored value of the node `3411`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3411 : ℕ :=
  consChunk 288 0x800000000000087f2fafae228000000000000effa0cd37677ffffffffffff0855cd91e42 <|
  consChunk 288 0x8000000000000468a7e02c107ffffffffffffc367f2cbc307ffffffffffffc3097fa085e <|
  consChunk 288 0x7ffffffffffffe9bf1874b0280000000000000fab35105797ffffffffffffd5a4fcd75aa <|
  consChunk 288 0x80000000000000a8107238707ffffffffffffe4f77f31e0d80000000000001a451fa6fb1 <|
  consChunk 288 0x7fffffffffffff9e19cc9f987fffffffffffff5eec49b8f180000000000000d256b8ef1f <|
  consChunk 288 0x7fffffffffffffa10bd794a080000000000000cee92ce7a7800000000000002cd349fd3f <|
  consChunk 288 0x8000000000000002e159f2c880000000000000be1dbca8bb7fffffffffffff7fcb03a10a <|
  consChunk 288 0x7fffffffffffffb4ebcc679b7fffffffffffffc9d9419ad67fffffffffffffb0becd6881 <|
  consChunk 288 0x80000003ed76ce6bede0e57380000004a102dcd98f3a08f6800000000000002985153e1a <|
  consChunk 288 0x80000000763e50d7527af65a80000000c8aabc4ef2b4512f80000001f3f213d25f306877 <|
  consChunk 288 0x8000000005891e1ff485917a8000000038f1ab19eee2c0a580000000631c67b08eeb4fa7 <|
  consChunk 288 0x800000000c88acdd691553aa800000001242f1b03e74760c800000001df2e660f4b4cbff <|
  consChunk 288 0x8000000003e5ba40e3c42b818000000006738daba88fc67f800000000356f37acefce858 <|
  consChunk 288 0x800000000312f056ce96cd16800000000011630922ead8fe8000000003fd3572eeebdc28 <|
  consChunk 288 0x80000000026d94986b3a5d8a80000000021afc50c22263208000000000c1407cc75d2f37 <|
  consChunk 288 0x80000000001004c098d3e62680000000021bf19b00ad535580000000003c5ddb27ebb3f0 <|
  consChunk 288 0x800000000000000b0e2affc280000000000d843f092c996c8000000000a41e917e51de92 <|
  0x80000000000be6f42ac76f9b80000000000bf4219b4b68918000000000000000194dd4ce

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3411` pass. -/
theorem node3411_first : firstCheck 3411 node3411 = true := by
  cega

/-- The fields `13` to `24` of the node `3411` pass. -/
theorem node3411_second : fieldsCheck 13 12 3411 node3411 = true := by
  cega

/-- The stored value of the node `3412`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3412 : ℕ :=
  consChunk 288 0x80000000000008824256f9328000000000000ef154592a867ffffffffffff090f7b55ce5 <|
  consChunk 288 0x8000000000000465782a5e437ffffffffffffc38be57a5097ffffffffffffc29d3c1a25f <|
  consChunk 288 0x7ffffffffffffe999ffc9f7380000000000000fb8e1c33a77ffffffffffffd55db34833a <|
  consChunk 288 0x80000000000000a9cc180d387ffffffffffffe50719b44d680000000000001a08c3889a2 <|
  consChunk 288 0x7fffffffffffff9d834062c37fffffffffffff5eba3d027180000000000000d5ea5c1858 <|
  consChunk 288 0x7fffffffffffffa3bee16a7580000000000000cc9288adef800000000000002d59dbe0c0 <|
  consChunk 288 0x80000000000000040ef8f2be80000000000000becb75d1f27fffffffffffff7f28c84ffb <|
  consChunk 288 0x7fffffffffffffb697c3a4237fffffffffffffcb7a076eb87fffffffffffffae2fc5ffad <|
  consChunk 288 0x80000003f2762a0b2170132a80000004a6053f2804c8fd24800000000000002a961c318a <|
  consChunk 288 0x80000000770018f03ccf1d7d80000000ca5afabfbf6bd27580000001f7e2914ee8120aba <|
  consChunk 288 0x8000000005970b9607c9a5608000000039714aafa06bcd518000000063aa3baa711ae347 <|
  consChunk 288 0x800000000c9910d7f03a30bb800000001254833bc9baa5f4800000001e38cd453ecb4c37 <|
  consChunk 288 0x8000000003ecbbdbb4e6d1d38000000006870b6f9d0ad92e80000000035f4ec71c68dcbe <|
  consChunk 288 0x8000000003141092e2a62b1880000000001165f7b0d7e0be8000000004081607d132dbe2 <|
  consChunk 288 0x800000000271e8b2a7b994b780000000021c79759b1d076b8000000000c027fba791117e <|
  consChunk 288 0x80000000001002e454c6eee7800000000224fce37836de4d80000000003c6c19a47f00aa <|
  consChunk 288 0x800000000000000ad7ed2f6c80000000000da43dc788f4a98000000000a4a647043279da <|
  0x80000000000beb12aa0c796080000000000bf81f82f37c908000000000000000190fc369

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3412` pass. -/
theorem node3412_first : firstCheck 3412 node3412 = true := by
  cega

/-- The fields `13` to `24` of the node `3412` pass. -/
theorem node3412_second : fieldsCheck 13 12 3412 node3412 = true := by
  cega

/-- The stored value of the node `3413`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3413 : ℕ :=
  consChunk 288 0x8000000000000885426f54208000000000000ee32fcbed8f7ffffffffffff09c864f7487 <|
  consChunk 288 0x80000000000004624298c81c7ffffffffffffc3ae7635fd27ffffffffffffc231a6bbe4c <|
  consChunk 288 0x7ffffffffffffe973c43014d80000000000000fc6735db437ffffffffffffd5181f92cde <|
  consChunk 288 0x80000000000000ab7381c1717ffffffffffffe518378c0c9800000000000019cd8d818f4 <|
  consChunk 288 0x7fffffffffffff9ccf93579e7fffffffffffff5e8a63265d80000000000000d9743c05c4 <|
  consChunk 288 0x7fffffffffffffa6718f9e9780000000000000ca4776e6b1800000000000002dd2b84600 <|
  consChunk 288 0x80000000000000052e3f78f880000000000000bf545a311f7fffffffffffff7e8a2f0f8c <|
  consChunk 288 0x7fffffffffffffb828530eaa7fffffffffffffcd28e08c487fffffffffffffab9c3d35f1 <|
  consChunk 288 0x80000003f777be27de194d0380000004ab05bb66d526124d800000000000002b912c61c5 <|
  consChunk 288 0x8000000077c2dcb0f015a1f780000000cc0de1f6aa34e0b080000001fbd6a1d52c64c9e3 <|
  consChunk 288 0x8000000005a510d65b3672b88000000039f14ed2be3cdddc800000006437b431764c88a8 <|
  consChunk 288 0x800000000ca9185e2f31d2528000000012664c4d4d0600d6800000001e7f5f060a0def0a <|
  consChunk 288 0x8000000003f3bfa73596e86c80000000069ab5673fd2ddb4800000000367a240642ba709 <|
  consChunk 288 0x800000000315484ea073b8b78000000000116c0be6de3f9280000000041327173179ef29 <|
  consChunk 288 0x800000000275ff68876cb9e680000000021df421c8512c738000000000bf106e574f18af <|
  consChunk 288 0x80000000000ffdc4ffef307680000000022e278f05fce61480000000003c7c4d364d9933 <|
  consChunk 288 0x800000000000000aa2cbfe5d80000000000dc3f559c4ef0b8000000000a54b1fe109e9ec <|
  0x80000000000bef2a09c1cc0480000000000bfc1697244a79800000000000000018d22622

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3413` pass. -/
theorem node3413_first : firstCheck 3413 node3413 = true := by
  cega

/-- The fields `13` to `24` of the node `3413` pass. -/
theorem node3413_second : fieldsCheck 13 12 3413 node3413 = true := by
  cega

/-- The stored value of the node `3414`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3414 : ℕ :=
  consChunk 288 0x8000000000000888302605188000000000000ed5327768bd7ffffffffffff0a808c6fe1a <|
  consChunk 288 0x800000000000045f07bc25887ffffffffffffc3cfa87288c7ffffffffffffc1c6c04c82e <|
  consChunk 288 0x7ffffffffffffe94c6f66a1280000000000000fd3e789c4d7ffffffffffffd4d43e77496 <|
  consChunk 288 0x80000000000000ad06d25efc7ffffffffffffe52aca5f3aa8000000000000199386c9975 <|
  consChunk 288 0x7fffffffffffff9bff7eec177fffffffffffff5e5caba22b80000000000000dcf3915d40 <|
  consChunk 288 0x7fffffffffffffa92296ed0e80000000000000c8088f0f17800000000000002e3dcc4118 <|
  consChunk 288 0x80000000000000063ec09e6780000000000000bfb90c01dd7fffffffffffff7def447731 <|
  consChunk 288 0x7fffffffffffffb99d40be007fffffffffffffcee4c49ec57fffffffffffffa9059c65d4 <|
  consChunk 288 0x80000003fc7b8215aa68b53480000004b00452c50e70afbe800000000000002c75e4ed5f <|
  consChunk 288 0x800000007886a0fe1873dd8880000000cdc376a24d68636480000001ffce444092d6c113 <|
  consChunk 288 0x8000000005b32dfa492465d9800000003a71b60ca471ce968000000064c4d51da43b65fa <|
  consChunk 288 0x800000000cb8c45c832046fb8000000012785116a87a20b7800000001ec69e877b224b91 <|
  consChunk 288 0x8000000003fac58ad5c8dfe78000000006ae8add6c42e0f280000000036fecd99b95252c <|
  consChunk 288 0x80000000031699041dcbd59380000000001175023b86f8e180000000041e693abbbc2176 <|
  consChunk 288 0x800000000279d751c8d2429780000000021f6c4b627595248000000000bdfb7005f02736 <|
  consChunk 288 0x80000000000ff5cf3c321f2080000000023770dc65ad704980000000003c8e88d54c5ec1 <|
  consChunk 288 0x800000000000000a6ec0f37180000000000de2e58ed0b67c8000000000a60d28dfb2938c <|
  0x80000000000bf33a717cb36f80000000000c0006fec761ed80000000000000001894fce4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3414` pass. -/
theorem node3414_first : firstCheck 3414 node3414 = true := by
  cega

/-- The fields `13` to `24` of the node `3414` pass. -/
theorem node3414_second : fieldsCheck 13 12 3414 node3414 = true := by
  cega

/-- The stored value of the node `3415`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3415 : ℕ :=
  consChunk 288 0x800000000000088b0bfa1a518000000000000ec75c0453597ffffffffffff0b37eede7fb <|
  consChunk 288 0x800000000000045bc85f8c057ffffffffffffc3ef7b86c3e7ffffffffffffc15c84f4840 <|
  consChunk 288 0x7ffffffffffffe924081e36080000000000000fe13d3aa0d7ffffffffffffd492093a311 <|
  consChunk 288 0x80000000000000ae8646d5897ffffffffffffe53ec1ae7278000000000000195abad10a4 <|
  consChunk 288 0x7fffffffffffff9b13a9d6f47fffffffffffff5e31049aa680000000000000e067b8f856 <|
  consChunk 288 0x7fffffffffffffabd0a2502880000000000000c5d66f22b9800000000000002e9b0225cc <|
  consChunk 288 0x80000000000000074020b3a480000000000000bffa4c7a5b7fffffffffffff7d58131f03 <|
  consChunk 288 0x7fffffffffffffbaf65e649d7fffffffffffffd0acafbadc7fffffffffffffa66d3b8975 <|
  consChunk 288 0x8000000401816ea0227a0f0780000004b501073be262dbbc800000000000002d43edeb5e <|
  consChunk 288 0x80000000794b6b8b3bd5bbd480000000cf7bbe9100c7269f8000000203c978d5aeeb3a09 <|
  consChunk 288 0x8000000005c16323dba252c9800000003af27f49c0a09e0a800000006551a2facd098b1c <|
  consChunk 288 0x800000000cc815fe54a2715a80000000128a95f55044b3f1800000001f0e8ef85d6ab283 <|
  consChunk 288 0x800000000401cd6f9f9ddad38000000006c28b17b0b3074c8000000003782d94a83b311f <|
  consChunk 288 0x80000000031804282caf48648000000000118094763b901c800000000429dd24dc50b712 <|
  consChunk 288 0x80000000027d6f3afafa5b1e800000000220e1e8ce6f94f08000000000bcea969965ae4b <|
  consChunk 288 0x80000000000feb7966354e9f800000000240d7ee24dbb06180000000003ca2d91160f014 <|
  consChunk 288 0x800000000000000a3bc5bfab80000000000e008b4d284ab18000000000a6ec6dd61b544b <|
  0x80000000000bf7440b99414e80000000000c03f0e38d552c800000000000000018584793

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3415` pass. -/
theorem node3415_first : firstCheck 3415 node3415 = true := by
  cega

/-- The fields `13` to `24` of the node `3415` pass. -/
theorem node3415_second : fieldsCheck 13 12 3415 node3415 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
