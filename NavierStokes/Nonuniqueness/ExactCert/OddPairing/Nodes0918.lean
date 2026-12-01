/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0906
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7344` to `7351` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7344` to `7351`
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

* `node7344` to `node7351`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7344_first`, `_second` to `node7351_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7344`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7344 : ℕ :=
  consChunk 288 0x7ffffffffffff343d914dfa77fffffffffffe0f0d8554ff080000000000025d17ea86289 <|
  consChunk 288 0x7ffffffffffff7d964765715800000000000075620bdfa328000000000000551d957a7df <|
  consChunk 288 0x80000000000002a289c36d517ffffffffffffee28bfed10880000000000002bc4e4beffa <|
  consChunk 288 0x8000000000000061f29d439c80000000000001ee68511f627ffffffffffffb93dfbb4d0c <|
  consChunk 288 0x80000000000001bd55cdd12f800000000000012087481d657fffffffffffff11f3b9c8c8 <|
  consChunk 288 0x800000000000005a4afe11287ffffffffffffe2eef06e35980000000000000f06eadec11 <|
  consChunk 288 0x7fffffffffffffd4cb948f6f800000000000002fa72d92ae800000000000017d59fab06e <|
  consChunk 288 0x800000000000018aeee369ab7fffffffffffff3890a992e4800000000000006f35607c38 <|
  consChunk 288 0x800000042dad66856b1676818000000337ad8cd8645fd0567fffffffffffff9ecad4287b <|
  consChunk 288 0x800000008eadb646ccd5ca3d80000000b7da759b113cb1f280000001d13f2d9b406ca327 <|
  consChunk 288 0x8000000005f736fe501e4131800000002c402ec415997d9e80000000620e5969f1b44148 <|
  consChunk 288 0x8000000008c57537edeb6f0b8000000017177dde9bf8fe6a80000000220ede90c0d2e363 <|
  consChunk 288 0x80000000031fa80e63ce3f668000000006691693bdce8cf580000000027d5b4c58e56c63 <|
  consChunk 288 0x80000000043a6e2ea56486d980000000002a8336b02f35858000000005a0515b28f9107c <|
  consChunk 288 0x80000000016ef1d547e639618000000001abc4e3952c814980000000007b134710d4aec9 <|
  consChunk 288 0x800000000020699524de04a580000000026925132ceea63f800000000015f6420ffdc892 <|
  consChunk 288 0x800000000000003f6656666a80000000000e4602940a3baa800000000124f95bc90564eb <|
  0x80000000000dc384f09316fa80000000000dda31202af1a6800000000000000043e2ba2f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7344` pass. -/
theorem node7344_first : firstCheck 7344 node7344 = true := by
  cega

/-- The fields `13` to `24` of the node `7344` pass. -/
theorem node7344_second : fieldsCheck 13 12 7344 node7344 = true := by
  cega

/-- The stored value of the node `7345`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7345 : ℕ :=
  consChunk 288 0x7ffffffffffff35905a6d2127fffffffffffe16fed93093c800000000000255687cc945d <|
  consChunk 288 0x7ffffffffffff7efe758a78680000000000007366bcee2cf800000000000054c761b348b <|
  consChunk 288 0x8000000000000292cb971d2e7ffffffffffffee75e50fb2280000000000002c2775de4cc <|
  consChunk 288 0x800000000000005a76d12c2a80000000000001f471f68d087ffffffffffffba48bcb8cb5 <|
  consChunk 288 0x80000000000001b10415380b800000000000011fb79539ad7fffffffffffff1b32a14cb0 <|
  consChunk 288 0x80000000000000641cd5d98b7ffffffffffffe33677af39880000000000000ed4fa915c7 <|
  consChunk 288 0x7fffffffffffffdcffc7e22a800000000000002c210f9538800000000000017b16056f70 <|
  consChunk 288 0x8000000000000187d45f36777fffffffffffff3c4e5af5e880000000000000660b65ae77 <|
  consChunk 288 0x800000042710f6737078ceec8000000336efab93044ee3b37fffffffffffffa8b38127c1 <|
  consChunk 288 0x800000008dd0cdd19e08b67080000000b770f0ddb5f281fd80000001d08192f7540639d6 <|
  consChunk 288 0x8000000005ec539cef3e79d2800000002c30d3217bb4ca0b8000000061f6282810bd1d1b <|
  consChunk 288 0x8000000008c82d9ff7e4a09c80000000171789147e0fde568000000021cca4eb8538fa3e <|
  consChunk 288 0x80000000031e6eff168c994e8000000006566777116037af8000000002799c22d79726c5 <|
  consChunk 288 0x80000000043c74d869e8361380000000002a5b525e0ac3b980000000059b8e34e82784db <|
  consChunk 288 0x800000000169e82a43fb24108000000001ac25ddc7d1b7ba80000000007c1edbc375ac5e <|
  consChunk 288 0x800000000020200b599f147c8000000002643474d9f6775c800000000015e4bfb32b93db <|
  consChunk 288 0x800000000000003df0f10edf80000000000d6e080d8e4bce800000000128413651a3a2ac <|
  0x80000000000dacf9d81fec0080000000000dc37d95ac679a800000000000000042fd1d5e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7345` pass. -/
theorem node7345_first : firstCheck 7345 node7345 = true := by
  cega

/-- The fields `13` to `24` of the node `7345` pass. -/
theorem node7345_second : fieldsCheck 13 12 7345 node7345 = true := by
  cega

/-- The stored value of the node `7346`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7346 : ℕ :=
  consChunk 288 0x7ffffffffffff36c5dc949a87fffffffffffe1e9abce839180000000000024defdc5eb69 <|
  consChunk 288 0x7ffffffffffff805789c00468000000000000718829511028000000000000548433477b2 <|
  consChunk 288 0x80000000000002842452bfcc7ffffffffffffeebb16bfaa780000000000002c8f14ac85a <|
  consChunk 288 0x8000000000000052dad824a080000000000001fa6e1064797ffffffffffffbb4d2450bdd <|
  consChunk 288 0x80000000000001a503938637800000000000011f0646999a7fffffffffffff23aa4733a8 <|
  consChunk 288 0x800000000000006d91b245437ffffffffffffe37d9d7354680000000000000e9ffd57465 <|
  consChunk 288 0x7fffffffffffffe4df209b4480000000000000282b4cc4cf8000000000000178da862298 <|
  consChunk 288 0x80000000000001847ae7272c7fffffffffffff405259b46d800000000000005d4a5e50f5 <|
  consChunk 288 0x80000004208e87a86b1ea37c8000000336449aee7412cd3d7fffffffffffffb233b44b62 <|
  consChunk 288 0x800000008cf64798261b0cb480000000b7094f7f4396e35080000001cfc680ffbbf54f30 <|
  consChunk 288 0x8000000005e1a63cf26161b6800000002c2297b74207d23e8000000061dda93c9aa2f50b <|
  consChunk 288 0x8000000008cb600e97a703e9800000001716e4c0ad068ad680000000218b114a54050eef <|
  consChunk 288 0x80000000031d45f7c628b0a0800000000644001119bfe64280000000027608d56dbb6a1a <|
  consChunk 288 0x80000000043e771584794b1680000000002a33ba7278d5f1800000000596680e2d2099cd <|
  consChunk 288 0x8000000001651804aba46bd88000000001ac88a453ee47e780000000007d489dbc673ed3 <|
  consChunk 288 0x80000000001fd2cbb989ecfe80000000025f13a127a6dda8800000000015e4ee4abfb410 <|
  consChunk 288 0x800000000000003c8532b5d180000000000ca26d5f96215480000000012b84041e1b6b16 <|
  0x80000000000d9674ad54feb180000000000daccf7f84c982800000000000000042459ce0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7346` pass. -/
theorem node7346_first : firstCheck 7346 node7346 = true := by
  cega

/-- The fields `13` to `24` of the node `7346` pass. -/
theorem node7346_second : fieldsCheck 13 12 7346 node7346 = true := by
  cega

/-- The stored value of the node `7347`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7347 : ℕ :=
  consChunk 288 0x7ffffffffffff37e009c86427fffffffffffe25e5540602e800000000000246ab8a47c4c <|
  consChunk 288 0x7ffffffffffff81a25ecbeb380000000000006fc4bef512480000000000005452ac065ba <|
  consChunk 288 0x80000000000002768553ba627ffffffffffffeef8cfac89880000000000002cfb1503e04 <|
  consChunk 288 0x800000000000004b246ea1768000000000000200577453257ffffffffffffbc4b749035f <|
  consChunk 288 0x8000000000000199538386c5800000000000011e70de4c3a7fffffffffffff2b63f93788 <|
  consChunk 288 0x8000000000000076a857c1a87ffffffffffffe3c47c8363280000000000000e6826841ab <|
  consChunk 288 0x7fffffffffffffec6a4313be8000000000000023cee5b66e8000000000000176a6d61123 <|
  consChunk 288 0x8000000000000180e390bd6c7fffffffffffff449695ad3b8000000000000054f200633b <|
  consChunk 288 0x800000041a263053552daee88000000335ac366a091783c97fffffffffffffbb4b07cd04 <|
  consChunk 288 0x800000008c1e299af3dbbaab80000000b6a39db1e1a8cc5f80000001cf0e21b1ebce9f98 <|
  consChunk 288 0x8000000005d72f01228844e1800000002c157bcb2653fae28000000061c4debd044c2b67 <|
  consChunk 288 0x8000000008cf09f0a3af34908000000017158e4e7b83468180000000214a295571dcac9d <|
  consChunk 288 0x80000000031c2d139ecbbedd800000000631e31e9a4e7487800000000272a1c303639cfa <|
  consChunk 288 0x8000000004407264ae1157af80000000002a0c0666fb9b1e800000000590e0680b3c0423 <|
  consChunk 288 0x80000000016081ca2a2aa1be8000000001aced2622a5dbfc80000000007e904cd61ac92c <|
  consChunk 288 0x80000000001f8162d2c16f1d800000000259c5498eca92b0800000000015f6a2b24e4015 <|
  consChunk 288 0x800000000000003b22d4321380000000000be3c8c73125af80000000012ebf36dc1657b8 <|
  0x80000000000d7ff64f9a97b380000000000d9627c653dd78800000000000000041978794

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7347` pass. -/
theorem node7347_first : firstCheck 7347 node7347 = true := by
  cega

/-- The fields `13` to `24` of the node `7347` pass. -/
theorem node7347_second : fieldsCheck 13 12 7347 node7347 = true := by
  cega

/-- The stored value of the node `7348`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7348 : ℕ :=
  consChunk 288 0x7ffffffffffff38e0c2351037fffffffffffe2ce29b1c99b80000000000023f991f7059e <|
  consChunk 288 0x7ffffffffffff82dfc9d937780000000000006e1af916a988000000000000543179d71f8 <|
  consChunk 288 0x8000000000000269e05839147ffffffffffffef2f86a270480000000000002d6ad13e082 <|
  consChunk 288 0x80000000000000435919bb428000000000000206293ccedc7ffffffffffffbd43ef9baba <|
  consChunk 288 0x800000000000018df2fd20d0800000000000011df4ffda1d7fffffffffffff3268e12c3a <|
  consChunk 288 0x800000000000007f5fbfebe27ffffffffffffe40b2d84a1180000000000000e2da738ccd <|
  consChunk 288 0x7ffffffffffffff3a2075e0f800000000000001f14a1177680000000000001747a58b9fb <|
  consChunk 288 0x800000000000017d0fa769777fffffffffffff491539b14c800000000000004d01cedfd7 <|
  consChunk 288 0x8000000413d80cd1cca4eeda8000000335266017d4e1f8b87fffffffffffffc3f95c0353 <|
  consChunk 288 0x800000008b487c7d572e5ede80000000b63fec0e376ea91980000001ce58a52c0d50705f <|
  consChunk 288 0x8000000005ccee482290e48f800000002c09802d97fe07fb8000000061abccdeba51cc8a <|
  consChunk 288 0x8000000008d32910c19d5f7180000000171383ff6dffbfd7800000002109f3c831a99e18 <|
  consChunk 288 0x80000000031b246ba9e0601e8000000006201394a612ba4180000000026f676d78d7e85b <|
  consChunk 288 0x80000000044264602f5d944c800000000029e3cba69469de80000000058af929a0846543 <|
  consChunk 288 0x80000000015c25f13c2ebdb48000000001ad535520a7a29f80000000007ff59baee41f53 <|
  consChunk 288 0x80000000001f2b6a3103e3088000000002544c4d5cc1307a800000000016199ef68a16ce <|
  consChunk 288 0x8000000000000039c99091cc80000000000b3298b4566b52800000000131f0419100f0b1 <|
  0x80000000000d697f97ef350780000000000d7f874bf9fe24800000000000000040ea367f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7348` pass. -/
theorem node7348_first : firstCheck 7348 node7348 = true := by
  cega

/-- The fields `13` to `24` of the node `7348` pass. -/
theorem node7348_second : fieldsCheck 13 12 7348 node7348 = true := by
  cega

/-- The stored value of the node `7349`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7349 : ℕ :=
  consChunk 288 0x7ffffffffffff39c9cba88287fffffffffffe33965fe1a44800000000000238b654a6c90 <|
  consChunk 288 0x7ffffffffffff84109373f7780000000000006c8967681ba8000000000000541f5e76185 <|
  consChunk 288 0x800000000000025e27dc8eab7ffffffffffffef5fac6518b80000000000002dddb0449f8 <|
  consChunk 288 0x800000000000003b7dfd934d800000000000020bdf08bc467ffffffffffffbe36d26415a <|
  consChunk 288 0x8000000000000182e127a277800000000000011d906d013b7fffffffffffff38c1c9e2d1 <|
  consChunk 288 0x8000000000000087b73bb5ff7ffffffffffffe451c56d9b980000000000000df0afd6498 <|
  consChunk 288 0x7ffffffffffffffa87618bb0800000000000001a04e8ecec80000000000001725479d812 <|
  consChunk 288 0x800000000000017900b0b5517fffffffffffff4dc898054f8000000000000045792ddcec <|
  consChunk 288 0x800000040da446d5c9c4c3c78000000334b306e3bf322c9f7fffffffffffffcc3ee338b3 <|
  consChunk 288 0x800000008a754d1e402c1f3580000000b5de510c385a562380000001cda64501361d82a2 <|
  consChunk 288 0x8000000005c2e4bb7d940e79800000002bfea7b4c88836848000000061927b4fe5a9f4fa <|
  consChunk 288 0x8000000008d7bbbc81220d59800000001710c56f1e4e3a298000000020ca78e1276d71e8 <|
  consChunk 288 0x80000000031a2c19ca64fbc580000000060e94b919fa35c780000000026c5a7a137017f4 <|
  consChunk 288 0x8000000004444ad1864a42ad800000000029baa2b98cd789800000000584b4be6fd4ac2e <|
  consChunk 288 0x8000000001580502d4d92a028000000001adbb28f6391f408000000000817831ba73a778 <|
  consChunk 288 0x80000000001ed08c127a695180000000024eabbd08989b018000000000164d946febe423 <|
  consChunk 288 0x80000000000000387925084b80000000000a8f4189014f2e80000000013514a09c409b8e <|
  0x80000000000d5311586865af80000000000d68eeeb1b7baf8000000000000000403db21b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7349` pass. -/
theorem node7349_first : firstCheck 7349 node7349 = true := by
  cega

/-- The fields `13` to `24` of the node `7349` pass. -/
theorem node7349_second : fieldsCheck 13 12 7349 node7349 = true := by
  cega

/-- The stored value of the node `7350`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7350 : ℕ :=
  consChunk 288 0x7ffffffffffff3a9ccad8ba47fffffffffffe3a043b0c8298000000000002320108d54f2 <|
  consChunk 288 0x7ffffffffffff853571f006980000000000006b0eb3b883c8000000000000541b359a7aa <|
  consChunk 288 0x80000000000002534f6565d77ffffffffffffef89a9f97a580000000000002e532a63073 <|
  consChunk 288 0x800000000000003397bc44858000000000000211752d84597ffffffffffffbf245068ad0 <|
  consChunk 288 0x80000000000001781d623f96800000000000011d4102f4947fffffffffffff3e76ef8dd5 <|
  consChunk 288 0x800000000000008fae8e29587ffffffffffffe4985450caa80000000000000db17126eb0 <|
  consChunk 288 0x80000000000000011b4e2b6b8000000000000014a7aea571800000000000017034abcca7 <|
  consChunk 288 0x8000000000000174b86ef74f7fffffffffffff52ab1ab90d800000000000003e5772fc18 <|
  consChunk 288 0x80000004078b189c8ba0c7b380000003345229b7a5d2278f7fffffffffffffd41c2a45fe <|
  consChunk 288 0x8000000089a4ad1b4dafedaa80000000b57ee913c151324080000001ccf7451e4203cbb9 <|
  consChunk 288 0x8000000005b9134c9033b76f800000002bf4f73df9ce9c9e800000006178f5c20fe7b792 <|
  consChunk 288 0x8000000008dcc0c83f9d42b680000000170d53d4cb7346da80000000208bc26c1d94f1a3 <|
  consChunk 288 0x800000000319443a7a31d1dd8000000005fd6a1f013762a08000000002697ba8cc974242 <|
  consChunk 288 0x80000000044623bb3de17c08800000000029902c9fd952a980000000057e16209e804ee3 <|
  consChunk 288 0x8000000001541f94c4fbbb708000000001ae24a0634a3ab180000000008317abc1939239 <|
  consChunk 288 0x80000000001e70872c736a6a800000000248e6d748ec02ef8000000000169225e15b1afb <|
  consChunk 288 0x80000000000000373150dc64800000000009fa0c8f08bf0180000000013829df9834c4b4 <|
  0x80000000000d3cac5afeea0380000000000d525f75ef316e80000000000000003f920273

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7350` pass. -/
theorem node7350_first : firstCheck 7350 node7350 = true := by
  cega

/-- The fields `13` to `24` of the node `7350` pass. -/
theorem node7350_second : fieldsCheck 13 12 7350 node7350 = true := by
  cega

/-- The stored value of the node `7351`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7351 : ℕ :=
  consChunk 288 0x7ffffffffffff3b5b40038747fffffffffffe402f8d882aa80000000000022b7743fafad <|
  consChunk 288 0x7ffffffffffff864f0673558800000000000069a9a4d2bcc80000000000005423f8210eb <|
  consChunk 288 0x80000000000002494ba6960e7ffffffffffffefaddfc0d7680000000000002ecacbc4750 <|
  consChunk 288 0x800000000000002baa64c3ca8000000000000216e8d036787ffffffffffffc00c91661fd <|
  consChunk 288 0x800000000000016da75a699f800000000000011d04b874f67fffffffffffff438fe59f98 <|
  consChunk 288 0x800000000000009745f958247ffffffffffffe4dee4c6b1780000000000000d701d00686 <|
  consChunk 288 0x80000000000000075ec66a56800000000000000f045bc3bf800000000000016e1a66af2b <|
  consChunk 288 0x800000000000017038e0f6a37fffffffffffff57b73b4eca80000000000000379bef17a4 <|
  consChunk 288 0x80000004018ccb89d4a8b560800000033403d6cdb643f1217fffffffffffffdb921b311c <|
  consChunk 288 0x8000000088d6b2218d2517b580000000b521d51f137ab12480000001cc4bf20961883b0b <|
  consChunk 288 0x8000000005af7b1ffdb2f9f8800000002bec7533d8b31fd080000000615f4b86c5685791 <|
  consChunk 288 0x8000000008e237709dd3565d80000000170931f3950c30bb80000000204ddb63b36bf967 <|
  consChunk 288 0x8000000003186cecec53e6868000000005ec9787ffed38a2800000000266cbc46433355e <|
  consChunk 288 0x800000000447ed56f1da4b3d800000000029641732686e1780000000057720cc5238b8fb <|
  consChunk 288 0x800000000150763e8d718c438000000001ae8fc0f3c2b258800000000084d39a6b7c1b99 <|
  consChunk 288 0x80000000001e0b31ae7123a180000000024300ffed50da1c800000000016e6e9407a81ec <|
  consChunk 288 0x8000000000000035f1d5574e80000000000973283ee2c79180000000013b2d9c352fcc4d <|
  0x80000000000d26516004152980000000000d3bd9b4b64cfe80000000000000003eeed079

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7351` pass. -/
theorem node7351_first : firstCheck 7351 node7351 = true := by
  cega

/-- The fields `13` to `24` of the node `7351` pass. -/
theorem node7351_second : fieldsCheck 13 12 7351 node7351 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
