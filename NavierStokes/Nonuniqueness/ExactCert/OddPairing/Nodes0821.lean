/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0809
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6568` to `6575` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6568` to `6575`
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

* `node6568` to `node6575`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6568_first`, `_second` to `node6575_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6568`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6568 : ℕ :=
  consChunk 288 0x7ffffffffffffff3ac19b0857fffffffffffffe8deec820280000000000000046396a703 <|
  consChunk 288 0x7ffffffffffffff94ae971cd80000000000000071c954382800000000000000a6f4c9399 <|
  consChunk 288 0x8000000000000004083fceb17ffffffffffffffdd452392380000000000000042ce5dabe <|
  consChunk 288 0x7ffffffffffffffefb965a4480000000000000026dc230c77ffffffffffffffd58e44bdc <|
  consChunk 288 0x8000000000000001a5271dfa800000000000000127a865897ffffffffffffffe8bb70dfc <|
  consChunk 288 0x80000000000000007335a01c7ffffffffffffffecff181817fffffffffffffffce91b52c <|
  consChunk 288 0x80000000000000003d2091de7fffffffffffffff0916e28e8000000000000000d888597a <|
  consChunk 288 0x8000000000000000b6c7891480000000000000001f28625b8000000000000000d75b771b <|
  consChunk 288 0x80000000002a8b4acabb6f60800000000002cda09b2d6a3a7ffffffffffffffffb15d35b <|
  consChunk 288 0x800000000003e1a15c2bac5e8000000000081b200ebb6d1480000000000affa10dd99719 <|
  consChunk 288 0x80000000000059f21df50e8d8000000000015a4fbe66e467800000000003466803f3c304 <|
  consChunk 288 0x8000000000006c210c7ed28b8000000000008c002ca92d4a8000000000012f37cc122d7d <|
  consChunk 288 0x80000000000019bee4ed9d078000000000002b03c66d6fa8800000000000144d041998f3 <|
  consChunk 288 0x8000000000001c020661776380000000000000b42369506a8000000000003132fcb9ff50 <|
  consChunk 288 0x80000000000010f2c4d023b28000000000000dc629114559800000000000044d64c3e6f3 <|
  consChunk 288 0x800000000000004f26c698c68000000000000e1ec6eeaf9980000000000000ffdf3218f6 <|
  consChunk 288 0x80000000000000004281369b800000000000000464ba61e8800000000000096fedced834 <|
  0x8000000000007684726c2ec3800000000000190e32088d7780000000000000002990af31

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6568` pass. -/
theorem node6568_first : firstCheck 6568 node6568 = true := by
  cega

/-- The fields `13` to `24` of the node `6568` pass. -/
theorem node6568_second : fieldsCheck 13 12 6568 node6568 = true := by
  cega

/-- The stored value of the node `6569`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6569 : ℕ :=
  consChunk 288 0x7ffffffffffffff3808e60757fffffffffffffe88c39679b8000000000000004745d2478 <|
  consChunk 288 0x7ffffffffffffff93317a62d800000000000000735933dd3800000000000000a946f6ca0 <|
  consChunk 288 0x8000000000000004167683ce7ffffffffffffffdcc6816be80000000000000043b645ba4 <|
  consChunk 288 0x7ffffffffffffffef7fce2288000000000000002764cf8447ffffffffffffffd4fb0a5ae <|
  consChunk 288 0x8000000000000001aafbf01380000000000000012bcce42e7ffffffffffffffe86c74fb3 <|
  consChunk 288 0x800000000000000074a53ab97ffffffffffffffecbc99c527fffffffffffffffcdd67d64 <|
  consChunk 288 0x80000000000000003e1193a87fffffffffffffff05a9a9fe8000000000000000db8b6537 <|
  consChunk 288 0x8000000000000000b9573c3b80000000000000001fa5d3a48000000000000000da479185 <|
  consChunk 288 0x80000000002b201e7027e7d5800000000002d887b296a7737ffffffffffffffffafcfe3a <|
  consChunk 288 0x800000000003eef8bfed7cba8000000000083737db33f3ad80000000000b25c121c35a35 <|
  consChunk 288 0x8000000000005b304026f6e18000000000015ee4bc1e873d80000000000351ae3a109ab6 <|
  consChunk 288 0x8000000000006d8e46c110ec8000000000008dd5cb64ab9a800000000001333ef0598cf1 <|
  consChunk 288 0x8000000000001a1a2108b2838000000000002b91dcc2a2fb800000000000149127adb767 <|
  consChunk 288 0x8000000000001c6154fe030a80000000000000b7205ac39880000000000031d98f4d5d7a <|
  consChunk 288 0x800000000000112bfc149a6a8000000000000df6d4d85a58800000000000045ab677aa2e <|
  consChunk 288 0x8000000000000050848fd5588000000000000e4ed2e5af3a8000000000000103fb24246e <|
  consChunk 288 0x80000000000000004382122f8000000000000004868c98e48000000000000990c94f743c <|
  0x80000000000076eee9f36122800000000000193b47cb3206800000000000000029963e48

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6569` pass. -/
theorem node6569_first : firstCheck 6569 node6569 = true := by
  cega

/-- The fields `13` to `24` of the node `6569` pass. -/
theorem node6569_second : fieldsCheck 13 12 6569 node6569 = true := by
  cega

/-- The stored value of the node `6570`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6570 : ℕ :=
  consChunk 288 0x7ffffffffffffff3542e95f57fffffffffffffe8382991e7800000000000000485a1562d <|
  consChunk 288 0x7ffffffffffffff91abf6b1c80000000000000074f1cd91a800000000000000aba4ce6b5 <|
  consChunk 288 0x8000000000000004250a03847ffffffffffffffdc451502880000000000000044a421780 <|
  consChunk 288 0x7ffffffffffffffef442eb3680000000000000027f14946c7ffffffffffffffd4637125b <|
  consChunk 288 0x8000000000000001b0fc1bfa80000000000000012ffe345b7ffffffffffffffe81ac66cf <|
  consChunk 288 0x8000000000000000762ad40b7ffffffffffffffec7872c6e7fffffffffffffffcd23a41e <|
  consChunk 288 0x80000000000000003efc7d917fffffffffffffff022096818000000000000000de97867b <|
  consChunk 288 0x8000000000000000bbf3d0b18000000000000000201b67bd8000000000000000dd45d553 <|
  consChunk 288 0x80000000002bb7c7636eafa6800000000002e3d2d8283a2d7ffffffffffffffffaebc0c9 <|
  consChunk 288 0x800000000003fcb6cabdc898800000000008540777a20e2680000000000b4cd4cadc47c7 <|
  consChunk 288 0x8000000000005c77c9e649b880000000000163a5f52623078000000000035d4ca9a5ed00 <|
  consChunk 288 0x8000000000006f0b18cdc0b78000000000008fc0d3863bb3800000000001376cf1f6198c <|
  consChunk 288 0x8000000000001a765ad29bd18000000000002c27ad68363380000000000014d91eaae9d1 <|
  consChunk 288 0x8000000000001cc414eabbe580000000000000b9dbac9a978000000000003287a3228a23 <|
  consChunk 288 0x8000000000001168170a57d08000000000000e28043527408000000000000469689353dd <|
  consChunk 288 0x8000000000000051ba35d09f8000000000000e808d4a5a838000000000000107d74868d9 <|
  consChunk 288 0x80000000000000004486bb578000000000000004a23bbab880000000000009b27c361123 <|
  0x8000000000007759ba9b6a438000000000001968aceb940d8000000000000000299bcd45

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6570` pass. -/
theorem node6570_first : firstCheck 6570 node6570 = true := by
  cega

/-- The fields `13` to `24` of the node `6570` pass. -/
theorem node6570_second : fieldsCheck 13 12 6570 node6570 = true := by
  cega

/-- The stored value of the node `6571`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6571 : ℕ :=
  consChunk 288 0x7ffffffffffffff326ef09127fffffffffffffe7e2af93af8000000000000004976cdd24 <|
  consChunk 288 0x7ffffffffffffff901d81b838000000000000007693b22af800000000000000ae0ef4547 <|
  consChunk 288 0x8000000000000004340149217ffffffffffffffdbc0b2229800000000000000459866d36 <|
  consChunk 288 0x7ffffffffffffffef0657a408000000000000002881df85b7ffffffffffffffd3c718f52 <|
  consChunk 288 0x8000000000000001b72b39f88000000000000001343c518d7ffffffffffffffe7c623a01 <|
  consChunk 288 0x800000000000000077c9004e7ffffffffffffffec328374b7fffffffffffffffcc7aabcc <|
  consChunk 288 0x80000000000000003fdffbb77ffffffffffffffefe7939f68000000000000000e1acb18b <|
  consChunk 288 0x8000000000000000be9dedf980000000000000002087c51c8000000000000000e05799b5 <|
  consChunk 288 0x80000000002c52710277b01a800000000002ef884f6a9a937ffffffffffffffffae34090 <|
  consChunk 288 0x8000000000040ae52ac5c232800000000008719e3fe4430580000000000b74eff1e7ffe3 <|
  consChunk 288 0x8000000000005dc98e603eb58000000000016898294be31a800000000003694baa7449d7 <|
  consChunk 288 0x80000000000070993fca04a180000000000091c3b93414b48000000000013bc5ee0cb1d2 <|
  consChunk 288 0x8000000000001ad38edc7b088000000000002cc62a17ad5b80000000000015255bf44f55 <|
  consChunk 288 0x8000000000001d2aa22e813e80000000000000bc492dbedb800000000000333e0fc20fce <|
  consChunk 288 0x80000000000011a76ab9d94d8000000000000e59b4e78d618000000000000479abd6cc9d <|
  consChunk 288 0x8000000000000052c092dd6e8000000000000eb422d48074800000000000010b67d8eca5 <|
  consChunk 288 0x8000000000000000458f40c88000000000000004b66ebefb80000000000009d517c2874c <|
  0x80000000000077c4f40493348000000000001996690403cd800000000000000029a150e0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6571` pass. -/
theorem node6571_first : firstCheck 6571 node6571 = true := by
  cega

/-- The fields `13` to `24` of the node `6571` pass. -/
theorem node6571_second : fieldsCheck 13 12 6571 node6571 = true := by
  cega

/-- The stored value of the node `6572`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6572 : ℕ :=
  consChunk 288 0x7ffffffffffffff2f8d4f4417fffffffffffffe78bcede478000000000000004a9b99e8f <|
  consChunk 288 0x7ffffffffffffff8e866315c800000000000000783e9555e800000000000000b0851df55 <|
  consChunk 288 0x800000000000000443585ea87ffffffffffffffdb396df718000000000000004692d1b11 <|
  consChunk 288 0x7ffffffffffffffeec6671958000000000000002916648a07ffffffffffffffd3263bae1 <|
  consChunk 288 0x8000000000000001bd8730f5800000000000000138877c997ffffffffffffffe76eb5891 <|
  consChunk 288 0x8000000000000000797e06ae7ffffffffffffffebeaddd777fffffffffffffffcbda7be0 <|
  consChunk 288 0x800000000000000040bd07e27ffffffffffffffefab50b108000000000000000e4cb1426 <|
  consChunk 288 0x8000000000000000c1553cad800000000000000020ebe4b58000000000000000e37c1cc6 <|
  consChunk 288 0x80000000002cf00c485cd84a800000000002fba0682726827ffffffffffffffffae2ba51 <|
  consChunk 288 0x800000000004197f0a831d628000000000088ff50166d55080000000000b9e093683cfa0 <|
  consChunk 288 0x8000000000005f251d1180258000000000016db8e5ed6cd180000000000375a701149ab2 <|
  consChunk 288 0x8000000000007237ccacae4880000000000093dd29f71bd08000000000014047b6f9832e <|
  consChunk 288 0x8000000000001b31c4c0127f8000000000002d6cd1ceee8580000000000015759bdcee7a <|
  consChunk 288 0x8000000000001d94cce9fa1b80000000000000be6fed5b1480000000000033fc5deb73fe <|
  consChunk 288 0x80000000000011e9c66b4b528000000000000e8beb471d57800000000000048b663f9d32 <|
  consChunk 288 0x80000000000000539bf260888000000000000ee97ce942e3800000000000010eb49a0899 <|
  consChunk 288 0x8000000000000000469bb1778000000000000004c3cb75ee80000000000009f8930047a1 <|
  0x80000000000078307d36e21980000000000019c4704b3881800000000000000029a6dd69

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6572` pass. -/
theorem node6572_first : firstCheck 6572 node6572 = true := by
  cega

/-- The fields `13` to `24` of the node `6572` pass. -/
theorem node6572_second : fieldsCheck 13 12 6572 node6572 = true := by
  cega

/-- The stored value of the node `6573`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6573 : ℕ :=
  consChunk 288 0x7ffffffffffffff2c9f4c36d7fffffffffffffe7339a70ec8000000000000004bc73117e <|
  consChunk 288 0x7ffffffffffffff8ce7a3e3380000000000000079f15ee92800000000000000b30624b1e <|
  consChunk 288 0x8000000000000004530137117ffffffffffffffdaaf99f13800000000000000479272552 <|
  consChunk 288 0x7ffffffffffffffee84c2ecd80000000000000029ae374df7ffffffffffffffd281a15ca <|
  consChunk 288 0x8000000000000001c408a6ff80000000000000013ce0386a7ffffffffffffffe715077b6 <|
  consChunk 288 0x80000000000000007b4435517ffffffffffffffeba1c1c8e7fffffffffffffffcb3f93b5 <|
  consChunk 288 0x80000000000000004196bd7f7ffffffffffffffef6d917eb8000000000000000e7f3134e <|
  consChunk 288 0x8000000000000000c4187cae8000000000000000214ae4cf8000000000000000e6b0ad2d <|
  consChunk 288 0x80000000002d9053a843766d80000000000308072436c2977ffffffffffffffffae7a61b <|
  consChunk 288 0x80000000000428720eb31702800000000008aeef8515120d80000000000bc7fbf47801f7 <|
  consChunk 288 0x8000000000006088d933ed0b80000000000172ff015e3a12800000000003824ebc2b2b02 <|
  consChunk 288 0x80000000000073e35246725e80000000000096084dc1a81980000000000144ea41f2f347 <|
  consChunk 288 0x8000000000001b910e7c5fce8000000000002e19c90390b980000000000015c8f10b827a <|
  consChunk 288 0x8000000000001e01e2f5983080000000000000c068cf954e80000000000034c0de88ec0b <|
  consChunk 288 0x800000000000122e7d0028798000000000000ebeb1ed9656800000000000049e379181c9 <|
  consChunk 288 0x80000000000000545b27d8e88000000000000f2046433f3d8000000000000111d750c47c <|
  consChunk 288 0x800000000000000047ac1c998000000000000004ccc1faa48000000000000a1cccd985b5 <|
  0x800000000000789c3fce5c0580000000000019f2b8f9d4d0800000000000000029ac8390

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6573` pass. -/
theorem node6573_first : firstCheck 6573 node6573 = true := by
  cega

/-- The fields `13` to `24` of the node `6573` pass. -/
theorem node6573_second : fieldsCheck 13 12 6573 node6573 = true := by
  cega

/-- The stored value of the node `6574`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6574 : ℕ :=
  consChunk 288 0x7ffffffffffffff29a6d67dd7fffffffffffffe6da3017478000000000000004cf7abc3b <|
  consChunk 288 0x7ffffffffffffff8b42d38268000000000000007baa6937a800000000000000b5904938f <|
  consChunk 288 0x800000000000000462e6c2a67ffffffffffffffda23b16168000000000000004895e1ac8 <|
  consChunk 288 0x7ffffffffffffffee4202b688000000000000002a486687a7ffffffffffffffd1da74efb <|
  consChunk 288 0x8000000000000001caa49a9a8000000000000001414738587ffffffffffffffe6b9e94af <|
  consChunk 288 0x80000000000000007d1315a87ffffffffffffffeb578ef6e7fffffffffffffffcaa4c54a <|
  consChunk 288 0x80000000000000004271b5477ffffffffffffffef2ecedbd8000000000000000eb253d00 <|
  consChunk 288 0x8000000000000000c6e5cec1800000000000000021a962b88000000000000000e9f1411b <|
  consChunk 288 0x80000000002e32dad70521e680000000000314a081f2e4eb7ffffffffffffffffaee3f1f <|
  consChunk 288 0x80000000000437a241a49fa0800000000008ce62aa9939ad80000000000bf29035a7fc11 <|
  consChunk 288 0x80000000000061f2525a9a40800000000001785c889d0b1b8000000000038f2a9af918d0 <|
  consChunk 288 0x80000000000075969c992fa0800000000000983dc95eddfb80000000000149a1586b61dc <|
  consChunk 288 0x8000000000001bf1857d5ccd8000000000002eca3bd3b894800000000000161df57ef7f8 <|
  consChunk 288 0x8000000000001e70d58501fa80000000000000c258f11fca8000000000003589049abc8b <|
  consChunk 288 0x800000000000127488e2e1658000000000000ef217f0042a80000000000004b18c7ab868 <|
  consChunk 288 0x8000000000000055141f88db8000000000000f57fd065f008000000000000114f60f1e0d <|
  consChunk 288 0x800000000000000048c091a88000000000000004d4cfd0f08000000000000a4193510d0a <|
  0x800000000000790838bb7c228000000000001a21422e31b1800000000000000029b2454b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6574` pass. -/
theorem node6574_first : firstCheck 6574 node6574 = true := by
  cega

/-- The fields `13` to `24` of the node `6574` pass. -/
theorem node6574_second : fieldsCheck 13 12 6574 node6574 = true := by
  cega

/-- The stored value of the node `6575`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6575 : ℕ :=
  consChunk 288 0x7ffffffffffffff26a614b4c7fffffffffffffe67fb135c78000000000000004e2aef096 <|
  consChunk 288 0x7ffffffffffffff8999ae1898000000000000007d67df582800000000000000b821995ea <|
  consChunk 288 0x800000000000000472f1988b7ffffffffffffffd9963d993800000000000000499b9084a <|
  consChunk 288 0x7ffffffffffffffedfece9c78000000000000002ae3e5d257ffffffffffffffd13202a50 <|
  consChunk 288 0x8000000000000001d14ecf35800000000000000145bd43ba7ffffffffffffffe65e41fbc <|
  consChunk 288 0x80000000000000007ee140837ffffffffffffffeb0cafb737fffffffffffffffca0450c0 <|
  consChunk 288 0x800000000000000043530b117ffffffffffffffeeef8f04a8000000000000000ee6230d7 <|
  consChunk 288 0x8000000000000000c9bb22458000000000000000220c7e298000000000000000ed395afa <|
  consChunk 288 0x80000000002ed72741a84d1a800000000003214e8c38af827ffffffffffffffffaf252f4 <|
  consChunk 288 0x80000000000446f021e4c3ab800000000008ee1dd6bd9b5580000000000c1d86f1644c7b <|
  consChunk 288 0x800000000000635ecc6fb8d58000000000017dc1be0371e48000000000039c1f4e80c7a2 <|
  consChunk 288 0x800000000000774bcdff06848000000000009a755081e0538000000000014e5f37ef57c1 <|
  consChunk 288 0x8000000000001c5345e86f588000000000002f7af7c5bef78000000000001673168e1d73 <|
  consChunk 288 0x8000000000001ee07353885a80000000000000c46960774c8000000000003651f0cdafe3 <|
  consChunk 288 0x80000000000012bac3baa9ee8000000000000f262dfdd62880000000000004c4bd3e7f8c <|
  consChunk 288 0x8000000000000055dee8b4898000000000000f900e9c69b880000000000001183acf3c9d <|
  consChunk 288 0x800000000000000049d920678000000000000004df93115d8000000000000a66ae5e476f <|
  0x80000000000079746c91db578000000000001a500df13f0b800000000000000029b81fe7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6575` pass. -/
theorem node6575_first : firstCheck 6575 node6575 = true := by
  cega

/-- The fields `13` to `24` of the node `6575` pass. -/
theorem node6575_second : fieldsCheck 13 12 6575 node6575 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
