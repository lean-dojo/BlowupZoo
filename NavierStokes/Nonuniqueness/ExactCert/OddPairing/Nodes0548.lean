/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0536
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4384` to `4391` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4384` to `4391`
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

* `node4384` to `node4391`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4384_first`, `_second` to `node4391_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4384`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4384 : ℕ :=
  consChunk 288 0x80000000000003fab1c1387b80000000000004a1b7eef3b77ffffffffffffb4fa2954600 <|
  consChunk 288 0x80000000000001e6885f3ff17ffffffffffffda3e322e4457ffffffffffffcfc3e29fc47 <|
  consChunk 288 0x7ffffffffffffed992d7fb8d800000000000007a097808337ffffffffffffe90e1b80895 <|
  consChunk 288 0x8000000000000058dabfde3c7fffffffffffff5da3834b8580000000000000df00a6dc3f <|
  consChunk 288 0x7fffffffffffff8cd18ef2a97fffffffffffffa5be6c8988800000000000007c3ea79c1b <|
  consChunk 288 0x7fffffffffffffd529b8b43b80000000000000673754838c8000000000000010aab863d3 <|
  consChunk 288 0x7ffffffffffffff2acfc7f348000000000000042ce3113f27fffffffffffffc0310728ac <|
  consChunk 288 0x7fffffffffffffcd221296357ffffffffffffff6a73d3ee17fffffffffffffbc2f8f35c7 <|
  consChunk 288 0x800000063ff0a6e5d67f2ce48000000700e93106fbef4bab80000000000000080083b565 <|
  consChunk 288 0x800000011648c2002322c7a880000001fb2124f416115c5a8000000403caddc823c1ae8a <|
  consChunk 288 0x800000000b9869432654ae68800000006670f2bad665f0e880000000ae19e9a1ff823add <|
  consChunk 288 0x80000000179f7812bbd7d831800000002bc04229cf6f98f480000000481708140dcb6eb2 <|
  consChunk 288 0x80000000080c8ab34c2e45cd800000000cadd67b929f33d880000000068cb337ccc867db <|
  consChunk 288 0x80000000074dfa84e361be1a800000000047ab675a2b19268000000009f76f0e7583e956 <|
  consChunk 288 0x800000000374cd36bf0d7a228000000002a9a6f209e96d7b800000000181eaaa2bfce4ff <|
  consChunk 288 0x80000000001a513e0f41e65d800000000411a11b6500472180000000002aae7235f80cc2 <|
  consChunk 288 0x8000000000000000321fac4b800000000020828807f570bb8000000002db99c5e0735b02 <|
  0x8000000000083cbe8ded7f098000000000083df24506609c8000000000000000032eb467

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4384` pass. -/
theorem node4384_first : firstCheck 4384 node4384 = true := by
  cega

/-- The fields `13` to `24` of the node `4384` pass. -/
theorem node4384_second : fieldsCheck 13 12 4384 node4384 = true := by
  cega

/-- The stored value of the node `4385`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4385 : ℕ :=
  consChunk 288 0x80000000000004003c4ecefe80000000000004aa1824ac697ffffffffffffb45d0be7f75 <|
  consChunk 288 0x80000000000001e88d63b1157ffffffffffffda1a6f0a9787ffffffffffffcf912196c43 <|
  consChunk 288 0x7ffffffffffffed827579e3d800000000000007aa1bc6a897ffffffffffffe8f2bcac49f <|
  consChunk 288 0x800000000000005922a637467fffffffffffff5cf7d2075c80000000000000dff4d31b11 <|
  consChunk 288 0x7fffffffffffff8c4f98fb547fffffffffffffa543f8eed4800000000000007ccd6eaa33 <|
  consChunk 288 0x7fffffffffffffd4e4261c5f80000000000000679aa2e52880000000000000108f8f644e <|
  consChunk 288 0x7ffffffffffffff2821fbd4180000000000000431d2657137fffffffffffffbff4818ebc <|
  consChunk 288 0x7fffffffffffffcceae738347ffffffffffffff67ad7e6157fffffffffffffbbdba368e6 <|
  consChunk 288 0x800000063aa890c174b0613d80000006fca73ac7d5aa61ab80000000000000081803933f <|
  consChunk 288 0x8000000114b5556ee1a862d580000001f853cc86337e81f080000003ff11c6ea93d4c734 <|
  consChunk 288 0x800000000b8d1019ff1ad1c2800000006608376be58bfb5980000000ad3edbd2691acf30 <|
  consChunk 288 0x80000000177e1a10c5d2506a800000002b8f930e97bcb0668000000047d31da5f02048f9 <|
  consChunk 288 0x800000000802190d391d960e800000000c9878b3233f707a8000000006817982883aeec4 <|
  consChunk 288 0x8000000007432f5041e150798000000000474f992aac79c08000000009e83e12c0d4ef6f <|
  consChunk 288 0x800000000371bd3c9df2db198000000002a6bea9498674ce800000000181b90af1390071 <|
  consChunk 288 0x80000000001b0960408bf2638000000004106e78c813741c80000000002aca733782c8ce <|
  consChunk 288 0x80000000000000003298e09c8000000000210f012a9f449b8000000002daba08ae731212 <|
  0x800000000008460c0213398380000000000847387a5987848000000000000000032fb7da

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4385` pass. -/
theorem node4385_first : firstCheck 4385 node4385 = true := by
  cega

/-- The fields `13` to `24` of the node `4385` pass. -/
theorem node4385_second : fieldsCheck 13 12 4385 node4385 = true := by
  cega

/-- The stored value of the node `4386`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4386 : ℕ :=
  consChunk 288 0x80000000000004059d08210780000000000004b24c2da0fa7ffffffffffffb3c26e00744 <|
  consChunk 288 0x80000000000001ea840843507ffffffffffffd9f7fe34c377ffffffffffffcf60532a73e <|
  consChunk 288 0x7ffffffffffffed6c6f0c502800000000000007b362648c87ffffffffffffe8d80f430cb <|
  consChunk 288 0x8000000000000059675fe4717fffffffffffff5c52ac014e80000000000000e0df2c5011 <|
  consChunk 288 0x7fffffffffffff8bd057e19c7fffffffffffffa4cdb37dd1800000000000007d58f2fd90 <|
  consChunk 288 0x7fffffffffffffd4a00f60e58000000000000067fb1176dc800000000000001072e9ad00 <|
  consChunk 288 0x7ffffffffffffff2565ecceb800000000000004368f304437fffffffffffffbfb9150eef <|
  consChunk 288 0x7fffffffffffffccb62d5bdc7ffffffffffffff64e5840237fffffffffffffbb8b0599f4 <|
  consChunk 288 0x80000006355bdad060d9da0080000006f85dd36e9ff1fc8b80000000000000082e3d3e87 <|
  consChunk 288 0x8000000113246f20105d267e80000001f5898f12f43f88f980000003fa59856610937a2a <|
  consChunk 288 0x800000000b81bd495dbfedf480000000659fe3540468999f80000000ac65307891c54023 <|
  consChunk 288 0x80000000175cba95571e8b77800000002b5ecfca808c028580000000478f299325601f29 <|
  consChunk 288 0x8000000007f7aa93eb95662e800000000c834f4a50b0a72b800000000676499c7ac337e8 <|
  consChunk 288 0x800000000738853dd37752ac800000000046f5a88a017b608000000009d94a99fbf195b4 <|
  consChunk 288 0x80000000036ea840690c02148000000002a3e0df12a08701800000000181817df8a938e3 <|
  consChunk 288 0x80000000001bc6649839875280000000040f41624b0bcbe780000000002aeaf0e1774ea2 <|
  consChunk 288 0x8000000000000000331526748000000000219610d29f40758000000002d9bbae17ad0092 <|
  0x8000000000084f48775d9dc38000000000085072e22518b780000000000000000330b037

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4386` pass. -/
theorem node4386_first : firstCheck 4386 node4386 = true := by
  cega

/-- The fields `13` to `24` of the node `4386` pass. -/
theorem node4386_second : fieldsCheck 13 12 4386 node4386 = true := by
  cega

/-- The stored value of the node `4387`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4387 : ℕ :=
  consChunk 288 0x800000000000040ad390633c80000000000004ba53831d7d7ffffffffffffb32a5891d6d <|
  consChunk 288 0x80000000000001ec6c36a4b77ffffffffffffd9d6e0b6ddf7ffffffffffffcf3179ecb01 <|
  consChunk 288 0x7ffffffffffffed571cf1175800000000000007bc6a6463c7ffffffffffffe8be15ab235 <|
  consChunk 288 0x8000000000000059a8f3b2e07fffffffffffff5bb410650080000000000000e1bf9c68f9 <|
  consChunk 288 0x7fffffffffffff8b53d155197fffffffffffffa45ba266b2800000000000007de13b47a1 <|
  consChunk 288 0x7fffffffffffffd45d8dc708800000000000006858959d5e800000000000001054d18d61 <|
  consChunk 288 0x7ffffffffffffff229bbccba8000000000000043b17e64047fffffffffffffbf7ec1f5e6 <|
  consChunk 288 0x7fffffffffffffcc83d9a9c97ffffffffffffff621d0911e7fffffffffffffbb3dbef199 <|
  consChunk 288 0x80000006300a6aa15c4f634980000006f40cd6ba6f273e378000000000000008431bac87 <|
  consChunk 288 0x80000001119601121aacf41380000001f2c25fd81c9e2af280000003f5a20aea8a5a31f5 <|
  consChunk 288 0x800000000b766fd5bfdb4931800000006537edc7d6ded44b80000000ab8cdaaf46642955 <|
  consChunk 288 0x80000000173b5860582b310a800000002b2df515a5c3e71080000000474b263c04a3afcc <|
  consChunk 288 0x8000000007ed3fab4eae1562800000000c6e599520a64d4e80000000066b233f6f6bedf8 <|
  consChunk 288 0x80000000072dfadc03a69d318000000000469d8c769f782c8000000009ca9292f5390a5f <|
  consChunk 288 0x80000000036b8eb000a4442a8000000002a10d631f1f0ba6800000000181431a57ee771a <|
  consChunk 288 0x80000000001c87e5eeabab3880000000040e19463359f70c80000000002b100b3c48937c <|
  consChunk 288 0x800000000000000033948ebd800000000022177d8ecaf9378000000002d89dceced037ad <|
  0x8000000000085873d0844ad6800000000008599c22ad9d9f800000000000000003319d5f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4387` pass. -/
theorem node4387_first : firstCheck 4387 node4387 = true := by
  cega

/-- The fields `13` to `24` of the node `4387` pass. -/
theorem node4387_second : fieldsCheck 13 12 4387 node4387 = true := by
  cega

/-- The stored value of the node `4388`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4388 : ℕ :=
  consChunk 288 0x800000000000040fdf4c968880000000000004c22d5bff6f7ffffffffffffb294d890d18 <|
  consChunk 288 0x80000000000001ee45ae42707ffffffffffffd9b71a855f47ffffffffffffcf049bbc309 <|
  consChunk 288 0x7ffffffffffffed4283cf594800000000000007c5320c7907ffffffffffffe8a4d482583 <|
  consChunk 288 0x8000000000000059e75c737b7fffffffffffff5b1c11cb8f80000000000000e295f436b0 <|
  consChunk 288 0x7fffffffffffff8ada1a7b1b7fffffffffffffa3edcf1638800000000000007e663d580f <|
  consChunk 288 0x7fffffffffffffd41cc3bd128000000000000068b319a2448000000000000010355509f4 <|
  consChunk 288 0x7ffffffffffffff1fc37b03f8000000000000043f6a615f27fffffffffffffbf458ceb5b <|
  consChunk 288 0x7fffffffffffffcc53e6670b7ffffffffffffff5f55160ca7fffffffffffffbaf3e009cc <|
  consChunk 288 0x800000062ab3e30b115d4b1880000006efb3e15694728d0d8000000000000008568c0e4e <|
  consChunk 288 0x800000011009e5ef2479a81d80000001effe0e3b09e899e680000003f0eb1139cbdd8c07 <|
  consChunk 288 0x800000000b6b259f428ebc8d8000000064d044581dec040580000000aab5bdf1d3fc6396 <|
  consChunk 288 0x800000001719eea49ade6334800000002afcf9dbe24aa06f800000004707063aa55bf8b9 <|
  consChunk 288 0x8000000007e2d89d60d06f8f800000000c5994badc482d5280000000066004eeba2ef9f8 <|
  consChunk 288 0x8000000007238dfdff4a3a2b800000000046475a315585a38000000009bc126351020459 <|
  consChunk 288 0x8000000003687086f105977180000000029e43e9bd400b98800000000180fcc16ca2ea12 <|
  consChunk 288 0x80000000001d4d7e9adb55f380000000040cf510e1ff7a7e80000000002b39e0e055e769 <|
  consChunk 288 0x800000000000000034172aa1800000000022931cd1e4d3528000000002d75f55f630952b <|
  0x800000000008618df18b8eb480000000000862b41fd9a09a800000000000000003327f33

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4388` pass. -/
theorem node4388_first : firstCheck 4388 node4388 = true := by
  cega

/-- The fields `13` to `24` of the node `4388` pass. -/
theorem node4388_second : fieldsCheck 13 12 4388 node4388 = true := by
  cega

/-- The stored value of the node `4389`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4389 : ℕ :=
  consChunk 288 0x8000000000000414bf71294280000000000004c9d8bafc727ffffffffffffb201fe1903e <|
  consChunk 288 0x80000000000001f0100dd81e7ffffffffffffd998b1d70a07ffffffffffffced9c1081c0 <|
  consChunk 288 0x7ffffffffffffed2ea9c4cac800000000000007cdb70cfb77ffffffffffffe88c521b3e4 <|
  consChunk 288 0x800000000000005a228c02927fffffffffffff5a8ad14a7780000000000000e361f1bea3 <|
  consChunk 288 0x7fffffffffffff8a635457b47fffffffffffffa38445c00c800000000000007ee7e23a33 <|
  consChunk 288 0x7fffffffffffffd3ddda6ebd80000000000000690a7f142280000000000000101484bba0 <|
  consChunk 288 0x7ffffffffffffff1cdd32540800000000000004438409da07fffffffffffffbf0d7e63e3 <|
  consChunk 288 0x7fffffffffffffcc265250667ffffffffffffff5c8ea6b0a7fffffffffffffbaad7f1e7d <|
  consChunk 288 0x800000062557c0952a66294c80000006eb526c877e2476fb8000000000000008687d174e <|
  consChunk 288 0x800000010e7fe9ff075b946980000001ed3c53bb38dd6f6b80000003ec3430d3f9a52492 <|
  consChunk 288 0x800000000b5fdbd8d7b2ced3800000006468cec4faced37a80000000a9dfb43b6759bd6c <|
  consChunk 288 0x8000000016f8768a414c5b71800000002acbd1a5a5300cac8000000046c2b79a89d1f6f6 <|
  consChunk 288 0x8000000007d87599784e68ab800000000c44fca79be85e5a800000000654ec7b2945c342 <|
  consChunk 288 0x8000000007193c062bc4f8c6800000000045f3378bd74ae58000000009adc59478592188 <|
  consChunk 288 0x8000000003654d7c8321b0b780000000029b840eec4a468b800000000180ad44280eb7e4 <|
  consChunk 288 0x80000000001e16c54cf1ff6380000000040bd3528cb16f4680000000002b688d7aa850c6 <|
  consChunk 288 0x8000000000000000349d0b9280000000002308ce8ec3a53e8000000002d5ff18527755b1 <|
  0x8000000000086a96c0e77fa48000000000086bbabfff286b800000000000000003335594

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4389` pass. -/
theorem node4389_first : firstCheck 4389 node4389 = true := by
  cega

/-- The fields `13` to `24` of the node `4389` pass. -/
theorem node4389_second : fieldsCheck 13 12 4389 node4389 = true := by
  cega

/-- The stored value of the node `4390`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4390 : ℕ :=
  consChunk 288 0x8000000000000419731a79ed80000000000004d154887d287ffffffffffffb171dae1363 <|
  consChunk 288 0x80000000000001f1cae422827ffffffffffffd97badfc44f7ffffffffffffceb0f380213 <|
  consChunk 288 0x7ffffffffffffed1b959bee5800000000000007d5f6ce8407ffffffffffffe874959baec <|
  consChunk 288 0x800000000000005a5a7053407fffffffffffff5a00762cf380000000000000e4234ae11f <|
  consChunk 288 0x7fffffffffffff89efa5cab87fffffffffffffa31f1441e5800000000000007f660d0f2f <|
  consChunk 288 0x7fffffffffffffd3a0fdf3a180000000000000695ea2f57d800000000000000ff2723d06 <|
  consChunk 288 0x7ffffffffffffff19e8fb92d800000000000004476219f5e7fffffffffffffbed6a14ae1 <|
  consChunk 288 0x7fffffffffffffcbfb1e554c7ffffffffffffff59cabeaf37fffffffffffffba6ab4c5e3 <|
  consChunk 288 0x800000061ff57e0d4a0e8e3880000006e6e7f169d7307ef9800000000000000878ddf8da <|
  consChunk 288 0x800000010cf7d719a05785cf80000001ea7ce679ea31fe7580000003e77cfeacfd0927b2 <|
  consChunk 288 0x800000000b548fa518f53b0580000000640174320677939080000000a90a9626ca8cdfc5 <|
  consChunk 288 0x8000000016d6e92069d6fa40800000002a9a6fbd41f6818480000000467e281002380d79 <|
  consChunk 288 0x8000000007ce16b92d0e46f3800000000c308d3ad52fe568800000000649d7abd8b268eb <|
  consChunk 288 0x80000000070f0248c24dd9e1800000000045a14987bd4a5580000000099fa7a9721a9d6b <|
  consChunk 288 0x80000000036225426ff783a3800000000298cd5f0a72bdf1800000000180538e6d2763ea <|
  consChunk 288 0x80000000001ee349e439e88880000000040ab2768b1b3c6a80000000002b9c280bd51062 <|
  consChunk 288 0x800000000000000035264348800000000023787845cd870a8000000002d47bf52163a7b3 <|
  0x800000000008738e1d9e1ce180000000000874afe205d7be800000000000000003342062

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4390` pass. -/
theorem node4390_first : firstCheck 4390 node4390 = true := by
  cega

/-- The fields `13` to `24` of the node `4390` pass. -/
theorem node4390_second : fieldsCheck 13 12 4390 node4390 = true := by
  cega

/-- The stored value of the node `4391`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4391 : ℕ :=
  consChunk 288 0x800000000000041df96ad13680000000000004d89fb2569f7ffffffffffffb0e48054fd2 <|
  consChunk 288 0x80000000000001f375c402487ffffffffffffd96015f79337ffffffffffffce8a3c7b5d9 <|
  consChunk 288 0x7ffffffffffffed094ddba4d800000000000007ddeecfef47ffffffffffffe85da5ee66c <|
  consChunk 288 0x800000000000005a8ef95e3d7fffffffffffff597d242f8180000000000000e4d9b9f80f <|
  consChunk 288 0x7fffffffffffff897f3477757fffffffffffffa2be489d55800000000000007fe0a31cce <|
  consChunk 288 0x7fffffffffffffd36658ef4e8000000000000069af62ce71800000000000000fcf2e803f <|
  consChunk 288 0x7ffffffffffffff16e70fd078000000000000044b01edf407fffffffffffffbea1012efb <|
  consChunk 288 0x7fffffffffffffcbd24ab55a7ffffffffffffff570a7f3e17fffffffffffffba2b97e925 <|
  consChunk 288 0x800000061a8cb93fc2f9bebf80000006e2740c064ac626e18000000000000008879d513f <|
  consChunk 288 0x800000010b7180f93ef0284b80000001e7bf8c44f2b7ba2780000003e2c52a651e598a51 <|
  consChunk 288 0x800000000b493eb65ae6603a80000000639a207728e93ed680000000a83643458a58ff8b <|
  consChunk 288 0x8000000016b5415088dd573d800000002a68ca601f20d2258000000046394942f15d04a9 <|
  consChunk 288 0x8000000007c3bc09c495d8ea800000000c1c43700921a70680000000063ec4e69ead92c9 <|
  consChunk 288 0x800000000704de71162cfff280000000004551a31f2d19b2800000000991b4eec22601ef <|
  consChunk 288 0x80000000035ef7c67d6a57728000000002961f63224145fa80000000017feecf46cef3fd <|
  consChunk 288 0x80000000001fb2931ad1c86280000000040991004298a69980000000002bd4c148f1b143 <|
  consChunk 288 0x800000000000000035b2e3c9800000000023e2009c2e993a8000000002d2d4f97d3993c9 <|
  0x8000000000087c73e1ceb8ae8000000000087d935fee56a980000000000000000334df7d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4391` pass. -/
theorem node4391_first : firstCheck 4391 node4391 = true := by
  cega

/-- The fields `13` to `24` of the node `4391` pass. -/
theorem node4391_second : fieldsCheck 13 12 4391 node4391 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
