/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0042
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `432` to `439` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `432` to `439`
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

* `node0432` to `node0439`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0432_first`, `_second` to `node0439_first`, `_second`: the two tests of a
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

/-- The stored value of the node `432`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0432 : ℕ :=
  consChunk 288 0x8000000000000021f62b54d07fffffffffffffe6a20010f2800000000000004d92167dbf <|
  consChunk 288 0x7fffffffffffffe7e667e2618000000000000000493370e77fffffffffffffdfa303a5b0 <|
  consChunk 288 0x7ffffffffffffff617a937e17ffffffffffffffe25d2cde7800000000000000ed342f3f1 <|
  consChunk 288 0x7fffffffffffffff636ca05c7ffffffffffffffa2e3d853f80000000000000131e6514b7 <|
  consChunk 288 0x800000000000000be32e0ce78000000000000003be4f018f7ffffffffffffff461c54850 <|
  consChunk 288 0x8000000000000000d46ce48e8000000000000002aa57639a800000000000000882dca89c <|
  consChunk 288 0x8000000000000008fd1afd0b800000000000000acc74aa637ffffffffffffffddeb86311 <|
  consChunk 288 0x80000000000000045871bd588000000000000005e0ab0bd17ffffffffffffffc90d8037f <|
  consChunk 288 0x8000000000a5bc62e2062d1980000000047dc3eed7bb826380000000000000036e38b567 <|
  consChunk 288 0x80000000000623fcfbc95cc08000000000ae9ed202639ea18000000000bf9c42fadaef47 <|
  consChunk 288 0x80000000000179291d442cb480000000002e185816b99f218000000000699c7edaaebffe <|
  consChunk 288 0x80000000000907a7fd89aa3280000000003c253c7c5440be800000000011ae66f6808b60 <|
  consChunk 288 0x80000000000a39256922f428800000000016f8894134eac28000000000017bead9a4f4e2 <|
  consChunk 288 0x800000000005ff3d81b476e380000000000c26318e89fd8980000000001ec7bf22476b41 <|
  consChunk 288 0x8000000000170f0a4435da79800000000009cafe6d428bde800000000001af0734ef6164 <|
  consChunk 288 0x80000000000687474bc8b98b80000000000865864385fa4980000000000eac6a87c89971 <|
  consChunk 288 0x800000000000000076bf0a89800000000003313dde951e6880000000000c325ffa99ac64 <|
  0x8000000000010476b8f8ec4980000000000082c1ecb20311800000000000000008306a66

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `432` pass. -/
theorem node0432_first : firstCheck 432 node0432 = true := by
  cega

/-- The fields `13` to `24` of the node `432` pass. -/
theorem node0432_second : fieldsCheck 13 12 432 node0432 = true := by
  cega

/-- The stored value of the node `433`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0433 : ℕ :=
  consChunk 288 0x8000000000000022d9c4302a7fffffffffffffe64f24ab9f800000000000004f2eb2a0aa <|
  consChunk 288 0x7fffffffffffffe74af4b5138000000000000000ab02a0a87fffffffffffffdf2a9b1b53 <|
  consChunk 288 0x7ffffffffffffff588c713077ffffffffffffffe3ebaa3d8800000000000000ed1605cae <|
  consChunk 288 0x7fffffffffffffff1ce8ce527ffffffffffffffa75855e4180000000000000136cb87558 <|
  consChunk 288 0x800000000000000bf194fddd8000000000000003bc33bf4d7ffffffffffffff3e7204abc <|
  consChunk 288 0x80000000000000006abb20e78000000000000002f24802a580000000000000088cc1faa1 <|
  consChunk 288 0x800000000000000925a1bfcb800000000000000b2809834c7ffffffffffffffdf656172d <|
  consChunk 288 0x8000000000000004a430120e8000000000000005a0ff20dd7ffffffffffffffcc1fba7bf <|
  consChunk 288 0x8000000000a32e219e4d388780000000047d94f90a1b3bf78000000000000003d60eb33f <|
  consChunk 288 0x80000000000639185b18b8f28000000000ace29c52fa4c038000000000c2611296d0909e <|
  consChunk 288 0x8000000000016165d8b1f68f80000000002c8143115ac78e80000000006ad96c28373768 <|
  consChunk 288 0x8000000000084c2cc238287a80000000003bf341f61cdfff800000000012e5729ba0b657 <|
  consChunk 288 0x80000000000a2db3cf2c1c69800000000017f4b77b904d2b8000000000019a01355d5a9d <|
  consChunk 288 0x8000000000064961e9944fcd80000000000bd833d79d369380000000001e280a3d321645 <|
  consChunk 288 0x800000000017b268cfd45340800000000009aa6125b291e5800000000001862d1b124fd9 <|
  consChunk 288 0x800000000005e69483d67b7f8000000000083a5f147469e880000000000e9ae9380080cc <|
  consChunk 288 0x800000000000000078be96bf8000000000038a5b7d227dbb80000000000c8bfab0f3cd5e <|
  0x80000000000104a44a99c61d80000000000082e9deb6aebd800000000000000008469457

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `433` pass. -/
theorem node0433_first : firstCheck 433 node0433 = true := by
  cega

/-- The fields `13` to `24` of the node `433` pass. -/
theorem node0433_second : fieldsCheck 13 12 433 node0433 = true := by
  cega

/-- The stored value of the node `434`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0434 : ℕ :=
  consChunk 288 0x8000000000000023c076bae77fffffffffffffe5fddac12c8000000000000050ce312d2f <|
  consChunk 288 0x7fffffffffffffe6ae70de36800000000000000110dd87e47fffffffffffffdeb3a33fc4 <|
  consChunk 288 0x7ffffffffffffff4f7022db07ffffffffffffffe5927b339800000000000000ecbf3c467 <|
  consChunk 288 0x7ffffffffffffffed427681d7ffffffffffffffac16d3a9a8000000000000013b883e69d <|
  consChunk 288 0x800000000000000bfbeb812b8000000000000003ba3b57dc7ffffffffffffff36c09ec10 <|
  consChunk 288 0x7ffffffffffffffffd96afb180000000000000033ce51a4d8000000000000008942b95ab <|
  consChunk 288 0x80000000000000094b2b8da0800000000000000b81b0b2d67ffffffffffffffe0eb0b6b6 <|
  consChunk 288 0x8000000000000004f082683680000000000000055cb6c7a17ffffffffffffffcf788643b <|
  consChunk 288 0x8000000000a0a742aea41c8f80000000047d6b8a2b18f92c80000000000000043ed095b9 <|
  consChunk 288 0x8000000000065bbb3f9852a18000000000ab1bd7314ee08e8000000000c5215a4d819ee9 <|
  consChunk 288 0x8000000000014b3b7eb9cfd280000000002aec2f7d1fc62380000000006c0d50b6712a7e <|
  consChunk 288 0x8000000000079ad2927086c880000000003bae8d038f37fe8000000000142586cecbdc25 <|
  consChunk 288 0x80000000000a229d9f868f07800000000018ed8a5115a37a800000000001bde301b12ed9 <|
  consChunk 288 0x80000000000699766bcb534580000000000b886b1ab4dd0780000000001d7d9152e39f6e <|
  consChunk 288 0x8000000000184985151f38228000000000098994beab2b7a8000000000016c128da5a3ba <|
  consChunk 288 0x8000000000054cfb8bd8da6880000000000812de7579b1f680000000000e81c5e7a72ee9 <|
  consChunk 288 0x80000000000000007ac8b09d800000000003e9898c89f01380000000000ce5b49dc70df2 <|
  0x80000000000104d258e2ecc980000000000083124c33b4b68000000000000000085cd516

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `434` pass. -/
theorem node0434_first : firstCheck 434 node0434 = true := by
  cega

/-- The fields `13` to `24` of the node `434` pass. -/
theorem node0434_second : fieldsCheck 13 12 434 node0434 = true := by
  cega

/-- The stored value of the node `435`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0435 : ℕ :=
  consChunk 288 0x8000000000000024aaecf9357fffffffffffffe5aedc2f0a80000000000000526feae291 <|
  consChunk 288 0x7fffffffffffffe61166596f80000000000000017a48c19b7fffffffffffffde3d99166b <|
  consChunk 288 0x7ffffffffffffff462117f527ffffffffffffffe75414a9d800000000000000ec2834a23 <|
  consChunk 288 0x7ffffffffffffffe8959a8bf7ffffffffffffffb11c2ea53800000000000001401ec5834 <|
  consChunk 288 0x800000000000000c01ddc1618000000000000003b864d4187ffffffffffffff2f0e04fd2 <|
  consChunk 288 0x7fffffffffffffff8cff91fb80000000000000038a471b83800000000000000899013d71 <|
  consChunk 288 0x80000000000000096d9f06dd800000000000000bd9454f3c7ffffffffffffffe27bd1e12 <|
  consChunk 288 0x80000000000000053d24db2e800000000000000513e5b0f07ffffffffffffffd31764f31 <|
  consChunk 288 0x80000000009e2810f9ded76280000000047d48bfb3730b358000000000000004a83b10d7 <|
  consChunk 288 0x8000000000068c034cae42108000000000a94a4898f0ec858000000000c7dc2fd7fa0db3 <|
  consChunk 288 0x80000000000136b35d279d2880000000002959d34d7458e880000000006d383e40e25228 <|
  consChunk 288 0x800000000006f428cb03199480000000003b571c4a39047f8000000000156dd38578b8bc <|
  consChunk 288 0x80000000000a17e029bc4edc800000000019e22868a2f4b8800000000001e777e1fd9311 <|
  consChunk 288 0x800000000006ef7e23fe74a080000000000b371e4ab1a25880000000001cc916adc63c5b <|
  consChunk 288 0x800000000018d3701e6bd58b800000000009689f3f744f2480000000000160886534abf2 <|
  consChunk 288 0x800000000004bb3cf80858db800000000007efab5b87076080000000000e61258ef515fd <|
  consChunk 288 0x80000000000000007cdd89668000000000044dee1c156e7f80000000000d3eefd3172781 <|
  0x8000000000010500f1f0ec26800000000000833b43c318cf800000000000000008732b9c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `435` pass. -/
theorem node0435_first : firstCheck 435 node0435 = true := by
  cega

/-- The fields `13` to `24` of the node `435` pass. -/
theorem node0435_second : fieldsCheck 13 12 435 node0435 = true := by
  cega

/-- The stored value of the node `436`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0436 : ℕ :=
  consChunk 288 0x800000000000002599bd017f7fffffffffffffe562cd72ea8000000000000054134cb562 <|
  consChunk 288 0x7fffffffffffffe57452d85f8000000000000001e6d710647fffffffffffffddc80a7c00 <|
  consChunk 288 0x7ffffffffffffff3c9b6052b7ffffffffffffffe932aea4e800000000000000eb49fbe51 <|
  consChunk 288 0x7ffffffffffffffe3cae838b7ffffffffffffffb6658b39c8000000000000014490f316b <|
  consChunk 288 0x800000000000000c031cda958000000000000003b6b09e2f7ffffffffffffff275fe1350 <|
  consChunk 288 0x7fffffffffffffff18fa55638000000000000003da81b9b780000000000000089b2c2fb8 <|
  consChunk 288 0x80000000000000098ce3a314800000000000000c2e9edb807ffffffffffffffe4171af92 <|
  consChunk 288 0x800000000000000589d383da8000000000000004c6a21a667ffffffffffffffd6fbdc423 <|
  consChunk 288 0x80000000009bb01206d9f82e80000000047d2b883faabb9d8000000000000005120958f1 <|
  consChunk 288 0x800000000006c9fbf2778c508000000000a76e8e448c8d2d8000000000ca91ba120ceaac <|
  consChunk 288 0x80000000000123d35c318dec800000000027ca8cd60fc86e80000000006e59ab4b6876b8 <|
  consChunk 288 0x80000000000658cdae3166d480000000003aed4ea6d6555d800000000016bdb5e221d674 <|
  consChunk 288 0x80000000000a0d79240e787380000000001ad19bd2ee9dc2800000000002169d0db9189b <|
  consChunk 288 0x8000000000074b75e976aa1080000000000ae490e131392e80000000001c0b43b4367d4e <|
  consChunk 288 0x8000000000194f6201cc5fb48000000000094786758c6483800000000001634ad275dd3b <|
  consChunk 288 0x800000000004320f0cd4c0b9800000000007d16e483ec15e80000000000e393e912ae46c <|
  consChunk 288 0x80000000000000007efd532d800000000004b6a4152f642e80000000000d970845ca07e6 <|
  0x800000000001052ff4c885fd8000000000008364a3fdda728000000000000000088999fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `436` pass. -/
theorem node0436_first : firstCheck 436 node0436 = true := by
  cega

/-- The fields `13` to `24` of the node `436` pass. -/
theorem node0436_second : fieldsCheck 13 12 436 node0436 = true := by
  cega

/-- The stored value of the node `437`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0437 : ℕ :=
  consChunk 288 0x80000000000000268d4894317fffffffffffffe51a1bafd38000000000000055b7f82fbf <|
  consChunk 288 0x7fffffffffffffe4d79102c0800000000000000256425a977fffffffffffffdd52b2316a <|
  consChunk 288 0x7ffffffffffffff32dcc39bb7ffffffffffffffeb2fd7fa4800000000000000ea1f80529 <|
  consChunk 288 0x7ffffffffffffffdee4b713d7ffffffffffffffbbf10f78780000000000000148df36e35 <|
  consChunk 288 0x800000000000000bff676ff48000000000000003b521aa617ffffffffffffff1fbb07591 <|
  consChunk 288 0x7ffffffffffffffea195a41b80000000000000042d9e457780000000000000089a99c279 <|
  consChunk 288 0x8000000000000009a8dfcb3c800000000000000c818b83a57ffffffffffffffe5bc7c1d1 <|
  consChunk 288 0x8000000000000005d64d7a5a80000000000000047502a0997ffffffffffffffdb25b927a <|
  consChunk 288 0x8000000000993e27cbd8f6e480000000047d10e2c6cd105f80000000000000057bf70f94 <|
  consChunk 288 0x800000000007159532a793bc8000000000a58a03cf36660d8000000000cd43214e770323 <|
  consChunk 288 0x800000000001129fc797bf858000000000263e726996cdfb80000000006f707fdc61f30c <|
  consChunk 288 0x800000000005c966427bd70080000000003a71d8f4e1f31780000000001814bbcc091eea <|
  consChunk 288 0x80000000000a0366a2a6502180000000001bbad43a0edc558000000000024b22e69781d1 <|
  consChunk 288 0x800000000007ad551150e13b80000000000a9104a6278d7d80000000001b44ad40556e4a <|
  consChunk 288 0x800000000019bcba43460918800000000009264feacbfea4800000000001740564ee9b84 <|
  consChunk 288 0x800000000003b21a57317bed800000000007b8cec3fab50d80000000000e0a56eefdb368 <|
  consChunk 288 0x8000000000000000812840df80000000000522bc44db205880000000000ded550ddf51a7 <|
  0x800000000001055f1a60e4c4800000000000838e248b5a06800000000000000008a024e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `437` pass. -/
theorem node0437_first : firstCheck 437 node0437 = true := by
  cega

/-- The fields `13` to `24` of the node `437` pass. -/
theorem node0437_second : fieldsCheck 13 12 437 node0437 = true := by
  cega

/-- The stored value of the node `438`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0438 : ℕ :=
  consChunk 288 0x800000000000002785a7e8467fffffffffffffe4d4e6984e80000000000000575dd887e6 <|
  consChunk 288 0x7fffffffffffffe43b494a7e8000000000000002c87c36997fffffffffffffdcdd8a4d6f <|
  consChunk 288 0x7ffffffffffffff28e57e4d27ffffffffffffffed4c2d587800000000000000e8a661c6f <|
  consChunk 288 0x7ffffffffffffffd9e477aec7ffffffffffffffc1be624b08000000000000014d07f7efa <|
  consChunk 288 0x800000000000000bf68f90f38000000000000003b3be10277ffffffffffffff182308f61 <|
  consChunk 288 0x7ffffffffffffffe26ee2e5880000000000000048397ede38000000000000008973d5f05 <|
  consChunk 288 0x8000000000000009c177637e800000000000000cd1cc38f57ffffffffffffffe76bc624d <|
  consChunk 288 0x80000000000000062256c00d80000000000000041f1c99157ffffffffffffffdf953ab23 <|
  consChunk 288 0x800000000096d0d54483b44580000000047cf48a4d5728db8000000000000005e5c1c100 <|
  consChunk 288 0x8000000000076ea0b19e62b88000000000a39e7f6cf673038000000000cff24607591f0a <|
  consChunk 288 0x800000000001031d2a5672d1800000000024b570e6f290468000000000707b42867e7620 <|
  consChunk 288 0x80000000000546934d69239a800000000039e5aaf89f0d46800000000019729aba39d4a8 <|
  consChunk 288 0x800000000009f9a6fb91985f80000000001c9cb07f1c62dc80000000000284cc983c355c <|
  consChunk 288 0x800000000008150db4ae61ee80000000000a3cbbf18d410b80000000001a75deda1230c1 <|
  consChunk 288 0x80000000001a1afb6b6c29ad8000000000090500e8741ef880000000000192566b21de5d <|
  consChunk 288 0x8000000000033bf60b9f4127800000000007a66ff20a9c2f80000000000dd4c13d48d485 <|
  consChunk 288 0x8000000000000000835e863d800000000005913f89a3904a80000000000e412a24826f2d <|
  0x800000000001058e0984925e80000000000083b76a4d4095800000000000000008b6d27a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `438` pass. -/
theorem node0438_first : firstCheck 438 node0438 = true := by
  cega

/-- The fields `13` to `24` of the node `438` pass. -/
theorem node0438_second : fieldsCheck 13 12 438 node0438 = true := by
  cega

/-- The stored value of the node `439`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0439 : ℕ :=
  consChunk 288 0x800000000000002882a44f407fffffffffffffe492fb121e80000000000000590527d1d1 <|
  consChunk 288 0x7fffffffffffffe39f6da5bf80000000000000033db268477fffffffffffffdc68d10c31 <|
  consChunk 288 0x7ffffffffffffff1eb87adfd7ffffffffffffffef874396a800000000000000e6df2eb9a <|
  consChunk 288 0x7ffffffffffffffd4ca9990f7ffffffffffffffc7ced3848800000000000001510762520 <|
  consChunk 288 0x800000000000000be87ca7d78000000000000003b28ef2447ffffffffffffff109a11560 <|
  consChunk 288 0x7ffffffffffffffda93010988000000000000004dc5ab974800000000000000891116c89 <|
  consChunk 288 0x8000000000000009d68b1c56800000000000000d1f138fd77ffffffffffffffe9250426b <|
  consChunk 288 0x80000000000000066db8ace28000000000000003c503528d7ffffffffffffffe44b1b23d <|
  consChunk 288 0x8000000000946695b6ba06c780000000047cd1e79711486580000000000000064f29a570 <|
  consChunk 288 0x800000000007d4d6591b803e8000000000a1adf4869fb1fa8000000000d2a14d933c85c5 <|
  consChunk 288 0x800000000000f551b832619d8000000000232f719df79d4f800000000071785bb4d20e1d <|
  consChunk 288 0x800000000004d0e644f4aad980000000003949c9a33f56ab80000000001ad71b3a55e46d <|
  consChunk 288 0x800000000009f0389dea306c80000000001d760df63db172800000000002c35209a09315 <|
  consChunk 288 0x800000000008828c3f6d44bc800000000009e7fbc4cf53d98000000000199f69e385317c <|
  consChunk 288 0x80000000001a69c30df208af800000000008e39e84f532f2800000000001bdd0ca0fa878 <|
  consChunk 288 0x800000000002d024e8ce18178000000000079aecd29bd12080000000000d98d90221db91 <|
  consChunk 288 0x800000000000000085a057e8800000000006013219b8cf9a80000000000e91da94813a4c <|
  0x80000000000105bc6ea4048180000000000083e01faa3c53800000000000000008cda8a6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `439` pass. -/
theorem node0439_first : firstCheck 439 node0439 = true := by
  cega

/-- The fields `13` to `24` of the node `439` pass. -/
theorem node0439_second : fieldsCheck 13 12 439 node0439 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
