/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0512
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4192` to `4199` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4192` to `4199`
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

* `node4192` to `node4199`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4192_first`, `_second` to `node4199_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4192`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4192 : ℕ :=
  consChunk 288 0x7ffffffffffffc93de6608997ffffffffffffc1d110b7f1580000000000003e1d06f86ce <|
  consChunk 288 0x7ffffffffffffe5a4a986a33800000000000021503c14f8480000000000002a595cc97e0 <|
  consChunk 288 0x80000000000000ea9474b7da7fffffffffffff9b4b7c11dc8000000000000132e9a1cdf9 <|
  consChunk 288 0x7fffffffffffffbf9e6560f980000000000000789fc7099e7fffffffffffff55d70c905f <|
  consChunk 288 0x8000000000000057a5bd44658000000000000050434e63b97fffffffffffffa5333c7c7e <|
  consChunk 288 0x800000000000001b7ef695637fffffffffffffa685eaaa857fffffffffffffe7b827b320 <|
  consChunk 288 0x800000000000000fa71d05967fffffffffffffc75cc128ac800000000000003f7b053c22 <|
  consChunk 288 0x800000000000002bec2d02e18000000000000006e68eb188800000000000003dcb7ef4e9 <|
  consChunk 288 0x800000064a7bfe7bb7c4c1d380000006281f5d5ebd117b647ffffffffffffffc8a11152c <|
  consChunk 288 0x80000002158bb64946007c1f800000032db943f3053b02e5800000050dfca1a5bad29d5e <|
  consChunk 288 0x80000000165a6f743ddabb5b80000000ca5ab806ee5911a48000000163db62ab569cd8e5 <|
  consChunk 288 0x800000002359e25e257ad1978000000046348e0d64db5483800000007e4406ddc1431e33 <|
  consChunk 288 0x8000000009d1dce7b896bb1c80000000137e06f0f859f4da800000000ad0eabf543ea528 <|
  consChunk 288 0x800000000f0b884e38ed2fa78000000001512316baec22048000000010620250b40daa03 <|
  consChunk 288 0x8000000006360b5b5e31d20780000000085e7784d967ddfa80000000022d524b371e991a <|
  consChunk 288 0x80000000007e9ad32197f7378000000007be701fdb0c82df80000000010195da724a3759 <|
  consChunk 288 0x800000000000000018011bf280000000003c00d7f146bf0780000000044e17aa7c2f3106 <|
  0x800000000006722fcd8bbfac80000000000671b4a3a528e9800000000000000001cdd48f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4192` pass. -/
theorem node4192_first : firstCheck 4192 node4192 = true := by
  cega

/-- The fields `13` to `24` of the node `4192` pass. -/
theorem node4192_second : fieldsCheck 13 12 4192 node4192 = true := by
  cega

/-- The stored value of the node `4193`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4193 : ℕ :=
  consChunk 288 0x7ffffffffffffc9683f8f0a97ffffffffffffc1f3ac8b66780000000000003e01be1911c <|
  consChunk 288 0x7ffffffffffffe5d1b548a7080000000000002121fd290b680000000000002a2c3397959 <|
  consChunk 288 0x80000000000000e88eecdc977fffffffffffff9c2038c05c80000000000001307e17fc60 <|
  consChunk 288 0x7fffffffffffffc01efe13a98000000000000077b593c3e17fffffffffffff5752ff733c <|
  consChunk 288 0x80000000000000574fd5d292800000000000005030a37b3c7fffffffffffffa5b2152bf3 <|
  consChunk 288 0x800000000000001b7f2d025c7fffffffffffffa6dbc464797fffffffffffffe7d6719ff8 <|
  consChunk 288 0x800000000000000f5f2542df7fffffffffffffc789cd3f93800000000000003f0556732b <|
  consChunk 288 0x800000000000002b7806f0528000000000000006aee9c478800000000000003d5b9fb009 <|
  consChunk 288 0x8000000651c519bb3f9e93e7800000062ffbfc83609cd0827ffffffffffffffcacb869fc <|
  consChunk 288 0x800000021637a3533a560d14800000032fc4e4a8c3275e138000000512bb28fa9a77fadb <|
  consChunk 288 0x8000000016509588041ba64f80000000ca18fba337bc48d18000000163da72394680f202 <|
  consChunk 288 0x800000002344de2898e3cbae800000004602ee929fcdeb35800000007dfb911190655817 <|
  consChunk 288 0x8000000009e29e852ec6931780000000137873dd09dfca64800000000ac9734064772c5f <|
  consChunk 288 0x800000000f14e6fdc7d41b9c800000000152f12e3a19b665800000001064a1bb177ba2f5 <|
  consChunk 288 0x800000000637f1ccff26aa46800000000860abefc840ad7e80000000022c14f3df4aa70d <|
  consChunk 288 0x80000000007b789daf16b6fe8000000007be2e5f8118a2d38000000000fe993f1701df63 <|
  consChunk 288 0x8000000000000000182765e280000000003a1872a44a6b8780000000044b23632433b106 <|
  0x80000000000678334e0feb9480000000000677b8640d0e30800000000000000001d05fda

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4193` pass. -/
theorem node4193_first : firstCheck 4193 node4193 = true := by
  cega

/-- The fields `13` to `24` of the node `4193` pass. -/
theorem node4193_second : fieldsCheck 13 12 4193 node4193 = true := by
  cega

/-- The stored value of the node `4194`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4194 : ℕ :=
  consChunk 288 0x7ffffffffffffc9951d5d19e7ffffffffffffc219080cc4480000000000003de3c8d6b46 <|
  consChunk 288 0x7ffffffffffffe5fffecb1de800000000000020f221f18d9800000000000029fd056d96a <|
  consChunk 288 0x80000000000000e68112ce567fffffffffffff9cf912e477800000000000012e05488a4a <|
  consChunk 288 0x7fffffffffffffc0a04704dc8000000000000076c95350497fffffffffffff58d343f527 <|
  consChunk 288 0x8000000000000056f7d0ade580000000000000501988885b7fffffffffffffa63205e36a <|
  consChunk 288 0x800000000000001b7f1694067fffffffffffffa735d7ba907fffffffffffffe7f7796abe <|
  consChunk 288 0x800000000000000f1677af167fffffffffffffc7ba0f8a6b800000000000003e8b9803b3 <|
  consChunk 288 0x800000000000002b00eebcb3800000000000000677cb7309800000000000003ce77ac90a <|
  consChunk 288 0x8000000658f65326035cb4438000000637c4114c8598d16c7ffffffffffffffcce6b1af4 <|
  consChunk 288 0x8000000216d777d1b6f5e9628000000331bfa4a483f3714a800000051762bf6b83738e8a <|
  consChunk 288 0x800000001646502fe9b7462980000000c9d3213410c3d0c18000000163d16a2bf6745202 <|
  consChunk 288 0x80000000232ff5bbcf955e458000000045d0e9ee2c167c78800000007db14b3428a4b82d <|
  consChunk 288 0x8000000009f31f93e4ac4aa780000000137319cbfb8bb0b4800000000ac21475f3ec9836 <|
  consChunk 288 0x800000000f1e17b1857881208000000001549ed9032449d98000000010675dd2dc3d8dee <|
  consChunk 288 0x800000000639d08ca4456f7780000000086284473f69092980000000022adce0ec9153b4 <|
  consChunk 288 0x8000000000785769fef7484b8000000007bdb4c62ade53d38000000000fb850e9d3509b0 <|
  consChunk 288 0x8000000000000000184d6dca8000000000383f584c08196b800000000448094ea146cca2 <|
  0x8000000000067e29a76425e98000000000067daf0006492a800000000000000001d2e963

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4194` pass. -/
theorem node4194_first : firstCheck 4194 node4194 = true := by
  cega

/-- The fields `13` to `24` of the node `4194` pass. -/
theorem node4194_second : fieldsCheck 13 12 4194 node4194 = true := by
  cega

/-- The stored value of the node `4195`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4195 : ℕ :=
  consChunk 288 0x7ffffffffffffc9c480cbe567ffffffffffffc241254b54c80000000000003dc324b017a <|
  consChunk 288 0x7ffffffffffffe62f8429210800000000000020c0aba1c94800000000000029cbd28546e <|
  consChunk 288 0x80000000000000e46b046a8b7fffffffffffff9dd5fe6ed9800000000000012b7f54c44c <|
  consChunk 288 0x7fffffffffffffc12242d2338000000000000075db086fe17fffffffffffff5a57c7fcc1 <|
  consChunk 288 0x80000000000000569d9723b3800000000000004ffdf99eb47fffffffffffffa6b31cd003 <|
  consChunk 288 0x800000000000001b7e98435f7fffffffffffffa7943447827fffffffffffffe81b319200 <|
  consChunk 288 0x800000000000000ecd29cbaa7fffffffffffffc7ed9f6872800000000000003e0dd38e4b <|
  consChunk 288 0x800000000000002a86f38c8c800000000000000641457872800000000000003c6f1030ed <|
  consChunk 288 0x80000006601041223e54c8a1800000063f78223203dad5d07ffffffffffffffcef205448 <|
  consChunk 288 0x80000002176b977aeed55e688000000333a9f883843c00cc800000051bf3f563b39f9c2d <|
  consChunk 288 0x80000000163ba6b66722f16080000000c98965f51830be028000000163c0a038430ae119 <|
  consChunk 288 0x80000000231b359dc6bf78f280000000459e9b2d9b39549b800000007d65627be8e5bbdd <|
  consChunk 288 0x800000000a035f60f079ecf280000000136dfd65c22529c8800000000abad1e7e0c40929 <|
  consChunk 288 0x800000000f271be056ce5a758000000001562ac528f81c9a80000000106a39134a51e9d8 <|
  consChunk 288 0x80000000063ba82804ba57668000000008640104391e993c800000000229a99a77615c9a <|
  consChunk 288 0x800000000075384f6547b5328000000007bd044b96e878198000000000f859f3b2510d75 <|
  consChunk 288 0x8000000000000000187332f4800000000036762f8915cda0800000000444ca2e304ae045 <|
  0x800000000006841398f6451d800000000006839936fde927800000000000000001d57123

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4195` pass. -/
theorem node4195_first : firstCheck 4195 node4195 = true := by
  cega

/-- The fields `13` to `24` of the node `4195` pass. -/
theorem node4195_second : fieldsCheck 13 12 4195 node4195 = true := by
  cega

/-- The stored value of the node `4196`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4196 : ℕ :=
  consChunk 288 0x7ffffffffffffc9f66dbcd557ffffffffffffc26c095a4c780000000000003d9fcc3da8b <|
  consChunk 288 0x7ffffffffffffe660458532f8000000000000208d993574080000000000002998989dafe <|
  consChunk 288 0x80000000000000e24cc5ce0c7fffffffffffff9eb6f925fd8000000000000128ec41f7d5 <|
  consChunk 288 0x7fffffffffffffc1a4ff2e478000000000000074eaa40c647fffffffffffff5be08fdbe4 <|
  consChunk 288 0x80000000000000564105b15f800000000000004fddf16d817fffffffffffffa7357722ab <|
  consChunk 288 0x800000000000001b7d8eeb4b7fffffffffffffa7f6f1affc7fffffffffffffe8418871bd <|
  consChunk 288 0x800000000000000e83539c6b7fffffffffffffc8249c2054800000000000003d8c10e7ca <|
  consChunk 288 0x800000000000002a0a210ae980000000000000060b6bef6d800000000000003bf25a8bcd <|
  consChunk 288 0x800000066713b67b33d7ac8a800000064718ed4236c2b22f7ffffffffffffffd0ecd925c <|
  consChunk 288 0x8000000217f48308852a8b9c8000000335847b87af26e8dd80000005206f9128c2ebac02 <|
  consChunk 288 0x800000001630a202a945912f80000000c93c152df8aee6e78000000163a8801090446617 <|
  consChunk 288 0x800000002306acc7c84419f580000000456c22b3b9ff6e28800000007d180d94a9d01c22 <|
  consChunk 288 0x800000000a135d6f8b50cc218000000013692460310f154c800000000ab3afd1f145c5d2 <|
  consChunk 288 0x800000000f2ff5e16cd91332800000000157935161a4b85180000000106d36d032c13c89 <|
  consChunk 288 0x80000000063d79895524112580000000086522dea70df78a8000000002287a7f01883a32 <|
  consChunk 288 0x8000000000721c36ea3499d48000000007bc1e7958d436cb8000000000f518653336a8c1 <|
  consChunk 288 0x80000000000000001898b4b4800000000034bd813c5c80658000000004416716feb3d4e1 <|
  0x80000000000689f20600fdf08000000000068977ec2de699800000000000000001d7f70f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4196` pass. -/
theorem node4196_first : firstCheck 4196 node4196 = true := by
  cega

/-- The fields `13` to `24` of the node `4196` pass. -/
theorem node4196_second : fieldsCheck 13 12 4196 node4196 = true := by
  cega

/-- The stored value of the node `4197`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4197 : ℕ :=
  consChunk 288 0x7ffffffffffffca2ae9d074d7ffffffffffffc299bb1ff4980000000000003d79b857f65 <|
  consChunk 288 0x7ffffffffffffe6924446b3780000000000002058e849d338000000000000296353f19df <|
  consChunk 288 0x80000000000000e0264a64d87fffffffffffff9f9c071a0280000000000001264c03a616 <|
  consChunk 288 0x7fffffffffffffc2289141738000000000000073f80b24d27fffffffffffff5d6daeaf4c <|
  consChunk 288 0x8000000000000055e1f059d4800000000000004fb96a2c0a7fffffffffffffa7b93c2369 <|
  consChunk 288 0x800000000000001b7bd1f36d7fffffffffffffa85e2c8e127fffffffffffffe86a694dbc <|
  consChunk 288 0x800000000000000e390eee6e7fffffffffffffc85f29da63800000000000003d06572ee8 <|
  consChunk 288 0x80000000000000298a8123708000000000000005d654749c800000000000003b71519c08 <|
  consChunk 288 0x800000066e01919de215f282800000064ea73b2ab663b1037ffffffffffffffd2d67528d <|
  consChunk 288 0x800000021872c0988df2422d80000003374fd05ce1add03f8000000524d6636e40de4f8b <|
  consChunk 288 0x8000000016254b3341449f4e80000000c8eb7c3603de1735800000016389792e5ecc10bd <|
  consChunk 288 0x8000000022f26a116619ef03800000004539a1135ea4ec8c800000007cc984231a3ee73c <|
  consChunk 288 0x800000000a231969be46248680000000136494371e183383800000000aacb2551a20d600 <|
  consChunk 288 0x800000000f38a82fd9e679c0800000000158d6da3929d5518000000010705a423526f72a <|
  consChunk 288 0x80000000063f45ac3b9cfe0e800000000865eaba3c3f7fea8000000002274edf9a0979e0 <|
  consChunk 288 0x80000000006f041027d10cc38000000007bb050231caaac78000000000f1c0e8ea6ba4c8 <|
  consChunk 288 0x800000000000000018bdf26480000000003315d28caee98180000000043de13c774a63cc <|
  0x8000000000068fc5c2ec7ce38000000000068f4bf3fdade6800000000000000001da7b1e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4197` pass. -/
theorem node4197_first : firstCheck 4197 node4197 = true := by
  cega

/-- The fields `13` to `24` of the node `4197` pass. -/
theorem node4197_second : fieldsCheck 13 12 4197 node4197 = true := by
  cega

/-- The stored value of the node `4198`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4198 : ℕ :=
  consChunk 288 0x7ffffffffffffca61fad945a7ffffffffffffc2ca41b402880000000000003d50e1aa2b3 <|
  consChunk 288 0x7ffffffffffffe6c5820ae9280000000000002022964aabc8000000000000292c008bbab <|
  consChunk 288 0x80000000000000ddf781ac467fffffffffffffa0852dab8980000000000001239e89cbc7 <|
  consChunk 288 0x7fffffffffffffc2ad1080398000000000000073031f37367fffffffffffff5eff3b9442 <|
  consChunk 288 0x80000000000000558028cb7c800000000000004f905eb93c7fffffffffffffa83e962dc2 <|
  consChunk 288 0x800000000000001b7937320c7fffffffffffffa8ca022fc67fffffffffffffe895bdf23d <|
  consChunk 288 0x800000000000000dee7627147fffffffffffffc89d6d58f2800000000000003c7cae2454 <|
  consChunk 288 0x8000000000000029081e541e8000000000000005a214c681800000000000003aebed91f5 <|
  consChunk 288 0x8000000674da8960afceca9e800000065623affdb0b5a6907ffffffffffffffd4ae22edc <|
  consChunk 288 0x8000000218e6c2fbc1548c7080000003390c805cf7b3377380000005292919bf05e71826 <|
  consChunk 288 0x800000001619aa2e276b1b3a80000000c897de114f5fcedb800000016363ebde0efbade2 <|
  consChunk 288 0x8000000022de79a2f9a2a91c80000000450731e247359eed800000007c79f618adf8d6a0 <|
  consChunk 288 0x800000000a32930a97585c8580000000136050f09da029a3800000000aa5dcaed2b4de4a <|
  consChunk 288 0x800000000f4134a4fb4b7af3800000000159f40b4ba2c55d800000001073a59789c5cd9c <|
  consChunk 288 0x8000000006410d4d3c12d1a3800000000866598c687e69348000000002262620b18c9dd3 <|
  consChunk 288 0x80000000006bf0fffa6eba378000000007b9b95001ac51128000000000ee5452fbd82dc9 <|
  consChunk 288 0x800000000000000018e2eb628000000000317fb885a10e7380000000043a39b46fd8bc6f <|
  0x800000000006958f685415e68000000000069515e707c06a800000000000000001dcfd48

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4198` pass. -/
theorem node4198_first : firstCheck 4198 node4198 = true := by
  cega

/-- The fields `13` to `24` of the node `4198` pass. -/
theorem node4198_second : fieldsCheck 13 12 4198 node4198 = true := by
  cega

/-- The stored value of the node `4199`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4199 : ℕ :=
  consChunk 288 0x7ffffffffffffca9ba5394fa7ffffffffffffc2fda2a860480000000000003d2542589aa <|
  consChunk 288 0x7ffffffffffffe6f9ff84f2380000000000001feaa1b1247800000000000028f29bade32 <|
  consChunk 288 0x80000000000000dbc064dc1c7fffffffffffffa1726e3c878000000000000120e3d01d0b <|
  consChunk 288 0x7fffffffffffffc3329117f180000000000000720bc750b87fffffffffffff6095461123 <|
  consChunk 288 0x80000000000000551b850096800000000000004f62cbaf997fffffffffffffa8c5ab1daa <|
  consChunk 288 0x800000000000001b75972e247fffffffffffffa93a8c153e7fffffffffffffe8c370910c <|
  consChunk 288 0x800000000000000da3a2dc587fffffffffffffc8df875bf4800000000000003bef1f79bd <|
  consChunk 288 0x80000000000000288306137f80000000000000056ec12f0d800000000000003a622a874e <|
  consChunk 288 0x800000067b9f0294113777bc800000065d8ea4122d203ca57ffffffffffffffd67342678 <|
  consChunk 288 0x800000021950d55a1abec32f800000033abae080114d58c4800000052d6818bca8b83c97 <|
  consChunk 288 0x80000000160dc47688c8545b80000000c841695d001987d480000001633819b3403232df <|
  consChunk 288 0x8000000022cae2fdcb1816038000000044d4e7a505d17f1d800000007c2984bd323c7535 <|
  consChunk 288 0x800000000a41ca06aa18f91880000000135c5c3198bff720800000000a9f30a1f641e224 <|
  consChunk 288 0x800000000f499bd4f0bff7d880000000015aea22620cae2d800000001077193d0cad1921 <|
  consChunk 288 0x800000000642d0a4c620d6cd80000000086670412d737292800000000224ffd7b7eacd98 <|
  consChunk 288 0x800000000068e47e5d20f4b68000000007b83c215052d86e8000000000ead3f3a2e2e320 <|
  consChunk 288 0x800000000000000019079f1180000000002ffbe0ee8c480380000000043671427d5f4886 <|
  0x8000000000069b4f1d5422678000000000069ad5ec6786f1800000000000000001df7d82

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4199` pass. -/
theorem node4199_first : firstCheck 4199 node4199 = true := by
  cega

/-- The fields `13` to `24` of the node `4199` pass. -/
theorem node4199_second : fieldsCheck 13 12 4199 node4199 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
