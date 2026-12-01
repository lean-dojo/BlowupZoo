/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0849
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6888` to `6895` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6888` to `6895`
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

* `node6888` to `node6895`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6888_first`, `_second` to `node6895_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6888`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6888 : ℕ :=
  consChunk 288 0x7ffffffffffffdadaeec0f0a7ffffffffffffa43c6afc19680000000000000fb180e83bc <|
  consChunk 288 0x7ffffffffffffe4d850ee1c4800000000000014f1ec9c0df80000000000002a220ac86e5 <|
  consChunk 288 0x80000000000000efa7c248207fffffffffffff2d1891ba7680000000000000ae089a3c9e <|
  consChunk 288 0x7fffffffffffff8182a6bc94800000000000007993b362a27fffffffffffff7337b59895 <|
  consChunk 288 0x8000000000000068d7369e0b800000000000004c769326d87fffffffffffffd7ad8e316c <|
  consChunk 288 0x7ffffffffffffffbb70a1f3c7fffffffffffffb59cb952638000000000000015173fcdcf <|
  consChunk 288 0x8000000000000002dbc162427fffffffffffffbd5334dcd0800000000000002fd2400d83 <|
  consChunk 288 0x800000000000002c4fa03e0180000000000000170af4558a800000000000002a89a233ad <|
  consChunk 288 0x800000000a509d11d1169625800000000179e73b499e1bad800000000000000de26e4a9c <|
  consChunk 288 0x8000000001053b1d493657ef8000000001dce7dfea0516db8000000002d20fd49f042d91 <|
  consChunk 288 0x800000000017dd572e61801f80000000005ec7a929f863a98000000000be525b625412a4 <|
  consChunk 288 0x8000000000173817b65b3bd8800000000025f3cea376bf318000000000443a99017e789b <|
  consChunk 288 0x80000000000632bc8abfd3a680000000000eaf433211b0f180000000000709d4ab5cac81 <|
  consChunk 288 0x800000000007c635b2d30648800000000000f9b570032e968000000000099230e4c761a8 <|
  consChunk 288 0x8000000000032a2bec529c9b800000000003436d593df7eb80000000000270e1a6334447 <|
  consChunk 288 0x80000000000073ad0b2ad55780000000000468aa87e0afda8000000000007a72c1bfc2a8 <|
  consChunk 288 0x800000000000003bd4a677ed80000000000099589be811ca800000000001bb6b91533d87 <|
  0x8000000000016ac2e3178a61800000000000f63289ddccc78000000000000000498508af

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6888` pass. -/
theorem node6888_first : firstCheck 6888 node6888 = true := by
  cega

/-- The fields `13` to `24` of the node `6888` pass. -/
theorem node6888_second : fieldsCheck 13 12 6888 node6888 = true := by
  cega

/-- The stored value of the node `6889`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6889 : ℕ :=
  consChunk 288 0x7ffffffffffffdaa1e7e251c7ffffffffffffa3546da6e8980000000000000fba5c137d9 <|
  consChunk 288 0x7ffffffffffffe491a52492d8000000000000150fcc0a39080000000000002a93085f9fd <|
  consChunk 288 0x80000000000000f1ae88fd897fffffffffffff2a3932e87880000000000000aed35bc56f <|
  consChunk 288 0x7fffffffffffff7f18ebc7298000000000000079e98ee4327fffffffffffff71dd1808d8 <|
  consChunk 288 0x800000000000006975882aab800000000000004d660f23e77fffffffffffffd7b5e0b980 <|
  consChunk 288 0x7ffffffffffffffb6c7064877fffffffffffffb4a0d5e86f8000000000000015ee4301d6 <|
  consChunk 288 0x800000000000000261faf54a7fffffffffffffbcfc14c1cb800000000000003063982b25 <|
  consChunk 288 0x800000000000002c853e1c5e8000000000000017aa07fdc2800000000000002b17ba7206 <|
  consChunk 288 0x800000000a757379fd47c4a980000000018202dca0423e15800000000000000e370fb39e <|
  consChunk 288 0x8000000001099ba198039b558000000001e331c7ac5bcc3c8000000002ddf053563f9d4e <|
  consChunk 288 0x80000000001823fdf93e703a8000000000607055090d2b7c8000000000c0c720f4c8d4be <|
  consChunk 288 0x800000000017812fa67338de8000000000269ae111a547ef8000000000451d4f4cde4799 <|
  consChunk 288 0x80000000000649db5620a8c580000000000ef97ff263514380000000000728b61377ddde <|
  consChunk 288 0x800000000007e88d3796cc0f800000000001011a1c4d22be800000000009a817ee742eb0 <|
  consChunk 288 0x8000000000032f9d6e9644f88000000000034f47aa024def8000000000027e3cceeeabea <|
  consChunk 288 0x80000000000077948954c0b68000000000047d6b83498a198000000000007e8cb96d63d6 <|
  consChunk 288 0x800000000000003d3630d0828000000000009df3d1a0d87e800000000001bef21775f437 <|
  0x8000000000016c6b9c4bc712800000000000f896f6d7f054800000000000000049be847b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6889` pass. -/
theorem node6889_first : firstCheck 6889 node6889 = true := by
  cega

/-- The fields `13` to `24` of the node `6889` pass. -/
theorem node6889_second : fieldsCheck 13 12 6889 node6889 = true := by
  cega

/-- The stored value of the node `6890`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6890 : ℕ :=
  consChunk 288 0x7ffffffffffffda6aa96fd6e7ffffffffffffa26ca8d0af580000000000000fc14c17e56 <|
  consChunk 288 0x7ffffffffffffe44addad7f08000000000000152c90ec96680000000000002b0452df37b <|
  consChunk 288 0x80000000000000f3b1e6254f7fffffffffffff2751d01b2080000000000000af93a32548 <|
  consChunk 288 0x7fffffffffffff7ca2990ca3800000000000007a362929ea7fffffffffffff7082c3114e <|
  consChunk 288 0x800000000000006a0f0d839b800000000000004e5741d00e7fffffffffffffd7c23fe92d <|
  consChunk 288 0x7ffffffffffffffb202750df7fffffffffffffb3a25d38bf8000000000000016cc611950 <|
  consChunk 288 0x8000000000000001e1b8c0157fffffffffffffbca918817e8000000000000030f65a0436 <|
  consChunk 288 0x800000000000002cb7fe33ae80000000000000184d6b9782800000000000002ba7a06cd0 <|
  consChunk 288 0x800000000a9af3beaefb10e380000000018a55d0eb377e60800000000000000e8e0bf6db <|
  consChunk 288 0x80000000010e16442f68d3f88000000001e997ca86b57a138000000002ea15f5234c000b <|
  consChunk 288 0x8000000000186b8260f99e028000000000622349c1ddbd388000000000c3472a556ed4dc <|
  consChunk 288 0x800000000017cbf4b5829a2580000000002745eb40dd72f480000000004604794b76cbc9 <|
  consChunk 288 0x800000000006615dd17854b080000000000f45a5ebbc6ccc80000000000748301e3476fc <|
  consChunk 288 0x8000000000080ba0ff65519580000000000108b8e737c22e800000000009be6a1cb627ee <|
  consChunk 288 0x80000000000335294cb8a4858000000000035b52988186cd8000000000028befd6c04fb5 <|
  consChunk 288 0x8000000000007b9c4cd6371980000000000492a0e59c58d080000000000082d532aebb91 <|
  consChunk 288 0x800000000000003ea11a6429800000000000a2b09604dbc5800000000001c286cc7d4b48 <|
  0x8000000000016e18cecffd53800000000000fb04f9dabe00800000000000000049f806ce

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6890` pass. -/
theorem node6890_first : firstCheck 6890 node6890 = true := by
  cega

/-- The fields `13` to `24` of the node `6890` pass. -/
theorem node6890_second : fieldsCheck 13 12 6890 node6890 = true := by
  cega

/-- The stored value of the node `6891`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6891 : ℕ :=
  consChunk 288 0x7ffffffffffffda3549550837ffffffffffffa18537bc33780000000000000fc63d104ca <|
  consChunk 288 0x7ffffffffffffe403fb5067a8000000000000154830e68c880000000000002b75e6f6287 <|
  consChunk 288 0x80000000000000f5b1d01b1c7fffffffffffff246244e53680000000000000b0493eee39 <|
  consChunk 288 0x7fffffffffffff7a1f3cd022800000000000007a7951b7f97fffffffffffff6f288d4ff9 <|
  consChunk 288 0x800000000000006aa3ab10bf800000000000004f4a1839347fffffffffffffd7d2980a56 <|
  consChunk 288 0x7ffffffffffffffad25554e57fffffffffffffb2a135358d8000000000000017b1ed6fbc <|
  consChunk 288 0x80000000000000015aa228177fffffffffffffbc5a5dc70080000000000000318a7f1516 <|
  consChunk 288 0x800000000000002ce7bad4fb8000000000000018f52369dc800000000000002c396d925d <|
  consChunk 288 0x800000000ac1247317494306800000000192e240acebe603800000000000000ee7884ec5 <|
  consChunk 288 0x800000000112ac58de2b8fe18000000001f01b6e7aaaf95a8000000002f683dcb2de0c5a <|
  consChunk 288 0x800000000018b3f240db4d9b800000000063e11de0721b318000000000c5d335ffa99fbd <|
  consChunk 288 0x800000000018188d8e8cc9ef800000000027f52fe5dde7c9800000000046f0715b47cb6a <|
  consChunk 288 0x8000000000067945b2fda17380000000000f93d2e011a07b800000000007684c85076b43 <|
  consChunk 288 0x8000000000082f7b449b0f62800000000001109322be847b800000000009d536b0680f16 <|
  consChunk 288 0x8000000000033ad54259ab75800000000003678eef6e42148000000000029a0097f2f1c5 <|
  consChunk 288 0x8000000000007fc4d70bad67800000000004a8506176ed09800000000000874dc36d285e <|
  consChunk 288 0x800000000000004015abd3f1800000000000a78f91542199800000000001c62b3acf426f <|
  0x8000000000016fca45a477ce800000000000fd7c5fd111d180000000000000004a31acc8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6891` pass. -/
theorem node6891_first : firstCheck 6891 node6891 = true := by
  cega

/-- The fields `13` to `24` of the node `6891` pass. -/
theorem node6891_second : fieldsCheck 13 12 6891 node6891 = true := by
  cega

/-- The stored value of the node `6892`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6892 : ℕ :=
  consChunk 288 0x7ffffffffffffda01e67f0577ffffffffffffa09e3f9d1ab80000000000000fc9128ff41 <|
  consChunk 288 0x7ffffffffffffe3bd0557465800000000000015629a7190b80000000000002be7b9b414f <|
  consChunk 288 0x80000000000000f7ade778167fffffffffffff216a8b2cef80000000000000b0f3a11d76 <|
  consChunk 288 0x7fffffffffffff778e86dfab800000000000007ab299e85b7fffffffffffff6dce9695da <|
  consChunk 288 0x800000000000006b33181f3680000000000000503e8026dc7fffffffffffffd7e70814ba <|
  consChunk 288 0x7ffffffffffffffa83015d247fffffffffffffb19d5b3cc780000000000000189f2acc6c <|
  consChunk 288 0x8000000000000000cc6c7e017fffffffffffffbc1021705c80000000000000322001f723 <|
  consChunk 288 0x800000000000002d14453cf18000000000000019a1456705800000000000002ccd2bb485 <|
  consChunk 288 0x800000000ae80aa6fbac4bbf80000000019ba9ef080c0887800000000000000f439cab8c <|
  consChunk 288 0x8000000001175ec92e33e1828000000001f6bd99aa88ef388000000003033c5bceb8b692 <|
  consChunk 288 0x800000000018fd531d3e5f46800000000065aa3097127d7b8000000000c86ba969d37119 <|
  consChunk 288 0x800000000018670f0d495662800000000028a8d3ea27d7e9800000000047e1655ab003cd <|
  consChunk 288 0x800000000006919519a706c680000000000fe418799675f1800000000007890f87e232ff <|
  consChunk 288 0x8000000000085421e27653e380000000000118aaaececbb5800000000009ec849f66ad1e <|
  consChunk 288 0x80000000000340a3e7e3902e80000000000373fdb7d20735800000000002a8722a33496e <|
  consChunk 288 0x800000000000840f0beec77d800000000004be7d79a8a6fd8000000000008bf876122461 <|
  consChunk 288 0x800000000000004194303dbb800000000000ac919f1b3df2800000000001c9e05234eee9 <|
  0x800000000001718020448d78800000000000fffd6fb7d53680000000000000004a6b6f9d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6892` pass. -/
theorem node6892_first : firstCheck 6892 node6892 = true := by
  cega

/-- The fields `13` to `24` of the node `6892` pass. -/
theorem node6892_second : fieldsCheck 13 12 6892 node6892 = true := by
  cega

/-- The stored value of the node `6893`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6893 : ℕ :=
  consChunk 288 0x7ffffffffffffd9d0a9f5b187ffffffffffff9fb7f0db17f80000000000000fc9a6acd66 <|
  consChunk 288 0x7ffffffffffffe3760a706ee8000000000000157bb3ec7f980000000000002c59b7864b8 <|
  consChunk 288 0x80000000000000f9a56b15977fffffffffffff1e6ac0791180000000000000b191d3031d <|
  consChunk 288 0x7fffffffffffff74f04d2e0b800000000000007ae14b8aad7fffffffffffff6c7551a121 <|
  consChunk 288 0x800000000000006bbcd823d3800000000000005134689f177fffffffffffffd7ffe8513b <|
  consChunk 288 0x7ffffffffffffffa320e8ef17fffffffffffffb096e765e580000000000000199448ca00 <|
  consChunk 288 0x800000000000000036dd1c697fffffffffffffbbcac3fbdc8000000000000032b6df1ba0 <|
  consChunk 288 0x800000000000002d3d64d4e5800000000000001a51fbc735800000000000002d62d2aea1 <|
  consChunk 288 0x800000000b0fa9b9c91d81eb8000000001a4ae35a0ff27d1800000000000000fa25178b6 <|
  consChunk 288 0x80000000011c2e0964b711168000000001fd7e821d71f69680000000031040de9ca5032d <|
  consChunk 288 0x80000000001947a1441094398000000000677ea3deeb68ae8000000000cb108855feb09d <|
  consChunk 288 0x800000000018b77aa720b01a80000000002960db44636c57800000000048d75262925def <|
  consChunk 288 0x800000000006aa4e974f3c92800000000010367affba9616800000000007aa774fc146cb <|
  consChunk 288 0x8000000000087995d9a082ef8000000000012102012b686f80000000000a0451d86ef494 <|
  consChunk 288 0x80000000000346946e0328ad80000000000380a03eb8cba2800000000002b74497f995ca <|
  consChunk 288 0x800000000000887c3ec6c875800000000004d52941e156a780000000000090d7d37713ac <|
  consChunk 288 0x80000000000000431cf554b7800000000000b1b7d7b429b8800000000001cda65d4a0894 <|
  0x800000000001733aa81934c68000000000010288ab18398d80000000000000004b625c34

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6893` pass. -/
theorem node6893_first : firstCheck 6893 node6893 = true := by
  cega

/-- The fields `13` to `24` of the node `6893` pass. -/
theorem node6893_second : fieldsCheck 13 12 6893 node6893 = true := by
  cega

/-- The stored value of the node `6894`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6894 : ℕ :=
  consChunk 288 0x7ffffffffffffd9a1c624cfc7ffffffffffff9ed2867190680000000000000fc7cac1f8e <|
  consChunk 288 0x7ffffffffffffe32f201cfb6800000000000015935c31c3e80000000000002ccbc4dda4f <|
  consChunk 288 0x80000000000000fb973f6dec7fffffffffffff1b63241c7c80000000000000b2227dcd4c <|
  consChunk 288 0x7fffffffffffff724487fc26800000000000007b046d6e4f7fffffffffffff6b1d7cd109 <|
  consChunk 288 0x800000000000006c403e1f8c80000000000000522bc1e02e7fffffffffffffd81dc52cd5 <|
  consChunk 288 0x7ffffffffffffff9df3fa76a7fffffffffffffaf8e0a54ad800000000000001a9165bfcd <|
  consChunk 288 0x7fffffffffffffff99c789337fffffffffffffbb8ac70d5180000000000000334f150b7e <|
  consChunk 288 0x800000000000002d62d81840800000000000001b07837b9d800000000000002dfa49d1b8 <|
  consChunk 288 0x800000000b380393c559922b8000000001adf01b14977036800000000000001003a0d482 <|
  consChunk 288 0x8000000001211a28703670278000000002045dc4e4c8c99e80000000031d920ccc048c0b <|
  consChunk 288 0x80000000001992d0ee377a168000000000695e6468017c748000000000cdc181d0c4d130 <|
  consChunk 288 0x80000000001909c128bf4fe180000000002a1d2d1e29c4f1800000000049d20b4bdb2033 <|
  consChunk 288 0x800000000006c37526089f7d8000000000108af307c7859e800000000007cc7ca1cd707e <|
  consChunk 288 0x8000000000089fd3e835c52e800000000001299c0fb0c28f80000000000a1c94869229d1 <|
  consChunk 288 0x8000000000034ca31b6b90738000000000038d780e09eb4c800000000002c6753f8b4bfe <|
  consChunk 288 0x8000000000008d0e285462c7800000000004ec52aa1e916480000000000095eed681eea3 <|
  consChunk 288 0x8000000000000044b04b7aeb800000000000b7038e35966d800000000001d17d1da0d22d <|
  0x80000000000174fa6e4231f9800000000001051ef74bdd8f80000000000000004c5e3c02

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6894` pass. -/
theorem node6894_first : firstCheck 6894 node6894 = true := by
  cega

/-- The fields `13` to `24` of the node `6894` pass. -/
theorem node6894_second : fieldsCheck 13 12 6894 node6894 = true := by
  cega

/-- The stored value of the node `6895`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6895 : ℕ :=
  consChunk 288 0x7ffffffffffffd975747aa317ffffffffffff9dee438e93980000000000000fc349c1c84 <|
  consChunk 288 0x7ffffffffffffe2e860c82d9800000000000015a96c9693b80000000000002d3dc05c692 <|
  consChunk 288 0x80000000000000fd8207ef7e7fffffffffffff18540e964a80000000000000b2a4060f26 <|
  consChunk 288 0x7fffffffffffff6f8b464b73800000000000007b1ad4fac67fffffffffffff69c80b37e2 <|
  consChunk 288 0x800000000000006cbc7980d48000000000000053247cca3d7fffffffffffffd8414f36e4 <|
  consChunk 288 0x7ffffffffffffff98a415b077fffffffffffffae8305fa77800000000000001b9694d598 <|
  consChunk 288 0x7ffffffffffffffef507ed5b7fffffffffffffbb50c486668000000000000033e8a41ac6 <|
  consChunk 288 0x800000000000002d8456eaeb800000000000001bc226c43d800000000000002e936cd49f <|
  consChunk 288 0x800000000b61193a8118bcf08000000001b7707fa9e20b598000000000000010677b023f <|
  consChunk 288 0x80000000012622f7bf4603ae80000000020b5aa01bc6eb5480000000032b301a60518f48 <|
  consChunk 288 0x800000000019ded127bd733a80000000006b493ddc34e2a08000000000d07e104f70798f <|
  consChunk 288 0x8000000000195dc93b735bae80000000002add9e81d553ca80000000004ad148b7e8ef39 <|
  consChunk 288 0x800000000006dd0c0abaf1a4800000000010e171d273adc3800000000007ef14c1ea5b83 <|
  consChunk 288 0x800000000008c6d618f10193800000000001327c2205aa4f80000000000a353e1259f037 <|
  consChunk 288 0x80000000000352ca7318fbcd8000000000039a86d9e4277d800000000002d5ffcec3e933 <|
  consChunk 288 0x80000000000091c6c8a11e2e80000000000503f746cf20778000000000009b40ccbfaf9d <|
  consChunk 288 0x80000000000000464e85dbc7800000000000bc764308bdc9800000000001d56408b66310 <|
  0x80000000000176bed1710ca180000000000107bf9be8f5b780000000000000004d5e6718

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6895` pass. -/
theorem node6895_first : firstCheck 6895 node6895 = true := by
  cega

/-- The fields `13` to `24` of the node `6895` pass. -/
theorem node6895_second : fieldsCheck 13 12 6895 node6895 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
