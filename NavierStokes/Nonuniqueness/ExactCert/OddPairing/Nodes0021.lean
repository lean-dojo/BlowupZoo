/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0009
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `168` to `175` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `168` to `175`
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

* `node0168` to `node0175`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0168_first`, `_second` to `node0175_first`, `_second`: the two tests of a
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

/-- The stored value of the node `168`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0168 : ℕ :=
  consChunk 288 0x800000000000002a8c046b398000000000000037c883fa957fffffffffffffc70e742c95 <|
  consChunk 288 0x8000000000000003486b66a77ffffffffffffff1e8c007287fffffffffffffe4d9ff4841 <|
  consChunk 288 0x800000000000000aec1705927ffffffffffffffcad820dad8000000000000004d3ea5aa1 <|
  consChunk 288 0x7ffffffffffffffa2ccbfbf0800000000000000bc0960cb27ffffffffffffff30642aa5d <|
  consChunk 288 0x8000000000000004360e8e5180000000000000026c3cda4f7ffffffffffffff638abe92c <|
  consChunk 288 0x800000000000000196ab593480000000000000012300d2f9800000000000000642d5e315 <|
  consChunk 288 0x7fffffffffffffffd8c6d34f800000000000000296aa6c727ffffffffffffff8f0695b64 <|
  consChunk 288 0x7ffffffffffffff8ba86de15800000000000000163465e737ffffffffffffff8de9b95aa <|
  consChunk 288 0x80000000025560a0b54c8f7380000000027283d78668b4b27ffffffffffffffcf773bb19 <|
  consChunk 288 0x80000000002c445ec9bb20e380000000008d201e7871f73380000000015fa80a4612e77b <|
  consChunk 288 0x800000000006d9df1bdba21580000000001d15ba5387cf0a800000000013bd97ae1e0519 <|
  consChunk 288 0x800000000029a8208f0d22ad8000000000390e3b1690353980000000003554a3b53d67d1 <|
  consChunk 288 0x80000000001b3e51d1051b5980000000001ae1651e5630d9800000000008ed0396494523 <|
  consChunk 288 0x800000000008111d3d2d44fd800000000008704522799aa9800000000008123217a53ba7 <|
  consChunk 288 0x800000000009aeb9fbbf4e16800000000010bea2aee6ec9680000000000479e1d2d410db <|
  consChunk 288 0x800000000003da2cff561e6d80000000001bfe4bbb2b29e480000000000525cc8887e0cd <|
  consChunk 288 0x800000000000000016c5e285800000000005227096f660af80000000001ca802560c181e <|
  0x8000000000003f4e0769ccfa8000000000003ff189c138348000000000000000017d6daf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `168` pass. -/
theorem node0168_first : firstCheck 168 node0168 = true := by
  cega

/-- The fields `13` to `24` of the node `168` pass. -/
theorem node0168_second : fieldsCheck 13 12 168 node0168 = true := by
  cega

/-- The stored value of the node `169`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0169 : ℕ :=
  consChunk 288 0x800000000000002a969c905f80000000000000380779fd777fffffffffffffc6b9d352d5 <|
  consChunk 288 0x8000000000000002edb57a2a7ffffffffffffff23037daed7fffffffffffffe4fee3fe4c <|
  consChunk 288 0x800000000000000b31fcb3e27ffffffffffffffc8efceab280000000000000052b4e5a7b <|
  consChunk 288 0x7ffffffffffffffa37c66b27800000000000000bbfd082987ffffffffffffff2e1bfb7d0 <|
  consChunk 288 0x8000000000000003f2f7d55d80000000000000024bf4f7847ffffffffffffff661aaa024 <|
  consChunk 288 0x80000000000000015515eeb88000000000000001633953128000000000000006324d8432 <|
  consChunk 288 0x8000000000000000074067ba8000000000000002e69a6fa37ffffffffffffff8ebeb5849 <|
  consChunk 288 0x7ffffffffffffff8babcddfc8000000000000001976381a47ffffffffffffff8b7272686 <|
  consChunk 288 0x800000000257e729d9f094a7800000000276fb25a788c8307ffffffffffffffcd24ecec0 <|
  consChunk 288 0x80000000002ad952920e5c0d80000000008af97ec72bd24880000000015ea6fab3374166 <|
  consChunk 288 0x800000000007110fd7bb064d80000000001e25f3853545d9800000000013cbe043a471fa <|
  consChunk 288 0x8000000000292592480f7eed80000000003964b99f1742d48000000000368c507689ef9c <|
  consChunk 288 0x80000000001b6e93924adb03800000000019cf9f26c3ab72800000000008ad462b5c4c25 <|
  consChunk 288 0x8000000000082be9cb499a3580000000000851936f00c2b980000000000789035f378a5c <|
  consChunk 288 0x80000000000a52f33ab97735800000000010f62bb9a03388800000000004a6da12cb5155 <|
  consChunk 288 0x80000000000412d904bcbd1480000000001ca5a64dcb4df48000000000055188c916facd <|
  consChunk 288 0x800000000000000016ee1fb0800000000005576c0efffb8680000000001c809b9c031368 <|
  0x8000000000003fa3f508d1378000000000004047ca7f3d9c8000000000000000017f657c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `169` pass. -/
theorem node0169_first : firstCheck 169 node0169 = true := by
  cega

/-- The fields `13` to `24` of the node `169` pass. -/
theorem node0169_second : fieldsCheck 13 12 169 node0169 = true := by
  cega

/-- The stored value of the node `170`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0170 : ℕ :=
  consChunk 288 0x800000000000002aa08c7eb4800000000000003846146ede7fffffffffffffc66546f66c <|
  consChunk 288 0x80000000000000029312395a7ffffffffffffff2782d754d7fffffffffffffe5248289b6 <|
  consChunk 288 0x800000000000000b76047b4f7ffffffffffffffc70ec0ac7800000000000000581d885c2 <|
  consChunk 288 0x7ffffffffffffffa448844ee800000000000000bbc5bbbbe7ffffffffffffff2bfd59392 <|
  consChunk 288 0x8000000000000003ae0d252080000000000000022bc9a0c67ffffffffffffff68d3e695c <|
  consChunk 288 0x800000000000000112b6838f8000000000000001a3b90784800000000000000620988f45 <|
  consChunk 288 0x800000000000000035928c56800000000000000335ca70497ffffffffffffff8e86299f5 <|
  consChunk 288 0x7ffffffffffffff8bdf70c9f8000000000000001ca3e13727ffffffffffffff8921197b0 <|
  consChunk 288 0x80000000025a6b7a3307e7ba80000000027b7820983e3f047ffffffffffffffcaf1f73c6 <|
  consChunk 288 0x8000000000297578ecf74e5f800000000088d0f701f09d3c80000000015d9dece9aca7a4 <|
  consChunk 288 0x8000000000074805b4a9865780000000001f3a5105ece367800000000013e50cf134e46b <|
  consChunk 288 0x800000000028953508fab339800000000039a92ad135a9f0800000000037ba546f89e99c <|
  consChunk 288 0x80000000001b9faf8ffbc9cb800000000018bb1e355fbccb8000000000086b45e3be879b <|
  consChunk 288 0x8000000000085003a04874b28000000000083219f520475c8000000000070b0d0f8b65ed <|
  consChunk 288 0x80000000000b00480a5caed38000000000112c4250d01c21800000000004dde683138605 <|
  consChunk 288 0x8000000000044d1d8970c98380000000001d426ca169e32f8000000000057fbab223902f <|
  consChunk 288 0x8000000000000000171621718000000000058a32d53477be80000000001c491dcc994b31 <|
  0x8000000000003ffb97963c2a800000000000409fbcba203d800000000000000001815b43

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `170` pass. -/
theorem node0170_first : firstCheck 170 node0170 = true := by
  cega

/-- The fields `13` to `24` of the node `170` pass. -/
theorem node0170_second : fieldsCheck 13 12 170 node0170 = true := by
  cega

/-- The stored value of the node `171`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0171 : ℕ :=
  consChunk 288 0x800000000000002aa9cf3bd28000000000000038844cd2727fffffffffffffc610d5b74a <|
  consChunk 288 0x800000000000000238862fb77ffffffffffffff2c09fa2e77fffffffffffffe54add02d3 <|
  consChunk 288 0x800000000000000bb82825537ffffffffffffffc5351dba48000000000000005d782576a <|
  consChunk 288 0x7ffffffffffffffa530b6b51800000000000000bb63c4b4e7ffffffffffffff2a08652e5 <|
  consChunk 288 0x80000000000000036765f8ac80000000000000020bbc4c7b7ffffffffffffff6bb57ed78 <|
  consChunk 288 0x8000000000000000cfaa9ecb8000000000000001e46b7b7980000000000000060dc3501a <|
  consChunk 288 0x800000000000000063a6123980000000000000038416b1927ffffffffffffff8e5cdc9a2 <|
  consChunk 288 0x7ffffffffffffff8c43aa2bd8000000000000001fbbc759a7ffffffffffffff86f70bd8e <|
  consChunk 288 0x80000000025ceb7f739e0a7280000000027ff8cb178940f17ffffffffffffffc8df7ace8 <|
  consChunk 288 0x80000000002818b9fa72bbe3800000000086a5f61222cf3580000000015c8b7151f67b3d <|
  consChunk 288 0x8000000000077eb91266a4b380000000002052a0c45a90e780000000001409149cb9b9d4 <|
  consChunk 288 0x800000000027f7c292ec6643800000000039dbcbeb0ba09e800000000038de7b917deef7 <|
  consChunk 288 0x80000000001bd18b8eb67ac7800000000017a5079acc77ae800000000008276664b1e0fe <|
  consChunk 288 0x8000000000087d55e432092b800000000008120c86559b4c800000000006990d706f138d <|
  consChunk 288 0x80000000000bb59ecef5662680000000001160e68027846b8000000000051ee98a4d97c3 <|
  consChunk 288 0x800000000004888545cf9c0280000000001dd39a6d30431a800000000005b02d78ae7662 <|
  consChunk 288 0x8000000000000000173de6e8800000000005ba70b25b766380000000001c01b12b1e8fc5 <|
  0x80000000000040549b51bfa380000000000040f90d73795b800000000000000001834efc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `171` pass. -/
theorem node0171_first : firstCheck 171 node0171 = true := by
  cega

/-- The fields `13` to `24` of the node `171` pass. -/
theorem node0171_second : fieldsCheck 13 12 171 node0171 = true := by
  cega

/-- The stored value of the node `172`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0172 : ℕ :=
  consChunk 288 0x800000000000002ab231062b8000000000000038c1eb462f7fffffffffffffc5bcb5edf8 <|
  consChunk 288 0x8000000000000001ddf671047ffffffffffffff309b0444b7fffffffffffffe5721d5668 <|
  consChunk 288 0x800000000000000bf87944237ffffffffffffffc36278ca280000000000000062c5fcf0d <|
  consChunk 288 0x7ffffffffffffffa633fee7a800000000000000bad86b9627ffffffffffffff283bfc68c <|
  consChunk 288 0x80000000000000031f25825e8000000000000001ebd0bb397ffffffffffffff6ebda6f72 <|
  consChunk 288 0x80000000000000008c16ce94800000000000000225342d838000000000000005f9dd09e4 <|
  consChunk 288 0x8000000000000000916241f28000000000000003d154180c7ffffffffffffff8e42e3633 <|
  consChunk 288 0x7ffffffffffffff8cd8fd65680000000000000022bc3b8067ffffffffffffff84f5fa535 <|
  consChunk 288 0x80000000025f63825bec0d56800000000284797579e6d8547ffffffffffffffc6ee9fe5b <|
  consChunk 288 0x800000000026c363b15bbe7680000000008477c2c4048d3a80000000015b6d2538468410 <|
  consChunk 288 0x800000000007b5443f21e9188000000000216f890bf7f02880000000001438b473ea0b47 <|
  consChunk 288 0x8000000000274e5a6ca4aac6800000000039fd8ae8f8c37e800000000039f9752a869e06 <|
  consChunk 288 0x80000000001c040a137a51d48000000000168ea98bf53590800000000007e21c78d5a161 <|
  consChunk 288 0x800000000008b3bb772b0f4c800000000007f198cd02175380000000000633afc894ed54 <|
  consChunk 288 0x80000000000c71a69aa844ca80000000001194195891af928000000000056991b403fa40 <|
  consChunk 288 0x800000000004c4933dfac32a80000000001e5819bae95f18800000000005e29c82bc6ac4 <|
  consChunk 288 0x800000000000000017656f3a800000000005e7d3f3d6604d80000000001baa8780deb132 <|
  0x80000000000040ae554f88738000000000004153115a198a80000000000000000185409e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `172` pass. -/
theorem node0172_first : firstCheck 172 node0172 = true := by
  cega

/-- The fields `13` to `24` of the node `172` pass. -/
theorem node0172_second : fieldsCheck 13 12 172 node0172 = true := by
  cega

/-- The stored value of the node `173`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0173 : ℕ :=
  consChunk 288 0x800000000000002ab95a481d8000000000000038fe91d2f47fffffffffffffc56942d619 <|
  consChunk 288 0x8000000000000001833099d17ffffffffffffff3539ba0447fffffffffffffe59a8bb19d <|
  consChunk 288 0x800000000000000c371adc9c7ffffffffffffffc195f7e92800000000000000680988606 <|
  consChunk 288 0x7ffffffffffffffa750ec4d5800000000000000ba25b29d17ffffffffffffff26960f78d <|
  consChunk 288 0x8000000000000002d57778bb8000000000000001cc0cc7247ffffffffffffff71e9f7ea2 <|
  consChunk 288 0x800000000000000048246500800000000000000265f08a608000000000000005e4f6c5d7 <|
  consChunk 288 0x8000000000000000beaddf7280000000000000041d5269ab7ffffffffffffff8e387911f <|
  consChunk 288 0x7ffffffffffffff8da00f58580000000000000025a38ab397ffffffffffffff831fd1b1b <|
  consChunk 288 0x800000000261ceefb5cff525800000000288f5835c5b6b1d7ffffffffffffffc52089021 <|
  consChunk 288 0x800000000025762b44d014ce80000000008245b77757901080000000015a403e6113f781 <|
  consChunk 288 0x800000000007ebd8eda141b78000000000229249fea893228000000000147545669b3a40 <|
  consChunk 288 0x8000000000269a542cf7451b80000000003a0fc25f41bf6980000000003b0c86d38bf50d <|
  consChunk 288 0x80000000001c370b166dac67800000000015795d17f793e68000000000079be16c68d6e4 <|
  consChunk 288 0x800000000008f2fe1c10c5b1800000000007d0e3efef9dfc800000000005db819c4165a9 <|
  consChunk 288 0x80000000000d32e33577123e800000000011c5dc965c6b83800000000005bd5e9906c771 <|
  consChunk 288 0x80000000000500c68717afef80000000001ececfc9c5c78f80000000000616b6389feaa7 <|
  consChunk 288 0x8000000000000000178cb9888000000000061210ca1279fb80000000001b43e27c7b547f <|
  0x8000000000004107f13109ef80000000000041acf40a32fa800000000000000001873022

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `173` pass. -/
theorem node0173_first : firstCheck 173 node0173 = true := by
  cega

/-- The fields `13` to `24` of the node `173` pass. -/
theorem node0173_second : fieldsCheck 13 12 173 node0173 = true := by
  cega

/-- The stored value of the node `174`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0174 : ℕ :=
  consChunk 288 0x800000000000002abee27a34800000000000003939d0292b7fffffffffffffc516e99209 <|
  consChunk 288 0x800000000000000127f8023e7ffffffffffffff39ea9dac47fffffffffffffe5c47e3889 <|
  consChunk 288 0x800000000000000c743745a97ffffffffffffffbfce931ac8000000000000006d45c740e <|
  consChunk 288 0x7ffffffffffffffa885dfae9800000000000000b94de95847ffffffffffffff25142cae0 <|
  consChunk 288 0x80000000000000028a8b20098000000000000001ac77b7437ffffffffffffff7537ca690 <|
  consChunk 288 0x800000000000000003fe311c8000000000000002a67b39c68000000000000005cf21cf38 <|
  consChunk 288 0x8000000000000000eb705c54800000000000000467dfc8087ffffffffffffff8e3df18b7 <|
  consChunk 288 0x7ffffffffffffff8e998af598000000000000002870133e87ffffffffffffff817691e78 <|
  consChunk 288 0x80000000026429508551bc9c80000000028d68650a7077517ffffffffffffffc37641b0a <|
  consChunk 288 0x8000000000243213a0f360138000000000800f760f70ef81800000000159022acffaea38 <|
  consChunk 288 0x80000000000822b03da827c8800000000023bc5a5dc20feb800000000014c06af8e29f2e <|
  consChunk 288 0x800000000025dd08afb8006080000000003a13e04446e4e280000000003c191e39e85bd6 <|
  consChunk 288 0x80000000001c6a6d49738c308000000000146667ac2066568000000000075526b8fece08 <|
  consChunk 288 0x8000000000093ad8525f9e8a800000000007b00a2810d66b80000000000590edfa78b7aa <|
  consChunk 288 0x80000000000df7c1e27f4a47800000000011f6323ecdb02d80000000000619ae90f4bc40 <|
  consChunk 288 0x8000000000053c9fa456afc180000000001f36aecc5b1d008000000000064c214d9b45ef <|
  consChunk 288 0x800000000000000017b3c4fa80000000000638e5338eb13080000000001ace1bd8c8bd6d <|
  0x80000000000041609d09181b8000000000004205e39152f9800000000000000001891d80

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `174` pass. -/
theorem node0174_first : firstCheck 174 node0174 = true := by
  cega

/-- The fields `13` to `24` of the node `174` pass. -/
theorem node0174_second : fieldsCheck 13 12 174 node0174 = true := by
  cega

/-- The stored value of the node `175`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0175 : ℕ :=
  consChunk 288 0x800000000000002ac266e12d8000000000000039733b87547fffffffffffffc4c6122061 <|
  consChunk 288 0x8000000000000000cc1548967ffffffffffffff3eb1db44d7fffffffffffffe5f0458ba4 <|
  consChunk 288 0x800000000000000caff46e3b7ffffffffffffffbe0b5d801800000000000000727d6d14e <|
  consChunk 288 0x7ffffffffffffffa9d157333800000000000000b85330d777ffffffffffffff23b41ed54 <|
  consChunk 288 0x80000000000000023e8da1f880000000000000018d193bb27ffffffffffffff78a49e256 <|
  consChunk 288 0x7fffffffffffffffbfcce7808000000000000002e6b0084a8000000000000005b86e3023 <|
  consChunk 288 0x80000000000000011792f7d88000000000000004b0cca7727ffffffffffffff8e53a5da5 <|
  consChunk 288 0x7ffffffffffffff8fc5fe86d8000000000000002b20598567ffffffffffffff7ffc1cbc8 <|
  consChunk 288 0x8000000002666f4095c81356800000000291ce931fddd7e77ffffffffffffffc1f0adab6 <|
  consChunk 288 0x800000000022f841806dafa380000000007dd50c517a4be5800000000157b1269edc75e2 <|
  consChunk 288 0x80000000000859f9256d6034800000000024eef7b96ee67e8000000000151bafe5e69e53 <|
  consChunk 288 0x800000000025179f9fe415ef80000000003a0b0d570cabfc80000000003d205c5655a799 <|
  consChunk 288 0x80000000001c9e0fb12f30ec80000000001356e3c6b2813e8000000000070e4d41a2edf0 <|
  consChunk 288 0x8000000000098af9c3bbc0f18000000000078f206c33b2ec800000000005544089312512 <|
  consChunk 288 0x80000000000ebeb2c16ad01d800000000012251c4aae5df68000000000067dd2761a201b <|
  consChunk 288 0x80000000000577a65c32c82b80000000001f8ec8d5a0321180000000000682836251af5c <|
  consChunk 288 0x800000000000000017da90b78000000000065c1c8bdf1e5480000000001a49ad52691814 <|
  0x80000000000041b7be02d27e800000000000425d45155a9d8000000000000000018b08ae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `175` pass. -/
theorem node0175_first : firstCheck 175 node0175 = true := by
  cega

/-- The fields `13` to `24` of the node `175` pass. -/
theorem node0175_second : fieldsCheck 13 12 175 node0175 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
