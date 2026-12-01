/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0010
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `176` to `183` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `176` to `183`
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

* `node0176` to `node0183`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0176_first`, `_second` to `node0183_first`, `_second`: the two tests of a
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

/-- The stored value of the node `176`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0176 : ℕ :=
  consChunk 288 0x800000000000002ac3a034e08000000000000039aa8597237fffffffffffffc4770946bd <|
  consChunk 288 0x80000000000000006f64d1787ffffffffffffff43924534d7fffffffffffffe61e1a595b <|
  consChunk 288 0x800000000000000cea6917fb7ffffffffffffffbc4bc8d6a80000000000000077b21f15b <|
  consChunk 288 0x7ffffffffffffffab3232d72800000000000000b7370b6c57ffffffffffffff22747de3f <|
  consChunk 288 0x8000000000000001f1a4ed2080000000000000016df84b037ffffffffffffff7c2e76cd9 <|
  consChunk 288 0x7fffffffffffffff7bb400558000000000000003266f95e28000000000000005a0e98297 <|
  consChunk 288 0x800000000000000143018fc78000000000000004f7ef69007ffffffffffffff8e79de7f1 <|
  consChunk 288 0x7ffffffffffffff9125b93808000000000000002db3180d27ffffffffffffff7eb2067fa <|
  consChunk 288 0x8000000002689f2f90f4d3b880000000029626573542c9457ffffffffffffffc0907be38 <|
  consChunk 288 0x800000000021c9c86b4282f280000000007b97028ced388b8000000001564ca93d0e4f57 <|
  consChunk 288 0x80000000000891c9464408518000000000262ac3f42088148000000000158828021ac3ce <|
  consChunk 288 0x8000000000244aecc3e4d9a9800000000039f5e972c2862580000000003e22b4f62958b8 <|
  consChunk 288 0x80000000001cd1d33b5393b88000000000124bb5e5799a04800000000006c7a21c5162a6 <|
  consChunk 288 0x800000000009e30d3ff3c4db8000000000076e37c2a9a52080000000000525af7094a8bd <|
  consChunk 288 0x80000000000f864143f5c9e3800000000012529c70811ec3800000000006e922fe9593f8 <|
  consChunk 288 0x800000000005b16ec25f30ce80000000001fd65fe84568e4800000000006b98787c49a17 <|
  consChunk 288 0x800000000000000018011bf28000000000067b91ebb38aba800000000019b7367a7169d0 <|
  0x800000000000420cf6886e8b80000000000042b2bafb54ea8000000000000000018cf1a5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `176` pass. -/
theorem node0176_first : firstCheck 176 node0176 = true := by
  cega

/-- The fields `13` to `24` of the node `176` pass. -/
theorem node0176_second : fieldsCheck 13 12 176 node0176 = true := by
  cega

/-- The stored value of the node `177`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0177 : ℕ :=
  consChunk 288 0x800000000000002ac27271978000000000000039df8d3ee57fffffffffffffc429f0486b <|
  consChunk 288 0x800000000000000011e10fcf7ffffffffffffff488c9a5017fffffffffffffe64e100599 <|
  consChunk 288 0x800000000000000d239563577ffffffffffffffba8fd48208000000000000007ce3ec0d3 <|
  consChunk 288 0x7ffffffffffffffaca7e25b3800000000000000b5fa1092e7ffffffffffffff215511d67 <|
  consChunk 288 0x8000000000000001a3ec3a4580000000000000014f1a20847ffffffffffffff7fd41a891 <|
  consChunk 288 0x7fffffffffffffff37cfb81f800000000000000365a1fc198000000000000005889e573b <|
  consChunk 288 0x80000000000000016daaf67080000000000000053d26d0b87ffffffffffffff8eb0c07b1 <|
  consChunk 288 0x7ffffffffffffff92b8b06618000000000000003027475567ffffffffffffff7d9972fe0 <|
  consChunk 288 0x80000000026ab9bf4a6f519a80000000029a70329c30c6a97ffffffffffffffbf56203c3 <|
  consChunk 288 0x800000000020a77b2dff67da80000000007956501fa0d19d800000000154d58fe560a8a4 <|
  consChunk 288 0x800000000008ca1377f3d3f48000000000276f8575003363800000000016062bac3ee5d9 <|
  consChunk 288 0x8000000000237763b9aec667800000000039d46ade202ddb80000000003f1fb74b5226de <|
  consChunk 288 0x80000000001d059bfa8462c4800000000011458eef12561880000000000681611ce7757c <|
  consChunk 288 0x80000000000a42be8ff5e70a8000000000074d614f9e1fc68000000000050568db1350c6 <|
  consChunk 288 0x8000000000104d260f5ed3088000000000127eb4184b9ec08000000000075b126e16b0e7 <|
  consChunk 288 0x800000000005e99c5fc6916f8000000000200cefa671ba6e800000000006f0e32821e3fd <|
  consChunk 288 0x8000000000000000182765e28000000000069730d1a952f5800000000019177eeb2c0d35 <|
  0x80000000000042604bf7fd7580000000000043064a9c43b68000000000000000018ed85d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `177` pass. -/
theorem node0177_first : firstCheck 177 node0177 = true := by
  cega

/-- The fields `13` to `24` of the node `177` pass. -/
theorem node0177_second : fieldsCheck 13 12 177 node0177 = true := by
  cega

/-- The stored value of the node `178`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0178 : ℕ :=
  consChunk 288 0x800000000000002abef353f7800000000000003a1265aeae7fffffffffffffc3deb60350 <|
  consChunk 288 0x7fffffffffffffffb3a64de77ffffffffffffff4d9f3e85a7fffffffffffffe6800f5b56 <|
  consChunk 288 0x800000000000000d5b6053b97ffffffffffffffb8d81db4c80000000000000082111c813 <|
  consChunk 288 0x7ffffffffffffffae32728ac800000000000000b49bd5d727ffffffffffffff2056f1db8 <|
  consChunk 288 0x80000000000000015572fad98000000000000001308194567ffffffffffffff83952428a <|
  consChunk 288 0x7ffffffffffffffef434a1ee8000000000000003a437d76780000000000000056f9452b1 <|
  consChunk 288 0x80000000000000019780bca28000000000000005805acf7b7ffffffffffffff8ef841489 <|
  consChunk 288 0x7ffffffffffffff947e72981800000000000000327c1be527ffffffffffffff7cb3065f4 <|
  consChunk 288 0x80000000026cc1a4b666a25980000000029eaec6e46236067ffffffffffffffbe41d54b0 <|
  consChunk 288 0x80000000001f91c87472217b80000000007714359b85b6258000000001534df76b58f24b <|
  consChunk 288 0x80000000000902a5f6574039800000000028bc16e04411e7800000000016953a82182683 <|
  consChunk 288 0x8000000000229d231347838d800000000039a5e5ebc12179800000000040160a2cd513e7 <|
  consChunk 288 0x80000000001d3951c1810ac880000000001044f9b2e621668000000000063bbbb7eb83d5 <|
  consChunk 288 0x80000000000aa9be3f95d2bf8000000000072cb2023153b8800000000004f39f731b310c <|
  consChunk 288 0x800000000011124dfdbd5970800000000012a96478922eb8800000000007d336090ff519 <|
  consChunk 288 0x8000000000061fe2db988653800000000020322e86c0192180000000000728583c119037 <|
  consChunk 288 0x8000000000000000184d6dca800000000006aef3fc2ec45d8000000000186b7433cb550e <|
  0x80000000000042b228d8ece180000000000043585e7aa19c80000000000000000190bccb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `178` pass. -/
theorem node0178_first : firstCheck 178 node0178 = true := by
  cega

/-- The fields `13` to `24` of the node `178` pass. -/
theorem node0178_second : fieldsCheck 13 12 178 node0178 = true := by
  cega

/-- The stored value of the node `179`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0179 : ℕ :=
  consChunk 288 0x800000000000002ab966048b800000000000003a43520da47fffffffffffffc3951b04e9 <|
  consChunk 288 0x7fffffffffffffff54ef18ea7ffffffffffffff52c67685b7fffffffffffffe6b3da7ea7 <|
  consChunk 288 0x800000000000000d919adf037ffffffffffffffb725ccfc9800000000000000873666393 <|
  consChunk 288 0x7ffffffffffffffafd276c6b800000000000000b31b120fe7ffffffffffffff1f7c58912 <|
  consChunk 288 0x8000000000000001063e6e528000000000000001122ef30f7ffffffffffffff8771e4e06 <|
  consChunk 288 0x7ffffffffffffffeb0f0e2ad8000000000000003e22978ab800000000000000555d0facb <|
  consChunk 288 0x8000000000000001c0767cfe8000000000000005c17b75107ffffffffffffff8f502474e <|
  consChunk 288 0x7ffffffffffffff96762b16380000000000000034b0fb0e17ffffffffffffff7bfeed3a3 <|
  consChunk 288 0x80000000026ebb0e46c2be6b8000000002a2e6411fe3c72f7ffffffffffffffbd53a5b70 <|
  consChunk 288 0x80000000001e88aab2de23b3800000000074d20389cde270800000000151b8caf7889631 <|
  consChunk 288 0x8000000000093b307fbd1dd480000000002a0e894b678a2a800000000017340b583cea10 <|
  consChunk 288 0x800000000021bc12a9b52a0f800000000039693982c43358800000000041039ba6a72f22 <|
  consChunk 288 0x80000000001d6cdffaa57d3b80000000000f4a6eb87e0901800000000005f6e1e1d35315 <|
  consChunk 288 0x80000000000b17c1fe47b9868000000000070c44e32caa11800000000004f09197390b80 <|
  consChunk 288 0x800000000011d4d48dc2d883800000000012d2aed48353098000000000085144ab95d40b <|
  consChunk 288 0x8000000000065404309c19a880000000002046066b36bc078000000000075fb461a47e00 <|
  consChunk 288 0x8000000000000000187332f4800000000006c2e2d5fc04f3800000000017b423caa7d82e <|
  0x800000000000430344e4dd5480000000000043a9ae4b3344800000000000000001929ee9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `179` pass. -/
theorem node0179_first : firstCheck 179 node0179 = true := by
  cega

/-- The fields `13` to `24` of the node `179` pass. -/
theorem node0179_second : fieldsCheck 13 12 179 node0179 = true := by
  cega

/-- The stored value of the node `180`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0180 : ℕ :=
  consChunk 288 0x800000000000002ab22cd33a800000000000003a72b6a6347fffffffffffffc34cbfc56b <|
  consChunk 288 0x7ffffffffffffffef60a0b027ffffffffffffff57fd1a2cf7fffffffffffffe6e91951ed <|
  consChunk 288 0x800000000000000dc607e6167ffffffffffffffb57a6502c8000000000000008c4f787d4 <|
  consChunk 288 0x7ffffffffffffffb188d38ec800000000000000b175f39067ffffffffffffff1ec8366f7 <|
  consChunk 288 0x8000000000000000b64d87fd8000000000000000f4205ef27ffffffffffffff8b6b1bf1c <|
  consChunk 288 0x7ffffffffffffffe6e0ed05080000000000000041f746a6e80000000000000053b59063d <|
  consChunk 288 0x8000000000000001e880d1a58000000000000006007e459a7ffffffffffffff8fb8037c6 <|
  consChunk 288 0x7ffffffffffffff989eb578680000000000000036c568ed37ffffffffffffff7b7cfa298 <|
  consChunk 288 0x800000000270aab234af86948000000002a71b68d9bd9dd67ffffffffffffffbc8b7b296 <|
  consChunk 288 0x80000000001d8bb0c706a9f180000000007290dc3e6ac3e180000000015019222ad69a17 <|
  consChunk 288 0x8000000000097351202b96a580000000002b647237235e27800000000017e0c7813d6192 <|
  consChunk 288 0x800000000020d40d6e05516c8000000000391d15f988bb9f800000000041e5f95f4896f0 <|
  consChunk 288 0x80000000001da034c5f36e4080000000000e5668d010f944800000000005b30a698b2958 <|
  consChunk 288 0x80000000000b8c81372fe417800000000006ec3b6eafd3db800000000004fc88b6bfef0d <|
  consChunk 288 0x80000000001293f33931367d800000000012fa94cf618e5b800000000008d50aa9f166ec <|
  consChunk 288 0x80000000000685cd1f2fa07b8000000000204886832de27f80000000000796cd34dac2a8 <|
  consChunk 288 0x80000000000000001898b4b4800000000006d30e34af13b6800000000016f2b23dfbe148 <|
  0x80000000000043547820ed4f80000000000043fb11c00e44800000000000000001947eac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `180` pass. -/
theorem node0180_first : firstCheck 180 node0180 = true := by
  cega

/-- The fields `13` to `24` of the node `180` pass. -/
theorem node0180_second : fieldsCheck 13 12 180 node0180 = true := by
  cega

/-- The stored value of the node `181`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0181 : ℕ :=
  consChunk 288 0x800000000000002aa9b410f2800000000000003aa102bdbe7fffffffffffffc30539fd37 <|
  consChunk 288 0x7ffffffffffffffe974b24c37ffffffffffffff5d3d9774c7fffffffffffffe71f6ba61a <|
  consChunk 288 0x800000000000000df867605f7ffffffffffffffb3d77d1118000000000000009157c2f88 <|
  consChunk 288 0x7ffffffffffffffb35675921800000000000000afaa96c227ffffffffffffff1e3d99eba <|
  consChunk 288 0x8000000000000000659e4cdd8000000000000000d652a67d7ffffffffffffff8f8193e87 <|
  consChunk 288 0x7ffffffffffffffe2b9861c780000000000000045c17d39880000000000000052031e508 <|
  consChunk 288 0x80000000000000020f942fe880000000000000063d5a87ff7ffffffffffffff902f5e43f <|
  consChunk 288 0x7ffffffffffffff9af6bd07e80000000000000038b8f3a9b7ffffffffffffff7b2cd272f <|
  consChunk 288 0x80000000027294be95dc39d98000000002ab528bc70274757ffffffffffffffbbe92f8bb <|
  consChunk 288 0x80000000001c9a20e24d121d800000000070518280c7266180000000014e719728066124 <|
  consChunk 288 0x800000000009aaa50b9b4b0280000000002cbb55e5a11e55800000000018996725703583 <|
  consChunk 288 0x80000000001fe50d365e6e34800000000038c04ec6b58c43800000000042babf48eaf027 <|
  consChunk 288 0x80000000001dd33f92f45dd580000000000d69756817556e8000000000057078c167310b <|
  consChunk 288 0x80000000000c07aea42a41ad800000000006ccbbe8d1200980000000000517d0b11ad2e7 <|
  consChunk 288 0x8000000000134ee9fc135ff78000000000132118c734c0ed8000000000095e55dfad4d80 <|
  consChunk 288 0x800000000006b510fb18028680000000002039d1f666cce6800000000007cd7af66c93fb <|
  consChunk 288 0x800000000000000018bdf264800000000006df8d4db9d1d98000000000162851744f22c0 <|
  0x80000000000043a6967d5b82800000000000444d5d5b9ab8800000000000000001965c0d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `181` pass. -/
theorem node0181_first : firstCheck 181 node0181 = true := by
  cega

/-- The fields `13` to `24` of the node `181` pass. -/
theorem node0181_second : fieldsCheck 13 12 181 node0181 = true := by
  cega

/-- The stored value of the node `182`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0182 : ℕ :=
  consChunk 288 0x800000000000002aa05a9c14800000000000003ace97e3f17fffffffffffffc2be2c75f4 <|
  consChunk 288 0x7ffffffffffffffe38fbe2227ffffffffffffff62830dd277fffffffffffffe7567d45a0 <|
  consChunk 288 0x800000000000000e28824ef67ffffffffffffffb23e76691800000000000000964b4c2ad <|
  consChunk 288 0x7ffffffffffffffb53c051f0800000000000000adb78369d7ffffffffffffff1ddf0e3fb <|
  consChunk 288 0x800000000000000014337dd08000000000000000b8c2623c7ffffffffffffff93b5bae79 <|
  consChunk 288 0x7ffffffffffffffde99aae3b8000000000000004981081a4800000000000000504632b08 <|
  consChunk 288 0x800000000000000235a3eb7f800000000000000678055d347ffffffffffffff90b5b0a81 <|
  consChunk 288 0x7ffffffffffffff9d7ce13538000000000000003a8b208e77ffffffffffffff7b0e1fff0 <|
  consChunk 288 0x8000000002747bebb7e23ae68000000002af8e872c3d1c837ffffffffffffffbb6c9cd11 <|
  consChunk 288 0x80000000001bb330a175608480000000006e1443345b1efc80000000014cc3be49930cd7 <|
  consChunk 288 0x800000000009e0d9f5e6c4b380000000002e1117e07eaeb48000000000195c1c51777d6e <|
  consChunk 288 0x80000000001eef4ef2fbf4d280000000003852255da0aeb9800000000043800502221396 <|
  consChunk 288 0x80000000001e05ef8963069880000000000c843d18afd71f8000000000052f7eefb087ae <|
  consChunk 288 0x80000000000c88f0838ca649800000000006adee1b59da7880000000000542a953022064 <|
  consChunk 288 0x80000000001404e7070ff68d800000000013463e269fc9c2800000000009ecdec7804bd6 <|
  consChunk 288 0x800000000006e1a60c222b448000000000201a0f8a3dc0318000000000080392ed8a59d6 <|
  consChunk 288 0x800000000000000018e2eb62800000000006e87ba56aa9128000000000155637f00488bf <|
  0x80000000000043fa30cb584880000000000044a121a1203c800000000000000001983702

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `182` pass. -/
theorem node0182_first : firstCheck 182 node0182 = true := by
  cega

/-- The fields `13` to `24` of the node `182` pass. -/
theorem node0182_second : fieldsCheck 13 12 182 node0182 = true := by
  cega

/-- The stored value of the node `183`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0183 : ℕ :=
  consChunk 288 0x800000000000002a965d3c5a800000000000003afbb41ba87fffffffffffffc2775c264b <|
  consChunk 288 0x7ffffffffffffffddb4d833e7ffffffffffffff67ca444167fffffffffffffe78e177b86 <|
  consChunk 288 0x800000000000000e5634dca67ffffffffffffffb0b03cb2e8000000000000009b2768ae7 <|
  consChunk 288 0x7ffffffffffffffb739a6ace800000000000000ab9c1540f7ffffffffffffff1dae13fbc <|
  consChunk 288 0x7fffffffffffffffc2194fe780000000000000009b6d1bb17ffffffffffffff98074cb7b <|
  consChunk 288 0x7ffffffffffffffda828b5ce8000000000000004d35578d88000000000000004e7f78c60 <|
  consChunk 288 0x80000000000000025aa19a188000000000000006b06e7d597ffffffffffffff914a88716 <|
  consChunk 288 0x7ffffffffffffffa02fd73df8000000000000003c3b5f3227ffffffffffffff7b20bda87 <|
  consChunk 288 0x80000000027660e5d7e4ccc38000000002b3d0261fa702ad7ffffffffffffffbb15a7d85 <|
  consChunk 288 0x80000000001ad6459171201f80000000006bd8fecee8210880000000014b0fdddb3edf55 <|
  consChunk 288 0x80000000000a15bc08cc33d180000000002f64587483fdbe80000000001a27b49f4b01b6 <|
  consChunk 288 0x80000000001df36760276c37800000000037d27ca2269ef580000000004434b185880556 <|
  consChunk 288 0x80000000001e38321cb88ec380000000000ba782c037223b800000000004f07b4882ff33 <|
  consChunk 288 0x80000000000d0fd9805211d58000000000068ff744bf07668000000000057d359610c5de <|
  consChunk 288 0x800000000014b4f3bf7cddc88000000000136a099b9b060980000000000a80342d640c43 <|
  consChunk 288 0x8000000000070b6378806db280000000001fe95e199186b780000000000838e2f155895b <|
  consChunk 288 0x800000000000000019079f11800000000006edf862d9ca668000000000147d9aaf6a6481 <|
  0x800000000000444f65558b3280000000000044f67cd650b88000000000000000019a0f82

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `183` pass. -/
theorem node0183_first : firstCheck 183 node0183 = true := by
  cega

/-- The fields `13` to `24` of the node `183` pass. -/
theorem node0183_second : fieldsCheck 13 12 183 node0183 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
