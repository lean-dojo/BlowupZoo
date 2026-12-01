/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0556
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4544` to `4551` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4544` to `4551`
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

* `node4544` to `node4551`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4544_first`, `_second` to `node4551_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4544`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4544 : ℕ :=
  consChunk 288 0x7ffffffffffffe03cab12e0f7ffffffffffffdd29b3f2126800000000000015f9aaa77d3 <|
  consChunk 288 0x7fffffffffffff843b5a59cf800000000000004c1e93e58f80000000000000e11a360f4e <|
  consChunk 288 0x800000000000006ebfcd09cf7fffffffffffffc7c137214880000000000000b2dd27e391 <|
  consChunk 288 0x7fffffffffffffe20f3e9c11800000000000001651ef7c4c7fffffffffffffe84828a607 <|
  consChunk 288 0x800000000000003a01aede298000000000000024eed625af7fffffffffffffbbc1564eec <|
  consChunk 288 0x7fffffffffffffff2cc8e0d57ffffffffffffff78d4e1dbc800000000000001021cf5387 <|
  consChunk 288 0x800000000000001a61b65c4880000000000000012ecc1d50800000000000001867b0b320 <|
  consChunk 288 0x8000000000000011a8c505ea7ffffffffffffff7b23c6593800000000000002bf23b2b98 <|
  consChunk 288 0x800000031e3dc956ba405da780000003aa3076cabd330309800000000000001756902eee <|
  consChunk 288 0x8000000083c105adafa6cb0280000000fb18b2a525556f6180000001ff6df46b4fedd479 <|
  consChunk 288 0x800000000661eb3d31fdb0a0800000003b2d716ef7e1feac8000000058def101478a7cc6 <|
  consChunk 288 0x800000000a1345a54e570d998000000013a3371bdf540927800000002630a8e39223158d <|
  consChunk 288 0x8000000003b3050efaf7420a8000000006eb18c6fbf8b239800000000321a95330b29aeb <|
  consChunk 288 0x8000000003bea486a670edb7800000000026df1c84d7091b8000000005d244a14fe2129d <|
  consChunk 288 0x8000000001a9dad7e6ab06688000000001ded7f558d3c0638000000000b74c81ae1900c3 <|
  consChunk 288 0x8000000000117b308c23d581800000000251ccfd9e0ff3fc800000000051440fad450ca3 <|
  consChunk 288 0x80000000000000029d17c815800000000016cd19a4d5079f80000000012cc13cb58ca0b7 <|
  0x800000000009861de47d4b0e800000000009820ca03267d680000000000000000b774a0a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4544` pass. -/
theorem node4544_first : firstCheck 4544 node4544 = true := by
  cega

/-- The fields `13` to `24` of the node `4544` pass. -/
theorem node4544_second : fieldsCheck 13 12 4544 node4544 = true := by
  cega

/-- The stored value of the node `4545`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4545 : ℕ :=
  consChunk 288 0x7ffffffffffffdef3f8e7b6e7ffffffffffffdb4b5c84de5800000000000017f57be00fb <|
  consChunk 288 0x7fffffffffffff7aad7340ba8000000000000054e7d6797180000000000000ec58f7a33a <|
  consChunk 288 0x8000000000000072c9966b7f7fffffffffffffc581df958480000000000000ba5dc396af <|
  consChunk 288 0x7fffffffffffffdfe66426ea8000000000000019da667d787fffffffffffffe578c08bb7 <|
  consChunk 288 0x800000000000003b6853cc7780000000000000269d7e87737fffffffffffffb896f7409d <|
  consChunk 288 0x7ffffffffffffffefcfe10b97ffffffffffffff6b0c5b592800000000000000fd763c841 <|
  consChunk 288 0x800000000000001a5108757e7fffffffffffffffa37f0aa2800000000000001a06dd547c <|
  consChunk 288 0x8000000000000011d254165f7ffffffffffffff70c47afcf800000000000002df798344c <|
  consChunk 288 0x800000031b889ddbc2c4bec380000003a579ef5e154db3a980000000000000173f6ef8f2 <|
  consChunk 288 0x800000008378c55dd299f85980000000facec81abd1db33480000001fecc6fe22d35f40b <|
  consChunk 288 0x80000000065ff02d799461dc800000003b2a82b143725ddd8000000058bff80d3927388b <|
  consChunk 288 0x800000000a0eb33d20167ef280000000139424f03ef62c4780000000261aa66643277b94 <|
  consChunk 288 0x8000000003b1351a6b4c58f38000000006edd70b70b66c23800000000323ca95a1b72749 <|
  consChunk 288 0x8000000003bb93b8839c8366800000000026c436b4be0f208000000005cff342f5de37d3 <|
  consChunk 288 0x8000000001a86324135a11698000000001dec26fbc5e479b8000000000b6005f425ce3e6 <|
  consChunk 288 0x8000000000118624287ced2a800000000252ae9605bcc7be8000000000503e3cae742e86 <|
  consChunk 288 0x8000000000000002a98920bf80000000001694daab06fffd80000000012c2b39555b2fb0 <|
  0x8000000000097f7aa24598618000000000097b55c99f813080000000000000000b998558

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4545` pass. -/
theorem node4545_first : firstCheck 4545 node4545 = true := by
  cega

/-- The fields `13` to `24` of the node `4545` pass. -/
theorem node4545_second : fieldsCheck 13 12 4545 node4545 = true := by
  cega

/-- The stored value of the node `4546`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4546 : ℕ :=
  consChunk 288 0x7ffffffffffffddab7b785df7ffffffffffffd96af1c8b86800000000000019f4c96d8bd <|
  consChunk 288 0x7fffffffffffff7117080e57800000000000005db1d4936280000000000000f78ae253b7 <|
  consChunk 288 0x8000000000000076c9960d957fffffffffffffc34508dd0d80000000000000c1db02ff98 <|
  consChunk 288 0x7fffffffffffffddbb75b622800000000000001d6c33cd9a7fffffffffffffe2a64bbf6b <|
  consChunk 288 0x800000000000003cc4254e5580000000000000284cca1e9d7fffffffffffffb56ff51df4 <|
  consChunk 288 0x7ffffffffffffffecf66e8cb7ffffffffffffff5d53e5ef6800000000000000f8a4f259b <|
  consChunk 288 0x800000000000001a3b1820387ffffffffffffffe0c9542ef800000000000001ba8272768 <|
  consChunk 288 0x8000000000000011f1a7f5ab7ffffffffffffff669221ad7800000000000002ff9e7563d <|
  consChunk 288 0x8000000318e137e89c6a1f5580000003a0cbe50451811ef8800000000000001720358978 <|
  consChunk 288 0x8000000083329e62aec8bc8c80000000fa88a579b9772fa980000001fe351e121f6210f6 <|
  consChunk 288 0x80000000065e0daa12eb57ba800000003b28ad5d13a87adf8000000058a2ef7869dfd42e <|
  consChunk 288 0x800000000a0a7817573ab0c580000000138571bfd27eef148000000026051a92f663986e <|
  consChunk 288 0x8000000003af78607e5c3a098000000006f0b1fb06cbd39b800000000326123ee92aba5e <|
  consChunk 288 0x8000000003b88bd09135390f800000000026ad7650d3d0138000000005cd92fe1c802bc1 <|
  consChunk 288 0x8000000001a6fc3b78f3c5c98000000001deb096755fa0c08000000000b4be16ef55116d <|
  consChunk 288 0x800000000011969da11f6d4b800000000253b02fbb5f32a680000000004f36c604b59059 <|
  consChunk 288 0x8000000000000002b63614a280000000001655abc5816cd680000000012b865dfaa7247a <|
  0x80000000000978b9dfabe28f8000000000097481380c8b3d80000000000000000bbc1219

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4546` pass. -/
theorem node4546_first : firstCheck 4546 node4546 = true := by
  cega

/-- The fields `13` to `24` of the node `4546` pass. -/
theorem node4546_second : fieldsCheck 13 12 4546 node4546 = true := by
  cega

/-- The stored value of the node `4547`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4547 : ℕ :=
  consChunk 288 0x7ffffffffffffdc634343f397ffffffffffffd788817b47280000000000001bf78a1093b <|
  consChunk 288 0x7fffffffffffff6778646fc880000000000000667c4911aa8000000000000102af51a757 <|
  consChunk 288 0x800000000000007abfa1a5d97fffffffffffffc10ad5ce3c80000000000000c95475ce9c <|
  consChunk 288 0x7fffffffffffffdb8ea4545f8000000000000021074a5d5e7fffffffffffffdfd0a1403e <|
  consChunk 288 0x800000000000003e15089bd58000000000000029fca4ff717fffffffffffffb24cab2a9e <|
  consChunk 288 0x7ffffffffffffffea462a8997ffffffffffffff4fa8b4a09800000000000000f3ab316a0 <|
  consChunk 288 0x800000000000001a2000cddd7ffffffffffffffc6a02a792800000000000001d4b7957a1 <|
  consChunk 288 0x800000000000001206c532a77ffffffffffffff5c91a368c8000000000000031f8a4af6a <|
  consChunk 288 0x8000000316478cb187a2f4ea800000039c264c5bea9d915b8000000000000016f8f07cee <|
  consChunk 288 0x8000000082ee8bfbf67389dd80000000fa463da3fb56dde080000001fda7e9ec41a6e586 <|
  consChunk 288 0x80000000065c42f15d6b0703800000003b27eb6a569eb03d800000005887d3b584f95ca1 <|
  consChunk 288 0x800000000a069451b89a88d48000000013771c7fad267e4e8000000025f001b31d40f13d <|
  consChunk 288 0x8000000003adcefdfb7936838000000006f3a6d3092376ea8000000003287fce24b67e8b <|
  consChunk 288 0x8000000003b58ceffe4882308000000000269aeef0e75e3f8000000005cb2342183cf85e <|
  consChunk 288 0x8000000001a5a71c24e1701a8000000001dea2806e49c87f8000000000b38526bae272b4 <|
  consChunk 288 0x800000000011ac03dc343b03800000000254d081cded9ad480000000004e2e43e8e0f556 <|
  consChunk 288 0x8000000000000002c31fc80a8000000000160ff22a3d0c4180000000012ad2a7cec56f16 <|
  0x80000000000971dba8068fd28000000000096d8ef62d100280000000000000000bdef101

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4547` pass. -/
theorem node4547_first : firstCheck 4547 node4547 = true := by
  cega

/-- The fields `13` to `24` of the node `4547` pass. -/
theorem node4547_second : fieldsCheck 13 12 4547 node4547 = true := by
  cega

/-- The stored value of the node `4548`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4548 : ℕ :=
  consChunk 288 0x7ffffffffffffdb1b608d2d57ffffffffffffd5a418e77c080000000000001dfdb4ea25a <|
  consChunk 288 0x7fffffffffffff5dd1d6e710800000000000006f46eea9d7800000000000010dc5a3a73b <|
  consChunk 288 0x800000000000007eab8b6ae97fffffffffffffbed36ab81a80000000000000d0c9a7c03b <|
  consChunk 288 0x7fffffffffffffd960262e698000000000000024ab9622a97fffffffffffffdcf79d1415 <|
  consChunk 288 0x800000000000003f5ae2102a800000000000002bacfe62277fffffffffffffaf2d797c49 <|
  consChunk 288 0x7ffffffffffffffe7c4c3b807ffffffffffffff4207e486a800000000000000ee8ae4850 <|
  consChunk 288 0x8000000000000019ffe52bda7ffffffffffffffabbc20c0a800000000000001ef0c2d8d9 <|
  consChunk 288 0x800000000000001211b85df17ffffffffffffff52c819bd78000000000000033f34c1198 <|
  consChunk 288 0x8000000313bb71819bc1e790800000039788fbbb1770f89f8000000000000016c9adc07d <|
  consChunk 288 0x8000000082ac80d0310c989880000000fa0775d29edce9e680000001fd24a5b25a92ac66 <|
  consChunk 288 0x80000000065a8eaa81ed2604800000003b2831885ae8132480000000586e9a1c99dc060f <|
  consChunk 288 0x800000000a0306d8ae0caf0b8000000013692246cfa069e48000000025db548e3ee581a9 <|
  consChunk 288 0x8000000003ac390069b9b0768000000006f6b1d1f6c19e1f80000000032b1246f9d1e919 <|
  consChunk 288 0x8000000003b296e461485c8a8000000000268caefedf54128000000005c8a2d531b3916b <|
  consChunk 288 0x8000000001a4649b8ab05c198000000001de983a19af36bd8000000000b254f0725289a6 <|
  consChunk 288 0x800000000011c5b899e484728000000002560df2748fca8980000000004d2556e776da28 <|
  consChunk 288 0x8000000000000002d047657c800000000015c4157e0b168e80000000012a1010e8fda626 <|
  0x8000000000096ae00edb4ff0800000000009667f16e2157780000000000000000c0222c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4548` pass. -/
theorem node4548_first : firstCheck 4548 node4548 = true := by
  cega

/-- The fields `13` to `24` of the node `4548` pass. -/
theorem node4548_second : fieldsCheck 13 12 4548 node4548 = true := by
  cega

/-- The stored value of the node `4549`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4549 : ℕ :=
  consChunk 288 0x7ffffffffffffd9d3e40b5537ffffffffffffd3bdc5a2de78000000000000200740d0de9 <|
  consChunk 288 0x7fffffffffffff5423b8990e8000000000000078117756fc8000000000000118cd2f37bd <|
  consChunk 288 0x80000000000000828d1c10c27fffffffffffffbc9eefa75a80000000000000d83a19fbdd <|
  consChunk 288 0x7fffffffffffffd73038f421800000000000002858f7fc527fffffffffffffda1b2566d8 <|
  consChunk 288 0x80000000000000409592414d800000000000002d5dc847b27fffffffffffffac12c8418d <|
  consChunk 288 0x7ffffffffffffffe577826c47ffffffffffffff346e9c967800000000000000e945b86e5 <|
  consChunk 288 0x8000000000000019daefc64c7ffffffffffffff901d75607800000000000002097f5f453 <|
  consChunk 288 0x8000000000000012129523347ffffffffffffff493ad81dd8000000000000035e957b12f <|
  consChunk 288 0x80000003113caa335d1caea88000000392f3bae9c431b17d8000000000000016927be9bf <|
  consChunk 288 0x80000000826c69f05df5ba2b80000000f9cc2a23941e3d4480000001fcab143bdff15ecf <|
  consChunk 288 0x800000000658ef23827a3b1b800000003b297142f76f19d480000000585733b8eaf22fa9 <|
  consChunk 288 0x8000000009ffcde39f6431eb80000000135b7f1414b1ad0c8000000025c709df497259f6 <|
  consChunk 288 0x8000000003aab66532fafab58000000006f9cea5c16e197980000000032dc85bbd7f1a59 <|
  consChunk 288 0x8000000003afa944bb3aec3880000000002682c5349f2b658000000005c610224ed63051 <|
  consChunk 288 0x8000000001a3357bc6d337c38000000001de91c4d589f2f98000000000b12cca1c4c9fb2 <|
  consChunk 288 0x800000000011e319e56802c580000000025766ab67c485fd80000000004c1c9cfc7f6d78 <|
  consChunk 288 0x8000000000000002ddae1dd68000000000157283ee09ad258000000001293e95151ac243 <|
  0x80000000000963c7297028858000000000095f51aecb3bfa80000000000000000c25a81b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4549` pass. -/
theorem node4549_first : firstCheck 4549 node4549 = true := by
  cega

/-- The fields `13` to `24` of the node `4549` pass. -/
theorem node4549_second : fieldsCheck 13 12 4549 node4549 = true := by
  cega

/-- The stored value of the node `4550`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4550 : ℕ :=
  consChunk 288 0x7ffffffffffffd88cdf843d37ffffffffffffd1d5963c97f8000000000000221423b4a5f <|
  consChunk 288 0x7fffffffffffff4a6e72dbdd8000000000000080db85cd068000000000000123c53c168a <|
  consChunk 288 0x8000000000000086640f413b7fffffffffffffba6d91caa780000000000000dfa53ec508 <|
  consChunk 288 0x7fffffffffffffd4ff22d3eb800000000000002c0f43a7067fffffffffffffd73b2d47e3 <|
  consChunk 288 0x8000000000000041c4f49ba1800000000000002f0ef66d047fffffffffffffa8fd09324a <|
  consChunk 288 0x7ffffffffffffffe3633f8477ffffffffffffff26da261d3800000000000000e3dd21b63 <|
  consChunk 288 0x8000000000000019b15271907ffffffffffffff73c509a7480000000000000224107116a <|
  consChunk 288 0x8000000000000012097513387ffffffffffffff3fef62f208000000000000037da3ef321 <|
  consChunk 288 0x800000030ecafb384b0392e8800000038e6655d839eec3fe8000000000000016536a7597 <|
  consChunk 288 0x80000000822e33038b18be0080000000f9943403b4248d1580000001fc3af5584d790331 <|
  consChunk 288 0x80000000065762a1325c38b6800000003b2b9bc9c5a9819580000000584190f95080d603 <|
  consChunk 288 0x8000000009fce79605c5bd7480000000134e2ece446b362a8000000025b318332456a1fe <|
  consChunk 288 0x8000000003a9471c39bb5b618000000006fcf8f7bd4d4873800000000330a0a6de521e16 <|
  consChunk 288 0x8000000003acc39978032b538000000000267d4512644b628000000005c3699ba67046a2 <|
  consChunk 288 0x8000000001a21a871067de698000000001de8f18c88870ea8000000000b00c0f8ec33ea2 <|
  consChunk 288 0x8000000000120384e597011b800000000258d8b60cb6171380000000004b14a6d3df1742 <|
  consChunk 288 0x8000000000000002eb5528818000000000151bb683ee65368000000001285e3a523a84b0 <|
  0x8000000000095c90fe8723f18000000000095806c40243da80000000000000000c4981bc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4550` pass. -/
theorem node4550_first : firstCheck 4550 node4550 = true := by
  cega

/-- The fields `13` to `24` of the node `4550` pass. -/
theorem node4550_second : fieldsCheck 13 12 4550 node4550 = true := by
  cega

/-- The stored value of the node `4551`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4551 : ℕ :=
  consChunk 288 0x7ffffffffffffd746662a09e7ffffffffffffcfeb9ab45c6800000000000024245236609 <|
  consChunk 288 0x7fffffffffffff40b28125c68000000000000089a4aa8b91800000000000012eacfe6e52 <|
  consChunk 288 0x800000000000008a301377a77fffffffffffffb83f839b5280000000000000e70a78951e <|
  consChunk 288 0x7fffffffffffffd2cd31c98c800000000000002fce404be07fffffffffffffd457b45217 <|
  consChunk 288 0x8000000000000042e8dfe2eb8000000000000030c07cc7587fffffffffffffa5ecb6c0ed <|
  consChunk 288 0x7ffffffffffffffe18c75a3a7ffffffffffffff1947f832f800000000000000de5275b6f <|
  consChunk 288 0x8000000000000019834491d57ffffffffffffff56b45f29f8000000000000023ebeafd7b <|
  consChunk 288 0x8000000000000011f67669117ffffffffffffff36eb554658000000000000039c575af30 <|
  consChunk 288 0x800000030c663b3f4fa1d6508000000389e0ae3b480fdfd580000000000000160c8ae54d <|
  consChunk 288 0x8000000081f1cab0aaa3d2e780000000f95f710e0141733780000001fbd4129a255d73b5 <|
  consChunk 288 0x800000000655e7af9bee05d1800000003b2ea4be15b962b780000000582da574d2db87d4 <|
  consChunk 288 0x8000000009fa52a2182607fb8000000013412e46895b535980000000259f77c7d614ae1f <|
  consChunk 288 0x8000000003a7eb0d49e5ff2a8000000007002cf7d16d3cb080000000033399e714f5410d <|
  consChunk 288 0x8000000003a9e586a2461de88000000000267c493ef76b458000000005c0ae1cad654320 <|
  consChunk 288 0x8000000001a114ab3731e83e8000000001de9028cf9074268000000000aef231908413f4 <|
  consChunk 288 0x80000000001226599b3dd80b80000000025a621990dac78c80000000004a0def7afdfaf8 <|
  consChunk 288 0x8000000000000002f93dc396800000000014c034729cd0818000000001276f1afed5584b <|
  0x800000000009553d8ee37426800000000009509e56a0492c80000000000000000c6db05e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4551` pass. -/
theorem node4551_first : firstCheck 4551 node4551 = true := by
  cega

/-- The fields `13` to `24` of the node `4551` pass. -/
theorem node4551_second : fieldsCheck 13 12 4551 node4551 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
