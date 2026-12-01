/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0891
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7224` to `7231` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7224` to `7231`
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

* `node7224` to `node7231`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7224_first`, `_second` to `node7231_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7224`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7224 : ℕ :=
  consChunk 288 0x7fffffffffffdb040010bab67ffffffffffe8c244d8ddcf780000000000171048f424210 <|
  consChunk 288 0x7ffffffffffffabbac304465800000000000685a52e0aa2f80000000000036e683144045 <|
  consChunk 288 0x8000000000001e667e5cfc6f7fffffffffffe97e3f315b32800000000000344719dc9533 <|
  consChunk 288 0x7ffffffffffffdd07e0010448000000000002997b3afcc807ffffffffffffdbcaa95c4ea <|
  consChunk 288 0x8000000000000991adeedf8e80000000000005d345a148c27ffffffffffffe329df9e8f2 <|
  consChunk 288 0x80000000000008b6e2a6df8d7fffffffffffeba54c13f3277ffffffffffffd178e80c088 <|
  consChunk 288 0x80000000000009b36b484c61800000000000028ca72bcea97ffffffffffffd13155e611c <|
  consChunk 288 0x7fffffffffffff886565b79e7ffffffffffffb6dc2a520218000000000000fa03e0012fa <|
  consChunk 288 0x80000006b7d7a5f85019125880000003e06e66c981fa58da80000000000002aac31d61d5 <|
  consChunk 288 0x80000000cd81223a0e04ee0880000000df9672ff7279461d8000000247a012c79f8bb603 <|
  consChunk 288 0x800000000e184d3a3623892d80000000389f0f31c28c8ac58000000074f71b9f2b5d9fbb <|
  consChunk 288 0x800000000eef8feaf9efd052800000001715f1af7841174180000000300af3aa6c149e1f <|
  consChunk 288 0x8000000004483fcb2724d860800000000937d54451e5d961800000000521b83b9561ffdc <|
  consChunk 288 0x800000000613bd8e0aed47bc80000000001da9ec9cbb19ce8000000004b02b9213791c90 <|
  consChunk 288 0x8000000002598b7773f2323980000000025e60458464883b80000000012ab2454720cffa <|
  consChunk 288 0x800000000047d5ed37710b308000000002657b0a6a6f60368000000000612d97622024fc <|
  consChunk 288 0x80000000000005d2c0aa8e5580000000001bb2f90d7b71918000000002025c3ce9d054fc <|
  0x8000000000105019d6191e4b8000000000102e3dfa10a55c800000000000000215ea9f68

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7224` pass. -/
theorem node7224_first : firstCheck 7224 node7224 = true := by
  cega

/-- The fields `13` to `24` of the node `7224` pass. -/
theorem node7224_second : fieldsCheck 13 12 7224 node7224 = true := by
  cega

/-- The stored value of the node `7225`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7225 : ℕ :=
  consChunk 288 0x7fffffffffffcdde8bcaef397ffffffffffe7c5a17a49d7880000000000176fa7eb3933f <|
  consChunk 288 0x7ffffffffffff4996daecf308000000000006ee203fafb828000000000003e488bc4639f <|
  consChunk 288 0x80000000000022619183fdcf7fffffffffffe784b768e50480000000000037105e4f3949 <|
  consChunk 288 0x7ffffffffffffc23bd147ed78000000000002ab81ba8b4277ffffffffffffb70336eb2a9 <|
  consChunk 288 0x8000000000000a165f31f66780000000000006f2e50c5af57ffffffffffffc390cf42b81 <|
  consChunk 288 0x800000000000096c77eb46ce7fffffffffffea82d683e8237ffffffffffffcdca57d1bdf <|
  consChunk 288 0x80000000000009e505b42f90800000000000018f2fa3f4817ffffffffffffde3e491b311 <|
  consChunk 288 0x80000000000000acf13d61d17ffffffffffffbd20b8af94f8000000000000fe765e07136 <|
  consChunk 288 0x80000006a47312ec5cbaaa2080000003dfeed819cf8770f780000000000002e7dcc81ae0 <|
  consChunk 288 0x80000000c9bd62d9d0fa849e80000000da243b7e3e96323980000002345daa70d998092d <|
  consChunk 288 0x800000000dbd84535b0fb1b68000000037bc43ee0ea24574800000007104aca05a716215 <|
  consChunk 288 0x800000000ec70941c9c6961280000000166b0172b582c5e8800000002ec23cd66fabfc42 <|
  consChunk 288 0x800000000428e073c39081b98000000008ecf75f6414d9488000000004f003fb2f6aa449 <|
  consChunk 288 0x8000000005f40c61a0447cbb80000000001e2417c12f42488000000004998992df64a6f2 <|
  consChunk 288 0x800000000246e764a4995a0380000000024afe5bc7709cd68000000001271aad69d8cc55 <|
  consChunk 288 0x800000000046a690c56d753980000000025aa3d4dfd413488000000000639c3f471a949a <|
  consChunk 288 0x80000000000005ad6ceef54980000000001ca369d04a2ddd8000000001f06adfae5c0932 <|
  0x8000000000102f921e6e0df8800000000010083297fc73f280000000000000020e778b04

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7225` pass. -/
theorem node7225_first : firstCheck 7225 node7225 = true := by
  cega

/-- The fields `13` to `24` of the node `7225` pass. -/
theorem node7225_second : fieldsCheck 13 12 7225 node7225 = true := by
  cega

/-- The stored value of the node `7226`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7226 : ℕ :=
  consChunk 288 0x7fffffffffffc1c1d71d3d3a7ffffffffffe6e46fd1b26858000000000017bf0b0233662 <|
  consChunk 288 0x7fffffffffffeee90a1faf7a80000000000074c5c8ba84b78000000000004503329ddece <|
  consChunk 288 0x800000000000260bf88cb08e7fffffffffffe5b7f1995c858000000000003985d4c018cc <|
  consChunk 288 0x7ffffffffffffa95ab5096f38000000000002baa76f0cd537ffffffffffff950e470a87a <|
  consChunk 288 0x8000000000000a885a53e7f980000000000007fa8d5f6b4e7ffffffffffffa5be13dad93 <|
  consChunk 288 0x8000000000000a10b0d026767fffffffffffe98120c55ff77ffffffffffffca31eb269db <|
  consChunk 288 0x8000000000000a0e889e36a4800000000000009b0bb6fe497ffffffffffffea6336b1b31 <|
  consChunk 288 0x80000000000001c14737b4957ffffffffffffc37a9f4b267800000000000101ba6485f7f <|
  consChunk 288 0x80000006940400d20789012e80000003e00fdfefd7eb9a648000000000000323006f6cf4 <|
  consChunk 288 0x80000000c67a0640791bcda180000000d54b8557055d26778000000222e2f63215fa2dfa <|
  consChunk 288 0x800000000d6babcc626c4ec48000000036f8e50c76503159800000006d6a2f49b6309095 <|
  consChunk 288 0x800000000ea521e39e83b2978000000015ce8314e1462de9800000002d9efb0cbf6c43b2 <|
  consChunk 288 0x80000000040cb586a21117fc8000000008a8e53d2beebcbd8000000004c35deb42001daf <|
  consChunk 288 0x8000000005d847fdd0bb08ea80000000001eb22d9c40637b8000000004851b9361916712 <|
  consChunk 288 0x800000000235afbd6697a2d6800000000239205cfc90678c8000000001247422d6fe04b8 <|
  consChunk 288 0x800000000045791630e1663a800000000250f30de51eef9b800000000066170882d0a9b5 <|
  consChunk 288 0x8000000000000588e63dbee780000000001d9adc84802cc68000000001e026968c8d600e <|
  0x8000000000102142be6a5ffc80000000000fe4395d1d01f28000000000000002070cb26b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7226` pass. -/
theorem node7226_first : firstCheck 7226 node7226 = true := by
  cega

/-- The fields `13` to `24` of the node `7226` pass. -/
theorem node7226_second : fieldsCheck 13 12 7226 node7226 = true := by
  cega

/-- The stored value of the node `7227`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7227 : ℕ :=
  consChunk 288 0x7fffffffffffb6a27eecbb457ffffffffffe61d6084561f88000000000017ff500642c09 <|
  consChunk 288 0x7fffffffffffe9a5d48ed1428000000000007a0d266f5ba98000000000004b1e0cef2f9a <|
  consChunk 288 0x8000000000002968dc7116ed7fffffffffffe416121a39618000000000003babd12ac541 <|
  consChunk 288 0x7ffffffffffff92556ec32288000000000002c713e7e52787ffffffffffff75c91777f24 <|
  consChunk 288 0x8000000000000ae90751f51a80000000000008eb4419432f7ffffffffffff89a54909722 <|
  consChunk 288 0x8000000000000aa3f9d813807fffffffffffe89ea76d5b4d7ffffffffffffc6b210ab141 <|
  consChunk 288 0x8000000000000a301b94a89a7fffffffffffffb01f4f2fdc7fffffffffffff5a9fb65b91 <|
  consChunk 288 0x80000000000002c58392825a7ffffffffffffc9e59a0d53a800000000000103e67740752 <|
  consChunk 288 0x8000000686403e4caaf2aa7180000003e0ba35f9880de3c5800000000000035bd3d9cc43 <|
  consChunk 288 0x80000000c3abfdbca7fb8cd480000000d10051ef4e29e7e08000000213109d71a355741c <|
  consChunk 288 0x800000000d220b3b5610ddf2800000003651f0bff5457ed0800000006a21e887fab4d8fb <|
  consChunk 288 0x800000000e890a9216685e5580000000153f76b1ff36e8aa800000002c9e7f243da15b0a <|
  consChunk 288 0x8000000003f3820c8bf4dc6f80000000086b48b9def16e5380000000049b70d860af8c67 <|
  consChunk 288 0x8000000005c00d9317c7b90680000000001f543d02cd585c800000000472ac81f5e58432 <|
  consChunk 288 0x800000000225dbfbf78f90aa800000000228ad2a7e813f95800000000122a5e5404fd0b8 <|
  consChunk 288 0x80000000004450099c3279bc8000000002484654e28f23c180000000006898972a3fe4ba <|
  consChunk 288 0x80000000000005652913b80780000000001e987abfaa4e9f8000000001d1793d0faf8cd9 <|
  0x800000000010114561a5da7d80000000000fd7cad69245ca8000000000000001ff9eed63

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7227` pass. -/
theorem node7227_first : firstCheck 7227 node7227 = true := by
  cega

/-- The fields `13` to `24` of the node `7227` pass. -/
theorem node7227_second : fieldsCheck 13 12 7227 node7227 = true := by
  cega

/-- The stored value of the node `7228`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7228 : ℕ :=
  consChunk 288 0x7fffffffffffac754b883fa77ffffffffffe56f2a6f2ce548000000000018314f38d9b59 <|
  consChunk 288 0x7fffffffffffe4cb3172ecfa8000000000007ebf806d38aa80000000000050a08eef6ed9 <|
  consChunk 288 0x8000000000002c7b5d4583d07fffffffffffe29d424786218000000000003d868df4599c <|
  consChunk 288 0x7ffffffffffff7d1cac5927b8000000000002d0ede32e9167ffffffffffff5911dcbfe55 <|
  consChunk 288 0x8000000000000b39bda38b0280000000000009c60c2a6c707ffffffffffff6f3a2952c93 <|
  consChunk 288 0x8000000000000b26c624bf957fffffffffffe7d9ea3876b67ffffffffffffc34d13d38dc <|
  consChunk 288 0x8000000000000a49eb980dd47ffffffffffffece52cfd1ee8000000000000001c54b56b0 <|
  consChunk 288 0x80000000000003b9cb11e0697ffffffffffffd05d47c604080000000000010510744bc23 <|
  consChunk 288 0x800000067ae263db090c469c80000003e1d874dfb5a8c32280000000000003920334d037 <|
  consChunk 288 0x80000000c148e01cd630640180000000cd375000cf2a7f8b8000000204c8e639844f7b73 <|
  consChunk 288 0x800000000cdff3cc7181f2768000000035c4985df24da8a080000000672664b86ea63c58 <|
  consChunk 288 0x800000000e720332f0d28c8f8000000014bceb3a15e67989800000002bbe39cd1d074dd6 <|
  consChunk 288 0x8000000003dd0c4cfd57b121800000000833cdffa1864810800000000477ea43d519276f <|
  consChunk 288 0x8000000005ab00655d93136e8000000000200a4008e2bf7c8000000004620bce20120bd3 <|
  consChunk 288 0x80000000021763c64d40182d8000000002198cf06e8fba2880000000012197d775b4b1d1 <|
  consChunk 288 0x8000000000432e01462283188000000002407e9f565fcb7380000000006b1bce3a4b4a20 <|
  consChunk 288 0x8000000000000542320cd88c80000000001f9b44012ec58b8000000001c44c53f22dfddf <|
  0x80000000000fffad05da47f380000000000fc9a6b2a37ad88000000000000001f82f6b38

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7228` pass. -/
theorem node7228_first : firstCheck 7228 node7228 = true := by
  cega

/-- The fields `13` to `24` of the node `7228` pass. -/
theorem node7228_second : fieldsCheck 13 12 7228 node7228 = true := by
  cega

/-- The stored value of the node `7229`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7229 : ℕ :=
  consChunk 288 0x7fffffffffffa32f3318aeb67ffffffffffe4d88afab4511800000000001855db3e74871 <|
  consChunk 288 0x7fffffffffffe05496b3d60180000000000082e41752b6d580000000000055920af4aa12 <|
  consChunk 288 0x8000000000002f4692749c327fffffffffffe14bb0d50e308000000000003f1a2c614822 <|
  consChunk 288 0x7ffffffffffff69a0e6d1afa8000000000002d85b51b373e7ffffffffffff3ec7b2405a6 <|
  consChunk 288 0x8000000000000b7bc508d09c8000000000000a8be55e15da7ffffffffffff56707f79956 <|
  consChunk 288 0x8000000000000b998f8a21947fffffffffffe7316c82d7587ffffffffffffc0052119b15 <|
  consChunk 288 0x8000000000000a5c2a7224f77ffffffffffffdf591e10669800000000000009c3db4d622 <|
  consChunk 288 0x800000000000049e4af364e27ffffffffffffd6dd2d15a4c8000000000001054d8d4308c <|
  consChunk 288 0x8000000671a9b094cb97f8aa80000003e35709d21ff4fea580000000000003c541a196d2 <|
  consChunk 288 0x80000000bf46e6e4ae970ced80000000c9e5d83b1ebe956980000001f7efad1ea994e1c5 <|
  consChunk 288 0x800000000ca4c0468113bbb280000000354e3f385d5dca7b80000000647276c429658f97 <|
  consChunk 288 0x800000000e5f5aabb3025d6d800000001445fe02371b6c9e800000002afbbbc819566a18 <|
  consChunk 288 0x8000000003c91dbbb9b5eb098000000008022399457714268000000004587a8f36ce278b <|
  consChunk 288 0x800000000598c9c72e9a5a8c800000000020d417a9eb128c8000000004530d32c082c0c9 <|
  consChunk 288 0x80000000020a3edc23d547be80000000020ba91e5650a45580000000012132a8b35cb17f <|
  consChunk 288 0x8000000000421596ee204cf7800000000239800f9d1b088580000000006d9bce941fe3e9 <|
  consChunk 288 0x800000000000051ffde0c591800000000020a212d25aefaf8000000001b889203d2d9f9e <|
  0x80000000000fec8b6229030180000000000fb9e72f4a96368000000000000001f0bf5421

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7229` pass. -/
theorem node7229_first : firstCheck 7229 node7229 = true := by
  cega

/-- The fields `13` to `24` of the node `7229` pass. -/
theorem node7229_second : fieldsCheck 13 12 7229 node7229 = true := by
  cega

/-- The stored value of the node `7230`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7230 : ℕ :=
  consChunk 288 0x7fffffffffff9ac55b664e097ffffffffffe458465fe8b8280000000000186dc11944b50 <|
  consChunk 288 0x7fffffffffffdc3d8b660ea4800000000000868208b9ce3c80000000000059f9b10fb58c <|
  consChunk 288 0x80000000000031cd8b2e7bca7fffffffffffe01f91ffd389800000000000406ab546676e <|
  consChunk 288 0x7ffffffffffff57d261b9f118000000000002dd815d3b3917ffffffffffff26ca87dd7cb <|
  consChunk 288 0x8000000000000bb0567423c48000000000000b3dcbd04d687ffffffffffff3f3c17247b4 <|
  consChunk 288 0x8000000000000bfcd6a651637fffffffffffe6a3b5a903397ffffffffffffbcdc4ad2667 <|
  consChunk 288 0x8000000000000a670e058d457ffffffffffffd25ca3ad5ef800000000000012a9fdffafe <|
  consChunk 288 0x800000000000057338d93d847ffffffffffffdd60b6d12e3800000000000104b24238e2b <|
  consChunk 288 0x800000066a59e65e129b49d480000003e52423843bdbdc3a80000000000003f549b096b2 <|
  consChunk 288 0x80000000bd9ceb8c3545ab9380000000c701e9ff7cb11bce80000001ec6a5cd65faeb54d <|
  consChunk 288 0x800000000c6fd511681ac6df8000000034ec798c28b0cc698000000062013758f64d4160 <|
  consChunk 288 0x800000000e506ebbb1b6ba348000000013d9da6eb09fce66800000002a54b62eb5500abf <|
  consChunk 288 0x8000000003b782e3060d89658000000007d5fa96c88f3d1980000000043cd52c680a8018 <|
  consChunk 288 0x800000000589191180550ad4800000000021b186494384f280000000044588848efe2ee9 <|
  consChunk 288 0x8000000001fe650cc5befbbe8000000001feec5e19e7aeda8000000001215fff02e9a1b7 <|
  consChunk 288 0x800000000041095f93563dc680000000023331cae3fe263f80000000007013f4729d486a <|
  consChunk 288 0x80000000000004fe895f9f19800000000021aba39d4c13018000000001ae18cb992ca766 <|
  0x80000000000fde73d4d7f57980000000000fa893e4fec4aa8000000000000001e94fc86d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7230` pass. -/
theorem node7230_first : firstCheck 7230 node7230 = true := by
  cega

/-- The fields `13` to `24` of the node `7230` pass. -/
theorem node7230_second : fieldsCheck 13 12 7230 node7230 = true := by
  cega

/-- The stored value of the node `7231`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7231 : ℕ :=
  consChunk 288 0x7fffffffffff932d1ba765557ffffffffffe3ed27e96c254800000000001879c8246a1a8 <|
  consChunk 288 0x7fffffffffffd881a7c332b080000000000089a04ebedceb8000000000005dde8e743a3e <|
  consChunk 288 0x80000000000034134e9ac2437fffffffffffdf171fc9ff3e800000000000417c197cf9a7 <|
  consChunk 288 0x7ffffffffffff47a12c769db8000000000002e0846c3f66f7ffffffffffff10fb13a2fa0 <|
  consChunk 288 0x8000000000000bd89cd3c2948000000000000bdcb772ba787ffffffffffff2990b0fdeab <|
  consChunk 288 0x8000000000000c5122d3e1407fffffffffffe62f5171ae887ffffffffffffb9d48ced295 <|
  consChunk 288 0x8000000000000a6acfaec1367ffffffffffffc5eea97bcce80000000000001ad7fd50174 <|
  consChunk 288 0x8000000000000638d2a2a0b47ffffffffffffe3e33d47a09800000000000103525d0c061 <|
  consChunk 288 0x8000000664bb230dcf744b2280000003e72f9edaad1dee838000000000000421ddbb8482 <|
  consChunk 288 0x80000000bc4264193cc1e2be80000000c482279f96b0f83280000001e21fe4b24da7f398 <|
  consChunk 288 0x800000000c40a030850731e180000000349d0b3e8a1283e1800000005fce03f8ec2ed92f <|
  consChunk 288 0x800000000e44abb69f13c0f0800000001377b9a2c06402178000000029c6fa90df631f4f <|
  consChunk 288 0x8000000003a80b4afbf767f58000000007af06b7225ffbfa800000000424b0ca5b29ac5a <|
  consChunk 288 0x80000000057ba390e527853b800000000022a22a48565f85800000000439597e8f59de39 <|
  consChunk 288 0x8000000001f3ce323eb9e12c8000000001f3428942db92948000000001220a9cf1487392 <|
  consChunk 288 0x8000000000400be1bb1df8bd80000000022d7dcba4ca7fac8000000000727fd57e63cca7 <|
  consChunk 288 0x80000000000004ddd16f15f5800000000022b69c369876ed8000000001a4e4846836d7ce <|
  0x80000000000fe3f4a06fbdfb80000000000f9d290e5a3c2d8000000000000001e1e1df70

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7231` pass. -/
theorem node7231_first : firstCheck 7231 node7231 = true := by
  cega

/-- The fields `13` to `24` of the node `7231` pass. -/
theorem node7231_second : fieldsCheck 13 12 7231 node7231 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
