/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0840
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6816` to `6823` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6816` to `6823`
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

* `node6816` to `node6823`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6816_first`, `_second` to `node6823_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6816`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6816 : ℕ :=
  consChunk 288 0x7ffffffffffffedd1ae57fbc7ffffffffffffd9050d832cc800000000000007eed57e0f2 <|
  consChunk 288 0x7fffffffffffff491da19b4980000000000000a5fd4aa4dc80000000000001198c0fb794 <|
  consChunk 288 0x800000000000006b1725d7207fffffffffffffb4fd6aa3b1800000000000005a63c9bfbc <|
  consChunk 288 0x7fffffffffffffdd03cc123b8000000000000040733bb1377fffffffffffffc265adc60a <|
  consChunk 288 0x80000000000000316b47db5b800000000000001e09f4d3827fffffffffffffe6296ead66 <|
  consChunk 288 0x8000000000000003db0a04597fffffffffffffe3b7a040df7ffffffffffffffed617e946 <|
  consChunk 288 0x8000000000000007b8f8cd2c7fffffffffffffe0bb123e4d8000000000000013fa761241 <|
  consChunk 288 0x800000000000001571950df98000000000000004320fbfe0800000000000001149d8ed1b <|
  consChunk 288 0x800000000406f3d86de5f371800000000066c932edcc75b88000000000000002aba776ea <|
  consChunk 288 0x80000000005c3546179fea638000000000c08c89a9e9fb3c8000000001034abf61c9be48 <|
  consChunk 288 0x800000000009f0d1cd70ee7a8000000000201c93c20045bd80000000004ddff8c2360a20 <|
  consChunk 288 0x80000000000a02d8ba36023980000000000cf876c4b46c4e80000000001bf84f39f26aa4 <|
  consChunk 288 0x8000000000025c4316d25b2380000000000448b577d0e8bd80000000000234e301918549 <|
  consChunk 288 0x80000000000297c788083ad580000000000022f7c5d90b6b800000000004b90219023137 <|
  consChunk 288 0x800000000001b5a459baeff48000000000013e994c24639c80000000000093856e9bb4dd <|
  consChunk 288 0x8000000000000c6f80d7deb28000000000015aa379a89b278000000000001d9c8a2af995 <|
  consChunk 288 0x800000000000000d9c9a39aa800000000000116a84f64481800000000000e64231248d7e <|
  0x80000000000110f717c14e3580000000000087119c7dffdd80000000000000003b91716e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6816` pass. -/
theorem node6816_first : firstCheck 6816 node6816 = true := by
  cega

/-- The fields `13` to `24` of the node `6816` pass. -/
theorem node6816_second : fieldsCheck 13 12 6816 node6816 = true := by
  cega

/-- The stored value of the node `6817`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6817 : ℕ :=
  consChunk 288 0x7ffffffffffffed9c007202b7ffffffffffffd882668e37d80000000000000805ae77299 <|
  consChunk 288 0x7fffffffffffff46b0c3f7eb80000000000000a7e0e66427800000000000011d42c34eed <|
  consChunk 288 0x800000000000006c798302707fffffffffffffb3d53142cc800000000000005b570e7a7b <|
  consChunk 288 0x7fffffffffffffdc71b753b4800000000000004143acd00e7fffffffffffffc1af9ec62a <|
  consChunk 288 0x80000000000000321c709401800000000000001e6dda184f7fffffffffffffe5f834c8fc <|
  consChunk 288 0x8000000000000003d00e3cb37fffffffffffffe3607c8b627ffffffffffffffee22945a9 <|
  consChunk 288 0x8000000000000007d1f4fa687fffffffffffffe0455c4ae88000000000000014376c44cf <|
  consChunk 288 0x8000000000000015beed2f0d8000000000000004466334ee800000000000001176387e5e <|
  consChunk 288 0x8000000004143de0f9d97fef8000000000685dcf681ee6758000000000000002bfefedc6 <|
  consChunk 288 0x80000000005d69b43b28a0518000000000c2fb7f497f7940800000000106a5e66b31eb10 <|
  consChunk 288 0x80000000000a13b3dcee661780000000002089c95e296b4b80000000004edb60d5439f99 <|
  consChunk 288 0x80000000000a230098d80aed80000000000d2415a40d5cfb80000000001c527e197fb1b3 <|
  consChunk 288 0x80000000000263e26b8807df80000000000458e5fc81b7328000000000023d2314b84db3 <|
  consChunk 288 0x800000000002a07e79b9dda380000000000023d36b31ea3d800000000004c808991b42eb <|
  consChunk 288 0x800000000001bb2ad3fc1dcf80000000000142a091499eef8000000000009651878c20dd <|
  consChunk 288 0x8000000000000cbf5751be0c8000000000015f8223e695d18000000000001e0bd0c60004 <|
  consChunk 288 0x800000000000000dde9a22058000000000001202c40bfd23800000000000e913e7e81c24 <|
  0x80000000000111f54088aa688000000000008816bf1d48e980000000000000003bb8a931

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6817` pass. -/
theorem node6817_first : firstCheck 6817 node6817 = true := by
  cega

/-- The fields `13` to `24` of the node `6817` pass. -/
theorem node6817_second : fieldsCheck 13 12 6817 node6817 = true := by
  cega

/-- The stored value of the node `6818`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6818 : ℕ :=
  consChunk 288 0x7ffffffffffffed65e0a07867ffffffffffffd7fe48d2ec38000000000000081cad87169 <|
  consChunk 288 0x7fffffffffffff443db82af480000000000000a9c81387728000000000000121039f4ae3 <|
  consChunk 288 0x800000000000006ddec18c5b7fffffffffffffb2a968e21f800000000000005c4ba80187 <|
  consChunk 288 0x7fffffffffffffdbdd62d784800000000000004215069ad57fffffffffffffc0f8222c67 <|
  consChunk 288 0x8000000000000032ce957bd9800000000000001ed322d2187fffffffffffffe5c71cb8fb <|
  consChunk 288 0x8000000000000003c47f3e907fffffffffffffe30835624c7ffffffffffffffeeead639a <|
  consChunk 288 0x8000000000000007eaeef1457fffffffffffffdfcf198f1a8000000000000014753c1da9 <|
  consChunk 288 0x80000000000000160cc0ef9c80000000000000045b78a3de8000000000000011a33c1a60 <|
  consChunk 288 0x800000000421af89d1c4d79b800000000069f872f48c932b8000000000000002d43d5d29 <|
  consChunk 288 0x80000000005ea15482dfd55d8000000000c5703d9003535780000000010a0abf7977c1d5 <|
  consChunk 288 0x80000000000a36d133a0c07b800000000020f802c8cf0d4680000000004fd8b8d2a54835 <|
  consChunk 288 0x80000000000a434652ecb61380000000000d5004288a3afd80000000001cad355d8d7e82 <|
  consChunk 288 0x8000000000026b9d69389bdd800000000004693b788635d080000000000245748d565e07 <|
  consChunk 288 0x800000000002a94c4015af0280000000000024b7c8ddc4b6800000000004d70a188bb3d8 <|
  consChunk 288 0x800000000001c0a84ca08e3d80000000000146b76ef1c32e8000000000009922fb82c4be <|
  consChunk 288 0x8000000000000d1332b5f8db800000000001646fdd3987b38000000000001e7e69bfb5b8 <|
  consChunk 288 0x800000000000000e2200a6e7800000000000129deb811bac800000000000ebe617ca1cda <|
  0x80000000000112f51a25dc21800000000000891eddf88a1980000000000000003bdff3f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6818` pass. -/
theorem node6818_first : firstCheck 6818 node6818 = true := by
  cega

/-- The fields `13` to `24` of the node `6818` pass. -/
theorem node6818_second : fieldsCheck 13 12 6818 node6818 = true := by
  cega

/-- The stored value of the node `6819`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6819 : ℕ :=
  consChunk 288 0x7ffffffffffffed2f4c2009b7ffffffffffffd778b20ac7380000000000000833d6930cf <|
  consChunk 288 0x7fffffffffffff41c471596a80000000000000abb2f2c80c8000000000000124cebbae04 <|
  consChunk 288 0x800000000000006f46e5eac07fffffffffffffb17a145e4b800000000000005d41b6837e <|
  consChunk 288 0x7fffffffffffffdb46b821fc8000000000000042e73995157fffffffffffffc03f1927f7 <|
  consChunk 288 0x800000000000003381a494b3800000000000001f39d6274b7fffffffffffffe5960ea6c0 <|
  consChunk 288 0x8000000000000003b86b9f727fffffffffffffe2aeb686e37ffffffffffffffefbaf3280 <|
  consChunk 288 0x800000000000000803d68f8b7fffffffffffffdf585a477e8000000000000014b3ec51fb <|
  consChunk 288 0x80000000000000165b059e2680000000000000047153e44b8000000000000011d0f64773 <|
  consChunk 288 0x80000000042f4992ec3c6c6f80000000006b997a0da90d3a8000000000000002e88b378f <|
  consChunk 288 0x80000000005fdc503dc949648000000000c7eaf06a664ec480000000010d79ad33e073dd <|
  consChunk 288 0x80000000000a5a28f093d10580000000002167527a5f6f69800000000050d814839298bb <|
  consChunk 288 0x80000000000a63ac6fd8622c80000000000d7c4b179e505380000000001d087e08eb2f45 <|
  consChunk 288 0x8000000000027374897c844580000000000479b96c56fbfd8000000000024dd91b3d80b9 <|
  consChunk 288 0x800000000002b2329634d3a680000000000025a50d8e16ea800000000004e60625fa4ed6 <|
  consChunk 288 0x800000000001c61c11644a8a8000000000014ade33f3a5888000000000009bfa49eb7f1c <|
  consChunk 288 0x8000000000000d6b2d286833800000000001696d96d64e948000000000001ef44412d1cf <|
  consChunk 288 0x800000000000000e66d65a6c800000000000133bf8002ced800000000000eeb862c9a8fb <|
  0x80000000000113f699029e838000000000008a29f4f0b28c80000000000000003c0758a4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6819` pass. -/
theorem node6819_first : firstCheck 6819 node6819 = true := by
  cega

/-- The fields `13` to `24` of the node `6819` pass. -/
theorem node6819_second : fieldsCheck 13 12 6819 node6819 = true := by
  cega

/-- The stored value of the node `6820`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6820 : ℕ :=
  consChunk 288 0x7ffffffffffffecf83b5e4577ffffffffffffd6f19a9c10b8000000000000084b31fa36d <|
  consChunk 288 0x7fffffffffffff3f44a1252f80000000000000ada1e5d1488000000000000128a47af994 <|
  consChunk 288 0x8000000000000070b22aaf0b7fffffffffffffb0471e626e800000000000005e398faabb <|
  consChunk 288 0x7fffffffffffffdaad87ec668000000000000043ba5dfba77fffffffffffffbf8437d6de <|
  consChunk 288 0x800000000000003435ab004f800000000000001fa1f9ab487fffffffffffffe564d5c24b <|
  consChunk 288 0x8000000000000003abf42bb37fffffffffffffe253de1b657fffffffffffffff0946aa83 <|
  consChunk 288 0x80000000000000081c92040f7fffffffffffffdee1185c3a8000000000000014f3818082 <|
  consChunk 288 0x8000000000000016a9b72b17800000000000000487ed9ca58000000000000011ff818868 <|
  consChunk 288 0x80000000043d0ddcf1d4fdbc80000000006d4186f11a8ace8000000000000002fce087e7 <|
  consChunk 288 0x8000000000611b192e9502f28000000000ca6c32ca5ceb9c800000000110f3a47d8f72f5 <|
  consChunk 288 0x80000000000a7dc0e2c863a8800000000021d7ef26b7ba80800000000051d9c576e3d094 <|
  consChunk 288 0x80000000000a844299574c4e80000000000da9062990a50080000000001d648003716087 <|
  consChunk 288 0x8000000000027b6811b371078000000000048a6ae1b520a6800000000002565602b0ccab <|
  consChunk 288 0x800000000002bb35f1c2bacc800000000000269b0da92d58800000000004f502ef0b290d <|
  consChunk 288 0x800000000001cb882ff08b1a8000000000014f150ba3d51e8000000000009ed998fc2878 <|
  consChunk 288 0x8000000000000dc72b7b7a608000000000016e7da0d56fc68000000000001f6cf5437d32 <|
  consChunk 288 0x800000000000000ead24095f80000000000013dcf1d042cc800000000000f18afc7631b9 <|
  0x80000000000114f9acc8d6768000000000008b37fa36a4d080000000000000003c2ee077

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6820` pass. -/
theorem node6820_first : firstCheck 6820 node6820 = true := by
  cega

/-- The fields `13` to `24` of the node `6820` pass. -/
theorem node6820_second : fieldsCheck 13 12 6820 node6820 = true := by
  cega

/-- The stored value of the node `6821`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6821 : ℕ :=
  consChunk 288 0x7ffffffffffffecc0a3406ab7ffffffffffffd668f6d8a0080000000000000862cb519bb <|
  consChunk 288 0x7fffffffffffff3cbdc75c3180000000000000af957e5ed0800000000000012c8578526f <|
  consChunk 288 0x800000000000007220f38f847fffffffffffffaf105e5f43800000000000005f33b07cb3 <|
  consChunk 288 0x7fffffffffffffda11903d2a80000000000000448eaac3ac7fffffffffffffbec7110c66 <|
  consChunk 288 0x8000000000000034eace514080000000000000200b91949f7fffffffffffffe533284df1 <|
  consChunk 288 0x80000000000000039f46c0c07fffffffffffffe1f78068b07fffffffffffffff1795abc8 <|
  consChunk 288 0x800000000000000835007c727fffffffffffffde693c0b61800000000000001533fe5f4b <|
  consChunk 288 0x8000000000000016f8d6de9780000000000000049f36068180000000000000122efdda8c <|
  consChunk 288 0x80000000044aff233edf389a80000000006ef16b4bdf50338000000000000003114da31d <|
  consChunk 288 0x8000000000625e57230500428000000000ccf4f2e0c142918000000001147a0723d34cc6 <|
  consChunk 288 0x80000000000aa1a3f32c76768000000000224a2a8d5653c2800000000052de4b700b64eb <|
  consChunk 288 0x80000000000aa5224e9e9f7780000000000dd65f2e99d20380000000001dc17a4aee9b76 <|
  consChunk 288 0x80000000000283782052fee48000000000049b6084e23d788000000000025ef332e95c2c <|
  consChunk 288 0x800000000002c45cd11a83b480000000000027995a40d084800000000005040ba1f2f02a <|
  consChunk 288 0x800000000001d0f0cdbeb9a4800000000001535c06bd507e800000000000a1c44e00adfd <|
  consChunk 288 0x8000000000000e26ea0ae34880000000000173a352e0c3558000000000001fe7cf9fb55b <|
  consChunk 288 0x800000000000000ef4f2bcfc8000000000001480ecaec31b800000000000f45e88fbfa1b <|
  0x80000000000115fe39ddd2268000000000008c48d647def680000000000000003c569a85

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6821` pass. -/
theorem node6821_first : firstCheck 6821 node6821 = true := by
  cega

/-- The fields `13` to `24` of the node `6821` pass. -/
theorem node6821_second : fieldsCheck 13 12 6821 node6821 = true := by
  cega

/-- The stored value of the node `6822`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6822 : ℕ :=
  consChunk 288 0x7ffffffffffffec88773a7517ffffffffffffd5deb9209ec8000000000000087aaf60779 <|
  consChunk 288 0x7fffffffffffff3a2f4c7ff080000000000000b18e625666800000000000013072694a49 <|
  consChunk 288 0x800000000000007393b769027fffffffffffffadd5a13d08800000000000006030a60f11 <|
  consChunk 288 0x7fffffffffffffd972866fb080000000000000456465f2897fffffffffffffbe0729b60c <|
  consChunk 288 0x8000000000000035a140d651800000000000002076a13dc67fffffffffffffe500b4c377 <|
  consChunk 288 0x80000000000000039295e4e57fffffffffffffe1996e016c7fffffffffffffff26c2c15e <|
  consChunk 288 0x80000000000000084cfe88da7fffffffffffffddf0a4139d800000000000001575643c56 <|
  consChunk 288 0x800000000000001748691fd08000000000000004b7199d1b80000000000000125f8cb04f <|
  consChunk 288 0x8000000004592085fe4a41fb800000000070aa07a45c511f800000000000000325e81239 <|
  consChunk 288 0x800000000063a6c9a3e34d6b8000000000cf8643eef8220f8000000001180e66a35c7640 <|
  consChunk 288 0x80000000000ac5df7f1ee22c800000000022be6253a1c517800000000053e63a9b5fdfbb <|
  consChunk 288 0x80000000000ac6696927a9ce80000000000e0486166f894f80000000001e1fb60454c1f7 <|
  consChunk 288 0x8000000000028ba4c3581e93800000000004acad84cdc2bf80000000000267b9c84d9618 <|
  consChunk 288 0x800000000002cdae966aba84800000000000289f67661671800000000005132dba7ea861 <|
  consChunk 288 0x800000000001d65b100cd50e80000000000157b32a006f3d800000000000a4be6338217c <|
  consChunk 288 0x8000000000000e8a12c69c2d80000000000178e27c332307800000000000206407ad5fa0 <|
  consChunk 288 0x800000000000000f3e4bbcbc8000000000001528080b68ba800000000000f733e604948d <|
  0x8000000000011704304ef4ea8000000000008d5c7d3d52b880000000000000003c7e90b0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6822` pass. -/
theorem node6822_first : firstCheck 6822 node6822 = true := by
  cega

/-- The fields `13` to `24` of the node `6822` pass. -/
theorem node6822_second : fieldsCheck 13 12 6822 node6822 = true := by
  cega

/-- The stored value of the node `6823`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6823 : ℕ :=
  consChunk 288 0x7ffffffffffffec4fabc50597ffffffffffffd552d4754f780000000000000892e9ca398 <|
  consChunk 288 0x7fffffffffffff3798a1831780000000000000b38d2ac69c80000000000001346bf9b7ab <|
  consChunk 288 0x80000000000000750ae5e4217fffffffffffffac96b3f02e800000000000006130f202e0 <|
  consChunk 288 0x7fffffffffffffd8d0230aec80000000000000463bd1a11b7fffffffffffffbd440fc179 <|
  consChunk 288 0x800000000000003659335bf38000000000000020e32bd4f37fffffffffffffe4cd314835 <|
  consChunk 288 0x8000000000000003860ee6457fffffffffffffe1397af5b97fffffffffffffff36f2e442 <|
  consChunk 288 0x8000000000000008646b46f57fffffffffffffdd772fa3b68000000000000015b7b3b630 <|
  consChunk 288 0x80000000000000179872c6128000000000000004cf86b7928000000000000012914c42f1 <|
  consChunk 288 0x80000000046774fd7e1006ed8000000000726c278896b72380000000000000033ac59181 <|
  consChunk 288 0x800000000064f5243b2412e48000000000d221278cff91b580000000011bb23c1d36e66c <|
  consChunk 288 0x80000000000aea803464a27b80000000002334ee293e89f6800000000054f21d0d43ac0e <|
  consChunk 288 0x80000000000ae833a0cdc2f780000000000e33a79122721a80000000001e7f7733aca67e <|
  consChunk 288 0x80000000000293ee1316a267800000000004be63e6707e5c80000000000270b24cb3e64e <|
  consChunk 288 0x800000000002d7322e9fe3fa80000000000029acb9fdadf78000000000052275cf3e34f1 <|
  consChunk 288 0x800000000001dbcbd039271a8000000000015c1a7f61ea67800000000000a7cba0303a5d <|
  consChunk 288 0x8000000000000ef05805ee978000000000017e3eb9a16ac080000000000020e0e1094920 <|
  consChunk 288 0x800000000000000f8938903c80000000000015d26fb9a098800000000000fa0be9162852 <|
  0x800000000001180b83dffd358000000000008e72e7527d7d80000000000000003ca6cafe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6823` pass. -/
theorem node6823_first : firstCheck 6823 node6823 = true := by
  cega

/-- The fields `13` to `24` of the node `6823` pass. -/
theorem node6823_second : fieldsCheck 13 12 6823 node6823 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
