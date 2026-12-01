/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0917
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7432` to `7439` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7432` to `7439`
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

* `node7432` to `node7439`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7432_first`, `_second` to `node7439_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7432`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7432 : ℕ :=
  consChunk 288 0x7ffffffffffff500190bc3bf7ffffffffffff0b07299e4f4800000000000106c72f7eb4d <|
  consChunk 288 0x7ffffffffffffb297adb5edf80000000000004bce5bfded480000000000006707039a740 <|
  consChunk 288 0x80000000000002593f9a64d07ffffffffffffebf3c7d2f0180000000000003d688f16398 <|
  consChunk 288 0x7fffffffffffff06bf8ac6bd80000000000001dcaf29267f7ffffffffffffe38b11ad810 <|
  consChunk 288 0x80000000000000c07b2d1ca580000000000000f81a32855f7ffffffffffffead5eb6e21d <|
  consChunk 288 0x8000000000000065799690e57fffffffffffff6129c20aa67fffffffffffffe0396271d5 <|
  consChunk 288 0x800000000000001c9465228b7fffffffffffff1bc3410f1380000000000000cf47576444 <|
  consChunk 288 0x800000000000001f907b868b8000000000000017e01d0e4d80000000000000b13a5addf2 <|
  consChunk 288 0x8000000377746e2f8227b4c080000003f16e42e6f9699c2e7ffffffffffffff1889cbd8e <|
  consChunk 288 0x800000007294dc5053b7c99580000000c8eba0aa637a2cc480000001f4c7a8714ab73d56 <|
  consChunk 288 0x8000000005ad76fe743aea7880000000386a342d71d0c797800000006075ae1c11cde93c <|
  consChunk 288 0x800000000c38a56871b2538d80000000122cb3be4322a604800000001c9f1cde22337672 <|
  consChunk 288 0x800000000394ffe6b8ada03380000000061dd145fb292e6c80000000038c851a7702ee32 <|
  consChunk 288 0x800000000348b7b0e82c274480000000001c18904c1280738000000003c8dfc34d59cc8a <|
  consChunk 288 0x800000000264b8a05b8b48ed8000000001ddce2752f7933f8000000000c0330d23caa74d <|
  consChunk 288 0x80000000001570201dfa15118000000001ee5fe6e269a0c580000000002e53a300350766 <|
  consChunk 288 0x800000000000000a09d43d0680000000000c85b57d04fde38000000000bf3fad84457ae2 <|
  0x80000000000a0ea2711099b680000000000a0aefa620b884800000000000000018f7bab0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7432` pass. -/
theorem node7432_first : firstCheck 7432 node7432 = true := by
  cega

/-- The fields `13` to `24` of the node `7432` pass. -/
theorem node7432_second : fieldsCheck 13 12 7432 node7432 = true := by
  cega

/-- The stored value of the node `7433`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7433 : ℕ :=
  consChunk 288 0x7ffffffffffff50bc34d6aac7ffffffffffff0cc3dbc1fa980000000000010449f76fef8 <|
  consChunk 288 0x7ffffffffffffb31ad375a9f80000000000004b7e420b4af800000000000066d40816c2c <|
  consChunk 288 0x800000000000025966b004a67ffffffffffffebfca47ed0a80000000000003d321b79b2a <|
  consChunk 288 0x7fffffffffffff07909e15f280000000000001d856e8c2727ffffffffffffe3c1653c83a <|
  consChunk 288 0x80000000000000c1cce2c97b80000000000000f6c03edb7b7ffffffffffffeacf1b36009 <|
  consChunk 288 0x80000000000000631463fe5e7fffffffffffff62994e8eaa7fffffffffffffdfda91c249 <|
  consChunk 288 0x800000000000001c05f87d497fffffffffffff1e2ef9002980000000000000cd5eca9e10 <|
  consChunk 288 0x800000000000001fd3a6d8108000000000000016ff217ef880000000000000b34ce49db3 <|
  consChunk 288 0x8000000379802268991a7eb780000003f5dda8ccf8e991117ffffffffffffff16876d0a4 <|
  consChunk 288 0x8000000072dbcf393e90d0ca80000000c9e7769c92f89bf780000001f6b8253cdf7fb703 <|
  consChunk 288 0x8000000005b5c084f2f5cef68000000038b8a2025f5a7c10800000006099facb20fba141 <|
  consChunk 288 0x800000000c3cb2eddd74177d8000000012273923ed9a8fb8800000001cca5becc76ca181 <|
  consChunk 288 0x800000000398a4543342394a80000000062d4aa5656ddb908000000003925f7af4246ec6 <|
  consChunk 288 0x8000000003450c8ee0e3406e80000000001c474a173f22aa8000000003cf439e4a354ae3 <|
  consChunk 288 0x8000000002670619984b8e398000000001de6498e544ab3f8000000000bdfc29e628a07b <|
  consChunk 288 0x8000000000154d3b68b0ef3a8000000001f632a5654d484f80000000002e10188556e0b6 <|
  consChunk 288 0x8000000000000009d8e66d5380000000000c968828d3c1aa8000000000be5a589b0509e9 <|
  0x80000000000a0c9d15cb582080000000000a08f80618463d800000000000000018b763ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7433` pass. -/
theorem node7433_first : firstCheck 7433 node7433 = true := by
  cega

/-- The fields `13` to `24` of the node `7433` pass. -/
theorem node7433_second : fieldsCheck 13 12 7433 node7433 = true := by
  cega

/-- The stored value of the node `7434`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7434 : ℕ :=
  consChunk 288 0x7ffffffffffff517a982bd2c7ffffffffffff0e8176f5442800000000000101cf5900d60 <|
  consChunk 288 0x7ffffffffffffb39e9d742e880000000000004b2cdfd91308000000000000669de940f96 <|
  consChunk 288 0x800000000000025979e8c5e97ffffffffffffec06473a7a180000000000003cf9c2c4b8d <|
  consChunk 288 0x7fffffffffffff087241221f80000000000001d3f95e24007ffffffffffffe3f728806e5 <|
  consChunk 288 0x80000000000000c31c09262880000000000000f5623e98bf7ffffffffffffeac9cb30427 <|
  consChunk 288 0x8000000000000060bc422b947fffffffffffff63fcca993c7fffffffffffffdf885da482 <|
  consChunk 288 0x800000000000001b80c221197fffffffffffff20abefe02c80000000000000cb7721ef0a <|
  consChunk 288 0x80000000000000202cd7a9a080000000000000161b3cc02f80000000000000b546210721 <|
  consChunk 288 0x800000037b9e507c5b25ebd580000003fa55baa40e17cf767ffffffffffffff155547440 <|
  consChunk 288 0x8000000073262dcb5cc50bbf80000000cae8689cb408a74d80000001f8b224e82ff5f4f3 <|
  consChunk 288 0x8000000005be3101aaea27e7800000003907b31d253da4a18000000060bf868fe88832fc <|
  consChunk 288 0x800000000c40839b551ffd94800000001222790b1d41a78a800000001cf6e8bb7a4933eb <|
  consChunk 288 0x80000000039c569973bed3bc80000000063cf3ca943b857b800000000398257b3fd6631f <|
  consChunk 288 0x80000000034190373b238baf80000000001c7424026144af8000000003d6055644e94f25 <|
  consChunk 288 0x8000000002690d2640bc00ed8000000001def9da4b0db2a18000000000bbcee2afd022e9 <|
  consChunk 288 0x800000000015271682dc65318000000001fe32748f7eb94580000000002dd102cfdc795c <|
  consChunk 288 0x8000000000000009a8f6791980000000000ca6e9adaee23f8000000000bd97b64edddfc9 <|
  0x80000000000a0a8ebf8cfe4280000000000a06f72484d38d800000000000000018779458

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7434` pass. -/
theorem node7434_first : firstCheck 7434 node7434 = true := by
  cega

/-- The fields `13` to `24` of the node `7434` pass. -/
theorem node7434_second : fieldsCheck 13 12 7434 node7434 = true := by
  cega

/-- The stored value of the node `7435`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7435 : ℕ :=
  consChunk 288 0x7ffffffffffff523caa291507ffffffffffff103ff927bf98000000000000ff574e857bc <|
  consChunk 288 0x7ffffffffffffb42304dae1080000000000004ada3bec01780000000000006664b414b6e <|
  consChunk 288 0x800000000000025979841f127ffffffffffffec10ac2afc280000000000003cbf9118bb5 <|
  consChunk 288 0x7fffffffffffff0963e212cc80000000000001cf972e6e0e7ffffffffffffe42c5b34bf0 <|
  consChunk 288 0x80000000000000c4683a0f6780000000000000f4004610c37ffffffffffffeac5f6541a4 <|
  consChunk 288 0x800000000000005e71954c017fffffffffffff65545b2fdf7fffffffffffffdf4283a198 <|
  consChunk 288 0x800000000000001b04a86a9d7fffffffffffff233913b29280000000000000c9905e1fbe <|
  consChunk 288 0x80000000000000209b360c41800000000000001535064a4280000000000000b725d6655f <|
  consChunk 288 0x800000037dcedba9a9030a2a80000003fed66308758388e87ffffffffffffff14f0a5539 <|
  consChunk 288 0x800000007373fc9c143f230b80000000cbee80076889134880000001fab5b4a4821cbc1a <|
  consChunk 288 0x8000000005c6c82fb9c18147800000003957683504ce415a8000000060e659a3c88b4686 <|
  consChunk 288 0x800000000c441a991eeadc0080000000121e77cb947a590c800000001d24c374fb044687 <|
  consChunk 288 0x8000000003a016e1bec51df580000000064cca84dd17ff7d80000000039dd69c91458828 <|
  consChunk 288 0x80000000033e4445e1b3f21380000000001c9ec9d829b7d88000000003dd24ccc5d7ff0b <|
  consChunk 288 0x80000000026acdbbac36499e8000000001df8de985656ebe8000000000b9ace1bf7934ce <|
  consChunk 288 0x800000000014fe35dd289cfb8000000002065d5aeba7f19d80000000002d968814072f46 <|
  consChunk 288 0x800000000000000979feae8780000000000cb67a118e63e48000000000bcf7ee1259fffb <|
  0x80000000000a0877e1bea9d180000000000a04ed6d223246800000000000000018384b5c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7435` pass. -/
theorem node7435_first : firstCheck 7435 node7435 = true := by
  cega

/-- The fields `13` to `24` of the node `7435` pass. -/
theorem node7435_second : fieldsCheck 13 12 7435 node7435 = true := by
  cega

/-- The stored value of the node `7436`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7436 : ℕ :=
  consChunk 288 0x7ffffffffffff53025d2e9747ffffffffffff11ff627fb058000000000000fce1cff2455 <|
  consChunk 288 0x7ffffffffffffb4a805614b680000000000004a865a36d4b8000000000000662872c8a32 <|
  consChunk 288 0x8000000000000259659dc67b7ffffffffffffec1bd04cb6480000000000003c83901eb00 <|
  consChunk 288 0x7fffffffffffff0a6501e7a180000000000001cb30e051917ffffffffffffe460ff1651f <|
  consChunk 288 0x80000000000000c5b0fee23a80000000000000f29a6c50b77ffffffffffffeac398e4a26 <|
  consChunk 288 0x800000000000005c34ab19307fffffffffffff66a030f5ac7fffffffffffffdf08b5dd84 <|
  consChunk 288 0x800000000000001a9197ae847fffffffffffff25d561b13580000000000000c7aa8282d3 <|
  consChunk 288 0x80000000000000211de60bdc80000000000000144d1b7f0480000000000000b8ebccd7fb <|
  consChunk 288 0x8000000380118f98664fe8e480000004035f77bc801bc3d37ffffffffffffff1555faf06 <|
  consChunk 288 0x8000000073c539756e616ab280000000ccf9bc33787a14c680000001fcc2cffffd29637d <|
  consChunk 288 0x8000000005cf85602b6a52bb8000000039a7be6c30768e7080000000610e76af36227f84 <|
  consChunk 288 0x800000000c477a1d07fa5ede80000000121b37f3e4628052800000001d53e9da8f072d74 <|
  consChunk 288 0x8000000003a3e54fdb2a79da80000000065ccbfa7814493e8000000003a372192e0b1242 <|
  consChunk 288 0x80000000033b2a05f3f246ad80000000001cc6ecc31837998000000003e4a1747f1a51d9 <|
  consChunk 288 0x80000000026c47c961667d628000000001e020bc3ccddf158000000000b7979da39a207c <|
  consChunk 288 0x800000000014d328aa52e08f80000000020eb11f5d9053c680000000002d60cda5a21598 <|
  consChunk 288 0x80000000000000094bf9806380000000000cc4dc9f9ef9b78000000000bc7b15ef232f51 <|
  0x80000000000a0658f698405880000000000a02db5d88c3f3800000000000000017f9885a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7436` pass. -/
theorem node7436_first : firstCheck 7436 node7436 = true := by
  cega

/-- The fields `13` to `24` of the node `7436` pass. -/
theorem node7436_second : fieldsCheck 13 12 7436 node7436 = true := by
  cega

/-- The stored value of the node `7437`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7437 : ℕ :=
  consChunk 288 0x7ffffffffffff53cba7104b97ffffffffffff13bfb5de6108000000000000fa6ed259cc9 <|
  consChunk 288 0x7ffffffffffffb52d9dc3b0080000000000004a313ba2b8b800000000000065e92c52b51 <|
  consChunk 288 0x80000000000002593e2720a57ffffffffffffec27b19be9980000000000003c45c69b350 <|
  consChunk 288 0x7fffffffffffff0b7537b26680000000000001c6c6d768897ffffffffffffe49518465f5 <|
  consChunk 288 0x80000000000000c6f5ccf67d80000000000000f130cbbfdf7ffffffffffffeac2b0b9782 <|
  consChunk 288 0x800000000000005a05b7de517fffffffffffff67e089b5c77fffffffffffffdeda990cd7 <|
  consChunk 288 0x800000000000001a278445e27fffffffffffff287fe8f24e80000000000000c5c5959893 <|
  consChunk 288 0x8000000000000021b407aca9800000000000001364216e5680000000000000ba97cd5eed <|
  consChunk 288 0x8000000382661dd3a5dadcea8000000407f0b67b4e82553f7ffffffffffffff1680d02f6 <|
  consChunk 288 0x800000007419db13d10bf72d80000000ce0a1219ef74ccab80000001fed95f549b5f9c1d <|
  consChunk 288 0x8000000005d86776e38976f68000000039f8aeec1962f8fb800000006137da361934f9e4 <|
  consChunk 288 0x800000000c4aa34943a5f211800000001218ba40cf442545800000001d8457443f909635 <|
  consChunk 288 0x8000000003a7c1fc600d8a9380000000066cf499ad9977ca8000000003a8f6d4f6efadc5 <|
  consChunk 288 0x80000000033842711dda075780000000001cec45c19edb168000000003ec7a55b2add2fb <|
  consChunk 288 0x80000000026d7b2dd7fb08628000000001e0b23eae2f8f8c8000000000b590598285aebd <|
  consChunk 288 0x800000000014a685e573bbb58000000002172b4733c3103680000000002d2ff6bc6bdfb6 <|
  consChunk 288 0x80000000000000091ee1850d80000000000cd1b98cec97398000000000bc2134a960321c <|
  0x80000000000a0431f2c70b0e80000000000a00c10617abee800000000000000017bb4ab3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7437` pass. -/
theorem node7437_first : firstCheck 7437 node7437 = true := by
  cega

/-- The fields `13` to `24` of the node `7437` pass. -/
theorem node7437_second : fieldsCheck 13 12 7437 node7437 = true := by
  cega

/-- The stored value of the node `7438`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7438 : ℕ :=
  consChunk 288 0x7ffffffffffff549880bcfa67ffffffffffff1580f890d8a8000000000000f7fe483d2e7 <|
  consChunk 288 0x7ffffffffffffb5b3cf7e60a800000000000049dade57cfc800000000000065a6e4b43c3 <|
  consChunk 288 0x800000000000025902eaec2b7ffffffffffffec344f006d780000000000003c0638ab5cd <|
  consChunk 288 0x7fffffffffffff0c942f083c80000000000001c25957111d7ffffffffffffe4c8ad1b8ed <|
  consChunk 288 0x80000000000000c83607846380000000000000efc381feba7ffffffffffffeac33d1f38e <|
  consChunk 288 0x8000000000000057e4d7fbf47fffffffffffff6915af38d87fffffffffffffdeb7c56c64 <|
  consChunk 288 0x8000000000000019c669ddb37fffffffffffff2b37c95df480000000000000c3e1a0ffca <|
  consChunk 288 0x80000000000000225cb76ee880000000000000127ac3f0e380000000000000bc29a2908c <|
  consChunk 288 0x8000000384cc20d0b9996bfd800000040c89c6ebfe29b8727ffffffffffffff186bcf8b3 <|
  consChunk 288 0x800000007471d2672f13ac9d80000000cf1f6e2e644a504d8000000200f93a3bf2d61959 <|
  consChunk 288 0x8000000005e16cfe8b763f6f800000003a4a2f5b17b0c0578000000061627b554c8cb18e <|
  consChunk 288 0x800000000c4d964d3c9eb8e9800000001216fdf4921302a7800000001db60521c244385a <|
  consChunk 288 0x8000000003abacf64764d63580000000067d402e3a67afac8000000003ae63630f175d7d <|
  consChunk 288 0x8000000003358e3d55447c0f80000000001d0e972978f13e8000000003f4ae2757db2e6d <|
  consChunk 288 0x80000000026e67ba8b1c61e08000000001e14254a61877b28000000000b3982d8103bdb6 <|
  consChunk 288 0x80000000001478e85e04d6ae80000000021fc91befc3dec580000000002d04228def3f15 <|
  consChunk 288 0x8000000000000008f2b1758280000000000cdcbed9f57d548000000000bbea46e961ab66 <|
  0x80000000000a0202bfbe13b2800000000009fe9e3fe0a66d8000000000000000177d91c1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7438` pass. -/
theorem node7438_first : firstCheck 7438 node7438 = true := by
  cega

/-- The fields `13` to `24` of the node `7438` pass. -/
theorem node7438_second : fieldsCheck 13 12 7438 node7438 = true := by
  cega

/-- The stored value of the node `7439`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7439 : ℕ :=
  consChunk 288 0x7ffffffffffff5568e52935b7ffffffffffff1743314a10e8000000000000f59022931ab <|
  consChunk 288 0x7ffffffffffffb63a9de49da800000000000049833ead779800000000000065619df4049 <|
  consChunk 288 0x8000000000000258b399f65a7ffffffffffffec41a8032d980000000000003bc4e8964f5 <|
  consChunk 288 0x7fffffffffffff0dc1a22ec580000000000001bde88be96f7ffffffffffffe4fbc570ea2 <|
  consChunk 288 0x80000000000000c97106569180000000000000ee52af0ad17ffffffffffffeac53e5abab <|
  consChunk 288 0x8000000000000055d21570a27fffffffffffff6a3ff3bf3c7fffffffffffffde9fca749e <|
  consChunk 288 0x80000000000000196e4848467fffffffffffff2dfc2f59de80000000000000c1feb0b8cf <|
  consChunk 288 0x8000000000000023170f3ff5800000000000001191b2580380000000000000bda11ab7f2 <|
  consChunk 288 0x80000003874323e3b35b471680000004112a41535270c9dc7ffffffffffffff1b10f3694 <|
  consChunk 288 0x8000000074cd0d14bc11617780000000d039b806da21fe968000000203222d891712c5c1 <|
  consChunk 288 0x8000000005ea944f916e1505800000003a9c331492651a1580000000618e4daa4ad3cb9e <|
  consChunk 288 0x800000000c5052c15fa208ca800000001216017b1e97e2d8800000001de8ebe1984c0e34 <|
  consChunk 288 0x8000000003afa645a412164280000000068daa17447117888000000003b3b61fc9c2c37c <|
  consChunk 288 0x8000000003330df5fcb2d4ee80000000001d2dace31b1b868000000003fd3b77cd43c5b8 <|
  consChunk 288 0x80000000026f0d469478c88f8000000001e1d0dc5a9936198000000000b1b0150a896bab <|
  consChunk 288 0x8000000000144aea7a72646e80000000022887b7dfd5fcfd80000000002cdd6a43965ad8 <|
  consChunk 288 0x8000000000000008c7642c6e80000000000ce5a06cf100418000000000bbd6468532176e <|
  0x800000000009ffcb0f4b88f6800000000009fc72be568f8c800000000000000017405cdb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7439` pass. -/
theorem node7439_first : firstCheck 7439 node7439 = true := by
  cega

/-- The fields `13` to `24` of the node `7439` pass. -/
theorem node7439_second : fieldsCheck 13 12 7439 node7439 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
