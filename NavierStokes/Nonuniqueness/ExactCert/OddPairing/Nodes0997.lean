/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0985
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7976` to `7983` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7976` to `7983`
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

* `node7976` to `node7983`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7976_first`, `_second` to `node7983_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7976`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7976 : ℕ :=
  consChunk 288 0x7ffffffffffffff81cb213a07ffffffffffffff85b973e51800000000000000779382bfe <|
  consChunk 288 0x7ffffffffffffffa2d9b083980000000000000065bb999188000000000000006f0e98851 <|
  consChunk 288 0x8000000000000004137868ae7ffffffffffffffe2cc7e4ed8000000000000004bfe7efe6 <|
  consChunk 288 0x7fffffffffffffff7097cc2b8000000000000002464f00247ffffffffffffffceff3ef86 <|
  consChunk 288 0x800000000000000157624d508000000000000005add32d677ffffffffffffffe4ff5abc1 <|
  consChunk 288 0x7ffffffffffffffe8f12f0ea7ffffffffffffffd0f461d727ffffffffffffffde92adae3 <|
  consChunk 288 0x8000000000000002afbcadab7fffffffffffffff9edf9343800000000000000272a11409 <|
  consChunk 288 0x800000000000000057b1601f8000000000000001e8e8d2268000000000000001134a423f <|
  consChunk 288 0x800000000361dd23b38b33d380000000031e94f685092b757ffffffffffffffe624f2f5d <|
  consChunk 288 0x8000000001d982210881e29d8000000002520601abab4ca680000000031c8683b4097a34 <|
  consChunk 288 0x800000000022ef21ccb304928000000001186604bb2d42cb800000000186a1df7a53efec <|
  consChunk 288 0x80000000006548ab47fe092c8000000000a32abac13fc3b78000000000e2a5b8fadd0904 <|
  consChunk 288 0x800000000023abdf854be48b800000000048f671f3490ef3800000000025053f983f465d <|
  consChunk 288 0x800000000021f7b06525f73f80000000000b745f96fabd7f8000000000385f5b381571d3 <|
  consChunk 288 0x8000000000202b2f82c4ae05800000000008f25621c1f95d80000000001d2b96340d18a6 <|
  consChunk 288 0x80000000000d446794b4d3d480000000001371d72ce6573180000000000e33a10e7bf5e0 <|
  consChunk 288 0x800000000000000003f903d280000000000a6bcc38abfbe480000000000abe107ac294df <|
  0x800000000000c2864619b320800000000000499b5ace1c53800000000000000001e3d059

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7976` pass. -/
theorem node7976_first : firstCheck 7976 node7976 = true := by
  cega

/-- The fields `13` to `24` of the node `7976` pass. -/
theorem node7976_second : fieldsCheck 13 12 7976 node7976 = true := by
  cega

/-- The stored value of the node `7977`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7977 : ℕ :=
  consChunk 288 0x7ffffffffffffff8cc3325a47ffffffffffffff9088f874b8000000000000006d4c8d9aa <|
  consChunk 288 0x7ffffffffffffffab6f8983d8000000000000005c90338f2800000000000000653037d3f <|
  consChunk 288 0x8000000000000003a7d54d937ffffffffffffffe57c38bc58000000000000004499941fc <|
  consChunk 288 0x7fffffffffffffff97b8d9c88000000000000001fe8c7ae97ffffffffffffffd4ad3295b <|
  consChunk 288 0x8000000000000001241a5bac8000000000000005899b6c467ffffffffffffffe8ca69bfd <|
  consChunk 288 0x7ffffffffffffffe74bd22727ffffffffffffffd39dbd8337ffffffffffffffde0eeda29 <|
  consChunk 288 0x8000000000000002b6a64bc87fffffffffffffffc41cea29800000000000000267e35abc <|
  consChunk 288 0x800000000000000045ffb2bd8000000000000001f90ab0c48000000000000000f784409f <|
  consChunk 288 0x8000000003123f563aec8ce98000000002d54f21d8e97efe7ffffffffffffffe5147dff0 <|
  consChunk 288 0x8000000001ad79624b149c7880000000021af9ef60917ae58000000002d305dfccfa0231 <|
  consChunk 288 0x80000000001fab56d7b4b9e08000000000fe325ae382b47980000000016234ad44a55559 <|
  consChunk 288 0x80000000005be315d011ae8b800000000093f5853d3328028000000000cd76421824f28a <|
  consChunk 288 0x800000000022d93392ed7793800000000042459c21eedaa2800000000021b5800b120203 <|
  consChunk 288 0x80000000001f2b6ab3c2f5c780000000000b25a135400d858000000000334b196f979bd0 <|
  consChunk 288 0x80000000001d83973dc04ef6800000000008b1c6cd6c9eae80000000001b5353c77388a2 <|
  consChunk 288 0x80000000000cf0329c4f83ad800000000011d74cfe5eb99f80000000000e0f66af5e73bf <|
  consChunk 288 0x800000000000000003d7e6b880000000000a3227fe49a9d8800000000009ed73c38ad600 <|
  0x800000000000bd2ff6b7f919800000000000459c9d379da6800000000000000001f5f871

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7977` pass. -/
theorem node7977_first : firstCheck 7977 node7977 = true := by
  cega

/-- The fields `13` to `24` of the node `7977` pass. -/
theorem node7977_second : fieldsCheck 13 12 7977 node7977 = true := by
  cega

/-- The stored value of the node `7978`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7978 : ℕ :=
  consChunk 288 0x7ffffffffffffff9743e83797ffffffffffffff9ae1f686e80000000000000063750607f <|
  consChunk 288 0x7ffffffffffffffb3a957a1880000000000000053c82c3718000000000000005bbd84d8b <|
  consChunk 288 0x8000000000000003409b919c7ffffffffffffffe81045a1a8000000000000003d837377f <|
  consChunk 288 0x7fffffffffffffffbd1bc0028000000000000001b9a5de037ffffffffffffffda1fd0c09 <|
  consChunk 288 0x8000000000000000f2c2ca1980000000000000056546b13f7ffffffffffffffec6fab9b8 <|
  consChunk 288 0x7ffffffffffffffe5bff074a7ffffffffffffffd63748c417ffffffffffffffdd9b95225 <|
  consChunk 288 0x8000000000000002bc7ba7287fffffffffffffffe7dfd60180000000000000025ce03a75 <|
  consChunk 288 0x800000000000000034fc91b7800000000000000207f309b18000000000000000dc9a7f1c <|
  consChunk 288 0x8000000002c7ef40e26b0d3e800000000290e4bbc0134a097ffffffffffffffe416d7993 <|
  consChunk 288 0x8000000001846c55a74652338000000001e7a44d9e4eac4880000000028e715665cf2a32 <|
  consChunk 288 0x80000000001c9ff746a53fc98000000000e5c7bfd12a6fce80000000014040c4dc299ea7 <|
  consChunk 288 0x80000000005320504c9460f3800000000085ca0319207e178000000000b9b8300166ff18 <|
  consChunk 288 0x80000000002206822e1660c880000000003c072c520d496280000000001ea142d86ff792 <|
  consChunk 288 0x80000000001c834538c54bbb80000000000adfd3fdd6de8b80000000002e8addee0635a4 <|
  consChunk 288 0x80000000001b05ba0be61c29800000000008735c545b409b8000000000199f94c3477ada <|
  consChunk 288 0x80000000000ca592d61b474480000000001051037d72149f80000000000df146ee91582e <|
  consChunk 288 0x800000000000000003b735dc800000000009ffbaf9116d9d800000000009265ed0efa17f <|
  0x800000000000b7d7e43f33f080000000000041b919b7706e800000000000000002098297

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7978` pass. -/
theorem node7978_first : firstCheck 7978 node7978 = true := by
  cega

/-- The fields `13` to `24` of the node `7978` pass. -/
theorem node7978_second : fieldsCheck 13 12 7978 node7978 = true := by
  cega

/-- The stored value of the node `7979`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7979 : ℕ :=
  consChunk 288 0x7ffffffffffffffa14f661ea7ffffffffffffffa4c6b07e38000000000000005a0abeb1d <|
  consChunk 288 0x7ffffffffffffffbb8826eab8000000000000004b621bfff80000000000000052b4be460 <|
  consChunk 288 0x8000000000000002ddc6f00b7ffffffffffffffea88d0e6780000000000000036bb7a13f <|
  consChunk 288 0x7fffffffffffffffe0bd0ec78000000000000001779f70797ffffffffffffffdf570b95e <|
  consChunk 288 0x8000000000000000c364201c800000000000000540d814e87ffffffffffffffefeea58d1 <|
  consChunk 288 0x7ffffffffffffffe44e114527ffffffffffffffd8c0991f07ffffffffffffffdd38e85ca <|
  consChunk 288 0x8000000000000002c135979180000000000000000a1e2e4180000000000000025195e61b <|
  consChunk 288 0x800000000000000024aaedf080000000000000021597e14a8000000000000000c292b9d4 <|
  consChunk 288 0x800000000282dc8b5b736c1e8000000002514793040987dc7ffffffffffffffe32ca3347 <|
  consChunk 288 0x80000000015e4f8a1ee752458000000001b7f74b2a2a6f3480000000024eb80063ac274a <|
  consChunk 288 0x800000000019cc5522c4b80d8000000000cf202aa9a16cb3800000000120bcf4bc0b599d <|
  consChunk 288 0x80000000004b000916b1ab2f800000000078a6635c2983a08000000000a767a3b880f170 <|
  consChunk 288 0x80000000002133da3a0b53e08000000000363bd01234631b80000000001bc87ecb9d713f <|
  consChunk 288 0x80000000001a006db8991ba680000000000aa2cc9d325df580000000002a1fddfce437cd <|
  consChunk 288 0x800000000018b329439f3a76800000000008371ea198868580000000001810ed9d22f104 <|
  consChunk 288 0x80000000000c64d1a7d6b8e480000000000ee031406bc73980000000000dd93d99a17699 <|
  consChunk 288 0x80000000000000000396f309800000000009d4cf895b1fd7800000000008698e554d4bff <|
  0x800000000000b27e6f1ea13b8000000000003df12fc525708000000000000000021e948f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7979` pass. -/
theorem node7979_first : firstCheck 7979 node7979 = true := by
  cega

/-- The fields `13` to `24` of the node `7979` pass. -/
theorem node7979_second : fieldsCheck 13 12 7979 node7979 = true := by
  cega

/-- The stored value of the node `7980`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7980 : ℕ :=
  consChunk 288 0x7ffffffffffffffaae7ce4b57ffffffffffffffae3966e3b800000000000000510b8be2a <|
  consChunk 288 0x7ffffffffffffffc30d06228800000000000000435c9a0bc8000000000000004a1422d0a <|
  consChunk 288 0x80000000000000027f52d2b57ffffffffffffffece6080a980000000000000030410122e <|
  consChunk 288 0x8000000000000000029993b48000000000000001387d22827ffffffffffffffe452daf55 <|
  consChunk 288 0x80000000000000009606923880000000000000051c52cc6e7fffffffffffffff346e288c <|
  consChunk 288 0x7ffffffffffffffe2f6b59797ffffffffffffffdb39462187ffffffffffffffdce727311 <|
  consChunk 288 0x8000000000000002c4cd5e8c80000000000000002ace298a80000000000000024602bfe9 <|
  consChunk 288 0x8000000000000000150d7c01800000000000000221efc0108000000000000000a97278cc <|
  consChunk 288 0x800000000242f9c0854ba5498000000002166c393f41f5a77ffffffffffffffe2567b396 <|
  consChunk 288 0x80000000013b18a5347a95ff80000000018be6af0841ae2f800000000213cb6423550b4e <|
  consChunk 288 0x8000000000172fcf4c8abd608000000000ba36026548bdd9800000000103a0cb2951737f <|
  consChunk 288 0x80000000004382079695760280000000006c89001adcee2e8000000000968106d6ac305b <|
  consChunk 288 0x800000000020614f8167f00a800000000030e4473916ad9b8000000000192b31a378e43e <|
  consChunk 288 0x800000000017a427f5a0a4e080000000000a6e59b9abec348000000000260b628cc18bdf <|
  consChunk 288 0x8000000000168d813cd956c3800000000007fd1a9a76d13f800000000016a7f0d342fc5f <|
  consChunk 288 0x80000000000c2e2f7477c0d480000000000d861c256afda480000000000dc73f2b144189 <|
  consChunk 288 0x800000000000000003772009800000000009b1a77575005c800000000007b7c74adda804 <|
  0x800000000000ad23e9b9fa598000000000003a452d4fd89a8000000000000000023559ca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7980` pass. -/
theorem node7980_first : firstCheck 7980 node7980 = true := by
  cega

/-- The fields `13` to `24` of the node `7980` pass. -/
theorem node7980_second : fieldsCheck 13 12 7980 node7980 = true := by
  cega

/-- The stored value of the node `7981`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7981 : ℕ :=
  consChunk 288 0x7ffffffffffffffb40ed51fc7ffffffffffffffb73be617d8000000000000004875b20a4 <|
  consChunk 288 0x7ffffffffffffffca38bcc418000000000000003bb68e76380000000000000041da4e3a1 <|
  consChunk 288 0x8000000000000002253dc8eb7ffffffffffffffef28047928000000000000002a139c3aa <|
  consChunk 288 0x800000000000000022acf9398000000000000000fc44cf417ffffffffffffffe9130ddec <|
  consChunk 288 0x80000000000000006ab3a0228000000000000004f7ba7aad7fffffffffffffff677d5784 <|
  consChunk 288 0x7ffffffffffffffe1ba67f227ffffffffffffffdda0d75e87ffffffffffffffdca693a82 <|
  consChunk 288 0x8000000000000002c73c6337800000000000000049e544ef80000000000000023a25bc28 <|
  consChunk 288 0x80000000000000000627528080000000000000022cf163fb8000000000000000913fee0e <|
  consChunk 288 0x80000000020831ab945f60188000000001e04013eeaceee27ffffffffffffffe194f4e44 <|
  consChunk 288 0x80000000011ab93f0455177c800000000163612b10fb2a798000000001dd961d8eb68b96 <|
  consChunk 288 0x800000000014c971340b20338000000000a7011380fe13558000000000e8e06869e0320f <|
  consChunk 288 0x80000000003ca4d8010d3e438000000000616e61f1561f7e800000000086fe7aaa3d9b1d <|
  consChunk 288 0x80000000001f8ef0ad1ca9e380000000002c0053bc8d401e800000000016c8d9e1d5711b <|
  consChunk 288 0x8000000000156f5bcb4300f780000000000a42298115ed6d8000000000224de4866d152d <|
  consChunk 288 0x80000000001495d902900c65800000000007c55353214c3b80000000001564ba6e9ebbf2 <|
  consChunk 288 0x80000000000c01bdad6af30980000000000c43c4c350074c80000000000dbb1c6e604c60 <|
  consChunk 288 0x80000000000000000357bea6800000000009965eeffd1c0d80000000000711a9b5d15bbe <|
  0x800000000000a7c887cb208780000000000036b5454d834a8000000000000000024e0504

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7981` pass. -/
theorem node7981_first : firstCheck 7981 node7981 = true := by
  cega

/-- The fields `13` to `24` of the node `7981` pass. -/
theorem node7981_second : fieldsCheck 13 12 7981 node7981 = true := by
  cega

/-- The stored value of the node `7982`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7982 : ℕ :=
  consChunk 288 0x7ffffffffffffffbcc57a7a57ffffffffffffffbfcf3b8d980000000000000040482e73c <|
  consChunk 288 0x7ffffffffffffffd10b9c9d4800000000000000346f669ec8000000000000003a0675197 <|
  consChunk 288 0x8000000000000001cf8ba3227fffffffffffffff14ebe34380000000000000024333fd6b <|
  consChunk 288 0x800000000000000040f0f8c48000000000000000c2ff91fa7ffffffffffffffed972e874 <|
  consChunk 288 0x80000000000000004177068a8000000000000004d313738e7fffffffffffffff980c7f40 <|
  consChunk 288 0x7ffffffffffffffe099c4d0f7ffffffffffffffdff6b92dc7ffffffffffffffdc77749c9 <|
  consChunk 288 0x8000000000000002c87c1fc480000000000000006757a22d80000000000000022dfeb1f4 <|
  consChunk 288 0x7ffffffffffffffff7fc562480000000000000023693a68f80000000000000007a0283f5 <|
  consChunk 288 0x8000000001d25f3b74e4ed898000000001aea1c54a89e8867ffffffffffffffe0e8a1720 <|
  consChunk 288 0x8000000000fd1b0357bab91d80000000013e4b4e8e72c5cc8000000001abf4c3a758d682 <|
  consChunk 288 0x80000000001297aabcc11a858000000000957449ea871eb08000000000d0695c6ceb9054 <|
  consChunk 288 0x80000000003664c937057b558000000000574fc1bbeb5c8f800000000078d5ec80178ce2 <|
  consChunk 288 0x80000000001ebcbfcbe67bc68000000000278de7fbb764da800000000014a0110c45a21d <|
  consChunk 288 0x8000000000136239b75f5ec080000000000a1db644f41a7180000000001ee65ab8556756 <|
  consChunk 288 0x800000000012cc4d4cd0734e8000000000078fb6adac6bd780000000001446949244a854 <|
  consChunk 288 0x80000000000bdf3fb529cea880000000000b19a0c5da761480000000000db46c4b0bb0ff <|
  consChunk 288 0x80000000000000000338d0ab80000000000982d4434ec93d800000000006778b10746c45 <|
  0x800000000000a26c4f075e7e8000000000003341892fcb1680000000000000000268d238

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7982` pass. -/
theorem node7982_first : firstCheck 7982 node7982 = true := by
  cega

/-- The fields `13` to `24` of the node `7982` pass. -/
theorem node7982_second : fieldsCheck 13 12 7982 node7982 = true := by
  cega

/-- The stored value of the node `7983`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7983 : ℕ :=
  consChunk 288 0x7ffffffffffffffc50bf74007ffffffffffffffc7f3a17cb8000000000000003882cba4b <|
  consChunk 288 0x7ffffffffffffffd785783648000000000000002d87210cb8000000000000003298737f3 <|
  consChunk 288 0x80000000000000017e45c7df7fffffffffffffff35a097f68000000000000001ea0486bf <|
  consChunk 288 0x80000000000000005d5d49c580000000000000008cb9e9d77fffffffffffffff1de7ebaf <|
  consChunk 288 0x80000000000000001a5ed2828000000000000004ae62e3b67fffffffffffffffc60d8fe7 <|
  consChunk 288 0x7ffffffffffffffdf9579ded7ffffffffffffffe23a3a8527ffffffffffffffdc5a14039 <|
  consChunk 288 0x8000000000000002c88645e080000000000000008317ffc88000000000000002218e89b6 <|
  consChunk 288 0x7fffffffffffffffea915c2c80000000000000023ecd9f17800000000000000063c2fce2 <|
  consChunk 288 0x8000000001a14993a536d7d58000000001815d78e8013e997ffffffffffffffe0520c3cd <|
  consChunk 288 0x8000000000e21de234b87c3d80000000011c7d20dc802cf480000000017eb27e5f2a0767 <|
  consChunk 288 0x800000000010982f237fe7d88000000000857ca6b9a3da5b8000000000ba213431716086 <|
  consChunk 288 0x800000000030bb72dc44852580000000004e2258097abe2680000000006bf8349ec714bd <|
  consChunk 288 0x80000000001deaaeec1172fe80000000002388bff2b63415800000000012ae5bd2f8eb5e <|
  consChunk 288 0x8000000000117c092998a76d80000000000a003e81f65d5080000000001bd1df5c7ec364 <|
  consChunk 288 0x8000000000112fc0505b5bd78000000000075c17b42481af8000000000134bc937c25bb4 <|
  consChunk 288 0x80000000000bc619d008ba7780000000000a0773301a554980000000000db280e7d8d52c <|
  consChunk 288 0x8000000000000000031a57e18000000000097699d6ee9f84800000000005e960709aea86 <|
  0x8000000000009d0efe7609568000000000002fe9de930fa08000000000000000028609a1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7983` pass. -/
theorem node7983_first : firstCheck 7983 node7983 = true := by
  cega

/-- The fields `13` to `24` of the node `7983` pass. -/
theorem node7983_second : fieldsCheck 13 12 7983 node7983 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
