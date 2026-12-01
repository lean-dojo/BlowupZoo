/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0220
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1856` to `1863` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1856` to `1863`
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

* `node1856` to `node1863`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1856_first`, `_second` to `node1863_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1856`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1856 : ℕ :=
  consChunk 288 0x800000000000000000020bec8000000000000000001fefa07fffffffffffffffffe3be60 <|
  consChunk 288 0x80000000000000000001f12c7ffffffffffffffffffc4b167ffffffffffffffffff9e6cf <|
  consChunk 288 0x7fffffffffffffffffffe9d980000000000000000001bdb67ffffffffffffffffffeb6d6 <|
  consChunk 288 0x800000000000000000002d7f800000000000000000006e9e800000000000000000006741 <|
  consChunk 288 0x80000000000000000000442d7ffffffffffffffffffec8fb7fffffffffffffffffffbda6 <|
  consChunk 288 0x80000000000000000000c89a80000000000000000000854f80000000000000000000b0f3 <|
  consChunk 288 0x7fffffffffffffffffff365d7fffffffffffffffffffd4bc7fffffffffffffffffff3e1d <|
  consChunk 288 0x7fffffffffffffffffffaa517fffffffffffffffffff3c097fffffffffffffffffffb8a4 <|
  consChunk 288 0x80000000000000006c8245ec8000000000000000615a9a88800000000000000000008059 <|
  consChunk 288 0x80000000000000003fca28ad80000000000000004d725b808000000000000000648466de <|
  consChunk 288 0x8000000000000000050cf8788000000000000000298970b0800000000000000036ab60ef <|
  consChunk 288 0x800000000000000010c64f8f80000000000000001a3672e58000000000000000229967e8 <|
  consChunk 288 0x8000000000000000002f225680000000000000000c0c9e148000000000000000066fd4a9 <|
  consChunk 288 0x8000000000000000033819a98000000000000000017c5fcf800000000000000008e65ac4 <|
  consChunk 288 0x8000000000000000043fc28c8000000000000000003ec8348000000000000000048dcdce <|
  consChunk 288 0x8000000000000000012f9b82800000000000000001b81bbe8000000000000000011fd94f <|
  consChunk 288 0x80000000000000000003cbfe800000000000000000c6b8b6800000000000000000b0424f <|
  0x80000000000001feae76661c800000000000000a4636c50a800000000000000186a83de4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1856` pass. -/
theorem node1856_first : firstCheck 1856 node1856 = true := by
  cega

/-- The fields `13` to `24` of the node `1856` pass. -/
theorem node1856_second : fieldsCheck 13 12 1856 node1856 = true := by
  cega

/-- The stored value of the node `1857`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1857 : ℕ :=
  consChunk 288 0x800000000000000000037b6c8000000000000000002036eb7fffffffffffffffffe369ea <|
  consChunk 288 0x8000000000000000000311587ffffffffffffffffffb2ba77ffffffffffffffffff8c73d <|
  consChunk 288 0x7ffffffffffffffffffeeaf3800000000000000000020c027ffffffffffffffffffdb275 <|
  consChunk 288 0x800000000000000000009e5c7fffffffffffffffffffb398800000000000000000014513 <|
  consChunk 288 0x7fffffffffffffffffffbc3b7ffffffffffffffffffedb3d800000000000000000005c7d <|
  consChunk 288 0x800000000000000000005bfa80000000000000000000c90d800000000000000000006cc0 <|
  consChunk 288 0x7fffffffffffffffffff74448000000000000000000031cc7fffffffffffffffffff4aaf <|
  consChunk 288 0x7fffffffffffffffffff96157fffffffffffffffffff7a377fffffffffffffffffff8a4d <|
  consChunk 288 0x80000000000000002841476780000000000000002435e4f9800000000000000000004f06 <|
  consChunk 288 0x8000000000000000192f009a80000000000000001dbb3485800000000000000025c6badc <|
  consChunk 288 0x80000000000000000207cc5280000000000000001155b20d80000000000000001606606b <|
  consChunk 288 0x800000000000000007356afa80000000000000000afc2a0180000000000000000e238fcc <|
  consChunk 288 0x8000000000000000000c8bc9800000000000000005369d7a800000000000000002bdbd72 <|
  consChunk 288 0x800000000000000001433b35800000000000000000b2102e800000000000000003d1aae5 <|
  consChunk 288 0x800000000000000001d893208000000000000000000ff8c4800000000000000002066bdc <|
  consChunk 288 0x8000000000000000009310d0800000000000000000a1fc20800000000000000000883f82 <|
  consChunk 288 0x80000000000000000003a5978000000000000000005c68c3800000000000000000389253 <|
  0x80000000000001cbeb6516a9800000000000000a129892b380000000000000018697c10d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1857` pass. -/
theorem node1857_first : firstCheck 1857 node1857 = true := by
  cega

/-- The fields `13` to `24` of the node `1857` pass. -/
theorem node1857_second : fieldsCheck 13 12 1857 node1857 = true := by
  cega

/-- The stored value of the node `1858`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1858 : ℕ :=
  consChunk 288 0x8000000000000000000580848000000000000000002121737fffffffffffffffffe27e48 <|
  consChunk 288 0x80000000000000000004a8107ffffffffffffffffff98e707ffffffffffffffffff71f2b <|
  consChunk 288 0x7ffffffffffffffffffd89f4800000000000000000027ffb7ffffffffffffffffffc4512 <|
  consChunk 288 0x800000000000000000013afb7ffffffffffffffffffeb2e78000000000000000000279ba <|
  consChunk 288 0x7fffffffffffffffffff01667ffffffffffffffffffeef5e80000000000000000001371c <|
  consChunk 288 0x7fffffffffffffffffffc9128000000000000000000128f3800000000000000000001187 <|
  consChunk 288 0x7fffffffffffffffffffc67280000000000000000000b1be7fffffffffffffffffff58db <|
  consChunk 288 0x7fffffffffffffffffff78a77fffffffffffffffffffccd57fffffffffffffffffff48f2 <|
  consChunk 288 0x8000000000000000048e78c68000000000000000053944b0800000000000000000000cde <|
  consChunk 288 0x8000000000000000038e3fa7800000000000000003a1c04d8000000000000000046dc6c4 <|
  consChunk 288 0x80000000000000000038841c8000000000000000030f3c1f80000000000000000339b703 <|
  consChunk 288 0x80000000000000000130304180000000000000000188fa54800000000000000001add330 <|
  consChunk 288 0x800000000000000000012164800000000000000000d988e7800000000000000000616beb <|
  consChunk 288 0x8000000000000000002a65f38000000000000000001a30af8000000000000000009d13bb <|
  consChunk 288 0x800000000000000000576563800000000000000000012b288000000000000000004c93a8 <|
  consChunk 288 0x8000000000000000001ce83680000000000000000012a26080000000000000000013b46b <|
  consChunk 288 0x8000000000000000000380788000000000000000000bdffb80000000000000000006f7aa <|
  0x80000000000001d112937ee18000000000000009ff4efc54800000000000000181b3450d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1858` pass. -/
theorem node1858_first : firstCheck 1858 node1858 = true := by
  cega

/-- The fields `13` to `24` of the node `1858` pass. -/
theorem node1858_second : fieldsCheck 13 12 1858 node1858 = true := by
  cega

/-- The stored value of the node `1859`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1859 : ℕ :=
  consChunk 288 0x8000000000000000000797e38000000000000000002229287fffffffffffffffffe178df <|
  consChunk 288 0x800000000000000000064d6e7ffffffffffffffffff7e12f7ffffffffffffffffff564e0 <|
  consChunk 288 0x7ffffffffffffffffffc1d5b80000000000000000002f90a7ffffffffffffffffffacacc <|
  consChunk 288 0x80000000000000000001dcb47ffffffffffffffffffdaa1980000000000000000003b8e2 <|
  consChunk 288 0x7ffffffffffffffffffe409a7fffffffffffffffffff03628000000000000000000218d2 <|
  consChunk 288 0x7fffffffffffffffffff31da800000000000000000018c547fffffffffffffffffffb3e1 <|
  consChunk 288 0x800000000000000000001abd8000000000000000000135ce7fffffffffffffffffff66ff <|
  consChunk 288 0x7fffffffffffffffffff5a0480000000000000000000219c7fffffffffffffffffff053a <|
  consChunk 288 0x80000000000000001f2fe15f80000000000000001e41c7a57fffffffffffffffffffc8d8 <|
  consChunk 288 0x800000000000000011091c09800000000000000014f2b14e80000000000000001c4e4b45 <|
  consChunk 288 0x8000000000000000011f128680000000000000000abc7f9a80000000000000000e097c65 <|
  consChunk 288 0x800000000000000003c4c28e800000000000000005c4040880000000000000000797cdd1 <|
  consChunk 288 0x8000000000000000001654098000000000000000029edd4380000000000000000153c7ab <|
  consChunk 288 0x800000000000000000d882e28000000000000000003358d5800000000000000001f920ca <|
  consChunk 288 0x80000000000000000100ac2d8000000000000000001ea854800000000000000000d1915d <|
  consChunk 288 0x800000000000000000304fc180000000000000000081ae73800000000000000000233c73 <|
  consChunk 288 0x800000000000000000035c9680000000000000000017e9f3800000000000000000451984 <|
  0x80000000000001d31bcc81298000000000000009e535e9dd80000000000000017ddd7e77

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1859` pass. -/
theorem node1859_first : firstCheck 1859 node1859 = true := by
  cega

/-- The fields `13` to `24` of the node `1859` pass. -/
theorem node1859_second : fieldsCheck 13 12 1859 node1859 = true := by
  cega

/-- The stored value of the node `1860`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1860 : ℕ :=
  consChunk 288 0x800000000000000000093ffd80000000000000000022c9a17fffffffffffffffffe0d559 <|
  consChunk 288 0x800000000000000000079ae97ffffffffffffffffff690327ffffffffffffffffff40d23 <|
  consChunk 288 0x7ffffffffffffffffffafa7d8000000000000000000357027ffffffffffffffffff99e8e <|
  consChunk 288 0x800000000000000000025d6b7ffffffffffffffffffcd5ea80000000000000000004b735 <|
  consChunk 288 0x7ffffffffffffffffffda62e7fffffffffffffffffff155280000000000000000002cd98 <|
  consChunk 288 0x7ffffffffffffffffffeb7da80000000000000000001dad97fffffffffffffffffff681b <|
  consChunk 288 0x800000000000000000005f3d800000000000000000019f9b7fffffffffffffffffff737d <|
  consChunk 288 0x7fffffffffffffffffff42108000000000000000000066827ffffffffffffffffffecf95 <|
  consChunk 288 0x8000000000000000628a124c80000000000000005afc4c117fffffffffffffffffff91ba <|
  consChunk 288 0x800000000000000036c71553800000000000000043abc2cd80000000000000005a0e1b37 <|
  consChunk 288 0x800000000000000003ff4d2b80000000000000002240880280000000000000002dc797b0 <|
  consChunk 288 0x80000000000000000ce58ca98000000000000000144819df80000000000000001b17cf80 <|
  consChunk 288 0x8000000000000000003ac3168000000000000000091e168c800000000000000004d26673 <|
  consChunk 288 0x800000000000000002c11a67800000000000000000e9ab92800000000000000006d098fa <|
  consChunk 288 0x8000000000000000034e6998800000000000000000504ce18000000000000000032b8249 <|
  consChunk 288 0x800000000000000000be7b5d8000000000000000019509a5800000000000000000aa9468 <|
  consChunk 288 0x8000000000000000000339eb80000000000000000076cb61800000000000000000c09466 <|
  0x80000000000001ddcc15f8378000000000000009b7daef9980000000000000017cfc4ff0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1860` pass. -/
theorem node1860_first : firstCheck 1860 node1860 = true := by
  cega

/-- The fields `13` to `24` of the node `1860` pass. -/
theorem node1860_second : fieldsCheck 13 12 1860 node1860 = true := by
  cega

/-- The stored value of the node `1861`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1861 : ℕ :=
  consChunk 288 0x8000000000000000000a14e7800000000000000000229c897fffffffffffffffffe0f30e <|
  consChunk 288 0x8000000000000000000841677ffffffffffffffffff5ef087ffffffffffffffffff37219 <|
  consChunk 288 0x7ffffffffffffffffffa632880000000000000000003810a7ffffffffffffffffff90683 <|
  consChunk 288 0x800000000000000000029fc57ffffffffffffffffffc6533800000000000000000053a91 <|
  consChunk 288 0x7ffffffffffffffffffd54567fffffffffffffffffff23a9800000000000000000032d49 <|
  consChunk 288 0x7ffffffffffffffffffe74ec8000000000000000000201be7fffffffffffffffffff3dd7 <|
  consChunk 288 0x80000000000000000000862580000000000000000001d7b77fffffffffffffffffff7d18 <|
  consChunk 288 0x7fffffffffffffffffff36e2800000000000000000008da07ffffffffffffffffffeb4b1 <|
  consChunk 288 0x800000000000000097585dbc8000000000000000899312017fffffffffffffffffff72e8 <|
  consChunk 288 0x800000000000000055d6281480000000000000006976cd3280000000000000008b01fd25 <|
  consChunk 288 0x8000000000000000067b8fa3800000000000000036583b098000000000000000486d54db <|
  consChunk 288 0x8000000000000000151646148000000000000000212ae6d780000000000000002c28055c <|
  consChunk 288 0x80000000000000000050845980000000000000000f02f464800000000000000007fea123 <|
  consChunk 288 0x800000000000000004535eb0800000000000000001a7112b80000000000000000b2adb60 <|
  consChunk 288 0x8000000000000000055d64218000000000000000006d5d548000000000000000056bd89f <|
  consChunk 288 0x800000000000000001529c038000000000000000026ac6ba8000000000000000013a388c <|
  consChunk 288 0x80000000000000000003186c800000000000000000da436c80000000000000000114470c <|
  0x80000000000001fde5ed57e6800000000000000976d9fbb680000000000000017f443e65

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1861` pass. -/
theorem node1861_first : firstCheck 1861 node1861 = true := by
  cega

/-- The fields `13` to `24` of the node `1861` pass. -/
theorem node1861_second : fieldsCheck 13 12 1861 node1861 = true := by
  cega

/-- The stored value of the node `1862`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1862 : ℕ :=
  consChunk 288 0x80000000000000000009e4b5800000000000000000216e6c7fffffffffffffffffe201ac <|
  consChunk 288 0x8000000000000000000819567ffffffffffffffffff627807ffffffffffffffffff3c0ea <|
  consChunk 288 0x7ffffffffffffffffffa783b800000000000000000036aad7ffffffffffffffffff925c5 <|
  consChunk 288 0x80000000000000000002951b7ffffffffffffffffffc6f5e8000000000000000000525dc <|
  consChunk 288 0x7ffffffffffffffffffd5c2b7fffffffffffffffffff2da58000000000000000000323cd <|
  consChunk 288 0x7ffffffffffffffffffe75fd80000000000000000001f79e7fffffffffffffffffff3cdd <|
  consChunk 288 0x80000000000000000000889480000000000000000001d2677fffffffffffffffffff8330 <|
  consChunk 288 0x7fffffffffffffffffff3b878000000000000000000090067ffffffffffffffffffebae7 <|
  consChunk 288 0x800000000000000092291edf800000000000000083b273d87fffffffffffffffffff7217 <|
  consChunk 288 0x800000000000000054a30326800000000000000067380d40800000000000000086e1ad45 <|
  consChunk 288 0x80000000000000000687cb2d80000000000000003674a94580000000000000004807b8be <|
  consChunk 288 0x8000000000000000159601d5800000000000000021cd616480000000000000002cb99de2 <|
  consChunk 288 0x80000000000000000045bb7580000000000000000f7116228000000000000000083ad5f5 <|
  consChunk 288 0x8000000000000000044418c0800000000000000001cf105780000000000000000b711e8c <|
  consChunk 288 0x8000000000000000057afcb88000000000000000005dffe0800000000000000005b6ff0e <|
  consChunk 288 0x800000000000000001723534800000000000000002530e668000000000000000015b7172 <|
  consChunk 288 0x80000000000000000002f813800000000000000000f02737800000000000000000fb72e0 <|
  0x8000000000000211a9cbc82f800000000000000926ea268e8000000000000001843f2b0c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1862` pass. -/
theorem node1862_first : firstCheck 1862 node1862 = true := by
  cega

/-- The fields `13` to `24` of the node `1862` pass. -/
theorem node1862_second : fieldsCheck 13 12 1862 node1862 = true := by
  cega

/-- The stored value of the node `1863`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1863 : ℕ :=
  consChunk 288 0x80000000000000000008b82b8000000000000000001f47ab7fffffffffffffffffe3f8ef <|
  consChunk 288 0x80000000000000000007299a7ffffffffffffffffff732577ffffffffffffffffff4f1e2 <|
  consChunk 288 0x7ffffffffffffffffffb33eb8000000000000000000316067ffffffffffffffffff9f641 <|
  consChunk 288 0x8000000000000000000240137ffffffffffffffffffcf050800000000000000000047e22 <|
  consChunk 288 0x7ffffffffffffffffffdbab07fffffffffffffffffff336980000000000000000002b49e <|
  consChunk 288 0x7ffffffffffffffffffeb8c880000000000000000001be1f7fffffffffffffffffff63c0 <|
  consChunk 288 0x8000000000000000000067ca8000000000000000000191b47fffffffffffffffffff85e4 <|
  consChunk 288 0x7fffffffffffffffffff4f7b800000000000000000006ef27ffffffffffffffffffee11f <|
  consChunk 288 0x80000000000000005726cfa880000000000000004e1a81867fffffffffffffffffff8e46 <|
  consChunk 288 0x8000000000000000340ce93e80000000000000003eb015ff800000000000000050f76555 <|
  consChunk 288 0x80000000000000000419904a80000000000000002261dd0a80000000000000002ccf1cc8 <|
  consChunk 288 0x80000000000000000df129688000000000000000159e11b380000000000000001c4c0063 <|
  consChunk 288 0x80000000000000000023479f80000000000000000a0669de80000000000000000552b6d8 <|
  consChunk 288 0x8000000000000000029e9e08800000000000000001400263800000000000000007643d55 <|
  consChunk 288 0x8000000000000000038ba85a8000000000000000002ed526800000000000000003ccca59 <|
  consChunk 288 0x80000000000000000102469580000000000000000160f590800000000000000000f25f5c <|
  consChunk 288 0x80000000000000000002d8d7800000000000000000a63b4f8000000000000000008a49e1 <|
  0x80000000000001eca3e45f108000000000000008d0fc03e380000000000000018abdc6b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1863` pass. -/
theorem node1863_first : firstCheck 1863 node1863 = true := by
  cega

/-- The fields `13` to `24` of the node `1863` pass. -/
theorem node1863_second : fieldsCheck 13 12 1863 node1863 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
