/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0829
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6728` to `6735` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6728` to `6735`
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

* `node6728` to `node6735`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6728_first`, `_second` to `node6735_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6728`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6728 : ℕ :=
  consChunk 288 0x7fffffffffffff9be9c5802d7fffffffffffff3b4e179a04800000000000002a5500e3b4 <|
  consChunk 288 0x7fffffffffffffc6c599fe5780000000000000398ea286de800000000000005898a2bf42 <|
  consChunk 288 0x8000000000000022145724ac7fffffffffffffeb85c71c798000000000000020e68ee718 <|
  consChunk 288 0x7ffffffffffffff69bb7e5b1800000000000001496a911207fffffffffffffea9b743ac7 <|
  consChunk 288 0x800000000000000e932288718000000000000009a5a6e9f77ffffffffffffff5207f2b72 <|
  consChunk 288 0x8000000000000002ede0ce4e7ffffffffffffff6588beffc7ffffffffffffffebba1611f <|
  consChunk 288 0x800000000000000240ab687b7ffffffffffffff7350df81b8000000000000006d302dc2b <|
  consChunk 288 0x80000000000000064a0f0b0c80000000000000010ca66e1a80000000000000068d5a388f <|
  consChunk 288 0x800000000153a4ac67b4fe0b80000000001cdbf8d7bc947d80000000000000001cc5944b <|
  consChunk 288 0x80000000001e9b78d906c4758000000000405a8547b1237b800000000056902da3803be8 <|
  consChunk 288 0x800000000003096999df9bc480000000000a9bf5ef70adce80000000001a0a4c00f360e3 <|
  consChunk 288 0x8000000000035a36eb22a2838000000000044eabc84d40fc8000000000096175b81b1d3a <|
  consChunk 288 0x800000000000cb3663ef51dd80000000000154e5fb7b37ba800000000000aad428a5ecbe <|
  consChunk 288 0x800000000000dcb013ff3c1780000000000006803361cb918000000000018e7e3a92636b <|
  consChunk 288 0x8000000000008c23ce4d7e928000000000006ba69721e1318000000000002478d42e93fb <|
  consChunk 288 0x8000000000000294eea25f338000000000006f4ad8559b0c80000000000008b78feecafa <|
  consChunk 288 0x8000000000000002f9767d8c80000000000000ea673f329e8000000000004c0d7e6067ff <|
  0x800000000000ca7ff9b0cf618000000000004967eef32616800000000000000031194a8c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6728` pass. -/
theorem node6728_first : firstCheck 6728 node6728 = true := by
  cega

/-- The fields `13` to `24` of the node `6728` pass. -/
theorem node6728_second : fieldsCheck 13 12 6728 node6728 = true := by
  cega

/-- The stored value of the node `6729`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6729 : ℕ :=
  consChunk 288 0x7fffffffffffff9aa7f80bab7fffffffffffff38b68b897d800000000000002ae5177510 <|
  consChunk 288 0x7fffffffffffffc604afb8b3800000000000003a46b943348000000000000059c2aa3386 <|
  consChunk 288 0x800000000000002285f9d0527fffffffffffffeb3b1cee4e80000000000000214ccb6a3c <|
  consChunk 288 0x7ffffffffffffff679dbf54f8000000000000014db4357a77fffffffffffffea5794412c <|
  consChunk 288 0x800000000000000ec5b5a05d8000000000000009c5d36c1b7ffffffffffffff5010ce606 <|
  consChunk 288 0x8000000000000002f483ddf07ffffffffffffff6398f48e77ffffffffffffffeb87a41aa <|
  consChunk 288 0x80000000000000024902277d7ffffffffffffff715cec0ea8000000000000006e90aaac5 <|
  consChunk 288 0x80000000000000065ffcc4e58000000000000001109f00548000000000000006a1645814 <|
  consChunk 288 0x800000000157eadac3b8d72e80000000001d43d929d285ad80000000000000001e072372 <|
  consChunk 288 0x80000000001efc22cfdace62800000000041273460eedd0c800000000057a1bb80aef52e <|
  consChunk 288 0x80000000000313aebbbeab9080000000000abd3b9209facc80000000001a5cda3246e9bd <|
  consChunk 288 0x80000000000364bcf4415c258000000000045c1d1e3a27838000000000097ef730aa53b5 <|
  consChunk 288 0x800000000000cdc05acf6e10800000000001591c55e6f8f5800000000000ad07186f174d <|
  consChunk 288 0x800000000000df658b46ef72800000000000069bce860a71800000000001937354ecb534 <|
  consChunk 288 0x8000000000008de91c786c688000000000006cfcdc92e09e80000000000024f47eaa7bed <|
  consChunk 288 0x800000000000029f38e53f9f80000000000070ab8ffe58f180000000000008d73c3a536f <|
  consChunk 288 0x800000000000000305daf08180000000000000f1d317e3df8000000000004d025bbed21c <|
  0x800000000000cb2ab51024bf80000000000049e5490321e78000000000000000312f155f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6729` pass. -/
theorem node6729_first : firstCheck 6729 node6729 = true := by
  cega

/-- The fields `13` to `24` of the node `6729` pass. -/
theorem node6729_second : fieldsCheck 13 12 6729 node6729 = true := by
  cega

/-- The stored value of the node `6730`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6730 : ℕ :=
  consChunk 288 0x7fffffffffffff99618e35557fffffffffffff3615805ccd800000000000002b77a9f16c <|
  consChunk 288 0x7fffffffffffffc540a2d780800000000000003b019f18a6800000000000005af14893d3 <|
  consChunk 288 0x8000000000000022f9933c607fffffffffffffeaef28374e8000000000000021b4b2e353 <|
  consChunk 288 0x7ffffffffffffff6574797b18000000000000015211a6d9e7fffffffffffffea127a2dc0 <|
  consChunk 288 0x800000000000000ef93e363b8000000000000009e667798d7ffffffffffffff4e103de8d <|
  consChunk 288 0x8000000000000002fb5ac1fa7ffffffffffffff61a0fe7ab7ffffffffffffffeb56e2335 <|
  consChunk 288 0x8000000000000002515e3dd17ffffffffffffff6f5eef2ec8000000000000006ff54bef7 <|
  consChunk 288 0x800000000000000676450d8d8000000000000001148dac3e8000000000000006b5bd67bd <|
  consChunk 288 0x80000000015c41449c9f511780000000001dade57c9d250c80000000000000001f6978b6 <|
  consChunk 288 0x80000000001f5e9fa915725e800000000041f76497f0ef62800000000058b7eae048038f <|
  consChunk 288 0x8000000000031e25634a3c8780000000000adf3adf124dca80000000001ab0f8f66f9953 <|
  consChunk 288 0x8000000000036f821818e8e180000000000469e2fcb76f768000000000099d1ba30a4e06 <|
  consChunk 288 0x800000000000d051c93a09ed8000000000015d71087b9ca4800000000000af4991178929 <|
  consChunk 288 0x800000000000e2299af2176480000000000006b71eb5652780000000000198870a04e395 <|
  consChunk 288 0x8000000000008fba27a0ec608000000000006e5701697151800000000000257576233eb7 <|
  consChunk 288 0x80000000000002a935a993028000000000007213a9c5795e80000000000008f687f4d299 <|
  consChunk 288 0x8000000000000003127711cf80000000000000f96a26d8ce8000000000004dfb732cd4bd <|
  0x800000000000cbd60c2cb0858000000000004a638712ad82800000000000000031450b44

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6730` pass. -/
theorem node6730_first : firstCheck 6730 node6730 = true := by
  cega

/-- The fields `13` to `24` of the node `6730` pass. -/
theorem node6730_second : fieldsCheck 13 12 6730 node6730 = true := by
  cega

/-- The stored value of the node `6731`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6731 : ℕ :=
  consChunk 288 0x7fffffffffffff98165615667fffffffffffff336aaf5b39800000000000002c0ce0f588 <|
  consChunk 288 0x7fffffffffffffc4794b313d800000000000003bbf7b22a0800000000000005c24af1428 <|
  consChunk 288 0x80000000000000236f42ade17fffffffffffffeaa1dab61380000000000000221e6413af <|
  consChunk 288 0x7ffffffffffffff633ed47a3800000000000001568445c8c7fffffffffffffe9cc0cb6b8 <|
  consChunk 288 0x800000000000000f2dccbce4800000000000000a0763983a7ffffffffffffff4c053b2e6 <|
  consChunk 288 0x8000000000000003026f7fcb7ffffffffffffff5fa0545a47ffffffffffffffeb2837fb7 <|
  consChunk 288 0x800000000000000259ba76d77ffffffffffffff6d563691f800000000000000715e11d74 <|
  consChunk 288 0x80000000000000068ceb2d518000000000000001186d1b8d8000000000000006ca6af55e <|
  consChunk 288 0x800000000160a8ad37f9db4c80000000001e1a3dd8c66543800000000000000020f1afe2 <|
  consChunk 288 0x80000000001fc3181f9a1b2d800000000042cb574aa4c153800000000059d3109a237149 <|
  consChunk 288 0x80000000000328d126c6fdf080000000000b02079b91364f80000000001b06cb5415334b <|
  consChunk 288 0x8000000000037a8d91a98e53800000000004780783e34ff1800000000009bbf42b15aa4a <|
  consChunk 288 0x800000000000d2eaabfc58fc80000000000161e7ffb1fdce800000000000b19d700d27ff <|
  consChunk 288 0x800000000000e4fdc25bd3ad80000000000006d1f6ea60778000000000019dbcdb36d40e <|
  consChunk 288 0x800000000000919851dd238c8000000000006fb5026c3c7180000000000025fc87dd8712 <|
  consChunk 288 0x80000000000002b2c9e3811c8000000000007383e261d9f3800000000000091545af2c13 <|
  consChunk 288 0x80000000000000031f4bf4ff8000000000000101295b5d8f8000000000004ef90e2c2246 <|
  0x800000000000cc82092f64568000000000004ae2b24efba38000000000000000315b27e9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6731` pass. -/
theorem node6731_first : firstCheck 6731 node6731 = true := by
  cega

/-- The fields `13` to `24` of the node `6731` pass. -/
theorem node6731_second : fieldsCheck 13 12 6731 node6731 = true := by
  cega

/-- The stored value of the node `6732`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6732 : ℕ :=
  consChunk 288 0x7fffffffffffff96c64ca9367fffffffffffff30b6021a2d800000000000002ca4b88d23 <|
  consChunk 288 0x7fffffffffffffc3aea622f2800000000000003c804d2f93800000000000005d5ce43460 <|
  consChunk 288 0x8000000000000023e70814077fffffffffffffea5331a867800000000000002289dca021 <|
  consChunk 288 0x7ffffffffffffff60fcd37e58000000000000015b0c0b92c7fffffffffffffe9844de790 <|
  consChunk 288 0x800000000000000f63614dbc800000000000000a28c91f577ffffffffffffff49efef2fc <|
  consChunk 288 0x800000000000000309bfdccf7ffffffffffffff5d96fa8887ffffffffffffffeafb972bd <|
  consChunk 288 0x80000000000000026218260b7ffffffffffffff6b42c28f180000000000000072cb07396 <|
  consChunk 288 0x8000000000000006a3ef901d80000000000000011c3e9af18000000000000006df6c99be <|
  consChunk 288 0x80000000016521308cd0945280000000001e88d74b4016008000000000000000229f69ef <|
  consChunk 288 0x800000000020298b1ace628f800000000043a30cdc395b0f80000000005af32d22dd31fa <|
  consChunk 288 0x80000000000333b20234e4e480000000000b25a0bda670e080000000001b5e500fa084b8 <|
  consChunk 288 0x80000000000385dedbcc06258000000000048689ea110562800000000009db7fb67aede9 <|
  consChunk 288 0x800000000000d58b20bd1de68000000000016680f1b8ef4b800000000000b4028936460b <|
  consChunk 288 0x800000000000e7e1ee79882e80000000000006ec60ca9cc4800000000001a31480c0f0f4 <|
  consChunk 288 0x80000000000093837a7ef14c8000000000007116efd4248a8000000000002689a4aa58ed <|
  consChunk 288 0x80000000000002bbfa93f50880000000000074fc348e235280000000000009337e7b08ff <|
  consChunk 288 0x80000000000000032c5ab3868000000000000109132fc5958000000000004ffb2a781456 <|
  0x800000000000cd2eaf5df9cc8000000000004b62ced1b07a800000000000000031716a65

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6732` pass. -/
theorem node6732_first : firstCheck 6732 node6732 = true := by
  cega

/-- The fields `13` to `24` of the node `6732` pass. -/
theorem node6732_second : fieldsCheck 13 12 6732 node6732 = true := by
  cega

/-- The stored value of the node `6733`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6733 : ℕ :=
  consChunk 288 0x7fffffffffffff95719c993d7fffffffffffff2df7915eb5800000000000002d3f019583 <|
  consChunk 288 0x7fffffffffffffc2e0d5a52b800000000000003d43eeac9e800000000000005e99c4cac1 <|
  consChunk 288 0x800000000000002460c4c1df7fffffffffffffea033583ca8000000000000022f6f9cb2b <|
  consChunk 288 0x7ffffffffffffff5eaf4f6ba8000000000000015fa791a867fffffffffffffe93b5a862b <|
  consChunk 288 0x800000000000000f99ec0687800000000000000a4a9a3e347ffffffffffffff47d1abd72 <|
  consChunk 288 0x8000000000000003113d9c627ffffffffffffff5b857f1287ffffffffffffffead07e0cd <|
  consChunk 288 0x80000000000000026a7f0b1d7ffffffffffffff692541c97800000000000000743c420a7 <|
  consChunk 288 0x8000000000000006bb4fe85480000000000000012009f8438000000000000006f4bc157a <|
  consChunk 288 0x800000000169aa45255d0cfb80000000001ef97f17e3f8b98000000000000000246ce4a5 <|
  consChunk 288 0x80000000002091ce4b8f3d7c8000000000447e45a2f3e90680000000005c17eddf312978 <|
  consChunk 288 0x8000000000033ec469e0a55d80000000000b49f0b4e6d04380000000001bb76238ee1961 <|
  consChunk 288 0x800000000003916dcd3acdbe800000000004955ea4e3127a800000000009fbab498a9d49 <|
  consChunk 288 0x800000000000d83365a9a2e68000000000016b376d307556800000000000b676b0cc15e2 <|
  consChunk 288 0x800000000000ead47f8a968580000000000007069be1cb69800000000001a889f90e86cb <|
  consChunk 288 0x800000000000957a04fede0b800000000000727ced11e1d0800000000000271be3a3ec29 <|
  consChunk 288 0x80000000000002c4ec41166e800000000000767bdb943bcd800000000000095170e7c9f4 <|
  consChunk 288 0x800000000000000339a46cee80000000000001112fa7a33080000000000051017bfdf171 <|
  0x800000000000cddbf414362e8000000000004be3d6b6ff6780000000000000003187d861

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6733` pass. -/
theorem node6733_first : firstCheck 6733 node6733 = true := by
  cega

/-- The fields `13` to `24` of the node `6733` pass. -/
theorem node6733_second : fieldsCheck 13 12 6733 node6733 = true := by
  cega

/-- The stored value of the node `6734`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6734 : ℕ :=
  consChunk 288 0x7fffffffffffff941892fe6d7fffffffffffff2b2f9997da800000000000002ddb6c91e8 <|
  consChunk 288 0x7fffffffffffffc210175945800000000000003e0a1bf6e3800000000000005fdb0e34a8 <|
  consChunk 288 0x8000000000000024dc42dc8e7fffffffffffffe9b1f73595800000000000002365804304 <|
  consChunk 288 0x7ffffffffffffff5c57c23998000000000000016454661897fffffffffffffe8f1639ff9 <|
  consChunk 288 0x800000000000000fd150e835800000000000000a6cd9d50a7ffffffffffffff45aca4f5d <|
  consChunk 288 0x800000000000000318d15c2e7ffffffffffffff596cd886c7ffffffffffffffeaa6132fb <|
  consChunk 288 0x800000000000000272fbcf5c7ffffffffffffff66fee69a680000000000000075b1e18ee <|
  consChunk 288 0x8000000000000006d307ebc7800000000000000123dbf55580000000000000070a4eb45a <|
  consChunk 288 0x80000000016e42e23dbd9b7680000000001f6be6a1167bfa80000000000000002650404a <|
  consChunk 288 0x800000000020fb97c4eba0478000000000455c90d124784a80000000005d40c09b53c33a <|
  consChunk 288 0x8000000000034a0222193dc880000000000b6ed2298a404380000000001c11c180ce046f <|
  consChunk 288 0x8000000000039d2c5d5749ef800000000004a471e7c4000680000000000a1c56290a2f30 <|
  consChunk 288 0x800000000000dae3d218b1cd8000000000017003ce569685800000000000b8f633ecdb70 <|
  consChunk 288 0x800000000000edd2a513aaae800000000000072110bca5ba800000000001ae1666fd0bda <|
  consChunk 288 0x8000000000009779323ac33080000000000073e72c69a79d80000000000027b1b39e41c4 <|
  consChunk 288 0x80000000000002cddb43f5f180000000000078017f85645a800000000000096f8408b2d2 <|
  consChunk 288 0x8000000000000003472a470680000000000001198aeb906f800000000000520b7ef83ed9 <|
  0x800000000000ce89d21c343d8000000000004c65c576279a8000000000000000319e768f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6734` pass. -/
theorem node6734_first : firstCheck 6734 node6734 = true := by
  cega

/-- The fields `13` to `24` of the node `6734` pass. -/
theorem node6734_second : fieldsCheck 13 12 6734 node6734 = true := by
  cega

/-- The stored value of the node `6735`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6735 : ℕ :=
  consChunk 288 0x7fffffffffffff92bb8c79c07fffffffffffff285e675227800000000000002e799bb2d7 <|
  consChunk 288 0x7fffffffffffffc13cb5681d800000000000003ed28425668000000000000061206f92b4 <|
  consChunk 288 0x80000000000000255941f5607fffffffffffffe95f8b7c428000000000000023d52966a2 <|
  consChunk 288 0x7ffffffffffffff59f7ee556800000000000001690f9ba857fffffffffffffe8a6a3945a <|
  consChunk 288 0x8000000000000010096e6a3e800000000000000a8f8b27a67ffffffffffffff4383771df <|
  consChunk 288 0x8000000000000003205f77ae7ffffffffffffff574e2d84d7ffffffffffffffea7b54af2 <|
  consChunk 288 0x80000000000000027b9d6c417ffffffffffffff64d11f0b2800000000000000772c0a84f <|
  consChunk 288 0x8000000000000006eb12839f800000000000000127c3a14b80000000000000072017adca <|
  consChunk 288 0x800000000172e9c2441cc35080000000001fdfb583c79e8e8000000000000000283db039 <|
  consChunk 288 0x800000000021668e97ce58818000000000463d664768ed8780000000005e6cf520f3c776 <|
  consChunk 288 0x8000000000035563afd240d580000000000b94183ac58c3380000000001c6d20a134ace6 <|
  consChunk 288 0x800000000003a909b65f51d0800000000004b3abf6c617fb80000000000a3d59107643c9 <|
  consChunk 288 0x800000000000dd9cc996834380000000000174dce9a14a90800000000000bb7ca7c51b54 <|
  consChunk 288 0x800000000000f0d8fd4383e5800000000000073c3aea399d800000000001b3b1925b0998 <|
  consChunk 288 0x800000000000997dba1afe568000000000007555e73567f9800000000000284931e8ea53 <|
  consChunk 288 0x80000000000002d70ecd06d8800000000000798b81f1c4f7800000000000098e317eecd6 <|
  consChunk 288 0x800000000000000354ed6e00800000000000012232fea97d8000000000005318964f91a9 <|
  0x800000000000cf384b06b5278000000000004ce89dfa9d4a800000000000000031b544c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6735` pass. -/
theorem node6735_first : firstCheck 6735 node6735 = true := by
  cega

/-- The fields `13` to `24` of the node `6735` pass. -/
theorem node6735_second : fieldsCheck 13 12 6735 node6735 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
