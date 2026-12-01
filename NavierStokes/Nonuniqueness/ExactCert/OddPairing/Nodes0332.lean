/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0320
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2656` to `2663` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2656` to `2663`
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

* `node2656` to `node2663`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2656_first`, `_second` to `node2663_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2656`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2656 : ℕ :=
  consChunk 288 0x7fffffffffffffce9840b6f87fffffffffffffa39b123996800000000000001eba08a52f <|
  consChunk 288 0x7fffffffffffffe4c4bd0c4a800000000000001c61be7758800000000000002a26610fc8 <|
  consChunk 288 0x800000000000001047e1535e7ffffffffffffff67a8ee6d780000000000000105b3adf05 <|
  consChunk 288 0x7ffffffffffffffbb077ef068000000000000009d6415dbf7ffffffffffffff572865eae <|
  consChunk 288 0x8000000000000006d1a154fd8000000000000004a5b9df887ffffffffffffffa6afc978a <|
  consChunk 288 0x8000000000000001a1612e7e7ffffffffffffffb450a2cd27fffffffffffffff4ab64010 <|
  consChunk 288 0x800000000000000109a491827ffffffffffffffbf0acf3ba8000000000000003564c99f9 <|
  consChunk 288 0x8000000000000002f193598080000000000000007bb124d28000000000000003494689d6 <|
  consChunk 288 0x8000000000a1138177396da88000000000e93496335a647d7ffffffffffffffffc1d520f <|
  consChunk 288 0x80000000000f7077ffb17c0c80000000001f2d91ecd51cc780000000002c65b27a9d7dc6 <|
  consChunk 288 0x800000000001a154da51292a8000000000053e7893dc71a280000000000cb302e6405ec0 <|
  consChunk 288 0x800000000001a2f73c4f58b280000000000228fd0e76448f80000000000491b2b7d9507d <|
  consChunk 288 0x80000000000064454cce7f08800000000000a8bc9dcb827c8000000000005293b1e3fd7b <|
  consChunk 288 0x8000000000006d9b1a44d77980000000000002f447d8cdf9800000000000c1fbe92466ab <|
  consChunk 288 0x80000000000043e4e1b7879a80000000000034d16d757fd08000000000001145dae8fd70 <|
  consChunk 288 0x800000000000012c6f44a3468000000000003724c4b7ceea80000000000004547ec18256 <|
  consChunk 288 0x80000000000000013cab0653800000000000002f218c9d8e80000000000024f2bbcf5956 <|
  0x800000000000b46b2c894a868000000000003babb544fef080000000000000002640cb39

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2656` pass. -/
theorem node2656_first : firstCheck 2656 node2656 = true := by
  cega

/-- The fields `13` to `24` of the node `2656` pass. -/
theorem node2656_second : fieldsCheck 13 12 2656 node2656 = true := by
  cega

/-- The stored value of the node `2657`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2657 : ℕ :=
  consChunk 288 0x7fffffffffffffcdf5fb9b927fffffffffffffa261cf83e8800000000000001f216334ed <|
  consChunk 288 0x7fffffffffffffe468ff1e2b800000000000001cbe8890ee800000000000002ab46e1968 <|
  consChunk 288 0x80000000000000107e3b6e347ffffffffffffff658d1813480000000000000108fab9e36 <|
  consChunk 288 0x7ffffffffffffffba1858dee8000000000000009f70eedd97ffffffffffffff550677c49 <|
  consChunk 288 0x8000000000000006e8e61aca8000000000000004b5604ba07ffffffffffffffa59d1096a <|
  consChunk 288 0x8000000000000001a5d277b47ffffffffffffffb3596746c7fffffffffffffff4874d9aa <|
  consChunk 288 0x80000000000000010d84f4587ffffffffffffffbe2a55bd680000000000000036153e344 <|
  consChunk 288 0x8000000000000002fbb1c5c980000000000000007d832b3a800000000000000353c1f746 <|
  consChunk 288 0x8000000000a31977d80421458000000000eadf86de34dedd7ffffffffffffffffc2b26ca <|
  consChunk 288 0x80000000000fa18cf35123b780000000001f91b1bf35242580000000002cf32aa16e02ff <|
  consChunk 288 0x800000000001a6a7882a30258000000000054ef5fc3c743b80000000000cdb9a754b23be <|
  consChunk 288 0x800000000001a81db68ae9ba8000000000022fbb9a975bf3800000000004a0246d89cb2a <|
  consChunk 288 0x800000000000658c42c88d8e800000000000aac825436f7b800000000000539cff6db267 <|
  consChunk 288 0x8000000000006ef56a412aac8000000000000300008047b7800000000000c464716c47f3 <|
  consChunk 288 0x80000000000044be05fcfe54800000000000357cb3630b12800000000000117ae421fffa <|
  consChunk 288 0x80000000000001311b78ae5f80000000000037d33753711680000000000004648fb3d561 <|
  consChunk 288 0x8000000000000001418c751680000000000000307fdcf8ff800000000000256a7f18fc6d <|
  0x800000000000b4d215b20fb68000000000003bedfe87bf0580000000000000002662d8dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2657` pass. -/
theorem node2657_first : firstCheck 2657 node2657 = true := by
  cega

/-- The fields `13` to `24` of the node `2657` pass. -/
theorem node2657_second : fieldsCheck 13 12 2657 node2657 = true := by
  cega

/-- The stored value of the node `2658`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2658 : ℕ :=
  consChunk 288 0x7fffffffffffffcd51d550a77fffffffffffffa124995b0c800000000000001f89eb6b8f <|
  consChunk 288 0x7fffffffffffffe40c29ddcb800000000000001d1c5b7867800000000000002b44352ecb <|
  consChunk 288 0x8000000000000010b532a8e07ffffffffffffff636a2fc938000000000000010c4a55f05 <|
  consChunk 288 0x7ffffffffffffffb926760fb800000000000000a1838a4dc7ffffffffffffff52df14d62 <|
  consChunk 288 0x8000000000000007006f458a8000000000000004c53ae08a7ffffffffffffffa48823e7e <|
  consChunk 288 0x8000000000000001aa44a03b7ffffffffffffffb25f810817fffffffffffffff46288339 <|
  consChunk 288 0x8000000000000001117837a27ffffffffffffffbd474301e80000000000000036c7ee611 <|
  consChunk 288 0x800000000000000305f151c880000000000000007f608bee80000000000000035e58b57a <|
  consChunk 288 0x8000000000a52549e8251e888000000000ec8d99203fbd407ffffffffffffffffc368632 <|
  consChunk 288 0x80000000000fd316a5be56f680000000001ff6d59b1e1a4d80000000002d820f6506d84f <|
  consChunk 288 0x800000000001ac08917f34c08000000000055f94f8531af680000000000d049335d5ee0c <|
  consChunk 288 0x800000000001ad4ddf73f5288000000000023685d176896a800000000004aeb43bac90b7 <|
  consChunk 288 0x80000000000066d74dc95a99800000000000acd689ac78cc80000000000054a80fd076c0 <|
  consChunk 288 0x8000000000007052997741cc800000000000030c1479b226800000000000c6d186600108 <|
  consChunk 288 0x8000000000004598aeaa8e94800000000000362a1a058fe180000000000011afe7edc410 <|
  consChunk 288 0x8000000000000135f1b709cb80000000000038832436abb480000000000004750471eec4 <|
  consChunk 288 0x800000000000000146820a238000000000000031eccb3f5e80000000000025e3821e296c <|
  0x800000000000b5393755d39c8000000000003c308f9d6b55800000000000000026851853

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2658` pass. -/
theorem node2658_first : firstCheck 2658 node2658 = true := by
  cega

/-- The fields `13` to `24` of the node `2658` pass. -/
theorem node2658_second : fieldsCheck 13 12 2658 node2658 = true := by
  cega

/-- The stored value of the node `2659`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2659 : ℕ :=
  consChunk 288 0x7fffffffffffffccab808bfd7fffffffffffff9fe318de23800000000000001ff3e8d3a9 <|
  consChunk 288 0x7fffffffffffffe3ae009670800000000000001d7b7637c4800000000000002bd5fd048d <|
  consChunk 288 0x8000000000000010ecf899987ffffffffffffff613eff7cb8000000000000010fa5c0c6a <|
  consChunk 288 0x7ffffffffffffffb8307b3aa800000000000000a39e1adee7ffffffffffffff50af918a6 <|
  consChunk 288 0x800000000000000718568f918000000000000004d549164b7ffffffffffffffa36f31118 <|
  consChunk 288 0x8000000000000001aeca35637ffffffffffffffb16210ce77fffffffffffffff43dc6bb0 <|
  consChunk 288 0x80000000000000011574a5aa7ffffffffffffffbc607e54f800000000000000377cd12bf <|
  consChunk 288 0x80000000000000031056c6878000000000000000813f59b68000000000000003691424ef <|
  consChunk 288 0x8000000000a7380229495ce68000000000ee3f3f8d793c7b7ffffffffffffffffc47c246 <|
  consChunk 288 0x80000000001005569b7a06e78000000000205d627b8107eb80000000002e12e7094c5e7b <|
  consChunk 288 0x800000000001b17de59721b580000000000570758b3fba5780000000000d2e2522f9068b <|
  consChunk 288 0x800000000001b29385fec87f8000000000023d6c8d6964b2800000000004bd7dee84b2ef <|
  consChunk 288 0x80000000000068264a00e4e3800000000000aeee414e86d680000000000055b80e4d3847 <|
  consChunk 288 0x80000000000071b51737d6fe800000000000031832dddc15800000000000c948f2bc62d7 <|
  consChunk 288 0x80000000000046772d60b36d80000000000036d98b34c88b80000000000011e63773c6bd <|
  consChunk 288 0x800000000000013ac3adcaa28000000000003935b7f073be80000000000004858a700b13 <|
  consChunk 288 0x80000000000000014b8c1f57800000000000003361d72415800000000000265e3b45ea19 <|
  0x800000000000b5a09b22ae178000000000003c736da79b8b800000000000000026a78708

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2659` pass. -/
theorem node2659_first : firstCheck 2659 node2659 = true := by
  cega

/-- The fields `13` to `24` of the node `2659` pass. -/
theorem node2659_second : fieldsCheck 13 12 2659 node2659 = true := by
  cega

/-- The stored value of the node `2660`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2660 : ℕ :=
  consChunk 288 0x7fffffffffffffcc02b65a0b7fffffffffffff9e9cfd65ed80000000000000205f9cc464 <|
  consChunk 288 0x7fffffffffffffe34e4b895e800000000000001ddc12a454800000000000002c6a06b000 <|
  consChunk 288 0x800000000000001125bab9b77ffffffffffffff5f0a69440800000000000001130ff3afd <|
  consChunk 288 0x7ffffffffffffffb7352acf7800000000000000a5c2a51d87ffffffffffffff4e757b9a4 <|
  consChunk 288 0x800000000000000730b394a48000000000000004e58a742c7ffffffffffffffa2508d060 <|
  consChunk 288 0x8000000000000001b3742f757ffffffffffffffb06049e747fffffffffffffff419acccf <|
  consChunk 288 0x800000000000000119715c007ffffffffffffffbb75067138000000000000003833de1a1 <|
  consChunk 288 0x80000000000000031ae67d248000000000000000831681a0800000000000000373fcdfd5 <|
  consChunk 288 0x8000000000a95298d7ea45f08000000000eff4eadcfaee7c7ffffffffffffffffc668068 <|
  consChunk 288 0x8000000000103889c0adeb45800000000020c5b627da128f80000000002ea62e9b7d82de <|
  consChunk 288 0x800000000001b70d0993f7cb80000000000581b56e3486df80000000000d5884252b16d3 <|
  consChunk 288 0x800000000001b7f999d69f1d800000000002447f6f4a5f8e800000000004cc9b44d5b341 <|
  consChunk 288 0x800000000000697917365a83800000000000b1154add353280000000000056cfe6cdf197 <|
  consChunk 288 0x800000000000731f2642b96780000000000003240fc8aca4800000000000cbd011d69f37 <|
  consChunk 288 0x800000000000475ba644cb82800000000000378af302b769800000000000121f0af74a04 <|
  consChunk 288 0x800000000000013f6601efd880000000000039ec0a3226388000000000000495d4e8d360 <|
  consChunk 288 0x800000000000000150ab103c8000000000000034d88fa99f80000000000026db18099738 <|
  0x800000000000b608440f0c7d8000000000003cb69c6994ea800000000000000026ca235d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2660` pass. -/
theorem node2660_first : firstCheck 2660 node2660 = true := by
  cega

/-- The fields `13` to `24` of the node `2660` pass. -/
theorem node2660_second : fieldsCheck 13 12 2660 node2660 = true := by
  cega

/-- The stored value of the node `2661`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2661 : ℕ :=
  consChunk 288 0x7fffffffffffffcb574453d77fffffffffffff9d520b28828000000000000020cd34e80d <|
  consChunk 288 0x7fffffffffffffe2ece3459f800000000000001e3e59724f800000000000002d0080be00 <|
  consChunk 288 0x80000000000000115f98ee3c7ffffffffffffff5ccb9fba8800000000000001168b01dad <|
  consChunk 288 0x7ffffffffffffffb633a7d8c800000000000000a7f2930817ffffffffffffff4c2f1f0bc <|
  consChunk 288 0x80000000000000074996e2898000000000000004f5fed0a57ffffffffffffffa12b10239 <|
  consChunk 288 0x8000000000000001b84e38d27ffffffffffffffaf599d0647fffffffffffffff3f6aab5d <|
  consChunk 288 0x80000000000000011d684a237ffffffffffffffba842770180000000000000038ed10897 <|
  consChunk 288 0x800000000000000325a385cb800000000000000084dfcea380000000000000037f18ea15 <|
  consChunk 288 0x8000000000ab75c1e82579d88000000000f1aef3061005cd7ffffffffffffffffc980f59 <|
  consChunk 288 0x8000000000106cdb72b2710f80000000002130137562c2a880000000002f3c3fa43dc15b <|
  consChunk 288 0x800000000001bcb9efba46488000000000059369af68d90a80000000000d83d5063b382d <|
  consChunk 288 0x800000000001bd87d1841f568000000000024bc980d705cc800000000004dc1e6a678e99 <|
  consChunk 288 0x8000000000006acfa27ea37d800000000000b34fe2903fa380000000000057f1a504ed88 <|
  consChunk 288 0x800000000000749260a4e573800000000000032f7587c25b800000000000ce6aa8dd4393 <|
  consChunk 288 0x80000000000048479a12f7a8800000000000383e45670662800000000000125b3ea991d2 <|
  consChunk 288 0x8000000000000143ba2aa8858000000000003aa6e1cff92a80000000000004a5ae29b549 <|
  consChunk 288 0x800000000000000155df3a1780000000000000364c40535b800000000000275a65ccc04e <|
  0x800000000000b67049a504a18000000000003cfa2d3c4f34800000000000000026ece5a2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2661` pass. -/
theorem node2661_first : firstCheck 2661 node2661 = true := by
  cega

/-- The fields `13` to `24` of the node `2661` pass. -/
theorem node2661_second : fieldsCheck 13 12 2661 node2661 = true := by
  cega

/-- The stored value of the node `2662`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2662 : ℕ :=
  consChunk 288 0x7fffffffffffffcaa91682227fffffffffffff9c0225742680000000000000213cc1e570 <|
  consChunk 288 0x7fffffffffffffe289b89252800000000000001ea259e176800000000000002d997e3061 <|
  consChunk 288 0x80000000000000119a9eea2e7ffffffffffffff5a824d64e8000000000000011a17a7ea6 <|
  consChunk 288 0x7ffffffffffffffb52ba4924800000000000000aa2e681227ffffffffffffff49dbe3475 <|
  consChunk 288 0x8000000000000007630684b7800000000000000506a681587ffffffffffffff9ffe56ca3 <|
  consChunk 288 0x8000000000000001bd5c11507ffffffffffffffae4dd638b7fffffffffffffff3d4e4372 <|
  consChunk 288 0x8000000000000001215799327ffffffffffffffb98da07af80000000000000039a86a42f <|
  consChunk 288 0x8000000000000003308f142d8000000000000000869953b380000000000000038a6a6c31 <|
  consChunk 288 0x8000000000ada1c96b41766f8000000000f36d859bda7bf87ffffffffffffffffcde3a92 <|
  consChunk 288 0x800000000010a25c4124b9278000000000219c943ab3a15480000000002fd53d5c8a5909 <|
  consChunk 288 0x800000000001c28623efffc6800000000005a59a27796cb280000000000db025985ebf79 <|
  consChunk 288 0x800000000001c340ff664b78800000000002534ed076f08d800000000004ec0e0d50775c <|
  consChunk 288 0x8000000000006c29ed4435a8800000000000b59f96f4df55800000000000591e035822c3 <|
  consChunk 288 0x800000000000760f5f7009dd800000000000033a51451912800000000000d11a16429098 <|
  consChunk 288 0x800000000000493b92f474bf80000000000038f3825e3c5f800000000000129b23370349 <|
  consChunk 288 0x8000000000000147b5b52e108000000000003b668a040f3c80000000000004b50420177d <|
  consChunk 288 0x80000000000000015b28fbf98000000000000037bb51e8f480000000000027dc419e3488 <|
  0x800000000000b6d8b0849ae08000000000003d3e25a6e23a8000000000000000270fca38

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2662` pass. -/
theorem node2662_first : firstCheck 2662 node2662 = true := by
  cega

/-- The fields `13` to `24` of the node `2662` pass. -/
theorem node2662_second : fieldsCheck 13 12 2662 node2662 = true := by
  cega

/-- The stored value of the node `2663`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2663 : ℕ :=
  consChunk 288 0x7fffffffffffffc9f83ab6597fffffffffffff9aad5235d98000000000000021ae344445 <|
  consChunk 288 0x7fffffffffffffe224d72509800000000000001f0806e071800000000000002e34f3673e <|
  consChunk 288 0x8000000000000011d6c1e6a47ffffffffffffff582ea24678000000000000011db524fb0 <|
  consChunk 288 0x7ffffffffffffffb41d723fc800000000000000ac75a69cb7ffffffffffffff477c6b660 <|
  consChunk 288 0x80000000000000077cfcd16480000000000000051782707f7ffffffffffffff9ecad7f0d <|
  consChunk 288 0x8000000000000001c298a39e7ffffffffffffffad3d273ee7fffffffffffffff3b427b37 <|
  consChunk 288 0x800000000000000125422c1a7ffffffffffffffb891b0c8f8000000000000003a65f4b46 <|
  consChunk 288 0x80000000000000033ba852bf80000000000000008845eb26800000000000000395ef41d9 <|
  consChunk 288 0x8000000000afd68649b234b68000000000f5309d4bed87917ffffffffffffffffd36de57 <|
  consChunk 288 0x800000000010d8fe6f2462e08000000000220b24108c9a7d800000000030710d8dff8fbc <|
  consChunk 288 0x800000000001c8707bec52d3800000000005b83fc2b2518a80000000000ddd69c9a5b9b4 <|
  consChunk 288 0x800000000001c92271ee40b18000000000025b0b8aac2280800000000004fc63e86c6fdc <|
  consChunk 288 0x8000000000006d88100ffcf8800000000000b802efca9fda8000000000005a5441ab323e <|
  consChunk 288 0x800000000000779599977daf8000000000000344b7f6c58a800000000000d3dd0454bdee <|
  consChunk 288 0x8000000000004a3705f0896e80000000000039aab794e5d680000000000012de6baf48ac <|
  consChunk 288 0x800000000000014b6503bbb58000000000003c2ac253b1c980000000000004c3ed0c20a5 <|
  consChunk 288 0x80000000000000016088b6ca800000000000003927dbb64480000000000028609280c7fa <|
  0x800000000000b7416db8cdb08000000000003d827f09663a80000000000000002732d499

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2663` pass. -/
theorem node2663_first : firstCheck 2663 node2663 = true := by
  cega

/-- The fields `13` to `24` of the node `2663` pass. -/
theorem node2663_second : fieldsCheck 13 12 2663 node2663 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
