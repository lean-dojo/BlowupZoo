/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0795
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6456` to `6463` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6456` to `6463`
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

* `node6456` to `node6463`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6456_first`, `_second` to `node6463_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6456`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6456 : ℕ :=
  consChunk 288 0x7ffffffffffffffda3e0f60c7ffffffffffffffb98f50b518000000000000000b43b392d <|
  consChunk 288 0x7ffffffffffffffeb9df08e280000000000000015d2594d68000000000000001fc0ee307 <|
  consChunk 288 0x8000000000000000c4a32d5d7fffffffffffffff999217438000000000000000ce8e4265 <|
  consChunk 288 0x7fffffffffffffffcf2ec4088000000000000000764dd0dd7fffffffffffffff7d61ef13 <|
  consChunk 288 0x80000000000000004f6479db80000000000000003855d9e77fffffffffffffffb7543434 <|
  consChunk 288 0x80000000000000001714ac767fffffffffffffffc5a4b6b07ffffffffffffffff665f9e4 <|
  consChunk 288 0x80000000000000000b1b539b7fffffffffffffffd1b9a946800000000000000029951018 <|
  consChunk 288 0x8000000000000000227e397e800000000000000005e7549c800000000000000029a4fbcd <|
  consChunk 288 0x8000000000083e59ae1cbea08000000000006e0fcc115a797ffffffffffffffffee6e5a6 <|
  consChunk 288 0x800000000000c017d23f599880000000000191113470e2728000000000021ef14c33c0ff <|
  consChunk 288 0x80000000000010d8a33d2003800000000000434f569648e4800000000000a1ebc90f4d87 <|
  consChunk 288 0x80000000000014eefa90a8a58000000000001b2b83ee64538000000000003ab9b78a58a4 <|
  consChunk 288 0x80000000000004f64c11ff1d80000000000008621ae1f46e80000000000003e3bcc074f1 <|
  consChunk 288 0x800000000000056dd3cd23388000000000000021a8ca97898000000000000978c5146a22 <|
  consChunk 288 0x800000000000033fcbc3e56780000000000002aa2d14658680000000000000d76932e709 <|
  consChunk 288 0x800000000000000eecca857180000000000002bdd44ce0a2800000000000002ee5d33a80 <|
  consChunk 288 0x80000000000000000bb1d2b080000000000000008629315a80000000000001d08a0fe1ae <|
  0x8000000000004df58b22dcaf8000000000000ad7f7e75ffe800000000000000028374d3f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6456` pass. -/
theorem node6456_first : firstCheck 6456 node6456 = true := by
  cega

/-- The fields `13` to `24` of the node `6456` pass. -/
theorem node6456_second : fieldsCheck 13 12 6456 node6456 = true := by
  cega

/-- The stored value of the node `6457`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6457 : ℕ :=
  consChunk 288 0x7ffffffffffffffd9a2857877ffffffffffffffb86d6eb078000000000000000b77fc02d <|
  consChunk 288 0x7ffffffffffffffeb49bd032800000000000000162c3de7c8000000000000002043e83e0 <|
  consChunk 288 0x8000000000000000c7cf7f617fffffffffffffff97e5a1c48000000000000000d1dfa9fa <|
  consChunk 288 0x7fffffffffffffffce635528800000000000000078373b027fffffffffffffff7b4718a2 <|
  consChunk 288 0x800000000000000050ae1fee8000000000000000393d87d87fffffffffffffffb6297f17 <|
  consChunk 288 0x800000000000000017736ab07fffffffffffffffc4b4390a7ffffffffffffffff63f7609 <|
  consChunk 288 0x80000000000000000b4924227fffffffffffffffd0f8f33b80000000000000002a3f9095 <|
  consChunk 288 0x8000000000000000230cded2800000000000000005fee61a80000000000000002a5025eb <|
  consChunk 288 0x800000000008601e0b2780ae80000000000070196403e9c17ffffffffffffffffee334b2 <|
  consChunk 288 0x800000000000c3314f6d51388000000000019784fc8030d380000000000227b32f0783d3 <|
  consChunk 288 0x800000000000111f2796073180000000000044657bb2f8f8800000000000a48860a80c74 <|
  consChunk 288 0x8000000000001545bf114a058000000000001b9c381322db8000000000003bac91041289 <|
  consChunk 288 0x800000000000050aa5cf931b8000000000000884ef64fa9080000000000003f3fd41d46f <|
  consChunk 288 0x800000000000058445ab5c6880000000000000222dc14f4780000000000009a02501c206 <|
  consChunk 288 0x800000000000034d59b9f83980000000000002b5164e2ba480000000000000daf6195f84 <|
  consChunk 288 0x800000000000000f2684769780000000000002c9278fd6bc800000000000002fa3f289cf <|
  consChunk 288 0x80000000000000000be340b4800000000000000087f4f00480000000000001d807b06041 <|
  0x8000000000004e4636f989398000000000000aee7458a9598000000000000000283880af

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6457` pass. -/
theorem node6457_first : firstCheck 6457 node6457 = true := by
  cega

/-- The fields `13` to `24` of the node `6457` pass. -/
theorem node6457_second : fieldsCheck 13 12 6457 node6457 = true := by
  cega

/-- The stored value of the node `6458`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6458 : ℕ :=
  consChunk 288 0x7ffffffffffffffd906c72747ffffffffffffffb749713418000000000000000bab2bc29 <|
  consChunk 288 0x7ffffffffffffffeaf5eed5e8000000000000001685b9b1980000000000000020c6f0baa <|
  consChunk 288 0x8000000000000000caf207287fffffffffffffff963aed258000000000000000d5265513 <|
  consChunk 288 0x7fffffffffffffffcd9e85a080000000000000007a1861267fffffffffffffff79377d15 <|
  consChunk 288 0x800000000000000051f1603680000000000000003a2912e97fffffffffffffffb507a5de <|
  consChunk 288 0x800000000000000017cb06a77fffffffffffffffc3c665257ffffffffffffffff61344d5 <|
  consChunk 288 0x80000000000000000b7c2aff7fffffffffffffffd03d15ac80000000000000002aecf28d <|
  consChunk 288 0x8000000000000000239b9f4f8000000000000000061b5edf80000000000000002af9a163 <|
  consChunk 288 0x80000000000881ea57d13127800000000000721318c4cf907ffffffffffffffffedbb8a7 <|
  consChunk 288 0x800000000000c6397f45ffb78000000000019de3db6bd8f8800000000002305b95eb8744 <|
  consChunk 288 0x80000000000011643551221a8000000000004571540f34fb800000000000a715ad4d5271 <|
  consChunk 288 0x800000000000159872afbc458000000000001c07065a55b38000000000003c9668aa65c8 <|
  consChunk 288 0x800000000000051f5f7c8e3380000000000008a55fa91f0f80000000000004030bdaad44 <|
  consChunk 288 0x8000000000000599f4462d818000000000000022d82eb05280000000000009c57bef7ac3 <|
  consChunk 288 0x800000000000035a0ee7b5ca80000000000002c034217a1c80000000000000ddf82c5311 <|
  consChunk 288 0x800000000000000f75ec06be80000000000002d41ed3243780000000000000308987f805 <|
  consChunk 288 0x80000000000000000c156e8b80000000000000008c9b924d80000000000001df6d029dda <|
  0x8000000000004e9736a133e48000000000000b051faab6c8800000000000000028399735

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6458` pass. -/
theorem node6458_first : firstCheck 6458 node6458 = true := by
  cega

/-- The fields `13` to `24` of the node `6458` pass. -/
theorem node6458_second : fieldsCheck 13 12 6458 node6458 = true := by
  cega

/-- The stored value of the node `6459`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6459 : ℕ :=
  consChunk 288 0x7ffffffffffffffd86a788c67ffffffffffffffb622f4ace8000000000000000bdd976cb <|
  consChunk 288 0x7ffffffffffffffeaa23f41980000000000000016df173c0800000000000000214a59cb9 <|
  consChunk 288 0x8000000000000000ce0e63fc7fffffffffffffff9490974a8000000000000000d8661a11 <|
  consChunk 288 0x7fffffffffffffffccdebe0580000000000000007bf3d1937fffffffffffffff772ff6cb <|
  consChunk 288 0x80000000000000005330175b80000000000000003b1873267fffffffffffffffb3ec80a7 <|
  consChunk 288 0x8000000000000000181cdfb37fffffffffffffffc2da33007ffffffffffffffff5e2374d <|
  consChunk 288 0x80000000000000000bb3b17d7fffffffffffffffcf84cba080000000000000002b9d2e86 <|
  consChunk 288 0x8000000000000000242ad5498000000000000000063c04c580000000000000002ba22054 <|
  consChunk 288 0x800000000008a3d1b6a80d298000000000007401c9300e777ffffffffffffffffed109a7 <|
  consChunk 288 0x800000000000c934ef6fe090800000000001a434f48c2aa680000000000238f3c8f3b922 <|
  consChunk 288 0x80000000000011a83451212a80000000000046751db6a555800000000000a997a56459b7 <|
  consChunk 288 0x80000000000015e7ec6c1c148000000000001c6d1db01bbb8000000000003d7938b99cc9 <|
  consChunk 288 0x800000000000053476b1b78a80000000000008c3df9a93058000000000000411232cfb7f <|
  consChunk 288 0x80000000000005af0b45410b8000000000000023a3016d9280000000000009e933a91b6f <|
  consChunk 288 0x800000000000036615ca832f80000000000002cb84ef613380000000000000e0875ff5e9 <|
  consChunk 288 0x800000000000000fd8146aee80000000000002deced32a028000000000000031912556d3 <|
  consChunk 288 0x80000000000000000c485efc800000000000000093e71d1a80000000000001e6c2454647 <|
  0x8000000000004ee8512995868000000000000b1bea025f988000000000000000283acbc4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6459` pass. -/
theorem node6459_first : firstCheck 6459 node6459 = true := by
  cega

/-- The fields `13` to `24` of the node `6459` pass. -/
theorem node6459_second : fieldsCheck 13 12 6459 node6459 = true := by
  cega

/-- The stored value of the node `6460`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6460 : ℕ :=
  consChunk 288 0x7ffffffffffffffd7ccdc9667ffffffffffffffb4f93203c8000000000000000c0fefdaa <|
  consChunk 288 0x7ffffffffffffffea4e1a5818000000000000001738f277c80000000000000021cecd67d <|
  consChunk 288 0x8000000000000000d12c3a167fffffffffffffff92e3bc108000000000000000dba71637 <|
  consChunk 288 0x7fffffffffffffffcc209cc280000000000000007dcef8647fffffffffffffff7529d4f1 <|
  consChunk 288 0x8000000000000000546e393f80000000000000003c0b875a7fffffffffffffffb2d3745c <|
  consChunk 288 0x8000000000000000186bea067fffffffffffffffc1ed76057ffffffffffffffff5ae13bb <|
  consChunk 288 0x80000000000000000bee27fb7fffffffffffffffcecd61e580000000000000002c5027fd <|
  consChunk 288 0x800000000000000024bb38ab8000000000000000065f435580000000000000002c4b1a6d <|
  consChunk 288 0x800000000008c5fd2da6af4a80000000000075eee1472d097ffffffffffffffffec47356 <|
  consChunk 288 0x800000000000cc2da0cb0da4800000000001aa87e0dc08e18000000000024190017fc67f <|
  consChunk 288 0x80000000000011ec053899048000000000004775ce95879e800000000000ac16f870cc6e <|
  consChunk 288 0x8000000000001636058b7dd08000000000001cd11b285f3a8000000000003e595aba2274 <|
  consChunk 288 0x8000000000000549e5222ee780000000000008e170361a75800000000000041ec38485ba <|
  consChunk 288 0x80000000000005c3eb42c7c58000000000000024828f98908000000000000a0c348a06b2 <|
  consChunk 288 0x8000000000000371cbac8aec80000000000002d704ddca7980000000000000e2d8ca6ad3 <|
  consChunk 288 0x80000000000000104636685c80000000000002e965eadc2a8000000000000032ae8aa5cc <|
  consChunk 288 0x80000000000000000c7c14d580000000000000009d236ece80000000000001ee19bbce0f <|
  0x8000000000004f3973f12be38000000000000b32cd35523f8000000000000000283c34d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6460` pass. -/
theorem node6460_first : firstCheck 6460 node6460 = true := by
  cega

/-- The fields `13` to `24` of the node `6460` pass. -/
theorem node6460_second : fieldsCheck 13 12 6460 node6460 = true := by
  cega

/-- The stored value of the node `6461`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6461 : ℕ :=
  consChunk 288 0x7ffffffffffffffd72cfb6527ffffffffffffffb3cb25aed8000000000000000c431d63f <|
  consChunk 288 0x7ffffffffffffffe9f8bd67c800000000000000179418a8880000000000000022552ac5c <|
  consChunk 288 0x8000000000000000d4559d777fffffffffffffff91308d188000000000000000def3ff21 <|
  consChunk 288 0x7fffffffffffffffcb5faaf780000000000000007fb0ff317fffffffffffffff731c4025 <|
  consChunk 288 0x800000000000000055b0fe9280000000000000003d021e757fffffffffffffffb1b66901 <|
  consChunk 288 0x800000000000000018bc0fb17fffffffffffffffc0fd50427ffffffffffffffff579354c <|
  consChunk 288 0x80000000000000000c297ae27fffffffffffffffce13472980000000000000002d05b51d <|
  consChunk 288 0x8000000000000000254db98880000000000000000683018680000000000000002cf67f41 <|
  consChunk 288 0x800000000008e8a33b98b4e780000000000077e64cf2c3777ffffffffffffffffeb7aeca <|
  consChunk 288 0x800000000000cf30e37e4df8800000000001b0f16252d9928000000000024a4b248ae8fd <|
  consChunk 288 0x8000000000001230d1736740800000000000487a00f2de62800000000000ae9f3305aeae <|
  consChunk 288 0x80000000000016853239508e8000000000001d367724b7208000000000003f3c9607474e <|
  consChunk 288 0x800000000000055fa21d05f980000000000008ff6681e08a800000000000042c96392bc1 <|
  consChunk 288 0x80000000000005d914d99c83800000000000002566a0adaa8000000000000a2fb2873822 <|
  consChunk 288 0x800000000000037dabff5c7680000000000002e2aeba0c0580000000000000e5323be72c <|
  consChunk 288 0x8000000000000010b6c964bc80000000000002f422036e438000000000000033d0ea8fd5 <|
  consChunk 288 0x80000000000000000cb092ed8000000000000000a70a564980000000000001f58bc422a4 <|
  0x8000000000004f8aa175afe88000000000000b49ca123cab8000000000000000283dcf35

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6461` pass. -/
theorem node6461_first : firstCheck 6461 node6461 = true := by
  cega

/-- The fields `13` to `24` of the node `6461` pass. -/
theorem node6461_second : fieldsCheck 13 12 6461 node6461 = true := by
  cega

/-- The stored value of the node `6462`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6462 : ℕ :=
  consChunk 288 0x7ffffffffffffffd689d636d7ffffffffffffffb297c4a7f8000000000000000c780e520 <|
  consChunk 288 0x7ffffffffffffffe9a16027280000000000000017f15cfb480000000000000022de57870 <|
  consChunk 288 0x8000000000000000d794ed0c7fffffffffffffff8f731f7d8000000000000000e257db1c <|
  consChunk 288 0x7fffffffffffffffca97513d800000000000000081a1460f7fffffffffffffff70fe1df0 <|
  consChunk 288 0x800000000000000056fdc79380000000000000003dfc049a7fffffffffffffffb08f17c5 <|
  consChunk 288 0x80000000000000001911590a7fffffffffffffffc006ce7c7ffffffffffffffff5460949 <|
  consChunk 288 0x80000000000000000c6386127fffffffffffffffcd52cf3480000000000000002dbda995 <|
  consChunk 288 0x800000000000000025e34dc2800000000000000006a5160880000000000000002da64cf1 <|
  consChunk 288 0x8000000000090bfc51dd6b0980000000000079f3d0bce7827ffffffffffffffffeac832e <|
  consChunk 288 0x800000000000d24c703172ae800000000001b786e6a07adf8000000000025340f1bf62c1 <|
  consChunk 288 0x8000000000001277caa47d7c800000000000498880501a25800000000000b13c3ad7637f <|
  consChunk 288 0x80000000000016d7f772e8488000000000001da0c14923238000000000004028db800a1d <|
  consChunk 288 0x8000000000000575a4919bc1800000000000091f1ff052d6800000000000043b48033190 <|
  consChunk 288 0x80000000000005ef0c57acc480000000000000263db83db88000000000000a54e9537232 <|
  consChunk 288 0x800000000000038a34ffadcf80000000000002ee7d1bc88880000000000000e7da69e554 <|
  consChunk 288 0x80000000000000111f68be1c80000000000002ff42df74b78000000000000034e665f5a6 <|
  consChunk 288 0x80000000000000000ce5dc218000000000000000afed812b80000000000001fd316d9bcb <|
  0x8000000000004fdbe864fe878000000000000b60e55a30e38000000000000000283f89ef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6462` pass. -/
theorem node6462_first : firstCheck 6462 node6462 = true := by
  cega

/-- The fields `13` to `24` of the node `6462` pass. -/
theorem node6462_second : fieldsCheck 13 12 6462 node6462 = true := by
  cega

/-- The stored value of the node `6463`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6463 : ℕ :=
  consChunk 288 0x7ffffffffffffffd5e29da877ffffffffffffffb15e33d968000000000000000caf833b7 <|
  consChunk 288 0x7ffffffffffffffe9475fc1c80000000000000018516b210800000000000000236b0ebd7 <|
  consChunk 288 0x8000000000000000daf294977fffffffffffffff8da843118000000000000000e5db9e7c <|
  consChunk 288 0x7fffffffffffffffc9c3d77e800000000000000083a5ca607fffffffffffffff6ec80aae <|
  consChunk 288 0x80000000000000005858f18680000000000000003ef9110d7fffffffffffffffaf5868b1 <|
  consChunk 288 0x8000000000000000196f0ae97fffffffffffffffbf078b6f7ffffffffffffffff5168642 <|
  consChunk 288 0x80000000000000000c9a8dc47fffffffffffffffcc88ff3780000000000000002e77e226 <|
  consChunk 288 0x8000000000000000267cbc9c800000000000000006c3c10d80000000000000002e5c21fb <|
  consChunk 288 0x8000000000093036c64130d38000000000007c2070a82d537ffffffffffffffffea461d1 <|
  consChunk 288 0x800000000000d58b6b268751800000000001be59e0eed91c8000000000025c87fda74824 <|
  consChunk 288 0x80000000000012c1e84fe83f8000000000004aa6ce306ab2800000000000b3f7b8209dd0 <|
  consChunk 288 0x80000000000017305ec791248000000000001e12d9fa2e9d8000000000004122fa6ec73e <|
  consChunk 288 0x800000000000058be536aba98000000000000941b66ad2a9800000000000044b636d97fd <|
  consChunk 288 0x80000000000006063cd156388000000000000026f91912c18000000000000a7cd7b6c9e6 <|
  consChunk 288 0x8000000000000397cc3b6d5d80000000000002fa6b9e626f80000000000000eb09bfa863 <|
  consChunk 288 0x8000000000000011773fa1a9800000000000030afc169f458000000000000035e01eed7e <|
  consChunk 288 0x80000000000000000d1bf3568000000000000000b62cb7c180000000000002051eebaa3c <|
  0x800000000000502d7c07770c8000000000000b782e26e63480000000000000002841300f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6463` pass. -/
theorem node6463_first : firstCheck 6463 node6463 = true := by
  cega

/-- The fields `13` to `24` of the node `6463` pass. -/
theorem node6463_second : fieldsCheck 13 12 6463 node6463 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
