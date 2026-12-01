/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0177
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1512` to `1519` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1512` to `1519`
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

* `node1512` to `node1519`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1512_first`, `_second` to `node1519_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1512`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1512 : ℕ :=
  consChunk 288 0x800000000000000038900c22800000000000000136e24bba7ffffffffffffffeeb182ea7 <|
  consChunk 288 0x80000000000000002e13e4d07fffffffffffffffc119da547fffffffffffffffa950be5b <|
  consChunk 288 0x7fffffffffffffffe55f63c0800000000000000018df84a17fffffffffffffffdbd088f9 <|
  consChunk 288 0x80000000000000000cb1f6c57ffffffffffffffff276b9388000000000000000197abd3e <|
  consChunk 288 0x7ffffffffffffffff5a293f57ffffffffffffffff628f3fa80000000000000000c9417c5 <|
  consChunk 288 0x7ffffffffffffffffce8f97f80000000000000000b9b7d2f7ffffffffffffffffff5d528 <|
  consChunk 288 0x7ffffffffffffffffe895b48800000000000000006f76d617ffffffffffffffffa007227 <|
  consChunk 288 0x7ffffffffffffffffad7cb077ffffffffffffffffe7472527ffffffffffffffff8a37637 <|
  consChunk 288 0x8000000000000000347b90188000000000000000313084d07fffffffffffffffffcc347a <|
  consChunk 288 0x80000000000000001ab9f47d800000000000000021cf091580000000000000002ebbb24d <|
  consChunk 288 0x800000000000000001a2dc2680000000000000000febb7978000000000000000156a5859 <|
  consChunk 288 0x8000000000000000051779d8800000000000000007f05c9380000000000000000acc3c70 <|
  consChunk 288 0x8000000000000000002cb5f9800000000000000003733b1a800000000000000001ba8491 <|
  consChunk 288 0x800000000000000001540fe2800000000000000000211e5a800000000000000002a796c6 <|
  consChunk 288 0x80000000000000000160029f8000000000000000003e1a95800000000000000000e85a96 <|
  consChunk 288 0x800000000000000000257698800000000000000000db6ae580000000000000000010a0ec <|
  consChunk 288 0x8000000000000000202a703c8000000000000000000c5b7a80000000000000000081b61b <|
  0x8000000000000211908620a080000000000001b468214a538000000000000001a70f30a0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1512` pass. -/
theorem node1512_first : firstCheck 1512 node1512 = true := by
  cega

/-- The fields `13` to `24` of the node `1512` pass. -/
theorem node1512_second : fieldsCheck 13 12 1512 node1512 = true := by
  cega

/-- The stored value of the node `1513`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1513 : ℕ :=
  consChunk 288 0x800000000000000038217a49800000000000000132965e777ffffffffffffffeeee74b43 <|
  consChunk 288 0x80000000000000002db775d77fffffffffffffffc1b2fb357fffffffffffffffaa3f83b6 <|
  consChunk 288 0x7fffffffffffffffe57e996480000000000000001899e27b7fffffffffffffffdc1027c3 <|
  consChunk 288 0x80000000000000000ca0d5f27ffffffffffffffff277a7158000000000000000195787d0 <|
  consChunk 288 0x7ffffffffffffffff5a52a9c7ffffffffffffffff651198980000000000000000c8f648d <|
  consChunk 288 0x7ffffffffffffffffcd8702680000000000000000b82ef987fffffffffffffffffe4abfb <|
  consChunk 288 0x7ffffffffffffffffe9e5d72800000000000000006f62b017ffffffffffffffffa195352 <|
  consChunk 288 0x7ffffffffffffffffae548e47ffffffffffffffffe89e5227ffffffffffffffff8b22cb9 <|
  consChunk 288 0x80000000000000006e048839800000000000000065c7663f7fffffffffffffffffc05859 <|
  consChunk 288 0x800000000000000039d1cda9800000000000000048caf1f58000000000000000630a3e35 <|
  consChunk 288 0x800000000000000003e99d59800000000000000022b88c0580000000000000002f27d142 <|
  consChunk 288 0x80000000000000000c18d8e48000000000000000132c3a4380000000000000001a17b709 <|
  consChunk 288 0x800000000000000000511dfa8000000000000000086172c980000000000000000461dd43 <|
  consChunk 288 0x800000000000000002e6b3f280000000000000000099b73b8000000000000000065cb5e0 <|
  consChunk 288 0x800000000000000003258f708000000000000000007011c58000000000000000029a7fb0 <|
  consChunk 288 0x80000000000000000082f005800000000000000001c86f2880000000000000000067e86c <|
  consChunk 288 0x80000000000000001fad01678000000000000000004a6895800000000000000000f4ff9c <|
  0x80000000000002103482422480000000000001b1139e2ab18000000000000001a70d77cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1513` pass. -/
theorem node1513_first : firstCheck 1513 node1513 = true := by
  cega

/-- The fields `13` to `24` of the node `1513` pass. -/
theorem node1513_second : fieldsCheck 13 12 1513 node1513 = true := by
  cega

/-- The stored value of the node `1514`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1514 : ℕ :=
  consChunk 288 0x8000000000000000379cc74080000000000000012e4278307ffffffffffffffef2bee676 <|
  consChunk 288 0x80000000000000002d498f8b7fffffffffffffffc25dbe8c7fffffffffffffffab40190b <|
  consChunk 288 0x7fffffffffffffffe5ad1ab58000000000000000184f65447fffffffffffffffdc5f8ae9 <|
  consChunk 288 0x80000000000000000c88e3a77ffffffffffffffff283cd5d8000000000000000192700c3 <|
  consChunk 288 0x7ffffffffffffffff5afe6be7ffffffffffffffff678417480000000000000000c813444 <|
  consChunk 288 0x7ffffffffffffffffcce587780000000000000000b66448e7fffffffffffffffffd793cb <|
  consChunk 288 0x7ffffffffffffffffeafb28c800000000000000006ef59147ffffffffffffffffa317e51 <|
  consChunk 288 0x7ffffffffffffffffaf3f92f7ffffffffffffffffe9ba9be7ffffffffffffffff8c3af19 <|
  consChunk 288 0x800000000000000099e4988880000000000000008c5a5beb7fffffffffffffffffb76a3e <|
  consChunk 288 0x800000000000000055e74947800000000000000069f2a3c980000000000000008ca72bb1 <|
  consChunk 288 0x8000000000000000064f1176800000000000000035f69008800000000000000047f5ca4e <|
  consChunk 288 0x80000000000000001472e15b80000000000000002015f2ee80000000000000002ad4a2fb <|
  consChunk 288 0x80000000000000000059992e80000000000000000e76b4d7800000000000000007a67c2f <|
  consChunk 288 0x800000000000000004522c828000000000000000017a8f3d80000000000000000ace4a77 <|
  consChunk 288 0x8000000000000000053cc7588000000000000000007a4378800000000000000005116b38 <|
  consChunk 288 0x800000000000000001343a9680000000000000000277d68f800000000000000001159d87 <|
  consChunk 288 0x80000000000000001f31647f800000000000000000c16ffe800000000000000001285216 <|
  0x800000000000020ce95a3bc280000000000001adb57bf7358000000000000001a71b0bef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1514` pass. -/
theorem node1514_first : firstCheck 1514 node1514 = true := by
  cega

/-- The fields `13` to `24` of the node `1514` pass. -/
theorem node1514_second : fieldsCheck 13 12 1514 node1514 = true := by
  cega

/-- The stored value of the node `1515`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1515 : ℕ :=
  consChunk 288 0x800000000000000036eff43a800000000000000129d3ec707ffffffffffffffef6b04c91 <|
  consChunk 288 0x80000000000000002cbbee727fffffffffffffffc32938e67fffffffffffffffac62cade <|
  consChunk 288 0x7fffffffffffffffe5f6c1eb800000000000000017fb8d7a7fffffffffffffffdccb5a76 <|
  consChunk 288 0x80000000000000000c64daec7ffffffffffffffff2a39eb1800000000000000018deac77 <|
  consChunk 288 0x7ffffffffffffffff5c8f3127ffffffffffffffff69e25c580000000000000000c624997 <|
  consChunk 288 0x7ffffffffffffffffccf599f80000000000000000b42192e7fffffffffffffffffd159f0 <|
  consChunk 288 0x7ffffffffffffffffebae0dd800000000000000006debd777ffffffffffffffffa48b866 <|
  consChunk 288 0x7ffffffffffffffffb04f3a57ffffffffffffffffea7405e7ffffffffffffffff8da480d <|
  consChunk 288 0x800000000000000094072ef580000000000000008533fa8a7fffffffffffffffffb37890 <|
  consChunk 288 0x800000000000000057e12f5580000000000000006a00a0a680000000000000008959d039 <|
  consChunk 288 0x800000000000000006d9f224800000000000000039d2d06580000000000000004b6d01b8 <|
  consChunk 288 0x8000000000000000174687c38000000000000000240cd7c280000000000000002f3b65fe <|
  consChunk 288 0x8000000000000000003f4d27800000000000000010b1a9f3800000000000000008d7beeb <|
  consChunk 288 0x8000000000000000046b7bb18000000000000000020a7c5d80000000000000000c545467 <|
  consChunk 288 0x800000000000000005ed6ca4800000000000000000546c3f80000000000000000645b268 <|
  consChunk 288 0x800000000000000001a781c78000000000000000025968588000000000000000018ab011 <|
  consChunk 288 0x80000000000000001eb792d58000000000000000010f5393800000000000000000f196a5 <|
  0x80000000000002358e29c8a380000000000001aa52236ec08000000000000001a733e00a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1515` pass. -/
theorem node1515_first : firstCheck 1515 node1515 = true := by
  cega

/-- The fields `13` to `24` of the node `1515` pass. -/
theorem node1515_second : fieldsCheck 13 12 1515 node1515 = true := by
  cega

/-- The stored value of the node `1516`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1516 : ℕ :=
  consChunk 288 0x80000000000000003612a3a280000000000000012541d9f77ffffffffffffffefac39c6f <|
  consChunk 288 0x80000000000000002c07f0b57fffffffffffffffc41c6f887fffffffffffffffadaf3adc <|
  consChunk 288 0x7fffffffffffffffe6610a8c8000000000000000179c3f9b7fffffffffffffffdd5978a5 <|
  consChunk 288 0x80000000000000000c324f517ffffffffffffffff2db02a880000000000000001879abe7 <|
  consChunk 288 0x7ffffffffffffffff5f32a457ffffffffffffffff6c2a92580000000000000000c2f47e6 <|
  consChunk 288 0x7ffffffffffffffffcdd991680000000000000000b14dab87fffffffffffffffffd344b0 <|
  consChunk 288 0x7ffffffffffffffffebec829800000000000000006c2619d7ffffffffffffffffa5ee944 <|
  consChunk 288 0x7ffffffffffffffffb18bd217ffffffffffffffffeab841e7ffffffffffffffff8f7090d <|
  consChunk 288 0x800000000000000060f48f44800000000000000055f336b67fffffffffffffffffb5752a <|
  consChunk 288 0x80000000000000003dec2c26800000000000000048b28f1a80000000000000005b9431c6 <|
  consChunk 288 0x80000000000000000515d05280000000000000002afab61580000000000000003687fb35 <|
  consChunk 288 0x80000000000000001233ab5e80000000000000001bbc91098000000000000000239a1dd6 <|
  consChunk 288 0x80000000000000000017d18180000000000000000d33b851800000000000000006f69cce <|
  consChunk 288 0x8000000000000000031b6f03800000000000000001d28851800000000000000009a75898 <|
  consChunk 288 0x800000000000000004a285c08000000000000000001d89488000000000000000053724b1 <|
  consChunk 288 0x8000000000000000017d595e80000000000000000184f483800000000000000001667a19 <|
  consChunk 288 0x80000000000000001e3f85dc800000000000000000f3c7888000000000000000007d258f <|
  0x80000000000002258656a3f380000000000001a6faf7b5d78000000000000001a746c7c6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1516` pass. -/
theorem node1516_first : firstCheck 1516 node1516 = true := by
  cega

/-- The fields `13` to `24` of the node `1516` pass. -/
theorem node1516_second : fieldsCheck 13 12 1516 node1516 = true := by
  cega

/-- The stored value of the node `1517`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1517 : ℕ :=
  consChunk 288 0x80000000000000003507c2058000000000000001208ee4497ffffffffffffffefef63432 <|
  consChunk 288 0x80000000000000002b2fe6f07fffffffffffffffc534f4707fffffffffffffffaf22dd4a <|
  consChunk 288 0x7fffffffffffffffe6e9fac0800000000000000017322ed67fffffffffffffffde07d6d9 <|
  consChunk 288 0x80000000000000000bf228077ffffffffffffffff3288f1e800000000000000017f9b472 <|
  consChunk 288 0x7ffffffffffffffff62d85b27ffffffffffffffff6e5dd0880000000000000000be95e74 <|
  consChunk 288 0x7ffffffffffffffffcf84d3780000000000000000adf166d7fffffffffffffffffdcd261 <|
  consChunk 288 0x7ffffffffffffffffebbdb118000000000000000069af6877ffffffffffffffffa742011 <|
  consChunk 288 0x7ffffffffffffffffb2f2d337ffffffffffffffffea8e5597ffffffffffffffff919940c <|
  consChunk 288 0x80000000000000002a3353bd8000000000000000250500c87fffffffffffffffffbd0535 <|
  consChunk 288 0x80000000000000001d0bc4a480000000000000002112fda180000000000000002889691b <|
  consChunk 288 0x80000000000000000273ac9a80000000000000001562adef80000000000000001a2cf1a5 <|
  consChunk 288 0x80000000000000000950ee5780000000000000000ddf818880000000000000001164fdd7 <|
  consChunk 288 0x800000000000000000037a1b800000000000000006cd320780000000000000000388990b <|
  consChunk 288 0x800000000000000001727ee3800000000000000000ffeabb800000000000000004efa262 <|
  consChunk 288 0x80000000000000000265ea538000000000000000000271af800000000000000002c038c8 <|
  consChunk 288 0x800000000000000000d75b2c800000000000000000a7318d800000000000000000c650d2 <|
  consChunk 288 0x80000000000000001dc9371d800000000000000000854117800000000000000000298fd8 <|
  0x8000000000000204d02d197980000000000001a3cba6a8398000000000000001a737a704

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1517` pass. -/
theorem node1517_first : firstCheck 1517 node1517 = true := by
  cega

/-- The fields `13` to `24` of the node `1517` pass. -/
theorem node1517_second : fieldsCheck 13 12 1517 node1517 = true := by
  cega

/-- The stored value of the node `1518`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1518 : ℕ :=
  consChunk 288 0x800000000000000033dcb74680000000000000011bc868ab7fffffffffffffff033b7783 <|
  consChunk 288 0x80000000000000002a3e70647fffffffffffffffc66793257fffffffffffffffb0b1b00f <|
  consChunk 288 0x7fffffffffffffffe788ade7800000000000000016c0aaaa7fffffffffffffffdecd06f7 <|
  consChunk 288 0x80000000000000000ba860cc7ffffffffffffffff385eb2d80000000000000001766975e <|
  consChunk 288 0x7ffffffffffffffff67365477ffffffffffffffff707fda480000000000000000b95f52a <|
  consChunk 288 0x7ffffffffffffffffd1bf40d80000000000000000aa3527b7fffffffffffffffffebdc23 <|
  consChunk 288 0x7ffffffffffffffffeb4006d8000000000000000066ba4347ffffffffffffffffa888fc8 <|
  consChunk 288 0x7ffffffffffffffffb47799e7ffffffffffffffffea14b7d7ffffffffffffffff9403589 <|
  consChunk 288 0x80000000000000001c4c774180000000000000001a31eaa87fffffffffffffffffc899b2 <|
  consChunk 288 0x80000000000000000feaf50e80000000000000001358ae31800000000000000019bc336b <|
  consChunk 288 0x8000000000000000011b646580000000000000000a81bd4d80000000000000000d5c03ee <|
  consChunk 288 0x800000000000000003d3e07c800000000000000005bd113e80000000000000000777917a <|
  consChunk 288 0x80000000000000000012de01800000000000000002b03c1980000000000000000158d13a <|
  consChunk 288 0x800000000000000000c9e3d28000000000000000003edd95800000000000000002019261 <|
  consChunk 288 0x8000000000000000010711bb800000000000000000192455800000000000000000e31563 <|
  consChunk 288 0x8000000000000000003c9ea780000000000000000074674c8000000000000000002d5abf <|
  consChunk 288 0x80000000000000001d54a03b8000000000000000001e72758000000000000000003a50a6 <|
  0x8000000000000205c626477f80000000000001a0a6c978278000000000000001a72389d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1518` pass. -/
theorem node1518_first : firstCheck 1518 node1518 = true := by
  cega

/-- The fields `13` to `24` of the node `1518` pass. -/
theorem node1518_second : fieldsCheck 13 12 1518 node1518 = true := by
  cega

/-- The stored value of the node `1519`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1519 : ℕ :=
  consChunk 288 0x800000000000000032a656128000000000000001170363ea7fffffffffffffff077fbbaa <|
  consChunk 288 0x800000000000000029440d417fffffffffffffffc7a2e13d7fffffffffffffffb248fb4d <|
  consChunk 288 0x7fffffffffffffffe82f5c7d8000000000000000164cdc937fffffffffffffffdf9a6321 <|
  consChunk 288 0x80000000000000000b5b21267ffffffffffffffff3e941f3800000000000000016cc78b2 <|
  consChunk 288 0x7ffffffffffffffff6bd9dbd7ffffffffffffffff72964b180000000000000000b3d70a8 <|
  consChunk 288 0x7ffffffffffffffffd43200180000000000000000a657a3f7ffffffffffffffffffd134a <|
  consChunk 288 0x7ffffffffffffffffeaa24898000000000000000063951317ffffffffffffffffa9c83eb <|
  consChunk 288 0x7ffffffffffffffffb6064b67ffffffffffffffffe97a61a7ffffffffffffffff968482a <|
  consChunk 288 0x8000000000000000424bf57f80000000000000003e053b147fffffffffffffffffd5ca63 <|
  consChunk 288 0x80000000000000002102ba3c80000000000000002a7ee3a980000000000000003af956e2 <|
  consChunk 288 0x8000000000000000022643c480000000000000001303ea5080000000000000001a56201b <|
  consChunk 288 0x80000000000000000627b542800000000000000009e89ee680000000000000000de1eda4 <|
  consChunk 288 0x8000000000000000003947d38000000000000000042de2538000000000000000022cfbc1 <|
  consChunk 288 0x800000000000000001a8a0e08000000000000000002cf639800000000000000003399f51 <|
  consChunk 288 0x8000000000000000019f4bfa8000000000000000004ed410800000000000000001234b98 <|
  consChunk 288 0x8000000000000000002abee280000000000000000114b8e080000000000000000018a3dd <|
  consChunk 288 0x80000000000000001ce1baef800000000000000000139fbb800000000000000000a0b173 <|
  0x800000000000020655f4d2e8800000000000019d80c102388000000000000001a7162d35

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1519` pass. -/
theorem node1519_first : firstCheck 1519 node1519 = true := by
  cega

/-- The fields `13` to `24` of the node `1519` pass. -/
theorem node1519_second : fieldsCheck 13 12 1519 node1519 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
