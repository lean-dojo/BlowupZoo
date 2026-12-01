/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0197
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1672` to `1679` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1672` to `1679`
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

* `node1672` to `node1679`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1672_first`, `_second` to `node1679_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1672`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1672 : ℕ :=
  consChunk 288 0x800000000000000003bfb37f8000000000000000148d235c7fffffffffffffffedb179e8 <|
  consChunk 288 0x8000000000000000030f72777ffffffffffffffffbd40c857ffffffffffffffffa42bb56 <|
  consChunk 288 0x7ffffffffffffffffe3bb3ba800000000000000001a4fba57ffffffffffffffffd97284f <|
  consChunk 288 0x800000000000000000d80efd7fffffffffffffffff1831b5800000000000000001b199dc <|
  consChunk 288 0x7fffffffffffffffff4eb0867fffffffffffffffff59c862800000000000000000d720ed <|
  consChunk 288 0x7fffffffffffffffffca7242800000000000000000c51a697ffffffffffffffffffe8839 <|
  consChunk 288 0x7fffffffffffffffffe7efaf800000000000000000777e3f7fffffffffffffffff9aac58 <|
  consChunk 288 0x7fffffffffffffffffa884bc7fffffffffffffffffe6ec1f7fffffffffffffffff832418 <|
  consChunk 288 0x80000000000000001bf9e29b80000000000000001a99e15e7ffffffffffffffffffc34ae <|
  consChunk 288 0x80000000000000000eb4992180000000000000001238355a8000000000000000190a14dc <|
  consChunk 288 0x800000000000000000dfa52d8000000000000000092b360480000000000000000be46cf8 <|
  consChunk 288 0x800000000000000002f4c95c8000000000000000047160ab800000000000000005da9c87 <|
  consChunk 288 0x800000000000000000176e7b800000000000000002029351800000000000000000f94ed8 <|
  consChunk 288 0x800000000000000000b943ce80000000000000000016451d80000000000000000188b1aa <|
  consChunk 288 0x800000000000000000d0cbde800000000000000000206a6080000000000000000088d823 <|
  consChunk 288 0x8000000000000000001bd5df8000000000000000007524738000000000000000000c3629 <|
  consChunk 288 0x8000000000000000022016cb8000000000000000000800a7800000000000000000452288 <|
  0x80000000000001f89a92eff9800000000000007132a47b3d8000000000000001a44d08db

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1672` pass. -/
theorem node1672_first : firstCheck 1672 node1672 = true := by
  cega

/-- The fields `13` to `24` of the node `1672` pass. -/
theorem node1672_second : fieldsCheck 13 12 1672 node1672 = true := by
  cega

/-- The stored value of the node `1673`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1673 : ℕ :=
  consChunk 288 0x800000000000000003c9a279800000000000000014446c277fffffffffffffffedf106fe <|
  consChunk 288 0x80000000000000000316e2e27ffffffffffffffffbd0d9de7ffffffffffffffffa4574de <|
  consChunk 288 0x7ffffffffffffffffe31a7c0800000000000000001a3eaf47ffffffffffffffffd8f0777 <|
  consChunk 288 0x800000000000000000dc45c77fffffffffffffffff0f44c1800000000000000001b9d275 <|
  consChunk 288 0x7fffffffffffffffff4855597fffffffffffffffff5d729f800000000000000000de72aa <|
  consChunk 288 0x7fffffffffffffffffc4154c800000000000000000c6a6a67ffffffffffffffffffa1425 <|
  consChunk 288 0x7fffffffffffffffffec5bef8000000000000000007be3447fffffffffffffffff9d0149 <|
  consChunk 288 0x7fffffffffffffffffa87bc87fffffffffffffffffeb65b27fffffffffffffffff81f01f <|
  consChunk 288 0x800000000000000056936f3d80000000000000005031b5527ffffffffffffffffff903ae <|
  consChunk 288 0x80000000000000002e3ca4d0800000000000000039d386f080000000000000004e3fea3b <|
  consChunk 288 0x8000000000000000032b3c5180000000000000001c2b4716800000000000000025f42627 <|
  consChunk 288 0x800000000000000009fdf61d80000000000000000fbf337780000000000000001542aadd <|
  consChunk 288 0x8000000000000000003d1a78800000000000000006f58988800000000000000003a2a9c9 <|
  consChunk 288 0x8000000000000000025165608000000000000000008c72fb800000000000000005421ad7 <|
  consChunk 288 0x800000000000000002990d958000000000000000005433bc8000000000000000023925e3 <|
  consChunk 288 0x80000000000000000077846c8000000000000000016677f8800000000000000000615057 <|
  consChunk 288 0x800000000000000002158f63800000000000000000448ef9800000000000000000bbd958 <|
  0x80000000000001f7b63f001880000000000000701ff108558000000000000001a4353463

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1673` pass. -/
theorem node1673_first : firstCheck 1673 node1673 = true := by
  cega

/-- The fields `13` to `24` of the node `1673` pass. -/
theorem node1673_second : fieldsCheck 13 12 1673 node1673 = true := by
  cega

/-- The stored value of the node `1674`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1674 : ℕ :=
  consChunk 288 0x800000000000000003cca745800000000000000013f61cda7fffffffffffffffee35edf0 <|
  consChunk 288 0x80000000000000000318dc297ffffffffffffffffbd3583d7ffffffffffffffffa4e3164 <|
  consChunk 288 0x7ffffffffffffffffe2c3c59800000000000000001a1339f7ffffffffffffffffd8bc60e <|
  consChunk 288 0x800000000000000000de6b027fffffffffffffffff09ab04800000000000000001bdfae5 <|
  consChunk 288 0x7fffffffffffffffff4466507fffffffffffffffff60f16f800000000000000000e2eedd <|
  consChunk 288 0x7fffffffffffffffffbf94af800000000000000000c6e76d7ffffffffffffffffff6c57c <|
  consChunk 288 0x7fffffffffffffffffefc3468000000000000000007ea0267fffffffffffffffff9f3502 <|
  consChunk 288 0x7fffffffffffffffffa8daa17fffffffffffffffffeed9487fffffffffffffffff819c28 <|
  consChunk 288 0x8000000000000000907e217e800000000000000083e139b67ffffffffffffffffff6a6c7 <|
  consChunk 288 0x80000000000000005097439e8000000000000000637ae3db80000000000000008417d7b0 <|
  consChunk 288 0x800000000000000005ed2fe98000000000000000328630478000000000000000437eb848 <|
  consChunk 288 0x800000000000000013269d0580000000000000001e1d6fea8000000000000000283ae653 <|
  consChunk 288 0x800000000000000000541ea180000000000000000d8e1d118000000000000000072e9d6d <|
  consChunk 288 0x8000000000000000040e1bde80000000000000000163309080000000000000000a1fd3a3 <|
  consChunk 288 0x800000000000000004e66f3f80000000000000000072cebe800000000000000004c127ef <|
  consChunk 288 0x80000000000000000120039380000000000000000250f9748000000000000000010471cc <|
  consChunk 288 0x8000000000000000020b35ec800000000000000000b54bf38000000000000000011611ac <|
  0x80000000000002066aba9aec800000000000006efe91f0938000000000000001a45c4562

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1674` pass. -/
theorem node1674_first : firstCheck 1674 node1674 = true := by
  cega

/-- The fields `13` to `24` of the node `1674` pass. -/
theorem node1674_second : fieldsCheck 13 12 1674 node1674 = true := by
  cega

/-- The stored value of the node `1675`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1675 : ℕ :=
  consChunk 288 0x800000000000000003c44c6d8000000000000000139d9f547fffffffffffffffee8471ab <|
  consChunk 288 0x80000000000000000311d5e27ffffffffffffffffbdf43237ffffffffffffffffa60f87b <|
  consChunk 288 0x7ffffffffffffffffe2e619d8000000000000000019bb9197ffffffffffffffffd908679 <|
  consChunk 288 0x800000000000000000dd2f927fffffffffffffffff097c3e800000000000000001bb7a45 <|
  consChunk 288 0x7fffffffffffffffff446a927fffffffffffffffff64334d800000000000000000e2ca4c <|
  consChunk 288 0x7fffffffffffffffffbe1801800000000000000000c506217ffffffffffffffffff54ea6 <|
  consChunk 288 0x7ffffffffffffffffff188208000000000000000007ea8cd7fffffffffffffffffa13908 <|
  consChunk 288 0x7fffffffffffffffffa9e6b97ffffffffffffffffff0a7fc7fffffffffffffffff82b946 <|
  consChunk 288 0x80000000000000009a1f222c80000000000000008b3000bc7ffffffffffffffffff5a06f <|
  consChunk 288 0x80000000000000005988660e80000000000000006cefd2d580000000000000008e4fd23e <|
  consChunk 288 0x800000000000000006dfedca800000000000000039ddfb9e80000000000000004c3bc7f2 <|
  consChunk 288 0x800000000000000016e68ce1800000000000000023b98bf480000000000000002f2564a0 <|
  consChunk 288 0x80000000000000000049a8b88000000000000000105f6202800000000000000008b1d720 <|
  consChunk 288 0x80000000000000000481cc38800000000000000001e9736d80000000000000000c214618 <|
  consChunk 288 0x800000000000000005d47a6680000000000000000063313e8000000000000000060b3c5b <|
  consChunk 288 0x8000000000000000018a9ba780000000000000000273f1158000000000000000016f0f51 <|
  consChunk 288 0x8000000000000000020109b9800000000000000000fd26ee80000000000000000109d734 <|
  0x800000000000022234d3e771800000000000006dd1e7b5798000000000000001a4b740d0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1675` pass. -/
theorem node1675_first : firstCheck 1675 node1675 = true := by
  cega

/-- The fields `13` to `24` of the node `1675` pass. -/
theorem node1675_second : fieldsCheck 13 12 1675 node1675 = true := by
  cega

/-- The stored value of the node `1676`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1676 : ℕ :=
  consChunk 288 0x800000000000000003aeba5d80000000000000001339075d7fffffffffffffffeede56b6 <|
  consChunk 288 0x800000000000000003005a0c7ffffffffffffffffbf625f37ffffffffffffffffa7f76a4 <|
  consChunk 288 0x7ffffffffffffffffe394d928000000000000000019305147ffffffffffffffffd9e94a5 <|
  consChunk 288 0x800000000000000000d809f57fffffffffffffffff0f9554800000000000000001b13d8f <|
  consChunk 288 0x7fffffffffffffffff4903887fffffffffffffffff673140800000000000000000dd4705 <|
  consChunk 288 0x7fffffffffffffffffc01903800000000000000000c0aa177ffffffffffffffffff5f868 <|
  consChunk 288 0x7ffffffffffffffffff16a288000000000000000007b8e5c7fffffffffffffffffa307a8 <|
  consChunk 288 0x7fffffffffffffffffabbd167ffffffffffffffffff090a97fffffffffffffffff858391 <|
  consChunk 288 0x80000000000000006b62c6dd80000000000000005ff87c387ffffffffffffffffff62653 <|
  consChunk 288 0x80000000000000004195500380000000000000004e4ac14680000000000000006459a506 <|
  consChunk 288 0x8000000000000000053a446580000000000000002c0efa08800000000000000038dee8d5 <|
  consChunk 288 0x8000000000000000121e926f80000000000000001be966ca800000000000000024443d3c <|
  consChunk 288 0x800000000000000000265c5880000000000000000d1138e2800000000000000006eac56b <|
  consChunk 288 0x8000000000000000034bd656800000000000000001b017548000000000000000099b206d <|
  consChunk 288 0x8000000000000000049cacdf800000000000000000323325800000000000000005058eb0 <|
  consChunk 288 0x8000000000000000015eef54800000000000000001b1f74680000000000000000148f531 <|
  consChunk 288 0x800000000000000001f70a1c800000000000000000e0b268800000000000000000a0f169 <|
  0x8000000000000214fd478159800000000000006ca4f1d05c8000000000000001a51d3ec9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1676` pass. -/
theorem node1676_first : firstCheck 1676 node1676 = true := by
  cega

/-- The fields `13` to `24` of the node `1676` pass. -/
theorem node1676_second : fieldsCheck 13 12 1676 node1676 = true := by
  cega

/-- The stored value of the node `1677`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1677 : ℕ :=
  consChunk 288 0x8000000000000000038d103e800000000000000012c96e927fffffffffffffffef428ed7 <|
  consChunk 288 0x800000000000000002e54b8c7ffffffffffffffffc1711777ffffffffffffffffaa8ac96 <|
  consChunk 288 0x7ffffffffffffffffe4c41bb800000000000000001875dc57ffffffffffffffffdb5276f <|
  consChunk 288 0x800000000000000000cf50257fffffffffffffffff1b6ea98000000000000000019feb82 <|
  consChunk 288 0x7fffffffffffffffff51ce6e7fffffffffffffffff69f030800000000000000000d2d83f <|
  consChunk 288 0x7fffffffffffffffffc54ca8800000000000000000ba094b7ffffffffffffffffff8942e <|
  consChunk 288 0x7fffffffffffffffffef92608000000000000000007594187fffffffffffffffffa4a50f <|
  consChunk 288 0x7fffffffffffffffffae4cd27fffffffffffffffffeebc357fffffffffffffffff89d6d0 <|
  consChunk 288 0x80000000000000002a71078980000000000000002583bf437ffffffffffffffffff8173e <|
  consChunk 288 0x80000000000000001c374afd8000000000000000208817d0800000000000000028739be5 <|
  consChunk 288 0x80000000000000000255a64c80000000000000001445842280000000000000001923050f <|
  consChunk 288 0x800000000000000008ad82a880000000000000000d06be8f80000000000000001078ada0 <|
  consChunk 288 0x8000000000000000000735728000000000000000065096b98000000000000000034b6451 <|
  consChunk 288 0x800000000000000001689fb7800000000000000000e59ffa80000000000000000498bf58 <|
  consChunk 288 0x8000000000000000023abbf680000000000000000007fd248000000000000000028454b7 <|
  consChunk 288 0x800000000000000000bff5c5800000000000000000a96363800000000000000000b1151e <|
  consChunk 288 0x800000000000000001ed366d8000000000000000007730ea80000000000000000030ecbf <|
  0x80000000000001e7307c8ca2800000000000006b966f0a058000000000000001a5161b48

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1677` pass. -/
theorem node1677_first : firstCheck 1677 node1677 = true := by
  cega

/-- The fields `13` to `24` of the node `1677` pass. -/
theorem node1677_second : fieldsCheck 13 12 1677 node1677 = true := by
  cega

/-- The stored value of the node `1678`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1678 : ℕ :=
  consChunk 288 0x8000000000000000036316c280000000000000001252a6ed7fffffffffffffffefad82ef <|
  consChunk 288 0x800000000000000002c3a91f7ffffffffffffffffc3edc577ffffffffffffffffad93442 <|
  consChunk 288 0x7ffffffffffffffffe64be3a80000000000000000179b2ed7ffffffffffffffffdd196c3 <|
  consChunk 288 0x800000000000000000c420917fffffffffffffffff2b407c80000000000000000189b7c8 <|
  consChunk 288 0x7fffffffffffffffff5d7ed37fffffffffffffffff6c7fa9800000000000000000c5035f <|
  consChunk 288 0x7fffffffffffffffffccb72d800000000000000000b1d9dc7ffffffffffffffffffc8877 <|
  consChunk 288 0x7fffffffffffffffffec88388000000000000000006d9d5e7fffffffffffffffffa61e34 <|
  consChunk 288 0x7fffffffffffffffffb15baf7fffffffffffffffffebb2a37fffffffffffffffff8f383d <|
  consChunk 288 0x80000000000000000c5bce0080000000000000000b9309257ffffffffffffffffffb03f5 <|
  consChunk 288 0x800000000000000007e2a87a80000000000000000906bad880000000000000000b8d4591 <|
  consChunk 288 0x800000000000000000922612800000000000000005d62bb7800000000000000006e3b80b <|
  consChunk 288 0x80000000000000000243d26680000000000000000338f7c3800000000000000003f7be96 <|
  consChunk 288 0x80000000000000000005baa38000000000000000019dd75e800000000000000000c97f79 <|
  consChunk 288 0x800000000000000000627a9c8000000000000000002ff3158000000000000000012efdf6 <|
  consChunk 288 0x8000000000000000009e5bd38000000000000000000711e280000000000000000093911c <|
  consChunk 288 0x8000000000000000002f4c6280000000000000000032565d80000000000000000024079a <|
  consChunk 288 0x800000000000000001e38e0480000000000000000017655680000000000000000014f2c9 <|
  0x80000000000001e868ff241f800000000000006a9ce510948000000000000001a4c3f68f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1678` pass. -/
theorem node1678_first : firstCheck 1678 node1678 = true := by
  cega

/-- The fields `13` to `24` of the node `1678` pass. -/
theorem node1678_second : fieldsCheck 13 12 1678 node1678 = true := by
  cega

/-- The stored value of the node `1679`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1679 : ℕ :=
  consChunk 288 0x8000000000000000033660cb800000000000000011da57f77ffffffffffffffff019e7ef <|
  consChunk 288 0x8000000000000000029fdc8f7ffffffffffffffffc68ddc97ffffffffffffffffb0c09a1 <|
  consChunk 288 0x7ffffffffffffffffe7f15448000000000000000016b667a7ffffffffffffffffdeff867 <|
  consChunk 288 0x800000000000000000b8201b7fffffffffffffffff3c6bed80000000000000000171e10a <|
  consChunk 288 0x7fffffffffffffffff6a2b357fffffffffffffffff6ef650800000000000000000b60640 <|
  consChunk 288 0x7fffffffffffffffffd4e618800000000000000000a9280b80000000000000000000f42b <|
  consChunk 288 0x7fffffffffffffffffe9126080000000000000000064f9357fffffffffffffffffa785e8 <|
  consChunk 288 0x7fffffffffffffffffb4938b7fffffffffffffffffe83bcb7fffffffffffffffff94f2d0 <|
  consChunk 288 0x800000000000000029841f2b8000000000000000272449627ffffffffffffffffffe48d7 <|
  consChunk 288 0x80000000000000001502d9d780000000000000001ad2b28380000000000000002511cc11 <|
  consChunk 288 0x80000000000000000161d51380000000000000000c5ed4ed800000000000000010df6702 <|
  consChunk 288 0x80000000000000000411e6fb80000000000000000676abcd800000000000000008f48acb <|
  consChunk 288 0x800000000000000000230b54800000000000000002c7205e8000000000000000016f56e8 <|
  consChunk 288 0x8000000000000000010da4f780000000000000000023a36b800000000000000002216d86 <|
  consChunk 288 0x800000000000000001141c1680000000000000000030022f800000000000000000c7d701 <|
  consChunk 288 0x8000000000000000002289fa800000000000000000ad2ce380000000000000000015533b <|
  consChunk 288 0x800000000000000001da103c800000000000000000100182800000000000000000630cc2 <|
  0x80000000000001e9eb1c84188000000000000069a18788ed8000000000000001a47f9036

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1679` pass. -/
theorem node1679_first : firstCheck 1679 node1679 = true := by
  cega

/-- The fields `13` to `24` of the node `1679` pass. -/
theorem node1679_second : fieldsCheck 13 12 1679 node1679 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
