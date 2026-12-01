/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0199
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1688` to `1695` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1688` to `1695`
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

* `node1688` to `node1695`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1688_first`, `_second` to `node1695_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1688`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1688 : ℕ :=
  consChunk 288 0x800000000000000002ece46e80000000000000000f2675207ffffffffffffffff27f0565 <|
  consChunk 288 0x80000000000000000262684a7ffffffffffffffffccc6ecf7ffffffffffffffffba5659b <|
  consChunk 288 0x7ffffffffffffffffe957fcb8000000000000000013ec5fc7ffffffffffffffffe1b2623 <|
  consChunk 288 0x800000000000000000ac2c317fffffffffffffffff3f43bd8000000000000000015927bc <|
  consChunk 288 0x7fffffffffffffffff6d6e837fffffffffffffffff87ee06800000000000000000b12354 <|
  consChunk 288 0x7fffffffffffffffffcbc5b380000000000000000098f5197ffffffffffffffffff6e792 <|
  consChunk 288 0x7ffffffffffffffffff5960f8000000000000000006305d57fffffffffffffffffb6f90b <|
  consChunk 288 0x7fffffffffffffffffbd45297ffffffffffffffffff4f6f97fffffffffffffffff9eba98 <|
  consChunk 288 0x80000000000000009dd1e14f80000000000000008f03e2ed7ffffffffffffffffff76977 <|
  consChunk 288 0x80000000000000005a60726b80000000000000006e8bef938000000000000000913992e2 <|
  consChunk 288 0x800000000000000006d954ca800000000000000039c53ebc80000000000000004c85f021 <|
  consChunk 288 0x8000000000000000168e895b8000000000000000234e88de80000000000000002ecda4fd <|
  consChunk 288 0x80000000000000000051070880000000000000001013d42580000000000000000889f075 <|
  consChunk 288 0x8000000000000000048cd385800000000000000001ce5a0d80000000000000000bf13d93 <|
  consChunk 288 0x800000000000000005bf76fd8000000000000000006db43b800000000000000005d873d0 <|
  consChunk 288 0x80000000000000000174a1bb800000000000000002848db08000000000000000015891ee <|
  consChunk 288 0x8000000000000000018bb917800000000000000000ee628d8000000000000000011ad3a4 <|
  0x8000000000000218e7786f268000000000000060aa34f6b18000000000000001a3e8e147

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1688` pass. -/
theorem node1688_first : firstCheck 1688 node1688 = true := by
  cega

/-- The fields `13` to `24` of the node `1688` pass. -/
theorem node1688_second : fieldsCheck 13 12 1688 node1688 = true := by
  cega

/-- The stored value of the node `1689`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1689 : ℕ :=
  consChunk 288 0x800000000000000002df293480000000000000000ed9e10c7ffffffffffffffff2c35269 <|
  consChunk 288 0x8000000000000000025736617ffffffffffffffffcdbc6ae7ffffffffffffffffbba91f1 <|
  consChunk 288 0x7ffffffffffffffffe9bec6a80000000000000000138b3807ffffffffffffffffe23ec47 <|
  consChunk 288 0x800000000000000000a916547fffffffffffffffff4280d8800000000000000001530272 <|
  consChunk 288 0x7fffffffffffffffff6fe9857fffffffffffffffff8a5dbe800000000000000000ae221f <|
  consChunk 288 0x7fffffffffffffffffcc799180000000000000000096222c7ffffffffffffffffff6e45e <|
  consChunk 288 0x7ffffffffffffffffff5f86e800000000000000000615c1a7fffffffffffffffffb874e0 <|
  consChunk 288 0x7fffffffffffffffffbe86507ffffffffffffffffff55f5e7fffffffffffffffffa08355 <|
  consChunk 288 0x800000000000000080149f77800000000000000072eba1857ffffffffffffffffff76f02 <|
  consChunk 288 0x80000000000000004c9761f580000000000000005c2f320d800000000000000077177e09 <|
  consChunk 288 0x8000000000000000060540f28000000000000000329df472800000000000000041ecb06b <|
  consChunk 288 0x80000000000000001484283080000000000000001fc87e1b800000000000000029920e77 <|
  consChunk 288 0x8000000000000000003421ba80000000000000000ebf85f3800000000000000007d295c6 <|
  consChunk 288 0x800000000000000003da6030800000000000000001d6248780000000000000000adfdde0 <|
  consChunk 288 0x8000000000000000053815818000000000000000004535fe80000000000000000595e209 <|
  consChunk 288 0x8000000000000000017c28a3800000000000000002074fcf800000000000000001640afb <|
  consChunk 288 0x80000000000000000183c2fa800000000000000000f42260800000000000000000cbd6e7 <|
  0x800000000000021d03437626800000000000005f9489b0b48000000000000001a4641b00

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1689` pass. -/
theorem node1689_first : firstCheck 1689 node1689 = true := by
  cega

/-- The fields `13` to `24` of the node `1689` pass. -/
theorem node1689_second : fieldsCheck 13 12 1689 node1689 = true := by
  cega

/-- The stored value of the node `1690`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1690 : ℕ :=
  consChunk 288 0x800000000000000002c63dc480000000000000000e82fc2e7ffffffffffffffff3114da7 <|
  consChunk 288 0x8000000000000000024329717ffffffffffffffffcf468d07ffffffffffffffffbd9acce <|
  consChunk 288 0x7ffffffffffffffffea9c5c58000000000000000012fe5127ffffffffffffffffe3492ce <|
  consChunk 288 0x800000000000000000a2b1117fffffffffffffffff4b0def80000000000000000146510e <|
  consChunk 288 0x7fffffffffffffffff76449b7fffffffffffffffff8c94c7800000000000000000a69585 <|
  consChunk 288 0x7fffffffffffffffffd021118000000000000000009135df7ffffffffffffffffff8ace6 <|
  consChunk 288 0x7ffffffffffffffffff4c33c8000000000000000005d0ac17fffffffffffffffffb9c42e <|
  consChunk 288 0x7fffffffffffffffffc073277ffffffffffffffffff42d427fffffffffffffffffa3b785 <|
  consChunk 288 0x80000000000000003ed5e7ca800000000000000037c25dac7ffffffffffffffffff8c36e <|
  consChunk 288 0x80000000000000002830754080000000000000002f172e1f80000000000000003b5b22c1 <|
  consChunk 288 0x800000000000000003477a1a80000000000000001c009155800000000000000023627210 <|
  consChunk 288 0x80000000000000000bce4a70800000000000000011f0cdfd800000000000000016f81f29 <|
  consChunk 288 0x8000000000000000000fe20f8000000000000000088fd14380000000000000000480430e <|
  consChunk 288 0x800000000000000002037bfb8000000000000000012c86f380000000000000000641f534 <|
  consChunk 288 0x800000000000000003045eaf80000000000000000013a9858000000000000000035e3526 <|
  consChunk 288 0x800000000000000000f79120800000000000000000fc295b800000000000000000e6acb4 <|
  consChunk 288 0x8000000000000000017bf0ce8000000000000000009c436c800000000000000000520bc8 <|
  0x80000000000001eba8a46410800000000000005e8fe57de08000000000000001a49ebca3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1690` pass. -/
theorem node1690_first : firstCheck 1690 node1690 = true := by
  cega

/-- The fields `13` to `24` of the node `1690` pass. -/
theorem node1690_second : fieldsCheck 13 12 1690 node1690 = true := by
  cega

/-- The stored value of the node `1691`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1691 : ℕ :=
  consChunk 288 0x800000000000000002a4c6e180000000000000000e246fe57ffffffffffffffff366754a <|
  consChunk 288 0x8000000000000000022858f87ffffffffffffffffd1420067ffffffffffffffffc005704 <|
  consChunk 288 0x7ffffffffffffffffebd4cbe8000000000000000012501f37ffffffffffffffffe4b3ed0 <|
  consChunk 288 0x80000000000000000099c4bd7fffffffffffffffff57ac99800000000000000001349d2b <|
  consChunk 288 0x7fffffffffffffffff7f978b7fffffffffffffffff8e9dff8000000000000000009b8d6d <|
  consChunk 288 0x7fffffffffffffffffd60c488000000000000000008aaf6b7ffffffffffffffffffbd5b8 <|
  consChunk 288 0x7ffffffffffffffffff2553d80000000000000000056b08b7fffffffffffffffffbaf009 <|
  consChunk 288 0x7fffffffffffffffffc2e30b7ffffffffffffffffff1bfc37fffffffffffffffffa8016f <|
  consChunk 288 0x80000000000000000f6e51ce80000000000000000de50b607ffffffffffffffffffb1903 <|
  consChunk 288 0x80000000000000000ada75a780000000000000000c1bf44f80000000000000000ed8d18f <|
  consChunk 288 0x800000000000000000e031508000000000000000084f8a0e800000000000000009cc521c <|
  consChunk 288 0x80000000000000000384ea5780000000000000000514fe6e8000000000000000063ae80f <|
  consChunk 288 0x8000000000000000000203b48000000000000000028ee03880000000000000000149c14c <|
  consChunk 288 0x8000000000000000008896688000000000000000005c6a1d800000000000000001da7b80 <|
  consChunk 288 0x800000000000000000ee757280000000000000000001a051800000000000000001012ca0 <|
  consChunk 288 0x80000000000000000052d9eb8000000000000000003d78c58000000000000000004744d6 <|
  consChunk 288 0x8000000000000000017442088000000000000000002f042480000000000000000010bb8e <|
  0x80000000000001e516e895b2800000000000005dad8944c28000000000000001a449090b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1691` pass. -/
theorem node1691_first : firstCheck 1691 node1691 = true := by
  cega

/-- The fields `13` to `24` of the node `1691` pass. -/
theorem node1691_second : fieldsCheck 13 12 1691 node1691 = true := by
  cega

/-- The stored value of the node `1692`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1692 : ℕ :=
  consChunk 288 0x8000000000000000027f42b380000000000000000dc2ca0f7ffffffffffffffff3be84ef <|
  consChunk 288 0x8000000000000000020a53807ffffffffffffffffd372b017ffffffffffffffffc2a85fe <|
  consChunk 288 0x7ffffffffffffffffed38a318000000000000000011927457ffffffffffffffffe64c8a5 <|
  consChunk 288 0x8000000000000000008fa4c07fffffffffffffffff66402580000000000000000120842d <|
  consChunk 288 0x7fffffffffffffffff8a57d37fffffffffffffffff908ba18000000000000000008ed843 <|
  consChunk 288 0x7fffffffffffffffffdd109c8000000000000000008367047fffffffffffffffffffa947 <|
  consChunk 288 0x7fffffffffffffffffef4ea78000000000000000004f5b757fffffffffffffffffbc0795 <|
  consChunk 288 0x7fffffffffffffffffc590917fffffffffffffffffeeb7f87fffffffffffffffffaccf34 <|
  consChunk 288 0x80000000000000001880aa308000000000000000176cebcf7ffffffffffffffffffdebe8 <|
  consChunk 288 0x80000000000000000c6b458980000000000000000fbc59ee800000000000000015d51dbe <|
  consChunk 288 0x800000000000000000c865998000000000000000077d7b60800000000000000009f441ce <|
  consChunk 288 0x80000000000000000263e9a9800000000000000003b040bc8000000000000000050b00eb <|
  consChunk 288 0x80000000000000000015d5aa8000000000000000019e6b9c800000000000000000ce3d88 <|
  consChunk 288 0x8000000000000000009e11ff800000000000000000103f4d8000000000000000013e31b4 <|
  consChunk 288 0x800000000000000000a71be48000000000000000001dbc7f8000000000000000006cb83e <|
  consChunk 288 0x8000000000000000001433ce800000000000000000669078800000000000000000088b82 <|
  consChunk 288 0x8000000000000000016cb61e8000000000000000000636988000000000000000003ca2cb <|
  0x80000000000001e6a2904116800000000000005ccce137838000000000000001a3f26d8a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1692` pass. -/
theorem node1692_first : firstCheck 1692 node1692 = true := by
  cega

/-- The fields `13` to `24` of the node `1692` pass. -/
theorem node1692_second : fieldsCheck 13 12 1692 node1692 = true := by
  cega

/-- The stored value of the node `1693`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1693 : ℕ :=
  consChunk 288 0x8000000000000000025b05f380000000000000000d63759c7ffffffffffffffff4146c52 <|
  consChunk 288 0x800000000000000001ed51b17ffffffffffffffffd5914c67ffffffffffffffffc536cc3 <|
  consChunk 288 0x7ffffffffffffffffee8f9c18000000000000000010da7d37ffffffffffffffffe7d71a1 <|
  consChunk 288 0x80000000000000000085e3377fffffffffffffffff74473a8000000000000000010d20a0 <|
  consChunk 288 0x7fffffffffffffffff94b1687fffffffffffffffff927330800000000000000000829aea <|
  consChunk 288 0x7fffffffffffffffffe3cbec8000000000000000007c5d388000000000000000000350bd <|
  consChunk 288 0x7fffffffffffffffffec6d24800000000000000000484bf37fffffffffffffffffbd1ca4 <|
  consChunk 288 0x7fffffffffffffffffc829237fffffffffffffffffebd4c37fffffffffffffffffb173a3 <|
  consChunk 288 0x8000000000000000523b0def80000000000000004c2cc7d0800000000000000000009fc1 <|
  consChunk 288 0x80000000000000002b4ca7b1800000000000000036b3a04e80000000000000004a37e0eb <|
  consChunk 288 0x80000000000000000311eedc800000000000000019f667b580000000000000002375d37d <|
  consChunk 288 0x80000000000000000942961880000000000000000ecd0e4f8000000000000000144a667d <|
  consChunk 288 0x8000000000000000003af69480000000000000000674a22a8000000000000000036d287c <|
  consChunk 288 0x8000000000000000022ee35b80000000000000000085946d800000000000000004e23a46 <|
  consChunk 288 0x800000000000000002625b4d80000000000000000050b900800000000000000002167f9c <|
  consChunk 288 0x8000000000000000006d9a19800000000000000001541ef88000000000000000005d661b <|
  consChunk 288 0x800000000000000001654c87800000000000000000432c71800000000000000000b0c5cd <|
  0x80000000000001e8397ee012800000000000005be77164c28000000000000001a3b8725e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1693` pass. -/
theorem node1693_first : firstCheck 1693 node1693 = true := by
  cega

/-- The fields `13` to `24` of the node `1693` pass. -/
theorem node1693_second : fieldsCheck 13 12 1693 node1693 = true := by
  cega

/-- The stored value of the node `1694`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1694 : ℕ :=
  consChunk 288 0x8000000000000000023d0fd180000000000000000d0b88967ffffffffffffffff4636d2c <|
  consChunk 288 0x800000000000000001d548aa7ffffffffffffffffd75af9e7ffffffffffffffffc768a5a <|
  consChunk 288 0x7ffffffffffffffffefa4fcd80000000000000000103c1827ffffffffffffffffe91b6ea <|
  consChunk 288 0x8000000000000000007df88e7fffffffffffffffff7f68d0800000000000000000fd5b84 <|
  consChunk 288 0x7fffffffffffffffff9ced9a7fffffffffffffffff9468c780000000000000000078d817 <|
  consChunk 288 0x7fffffffffffffffffe8f25d80000000000000000076827b800000000000000000060329 <|
  consChunk 288 0x7fffffffffffffffffea622280000000000000000042ae857fffffffffffffffffbe3fce <|
  consChunk 288 0x7fffffffffffffffffca5f337fffffffffffffffffe9c8d97fffffffffffffffffb54c4f <|
  consChunk 288 0x80000000000000008cd147ab800000000000000080766d6680000000000000000002a210 <|
  consChunk 288 0x80000000000000004dd62670800000000000000060b3b2018000000000000000809b52a6 <|
  consChunk 288 0x800000000000000005d8cd5180000000000000003051b8938000000000000000411b4dbf <|
  consChunk 288 0x800000000000000012661f9980000000000000001d2dc8cd800000000000000027552095 <|
  consChunk 288 0x80000000000000000052cf0a80000000000000000d08bf77800000000000000006f88b64 <|
  consChunk 288 0x800000000000000003ee5d648000000000000000015a912a800000000000000009bd88b5 <|
  consChunk 288 0x800000000000000004add33a8000000000000000007091808000000000000000049bb6f5 <|
  consChunk 288 0x80000000000000000113f3bb800000000000000002416f78800000000000000000ff19d6 <|
  consChunk 288 0x8000000000000000015e04b7800000000000000000b34ca78000000000000000010cffdd <|
  0x80000000000001fe06f50970800000000000005afa8fb2a78000000000000001a3a825a4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1694` pass. -/
theorem node1694_first : firstCheck 1694 node1694 = true := by
  cega

/-- The fields `13` to `24` of the node `1694` pass. -/
theorem node1694_second : fieldsCheck 13 12 1694 node1694 = true := by
  cega

/-- The stored value of the node `1695`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1695 : ℕ :=
  consChunk 288 0x80000000000000000228f67680000000000000000cbeaac07ffffffffffffffff4a8217b <|
  consChunk 288 0x800000000000000001c50fd07ffffffffffffffffd89fb867ffffffffffffffffc90a244 <|
  consChunk 288 0x7fffffffffffffffff052f0a800000000000000000fc58ce7ffffffffffffffffe9f1301 <|
  consChunk 288 0x80000000000000000078f27a7fffffffffffffffff85f595800000000000000000f34be3 <|
  consChunk 288 0x7fffffffffffffffffa1d1867fffffffffffffffff967ad580000000000000000073017d <|
  consChunk 288 0x7fffffffffffffffffeb95d08000000000000000007283658000000000000000000730be <|
  consChunk 288 0x7fffffffffffffffffe9acad8000000000000000003f5aff7fffffffffffffffffbf7cea <|
  consChunk 288 0x7fffffffffffffffffcbfaeb7fffffffffffffffffe914587fffffffffffffffffb7e48d <|
  consChunk 288 0x800000000000000097df6da680000000000000008918d1528000000000000000000389b4 <|
  consChunk 288 0x800000000000000057785fbb80000000000000006b07860080000000000000008c1093dc <|
  consChunk 288 0x800000000000000006d218cb8000000000000000380d00a280000000000000004a5f1443 <|
  consChunk 288 0x8000000000000000163ddf73800000000000000022ee1d2e80000000000000002e6ed1fd <|
  consChunk 288 0x80000000000000000049b5dc80000000000000000fe8b26980000000000000000881dffb <|
  consChunk 288 0x8000000000000000046a9702800000000000000001def81b80000000000000000bcb0853 <|
  consChunk 288 0x800000000000000005a2f71d800000000000000000630a4b800000000000000005e67a81 <|
  consChunk 288 0x8000000000000000017d5eab8000000000000000026a7e8780000000000000000167dd44 <|
  consChunk 288 0x80000000000000000156de28800000000000000000f9eb88800000000000000001052b19 <|
  0x800000000000021edc2b63fe800000000000005a066566ae8000000000000001a3c20089

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1695` pass. -/
theorem node1695_first : firstCheck 1695 node1695 = true := by
  cega

/-- The fields `13` to `24` of the node `1695` pass. -/
theorem node1695_second : fieldsCheck 13 12 1695 node1695 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
