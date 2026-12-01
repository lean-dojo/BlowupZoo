/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0660
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5376` to `5383` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5376` to `5383`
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

* `node5376` to `node5383`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5376_first`, `_second` to `node5383_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5376`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5376 : ℕ :=
  consChunk 288 0x80000000000000028d5dadbd8000000000000009ec0e8fa27fffffffffffffe83a0bfedb <|
  consChunk 288 0x8000000000000001a2429eb77ffffffffffffffd76961ca37ffffffffffffffcfe33c2cb <|
  consChunk 288 0x7fffffffffffffff1438a25c8000000000000001302c20ac7ffffffffffffffea6b2c227 <|
  consChunk 288 0x80000000000000007dcfa28f7fffffffffffffff8813e3508000000000000001007a106f <|
  consChunk 288 0x7fffffffffffffff9f7d07f37fffffffffffffffa132456380000000000000007bb3a168 <|
  consChunk 288 0x7fffffffffffffffe23aab4d800000000000000071ac67ab800000000000000001484618 <|
  consChunk 288 0x7fffffffffffffffee35293f800000000000000042de92cf7fffffffffffffffc94eab61 <|
  consChunk 288 0x7fffffffffffffffd02f4ebf7ffffffffffffffff238cae57fffffffffffffffb7fd10b2 <|
  consChunk 288 0x8000000000051059a0efa11f8000000000ccf414e61912557ffffffffffffffffcdbb525 <|
  consChunk 288 0x80000000000004b575bed02f80000000000022c233035e2d8000000000002c18cdf7792e <|
  consChunk 288 0x800000000000103e49d3103380000000000000b7cd058f80800000000000065f21b28fc0 <|
  consChunk 288 0x80000000000000d789042716800000000000003f19648c778000000000000363ee9dbb13 <|
  consChunk 288 0x800000000000000b0242464d80000000000000069fdd81ea800000000000000406469934 <|
  consChunk 288 0x800000000000000470203da9800000000000000220f7c8028000000000000027d89a13d2 <|
  consChunk 288 0x8000000000000004f235dcd6800000000000001bbace22ec8000000000000000c43e462f <|
  consChunk 288 0x800000000000000400e7371a800000000000000263b3a9e2800000000000000b0d443035 <|
  consChunk 288 0x80000000000000013cab065380000000000000023ca5b2c4800000000000000c6fd8ed9d <|
  0x8000000000009fa0c44c6569800000000000368aec2254b180000000000000002a103f1a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5376` pass. -/
theorem node5376_first : firstCheck 5376 node5376 = true := by
  cega

/-- The fields `13` to `24` of the node `5376` pass. -/
theorem node5376_second : fieldsCheck 13 12 5376 node5376 = true := by
  cega

/-- The stored value of the node `5377`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5377 : ℕ :=
  consChunk 288 0x80000000000000028326c0598000000000000009c371bf457fffffffffffffe88d08d7e1 <|
  consChunk 288 0x80000000000000019b4aedc77ffffffffffffffd80e539527ffffffffffffffd0ab0aa86 <|
  consChunk 288 0x7fffffffffffffff1853a86580000000000000012b9194307ffffffffffffffeac738bfd <|
  consChunk 288 0x80000000000000007bb1f4fe7fffffffffffffff8a433cc48000000000000000fc30ef78 <|
  consChunk 288 0x7fffffffffffffffa13592f57fffffffffffffffa29d29b8800000000000000079894df1 <|
  consChunk 288 0x7fffffffffffffffe2dfa1ba80000000000000006fd17ee0800000000000000001637ace <|
  consChunk 288 0x7fffffffffffffffee5c34f7800000000000000041aec2f37fffffffffffffffca20eb0e <|
  consChunk 288 0x7fffffffffffffffd0f4c3b47ffffffffffffffff2540ec27fffffffffffffffb92b5ca9 <|
  consChunk 288 0x80000000000506d0caa6385c8000000000cbabc0d353a73e7ffffffffffffffffcfd8e42 <|
  consChunk 288 0x80000000000004b23b50eafa800000000000226e4fa212648000000000002bf04c787c72 <|
  consChunk 288 0x8000000000001027445c590b80000000000000b53dd797d4800000000000064d594f5411 <|
  consChunk 288 0x80000000000000d561bb0570800000000000003ef9d38212800000000000035b98587448 <|
  consChunk 288 0x800000000000000ac87ff099800000000000000698007488800000000000000405b63ecf <|
  consChunk 288 0x80000000000000045d41195b800000000000000221d54bde800000000000002762979df4 <|
  consChunk 288 0x8000000000000004e2ea9c6d800000000000001b627ca6048000000000000000c6c94796 <|
  consChunk 288 0x8000000000000003f531ab3f800000000000000258e78128800000000000000b0622be7b <|
  consChunk 288 0x800000000000000137dd65a3800000000000000236db042b800000000000000c47d3568b <|
  0x8000000000009f56f91d077a80000000000036537a026609800000000000000029e7191f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5377` pass. -/
theorem node5377_first : firstCheck 5377 node5377 = true := by
  cega

/-- The fields `13` to `24` of the node `5377` pass. -/
theorem node5377_second : fieldsCheck 13 12 5377 node5377 = true := by
  cega

/-- The stored value of the node `5378`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5378 : ℕ :=
  consChunk 288 0x8000000000000002799f71fa80000000000000099c0a07a37fffffffffffffe8de6143b1 <|
  consChunk 288 0x800000000000000194db94db7ffffffffffffffd8a9936a37ffffffffffffffd167fcbe2 <|
  consChunk 288 0x7fffffffffffffff1c0397378000000000000001272a86e37ffffffffffffffeb1bd3851 <|
  consChunk 288 0x800000000000000079c4f9117fffffffffffffff8c29180e8000000000000000f84840af <|
  consChunk 288 0x7fffffffffffffffa2b8228f7fffffffffffffffa404acb48000000000000000779e7ab6 <|
  consChunk 288 0x7fffffffffffffffe35e8b4e80000000000000006e17c068800000000000000001689193 <|
  consChunk 288 0x7fffffffffffffffee95d78d800000000000000040a3c4897fffffffffffffffcaf1d8e9 <|
  consChunk 288 0x7fffffffffffffffd1af229a7ffffffffffffffff28211037fffffffffffffffba43808a <|
  consChunk 288 0x800000000004fd4e42df592b8000000000ca65eb6a05f5e07ffffffffffffffffd0f0fab <|
  consChunk 288 0x80000000000004af5004734280000000000022190adaa5a08000000000002bc9878fa14b <|
  consChunk 288 0x8000000000001010aa622a3c80000000000000b261be5c2c800000000000063ad8fb35c6 <|
  consChunk 288 0x80000000000000d3095c3e78800000000000003ed7f089238000000000000352c977106d <|
  consChunk 288 0x800000000000000a902bcdb68000000000000006871f554c8000000000000004026430b9 <|
  consChunk 288 0x80000000000000044702be3b80000000000000022145723c8000000000000026da81e290 <|
  consChunk 288 0x8000000000000004ce456d91800000000000001b0b9f3a808000000000000000c5efd4c0 <|
  consChunk 288 0x8000000000000003eab08fbf80000000000000024c58e791800000000000000afc69572d <|
  consChunk 288 0x800000000000000133233c69800000000000000231cb0333800000000000000c1eac777b <|
  0x8000000000009f0d58af0878800000000000361c4c9aedad800000000000000029be2523

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5378` pass. -/
theorem node5378_first : firstCheck 5378 node5378 = true := by
  cega

/-- The fields `13` to `24` of the node `5378` pass. -/
theorem node5378_second : fieldsCheck 13 12 5378 node5378 = true := by
  cega

/-- The stored value of the node `5379`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5379 : ℕ :=
  consChunk 288 0x800000000000000270d07626800000000000000975deb74a7fffffffffffffe92e107aa5 <|
  consChunk 288 0x80000000000000018efb839e7ffffffffffffffd93aae5ae7ffffffffffffffd2199422d <|
  consChunk 288 0x7fffffffffffffff1f42be20800000000000000122f9233e7ffffffffffffffeb6898eb2 <|
  consChunk 288 0x8000000000000000780b168c7fffffffffffffff8dc15a0a8000000000000000f4c53a3f <|
  consChunk 288 0x7fffffffffffffffa401b11a7fffffffffffffffa568fe59800000000000000075f6d09f <|
  consChunk 288 0x7fffffffffffffffe3b51b9480000000000000006c80ccf2800000000000000001564656 <|
  consChunk 288 0x7fffffffffffffffeee3353380000000000000003fbfba817fffffffffffffffcbc19488 <|
  consChunk 288 0x7fffffffffffffffd25dd3d47ffffffffffffffff2c407ed7fffffffffffffffbb445b6d <|
  consChunk 288 0x800000000004f3cef0d108218000000000c922a5736d07bf7ffffffffffffffffd0f396c <|
  consChunk 288 0x80000000000004acc3c1860380000000000021c1de1ad1d18000000000002ba4d47c66de <|
  consChunk 288 0x8000000000000ffa8faf07c680000000000000af24e6daaf80000000000006276718d3bb <|
  consChunk 288 0x80000000000000d0726ec0e4800000000000003eb325fbb280000000000003495f7c0c87 <|
  consChunk 288 0x800000000000000a59958dff80000000000000066aee52f48000000000000003fbb9ec22 <|
  consChunk 288 0x80000000000000042cc37a7980000000000000021eec7d8880000000000000263b7b13f4 <|
  consChunk 288 0x8000000000000004b2ed9bb4800000000000001ab6acdfbb8000000000000000c0d84978 <|
  consChunk 288 0x8000000000000003e1b5ebd880000000000000023de8ec15800000000000000aef69c34a <|
  consChunk 288 0x80000000000000012e7c359d80000000000000022d99b01d800000000000000bf44d1d18 <|
  0x8000000000009ec41551d05580000000000035e5829ff8e8800000000000000029954ab0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5379` pass. -/
theorem node5379_first : firstCheck 5379 node5379 = true := by
  cega

/-- The fields `13` to `24` of the node `5379` pass. -/
theorem node5379_second : fieldsCheck 13 12 5379 node5379 = true := by
  cega

/-- The stored value of the node `5380`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5380 : ℕ :=
  consChunk 288 0x800000000000000268a252c7800000000000000950d63b007fffffffffffffe97c304e61 <|
  consChunk 288 0x80000000000000018998275d7ffffffffffffffd9c2e0e1a7ffffffffffffffd2c1232a7 <|
  consChunk 288 0x7fffffffffffffff2220b34980000000000000011ef792db7ffffffffffffffebae8fe6e <|
  consChunk 288 0x8000000000000000767d453c7fffffffffffffff8f171e678000000000000000f19a53c0 <|
  consChunk 288 0x7fffffffffffffffa51a4ee07fffffffffffffffa6c9c5b980000000000000007489036a <|
  consChunk 288 0x7fffffffffffffffe3e9609180000000000000006b0833eb8000000000000000013064cc <|
  consChunk 288 0x7fffffffffffffffef40f79b80000000000000003efd35357fffffffffffffffcc8fc7ab <|
  consChunk 288 0x7fffffffffffffffd302274d7ffffffffffffffff316a8637fffffffffffffffbc30e9e6 <|
  consChunk 288 0x800000000004ea53c24705118000000000c7e1e990ce229f7ffffffffffffffffd00c359 <|
  consChunk 288 0x80000000000004aa998094678000000000002168f18954a08000000000002b821ba6950a <|
  consChunk 288 0x8000000000000fe4f30fe27780000000000000ab92ba04a1800000000000061316897861 <|
  consChunk 288 0x80000000000000cda2c48a50800000000000003e90e2223a800000000000033f6730858f <|
  consChunk 288 0x800000000000000a24dbf0068000000000000006466b70788000000000000003f34df206 <|
  consChunk 288 0x80000000000000040f4aedd680000000000000021b527835800000000000002588260fa3 <|
  consChunk 288 0x800000000000000492009a35800000000000001a63e28a628000000000000000b8d4b9cf <|
  consChunk 288 0x8000000000000003daa9b26880000000000000022e0e155c800000000000000adf945522 <|
  consChunk 288 0x800000000000000129e7fdcd80000000000000022a826806800000000000000bc8f5032f <|
  0x8000000000009e7b0a2a27fa80000000000035af045783158000000000000000296c9b44

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5380` pass. -/
theorem node5380_first : firstCheck 5380 node5380 = true := by
  cega

/-- The fields `13` to `24` of the node `5380` pass. -/
theorem node5380_second : fieldsCheck 13 12 5380 node5380 = true := by
  cega

/-- The stored value of the node `5381`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5381 : ℕ :=
  consChunk 288 0x800000000000000260e2bc8980000000000000092cbb709b7fffffffffffffe9c8f41496 <|
  consChunk 288 0x80000000000000018489aa027ffffffffffffffda44cf23d7ffffffffffffffd361808c2 <|
  consChunk 288 0x7fffffffffffffff24bebd7980000000000000011b194cc17ffffffffffffffebefeda85 <|
  consChunk 288 0x8000000000000000750ca9bc7fffffffffffffff904226078000000000000000eeaa6237 <|
  consChunk 288 0x7fffffffffffffffa613450c7fffffffffffffffa8263b4e80000000000000007340f79f <|
  consChunk 288 0x7fffffffffffffffe4085a28800000000000000069a476b4800000000000000000fee5f2 <|
  consChunk 288 0x7fffffffffffffffefa8161680000000000000003e50743b7fffffffffffffffcd5bbda2 <|
  consChunk 288 0x7fffffffffffffffd39f08727ffffffffffffffff372eba07fffffffffffffffbd0f9735 <|
  consChunk 288 0x800000000004e0e142fce2fd8000000000c6a39cb58f79c67ffffffffffffffffce97aa5 <|
  consChunk 288 0x80000000000004a8b92fabda800000000000210efef29be58000000000002b60c937657c <|
  consChunk 288 0x8000000000000fcfbdd1912a80000000000000a7ca45865880000000000005fe359166bf <|
  consChunk 288 0x80000000000000caae7131df800000000000003e75f07c5a800000000000033511c9cfb4 <|
  consChunk 288 0x8000000000000009f1db98bd80000000000000061eb55d4e8000000000000003eb360d13 <|
  consChunk 288 0x8000000000000003efea02078000000000000002177a68948000000000000024c8221213 <|
  consChunk 288 0x80000000000000046def4b2e800000000000001a1327e3ad8000000000000000b02ad848 <|
  consChunk 288 0x8000000000000003d5bae4da80000000000000021d58de6f800000000000000ace2512c3 <|
  consChunk 288 0x800000000000000125664314800000000000000228a4067a800000000000000b9d041786 <|
  0x8000000000009e320ea006058000000000003578b800d04d8000000000000000294429f8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5381` pass. -/
theorem node5381_first : firstCheck 5381 node5381 = true := by
  cega

/-- The fields `13` to `24` of the node `5381` pass. -/
theorem node5381_second : fieldsCheck 13 12 5381 node5381 = true := by
  cega

/-- The stored value of the node `5382`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5382 : ℕ :=
  consChunk 288 0x8000000000000002594fab7b80000000000000090948de087fffffffffffffea149e1d72 <|
  consChunk 288 0x80000000000000017f9bba257ffffffffffffffdac3f079e7ffffffffffffffd3fe68420 <|
  consChunk 288 0x7fffffffffffffff2748784f8000000000000001174dd1ac7ffffffffffffffec2f98e1c <|
  consChunk 288 0x800000000000000073a5dd427fffffffffffffff916193568000000000000000ebcf09ec <|
  consChunk 288 0x7fffffffffffffffa703414a7fffffffffffffffa97d5aab8000000000000000720436d4 <|
  consChunk 288 0x7fffffffffffffffe4231671800000000000000068491fdd800000000000000000cc29d1 <|
  consChunk 288 0x7ffffffffffffffff00f673c80000000000000003daa01137fffffffffffffffce248ea3 <|
  consChunk 288 0x7fffffffffffffffd4385a417ffffffffffffffff3cfa0987fffffffffffffffbde8d311 <|
  consChunk 288 0x800000000004d77e7c314f458000000000c56793530256f57ffffffffffffffffcd0f739 <|
  consChunk 288 0x80000000000004a6ec3f99b080000000000020b51ce491838000000000002b3fe3a43f4b <|
  consChunk 288 0x8000000000000fbac80603b880000000000000a3f01bb35680000000000005e933360b82 <|
  consChunk 288 0x80000000000000c7afacbe0e800000000000003e6033645e800000000000032aa3174687 <|
  consChunk 288 0x8000000000000009c03f5b508000000000000005f74c0cef8000000000000003e42f6baa <|
  consChunk 288 0x8000000000000003cfbd35e780000000000000021432b38b8000000000000024046e229d <|
  consChunk 288 0x80000000000000044912d9ce8000000000000019c4219b658000000000000000a8688116 <|
  consChunk 288 0x8000000000000003d27842d180000000000000020c2da5dd800000000000000abc7f12cc <|
  consChunk 288 0x800000000000000120f6b51b800000000000000227ba5b75800000000000000b70ebfcbc <|
  0x8000000000009de91ab0652f80000000000035429831d5e28000000000000000291bfa2b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5382` pass. -/
theorem node5382_first : firstCheck 5382 node5382 = true := by
  cega

/-- The fields `13` to `24` of the node `5382` pass. -/
theorem node5382_second : fieldsCheck 13 12 5382 node5382 = true := by
  cega

/-- The stored value of the node `5383`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5383 : ℕ :=
  consChunk 288 0x800000000000000251a5b0cd8000000000000008e6374d197fffffffffffffea5f720e18 <|
  consChunk 288 0x80000000000000017a98e7f37ffffffffffffffdb43cf4777ffffffffffffffd49bacf18 <|
  consChunk 288 0x7fffffffffffffff29ea55fc800000000000000113843a797ffffffffffffffec708858a <|
  consChunk 288 0x8000000000000000723525bf7fffffffffffffff929520518000000000000000e8e116eb <|
  consChunk 288 0x7fffffffffffffffa80164217fffffffffffffffaace2098800000000000000070b7b468 <|
  consChunk 288 0x7fffffffffffffffe44af790800000000000000066e97747800000000000000000a2b272 <|
  consChunk 288 0x7ffffffffffffffff06da2ec80000000000000003cfa0e3f7fffffffffffffffcee95580 <|
  consChunk 288 0x7fffffffffffffffd4d21feb7ffffffffffffffff4236fb97fffffffffffffffbec53ca4 <|
  consChunk 288 0x800000000004ce336596d5048000000000c42d9a0f8ab0487ffffffffffffffffcbef263 <|
  consChunk 288 0x80000000000004a4ec822365800000000000205c855bf8dd8000000000002b1e4b378f78 <|
  consChunk 288 0x8000000000000fa5e14bf4e480000000000000a02669f7bb80000000000005d487ca6bbf <|
  consChunk 288 0x80000000000000c4c048186f800000000000003e4650db4e800000000000032061ee0489 <|
  consChunk 288 0x80000000000000098fa6f0938000000000000005d0a8bd9d8000000000000003dd22bcd6 <|
  consChunk 288 0x8000000000000003af949050800000000000000211a70bf6800000000000002345048450 <|
  consChunk 288 0x800000000000000424fc9742800000000000001976624b7e8000000000000000a1964a70 <|
  consChunk 288 0x8000000000000003cfb498508000000000000001fae048df800000000000000aaba8155b <|
  consChunk 288 0x80000000000000011c99051480000000000000022709516e800000000000000b4545cd83 <|
  0x8000000000009da02b82de6e800000000000350ca306c4e3800000000000000028f40c9b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5383` pass. -/
theorem node5383_first : firstCheck 5383 node5383 = true := by
  cega

/-- The fields `13` to `24` of the node `5383` pass. -/
theorem node5383_second : fieldsCheck 13 12 5383 node5383 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
