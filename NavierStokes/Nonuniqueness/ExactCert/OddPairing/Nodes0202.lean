/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0190
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1616` to `1623` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1616` to `1623`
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

* `node1616` to `node1623`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1616_first`, `_second` to `node1623_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1616`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1616 : ℕ :=
  consChunk 288 0x80000000000000000a13f6808000000000000000392586707fffffffffffffffcd1dce3a <|
  consChunk 288 0x8000000000000000083a36977ffffffffffffffff4ad50867ffffffffffffffff04e1c5b <|
  consChunk 288 0x7ffffffffffffffffb54931280000000000000000481284d7ffffffffffffffff9904eb6 <|
  consChunk 288 0x8000000000000000023c87957ffffffffffffffffdabeb448000000000000000047e1e16 <|
  consChunk 288 0x7ffffffffffffffffe3609417ffffffffffffffffe2c53e58000000000000000022d3464 <|
  consChunk 288 0x7fffffffffffffffff86fcf5800000000000000002136f3e8000000000000000000d90f0 <|
  consChunk 288 0x7fffffffffffffffffacff5780000000000000000133cb6d7ffffffffffffffffee28841 <|
  consChunk 288 0x7fffffffffffffffff118f7e7fffffffffffffffffa987fd7ffffffffffffffffeaff11f <|
  consChunk 288 0x800000000000000066e5682380000000000000005ba464ac80000000000000000001e79b <|
  consChunk 288 0x80000000000000003f6dc05980000000000000004b9970d48000000000000000606e4d68 <|
  consChunk 288 0x8000000000000000052e0f5780000000000000002ada8faa800000000000000037429321 <|
  consChunk 288 0x800000000000000011de31e280000000000000001b8d16d7800000000000000023d5a15e <|
  consChunk 288 0x8000000000000000002111fb80000000000000000cebb433800000000000000006ddb99f <|
  consChunk 288 0x80000000000000000331a90d800000000000000001b9267b8000000000000000097b4346 <|
  consChunk 288 0x800000000000000004887c198000000000000000002ab24180000000000000000509dd1a <|
  consChunk 288 0x8000000000000000016402288000000000000000019e9c96800000000000000001518354 <|
  consChunk 288 0x800000000000000005f44a01800000000000000000e758d28000000000000000009204af <|
  0x800000000000021c4685d13380000000000000bc5f3cb6038000000000000001a62da1f8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1616` pass. -/
theorem node1616_first : firstCheck 1616 node1616 = true := by
  cega

/-- The fields `13` to `24` of the node `1616` pass. -/
theorem node1616_second : fieldsCheck 13 12 1616 node1616 = true := by
  cega

/-- The stored value of the node `1617`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1617 : ℕ :=
  consChunk 288 0x80000000000000000a00e95b8000000000000000384288587fffffffffffffffcde69783 <|
  consChunk 288 0x8000000000000000082a10f67ffffffffffffffff4ca080f7ffffffffffffffff07c9beb <|
  consChunk 288 0x7ffffffffffffffffb5858d4800000000000000004738a467ffffffffffffffff99acb88 <|
  consChunk 288 0x8000000000000000023a36067ffffffffffffffffdaa2936800000000000000004791f71 <|
  consChunk 288 0x7ffffffffffffffffe35289b7ffffffffffffffffe34d4308000000000000000022dddaa <|
  consChunk 288 0x7fffffffffffffffff826c7d8000000000000000020f0ef780000000000000000009430f <|
  consChunk 288 0x7fffffffffffffffffb205d6800000000000000001347d067ffffffffffffffffee7d16b <|
  consChunk 288 0x7fffffffffffffffff1427a37fffffffffffffffffaea2277ffffffffffffffffeb2838b <|
  consChunk 288 0x800000000000000029f89d17800000000000000024e66a757ffffffffffffffffffeee2b <|
  consChunk 288 0x80000000000000001c5f91498000000000000000208b77908000000000000000282a94e6 <|
  consChunk 288 0x80000000000000000263f9cf80000000000000001497eb178000000000000000196c55cf <|
  consChunk 288 0x800000000000000008ea53dc80000000000000000d5d015b800000000000000010dd24a9 <|
  consChunk 288 0x80000000000000000004bc8980000000000000000680914880000000000000000364f76d <|
  consChunk 288 0x8000000000000000016ab36b800000000000000000f1da84800000000000000004b99657 <|
  consChunk 288 0x80000000000000000249dc0780000000000000000004abb48000000000000000029e8b28 <|
  consChunk 288 0x800000000000000000c98292800000000000000000a6decc800000000000000000bb13cb <|
  consChunk 288 0x800000000000000005d9f1b08000000000000000007e51c58000000000000000002c4ac9 <|
  0x80000000000001fcc1e98b9980000000000000bad1a066328000000000000001a6004eec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1617` pass. -/
theorem node1617_first : firstCheck 1617 node1617 = true := by
  cega

/-- The fields `13` to `24` of the node `1617` pass. -/
theorem node1617_second : fieldsCheck 13 12 1617 node1617 = true := by
  cega

/-- The stored value of the node `1618`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1618 : ℕ :=
  consChunk 288 0x800000000000000009fe198e8000000000000000377369ef7fffffffffffffffce9d14b0 <|
  consChunk 288 0x80000000000000000826cde87ffffffffffffffff4d8f5157ffffffffffffffff09bfab1 <|
  consChunk 288 0x7ffffffffffffffffb518d538000000000000000046a1bbc7ffffffffffffffff999e892 <|
  consChunk 288 0x8000000000000000023c9b767ffffffffffffffffda0f0ed8000000000000000047d7f2e <|
  consChunk 288 0x7ffffffffffffffffe2ed3c87ffffffffffffffffe3d723980000000000000000234ef8e <|
  consChunk 288 0x7fffffffffffffffff79cc6f8000000000000000020dbf99800000000000000000028826 <|
  consChunk 288 0x7fffffffffffffffffb92c2c80000000000000000138eb397ffffffffffffffffeed3a26 <|
  consChunk 288 0x7fffffffffffffffff15bd717fffffffffffffffffb5e0cb7ffffffffffffffffeb304b2 <|
  consChunk 288 0x800000000000000011e4980680000000000000001091ec697ffffffffffffffffffa2d63 <|
  consChunk 288 0x80000000000000000b23239b80000000000000000cdafefc80000000000000001096fa13 <|
  consChunk 288 0x800000000000000000c2f2e48000000000000000080378ee8000000000000000099d8aa7 <|
  consChunk 288 0x800000000000000003083352800000000000000004590d328000000000000000055c108b <|
  consChunk 288 0x80000000000000000008b95680000000000000000226d9eb8000000000000000010b707d <|
  consChunk 288 0x8000000000000000008aea2a8000000000000000003a6f15800000000000000001957d83 <|
  consChunk 288 0x800000000000000000d3e2858000000000000000000b9d10800000000000000000be3471 <|
  consChunk 288 0x800000000000000000397e138000000000000000004939278000000000000000002b260d <|
  consChunk 288 0x800000000000000005c002778000000000000000001c20cd800000000000000000211d4f <|
  0x80000000000002004e1fc7a880000000000000b94d6a7cfc8000000000000001a5c36fc7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1618` pass. -/
theorem node1618_first : firstCheck 1618 node1618 = true := by
  cega

/-- The fields `13` to `24` of the node `1618` pass. -/
theorem node1618_second : fieldsCheck 13 12 1618 node1618 = true := by
  cega

/-- The stored value of the node `1619`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1619 : ℕ :=
  consChunk 288 0x80000000000000000a01fbde800000000000000036ae68927fffffffffffffffcf4a67fa <|
  consChunk 288 0x80000000000000000828de277ffffffffffffffff4e213f07ffffffffffffffff0b4d22c <|
  consChunk 288 0x7ffffffffffffffffb467d8e800000000000000004627da37ffffffffffffffff9945a8c <|
  consChunk 288 0x80000000000000000240e70b7ffffffffffffffffd94bf7580000000000000000485aed4 <|
  consChunk 288 0x7ffffffffffffffffe2651167ffffffffffffffffe4607828000000000000000023e939f <|
  consChunk 288 0x7fffffffffffffffff6f96ef8000000000000000020db5897ffffffffffffffffffae1b3 <|
  consChunk 288 0x7fffffffffffffffffc11e168000000000000000013ed87d7ffffffffffffffffef2a218 <|
  consChunk 288 0x7fffffffffffffffff16e3f97fffffffffffffffffbdeddd7ffffffffffffffffeb2aab1 <|
  consChunk 288 0x800000000000000032e0d9ed80000000000000002fc1073a7ffffffffffffffffff4bd97 <|
  consChunk 288 0x80000000000000001a3e981e8000000000000000210f579280000000000000002d7ec93e <|
  consChunk 288 0x800000000000000001a47d0f80000000000000000fc0da8c80000000000000001525bbac <|
  consChunk 288 0x8000000000000000052947428000000000000000080c851780000000000000000ae76a7b <|
  consChunk 288 0x80000000000000000029c902800000000000000003855216800000000000000001c792e6 <|
  consChunk 288 0x8000000000000000014e52358000000000000000002b48d1800000000000000002b2028c <|
  consChunk 288 0x80000000000000000161f27c80000000000000000039eac9800000000000000000f99c84 <|
  consChunk 288 0x8000000000000000002c52f7800000000000000000d46c13800000000000000000192231 <|
  consChunk 288 0x800000000000000005a67ad180000000000000000011fed88000000000000000007a9666 <|
  0x80000000000002013fcd6f9880000000000000b7bf3a24c28000000000000001a5a31197

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1619` pass. -/
theorem node1619_first : firstCheck 1619 node1619 = true := by
  cega

/-- The fields `13` to `24` of the node `1619` pass. -/
theorem node1619_second : fieldsCheck 13 12 1619 node1619 = true := by
  cega

/-- The stored value of the node `1620`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1620 : ℕ :=
  consChunk 288 0x80000000000000000a01e340800000000000000035e894a97fffffffffffffffcff8c65f <|
  consChunk 288 0x80000000000000000827cc8f7ffffffffffffffff4ee53d97ffffffffffffffff0d0c389 <|
  consChunk 288 0x7ffffffffffffffffb3e34c48000000000000000045a08207ffffffffffffffff991a241 <|
  consChunk 288 0x80000000000000000243f3da7ffffffffffffffffd8a997f8000000000000000048b76c4 <|
  consChunk 288 0x7ffffffffffffffffe1f4a007ffffffffffffffffe4e6940800000000000000002467e8a <|
  consChunk 288 0x7fffffffffffffffff6690de8000000000000000020ceeb67ffffffffffffffffff3fd8d <|
  consChunk 288 0x7fffffffffffffffffc8601180000000000000000143c3097ffffffffffffffffef7e579 <|
  consChunk 288 0x7fffffffffffffffff18404b7fffffffffffffffffc54b697ffffffffffffffffeb2d0a2 <|
  consChunk 288 0x800000000000000072285d0d8000000000000000692470b47fffffffffffffffffefd80d <|
  consChunk 288 0x80000000000000003d8d99eb80000000000000004cd18c998000000000000000677439a1 <|
  consChunk 288 0x80000000000000000450c106800000000000000025ae1d47800000000000000032c82fa6 <|
  consChunk 288 0x80000000000000000da1923680000000000000001584dc4e80000000000000001d0639c0 <|
  consChunk 288 0x8000000000000000004cdb5880000000000000000989d4cd80000000000000000504371b <|
  consChunk 288 0x800000000000000003176c9b800000000000000000d1c3ec8000000000000000072f7ef0 <|
  consChunk 288 0x800000000000000003853b5480000000000000000069b4e880000000000000000323d1cd <|
  consChunk 288 0x800000000000000000ae2b62800000000000000001d78079800000000000000000946698 <|
  consChunk 288 0x8000000000000000058d5942800000000000000000686982800000000000000000f006f3 <|
  0x80000000000002033988b4e780000000000000b6239a36178000000000000001a5a7e120

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1620` pass. -/
theorem node1620_first : firstCheck 1620 node1620 = true := by
  cega

/-- The fields `13` to `24` of the node `1620` pass. -/
theorem node1620_second : fieldsCheck 13 12 1620 node1620 = true := by
  cega

/-- The stored value of the node `1621`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1621 : ℕ :=
  consChunk 288 0x800000000000000009f4553e8000000000000000351832287fffffffffffffffd0b13fac <|
  consChunk 288 0x8000000000000000081c16947ffffffffffffffff505a3f07ffffffffffffffff0f85dfd <|
  consChunk 288 0x7ffffffffffffffffb3ef2dd8000000000000000044e5ed07ffffffffffffffff9986963 <|
  consChunk 288 0x80000000000000000242f8987ffffffffffffffffd86f2ea8000000000000000048951a5 <|
  consChunk 288 0x7ffffffffffffffffe1cfe857ffffffffffffffffe5671cd80000000000000000248e01a <|
  consChunk 288 0x7fffffffffffffffff612f1580000000000000000209a2c57fffffffffffffffffef5809 <|
  consChunk 288 0x7fffffffffffffffffcda23b8000000000000000014570f27ffffffffffffffffefce4ee <|
  consChunk 288 0x7fffffffffffffffff1a65717fffffffffffffffffcaa7037ffffffffffffffffeb4aadf <|
  consChunk 288 0x80000000000000009bdeee8580000000000000008db798397fffffffffffffffffec928b <|
  consChunk 288 0x80000000000000005828f48a80000000000000006c466f0e80000000000000008ef88f30 <|
  consChunk 288 0x8000000000000000069514fe800000000000000037df3e9c80000000000000004a430c64 <|
  consChunk 288 0x800000000000000015826c78800000000000000021b788cb80000000000000002cd85d63 <|
  consChunk 288 0x800000000000000000553fc980000000000000000f47345e80000000000000000819cdf8 <|
  consChunk 288 0x8000000000000000046fc9f1800000000000000001a5061f80000000000000000b60e193 <|
  consChunk 288 0x8000000000000000057e57b880000000000000000073e356800000000000000005762d50 <|
  consChunk 288 0x80000000000000000154b2658000000000000000027e2e34800000000000000001378809 <|
  consChunk 288 0x800000000000000005749c54800000000000000000d82001800000000000000001216f4d <|
  0x80000000000002108d54bc8080000000000000b47b85a9188000000000000001a5d087ee

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1621` pass. -/
theorem node1621_first : firstCheck 1621 node1621 = true := by
  cega

/-- The fields `13` to `24` of the node `1621` pass. -/
theorem node1621_second : fieldsCheck 13 12 1621 node1621 = true := by
  cega

/-- The stored value of the node `1622`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1622 : ℕ :=
  consChunk 288 0x800000000000000009d311c080000000000000003436cc0d7fffffffffffffffd179cfcc <|
  consChunk 288 0x80000000000000000800c8157ffffffffffffffff52d40497ffffffffffffffff13149ae <|
  consChunk 288 0x7ffffffffffffffffb4cd5a48000000000000000043df2277ffffffffffffffff9ad151c <|
  consChunk 288 0x8000000000000000023c20607ffffffffffffffffd8cba848000000000000000047b9b33 <|
  consChunk 288 0x7ffffffffffffffffe2192dd7ffffffffffffffffe5e08d380000000000000000243346d <|
  consChunk 288 0x7fffffffffffffffff610f9180000000000000000202a4cf7fffffffffffffffffedea75 <|
  consChunk 288 0x7fffffffffffffffffd00859800000000000000001426a4f7fffffffffffffffff018c4c <|
  consChunk 288 0x7fffffffffffffffff1db4ee7fffffffffffffffffcd22577ffffffffffffffffeb904f6 <|
  consChunk 288 0x80000000000000008da9e7cd80000000000000007f5dc3e57fffffffffffffffffeba3d0 <|
  consChunk 288 0x80000000000000005424c05580000000000000006583cd238000000000000000837fbffc <|
  consChunk 288 0x80000000000000000692efe280000000000000003756c7ea8000000000000000483d4c57 <|
  consChunk 288 0x8000000000000000164d651780000000000000002296480480000000000000002d52cbb1 <|
  consChunk 288 0x8000000000000000003c27c7800000000000000010022d1b8000000000000000087d5eac <|
  consChunk 288 0x8000000000000000043bae4b800000000000000001f6cada80000000000000000bd15e4c <|
  consChunk 288 0x800000000000000005acf5fc800000000000000000502df68000000000000000060689f8 <|
  consChunk 288 0x80000000000000000196a2ab8000000000000000023f33768000000000000000017bf332 <|
  consChunk 288 0x8000000000000000055c429980000000000000000104eb4e800000000000000000e6360b <|
  0x80000000000002292d742a9580000000000000b2cc2cbec28000000000000001a611c245

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1622` pass. -/
theorem node1622_first : firstCheck 1622 node1622 = true := by
  cega

/-- The fields `13` to `24` of the node `1622` pass. -/
theorem node1622_second : fieldsCheck 13 12 1622 node1622 = true := by
  cega

/-- The stored value of the node `1623`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1623 : ℕ :=
  consChunk 288 0x8000000000000000099c5ed38000000000000000334288e97fffffffffffffffd2542333 <|
  consChunk 288 0x800000000000000007d4824b7ffffffffffffffff5669c377ffffffffffffffff17d1bb2 <|
  consChunk 288 0x7ffffffffffffffffb68fe338000000000000000042852357ffffffffffffffff9d0dcbc <|
  consChunk 288 0x8000000000000000022eebed7ffffffffffffffffd9cbe3e8000000000000000046151a1 <|
  consChunk 288 0x7ffffffffffffffffe2d9dbc7ffffffffffffffffe65286780000000000000000234c98d <|
  consChunk 288 0x7fffffffffffffffff66a38d800000000000000001f7a1c47fffffffffffffffffeff75d <|
  consChunk 288 0x7fffffffffffffffffcf57898000000000000000013a473c7fffffffffffffffff05d6d3 <|
  consChunk 288 0x7fffffffffffffffff224a887fffffffffffffffffcc81537ffffffffffffffffec01770 <|
  consChunk 288 0x800000000000000052f8826c800000000000000049ab56557fffffffffffffffffed3da2 <|
  consChunk 288 0x8000000000000000349e8f3580000000000000003de7de5d80000000000000004e3caa59 <|
  consChunk 288 0x8000000000000000044a3efc8000000000000000245f428180000000000000002e36dec3 <|
  consChunk 288 0x80000000000000000f4e4b2980000000000000001758934180000000000000001dff1e29 <|
  consChunk 288 0x80000000000000000016343a80000000000000000b17afea800000000000000005d90ee8 <|
  consChunk 288 0x800000000000000002a3c364800000000000000001831bc58000000000000000081d9da3 <|
  consChunk 288 0x800000000000000003e6ecbf8000000000000000001bdde08000000000000000045b5c4c <|
  consChunk 288 0x8000000000000000013cf6a88000000000000000014d516580000000000000000128eb31 <|
  consChunk 288 0x800000000000000005444aaa800000000000000000c9af1a8000000000000000006e81db <|
  0x800000000000020aa791756f80000000000000b12908536d8000000000000001a63dd524

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1623` pass. -/
theorem node1623_first : firstCheck 1623 node1623 = true := by
  cega

/-- The fields `13` to `24` of the node `1623` pass. -/
theorem node1623_second : fieldsCheck 13 12 1623 node1623 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
