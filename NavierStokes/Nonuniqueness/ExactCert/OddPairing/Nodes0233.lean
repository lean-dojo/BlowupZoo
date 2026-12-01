/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0221
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1864` to `1871` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1864` to `1871`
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

* `node1864` to `node1871`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1864_first`, `_second` to `node1871_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1864`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1864 : ℕ :=
  consChunk 288 0x80000000000000000006ce748000000000000000001c68297fffffffffffffffffe69cc4 <|
  consChunk 288 0x80000000000000000005a4247ffffffffffffffffff8dad77ffffffffffffffffff6cc45 <|
  consChunk 288 0x7ffffffffffffffffffc6c958000000000000000000292b27ffffffffffffffffffb4bb4 <|
  consChunk 288 0x80000000000000000001b34e7ffffffffffffffffffdca6c80000000000000000003680e <|
  consChunk 288 0x7ffffffffffffffffffe5a4a7fffffffffffffffffff35e980000000000000000001f90d <|
  consChunk 288 0x7fffffffffffffffffff2cf280000000000000000001611d7fffffffffffffffffffa88d <|
  consChunk 288 0x800000000000000000002c8b8000000000000000000124687fffffffffffffffffff85ff <|
  consChunk 288 0x7fffffffffffffffffff6ee68000000000000000000033377fffffffffffffffffff1f5a <|
  consChunk 288 0x800000000000000016b0c7b3800000000000000014ba5f117fffffffffffffffffffc042 <|
  consChunk 288 0x80000000000000000eb4f25080000000000000001110a744800000000000000015716729 <|
  consChunk 288 0x80000000000000000130c97680000000000000000a78378280000000000000000cff4718 <|
  consChunk 288 0x80000000000000000463169680000000000000000693ac1c80000000000000000858f776 <|
  consChunk 288 0x8000000000000000000576528000000000000000032da6ec800000000000000001a70466 <|
  consChunk 288 0x800000000000000000bbc9088000000000000000006ef49780000000000000000251f24d <|
  consChunk 288 0x8000000000000000012258318000000000000000000694578000000000000000013ddbb9 <|
  consChunk 288 0x8000000000000000005dc0f28000000000000000005ae4a5800000000000000000550ddf <|
  consChunk 288 0x80000000000000000002bab28000000000000000003944e18000000000000000001d5d33 <|
  0x80000000000001af055bf188800000000000000891c563eb80000000000000018db5e9cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1864` pass. -/
theorem node1864_first : firstCheck 1864 node1864 = true := by
  cega

/-- The fields `13` to `24` of the node `1864` pass. -/
theorem node1864_second : fieldsCheck 13 12 1864 node1864 = true := by
  cega

/-- The stored value of the node `1865`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1865 : ℕ :=
  consChunk 288 0x800000000000000000048d3d8000000000000000001937287fffffffffffffffffe98c6c <|
  consChunk 288 0x80000000000000000003d9647ffffffffffffffffffacc107ffffffffffffffffff8f49b <|
  consChunk 288 0x7ffffffffffffffffffddf3880000000000000000001f9e57ffffffffffffffffffcdecd <|
  consChunk 288 0x800000000000000000010cc37ffffffffffffffffffece03800000000000000000021ebc <|
  consChunk 288 0x7fffffffffffffffffff182a7fffffffffffffffffff36b78000000000000000000119ec <|
  consChunk 288 0x7fffffffffffffffffffb82880000000000000000000f3b27ffffffffffffffffffffb48 <|
  consChunk 288 0x7fffffffffffffffffffe4ef80000000000000000000a2577fffffffffffffffffff84ca <|
  consChunk 288 0x7fffffffffffffffffff939d7fffffffffffffffffffeb037fffffffffffffffffff68b4 <|
  consChunk 288 0x8000000000000000058e1f53800000000000000006890b747ffffffffffffffffffffc73 <|
  consChunk 288 0x80000000000000000317d665800000000000000003ad12bd80000000000000000507f20f <|
  consChunk 288 0x80000000000000000031de428000000000000000022dbdd38000000000000000028ebafe <|
  consChunk 288 0x800000000000000000b6307c800000000000000000fa172c8000000000000000013bcd2d <|
  consChunk 288 0x80000000000000000004bd508000000000000000007c61988000000000000000003879ae <|
  consChunk 288 0x80000000000000000026488d8000000000000000000733ab8000000000000000005d4ab1 <|
  consChunk 288 0x8000000000000000003553a180000000000000000006378980000000000000000021d194 <|
  consChunk 288 0x8000000000000000000ab888800000000000000000175b6e8000000000000000000484dc <|
  consChunk 288 0x800000000000000000029d9c80000000000000000002e5068000000000000000000d8af7 <|
  0x80000000000001b0c22b091d80000000000000087c0b4ae780000000000000018951fded

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1865` pass. -/
theorem node1865_first : firstCheck 1865 node1865 = true := by
  cega

/-- The fields `13` to `24` of the node `1865` pass. -/
theorem node1865_second : fieldsCheck 13 12 1865 node1865 = true := by
  cega

/-- The stored value of the node `1866`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1866 : ℕ :=
  consChunk 288 0x800000000000000000026936800000000000000000162b587fffffffffffffffffec58eb <|
  consChunk 288 0x8000000000000000000225b37ffffffffffffffffffca4817ffffffffffffffffffb01d1 <|
  consChunk 288 0x7fffffffffffffffffff3ef18000000000000000000168917ffffffffffffffffffe5da8 <|
  consChunk 288 0x800000000000000000006ecc7fffffffffffffffffffc45880000000000000000000e606 <|
  consChunk 288 0x7fffffffffffffffffffcc5d7fffffffffffffffffff379a800000000000000000004617 <|
  consChunk 288 0x800000000000000000003c31800000000000000000008bc980000000000000000000499f <|
  consChunk 288 0x7fffffffffffffffffffa11f8000000000000000000026df7fffffffffffffffffff83bd <|
  consChunk 288 0x7fffffffffffffffffffb6847fffffffffffffffffffa69a7fffffffffffffffffffae62 <|
  consChunk 288 0x80000000000000003182411980000000000000002ee33aae800000000000000000003587 <|
  consChunk 288 0x80000000000000001a7c268f8000000000000000214550f080000000000000002ce88059 <|
  consChunk 288 0x800000000000000001ed082f80000000000000001017f780800000000000000015d537b0 <|
  consChunk 288 0x800000000000000005dbbd1480000000000000000953eb7b80000000000000000cb91dad <|
  consChunk 288 0x80000000000000000021a0438000000000000000041b32b28000000000000000022f02c4 <|
  consChunk 288 0x80000000000000000155f85d8000000000000000005d21e780000000000000000317949e <|
  consChunk 288 0x8000000000000000018162118000000000000000002de4838000000000000000015e4b04 <|
  consChunk 288 0x8000000000000000004c0ec7800000000000000000cc7f20800000000000000000426a38 <|
  consChunk 288 0x80000000000000000002818d8000000000000000002fa7f18000000000000000006701d3 <|
  0x80000000000001b50505b8c3800000000000000868d0349280000000000000018482bd25

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1866` pass. -/
theorem node1866_first : firstCheck 1866 node1866 = true := by
  cega

/-- The fields `13` to `24` of the node `1866` pass. -/
theorem node1866_second : fieldsCheck 13 12 1866 node1866 = true := by
  cega

/-- The stored value of the node `1867`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1867 : ℕ :=
  consChunk 288 0x80000000000000000000cc4e80000000000000000013b0997fffffffffffffffffee9d8f <|
  consChunk 288 0x80000000000000000000dce97ffffffffffffffffffe0ba07ffffffffffffffffffc9475 <|
  consChunk 288 0x8000000000000000000045f280000000000000000000f9047fffffffffffffffffff7de7 <|
  consChunk 288 0x7ffffffffffffffffffff892800000000000000000007bbb7ffffffffffffffffffffb8e <|
  consChunk 288 0x80000000000000000000529e7fffffffffffffffffff3a357fffffffffffffffffffa820 <|
  consChunk 288 0x800000000000000000009d9d800000000000000000003d488000000000000000000082f7 <|
  consChunk 288 0x7fffffffffffffffffff6fc37fffffffffffffffffffcad97fffffffffffffffffff842d <|
  consChunk 288 0x7fffffffffffffffffffd1297fffffffffffffffffff74c27fffffffffffffffffffe2f2 <|
  consChunk 288 0x80000000000000007606dc1780000000000000006c4075f4800000000000000000005f67 <|
  consChunk 288 0x8000000000000000415c10b580000000000000005137ea2580000000000000006beab1bd <|
  consChunk 288 0x800000000000000004f2f4408000000000000000288b5756800000000000000036b87eae <|
  consChunk 288 0x80000000000000000f834857800000000000000018a7d320800000000000000021420985 <|
  consChunk 288 0x80000000000000000044497c80000000000000000b01347c800000000000000005e6f513 <|
  consChunk 288 0x8000000000000000034dbe1e80000000000000000128d79180000000000000000837c593 <|
  consChunk 288 0x800000000000000003ef7b528000000000000000005cd72f800000000000000003ea7134 <|
  consChunk 288 0x800000000000000000ea9aa0800000000000000001e3c648800000000000000000db00fb <|
  consChunk 288 0x80000000000000000002667e8000000000000000009a52ac800000000000000000df65b8 <|
  0x80000000000001e4e8d1e543800000000000000853002e9b800000000000000180336228

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1867` pass. -/
theorem node1867_first : firstCheck 1867 node1867 = true := by
  cega

/-- The fields `13` to `24` of the node `1867` pass. -/
theorem node1867_second : fieldsCheck 13 12 1867 node1867 = true := by
  cega

/-- The stored value of the node `1868`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1868 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffff5380000000000000000012111f7ffffffffffffffffff01544 <|
  consChunk 288 0x8000000000000000000038ac7ffffffffffffffffffec48d7ffffffffffffffffffd6ae0 <|
  consChunk 288 0x80000000000000000000c44680000000000000000000bd56800000000000000000000c66 <|
  consChunk 288 0x7fffffffffffffffffffbf7980000000000000000000d2037fffffffffffffffffff89b7 <|
  consChunk 288 0x8000000000000000000091fc7fffffffffffffffffff3fa87fffffffffffffffffff5d4d <|
  consChunk 288 0x80000000000000000000c98f8000000000000000000015de800000000000000000009bea <|
  consChunk 288 0x7fffffffffffffffffff5aec7fffffffffffffffffff9f5d7fffffffffffffffffff8705 <|
  consChunk 288 0x7fffffffffffffffffffdf1c7fffffffffffffffffff5f9e7ffffffffffffffffffffd26 <|
  consChunk 288 0x80000000000000009a731b1080000000000000008be4140b8000000000000000000071c3 <|
  consChunk 288 0x80000000000000005789302380000000000000006bda818180000000000000008df19f1b <|
  consChunk 288 0x800000000000000006c3fb7a80000000000000003744c5d3800000000000000049fd83ff <|
  consChunk 288 0x800000000000000015ad46308000000000000000224579c680000000000000002dda28a9 <|
  consChunk 288 0x8000000000000000005028fc80000000000000000f776ee58000000000000000084c4ab2 <|
  consChunk 288 0x8000000000000000046cb508800000000000000001c1bdda80000000000000000b7ee8ee <|
  consChunk 288 0x8000000000000000057bfdd38000000000000000006c5c11800000000000000005aa4f9f <|
  consChunk 288 0x80000000000000000162fd45800000000000000002763f64800000000000000001500c91 <|
  consChunk 288 0x800000000000000000024c66800000000000000000eab41e800000000000000001132abe <|
  0x8000000000000207c8598e0c800000000000000835a2895380000000000000017d49b50c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1868` pass. -/
theorem node1868_first : firstCheck 1868 node1868 = true := by
  cega

/-- The fields `13` to `24` of the node `1868` pass. -/
theorem node1868_second : fieldsCheck 13 12 1868 node1868 = true := by
  cega

/-- The stored value of the node `1869`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1869 : ℕ :=
  consChunk 288 0x800000000000000000001ba38000000000000000001166d07ffffffffffffffffff0a82c <|
  consChunk 288 0x800000000000000000004d187ffffffffffffffffffeba0b7ffffffffffffffffffd6e1e <|
  consChunk 288 0x80000000000000000000a93980000000000000000000bbdc7ffffffffffffffffffff747 <|
  consChunk 288 0x7fffffffffffffffffffcaee80000000000000000000bb477fffffffffffffffffff9f51 <|
  consChunk 288 0x8000000000000000000081c47fffffffffffffffffff48587fffffffffffffffffff6fdc <|
  consChunk 288 0x80000000000000000000b974800000000000000000001a4f800000000000000000009087 <|
  consChunk 288 0x7fffffffffffffffffff66177fffffffffffffffffffaa647fffffffffffffffffff8c96 <|
  consChunk 288 0x7fffffffffffffffffffdece7fffffffffffffffffff6ab67ffffffffffffffffffff9c2 <|
  consChunk 288 0x800000000000000080b5b941800000000000000073b5505f8000000000000000000069b2 <|
  consChunk 288 0x80000000000000004aba8e5380000000000000005b328584800000000000000076e774c2 <|
  consChunk 288 0x800000000000000005dfe12180000000000000003023d9c980000000000000003fc1932b <|
  consChunk 288 0x80000000000000001345c42d80000000000000001e3f12f38000000000000000281c22b2 <|
  consChunk 288 0x8000000000000000003b74f580000000000000000dd0e690800000000000000007653ab8 <|
  consChunk 288 0x800000000000000003c62759800000000000000001a9d82180000000000000000a399fb7 <|
  consChunk 288 0x800000000000000004e07db98000000000000000004fa87a8000000000000000052cc64a <|
  consChunk 288 0x8000000000000000015234c88000000000000000020b047d800000000000000001411d0f <|
  consChunk 288 0x80000000000000000002333e800000000000000000de7e6d800000000000000000d79de0 <|
  0x8000000000000208debbf02080000000000000080e02fa6b80000000000000017c4c0d56

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1869` pass. -/
theorem node1869_first : firstCheck 1869 node1869 = true := by
  cega

/-- The fields `13` to `24` of the node `1869` pass. -/
theorem node1869_second : fieldsCheck 13 12 1869 node1869 = true := by
  cega

/-- The stored value of the node `1870`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1870 : ℕ :=
  consChunk 288 0x8000000000000000000107aa8000000000000000001197a77ffffffffffffffffff06ef2 <|
  consChunk 288 0x8000000000000000000105fb7ffffffffffffffffffe01727ffffffffffffffffffcb520 <|
  consChunk 288 0x8000000000000000000005a480000000000000000000ee497fffffffffffffffffff506c <|
  consChunk 288 0x80000000000000000000135d80000000000000000000437d800000000000000000002d8a <|
  consChunk 288 0x800000000000000000002aaf7fffffffffffffffffff53e77fffffffffffffffffffd595 <|
  consChunk 288 0x8000000000000000000073e68000000000000000000045ce8000000000000000000064d7 <|
  consChunk 288 0x7fffffffffffffffffff8db87fffffffffffffffffffe5f67fffffffffffffffffff9490 <|
  consChunk 288 0x7fffffffffffffffffffd1cd7fffffffffffffffffff92777fffffffffffffffffffdc02 <|
  consChunk 288 0x80000000000000003e1f351d800000000000000037c16c4c800000000000000000004a1d <|
  consChunk 288 0x8000000000000000259facc880000000000000002d146da3800000000000000039e577b4 <|
  consChunk 288 0x80000000000000000302d96a80000000000000001929b963800000000000000020931186 <|
  consChunk 288 0x80000000000000000a5437d580000000000000000ff34d9b800000000000000014ccf895 <|
  consChunk 288 0x8000000000000000001736e6800000000000000007727e27800000000000000003f361ed <|
  consChunk 288 0x800000000000000001e4b995800000000000000000f5b2ec8000000000000000057a3031 <|
  consChunk 288 0x800000000000000002a0d8c38000000000000000001e5f60800000000000000002dbfe73 <|
  consChunk 288 0x800000000000000000c73e6f800000000000000000fae6cc800000000000000000bb1e7c <|
  consChunk 288 0x800000000000000000021afe8000000000000000007ffe8d8000000000000000005e0f6e <|
  0x80000000000001d0e3c8fee18000000000000007dffb766780000000000000017c98fbce

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1870` pass. -/
theorem node1870_first : firstCheck 1870 node1870 = true := by
  cega

/-- The fields `13` to `24` of the node `1870` pass. -/
theorem node1870_second : fieldsCheck 13 12 1870 node1870 = true := by
  cega

/-- The stored value of the node `1871`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1871 : ℕ :=
  consChunk 288 0x800000000000000000027e8d800000000000000000125d6b7fffffffffffffffffefab76 <|
  consChunk 288 0x800000000000000000022cdf7ffffffffffffffffffcd4467ffffffffffffffffffb7dda <|
  consChunk 288 0x7fffffffffffffffffff06e580000000000000000001438b7ffffffffffffffffffe481b <|
  consChunk 288 0x80000000000000000000847b7fffffffffffffffffff8aec800000000000000000010c66 <|
  consChunk 288 0x7fffffffffffffffffffa44b7fffffffffffffffffff614c8000000000000000000072de <|
  consChunk 288 0x800000000000000000000ab5800000000000000000008b6c8000000000000000000023ad <|
  consChunk 288 0x7fffffffffffffffffffc8448000000000000000000041f57fffffffffffffffffff9e16 <|
  consChunk 288 0x7fffffffffffffffffffbc487fffffffffffffffffffcd4b7fffffffffffffffffffac9d <|
  consChunk 288 0x800000000000000009ccfe31800000000000000009ae6c48800000000000000000001ada <|
  consChunk 288 0x8000000000000000070ae050800000000000000007b8b85f800000000000000009719c9c <|
  consChunk 288 0x8000000000000000008a5a128000000000000000057ea1e48000000000000000065d500c <|
  consChunk 288 0x8000000000000000024c65878000000000000000034304be800000000000000003eb5108 <|
  consChunk 288 0x8000000000000000000146b0800000000000000001aab025800000000000000000d35f73 <|
  consChunk 288 0x80000000000000000057dc988000000000000000003b327c80000000000000000134f4a7 <|
  consChunk 288 0x8000000000000000009da3c7800000000000000000011d7e800000000000000000a530da <|
  consChunk 288 0x800000000000000000366bb7800000000000000000272af98000000000000000002d8173 <|
  consChunk 288 0x8000000000000000000203a08000000000000000001d88488000000000000000000b2ac1 <|
  0x80000000000001cbe7c6d4618000000000000007cabb7c648000000000000001784e1c42

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1871` pass. -/
theorem node1871_first : firstCheck 1871 node1871 = true := by
  cega

/-- The fields `13` to `24` of the node `1871` pass. -/
theorem node1871_second : fieldsCheck 13 12 1871 node1871 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
