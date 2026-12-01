/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0731
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5944` to `5951` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5944` to `5951`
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

* `node5944` to `node5951`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5944_first`, `_second` to `node5951_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5944`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5944 : ℕ :=
  consChunk 288 0x80000000000000000001071a80000000000000000000f35a7ffffffffffffffffffacf02 <|
  consChunk 288 0x80000000000000000000b41e7fffffffffffffffffff265f7fffffffffffffffffff2e7d <|
  consChunk 288 0x7fffffffffffffffffff75718000000000000000000050207fffffffffffffffffff5a61 <|
  consChunk 288 0x8000000000000000000043017fffffffffffffffffff9aba80000000000000000000865f <|
  consChunk 288 0x7fffffffffffffffffffb4e47ffffffffffffffffffffdac800000000000000000005a26 <|
  consChunk 288 0x7fffffffffffffffffffca09800000000000000000002c9f7fffffffffffffffffffe106 <|
  consChunk 288 0x8000000000000000000019d48000000000000000000034ca7ffffffffffffffffffffffc <|
  consChunk 288 0x7ffffffffffffffffffff154800000000000000000001c8c7fffffffffffffffffffe2ac <|
  consChunk 288 0x80000000000006d7f45ce6a680000000000145289e8ca8bc7fffffffffffffffffffe935 <|
  consChunk 288 0x800000000000000da71e0d4e8000000000000020f1598d688000000000000067bcff60a4 <|
  consChunk 288 0x800000000000001cd6b836bf800000000000000049f0aa0a800000000000000461edc7f4 <|
  consChunk 288 0x8000000000000000a0705e278000000000000000f6ae1ae88000000000000002dc38bbdc <|
  consChunk 288 0x800000000000000000901c8680000000000000001f8b0dee80000000000000001618f0a1 <|
  consChunk 288 0x800000000000000008a089d38000000000000000078521e980000000000000001602b9ce <|
  consChunk 288 0x800000000000000005a48a698000000000000000121a5bd88000000000000000064ef054 <|
  consChunk 288 0x800000000000000005f97205800000000000000004746c238000000000000000183f8e53 <|
  consChunk 288 0x800000000000000000001370800000000000000003fdfaf980000000000000000718efa0 <|
  0x800000000000288272718d188000000000000335803666a2800000000000000000b938d3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5944` pass. -/
theorem node5944_first : firstCheck 5944 node5944 = true := by
  cega

/-- The fields `13` to `24` of the node `5944` pass. -/
theorem node5944_second : fieldsCheck 13 12 5944 node5944 = true := by
  cega

/-- The stored value of the node `5945`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5945 : ℕ :=
  consChunk 288 0x80000000000000000000ee6880000000000000000000d5107ffffffffffffffffffb109a <|
  consChunk 288 0x80000000000000000000a17d7fffffffffffffffffff3b4f7fffffffffffffffffff4495 <|
  consChunk 288 0x7fffffffffffffffffff84458000000000000000000049477fffffffffffffffffff6afd <|
  consChunk 288 0x800000000000000000003c257fffffffffffffffffffa5428000000000000000000078da <|
  consChunk 288 0x7fffffffffffffffffffbc9f7ffffffffffffffffffffdc7800000000000000000005104 <|
  consChunk 288 0x7fffffffffffffffffffcfab80000000000000000000281f7fffffffffffffffffffe45d <|
  consChunk 288 0x8000000000000000000016fb800000000000000000002f747ffffffffffffffffffffff4 <|
  consChunk 288 0x7ffffffffffffffffffff2d38000000000000000000019977fffffffffffffffffffe5a9 <|
  consChunk 288 0x80000000000006ac1cb1534e8000000000013d0d2003d4487fffffffffffffffffffeb9e <|
  consChunk 288 0x800000000000000d476147db80000000000000200f66b2b680000000000000651a18a74d <|
  consChunk 288 0x800000000000001c1ebfb30c8000000000000000423b9e7480000000000000043cf2f06e <|
  consChunk 288 0x80000000000000009a57d65c8000000000000000edabd2f68000000000000002c4f2ba0d <|
  consChunk 288 0x8000000000000000007bba1280000000000000001d7e53f7800000000000000014e3ca78 <|
  consChunk 288 0x800000000000000007e9c53080000000000000000740964b8000000000000000146aa10a <|
  consChunk 288 0x80000000000000000502b6fb8000000000000000118f94bb800000000000000005c71b98 <|
  consChunk 288 0x800000000000000005c7596f8000000000000000040477b780000000000000001796cf9d <|
  consChunk 288 0x8000000000000000000011ff800000000000000003dc9dea800000000000000006bb6144 <|
  0x800000000000283eff542092800000000000032ad16debb3800000000000000000b4e89d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5945` pass. -/
theorem node5945_first : firstCheck 5945 node5945 = true := by
  cega

/-- The fields `13` to `24` of the node `5945` pass. -/
theorem node5945_second : fieldsCheck 13 12 5945 node5945 = true := by
  cega

/-- The stored value of the node `5946`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5946 : ℕ :=
  consChunk 288 0x80000000000000000000b2fb8000000000000000000093d07ffffffffffffffffffb7172 <|
  consChunk 288 0x8000000000000000000073537fffffffffffffffffff6d427fffffffffffffffffff79f3 <|
  consChunk 288 0x7fffffffffffffffffffaa0f8000000000000000000039d87fffffffffffffffffff9406 <|
  consChunk 288 0x800000000000000000002b0b7fffffffffffffffffffc024800000000000000000005713 <|
  consChunk 288 0x7fffffffffffffffffffd04b7ffffffffffffffffffffd518000000000000000000039e1 <|
  consChunk 288 0x7fffffffffffffffffffde58800000000000000000001d177fffffffffffffffffffed2f <|
  consChunk 288 0x800000000000000000000f4a8000000000000000000021f07fffffffffffffffffffff76 <|
  consChunk 288 0x7ffffffffffffffffffff66f8000000000000000000011c37fffffffffffffffffffed0f <|
  consChunk 288 0x800000000000068040a52c9b800000000001350baf1343817ffffffffffffffffffff204 <|
  consChunk 288 0x800000000000000cd62db44b800000000000001f064ff2ca80000000000000626dcb915d <|
  consChunk 288 0x800000000000001b6a11d4b7800000000000000029e08e828000000000000003ff484f77 <|
  consChunk 288 0x80000000000000008cf396578000000000000000db7eb68280000000000000029dd2b353 <|
  consChunk 288 0x80000000000000000056372e800000000000000016e77f0d800000000000000011488c2c <|
  consChunk 288 0x800000000000000005fbcfe880000000000000000655c68380000000000000000f290ef2 <|
  consChunk 288 0x800000000000000002b8b50b800000000000000010f03b4e800000000000000003750d47 <|
  consChunk 288 0x80000000000000000528f758800000000000000002ee61c980000000000000001663982b <|
  consChunk 288 0x8000000000000000000010a5800000000000000003721b31800000000000000006143b52 <|
  0x80000000000027fafb58e49180000000000003201e3b5939800000000000000000b0a85e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5946` pass. -/
theorem node5946_first : firstCheck 5946 node5946 = true := by
  cega

/-- The fields `13` to `24` of the node `5946` pass. -/
theorem node5946_second : fieldsCheck 13 12 5946 node5946 = true := by
  cega

/-- The stored value of the node `5947`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5947 : ℕ :=
  consChunk 288 0x800000000000000000006352800000000000000000003e5b7ffffffffffffffffffbe3f4 <|
  consChunk 288 0x80000000000000000000351a7fffffffffffffffffffb01b7fffffffffffffffffffc189 <|
  consChunk 288 0x7fffffffffffffffffffdd3d8000000000000000000025687fffffffffffffffffffcb51 <|
  consChunk 288 0x8000000000000000000013f97fffffffffffffffffffe494800000000000000000002978 <|
  consChunk 288 0x7fffffffffffffffffffeaef7ffffffffffffffffffffc83800000000000000000001a8f <|
  consChunk 288 0x7ffffffffffffffffffff24e800000000000000000000e407ffffffffffffffffffff934 <|
  consChunk 288 0x8000000000000000000004c5800000000000000000000fa57ffffffffffffffffffffeb2 <|
  consChunk 288 0x7ffffffffffffffffffffb468000000000000000000007147ffffffffffffffffffff708 <|
  consChunk 288 0x8000000000000654a3b8e0138000000000012d20d094126b7ffffffffffffffffffffac0 <|
  consChunk 288 0x800000000000000c6fdedeb8800000000000001dff4b2aaf800000000000005fe1f8dbad <|
  consChunk 288 0x800000000000001ab9b98c9080000000000000001417319b8000000000000003c3cc5e00 <|
  consChunk 288 0x80000000000000007fe8b89f8000000000000000cb8f3fc48000000000000002776e4ca8 <|
  consChunk 288 0x8000000000000000003d224d800000000000000010fc0f6d80000000000000000e10e6fc <|
  consChunk 288 0x8000000000000000045ef48f8000000000000000055db77880000000000000000a39494d <|
  consChunk 288 0x800000000000000000a4d50e80000000000000001064200d800000000000000001406a4e <|
  consChunk 288 0x8000000000000000048ec1b18000000000000000020fdab58000000000000000151b722e <|
  consChunk 288 0x800000000000000000000f608000000000000000030a0a65800000000000000005896b74 <|
  0x80000000000027b746bd5046800000000000031589fff970800000000000000000ac6ff5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5947` pass. -/
theorem node5947_first : firstCheck 5947 node5947 = true := by
  cega

/-- The fields `13` to `24` of the node `5947` pass. -/
theorem node5947_second : fieldsCheck 13 12 5947 node5947 = true := by
  cega

/-- The stored value of the node `5948`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5948 : ℕ :=
  consChunk 288 0x80000000000000000000112d7fffffffffffffffffffe6c17ffffffffffffffffffc575d <|
  consChunk 288 0x7ffffffffffffffffffff4df7ffffffffffffffffffff506800000000000000000000b5d <|
  consChunk 288 0x80000000000000000000121d80000000000000000000105f800000000000000000000466 <|
  consChunk 288 0x7ffffffffffffffffffffc2b800000000000000000000a3c7ffffffffffffffffffffa5d <|
  consChunk 288 0x8000000000000000000006767ffffffffffffffffffffba37ffffffffffffffffffffa30 <|
  consChunk 288 0x8000000000000000000006f47ffffffffffffffffffffef18000000000000000000005a1 <|
  consChunk 288 0x7ffffffffffffffffffff9e17ffffffffffffffffffffcbd7ffffffffffffffffffffde2 <|
  consChunk 288 0x8000000000000000000000437ffffffffffffffffffffc07800000000000000000000153 <|
  consChunk 288 0x800000000000062993ca56a9800000000001254a1e83a89b8000000000000000000003cb <|
  consChunk 288 0x800000000000000c2b596c49800000000000001d1f0a8233800000000000005d95069b1f <|
  consChunk 288 0x800000000000001a0e2aa22c800000000000000011cbb8ca8000000000000003a2555537 <|
  consChunk 288 0x80000000000000007a4cef798000000000000000c7f4b655800000000000000260efb7b5 <|
  consChunk 288 0x80000000000000000043ff568000000000000000107c18b880000000000000000dc56f88 <|
  consChunk 288 0x8000000000000000045deb9e800000000000000004f6d98280000000000000000943535c <|
  consChunk 288 0x80000000000000000079832080000000000000001004f43f800000000000000000fb7a23 <|
  consChunk 288 0x8000000000000000046aed958000000000000000021b40af8000000000000000143c05c5 <|
  consChunk 288 0x800000000000000000000e31800000000000000002f12c3880000000000000000566e343 <|
  0x8000000000002774bbfe4203800000000000030b35c66241800000000000000000a838be

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5948` pass. -/
theorem node5948_first : firstCheck 5948 node5948 = true := by
  cega

/-- The fields `13` to `24` of the node `5948` pass. -/
theorem node5948_second : fieldsCheck 13 12 5948 node5948 = true := by
  cega

/-- The stored value of the node `5949`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5949 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffcd817fffffffffffffffffff9e487ffffffffffffffffffcbb94 <|
  consChunk 288 0x7fffffffffffffffffffc011800000000000000000002dd6800000000000000000004826 <|
  consChunk 288 0x800000000000000000003d7e7ffffffffffffffffffffef380000000000000000000335e <|
  consChunk 288 0x7fffffffffffffffffffe89f8000000000000000000029267fffffffffffffffffffd3a3 <|
  consChunk 288 0x800000000000000000001d127ffffffffffffffffffffaf67fffffffffffffffffffdf96 <|
  consChunk 288 0x8000000000000000000017e27ffffffffffffffffffff259800000000000000000000fcc <|
  consChunk 288 0x7ffffffffffffffffffff0fa7fffffffffffffffffffed347ffffffffffffffffffffd3d <|
  consChunk 288 0x8000000000000000000004607ffffffffffffffffffff2fa8000000000000000000009cb <|
  consChunk 288 0x80000000000005ff3ceaeb5c8000000000011d86b59234a7800000000000000000000b34 <|
  consChunk 288 0x800000000000000c05616935800000000000001c6a8da12d800000000000005b7a63b092 <|
  consChunk 288 0x800000000000001965ebbe1e800000000000000023dad09780000000000000039d1495c3 <|
  consChunk 288 0x80000000000000007d08cb398000000000000000d0d80edc80000000000000025c415947 <|
  consChunk 288 0x800000000000000000642f1f800000000000000015bcd60c8000000000000000108da463 <|
  consChunk 288 0x800000000000000005f2a34580000000000000000546a3f180000000000000000ca64028 <|
  consChunk 288 0x8000000000000000025875ff80000000000000000fc8cb8d800000000000000002e24ecf <|
  consChunk 288 0x800000000000000004d0bb1f8000000000000000030380b0800000000000000013ea34e6 <|
  consChunk 288 0x800000000000000000000d16800000000000000003348807800000000000000005a1f2d5 <|
  0x8000000000002731e31250558000000000000300e6f56f89800000000000000000a40f55

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5949` pass. -/
theorem node5949_first : firstCheck 5949 node5949 = true := by
  cega

/-- The fields `13` to `24` of the node `5949` pass. -/
theorem node5949_second : fieldsCheck 13 12 5949 node5949 = true := by
  cega

/-- The stored value of the node `5950`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5950 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffa4ed7fffffffffffffffffff71c77ffffffffffffffffffd048c <|
  consChunk 288 0x7fffffffffffffffffffa0ae800000000000000000004ffa800000000000000000006c83 <|
  consChunk 288 0x80000000000000000000570e7ffffffffffffffffffff447800000000000000000004f58 <|
  consChunk 288 0x7fffffffffffffffffffdd0e800000000000000000003b637fffffffffffffffffffbca2 <|
  consChunk 288 0x800000000000000000002a6d7ffffffffffffffffffffaad7fffffffffffffffffffcfd5 <|
  consChunk 288 0x8000000000000000000021d37fffffffffffffffffffead78000000000000000000015b8 <|
  consChunk 288 0x7fffffffffffffffffffebcf7fffffffffffffffffffe4017ffffffffffffffffffffced <|
  consChunk 288 0x8000000000000000000006d77fffffffffffffffffffedb0800000000000000000000ed6 <|
  consChunk 288 0x80000000000005d5a1079d0280000000000115d765ad1179800000000000000000000f89 <|
  consChunk 288 0x800000000000000be1558019800000000000001bc66878d580000000000000595e3b147e <|
  consChunk 288 0x8000000000000018bddc2c1b80000000000000003a87318280000000000000039fe1b4b4 <|
  consChunk 288 0x80000000000000008253e2c38000000000000000dbfd5cbc80000000000000025d3146a3 <|
  consChunk 288 0x8000000000000000008250bc80000000000000001c54a824800000000000000014048c91 <|
  consChunk 288 0x800000000000000007c7fa10800000000000000005df25aa800000000000000011378a14 <|
  consChunk 288 0x800000000000000004b7869680000000000000000f89e5a68000000000000000056821ca <|
  consChunk 288 0x8000000000000000056196dd80000000000000000405621b800000000000000013db1586 <|
  consChunk 288 0x800000000000000000000c0e80000000000000000394ce71800000000000000005e425b4 <|
  0x80000000000026ee83004ca980000000000002f6954f50e78000000000000000009ff56f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5950` pass. -/
theorem node5950_first : firstCheck 5950 node5950 = true := by
  cega

/-- The fields `13` to `24` of the node `5950` pass. -/
theorem node5950_second : fieldsCheck 13 12 5950 node5950 = true := by
  cega

/-- The stored value of the node `5951`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5951 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff9d637fffffffffffffffffff67497ffffffffffffffffffd2c85 <|
  consChunk 288 0x7fffffffffffffffffff9b6b80000000000000000000567d800000000000000000007319 <|
  consChunk 288 0x800000000000000000005ae57ffffffffffffffffffff1d7800000000000000000005428 <|
  consChunk 288 0x7fffffffffffffffffffdb34800000000000000000003e2c7fffffffffffffffffffb8d2 <|
  consChunk 288 0x800000000000000000002c807ffffffffffffffffffffae07fffffffffffffffffffcd53 <|
  consChunk 288 0x80000000000000000000233d7fffffffffffffffffffe98a80000000000000000000167a <|
  consChunk 288 0x7fffffffffffffffffffeb327fffffffffffffffffffe2897ffffffffffffffffffffd04 <|
  consChunk 288 0x80000000000000000000074b7fffffffffffffffffffecfd800000000000000000000fb1 <|
  consChunk 288 0x80000000000005acb41d31a78000000000010e3e994be15080000000000000000000101d <|
  consChunk 288 0x800000000000000b9f1c3a3c800000000000001b1056abf080000000000000570ab6315a <|
  consChunk 288 0x8000000000000018130faf038000000000000000428e7249800000000000000391c16f52 <|
  consChunk 288 0x800000000000000082a92b3b8000000000000000dce5e48580000000000000025417d775 <|
  consChunk 288 0x80000000000000000084b2b680000000000000001eafb624800000000000000015277e3b <|
  consChunk 288 0x8000000000000000084f81648000000000000000061d3319800000000000000012e90567 <|
  consChunk 288 0x800000000000000005a517a480000000000000000f256c008000000000000000067c72cb <|
  consChunk 288 0x80000000000000000598243280000000000000000446d0cc800000000000000013980787 <|
  consChunk 288 0x800000000000000000000b18800000000000000003b8b99e800000000000000005d43882 <|
  0x80000000000026aa740a244d80000000000002ec3ae0f1e98000000000000000009bebdb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5951` pass. -/
theorem node5951_first : firstCheck 5951 node5951 = true := by
  cega

/-- The fields `13` to `24` of the node `5951` pass. -/
theorem node5951_second : fieldsCheck 13 12 5951 node5951 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
