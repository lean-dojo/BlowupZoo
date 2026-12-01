/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0675
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5496` to `5503` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5496` to `5503`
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

* `node5496` to `node5503`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5496_first`, `_second` to `node5503_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5496`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5496 : ℕ :=
  consChunk 288 0x80000000000000007309d2d980000000000000018ec23f0b7ffffffffffffffb72dfceb8 <|
  consChunk 288 0x800000000000000044a11ebd7fffffffffffffff920508cb7fffffffffffffff82eb9b02 <|
  consChunk 288 0x7fffffffffffffffd9a647b6800000000000000035636bf37fffffffffffffffc6c208d1 <|
  consChunk 288 0x800000000000000014ec5ce77fffffffffffffffec692d7680000000000000002b048397 <|
  consChunk 288 0x7ffffffffffffffff00f1c777ffffffffffffffff0317f77800000000000000014a375d4 <|
  consChunk 288 0x7ffffffffffffffffb14e9c4800000000000000012f01e9d8000000000000000006322bc <|
  consChunk 288 0x7ffffffffffffffffccf5b0480000000000000000b1be8cf7ffffffffffffffff6fc336f <|
  consChunk 288 0x7ffffffffffffffff81c12c37ffffffffffffffffdbc82a87ffffffffffffffff3fcfc52 <|
  consChunk 288 0x8000000000022e9ab03aa43b8000000000619fba0ecc7d6f7fffffffffffffffff787c74 <|
  consChunk 288 0x800000000000033812a2c6818000000000000bf10f71c4748000000000001adb2900d70d <|
  consChunk 288 0x800000000000084f5a37ba608000000000000016058b4ebe80000000000001c0c89328e9 <|
  consChunk 288 0x800000000000003ad5319397800000000000002f509dbd61800000000000010c3249cfcf <|
  consChunk 288 0x80000000000000010309caba8000000000000002c6628a898000000000000002d80cc8a9 <|
  consChunk 288 0x800000000000000095fe958a80000000000000015ae7379e8000000000000006d4378d6a <|
  consChunk 288 0x80000000000000003e6bc2158000000000000007b780912280000000000000001d9d931f <|
  consChunk 288 0x8000000000000001a184f9ba8000000000000000467388f880000000000000061da7c614 <|
  consChunk 288 0x8000000000000000344d02bd8000000000000001034591118000000000000002efe7de7c <|
  0x80000000000080c9d88a4306800000000000224fba0afe4f80000000000000001ae6e96a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5496` pass. -/
theorem node5496_first : firstCheck 5496 node5496 = true := by
  cega

/-- The fields `13` to `24` of the node `5496` pass. -/
theorem node5496_second : fieldsCheck 13 12 5496 node5496 = true := by
  cega

/-- The stored value of the node `5497`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5497 : ℕ :=
  consChunk 288 0x800000000000000070fefc028000000000000001884bd15b7ffffffffffffffb83aed583 <|
  consChunk 288 0x8000000000000000434fa6e87fffffffffffffff93f419567fffffffffffffff85222c94 <|
  consChunk 288 0x7fffffffffffffffda7799b8800000000000000034848c017fffffffffffffffc7de8dd3 <|
  consChunk 288 0x800000000000000014812d8b7fffffffffffffffece06bf480000000000000002a2a600f <|
  consChunk 288 0x7ffffffffffffffff06c31d97ffffffffffffffff06c4ffc8000000000000000142f2324 <|
  consChunk 288 0x7ffffffffffffffffb3fee6c800000000000000012964a188000000000000000007076a0 <|
  consChunk 288 0x7ffffffffffffffffcce52a280000000000000000adb81bd7ffffffffffffffff71d8397 <|
  consChunk 288 0x7ffffffffffffffff83ff4f07ffffffffffffffffdb835597ffffffffffffffff436b59c <|
  consChunk 288 0x8000000000022aeb0a352f09800000000061059b69b5cdee7fffffffffffffffff85355a <|
  consChunk 288 0x8000000000000334209771608000000000000bda9acb18558000000000001ab7a4f61144 <|
  consChunk 288 0x8000000000000842ba1c2eb18000000000000015e065564480000000000001bd4ef0f76c <|
  consChunk 288 0x800000000000003a72764803800000000000002f1d3bec2b800000000000010a571b9cb6 <|
  consChunk 288 0x8000000000000000fdcf8eb58000000000000002c8f420468000000000000002d6ce0eac <|
  consChunk 288 0x800000000000000096c25a6980000000000000015b596a118000000000000006cb76cb88 <|
  consChunk 288 0x8000000000000000402505938000000000000007a4d0477980000000000000001fecb3de <|
  consChunk 288 0x80000000000000019dd5d9c2800000000000000046c02334800000000000000618510c67 <|
  consChunk 288 0x80000000000000003384cf33800000000000000101250b498000000000000002e91943db <|
  0x800000000000808ef5a2a2c7800000000000222e6b24a68a80000000000000001acd0c91

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5497` pass. -/
theorem node5497_first : firstCheck 5497 node5497 = true := by
  cega

/-- The fields `13` to `24` of the node `5497` pass. -/
theorem node5497_second : fieldsCheck 13 12 5497 node5497 = true := by
  cega

/-- The stored value of the node `5498`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5498 : ℕ :=
  consChunk 288 0x80000000000000006f36119780000000000000018229b2517ffffffffffffffb940cd689 <|
  consChunk 288 0x8000000000000000423186a37fffffffffffffff95ab078d7fffffffffffffff871bb5f7 <|
  consChunk 288 0x7fffffffffffffffdb1f1969800000000000000033b755e07fffffffffffffffc8cdbcdc <|
  consChunk 288 0x80000000000000001428d6707fffffffffffffffed3a42fc8000000000000000297583a5 <|
  consChunk 288 0x7ffffffffffffffff0b3c2d07ffffffffffffffff0a74000800000000000000013d415d8 <|
  consChunk 288 0x7ffffffffffffffffb5b13e680000000000000001248ca68800000000000000000744dad <|
  consChunk 288 0x7ffffffffffffffffcd5860180000000000000000aa9cf877ffffffffffffffff73f2bb7 <|
  consChunk 288 0x7ffffffffffffffff85fd7d27ffffffffffffffffdbc354b7ffffffffffffffff4682577 <|
  consChunk 288 0x800000000002273dcf3cd3b88000000000606c7c838c177b7fffffffffffffffff8af97b <|
  consChunk 288 0x800000000000033049e4e1f58000000000000bc3b8ff5e7e8000000000001a94ccdb2679 <|
  consChunk 288 0x80000000000008363f0477c88000000000000015a2887a3280000000000001b99e0e7f29 <|
  consChunk 288 0x800000000000003a00ed7577800000000000002ee73af47e800000000000010857b8412c <|
  consChunk 288 0x8000000000000000f898083f8000000000000002c7d4b36a8000000000000002d3e6e767 <|
  consChunk 288 0x80000000000000009644516980000000000000015af267698000000000000006bd0bba97 <|
  consChunk 288 0x80000000000000003ff6e0418000000000000007922e3873800000000000000020972b7d <|
  consChunk 288 0x80000000000000019a20e2af8000000000000000465096f5800000000000000611f28778 <|
  consChunk 288 0x800000000000000032bf83f78000000000000000ff0831038000000000000002e1c50e86 <|
  0x800000000000805424284ac0800000000000220d3a093d5880000000000000001ab345cb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5498` pass. -/
theorem node5498_first : firstCheck 5498 node5498 = true := by
  cega

/-- The fields `13` to `24` of the node `5498` pass. -/
theorem node5498_second : fieldsCheck 13 12 5498 node5498 = true := by
  cega

/-- The stored value of the node `5499`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5499 : ℕ :=
  consChunk 288 0x80000000000000006db4fb8880000000000000017c61d6f97ffffffffffffffba3f4c81a <|
  consChunk 288 0x8000000000000000414b6eca7fffffffffffffff9724e40f7fffffffffffffff88d2d4a4 <|
  consChunk 288 0x7fffffffffffffffdb98e815800000000000000032fd445f7fffffffffffffffc98b6ac6 <|
  consChunk 288 0x800000000000000013e508037fffffffffffffffed73ee95800000000000000028e963a8 <|
  consChunk 288 0x7ffffffffffffffff0e3c90f7ffffffffffffffff0e266e180000000000000001394b385 <|
  consChunk 288 0x7ffffffffffffffffb64d40a80000000000000001208bb608000000000000000006dc4d5 <|
  consChunk 288 0x7ffffffffffffffffce5be9f80000000000000000a8838e87ffffffffffffffff7613d7a <|
  consChunk 288 0x7ffffffffffffffff87b5b047ffffffffffffffffdc951c17ffffffffffffffff49089d8 <|
  consChunk 288 0x80000000000223917728fcdb80000000005fd46a64fd17ae7fffffffffffffffff891d91 <|
  consChunk 288 0x800000000000032caa022aa68000000000000bac36b27df68000000000001a72fdce017c <|
  consChunk 288 0x8000000000000829f5def44d8000000000000015483db45280000000000001b5a33de7b2 <|
  consChunk 288 0x80000000000000397b6192aa800000000000002eb1de3c82800000000000010626c5536b <|
  consChunk 288 0x8000000000000000f38b0a658000000000000002c2e4b1ef8000000000000002cf834771 <|
  consChunk 288 0x800000000000000094ccee8f8000000000000001593ec6688000000000000006a7641a2d <|
  consChunk 288 0x80000000000000003d96da5a80000000000000077fdb61c680000000000000001f2ace40 <|
  consChunk 288 0x80000000000000019665642080000000000000004570ae68800000000000000609f58e1c <|
  consChunk 288 0x800000000000000031fd160f8000000000000000fce9a7818000000000000002da1228e3 <|
  0x80000000000080199ca891f080000000000021ec42576aa380000000000000001a997f3f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5499` pass. -/
theorem node5499_first : firstCheck 5499 node5499 = true := by
  cega

/-- The fields `13` to `24` of the node `5499` pass. -/
theorem node5499_second : fieldsCheck 13 12 5499 node5499 = true := by
  cega

/-- The stored value of the node `5500`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5500 : ℕ :=
  consChunk 288 0x80000000000000006c734abf800000000000000176eb8ee17ffffffffffffffbb36f472d <|
  consChunk 288 0x80000000000000004096b2027fffffffffffffff9868c16b7fffffffffffffff8a4f1604 <|
  consChunk 288 0x7fffffffffffffffdbeaa0e180000000000000003254417b7fffffffffffffffca1d83bf <|
  consChunk 288 0x800000000000000013b33ab27fffffffffffffffed916dec8000000000000000288119be <|
  consChunk 288 0x7ffffffffffffffff0ff2ccf7ffffffffffffffff11da05b8000000000000000136d9b01 <|
  consChunk 288 0x7ffffffffffffffffb5f627a800000000000000011d485908000000000000000005e3b3c <|
  consChunk 288 0x7ffffffffffffffffcfdc6d080000000000000000a74c51d7ffffffffffffffff783981b <|
  consChunk 288 0x7ffffffffffffffff892f9cc7ffffffffffffffffdde57b37ffffffffffffffff4b0f433 <|
  consChunk 288 0x8000000000021fe5d1b48b6d80000000005f3d6a4f30a2837fffffffffffffffff809d56 <|
  consChunk 288 0x80000000000003295d01e9638000000000000b941ea8008d8000000000001a52715c6049 <|
  consChunk 288 0x800000000000081de546c40a8000000000000014dd6a1e5580000000000001b16a05555e <|
  consChunk 288 0x8000000000000038e57b22af800000000000002e868830968000000000000103cb214d54 <|
  consChunk 288 0x8000000000000000eecaf6408000000000000002bde1cf628000000000000002cbc0c449 <|
  consChunk 288 0x8000000000000000937e21b48000000000000001568eb28780000000000000068cc9a602 <|
  consChunk 288 0x80000000000000003a3f187e80000000000000076e0f972680000000000000001cf25939 <|
  consChunk 288 0x80000000000000019305f1fe800000000000000044cbaf21800000000000000600802475 <|
  consChunk 288 0x8000000000000000313d7aab8000000000000000fb068d6f8000000000000002d24d7fd7 <|
  0x8000000000007fdf60c68caf80000000000021cb840b80b580000000000000001a7fb891

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5500` pass. -/
theorem node5500_first : firstCheck 5500 node5500 = true := by
  cega

/-- The fields `13` to `24` of the node `5500` pass. -/
theorem node5500_second : fieldsCheck 13 12 5500 node5500 = true := by
  cega

/-- The stored value of the node `5501`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5501 : ℕ :=
  consChunk 288 0x80000000000000006b5c3b95800000000000000171b187197ffffffffffffffbc290b097 <|
  consChunk 288 0x80000000000000004002dc9b7fffffffffffffff998805a47fffffffffffffff8ba32c04 <|
  consChunk 288 0x7fffffffffffffffdc2201c5800000000000000031b724b47fffffffffffffffca92a13b <|
  consChunk 288 0x8000000000000000138d495c7fffffffffffffffed9c8e5e800000000000000028308fa4 <|
  consChunk 288 0x7ffffffffffffffff10d12967ffffffffffffffff15895ec800000000000000013567390 <|
  consChunk 288 0x7ffffffffffffffffb50256e800000000000000011a83f5d80000000000000000048fe1a <|
  consChunk 288 0x7ffffffffffffffffd1ab41c80000000000000000a6a94cb7ffffffffffffffff7a5f0a1 <|
  consChunk 288 0x7ffffffffffffffff8a7edb47ffffffffffffffffdf85b9f7ffffffffffffffff4cc083b <|
  consChunk 288 0x8000000000021c3bebc9a30a80000000005ea7784d3713847fffffffffffffffff73df18 <|
  consChunk 288 0x80000000000003266af10c168000000000000b7ba3bfd8b98000000000001a33192db110 <|
  consChunk 288 0x80000000000008120b21efd6800000000000001471ec507880000000000001ad0cf5b283 <|
  consChunk 288 0x800000000000003847851af7800000000000002e6d58287f800000000000010156d14916 <|
  consChunk 288 0x8000000000000000ea5c416f8000000000000002bd3ab91c8000000000000002caf3d030 <|
  consChunk 288 0x80000000000000009353d635800000000000000153a9325380000000000000067115f75a <|
  consChunk 288 0x80000000000000003790a89a80000000000000075cd607af80000000000000001bdbfd7f <|
  consChunk 288 0x8000000000000001908698c5800000000000000044d618d18000000000000005f640c93a <|
  consChunk 288 0x80000000000000003080a7278000000000000000f9b311458000000000000002caa2813e <|
  0x8000000000007fa52ac5831e80000000000021aadba96c8c80000000000000001a660d51

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5501` pass. -/
theorem node5501_first : firstCheck 5501 node5501 = true := by
  cega

/-- The fields `13` to `24` of the node `5501` pass. -/
theorem node5501_second : fieldsCheck 13 12 5501 node5501 = true := by
  cega

/-- The stored value of the node `5502`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5502 : ℕ :=
  consChunk 288 0x80000000000000006a535c1a80000000000000016c9682417ffffffffffffffbd174b5ac <|
  consChunk 288 0x80000000000000003f7964357fffffffffffffff9a9a85a77fffffffffffffff8ce8bec4 <|
  consChunk 288 0x7fffffffffffffffdc51d69e8000000000000000311ed9cb7fffffffffffffffcafec459 <|
  consChunk 288 0x8000000000000000136ad1cc7fffffffffffffffeda2b854800000000000000027e734e5 <|
  consChunk 288 0x7ffffffffffffffff11740f87ffffffffffffffff192d2f080000000000000001343cc57 <|
  consChunk 288 0x7ffffffffffffffffb3e7f4c8000000000000000117e8d54800000000000000000328ae2 <|
  consChunk 288 0x7ffffffffffffffffd388f0280000000000000000a62f9f27ffffffffffffffff7c7e315 <|
  consChunk 288 0x7ffffffffffffffff8bbe85b7ffffffffffffffffe1361937ffffffffffffffff4e56477 <|
  consChunk 288 0x8000000000021895b8a80c9b80000000005e1287c934328f7fffffffffffffffff6629b2 <|
  consChunk 288 0x8000000000000323b969c3838000000000000b6305d602c68000000000001a149052d0fd <|
  consChunk 288 0x80000000000008065c16ebc580000000000000140d0f614180000000000001a8a40763ac <|
  consChunk 288 0x8000000000000037a88e5d21800000000000002e654c8d2880000000000000fedaf7881c <|
  consChunk 288 0x8000000000000000e62296138000000000000002c22eaa068000000000000002cd970da1 <|
  consChunk 288 0x80000000000000009445a9c080000000000000015130e892800000000000000656b6d760 <|
  consChunk 288 0x80000000000000003638d1fc80000000000000074c08ebee80000000000000001cdaa1e4 <|
  consChunk 288 0x80000000000000018f18f3ab8000000000000000456641968000000000000005ebf0dbfa <|
  consChunk 288 0x80000000000000002fc6910e8000000000000000f90d0ccc8000000000000002c2fda5e2 <|
  0x8000000000007f6aecd561fd800000000000218a41fae37780000000000000001a4c82d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5502` pass. -/
theorem node5502_first : firstCheck 5502 node5502 = true := by
  cega

/-- The fields `13` to `24` of the node `5502` pass. -/
theorem node5502_second : fieldsCheck 13 12 5502 node5502 = true := by
  cega

/-- The stored value of the node `5503`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5503 : ℕ :=
  consChunk 288 0x8000000000000000693acb168000000000000001677bb6467ffffffffffffffbe0386a5a <|
  consChunk 288 0x80000000000000003ee29b5d7fffffffffffffff9bb94a747fffffffffffffff8e3acbab <|
  consChunk 288 0x7fffffffffffffffdc8dd77580000000000000003083edcf7fffffffffffffffcb76f0aa <|
  consChunk 288 0x800000000000000013430c4d7fffffffffffffffedb1fc6880000000000000002793a2c6 <|
  consChunk 288 0x7ffffffffffffffff127fa3d7ffffffffffffffff1cbdef780000000000000001329a067 <|
  consChunk 288 0x7ffffffffffffffffb322ea580000000000000001151cf518000000000000000001f924a <|
  consChunk 288 0x7ffffffffffffffffd53329a80000000000000000a56effb7ffffffffffffffff7e908e5 <|
  consChunk 288 0x7ffffffffffffffff8d0b4467ffffffffffffffffe2b3dcd7ffffffffffffffff500d6c3 <|
  consChunk 288 0x80000000000214f5a306766e80000000005d7e860be76f2f7fffffffffffffffff5aebe7 <|
  consChunk 288 0x80000000000003211107e15d8000000000000b4a83f8b03e80000000000019f63490f64f <|
  consChunk 288 0x80000000000007fac5dbe7f98000000000000013aa38660180000000000001a43dd70049 <|
  consChunk 288 0x80000000000000370b7ac5cc800000000000002e62a728c780000000000000fc61fb328b <|
  consChunk 288 0x8000000000000000e1f5bb3e8000000000000002c9757c5b8000000000000002d1a01ba3 <|
  consChunk 288 0x8000000000000000954357ae80000000000000014f38082080000000000000063d691093 <|
  consChunk 288 0x80000000000000003576824280000000000000073b6ed6cd80000000000000001f18b06d <|
  consChunk 288 0x80000000000000018e57962c800000000000000045d2226c8000000000000005e1f0832e <|
  consChunk 288 0x80000000000000002f0f2e1a8000000000000000f8ce65128000000000000002bb2f6e95 <|
  0x8000000000007f30a19762958000000000002169b45880d180000000000000001a331b00

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5503` pass. -/
theorem node5503_first : firstCheck 5503 node5503 = true := by
  cega

/-- The fields `13` to `24` of the node `5503` pass. -/
theorem node5503_second : fieldsCheck 13 12 5503 node5503 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
