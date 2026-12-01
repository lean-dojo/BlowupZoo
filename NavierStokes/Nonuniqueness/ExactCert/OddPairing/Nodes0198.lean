/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0186
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1584` to `1591` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1584` to `1591`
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

* `node1584` to `node1591`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1584_first`, `_second` to `node1591_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1584`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1584 : ℕ :=
  consChunk 288 0x80000000000000001258c39f80000000000000006366be407fffffffffffffffa773dc4e <|
  consChunk 288 0x80000000000000000ef295817fffffffffffffffebada3667fffffffffffffffe414fc71 <|
  consChunk 288 0x7ffffffffffffffff74da51e80000000000000000801308e7ffffffffffffffff43a7a5d <|
  consChunk 288 0x800000000000000004243be47ffffffffffffffffb87341f8000000000000000084fdaa1 <|
  consChunk 288 0x7ffffffffffffffffc94f0627ffffffffffffffffcdeb9a380000000000000000424e705 <|
  consChunk 288 0x7ffffffffffffffffeedf684800000000000000003c2b1a17fffffffffffffffffefa335 <|
  consChunk 288 0x7fffffffffffffffff9434028000000000000000024cf9ad7ffffffffffffffffe17cc47 <|
  consChunk 288 0x7ffffffffffffffffe561ed67fffffffffffffffff8e2ccb7ffffffffffffffffd9cfc69 <|
  consChunk 288 0x80000000000000001cd6bbbb800000000000000019724f1b7fffffffffffffffffe61026 <|
  consChunk 288 0x800000000000000013fdcdd48000000000000000169e978d80000000000000001bb7d6d3 <|
  consChunk 288 0x800000000000000001aa24e780000000000000000ee777198000000000000000120766c6 <|
  consChunk 288 0x8000000000000000066ff8e88000000000000000097f3c8580000000000000000bd2f3a6 <|
  consChunk 288 0x80000000000000000002c77d800000000000000004b1cb138000000000000000026a59e1 <|
  consChunk 288 0x800000000000000000fdf01a800000000000000000ae8ffa800000000000000003679791 <|
  consChunk 288 0x800000000000000001abea31800000000000000000020c2a800000000000000001e1dabd <|
  consChunk 288 0x80000000000000000095ced38000000000000000007269fb80000000000000000087193d <|
  consChunk 288 0x80000000000000000a401c748000000000000000005a3b648000000000000000001d2d24 <|
  0x80000000000001f98c3e298f80000000000000f6cebae0a48000000000000001a68d5d70

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1584` pass. -/
theorem node1584_first : firstCheck 1584 node1584 = true := by
  cega

/-- The fields `13` to `24` of the node `1584` pass. -/
theorem node1584_second : fieldsCheck 13 12 1584 node1584 = true := by
  cega

/-- The stored value of the node `1585`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1585 : ℕ :=
  consChunk 288 0x800000000000000011d0526a800000000000000061880a667fffffffffffffffa920fe75 <|
  consChunk 288 0x80000000000000000e84cb747fffffffffffffffec34ae797fffffffffffffffe4bfd154 <|
  consChunk 288 0x7ffffffffffffffff7995f2d800000000000000007d0c7727ffffffffffffffff4959637 <|
  consChunk 288 0x8000000000000000040155f27ffffffffffffffffbb5df398000000000000000080a64c8 <|
  consChunk 288 0x7ffffffffffffffffcb7a45e7ffffffffffffffffceaf3bd800000000000000003fba7c4 <|
  consChunk 288 0x7fffffffffffffffff01d890800000000000000003a7baa37ffffffffffffffffff941aa <|
  consChunk 288 0x7fffffffffffffffff8db7f68000000000000000023566b37ffffffffffffffffe1f072a <|
  consChunk 288 0x7ffffffffffffffffe60ad6a7fffffffffffffffff87c1697ffffffffffffffffdae8d5a <|
  consChunk 288 0x800000000000000019b9bec48000000000000000184124587fffffffffffffffffed4c54 <|
  consChunk 288 0x80000000000000000d83aa6a800000000000000010d8f6358000000000000000170c95e7 <|
  consChunk 288 0x800000000000000000df003680000000000000000877f38980000000000000000b02cb84 <|
  consChunk 288 0x800000000000000002d3c00a80000000000000000448a98b800000000000000005b82638 <|
  consChunk 288 0x800000000000000000155275800000000000000001f0d3b5800000000000000000f59bd2 <|
  consChunk 288 0x800000000000000000ab6a6c8000000000000000001d01f0800000000000000001791bd8 <|
  consChunk 288 0x800000000000000000c595008000000000000000001cd5b28000000000000000008e4915 <|
  consChunk 288 0x800000000000000000205c928000000000000000006b12ac800000000000000000128f1a <|
  consChunk 288 0x80000000000000000a14f6d88000000000000000000c97648000000000000000003cb128 <|
  0x80000000000001faa956f2df80000000000000f4d7ee25158000000000000001a66e9527

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1585` pass. -/
theorem node1585_first : firstCheck 1585 node1585 = true := by
  cega

/-- The fields `13` to `24` of the node `1585` pass. -/
theorem node1585_second : fieldsCheck 13 12 1585 node1585 = true := by
  cega

/-- The stored value of the node `1586`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1586 : ℕ :=
  consChunk 288 0x800000000000000011456fe680000000000000005fabd08e7fffffffffffffffaacbebdd <|
  consChunk 288 0x80000000000000000e1516fa7fffffffffffffffecbd76c17fffffffffffffffe56c31d7 <|
  consChunk 288 0x7ffffffffffffffff7e6e5c38000000000000000079ff5c47ffffffffffffffff4f27e4d <|
  consChunk 288 0x800000000000000003ddac9f7ffffffffffffffffbe5ef22800000000000000007c35a68 <|
  consChunk 288 0x7ffffffffffffffffcdb5b7d7ffffffffffffffffcf6eebb800000000000000003d136d9 <|
  consChunk 288 0x7fffffffffffffffff16952c8000000000000000038c5364800000000000000000036768 <|
  consChunk 288 0x7fffffffffffffffff86bc338000000000000000021d1f337ffffffffffffffffe2619b8 <|
  consChunk 288 0x7ffffffffffffffffe6b5c357fffffffffffffffff80d24f7ffffffffffffffffdc06e1a <|
  consChunk 288 0x800000000000000049c1e4d2800000000000000044ba72437ffffffffffffffffff4ee49 <|
  consChunk 288 0x8000000000000000258a335b80000000000000002ffaa8b3800000000000000041ff0623 <|
  consChunk 288 0x800000000000000002890b43800000000000000015f427a480000000000000001e44189e <|
  consChunk 288 0x800000000000000007692f4e80000000000000000be8282c80000000000000001089daf9 <|
  consChunk 288 0x8000000000000000003b68fe80000000000000000517510e800000000000000002ad73a2 <|
  consChunk 288 0x800000000000000001e3b89f8000000000000000004d8bfb800000000000000003e50907 <|
  consChunk 288 0x800000000000000001ee574d80000000000000000051a025800000000000000001810907 <|
  consChunk 288 0x800000000000000000431eff80000000000000000132c7d980000000000000000031a610 <|
  consChunk 288 0x800000000000000009ea779d800000000000000000250b1c800000000000000000aab384 <|
  0x80000000000001fb75c17a1780000000000000f2dd35fc428000000000000001a65c52c2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1586` pass. -/
theorem node1586_first : firstCheck 1586 node1586 = true := by
  cega

/-- The fields `13` to `24` of the node `1586` pass. -/
theorem node1586_second : fieldsCheck 13 12 1586 node1586 = true := by
  cega

/-- The stored value of the node `1587`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1587 : ℕ :=
  consChunk 288 0x800000000000000010c60aff80000000000000005de037a97fffffffffffffffac6770cb <|
  consChunk 288 0x80000000000000000dae82307fffffffffffffffed3c548f7fffffffffffffffe60d8ff7 <|
  consChunk 288 0x7ffffffffffffffff82d05da8000000000000000077231e27ffffffffffffffff547668a <|
  consChunk 288 0x800000000000000003bd5a597ffffffffffffffffc10d4ea80000000000000000782da4d <|
  consChunk 288 0x7ffffffffffffffffcfb4ca27ffffffffffffffffd02e419800000000000000003ab30e2 <|
  consChunk 288 0x7fffffffffffffffff288d87800000000000000003731acd8000000000000000000be296 <|
  consChunk 288 0x7fffffffffffffffff81311d8000000000000000020769f07ffffffffffffffffe2d33c9 <|
  consChunk 288 0x7ffffffffffffffffe7554247fffffffffffffffff7b533b7ffffffffffffffffdd0d96c <|
  consChunk 288 0x8000000000000000852b756180000000000000007a0be9217ffffffffffffffffffb5c1b <|
  consChunk 288 0x80000000000000004812111280000000000000005a308218800000000000000078fa3ce4 <|
  consChunk 288 0x800000000000000005484a6f80000000000000002c0f4a6b80000000000000003bbe2a8b <|
  consChunk 288 0x800000000000000010579d8780000000000000001a010eff8000000000000000234ccf51 <|
  consChunk 288 0x80000000000000000055b43680000000000000000b802c4d80000000000000000622872e <|
  consChunk 288 0x800000000000000003a351d0800000000000000001170139800000000000000008a37ee8 <|
  consChunk 288 0x8000000000000000042c669f80000000000000000074f911800000000000000003ee2389 <|
  consChunk 288 0x800000000000000000dfea98800000000000000002243289800000000000000000c9ed73 <|
  consChunk 288 0x800000000000000009c09c688000000000000000008f17fd8000000000000000010c3218 <|
  0x80000000000002057e23d39d80000000000000f0dc6afe988000000000000001a65a9f93

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1587` pass. -/
theorem node1587_first : firstCheck 1587 node1587 = true := by
  cega

/-- The fields `13` to `24` of the node `1587` pass. -/
theorem node1587_second : fieldsCheck 13 12 1587 node1587 = true := by
  cega

/-- The stored value of the node `1588`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1588 : ℕ :=
  consChunk 288 0x8000000000000000105d9a3580000000000000005c30e91e7fffffffffffffffade8b4db <|
  consChunk 288 0x80000000000000000d5a225f7fffffffffffffffeda7b0ed7fffffffffffffffe6999483 <|
  consChunk 288 0x7ffffffffffffffff8642f808000000000000000074a55ef7ffffffffffffffff58c3f17 <|
  consChunk 288 0x800000000000000003a3bd5e7ffffffffffffffffc312c458000000000000000074f9312 <|
  consChunk 288 0x7ffffffffffffffffd1388597ffffffffffffffffd0f02ba8000000000000000038e341c <|
  consChunk 288 0x7fffffffffffffffff34c7d18000000000000000035e38b580000000000000000010e6d0 <|
  consChunk 288 0x7fffffffffffffffff7ead93800000000000000001f6f9347ffffffffffffffffe347c29 <|
  consChunk 288 0x7ffffffffffffffffe7de3887fffffffffffffffff78de637ffffffffffffffffdde5a2e <|
  consChunk 288 0x80000000000000009af1082780000000000000008c35e3f47fffffffffffffffffff450a <|
  consChunk 288 0x80000000000000005891310780000000000000006ca0a56680000000000000008e9d6c66 <|
  consChunk 288 0x800000000000000006d8dcbf8000000000000000387bf24c80000000000000004b11ddad <|
  consChunk 288 0x8000000000000000163a45c9800000000000000022eb975f80000000000000002e833398 <|
  consChunk 288 0x8000000000000000004e8d4080000000000000000fdd10c18000000000000000087907d4 <|
  consChunk 288 0x80000000000000000478750d800000000000000001d2a80e80000000000000000bc74b3e <|
  consChunk 288 0x800000000000000005a42bfd80000000000000000069ccfe800000000000000005d3ae00 <|
  consChunk 288 0x80000000000000000174a2638000000000000000027821518000000000000000015d6260 <|
  consChunk 288 0x8000000000000000099762e2800000000000000000f3215f80000000000000000110c4fd <|
  0x8000000000000223192bb62980000000000000eed5c838ce8000000000000001a669740c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1588` pass. -/
theorem node1588_first : firstCheck 1588 node1588 = true := by
  cega

/-- The fields `13` to `24` of the node `1588` pass. -/
theorem node1588_second : fieldsCheck 13 12 1588 node1588 = true := by
  cega

/-- The stored value of the node `1589`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1589 : ℕ :=
  consChunk 288 0x80000000000000001012a96980000000000000005aa48fac7fffffffffffffffaf498ee5 <|
  consChunk 288 0x80000000000000000d1d27cf7fffffffffffffffedfa11b77fffffffffffffffe70a5498 <|
  consChunk 288 0x7ffffffffffffffff88812bb8000000000000000072a03d77ffffffffffffffff5bc6cbc <|
  consChunk 288 0x80000000000000000392bfdf7ffffffffffffffffc43e1d98000000000000000072d563d <|
  consChunk 288 0x7ffffffffffffffffd21cfa07ffffffffffffffffd1b65198000000000000000037ce44f <|
  consChunk 288 0x7fffffffffffffffff39919a8000000000000000034ee822800000000000000000116f31 <|
  consChunk 288 0x7fffffffffffffffff80184f800000000000000001ed57997ffffffffffffffffe3c0874 <|
  consChunk 288 0x7ffffffffffffffffe84a4097fffffffffffffffff7a5d1d7ffffffffffffffffde81afb <|
  consChunk 288 0x80000000000000007920f31e80000000000000006c3e89347fffffffffffffffffffe93f <|
  consChunk 288 0x800000000000000049736bd38000000000000000581aae5f80000000000000007113cc9e <|
  consChunk 288 0x800000000000000005f06c27800000000000000031019c2080000000000000003fa1772e <|
  consChunk 288 0x80000000000000001438cd2480000000000000001f4fd7be800000000000000028ef695d <|
  consChunk 288 0x8000000000000000002bbf9880000000000000000e966a9e800000000000000007c3e8bb <|
  consChunk 288 0x800000000000000003b39e5e800000000000000001e5d4f280000000000000000abaa37c <|
  consChunk 288 0x8000000000000000052070b0800000000000000000393dbf800000000000000005a1a936 <|
  consChunk 288 0x80000000000000000186af91800000000000000001e9697e800000000000000001727394 <|
  consChunk 288 0x8000000000000000096ec8bb800000000000000000feb464800000000000000000b4ae32 <|
  0x8000000000000228c2e3c7e280000000000000eccefd30828000000000000001a67f0e00

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1589` pass. -/
theorem node1589_first : firstCheck 1589 node1589 = true := by
  cega

/-- The fields `13` to `24` of the node `1589` pass. -/
theorem node1589_second : fieldsCheck 13 12 1589 node1589 = true := by
  cega

/-- The stored value of the node `1590`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1590 : ℕ :=
  consChunk 288 0x80000000000000000fe582768000000000000000593b75b07fffffffffffffffb089cb5b <|
  consChunk 288 0x80000000000000000cf7cd8e7fffffffffffffffee33392a7fffffffffffffffe75f88b4 <|
  consChunk 288 0x7ffffffffffffffff8988185800000000000000007114f797ffffffffffffffff5d7ba6e <|
  consChunk 288 0x8000000000000000038a73aa7ffffffffffffffffc48d4548000000000000000071c500a <|
  consChunk 288 0x7ffffffffffffffffd2609967ffffffffffffffffd280c0b800000000000000003776077 <|
  consChunk 288 0x7fffffffffffffffff36d89b8000000000000000034536ba8000000000000000000d7393 <|
  consChunk 288 0x7fffffffffffffffff8578d5800000000000000001ea97477ffffffffffffffffe43d8cb <|
  consChunk 288 0x7ffffffffffffffffe898fb47fffffffffffffffff7fd83e7ffffffffffffffffdee11e1 <|
  consChunk 288 0x80000000000000003ba7568280000000000000003489f0f97ffffffffffffffffffd40fb <|
  consChunk 288 0x8000000000000000274a642880000000000000002d9bf8a0800000000000000038c6ad99 <|
  consChunk 288 0x8000000000000000034e768e80000000000000001be7e447800000000000000022f57bfa <|
  consChunk 288 0x80000000000000000c05229580000000000000001232c39b80000000000000001731947e <|
  consChunk 288 0x80000000000000000009c878800000000000000008c107a58000000000000000049b2761 <|
  consChunk 288 0x800000000000000001f824e080000000000000000141617c8000000000000000066061e7 <|
  consChunk 288 0x8000000000000000031115be8000000000000000000b2094800000000000000003839b73 <|
  consChunk 288 0x80000000000000000108087d800000000000000000ede7f2800000000000000000f83238 <|
  consChunk 288 0x80000000000000000946cbaa800000000000000000a879d880000000000000000043ee82 <|
  0x80000000000001ffa1c6ed8380000000000000eae25c449a8000000000000001a66c33ab

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1590` pass. -/
theorem node1590_first : firstCheck 1590 node1590 = true := by
  cega

/-- The fields `13` to `24` of the node `1590` pass. -/
theorem node1590_second : fieldsCheck 13 12 1590 node1590 = true := by
  cega

/-- The stored value of the node `1591`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1591 : ℕ :=
  consChunk 288 0x80000000000000000fd0365f800000000000000057ef8ae27fffffffffffffffb1af22e3 <|
  consChunk 288 0x80000000000000000ce5609d7fffffffffffffffee581e667fffffffffffffffe79e8607 <|
  consChunk 288 0x7ffffffffffffffff89968f2800000000000000006fec0747ffffffffffffffff5e25307 <|
  consChunk 288 0x8000000000000000038915ce7ffffffffffffffffc42cf8a800000000000000007190ca4 <|
  consChunk 288 0x7ffffffffffffffffd22400e7ffffffffffffffffd34df268000000000000000037b465b <|
  consChunk 288 0x7fffffffffffffffff2e27f980000000000000000340068380000000000000000005e637 <|
  consChunk 288 0x7fffffffffffffffff8df97b800000000000000001ed540e7ffffffffffffffffe4bd83c <|
  consChunk 288 0x7ffffffffffffffffe8d00c67fffffffffffffffff8879dc7ffffffffffffffffdf0ff5c <|
  consChunk 288 0x8000000000000000155a603080000000000000001328e0f67ffffffffffffffffff7fb41 <|
  consChunk 288 0x80000000000000000e737acb80000000000000001055e07d8000000000000000144b4fa9 <|
  consChunk 288 0x8000000000000000011ef1c680000000000000000ac6d16a80000000000000000ce15202 <|
  consChunk 288 0x80000000000000000474639b80000000000000000678437f800000000000000007f8be21 <|
  consChunk 288 0x800000000000000000047b4180000000000000000338d5958000000000000000019e3c41 <|
  consChunk 288 0x800000000000000000b5c5ec8000000000000000006def978000000000000000025853c5 <|
  consChunk 288 0x8000000000000000012e60688000000000000000000551168000000000000000013c3641 <|
  consChunk 288 0x80000000000000000062815e800000000000000000559eaa800000000000000000541a98 <|
  consChunk 288 0x8000000000000000091f696f80000000000000000037d1958000000000000000001bd14b <|
  0x8000000000000203a8591f0c80000000000000e90b7f45b88000000000000001a637d703

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1591` pass. -/
theorem node1591_first : firstCheck 1591 node1591 = true := by
  cega

/-- The fields `13` to `24` of the node `1591` pass. -/
theorem node1591_second : fieldsCheck 13 12 1591 node1591 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
