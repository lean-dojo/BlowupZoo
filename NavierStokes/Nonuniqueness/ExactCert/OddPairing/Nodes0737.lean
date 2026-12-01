/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0725
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5896` to `5903` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5896` to `5903`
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

* `node5896` to `node5903`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5896_first`, `_second` to `node5903_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5896`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5896 : ℕ :=
  consChunk 288 0x80000000000000000000ffb380000000000000000006c15b7fffffffffffffffffdc9327 <|
  consChunk 288 0x8000000000000000000007f37ffffffffffffffffffede397ffffffffffffffffffef0ea <|
  consChunk 288 0x800000000000000000008a5880000000000000000000edff7ffffffffffffffffffff5ce <|
  consChunk 288 0x7fffffffffffffffffffe73a800000000000000000007c4d7fffffffffffffffffffdfcb <|
  consChunk 288 0x800000000000000000004ef27fffffffffffffffffff92437fffffffffffffffffffb3e0 <|
  consChunk 288 0x800000000000000000006c9280000000000000000000142e8000000000000000000059b7 <|
  consChunk 288 0x7fffffffffffffffffff9d107fffffffffffffffffffd07f7fffffffffffffffffffc094 <|
  consChunk 288 0x7fffffffffffffffffffeef47fffffffffffffffffffab177ffffffffffffffffffff9bc <|
  consChunk 288 0x80000000000011d3e065a0f380000000000350d8bf9d8204800000000000000000003cda <|
  consChunk 288 0x8000000000000023846db16e80000000000000542ec716b1800000000000010f8e54b52b <|
  consChunk 288 0x800000000000004b7ac4ad938000000000000000464b0e56800000000000000a8babcbf5 <|
  consChunk 288 0x800000000000000165cfbe9a800000000000000257963b0b8000000000000006e7038239 <|
  consChunk 288 0x800000000000000000e52a5b8000000000000000374363fe80000000000000002c1b2884 <|
  consChunk 288 0x80000000000000000eb4975a80000000000000000ec4f5b180000000000000001e68a65a <|
  consChunk 288 0x80000000000000000392add280000000000000002e86a4938000000000000000054e5bd7 <|
  consChunk 288 0x80000000000000000d9cfc0b800000000000000007374d2280000000000000003a89f756 <|
  consChunk 288 0x8000000000000000000154ca8000000000000000090ca3cb80000000000000000fdbc225 <|
  0x800000000000339eb1ce5c5d80000000000005392627ccaa800000000000000001ca7ded

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5896` pass. -/
theorem node5896_first : firstCheck 5896 node5896 = true := by
  cega

/-- The fields `13` to `24` of the node `5896` pass. -/
theorem node5896_second : fieldsCheck 13 12 5896 node5896 = true := by
  cega

/-- The stored value of the node `5897`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5897 : ℕ :=
  consChunk 288 0x80000000000000000000337980000000000000000005a3cc7fffffffffffffffffdec65f <|
  consChunk 288 0x7fffffffffffffffffff6e447fffffffffffffffffff8cdc7fffffffffffffffffffad4f <|
  consChunk 288 0x8000000000000000000103d780000000000000000000b355800000000000000000007db4 <|
  consChunk 288 0x7fffffffffffffffffffafa180000000000000000000d11b7fffffffffffffffffff70d6 <|
  consChunk 288 0x800000000000000000008d647fffffffffffffffffff94777fffffffffffffffffff69dc <|
  consChunk 288 0x80000000000000000000998a7fffffffffffffffffffeee58000000000000000000073c2 <|
  consChunk 288 0x7fffffffffffffffffff86f47fffffffffffffffffffa5807fffffffffffffffffffc12f <|
  consChunk 288 0x7ffffffffffffffffffffb937fffffffffffffffffff944b8000000000000000000012a6 <|
  consChunk 288 0x8000000000001189fbc3f153800000000003432d76ea29e980000000000000000000501d <|
  consChunk 288 0x80000000000000231b7ecdad8000000000000052e9fc89c3800000000000010b818394f3 <|
  consChunk 288 0x800000000000004a4a9f1a7480000000000000005931cc23800000000000000a767c1bfa <|
  consChunk 288 0x8000000000000001676478d380000000000000025ccf34fc8000000000000006d8ad5ae3 <|
  consChunk 288 0x800000000000000000f9849b80000000000000003cb726f480000000000000002edc81d9 <|
  consChunk 288 0x80000000000000001027d72d80000000000000000f32e07880000000000000002226f973 <|
  consChunk 288 0x800000000000000005a2899180000000000000002de87ffb8000000000000000078db4ab <|
  consChunk 288 0x80000000000000000e0cf290800000000000000007ff862580000000000000003a03154b <|
  consChunk 288 0x8000000000000000000144e78000000000000000095711b880000000000000000fe6e39b <|
  0x8000000000003368ab4b8b67800000000000052e292189bb800000000000000001c38833

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5897` pass. -/
theorem node5897_first : firstCheck 5897 node5897 = true := by
  cega

/-- The fields `13` to `24` of the node `5897` pass. -/
theorem node5897_second : fieldsCheck 13 12 5897 node5897 = true := by
  cega

/-- The stored value of the node `5898`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5898 : ℕ :=
  consChunk 288 0x8000000000000000000012518000000000000000000537ac7fffffffffffffffffe04888 <|
  consChunk 288 0x7fffffffffffffffffff5ba47fffffffffffffffffffac667fffffffffffffffffffcf75 <|
  consChunk 288 0x800000000000000000010d2180000000000000000000a36a800000000000000000008de3 <|
  consChunk 288 0x7fffffffffffffffffffaa3980000000000000000000d6227fffffffffffffffffff6506 <|
  consChunk 288 0x8000000000000000000091967fffffffffffffffffff990f7fffffffffffffffffff6433 <|
  consChunk 288 0x800000000000000000009a8a7fffffffffffffffffffe9b4800000000000000000007330 <|
  consChunk 288 0x7fffffffffffffffffff88477fffffffffffffffffffa2687fffffffffffffffffffc3ce <|
  consChunk 288 0x7ffffffffffffffffffffdc77fffffffffffffffffff951c8000000000000000000015e9 <|
  consChunk 288 0x80000000000011410bdfb517800000000003359b3ed7e9dc800000000000000000005008 <|
  consChunk 288 0x800000000000002288fecf5a800000000000005192664b4a800000000000010724787364 <|
  consChunk 288 0x8000000000000049155d0ff3800000000000000059120a57800000000000000a4c9c2292 <|
  consChunk 288 0x8000000000000001629607ce8000000000000002540535228000000000000006bdeddb43 <|
  consChunk 288 0x800000000000000000ed3ec180000000000000003c68083680000000000000002e710a86 <|
  consChunk 288 0x80000000000000000fe8528b80000000000000000f22862a8000000000000000221ad489 <|
  consChunk 288 0x800000000000000005c4649880000000000000002d1dc8ce800000000000000007cf0a12 <|
  consChunk 288 0x80000000000000000df7a5d5800000000000000007d30c3080000000000000003936283d <|
  consChunk 288 0x8000000000000000000135a480000000000000000949398580000000000000000f91cad7 <|
  0x800000000000333238d19a098000000000000523226581e9800000000000000001bca45c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5898` pass. -/
theorem node5898_first : firstCheck 5898 node5898 = true := by
  cega

/-- The fields `13` to `24` of the node `5898` pass. -/
theorem node5898_second : fieldsCheck 13 12 5898 node5898 = true := by
  cega

/-- The stored value of the node `5899`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5899 : ℕ :=
  consChunk 288 0x8000000000000000000093a28000000000000000000574447fffffffffffffffffe12220 <|
  consChunk 288 0x7fffffffffffffffffffc94b7fffffffffffffffffff43fe7fffffffffffffffffff5f08 <|
  consChunk 288 0x80000000000000000000abe080000000000000000000bc23800000000000000000002c56 <|
  consChunk 288 0x7fffffffffffffffffffd470800000000000000000008f677fffffffffffffffffffb766 <|
  consChunk 288 0x800000000000000000005e757fffffffffffffffffff9fed7fffffffffffffffffff9f7a <|
  consChunk 288 0x8000000000000000000071c98000000000000000000002ff800000000000000000005961 <|
  consChunk 288 0x7fffffffffffffffffff9fd77fffffffffffffffffffc5377fffffffffffffffffffc856 <|
  consChunk 288 0x7ffffffffffffffffffff6157fffffffffffffffffffac55800000000000000000000499 <|
  consChunk 288 0x80000000000010f922ee262b800000000003282603a70153800000000000000000003d92 <|
  consChunk 288 0x8000000000000021ce508741800000000000005029278fb880000000000001027d06681f <|
  consChunk 288 0x8000000000000047db84cd81800000000000000045a246f5800000000000000a0df523bc <|
  consChunk 288 0x800000000000000156e6538780000000000000023cc45fc0800000000000000696210d27 <|
  consChunk 288 0x800000000000000000c86ff4800000000000000035fb47eb80000000000000002aaa56c6 <|
  consChunk 288 0x80000000000000000e00f40d80000000000000000e73a52c80000000000000001e04022b <|
  consChunk 288 0x800000000000000003dcf94a80000000000000002c323b3c800000000000000005d62ee9 <|
  consChunk 288 0x80000000000000000d4410c2800000000000000006c383ef800000000000000038089e8f <|
  consChunk 288 0x8000000000000000000126fb800000000000000008d24cde80000000000000000eeefde3 <|
  0x80000000000032fb6268b57b80000000000005181393b436800000000000000001b5d194

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5899` pass. -/
theorem node5899_first : firstCheck 5899 node5899 = true := by
  cega

/-- The fields `13` to `24` of the node `5899` pass. -/
theorem node5899_second : fieldsCheck 13 12 5899 node5899 = true := by
  cega

/-- The stored value of the node `5900`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5900 : ℕ :=
  consChunk 288 0x800000000000000000018c95800000000000000000062ded7fffffffffffffffffe17c4e <|
  consChunk 288 0x8000000000000000000095597ffffffffffffffffffe776d7ffffffffffffffffffe8290 <|
  consChunk 288 0x7ffffffffffffffffffffc4f80000000000000000000f2e37fffffffffffffffffff7713 <|
  consChunk 288 0x8000000000000000000021a68000000000000000000010fc800000000000000000004f16 <|
  consChunk 288 0x8000000000000000000002a77fffffffffffffffffffa86c800000000000000000000a86 <|
  consChunk 288 0x800000000000000000002a5c8000000000000000000032b9800000000000000000002d12 <|
  consChunk 288 0x7fffffffffffffffffffc7b38000000000000000000003e67fffffffffffffffffffce3d <|
  consChunk 288 0x7fffffffffffffffffffe7157fffffffffffffffffffd3ff7fffffffffffffffffffe422 <|
  consChunk 288 0x80000000000010b25ecf965b8000000000031ad2263587be800000000000000000001d9d <|
  consChunk 288 0x800000000000002108cc2503800000000000004ecb1f864080000000000000fdc166b17e <|
  consChunk 288 0x8000000000000046a0b05d2180000000000000002ef5ab588000000000000009cf40336a <|
  consChunk 288 0x80000000000000014a406b0f8000000000000002217c696480000000000000066dcf8815 <|
  consChunk 288 0x800000000000000000a71b9c80000000000000002def663e800000000000000025f9ae19 <|
  consChunk 288 0x80000000000000000bce904c80000000000000000d9679a18000000000000000191e1fe9 <|
  consChunk 288 0x8000000000000000017dfb9080000000000000002b4cac2380000000000000000336edee <|
  consChunk 288 0x80000000000000000c518f118000000000000000059883f3800000000000000036c86e60 <|
  consChunk 288 0x8000000000000000000118e880000000000000000832018780000000000000000e57e490 <|
  0x80000000000032c49d4dd205800000000000050d14c55f57800000000000000001af0820

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5900` pass. -/
theorem node5900_first : firstCheck 5900 node5900 = true := by
  cega

/-- The fields `13` to `24` of the node `5900` pass. -/
theorem node5900_second : fieldsCheck 13 12 5900 node5900 = true := by
  cega

/-- The stored value of the node `5901`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5901 : ℕ :=
  consChunk 288 0x80000000000000000002bae28000000000000000000721107fffffffffffffffffe1969a <|
  consChunk 288 0x800000000000000000018b627ffffffffffffffffffd7e137ffffffffffffffffffd75b5 <|
  consChunk 288 0x7fffffffffffffffffff2a1380000000000000000001373b7ffffffffffffffffffe9c93 <|
  consChunk 288 0x800000000000000000007e567fffffffffffffffffff79ef800000000000000000010596 <|
  consChunk 288 0x7fffffffffffffffffff94d77fffffffffffffffffffb18d800000000000000000008ac3 <|
  consChunk 288 0x7fffffffffffffffffffd566800000000000000000006c707ffffffffffffffffffff8a8 <|
  consChunk 288 0x7ffffffffffffffffffff6b1800000000000000000004ef17fffffffffffffffffffd4b2 <|
  consChunk 288 0x7fffffffffffffffffffd4d18000000000000000000002de7fffffffffffffffffffbceb <|
  consChunk 288 0x800000000000106cc58b42e18000000000030da3662d53917ffffffffffffffffffff7b4 <|
  consChunk 288 0x80000000000000205b3f1733800000000000004d969b1a1980000000000000f931a8d079 <|
  consChunk 288 0x8000000000000045698aa98d8000000000000000281afb738000000000000009a814dd53 <|
  consChunk 288 0x800000000000000143e8145c80000000000000020f2edbec800000000000000653c8df39 <|
  consChunk 288 0x800000000000000000a227c0800000000000000029f38874800000000000000023761d56 <|
  consChunk 288 0x80000000000000000ae3799680000000000000000d2bb2f88000000000000000176bb8c7 <|
  consChunk 288 0x8000000000000000009a961480000000000000002a8f6c7c80000000000000000209294d <|
  consChunk 288 0x80000000000000000bab7f9e8000000000000000052c6a4b800000000000000035e66d98 <|
  consChunk 288 0x800000000000000000010b65800000000000000007c55e7a80000000000000000e21cfc3 <|
  0x800000000000328e6a13159680000000000005023ed0507f800000000000000001a83f7c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5901` pass. -/
theorem node5901_first : firstCheck 5901 node5901 = true := by
  cega

/-- The fields `13` to `24` of the node `5901` pass. -/
theorem node5901_second : fieldsCheck 13 12 5901 node5901 = true := by
  cega

/-- The stored value of the node `5902`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5902 : ℕ :=
  consChunk 288 0x80000000000000000003d4388000000000000000000801d47fffffffffffffffffe1b847 <|
  consChunk 288 0x8000000000000000000270997ffffffffffffffffffc960d7ffffffffffffffffffc7b6b <|
  consChunk 288 0x7ffffffffffffffffffe661e8000000000000000000176b77ffffffffffffffffffdd0f8 <|
  consChunk 288 0x80000000000000000000d4a27ffffffffffffffffffeed1580000000000000000001afb3 <|
  consChunk 288 0x7fffffffffffffffffff2e727fffffffffffffffffffba3080000000000000000001025d <|
  consChunk 288 0x7fffffffffffffffffff862180000000000000000000a22d7fffffffffffffffffffc7c9 <|
  consChunk 288 0x80000000000000000000228b8000000000000000000094ed7fffffffffffffffffffdac7 <|
  consChunk 288 0x7fffffffffffffffffffc3d0800000000000000000002e9c7fffffffffffffffffff9861 <|
  consChunk 288 0x8000000000001028240152af800000000003009beeab36067fffffffffffffffffffd450 <|
  consChunk 288 0x800000000000001fd3df57e1800000000000004c8e1ebaeb80000000000000f4ec240d4b <|
  consChunk 288 0x80000000000000443956084f800000000000000037350d5780000000000000099e123596 <|
  consChunk 288 0x800000000000000146315f7480000000000000020b2b076180000000000000064c045f1d <|
  consChunk 288 0x800000000000000000baf32980000000000000002c4bde0d8000000000000000245fcccb <|
  consChunk 288 0x80000000000000000bc0cb5080000000000000000d7a60e880000000000000001a578790 <|
  consChunk 288 0x800000000000000001ebc452800000000000000029fc989e80000000000000000331262a <|
  consChunk 288 0x80000000000000000b9a5b18800000000000000005ba8e5b8000000000000000359024ea <|
  consChunk 288 0x80000000000000000000fe6e800000000000000007bc6ed080000000000000000e5548c6 <|
  0x8000000000003257b65d4c2380000000000004f75b8d3fa5800000000000000001a189e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5902` pass. -/
theorem node5902_first : firstCheck 5902 node5902 = true := by
  cega

/-- The fields `13` to `24` of the node `5902` pass. -/
theorem node5902_second : fieldsCheck 13 12 5902 node5902 = true := by
  cega

/-- The stored value of the node `5903`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5903 : ℕ :=
  consChunk 288 0x80000000000000000004969d800000000000000000088cd57fffffffffffffffffe220b3 <|
  consChunk 288 0x8000000000000000000310cb7ffffffffffffffffffbf67e7ffffffffffffffffffbcf27 <|
  consChunk 288 0x7ffffffffffffffffffddbde80000000000000000001a0f17ffffffffffffffffffd428e <|
  consChunk 288 0x8000000000000000000111267ffffffffffffffffffe8957800000000000000000022710 <|
  consChunk 288 0x7ffffffffffffffffffee6097fffffffffffffffffffc1568000000000000000000156d7 <|
  consChunk 288 0x7fffffffffffffffffff4d9d80000000000000000000c78e7fffffffffffffffffffa4c9 <|
  consChunk 288 0x80000000000000000000422580000000000000000000c6647fffffffffffffffffffdfac <|
  consChunk 288 0x7fffffffffffffffffffb816800000000000000000004e0b7fffffffffffffffffff7ee2 <|
  consChunk 288 0x8000000000000fe410712f24800000000002f3bbd21e58957fffffffffffffffffffbaf5 <|
  consChunk 288 0x800000000000001f6395a643800000000000004b9149d86180000000000000f0dec467a1 <|
  consChunk 288 0x800000000000004310b89384800000000000000050343e9280000000000000099e9e6662 <|
  consChunk 288 0x80000000000000014c3f141b80000000000000020f34c57280000000000000064b4d2047 <|
  consChunk 288 0x800000000000000000da518b8000000000000000320b55758000000000000000272a3061 <|
  consChunk 288 0x80000000000000000d719dd480000000000000000e2f023c80000000000000001f76e8b5 <|
  consChunk 288 0x80000000000000000457ffb480000000000000002974fa87800000000000000005a63b8c <|
  consChunk 288 0x80000000000000000bece1b0800000000000000006b0d5598000000000000000357f74ca <|
  consChunk 288 0x80000000000000000000f1fd800000000000000007f5a21980000000000000000ea40a25 <|
  0x8000000000003220580e63f980000000000004ec6308cf6a8000000000000000019aea11

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5903` pass. -/
theorem node5903_first : firstCheck 5903 node5903 = true := by
  cega

/-- The fields `13` to `24` of the node `5903` pass. -/
theorem node5903_second : fieldsCheck 13 12 5903 node5903 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
