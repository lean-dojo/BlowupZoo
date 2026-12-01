/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0236
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1984` to `1991` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1984` to `1991`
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

* `node1984` to `node1991`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1984_first`, `_second` to `node1991_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1984`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1984 : ℕ :=
  consChunk 288 0x8000000000000000000002178000000000000000000002437ffffffffffffffffffffdcb <|
  consChunk 288 0x80000000000000000000018c7ffffffffffffffffffffe5a7ffffffffffffffffffffe1f <|
  consChunk 288 0x7ffffffffffffffffffffe8f8000000000000000000000977ffffffffffffffffffffeba <|
  consChunk 288 0x80000000000000000000009d7fffffffffffffffffffff19800000000000000000000132 <|
  consChunk 288 0x7fffffffffffffffffffff5680000000000000000000000a8000000000000000000000c8 <|
  consChunk 288 0x7fffffffffffffffffffff778000000000000000000000627fffffffffffffffffffffa9 <|
  consChunk 288 0x80000000000000000000004e80000000000000000000006e80000000000000000000000c <|
  consChunk 288 0x7fffffffffffffffffffffe58000000000000000000000457fffffffffffffffffffffbc <|
  consChunk 288 0x800000000000000028962e6c800000000000000041952f2e7fffffffffffffffffffffbc <|
  consChunk 288 0x800000000000000018b0415080000000000000001d823e188000000000000000251951df <|
  consChunk 288 0x800000000000000002204433800000000000000010c3bbf0800000000000000015c1f9ee <|
  consChunk 288 0x8000000000000000073660db80000000000000000b36951080000000000000000eb3e10e <|
  consChunk 288 0x800000000000000000087b538000000000000000053e90d4800000000000000002d5a019 <|
  consChunk 288 0x80000000000000000140a683800000000000000000beee4d800000000000000003d6d05c <|
  consChunk 288 0x800000000000000001ce7bbe8000000000000000000a9cec8000000000000000021d2329 <|
  consChunk 288 0x800000000000000000954f988000000000000000009d6843800000000000000000932ca4 <|
  consChunk 288 0x800000000000000000000004800000000000000000655f13800000000000000000303f3d <|
  0x80000000000001e708a239af8000000000000001d1c71c4b80000000000000002233f832

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1984` pass. -/
theorem node1984_first : firstCheck 1984 node1984 = true := by
  cega

/-- The fields `13` to `24` of the node `1984` pass. -/
theorem node1984_second : fieldsCheck 13 12 1984 node1984 = true := by
  cega

/-- The stored value of the node `1985`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1985 : ℕ :=
  consChunk 288 0x8000000000000000000000938000000000000000000000b97fffffffffffffffffffff40 <|
  consChunk 288 0x80000000000000000000004b7fffffffffffffffffffffa97fffffffffffffffffffff82 <|
  consChunk 288 0x7fffffffffffffffffffff9e8000000000000000000000327fffffffffffffffffffffdb <|
  consChunk 288 0x8000000000000000000000217fffffffffffffffffffffdf800000000000000000000040 <|
  consChunk 288 0x7fffffffffffffffffffffe67ffffffffffffffffffffffd80000000000000000000001e <|
  consChunk 288 0x7fffffffffffffffffffffe78000000000000000000000177ffffffffffffffffffffff1 <|
  consChunk 288 0x80000000000000000000000e80000000000000000000000b7fffffffffffffffffffffff <|
  consChunk 288 0x7ffffffffffffffffffffff98000000000000000000000057fffffffffffffffffffffed <|
  consChunk 288 0x80000000000000000db4e4d780000000000000003415d2687ffffffffffffffffffffff0 <|
  consChunk 288 0x800000000000000007af6e708000000000000000096d67a480000000000000000c103d92 <|
  consChunk 288 0x800000000000000000bc56998000000000000000050797df800000000000000006b92ba8 <|
  consChunk 288 0x80000000000000000230f969800000000000000003807d09800000000000000004c7d8a5 <|
  consChunk 288 0x80000000000000000002a9ce80000000000000000197a01b800000000000000000e4f6dc <|
  consChunk 288 0x8000000000000000006561b78000000000000000003ba3f68000000000000000012bc01f <|
  consChunk 288 0x8000000000000000008a181e8000000000000000000363c1800000000000000000a79f7b <|
  consChunk 288 0x8000000000000000002c31ed8000000000000000003317038000000000000000002deb85 <|
  consChunk 288 0x80000000000000000000000480000000000000000020f61f8000000000000000000f4122 <|
  0x80000000000001b74e58ea5680000000000000017af4447c80000000000000002ab3a4d0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1985` pass. -/
theorem node1985_first : firstCheck 1985 node1985 = true := by
  cega

/-- The fields `13` to `24` of the node `1985` pass. -/
theorem node1985_second : fieldsCheck 13 12 1985 node1985 = true := by
  cega

/-- The stored value of the node `1986`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1986 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffff6c7fffffffffffffffffffff90800000000000000000000064 <|
  consChunk 288 0x7fffffffffffffffffffff568000000000000000000000a9800000000000000000000090 <|
  consChunk 288 0x80000000000000000000006e7fffffffffffffffffffffe58000000000000000000000b8 <|
  consChunk 288 0x7fffffffffffffffffffffc28000000000000000000000777fffffffffffffffffffff85 <|
  consChunk 288 0x8000000000000000000000557ffffffffffffffffffffff27fffffffffffffffffffff9b <|
  consChunk 288 0x80000000000000000000003e7fffffffffffffffffffffdd800000000000000000000028 <|
  consChunk 288 0x7fffffffffffffffffffffdc7fffffffffffffffffffffbe7ffffffffffffffffffffff5 <|
  consChunk 288 0x8000000000000000000000087fffffffffffffffffffffd3800000000000000000000011 <|
  consChunk 288 0x8000000000000000286a2f99800000000000000047cdc758800000000000000000000018 <|
  consChunk 288 0x800000000000000014a1a24c80000000000000001a8371fe800000000000000024454555 <|
  consChunk 288 0x80000000000000000198137880000000000000000bddc206800000000000000010ca509b <|
  consChunk 288 0x8000000000000000044d637280000000000000000723759180000000000000000a1b1e43 <|
  consChunk 288 0x8000000000000000001b766780000000000000000301e286800000000000000001ab1f97 <|
  consChunk 288 0x8000000000000000010d797180000000000000000041c3c4800000000000000002487466 <|
  consChunk 288 0x80000000000000000113b0f680000000000000000025e9c58000000000000000010141d7 <|
  consChunk 288 0x8000000000000000002f076e800000000000000000a56caa8000000000000000002e37a5 <|
  consChunk 288 0x80000000000000000000000380000000000000000023fa8880000000000000000053a7f6 <|
  0x80000000000001b1c3456ac580000000000000016c850ee280000000000000002cf26216

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1986` pass. -/
theorem node1986_first : firstCheck 1986 node1986 = true := by
  cega

/-- The fields `13` to `24` of the node `1986` pass. -/
theorem node1986_second : fieldsCheck 13 12 1986 node1986 = true := by
  cega

/-- The stored value of the node `1987`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1987 : ℕ :=
  consChunk 288 0x7ffffffffffffffffffffe8e7ffffffffffffffffffffeaf80000000000000000000014c <|
  consChunk 288 0x7ffffffffffffffffffffea2800000000000000000000166800000000000000000000159 <|
  consChunk 288 0x8000000000000000000001037fffffffffffffffffffffac80000000000000000000015a <|
  consChunk 288 0x7fffffffffffffffffffff7e8000000000000000000000e37fffffffffffffffffffff00 <|
  consChunk 288 0x8000000000000000000000a47fffffffffffffffffffffee7fffffffffffffffffffff3e <|
  consChunk 288 0x80000000000000000000007a7fffffffffffffffffffffb380000000000000000000004d <|
  consChunk 288 0x7fffffffffffffffffffffbb7fffffffffffffffffffff887ffffffffffffffffffffff1 <|
  consChunk 288 0x8000000000000000000000157fffffffffffffffffffffb180000000000000000000002e <|
  consChunk 288 0x800000000000000061a98b6080000000000000006af7dfb2800000000000000000000033 <|
  consChunk 288 0x80000000000000003429c2d7800000000000000041e71795800000000000000058d0c5cf <|
  consChunk 288 0x800000000000000003f107c180000000000000001f20f9aa80000000000000002b09add7 <|
  consChunk 288 0x80000000000000000b96d7d2800000000000000012ceadf7800000000000000019e5b76f <|
  consChunk 288 0x8000000000000000003e645e8000000000000000082aa4f28000000000000000047021c4 <|
  consChunk 288 0x800000000000000002a59d58800000000000000000c6b774800000000000000006250866 <|
  consChunk 288 0x800000000000000002eb8ad780000000000000000055ab12800000000000000002d06a38 <|
  consChunk 288 0x80000000000000000096d1a18000000000000000019236b48000000000000000008f9986 <|
  consChunk 288 0x800000000000000000000003800000000000000000693004800000000000000000c3ef1a <|
  0x80000000000001db9601ee258000000000000001b732d2cb800000000000000025ace9f6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1987` pass. -/
theorem node1987_first : firstCheck 1987 node1987 = true := by
  cega

/-- The fields `13` to `24` of the node `1987` pass. -/
theorem node1987_second : fieldsCheck 13 12 1987 node1987 = true := by
  cega

/-- The stored value of the node `1988`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1988 : ℕ :=
  consChunk 288 0x7ffffffffffffffffffffde17ffffffffffffffffffffe00800000000000000000000207 <|
  consChunk 288 0x7ffffffffffffffffffffe1f8000000000000000000001f28000000000000000000001f1 <|
  consChunk 288 0x80000000000000000000016c7fffffffffffffffffffff848000000000000000000001cd <|
  consChunk 288 0x7fffffffffffffffffffff5080000000000000000000012e7ffffffffffffffffffffea3 <|
  consChunk 288 0x8000000000000000000000da7fffffffffffffffffffffee7ffffffffffffffffffffeff <|
  consChunk 288 0x8000000000000000000000a17fffffffffffffffffffff94800000000000000000000063 <|
  consChunk 288 0x7fffffffffffffffffffffa87fffffffffffffffffffff637ffffffffffffffffffffff2 <|
  consChunk 288 0x8000000000000000000000217fffffffffffffffffffff9e800000000000000000000044 <|
  consChunk 288 0x80000000000000008ad10f1780000000000000008187efe4800000000000000000000043 <|
  consChunk 288 0x80000000000000004cb92e9880000000000000005f969b8b80000000000000007eefa06a <|
  consChunk 288 0x800000000000000005dfce1680000000000000002f484fd88000000000000000403a4b09 <|
  consChunk 288 0x800000000000000012321b2680000000000000001d1a51af80000000000000002761f77b <|
  consChunk 288 0x8000000000000000004ec21c80000000000000000ced7352800000000000000006f96a4f <|
  consChunk 288 0x800000000000000003e2bee6800000000000000001612959800000000000000009a6e180 <|
  consChunk 288 0x80000000000000000496d3ae8000000000000000006b5965800000000000000004a2a9f6 <|
  consChunk 288 0x80000000000000000111e531800000000000000002387dee80000000000000000105257a <|
  consChunk 288 0x800000000000000000000003800000000000000000b998d3800000000000000001040abd <|
  0x80000000000001e7505ed26d8000000000000001c88570178000000000000000248865b2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1988` pass. -/
theorem node1988_first : firstCheck 1988 node1988 = true := by
  cega

/-- The fields `13` to `24` of the node `1988` pass. -/
theorem node1988_second : fieldsCheck 13 12 1988 node1988 = true := by
  cega

/-- The stored value of the node `1989`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1989 : ℕ :=
  consChunk 288 0x7ffffffffffffffffffffd707ffffffffffffffffffffd8b800000000000000000000285 <|
  consChunk 288 0x7ffffffffffffffffffffdce80000000000000000000024b800000000000000000000254 <|
  consChunk 288 0x8000000000000000000001aa7fffffffffffffffffffff6c800000000000000000000213 <|
  consChunk 288 0x7fffffffffffffffffffff368000000000000000000001587ffffffffffffffffffffe6d <|
  consChunk 288 0x8000000000000000000000f97ffffffffffffffffffffff27ffffffffffffffffffffedb <|
  consChunk 288 0x8000000000000000000000b67fffffffffffffffffffff8080000000000000000000006d <|
  consChunk 288 0x7fffffffffffffffffffffa07fffffffffffffffffffff4d7ffffffffffffffffffffff7 <|
  consChunk 288 0x80000000000000000000002b7fffffffffffffffffffff95800000000000000000000053 <|
  consChunk 288 0x80000000000000008402392180000000000000007d13f2c380000000000000000000004a <|
  consChunk 288 0x80000000000000004b909a3680000000000000005cbada338000000000000000792cd774 <|
  consChunk 288 0x800000000000000005e8d4b8800000000000000030293ce4800000000000000040410a58 <|
  consChunk 288 0x8000000000000000132c540280000000000000001e4116a58000000000000000284b221e <|
  consChunk 288 0x8000000000000000003f436a80000000000000000dba95f78000000000000000075e6470 <|
  consChunk 288 0x800000000000000003d229158000000000000000019f5f4d80000000000000000a2d0e6e <|
  consChunk 288 0x800000000000000004d694b58000000000000000005533d18000000000000000051cbc0c <|
  consChunk 288 0x80000000000000000146c9e78000000000000000021731cb800000000000000001388374 <|
  consChunk 288 0x800000000000000000000003800000000000000000d98df2800000000000000000e121f9 <|
  0x80000000000001fddaa04e9c8000000000000001f9a93120800000000000000021323780

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1989` pass. -/
theorem node1989_first : firstCheck 1989 node1989 = true := by
  cega

/-- The fields `13` to `24` of the node `1989` pass. -/
theorem node1989_second : fieldsCheck 13 12 1989 node1989 = true := by
  cega

/-- The stored value of the node `1990`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1990 : ℕ :=
  consChunk 288 0x7ffffffffffffffffffffd557ffffffffffffffffffffd6f8000000000000000000002a3 <|
  consChunk 288 0x7ffffffffffffffffffffdbd80000000000000000000025f80000000000000000000026a <|
  consChunk 288 0x8000000000000000000001b57fffffffffffffffffffff67800000000000000000000221 <|
  consChunk 288 0x7fffffffffffffffffffff3280000000000000000000015f7ffffffffffffffffffffe64 <|
  consChunk 288 0x8000000000000000000000fe7ffffffffffffffffffffff47ffffffffffffffffffffed5 <|
  consChunk 288 0x8000000000000000000000b87fffffffffffffffffffff7b80000000000000000000006d <|
  consChunk 288 0x7fffffffffffffffffffffa17fffffffffffffffffffff497ffffffffffffffffffffffa <|
  consChunk 288 0x80000000000000000000002e7fffffffffffffffffffff95800000000000000000000056 <|
  consChunk 288 0x800000000000000055354377800000000000000066b14e4c80000000000000000000004a <|
  consChunk 288 0x80000000000000003367c08480000000000000003d917d1880000000000000004e8cde8b <|
  consChunk 288 0x8000000000000000042457e78000000000000000226a97b380000000000000002cb32012 <|
  consChunk 288 0x80000000000000000e4e101f80000000000000001625ed9080000000000000001cd98be7 <|
  consChunk 288 0x8000000000000000001cdf3180000000000000000a56d7aa800000000000000005823379 <|
  consChunk 288 0x800000000000000002975aeb8000000000000000015dda1380000000000000000798594f <|
  consChunk 288 0x8000000000000000039e08b380000000000000000025963880000000000000000405462a <|
  consChunk 288 0x800000000000000001181fad80000000000000000152f59b8000000000000000010b9165 <|
  consChunk 288 0x800000000000000000000003800000000000000000b6419c8000000000000000007a59ab <|
  0x80000000000001fd01b013e88000000000000001f8ccfae28000000000000000216dd531

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1990` pass. -/
theorem node1990_first : firstCheck 1990 node1990 = true := by
  cega

/-- The fields `13` to `24` of the node `1990` pass. -/
theorem node1990_second : fieldsCheck 13 12 1990 node1990 = true := by
  cega

/-- The stored value of the node `1991`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1991 : ℕ :=
  consChunk 288 0x7ffffffffffffffffffffd987ffffffffffffffffffffdb4800000000000000000000259 <|
  consChunk 288 0x7ffffffffffffffffffffdf080000000000000000000022880000000000000000000022e <|
  consChunk 288 0x80000000000000000000018a7fffffffffffffffffffff788000000000000000000001f4 <|
  consChunk 288 0x7fffffffffffffffffffff448000000000000000000001427ffffffffffffffffffffe89 <|
  consChunk 288 0x8000000000000000000000e97ffffffffffffffffffffff57ffffffffffffffffffffeee <|
  consChunk 288 0x8000000000000000000000a87fffffffffffffffffffff88800000000000000000000064 <|
  consChunk 288 0x7fffffffffffffffffffffa97fffffffffffffffffffff587ffffffffffffffffffffff9 <|
  consChunk 288 0x80000000000000000000002a7fffffffffffffffffffff9d80000000000000000000004d <|
  consChunk 288 0x800000000000000026142d23800000000000000053c04531800000000000000000000043 <|
  consChunk 288 0x8000000000000000191db4a480000000000000001cb7f5c180000000000000002349ad0b <|
  consChunk 288 0x80000000000000000213b4a98000000000000000123293b280000000000000001690b267 <|
  consChunk 288 0x800000000000000007f0ac8d80000000000000000be7d99a80000000000000000eefd070 <|
  consChunk 288 0x800000000000000000040a4f800000000000000005cbb57f80000000000000000309b0d6 <|
  consChunk 288 0x800000000000000001411d46800000000000000000dae8e18000000000000000043626c5 <|
  consChunk 288 0x80000000000000000206a31080000000000000000003cccb80000000000000000259b851 <|
  consChunk 288 0x800000000000000000b4d61380000000000000000091e06a800000000000000000a9b4b3 <|
  consChunk 288 0x800000000000000000000003800000000000000000704c9d80000000000000000025bb48 <|
  0x8000000000000201b8dc69e6800000000000000202583d4f800000000000000020f1e09b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1991` pass. -/
theorem node1991_first : firstCheck 1991 node1991 = true := by
  cega

/-- The fields `13` to `24` of the node `1991` pass. -/
theorem node1991_second : fieldsCheck 13 12 1991 node1991 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
