/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0212
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1792` to `1799` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1792` to `1799`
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

* `node1792` to `node1799`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1792_first`, `_second` to `node1799_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1792`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1792 : ℕ :=
  consChunk 288 0x8000000000000000003bf4238000000000000000014053f57ffffffffffffffffee282b5 <|
  consChunk 288 0x800000000000000000314b447fffffffffffffffffbd6f4e7fffffffffffffffffa54b8c <|
  consChunk 288 0x7fffffffffffffffffe369ab80000000000000000019d5e47fffffffffffffffffd8bac9 <|
  consChunk 288 0x8000000000000000000dba597ffffffffffffffffff0c32c8000000000000000001b88ad <|
  consChunk 288 0x7ffffffffffffffffff468127ffffffffffffffffff601228000000000000000000e0a04 <|
  consChunk 288 0x7ffffffffffffffffffc290a8000000000000000000c54667fffffffffffffffffff8bfe <|
  consChunk 288 0x7ffffffffffffffffffedc7680000000000000000007e42b7ffffffffffffffffff9e898 <|
  consChunk 288 0x7ffffffffffffffffffa92af7ffffffffffffffffffee32f7ffffffffffffffffff836b9 <|
  consChunk 288 0x800000000000000012adf5d68000000000000000124948317fffffffffffffffffff8db5 <|
  consChunk 288 0x80000000000000000a22ef2180000000000000000c545cb9800000000000000010d5b75c <|
  consChunk 288 0x8000000000000000009881cc8000000000000000068d02e4800000000000000008469720 <|
  consChunk 288 0x8000000000000000022671ff80000000000000000326e5408000000000000000040bdaf2 <|
  consChunk 288 0x8000000000000000000f2fac8000000000000000017863da800000000000000000b32dac <|
  consChunk 288 0x8000000000000000007eda8380000000000000000013b2e38000000000000000011cff0d <|
  consChunk 288 0x800000000000000000995e3d80000000000000000014e4d7800000000000000000675f92 <|
  consChunk 288 0x800000000000000000188b928000000000000000004e56378000000000000000000bd9f7 <|
  consChunk 288 0x80000000000000000020f1d6800000000000000000075cb18000000000000000002d9b22 <|
  0x80000000000001e2421a03df800000000000001cbdef90a08000000000000001984bd1be

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1792` pass. -/
theorem node1792_first : firstCheck 1792 node1792 = true := by
  cega

/-- The fields `13` to `24` of the node `1792` pass. -/
theorem node1792_second : fieldsCheck 13 12 1792 node1792 = true := by
  cega

/-- The stored value of the node `1793`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1793 : ℕ :=
  consChunk 288 0x800000000000000000410d768000000000000000013e2d3d7ffffffffffffffffee422c4 <|
  consChunk 288 0x8000000000000000003549397fffffffffffffffffb9a1a77fffffffffffffffffa1bcd8 <|
  consChunk 288 0x7fffffffffffffffffdfbe368000000000000000001aca3d7fffffffffffffffffd50ec0 <|
  consChunk 288 0x8000000000000000000f573c7fffffffffffffffffedff7e8000000000000000001eb6a2 <|
  consChunk 288 0x7ffffffffffffffffff267007ffffffffffffffffff664b58000000000000000001060ec <|
  consChunk 288 0x7ffffffffffffffffffa81748000000000000000000d42307ffffffffffffffffffe7df0 <|
  consChunk 288 0x7fffffffffffffffffffd5f78000000000000000000944547ffffffffffffffffffa2af5 <|
  consChunk 288 0x7ffffffffffffffffffa50287fffffffffffffffffffde9f7ffffffffffffffffff79263 <|
  consChunk 288 0x80000000000000004da055fb80000000000000004803582f7ffffffffffffffffffeca1a <|
  consChunk 288 0x80000000000000002a551f6a8000000000000000348d3bbd8000000000000000468d36d6 <|
  consChunk 288 0x800000000000000002fa5a2680000000000000001a329e958000000000000000230ed315 <|
  consChunk 288 0x8000000000000000098dc0fe80000000000000000effa174800000000000000014191501 <|
  consChunk 288 0x80000000000000000032f05a800000000000000006b3be288000000000000000038329b3 <|
  consChunk 288 0x8000000000000000021f865680000000000000000098e570800000000000000005090808 <|
  consChunk 288 0x80000000000000000278f91080000000000000000045ec4e8000000000000000023ad7b2 <|
  consChunk 288 0x8000000000000000008032478000000000000000014078448000000000000000006cfea4 <|
  consChunk 288 0x8000000000000000002002848000000000000000004c0b4b800000000000000000a11332 <|
  0x80000000000001e175e1f766800000000000001c5ec44944800000000000000197bdd84f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1793` pass. -/
theorem node1793_first : firstCheck 1793 node1793 = true := by
  cega

/-- The fields `13` to `24` of the node `1793` pass. -/
theorem node1793_second : fieldsCheck 13 12 1793 node1793 = true := by
  cega

/-- The stored value of the node `1794`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1794 : ℕ :=
  consChunk 288 0x8000000000000000004425318000000000000000013a2a777ffffffffffffffffee784a5 <|
  consChunk 288 0x80000000000000000037b1327fffffffffffffffffb77e287fffffffffffffffff9ff56b <|
  consChunk 288 0x7fffffffffffffffffdd67448000000000000000001b41607fffffffffffffffffd2cb6f <|
  consChunk 288 0x800000000000000000105bdd7fffffffffffffffffec2f1080000000000000000020b8e0 <|
  consChunk 288 0x7ffffffffffffffffff117567ffffffffffffffffff6be7f80000000000000000011e7ff <|
  consChunk 288 0x7ffffffffffffffffff960f48000000000000000000dcfab7ffffffffffffffffffdc266 <|
  consChunk 288 0x8000000000000000000086788000000000000000000a2b107ffffffffffffffffffa6596 <|
  consChunk 288 0x7ffffffffffffffffffa2c708000000000000000000090a57ffffffffffffffffff72f16 <|
  consChunk 288 0x80000000000000008c4d9da680000000000000007fff87fa7ffffffffffffffffffe423d <|
  consChunk 288 0x80000000000000004ec503b98000000000000000610f7fdc80000000000000008083dfdd <|
  consChunk 288 0x800000000000000005dace1a8000000000000000318fc130800000000000000042295e08 <|
  consChunk 288 0x800000000000000012f678f480000000000000001dd48a72800000000000000027cb8afb <|
  consChunk 288 0x8000000000000000004ef37c80000000000000000d745de3800000000000000007250f52 <|
  consChunk 288 0x800000000000000003f7467f8000000000000000016b4fa680000000000000000a0852e0 <|
  consChunk 288 0x800000000000000004d726578000000000000000006b91c4800000000000000004c6a42a <|
  consChunk 288 0x80000000000000000124e01d8000000000000000023ef6438000000000000000010bd521 <|
  consChunk 288 0x8000000000000000001f18fb800000000000000000ba3fa380000000000000000108a354 <|
  0x80000000000001fc394250fc800000000000001bee40ece4800000000000000198385639

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1794` pass. -/
theorem node1794_first : firstCheck 1794 node1794 = true := by
  cega

/-- The fields `13` to `24` of the node `1794` pass. -/
theorem node1794_second : fieldsCheck 13 12 1794 node1794 = true := by
  cega

/-- The stored value of the node `1795`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1795 : ℕ :=
  consChunk 288 0x8000000000000000004446558000000000000000013350017ffffffffffffffffeed9245 <|
  consChunk 288 0x80000000000000000037c11e7fffffffffffffffffb7d1d57fffffffffffffffffa0d295 <|
  consChunk 288 0x7fffffffffffffffffdd06338000000000000000001afe447fffffffffffffffffd29d01 <|
  consChunk 288 0x80000000000000000010804d7fffffffffffffffffebc4cd8000000000000000002100be <|
  consChunk 288 0x7ffffffffffffffffff0ccfc7ffffffffffffffffff70ac2800000000000000000123cb6 <|
  consChunk 288 0x7ffffffffffffffffff906f68000000000000000000dceca7ffffffffffffffffffd7fa9 <|
  consChunk 288 0x80000000000000000000cc298000000000000000000a5edb7ffffffffffffffffffa956c <|
  consChunk 288 0x7ffffffffffffffffffa367780000000000000000000d72d7ffffffffffffffffff72bef <|
  consChunk 288 0x80000000000000009b2e32d380000000000000008c38680e7ffffffffffffffffffe1214 <|
  consChunk 288 0x8000000000000000597db9be80000000000000006d41755f80000000000000008f1175db <|
  consChunk 288 0x800000000000000006db2a7a8000000000000000396fcfd580000000000000004c02ccc3 <|
  consChunk 288 0x800000000000000016a2bb438000000000000000237069b880000000000000002eeb5583 <|
  consChunk 288 0x8000000000000000004c3f9b8000000000000000102bad1d8000000000000000089b3808 <|
  consChunk 288 0x8000000000000000048229f6800000000000000001dd55e380000000000000000bfe2c23 <|
  consChunk 288 0x800000000000000005c1545e80000000000000000066f69c800000000000000005f1bef7 <|
  consChunk 288 0x8000000000000000017ed2ed800000000000000002789c63800000000000000001653eec <|
  consChunk 288 0x8000000000000000001e351e800000000000000000f6f5a68000000000000000010f5801 <|
  0x80000000000002176dd5be0a800000000000001b6f0f7fcf800000000000000199a103a6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1795` pass. -/
theorem node1795_first : firstCheck 1795 node1795 = true := by
  cega

/-- The fields `13` to `24` of the node `1795` pass. -/
theorem node1795_second : fieldsCheck 13 12 1795 node1795 = true := by
  cega

/-- The stored value of the node `1796`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1796 : ℕ :=
  consChunk 288 0x8000000000000000004128f380000000000000000129527f7ffffffffffffffffef69096 <|
  consChunk 288 0x800000000000000000353fe27fffffffffffffffffbad90f7fffffffffffffffffa495d0 <|
  consChunk 288 0x7fffffffffffffffffdeca5180000000000000000019eed07fffffffffffffffffd4b62c <|
  consChunk 288 0x8000000000000000000faf957fffffffffffffffffece2708000000000000000001f6434 <|
  consChunk 288 0x7ffffffffffffffffff1a0987ffffffffffffffffff74869800000000000000000114208 <|
  consChunk 288 0x7ffffffffffffffffff986148000000000000000000d32057ffffffffffffffffffdc0d0 <|
  consChunk 288 0x800000000000000000009d3a80000000000000000009cec67ffffffffffffffffffab996 <|
  consChunk 288 0x7ffffffffffffffffffa72ac80000000000000000000a8467ffffffffffffffffff7921d <|
  consChunk 288 0x80000000000000006deb03ed8000000000000000628953eb7ffffffffffffffffffe41d6 <|
  consChunk 288 0x8000000000000000419480d980000000000000004f03c5b6800000000000000066230a36 <|
  consChunk 288 0x80000000000000000527897d80000000000000002b42454c8000000000000000386a0415 <|
  consChunk 288 0x80000000000000001184670680000000000000001b2b293180000000000000002391b8db <|
  consChunk 288 0x8000000000000000002d14d980000000000000000c97773d800000000000000006af32f4 <|
  consChunk 288 0x8000000000000000034cd339800000000000000001906d00800000000000000009494654 <|
  consChunk 288 0x8000000000000000047461ff8000000000000000003be901800000000000000004c3ea9f <|
  consChunk 288 0x800000000000000001434003800000000000000001bd929c8000000000000000012f1f80 <|
  consChunk 288 0x8000000000000000001d56d1800000000000000000cfeb1a800000000000000000af84dd <|
  0x8000000000000206fcaba37f800000000000001ae945973880000000000000019b8b7801

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1796` pass. -/
theorem node1796_first : firstCheck 1796 node1796 = true := by
  cega

/-- The fields `13` to `24` of the node `1796` pass. -/
theorem node1796_second : fieldsCheck 13 12 1796 node1796 = true := by
  cega

/-- The stored value of the node `1797`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1797 : ℕ :=
  consChunk 288 0x8000000000000000003b3cb78000000000000000011ca1da7fffffffffffffffff02159d <|
  consChunk 288 0x8000000000000000003085bb7fffffffffffffffffc036b87fffffffffffffffffaadb28 <|
  consChunk 288 0x7fffffffffffffffffe269eb800000000000000000182e857fffffffffffffffffd8c8c2 <|
  consChunk 288 0x8000000000000000000e0aca7fffffffffffffffffef538c8000000000000000001c240c <|
  consChunk 288 0x7ffffffffffffffffff36bf17ffffffffffffffffff779318000000000000000000f24b1 <|
  consChunk 288 0x7ffffffffffffffffffac1598000000000000000000c0e567ffffffffffffffffffe7420 <|
  consChunk 288 0x8000000000000000000009468000000000000000000894f17ffffffffffffffffffad388 <|
  consChunk 288 0x7ffffffffffffffffffada528000000000000000000013987ffffffffffffffffff85382 <|
  consChunk 288 0x8000000000000000299072fb800000000000000025109f847ffffffffffffffffffec4c0 <|
  consChunk 288 0x80000000000000001a88bfa580000000000000001f0f9e1980000000000000002735c73d <|
  consChunk 288 0x80000000000000000225ce8e800000000000000012896b3b80000000000000001756b9bc <|
  consChunk 288 0x800000000000000007c4055280000000000000000bc35dac80000000000000000f0963b9 <|
  consChunk 288 0x8000000000000000000b0ff2800000000000000005a021e1800000000000000002f26165 <|
  consChunk 288 0x80000000000000000153daf0800000000000000000c33db28000000000000000041cdc85 <|
  consChunk 288 0x800000000000000001fe163b8000000000000000000dbf2880000000000000000232e913 <|
  consChunk 288 0x800000000000000000a22f9d800000000000000000a6e8d6800000000000000000959b5a <|
  consChunk 288 0x8000000000000000001c7df880000000000000000065250c800000000000000000377aa4 <|
  0x80000000000001c8d6fb4314800000000000001a754e792a80000000000000019c82b92b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1797` pass. -/
theorem node1797_first : firstCheck 1797 node1797 = true := by
  cega

/-- The fields `13` to `24` of the node `1797` pass. -/
theorem node1797_second : fieldsCheck 13 12 1797 node1797 = true := by
  cega

/-- The stored value of the node `1798`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1798 : ℕ :=
  consChunk 288 0x800000000000000000338b708000000000000000010e4b697fffffffffffffffff0f249d <|
  consChunk 288 0x8000000000000000002a64ef7fffffffffffffffffc70cd07fffffffffffffffffb2b3ab <|
  consChunk 288 0x7fffffffffffffffffe735be80000000000000000015ff327fffffffffffffffffde1a54 <|
  consChunk 288 0x8000000000000000000be0557ffffffffffffffffff29b6680000000000000000017dac3 <|
  consChunk 288 0x7ffffffffffffffffff5d4007ffffffffffffffffff7a1368000000000000000000c4f62 <|
  consChunk 288 0x7ffffffffffffffffffc73e48000000000000000000a95ac7fffffffffffffffffff6fb9 <|
  consChunk 288 0x7fffffffffffffffffff353880000000000000000006efaa7ffffffffffffffffffae6a7 <|
  consChunk 288 0x7ffffffffffffffffffb5d4f7fffffffffffffffffff3e477ffffffffffffffffff94e6f <|
  consChunk 288 0x80000000000000000618466a8000000000000000062208287fffffffffffffffffff7c77 <|
  consChunk 288 0x8000000000000000043ede74800000000000000004a3739e800000000000000005ce4e6b <|
  consChunk 288 0x8000000000000000004ee86780000000000000000367bf9d800000000000000003cb07ac <|
  consChunk 288 0x800000000000000001565ba4800000000000000001d2ca138000000000000000022918c2 <|
  consChunk 288 0x800000000000000000021b4c800000000000000000f5243880000000000000000073df74 <|
  consChunk 288 0x8000000000000000003431228000000000000000001e08d6800000000000000000b1fa00 <|
  consChunk 288 0x8000000000000000005fb00b800000000000000000024c56800000000000000000585b29 <|
  consChunk 288 0x8000000000000000001f07c680000000000000000018c0f280000000000000000016b5d4 <|
  consChunk 288 0x8000000000000000001baa788000000000000000000e836280000000000000000009345d <|
  0x80000000000001c9e854b746800000000000001a27033a9f80000000000000019b3ef852

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1798` pass. -/
theorem node1798_first : firstCheck 1798 node1798 = true := by
  cega

/-- The fields `13` to `24` of the node `1798` pass. -/
theorem node1798_second : fieldsCheck 13 12 1798 node1798 = true := by
  cega

/-- The stored value of the node `1799`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1799 : ℕ :=
  consChunk 288 0x8000000000000000002b7b1a800000000000000000ffbaf27fffffffffffffffff1c6925 <|
  consChunk 288 0x80000000000000000023f8cb7fffffffffffffffffce30367fffffffffffffffffbadd1f <|
  consChunk 288 0x7fffffffffffffffffec41d080000000000000000013b99f7fffffffffffffffffe3afa6 <|
  consChunk 288 0x8000000000000000000999aa7ffffffffffffffffff611ff80000000000000000013588f <|
  consChunk 288 0x7ffffffffffffffffff85e2b7ffffffffffffffffff7c6008000000000000000000951e6 <|
  consChunk 288 0x7ffffffffffffffffffe40f4800000000000000000090b4a800000000000000000007b53 <|
  consChunk 288 0x7ffffffffffffffffffe52b78000000000000000000532e47ffffffffffffffffffaf783 <|
  consChunk 288 0x7ffffffffffffffffffbe5e57ffffffffffffffffffe5a4c7ffffffffffffffffffa557e <|
  consChunk 288 0x8000000000000000205cfaf580000000000000001ee0ae29800000000000000000004017 <|
  consChunk 288 0x800000000000000010c5f43680000000000000001539b76580000000000000001d169a2b <|
  consChunk 288 0x80000000000000000125350c80000000000000000a130b9c80000000000000000d9cfc43 <|
  consChunk 288 0x80000000000000000370e44a8000000000000000056f33bf80000000000000000775561e <|
  consChunk 288 0x800000000000000000197ea98000000000000000025f83268000000000000000013bb8d3 <|
  consChunk 288 0x800000000000000000d76a0680000000000000000027eb37800000000000000001ce0e78 <|
  consChunk 288 0x800000000000000000e7e8e580000000000000000022cffc800000000000000000b6f070 <|
  consChunk 288 0x8000000000000000002457a580000000000000000086a7928000000000000000001a5e57 <|
  consChunk 288 0x8000000000000000001adc3580000000000000000013388480000000000000000049e0eb <|
  0x80000000000001cc7c23e7d98000000000000019dafac643800000000000000199dfcbf0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1799` pass. -/
theorem node1799_first : firstCheck 1799 node1799 = true := by
  cega

/-- The fields `13` to `24` of the node `1799` pass. -/
theorem node1799_second : fieldsCheck 13 12 1799 node1799 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
