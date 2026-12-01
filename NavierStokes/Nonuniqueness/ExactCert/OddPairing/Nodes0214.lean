/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0202
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1712` to `1719` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1712` to `1719`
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

* `node1712` to `node1719`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1712_first`, `_second` to `node1719_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1712`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1712 : ℕ :=
  consChunk 288 0x800000000000000001a7cb338000000000000000090b98e27ffffffffffffffff7f12751 <|
  consChunk 288 0x8000000000000000015a6ae47ffffffffffffffffe286b8c7ffffffffffffffffd78262d <|
  consChunk 288 0x7fffffffffffffffff37f866800000000000000000b970a17ffffffffffffffffeeeb95d <|
  consChunk 288 0x8000000000000000005fa7c67fffffffffffffffff98d49b800000000000000000bff3e5 <|
  consChunk 288 0x7fffffffffffffffffb126ef7fffffffffffffffffb6f8368000000000000000005fa3ca <|
  consChunk 288 0x7fffffffffffffffffe7dbb08000000000000000005711fe7ffffffffffffffffffefebd <|
  consChunk 288 0x7ffffffffffffffffff5baad800000000000000000353b8c7fffffffffffffffffd37b1f <|
  consChunk 288 0x7fffffffffffffffffd965fc7ffffffffffffffffff5645e7fffffffffffffffffc8e0fb <|
  consChunk 288 0x80000000000000001832131b80000000000000001729966b7ffffffffffffffffffe2151 <|
  consChunk 288 0x80000000000000000cd6c06a80000000000000000fd0166d800000000000000015b1e286 <|
  consChunk 288 0x800000000000000000c1efed8000000000000000081a2b8380000000000000000a691ee3 <|
  consChunk 288 0x8000000000000000029f0e4a800000000000000003e72d3080000000000000000518fd69 <|
  consChunk 288 0x80000000000000000014258e800000000000000001c8d72a800000000000000000db9e24 <|
  consChunk 288 0x800000000000000000a1575580000000000000000014b4888000000000000000015bd47f <|
  consChunk 288 0x800000000000000000ba056d8000000000000000001bd4468000000000000000007a2a50 <|
  consChunk 288 0x8000000000000000001a38218000000000000000006560c28000000000000000000ba314 <|
  consChunk 288 0x800000000000000000ef4ef0800000000000000000076f968000000000000000003bba85 <|
  0x80000000000001f1b02c3e9f800000000000004b9028433e8000000000000001a1f47a05

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1712` pass. -/
theorem node1712_first : firstCheck 1712 node1712 = true := by
  cega

/-- The fields `13` to `24` of the node `1712` pass. -/
theorem node1712_second : fieldsCheck 13 12 1712 node1712 = true := by
  cega

/-- The stored value of the node `1713`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1713 : ℕ :=
  consChunk 288 0x800000000000000001b17632800000000000000008ed0f757ffffffffffffffff80b8ccd <|
  consChunk 288 0x80000000000000000161db9f7ffffffffffffffffe22d5577ffffffffffffffffd7521a4 <|
  consChunk 288 0x7fffffffffffffffff2fe496800000000000000000ba1ecf7ffffffffffffffffee76204 <|
  consChunk 288 0x8000000000000000006320c27fffffffffffffffff923879800000000000000000c6c3df <|
  consChunk 288 0x7fffffffffffffffffac67817fffffffffffffffffb8d4778000000000000000006524a9 <|
  consChunk 288 0x7fffffffffffffffffe3820380000000000000000058bb0a7ffffffffffffffffffc117d <|
  consChunk 288 0x7ffffffffffffffffff88d648000000000000000003880fe7fffffffffffffffffd4ad9a <|
  consChunk 288 0x7fffffffffffffffffd916747ffffffffffffffffff83e807fffffffffffffffffc7ae1a <|
  consChunk 288 0x800000000000000052de7ffd80000000000000004cc6c9be7ffffffffffffffffffc060b <|
  consChunk 288 0x80000000000000002c8b4b1c800000000000000037937e6580000000000000004b064e40 <|
  consChunk 288 0x800000000000000003136c0080000000000000001b46e9b6800000000000000024aa015d <|
  consChunk 288 0x800000000000000009c1d86c80000000000000000f5aa48f800000000000000014ad607a <|
  consChunk 288 0x80000000000000000039445a800000000000000006cf90ba8000000000000000038f7708 <|
  consChunk 288 0x8000000000000000023bb0e18000000000000000008f022d8000000000000000052307e5 <|
  consChunk 288 0x80000000000000000288a93c8000000000000000004ed37d80000000000000000234199f <|
  consChunk 288 0x80000000000000000079346f80000000000000000156d236800000000000000000640c0a <|
  consChunk 288 0x800000000000000000ea2c7d8000000000000000004636bd800000000000000000b17f2b <|
  0x80000000000001f0e1c03130800000000000004ac70147a18000000000000001a1cce318

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1713` pass. -/
theorem node1713_first : firstCheck 1713 node1713 = true := by
  cega

/-- The fields `13` to `24` of the node `1713` pass. -/
theorem node1713_second : fieldsCheck 13 12 1713 node1713 = true := by
  cega

/-- The stored value of the node `1714`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1714 : ℕ :=
  consChunk 288 0x800000000000000001b64b2d800000000000000008ca5f5a7ffffffffffffffff829e53e <|
  consChunk 288 0x8000000000000000016579c87ffffffffffffffffe213d997ffffffffffffffffd765a42 <|
  consChunk 288 0x7fffffffffffffffff2b0a08800000000000000000b9a2cb7ffffffffffffffffee371e2 <|
  consChunk 288 0x8000000000000000006528c57fffffffffffffffff8debe9800000000000000000cabe7a <|
  consChunk 288 0x7fffffffffffffffffa9573e7fffffffffffffffffba952f80000000000000000068acce <|
  consChunk 288 0x7fffffffffffffffffe07256800000000000000000597c217ffffffffffffffffff9eed3 <|
  consChunk 288 0x7ffffffffffffffffffaac578000000000000000003a9f757fffffffffffffffffd5cac6 <|
  consChunk 288 0x7fffffffffffffffffd910367ffffffffffffffffffa64057fffffffffffffffffc717ed <|
  consChunk 288 0x80000000000000008ec6eaef8000000000000000824afc9b7ffffffffffffffffffa7d4b <|
  consChunk 288 0x80000000000000004fc9006d8000000000000000626f63b0800000000000000082995dd6 <|
  consChunk 288 0x800000000000000005e28c5f8000000000000000321258f9800000000000000042e054ed <|
  consChunk 288 0x80000000000000001307c29680000000000000001dedd5f3800000000000000027f70d1e <|
  consChunk 288 0x8000000000000000005253a080000000000000000d7ac257800000000000000007258b88 <|
  consChunk 288 0x80000000000000000403e6f080000000000000000164539680000000000000000a1018a4 <|
  consChunk 288 0x800000000000000004ddb364800000000000000000704e71800000000000000004be92ad <|
  consChunk 288 0x8000000000000000012070b980000000000000000249aec880000000000000000105b098 <|
  consChunk 288 0x800000000000000000e5228b800000000000000000b615c380000000000000000111354a <|
  0x80000000000002035b4f1efc8000000000000049ee5ea4b88000000000000001a2053a35

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1714` pass. -/
theorem node1714_first : firstCheck 1714 node1714 = true := by
  cega

/-- The fields `13` to `24` of the node `1714` pass. -/
theorem node1714_second : fieldsCheck 13 12 1714 node1714 = true := by
  cega

/-- The stored value of the node `1715`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1715 : ℕ :=
  consChunk 288 0x800000000000000001b36e5d800000000000000008a098727ffffffffffffffff84eebb1 <|
  consChunk 288 0x8000000000000000016301a27ffffffffffffffffe2608c97ffffffffffffffffd7e6532 <|
  consChunk 288 0x7fffffffffffffffff2b4ada800000000000000000b7463a7ffffffffffffffffee4eb4d <|
  consChunk 288 0x80000000000000000064e8ef7fffffffffffffffff8d464e800000000000000000ca3982 <|
  consChunk 288 0x7fffffffffffffffffa8f0de7fffffffffffffffffbc2f288000000000000000006915dc <|
  consChunk 288 0x7fffffffffffffffffdf6a2580000000000000000058cbb17ffffffffffffffffff90920 <|
  consChunk 288 0x7ffffffffffffffffffbb2818000000000000000003aeb187fffffffffffffffffd6c963 <|
  consChunk 288 0x7fffffffffffffffffd97fd07ffffffffffffffffffb6f127fffffffffffffffffc77b6f <|
  consChunk 288 0x80000000000000009aac4f7680000000000000008bbb1a377ffffffffffffffffff9daab <|
  consChunk 288 0x80000000000000005998925980000000000000006d26e33680000000000000008ebba860 <|
  consChunk 288 0x800000000000000006deda66800000000000000039c19b2a80000000000000004c36086e <|
  consChunk 288 0x800000000000000016d050c0800000000000000023a257f080000000000000002f14b71f <|
  consChunk 288 0x8000000000000000004acf518000000000000000104e0369800000000000000008aa1d51 <|
  consChunk 288 0x80000000000000000482e2b6800000000000000001e4be6b80000000000000000c15b356 <|
  consChunk 288 0x800000000000000005ce529180000000000000000064daa780000000000000000601d64b <|
  consChunk 288 0x8000000000000000018631c5800000000000000002765b5e8000000000000000016b34d1 <|
  consChunk 288 0x800000000000000000e030b8800000000000000000faadda8000000000000000010c639f <|
  0x800000000000021e6c811c0f800000000000004909842b2a8000000000000001a28e3b4a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1715` pass. -/
theorem node1715_first : firstCheck 1715 node1715 = true := by
  cega

/-- The fields `13` to `24` of the node `1715` pass. -/
theorem node1715_second : fieldsCheck 13 12 1715 node1715 = true := by
  cega

/-- The stored value of the node `1716`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1716 : ℕ :=
  consChunk 288 0x800000000000000001a7c7568000000000000000086e96297ffffffffffffffff87bad06 <|
  consChunk 288 0x8000000000000000015994bd7ffffffffffffffffe32220c7ffffffffffffffffd8e4145 <|
  consChunk 288 0x7fffffffffffffffff315f6f800000000000000000b2c2bd7ffffffffffffffffeec93b2 <|
  consChunk 288 0x800000000000000000620f747fffffffffffffffff90cb10800000000000000000c4915b <|
  consChunk 288 0x7fffffffffffffffffab94647fffffffffffffffffbd9e3480000000000000000065eed3 <|
  consChunk 288 0x7fffffffffffffffffe0b1e48000000000000000005675007ffffffffffffffffff98bb3 <|
  consChunk 288 0x7ffffffffffffffffffb79978000000000000000003921f67fffffffffffffffffd7a60b <|
  consChunk 288 0x7fffffffffffffffffda76827ffffffffffffffffffb38e57fffffffffffffffffc8fc5c <|
  consChunk 288 0x80000000000000006ca2b82d8000000000000000613578b37ffffffffffffffffffa3e1f <|
  consChunk 288 0x800000000000000041cb108a80000000000000004ecc73608000000000000000655030f1 <|
  consChunk 288 0x800000000000000005376b5780000000000000002beaa55d800000000000000038e35088 <|
  consChunk 288 0x800000000000000011f5a6a980000000000000001bbaafb88000000000000000241f5bb5 <|
  consChunk 288 0x80000000000000000028ef7880000000000000000cefd8ec800000000000000006daa427 <|
  consChunk 288 0x8000000000000000034edc16800000000000000001a5e8038000000000000000098553db <|
  consChunk 288 0x80000000000000000492032d80000000000000000035e633800000000000000004f1b6bb <|
  consChunk 288 0x800000000000000001560d5b800000000000000001b7898f80000000000000000140908c <|
  consChunk 288 0x800000000000000000db56a3800000000000000000db3ea4800000000000000000a6c6a6 <|
  0x80000000000002107d0c5c5980000000000000482235f7778000000000000001a3324e0b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1716` pass. -/
theorem node1716_first : firstCheck 1716 node1716 = true := by
  cega

/-- The fields `13` to `24` of the node `1716` pass. -/
theorem node1716_second : fieldsCheck 13 12 1716 node1716 = true := by
  cega

/-- The stored value of the node `1717`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1717 : ℕ :=
  consChunk 288 0x8000000000000000019433d680000000000000000835340d7ffffffffffffffff8af57bf <|
  consChunk 288 0x80000000000000000149e2467ffffffffffffffffe44d09b7ffffffffffffffffda528c7 <|
  consChunk 288 0x7fffffffffffffffff3cb50b800000000000000000ac4eb47ffffffffffffffffef9cfd2 <|
  consChunk 288 0x8000000000000000005cde687fffffffffffffffff9811c3800000000000000000ba46b3 <|
  consChunk 288 0x7fffffffffffffffffb0f5ba7fffffffffffffffffbee5f58000000000000000005f9093 <|
  consChunk 288 0x7fffffffffffffffffe40fd480000000000000000052a1b77ffffffffffffffffffb52ee <|
  consChunk 288 0x7ffffffffffffffffffa20f58000000000000000003577f67fffffffffffffffffd863cf <|
  consChunk 288 0x7fffffffffffffffffdbe71b7ffffffffffffffffff9e0d87fffffffffffffffffcb7eb5 <|
  consChunk 288 0x80000000000000002a49082880000000000000002579cd247ffffffffffffffffffb8e27 <|
  consChunk 288 0x80000000000000001bc0615180000000000000002025d2988000000000000000282c211c <|
  consChunk 288 0x800000000000000002477c7e800000000000000013c3b5e58000000000000000189f3f0d <|
  consChunk 288 0x8000000000000000086711b880000000000000000ca5b2f88000000000000000100b2d5d <|
  consChunk 288 0x80000000000000000008877d8000000000000000061b225380000000000000000330692b <|
  consChunk 288 0x80000000000000000162e6cf800000000000000000dadd3c8000000000000000047353e4 <|
  consChunk 288 0x80000000000000000228798080000000000000000009f3788000000000000000026b3759 <|
  consChunk 288 0x800000000000000000b6aa93800000000000000000a9213e800000000000000000a874a1 <|
  consChunk 288 0x800000000000000000d693ec8000000000000000007182a9800000000000000000334de1 <|
  0x80000000000001de5146ded180000000000000475584e29c8000000000000001a34763b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1717` pass. -/
theorem node1717_first : firstCheck 1717 node1717 = true := by
  cega

/-- The fields `13` to `24` of the node `1717` pass. -/
theorem node1717_second : fieldsCheck 13 12 1717 node1717 = true := by
  cega

/-- The stored value of the node `1718`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1718 : ℕ :=
  consChunk 288 0x8000000000000000017b4cbb800000000000000007f7125f7ffffffffffffffff8e7746e <|
  consChunk 288 0x80000000000000000135f8607ffffffffffffffffe5be90c7ffffffffffffffffdc0c659 <|
  consChunk 288 0x7fffffffffffffffff4b94d5800000000000000000a48eb47fffffffffffffffff0acd16 <|
  consChunk 288 0x800000000000000000561a327fffffffffffffffffa1e1ed800000000000000000acdc3c <|
  consChunk 288 0x7fffffffffffffffffb830e97fffffffffffffffffc010eb800000000000000000570637 <|
  consChunk 288 0x7fffffffffffffffffe8d7618000000000000000004dcecd7ffffffffffffffffffdf5b2 <|
  consChunk 288 0x7ffffffffffffffffff8055180000000000000000030890d7fffffffffffffffffd90b6a <|
  consChunk 288 0x7fffffffffffffffffdda9817ffffffffffffffffff7c4177fffffffffffffffffceae37 <|
  consChunk 288 0x800000000000000009e2cc138000000000000000095ed63e7ffffffffffffffffffd7e96 <|
  consChunk 288 0x80000000000000000680662e8000000000000000075408068000000000000000094d4f43 <|
  consChunk 288 0x80000000000000000078c7d8800000000000000004f1c7a0800000000000000005ba0ef0 <|
  consChunk 288 0x800000000000000001ee8bd6800000000000000002b616de8000000000000000034b6e00 <|
  consChunk 288 0x800000000000000000042933800000000000000001619bcb800000000000000000aa95b7 <|
  consChunk 288 0x80000000000000000050cc3f8000000000000000002a0cb1800000000000000001020e3d <|
  consChunk 288 0x80000000000000000087fc5d80000000000000000004f8d18000000000000000007ef63f <|
  consChunk 288 0x8000000000000000002a083980000000000000000028365e8000000000000000001fb4c2 <|
  consChunk 288 0x800000000000000000d1e83480000000000000000014755b800000000000000000100e31 <|
  0x80000000000001df91eb92418000000000000046a2b989da8000000000000001a2ccba36

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1718` pass. -/
theorem node1718_first : firstCheck 1718 node1718 = true := by
  cega

/-- The fields `13` to `24` of the node `1718` pass. -/
theorem node1718_second : fieldsCheck 13 12 1718 node1718 = true := by
  cega

/-- The stored value of the node `1719`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1719 : ℕ :=
  consChunk 288 0x80000000000000000160cc4b800000000000000007b7f9e37ffffffffffffffff920784d <|
  consChunk 288 0x80000000000000000120ca7a7ffffffffffffffffe744dc77ffffffffffffffffdddbf2b <|
  consChunk 288 0x7fffffffffffffffff5b89428000000000000000009c6f6d7fffffffffffffffff1ced6f <|
  consChunk 288 0x8000000000000000004edc2b7fffffffffffffffffac7b3a8000000000000000009e7d49 <|
  consChunk 288 0x7fffffffffffffffffbffec87fffffffffffffffffc12e148000000000000000004dcf57 <|
  consChunk 288 0x7fffffffffffffffffee10f980000000000000000048af9f80000000000000000000dda8 <|
  consChunk 288 0x7ffffffffffffffffff5ab578000000000000000002b35337fffffffffffffffffd9a946 <|
  consChunk 288 0x7fffffffffffffffffdf83f57ffffffffffffffffff5681b7fffffffffffffffffd211d9 <|
  consChunk 288 0x800000000000000025bc8583800000000000000023ada3e27fffffffffffffffffffa22a <|
  consChunk 288 0x8000000000000000133aa3c78000000000000000187a99ca800000000000000021c148d3 <|
  consChunk 288 0x80000000000000000146bab380000000000000000b65a11480000000000000000f7cc328 <|
  consChunk 288 0x800000000000000003c95b5c800000000000000005ff4219800000000000000008480c51 <|
  consChunk 288 0x8000000000000000001f548180000000000000000297783d80000000000000000156e124 <|
  consChunk 288 0x800000000000000000f6bf228000000000000000002415c5800000000000000001fb9d93 <|
  consChunk 288 0x80000000000000000100abe48000000000000000002adefe800000000000000000bdfaff <|
  consChunk 288 0x80000000000000000022775a8000000000000000009d52638000000000000000001655fe <|
  consChunk 288 0x800000000000000000cd531d800000000000000000108d1e8000000000000000005912c8 <|
  0x80000000000001e15d110e008000000000000045eef426f18000000000000001a25f061f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1719` pass. -/
theorem node1719_first : firstCheck 1719 node1719 = true := by
  cega

/-- The fields `13` to `24` of the node `1719` pass. -/
theorem node1719_second : fieldsCheck 13 12 1719 node1719 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
