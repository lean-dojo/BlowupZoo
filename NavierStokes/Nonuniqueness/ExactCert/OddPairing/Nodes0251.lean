/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0239
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2008` to `2015` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2008` to `2015`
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

* `node2008` to `node2015`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2008_first`, `_second` to `node2015_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2008`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2008 : ℕ :=
  consChunk 288 0x8000000000000000000003008000000000000000000002d17ffffffffffffffffffffa2d <|
  consChunk 288 0x8000000000000000000001ad7ffffffffffffffffffffdfb7ffffffffffffffffffffda9 <|
  consChunk 288 0x7ffffffffffffffffffffed180000000000000000000008e7ffffffffffffffffffffeb2 <|
  consChunk 288 0x8000000000000000000000687fffffffffffffffffffff598000000000000000000000ef <|
  consChunk 288 0x7fffffffffffffffffffff867fffffffffffffffffffffbc800000000000000000000086 <|
  consChunk 288 0x7fffffffffffffffffffffca800000000000000000000074800000000000000000000005 <|
  consChunk 288 0x7fffffffffffffffffffffee8000000000000000000000547fffffffffffffffffffffb3 <|
  consChunk 288 0x7fffffffffffffffffffffa97ffffffffffffffffffffff57fffffffffffffffffffff98 <|
  consChunk 288 0x8000000000000000c2d594d080000000000000090f4d964b800000000000000000000004 <|
  consChunk 288 0x80000000000000004e33ac9480000000000000006278e697800000000000000080a8c0ee <|
  consChunk 288 0x8000000000000000064fc75e800000000000000031483fed8000000000000000424f58f3 <|
  consChunk 288 0x800000000000000012f949bd80000000000000001daa4fe1800000000000000027dc6448 <|
  consChunk 288 0x8000000000000000004f60f480000000000000000d6541bf8000000000000000071d1ae4 <|
  consChunk 288 0x800000000000000003f1faa88000000000000000016dc80180000000000000000a038aa6 <|
  consChunk 288 0x800000000000000004cf52698000000000000000006c71cd800000000000000004c50d95 <|
  consChunk 288 0x800000000000000001242c308000000000000000023b785e8000000000000000010fb9bb <|
  consChunk 288 0x800000000000000000000002800000000000000000ba22968000000000000000010832e7 <|
  0x80000000000004c6547d2c60800000000000000b5752da17800000000000000003c991f7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2008` pass. -/
theorem node2008_first : firstCheck 2008 node2008 = true := by
  cega

/-- The fields `13` to `24` of the node `2008` pass. -/
theorem node2008_second : fieldsCheck 13 12 2008 node2008 = true := by
  cega

/-- The stored value of the node `2009`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2009 : ℕ :=
  consChunk 288 0x80000000000000000000027c8000000000000000000001fc7ffffffffffffffffffff936 <|
  consChunk 288 0x80000000000000000000014b7ffffffffffffffffffffe617ffffffffffffffffffffe2c <|
  consChunk 288 0x7fffffffffffffffffffff1880000000000000000000007b7fffffffffffffffffffff01 <|
  consChunk 288 0x80000000000000000000004d7fffffffffffffffffffff868000000000000000000000b7 <|
  consChunk 288 0x7fffffffffffffffffffffa67fffffffffffffffffffffc5800000000000000000000063 <|
  consChunk 288 0x7fffffffffffffffffffffdc80000000000000000000005c80000000000000000000000b <|
  consChunk 288 0x7fffffffffffffffffffffeb80000000000000000000003d7fffffffffffffffffffffbf <|
  consChunk 288 0x7fffffffffffffffffffffb87ffffffffffffffffffffff17fffffffffffffffffffffac <|
  consChunk 288 0x8000000000000000f7879d658000000000000016c8405043800000000000000000000007 <|
  consChunk 288 0x8000000000000000410441e7800000000000000053415fab80000000000000006d8ccdd4 <|
  consChunk 288 0x8000000000000000067602598000000000000000291cc21d800000000000000037655fe6 <|
  consChunk 288 0x80000000000000000ff9ede5800000000000000018c997468000000000000000216a898e <|
  consChunk 288 0x8000000000000000003f5cbd80000000000000000b3fc516800000000000000005f5a924 <|
  consChunk 288 0x80000000000000000342a1c48000000000000000013a5c0580000000000000000868d583 <|
  consChunk 288 0x80000000000000000409b821800000000000000000573a0880000000000000000408edb9 <|
  consChunk 288 0x800000000000000000fb5d98800000000000000001d439f6800000000000000000ebc635 <|
  consChunk 288 0x8000000000000000000000028000000000000000009f5a06800000000000000000d616b1 <|
  0x80000000000005d341d823978000000000000010e88ae86c8000000000000000028fe361

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2009` pass. -/
theorem node2009_first : firstCheck 2009 node2009 = true := by
  cega

/-- The fields `13` to `24` of the node `2009` pass. -/
theorem node2009_second : fieldsCheck 13 12 2009 node2009 = true := by
  cega

/-- The stored value of the node `2010`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2010 : ℕ :=
  consChunk 288 0x8000000000000000000001388000000000000000000000407ffffffffffffffffffff87e <|
  consChunk 288 0x8000000000000000000000697fffffffffffffffffffff567fffffffffffffffffffff57 <|
  consChunk 288 0x7fffffffffffffffffffffb98000000000000000000000467fffffffffffffffffffffba <|
  consChunk 288 0x8000000000000000000000127fffffffffffffffffffffec800000000000000000000035 <|
  consChunk 288 0x7ffffffffffffffffffffff07fffffffffffffffffffffdc800000000000000000000011 <|
  consChunk 288 0x800000000000000000000004800000000000000000000024800000000000000000000016 <|
  consChunk 288 0x7fffffffffffffffffffffe680000000000000000000000a7fffffffffffffffffffffda <|
  consChunk 288 0x7fffffffffffffffffffffdd7fffffffffffffffffffffe97fffffffffffffffffffffda <|
  consChunk 288 0x80000000000000015be0cdda800000000000003379a3270580000000000000000000000d <|
  consChunk 288 0x80000000000000002417beba80000000000000003086171080000000000000004443866d <|
  consChunk 288 0x800000000000000006d42a3a800000000000000016d2104a80000000000000001ed099a2 <|
  consChunk 288 0x80000000000000000932672a80000000000000000df242a0800000000000000012df8880 <|
  consChunk 288 0x8000000000000000001c6b0f80000000000000000670cfb1800000000000000003636917 <|
  consChunk 288 0x800000000000000001be03a4800000000000000000c498ce800000000000000004ccb92b <|
  consChunk 288 0x8000000000000000024e243f80000000000000000028eea280000000000000000261078b <|
  consChunk 288 0x8000000000000000009ecbaf800000000000000000f0604180000000000000000097fcd8 <|
  consChunk 288 0x80000000000000000000000280000000000000000062c1ca80000000000000000067aa63 <|
  0x80000000000006db29d1381d8000000000000017719fc6f7800000000000000001e4b0ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2010` pass. -/
theorem node2010_first : firstCheck 2010 node2010 = true := by
  cega

/-- The fields `13` to `24` of the node `2010` pass. -/
theorem node2010_second : fieldsCheck 13 12 2010 node2010 = true := by
  cega

/-- The stored value of the node `2011`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2011 : ℕ :=
  consChunk 288 0x8000000000000000000000167ffffffffffffffffffffe817ffffffffffffffffffff6eb <|
  consChunk 288 0x7fffffffffffffffffffff9d80000000000000000000003180000000000000000000006e <|
  consChunk 288 0x80000000000000000000004580000000000000000000001e80000000000000000000005d <|
  consChunk 288 0x7fffffffffffffffffffffe08000000000000000000000447fffffffffffffffffffffc8 <|
  consChunk 288 0x80000000000000000000002e7ffffffffffffffffffffff67fffffffffffffffffffffcd <|
  consChunk 288 0x8000000000000000000000227ffffffffffffffffffffff1800000000000000000000019 <|
  consChunk 288 0x7fffffffffffffffffffffe77fffffffffffffffffffffde7ffffffffffffffffffffff9 <|
  consChunk 288 0x8000000000000000000000027fffffffffffffffffffffe7800000000000000000000006 <|
  consChunk 288 0x80000000000000023fb0914680000000000000668767500980000000000000000000000e <|
  consChunk 288 0x80000000000000000ebde268800000000000000017a82d3880000000000000002e87ea61 <|
  consChunk 288 0x800000000000000009c9b21480000000000000000808c2fb80000000000000000b694062 <|
  consChunk 288 0x800000000000000003a3485e80000000000000000545fe5b8000000000000000075590ed <|
  consChunk 288 0x800000000000000000031e5c8000000000000000027d53618000000000000000014c4492 <|
  consChunk 288 0x8000000000000000008ce64d8000000000000000005d1a0b800000000000000001d4e38e <|
  consChunk 288 0x800000000000000000e0d2e480000000000000000009497b800000000000000000fcc6ae <|
  consChunk 288 0x8000000000000000004d002e8000000000000000004163da8000000000000000004e1966 <|
  consChunk 288 0x8000000000000000000000028000000000000000002e7dbf80000000000000000015951e <|
  0x80000000000007dee97f1141800000000000001ee98290f28000000000000000017d98f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2011` pass. -/
theorem node2011_first : firstCheck 2011 node2011 = true := by
  cega

/-- The fields `13` to `24` of the node `2011` pass. -/
theorem node2011_second : fieldsCheck 13 12 2011 node2011 = true := by
  cega

/-- The stored value of the node `2012`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2012 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffffe47ffffffffffffffffffffd947ffffffffffffffffffff380 <|
  consChunk 288 0x7fffffffffffffffffffff718000000000000000000000568000000000000000000000c1 <|
  consChunk 288 0x80000000000000000000005780000000000000000000002a800000000000000000000079 <|
  consChunk 288 0x7fffffffffffffffffffffe280000000000000000000004a7fffffffffffffffffffffc4 <|
  consChunk 288 0x8000000000000000000000318000000000000000000000067fffffffffffffffffffffcd <|
  consChunk 288 0x80000000000000000000001a7fffffffffffffffffffffe680000000000000000000000c <|
  consChunk 288 0x7ffffffffffffffffffffff57fffffffffffffffffffffdc80000000000000000000000c <|
  consChunk 288 0x8000000000000000000000127ffffffffffffffffffffff4800000000000000000000012 <|
  consChunk 288 0x8000000000000003e52c628080000000000000b67fd4ba9d800000000000000000000003 <|
  consChunk 288 0x8000000000000000122fe49e80000000000000001ea002a480000000000000004b22a279 <|
  consChunk 288 0x800000000000000011283f98800000000000000006ecff7780000000000000000b3e994f <|
  consChunk 288 0x800000000000000003114d00800000000000000004d80bd88000000000000000071d2c9a <|
  consChunk 288 0x8000000000000000000806fc8000000000000000020ac90c8000000000000000011c00fb <|
  consChunk 288 0x8000000000000000008acc4a8000000000000000004236278000000000000000017ee4a1 <|
  consChunk 288 0x800000000000000000b564cc80000000000000000014e579800000000000000000c257be <|
  consChunk 288 0x80000000000000000036616d800000000000000000499eae8000000000000000003b5894 <|
  consChunk 288 0x800000000000000000000002800000000000000000231009800000000000000000205610 <|
  0x80000000000008e460314b6b80000000000000277882af74800000000000000001390444

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2012` pass. -/
theorem node2012_first : firstCheck 2012 node2012 = true := by
  cega

/-- The fields `13` to `24` of the node `2012` pass. -/
theorem node2012_second : fieldsCheck 13 12 2012 node2012 = true := by
  cega

/-- The stored value of the node `2013`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2013 : ℕ :=
  consChunk 288 0x8000000000000000000000df7ffffffffffffffffffffdb87fffffffffffffffffffedf3 <|
  consChunk 288 0x8000000000000000000000097fffffffffffffffffffff9d80000000000000000000001f <|
  consChunk 288 0x7fffffffffffffffffffffd68000000000000000000000757fffffffffffffffffffffee <|
  consChunk 288 0x80000000000000000000001f7fffffffffffffffffffffef80000000000000000000003e <|
  consChunk 288 0x7fffffffffffffffffffffed80000000000000000000000980000000000000000000001f <|
  consChunk 288 0x7fffffffffffffffffffffe580000000000000000000000d7fffffffffffffffffffffed <|
  consChunk 288 0x80000000000000000000001080000000000000000000000a800000000000000000000010 <|
  consChunk 288 0x8000000000000000000000068000000000000000000000107ffffffffffffffffffffff8 <|
  consChunk 288 0x800000000000000661668e0d80000000000001279c3f73457fffffffffffffffffffffeb <|
  consChunk 288 0x80000000000000002c55d64c8000000000000000435380df800000000000000096d14e64 <|
  consChunk 288 0x80000000000000001d18e70c80000000000000001273861f80000000000000001cd7c00d <|
  consChunk 288 0x8000000000000000073267c480000000000000000c1379cf80000000000000001170b194 <|
  consChunk 288 0x80000000000000000026dca8800000000000000004e31bba800000000000000002b2abbd <|
  consChunk 288 0x8000000000000000019be1e8800000000000000000743184800000000000000003a14742 <|
  consChunk 288 0x800000000000000001b7abbe80000000000000000045f77e800000000000000001a558c3 <|
  consChunk 288 0x8000000000000000005b6502800000000000000000f5c1d38000000000000000006162c3 <|
  consChunk 288 0x80000000000000000000000280000000000000000040578e8000000000000000007c7c67 <|
  0x80000000000009f7bef5fc968000000000000031a7dc7fc180000000000000000105cd80

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2013` pass. -/
theorem node2013_first : firstCheck 2013 node2013 = true := by
  cega

/-- The fields `13` to `24` of the node `2013` pass. -/
theorem node2013_second : fieldsCheck 13 12 2013 node2013 = true := by
  cega

/-- The stored value of the node `2014`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2014 : ℕ :=
  consChunk 288 0x80000000000000000000028e7ffffffffffffffffffffe737fffffffffffffffffffe6d5 <|
  consChunk 288 0x8000000000000000000001117ffffffffffffffffffffe617ffffffffffffffffffffeef <|
  consChunk 288 0x7fffffffffffffffffffff028000000000000000000000e67fffffffffffffffffffff06 <|
  consChunk 288 0x80000000000000000000007d7fffffffffffffffffffff608000000000000000000000fe <|
  consChunk 288 0x7fffffffffffffffffffff8380000000000000000000000280000000000000000000009c <|
  consChunk 288 0x7fffffffffffffffffffff9a8000000000000000000000517fffffffffffffffffffffc6 <|
  consChunk 288 0x80000000000000000000002f800000000000000000000054800000000000000000000007 <|
  consChunk 288 0x7fffffffffffffffffffffe98000000000000000000000327fffffffffffffffffffffc6 <|
  consChunk 288 0x80000000000000099ca9c19b80000000000001baf5505e157fffffffffffffffffffffce <|
  consChunk 288 0x80000000000000004a844d7080000000000000006ef078b38000000000000000f0d77747 <|
  consChunk 288 0x80000000000000002c3f29b680000000000000001ff6ed6a8000000000000000316e1971 <|
  consChunk 288 0x80000000000000000c42f760800000000000000014af926280000000000000001dc2c1be <|
  consChunk 288 0x800000000000000000461d448000000000000000085d9fd68000000000000000049e54b1 <|
  consChunk 288 0x800000000000000002d0bcb4800000000000000000be6b1e8000000000000000063aea8a <|
  consChunk 288 0x800000000000000002f1a01b80000000000000000079433c800000000000000002c9d799 <|
  consChunk 288 0x800000000000000000938e30800000000000000001b2713c8000000000000000009c9b63 <|
  consChunk 288 0x8000000000000000000000028000000000000000006a368b800000000000000000dda773 <|
  0x8000000000000aff094bc182800000000000003c705f6fbc800000000000000000e275bd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2014` pass. -/
theorem node2014_first : firstCheck 2014 node2014 = true := by
  cega

/-- The fields `13` to `24` of the node `2014` pass. -/
theorem node2014_second : fieldsCheck 13 12 2014 node2014 = true := by
  cega

/-- The stored value of the node `2015`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2015 : ℕ :=
  consChunk 288 0x8000000000000000000004147ffffffffffffffffffffeeb7fffffffffffffffffffdf43 <|
  consChunk 288 0x8000000000000000000001f17ffffffffffffffffffffd4b7ffffffffffffffffffffded <|
  consChunk 288 0x7ffffffffffffffffffffe5080000000000000000000014d7ffffffffffffffffffffe41 <|
  consChunk 288 0x8000000000000000000000cb7ffffffffffffffffffffee98000000000000000000001a2 <|
  consChunk 288 0x7fffffffffffffffffffff2a7ffffffffffffffffffffff9800000000000000000000106 <|
  consChunk 288 0x7fffffffffffffffffffff5c80000000000000000000008c7fffffffffffffffffffffa9 <|
  consChunk 288 0x8000000000000000000000468000000000000000000000917ffffffffffffffffffffffd <|
  consChunk 288 0x7fffffffffffffffffffffce80000000000000000000004c7fffffffffffffffffffff99 <|
  consChunk 288 0x800000000000000d6f607278800000000000026eae92d76f7fffffffffffffffffffffb8 <|
  consChunk 288 0x8000000000000000598908c0800000000000000089fb947a800000000000000136d44993 <|
  consChunk 288 0x80000000000000003ced779a80000000000000002495a080800000000000000039e9400b <|
  consChunk 288 0x80000000000000000e6651e5800000000000000018376b04800000000000000023516914 <|
  consChunk 288 0x8000000000000000004c1e16800000000000000009be8a4380000000000000000563beee <|
  consChunk 288 0x800000000000000003354180800000000000000000ea3f0b8000000000000000073d7dae <|
  consChunk 288 0x80000000000000000366e8fa8000000000000000008b2e0e8000000000000000034cd2ea <|
  consChunk 288 0x800000000000000000b49024800000000000000001e9dcca800000000000000000c7af6b <|
  consChunk 288 0x8000000000000000000000028000000000000000008328c4800000000000000000f6a92a <|
  0x8000000000000bf12917658f800000000000004749c59106800000000000000000c9971b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2015` pass. -/
theorem node2015_first : firstCheck 2015 node2015 = true := by
  cega

/-- The fields `13` to `24` of the node `2015` pass. -/
theorem node2015_second : fieldsCheck 13 12 2015 node2015 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
