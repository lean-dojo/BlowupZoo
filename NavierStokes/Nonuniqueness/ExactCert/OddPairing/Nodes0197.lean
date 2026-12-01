/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0185
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1576` to `1583` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1576` to `1583`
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

* `node1576` to `node1583`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1576_first`, `_second` to `node1583_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1576`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1576 : ℕ :=
  consChunk 288 0x8000000000000000140388578000000000000000707772b97fffffffffffffff9bd9aceb <|
  consChunk 288 0x8000000000000000105322247fffffffffffffffe995b0ac7fffffffffffffffe0fa5381 <|
  consChunk 288 0x7ffffffffffffffff6aeea4d800000000000000008e776a77ffffffffffffffff337bd70 <|
  consChunk 288 0x80000000000000000474839d7ffffffffffffffffb54b069800000000000000008f2827f <|
  consChunk 288 0x7ffffffffffffffffc6a7d787ffffffffffffffffc6a18438000000000000000045b7f71 <|
  consChunk 288 0x7fffffffffffffffff0466d08000000000000000041e16778000000000000000001234e6 <|
  consChunk 288 0x7fffffffffffffffff646f5b8000000000000000026880cd7ffffffffffffffffdcfeb50 <|
  consChunk 288 0x7ffffffffffffffffe285e1e7fffffffffffffffff5d35027ffffffffffffffffd64c6f5 <|
  consChunk 288 0x80000000000000006462197a80000000000000005938eed47ffffffffffffffffffd59c6 <|
  consChunk 288 0x80000000000000003e96ab0880000000000000004a46c2ac80000000000000005e554d42 <|
  consChunk 288 0x80000000000000000525c80480000000000000002aa43606800000000000000036bd63b6 <|
  consChunk 288 0x800000000000000011e89b2f80000000000000001b88d782800000000000000023b266f9 <|
  consChunk 288 0x8000000000000000001d688880000000000000000cf7ed37800000000000000006e24e46 <|
  consChunk 288 0x800000000000000003267243800000000000000001c2039480000000000000000980f564 <|
  consChunk 288 0x8000000000000000048b621780000000000000000025875880000000000000000517590f <|
  consChunk 288 0x8000000000000000016bd7d780000000000000000193c44a800000000000000001590bb0 <|
  consChunk 288 0x80000000000000000bb1d2b0800000000000000000ec36d18000000000000000008943f7 <|
  0x8000000000000220b3ac4fe7800000000000010787be6b2d8000000000000001a6a5e9be

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1576` pass. -/
theorem node1576_first : firstCheck 1576 node1576 = true := by
  cega

/-- The fields `13` to `24` of the node `1576` pass. -/
theorem node1576_second : fieldsCheck 13 12 1576 node1576 = true := by
  cega

/-- The stored value of the node `1577`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1577 : ℕ :=
  consChunk 288 0x800000000000000013d3489880000000000000006ec6ab4d7fffffffffffffff9d5934cf <|
  consChunk 288 0x8000000000000000102afe817fffffffffffffffe9d5a3e37fffffffffffffffe15bfbe4 <|
  consChunk 288 0x7ffffffffffffffff6be7c19800000000000000008cb0faf7ffffffffffffffff3543d28 <|
  consChunk 288 0x8000000000000000046c62967ffffffffffffffffb578a88800000000000000008e1b5be <|
  consChunk 288 0x7ffffffffffffffffc6d52457ffffffffffffffffc799bc1800000000000000004577ffe <|
  consChunk 288 0x7ffffffffffffffffeff569f800000000000000004138d668000000000000000000c4db7 <|
  consChunk 288 0x7fffffffffffffffff6be9f880000000000000000266bd937ffffffffffffffffdd985f7 <|
  consChunk 288 0x7ffffffffffffffffe2df3aa7fffffffffffffffff64d27a7ffffffffffffffffd6b2eb5 <|
  consChunk 288 0x800000000000000029f4a248800000000000000024cf930f7ffffffffffffffffff95780 <|
  consChunk 288 0x80000000000000001ca4f62e800000000000000020bb631b8000000000000000283d8b83 <|
  consChunk 288 0x8000000000000000026c0c5a800000000000000014ee624b800000000000000019be0c81 <|
  consChunk 288 0x80000000000000000918f89480000000000000000d9a7c038000000000000000111ee5c3 <|
  consChunk 288 0x80000000000000000003ab16800000000000000006a3d8d8800000000000000003760c80 <|
  consChunk 288 0x8000000000000000016de01c800000000000000000f8d788800000000000000004d24853 <|
  consChunk 288 0x800000000000000002564bbd80000000000000000003257b800000000000000002aeeb95 <|
  consChunk 288 0x800000000000000000cfbadc800000000000000000a68233800000000000000000c0aa6b <|
  consChunk 288 0x80000000000000000b8121bf8000000000000000008205aa8000000000000000002a7943 <|
  0x800000000000020356f41429800000000000010578c0f9dd8000000000000001a680dfbc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1577` pass. -/
theorem node1577_first : firstCheck 1577 node1577 = true := by
  cega

/-- The fields `13` to `24` of the node `1577` pass. -/
theorem node1577_second : fieldsCheck 13 12 1577 node1577 = true := by
  cega

/-- The stored value of the node `1578`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1578 : ℕ :=
  consChunk 288 0x800000000000000013ba4c7380000000000000006d3379797fffffffffffffff9ebd8e7f <|
  consChunk 288 0x8000000000000000101551ef7fffffffffffffffea01c3827fffffffffffffffe1a7cf27 <|
  consChunk 288 0x7ffffffffffffffff6bef660800000000000000008b4b4397ffffffffffffffff3607517 <|
  consChunk 288 0x8000000000000000046afd517ffffffffffffffffb4fc235800000000000000008de4cb5 <|
  consChunk 288 0x7ffffffffffffffffc6860c27ffffffffffffffffc893e0a8000000000000000045ca3b8 <|
  consChunk 288 0x7ffffffffffffffffef4823d8000000000000000040d6a0180000000000000000002f741 <|
  consChunk 288 0x7fffffffffffffffff7664ed8000000000000000026a4dea7ffffffffffffffffde346a1 <|
  consChunk 288 0x7ffffffffffffffffe3215677fffffffffffffffff6f76fe7ffffffffffffffffd6e9fb5 <|
  consChunk 288 0x800000000000000015e8a1448000000000000000143ef1637ffffffffffffffffff2cfc1 <|
  consChunk 288 0x80000000000000000d333a9a80000000000000000f79f4948000000000000000142c4859 <|
  consChunk 288 0x800000000000000000e596888000000000000000093c1e3f80000000000000000b48f755 <|
  consChunk 288 0x8000000000000000037159c58000000000000000050052b58000000000000000064151d9 <|
  consChunk 288 0x8000000000000000000bdbe48000000000000000026f187280000000000000000130c59a <|
  consChunk 288 0x800000000000000000a55a5f8000000000000000003e7f5f800000000000000001ccc3d9 <|
  consChunk 288 0x800000000000000000ef8d488000000000000000000ffaa7800000000000000000d348a8 <|
  consChunk 288 0x8000000000000000003d20b780000000000000000059dc808000000000000000002db1e4 <|
  consChunk 288 0x80000000000000000b512b2e8000000000000000001e0a708000000000000000002a75b9 <|
  0x8000000000000206a759d6688000000000000103709073128000000000000001a6564c0d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1578` pass. -/
theorem node1578_first : firstCheck 1578 node1578 = true := by
  cega

/-- The fields `13` to `24` of the node `1578` pass. -/
theorem node1578_second : fieldsCheck 13 12 1578 node1578 = true := by
  cega

/-- The stored value of the node `1579`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1579 : ℕ :=
  consChunk 288 0x800000000000000013ab5b2280000000000000006bb054157fffffffffffffffa01364ec <|
  consChunk 288 0x80000000000000001007a2bd7fffffffffffffffea2520ab7fffffffffffffffe1e9b7b0 <|
  consChunk 288 0x7ffffffffffffffff6b914d5800000000000000008a11afe7ffffffffffffffff365b055 <|
  consChunk 288 0x8000000000000000046c6cc37ffffffffffffffffb439083800000000000000008e0942f <|
  consChunk 288 0x7ffffffffffffffffc6033077ffffffffffffffffc98c959800000000000000004659925 <|
  consChunk 288 0x7ffffffffffffffffee758ac800000000000000004092f527ffffffffffffffffff8482d <|
  consChunk 288 0x7fffffffffffffffff8208308000000000000000027017027ffffffffffffffffdecffe4 <|
  consChunk 288 0x7ffffffffffffffffe358e7b7fffffffffffffffff7b48367ffffffffffffffffd70c7bf <|
  consChunk 288 0x800000000000000039234dc7800000000000000035871d377fffffffffffffffffeb477a <|
  consChunk 288 0x80000000000000001d4cc09880000000000000002507b216800000000000000033082353 <|
  consChunk 288 0x800000000000000001d5dd7980000000000000001175b07d8000000000000000178fc5a6 <|
  consChunk 288 0x800000000000000005b25cd6800000000000000008ed8dc780000000000000000c26e060 <|
  consChunk 288 0x8000000000000000002f485c800000000000000003e17c7d800000000000000001f7f35e <|
  consChunk 288 0x80000000000000000175aed28000000000000000002dab60800000000000000002f9e78f <|
  consChunk 288 0x80000000000000000185d59b80000000000000000041963a80000000000000000111132c <|
  consChunk 288 0x8000000000000000002e715a800000000000000000ee929380000000000000000019f412 <|
  consChunk 288 0x80000000000000000b21ec5680000000000000000012e7f38000000000000000008a2888 <|
  0x8000000000000207685a3d4e80000000000001015f0b42c48000000000000001a6407e01

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1579` pass. -/
theorem node1579_first : firstCheck 1579 node1579 = true := by
  cega

/-- The fields `13` to `24` of the node `1579` pass. -/
theorem node1579_second : fieldsCheck 13 12 1579 node1579 = true := by
  cega

/-- The stored value of the node `1580`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1580 : ℕ :=
  consChunk 288 0x800000000000000013978b4c80000000000000006a2df05c7fffffffffffffffa168fd1c <|
  consChunk 288 0x80000000000000000ff6203a7fffffffffffffffea4c36ee7fffffffffffffffe22f299a <|
  consChunk 288 0x7ffffffffffffffff6b6aee38000000000000000088c8e097ffffffffffffffff36e6a79 <|
  consChunk 288 0x8000000000000000046c4ca47ffffffffffffffffb39f8ce800000000000000008dfdca6 <|
  consChunk 288 0x7ffffffffffffffffc59e7147ffffffffffffffffca801988000000000000000046c606e <|
  consChunk 288 0x7ffffffffffffffffedbb857800000000000000004040f207fffffffffffffffffee9922 <|
  consChunk 288 0x7fffffffffffffffff8cc1548000000000000000027498387ffffffffffffffffdf67f4b <|
  consChunk 288 0x7ffffffffffffffffe3944f97fffffffffffffffff86305f7ffffffffffffffffd738bd8 <|
  consChunk 288 0x80000000000000007709e17c80000000000000006da1b3617fffffffffffffffffe474a9 <|
  consChunk 288 0x80000000000000003ffc90ca80000000000000004ff2a4e080000000000000006bca00d8 <|
  consChunk 288 0x80000000000000000478eee480000000000000002712a21d800000000000000034b8f6a2 <|
  consChunk 288 0x80000000000000000e1575c38000000000000000163fd5ee80000000000000001e0c5010 <|
  consChunk 288 0x80000000000000000050f4cc800000000000000009d842a78000000000000000052d4022 <|
  consChunk 288 0x80000000000000000336c36b800000000000000000d50a568000000000000000076c3ad1 <|
  consChunk 288 0x800000000000000003a37c848000000000000000006f685a800000000000000003394483 <|
  consChunk 288 0x800000000000000000b10952800000000000000001ebe5cb800000000000000000962f06 <|
  consChunk 288 0x80000000000000000af3629d80000000000000000069e73b800000000000000000fbce35 <|
  0x8000000000000208ee6dc2e480000000000000ff40eae3678000000000000001a645538d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1580` pass. -/
theorem node1580_first : firstCheck 1580 node1580 = true := by
  cega

/-- The fields `13` to `24` of the node `1580` pass. -/
theorem node1580_second : fieldsCheck 13 12 1580 node1580 = true := by
  cega

/-- The stored value of the node `1581`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1581 : ℕ :=
  consChunk 288 0x8000000000000000137183b58000000000000000689e93937fffffffffffffffa2cb1d4f <|
  consChunk 288 0x80000000000000000fd636727fffffffffffffffea8233877fffffffffffffffe28433fb <|
  consChunk 288 0x7ffffffffffffffff6c0920180000000000000000873b9c17ffffffffffffffff384062d <|
  consChunk 288 0x80000000000000000466b0af7ffffffffffffffffb3940e9800000000000000008d45f65 <|
  consChunk 288 0x7ffffffffffffffffc5a10ec7ffffffffffffffffcb6b1a88000000000000000046b9a91 <|
  consChunk 288 0x7ffffffffffffffffed516dd800000000000000003fb86927fffffffffffffffffe801ab <|
  consChunk 288 0x7fffffffffffffffff94b75a80000000000000000274aec87ffffffffffffffffdff9868 <|
  consChunk 288 0x7ffffffffffffffffe3e07b27fffffffffffffffff8e52d97ffffffffffffffffd789e77 <|
  consChunk 288 0x80000000000000009ce4dbe880000000000000008e9ae52b7fffffffffffffffffdfdeb9 <|
  consChunk 288 0x800000000000000058ded91880000000000000006d11e28680000000000000008ff209c6 <|
  consChunk 288 0x800000000000000006a3d0a180000000000000003868d0c680000000000000004ae6b0d1 <|
  consChunk 288 0x800000000000000015bd686d8000000000000000220c1cc680000000000000002d413ee6 <|
  consChunk 288 0x800000000000000000555bd280000000000000000f71897f8000000000000000082f3365 <|
  consChunk 288 0x80000000000000000478cb2a800000000000000001ab0af280000000000000000b7fdb7d <|
  consChunk 288 0x8000000000000000058db81d80000000000000000073fcad80000000000000000586e4bf <|
  consChunk 288 0x80000000000000000159f8178000000000000000028253388000000000000000013c312e <|
  consChunk 288 0x80000000000000000ac58b73800000000000000000db50788000000000000000012289d8 <|
  0x8000000000000215770c8ef880000000000000fd17583f598000000000000001a6637def

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1581` pass. -/
theorem node1581_first : firstCheck 1581 node1581 = true := by
  cega

/-- The fields `13` to `24` of the node `1581` pass. -/
theorem node1581_second : fieldsCheck 13 12 1581 node1581 = true := by
  cega

/-- The stored value of the node `1582`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1582 : ℕ :=
  consChunk 288 0x8000000000000000133057ed800000000000000066f900777fffffffffffffffa44253aa <|
  consChunk 288 0x80000000000000000fa0d2c67fffffffffffffffeace90277fffffffffffffffe2f0eb86 <|
  consChunk 288 0x7ffffffffffffffff6dc9e648000000000000000085463577ffffffffffffffff3acc9f7 <|
  consChunk 288 0x80000000000000000458fbf77ffffffffffffffffb4598a7800000000000000008b8e97b <|
  consChunk 288 0x7ffffffffffffffffc63bf2d7ffffffffffffffffcc4b6ed8000000000000000045fb05a <|
  consChunk 288 0x7ffffffffffffffffed5c2fe800000000000000003ede7fe7fffffffffffffffffe5e546 <|
  consChunk 288 0x7fffffffffffffffff98b0318000000000000000026e42057ffffffffffffffffe082e78 <|
  consChunk 288 0x7ffffffffffffffffe4461dc7fffffffffffffffff92727b7ffffffffffffffffd81225c <|
  consChunk 288 0x80000000000000008b82ad6c80000000000000007d4957127fffffffffffffffffde8a7b <|
  consChunk 288 0x800000000000000053705b9a80000000000000006464a314800000000000000081b4e45f <|
  consChunk 288 0x8000000000000000068ce9cf8000000000000000372d5904800000000000000047d046d6 <|
  consChunk 288 0x8000000000000000165a427f80000000000000002298041b80000000000000002d3bbf8c <|
  consChunk 288 0x80000000000000000038f6888000000000000000100f901e80000000000000000882f29e <|
  consChunk 288 0x8000000000000000043251a6800000000000000001ff339a80000000000000000bd8514c <|
  consChunk 288 0x800000000000000005b057428000000000000000004ba3e880000000000000000613b9fc <|
  consChunk 288 0x8000000000000000019e06aa80000000000000000235e8b48000000000000000018315c6 <|
  consChunk 288 0x80000000000000000a986457800000000000000001098f2e800000000000000000de7d2a <|
  0x800000000000022db65f0edf80000000000000fae83d69f08000000000000001a691a894

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1582` pass. -/
theorem node1582_first : firstCheck 1582 node1582 = true := by
  cega

/-- The fields `13` to `24` of the node `1582` pass. -/
theorem node1582_second : fieldsCheck 13 12 1582 node1582 = true := by
  cega

/-- The stored value of the node `1583`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1583 : ℕ :=
  consChunk 288 0x800000000000000012d163e98000000000000000653a5fca7fffffffffffffffa5d131ed <|
  consChunk 288 0x80000000000000000f53dcdd7fffffffffffffffeb3384c87fffffffffffffffe377bc5a <|
  consChunk 288 0x7ffffffffffffffff70c8dbd8000000000000000082ddf787ffffffffffffffff3ea91b5 <|
  consChunk 288 0x800000000000000004426c307ffffffffffffffffb603a8b8000000000000000088bf0f3 <|
  consChunk 288 0x7ffffffffffffffffc77d8047ffffffffffffffffcd208ab8000000000000000044791ed <|
  consChunk 288 0x7ffffffffffffffffede6980800000000000000003dab4567fffffffffffffffffe8a953 <|
  consChunk 288 0x7fffffffffffffffff98523680000000000000000260b3327ffffffffffffffffe103a72 <|
  consChunk 288 0x7ffffffffffffffffe4c7e187fffffffffffffffff9233b57ffffffffffffffffd8d6e07 <|
  consChunk 288 0x800000000000000050e5445e800000000000000047a907517fffffffffffffffffe0c3ce <|
  consChunk 288 0x800000000000000033f2fca180000000000000003cd5f91780000000000000004c82fbe1 <|
  consChunk 288 0x80000000000000000444fd328000000000000000243a70d380000000000000002dd16389 <|
  consChunk 288 0x80000000000000000f5cbb3d8000000000000000175da6bb80000000000000001deccd96 <|
  consChunk 288 0x8000000000000000001317c980000000000000000b266910800000000000000005df5835 <|
  consChunk 288 0x8000000000000000029ad6c38000000000000000018b9a018000000000000000082580f4 <|
  consChunk 288 0x800000000000000003eac3d6800000000000000000176e3480000000000000000468fe36 <|
  consChunk 288 0x8000000000000000014473648000000000000000014449e1800000000000000001301d15 <|
  consChunk 288 0x80000000000000000a6bead1800000000000000000ce58ce80000000000000000066f59b <|
  0x800000000000020ea2c4f83e80000000000000f8c95341e98000000000000001a6ab4d76

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1583` pass. -/
theorem node1583_first : firstCheck 1583 node1583 = true := by
  cega

/-- The fields `13` to `24` of the node `1583` pass. -/
theorem node1583_second : fieldsCheck 13 12 1583 node1583 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
