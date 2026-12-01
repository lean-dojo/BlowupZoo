/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0170
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1456` to `1463` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1456` to `1463`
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

* `node1456` to `node1463`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1456_first`, `_second` to `node1463_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1456`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1456 : ℕ :=
  consChunk 288 0x8000000000000000827740958000000000000002d3225f547ffffffffffffffd7bf8ec3f <|
  consChunk 288 0x80000000000000006a48521a7fffffffffffffff6e92eac57fffffffffffffff3734e61f <|
  consChunk 288 0x7fffffffffffffffc2d732dd800000000000000039a35ba67fffffffffffffffacaac882 <|
  consChunk 288 0x80000000000000001d2d87077fffffffffffffffe11e174080000000000000003a936ce2 <|
  consChunk 288 0x7fffffffffffffffe853b04a7fffffffffffffffe90ad63180000000000000001cbfe3f0 <|
  consChunk 288 0x7ffffffffffffffff929021f80000000000000001acad95580000000000000000020e1f7 <|
  consChunk 288 0x7ffffffffffffffffc64f3f480000000000000000fe6bc497ffffffffffffffff20002a8 <|
  consChunk 288 0x7ffffffffffffffff41004c57ffffffffffffffffc3290ed7fffffffffffffffef04002e <|
  consChunk 288 0x80000000000000005a02982c80000000000000004f5540117fffffffffffffffffaf904b <|
  consChunk 288 0x80000000000000003a94d90b8000000000000000446bded880000000000000005570bbb2 <|
  consChunk 288 0x800000000000000004f140d480000000000000002925c65b800000000000000033fad382 <|
  consChunk 288 0x800000000000000011ba370980000000000000001afa183280000000000000002293607c <|
  consChunk 288 0x80000000000000000010675b80000000000000000ce5c2a0800000000000000006d18122 <|
  consChunk 288 0x800000000000000002f16adf800000000000000001d7f5a9800000000000000009691c5b <|
  consChunk 288 0x80000000000000000480ce6b800000000000000000133f2f8000000000000000052da975 <|
  consChunk 288 0x800000000000000001800fd680000000000000000167576e8000000000000000016c6a4d <|
  consChunk 288 0x80000000000000004af5d8e0800000000000000000f897c88000000000000000006906cd <|
  0x80000000000000025d113bc7800000000000029a1bad54238000000000000000044ddc62

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1456` pass. -/
theorem node1456_first : firstCheck 1456 node1456 = true := by
  cega

/-- The fields `13` to `24` of the node `1456` pass. -/
theorem node1456_second : fieldsCheck 13 12 1456 node1456 = true := by
  cega

/-- The stored value of the node `1457`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1457 : ℕ :=
  consChunk 288 0x800000000000000080decc1c8000000000000002c8bf7b117ffffffffffffffd85340891 <|
  consChunk 288 0x800000000000000068f9c21a7fffffffffffffff70724ed97fffffffffffffff39e17aba <|
  consChunk 288 0x7fffffffffffffffc385aa35800000000000000038dded697fffffffffffffffada9e19a <|
  consChunk 288 0x80000000000000001cd8a86a7fffffffffffffffe16a0433800000000000000039e7bd5e <|
  consChunk 288 0x7fffffffffffffffe88f7b037fffffffffffffffe963923b80000000000000001c75d589 <|
  consChunk 288 0x7ffffffffffffffff92c2cf880000000000000001a7582de800000000000000000125940 <|
  consChunk 288 0x7ffffffffffffffffc7f0ef280000000000000000fbedfd97ffffffffffffffff23681c9 <|
  consChunk 288 0x7ffffffffffffffff43846e77ffffffffffffffffc4d6d7a7fffffffffffffffef39747b <|
  consChunk 288 0x80000000000000002b70cefa80000000000000002617ff1c7fffffffffffffffffa69bd5 <|
  consChunk 288 0x80000000000000001db5ae08800000000000000021e2cc0080000000000000002998b455 <|
  consChunk 288 0x8000000000000000027dc5b4800000000000000015d0230880000000000000001ab88f3f <|
  consChunk 288 0x8000000000000000097210ad80000000000000000e0ffc1b800000000000000011a3b48a <|
  consChunk 288 0x80000000000000000003eb5d800000000000000006e31ef88000000000000000039215f6 <|
  consChunk 288 0x8000000000000000017aa3ac800000000000000000ffd71880000000000000000500fce0 <|
  consChunk 288 0x8000000000000000026fda74800000000000000000037f83800000000000000002c50f27 <|
  consChunk 288 0x800000000000000000d75f16800000000000000000ac3bec800000000000000000c5eda4 <|
  consChunk 288 0x800000000000000049d92067800000000000000000858c948000000000000000002cdd9d <|
  0x80000000000000022e28480d80000000000002953b21f33b800000000000000004459f48

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1457` pass. -/
theorem node1457_first : firstCheck 1457 node1457 = true := by
  cega

/-- The fields `13` to `24` of the node `1457` pass. -/
theorem node1457_second : fieldsCheck 13 12 1457 node1457 = true := by
  cega

/-- The stored value of the node `1458`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1458 : ℕ :=
  consChunk 288 0x80000000000000007f831b3d8000000000000002bebbd0497ffffffffffffffd8e187dac <|
  consChunk 288 0x800000000000000067db83b67fffffffffffffff721ccbe17fffffffffffffff3c52775b <|
  consChunk 288 0x7fffffffffffffffc40d7bc68000000000000000382912497fffffffffffffffae7eb1e6 <|
  consChunk 288 0x80000000000000001c950c2a7fffffffffffffffe19b14388000000000000000395e80e1 <|
  consChunk 288 0x7fffffffffffffffe8b7998b7fffffffffffffffe9bbdd8780000000000000001c42ee8d <|
  consChunk 288 0x7ffffffffffffffff9211d0c80000000000000001a2bbb977ffffffffffffffffffb7fc8 <|
  consChunk 288 0x7ffffffffffffffffca0526b80000000000000000fa47c5b7ffffffffffffffff26cec85 <|
  consChunk 288 0x7ffffffffffffffff45c9fbe7ffffffffffffffffc6f84397fffffffffffffffef6723b0 <|
  consChunk 288 0x800000000000000027d96cd4800000000000000024dd31307fffffffffffffffff9782ef <|
  consChunk 288 0x800000000000000015e1af1580000000000000001acbd03d800000000000000023fdbc4c <|
  consChunk 288 0x8000000000000000016f8c5c80000000000000000e0dde998000000000000000121f7f21 <|
  consChunk 288 0x800000000000000004ed053e80000000000000000770ae50800000000000000009b96796 <|
  consChunk 288 0x8000000000000000001bfbab8000000000000000036d2dd0800000000000000001b51b41 <|
  consChunk 288 0x800000000000000001150f42800000000000000000428e0180000000000000000293f3c9 <|
  consChunk 288 0x80000000000000000153d29a80000000000000000026845180000000000000000110cd2f <|
  consChunk 288 0x800000000000000000415173800000000000000000a4d01f8000000000000000002dcb10 <|
  consChunk 288 0x800000000000000048c091a88000000000000000001f1d7680000000000000000057fa6d <|
  0x800000000000000233ad9c70800000000000029060bd2daa8000000000000000043d71b2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1458` pass. -/
theorem node1458_first : firstCheck 1458 node1458 = true := by
  cega

/-- The fields `13` to `24` of the node `1458` pass. -/
theorem node1458_second : fieldsCheck 13 12 1458 node1458 = true := by
  cega

/-- The stored value of the node `1459`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1459 : ℕ :=
  consChunk 288 0x80000000000000007e43d73d8000000000000002b4f5ffd87ffffffffffffffd96c58ab3 <|
  consChunk 288 0x800000000000000066d3f4d27fffffffffffffff73ad7c887fffffffffffffff3ea5088f <|
  consChunk 288 0x7fffffffffffffffc48409818000000000000000377cbd987fffffffffffffffaf3ff7f6 <|
  consChunk 288 0x80000000000000001c5926487fffffffffffffffe1c08764800000000000000038e4e276 <|
  consChunk 288 0x7fffffffffffffffe8d729fb7fffffffffffffffea13331080000000000000001c1a2dd1 <|
  consChunk 288 0x7ffffffffffffffff9103887800000000000000019e76b9d7fffffffffffffffffe17392 <|
  consChunk 288 0x7ffffffffffffffffcc4395680000000000000000f8ff9e77ffffffffffffffff2a2d037 <|
  consChunk 288 0x7ffffffffffffffff47efb097ffffffffffffffffc944bce7fffffffffffffffef912b23 <|
  consChunk 288 0x8000000000000000529b7f6e80000000000000004d0ad0147fffffffffffffffff85ffe5 <|
  consChunk 288 0x800000000000000029dd7bcf8000000000000000354e5645800000000000000049a1f5c6 <|
  consChunk 288 0x800000000000000002a6b94380000000000000001885e9ab8000000000000000218b9b2f <|
  consChunk 288 0x800000000000000007fa1ac280000000000000000cab11a280000000000000001170ea93 <|
  consChunk 288 0x80000000000000000044e81b8000000000000000056cd465800000000000000002c944db <|
  consChunk 288 0x80000000000000000217f60d8000000000000000003cc5de8000000000000000042cb5ed <|
  consChunk 288 0x8000000000000000021d49288000000000000000005fb61f8000000000000000017c2972 <|
  consChunk 288 0x8000000000000000003ac5d780000000000000000158f10080000000000000000021b8cb <|
  consChunk 288 0x800000000000000047ac1c9980000000000000000019b72e800000000000000000c7f65e <|
  0x800000000000000233ed7505800000000000028b820fb95480000000000000000435537d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1459` pass. -/
theorem node1459_first : firstCheck 1459 node1459 = true := by
  cega

/-- The fields `13` to `24` of the node `1459` pass. -/
theorem node1459_second : fieldsCheck 13 12 1459 node1459 = true := by
  cega

/-- The stored value of the node `1460`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1460 : ℕ :=
  consChunk 288 0x80000000000000007cfc85848000000000000002ab4853087ffffffffffffffd9f5e58c6 <|
  consChunk 288 0x800000000000000065c62b3a7fffffffffffffff7542f3d47fffffffffffffff40fa23d9 <|
  consChunk 288 0x7fffffffffffffffc5016960800000000000000036cfd6d87fffffffffffffffb0075c6f <|
  consChunk 288 0x80000000000000001c1a3b1e7fffffffffffffffe1eb8b2580000000000000003865a2f5 <|
  consChunk 288 0x7fffffffffffffffe8fab3867fffffffffffffffea68ff6280000000000000001bece6f8 <|
  consChunk 288 0x7ffffffffffffffff902f4df800000000000000019a1b3f97fffffffffffffffffc9f148 <|
  consChunk 288 0x7ffffffffffffffffce5b24980000000000000000f78c7137ffffffffffffffff2d7aec0 <|
  consChunk 288 0x7ffffffffffffffff4a1879d7ffffffffffffffffcb6ab027fffffffffffffffefbc2fee <|
  consChunk 288 0x800000000000000088f38d8280000000000000007df6a1b77fffffffffffffffff764400 <|
  consChunk 288 0x80000000000000004981b9c280000000000000005be792e380000000000000007bf04464 <|
  consChunk 288 0x800000000000000005251e3d80000000000000002cd3e4ac80000000000000003c8b35b9 <|
  consChunk 288 0x80000000000000001029148b80000000000000001988fa9f80000000000000002286fa5d <|
  consChunk 288 0x8000000000000000005d44b080000000000000000b49bea2800000000000000005f06403 <|
  consChunk 288 0x800000000000000003b1a96e800000000000000000f3d31980000000000000000884542e <|
  consChunk 288 0x8000000000000000042bf2f280000000000000000080647b800000000000000003b20626 <|
  consChunk 288 0x800000000000000000ca2254800000000000000002362db1800000000000000000abefd2 <|
  consChunk 288 0x8000000000000000469bb17780000000000000000079cbbe80000000000000000121cc47 <|
  0x80000000000000022efc051480000000000002869bd32b238000000000000000042d4488

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1460` pass. -/
theorem node1460_first : firstCheck 1460 node1460 = true := by
  cega

/-- The fields `13` to `24` of the node `1460` pass. -/
theorem node1460_second : fieldsCheck 13 12 1460 node1460 = true := by
  cega

/-- The stored value of the node `1461`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1461 : ℕ :=
  consChunk 288 0x80000000000000007b8c73938000000000000002a190d1ee7ffffffffffffffda8027030 <|
  consChunk 288 0x800000000000000064983bff7fffffffffffffff76f89b157fffffffffffffff436f62e8 <|
  consChunk 288 0x7fffffffffffffffc59b296f8000000000000000361a324d7fffffffffffffffb0ebdf2d <|
  consChunk 288 0x80000000000000001bceb4547fffffffffffffffe22b7e0d800000000000000037cdb6fe <|
  consChunk 288 0x7fffffffffffffffe92d6d237fffffffffffffffeabcc1b780000000000000001badf345 <|
  consChunk 288 0x7ffffffffffffffff901c7d3800000000000000019546c797fffffffffffffffffba148d <|
  consChunk 288 0x7ffffffffffffffffd003a0b80000000000000000f5735f27ffffffffffffffff30b1a8f <|
  consChunk 288 0x7ffffffffffffffff4c63e297ffffffffffffffffcd2151c7fffffffffffffffefec5cb8 <|
  consChunk 288 0x80000000000000009e5f1eb080000000000000008f93182f7fffffffffffffffff6c0ddd <|
  consChunk 288 0x80000000000000005ae7523080000000000000006ef97bc6800000000000000091b4c31d <|
  consChunk 288 0x800000000000000006de204180000000000000003a5c506d80000000000000004d03b2e1 <|
  consChunk 288 0x800000000000000016c62b528000000000000000237de71380000000000000002ef5cdfa <|
  consChunk 288 0x800000000000000000513ae0800000000000000010366047800000000000000008947521 <|
  consChunk 288 0x80000000000000000492977c800000000000000001d143ae80000000000000000c0c3321 <|
  consChunk 288 0x800000000000000005d0dba38000000000000000006dee22800000000000000005e20900 <|
  consChunk 288 0x80000000000000000179e884800000000000000002875d228000000000000000015ac748 <|
  consChunk 288 0x8000000000000000458f40c8800000000000000000f0364a8000000000000000011c2776 <|
  0x80000000000000025aed9d578000000000000281b025509f8000000000000000042544b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1461` pass. -/
theorem node1461_first : firstCheck 1461 node1461 = true := by
  cega

/-- The fields `13` to `24` of the node `1461` pass. -/
theorem node1461_second : fieldsCheck 13 12 1461 node1461 = true := by
  cega

/-- The stored value of the node `1462`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1462 : ℕ :=
  consChunk 288 0x800000000000000079ddb5d0800000000000000297b86e6b7ffffffffffffffdb0c7108c <|
  consChunk 288 0x80000000000000006338c6ce7fffffffffffffff78e0d62d7fffffffffffffff4618b1c9 <|
  consChunk 288 0x7fffffffffffffffc65fb25c800000000000000035564f857fffffffffffffffb1fceb3e <|
  consChunk 288 0x80000000000000001b702e2e7fffffffffffffffe28aa4e7800000000000000037105ad5 <|
  consChunk 288 0x7fffffffffffffffe976d6777fffffffffffffffeb0e288580000000000000001b5482fc <|
  consChunk 288 0x7ffffffffffffffff91256f8800000000000000018fb74ce7fffffffffffffffffb53f7a <|
  consChunk 288 0x7ffffffffffffffffd10d38a80000000000000000f2621567ffffffffffffffff33cceb2 <|
  consChunk 288 0x7ffffffffffffffff4ee754c7ffffffffffffffffce383ef7ffffffffffffffff0247d82 <|
  consChunk 288 0x80000000000000008118e96b800000000000000073428fbb7fffffffffffffffff69dbc2 <|
  consChunk 288 0x80000000000000004fa55b8b80000000000000005eb82f3f800000000000000078e439d1 <|
  consChunk 288 0x80000000000000000665932d800000000000000035ebaf5c800000000000000045531873 <|
  consChunk 288 0x8000000000000000165a91e0800000000000000022503e0480000000000000002c78cd7e <|
  consChunk 288 0x8000000000000000002ab87b800000000000000010217f9b800000000000000008875b9b <|
  consChunk 288 0x8000000000000000040084b88000000000000000021eaabc80000000000000000bd9a2f2 <|
  consChunk 288 0x800000000000000005b015078000000000000000003779e28000000000000000063e3fe1 <|
  consChunk 288 0x800000000000000001b952a18000000000000000020917708000000000000000019e4332 <|
  consChunk 288 0x80000000000000004486bb578000000000000000011b660f800000000000000000bb58aa <|
  0x800000000000000281f62e48800000000000027cc865d61e8000000000000000041d53d7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1462` pass. -/
theorem node1462_first : firstCheck 1462 node1462 = true := by
  cega

/-- The fields `13` to `24` of the node `1462` pass. -/
theorem node1462_second : fieldsCheck 13 12 1462 node1462 = true := by
  cega

/-- The stored value of the node `1463`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1463 : ℕ :=
  consChunk 288 0x800000000000000077e9b91780000000000000028db7ba197ffffffffffffffdb9b2d94c <|
  consChunk 288 0x800000000000000061a294ee7fffffffffffffff7b012fe67fffffffffffffff48fc2b18 <|
  consChunk 288 0x7fffffffffffffffc75345e5800000000000000034827de97fffffffffffffffb33f1fe2 <|
  consChunk 288 0x80000000000000001afccca67fffffffffffffffe30c05be80000000000000003629bc2f <|
  consChunk 288 0x7fffffffffffffffe9d926ff7fffffffffffffffeb5d237980000000000000001addf484 <|
  consChunk 288 0x7ffffffffffffffff936496c8000000000000000189590917fffffffffffffffffbc6581 <|
  consChunk 288 0x7ffffffffffffffffd16a80380000000000000000ee3fff57ffffffffffffffff36cbdbe <|
  consChunk 288 0x7ffffffffffffffff51a9a3b7ffffffffffffffffcea19fe7ffffffffffffffff0656a75 <|
  consChunk 288 0x800000000000000048c1134680000000000000003fe5df607fffffffffffffffff706614 <|
  consChunk 288 0x800000000000000030b1ad448000000000000000382f75478000000000000000457cef30 <|
  consChunk 288 0x8000000000000000041b9ef2800000000000000022f14caf80000000000000002b8bf54c <|
  consChunk 288 0x80000000000000000f2c65a2800000000000000016df581080000000000000001d013ad4 <|
  consChunk 288 0x80000000000000000009458b80000000000000000b0f9ee1800000000000000005ce696d <|
  consChunk 288 0x8000000000000000027008188000000000000000019bba1d8000000000000000080cc5a8 <|
  consChunk 288 0x800000000000000003df48fa800000000000000000098510800000000000000004775fc7 <|
  consChunk 288 0x800000000000000001536fb380000000000000000121517d8000000000000000013e896c <|
  consChunk 288 0x80000000000000004382122f800000000000000000d7a5418000000000000000004de132 <|
  0x8000000000000002300627e28000000000000278009df0908000000000000000041571da

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1463` pass. -/
theorem node1463_first : firstCheck 1463 node1463 = true := by
  cega

/-- The fields `13` to `24` of the node `1463` pass. -/
theorem node1463_second : fieldsCheck 13 12 1463 node1463 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
