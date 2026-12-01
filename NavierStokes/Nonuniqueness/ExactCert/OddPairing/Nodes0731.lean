/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0719
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5848` to `5855` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5848` to `5855`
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

* `node5848` to `node5855`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5848_first`, `_second` to `node5855_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5848`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5848 : ℕ :=
  consChunk 288 0x8000000000000000001738c680000000000000000044b76e7fffffffffffffffff1299e1 <|
  consChunk 288 0x8000000000000000000d95cf7fffffffffffffffffea717f7fffffffffffffffffe8b522 <|
  consChunk 288 0x7ffffffffffffffffff84abe8000000000000000000a5d997ffffffffffffffffff44c27 <|
  consChunk 288 0x8000000000000000000444d37ffffffffffffffffffb9e8180000000000000000008cbaa <|
  consChunk 288 0x7ffffffffffffffffffc7e667ffffffffffffffffffd371480000000000000000004808f <|
  consChunk 288 0x7ffffffffffffffffffea61a80000000000000000003b7857fffffffffffffffffffce9b <|
  consChunk 288 0x7fffffffffffffffffffa4d4800000000000000000027e2d7ffffffffffffffffffe6f9a <|
  consChunk 288 0x7ffffffffffffffffffe7ec37fffffffffffffffffffe9a67ffffffffffffffffffda78b <|
  consChunk 288 0x80000000000022b1d82f4a7c80000000000672770bda593a7fffffffffffffffffffb936 <|
  consChunk 288 0x80000000000000444574b79c80000000000000a4029b60a7800000000000020dceb21c7b <|
  consChunk 288 0x8000000000000092887a43818000000000000000551a788780000000000000146c87205a <|
  consChunk 288 0x8000000000000002ac6f3e83800000000000000458dff509800000000000000d60be27f8 <|
  consChunk 288 0x80000000000000000162f5d5800000000000000058946b1e80000000000000004af3abbd <|
  consChunk 288 0x80000000000000001707c93d80000000000000001bb60d5c8000000000000000318d5ab0 <|
  consChunk 288 0x8000000000000000013e2e2280000000000000005a120ce08000000000000000044f7007 <|
  consChunk 288 0x800000000000000018a96eac80000000000000000af7ab1a800000000000000071ac021a <|
  consChunk 288 0x8000000000000000000950cf8000000000000000106b545580000000000000001df143ae <|
  0x8000000000003d373b75e132800000000000075eb48153ed800000000000000003531592

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5848` pass. -/
theorem node5848_first : firstCheck 5848 node5848 = true := by
  cega

/-- The fields `13` to `24` of the node `5848` pass. -/
theorem node5848_second : fieldsCheck 13 12 5848 node5848 = true := by
  cega

/-- The stored value of the node `5849`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5849 : ℕ :=
  consChunk 288 0x80000000000000000019fdad80000000000000000045f4e97fffffffffffffffff1728fe <|
  consChunk 288 0x8000000000000000000ff06f7fffffffffffffffffe833927fffffffffffffffffe64d71 <|
  consChunk 288 0x7ffffffffffffffffff6367a8000000000000000000ae5757ffffffffffffffffff23193 <|
  consChunk 288 0x800000000000000000052ba57ffffffffffffffffffa18c38000000000000000000a9139 <|
  consChunk 288 0x7ffffffffffffffffffb649b7ffffffffffffffffffd5da780000000000000000005c7eb <|
  consChunk 288 0x7ffffffffffffffffffdc5ac8000000000000000000442367fffffffffffffffffff4147 <|
  consChunk 288 0x800000000000000000002624800000000000000000033ea57ffffffffffffffffffe88ec <|
  consChunk 288 0x7ffffffffffffffffffe54848000000000000000000069d27ffffffffffffffffffd4889 <|
  consChunk 288 0x8000000000002248c1df11eb8000000000065ea51e6f0b747fffffffffffffffffff5398 <|
  consChunk 288 0x80000000000000437c7de83280000000000000a25a46c0c7800000000000020767573878 <|
  consChunk 288 0x8000000000000090bd58305a80000000000000006950f3028000000000000014552b21f4 <|
  consChunk 288 0x8000000000000002ae45bd188000000000000004532e97ac800000000000000d5020d3c4 <|
  consChunk 288 0x8000000000000000018022a180000000000000005bffec9a80000000000000004c4eba84 <|
  consChunk 288 0x80000000000000001834971280000000000000001c1e8d4a800000000000000035752a51 <|
  consChunk 288 0x8000000000000000031693e180000000000000005926049e80000000000000000602b441 <|
  consChunk 288 0x8000000000000000189c8e7980000000000000000bb2cce18000000000000000710fbf45 <|
  consChunk 288 0x80000000000000000008fedb800000000000000010667b5180000000000000001e2048c0 <|
  0x8000000000003d0698aafde08000000000000752dd238f7280000000000000000349bb46

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5849` pass. -/
theorem node5849_first : firstCheck 5849 node5849 = true := by
  cega

/-- The fields `13` to `24` of the node `5849` pass. -/
theorem node5849_second : fieldsCheck 13 12 5849 node5849 = true := by
  cega

/-- The stored value of the node `5850`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5850 : ℕ :=
  consChunk 288 0x8000000000000000001ba28b80000000000000000046197d7fffffffffffffffff1c9527 <|
  consChunk 288 0x8000000000000000001166057fffffffffffffffffe6e5b07fffffffffffffffffe4e815 <|
  consChunk 288 0x7ffffffffffffffffff4e1f08000000000000000000b272e7ffffffffffffffffff0e227 <|
  consChunk 288 0x80000000000000000005bce07ffffffffffffffffff91bc28000000000000000000bae42 <|
  consChunk 288 0x7ffffffffffffffffffaae837ffffffffffffffffffd7f0a800000000000000000069a82 <|
  consChunk 288 0x7ffffffffffffffffffd30fd8000000000000000000496a37ffffffffffffffffffee229 <|
  consChunk 288 0x800000000000000000007e9780000000000000000003bae27ffffffffffffffffffe9e23 <|
  consChunk 288 0x7ffffffffffffffffffe3bba80000000000000000000c0f37ffffffffffffffffffd0e2b <|
  consChunk 288 0x80000000000021e007d47cc48000000000064b00d2fa414a7fffffffffffffffffff0f6c <|
  consChunk 288 0x8000000000000042c4382ddc80000000000000a0a96f891a800000000000020135bd51ef <|
  consChunk 288 0x800000000000008efb8305d480000000000000008099963a80000000000000143d2e2918 <|
  consChunk 288 0x8000000000000002b0f59c268000000000000004525d2ac1800000000000000d3fb6d1bb <|
  consChunk 288 0x80000000000000000197ab4f8000000000000000613afcc180000000000000004eb5975d <|
  consChunk 288 0x800000000000000019b0ecff80000000000000001cb8ca4380000000000000003a2a5d85 <|
  consChunk 288 0x8000000000000000056c57b780000000000000005835a1348000000000000000086d6b71 <|
  consChunk 288 0x800000000000000018d93d0780000000000000000c8769528000000000000000708ac2ce <|
  consChunk 288 0x80000000000000000008af47800000000000000010917ae580000000000000001e3f4b5c <|
  0x8000000000003cd584bbca978000000000000746f525c60180000000000000000340770b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5850` pass. -/
theorem node5850_first : firstCheck 5850 node5850 = true := by
  cega

/-- The fields `13` to `24` of the node `5850` pass. -/
theorem node5850_second : fieldsCheck 13 12 5850 node5850 = true := by
  cega

/-- The stored value of the node `5851`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5851 : ℕ :=
  consChunk 288 0x8000000000000000001baeb880000000000000000044a9777fffffffffffffffff2352c3 <|
  consChunk 288 0x8000000000000000001197097fffffffffffffffffe6ecca7fffffffffffffffffe4f1fc <|
  consChunk 288 0x7ffffffffffffffffff49c8d8000000000000000000b04b37ffffffffffffffffff0b2a4 <|
  consChunk 288 0x80000000000000000005d5197ffffffffffffffffff8e0108000000000000000000bdc8a <|
  consChunk 288 0x7ffffffffffffffffffa856d7ffffffffffffffffffd996780000000000000000006c7d5 <|
  consChunk 288 0x7ffffffffffffffffffd0747800000000000000000049e1f7ffffffffffffffffffec418 <|
  consChunk 288 0x800000000000000000009d8a80000000000000000003d6957ffffffffffffffffffeadbf <|
  consChunk 288 0x7ffffffffffffffffffe3bbf80000000000000000000de437ffffffffffffffffffd07c2 <|
  consChunk 288 0x80000000000021773e0428a48000000000063787b686e9377ffffffffffffffffffefa75 <|
  consChunk 288 0x800000000000004201230934800000000000009ec622469780000000000001fb1252e9aa <|
  consChunk 288 0x800000000000008d41bd76258000000000000000877ed9b8800000000000001409548db3 <|
  consChunk 288 0x8000000000000002ac73dba380000000000000044ab1e2a7800000000000000d1e414d4e <|
  consChunk 288 0x80000000000000000191f131800000000000000062d0570380000000000000004f3cbe3b <|
  consChunk 288 0x800000000000000019fb182680000000000000001cd2e2d480000000000000003b802262 <|
  consChunk 288 0x8000000000000000064dbc7180000000000000005721619b8000000000000000097c95db <|
  consChunk 288 0x800000000000000018debdeb80000000000000000ca41add80000000000000006f8ff5c4 <|
  consChunk 288 0x80000000000000000008620880000000000000001095957780000000000000001df3b8b9 <|
  0x8000000000003ca4088fce52800000000000073afed771928000000000000000033747be

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5851` pass. -/
theorem node5851_first : firstCheck 5851 node5851 = true := by
  cega

/-- The fields `13` to `24` of the node `5851` pass. -/
theorem node5851_second : fieldsCheck 13 12 5851 node5851 = true := by
  cega

/-- The stored value of the node `5852`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5852 : ℕ :=
  consChunk 288 0x8000000000000000001a070e8000000000000000004188687fffffffffffffffff2b7d1b <|
  consChunk 288 0x800000000000000000106df37fffffffffffffffffe85fad7fffffffffffffffffe683e0 <|
  consChunk 288 0x7ffffffffffffffffff578218000000000000000000a77247ffffffffffffffffff1b62e <|
  consChunk 288 0x800000000000000000056c717ffffffffffffffffff972618000000000000000000b0c32 <|
  consChunk 288 0x7ffffffffffffffffffaf2a37ffffffffffffffffffdac558000000000000000000644eb <|
  consChunk 288 0x7ffffffffffffffffffd4f8c8000000000000000000453927ffffffffffffffffffeeb3d <|
  consChunk 288 0x800000000000000000007f4d800000000000000000038b597ffffffffffffffffffeb76b <|
  consChunk 288 0x7ffffffffffffffffffe564280000000000000000000be037ffffffffffffffffffd38c7 <|
  consChunk 288 0x800000000000210e42411e878000000000062435c6a4037b7fffffffffffffffffff17cc <|
  consChunk 288 0x800000000000004129f35f96800000000000009ca5ab68ae80000000000001f4ef08bf07 <|
  consChunk 288 0x800000000000008b8edf03978000000000000000777efdaa8000000000000013b16a5486 <|
  consChunk 288 0x80000000000000029dcc2b088000000000000004379c3570800000000000000ce5f9b857 <|
  consChunk 288 0x8000000000000000016fb66f80000000000000005e907e7b80000000000000004cb76c1b <|
  consChunk 288 0x8000000000000000189d6cc580000000000000001c14666e800000000000000037e20993 <|
  consChunk 288 0x800000000000000004fd2ad4800000000000000055eab869800000000000000008445f9c <|
  consChunk 288 0x80000000000000001867dcea80000000000000000bd5bff480000000000000006dd904e3 <|
  consChunk 288 0x80000000000000000008170f800000000000000010446b8380000000000000001d337d52 <|
  0x8000000000003c724562a116800000000000072f020420818000000000000000032e29b5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5852` pass. -/
theorem node5852_first : firstCheck 5852 node5852 = true := by
  cega

/-- The fields `13` to `24` of the node `5852` pass. -/
theorem node5852_second : fieldsCheck 13 12 5852 node5852 = true := by
  cega

/-- The stored value of the node `5853`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5853 : ℕ :=
  consChunk 288 0x80000000000000000016f07c8000000000000000003cfbdf7fffffffffffffffff34d3d6 <|
  consChunk 288 0x8000000000000000000e21487fffffffffffffffffeb04d57fffffffffffffffffe95fe8 <|
  consChunk 288 0x7ffffffffffffffffff7472d800000000000000000098f7d7ffffffffffffffffff3bc7b <|
  consChunk 288 0x80000000000000000004974c7ffffffffffffffffffab25c80000000000000000009653f <|
  consChunk 288 0x7ffffffffffffffffffbde8d7ffffffffffffffffffdb8e2800000000000000000052d67 <|
  consChunk 288 0x7ffffffffffffffffffdf7ee80000000000000000003c3ee7fffffffffffffffffff4cae <|
  consChunk 288 0x800000000000000000002d7c80000000000000000002e9517ffffffffffffffffffebc08 <|
  consChunk 288 0x7ffffffffffffffffffe87148000000000000000000069db7ffffffffffffffffffd987f <|
  consChunk 288 0x80000000000020a54b432f138000000000061106532c9ec47fffffffffffffffffff5f94 <|
  consChunk 288 0x80000000000000404f21b71e800000000000009a653a824f80000000000001eee22222f5 <|
  consChunk 288 0x8000000000000089e295f7af80000000000000005c6e30ad8000000000000013470a14e5 <|
  consChunk 288 0x800000000000000289936cf480000000000000041f77e85e800000000000000ca15897ef <|
  consChunk 288 0x8000000000000000014991fc8000000000000000576017d8800000000000000048afe488 <|
  consChunk 288 0x8000000000000000168f41a980000000000000001ac732e1800000000000000031a2803f <|
  consChunk 288 0x8000000000000000028e06f7800000000000000054b2d432800000000000000005c31ccb <|
  consChunk 288 0x800000000000000017a4757980000000000000000ab1ca1b80000000000000006b9f82b8 <|
  consChunk 288 0x80000000000000000007ce4f80000000000000000fbe8de880000000000000001c4ce179 <|
  0x8000000000003c40a9dbdc99800000000000072318759e578000000000000000032511ab

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5853` pass. -/
theorem node5853_first : firstCheck 5853 node5853 = true := by
  cega

/-- The fields `13` to `24` of the node `5853` pass. -/
theorem node5853_second : fieldsCheck 13 12 5853 node5853 = true := by
  cega

/-- The stored value of the node `5854`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5854 : ℕ :=
  consChunk 288 0x80000000000000000012fdbf8000000000000000003798dd7fffffffffffffffff3ecc65 <|
  consChunk 288 0x8000000000000000000b25237fffffffffffffffffee61b27fffffffffffffffffed0215 <|
  consChunk 288 0x7ffffffffffffffffff9a8f18000000000000000000872127ffffffffffffffffff65e9a <|
  consChunk 288 0x8000000000000000000380ef7ffffffffffffffffffc5b26800000000000000000073cf9 <|
  consChunk 288 0x7ffffffffffffffffffd16eb7ffffffffffffffffffdc15080000000000000000003bc2d <|
  consChunk 288 0x7ffffffffffffffffffeda6a800000000000000000030ac67fffffffffffffffffffd153 <|
  consChunk 288 0x7fffffffffffffffffffbc748000000000000000000212e37ffffffffffffffffffebd74 <|
  consChunk 288 0x7ffffffffffffffffffec54e7ffffffffffffffffffff6477ffffffffffffffffffe1452 <|
  consChunk 288 0x800000000000203cc62a7288800000000005fdf4ea295b727fffffffffffffffffffc10c <|
  consChunk 288 0x800000000000003f8b81694e8000000000000098348b96f080000000000001e90d36be2d <|
  consChunk 288 0x80000000000000883c9e4f7b80000000000000004ad80e058000000000000012e80972e1 <|
  consChunk 288 0x80000000000000027853544c80000000000000040dfe68d0800000000000000c6311060d <|
  consChunk 288 0x8000000000000000013bb703800000000000000052c72cea80000000000000004617860c <|
  consChunk 288 0x80000000000000001565b7f98000000000000000199deef280000000000000002d1b8a4f <|
  consChunk 288 0x800000000000000001019e4d8000000000000000539eee7e8000000000000000040dd3e7 <|
  consChunk 288 0x8000000000000000170f49be80000000000000000a19d2da80000000000000006972beb6 <|
  consChunk 288 0x8000000000000000000787bb80000000000000000f57158a80000000000000001ba7720a <|
  0x8000000000003c0fc9b3da0a800000000000071764fa5bc78000000000000000031bf05a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5854` pass. -/
theorem node5854_first : firstCheck 5854 node5854 = true := by
  cega

/-- The fields `13` to `24` of the node `5854` pass. -/
theorem node5854_second : fieldsCheck 13 12 5854 node5854 = true := by
  cega

/-- The stored value of the node `5855`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5855 : ℕ :=
  consChunk 288 0x8000000000000000000eecf48000000000000000003220ce7fffffffffffffffff48b2c8 <|
  consChunk 288 0x800000000000000000080ffe7ffffffffffffffffff1d7657ffffffffffffffffff0bf38 <|
  consChunk 288 0x7ffffffffffffffffffc201a800000000000000000074e067ffffffffffffffffff9171f <|
  consChunk 288 0x80000000000000000002615a7ffffffffffffffffffe138b8000000000000000000501f4 <|
  consChunk 288 0x7ffffffffffffffffffe5aa47ffffffffffffffffffdc88a800000000000000000023d9b <|
  consChunk 288 0x7fffffffffffffffffffc5c1800000000000000000024bd3800000000000000000005b4c <|
  consChunk 288 0x7fffffffffffffffffff468f8000000000000000000134a47ffffffffffffffffffebe13 <|
  consChunk 288 0x7fffffffffffffffffff05607fffffffffffffffffff7dcd7ffffffffffffffffffe9422 <|
  consChunk 288 0x8000000000001fd51c62dded800000000005eafe2ae41ce7800000000000000000002682 <|
  consChunk 288 0x800000000000003eeafb7395800000000000009633900ca480000000000001e376749fcd <|
  consChunk 288 0x80000000000000869b4e94bc80000000000000004f46bb268000000000000012a78642d1 <|
  consChunk 288 0x80000000000000026fd7860180000000000000040a0d5ff2800000000000000c37b9f9b4 <|
  consChunk 288 0x8000000000000000014eb17080000000000000005447b2be800000000000000046c61fdf <|
  consChunk 288 0x800000000000000015ffcee780000000000000001926e28180000000000000002d2a8d63 <|
  consChunk 288 0x8000000000000000019f6ce1800000000000000052b8fe20800000000000000004953532 <|
  consChunk 288 0x8000000000000000170397a080000000000000000a7f3a6b800000000000000067cbf4c3 <|
  consChunk 288 0x80000000000000000007434580000000000000000f4c10ab80000000000000001b71939f <|
  0x8000000000003bdeeb721ef7800000000000070bbb77ebdb80000000000000000312d936

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5855` pass. -/
theorem node5855_first : firstCheck 5855 node5855 = true := by
  cega

/-- The fields `13` to `24` of the node `5855` pass. -/
theorem node5855_second : fieldsCheck 13 12 5855 node5855 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
