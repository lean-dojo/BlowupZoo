/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0692
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5632` to `5639` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5632` to `5639`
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

* `node5632` to `node5639`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5632_first`, `_second` to `node5639_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5632`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5632 : ℕ :=
  consChunk 288 0x80000000000000000d42fcca80000000000000002bceb3a47fffffffffffffff7197d6e7 <|
  consChunk 288 0x800000000000000007918f6e7ffffffffffffffff389b26b7ffffffffffffffff2249095 <|
  consChunk 288 0x7ffffffffffffffffbdbd19280000000000000000633e2967ffffffffffffffff9a80bdd <|
  consChunk 288 0x8000000000000000024f39a77ffffffffffffffffde8f4c5800000000000000004c6f8f6 <|
  consChunk 288 0x7ffffffffffffffffe4728bd7ffffffffffffffffe2feee280000000000000000240f918 <|
  consChunk 288 0x7fffffffffffffffff82ea738000000000000000021d2633800000000000000000192c70 <|
  consChunk 288 0x7fffffffffffffffff95355780000000000000000134de387ffffffffffffffffef8acd4 <|
  consChunk 288 0x7fffffffffffffffff1e79157fffffffffffffffffb4cf047ffffffffffffffffea94e5c <|
  consChunk 288 0x800000000000e01d6a3ffbbc800000000028fca20a1531be7ffffffffffffffffff8bc85 <|
  consChunk 288 0x800000000000019a02992502800000000000044c84e709f08000000000000c948d6eee37 <|
  consChunk 288 0x8000000000000399ad09deaf800000000000000352deeb8a800000000000008f2a2156a8 <|
  consChunk 288 0x8000000000000012bd8b11be80000000000000198690f7ef800000000000005b790f1cfc <|
  consChunk 288 0x8000000000000000164b98668000000000000001e53aea008000000000000001af472cbb <|
  consChunk 288 0x80000000000000007200e89b8000000000000000a7dc1b468000000000000001901e2c94 <|
  consChunk 288 0x80000000000000000694b38c800000000000000277f689128000000000000000190de570 <|
  consChunk 288 0x8000000000000000a36cca5680000000000000003541f1738000000000000002c047fbef <|
  consChunk 288 0x800000000000000005f44a0180000000000000006aac59cf8000000000000000d958bad5 <|
  0x8000000000006489eafc8a1f8000000000001463f45df7d880000000000000000f43ad71

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5632` pass. -/
theorem node5632_first : firstCheck 5632 node5632 = true := by
  cega

/-- The fields `13` to `24` of the node `5632` pass. -/
theorem node5632_second : fieldsCheck 13 12 5632 node5632 = true := by
  cega

/-- The stored value of the node `5633`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5633 : ℕ :=
  consChunk 288 0x80000000000000000d2228e780000000000000002b25329c7fffffffffffffff73eb2231 <|
  consChunk 288 0x800000000000000007842af37ffffffffffffffff3ab69267ffffffffffffffff24b36aa <|
  consChunk 288 0x7ffffffffffffffffbdd66148000000000000000061eeb717ffffffffffffffff9b239e9 <|
  consChunk 288 0x8000000000000000024c8ace7ffffffffffffffffde63ba7800000000000000004c0aa06 <|
  consChunk 288 0x7ffffffffffffffffe460ab37ffffffffffffffffe385bdf800000000000000002413cfa <|
  consChunk 288 0x7fffffffffffffffff7e773a8000000000000000021895e880000000000000000014b50f <|
  consChunk 288 0x7fffffffffffffffff9a9ae38000000000000000013581d27ffffffffffffffffefd93c8 <|
  consChunk 288 0x7fffffffffffffffff20db3d7fffffffffffffffffb9b1167ffffffffffffffffeac012f <|
  consChunk 288 0x800000000000de9212bfcfe5800000000028b5f41a0791037ffffffffffffffffff5f014 <|
  consChunk 288 0x8000000000000197473d001780000000000004447c56852d8000000000000c7fa9087a27 <|
  consChunk 288 0x800000000000039381c0bfc5800000000000000336d2fb50800000000000008e0142e0b4 <|
  consChunk 288 0x80000000000000129338c59980000000000000194dc9cb9d800000000000005ac242fce2 <|
  consChunk 288 0x800000000000000015cfc3938000000000000001dbcc3b708000000000000001a8d6b238 <|
  consChunk 288 0x80000000000000006fb653bf8000000000000000a655f6ee800000000000000188c0c9ce <|
  consChunk 288 0x8000000000000000046bda36800000000000000272c3fc628000000000000000167f5284 <|
  consChunk 288 0x8000000000000000a16b9d828000000000000000341682228000000000000002bba0535b <|
  consChunk 288 0x800000000000000005d9f1b08000000000000000696b02098000000000000000d747d133 <|
  0x80000000000064597fc8b83f800000000000144f849b1a2c80000000000000000f3105f0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5633` pass. -/
theorem node5633_first : firstCheck 5633 node5633 = true := by
  cega

/-- The fields `13` to `24` of the node `5633` pass. -/
theorem node5633_second : fieldsCheck 13 12 5633 node5633 = true := by
  cega

/-- The stored value of the node `5634`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5634 : ℕ :=
  consChunk 288 0x80000000000000000d11c8cf80000000000000002a8eb78b7fffffffffffffff76263836 <|
  consChunk 288 0x80000000000000000783a0827ffffffffffffffff3bf40437ffffffffffffffff262d7b2 <|
  consChunk 288 0x7ffffffffffffffffbd46fd18000000000000000060e40367ffffffffffffffff9b1076d <|
  consChunk 288 0x8000000000000000024e94d57ffffffffffffffffddc0e62800000000000000004c3bfea <|
  consChunk 288 0x7ffffffffffffffffe3f78517ffffffffffffffffe40e70a80000000000000000247ec0f <|
  consChunk 288 0x7fffffffffffffffff75f3508000000000000000021717be8000000000000000000dd0ed <|
  consChunk 288 0x7fffffffffffffffffa21f3480000000000000000139e2e07fffffffffffffffff029bef <|
  consChunk 288 0x7fffffffffffffffff223be67fffffffffffffffffc0b8c77ffffffffffffffffeaca1db <|
  consChunk 288 0x800000000000dd0804bbac538000000000286fba367cc6df7ffffffffffffffffff15b28 <|
  consChunk 288 0x8000000000000194b64e67c3800000000000043c6e1d776b8000000000000c6b484c2e87 <|
  consChunk 288 0x800000000000038d699eb3978000000000000003222cae44800000000000008cda5f49a7 <|
  consChunk 288 0x80000000000000126908765d80000000000000191ddf5305800000000000005a0ab679d7 <|
  consChunk 288 0x80000000000000001577775a8000000000000001d501d3bb8000000000000001a3ef7ecb <|
  consChunk 288 0x80000000000000006e71a9ed8000000000000000a4b870a28000000000000001824dd29d <|
  consChunk 288 0x80000000000000000301611280000000000000026dd0cb3f80000000000000001487c2c6 <|
  consChunk 288 0x80000000000000009f97c63a8000000000000000339204d08000000000000002b6bec2c5 <|
  consChunk 288 0x800000000000000005c002778000000000000000684966478000000000000000d585c0e0 <|
  0x800000000000642936bb44e2800000000000143b2d85c2d180000000000000000f1e6319

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5634` pass. -/
theorem node5634_first : firstCheck 5634 node5634 = true := by
  cega

/-- The fields `13` to `24` of the node `5634` pass. -/
theorem node5634_second : fieldsCheck 13 12 5634 node5634 = true := by
  cega

/-- The stored value of the node `5635`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5635 : ℕ :=
  consChunk 288 0x80000000000000000d085a9d80000000000000002a018bf07fffffffffffffff78524360 <|
  consChunk 288 0x8000000000000000078868a37ffffffffffffffff3cd2c317ffffffffffffffff274042b <|
  consChunk 288 0x7ffffffffffffffffbc7356d800000000000000005ff84347ffffffffffffffff9ab225f <|
  consChunk 288 0x8000000000000000025289eb7ffffffffffffffffdcee5ac800000000000000004cab1e4 <|
  consChunk 288 0x7ffffffffffffffffe36b4a87ffffffffffffffffe496a078000000000000000025133da <|
  consChunk 288 0x7fffffffffffffffff6bd64880000000000000000216e1e680000000000000000005fff1 <|
  consChunk 288 0x7fffffffffffffffffaa6f698000000000000000013fc6297fffffffffffffffff07a502 <|
  consChunk 288 0x7fffffffffffffffff232d627fffffffffffffffffc8917b7ffffffffffffffffeac6555 <|
  consChunk 288 0x800000000000db7f5942b87a80000000002829f5b0dc00337fffffffffffffffffec1511 <|
  consChunk 288 0x80000000000001925f26a60f80000000000004346924c92a8000000000000c5782ab255c <|
  consChunk 288 0x8000000000000387679fd44780000000000000031f494a81800000000000008bc1cd4f50 <|
  consChunk 288 0x800000000000001243c770748000000000000018fe995bd780000000000000595b6a881a <|
  consChunk 288 0x800000000000000015402ce78000000000000001d486d1a38000000000000001a2924e19 <|
  consChunk 288 0x80000000000000006eed06f78000000000000000a395563d80000000000000017f585f33 <|
  consChunk 288 0x8000000000000000038cdc3b8000000000000002691a8cf8800000000000000014b70984 <|
  consChunk 288 0x80000000000000009e6f66f78000000000000000340119d98000000000000002b21125a2 <|
  consChunk 288 0x800000000000000005a67ad1800000000000000067996cb58000000000000000d419670b <|
  0x80000000000063f8d81ebe9d8000000000001426d92e196c80000000000000000f0bd548

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5635` pass. -/
theorem node5635_first : firstCheck 5635 node5635 = true := by
  cega

/-- The fields `13` to `24` of the node `5635` pass. -/
theorem node5635_second : fieldsCheck 13 12 5635 node5635 = true := by
  cega

/-- The stored value of the node `5636`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5636 : ℕ :=
  consChunk 288 0x80000000000000000cfb375e80000000000000002972c96f7fffffffffffffff7a798685 <|
  consChunk 288 0x8000000000000000078a13827ffffffffffffffff3de16e67ffffffffffffffff2885717 <|
  consChunk 288 0x7ffffffffffffffffbbcbdda800000000000000005f011187ffffffffffffffff9a806fe <|
  consChunk 288 0x80000000000000000255474a7ffffffffffffffffdc3c358800000000000000004cf4c3a <|
  consChunk 288 0x7ffffffffffffffffe2f670e7ffffffffffffffffe51ba2380000000000000000258cbb3 <|
  consChunk 288 0x7fffffffffffffffff62e34380000000000000000215f3827ffffffffffffffffffeeed1 <|
  consChunk 288 0x7fffffffffffffffffb210f480000000000000000144ab767fffffffffffffffff0c8b3d <|
  consChunk 288 0x7fffffffffffffffff2454317fffffffffffffffffcfbe3f7ffffffffffffffffeaca5f4 <|
  consChunk 288 0x800000000000d9f83966eeff800000000027e4a3e9ae73ad7fffffffffffffffffe7566c <|
  consChunk 288 0x800000000000019031e01966800000000000042c650e89a78000000000000c443416b1eb <|
  consChunk 288 0x80000000000003817a4978388000000000000003287651c1800000000000008ab0b91f55 <|
  consChunk 288 0x80000000000000122269f7698000000000000018ec908d2e8000000000000058b18e793a <|
  consChunk 288 0x8000000000000000150f10d28000000000000001d93a63258000000000000001a42336ed <|
  consChunk 288 0x800000000000000070859ea38000000000000000a2ff23a580000000000000017f247a76 <|
  consChunk 288 0x800000000000000005a2f8948000000000000002647c1811800000000000000016e223b7 <|
  consChunk 288 0x80000000000000009dfdd993800000000000000034ef99948000000000000002adaf55e9 <|
  consChunk 288 0x8000000000000000058d59428000000000000000676013608000000000000000d2bb1c9f <|
  0x80000000000063c85514ec72800000000000141281cb968680000000000000000ef960bc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5636` pass. -/
theorem node5636_first : firstCheck 5636 node5636 = true := by
  cega

/-- The fields `13` to `24` of the node `5636` pass. -/
theorem node5636_second : fieldsCheck 13 12 5636 node5636 = true := by
  cega

/-- The stored value of the node `5637`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5637 : ℕ :=
  consChunk 288 0x80000000000000000ce0e62e800000000000000028d8b9107fffffffffffffff7ca525fd <|
  consChunk 288 0x80000000000000000781205e7ffffffffffffffff3f9edff7ffffffffffffffff2a85d73 <|
  consChunk 288 0x7ffffffffffffffffbbb4799800000000000000005dd8ad27ffffffffffffffff9ae5d89 <|
  consChunk 288 0x8000000000000000025404747ffffffffffffffffdbf1a74800000000000000004cc0ad5 <|
  consChunk 288 0x7ffffffffffffffffe2ccedc7ffffffffffffffffe59b1be8000000000000000025ae443 <|
  consChunk 288 0x7fffffffffffffffff5d8e7f8000000000000000021284967ffffffffffffffffffa1978 <|
  consChunk 288 0x7fffffffffffffffffb7b44e8000000000000000014659607fffffffffffffffff112f3a <|
  consChunk 288 0x7fffffffffffffffff26431c7fffffffffffffffffd4ed047ffffffffffffffffeae97e0 <|
  consChunk 288 0x800000000000d872e371e5938000000000279fbed7e3cd837fffffffffffffffffe434d7 <|
  consChunk 288 0x800000000000018e09fbd87b80000000000004244d88604c8000000000000c3112e2dec0 <|
  consChunk 288 0x800000000000037b9c6d108f80000000000000032cbbea7e800000000000008993fc26b6 <|
  consChunk 288 0x8000000000000011ff369db08000000000000018dba08931800000000000005801af0be2 <|
  consChunk 288 0x800000000000000014c726388000000000000001de09cec58000000000000001a5e0be3e <|
  consChunk 288 0x800000000000000071bbe5508000000000000000a27b8a1a80000000000000017e4ea5ed <|
  consChunk 288 0x8000000000000000078bbfce80000000000000025fcc6c6480000000000000001943d054 <|
  consChunk 288 0x80000000000000009dd0d24b80000000000000003584f36b8000000000000002a94b885f <|
  consChunk 288 0x800000000000000005749c548000000000000000674eacc68000000000000000d10fb726 <|
  0x8000000000006397ae931ab680000000000013fe27ed543080000000000000000ee704ce

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5637` pass. -/
theorem node5637_first : firstCheck 5637 node5637 = true := by
  cega

/-- The fields `13` to `24` of the node `5637` pass. -/
theorem node5637_second : fieldsCheck 13 12 5637 node5637 = true := by
  cega

/-- The stored value of the node `5638`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5638 : ℕ :=
  consChunk 288 0x80000000000000000cb323988000000000000000282ce65c7fffffffffffffff7edb386e <|
  consChunk 288 0x80000000000000000768991c7ffffffffffffffff425f0117ffffffffffffffff2d9c171 <|
  consChunk 288 0x7ffffffffffffffffbc6f223800000000000000005c660d47ffffffffffffffff9c28d0d <|
  consChunk 288 0x8000000000000000024cebd77ffffffffffffffffdc3db21800000000000000004bd47dd <|
  consChunk 288 0x7ffffffffffffffffe3111407ffffffffffffffffe61387080000000000000000254f891 <|
  consChunk 288 0x7fffffffffffffffff5d76a68000000000000000020b67b87ffffffffffffffffff8798d <|
  consChunk 288 0x7fffffffffffffffffba7cea80000000000000000143575d7fffffffffffffffff157cbb <|
  consChunk 288 0x7fffffffffffffffff295bbd7fffffffffffffffffd73f1f7ffffffffffffffffeb30701 <|
  consChunk 288 0x800000000000d6efbb9d7f618000000000275b3e55a06e797fffffffffffffffffe3676d <|
  consChunk 288 0x800000000000018bc793918d800000000000041c1c2056968000000000000c1ddc2977ef <|
  consChunk 288 0x8000000000000375c796c5ed80000000000000031e3db1e680000000000000885ec0be30 <|
  consChunk 288 0x8000000000000011d526e4698000000000000018c02169ab800000000000005743151589 <|
  consChunk 288 0x80000000000000001460d7058000000000000001ddfa2e4e8000000000000001a5122bc4 <|
  consChunk 288 0x80000000000000007166b4d68000000000000000a16f58f5800000000000000179b971dd <|
  consChunk 288 0x800000000000000007acb89480000000000000025aff273a800000000000000019edc574 <|
  consChunk 288 0x80000000000000009d5049f68000000000000000353259d78000000000000002a47f776d <|
  consChunk 288 0x8000000000000000055c4299800000000000000066fe6eb38000000000000000cef5e09b <|
  0x8000000000006366f82c54f480000000000013e9d36c4ce880000000000000000ed4bb9d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5638` pass. -/
theorem node5638_first : firstCheck 5638 node5638 = true := by
  cega

/-- The fields `13` to `24` of the node `5638` pass. -/
theorem node5638_second : fieldsCheck 13 12 5638 node5638 = true := by
  cega

/-- The stored value of the node `5639`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5639 : ℕ :=
  consChunk 288 0x80000000000000000c702e278000000000000000276d748a7fffffffffffffff811d896a <|
  consChunk 288 0x8000000000000000073f19c97ffffffffffffffff46396577ffffffffffffffff31e1dc5 <|
  consChunk 288 0x7ffffffffffffffffbe0e2e0800000000000000005aa210b7ffffffffffffffff9e5d18e <|
  consChunk 288 0x8000000000000000023f7c387ffffffffffffffffdd2d66d800000000000000004a1fd87 <|
  consChunk 288 0x7ffffffffffffffffe3cc73a7ffffffffffffffffe6848328000000000000000024653eb <|
  consChunk 288 0x7fffffffffffffffff630eb18000000000000000020048927ffffffffffffffffffa52a1 <|
  consChunk 288 0x7fffffffffffffffffba2f058000000000000000013b3bef7fffffffffffffffff196ee0 <|
  consChunk 288 0x7fffffffffffffffff2dba427fffffffffffffffffd677887ffffffffffffffffeba2cbe <|
  consChunk 288 0x800000000000d56f4b1b830f8000000000271719d326cea87fffffffffffffffffe520bd <|
  consChunk 288 0x800000000000018963687d728000000000000413e959abf38000000000000c0a75abc471 <|
  consChunk 288 0x800000000000036ff68beeaf8000000000000002fe4469a6800000000000008718f82074 <|
  consChunk 288 0x8000000000000011a4e9f1f88000000000000018977ac67b80000000000000567989d995 <|
  consChunk 288 0x800000000000000013efaa7e8000000000000001d8160cb38000000000000001a1261fa3 <|
  consChunk 288 0x80000000000000006f9e81a780000000000000009fa934018000000000000001714ff44e <|
  consChunk 288 0x800000000000000005dca19c8000000000000002562c26f58000000000000000185b1804 <|
  consChunk 288 0x80000000000000009c3208398000000000000000342458a180000000000000029f33d307 <|
  consChunk 288 0x800000000000000005444aaa8000000000000000663e56a28000000000000000cca5b70e <|
  0x8000000000006336674ab30580000000000013d599450a1480000000000000000ec2756e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5639` pass. -/
theorem node5639_first : firstCheck 5639 node5639 = true := by
  cega

/-- The fields `13` to `24` of the node `5639` pass. -/
theorem node5639_second : fieldsCheck 13 12 5639 node5639 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
