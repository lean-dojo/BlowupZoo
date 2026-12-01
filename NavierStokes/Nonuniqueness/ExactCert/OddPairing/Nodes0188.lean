/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0176
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1504` to `1511` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1504` to `1511`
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

* `node1504` to `node1511`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1504_first`, `_second` to `node1511_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1504`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1504 : ℕ :=
  consChunk 288 0x800000000000000040862baf80000000000000015ffcaab47ffffffffffffffec67881d2 <|
  consChunk 288 0x8000000000000000348c41067fffffffffffffffb869c9647fffffffffffffff9d7c5839 <|
  consChunk 288 0x7fffffffffffffffe183af1580000000000000001c432e197fffffffffffffffd6afdccf <|
  consChunk 288 0x80000000000000000e8523e77ffffffffffffffff06ca7f680000000000000001d24bbfd <|
  consChunk 288 0x7ffffffffffffffff4153ff07ffffffffffffffff4e3152a80000000000000000e747172 <|
  consChunk 288 0x7ffffffffffffffffc5ae66480000000000000000d3b07d77fffffffffffffffffdd5d15 <|
  consChunk 288 0x7ffffffffffffffffe6d0c488000000000000000080337387ffffffffffffffff93a41da <|
  consChunk 288 0x7ffffffffffffffffa226f097ffffffffffffffffe55a6ee7ffffffffffffffff79a8c98 <|
  consChunk 288 0x80000000000000002049015680000000000000001c94cf217fffffffffffffffffb42f0f <|
  consChunk 288 0x800000000000000015d06062800000000000000018ea1f1880000000000000001eca9247 <|
  consChunk 288 0x800000000000000001cad0e78000000000000000100b18078000000000000000138a7d34 <|
  consChunk 288 0x800000000000000006d7eb9580000000000000000a1f91d980000000000000000caaaae4 <|
  consChunk 288 0x8000000000000000000556d1800000000000000004fa27d68000000000000000028efaa2 <|
  consChunk 288 0x8000000000000000011538b1800000000000000000b436c38000000000000000039e6b1b <|
  consChunk 288 0x800000000000000001c7a7428000000000000000000582cf800000000000000001f8d73e <|
  consChunk 288 0x8000000000000000009b3979800000000000000000807bae8000000000000000008b165d <|
  consChunk 288 0x8000000000000000245ab41e8000000000000000005d1b1480000000000000000024b1d3 <|
  0x800000000000020764dd5bd380000000000001cfb92b526f8000000000000001a746d08f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1504` pass. -/
theorem node1504_first : firstCheck 1504 node1504 = true := by
  cega

/-- The fields `13` to `24` of the node `1504` pass. -/
theorem node1504_second : fieldsCheck 13 12 1504 node1504 = true := by
  cega

/-- The stored value of the node `1505`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1505 : ℕ :=
  consChunk 288 0x80000000000000003f1e65b980000000000000015a381e1c7ffffffffffffffecba0c44d <|
  consChunk 288 0x80000000000000003369ba5b7fffffffffffffffb9db07ac7fffffffffffffff9f5d042d <|
  consChunk 288 0x7fffffffffffffffe2425a0280000000000000001bba59367fffffffffffffffd79d0344 <|
  consChunk 288 0x80000000000000000e2c813d7ffffffffffffffff0dcaab980000000000000001c73e96a <|
  consChunk 288 0x7ffffffffffffffff4691a187ffffffffffffffff50c633080000000000000000e10526b <|
  consChunk 288 0x7ffffffffffffffffc85845780000000000000000cf31b4e7fffffffffffffffffef39b3 <|
  consChunk 288 0x7ffffffffffffffffe63d566800000000000000007ca6d267ffffffffffffffff9530047 <|
  consChunk 288 0x7ffffffffffffffffa3fb68e7ffffffffffffffffe4cbccc7ffffffffffffffff7c90969 <|
  consChunk 288 0x8000000000000000267078b8800000000000000024047b8d7fffffffffffffffffc1f7ef <|
  consChunk 288 0x800000000000000013a71a83800000000000000018e27b3680000000000000002246f750 <|
  consChunk 288 0x800000000000000001440e7a80000000000000000bdb2d4080000000000000000fda46ba <|
  consChunk 288 0x800000000000000003e3c6748000000000000000060bf3078000000000000000083f16b7 <|
  consChunk 288 0x80000000000000000020bc70800000000000000002a7d065800000000000000001568975 <|
  consChunk 288 0x800000000000000000fabe3e80000000000000000021a7b8800000000000000002081b02 <|
  consChunk 288 0x8000000000000000010c82368000000000000000002caa6a800000000000000000bcecdc <|
  consChunk 288 0x8000000000000000002463e4800000000000000000a02063800000000000000000142a4a <|
  consChunk 288 0x800000000000000023cdb7898000000000000000000e6ef88000000000000000005c5696 <|
  0x80000000000002083d94552a80000000000001cc42ea2c878000000000000001a7375226

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1505` pass. -/
theorem node1505_first : firstCheck 1505 node1505 = true := by
  cega

/-- The fields `13` to `24` of the node `1505` pass. -/
theorem node1505_second : fieldsCheck 13 12 1505 node1505 = true := by
  cega

/-- The stored value of the node `1506`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1506 : ℕ :=
  consChunk 288 0x80000000000000003db31a858000000000000001547fb7997ffffffffffffffed0be24af <|
  consChunk 288 0x800000000000000032447c937fffffffffffffffbb4e3f427fffffffffffffffa13ebe92 <|
  consChunk 288 0x7fffffffffffffffe303f0a180000000000000001b3148797fffffffffffffffd88ce06c <|
  consChunk 288 0x80000000000000000dd2ac6d7ffffffffffffffff14f1b4780000000000000001bc08e9a <|
  consChunk 288 0x7ffffffffffffffff4beb5437ffffffffffffffff534fb4880000000000000000daa2190 <|
  consChunk 288 0x7ffffffffffffffffcb1bdda80000000000000000caa9601800000000000000000021d25 <|
  consChunk 288 0x7ffffffffffffffffe599d5080000000000000000790672b7ffffffffffffffff96b4cda <|
  consChunk 288 0x7ffffffffffffffffa5d21597ffffffffffffffffe42c75d7ffffffffffffffff7f7f8d5 <|
  consChunk 288 0x800000000000000058af57648000000000000000527fe69c7fffffffffffffffffd086e4 <|
  consChunk 288 0x80000000000000002ce980cd80000000000000003988eac480000000000000004f4188d6 <|
  consChunk 288 0x8000000000000000030594f880000000000000001a1a98288000000000000000242243cb <|
  consChunk 288 0x800000000000000008c3f61580000000000000000e210e6a800000000000000013af802e <|
  consChunk 288 0x80000000000000000048154180000000000000000602bc6b8000000000000000032aa1e1 <|
  consChunk 288 0x8000000000000000024311d180000000000000000057baec8000000000000000049b62f7 <|
  consChunk 288 0x80000000000000000247f74a800000000000000000632f56800000000000000001c24937 <|
  consChunk 288 0x8000000000000000004b65168000000000000000017114088000000000000000003756ec <|
  consChunk 288 0x80000000000000002342c66c80000000000000000029ccf5800000000000000000ce8a37 <|
  0x800000000000020894414af180000000000001c8ca406f808000000000000001a72fafa4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1506` pass. -/
theorem node1506_first : firstCheck 1506 node1506 = true := by
  cega

/-- The fields `13` to `24` of the node `1506` pass. -/
theorem node1506_second : fieldsCheck 13 12 1506 node1506 = true := by
  cega

/-- The stored value of the node `1507`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1507 : ℕ :=
  consChunk 288 0x80000000000000003c5e157180000000000000014eed94437ffffffffffffffed5b84905 <|
  consChunk 288 0x80000000000000003130f8d07fffffffffffffffbcaddbbf7fffffffffffffffa30a4b64 <|
  consChunk 288 0x7fffffffffffffffe3b767ad80000000000000001aae64927fffffffffffffffd96d4e62 <|
  consChunk 288 0x80000000000000000d7f3dbe7ffffffffffffffff1b7d05380000000000000001b19b5fa <|
  consChunk 288 0x7ffffffffffffffff50d32507ffffffffffffffff55d4a6980000000000000000d4c44c2 <|
  consChunk 288 0x7ffffffffffffffffcd8dd0980000000000000000c66529180000000000000000011f5c4 <|
  consChunk 288 0x7ffffffffffffffffe51fce08000000000000000075b37a27ffffffffffffffff98382be <|
  consChunk 288 0x7ffffffffffffffffa79232c7ffffffffffffffffe3b65a87ffffffffffffffff82412cb <|
  consChunk 288 0x80000000000000008d847c3e800000000000000081a1795a7fffffffffffffffffdce2db <|
  consChunk 288 0x80000000000000004ca03c9c80000000000000005fd85e788000000000000000808c8d53 <|
  consChunk 288 0x8000000000000000059ca84280000000000000002ee38bb680000000000000003f86c894 <|
  consChunk 288 0x80000000000000001164ae4080000000000000001ba4ef85800000000000000025824263 <|
  consChunk 288 0x8000000000000000005b0f9980000000000000000c3c4d20800000000000000006856aa2 <|
  consChunk 288 0x800000000000000003de0ec680000000000000000128bfe38000000000000000093139d0 <|
  consChunk 288 0x8000000000000000047182418000000000000000007c48fa8000000000000000042e0972 <|
  consChunk 288 0x800000000000000000eea15580000000000000000246bd99800000000000000000d6d199 <|
  consChunk 288 0x800000000000000022b9d9388000000000000000009850328000000000000000011d0dbf <|
  0x800000000000020b308758d680000000000001c54d4b6bc58000000000000001a731cde6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1507` pass. -/
theorem node1507_first : firstCheck 1507 node1507 = true := by
  cega

/-- The fields `13` to `24` of the node `1507` pass. -/
theorem node1507_second : fieldsCheck 13 12 1507 node1507 = true := by
  cega

/-- The stored value of the node `1508`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1508 : ℕ :=
  consChunk 288 0x80000000000000003b34b484800000000000000149975f6d7ffffffffffffffeda7b10a2 <|
  consChunk 288 0x800000000000000030401e287fffffffffffffffbde7fcc77fffffffffffffffa4ac64af <|
  consChunk 288 0x7fffffffffffffffe44ea52280000000000000001a36fea37fffffffffffffffda2f443b <|
  consChunk 288 0x80000000000000000d387ade7ffffffffffffffff20cba0280000000000000001a8bd593 <|
  consChunk 288 0x7ffffffffffffffff54d39757ffffffffffffffff585a99480000000000000000cff597d <|
  consChunk 288 0x7ffffffffffffffffcf554e880000000000000000c2a56098000000000000000001b696c <|
  consChunk 288 0x7ffffffffffffffffe4feae48000000000000000072fe6797ffffffffffffffff99bebd9 <|
  consChunk 288 0x7ffffffffffffffffa9271ba7ffffffffffffffffe39951c7ffffffffffffffff84a9edf <|
  consChunk 288 0x800000000000000099671a9280000000000000008a91b60c7fffffffffffffffffe496f4 <|
  consChunk 288 0x8000000000000000589fc86b80000000000000006c3a9b1880000000000000008d874494 <|
  consChunk 288 0x800000000000000006e7299d80000000000000003908a1a380000000000000004b6b1d4e <|
  consChunk 288 0x800000000000000016a4b2a38000000000000000236f764880000000000000002f04e15f <|
  consChunk 288 0x8000000000000000004a0b8f8000000000000000102fa13c800000000000000008a1e8f0 <|
  consChunk 288 0x80000000000000000478b426800000000000000001e7fff780000000000000000bffb749 <|
  consChunk 288 0x800000000000000005bf69038000000000000000006357e08000000000000000060035ff <|
  consChunk 288 0x80000000000000000186e64e800000000000000002710fda8000000000000000016ed414 <|
  consChunk 288 0x80000000000000002232e878800000000000000000feca16800000000000000001073aa3 <|
  0x800000000000022f1fd25be980000000000001c1ccd630e18000000000000001a73d1c0c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1508` pass. -/
theorem node1508_first : firstCheck 1508 node1508 = true := by
  cega

/-- The fields `13` to `24` of the node `1508` pass. -/
theorem node1508_second : fieldsCheck 13 12 1508 node1508 = true := by
  cega

/-- The stored value of the node `1509`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1509 : ℕ :=
  consChunk 288 0x80000000000000003a43564480000000000000014489a2f97ffffffffffffffedefaed69 <|
  consChunk 288 0x80000000000000002f7bba2d7fffffffffffffffbef249cb7fffffffffffffffa619dbff <|
  consChunk 288 0x7fffffffffffffffe4c183dc800000000000000019ce2c7c7fffffffffffffffdaca0d35 <|
  consChunk 288 0x80000000000000000d01ffb37ffffffffffffffff248083280000000000000001a1e24fd <|
  consChunk 288 0x7ffffffffffffffff57a8bdf7ffffffffffffffff5ae4b5b80000000000000000cc85d92 <|
  consChunk 288 0x7ffffffffffffffffd03f0b280000000000000000bf8f3aa8000000000000000001c8c7d <|
  consChunk 288 0x7ffffffffffffffffe551a59800000000000000007115e027ffffffffffffffff9b4b162 <|
  consChunk 288 0x7ffffffffffffffffaa84b6f7ffffffffffffffffe3f0e597ffffffffffffffff86a0948 <|
  consChunk 288 0x8000000000000000728d8813800000000000000065f24c797fffffffffffffffffe638a5 <|
  consChunk 288 0x8000000000000000470eefa580000000000000005480b7fd80000000000000006b82e94b <|
  consChunk 288 0x800000000000000005d4c045800000000000000030387c0b80000000000000003e0c29c1 <|
  consChunk 288 0x80000000000000001434555880000000000000001f195b4d80000000000000002863d731 <|
  consChunk 288 0x80000000000000000022e53380000000000000000e9e110a800000000000000007c3b684 <|
  consChunk 288 0x80000000000000000393f30e800000000000000001f81be480000000000000000ab8bc62 <|
  consChunk 288 0x8000000000000000051fb3bf8000000000000000002cc378800000000000000005b9823a <|
  consChunk 288 0x80000000000000000196ee43800000000000000001cd3330800000000000000001823e89 <|
  consChunk 288 0x800000000000000021adeccd80000000000000000108e4a38000000000000000009f0a98 <|
  0x800000000000023238cf18c580000000000001be51bbe99a8000000000000001a749607a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1509` pass. -/
theorem node1509_first : firstCheck 1509 node1509 = true := by
  cega

/-- The fields `13` to `24` of the node `1509` pass. -/
theorem node1509_second : fieldsCheck 13 12 1509 node1509 = true := by
  cega

/-- The stored value of the node `1510`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1510 : ℕ :=
  consChunk 288 0x8000000000000000398acb0780000000000000013fc523337ffffffffffffffee33751cc <|
  consChunk 288 0x80000000000000002ee4720c7fffffffffffffffbfcc165b7fffffffffffffffa751ec1d <|
  consChunk 288 0x7fffffffffffffffe50f81fa8000000000000000197424bd7fffffffffffffffdb3d1555 <|
  consChunk 288 0x80000000000000000cdbffb37ffffffffffffffff2695d5d800000000000000019d11fbe <|
  consChunk 288 0x7ffffffffffffffff594e3dd7ffffffffffffffff5d7320080000000000000000ca7a773 <|
  consChunk 288 0x7ffffffffffffffffd047cf180000000000000000bd251db8000000000000000001546ea <|
  consChunk 288 0x7ffffffffffffffffe61a117800000000000000006ffd0f17ffffffffffffffff9cdd3c1 <|
  consChunk 288 0x7ffffffffffffffffaba9faa7ffffffffffffffffe4beaa37ffffffffffffffff882365f <|
  consChunk 288 0x80000000000000003901ac10800000000000000031f4b71b7fffffffffffffffffe1b253 <|
  consChunk 288 0x80000000000000002682f2d280000000000000002c47c23e80000000000000003692a065 <|
  consChunk 288 0x80000000000000000347396d80000000000000001bd5c68480000000000000002289d654 <|
  consChunk 288 0x80000000000000000c219897800000000000000012417bd28000000000000000171c6f15 <|
  consChunk 288 0x800000000000000000059a90800000000000000008daacac800000000000000004a4c87a <|
  consChunk 288 0x800000000000000001ed568d8000000000000000014c8b618000000000000000066f8a6f <|
  consChunk 288 0x800000000000000003198ee1800000000000000000053e7d80000000000000000396b655 <|
  consChunk 288 0x80000000000000000112739b800000000000000000e24b71800000000000000001018f1c <|
  consChunk 288 0x8000000000000000212adef5800000000000000000ae88598000000000000000003a5bae <|
  0x800000000000020c9be59be380000000000001baf979a9cb8000000000000001a73a65f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1510` pass. -/
theorem node1510_first : firstCheck 1510 node1510 = true := by
  cega

/-- The fields `13` to `24` of the node `1510` pass. -/
theorem node1510_second : fieldsCheck 13 12 1510 node1510 = true := by
  cega

/-- The stored value of the node `1511`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1511 : ℕ :=
  consChunk 288 0x80000000000000003900501380000000000000013b3ed0fd7ffffffffffffffee73ab400 <|
  consChunk 288 0x80000000000000002e71be9e7fffffffffffffffc07e66887fffffffffffffffa85e413c <|
  consChunk 288 0x7fffffffffffffffe53fc1df800000000000000019263c7e7fffffffffffffffdb8feceb <|
  consChunk 288 0x80000000000000000cc346c37ffffffffffffffff275cf328000000000000000199e8259 <|
  consChunk 288 0x7ffffffffffffffff59ff5ad7ffffffffffffffff600303180000000000000000c98e42f <|
  consChunk 288 0x7ffffffffffffffffcf9c79180000000000000000bb4695a8000000000000000000752a2 <|
  consChunk 288 0x7ffffffffffffffffe73f92b800000000000000006f8b92a7ffffffffffffffff9e72b61 <|
  consChunk 288 0x7ffffffffffffffffaca10037ffffffffffffffffe5ea48b7ffffffffffffffff894837c <|
  consChunk 288 0x80000000000000001c540f4080000000000000001991933d7fffffffffffffffffd8430a <|
  consChunk 288 0x80000000000000001200d0a6800000000000000014dbd00080000000000000001a7e13d0 <|
  consChunk 288 0x800000000000000001592d1480000000000000000cdfd13c80000000000000000fbeed88 <|
  consChunk 288 0x80000000000000000525782480000000000000000790d6fa800000000000000009791c7f <|
  consChunk 288 0x8000000000000000000a1bc7800000000000000003b1d00f800000000000000001dbffd8 <|
  consChunk 288 0x800000000000000000e3304680000000000000000073a7d6800000000000000002b5531d <|
  consChunk 288 0x8000000000000000015d74668000000000000000000d2b5f8000000000000000015e112a <|
  consChunk 288 0x80000000000000000067fdea80000000000000000072883d800000000000000000576f9e <|
  consChunk 288 0x800000000000000020a9b7c88000000000000000003a67478000000000000000002c7bfd <|
  0x8000000000000210374c365880000000000001b7b279296c8000000000000001a72070a8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1511` pass. -/
theorem node1511_first : firstCheck 1511 node1511 = true := by
  cega

/-- The fields `13` to `24` of the node `1511` pass. -/
theorem node1511_second : fieldsCheck 13 12 1511 node1511 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
