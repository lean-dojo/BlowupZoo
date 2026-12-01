/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0693
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5640` to `5647` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5640` to `5647`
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

* `node5640` to `node5647`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5640_first`, `_second` to `node5647_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5640`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5640 : ℕ :=
  consChunk 288 0x80000000000000000c1b13208000000000000000269d6f1b7fffffffffffffff83694f8d <|
  consChunk 288 0x800000000000000007070d7e7ffffffffffffffff4b0544d7ffffffffffffffff372b767 <|
  consChunk 288 0x7ffffffffffffffffc0712fd800000000000000005898b4c7ffffffffffffffffa1605ea <|
  consChunk 288 0x8000000000000000022c9eb27ffffffffffffffffdea9a938000000000000000047bf2e5 <|
  consChunk 288 0x7ffffffffffffffffe4ee36d7ffffffffffffffffe6eee6f8000000000000000023030e1 <|
  consChunk 288 0x7fffffffffffffffff6d8a36800000000000000001f1ba4c7fffffffffffffffffff26b1 <|
  consChunk 288 0x7fffffffffffffffffb739ce8000000000000000012ebebd7fffffffffffffffff1d1103 <|
  consChunk 288 0x7fffffffffffffffff33308b7fffffffffffffffffd3054c7ffffffffffffffffec3a61e <|
  consChunk 288 0x800000000000d3f21c5e39a7800000000026d34a03a4bf8d7fffffffffffffffffe90626 <|
  consChunk 288 0x8000000000000186ee9881ef800000000000040be46b06428000000000000bf6edc277b5 <|
  consChunk 288 0x800000000000036a2662d9318000000000000002dce2a0e38000000000000085dce358b6 <|
  consChunk 288 0x800000000000001175386fcb8000000000000018693693f88000000000000055b4e6df8f <|
  consChunk 288 0x8000000000000000139190048000000000000001d00b4fa180000000000000019c08c04e <|
  consChunk 288 0x80000000000000006da0d25a80000000000000009d9664e68000000000000001684c27f6 <|
  consChunk 288 0x800000000000000003885d9180000000000000025178a802800000000000000015d90d28 <|
  consChunk 288 0x80000000000000009aab951a8000000000000000331b1e36800000000000000299c89539 <|
  consChunk 288 0x8000000000000000052cb32480000000000000006534972e8000000000000000ca87cfb8 <|
  0x80000000000063064a910c2b80000000000013c1980114b580000000000000000eb01b8f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5640` pass. -/
theorem node5640_first : firstCheck 5640 node5640 = true := by
  cega

/-- The fields `13` to `24` of the node `5640` pass. -/
theorem node5640_second : fieldsCheck 13 12 5640 node5640 = true := by
  cega

/-- The stored value of the node `5641`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5641 : ℕ :=
  consChunk 288 0x80000000000000000bbaef55800000000000000025c408e27fffffffffffffff85b7e1f6 <|
  consChunk 288 0x800000000000000006c617017ffffffffffffffff50637827ffffffffffffffff3d128eb <|
  consChunk 288 0x7ffffffffffffffffc34ce1e8000000000000000056662317ffffffffffffffffa4e2a1f <|
  consChunk 288 0x800000000000000002166dce7ffffffffffffffffe07cd368000000000000000044f4cb2 <|
  consChunk 288 0x7ffffffffffffffffe64f3df7ffffffffffffffffe7548d9800000000000000002156c72 <|
  consChunk 288 0x7fffffffffffffffff7b0f3e800000000000000001e1138a80000000000000000005d4cc <|
  consChunk 288 0x7fffffffffffffffffb29c688000000000000000011f8bb97fffffffffffffffff207c01 <|
  consChunk 288 0x7fffffffffffffffff39517d7fffffffffffffffffcde8867ffffffffffffffffece8c05 <|
  consChunk 288 0x800000000000d2788189201f8000000000268fca2e52bb307fffffffffffffffffee45eb <|
  consChunk 288 0x80000000000001847f7d6892800000000000040435edeabb8000000000000be35dda4a93 <|
  consChunk 288 0x800000000000036455f7529e8000000000000002cc56e0898000000000000084c4d88ead <|
  consChunk 288 0x80000000000000114e03eb4280000000000000183fe8475c8000000000000055063c1610 <|
  consChunk 288 0x8000000000000000135598e18000000000000001caffd1d6800000000000000198711bd5 <|
  consChunk 288 0x80000000000000006cc4eb2f80000000000000009bf3b651800000000000000162bb99ba <|
  consChunk 288 0x80000000000000000289c1a080000000000000024cf5564b80000000000000001470c2e0 <|
  consChunk 288 0x8000000000000000993bbe69800000000000000032ca9be0800000000000000294d89ac5 <|
  consChunk 288 0x800000000000000005157aa880000000000000006439726e8000000000000000c8e42f5c <|
  0x80000000000062d640e8a1c880000000000013adaa073f4280000000000000000e9dc9d0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5641` pass. -/
theorem node5641_first : firstCheck 5641 node5641 = true := by
  cega

/-- The fields `13` to `24` of the node `5641` pass. -/
theorem node5641_second : fieldsCheck 13 12 5641 node5641 = true := by
  cega

/-- The stored value of the node `5642`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5642 : ℕ :=
  consChunk 288 0x80000000000000000b595203800000000000000024eaf8097fffffffffffffff88004153 <|
  consChunk 288 0x80000000000000000683c9857ffffffffffffffff55d41187ffffffffffffffff430d63d <|
  consChunk 288 0x7ffffffffffffffffc63c35a8000000000000000054304ab7ffffffffffffffffa878599 <|
  consChunk 288 0x800000000000000001ffbb7a7ffffffffffffffffe25eded800000000000000004219cc0 <|
  consChunk 288 0x7ffffffffffffffffe7bafdf7ffffffffffffffffe7b7ecf800000000000000001f9dfe0 <|
  consChunk 288 0x7fffffffffffffffff8921aa800000000000000001d020b68000000000000000000cda7f <|
  consChunk 288 0x7fffffffffffffffffadac238000000000000000010fe21a7fffffffffffffffff23d0ad <|
  consChunk 288 0x7fffffffffffffffff3f89c67fffffffffffffffffc878637ffffffffffffffffed9a7a1 <|
  consChunk 288 0x800000000000d10268a6bef58000000000264c98f2b4ff0c7ffffffffffffffffff3c6b4 <|
  consChunk 288 0x80000000000001821c76abd880000000000003fce3aa35338000000000000bcfcb54ba96 <|
  consChunk 288 0x800000000000035e84c8128b8000000000000002d26cd7ae8000000000000083d7937e86 <|
  consChunk 288 0x80000000000000113253278680000000000000181fee2f4080000000000000547307f9b3 <|
  consChunk 288 0x8000000000000000132f01c18000000000000001cb400cb58000000000000001979197ca <|
  consChunk 288 0x80000000000000006d5ec27e80000000000000009b3969b4800000000000000162445787 <|
  consChunk 288 0x800000000000000003a444228000000000000002488ddbad80000000000000001537d12b <|
  consChunk 288 0x8000000000000000983ac78c800000000000000033464060800000000000000290c68aea <|
  consChunk 288 0x800000000000000004fe9fdb8000000000000000638b4eae8000000000000000c7aac0e8 <|
  0x80000000000062a62c9a10688000000000001399c3e81dd880000000000000000e8b88bb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5642` pass. -/
theorem node5642_first : firstCheck 5642 node5642 = true := by
  cega

/-- The fields `13` to `24` of the node `5642` pass. -/
theorem node5642_second : fieldsCheck 13 12 5642 node5642 = true := by
  cega

/-- The stored value of the node `5643`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5643 : ℕ :=
  consChunk 288 0x80000000000000000b001f2a8000000000000000241c4e057fffffffffffffff8a391bb9 <|
  consChunk 288 0x80000000000000000647fb997ffffffffffffffff5ad2af07ffffffffffffffff488d4a6 <|
  consChunk 288 0x7ffffffffffffffffc8d6ae480000000000000000521e7877ffffffffffffffffabb23e1 <|
  consChunk 288 0x800000000000000001eb714f7ffffffffffffffffe40551e800000000000000003f8a689 <|
  consChunk 288 0x7ffffffffffffffffe8fb1ee7ffffffffffffffffe81b8bb800000000000000001e186c0 <|
  consChunk 288 0x7fffffffffffffffff952fd1800000000000000001c0be1980000000000000000012a936 <|
  consChunk 288 0x7fffffffffffffffffa9c9168000000000000000010215277fffffffffffffffff273099 <|
  consChunk 288 0x7fffffffffffffffff4540807fffffffffffffffffc4174d7ffffffffffffffffee3b734 <|
  consChunk 288 0x800000000000cf8f5cfa134c80000000002609b86b9c48647ffffffffffffffffff865c1 <|
  consChunk 288 0x800000000000017fb69fa06e80000000000003f5cbb4ae3e8000000000000bbc22619264 <|
  consChunk 288 0x8000000000000358b295d0148000000000000002e3d45993800000000000008302e3fc4a <|
  consChunk 288 0x80000000000000111dc6b0f5800000000000001803c5d5b48000000000000053f0ca3a2f <|
  consChunk 288 0x800000000000000012ff4a388000000000000001ce5a989580000000000000019816bbea <|
  consChunk 288 0x80000000000000006e7b68a280000000000000009b3ae13f800000000000000164ce545d <|
  consChunk 288 0x800000000000000005e61bda80000000000000024417f3e38000000000000000176beab2 <|
  consChunk 288 0x8000000000000000978ef4f2800000000000000033f2538d80000000000000028d6f850c <|
  consChunk 288 0x800000000000000004e821628000000000000000631b40018000000000000000c6823057 <|
  0x80000000000062760356d88f8000000000001385e1a518db80000000000000000e795b17

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5643` pass. -/
theorem node5643_first : firstCheck 5643 node5643 = true := by
  cega

/-- The fields `13` to `24` of the node `5643` pass. -/
theorem node5643_second : fieldsCheck 13 12 5643 node5643 = true := by
  cega

/-- The stored value of the node `5644`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5644 : ℕ :=
  consChunk 288 0x80000000000000000ab768ed80000000000000002360455d7fffffffffffffff8c5ad951 <|
  consChunk 288 0x8000000000000000061912e67ffffffffffffffff5ef34577ffffffffffffffff4d1db64 <|
  consChunk 288 0x7ffffffffffffffffcac715d800000000000000005050c857ffffffffffffffffae357af <|
  consChunk 288 0x800000000000000001dbee907ffffffffffffffffe5336e6800000000000000003d91e72 <|
  consChunk 288 0x7ffffffffffffffffe9e34b77ffffffffffffffffe88176a800000000000000001cfa168 <|
  consChunk 288 0x7fffffffffffffffff9d2162800000000000000001b4704e80000000000000000015fccb <|
  consChunk 288 0x7fffffffffffffffffa811b1800000000000000000f80ad87fffffffffffffffff2ab6dd <|
  consChunk 288 0x7fffffffffffffffff49f8727fffffffffffffffffc1e5f77ffffffffffffffffeebb406 <|
  consChunk 288 0x800000000000ce1eb775d66e800000000025c72dacfa33337ffffffffffffffffffb360f <|
  consChunk 288 0x800000000000017d38c6af4580000000000003eebb09b3148000000000000ba84f0ee91f <|
  consChunk 288 0x8000000000000352e038321a8000000000000002ed43121b8000000000000082291be2ca <|
  consChunk 288 0x800000000000001107d38e6b8000000000000017e0fcec8180000000000000536c99083f <|
  consChunk 288 0x800000000000000012af22288000000000000001cf37f924800000000000000197496576 <|
  consChunk 288 0x80000000000000006eae670d80000000000000009b48ed7d8000000000000001662b6e56 <|
  consChunk 288 0x80000000000000000770873180000000000000023f75f12180000000000000001915c4a1 <|
  consChunk 288 0x800000000000000096c4274e80000000000000003406d27180000000000000028a42a739 <|
  consChunk 288 0x800000000000000004d1fde78000000000000000629c66358000000000000000c510ae98 <|
  0x8000000000006245c653baa780000000000013720398c92b80000000000000000e67408d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5644` pass. -/
theorem node5644_first : firstCheck 5644 node5644 = true := by
  cega

/-- The fields `13` to `24` of the node `5644` pass. -/
theorem node5644_second : fieldsCheck 13 12 5644 node5644 = true := by
  cega

/-- The stored value of the node `5645`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5645 : ℕ :=
  consChunk 288 0x80000000000000000a83b776800000000000000022bb7f4e7fffffffffffffff8e614015 <|
  consChunk 288 0x800000000000000005faa77a7ffffffffffffffff61f92557ffffffffffffffff507d10b <|
  consChunk 288 0x7ffffffffffffffffcbdd9fc800000000000000004ed94c47ffffffffffffffffafcf058 <|
  consChunk 288 0x800000000000000001d286e67ffffffffffffffffe5c71ea800000000000000003c5a95f <|
  consChunk 288 0x7ffffffffffffffffea5a9fc7ffffffffffffffffe8ead29800000000000000001c603c4 <|
  consChunk 288 0x7fffffffffffffffff9fc978800000000000000001ac117e80000000000000000016206d <|
  consChunk 288 0x7fffffffffffffffffa925dd800000000000000000f2d4647fffffffffffffffff2e7267 <|
  consChunk 288 0x7fffffffffffffffff4d6ac67fffffffffffffffffc285fb7ffffffffffffffffef10a5a <|
  consChunk 288 0x800000000000ccafe085982380000000002584ffa808d75d7ffffffffffffffffffbb2bd <|
  consChunk 288 0x800000000000017a9dbc9f3c80000000000003e78e3f11908000000000000b945dfbe7b6 <|
  consChunk 288 0x800000000000034d10d1b62a8000000000000002e2e9b9a38000000000000081368b8947 <|
  consChunk 288 0x8000000000000010ea217d058000000000000017b196d5638000000000000052d8ba0a39 <|
  consChunk 288 0x80000000000000001241bafb8000000000000001ca7132a2800000000000000193632d6f <|
  consChunk 288 0x80000000000000006d46169380000000000000009abb00ab8000000000000001636540e3 <|
  consChunk 288 0x800000000000000007023cde80000000000000023ab05cb6800000000000000018ac7909 <|
  consChunk 288 0x8000000000000000957271b080000000000000003337ad5c800000000000000286ab34e8 <|
  consChunk 288 0x800000000000000004bc3415800000000000000061c8b9038000000000000000c34308a5 <|
  0x800000000000621589e13d50800000000000135e315be80e80000000000000000e553375

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5645` pass. -/
theorem node5645_first : firstCheck 5645 node5645 = true := by
  cega

/-- The fields `13` to `24` of the node `5645` pass. -/
theorem node5645_second : fieldsCheck 13 12 5645 node5645 = true := by
  cega

/-- The stored value of the node `5646`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5646 : ℕ :=
  consChunk 288 0x80000000000000000a651cd08000000000000000222e10e97fffffffffffffff904c5564 <|
  consChunk 288 0x800000000000000005ecc8a07ffffffffffffffff63e35667ffffffffffffffff52aa14d <|
  consChunk 288 0x7ffffffffffffffffcc199ff800000000000000004db85c47ffffffffffffffffb07dfe9 <|
  consChunk 288 0x800000000000000001cf3d5b7ffffffffffffffffe5bfe1e800000000000000003be530e <|
  consChunk 288 0x7ffffffffffffffffea60b857ffffffffffffffffe957a25800000000000000001c4b641 <|
  consChunk 288 0x7fffffffffffffffff9d23b0800000000000000001a7a4fe80000000000000000013134b <|
  consChunk 288 0x7fffffffffffffffffad0691800000000000000000f276c17fffffffffffffffff326301 <|
  consChunk 288 0x7fffffffffffffffff4f957a7fffffffffffffffffc5f91a7ffffffffffffffffef3b77d <|
  consChunk 288 0x800000000000cb427bbe601480000000002543359c7415aa7ffffffffffffffffff9da03 <|
  consChunk 288 0x8000000000000177fa94048980000000000003e043610d5f8000000000000b8086468906 <|
  consChunk 288 0x800000000000034749fa729a8000000000000002c99a1d2b80000000000000802dfed850 <|
  consChunk 288 0x8000000000000010c4f295ba800000000000001779fdba63800000000000005235791211 <|
  consChunk 288 0x800000000000000011d2979a8000000000000001c14a3fdf80000000000000018d2487c1 <|
  consChunk 288 0x80000000000000006ae760728000000000000000996fa4db80000000000000015cffab6e <|
  consChunk 288 0x800000000000000004ff152f800000000000000235f15fdc8000000000000000165eac3b <|
  consChunk 288 0x8000000000000000939d8895800000000000000031f73d7080000000000000028278a3d8 <|
  consChunk 288 0x800000000000000004a6c29a800000000000000060a153008000000000000000c158405b <|
  0x80000000000061e593115213800000000000134a8516f13880000000000000000e432058

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5646` pass. -/
theorem node5646_first : firstCheck 5646 node5646 = true := by
  cega

/-- The fields `13` to `24` of the node `5646` pass. -/
theorem node5646_second : fieldsCheck 13 12 5646 node5646 = true := by
  cega

/-- The stored value of the node `5647`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5647 : ℕ :=
  consChunk 288 0x80000000000000000a574460800000000000000021b390c27fffffffffffffff92204ff9 <|
  consChunk 288 0x800000000000000005ec090a7ffffffffffffffff64ebcac7ffffffffffffffff53e300d <|
  consChunk 288 0x7ffffffffffffffffcba8dfd800000000000000004cdcce07ffffffffffffffffb07306b <|
  consChunk 288 0x800000000000000001d0c97a7ffffffffffffffffe53e535800000000000000003c096f3 <|
  consChunk 288 0x7ffffffffffffffffea0d5b17ffffffffffffffffe9c6ccf800000000000000001c9fbdf <|
  consChunk 288 0x7fffffffffffffffff964ff5800000000000000001a65a418000000000000000000d8595 <|
  consChunk 288 0x7fffffffffffffffffb3186d800000000000000000f5ee2e7fffffffffffffffff3679b0 <|
  consChunk 288 0x7fffffffffffffffff50baa77fffffffffffffffffcba3a47ffffffffffffffffef447e5 <|
  consChunk 288 0x800000000000c9d669b8b9b080000000002501d562c6f7e87ffffffffffffffffff62b48 <|
  consChunk 288 0x8000000000000175731c7b9080000000000003d8f09c586f8000000000000b6d103d5a54 <|
  consChunk 288 0x80000000000003419227f1d38000000000000002b2325b8e800000000000007f22b773be <|
  consChunk 288 0x80000000000000109e1eda19800000000000001746629e7680000000000000518e77d554 <|
  consChunk 288 0x8000000000000000117f8eeb8000000000000001b8d246ce800000000000000187570c9e <|
  consChunk 288 0x8000000000000000690e8988800000000000000097dc75a88000000000000001565cc837 <|
  consChunk 288 0x8000000000000000031bbec8800000000000000231653065800000000000000013f0e4b1 <|
  consChunk 288 0x800000000000000091bc41e08000000000000000311b5e4580000000000000027df2a33c <|
  consChunk 288 0x80000000000000000491a82d80000000000000005f73d2a08000000000000000bfa8f7f0 <|
  0x80000000000061b5ebb10f8e80000000000013370227398680000000000000000e3104b5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5647` pass. -/
theorem node5647_first : firstCheck 5647 node5647 = true := by
  cega

/-- The fields `13` to `24` of the node `5647` pass. -/
theorem node5647_second : fieldsCheck 13 12 5647 node5647 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
