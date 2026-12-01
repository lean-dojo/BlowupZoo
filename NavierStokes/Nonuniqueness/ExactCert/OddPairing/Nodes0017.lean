/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0005
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `136` to `143` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `136` to `143`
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

* `node0136` to `node0143`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0136_first`, `_second` to `node0143_first`, `_second`: the two tests of a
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

/-- The stored value of the node `136`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0136 : ℕ :=
  consChunk 288 0x800000000000002622e99076800000000000002d86d574637fffffffffffffd356e7acd9 <|
  consChunk 288 0x800000000000000ca1c782017fffffffffffffebe3fe36407fffffffffffffe37aef2dbb <|
  consChunk 288 0x800000000000000093d9368a80000000000000009d968eeb7ffffffffffffffa5ac14a50 <|
  consChunk 288 0x7ffffffffffffffbf82e47788000000000000007732db7ef7ffffffffffffffb0fa11104 <|
  consChunk 288 0x80000000000000080e084db880000000000000066f1d85f87ffffffffffffff647d1154a <|
  consChunk 288 0x80000000000000067a37d9517ffffffffffffffae225ea1b800000000000000581b68555 <|
  consChunk 288 0x7ffffffffffffffb78ea2dd97ffffffffffffff9b8d84c9e7ffffffffffffffb62997434 <|
  consChunk 288 0x7ffffffffffffffd81affe587ffffffffffffffaa71e503b80000000000000006e54c00e <|
  consChunk 288 0x8000000001edd926c050c3b88000000001dcfd1696223c3f800000000000000386a6e826 <|
  consChunk 288 0x8000000000628e1d2f2c0d388000000000c317c57db11af4800000000160a941a702d333 <|
  consChunk 288 0x8000000000025f903f8ec06f800000000012ca0d6b36f9ef80000000002c73044535d666 <|
  consChunk 288 0x800000000020a8a03aff8dce80000000001b9b5d8a2d2616800000000012d7f5f588ffd2 <|
  consChunk 288 0x800000000019068426ea7d3480000000002986ef703105df8000000000099e8f0e47970e <|
  consChunk 288 0x800000000013095db3e6050e8000000000078a107c0086b680000000001dc190a7908845 <|
  consChunk 288 0x800000000010864ddd8f232f8000000000079e97fe60441080000000000c64f1b7751aaa <|
  consChunk 288 0x800000000006f88b5c6a11be800000000008445fc37358b9800000000005514495625a12 <|
  consChunk 288 0x8000000000000000115b1791800000000003400052e7671f80000000000b792f969681e3 <|
  0x80000000000034e0c26ac5f180000000000035861da36ea58000000000000000013af36e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `136` pass. -/
theorem node0136_first : firstCheck 136 node0136 = true := by
  cega

/-- The fields `13` to `24` of the node `136` pass. -/
theorem node0136_second : fieldsCheck 13 12 136 node0136 = true := by
  cega

/-- The stored value of the node `137`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0137 : ℕ :=
  consChunk 288 0x80000000000000265b821c4f800000000000002de7e50e877fffffffffffffd2eade5c2d <|
  consChunk 288 0x800000000000000c6b111dfa7fffffffffffffebfbebf39e7fffffffffffffe36d97afd2 <|
  consChunk 288 0x8000000000000000e927f10480000000000000008032333b7ffffffffffffffaa3aa1434 <|
  consChunk 288 0x7ffffffffffffffbd5277c6b8000000000000007b05009a97ffffffffffffffabe8c12c7 <|
  consChunk 288 0x800000000000000815cc2b888000000000000006520bde2b7ffffffffffffff621bf1178 <|
  consChunk 288 0x800000000000000675ffaee77ffffffffffffffafe66ec9d80000000000000059df6f1bd <|
  consChunk 288 0x7ffffffffffffffb85cc096b7ffffffffffffff9e4856a007ffffffffffffffb4364901f <|
  consChunk 288 0x7ffffffffffffffd47e6ef437ffffffffffffffaccd259c98000000000000000316120a5 <|
  consChunk 288 0x8000000001f1acae63f8e52d8000000001e1c953581128a78000000000000003563838f8 <|
  consChunk 288 0x800000000060dc12592aacb28000000000c20619ee95be7580000000016191786a66a113 <|
  consChunk 288 0x80000000000269bfb75259fa800000000012569953cf04a080000000002b133c7f227f89 <|
  consChunk 288 0x800000000021866a74ee8ad780000000001ca8634d2c39408000000000136aad49b12f3e <|
  consChunk 288 0x800000000018ef780f1aff6c800000000029e6435773b5fc800000000009d1966eddf56b <|
  consChunk 288 0x8000000000128a1b0e2dc9c7800000000007bfc0a68a744680000000001d743511a7c5ae <|
  consChunk 288 0x80000000000fa8157d5cd037800000000007edd8d3f1192280000000000c150605af117e <|
  consChunk 288 0x8000000000068d62e80fcfda800000000008547747ebba1a8000000000053a62637ef200 <|
  consChunk 288 0x800000000000000011889cb0800000000002fa0c0eea7d1f80000000000c15e641f3fa28 <|
  0x8000000000003529bcbf457980000000000035cfca08b2798000000000000000013d1d37

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `137` pass. -/
theorem node0137_first : firstCheck 137 node0137 = true := by
  cega

/-- The fields `13` to `24` of the node `137` pass. -/
theorem node0137_second : fieldsCheck 13 12 137 node0137 = true := by
  cega

/-- The stored value of the node `138`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0138 : ℕ :=
  consChunk 288 0x80000000000000269224b95e800000000000002e476959ae7fffffffffffffd280038490 <|
  consChunk 288 0x800000000000000c324ee5247fffffffffffffec160cc9597fffffffffffffe36265854d <|
  consChunk 288 0x80000000000000013f41a68580000000000000006258eac97ffffffffffffffaee1c0c81 <|
  consChunk 288 0x7ffffffffffffffbb30045ae8000000000000007ec7d5e807ffffffffffffffa6d988e7b <|
  consChunk 288 0x80000000000000081b41616b800000000000000634a0b8867ffffffffffffff5fd9704bb <|
  consChunk 288 0x80000000000000066f4ec6187ffffffffffffffb1c47a9df8000000000000005b8ed30f5 <|
  consChunk 288 0x7ffffffffffffffb94979bb77ffffffffffffffa12bb1ad57ffffffffffffffb24c4a3b9 <|
  consChunk 288 0x7ffffffffffffffd0e46d93e7ffffffffffffffaf48218e77ffffffffffffffff36c0fab <|
  consChunk 288 0x8000000001f57089cea97d4e8000000001e68d96e26f22668000000000000003246969a6 <|
  consChunk 288 0x80000000005f25c12f0e70498000000000c0e587268eaa2780000000016265078196dc94 <|
  consChunk 288 0x8000000000027647305d36f9800000000011f21b384c77a0800000000029bb56a45fb19f <|
  consChunk 288 0x80000000002261fd6e9243ac80000000001dbdd27f7254908000000000140dcfeaf3dd91 <|
  consChunk 288 0x800000000018db733b4d5fdb80000000002a3996193ed22680000000000a02fd8fac30c2 <|
  consChunk 288 0x80000000001208d18a4b1529800000000007f2d1364017eb80000000001d1bf65fa7e80c <|
  consChunk 288 0x80000000000eccff32ed4c198000000000083d8b1dec617780000000000bc0687f0c7c0c <|
  consChunk 288 0x80000000000624a0e2120ace800000000008710bcb20425a8000000000052259b332bf00 <|
  consChunk 288 0x800000000000000011b609fb800000000002b9e496a98d6980000000000cba7bb983268d <|
  0x800000000000357046bbc525800000000000361701d2a2588000000000000000013f45d3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `138` pass. -/
theorem node0138_first : firstCheck 138 node0138 = true := by
  cega

/-- The fields `13` to `24` of the node `138` pass. -/
theorem node0138_second : fieldsCheck 13 12 138 node0138 = true := by
  cega

/-- The stored value of the node `139`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0139 : ℕ :=
  consChunk 288 0x8000000000000026c7066ee3800000000000002ea5989afb7fffffffffffffd216231767 <|
  consChunk 288 0x800000000000000bf7af56c77fffffffffffffec3232bec07fffffffffffffe35928e6be <|
  consChunk 288 0x800000000000000195f71d218000000000000000441b678c7ffffffffffffffb39ea073f <|
  consChunk 288 0x7ffffffffffffffb91d0ee298000000000000008278f745b7ffffffffffffffa1cf414d9 <|
  consChunk 288 0x80000000000000081e515dae800000000000000616dfe3167ffffffffffffff5db789eb7 <|
  consChunk 288 0x8000000000000006661b0e027ffffffffffffffb3bce07438000000000000005d28d28fe <|
  consChunk 288 0x7ffffffffffffffba549b7ea7ffffffffffffffa437538897ffffffffffffffb06be983d <|
  consChunk 288 0x7ffffffffffffffcd4ea0c167ffffffffffffffb1e1e812b7fffffffffffffffb487a0df <|
  consChunk 288 0x8000000001f9284f4194f08d8000000001eb4d4ad47aa8418000000000000002f151627b <|
  consChunk 288 0x80000000005d6c4957587eb48000000000bfb7e737e03a8a80000000016326ce8f47518e <|
  consChunk 288 0x800000000002850714f7f2b98000000000119c3297d97bbf8000000000286bb96f5b9faa <|
  consChunk 288 0x80000000002339c2aa01719780000000001ed9d6a7df4ae8800000000014c00b9b0803cf <|
  consChunk 288 0x800000000018ca76f8da922180000000002a7fc09693e04580000000000a3238e62b8416 <|
  consChunk 288 0x80000000001185c95642b6de800000000008230a5f9dab4a80000000001cb8900c6667b7 <|
  consChunk 288 0x80000000000df6034c95f3b48000000000088d93d540e49580000000000b676b97cdaa7c <|
  consChunk 288 0x800000000005becafcea2f4f8000000000089a5442847e63800000000005096df9abcfec <|
  consChunk 288 0x800000000000000011e35e258000000000027fd260d4efa880000000000d6650249b6e96 <|
  0x80000000000035b5499162e2800000000000365cae27528b800000000000000001416d3d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `139` pass. -/
theorem node0139_first : firstCheck 139 node0139 = true := by
  cega

/-- The fields `13` to `24` of the node `139` pass. -/
theorem node0139_second : fieldsCheck 13 12 139 node0139 = true := by
  cega

/-- The stored value of the node `140`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0140 : ℕ :=
  consChunk 288 0x8000000000000026fa76c27e800000000000002f02c53b247fffffffffffffd1acedc365 <|
  consChunk 288 0x800000000000000bbb7240117fffffffffffffec501c530e7fffffffffffffe3519baa6f <|
  consChunk 288 0x8000000000000001ed0ca9198000000000000000258f4b337ffffffffffffffb86d887e1 <|
  consChunk 288 0x7ffffffffffffffb71b62b788000000000000008615880097ffffffffffffff9ccd657e3 <|
  consChunk 288 0x80000000000000081ee0be5c8000000000000005f8cb6d0c7ffffffffffffff5bb8950f6 <|
  consChunk 288 0x80000000000000065a58618b7ffffffffffffffb5d039a8e8000000000000005eaca613e <|
  consChunk 288 0x7ffffffffffffffbb7deb66b7ffffffffffffffa76b24e4b7ffffffffffffffae95527d1 <|
  consChunk 288 0x7ffffffffffffffc9be84ad17ffffffffffffffb499836317fffffffffffffff74c315ff <|
  consChunk 288 0x8000000001fcd83756645f138000000001f00c7f742331c98000000000000002bd073429 <|
  consChunk 288 0x80000000005bb08dc6db47528000000000be7f1a80ddb9be800000000163da0922dc5dd9 <|
  consChunk 288 0x80000000000295cadef74f0280000000001153f8c64cbab680000000002724580aa0b81f <|
  consChunk 288 0x8000000000240bd0d8e037a380000000001ffa195881ddd68000000000157f7575506a35 <|
  consChunk 288 0x800000000018bc84bc31807680000000002ab76b43e8668880000000000a5ea5fd59f35b <|
  consChunk 288 0x800000000011013f4fadd7f680000000000850389e94cbb180000000001c49aa02b0c0d2 <|
  consChunk 288 0x80000000000d241a1045a3e4800000000008ddd9068cc0eb80000000000b0a6cf1b27e07 <|
  consChunk 288 0x8000000000055c664528d0e1800000000008d07f758757f3800000000004efeaaf0017b5 <|
  consChunk 288 0x8000000000000000121097e58000000000024c17bcf53d9d80000000000e18bc02e51a60 <|
  0x80000000000035f9e771925180000000000036a1f0300b8f80000000000000000143936f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `140` pass. -/
theorem node0140_first : firstCheck 140 node0140 = true := by
  cega

/-- The fields `13` to `24` of the node `140` pass. -/
theorem node0140_second : fieldsCheck 13 12 140 node0140 = true := by
  cega

/-- The stored value of the node `141`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0141 : ℕ :=
  consChunk 288 0x80000000000000272ccdd69a800000000000002f5f4b13a57fffffffffffffd1440af2ac <|
  consChunk 288 0x800000000000000b7ddc41157fffffffffffffec6f823d2f7fffffffffffffe34b70ae46 <|
  consChunk 288 0x80000000000000024443c037800000000000000006cb70517ffffffffffffffbd4a85fed <|
  consChunk 288 0x7ffffffffffffffb52cd2aac800000000000000899a993dc7ffffffffffffff97d790030 <|
  consChunk 288 0x80000000000000081cd3f9618000000000000005da644d297ffffffffffffff59deef3c0 <|
  consChunk 288 0x80000000000000064bfb8ef77ffffffffffffffb7ff292e780000000000000060199690a <|
  consChunk 288 0x7ffffffffffffffbcc5167c67ffffffffffffffaac7067fb7ffffffffffffffacc89ab45 <|
  consChunk 288 0x7ffffffffffffffc6358579b7ffffffffffffffb76de669e7fffffffffffffff342d31d1 <|
  consChunk 288 0x800000000200841f5275a0d38000000001f4cef99f8987c6800000000000000287a2ffb4 <|
  consChunk 288 0x800000000059f314452036b08000000000bd3ca2f7997025800000000164818ed7694a9a <|
  consChunk 288 0x800000000002a854034c12b4800000000011183a1d7cdb17800000000025e4c8e9aa4ef7 <|
  consChunk 288 0x800000000024d634180cdc788000000000211c1d892d409780000000001649e1c9343ad0 <|
  consChunk 288 0x800000000018b19d165d2b6980000000002adf4bb78c712b80000000000a87a3b187a787 <|
  consChunk 288 0x8000000000107b75e36789cc8000000000087a31cc8210ad80000000001bcf01702059b7 <|
  consChunk 288 0x80000000000c58452171e6688000000000092e41cb69650080000000000aa9e0ccc520a9 <|
  consChunk 288 0x800000000004fdf8298dfcfe80000000000913b008fa4cf3800000000004d62397a5c387 <|
  consChunk 288 0x8000000000000000123db5f98000000000021ef00f0ac3b480000000000ed10bc685226d <|
  0x800000000000363f3f40d0c980000000000036e7f60bf2ac80000000000000000145b862

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `141` pass. -/
theorem node0141_first : firstCheck 141 node0141 = true := by
  cega

/-- The fields `13` to `24` of the node `141` pass. -/
theorem node0141_second : fieldsCheck 13 12 141 node0141 = true := by
  cega

/-- The stored value of the node `142`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0142 : ℕ :=
  consChunk 288 0x80000000000000275e587a43800000000000002fbb7a79a87fffffffffffffd0db2d012f <|
  consChunk 288 0x800000000000000b3f292e837fffffffffffffec902689ed7fffffffffffffe34664ea2f <|
  consChunk 288 0x80000000000000029b65416e7fffffffffffffffe7e3e8a87ffffffffffffffc23222dd1 <|
  consChunk 288 0x7ffffffffffffffb352f67d48000000000000008d059676c7ffffffffffffff92f0efa3d <|
  consChunk 288 0x8000000000000008181449f08000000000000005bbab46c37ffffffffffffff582ca22b5 <|
  consChunk 288 0x80000000000000063afd6e3e7ffffffffffffffba4a252dd800000000000000616f124df <|
  consChunk 288 0x7ffffffffffffffbe29a2a057ffffffffffffffae4a9afbf7ffffffffffffffab05d2f64 <|
  consChunk 288 0x7ffffffffffffffc2b51c6f37ffffffffffffffba5ddc1547ffffffffffffffef2d6d5fa <|
  consChunk 288 0x8000000002042ea5ffdc24928000000001f9975669caa63c8000000000000002513ec983 <|
  consChunk 288 0x8000000000583400dbcc9bfa8000000000bbf15be6e2540e8000000001651f314017c813 <|
  consChunk 288 0x800000000002bc679a4d3d0e800000000010e7c4909caa07800000000024ac779f2005bf <|
  consChunk 288 0x800000000025973a2c478cc08000000000223da55edecf028000000000171d4d27679e85 <|
  consChunk 288 0x800000000018a9be8576578380000000002af661823d717480000000000aacaad0254ccd <|
  consChunk 288 0x80000000000ff4c44a5bd36b800000000008a0d8d5eb0ad980000000001b488e624c2f25 <|
  consChunk 288 0x80000000000b9393601463528000000000097eb62a2f872c80000000000a46589cae121c <|
  consChunk 288 0x800000000004a40513a2e6c980000000000963f5d6ceb398800000000004bc72e9046499 <|
  consChunk 288 0x8000000000000000126ab71f800000000001f88d5fd5912980000000000f8e7a5300f500 <|
  0x80000000000036861fa208a8800000000000372f84dcf65180000000000000000147dc11

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `142` pass. -/
theorem node0142_first : firstCheck 142 node0142 = true := by
  cega

/-- The fields `13` to `24` of the node `142` pass. -/
theorem node0142_second : fieldsCheck 13 12 142 node0142 = true := by
  cega

/-- The stored value of the node `143`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0143 : ℕ :=
  consChunk 288 0x80000000000000278f4685eb800000000000003017859b047fffffffffffffd0722340ac <|
  consChunk 288 0x800000000000000aff804a3d7fffffffffffffecb1e1ca6f7fffffffffffffe3424e6fbb <|
  consChunk 288 0x8000000000000002f24a31c07fffffffffffffffc8e690c77ffffffffffffffc72203892 <|
  consChunk 288 0x7ffffffffffffffb18ef38b28000000000000009054a05757ffffffffffffff8e1bd221a <|
  consChunk 288 0x80000000000000081093cf9380000000000000059ca1db617ffffffffffffff56a318c58 <|
  consChunk 288 0x8000000000000006275d58937ffffffffffffffbcb1479d480000000000000062acbb94e <|
  consChunk 288 0x7ffffffffffffffbfaae557c7ffffffffffffffb1f5199927ffffffffffffffa94d19559 <|
  consChunk 288 0x7ffffffffffffffbf3eeb0267ffffffffffffffbd67fc2397ffffffffffffffeb0d55698 <|
  consChunk 288 0x800000000207d89691a0e3898000000001fe66766191c219800000000000000219f70557 <|
  consChunk 288 0x800000000056732e6355f5ca8000000000ba9d5e9ec7e250800000000165b35c7792a9d9 <|
  consChunk 288 0x800000000002d1dbb4b5b6c6800000000010c1b9f9c543308000000000237ae692e2f5c2 <|
  consChunk 288 0x8000000000264db1aecafb8b8000000000235d0b85f1c433800000000017f83f04f73d83 <|
  consChunk 288 0x800000000018a4e4657596cc80000000002afc24b6a59f2280000000000acd61919dc7ac <|
  consChunk 288 0x80000000000f6da0b8e0f125800000000008c41f32402a7a80000000001ab69db879ffee <|
  consChunk 288 0x80000000000ad71e3cfdd1bf800000000009cf1ee86794b0800000000009e083220a3a84 <|
  consChunk 288 0x8000000000044f0cd30805e4800000000009c14629086e3e800000000004a3359cad2fc4 <|
  consChunk 288 0x800000000000000012979a1a800000000001d914e1fa4fb9800000000010502bf6f21414 <|
  0x80000000000036ced607591a8000000000003778e6d2946880000000000000000149fe76

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `143` pass. -/
theorem node0143_first : firstCheck 143 node0143 = true := by
  cega

/-- The fields `13` to `24` of the node `143` pass. -/
theorem node0143_second : fieldsCheck 13 12 143 node0143 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
