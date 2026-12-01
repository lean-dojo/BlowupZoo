/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0125
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1096` to `1103` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1096` to `1103`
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

* `node1096` to `node1103`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1096_first`, `_second` to `node1103_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1096`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1096 : ℕ :=
  consChunk 288 0x80000000000001bfb594e96b80000000000006d683da40f97ffffffffffff88a6fad8f62 <|
  consChunk 288 0x80000000000000d4880d19c97ffffffffffffe3284afea327ffffffffffffe3f0809ea2c <|
  consChunk 288 0x7fffffffffffff8c9b310dcd8000000000000059be6dca637ffffffffffffed172b8d51e <|
  consChunk 288 0x8000000000000052a413d1637fffffffffffffed7a3dde3080000000000000d72ad17e29 <|
  consChunk 288 0x8000000000000004d808a6587fffffffffffffbdf7eb187c800000000000008ca8d7f901 <|
  consChunk 288 0x7fffffffffffffc2d232de00800000000000006648a32a8c800000000000000087082ce4 <|
  consChunk 288 0x8000000000000009c06738067ffffffffffffff59813b8d07fffffffffffffd2dbd64d1a <|
  consChunk 288 0x7fffffffffffffffcb6d8db67ffffffffffffff8443985d27fffffffffffffaed753bd9f <|
  consChunk 288 0x800000000004ab04041a43658000000000083986e3e0a0d180000000000000108b8150f4 <|
  consChunk 288 0x800000000001148efaed018e8000000000014e43d174ff34800000000001e1627cc0d389 <|
  consChunk 288 0x8000000000010acc4019d73580000000000147f887087333800000000000f0b081008d7d <|
  consChunk 288 0x800000000000c8d28d89bb24800000000000a9340dfa2877800000000000717a335fb0f8 <|
  consChunk 288 0x800000000000030fe025c46f80000000000104a832a3c0838000000000004fd034b9b1ca <|
  consChunk 288 0x8000000000002ec73c04b5798000000000001659cfd52d6f800000000000fc94f764f016 <|
  consChunk 288 0x800000000000b99ab4bb6a7580000000000006cd2cb6bfb5800000000000961f2f5ec586 <|
  consChunk 288 0x800000000000171eb32c4d848000000000005401ace6194b800000000000193d4ba50aae <|
  consChunk 288 0x80000000000000c5837bb2678000000000004a91e067993e80000000000043da24032dbd <|
  0x8000000000005a31e4975c57800000000000583813783c0380000000000000019067c527

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1096` pass. -/
theorem node1096_first : firstCheck 1096 node1096 = true := by
  cega

/-- The fields `13` to `24` of the node `1096` pass. -/
theorem node1096_second : fieldsCheck 13 12 1096 node1096 = true := by
  cega

/-- The stored value of the node `1097`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1097 : ℕ :=
  consChunk 288 0x80000000000001b36b0e53b680000000000006a7c7baa83a7ffffffffffff8be1ae3e9d3 <|
  consChunk 288 0x80000000000000cef8ff76bf7ffffffffffffe3f18fe22637ffffffffffffe4adc22fd3f <|
  consChunk 288 0x7fffffffffffff8fa791324680000000000000576a1e54047ffffffffffffed9b0f83578 <|
  consChunk 288 0x8000000000000050bf24f2cc7fffffffffffffee201c30f980000000000000d1672a24a9 <|
  consChunk 288 0x8000000000000004dea117697fffffffffffffbfabf383d48000000000000088d40252b7 <|
  consChunk 288 0x7fffffffffffffc4895dcca38000000000000063bf73b16480000000000000004887c1f4 <|
  consChunk 288 0x8000000000000009b53f85d87ffffffffffffff5b8f325e17fffffffffffffd40e373893 <|
  consChunk 288 0x7ffffffffffffffff1f5739a7ffffffffffffff85342e0d97fffffffffffffb0dcf19fa8 <|
  consChunk 288 0x800000000004847aceac4ffe800000000007f6cc298a4d26800000000000001027b64bd8 <|
  consChunk 288 0x8000000000010b60454dba98800000000001433793deef0f800000000001d12d327c3a48 <|
  consChunk 288 0x800000000001027c31ef83608000000000013dc4969bb29a800000000000e917fa871e14 <|
  consChunk 288 0x800000000000c426a40f1b96800000000000a4790e8c50c98000000000006e22fb37cbe3 <|
  consChunk 288 0x80000000000002f848dd68b7800000000000fc86ee4da0778000000000004c62eb36be94 <|
  consChunk 288 0x8000000000002e1b9f57219f800000000000153d27105492800000000000f6b7782fc451 <|
  consChunk 288 0x800000000000b5528b3553fd80000000000006a1f0ff68a78000000000009125d0b29b31 <|
  consChunk 288 0x80000000000015c9692d338b80000000000052426fd5ec6e80000000000018c9f7290015 <|
  consChunk 288 0x80000000000000c032ff9f3c80000000000047a401a2a83d80000000000042709aebb17c <|
  0x800000000000596b40eee0e680000000000056d366106555800000000000000190899913

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1097` pass. -/
theorem node1097_first : firstCheck 1097 node1097 = true := by
  cega

/-- The fields `13` to `24` of the node `1097` pass. -/
theorem node1097_second : fieldsCheck 13 12 1097 node1097 = true := by
  cega

/-- The stored value of the node `1098`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1098 : ℕ :=
  consChunk 288 0x80000000000001a781b7e3f5800000000000067a82a6133c7ffffffffffff8f02fd844cc <|
  consChunk 288 0x80000000000000c9979deea97ffffffffffffe4b49ac9de67ffffffffffffe565100ab7d <|
  consChunk 288 0x7fffffffffffff929a03306c800000000000005529ba3cdb7ffffffffffffee1aef0b276 <|
  consChunk 288 0x800000000000004ee5d6f15e7fffffffffffffeebc86196c80000000000000cbcf565854 <|
  consChunk 288 0x8000000000000004e0bb33b67fffffffffffffc1535c0c7c80000000000000851c1bbe64 <|
  consChunk 288 0x7fffffffffffffc633c370708000000000000061475ed2e180000000000000000df93994 <|
  consChunk 288 0x8000000000000009a7b3401e7ffffffffffffff5dc9447167fffffffffffffd537965b57 <|
  consChunk 288 0x8000000000000000145bd8907ffffffffffffff863409ea67fffffffffffffb2d58578c0 <|
  consChunk 288 0x8000000000045f15c1dc4305800000000007b5ea1b4a9cda800000000000000fc5e84740 <|
  consChunk 288 0x800000000001027a96d9c85d8000000000013886294a9443800000000001c17a1b126111 <|
  consChunk 288 0x800000000000fa688479b31580000000000133da5f26fc58800000000000e1ba700231f5 <|
  consChunk 288 0x800000000000bf8b49c073388000000000009fd8b45ed9ec8000000000006ae288ad808a <|
  consChunk 288 0x80000000000002e19106f04e800000000000f4a0058df6e68000000000004919daf867a5 <|
  consChunk 288 0x8000000000002d6d5285e8d7800000000000142ed64660a9800000000000f0eff9ec86e7 <|
  consChunk 288 0x800000000000b117f604794a8000000000000677548b230e8000000000008c522debfab7 <|
  consChunk 288 0x800000000000148726a20e5f8000000000005085573025cb8000000000001858522fd64a <|
  consChunk 288 0x80000000000000bb0cca310b80000000000044d3ad0cbec48000000000004108888b4d67 <|
  0x80000000000058a5fae2184d8000000000005575b9f3ed15800000000000000190acbed7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1098` pass. -/
theorem node1098_first : firstCheck 1098 node1098 = true := by
  cega

/-- The fields `13` to `24` of the node `1098` pass. -/
theorem node1098_second : fieldsCheck 13 12 1098 node1098 = true := by
  cega

/-- The stored value of the node `1099`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1099 : ℕ :=
  consChunk 288 0x800000000000019bf49d1bfa800000000000064ea5d5ffa57ffffffffffff920be54f177 <|
  consChunk 288 0x80000000000000c4611a32dd7ffffffffffffe571b80d8447ffffffffffffe616b4d0ff0 <|
  consChunk 288 0x7fffffffffffff95747ad51c8000000000000052fc1f9dfd7ffffffffffffee96fe10c8c <|
  consChunk 288 0x800000000000004d176974837fffffffffffffef50aa8fd280000000000000c66107ec0f <|
  consChunk 288 0x8000000000000004df24a4b47fffffffffffffc2ee8a1a3d80000000000000817f9d7287 <|
  consChunk 288 0x7fffffffffffffc7d22b1ac2800000000000005edf9716617fffffffffffffffd7694e7a <|
  consChunk 288 0x800000000000000997ba33297ffffffffffffff6026839b67fffffffffffffd658392dbc <|
  consChunk 288 0x800000000000000032f2c3be7ffffffffffffff873e8f39c7fffffffffffffb4c19e47d4 <|
  consChunk 288 0x8000000000043abb98d4283a80000000000776e33f4a19d6800000000000000f6633d6d7 <|
  consChunk 288 0x800000000000f9e0fce6f64b8000000000012e2522410380800000000001b24d4dac5d31 <|
  consChunk 288 0x800000000000f28e1f94a8dc8000000000012a3cdaf23dc9800000000000da90d0341bf3 <|
  consChunk 288 0x800000000000bafdba796b828000000000009b55b0f4e63b80000000000067b5616bd860 <|
  consChunk 288 0x80000000000002cbaa24a2b5800000000000ecf41e3cd5cf80000000000045f3b57c2577 <|
  consChunk 288 0x8000000000002cbd1c83b7de800000000000132e2cb7632c800000000000eb3c4942f2ec <|
  consChunk 288 0x800000000000acea05f175ac800000000000064d53c836a580000000000087a4154f1d90 <|
  consChunk 288 0x8000000000001356d60844a38000000000004ecb16d80a9c80000000000017e877aea836 <|
  consChunk 288 0x80000000000000b60f5b85a9800000000000421f85fb87148000000000003fa20ef7f641 <|
  0x80000000000057e20499866a800000000000541edc88d7aa800000000000000190d157e1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1099` pass. -/
theorem node1099_first : firstCheck 1099 node1099 = true := by
  cega

/-- The fields `13` to `24` of the node `1099` pass. -/
theorem node1099_second : fieldsCheck 13 12 1099 node1099 = true := by
  cega

/-- The stored value of the node `1100`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1100 : ℕ :=
  consChunk 288 0x8000000000000190bf3eb5c680000000000006242342e8d67ffffffffffff94fd5390659 <|
  consChunk 288 0x80000000000000bf52f01e817ffffffffffffe6292ddd4a77ffffffffffffe6c2f56c4f1 <|
  consChunk 288 0x7fffffffffffff9838adacb28000000000000050e043acaf7ffffffffffffef0f6c1a68f <|
  consChunk 288 0x800000000000004b53370c5f7fffffffffffffefdd8df7c880000000000000c11a244712 <|
  consChunk 288 0x8000000000000004da8e93e67fffffffffffffc47ddfbd9c800000000000007dfd235926 <|
  consChunk 288 0x7fffffffffffffc965457704800000000000005c8762aac47fffffffffffffffa4d93cd1 <|
  consChunk 288 0x8000000000000009855581c87ffffffffffffff629f16bdf7fffffffffffffd77062c0b3 <|
  consChunk 288 0x80000000000000004e06a0947ffffffffffffff884fe710f7fffffffffffffb6a1bcf70a <|
  consChunk 288 0x800000000004175849b7718880000000000739b69fe47de8800000000000000f08af468e <|
  consChunk 288 0x800000000000f1951dc0cbee800000000001240c2cf2e783800000000001a3a8c6235aea <|
  consChunk 288 0x800000000000eaea5f5ead4780000000000120edbdb8754d800000000000d39560d0e276 <|
  consChunk 288 0x800000000000b67bd526bcc080000000000096f1eb3a6cf68000000000006498b680dbe6 <|
  consChunk 288 0x80000000000002b685d75958800000000000e5835bfc6b2380000000000042ef2d29b43c <|
  consChunk 288 0x8000000000002c0ba11451bb800000000000123a80d0748e800000000000e59aaf9ee3a3 <|
  consChunk 288 0x800000000000a8c80af539448000000000000623ed0e5afb800000000000831b2ad62d65 <|
  consChunk 288 0x8000000000001237712d4ef88000000000004d144601e103800000000000177a7c6d00e0 <|
  consChunk 288 0x80000000000000b1394314fb8000000000003f8643cf92f68000000000003e3d56e6d9fe <|
  0x800000000000571f2b0f8e4680000000000052ce917961f1800000000000000190f7bd2d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1100` pass. -/
theorem node1100_first : firstCheck 1100 node1100 = true := by
  cega

/-- The fields `13` to `24` of the node `1100` pass. -/
theorem node1100_second : fieldsCheck 13 12 1100 node1100 = true := by
  cega

/-- The stored value of the node `1101`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1101 : ℕ :=
  consChunk 288 0x8000000000000185ddd1c30a80000000000005faeddf8beb7ffffffffffff97d824148ac <|
  consChunk 288 0x80000000000000ba6b1706bf7ffffffffffffe6db38f1b4d7ffffffffffffe76a0d953de <|
  consChunk 288 0x7fffffffffffff9ae7e988f3800000000000004ed543758b7ffffffffffffef846183fd2 <|
  consChunk 288 0x800000000000004998c7508a7ffffffffffffff063eba2e280000000000000bbf8e8f677 <|
  consChunk 288 0x8000000000000004d37777d57fffffffffffffc601bd142e800000000000007a938529c0 <|
  consChunk 288 0x7fffffffffffffcaed9c836b800000000000005a3e277faf7fffffffffffffff76349c91 <|
  consChunk 288 0x80000000000000097098bc9f7ffffffffffffff652d287d47fffffffffffffd880551ead <|
  consChunk 288 0x800000000000000065db1bdd7ffffffffffffff89658b6427fffffffffffffb8764bddce <|
  consChunk 288 0x800000000003f4df2cdf871c800000000006fe5d434c2b9a800000000000000ead6380a9 <|
  consChunk 288 0x800000000000e9966d3079ba8000000000011a3621ef8c8f800000000001958b268511a3 <|
  consChunk 288 0x800000000000e37b458c0a1d80000000000117ecb1ddb927800000000000ccc489e2edde <|
  consChunk 288 0x800000000000b204919b301980000000000092ae048c5698800000000000618adc92ff06 <|
  consChunk 288 0x80000000000002a21673891f800000000000de4d041f0133800000000000400ae7e24c7f <|
  consChunk 288 0x8000000000002b594aef57b480000000000011532c42f30d800000000000e00a4d47e3e6 <|
  consChunk 288 0x800000000000a4b1c654270280000000000005fb211c0bc48000000000007eb6c26457ca <|
  consChunk 288 0x800000000000112802891b398000000000004b615049cd39800000000000170e626d9a45 <|
  consChunk 288 0x80000000000000ac891f01cf8000000000003d06ba23bda68000000000003cda977c375f <|
  0x800000000000565d6913cc288000000000005184b22dcef98000000000000001911fe876

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1101` pass. -/
theorem node1101_first : firstCheck 1101 node1101 = true := by
  cega

/-- The fields `13` to `24` of the node `1101` pass. -/
theorem node1101_second : fieldsCheck 13 12 1101 node1101 = true := by
  cega

/-- The stored value of the node `1102`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1102 : ℕ :=
  consChunk 288 0x800000000000017b4d5ec5aa80000000000005d2f9ba46e67ffffffffffff9a9d1f1bdc6 <|
  consChunk 288 0x80000000000000b5a81ba82f7ffffffffffffe7880ad4c0d7ffffffffffffe80c2de8566 <|
  consChunk 288 0x7fffffffffffff9d82ff886f800000000000004cda6d92f27ffffffffffffeff5fe0158c <|
  consChunk 288 0x8000000000000047e7d7b1857ffffffffffffff0e42613e780000000000000b6fbfffd2e <|
  consChunk 288 0x8000000000000004ca1f1deb7fffffffffffffc77a813bfd800000000000007741e45984 <|
  consChunk 288 0x7fffffffffffffcc6b8b434f8000000000000058037163227fffffffffffffff4b4c73e3 <|
  consChunk 288 0x800000000000000959ae698f7ffffffffffffff67cd70c397fffffffffffffd988524ca8 <|
  consChunk 288 0x80000000000000007aa930777ffffffffffffff8a7e8c0757fffffffffffffba3f9a9d39 <|
  consChunk 288 0x800000000003d34b849b5b9b800000000006c4c916d0ee32800000000000000e5447dcf9 <|
  consChunk 288 0x800000000000e1e1e451e83a80000000000110a15c30425b80000000000187ef3effd005 <|
  consChunk 288 0x800000000000dc3f8833edaf8000000000010f3710f06172800000000000c61d27e52c45 <|
  consChunk 288 0x800000000000ad98364edc8b8000000000008e892943e3b38000000000005e8b832f693c <|
  consChunk 288 0x800000000000028e4f869ce4800000000000d74f58032d768000000000003d457936c7e1 <|
  consChunk 288 0x8000000000002aa6423d1272800000000000107789fb5c78800000000000da8b41fd0fa2 <|
  consChunk 288 0x800000000000a0a781474d9b80000000000005d2f2eee1368000000000007a75ce60c27b <|
  consChunk 288 0x8000000000001027a6273a5380000000000049b26f6875df80000000000016a41231d05b <|
  consChunk 288 0x80000000000000a7fd9b73498000000000003a9fdcc57e7f8000000000003b7a197b38a8 <|
  0x800000000000559d53d2f30680000000000050414550e64880000000000000019148f67a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1102` pass. -/
theorem node1102_first : firstCheck 1102 node1102 = true := by
  cega

/-- The fields `13` to `24` of the node `1102` pass. -/
theorem node1102_second : fieldsCheck 13 12 1102 node1102 = true := by
  cega

/-- The stored value of the node `1103`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1103 : ℕ :=
  consChunk 288 0x80000000000001710bba594680000000000005ac3bfc6e687ffffffffffff9d4cfa55dbc <|
  consChunk 288 0x80000000000000b1091d55ab7ffffffffffffe82fca20e807ffffffffffffe8a97bf23fa <|
  consChunk 288 0x7fffffffffffffa00a47dfd6800000000000004aef42d1177fffffffffffff06458b6fbf <|
  consChunk 288 0x800000000000004640593e217ffffffffffffff15e49341780000000000000b2227fa00b <|
  consChunk 288 0x8000000000000004be87673c7fffffffffffffc8e88aab9d800000000000007407abf863 <|
  consChunk 288 0x7fffffffffffffcddf3ed7af8000000000000055d6f0e5eb7fffffffffffffff23d872da <|
  consChunk 288 0x800000000000000940d71b5e7ffffffffffffff6a7f3c09f7fffffffffffffda889cbb3e <|
  consChunk 288 0x80000000000000008c9ed8507ffffffffffffff8b9b801d27fffffffffffffbbfddf28d4 <|
  consChunk 288 0x800000000003b29f5a1b10dd8000000000068ce57ff21f7c800000000000000dfd41bef0 <|
  consChunk 288 0x800000000000da72441869cd800000000001074f4eee0b0f8000000000017acc6ed72930 <|
  consChunk 288 0x800000000000d5367bccc6b680000000000106c81dd43ff9800000000000bfa0539c763c <|
  consChunk 288 0x800000000000a93841fba34a8000000000008a81309ae3558000000000005b9b9d685b33 <|
  consChunk 288 0x800000000000027b2642c7bd800000000000d087a9df566f8000000000003a9d6434a50f <|
  consChunk 288 0x80000000000029f2710efe5a8000000000000fa6f5cbff24800000000000d51e9bb9fd24 <|
  consChunk 288 0x8000000000009caa03b82acf80000000000005ab67227b388000000000007656e4bdcc43 <|
  consChunk 288 0x8000000000000f35896bc0238000000000004807aec95a82800000000000163b5a935c83 <|
  consChunk 288 0x80000000000000a39571f6698000000000003850be7725d68000000000003a1c357468f8 <|
  0x80000000000054debf2e897c8000000000004f04240e17d180000000000000019172e21e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1103` pass. -/
theorem node1103_first : firstCheck 1103 node1103 = true := by
  cega

/-- The fields `13` to `24` of the node `1103` pass. -/
theorem node1103_second : fieldsCheck 13 12 1103 node1103 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
