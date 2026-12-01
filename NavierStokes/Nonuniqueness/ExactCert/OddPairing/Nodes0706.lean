/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0694
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5648` to `5655` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5648` to `5655`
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

* `node5648` to `node5655`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5648_first`, `_second` to `node5655_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5648`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5648 : ℕ :=
  consChunk 288 0x80000000000000000a527631800000000000000021441da87fffffffffffffff93e4a17a <|
  consChunk 288 0x800000000000000005f24c257ffffffffffffffff6579d287ffffffffffffffff5497074 <|
  consChunk 288 0x7ffffffffffffffffcadce5c800000000000000004c27f707ffffffffffffffffb004dc1 <|
  consChunk 288 0x800000000000000001d4e4267ffffffffffffffffe47c865800000000000000003c7f728 <|
  consChunk 288 0x7ffffffffffffffffe98ae557ffffffffffffffffea3660b800000000000000001d2ba7a <|
  consChunk 288 0x7fffffffffffffffff8d4f03800000000000000001a6bda080000000000000000006af38 <|
  consChunk 288 0x7fffffffffffffffffba4825800000000000000000fb6b107fffffffffffffffff3a9c46 <|
  consChunk 288 0x7fffffffffffffffff51510c7fffffffffffffffffd270ff7ffffffffffffffffef3b64b <|
  consChunk 288 0x800000000000c86bacef1616800000000024c0e1f90a823d7ffffffffffffffffff18946 <|
  consChunk 288 0x800000000000017320dd10ff80000000000003d1a999c2368000000000000b5a297b58c3 <|
  consChunk 288 0x800000000000033bedff9ae88000000000000002ab30f49a800000000000007e259991fc <|
  consChunk 288 0x80000000000000107ba3d9158000000000000017217f04008000000000000050ef2c56ae <|
  consChunk 288 0x80000000000000001150ebd78000000000000001b5d883f38000000000000001849c6922 <|
  consChunk 288 0x800000000000000068dbc3b0800000000000000096a2e0ae800000000000000152cc3f57 <|
  consChunk 288 0x800000000000000002f32a9a80000000000000022d18c0f98000000000000000134bbd60 <|
  consChunk 288 0x8000000000000000905fcad58000000000000000312f2eaa8000000000000002798cc2dd <|
  consChunk 288 0x8000000000000000047ce38680000000000000005e9f1b4d8000000000000000be5a1d8a <|
  0x800000000000618635cd85da80000000000013238472481d80000000000000000e1efb2e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5648` pass. -/
theorem node5648_first : firstCheck 5648 node5648 = true := by
  cega

/-- The fields `13` to `24` of the node `5648` pass. -/
theorem node5648_second : fieldsCheck 13 12 5648 node5648 = true := by
  cega

/-- The stored value of the node `5649`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5649 : ℕ :=
  consChunk 288 0x80000000000000000a4d51aa800000000000000020d621347fffffffffffffff95a25117 <|
  consChunk 288 0x800000000000000005f824c97ffffffffffffffff660af707ffffffffffffffff554d666 <|
  consChunk 288 0x7ffffffffffffffffca18ae6800000000000000004b7489d7ffffffffffffffffaf9ce93 <|
  consChunk 288 0x800000000000000001d8ca4d7ffffffffffffffffe3c1014800000000000000003cefe29 <|
  consChunk 288 0x7ffffffffffffffffe90ccca7ffffffffffffffffeaa4042800000000000000001db2cd6 <|
  consChunk 288 0x7fffffffffffffffff848f6c800000000000000001a70ba38000000000000000000009ed <|
  consChunk 288 0x7fffffffffffffffffc1484180000000000000000100b9ea7fffffffffffffffff3eab46 <|
  consChunk 288 0x7fffffffffffffffff51e96f7fffffffffffffffffd911b37ffffffffffffffffef3337e <|
  consChunk 288 0x800000000000c70251a0124e800000000024805ab704afe77fffffffffffffffffed072b <|
  consChunk 288 0x8000000000000171003fbea180000000000003ca6b1fbda68000000000000b47c760c4f5 <|
  consChunk 288 0x80000000000003365e3b9b5e8000000000000002b46cb8b1800000000000007d35a2789d <|
  consChunk 288 0x80000000000000105e63621580000000000000170c2bca0c8000000000000050586a69c2 <|
  consChunk 288 0x800000000000000011331f778000000000000001b9043eed80000000000000018552ba15 <|
  consChunk 288 0x80000000000000006a2767338000000000000000960446c4800000000000000152b9e0e6 <|
  consChunk 288 0x800000000000000004b0f09d800000000000000228f163f2800000000000000014ea2b27 <|
  consChunk 288 0x80000000000000008fc1f8458000000000000000320073518000000000000002757c3eaf <|
  consChunk 288 0x80000000000000000468736780000000000000005e47680e8000000000000000bd3b4170 <|
  0x80000000000061565cb8f8ab800000000000131004127ff980000000000000000e0d096f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5649` pass. -/
theorem node5649_first : firstCheck 5649 node5649 = true := by
  cega

/-- The fields `13` to `24` of the node `5649` pass. -/
theorem node5649_second : fieldsCheck 13 12 5649 node5649 = true := by
  cega

/-- The stored value of the node `5650`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5650 : ℕ :=
  consChunk 288 0x80000000000000000a3edc7f8000000000000000206069217fffffffffffffff9762059e <|
  consChunk 288 0x800000000000000005f6769f7ffffffffffffffff67176d87ffffffffffffffff5687b94 <|
  consChunk 288 0x7ffffffffffffffffc9baef6800000000000000004a9ec417ffffffffffffffffafa01f1 <|
  consChunk 288 0x800000000000000001d9d8207ffffffffffffffffe34f3f7800000000000000003d071be <|
  consChunk 288 0x7ffffffffffffffffe8c450d7ffffffffffffffffeb0d7b5800000000000000001dfb6a3 <|
  consChunk 288 0x7fffffffffffffffff7e64cc800000000000000001a594207ffffffffffffffffffafe37 <|
  consChunk 288 0x7fffffffffffffffffc6da6680000000000000000103bf217fffffffffffffffff4288df <|
  consChunk 288 0x7fffffffffffffffff530ed67fffffffffffffffffde451e7ffffffffffffffffef3e373 <|
  consChunk 288 0x800000000000c59a6faeb528800000000024403b6370ec8d7fffffffffffffffffe9ac26 <|
  consChunk 288 0x800000000000016ef3076e3180000000000003c31e8343268000000000000b35aeb07aa6 <|
  consChunk 288 0x8000000000000330df84797b8000000000000002bf20a148800000000000007c40c46865 <|
  consChunk 288 0x800000000000001041757cb58000000000000016fca71820800000000000004fbfc90965 <|
  consChunk 288 0x8000000000000000110714e38000000000000001be45831a800000000000000187482a74 <|
  consChunk 288 0x80000000000000006b9fd0e0800000000000000095aa3ad6800000000000000153529d5e <|
  consChunk 288 0x800000000000000006eae607800000000000000224c3bf5180000000000000001772f283 <|
  consChunk 288 0x80000000000000008f9748d0800000000000000032c70a1280000000000000027189b324 <|
  consChunk 288 0x80000000000000000454569880000000000000005e37e5a78000000000000000bbece93c <|
  0x80000000000061265b57c75c80000000000012fc7f3e242380000000000000000dfb3827

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5650` pass. -/
theorem node5650_first : firstCheck 5650 node5650 = true := by
  cega

/-- The fields `13` to `24` of the node `5650` pass. -/
theorem node5650_second : fieldsCheck 13 12 5650 node5650 = true := by
  cega

/-- The stored value of the node `5651`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5651 : ℕ :=
  consChunk 288 0x80000000000000000a20723280000000000000001fdc21917fffffffffffffff992a2d31 <|
  consChunk 288 0x800000000000000005e7feb87ffffffffffffffff68f82de7ffffffffffffffff58a607e <|
  consChunk 288 0x7ffffffffffffffffca09a9f80000000000000000498c22c7ffffffffffffffffb059305 <|
  consChunk 288 0x800000000000000001d61ad57ffffffffffffffffe359228800000000000000003c87398 <|
  consChunk 288 0x7ffffffffffffffffe8d5dc47ffffffffffffffffeb71249800000000000000001ddabe3 <|
  consChunk 288 0x7fffffffffffffffff7c8749800000000000000001a117677ffffffffffffffffff895a2 <|
  consChunk 288 0x7fffffffffffffffffca140680000000000000000102eb657fffffffffffffffff461f61 <|
  consChunk 288 0x7fffffffffffffffff55288d7fffffffffffffffffe11ead7ffffffffffffffffef69e53 <|
  consChunk 288 0x800000000000c43441142608800000000024007d1ed754447fffffffffffffffffe83a9b <|
  consChunk 288 0x800000000000016cd634085280000000000003bbb1d11ac28000000000000b239a7481f8 <|
  consChunk 288 0x800000000000032b6c49c7728000000000000002ba47ac45800000000000007b346c52d4 <|
  consChunk 288 0x80000000000000101e996b398000000000000016e6277de1800000000000004f195b147a <|
  consChunk 288 0x800000000000000010bbb1458000000000000001c016b33c8000000000000001877d0c75 <|
  consChunk 288 0x80000000000000006bd92eb9800000000000000094f1289c800000000000000150eb5746 <|
  consChunk 288 0x800000000000000007ca44e680000000000000022077026c800000000000000018d23e77 <|
  consChunk 288 0x80000000000000008f4a3b84800000000000000032c6869080000000000000026d454116 <|
  consChunk 288 0x800000000000000004408be680000000000000005e0b0e4a8000000000000000ba2fb130 <|
  0x80000000000060f63e1114e580000000000012e8fae63bf680000000000000000de97d6f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5651` pass. -/
theorem node5651_first : firstCheck 5651 node5651 = true := by
  cega

/-- The fields `13` to `24` of the node `5651` pass. -/
theorem node5651_second : fieldsCheck 13 12 5651 node5651 = true := by
  cega

/-- The stored value of the node `5652`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5652 : ℕ :=
  consChunk 288 0x800000000000000009ef295080000000000000001f4642f47fffffffffffffff9afda87e <|
  consChunk 288 0x800000000000000005ca6e9d7ffffffffffffffff6bd442f7ffffffffffffffff5bd29b4 <|
  consChunk 288 0x7ffffffffffffffffcb23737800000000000000004830f1f7ffffffffffffffffb1e8de0 <|
  consChunk 288 0x800000000000000001ccb9737ffffffffffffffffe3f475b800000000000000003b5517b <|
  consChunk 288 0x7ffffffffffffffffe9515c17ffffffffffffffffebce513800000000000000001d3e0ba <|
  consChunk 288 0x7fffffffffffffffff7fb6ff80000000000000000199096f7ffffffffffffffffff942e6 <|
  consChunk 288 0x7fffffffffffffffffca8fbb800000000000000000fd8fa87fffffffffffffffff4965d3 <|
  consChunk 288 0x7fffffffffffffffff58646c7fffffffffffffffffe1379d7ffffffffffffffffefbc30d <|
  consChunk 288 0x800000000000c2d030780ca2800000000023c117db1170507fffffffffffffffffe90740 <|
  consChunk 288 0x800000000000016a99fb1b9480000000000003b42f91170e8000000000000b116456f347 <|
  consChunk 288 0x8000000000000325ff475e578000000000000002a110cc28800000000000007a0fb882cd <|
  consChunk 288 0x800000000000000ff406489e8000000000000016c299b859800000000000004e63784e2b <|
  consChunk 288 0x8000000000000000105b95158000000000000001bbe5748d8000000000000001848487b8 <|
  consChunk 288 0x80000000000000006a70f03280000000000000009377028b80000000000000014a2ad2cd <|
  consChunk 288 0x8000000000000000068fe74480000000000000021c179092800000000000000017ebe1e6 <|
  consChunk 288 0x80000000000000008e6fab66800000000000000031e5bd7b800000000000000268709d4c <|
  consChunk 288 0x8000000000000000042d122680000000000000005d792cd18000000000000000b81b13b1 <|
  0x80000000000060c62915b3fd80000000000012d584fd50ff80000000000000000dd7cd74

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5652` pass. -/
theorem node5652_first : firstCheck 5652 node5652 = true := by
  cega

/-- The fields `13` to `24` of the node `5652` pass. -/
theorem node5652_second : fieldsCheck 13 12 5652 node5652 = true := by
  cega

/-- The stored value of the node `5653`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5653 : ℕ :=
  consChunk 288 0x800000000000000009ac637080000000000000001ea026d57fffffffffffffff9cdb40f6 <|
  consChunk 288 0x8000000000000000059ede747ffffffffffffffff6f994097ffffffffffffffff5ff9d26 <|
  consChunk 288 0x7ffffffffffffffffccf98bb8000000000000000046928eb7ffffffffffffffffb43fa26 <|
  consChunk 288 0x800000000000000001be1eba7ffffffffffffffffe516b6380000000000000000397d93c <|
  consChunk 288 0x7ffffffffffffffffea2f2b17ffffffffffffffffec25684800000000000000001c2e37c <|
  consChunk 288 0x7fffffffffffffffff8796d38000000000000000018dace17ffffffffffffffffffccbbf <|
  consChunk 288 0x7fffffffffffffffffc880e0800000000000000000f3ff057fffffffffffffffff4c61b9 <|
  consChunk 288 0x7fffffffffffffffff5cadf67fffffffffffffffffdec2e17fffffffffffffffff0324f9 <|
  consChunk 288 0x800000000000c16ec61550248000000000238203fa7e47127fffffffffffffffffebe8ba <|
  consChunk 288 0x8000000000000168491ee18180000000000003acc0a210538000000000000aff10b2b4d0 <|
  consChunk 288 0x80000000000003209512d42d80000000000000027f6a68688000000000000078e7be72af <|
  consChunk 288 0x800000000000000fc6abcab1800000000000001696ad23c7800000000000004daa74897f <|
  consChunk 288 0x80000000000000001003e6788000000000000001b407fdc680000000000000017f9336ad <|
  consChunk 288 0x800000000000000068568a758000000000000000917695d5800000000000000141536019 <|
  consChunk 288 0x800000000000000004338071800000000000000217ca30c8800000000000000015810940 <|
  consChunk 288 0x80000000000000008d15aaea800000000000000030c03fe9800000000000000263449470 <|
  consChunk 288 0x80000000000000000419e82f80000000000000005c8d5c5b8000000000000000b60e4060 <|
  0x80000000000060967f18919380000000000012c242faa5dd80000000000000000dc60ca9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5653` pass. -/
theorem node5653_first : firstCheck 5653 node5653 = true := by
  cega

/-- The fields `13` to `24` of the node `5653` pass. -/
theorem node5653_second : fieldsCheck 13 12 5653 node5653 = true := by
  cega

/-- The stored value of the node `5654`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5654 : ℕ :=
  consChunk 288 0x8000000000000000095d6c8380000000000000001def27217fffffffffffffff9ebe044d <|
  consChunk 288 0x8000000000000000056980837ffffffffffffffff74004f97ffffffffffffffff64cf863 <|
  consChunk 288 0x7ffffffffffffffffcf53e028000000000000000044c5ebb7ffffffffffffffffb721edf <|
  consChunk 288 0x800000000000000001abdc2a7ffffffffffffffffe697ef4800000000000000003732093 <|
  consChunk 288 0x7ffffffffffffffffeb522697ffffffffffffffffec77cc7800000000000000001acd5dd <|
  consChunk 288 0x7fffffffffffffffff92c5b38000000000000000018000e980000000000000000002589b <|
  consChunk 288 0x7fffffffffffffffffc4a5bf800000000000000000e778147fffffffffffffffff4f25a5 <|
  consChunk 288 0x7fffffffffffffffff61b4027fffffffffffffffffda7f5e7fffffffffffffffff0c1811 <|
  consChunk 288 0x800000000000c01073d7c67a800000000023433bbc1d58657ffffffffffffffffff042d0 <|
  consChunk 288 0x8000000000000165fac1dd6680000000000003a59469a8e48000000000000aecb873e24a <|
  consChunk 288 0x800000000000031b2bfdb5e1800000000000000268c50aa88000000000000077d998080b <|
  consChunk 288 0x800000000000000f9edce6f880000000000000166d0a82f8800000000000004d00b4b9b0 <|
  consChunk 288 0x80000000000000000fcbcf708000000000000001ada99fe880000000000000017b62a045 <|
  consChunk 288 0x800000000000000066ff25ae80000000000000008fa1fed380000000000000013a92989b <|
  consChunk 288 0x8000000000000000029a02e9800000000000000213aad94c8000000000000000138ccaa9 <|
  consChunk 288 0x80000000000000008badd34380000000000000003023eb2b80000000000000025e54e287 <|
  consChunk 288 0x800000000000000004070cdd80000000000000005b9695c18000000000000000b466924f <|
  0x80000000000060670c9012ba80000000000012af2162835c80000000000000000db4495b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5654` pass. -/
theorem node5654_first : firstCheck 5654 node5654 = true := by
  cega

/-- The fields `13` to `24` of the node `5654` pass. -/
theorem node5654_second : fieldsCheck 13 12 5654 node5654 = true := by
  cega

/-- The stored value of the node `5655`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5655 : ℕ :=
  consChunk 288 0x8000000000000000090a42b680000000000000001d3b61377fffffffffffffffa09e6d56 <|
  consChunk 288 0x80000000000000000530aa017ffffffffffffffff789e7d47ffffffffffffffff69e0940 <|
  consChunk 288 0x7ffffffffffffffffd1ddf0f8000000000000000042eabc77ffffffffffffffffba35db5 <|
  consChunk 288 0x800000000000000001984db07ffffffffffffffffe83be948000000000000000034bcf6c <|
  consChunk 288 0x7ffffffffffffffffec8e6107ffffffffffffffffecc78bd80000000000000000194ef72 <|
  consChunk 288 0x7fffffffffffffffff9f2fbc80000000000000000171867480000000000000000008a61e <|
  consChunk 288 0x7fffffffffffffffffc01be2800000000000000000d9dbac7fffffffffffffffff51cd00 <|
  consChunk 288 0x7fffffffffffffffff66fb6b7fffffffffffffffffd58c177fffffffffffffffff15988a <|
  consChunk 288 0x800000000000beb55eafe43f80000000002304bc393ad1747ffffffffffffffffff52a50 <|
  consChunk 288 0x8000000000000163bb74fb93800000000000039ec0e543758000000000000ada66c16ff6 <|
  consChunk 288 0x8000000000000315c2ff078180000000000000026887c1f58000000000000076f4fc9fdb <|
  consChunk 288 0x800000000000000f81fc138780000000000000164cd6102f800000000000004c712f9a4a <|
  consChunk 288 0x80000000000000000fb0eb088000000000000001ac6be832800000000000000179d9fbc8 <|
  consChunk 288 0x8000000000000000672da9b480000000000000008e98fb44800000000000000138b1d6f0 <|
  consChunk 288 0x8000000000000000030896b480000000000000020fb2f7d08000000000000000139f1751 <|
  consChunk 288 0x80000000000000008aa70a25800000000000000030663c2680000000000000025a25c8ba <|
  consChunk 288 0x800000000000000003f47f1080000000000000005ae254118000000000000000b3371121 <|
  0x800000000000603793b6dc7b800000000000129c08f5dc8180000000000000000da29493

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5655` pass. -/
theorem node5655_first : firstCheck 5655 node5655 = true := by
  cega

/-- The fields `13` to `24` of the node `5655` pass. -/
theorem node5655_second : fieldsCheck 13 12 5655 node5655 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
