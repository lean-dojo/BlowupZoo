/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0818
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6640` to `6647` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6640` to `6647`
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

* `node6640` to `node6647`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6640_first`, `_second` to `node6647_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6640`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6640 : ℕ :=
  consChunk 288 0x7fffffffffffffdf8eb810c07fffffffffffffc262d44a99800000000000000c9ac3dc55 <|
  consChunk 288 0x7fffffffffffffee1af661848000000000000012b2f8d58b800000000000001bca22eeb6 <|
  consChunk 288 0x800000000000000aba8ccfdd7ffffffffffffffa04a0581c800000000000000ae474a943 <|
  consChunk 288 0x7ffffffffffffffd39bfa539800000000000000678bc47767ffffffffffffff9084fb08a <|
  consChunk 288 0x80000000000000047078731580000000000000030f4d9d5f7ffffffffffffffc413c8372 <|
  consChunk 288 0x80000000000000011f4c94447ffffffffffffffcdfcdaef77fffffffffffffff841591c7 <|
  consChunk 288 0x8000000000000000a8c4ec217ffffffffffffffd601c394b800000000000000237ed53ae <|
  consChunk 288 0x8000000000000001ebc0dd2a80000000000000005215363f800000000000000230828859 <|
  consChunk 288 0x80000000006eea85d1f3a0b08000000000083ea40d38919f7ffffffffffffffff871b72f <|
  consChunk 288 0x80000000000a189f2891a4ca80000000001520d5f24c4fec80000000001c9abe057e08e7 <|
  consChunk 288 0x800000000000f18e160e98aa800000000003828f112299da8000000000088b7d293a9547 <|
  consChunk 288 0x8000000000011a0cab61152b8000000000016c1ea620beb2800000000003162671c9a32b <|
  consChunk 288 0x80000000000042f9169caf158000000000006fc59720971780000000000035e145a016e8 <|
  consChunk 288 0x80000000000048d5254c6d5f80000000000001ddfdb8d32980000000000081398a32a0b8 <|
  consChunk 288 0x8000000000002ccdf1726e7480000000000023b28c97c9688000000000000b5319256fbd <|
  consChunk 288 0x80000000000000cd2b664c4f80000000000024a9c9179cf980000000000002af0200ceeb <|
  consChunk 288 0x8000000000000000c307baf68000000000000014f051e51d80000000000018b9317926fc <|
  0x8000000000009788987b7c7380000000000028f8fdc0b7fb80000000000000002bc03162

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6640` pass. -/
theorem node6640_first : firstCheck 6640 node6640 = true := by
  cega

/-- The fields `13` to `24` of the node `6640` pass. -/
theorem node6640_second : fieldsCheck 13 12 6640 node6640 = true := by
  cega

/-- The stored value of the node `6641`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6641 : ℕ :=
  consChunk 288 0x7fffffffffffffdf203f81827fffffffffffffc18dfcffa9800000000000000cc9da033c <|
  consChunk 288 0x7fffffffffffffeddc9234348000000000000012f2d47108800000000000001c2a7e7437 <|
  consChunk 288 0x800000000000000ae000882c7ffffffffffffff9eee9ea9b800000000000000b0976ec21 <|
  consChunk 288 0x7ffffffffffffffd2f9bb9e580000000000000068f6f7a687ffffffffffffff8f048a944 <|
  consChunk 288 0x8000000000000004805505a2800000000000000319b92ac07ffffffffffffffc3499efe2 <|
  consChunk 288 0x80000000000000012308d91c7ffffffffffffffcd51089ee7fffffffffffffff82bb0620 <|
  consChunk 288 0x8000000000000000ab0048087ffffffffffffffd5698b0e880000000000000023f5f9609 <|
  consChunk 288 0x8000000000000001f281a40d8000000000000000530a15c3800000000000000237e7d618 <|
  consChunk 288 0x80000000007060943712f2f48000000000085e63109909237ffffffffffffffff89178ef <|
  consChunk 288 0x80000000000a3b0e440a8c4e80000000001568a7137f625780000000001cfb8126526900 <|
  consChunk 288 0x800000000000f4e5ea865ab68000000000038ea136d894f4800000000008a8c51d4ffd8c <|
  consChunk 288 0x8000000000011de32be73856800000000001711372af7b5380000000000320d122e91024 <|
  consChunk 288 0x80000000000043d714ca6519800000000000714fd77b435a80000000000036a4876641d8 <|
  consChunk 288 0x80000000000049cfa81c113b80000000000001e3582271818000000000008300f20521cc <|
  consChunk 288 0x8000000000002d6e4066b1d9800000000000242844bdd0a28000000000000b7e41b8dd25 <|
  consChunk 288 0x80000000000000cf30d3560680000000000025278e0bb33980000000000002b72b4cb78b <|
  consChunk 288 0x8000000000000000c5fbeeb6800000000000001559d5e638800000000000190dc17be99b <|
  0x800000000000980a265ad641800000000000293f4f53677880000000000000002bcacb7e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6641` pass. -/
theorem node6641_first : firstCheck 6641 node6641 = true := by
  cega

/-- The fields `13` to `24` of the node `6641` pass. -/
theorem node6641_second : fieldsCheck 13 12 6641 node6641 = true := by
  cega

/-- The stored value of the node `6642`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6642 : ℕ :=
  consChunk 288 0x7fffffffffffffdeb098b75d7fffffffffffffc0b696a547800000000000000cf95f8d6b <|
  consChunk 288 0x7fffffffffffffed9d88117080000000000000133350e20a800000000000001c8bea752c <|
  consChunk 288 0x800000000000000b05cd51a17ffffffffffffff9d8f35e8d800000000000000b2ec8bd61 <|
  consChunk 288 0x7ffffffffffffffd2563cdf08000000000000006a65527487ffffffffffffff8d813479c <|
  consChunk 288 0x80000000000000049055a4e880000000000000032447b5127ffffffffffffffc27e63753 <|
  consChunk 288 0x800000000000000126c1a60e7ffffffffffffffcca3ab1c17fffffffffffffff8154af8f <|
  consChunk 288 0x8000000000000000ad4ad48f7ffffffffffffffd4d008025800000000000000246ea47e9 <|
  consChunk 288 0x8000000000000001f95612e3800000000000000054098eed80000000000000023f5d8e91 <|
  consChunk 288 0x800000000071da9bd2dd8b6f8000000000087e5c3ea86f277ffffffffffffffff8ac5b41 <|
  consChunk 288 0x80000000000a5dbdd128c887800000000015b1175eef9acc80000000001d5d1b3ab587ef <|
  consChunk 288 0x800000000000f845016d39ca8000000000039ac387cfd9c6800000000008c6439a8252db <|
  consChunk 288 0x80000000000121bdadf27d15800000000001760c5f6b99ee8000000000032b8a659f82a3 <|
  consChunk 288 0x80000000000044b7f0795edd80000000000072da9550e5e1800000000000376818134e91 <|
  consChunk 288 0x8000000000004acb991e498f80000000000001e8fe5f557480000000000084ca0ce3cd12 <|
  consChunk 288 0x8000000000002e0efc56b00a800000000000249f8222ed2d8000000000000ba916ad5fe9 <|
  consChunk 288 0x80000000000000d15e86239280000000000025a615bf5a9880000000000002bfab63e29f <|
  consChunk 288 0x8000000000000000c8fbe47a8000000000000015cba0ec7e80000000000019630f3da996 <|
  0x800000000000988c0a5fa70080000000000029860b016e7b80000000000000002bd58404

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6642` pass. -/
theorem node6642_first : firstCheck 6642 node6642 = true := by
  cega

/-- The fields `13` to `24` of the node `6642` pass. -/
theorem node6642_second : fieldsCheck 13 12 6642 node6642 = true := by
  cega

/-- The stored value of the node `6643`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6643 : ℕ :=
  consChunk 288 0x7fffffffffffffde3fed9f187fffffffffffffbfdcc7adea800000000000000d292ad9e0 <|
  consChunk 288 0x7fffffffffffffed5dfa311980000000000000137449caaa800000000000001cee411266 <|
  consChunk 288 0x800000000000000b2bd5eef97ffffffffffffff9c2c71360800000000000000b544aba70 <|
  consChunk 288 0x7ffffffffffffffd1b25005a8000000000000006bd5832567ffffffffffffff8bfc9b8f5 <|
  consChunk 288 0x8000000000000004a06af96780000000000000032efa7ea87ffffffffffffffc1b33b887 <|
  consChunk 288 0x80000000000000012a6aeaf97ffffffffffffffcbf5475e57fffffffffffffff7fdb3009 <|
  consChunk 288 0x8000000000000000afab344c7ffffffffffffffd435e29f180000000000000024e8e661f <|
  consChunk 288 0x8000000000000002003bbd558000000000000000551a3dfd800000000000000246de0b73 <|
  consChunk 288 0x8000000000735801d8a1a9978000000000089e6ac8322ba67ffffffffffffffff8bcf6b7 <|
  consChunk 288 0x80000000000a8084eeccc509800000000015f9e82b98e55680000000001dbf3af89de0dd <|
  consChunk 288 0x800000000000fba7df192b88800000000003a6e173de67dc800000000008e3d545e074c8 <|
  consChunk 288 0x800000000001259489867c868000000000017afe940325028000000000033640520aebe2 <|
  consChunk 288 0x800000000000459bd222bba880000000000074619d1e1b038000000000003829ee66a634 <|
  consChunk 288 0x8000000000004bc76a928a4080000000000001ef261872f980000000000086911dd0c57d <|
  consChunk 288 0x8000000000002eaea6d8f02f80000000000025185c4708b18000000000000bd2b947e26d <|
  consChunk 288 0x80000000000000d3d38830008000000000002624a07c26d480000000000002c8b86016d2 <|
  consChunk 288 0x8000000000000000cc07ce3780000000000000164a632de480000000000019b8d31e1db1 <|
  0x800000000000990e50df1f4980000000000029cd3a3d973080000000000000002be051db

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6643` pass. -/
theorem node6643_first : firstCheck 6643 node6643 = true := by
  cega

/-- The fields `13` to `24` of the node `6643` pass. -/
theorem node6643_second : fieldsCheck 13 12 6643 node6643 = true := by
  cega

/-- The stored value of the node `6644`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6644 : ℕ :=
  consChunk 288 0x7fffffffffffffddce53a5387fffffffffffffbf00a184e7800000000000000d5925e507 <|
  consChunk 288 0x7fffffffffffffed1dfa85988000000000000013b5abe569800000000000001d516ef556 <|
  consChunk 288 0x800000000000000b520aad917ffffffffffffff9ac6a5bbc800000000000000b79ebd911 <|
  consChunk 288 0x7ffffffffffffffd10e66d6e8000000000000006d46d24ac7ffffffffffffff8a77a4daa <|
  consChunk 288 0x8000000000000004b08cb594800000000000000339d27b2b7ffffffffffffffc0e8ca182 <|
  consChunk 288 0x80000000000000012dfde05f7ffffffffffffffcb46250a67fffffffffffffff7e4a5bb4 <|
  consChunk 288 0x8000000000000000b22539767ffffffffffffffd39b75fdd8000000000000002564cadb1 <|
  consChunk 288 0x800000000000000207317a328000000000000000563fe52780000000000000024e663c90 <|
  consChunk 288 0x800000000074d8720f9360db800000000008be7d143698187ffffffffffffffff8c03afc <|
  consChunk 288 0x80000000000aa34c5bfbbbb280000000001642f62f3767ab80000000001e21b2ae9b57ee <|
  consChunk 288 0x800000000000ff0c948d68e5800000000003b2ef28754220800000000009016610539c74 <|
  consChunk 288 0x800000000001296359e12e048000000000017fe3d2be159980000000000340e8aa93ec6d <|
  consChunk 288 0x8000000000004682d4c428db80000000000075e280040aab80000000000038e8e129cc6b <|
  consChunk 288 0x8000000000004cc2384f2f3080000000000001f5ee9260cb8000000000008854017e4567 <|
  consChunk 288 0x8000000000002f4c659e82408000000000002592e269bd6f8000000000000bfaa726417a <|
  consChunk 288 0x80000000000000d6a1beb70080000000000026a2bfba7c6580000000000002d2714e6f22 <|
  consChunk 288 0x8000000000000000cf1fdec88000000000000016d8e7ad0f8000000000001a0ee53e54ca <|
  0x80000000000099910af60abd8000000000002a14e8196f2380000000000000002beb2a88

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6644` pass. -/
theorem node6644_first : firstCheck 6644 node6644 = true := by
  cega

/-- The fields `13` to `24` of the node `6644` pass. -/
theorem node6644_second : fieldsCheck 13 12 6644 node6644 = true := by
  cega

/-- The stored value of the node `6645`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6645 : ℕ :=
  consChunk 288 0x7fffffffffffffdd5bc5cb327fffffffffffffbe221a6bd3800000000000000d8953d2a1 <|
  consChunk 288 0x7fffffffffffffecdd85fe058000000000000013f77a0318800000000000001db578b5b1 <|
  consChunk 288 0x800000000000000b786d5ccf7ffffffffffffff995dc03cc800000000000000b9fad9f46 <|
  consChunk 288 0x7ffffffffffffffd06a76fc78000000000000006eb9505f17ffffffffffffff88f23faf8 <|
  consChunk 288 0x8000000000000004c0bba850800000000000000344d032107ffffffffffffffc01f082de <|
  consChunk 288 0x8000000000000001317a99207ffffffffffffffca963c7927fffffffffffffff7ca22bd4 <|
  consChunk 288 0x8000000000000000b4b90d0d7ffffffffffffffd300b98c280000000000000025e25823b <|
  consChunk 288 0x80000000000000020e37ba828000000000000000577a9330800000000000000255f66b0c <|
  consChunk 288 0x8000000000765bf57f2ace31800000000008de994b03238b7ffffffffffffffff8b62426 <|
  consChunk 288 0x80000000000ac614212a8fbe8000000000168c423f609eec80000000001e84839df657df <|
  consChunk 288 0x80000000000102733a62e1d4800000000003beec6724c5a38000000000091ef6191e75c3 <|
  consChunk 288 0x8000000000012d2a0ab88e4680000000000184bbf61fb8d08000000000034b83522a7c23 <|
  consChunk 288 0x800000000000476d01ac3b43800000000000775d2833c63580000000000039a4ee73e68e <|
  consChunk 288 0x8000000000004dbbfeb05d6280000000000001fd59fb8ddd8000000000008a12b176896c <|
  consChunk 288 0x8000000000002fe836c8105a800000000000260f19193ae58000000000000c20d985d99b <|
  consChunk 288 0x80000000000000d9ca2437ff800000000000272070cc2d1580000000000002dcd7760820 <|
  consChunk 288 0x8000000000000000d24449f8800000000000001777aa05d28000000000001a654780bc7e <|
  0x8000000000009a143787993d8000000000002a5d135a6f1180000000000000002bf6107c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6645` pass. -/
theorem node6645_first : firstCheck 6645 node6645 = true := by
  cega

/-- The fields `13` to `24` of the node `6645` pass. -/
theorem node6645_second : fieldsCheck 13 12 6645 node6645 = true := by
  cega

/-- The stored value of the node `6646`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6646 : ℕ :=
  consChunk 288 0x7fffffffffffffdce8246dd87fffffffffffffbd410d2dc2800000000000000db9d10a73 <|
  consChunk 288 0x7fffffffffffffec9c844f6f800000000000001439cd45f9800000000000001e1a7b17c9 <|
  consChunk 288 0x800000000000000b9f117f657ffffffffffffff97f143f26800000000000000bc5a45a5f <|
  consChunk 288 0x7ffffffffffffffcfc5f8d92800000000000000702dd848b7ffffffffffffff876b62cb5 <|
  consChunk 288 0x8000000000000004d101d89e80000000000000034ff3b8a47ffffffffffffffbf5542d64 <|
  consChunk 288 0x800000000000000134e819967ffffffffffffffc9e535d687fffffffffffffff7ae6ccbf <|
  consChunk 288 0x8000000000000000b763204c7ffffffffffffffd2653ff2c80000000000000026618e7a5 <|
  consChunk 288 0x80000000000000021550881c800000000000000058c6969180000000000000025d9243b5 <|
  consChunk 288 0x800000000077e2f509f59de5800000000008fedcbe919a817ffffffffffffffff8a1c7a9 <|
  consChunk 288 0x80000000000ae8f4316a8f4b800000000016d5f24758c70e80000000001ee7df35914002 <|
  consChunk 288 0x80000000000105ddfb3783b5800000000003cae4d99661658000000000093c9a32f785f9 <|
  consChunk 288 0x80000000000130ecf52c06d8800000000001898d1b024b5d800000000003561a8ff23cdf <|
  consChunk 288 0x800000000000485a5029d9b180000000000078d3ea17d0be8000000000003a5f4257c8ed <|
  consChunk 288 0x8000000000004eb5a0f6b68f80000000000002054ca1a8638000000000008bcf5179f706 <|
  consChunk 288 0x8000000000003082f603fd55800000000000268cfa25b5658000000000000c45c90cf230 <|
  consChunk 288 0x80000000000000dd3c5c57a6800000000000279e204ae12580000000000002e7cdbf181b <|
  consChunk 288 0x8000000000000000d5754479800000000000001824b842498000000000001abc26a15335 <|
  0x8000000000009a97bf608bf38000000000002aa5b08469fe80000000000000002c0110c8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6646` pass. -/
theorem node6646_first : firstCheck 6646 node6646 = true := by
  cega

/-- The fields `13` to `24` of the node `6646` pass. -/
theorem node6646_second : fieldsCheck 13 12 6646 node6646 = true := by
  cega

/-- The stored value of the node `6647`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6647 : ℕ :=
  consChunk 288 0x7fffffffffffffdc733adcc97fffffffffffffbc5d3ecd22800000000000000deacdcf10 <|
  consChunk 288 0x7fffffffffffffec5acc60a880000000000000147cd07cec800000000000001e80a6047c <|
  consChunk 288 0x800000000000000bc6189eae7ffffffffffffff968060710800000000000000bebf33b92 <|
  consChunk 288 0x7ffffffffffffffcf2001bd880000000000000071a5e5a487ffffffffffffff85e13fc47 <|
  consChunk 288 0x8000000000000004e1709dc380000000000000035b3cc5537ffffffffffffffbe8a3e92a <|
  consChunk 288 0x80000000000000013852ea067ffffffffffffffc93279c4d7fffffffffffffff791fc0b8 <|
  consChunk 288 0x8000000000000000ba1cee4b7ffffffffffffffd1c84c01280000000000000026e2690f0 <|
  consChunk 288 0x80000000000000021c7f2b0180000000000000005a1d42938000000000000002654023cc <|
  consChunk 288 0x8000000000796e270ebf6a608000000000091f762eaf70f17ffffffffffffffff888b3ef <|
  consChunk 288 0x80000000000b0c17c6bca35f800000000017204a173e586580000000001f4c1db673f20c <|
  consChunk 288 0x8000000000010950a95afaa0800000000003d6edc3afbe4f8000000000095a77d950c38f <|
  consChunk 288 0x80000000000134b4019308448000000000018e626738307280000000000360c106c674e8 <|
  consChunk 288 0x800000000000494aa92db2918000000000007a4b0bdf4f5f8000000000003b19fa35ff10 <|
  consChunk 288 0x8000000000004fb0bca056aa800000000000020d924f374d8000000000008d8dc1e79e07 <|
  consChunk 288 0x800000000000311e3062360a800000000000270c76edac668000000000000c6a54b3b4c9 <|
  consChunk 288 0x80000000000000e0d9c6d664800000000000281c94f0c29880000000000002f31e73be99 <|
  consChunk 288 0x8000000000000000d8b303eb8000000000000018dbe9649c8000000000001b13d1dd6057 <|
  0x8000000000009b1b995d044d8000000000002aeeba32251d80000000000000002c0c31e3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6647` pass. -/
theorem node6647_first : firstCheck 6647 node6647 = true := by
  cega

/-- The fields `13` to `24` of the node `6647` pass. -/
theorem node6647_second : fieldsCheck 13 12 6647 node6647 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
