/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0931
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7544` to `7551` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7544` to `7551`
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

* `node7544` to `node7551`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7544_first`, `_second` to `node7551_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7544`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7544 : ℕ :=
  consChunk 288 0x7ffffffffffffcd5381e7d9e7ffffffffffffc96864c9ce880000000000002d1a625368f <|
  consChunk 288 0x7ffffffffffffee1bf66d5fa800000000000017b7e1828a38000000000000246d019ce83 <|
  consChunk 288 0x80000000000000f3f2fd01b07fffffffffffff9d1cdff2578000000000000105892f2121 <|
  consChunk 288 0x7fffffffffffffd3dcff5be3800000000000005904f188d07fffffffffffff5e46cda0a9 <|
  consChunk 288 0x8000000000000060254efad880000000000000465b9d16a07fffffffffffffb4b55479c3 <|
  consChunk 288 0x8000000000000031f9272a637fffffffffffffb34445b8467ffffffffffffffd98ba1396 <|
  consChunk 288 0x80000000000000127246e8e57fffffffffffffdb9c0256018000000000000027537b651f <|
  consChunk 288 0x800000000000002b26e8f071800000000000001a21bf1b7b800000000000002691bdbd56 <|
  consChunk 288 0x8000000533edfc54528afc2c80000005f3a4b136c7fad81c7ffffffffffffffbcbabd705 <|
  consChunk 288 0x80000000d3761c6fba2db5ac800000019847fbbb3b1bc61f800000036357a2fb40cf72bf <|
  consChunk 288 0x800000000a5cc8efd291aa86800000005b5624b28d4f4879800000008a1f52edebb4ffcd <|
  consChunk 288 0x80000000101544fe89e36abc8000000021c505b013fcce948000000040ae6bbf3ae63b0a <|
  consChunk 288 0x80000000068e828708970f3c8000000009c3fde555c455a08000000004a2eb3fcae29f03 <|
  consChunk 288 0x8000000006739b48df61b13e80000000003536a2980c17908000000009a2d666f44e83f9 <|
  consChunk 288 0x800000000287eb195ef5a3ee800000000207064f5103899a8000000001a9acfe8e8cb05d <|
  consChunk 288 0x8000000000499c2fcb8b658b8000000003479c96853a2b5a800000000057dd2791e8b2c0 <|
  consChunk 288 0x800000000000000140bba6c680000000001ad15776e19ab2800000000259e8bd49614e0a <|
  0x800000000008f61e438c4ac6800000000008f46afd40c27d8000000000000000077bd168

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7544` pass. -/
theorem node7544_first : firstCheck 7544 node7544 = true := by
  cega

/-- The fields `13` to `24` of the node `7544` pass. -/
theorem node7544_second : fieldsCheck 13 12 7544 node7544 = true := by
  cega

/-- The stored value of the node `7545`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7545 : ℕ :=
  consChunk 288 0x7ffffffffffffce6643d49437ffffffffffffcab7cf2167580000000000002bd6ca3cc7c <|
  consChunk 288 0x7ffffffffffffee86562df9080000000000001740e6d6d88800000000000023bba49ff69 <|
  consChunk 288 0x80000000000000ef398b8b977fffffffffffff9f4a2af30780000000000000ff637f6adc <|
  consChunk 288 0x7fffffffffffffd5063f002180000000000000573c352ce27fffffffffffff60cc486083 <|
  consChunk 288 0x800000000000005dc343ae368000000000000044fa548a857fffffffffffffb70e281bca <|
  consChunk 288 0x800000000000003180fc3d867fffffffffffffb48da682c77ffffffffffffffd73d2d7e9 <|
  consChunk 288 0x8000000000000011be68407c7fffffffffffffdbbf2bced580000000000000266933e0da <|
  consChunk 288 0x8000000000000029d744967a800000000000001a03b3a0b080000000000000256fe0a81d <|
  consChunk 288 0x8000000537fdb9a77e530e0280000005f6fa17c67ae2affe7ffffffffffffffb3c8a5dc6 <|
  consChunk 288 0x80000000d4c56285f851e48e800000019aaeed19e83928638000000367156b866b499421 <|
  consChunk 288 0x800000000a6538af21ddeb2f800000005b948841776512cc800000008ab20cb9a8953a86 <|
  consChunk 288 0x80000000102fbab79c16ea3d8000000022067d234892fc238000000040fe2ce932ec4b28 <|
  consChunk 288 0x8000000006975e25720fbd258000000009c65362526964d48000000004a873be1c3c6326 <|
  consChunk 288 0x80000000067fc77b84bf451480000000003638dc23ead5558000000009a7255ff48b3798 <|
  consChunk 288 0x80000000028f070b089ace77800000000208035d8a2380e98000000001ae0fd92d0e5c84 <|
  consChunk 288 0x80000000004a93a072b170bc8000000003481d66f996dd84800000000056c24aeac2dd79 <|
  consChunk 288 0x80000000000000013aea72fa80000000001b594c2b15b3fe80000000025ad7b241329132 <|
  0x800000000008fe43422f6d21800000000008fc964bd29fc680000000000000000768d1d0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7545` pass. -/
theorem node7545_first : firstCheck 7545 node7545 = true := by
  cega

/-- The fields `13` to `24` of the node `7545` pass. -/
theorem node7545_second : fieldsCheck 13 12 7545 node7545 = true := by
  cega

/-- The stored value of the node `7546`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7546 : ℕ :=
  consChunk 288 0x7ffffffffffffcf7731f3ff67ffffffffffffcc042c71ecd80000000000002a96bfe7330 <|
  consChunk 288 0x7ffffffffffffeeefc7f2ece800000000000016ca80076218000000000000230b04ad0fa <|
  consChunk 288 0x80000000000000ea8325da507fffffffffffffa173c3366980000000000000f94aae9778 <|
  consChunk 288 0x7fffffffffffffd62a1fde73800000000000005578f78f617fffffffffffff63528162ec <|
  consChunk 288 0x800000000000005b63ebf0a480000000000000439b1d52fc7fffffffffffffb95dcabefa <|
  consChunk 288 0x800000000000003103113b377fffffffffffffb5d9c104397ffffffffffffffd4d940288 <|
  consChunk 288 0x800000000000001109e718bf7fffffffffffffdbe3594dc8800000000000002581cf6eee <|
  consChunk 288 0x80000000000000288a56a3d48000000000000019df527a29800000000000002456886e02 <|
  consChunk 288 0x800000053c0714021e2f7a8280000005fa453712ccb3924b7ffffffffffffffab0ecf8ae <|
  consChunk 288 0x80000000d615e7e89ffa462a800000019d167980f1ef802a800000036ad110499945f98f <|
  consChunk 288 0x800000000a6d9352f7e3a90b800000005bd29b84f1d80c10800000008b458bfb044df187 <|
  consChunk 288 0x80000000104a8371863471c88000000022480a439157d6c880000000414d2134a740b6fb <|
  consChunk 288 0x8000000006a03616bc90f2818000000009c8d7c5d9ae37248000000004ae1f741260f5ba <|
  consChunk 288 0x80000000068bdc20674edf658000000000373e7b4b2d20f78000000009ab3de0650793b3 <|
  consChunk 288 0x8000000002963ec314a753d88000000002090aed93e8a3868000000001b25a7bb42f062b <|
  consChunk 288 0x80000000004b7ee5e4b87c2e800000000348bd1323752089800000000055996aeeacaae1 <|
  consChunk 288 0x80000000000000013534dd2880000000001bebbb41dabbf480000000025bb725905a2ee9 <|
  0x800000000009064e347e4c2380000000000904a77583fdf480000000000000000755f452

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7546` pass. -/
theorem node7546_first : firstCheck 7546 node7546 = true := by
  cega

/-- The fields `13` to `24` of the node `7546` pass. -/
theorem node7546_second : fieldsCheck 13 12 7546 node7546 = true := by
  cega

/-- The stored value of the node `7547`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7547 : ℕ :=
  consChunk 288 0x7ffffffffffffd08641369b97ffffffffffffcd4d73f64d08000000000000295a4807a29 <|
  consChunk 288 0x7ffffffffffffef58487fb9c80000000000001654b2977b38000000000000225b2b138e4 <|
  consChunk 288 0x80000000000000e5d026b8a17fffffffffffffa3998a864e80000000000000f33f048928 <|
  consChunk 288 0x7fffffffffffffd748ac2d818000000000000053bb245a277fffffffffffff65d957d0d5 <|
  consChunk 288 0x80000000000000590795e34f80000000000000423e02df4f7fffffffffffffbba42688fe <|
  consChunk 288 0x80000000000000307f7fccaf7fffffffffffffb728643fcb7ffffffffffffffd2617804a <|
  consChunk 288 0x800000000000001054fc01c27fffffffffffffdc08c1d91980000000000000249d539ac1 <|
  consChunk 288 0x800000000000002740730cb58000000000000019b4b64f20800000000000002345966948 <|
  consChunk 288 0x800000054009a121bf00bc5a80000005fd85b88e1676b5917ffffffffffffffa290b3cee <|
  consChunk 288 0x80000000d7679088bad2902d800000019f7e6e5b5daa24e8800000036e8a397009c70362 <|
  consChunk 288 0x800000000a75d7729663cb9b800000005c1053cc4e024129800000008bd9bf0abef2bceb <|
  consChunk 288 0x8000000010659b628d6f5dbb800000002289a314606c8da780000000419b3ba1bbef8700 <|
  consChunk 288 0x8000000006a909abed1280948000000009cb8abe3c0f3aeb8000000004b3ed5b99fe6667 <|
  consChunk 288 0x800000000697d77e06201eab800000000038479165bcaefb8000000009af20a5cdf76ded <|
  consChunk 288 0x80000000029d909053b632b180000000020a1d27317acd0d8000000001b68a96d12cad21 <|
  consChunk 288 0x80000000004c5d05fa971ed88000000003497b15b22b8d6a800000000054637864324b23 <|
  consChunk 288 0x80000000000000012f9a682280000000001c88c86282d71880000000025c883dbfc0cfc6 <|
  0x8000000000090e3f22968e5d8000000000090c9e82bf54758000000000000000074338b3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7547` pass. -/
theorem node7547_first : firstCheck 7547 node7547 = true := by
  cega

/-- The fields `13` to `24` of the node `7547` pass. -/
theorem node7547_second : fieldsCheck 13 12 7547 node7547 = true := by
  cega

/-- The stored value of the node `7548`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7548 : ℕ :=
  consChunk 288 0x7ffffffffffffd19365f67b07ffffffffffffce939c5fa7b8000000000000282167da214 <|
  consChunk 288 0x7ffffffffffffefbfd3f7761800000000000015df84b0f5a800000000000021ac21c0a5a <|
  consChunk 288 0x80000000000000e120f26c767fffffffffffffa5bb5f8bd280000000000000ed40d1d9f2 <|
  consChunk 288 0x7fffffffffffffd861e9f2e4800000000000005202aefd667fffffffffffff6860a0ed4b <|
  consChunk 288 0x8000000000000056ae93b4f38000000000000040e30f7b6b7fffffffffffffbde1212413 <|
  consChunk 288 0x800000000000002ff668631f7fffffffffffffb8795c03ae7ffffffffffffffcfd7a923b <|
  consChunk 288 0x800000000000000f9fdc2c5d7fffffffffffffdc2f9649cb8000000000000023bbc4989d <|
  consChunk 288 0x8000000000000025f9eac5d5800000000000001983f9864980000000000000223ceb45d6 <|
  consChunk 288 0x8000000544050466bbf094d78000000600bb51823c2390317ffffffffffffff9a51c7068 <|
  consChunk 288 0x80000000d8ba45993cc2a05580000001a1e6a09092295d338000000372409a5890132b44 <|
  consChunk 288 0x800000000a7e03eea46b836f800000005c4da8d71ee729cb800000008c6e98193859b7c3 <|
  consChunk 288 0x800000001080ff7b7bf87f928000000022cb3ebd06e235808000000041e87101b73a46c7 <|
  consChunk 288 0x8000000006b1d838ee4184358000000009ce6c668be6f2368000000004b9dcae98cfe02f <|
  consChunk 288 0x8000000006a3b81988742ecd800000000039542b9ce4fc9b8000000009b2ced9c10c92dc <|
  consChunk 288 0x8000000002a4facba27f2ce580000000020b3a35c22dbc558000000001ba9df120f7ee45 <|
  consChunk 288 0x80000000004d2d11759722a880000000034a56f69f6470fd800000000053216fa80232c6 <|
  consChunk 288 0x80000000000000012a1a990380000000001d30840a98a9c680000000025d4c27a166a7d4 <|
  0x8000000000091616260472fc800000000009147b8d5cdbcb800000000000000007309ebb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7548` pass. -/
theorem node7548_first : firstCheck 7548 node7548 = true := by
  cega

/-- The fields `13` to `24` of the node `7548` pass. -/
theorem node7548_second : fieldsCheck 13 12 7548 node7548 = true := by
  cega

/-- The stored value of the node `7549`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7549 : ℕ :=
  consChunk 288 0x7ffffffffffffd29e951cb007ffffffffffffcfd69d12aa2800000000000026ec23f5ddf <|
  consChunk 288 0x7fffffffffffff02666943de8000000000000156afc51932800000000000020fdf249a93 <|
  consChunk 288 0x80000000000000dc75eea6f77fffffffffffffa7d92107a580000000000000e750668300 <|
  consChunk 288 0x7fffffffffffffd975dddd9f80000000000000504f8dbddb7fffffffffffff6ae82e9f3f <|
  consChunk 288 0x80000000000000545937fb02800000000000003f8a4ae26a7fffffffffffffc0149fb56b <|
  consChunk 288 0x800000000000002f67f05c9b7fffffffffffffb9cc73ef767ffffffffffffffcd3dd8431 <|
  consChunk 288 0x800000000000000eeab9406c7fffffffffffffdc5803c1a38000000000000022dd239c48 <|
  consChunk 288 0x8000000000000024b709a03180000000000000194d3652bb80000000000000213c649ac7 <|
  consChunk 288 0x8000000547f8fbaa84d55acc8000000603e5cf19318534e97ffffffffffffff92557507d <|
  consChunk 288 0x80000000da0df94e4ded4c4b80000001a44ef2cbca8375e08000000375f3fc522b3a0dd0 <|
  consChunk 288 0x800000000a8618353db62ea8800000005c8a9711b0a1c17d800000008d0410016fc77ddb <|
  consChunk 288 0x80000000109cadd0f84c59d480000000230cd67c0d8c4737800000004234b9bb16c9bbac <|
  consChunk 288 0x8000000006baa11c0da5946b8000000009d17d97c942f38f8000000004bfed0a2af91739 <|
  consChunk 288 0x8000000006af7ce380321dde80000000003a64572fafe7a78000000009b64a654b980f62 <|
  consChunk 288 0x8000000002ac7bf291ed6d9680000000020c624e23a5118b8000000001be928531349589 <|
  consChunk 288 0x80000000004dee1d79be7aff80000000034b50613b1bdca6800000000051d44cad2d86a4 <|
  consChunk 288 0x800000000000000124b4f72a80000000001de2ec6eb97bb580000000025e041fa6b0158d <|
  0x8000000000091dd35db12c628000000000091c3eb490f0e38000000000000000071e2630

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7549` pass. -/
theorem node7549_first : firstCheck 7549 node7549 = true := by
  cega

/-- The fields `13` to `24` of the node `7549` pass. -/
theorem node7549_second : fieldsCheck 13 12 7549 node7549 = true := by
  cega

/-- The stored value of the node `7550`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7550 : ℕ :=
  consChunk 288 0x7ffffffffffffd3a7c535a657ffffffffffffd1166f4cfcc800000000000025ba7f38fa5 <|
  consChunk 288 0x7fffffffffffff08bfd60de7800000000000014f71e7b86980000000000002050a4fffe3 <|
  consChunk 288 0x80000000000000d7cf79d32c7fffffffffffffa9f2b132ec80000000000000e16e081fa3 <|
  consChunk 288 0x7fffffffffffffda848ea29d800000000000004ea1b4104f7fffffffffffff6d6fd6b291 <|
  consChunk 288 0x800000000000005207d18747800000000000003e33b95f0b7fffffffffffffc23e8b7db3 <|
  consChunk 288 0x800000000000002ed43f75667fffffffffffffbb217a6f597ffffffffffffffca962af58 <|
  consChunk 288 0x800000000000000e35c1eb537fffffffffffffdc823676858000000000000022016dcd41 <|
  consChunk 288 0x80000000000000237814894880000000000000191087671e800000000000002043dab662 <|
  consChunk 288 0x800000054be5666a7490ab158000000607051d44be64d0d07ffffffffffffff8a9f15453 <|
  consChunk 288 0x80000000db62a8a9680b224c80000001a6b758cae6736ad28000000379a4449fc2afbf6e <|
  consChunk 288 0x800000000a8e146804da4f34800000005cc720ce51ef440f800000008d9a27a7c1e2064f <|
  consChunk 288 0x8000000010b8a5c486b8580280000000234e66274606bdaf80000000428012cfbaddd14d <|
  consChunk 288 0x8000000006c363c31531afb58000000009d4c00ac586bb058000000004c61e7b0ebaf976 <|
  consChunk 288 0x8000000006bb25512bb40fb780000000003b7826490381148000000009b9961d054551b8 <|
  consChunk 288 0x8000000002b412b6cbc20a0d80000000020d95b2a0ce81538000000001c26696b9f3ebb2 <|
  consChunk 288 0x80000000004e9f3da1d95a4280000000034c6730945643678000000000507d014ee34379 <|
  consChunk 288 0x80000000000000011f690c3080000000001e9fedc7ab96a380000000025eb1761210f008 <|
  0x8000000000092576be69058c80000000000923e7ed71dbb48000000000000000070bcedb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7550` pass. -/
theorem node7550_first : firstCheck 7550 node7550 = true := by
  cega

/-- The fields `13` to `24` of the node `7550` pass. -/
theorem node7550_second : fieldsCheck 13 12 7550 node7550 = true := by
  cega

/-- The stored value of the node `7551`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7551 : ℕ :=
  consChunk 288 0x7ffffffffffffd4aeef355db7ffffffffffffd2530eefed88000000000000248c7a0b0df <|
  consChunk 288 0x7fffffffffffff0f096ca1e080000000000001483ee9884180000000000001fa440449bf <|
  consChunk 288 0x80000000000000d32de3c2757fffffffffffffac07f8820e80000000000000db99ea091d <|
  consChunk 288 0x7fffffffffffffdb8e081165800000000000004cf90d929d7fffffffffffff6ff7792430 <|
  consChunk 288 0x800000000000004fbaa7adc6800000000000003cdf5baafc7fffffffffffffc45ed60fb4 <|
  consChunk 288 0x800000000000002e3b7d1af37fffffffffffffbc784300e97ffffffffffffffc7e2d037f <|
  consChunk 288 0x800000000000000d8122fdc37fffffffffffffdcae5c2aae8000000000000021289c136c <|
  consChunk 288 0x80000000000000223d4890fb8000000000000018ce091dca800000000000001f531f24fd <|
  consChunk 288 0x800000054fca45affe8b048d800000060a1946fd6b5945ac7ffffffffffffff8331d93db <|
  consChunk 288 0x80000000dcb85ae9beb4315780000001a91fd6f58a17f2f2800000037d51746b5b77d07d <|
  consChunk 288 0x800000000a95f95bb5d36b7a800000005d034e35aa3906e8800000008e30e795c82a04f3 <|
  consChunk 288 0x8000000010d4e7e3e164599080000000238fec1b5ebb3ab28000000042ca7dea3bf485a8 <|
  consChunk 288 0x8000000006cc1face269de7e8000000009d8364372780d3b8000000004cc7170906b87c2 <|
  consChunk 288 0x8000000006c6b15c84b5912f80000000003c8fb44dc23e628000000009bcb5bb9061a06a <|
  consChunk 288 0x8000000002bbbdfe8662343d80000000020ed4b40a330d418000000001c618ba6cdc1650 <|
  consChunk 288 0x80000000004f3f8070eeefad80000000034d9b6fa0f2f52580000000004f1c6fe7608516 <|
  consChunk 288 0x80000000000000011a3663db80000000001f6761f0b5932280000000025f558ce03d7a85 <|
  0x8000000000092d00377b21568000000000092b77279823cb800000000000000006f99882

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7551` pass. -/
theorem node7551_first : firstCheck 7551 node7551 = true := by
  cega

/-- The fields `13` to `24` of the node `7551` pass. -/
theorem node7551_second : fieldsCheck 13 12 7551 node7551 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
