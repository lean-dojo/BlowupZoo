/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0633
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5160` to `5167` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5160` to `5167`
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

* `node5160` to `node5167`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5160_first`, `_second` to `node5167_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5160`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5160 : ℕ :=
  consChunk 288 0x800000000000007bd9632a0b8000000000000203bc8cb4977ffffffffffffd3fd8c860f9 <|
  consChunk 288 0x8000000000000042f02ca8b47fffffffffffff7d5d82c1ee7fffffffffffff7720bd4306 <|
  consChunk 288 0x7fffffffffffffdb5f34b6228000000000000021a559fab97fffffffffffffadbc4cab79 <|
  consChunk 288 0x800000000000001a12c1b1f57ffffffffffffff796deb37a800000000000003b863754fb <|
  consChunk 288 0x7ffffffffffffffe42eed62a7fffffffffffffec7cb144da8000000000000024cbd5dd6a <|
  consChunk 288 0x7ffffffffffffff17615a5ec800000000000001da0fdeefc7ffffffffffffffe6684108b <|
  consChunk 288 0x800000000000000360186c197fffffffffffffff39241a987ffffffffffffff334c74dd3 <|
  consChunk 288 0x7ffffffffffffffeecd3b3c27ffffffffffffffc57537b637fffffffffffffe95fafb7e5 <|
  consChunk 288 0x800000000021a886d62cbfc88000000003562472d3ddbb9180000000000000043d623909 <|
  consChunk 288 0x800000000000bb0180735ca4800000000001f519137a4156800000000001953bb12f49f8 <|
  consChunk 288 0x8000000000006fd74312eaeb800000000000b99543a9c47680000000000095da89fc4077 <|
  consChunk 288 0x8000000000002af68cb38dfa8000000000004bfe42859d408000000000003c46a40f14de <|
  consChunk 288 0x80000000000006bd6a00842b80000000000048af0ee1394b8000000000000dd3b78c8425 <|
  consChunk 288 0x8000000000001ca34f0ae7b580000000000001d28d1e2125800000000000393232206e63 <|
  consChunk 288 0x8000000000002b704d8454d980000000000005fbc2a8ca318000000000001e266a904118 <|
  consChunk 288 0x800000000000016a0aafe5258000000000001f81305692b88000000000000978404658f6 <|
  consChunk 288 0x800000000000003bd4a677ed8000000000000af2905813b9800000000000105df70b73cf <|
  0x800000000000f3311f5d59e0800000000000998b6ca24a4e800000000000000075e221a7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5160` pass. -/
theorem node5160_first : firstCheck 5160 node5160 = true := by
  cega

/-- The fields `13` to `24` of the node `5160` pass. -/
theorem node5160_second : fieldsCheck 13 12 5160 node5160 = true := by
  cega

/-- The stored value of the node `5161`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5161 : ℕ :=
  consChunk 288 0x8000000000000078da72e76b80000000000001f82ed873207ffffffffffffd4e2e90f562 <|
  consChunk 288 0x80000000000000418fb71a3d7fffffffffffff807c5508da7fffffffffffff7a139c9d6c <|
  consChunk 288 0x7fffffffffffffdc1bed205c80000000000000210d0d8f3b7fffffffffffffafcb5ff7c0 <|
  consChunk 288 0x80000000000000197705b4b87ffffffffffffff7a4ddc0e4800000000000003a0992c012 <|
  consChunk 288 0x7ffffffffffffffe28d4509c7fffffffffffffecf07046288000000000000023d1671aac <|
  consChunk 288 0x7ffffffffffffff1e39300e7800000000000001ce41012f37ffffffffffffffe6f623b0f <|
  consChunk 288 0x800000000000000342fd61687fffffffffffffff595a1c0e7ffffffffffffff382f05345 <|
  consChunk 288 0x7ffffffffffffffee2168fc67ffffffffffffffc69b2becc7fffffffffffffe9f6a85d24 <|
  consChunk 288 0x8000000000215f3fc012e16f80000000035092db467ca65a80000000000000041c9cf8e9 <|
  consChunk 288 0x800000000000b3e4661171fe800000000001ef4eec1b33cf8000000000018702834c54c1 <|
  consChunk 288 0x8000000000006d197c1596be800000000000b2e165dd174380000000000093bcd15bf0a0 <|
  consChunk 288 0x80000000000029788a7db48480000000000048e0f48dcda88000000000003b7e6cb7b183 <|
  consChunk 288 0x80000000000006897418131f80000000000045b46591ee2d8000000000000d1b2f13ff0f <|
  consChunk 288 0x8000000000001b907ab1dc2580000000000001b7cf7f488c80000000000036e82d4be427 <|
  consChunk 288 0x80000000000029ae6cd3a60080000000000005d32cbd4b498000000000001cd9093784ae <|
  consChunk 288 0x800000000000015575bf03958000000000001e4ab4d73fb280000000000009269dad50ea <|
  consChunk 288 0x800000000000003a7c351ea88000000000000a7476ae20b78000000000000fb927cf6e42 <|
  0x800000000000f2a9d56bd6dd80000000000098901ce8340c80000000000000007525e297

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5161` pass. -/
theorem node5161_first : firstCheck 5161 node5161 = true := by
  cega

/-- The fields `13` to `24` of the node `5161` pass. -/
theorem node5161_second : fieldsCheck 13 12 5161 node5161 = true := by
  cega

/-- The stored value of the node `5162`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5162 : ℕ :=
  consChunk 288 0x8000000000000075efcc541e80000000000001ecef2c85c77ffffffffffffd5c2e45948a <|
  consChunk 288 0x8000000000000040390811257fffffffffffff83862527ac7fffffffffffff7cf248e0b6 <|
  consChunk 288 0x7fffffffffffffdcd31d8382800000000000002078bf513b7fffffffffffffb1cc8b5b25 <|
  consChunk 288 0x8000000000000018dee71c9a7ffffffffffffff7b19e57f9800000000000003896cf3a1a <|
  consChunk 288 0x7ffffffffffffffe0eac98117fffffffffffffed615caf758000000000000022dd918ad0 <|
  consChunk 288 0x7ffffffffffffff24dfb028b800000000000001c2ba8b4607ffffffffffffffe7857fb63 <|
  consChunk 288 0x8000000000000003264fd5c87fffffffffffffff793978267ffffffffffffff3cf1ee398 <|
  consChunk 288 0x7ffffffffffffffed75142dd7ffffffffffffffc7bfbeada7fffffffffffffea89f8273d <|
  consChunk 288 0x800000000021167ef4bf35af80000000034b0967c7a810af8000000000000003fc820f5f <|
  consChunk 288 0x800000000000ad07c0d57124800000000001e99a490e1c4d8000000000017953b3d05926 <|
  consChunk 288 0x8000000000006a6fc88e643b800000000000ac6428c09bf780000000000091ab9cec93e6 <|
  consChunk 288 0x800000000000280888eafb4880000000000045de949ed2c58000000000003abb7dd56f2f <|
  consChunk 288 0x8000000000000656dc9838cd80000000000042d31d77b6f68000000000000c6a8c321b6c <|
  consChunk 288 0x8000000000001a84e9b19b63800000000000019e519bb30d80000000000034b102e62aec <|
  consChunk 288 0x80000000000027fa7880929880000000000005ab8a2a114f8000000000001b97b9ab41a2 <|
  consChunk 288 0x800000000000014207552d348000000000001d1cdff1a27d80000000000008d66983726d <|
  consChunk 288 0x80000000000000392c98d7b280000000000009fb5eedfb528000000000000f1934a3390b <|
  0x800000000000f22373a0920d8000000000009797574c9a0a8000000000000000746b857c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5162` pass. -/
theorem node5162_first : firstCheck 5162 node5162 = true := by
  cega

/-- The fields `13` to `24` of the node `5162` pass. -/
theorem node5162_second : fieldsCheck 13 12 5162 node5162 = true := by
  cega

/-- The stored value of the node `5163`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5163 : ℕ :=
  consChunk 288 0x800000000000007319d1581580000000000001e1fc2cd7337ffffffffffffd69d948e1d3 <|
  consChunk 288 0x800000000000003eec9249c27fffffffffffff867abe75307fffffffffffff7fbc82d21b <|
  consChunk 288 0x7fffffffffffffdd8452cd32800000000000001fe88fef597fffffffffffffb3bf8752db <|
  consChunk 288 0x80000000000000184a9804597ffffffffffffff7bcbd842c80000000000000372e355671 <|
  consChunk 288 0x7ffffffffffffffdf429cbd17fffffffffffffedcf8e63398000000000000021f087aa0a <|
  consChunk 288 0x7ffffffffffffff2b5264a46800000000000001b77d99a377ffffffffffffffe813aa748 <|
  consChunk 288 0x80000000000000030a3266db7fffffffffffffff98f9bae97ffffffffffffff41965e28e <|
  consChunk 288 0x7ffffffffffffffecc7a5c827ffffffffffffffc8e4e8b4d7fffffffffffffeb19965677 <|
  consChunk 288 0x800000000020ce15a33514a680000000034588c8aa073f298000000000000003dcf160d4 <|
  consChunk 288 0x800000000000a65f772303d6800000000001e3f0419ecf018000000000016c199cd253bd <|
  consChunk 288 0x80000000000067dabd5f52fe800000000000a613f620dff38000000000008fa27100e55d <|
  consChunk 288 0x80000000000026a7011e237780000000000042f1fe234ffd80000000000039fbe1648c98 <|
  consChunk 288 0x8000000000000625a62777fb8000000000004007f14aa0f08000000000000bc0b5bdb078 <|
  consChunk 288 0x800000000000197faea71d2f8000000000000185eb52eea4800000000000328d51b316b6 <|
  consChunk 288 0x8000000000002654cc8e96b38000000000000584dcf870e68000000000001a6137287c53 <|
  consChunk 288 0x800000000000012fc15213bf8000000000001bf70829f2ec8000000000000887699bcd75 <|
  consChunk 288 0x8000000000000037e58fef2c800000000000098743f8f6448000000000000e7e20371f19 <|
  0x800000000000f19cd97f114680000000000096a0b590702b800000000000000073b34af6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5163` pass. -/
theorem node5163_first : firstCheck 5163 node5163 = true := by
  cega

/-- The fields `13` to `24` of the node `5163` pass. -/
theorem node5163_second : fieldsCheck 13 12 5163 node5163 = true := by
  cega

/-- The stored value of the node `5164`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5164 : ℕ :=
  consChunk 288 0x80000000000000705884dba080000000000001d75435e8f67ffffffffffffd77314d5773 <|
  consChunk 288 0x800000000000003daa7f6fc77fffffffffffff895a3932907fffffffffffff8272596f74 <|
  consChunk 288 0x7fffffffffffffde2f595e1a800000000000001f5c8ab60e7fffffffffffffb5a44c8f0a <|
  consChunk 288 0x8000000000000017ba2e17d57ffffffffffffff7c606365d8000000000000035cfd94f25 <|
  consChunk 288 0x7ffffffffffffffdd91e7d947fffffffffffffee3b1b0c1480000000000000210a578aec <|
  consChunk 288 0x7ffffffffffffff31906324d800000000000001ac8a26e267ffffffffffffffe89efda18 <|
  consChunk 288 0x8000000000000002eeb92a6b7fffffffffffffffb8bd89247ffffffffffffff461d66b9d <|
  consChunk 288 0x7ffffffffffffffec18c8dab7ffffffffffffffca0bc766d7fffffffffffffeba5870274 <|
  consChunk 288 0x80000000002085df5fde7550800000000340117b466f71998000000000000003bdd54626 <|
  consChunk 288 0x8000000000009fe2991496bf800000000001de4790563fc68000000000015f43c637ddde <|
  consChunk 288 0x800000000000655a7467c7288000000000009fe9d9f07c1e8000000000008d9d1ca2a2e4 <|
  consChunk 288 0x8000000000002553c8e5d0f580000000000040178615c0db800000000000393da63c4851 <|
  consChunk 288 0x80000000000005f5d240ce9f8000000000003d507b69785c8000000000000b1cdcf0afd8 <|
  consChunk 288 0x800000000000188024eb6fa0800000000000016e7f50d58c800000000000307d26943a5a <|
  consChunk 288 0x80000000000024bd70541f8f800000000000055f2611c241800000000000193489026372 <|
  consChunk 288 0x800000000000011ea0f512848000000000001ad8b283ba8c800000000000083977fd26f9 <|
  consChunk 288 0x8000000000000036a6dad59a800000000000091810549a8b8000000000000de7de62c8b0 <|
  0x800000000000f1162ee0775a80000000000095ac56e29c88800000000000000072fd0d76

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5164` pass. -/
theorem node5164_first : firstCheck 5164 node5164 = true := by
  cega

/-- The fields `13` to `24` of the node `5164` pass. -/
theorem node5164_second : fieldsCheck 13 12 5164 node5164 = true := by
  cega

/-- The stored value of the node `5165`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5165 : ℕ :=
  consChunk 288 0x800000000000006dab6e4f1480000000000001ccf53c04597ffffffffffffd84386ffb8b <|
  consChunk 288 0x800000000000003c7298fa6a7fffffffffffff8c25131d227fffffffffffff8514453c91 <|
  consChunk 288 0x7fffffffffffffded44fdd95800000000000001ed49d75257fffffffffffffb77b28b1fd <|
  consChunk 288 0x80000000000000172d9a9cfd7ffffffffffffff7cd7f0e6380000000000000347b89aff8 <|
  consChunk 288 0x7ffffffffffffffdbd87fbe77fffffffffffffeea415936880000000000000202adeefe6 <|
  consChunk 288 0x7ffffffffffffff379ac1682800000000000001a1deb58f97ffffffffffffffe9271aa03 <|
  consChunk 288 0x8000000000000002d3e5f0fa7fffffffffffffffd88b59c77ffffffffffffff4a87f4068 <|
  consChunk 288 0x7ffffffffffffffeb68886d17ffffffffffffffcb345ef797fffffffffffffec2ddebceb <|
  consChunk 288 0x8000000000203dc9e17cc01980000000033aa3adbeb1f95080000000000000039f260fda <|
  consChunk 288 0x800000000000998cb0416889800000000001d89a8f42bcb080000000000152c91efe6fe8 <|
  consChunk 288 0x80000000000062ee70176cdc80000000000099e28944b0618000000000008b98a5057be2 <|
  consChunk 288 0x800000000000240e1c921ba78000000000003d4d87e7b25b800000000000387f53b93a52 <|
  consChunk 288 0x80000000000005c75f3a88508000000000003aab8551184b8000000000000a7e98a0e788 <|
  consChunk 288 0x80000000000017860990269d8000000000000157fe5886b38000000000002e7fef9c9162 <|
  consChunk 288 0x80000000000023340b082f32800000000000053a63d7345980000000000018111eba1bc8 <|
  consChunk 288 0x800000000000010e9c862c6080000000000019c1a0f5572380000000000007ec8b134982 <|
  consChunk 288 0x8000000000000035703c0c0f80000000000008ad9a0624d98000000000000d56530e9b81 <|
  0x800000000000f08fea0ba8ce80000000000094ba92573d6b800000000000000072487caa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5165` pass. -/
theorem node5165_first : firstCheck 5165 node5165 = true := by
  cega

/-- The fields `13` to `24` of the node `5165` pass. -/
theorem node5165_second : fieldsCheck 13 12 5165 node5165 = true := by
  cega

/-- The stored value of the node `5166`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5166 : ℕ :=
  consChunk 288 0x800000000000006b1198eac180000000000001c2dcc53ea37ffffffffffffd90f13835ef <|
  consChunk 288 0x800000000000003b44466a407fffffffffffff8edc30f6387fffffffffffff87a32b95d4 <|
  consChunk 288 0x7fffffffffffffdf73a7ed7b800000000000001e509708d17fffffffffffffb944bff652 <|
  consChunk 288 0x8000000000000016a4aa7a8d7ffffffffffffff7d36b125c800000000000003330cd960f <|
  consChunk 288 0x7ffffffffffffffda18f43c57fffffffffffffef0a8e109a800000000000001f51ca2d46 <|
  consChunk 288 0x7ffffffffffffff3d7498bc180000000000000197784e2947ffffffffffffffe9ace7ab8 <|
  consChunk 288 0x8000000000000002b9a874957ffffffffffffffff84c5afa7ffffffffffffff4ed6ca38a <|
  consChunk 288 0x7ffffffffffffffeab757cd87ffffffffffffffcc5d99be17fffffffffffffecb2c28030 <|
  consChunk 288 0x80000000001ff5d8b2f3c6948000000003353f33f502458f800000000000000380ea849c <|
  consChunk 288 0x800000000000935e0a5e1cd0800000000001d2e85fd8ccf580000000000146a889d5882d <|
  consChunk 288 0x8000000000006095a0aaa39380000000000093fe948005678000000000008993e700d37e <|
  consChunk 288 0x80000000000022d4c9eadc6a8000000000003a947adf600a80000000000037c03ef6da30 <|
  consChunk 288 0x800000000000059a4718faa68000000000003819123ea44f80000000000009e5e8c7c6fa <|
  consChunk 288 0x80000000000016917dffd1a18000000000000142672756b18000000000002c9492486136 <|
  consChunk 288 0x80000000000021b7ed9f86f3800000000000051691589e2b80000000000016f6d47a14fe <|
  consChunk 288 0x80000000000000ffa29636f280000000000018b1d32cb5d080000000000007a0b7162d71 <|
  consChunk 288 0x80000000000000344178111b8000000000000847a32840118000000000000cc954b4ba44 <|
  0x800000000000f0097e5f5b2e80000000000093cafff1ba3980000000000000007195db50

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5166` pass. -/
theorem node5166_first : firstCheck 5166 node5166 = true := by
  cega

/-- The fields `13` to `24` of the node `5166` pass. -/
theorem node5166_second : fieldsCheck 13 12 5166 node5166 = true := by
  cega

/-- The stored value of the node `5167`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5167 : ℕ :=
  consChunk 288 0x800000000000006889ae683c80000000000001b907ff1c367ffffffffffffd9d5e7d4f4d <|
  consChunk 288 0x800000000000003a1ea0fc107fffffffffffff9180c903f57fffffffffffff8a2049aa43 <|
  consChunk 288 0x7fffffffffffffe00e14d90c800000000000001dd02cbc547fffffffffffffbb01fba56e <|
  consChunk 288 0x80000000000000161f0e1f0c7ffffffffffffff7d83d5ccf8000000000000031eef2af13 <|
  consChunk 288 0x7ffffffffffffffd858088547fffffffffffffef6e9233ee800000000000001e7e9deda4 <|
  consChunk 288 0x7ffffffffffffff4322992338000000000000018d52d09b67ffffffffffffffea3248659 <|
  consChunk 288 0x80000000000000029fe25cf0800000000000000017d1a8f07ffffffffffffff530a8a6a3 <|
  consChunk 288 0x7ffffffffffffffea0603d3f7ffffffffffffffcd85841027fffffffffffffed3463fab7 <|
  consChunk 288 0x80000000001fae241ce9bb0480000000032fe38ffeb8c32b800000000000000363354a6f <|
  consChunk 288 0x8000000000008d5afd523c5c800000000001cd35022424a48000000000013ae7bbb25ce5 <|
  consChunk 288 0x8000000000005e4e88be3c6f8000000000008e41c3592528800000000000878fcab23a13 <|
  consChunk 288 0x80000000000021a66f029ceb80000000000037ee907cf26a8000000000003700acfafd43 <|
  consChunk 288 0x800000000000056e7f75da26800000000000359a256f39fb8000000000000953228fd921 <|
  consChunk 288 0x80000000000015a2f4e1fb04800000000000012dc2ec51428000000000002ab99d4ec3f6 <|
  consChunk 288 0x80000000000020482e7b3d0880000000000004f3a666cc6880000000000015e5dfbe53d5 <|
  consChunk 288 0x80000000000000f19ac090e680000000000017a97a49d1258000000000000756287a1ae4 <|
  consChunk 288 0x80000000000000331a554e8980000000000007e5deca43948000000000000c40b1e199b4 <|
  0x800000000000ef833b5be71380000000000092ddd1c9e3ca800000000000000070e4f5f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5167` pass. -/
theorem node5167_first : firstCheck 5167 node5167 = true := by
  cega

/-- The fields `13` to `24` of the node `5167` pass. -/
theorem node5167_second : fieldsCheck 13 12 5167 node5167 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
