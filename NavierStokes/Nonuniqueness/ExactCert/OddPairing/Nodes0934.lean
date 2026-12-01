/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0922
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7472` to `7479` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7472` to `7479`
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

* `node7472` to `node7479`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7472_first`, `_second` to `node7479_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7472`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7472 : ℕ :=
  consChunk 288 0x7ffffffffffff76c6107bffc7ffffffffffff52f64c11bdf8000000000000aa30f1ba554 <|
  consChunk 288 0x7ffffffffffffc8a449df4c480000000000003bc4699bf2f800000000000056b932507ee <|
  consChunk 288 0x8000000000000223916c6db07ffffffffffffef5689239b4800000000000030302a6b08a <|
  consChunk 288 0x7fffffffffffff4af91f1ec7800000000000012c8cde98e17ffffffffffffead15b69c97 <|
  consChunk 288 0x80000000000000dcc9036c4080000000000000b97914a2507ffffffffffffedd288b0123 <|
  consChunk 288 0x80000000000000304978f8427fffffffffffff7fcb9ab7df7fffffffffffffeab91525cb <|
  consChunk 288 0x800000000000001d0bd6d09a7fffffffffffff8fd90fc9b88000000000000086bf2ba5a3 <|
  consChunk 288 0x800000000000004b99940cd77fffffffffffffff54c70d9780000000000000b6d895bf92 <|
  consChunk 288 0x80000003f6d9210fc3cb28dd80000004b3fe4def3d8ce3b48000000000000005fc68dad9 <|
  consChunk 288 0x800000008747894da381fc0380000000fee8c896f20e12b1800000025c6474f2b5383896 <|
  consChunk 288 0x80000000074f1d0dac3d96598000000045cccdb378faa1108000000069b2cfaa9e2aa0ed <|
  consChunk 288 0x800000000c71d0766f101b278000000013b6b60d419e81e28000000026d80349588f310b <|
  consChunk 288 0x8000000004547a7c225425368000000008971c91fc911a6d80000000041eaae04cd361a2 <|
  consChunk 288 0x800000000361ac155b7663708000000000190ba396cd12d68000000005c2dcc3bb32c55f <|
  consChunk 288 0x80000000021735bbdf117a2d8000000001efabf4974f70928000000000a5ba95814a8397 <|
  consChunk 288 0x8000000000173869618dbf118000000003404160b5f6fe488000000000331fdf78c954ad <|
  consChunk 288 0x8000000000000004b8d21e3380000000000872359011033f80000000010ab9e9be12d2cd <|
  0x800000000009a108d51c1f478000000000099edc3e389bfa8000000000000000106ac2ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7472` pass. -/
theorem node7472_first : firstCheck 7472 node7472 = true := by
  cega

/-- The fields `13` to `24` of the node `7472` pass. -/
theorem node7472_second : fieldsCheck 13 12 7472 node7472 = true := by
  cega

/-- The stored value of the node `7473`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7473 : ℕ :=
  consChunk 288 0x7ffffffffffff77f00c44c627ffffffffffff54cb50c674a8000000000000a80df6b7e63 <|
  consChunk 288 0x7ffffffffffffc937a21c29a80000000000003b4a70a763d800000000000056229d7c59f <|
  consChunk 288 0x8000000000000220c23ed3397ffffffffffffef76db9018080000000000002fc3a16c29f <|
  consChunk 288 0x7fffffffffffff4d3b5044de80000000000001286975ee787ffffffffffffeafa7005d20 <|
  consChunk 288 0x80000000000000dc89a35ad880000000000000b7c6fdd3297ffffffffffffedfbbe6fc4e <|
  consChunk 288 0x800000000000002ffd3cda4f7fffffffffffff802626c6a97fffffffffffffeb516d214f <|
  consChunk 288 0x800000000000001d680c40127fffffffffffff927afb776c800000000000008510bdc7c8 <|
  consChunk 288 0x800000000000004cb75704e67fffffffffffffff5314d00780000000000000b53743e6c5 <|
  consChunk 288 0x80000003faf011ee432ced5d80000004b90f51f0a9a0fd3b8000000000000006b2d84df9 <|
  consChunk 288 0x800000008807902fc7b24ef180000001009dc0333a613dca800000025f93258e9c8f0b5c <|
  consChunk 288 0x80000000075af8e6d69b4a74800000004624d61a66b7708a800000006a0489dfadeb0bcf <|
  consChunk 288 0x800000000c735e1c214ff5d38000000013d144ae10e1455980000000272cd3ca36998dd7 <|
  consChunk 288 0x80000000045a8c14f97fa61e8000000008a3e4568fcd84cf80000000041fe67d23a09573 <|
  consChunk 288 0x8000000003672649184a1ea6800000000018c6cdf89d4b188000000005d4a08b6c2875d1 <|
  consChunk 288 0x8000000002136059058441708000000001eff13883113d568000000000a6f82b440332b6 <|
  consChunk 288 0x800000000017a1a3ddb5a7b78000000003460f68b4de97d7800000000033adc6f70bb2c8 <|
  consChunk 288 0x8000000000000004a292cb458000000000085706ac51fc4b80000000010faee5ac7e5b18 <|
  0x8000000000099d7bbcc10a468000000000099b55ee1cd0e88000000000000000103d4fdd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7473` pass. -/
theorem node7473_first : firstCheck 7473 node7473 = true := by
  cega

/-- The fields `13` to `24` of the node `7473` pass. -/
theorem node7473_second : fieldsCheck 13 12 7473 node7473 = true := by
  cega

/-- The stored value of the node `7474`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7474 : ℕ :=
  consChunk 288 0x7ffffffffffff791b9df4b5e7ffffffffffff56a021362a18000000000000a5ed5ccac45 <|
  consChunk 288 0x7ffffffffffffc9cafdf265f80000000000003acfd3f7c3b8000000000000558a596461e <|
  consChunk 288 0x800000000000021de35148357ffffffffffffef978adc89180000000000002f565b5e6ab <|
  consChunk 288 0x7fffffffffffff4f7fa62bc580000000000001244d1cba6c7ffffffffffffeb2356b2874 <|
  consChunk 288 0x80000000000000dc3c5d20ff80000000000000b6145c59dd7ffffffffffffee25b2b52a4 <|
  consChunk 288 0x800000000000002fbb0961cb7fffffffffffff807f50757e7fffffffffffffebea3658d0 <|
  consChunk 288 0x800000000000001dc47592727fffffffffffff9511c1ce7c80000000000000836457a31c <|
  consChunk 288 0x800000000000004dcbc2b2427fffffffffffffff5a320ab780000000000000b3863e71a5 <|
  consChunk 288 0x80000003ff0ee6b787a21f0f80000004be200d9aab4fa762800000000000000765a88625 <|
  consChunk 288 0x8000000088ca59f2c1483371800000010256eba55265954e8000000262c823838a1c7655 <|
  consChunk 288 0x800000000766dd4c8f31678680000000467ccdcb4776171e800000006a5762cdd2a24779 <|
  consChunk 288 0x800000000c751a9ac87e6a4d8000000013eca8edfabd90908000000027826508211ce026 <|
  consChunk 288 0x800000000460ae5eacb4da808000000008b063c0174fdfeb8000000004210c372f8c0641 <|
  consChunk 288 0x80000000036cdd2be29db1a180000000001882f39dd8bf988000000005e689dc3bda4248 <|
  consChunk 288 0x80000000020f9cecbbdffebd8000000001f03477ac6e8e4a8000000000a84b5e4e31e44f <|
  consChunk 288 0x8000000000180cec6ea9812880000000034b99d4360d2070800000000034420adf29c60c <|
  consChunk 288 0x80000000000000048cbeda6e800000000008411bebeeebb2800000000114c834b0ddd2a0 <|
  0x80000000000999e44ae2396480000000000997c52b0f8b21800000000000000010104538

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7474` pass. -/
theorem node7474_first : firstCheck 7474 node7474 = true := by
  cega

/-- The fields `13` to `24` of the node `7474` pass. -/
theorem node7474_second : fieldsCheck 13 12 7474 node7474 = true := by
  cega

/-- The stored value of the node `7475`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7475 : ℕ :=
  consChunk 288 0x7ffffffffffff7a48b59ae807ffffffffffff5874b01714e8000000000000a3cf2930ba9 <|
  consChunk 288 0x7ffffffffffffca5e573a0cc80000000000003a5499da30d800000000000054f070f02c8 <|
  consChunk 288 0x800000000000021af4e925cc7ffffffffffffefb89403c6180000000000002ee860a339e <|
  consChunk 288 0x7fffffffffffff51c5cb79938000000000000120380fe64a7ffffffffffffeb4c1009b09 <|
  consChunk 288 0x80000000000000dbe135ca1d80000000000000b4613cd4ff7ffffffffffffee505e2f095 <|
  consChunk 288 0x800000000000002f8297209b7fffffffffffff80d75705af7fffffffffffffec834167fe <|
  consChunk 288 0x800000000000001e20bd798c7fffffffffffff979d072ea38000000000000081b9f9e330 <|
  consChunk 288 0x800000000000004ed6598c447fffffffffffffff69f7d82580000000000000b1c6215918 <|
  consChunk 288 0x800000040335856dcaadae3480000004c33073594e587db28000000000000008147f71b8 <|
  consChunk 288 0x80000000898feb75fc8fc54b80000001041451038bb6d96a80000002660371646f36c15d <|
  consChunk 288 0x800000000772ca2c85283c478000000046d4b8042bc82e27800000006aab62618bb4abfc <|
  consChunk 288 0x800000000c770a44685d762b800000001408e3e61c3aa64d8000000027d8b5c51da205b5 <|
  consChunk 288 0x800000000466e16b6e08a70a8000000008bc9a8c7bf3959e8000000004221dcd9f113eef <|
  consChunk 288 0x800000000372d0aaf59b2e8f800000000018406641ac98458000000005f896b7635613df <|
  consChunk 288 0x80000000020bee56ea9d3c348000000001f075c88ef03ad68000000000a9b3d734599e99 <|
  consChunk 288 0x80000000001879f24b15e3eb800000000350dfd64d855ca5800000000034dcb93ab940d2 <|
  consChunk 288 0x80000000000000047754226180000000000830d91fab7c9e80000000011a05067eaaef5a <|
  0x8000000000099642f9cb4b94800000000009942a6ff7820680000000000000000fe3a22b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7475` pass. -/
theorem node7475_first : firstCheck 7475 node7475 = true := by
  cega

/-- The fields `13` to `24` of the node `7475` pass. -/
theorem node7475_second : fieldsCheck 13 12 7475 node7475 = true := by
  cega

/-- The stored value of the node `7476`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7476 : ℕ :=
  consChunk 288 0x7ffffffffffff7b7744b91c87ffffffffffff5a48f15a3378000000000000a1b36008fc5 <|
  consChunk 288 0x7ffffffffffffcaf1a931eac800000000000039d8c73af8680000000000005454eda8180 <|
  consChunk 288 0x8000000000000217f73795877ffffffffffffefd9f476acc80000000000002e79b848525 <|
  consChunk 288 0x7fffffffffffff540d766666800000000000011c2a7abe1d7ffffffffffffeb749dd18b6 <|
  consChunk 288 0x80000000000000db7829a0a080000000000000b2adae73cb7ffffffffffffee7bba61ea1 <|
  consChunk 288 0x800000000000002f5392d14c7fffffffffffff812e7de17d7fffffffffffffed1c58eeda <|
  consChunk 288 0x800000000000001e7c968c4b7fffffffffffff9a1c7d4c58800000000000008011a8358d <|
  consChunk 288 0x800000000000004fd6a421ae7fffffffffffffff8241c03e80000000000000aff787d011 <|
  consChunk 288 0x800000040763bb3ff587a44d80000004c8405f936afa66738000000000000008bf00e04d <|
  consChunk 288 0x800000008a5841ed4575bead8000000105d5eaab88906043800000026944fdea0860e3bb <|
  consChunk 288 0x80000000077ebefcdd760a4f80000000472c93e082d4c4ae800000006b008a67f67eb2aa <|
  consChunk 288 0x800000000c7930394af7f2e7800000001425f4d5eb5f259d80000000282fc1e2f96ed96a <|
  consChunk 288 0x80000000046d254143b9166d8000000008c887d422e611678000000004231ca2647a6f34 <|
  consChunk 288 0x800000000379006787644882800000000017ff7c694f303180000000060ac48acfcee45a <|
  consChunk 288 0x800000000208571d36b2ea8d8000000001f0b53a1fba8e6c8000000000ab3126dfa721d4 <|
  consChunk 288 0x800000000018e868119002c6800000000355e0a49ad0d05e8000000000357de062204d46 <|
  consChunk 288 0x800000000000000462508657800000000008269c4633a72f80000000011f645e5ecce012 <|
  0x8000000000099298232c797e8000000000099086171bb27680000000000000000fb765e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7476` pass. -/
theorem node7476_first : firstCheck 7476 node7476 = true := by
  cega

/-- The fields `13` to `24` of the node `7476` pass. -/
theorem node7476_second : fieldsCheck 13 12 7476 node7476 = true := by
  cega

/-- The stored value of the node `7477`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7477 : ℕ :=
  consChunk 288 0x7ffffffffffff7ca73dec08c7ffffffffffff5c1cd9cbec580000000000009f9a04a90a9 <|
  consChunk 288 0x7ffffffffffffcb84f04eb8e8000000000000395c5fe0e27800000000000053b7d7fbda9 <|
  consChunk 288 0x8000000000000214ea5b8d947ffffffffffffeffbaa0f39280000000000002e0a682d7a8 <|
  consChunk 288 0x7fffffffffffff56566840ad8000000000000118247820c57ffffffffffffeb9d02e69be <|
  consChunk 288 0x80000000000000db012cf8d580000000000000b0f9c38c4c7ffffffffffffeea7c19cca7 <|
  consChunk 288 0x800000000000002f2d9da71b7fffffffffffff81850bb9cd7fffffffffffffedb541582b <|
  consChunk 288 0x800000000000001ed7bbaee57fffffffffffff9c8fe2aa54800000000000007e6b6a05e3 <|
  consChunk 288 0x8000000000000050cc31dfdd7fffffffffffffffa2ee1b6e80000000000000ae1b0ce419 <|
  consChunk 288 0x800000040b9939036a7ab1a480000004cd4f94ba1d4eebfa800000000000000964ce81f0 <|
  consChunk 288 0x800000008b23525918ee5fc780000001079ba644e583cafe800000026c8ca15cbe0c5354 <|
  consChunk 288 0x80000000078abaae2ee813d18000000047845bafd065e2f5800000006b56d5d2969682a7 <|
  consChunk 288 0x800000000c7b8e4f270ff9b2800000001443d9185dcc5c9d800000002887822121420c68 <|
  consChunk 288 0x80000000047379d7ad4b66968000000008d429e67c925a0180000000042409a7e2b51f94 <|
  consChunk 288 0x80000000037f6bb30f00731b800000000017c0915ba3948a80000000061d101fdbb17c28 <|
  consChunk 288 0x800000000204d965e9cac2158000000001f0f2d28d97319f8000000000acc2cd26f2493d <|
  consChunk 288 0x8000000000195800049811f780000000035a9b6ff52b3ee7800000000036258ff1113216 <|
  consChunk 288 0x80000000000000044db1f5be80000000000822b9bbf9ab9c800000000124e511e51c7eb4 <|
  0x8000000000098ee3f15f681e8000000000098cd84b68452680000000000000000f8b8f96

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7477` pass. -/
theorem node7477_first : firstCheck 7477 node7477 = true := by
  cega

/-- The fields `13` to `24` of the node `7477` pass. -/
theorem node7477_second : fieldsCheck 13 12 7477 node7477 = true := by
  cega

/-- The stored value of the node `7478`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7478 : ℕ :=
  consChunk 288 0x7ffffffffffff7dd8945146e7ffffffffffff5df05e7b6c180000000000009d831a2a136 <|
  consChunk 288 0x7ffffffffffffcc1829c30e0800000000000038df66ecdb78000000000000531937cadc2 <|
  consChunk 288 0x8000000000000211ce6825ab7fffffffffffff01db2ebf1c80000000000002d9a756e91b <|
  consChunk 288 0x7fffffffffffff58a06aaaa7800000000000011426170b307ffffffffffffebc542e53b1 <|
  consChunk 288 0x80000000000000da7c2f746680000000000000af459173957ffffffffffffeed46ebe54a <|
  consChunk 288 0x800000000000002f104fe11d7fffffffffffff81db48ac7e7fffffffffffffee4dba5726 <|
  consChunk 288 0x800000000000001f31eedc467fffffffffffff9ef700686b800000000000007cc74a64c1 <|
  consChunk 288 0x8000000000000051b699b5fc7fffffffffffffffcbdce36f80000000000000ac314c8e1e <|
  consChunk 288 0x800000040fd595e84f8e4ee280000004d25dbd18a55a1718800000000000000a0589200d <|
  consChunk 288 0x800000008bf10ac67c6bf457800000010965667d3558a062800000026fda1fd047d6de79 <|
  consChunk 288 0x800000000796bbba9062dae38000000047dc055a45628fb1800000006bae39797e10bcb6 <|
  consChunk 288 0x800000000c7e253e42e223658000000014628c7f5676376c8000000028dfec833b8a96a4 <|
  consChunk 288 0x800000000479df1810817d848000000008df7e59820291e5800000000424e5690bc0fb5a <|
  consChunk 288 0x800000000386119b2de35b6b8000000000178403baa4dc3980000000062f75a9c023b5ac <|
  consChunk 288 0x80000000020177020ae0528d8000000001f12e90193a3eb98000000000ae6843f8247518 <|
  consChunk 288 0x800000000019c8691f941b2680000000035f0f688fed6eb5800000000036d3d904d5e428 <|
  consChunk 288 0x800000000000000439766be9800000000008257836f9984280000000012a85cbed667649 <|
  0x8000000000098b26535a19ce8000000000098920fc61985b80000000000000000f601e6f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7478` pass. -/
theorem node7478_first : firstCheck 7478 node7478 = true := by
  cega

/-- The fields `13` to `24` of the node `7478` pass. -/
theorem node7478_second : fieldsCheck 13 12 7478 node7478 = true := by
  cega

/-- The stored value of the node `7479`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7479 : ℕ :=
  consChunk 288 0x7ffffffffffff7f0b3ad31367ffffffffffff5fc3741109e80000000000009b6ea409546 <|
  consChunk 288 0x7ffffffffffffccab52df2da80000000000003861df7cf0e80000000000005279150aef7 <|
  consChunk 288 0x800000000000020ea36da4717fffffffffffff0400d3cfd780000000000002d29e4f68a6 <|
  consChunk 288 0x7fffffffffffff5aeb4b48b080000000000001102f6156077ffffffffffffebed61a91da <|
  consChunk 288 0x80000000000000d9e920e77980000000000000ad912f9f917ffffffffffffef01bcd9d9b <|
  consChunk 288 0x800000000000002efb3d010c7fffffffffffff82317beb0c7fffffffffffffeee581bcc5 <|
  consChunk 288 0x800000000000001f8af6a4cf7fffffffffffffa151a6f798800000000000007b25571ef9 <|
  consChunk 288 0x8000000000000052957a6e0e7ffffffffffffffffced47b980000000000000aa3ae4defe <|
  consChunk 288 0x80000004141857db38419f9780000004d76a7208a37b06b8800000000000000aa0d2cb75 <|
  consChunk 288 0x800000008cc155146046e893800000010b330723f5b501e580000002732d2fbf68452bb6 <|
  consChunk 288 0x8000000007a2c04ed47110ab80000000483383bfcb1b6c50800000006c06a633a0013395 <|
  consChunk 288 0x800000000c80f50a8345ff308000000014820a020a86f1b0800000002938f54ca6e19a30 <|
  consChunk 288 0x80000000048054e0d89e1f608000000008ea8249723f3d32800000000425b02a1a0e63c9 <|
  consChunk 288 0x80000000038cf102cf69963b8000000000174a33088f1c2f800000000641f0f18553fbf8 <|
  consChunk 288 0x8000000001fe31840452e0818000000001f1686bdf90e1a98000000000b0210cb6ff3396 <|
  consChunk 288 0x80000000001a394debce4f1c8000000003633bcce3369ef780000000003788cd7d96fb05 <|
  consChunk 288 0x8000000000000004259befc48000000000082f0d652b7008800000000130451350e252e1 <|
  0x800000000009875f03e2ec08800000000009855fe558530080000000000000000f3511a2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7479` pass. -/
theorem node7479_first : firstCheck 7479 node7479 = true := by
  cega

/-- The fields `13` to `24` of the node `7479` pass. -/
theorem node7479_second : fieldsCheck 13 12 7479 node7479 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
