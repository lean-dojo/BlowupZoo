/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0863
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7000` to `7007` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7000` to `7007`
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

* `node7000` to `node7007`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7000_first`, `_second` to `node7007_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7000`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7000 : ℕ :=
  consChunk 288 0x8000000000002a9c6fb719c9800000000000394088a348427fffffffffffd7b9fe3a596b <|
  consChunk 288 0x8000000000000f6c7f736c5b7fffffffffffe6a79007671b7fffffffffffeb0bddad2cb8 <|
  consChunk 288 0x7ffffffffffff3bbd2b77d28800000000000029fa289b54f7ffffffffffff2853c3b8070 <|
  consChunk 288 0x7ffffffffffffde1d46c6c517ffffffffffff4b15ac79297800000000000051f71306b4a <|
  consChunk 288 0x7ffffffffffff82320b720667ffffffffffffe26ad5a00cc800000000000032088f5465a <|
  consChunk 288 0x8000000000000031b63d51b680000000000001abd8b1a4d680000000000002aaccc4fab0 <|
  consChunk 288 0x7ffffffffffffc7156cf784380000000000005da9c1d631f7fffffffffffff73e7da415d <|
  consChunk 288 0x7ffffffffffffc94fe7b1d3d80000000000000e237c445d07fffffffffffff7b847c400f <|
  consChunk 288 0x8000000078e47fe1d0e53d1a800000002bf43440647e1d607fffffffffffffee9d9ca26a <|
  consChunk 288 0x80000000123dc508009fcecb80000000126a4e7367ef44358000000030f456984d50ba2c <|
  consChunk 288 0x80000000009095996443291e800000000690e596c2cb46068000000007abc991b2ce5b3e <|
  consChunk 288 0x80000000018971ed7b5e5ec080000000023db50f14a497e380000000033d54e6e5bbedbc <|
  consChunk 288 0x80000000003f1b1aa676722b800000000101fb205ca0b78180000000001ce1c3330c043c <|
  consChunk 288 0x80000000005b92c242c6c47680000000001d7bea0b0cbed38000000000987e85349f67ad <|
  consChunk 288 0x80000000004676ae43a2072280000000001b7b1a350070428000000000246cec25982c2e <|
  consChunk 288 0x80000000000c064551ea973b800000000031481d854e0c97800000000027ed2e4c245cb3 <|
  consChunk 288 0x800000000000061c7931fd0e80000000000a47131b9e280780000000001fa0f29d0d4814 <|
  0x800000000004d6549679bc5c80000000000506e4e4e7217e8000000000000001cd1a5e2a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7000` pass. -/
theorem node7000_first : firstCheck 7000 node7000 = true := by
  cega

/-- The fields `13` to `24` of the node `7000` pass. -/
theorem node7000_second : fieldsCheck 13 12 7000 node7000 = true := by
  cega

/-- The stored value of the node `7001`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7001 : ℕ :=
  consChunk 288 0x8000000000002cb70ac3bec38000000000003cab83c0b1927fffffffffffd5f22fcd675c <|
  consChunk 288 0x8000000000001067ada10bba7fffffffffffe570a66c401f7fffffffffffe9ae084854e5 <|
  consChunk 288 0x7ffffffffffff3096a0e1a5380000000000002eca158afd57ffffffffffff1e92ff33857 <|
  consChunk 288 0x7ffffffffffffdf8f13e54c97ffffffffffff427f90ac74c8000000000000566eedbf8e9 <|
  consChunk 288 0x7ffffffffffff7bc606e07377ffffffffffffe013049f6208000000000000338d95b205c <|
  consChunk 288 0x800000000000004004410ead80000000000001d0614238cb80000000000002b3df516464 <|
  consChunk 288 0x7ffffffffffffc594ab68201800000000000062277ef2b997fffffffffffff637e548711 <|
  consChunk 288 0x7ffffffffffffc6d9ac90da180000000000000d78e729ded7fffffffffffff6b1285a929 <|
  consChunk 288 0x800000007dbb21eaa128164a800000002e0938594c8205057fffffffffffffdf7d54e15a <|
  consChunk 288 0x800000001301a65b6d22740680000000131cc632eca39d0f8000000032fa3a0fae569058 <|
  consChunk 288 0x8000000000962720fbe54a1f8000000006d556eebf8d05618000000007f8b506dc45f7e3 <|
  consChunk 288 0x80000000019aa40394f2b3d3800000000254121c650152f480000000035f82d7d1e8c074 <|
  consChunk 288 0x8000000000417b9c1be9f77580000000010b974b1765e51080000000001cd3cefebcf8f0 <|
  consChunk 288 0x80000000005eccd6bfb710c080000000001e644fedc52e9c80000000009ff18d0335e75e <|
  consChunk 288 0x80000000004a2297ff8d511b80000000001c61de1551907f8000000000259e094ecfe4e6 <|
  consChunk 288 0x80000000000c3bc081d5d787800000000032c4e5824e7ad4800000000029622567aa4f9d <|
  consChunk 288 0x800000000000065a815fd6a080000000000a6e8a40bf55d48000000000212f8896c8b508 <|
  0x800000000004f12dd833e69a80000000000522674203e1a18000000000000001d7d01aef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7001` pass. -/
theorem node7001_first : firstCheck 7001 node7001 = true := by
  cega

/-- The fields `13` to `24` of the node `7001` pass. -/
theorem node7001_second : fieldsCheck 13 12 7001 node7001 = true := by
  cega

/-- The stored value of the node `7002`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7002 : ℕ :=
  consChunk 288 0x8000000000002ee49bbcdac9800000000000403963d31d1e7fffffffffffd41e68a79bd1 <|
  consChunk 288 0x800000000000116e1ace18c67fffffffffffe42fb279710d7fffffffffffe840fe38efc5 <|
  consChunk 288 0x7ffffffffffff24f653f9e73800000000000033e018be6cb7ffffffffffff148ef172203 <|
  consChunk 288 0x7ffffffffffffe1321cb0afc7ffffffffffff39999a6bb2b80000000000005b07fcea111 <|
  consChunk 288 0x7ffffffffffff7518c8981167ffffffffffffdd9cfd8b4988000000000000350ad05c245 <|
  consChunk 288 0x800000000000004fc89e4ab780000000000001f6cd03703680000000000002bbed782a8e <|
  consChunk 288 0x7ffffffffffffc419d67c0ab800000000000066cda1fdec57fffffffffffff52238d25f5 <|
  consChunk 288 0x7ffffffffffffc451d17cc7d80000000000000cb1d57644e7fffffffffffff59a3dc84b8 <|
  consChunk 288 0x8000000082d6c98e066a2c8b80000000303f63df2b1740f47fffffffffffffcec6ae5cee <|
  consChunk 288 0x8000000013d081b1c42e7e988000000013d8e7dcc813b00680000000351c4bae6f2ef3ff <|
  consChunk 288 0x80000000009c140d27af6d9080000000071d9ab8a3042f16800000000849cb8abff2e3a6 <|
  consChunk 288 0x8000000001acb38b8d1711d080000000026bb0d6ea0f08af80000000038387b1c577b124 <|
  consChunk 288 0x800000000043ff6289e81c2f800000000115b7f4d0dac51f80000000001cc5384acf8393 <|
  consChunk 288 0x800000000062347389adf52680000000001f55b5a4e819f28000000000a7cab4ec63ffcc <|
  consChunk 288 0x80000000004dffd270247b6a80000000001d55a51b8bb4ff800000000026defe380fc291 <|
  consChunk 288 0x80000000000c717b072d57a680000000003454605cbb8d8480000000002ae2f26ef18ec7 <|
  consChunk 288 0x800000000000069b65e0ded680000000000a966472c408a4800000000022d3781c7fb128 <|
  0x8000000000050cb231cde27a8000000000053e8bc94130c68000000000000001e2d9d524

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7002` pass. -/
theorem node7002_first : firstCheck 7002 node7002 = true := by
  cega

/-- The fields `13` to `24` of the node `7002` pass. -/
theorem node7002_second : fieldsCheck 13 12 7002 node7002 = true := by
  cega

/-- The stored value of the node `7003`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7003 : ℕ :=
  consChunk 288 0x8000000000003124f2ecab2980000000000043ea1a8162e57fffffffffffd23f95734911 <|
  consChunk 288 0x800000000000127ffa5427f67fffffffffffe2e4f6533fa87fffffffffffe6c4933c5739 <|
  consChunk 288 0x7ffffffffffff18da5eff20c8000000000000393eb7d03aa7ffffffffffff0a4ba175bb0 <|
  consChunk 288 0x7ffffffffffffe30a6f3238d7ffffffffffff3063b66c39a80000000000005fc045e3e2c <|
  consChunk 288 0x7ffffffffffff6e2999bd7457ffffffffffffdb0806ea7868000000000000367cfbf1163 <|
  consChunk 288 0x800000000000006123e9d952800000000000021f27f2b6c880000000000002c2cc5b4e29 <|
  consChunk 288 0x7ffffffffffffc2a7699e74d80000000000006b9bf5d0fc67fffffffffffff3fd020cee7 <|
  consChunk 288 0x7ffffffffffffc1b91ca9e3380000000000000bcb931083c7fffffffffffff472fa4040b <|
  consChunk 288 0x80000000883c92744facb070800000003299a6522e765c4d7fffffffffffffbc57a0e803 <|
  consChunk 288 0x8000000014ab36610392f3c680000000149f6179d60e972b80000000375cb0c11b4fec26 <|
  consChunk 288 0x8000000000a262eda2c5102980000000076a011f43755d9d80000000089f54b9a4194ed1 <|
  consChunk 288 0x8000000001bfacfcc835f57a800000000284ac1112b3dc028000000003a981e54c5224f4 <|
  consChunk 288 0x800000000046a956f3ce2f9a8000000001206868260feaee80000000001cb6d403d4404f <|
  consChunk 288 0x800000000065cd55854ffffe80000000002050fc7674cf0d8000000000b00f7bba0c2ec7 <|
  consChunk 288 0x80000000005210e66bf8727880000000001e57a15fe465938000000000283119a59e143b <|
  consChunk 288 0x80000000000ca7a36fae197a800000000035f825dc336d3080000000002c702709a8c788 <|
  consChunk 288 0x80000000000006df4afa675780000000000abed51cbc4c918000000000248e203a6009cb <|
  0x80000000000528e30f797c4f8000000000055b52d136f1348000000000000001ee3a951d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7003` pass. -/
theorem node7003_first : firstCheck 7003 node7003 = true := by
  cega

/-- The fields `13` to `24` of the node `7003` pass. -/
theorem node7003_second : fieldsCheck 13 12 7003 node7003 = true := by
  cega

/-- The stored value of the node `7004`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7004 : ℕ :=
  consChunk 288 0x8000000000003377b4006bbe80000000000047bd4df91d2f7fffffffffffd056e67fcebe <|
  consChunk 288 0x800000000000139d7192908b7fffffffffffe190d34e64497fffffffffffe538b2e16cb7 <|
  consChunk 288 0x7ffffffffffff0c417a212d180000000000003ee854560607fffffffffffeffce5034820 <|
  consChunk 288 0x7ffffffffffffe51c58e31617ffffffffffff26de62247fb800000000000064952ad6e42 <|
  consChunk 288 0x7ffffffffffff66f81efdffd7ffffffffffffd85387b7e98800000000000037e0520668c <|
  consChunk 288 0x80000000000000743984c47e80000000000002497be95b8180000000000002c84c6527ec <|
  consChunk 288 0x7ffffffffffffc14033bc28480000000000007091f351c217fffffffffffff2c7d9b27d5 <|
  consChunk 288 0x7ffffffffffffbf10939d64b80000000000000ac3370c6bd7fffffffffffff33ade1e27d <|
  consChunk 288 0x800000008df229403601270280000000351b555f4761da767fffffffffffffa80bcb4242 <|
  consChunk 288 0x800000001592c02a49a3b1cc800000001570f36ca811d40d8000000039bdd1993fe8a47f <|
  consChunk 288 0x8000000000a91ad97001aa0c8000000007bae4f810e8feec8000000008f99f575073190d <|
  consChunk 288 0x8000000001d39e00112918ef80000000029f2243226ae89b8000000003d192ec329a74a0 <|
  consChunk 288 0x8000000000497cb680187bc980000000012bb58aaa23ca0e80000000001ca9a07388c2b0 <|
  consChunk 288 0x8000000000699bb048b83c5a800000000021572b61c440058000000000b8c5cff68d2b4e <|
  consChunk 288 0x80000000005658956d63f97380000000001f692bd58cacdb80000000002995da5329bcf3 <|
  consChunk 288 0x80000000000cde755d7641f6800000000037b204c57727f980000000002e0a7211092a8a <|
  consChunk 288 0x80000000000007265679783280000000000ae81aaf313bbc800000000026610b5d2b533c <|
  0x80000000000545c17df975bd80000000000578bc34e5a3df8000000000000001f9f57c72

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7004` pass. -/
theorem node7004_first : firstCheck 7004 node7004 = true := by
  cega

/-- The fields `13` to `24` of the node `7004` pass. -/
theorem node7004_second : fieldsCheck 13 12 7004 node7004 = true := by
  cega

/-- The stored value of the node `7005`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7005 : ℕ :=
  consChunk 288 0x80000000000035dc4d92df358000000000004bb24a1f47bd7fffffffffffce65daf840a0 <|
  consChunk 288 0x80000000000014c6945794b17fffffffffffe033cfa2fb877fffffffffffe39d65f8e9e0 <|
  consChunk 288 0x7fffffffffffeff2b240b7f9800000000000044df1b3a3d27fffffffffffef51daf45bf0 <|
  consChunk 288 0x7ffffffffffffe76c64e41c27ffffffffffff1d0acb50665800000000000069834c0d3b1 <|
  consChunk 288 0x7ffffffffffff5f846e2bb397ffffffffffffd57f0f6bc6e800000000000039307588c38 <|
  consChunk 288 0x80000000000000892ff682a08000000000000275cfefed1680000000000002cc38f16a2b <|
  consChunk 288 0x7ffffffffffffbfe75eaef17800000000000075aeb18bc707fffffffffffff1826b6bb04 <|
  consChunk 288 0x7ffffffffffffbc59848cd88800000000000009959faaea77fffffffffffff1f17e30cea <|
  consChunk 288 0x8000000093fde6b5e9431e6f8000000037c840415968fc2d7fffffffffffff91bc62f16c <|
  consChunk 288 0x8000000016883ca9b6a2bae680000000164e73fffd5efb97800000003c4265ee9377d6cd <|
  consChunk 288 0x8000000000b04383771b4ad4800000000810ade287b3afa680000000095902b7bfe64ba3 <|
  consChunk 288 0x8000000001e895b8117309568000000002bb364d2795e6608000000003fbdfeaf3e29a54 <|
  consChunk 288 0x80000000004c7d1f55c0d604800000000137ae329c87bc0380000000001c9eca90c99f3c <|
  consChunk 288 0x80000000006da44462d0b6588000000000226974b9ac8f7c8000000000c1f42bb1ef8e0e <|
  consChunk 288 0x80000000005ad9e9c944c5cb8000000000208bca4e48e68980000000002b0efa2be4b2c8 <|
  consChunk 288 0x80000000000d163b4975a2d7800000000039840d3246775080000000002fb2a61a123ae3 <|
  consChunk 288 0x8000000000000770afafdeb880000000000b127f5a679b518000000000284df9b6f1cb4d <|
  0x800000000005634de4b5149380000000000596c70db106518000000000000002060dc5b6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7005` pass. -/
theorem node7005_first : firstCheck 7005 node7005 = true := by
  cega

/-- The fields `13` to `24` of the node `7005` pass. -/
theorem node7005_second : fieldsCheck 13 12 7005 node7005 = true := by
  cega

/-- The stored value of the node `7006`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7006 : ℕ :=
  consChunk 288 0x8000000000003851efc96eab8000000000004fc7f00a21017fffffffffffcc6e4d51304f <|
  consChunk 288 0x80000000000015fb60eb01067fffffffffffdece9cb29e627fffffffffffe1f2d89769bc <|
  consChunk 288 0x7fffffffffffef197ce6216580000000000004b24f1ccf277fffffffffffeea421c0b41c <|
  consChunk 288 0x7ffffffffffffe9ff59d7fd47ffffffffffff12eaf25b24680000000000006e866730c75 <|
  consChunk 288 0x7ffffffffffff57cf25bbf067ffffffffffffd28a5f4213580000000000003a685e2edd5 <|
  consChunk 288 0x80000000000000a031440a3980000000000002a4277d9e3f80000000000002ce57edbc60 <|
  consChunk 288 0x7ffffffffffffbea0776ee3f80000000000007af0d49f11d7fffffffffffff02c7a70652 <|
  consChunk 288 0x7ffffffffffffb995907b28e8000000000000083f6e9fa007fffffffffffff0968ad4b81 <|
  consChunk 288 0x800000009a66f0bf75c1db7b800000003aa4c70a33a37a3e7fffffffffffff7940209eef <|
  consChunk 288 0x80000000178cf1a3d8babdec800000001738d38ab07d0850800000003eed8351db6090a3 <|
  consChunk 288 0x8000000000b7e55312fd44a980000000086bd2ad0286c91e8000000009bde05c594f606b <|
  consChunk 288 0x8000000001fea518498171268000000002d91049bf0497428000000004289268da96c988 <|
  consChunk 288 0x80000000004faea07ec20ae480000000014463822703136480000000001c97b102db7f5b <|
  consChunk 288 0x800000000071ec77949de3e9800000000023893cf6a6429f8000000000cba1b6ebb26852 <|
  consChunk 288 0x80000000005f984af3665e04800000000021c136d55deab880000000002c9e787130f9fa <|
  consChunk 288 0x80000000000d4f502bf2b09f80000000003b709b760162e880000000003169c17645386d <|
  consChunk 288 0x80000000000007be7f6d112b80000000000b3e59f1e9bf4680000000002a56edf0aaabb0 <|
  0x80000000000581880ee4ae8c800000000005b571b76285a980000000000000021286c3f5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7006` pass. -/
theorem node7006_first : firstCheck 7006 node7006 = true := by
  cega

/-- The fields `13` to `24` of the node `7006` pass. -/
theorem node7006_second : fieldsCheck 13 12 7006 node7006 = true := by
  cega

/-- The stored value of the node `7007`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7007 : ℕ :=
  consChunk 288 0x8000000000003ad7820f382580000000000053fca3b924fd7fffffffffffca7280e38f82 <|
  consChunk 288 0x800000000000173bbbc50d997fffffffffffdd621dd4e3e57fffffffffffe03960a1b368 <|
  consChunk 288 0x7fffffffffffee3890d74f87800000000000051bb60e8d877fffffffffffedf45dea027e <|
  consChunk 288 0x7ffffffffffffecda37afa857ffffffffffff0881cf076ae8000000000000739935182d6 <|
  consChunk 288 0x7ffffffffffff4fd985ba5527ffffffffffffcf7574e50be80000000000003b82437cffa <|
  consChunk 288 0x80000000000000b96b3d5cdd80000000000002d481a7377880000000000002ce696e3a38 <|
  consChunk 288 0x7ffffffffffffbd6f77390ad800000000000080567bc52157ffffffffffffeec5e6edc09 <|
  consChunk 288 0x7ffffffffffffb6c6b61b9bc800000000000006bd05f05c17ffffffffffffef29d7ad593 <|
  consChunk 288 0x80000000a13562a8af7e20d5800000003db5f6a80cf5c0cb7fffffffffffff5e6b27d798 <|
  consChunk 288 0x8000000018a25455d83050058000000018312149021ff3328000000041c2ae19c44197c4 <|
  consChunk 288 0x8000000000c009822f9eae338000000008ccdc0500a314a7800000000a28a5d22a8b03cc <|
  consChunk 288 0x800000000215df4de50f95f08000000002f8de7111b5dddb800000000457d9243778d541 <|
  consChunk 288 0x80000000005315cda4b4a74f800000000151e946db70064580000000001c95e47237d069 <|
  consChunk 288 0x8000000000767a6f4d4b24c2800000000024b823051946b68000000000d5d67232c96f81 <|
  consChunk 288 0x80000000006497967715d88c8000000000230b68b9a94bbf80000000002e46a20aef5a8c <|
  consChunk 288 0x80000000000d8a20e827d34e80000000003d7a63995a2c9280000000003330f7ff3e7a70 <|
  consChunk 288 0x800000000000080feff239a680000000000b6c0f17948a0080000000002c7e3c88ab2978 <|
  0x800000000005a06ef7c6b167800000000005d62f2bd38c7980000000000000021f63e1f0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7007` pass. -/
theorem node7007_first : firstCheck 7007 node7007 = true := by
  cega

/-- The fields `13` to `24` of the node `7007` pass. -/
theorem node7007_second : fieldsCheck 13 12 7007 node7007 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
