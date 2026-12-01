/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0656
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5344` to `5351` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5344` to `5351`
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

* `node5344` to `node5351`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5344_first`, `_second` to `node5351_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5344`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5344 : ℕ :=
  consChunk 288 0x80000000000000041c7b50d1800000000000001097aff2f17fffffffffffffdb2970c7e3 <|
  consChunk 288 0x8000000000000002b41873d47ffffffffffffffbdb6f42be7ffffffffffffffb04a83391 <|
  consChunk 288 0x7ffffffffffffffe77ad94468000000000000001e95be1687ffffffffffffffdc672b656 <|
  consChunk 288 0x8000000000000000cf69c0cc7fffffffffffffff380b3e938000000000000001a57e55ec <|
  consChunk 288 0x7fffffffffffffff5fe484cf7fffffffffffffff64f648978000000000000000cc472786 <|
  consChunk 288 0x7fffffffffffffffcde369458000000000000000baef49f0800000000000000000bdf6a7 <|
  consChunk 288 0x7fffffffffffffffe4578ca280000000000000006eafa9607fffffffffffffffa634fb95 <|
  consChunk 288 0x7fffffffffffffffb132fc1d7fffffffffffffffea0443c37fffffffffffffff8996f929 <|
  consChunk 288 0x80000000000678075026252c8000000000fad415891e3f687ffffffffffffffffa563687 <|
  consChunk 288 0x8000000000000516c76edbdd800000000000308c1bb7b39780000000000030be5882c388 <|
  consChunk 288 0x800000000000134534505f64800000000000014d00f412e3800000000000099623e6a0a0 <|
  consChunk 288 0x800000000000014443a5620e80000000000000488f1f9fcb80000000000004e7f9d0e53c <|
  consChunk 288 0x80000000000000150e6850f8800000000000000cf854d2ec8000000000000005b6f0e94f <|
  consChunk 288 0x8000000000000009ee99f6a280000000000000024b6dfde080000000000000438523a17d <|
  consChunk 288 0x800000000000000a2667bf8d8000000000000029b913b5158000000000000001a543fdbc <|
  consChunk 288 0x80000000000000054e90277e8000000000000005599a8830800000000000000c942eaa4b <|
  consChunk 288 0x800000000000000207c1a7198000000000000002d8076bd8800000000000001399572334 <|
  0x800000000000a928a151e76a8000000000003e0ac6dd2c2080000000000000002fae95f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5344` pass. -/
theorem node5344_first : firstCheck 5344 node5344 = true := by
  cega

/-- The fields `13` to `24` of the node `5344` pass. -/
theorem node5344_second : fieldsCheck 13 12 5344 node5344 = true := by
  cega

/-- The stored value of the node `5345`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5345 : ℕ :=
  consChunk 288 0x80000000000000040ceb9fe780000000000000105335e4f77fffffffffffffdbaa362db1 <|
  consChunk 288 0x8000000000000002a94a8bdb7ffffffffffffffbeb9e36e97ffffffffffffffb18b81cda <|
  consChunk 288 0x7ffffffffffffffe7dd59cff8000000000000001e21b2b2a7ffffffffffffffdcf450d4b <|
  consChunk 288 0x8000000000000000cc34e8f47fffffffffffffff3b2b493e80000000000000019f07360a <|
  consChunk 288 0x7fffffffffffffff625ff0477fffffffffffffff675c82858000000000000000c9232964 <|
  consChunk 288 0x7fffffffffffffffcea8b4868000000000000000b80c67a9800000000000000000bf4289 <|
  consChunk 288 0x7fffffffffffffffe4bf565d80000000000000006cfab50d7fffffffffffffffa79bbcf7 <|
  consChunk 288 0x7fffffffffffffffb26c61f97fffffffffffffffea5d525f7fffffffffffffff8b6a607c <|
  consChunk 288 0x8000000000066b08a47978e18000000000f93d4a85ff89ad7ffffffffffffffffa6b6c4b <|
  consChunk 288 0x80000000000005130aa9456c8000000000003002951eb2c5800000000000309a0c368b1b <|
  consChunk 288 0x800000000000132b8d6b404880000000000001461f6c9f5480000000000009743a2bc164 <|
  consChunk 288 0x800000000000013fa4c787ff8000000000000047f4c0873780000000000004d816809a99 <|
  consChunk 288 0x8000000000000014a32a7414800000000000000c943eb8988000000000000005987e0bf2 <|
  consChunk 288 0x8000000000000009a5420eb8800000000000000249d1373d80000000000000423f9075c5 <|
  consChunk 288 0x8000000000000009e10bc60580000000000000292e14adf780000000000000019558f1f4 <|
  consChunk 288 0x800000000000000544e76c9f8000000000000005328de43a800000000000000c85d0d750 <|
  consChunk 288 0x8000000000000001ffa90e238000000000000002d3be735d80000000000000134cfb2136 <|
  0x800000000000a8d9cacc8f368000000000003dc9ffd7efd380000000000000002f7dd8d0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5345` pass. -/
theorem node5345_first : firstCheck 5345 node5345 = true := by
  cega

/-- The fields `13` to `24` of the node `5345` pass. -/
theorem node5345_second : fieldsCheck 13 12 5345 node5345 = true := by
  cega

/-- The stored value of the node `5346`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5346 : ℕ :=
  consChunk 288 0x8000000000000003fce8283080000000000000100f31a3e27fffffffffffffdc29d363fd <|
  consChunk 288 0x80000000000000029e1d5d507ffffffffffffffbfc1f5e3d7ffffffffffffffb2d12f558 <|
  consChunk 288 0x7ffffffffffffffe845917368000000000000001dacb37cd7ffffffffffffffdd86fa019 <|
  consChunk 288 0x8000000000000000c8d9690c7fffffffffffffff3e9247548000000000000001984357b9 <|
  consChunk 288 0x7fffffffffffffff650e42e37fffffffffffffff69b5ade28000000000000000c5c49e32 <|
  consChunk 288 0x7fffffffffffffffcf98f2818000000000000000b5140920800000000000000000dc6b8a <|
  consChunk 288 0x7fffffffffffffffe50cc7f880000000000000006b22ff9d7fffffffffffffffa8f9f9df <|
  consChunk 288 0x7fffffffffffffffb3ab1ec17fffffffffffffffea9bfd017fffffffffffffff8d4cf223 <|
  consChunk 288 0x8000000000065e421de4e5eb8000000000f7a8c7d474c40c7ffffffffffffffffa94e08a <|
  consChunk 288 0x800000000000050f191ed5ff8000000000002f7f28103f5f80000000000030739f3ff4f0 <|
  consChunk 288 0x800000000000131184655e428000000000000140042ade1980000000000009549faf2d6c <|
  consChunk 288 0x800000000000013b7a17a210800000000000004766cc9b3480000000000004c971304233 <|
  consChunk 288 0x800000000000001439437aa5800000000000000c417f96d780000000000000057e55897f <|
  consChunk 288 0x8000000000000009659c270d800000000000000248490dbe800000000000004122aa3aad <|
  consChunk 288 0x8000000000000009a6c545888000000000000028a47c9fd0800000000000000188d4267d <|
  consChunk 288 0x800000000000000537c8e046800000000000000510b0cbe7800000000000000c79efa9ee <|
  consChunk 288 0x8000000000000001f7b2bd6e8000000000000002cd5bd5848000000000000013055cdf31 <|
  0x800000000000a88b50ec8e0d8000000000003d89ac1411dd80000000000000002f4d48c8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5346` pass. -/
theorem node5346_first : firstCheck 5346 node5346 = true := by
  cega

/-- The fields `13` to `24` of the node `5346` pass. -/
theorem node5346_second : fieldsCheck 13 12 5346 node5346 = true := by
  cega

/-- The stored value of the node `5347`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5347 : ℕ :=
  consChunk 288 0x8000000000000003ec9b20da800000000000000fcbc8dbbb7fffffffffffffdca8266bd6 <|
  consChunk 288 0x800000000000000292b258347ffffffffffffffc0ccfb54b7ffffffffffffffb4193ba6a <|
  consChunk 288 0x7ffffffffffffffe8b1b9cf28000000000000001d3761beb7ffffffffffffffde1d4b815 <|
  consChunk 288 0x8000000000000000c563f0467fffffffffffffff422bc72b8000000000000001914b5293 <|
  consChunk 288 0x7fffffffffffffff67e0a90f7fffffffffffffff6c02c6098000000000000000c23c9b30 <|
  consChunk 288 0x7fffffffffffffffd0a8e1ab8000000000000000b20e22158000000000000000010e641b <|
  consChunk 288 0x7fffffffffffffffe5462371800000000000000069328e197fffffffffffffffaa508324 <|
  consChunk 288 0x7fffffffffffffffb4ecdc7d7fffffffffffffffeac679b97fffffffffffffff8f394b0d <|
  consChunk 288 0x80000000000651afb9ab450a8000000000f61697e28468387ffffffffffffffffacd7dd5 <|
  consChunk 288 0x800000000000050b23511ab08000000000002f015df5aef5800000000000304bad4dc8a5 <|
  consChunk 288 0x80000000000012f72bb3e682800000000000013aad910a408000000000000937324fb378 <|
  consChunk 288 0x8000000000000137be8ccf1e8000000000000046f17289cd80000000000004bbf7ee5846 <|
  consChunk 288 0x8000000000000013d0a59b8e800000000000000c03f7211480000000000000056b1100dd <|
  consChunk 288 0x8000000000000009302578bc8000000000000002475fddf480000000000000402e312ecf <|
  consChunk 288 0x8000000000000009785a3e9c80000000000000281c2042958000000000000001815430d1 <|
  consChunk 288 0x80000000000000052801964e8000000000000004f428cda8800000000000000c70aca3cf <|
  consChunk 288 0x8000000000000001efde16fd8000000000000002c573b6b88000000000000012c2357214 <|
  0x800000000000a83d06fc36038000000000003d49ae13056580000000000000002f1cfb66

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5347` pass. -/
theorem node5347_first : firstCheck 5347 node5347 = true := by
  cega

/-- The fields `13` to `24` of the node `5347` pass. -/
theorem node5347_second : fieldsCheck 13 12 5347 node5347 = true := by
  cega

/-- The stored value of the node `5348`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5348 : ℕ :=
  consChunk 288 0x8000000000000003dc4b3f8e800000000000000f893ecbcb7fffffffffffffdd24f1fe75 <|
  consChunk 288 0x8000000000000002874185327ffffffffffffffc1d744ed17ffffffffffffffb55fb889c <|
  consChunk 288 0x7ffffffffffffffe91ee060b8000000000000001cc2d12c97ffffffffffffffdeb428870 <|
  consChunk 288 0x8000000000000000c1e972fa7fffffffffffffff45d5ed4180000000000000018a485e0d <|
  consChunk 288 0x7fffffffffffffff6abe85e07fffffffffffffff6e4538b48000000000000000bea7b3d9 <|
  consChunk 288 0x7fffffffffffffffd1c5e4be8000000000000000af08064e80000000000000000149b8ac <|
  consChunk 288 0x7fffffffffffffffe5758ff78000000000000000673a1c017fffffffffffffffaba08c0c <|
  consChunk 288 0x7fffffffffffffffb62d8d9a7fffffffffffffffeae6eff77fffffffffffffff91266038 <|
  consChunk 288 0x8000000000064548eb3d72478000000000f486ddb47682777ffffffffffffffffb0ceb27 <|
  consChunk 288 0x800000000000050752fb2c5d8000000000002e87e22fc1d880000000000030230f922e40 <|
  consChunk 288 0x80000000000012dcac6535d28000000000000135f1fb36ea800000000000091b6de5e514 <|
  consChunk 288 0x800000000000013457df8d8c800000000000004699f844b180000000000004af616eb105 <|
  consChunk 288 0x8000000000000013695cd379800000000000000bda9357a980000000000000055f7785b4 <|
  consChunk 288 0x8000000000000009030831f0800000000000000247845379800000000000003f59c417ff <|
  consChunk 288 0x800000000000000953f929dc800000000000002794e82fd680000000000000017f4b64fb <|
  consChunk 288 0x800000000000000516fda45e8000000000000004dbcc2b23800000000000000c69a40bea <|
  consChunk 288 0x8000000000000001e82a7ff28000000000000002bcf411638000000000000012825463dc <|
  0x800000000000a7eed7f0baed8000000000003d09f7f4b49a80000000000000002eecfa3a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5348` pass. -/
theorem node5348_first : firstCheck 5348 node5348 = true := by
  cega

/-- The fields `13` to `24` of the node `5348` pass. -/
theorem node5348_second : fieldsCheck 13 12 5348 node5348 = true := by
  cega

/-- The stored value of the node `5349`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5349 : ℕ :=
  consChunk 288 0x8000000000000003cc4be1fc800000000000000f47e436b07fffffffffffffdd9feca164 <|
  consChunk 288 0x80000000000000027c0cf98b7ffffffffffffffc2dc7976c7ffffffffffffffb69ffd519 <|
  consChunk 288 0x7ffffffffffffffe9898ea4c8000000000000001c504946f7ffffffffffffffdf47e5161 <|
  consChunk 288 0x8000000000000000be827e2e7fffffffffffffff4968fa188000000000000001836b1d9d <|
  consChunk 288 0x7fffffffffffffff6d8aebef7fffffffffffffff707e9f748000000000000000bb279df4 <|
  consChunk 288 0x7fffffffffffffffd2da216a8000000000000000ac116c7f800000000000000001811614 <|
  consChunk 288 0x7fffffffffffffffe5a6de5b8000000000000000654d62b27fffffffffffffffaceb6c91 <|
  consChunk 288 0x7fffffffffffffffb76857517fffffffffffffffeb093cb47fffffffffffffff9309855d <|
  consChunk 288 0x8000000000063902727280f58000000000f2f9cbd9a5397a7ffffffffffffffffb4963aa <|
  consChunk 288 0x8000000000000503bf42205d8000000000002e10cb5ba76b8000000000002ffaadb690af <|
  consChunk 288 0x80000000000012c23c806ea88000000000000131855b4ac7800000000000090085eb5aa0 <|
  consChunk 288 0x800000000000013119feaddf80000000000000465a374f2580000000000004a33974bbd6 <|
  consChunk 288 0x800000000000001303999c28800000000000000bbdb6955b8000000000000005595730dc <|
  consChunk 288 0x8000000000000008da5fff7f800000000000000248806314800000000000003e95764a1a <|
  consChunk 288 0x8000000000000009350a918680000000000000270eeb6a10800000000000000180f16ebb <|
  consChunk 288 0x8000000000000005061ceaac8000000000000004c56ef83b800000000000000c63a85a4f <|
  consChunk 288 0x8000000000000001e09760748000000000000002b4b295d580000000000000124404bd3e <|
  0x800000000000a7a0bed19e8a8000000000003cca8684218780000000000000002ebd46a3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5349` pass. -/
theorem node5349_first : firstCheck 5349 node5349 = true := by
  cega

/-- The fields `13` to `24` of the node `5349` pass. -/
theorem node5349_second : fieldsCheck 13 12 5349 node5349 = true := by
  cega

/-- The stored value of the node `5350`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5350 : ℕ :=
  consChunk 288 0x8000000000000003bceab20e800000000000000f0804a34e7fffffffffffffde18d223a3 <|
  consChunk 288 0x800000000000000271524a797ffffffffffffffc3d88b81e7ffffffffffffffb7d5af9fa <|
  consChunk 288 0x7ffffffffffffffe9ee8c7d08000000000000001be0fc6637ffffffffffffffdfd514c00 <|
  consChunk 288 0x8000000000000000bb45d42d7fffffffffffffff4cbffc0480000000000000017ce0f1dc <|
  consChunk 288 0x7fffffffffffffff702af20f7fffffffffffffff72b0707b8000000000000000b7dbcf46 <|
  consChunk 288 0x7fffffffffffffffd3d1442e8000000000000000a938f796800000000000000001a82f15 <|
  consChunk 288 0x7fffffffffffffffe5e4f9098000000000000000637ec8027fffffffffffffffae325c7d <|
  consChunk 288 0x7fffffffffffffffb898a5447fffffffffffffffeb385fa37fffffffffffffff94d8c6b5 <|
  consChunk 288 0x8000000000062cd0cfa93c248000000000f16f983dcaff8f7ffffffffffffffffb79d6ca <|
  consChunk 288 0x80000000000005006faa26e58000000000002d9a0fec23ef8000000000002fd35bfc2d4a <|
  consChunk 288 0x80000000000012a813a40094800000000000012d0d692a6080000000000008e5979d4709 <|
  consChunk 288 0x800000000000012dd17040dc8000000000000046237a36688000000000000496fc97d537 <|
  consChunk 288 0x80000000000000129fb7eb95800000000000000ba15518c2800000000000000554413725 <|
  consChunk 288 0x8000000000000008b1796b7b8000000000000002496ac211800000000000003dcdaf370f <|
  consChunk 288 0x800000000000000915656adf80000000000000268a84a06e800000000000000182a0ca41 <|
  consChunk 288 0x8000000000000004f64f69758000000000000004aeaae578800000000000000c5cebe2dd <|
  consChunk 288 0x8000000000000001d924239b8000000000000002ad2f0fb2800000000000001205a18d21 <|
  0x800000000000a752bff4c06d8000000000003c8b5ba0ccba80000000000000002e8dde19

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5350` pass. -/
theorem node5350_first : firstCheck 5350 node5350 = true := by
  cega

/-- The fields `13` to `24` of the node `5350` pass. -/
theorem node5350_second : fieldsCheck 13 12 5350 node5350 = true := by
  cega

/-- The stored value of the node `5351`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5351 : ℕ :=
  consChunk 288 0x8000000000000003ae5ec275800000000000000ec9d502517fffffffffffffde8f73b6c4 <|
  consChunk 288 0x8000000000000002673d29b07ffffffffffffffc4c89bf7a7ffffffffffffffb8fdb7c60 <|
  consChunk 288 0x7ffffffffffffffea4b9298f8000000000000001b75c44e67ffffffffffffffe05948f9a <|
  consChunk 288 0x8000000000000000b8437ded7fffffffffffffff4fc0c92f800000000000000176ca213f <|
  consChunk 288 0x7fffffffffffffff728b83967fffffffffffffff74dbb7ed8000000000000000b4daaffa <|
  consChunk 288 0x7fffffffffffffffd49ce04a8000000000000000a6890723800000000000000001b65fd9 <|
  consChunk 288 0x7fffffffffffffffe6378e1b800000000000000061db646d7fffffffffffffffaf76364b <|
  consChunk 288 0x7fffffffffffffffb9bb2a607fffffffffffffffeb7c20787fffffffffffffff968d1300 <|
  consChunk 288 0x80000000000620aabdeb1a968000000000efe86f70bb324c7ffffffffffffffffb97da6f <|
  consChunk 288 0x80000000000004fd66e1e89c8000000000002d2203f3736d8000000000002fadc102ec48 <|
  consChunk 288 0x800000000000128e6009b2ea80000000000001283d21bafe80000000000008c9e519910f <|
  consChunk 288 0x800000000000012a51bfdedc8000000000000045e6ee620e800000000000048a3b5d5dfd <|
  consChunk 288 0x80000000000000123e302ce0800000000000000b79fbd0ec80000000000000054bcd631d <|
  consChunk 288 0x80000000000000088474c60b8000000000000002492b1771800000000000003cf12bec3c <|
  consChunk 288 0x8000000000000008ef7ad10d80000000000000260845f01880000000000000018092506d <|
  consChunk 288 0x8000000000000004e8211197800000000000000495b6b58e800000000000000c53a31913 <|
  consChunk 288 0x8000000000000001d1d037628000000000000002a6a3d00b8000000000000011c60dcaf9 <|
  0x800000000000a704ea15fe168000000000003c4c807357ab80000000000000002e5eb87c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5351` pass. -/
theorem node5351_first : firstCheck 5351 node5351 = true := by
  cega

/-- The fields `13` to `24` of the node `5351` pass. -/
theorem node5351_second : fieldsCheck 13 12 5351 node5351 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
