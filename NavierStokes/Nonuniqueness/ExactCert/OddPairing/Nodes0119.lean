/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0107
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `952` to `959` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `952` to `959`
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

* `node0952` to `node0959`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0952_first`, `_second` to `node0959_first`, `_second`: the two tests of a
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

/-- The stored value of the node `952`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0952 : ℕ :=
  consChunk 288 0x800000000000cb3fe12e38c2800000000002ba4f4dd89a667ffffffffffce3d186d7af4f <|
  consChunk 288 0x8000000000005f7ff098d8287fffffffffff3ef67ed908297fffffffffff555d26245800 <|
  consChunk 288 0x7fffffffffffb376b411ed2b800000000000237eb8dda45c7fffffffffff963cbda46fd1 <|
  consChunk 288 0x8000000000000539b6f3d9517fffffffffffba9a8da7adee8000000000002d3d3ce0c202 <|
  consChunk 288 0x7fffffffffffcac82e8bcbe47fffffffffffec43d3f3d0128000000000000e85c7b369f6 <|
  consChunk 288 0x8000000000000a4f7c94966d80000000000012ec2c3baed48000000000000183f4e92194 <|
  consChunk 288 0x7ffffffffffffc98623cbc2a800000000000230f8857ab4a7ffffffffffff435afda4659 <|
  consChunk 288 0x7fffffffffffee8a9ea9a0ae7ffffffffffff3cf7d1b13d07ffffffffffff5a1c0160c68 <|
  consChunk 288 0x80000000019325a11be7e1ed8000000002164abe9d0d62827ffffffffffff95757cde860 <|
  consChunk 288 0x80000000003f299b08b3934d80000000007ad33860706d3f8000000000c4e9d1c68288b8 <|
  consChunk 288 0x80000000005baa32a2b7b3bf80000000000f045e6581e8a4800000000016e1b6334e1061 <|
  consChunk 288 0x80000000005b49878dedfc03800000000016bfe98574256180000000000764d844c5948e <|
  consChunk 288 0x80000000000555dba479d832800000000010d45605636834800000000064bb825216b5ac <|
  consChunk 288 0x80000000000a83c954b5e2c18000000000102335f810b92380000000002fba453d75d352 <|
  consChunk 288 0x80000000001abd0f418d91b8800000000005b498887071e4800000000011526aa1d56a28 <|
  consChunk 288 0x80000000000b00b9e7665b538000000000068c3df0b152ee80000000001309a4ff2414a1 <|
  consChunk 288 0x8000000000005122ca822bc08000000000059e4514ab8ded800000000001e56303470244 <|
  0x800000000000a94872ebd629800000000005d691f3ba34358000000000000009a6e56012

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `952` pass. -/
theorem node0952_first : firstCheck 952 node0952 = true := by
  cega

/-- The fields `13` to `24` of the node `952` pass. -/
theorem node0952_second : fieldsCheck 13 12 952 node0952 = true := by
  cega

/-- The stored value of the node `953`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0953 : ℕ :=
  consChunk 288 0x800000000000c8592a5ee304800000000002ad02db3735e87ffffffffffcf0d7e2f578b3 <|
  consChunk 288 0x8000000000005d015c5d393e7fffffffffff4198a3abc4b67fffffffffff59202ac24071 <|
  consChunk 288 0x7fffffffffffb579ccc1434780000000000022b3a3b14b837fffffffffff974bfff5a9f1 <|
  consChunk 288 0x800000000000048212a73eb57fffffffffffbc10ed3e92b48000000000002d0558dfb1e5 <|
  consChunk 288 0x7fffffffffffcba3190903547fffffffffffecbe768e60348000000000000ec2697c587b <|
  consChunk 288 0x8000000000000a19616335368000000000001240b9547b6b80000000000001e782214058 <|
  consChunk 288 0x7ffffffffffffc37889771de80000000000022f8c7bc54c77ffffffffffff4856669a3ed <|
  consChunk 288 0x7fffffffffffee3e9fd4d8827ffffffffffff427d6906cfa7ffffffffffff65dd517cb5d <|
  consChunk 288 0x80000000019659bfc100b9ad80000000021b1e364ab454917ffffffffffff934d5328cca <|
  consChunk 288 0x8000000000413c79618fa45f80000000007cf73857fd6ff38000000000c6de14f2891860 <|
  consChunk 288 0x80000000005b1b5582a791268000000000102aeb1d2930d68000000000185d239a168041 <|
  consChunk 288 0x80000000005962f07935a465800000000015379f0f48ea76800000000006a107df27ed93 <|
  consChunk 288 0x8000000000057a32153e121580000000000ff09a423e19a780000000006757f4511ecded <|
  consChunk 288 0x80000000000ae979650469b5800000000010f50e0ff818a180000000002f33774c399d0e <|
  consChunk 288 0x80000000001b830d6c84a8ff800000000005cfcf1d324f30800000000011021b22571c55 <|
  consChunk 288 0x80000000000b7023c40a55cd80000000000719a054c154b3800000000014006b0d07c6bb <|
  consChunk 288 0x8000000000004fb268d0e763800000000005a7195cdd168f800000000002452ca8289311 <|
  0x800000000000a9667b26e0d3800000000005ceb87f5fa091800000000000000997ced484

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `953` pass. -/
theorem node0953_first : firstCheck 953 node0953 = true := by
  cega

/-- The fields `13` to `24` of the node `953` pass. -/
theorem node0953_second : fieldsCheck 13 12 953 node0953 = true := by
  cega

/-- The stored value of the node `954`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0954 : ℕ :=
  consChunk 288 0x800000000000c55bd90dedc78000000000029fa449e4a2977ffffffffffcfe187802db6e <|
  consChunk 288 0x8000000000005a869dd8e4dd7fffffffffff444eb9158be87fffffffffff5cdfef04a3f2 <|
  consChunk 288 0x7fffffffffffb77eb67e669480000000000021ebdea167b17fffffffffff9867c5903ef9 <|
  consChunk 288 0x80000000000003d50eaa5f157fffffffffffbd936bfbef718000000000002cccc69bde42 <|
  consChunk 288 0x7fffffffffffcc8bf573f4fb7fffffffffffed37badc676d8000000000000f023d72b652 <|
  consChunk 288 0x80000000000009da5a54f0c0800000000000119af028dc7980000000000002486f353042 <|
  consChunk 288 0x7ffffffffffffbd9963ecdbf80000000000022d3f44289227ffffffffffff4d3a0d36489 <|
  consChunk 288 0x7fffffffffffedfa902c79927ffffffffffff4849823caf87ffffffffffff711f31994b6 <|
  consChunk 288 0x800000000199426be0ff0dd780000000021f93905667aa987ffffffffffff91815729864 <|
  consChunk 288 0x80000000004349faab0ce8d380000000007f04dc1e5d3cdb8000000000c8af14e9e2c3a6 <|
  consChunk 288 0x80000000005a6ddf2fe5fd5d8000000000115bb2ba474a74800000000019decf4c85a207 <|
  consChunk 288 0x80000000005758149f4b3251800000000013b4feb86f77c2800000000005e9b4a584c98e <|
  consChunk 288 0x8000000000059c1475dd198480000000000f100681b8b1d1800000000069c81454317168 <|
  consChunk 288 0x80000000000b48adf730c6aa800000000011c638922c7c9580000000002e8d1a3c7ea70e <|
  consChunk 288 0x80000000001c34b8f921e4e9800000000005e8ddad299f07800000000010a8118568b669 <|
  consChunk 288 0x80000000000be81e0832464e800000000007a6078dbe3c76800000000014fb22a01a2315 <|
  consChunk 288 0x8000000000004e3dfb00e476800000000005b48f004bd691800000000002ac1e2c09531f <|
  0x800000000000a97de808c17c800000000005c62286cba9bb800000000000000987d8dcc0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `954` pass. -/
theorem node0954_first : firstCheck 954 node0954 = true := by
  cega

/-- The fields `13` to `24` of the node `954` pass. -/
theorem node0954_second : fieldsCheck 13 12 954 node0954 = true := by
  cega

/-- The stored value of the node `955`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0955 : ℕ :=
  consChunk 288 0x800000000000c249e6eb4a2780000000000292401ec273327ffffffffffd0b88c3f49b70 <|
  consChunk 288 0x800000000000581209ea94937fffffffffff4716b94847d17fffffffffff6098b844debb <|
  consChunk 288 0x7fffffffffffb983b6fae01c8000000000002128308354a17fffffffffff998f330ec29d <|
  consChunk 288 0x80000000000003335966237a7fffffffffffbf20d311aa288000000000002c93c3c237e2 <|
  consChunk 288 0x7fffffffffffcd81f6e57b5f7fffffffffffedaf33c1bbc58000000000000f4506002de6 <|
  consChunk 288 0x8000000000000992a915548080000000000010fb5e50796080000000000002a661292241 <|
  consChunk 288 0x7ffffffffffffb7eebe85b9b80000000000022a12f84151c7ffffffffffff5201836748d <|
  consChunk 288 0x7fffffffffffedbec8b5803e7ffffffffffff4e55d376a717ffffffffffff7bd73e87e5b <|
  consChunk 288 0x80000000019bd6f0fc4437d88000000002239f14971da7767ffffffffffff901359a35f6 <|
  consChunk 288 0x8000000000454f5615cc7dfb800000000080f86c83c59a5e8000000000ca581dacbe55ca <|
  consChunk 288 0x800000000059a27f6ac7ce4880000000001295bc954050eb80000000001b651085c9f707 <|
  consChunk 288 0x8000000000552ab3220e91e5800000000012398b836cccf18000000000053f794c3d7301 <|
  consChunk 288 0x800000000005bb499f7437f380000000000e33b3414aa32b80000000006c0878a15dd47b <|
  consChunk 288 0x80000000000ba0b86c39ebff80000000001295515499eb2280000000002dc7ce226e532f <|
  consChunk 288 0x80000000001cd07c44c924b6800000000005ff834c43a14e80000000001044b68852e37a <|
  consChunk 288 0x80000000000c683c04e7cd2f80000000000830191ff4c073800000000015f7dc758afa50 <|
  consChunk 288 0x8000000000004cc6c58713f0800000000005c7597403d34480000000000318ff0b86fbd0 <|
  0x800000000000a9929cab5278800000000005bcce9c5177e5800000000000000976949948

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `955` pass. -/
theorem node0955_first : firstCheck 955 node0955 = true := by
  cega

/-- The fields `13` to `24` of the node `955` pass. -/
theorem node0955_second : fieldsCheck 13 12 955 node0955 = true := by
  cega

/-- The stored value of the node `956`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0956 : ℕ :=
  consChunk 288 0x800000000000bf254978790080000000000284e2111ab0e57ffffffffffd191ea5ff03cc <|
  consChunk 288 0x80000000000055a5ccc339de7fffffffffff49eeafda66a27fffffffffff644716740896 <|
  consChunk 288 0x7fffffffffffbb87238ab78b80000000000020694bf501ea7fffffffffff9ac17bf3d19d <|
  consChunk 288 0x800000000000029d8c5ec8f67fffffffffffc0b7e2da5cda8000000000002c5a7522a0b9 <|
  consChunk 288 0x7fffffffffffce8442c749d67fffffffffffee247badb82c8000000000000f8a6f52f858 <|
  consChunk 288 0x8000000000000942a3bf8b0a80000000000010628109294f8000000000000300fd5aec88 <|
  consChunk 288 0x7ffffffffffffb27e8d9f0c38000000000002260a9f7a77f7ffffffffffff56a8b2376e4 <|
  consChunk 288 0x7fffffffffffed8b993d7a527ffffffffffff549b9169e5a7ffffffffffff85fc35945b4 <|
  consChunk 288 0x80000000019e0faa3a89563380000000022735760a9dbabc7ffffffffffff8f04b392221 <|
  consChunk 288 0x800000000047498f2bd56e78800000000082ce77667ad9a08000000000cbd475c0138786 <|
  consChunk 288 0x800000000058ba155b2218fd800000000013d7e49b7f7aa480000000001cee2d44ec10d6 <|
  consChunk 288 0x800000000052dcccfa168352800000000010c6cd64c0237c800000000004a2e0d7bead75 <|
  consChunk 288 0x800000000005d79d0afa916d80000000000d5ccd5b196c2c80000000006e15fbd6dae49a <|
  consChunk 288 0x80000000000bf0f79cabe6bb80000000001360f7db03fd6c80000000002ce469cf662eda <|
  consChunk 288 0x80000000001d54e89c7ff39480000000000613836e9d974280000000000fd88b6ac78e9d <|
  consChunk 288 0x80000000000cefe4e4f58015800000000008b67eac6fc8b9800000000016f4967e7d2960 <|
  consChunk 288 0x8000000000004b4dfc9ae4c8800000000005e0106a50866f8000000000038a83e151d5e6 <|
  0x800000000000a99c1a676552800000000005b2c180e46d6a80000000000000096406b639

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `956` pass. -/
theorem node0956_first : firstCheck 956 node0956 = true := by
  cega

/-- The fields `13` to `24` of the node `956` pass. -/
theorem node0956_second : fieldsCheck 13 12 956 node0956 = true := by
  cega

/-- The stored value of the node `957`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0957 : ℕ :=
  consChunk 288 0x800000000000bbefee7673df8000000000027794f0b1d0b37ffffffffffd26d078759ace <|
  consChunk 288 0x8000000000005343e59c9ea17fffffffffff4cd4bca3fa9e7fffffffffff67e7ea8101b9 <|
  consChunk 288 0x7fffffffffffbd87644455898000000000001fafcd48f93c7fffffffffff9bfde22ff4e6 <|
  consChunk 288 0x800000000000021429d478ef7fffffffffffc257543f568e8000000000002c20e7d44203 <|
  consChunk 288 0x7fffffffffffcf91f14912ea7fffffffffffee9735ffe3298000000000000fd211372f31 <|
  consChunk 288 0x80000000000008eab40f88118000000000000fd0c3d230da8000000000000357ea8f87c5 <|
  consChunk 288 0x7ffffffffffffad4ea1052e08000000000002212a410cd707ffffffffffff5b2be9f6107 <|
  consChunk 288 0x7fffffffffffed6147117fc27ffffffffffff5b137be31607ffffffffffff8f8610895d8 <|
  consChunk 288 0x80000000019fe5e593a0771c80000000022a4bdf9b2e11f87ffffffffffff8e562d46f8d <|
  consChunk 288 0x8000000000493581ed99146780000000008483c9a4650a198000000000cd1f6fd812f140 <|
  consChunk 288 0x800000000057b5abc7e12b2d80000000001520db6742400c80000000001e785ad19c88fb <|
  consChunk 288 0x80000000005070a514677c6280000000000f5e48cfa3465580000000000414653df56cba <|
  consChunk 288 0x800000000005f0df4472657d80000000000c8c8fb564669180000000006fedc246b6a1e0 <|
  consChunk 288 0x80000000000c38d93d2c87ef80000000001427d2ae11ef7880000000002be3fcdfd97b27 <|
  consChunk 288 0x80000000001dc0bb245e8d6c80000000000624a68b82b32a80000000000f6429bd8805d6 <|
  consChunk 288 0x80000000000d7e563de61cf780000000000937e97f6e7136800000000017ef425fba336c <|
  consChunk 288 0x80000000000049d4c1221480800000000005ff2a6cf7d48a800000000003ff522adbc587 <|
  0x800000000000a99a6f1e78fc800000000005a80fad7e381a80000000000000095032e146

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `957` pass. -/
theorem node0957_first : firstCheck 957 node0957 = true := by
  cega

/-- The fields `13` to `24` of the node `957` pass. -/
theorem node0957_second : fieldsCheck 13 12 957 node0957 = true := by
  cega

/-- The stored value of the node `958`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0958 : ℕ :=
  consChunk 288 0x800000000000b8abb8bf96b38000000000026a629011c1ea7ffffffffffd349528ca8a48 <|
  consChunk 288 0x80000000000050ee238d7b2a7fffffffffff4fc715f7846d7fffffffffff6b786ae5f0c4 <|
  consChunk 288 0x7fffffffffffbf82f695fd968000000000001efc38e2e4767fffffffffff9d43b5034867 <|
  consChunk 288 0x80000000000001979ab9ba4f7fffffffffffc3fdda12ff798000000000002be713279678 <|
  consChunk 288 0x7fffffffffffd0aa0de7df777fffffffffffef071059ca31800000000000101b71ae888d <|
  consChunk 288 0x800000000000088b560283ca8000000000000f467f50617880000000000003aad216aa00 <|
  consChunk 288 0x7ffffffffffffa864948a99480000000000021b76f5ad68d7ffffffffffff5f87f1da66c <|
  consChunk 288 0x7fffffffffffed400bb2f8577ffffffffffff61b5efe932c7ffffffffffff986e1dcecfb <|
  consChunk 288 0x8000000001a153abeb418e8180000000022cd80ba59638287ffffffffffff8e07e6be1ad <|
  consChunk 288 0x80000000004b0ff4ca72c975800000000086155e098bbb148000000000ce3485ad816bd0 <|
  consChunk 288 0x80000000005696755c36b5228000000000166f29188b2f7180000000002001bab0affceb <|
  consChunk 288 0x80000000004de8bf9ccdb20780000000000e0176554edece800000000003946d3f1441ea <|
  consChunk 288 0x80000000000606e64a12d03e80000000000bc43abe22bb048000000000718d3f23ec9ba0 <|
  consChunk 288 0x80000000000c77db00faecd9800000000014e8929209709080000000002ac7d1e7af7c24 <|
  consChunk 288 0x80000000001e12e22b7781e680000000000632baa96b501980000000000ee841c152a7f1 <|
  consChunk 288 0x80000000000e12a71a56249a800000000009b315f7d6c763800000000018e5cc0033838e <|
  consChunk 288 0x800000000000485c1de2958f80000000000624f8cbe54c1180000000000476047e36f37a <|
  0x800000000000a98f5410ee0d8000000000059ccf6089c17180000000000000093b43f0fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `958` pass. -/
theorem node0958_first : firstCheck 958 node0958 = true := by
  cega

/-- The fields `13` to `24` of the node `958` pass. -/
theorem node0958_second : fieldsCheck 13 12 958 node0958 = true := by
  cega

/-- The stored value of the node `959`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0959 : ℕ :=
  consChunk 288 0x800000000000b55a7d6780818000000000025d53b24dff777ffffffffffd42644cf93207 <|
  consChunk 288 0x8000000000004ea6230738047fffffffffff52c40a8867b47fffffffffff6ef62716d711 <|
  consChunk 288 0x7fffffffffffc1786f99bf488000000000001e4ef9f751c87fffffffffff9e924fbec921 <|
  consChunk 288 0x80000000000001282d00f4fe7fffffffffffc5aa229b8c498000000000002bacdae96ebf <|
  consChunk 288 0x7fffffffffffd1cb983d31fe7fffffffffffef73c3ca525d800000000000106607dc2018 <|
  consChunk 288 0x8000000000000825161dcbda8000000000000ec3f86fe95b80000000000003f960fc7bfe <|
  consChunk 288 0x7ffffffffffffa3c5bf0c0b6800000000000214f6f512caa7ffffffffffff63ba15f6bc9 <|
  consChunk 288 0x7fffffffffffed2813a196107ffffffffffff687afda5aaf7ffffffffffffa0af14a18b1 <|
  consChunk 288 0x8000000001a2537e7f1ce86e80000000022ed0660448cf5b7ffffffffffff8e194430c6c <|
  consChunk 288 0x80000000004cd5ae20955af580000000008780470da0af9f8000000000cf0f786b2c9f36 <|
  consChunk 288 0x8000000000555dc91347787a800000000017c132a76843018000000000218855607f9781 <|
  consChunk 288 0x80000000004b47dfb888189980000000000cb1bb4030e781800000000003234940f0f3c3 <|
  consChunk 288 0x800000000006198ddd57c78380000000000b050b00f3c880800000000072f239a9b02b32 <|
  consChunk 288 0x80000000000cad8b88f2dc0c800000000015a1f5a2e811dd80000000002991700f0dbb0a <|
  consChunk 288 0x80000000001e4a82996f4ea78000000000063d93d9d72b1b80000000000e6597cdb211a5 <|
  consChunk 288 0x80000000000eabcb7eb3a7e980000000000a26cecdb838f8800000000019d620249ae2b7 <|
  consChunk 288 0x80000000000046e5050b24dd80000000000651a50d13ffca800000000004ed2f228ac6ff <|
  0x800000000000a9785d7756a380000000000590d7e29c1af48000000000000009255e571e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `959` pass. -/
theorem node0959_first : firstCheck 959 node0959 = true := by
  cega

/-- The fields `13` to `24` of the node `959` pass. -/
theorem node0959_second : fieldsCheck 13 12 959 node0959 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
