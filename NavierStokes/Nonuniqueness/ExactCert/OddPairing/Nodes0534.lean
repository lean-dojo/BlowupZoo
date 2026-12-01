/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0522
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4272` to `4279` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4272` to `4279`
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

* `node4272` to `node4279`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4272_first`, `_second` to `node4279_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4272`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4272 : ℕ :=
  consChunk 288 0x7fffffffffffff1ed46cc2b27ffffffffffffebf1e8017618000000000000166e42b7055 <|
  consChunk 288 0x7fffffffffffffe7b52e496c80000000000000398350cb9a80000000000000790bc0bb1e <|
  consChunk 288 0x800000000000000b53d62a867ffffffffffffffcdb4edced800000000000000934b84b51 <|
  consChunk 288 0x7ffffffffffffff7497a64198000000000000013751ffe927ffffffffffffff079508de5 <|
  consChunk 288 0x800000000000000fdd1deea0800000000000001981e561817fffffffffffffecb1f83bb2 <|
  consChunk 288 0x8000000000000004809f0fd27ffffffffffffff6c45460a67fffffffffffffff96e671c0 <|
  consChunk 288 0x7ffffffffffffffeaea1d9ce7ffffffffffffffe331caee57ffffffffffffffd9486f6dc <|
  consChunk 288 0x80000000000000002f9b7f607fffffffffffffffe7b70f547ffffffffffffffe0d3f0395 <|
  consChunk 288 0x800000077f67227d41094c3e80000007ac84ba02988c7ff47fffffffffffffff97ae39f4 <|
  consChunk 288 0x80000001df5a0c7121688e6480000003281515000bb5c1bc800000058f2e317783c2aa82 <|
  consChunk 288 0x80000000114b20430f54d642800000009e7e98dbcc73c25b80000001267e6cec847d2262 <|
  consChunk 288 0x800000002003cede45efb17a8000000039f7bab80775bc2f80000000634b58cf4ec1c0be <|
  consChunk 288 0x800000000bc16cf68c7085e380000000136d76bb3c1621678000000009b7054d1afd8c04 <|
  consChunk 288 0x800000000ed4c3e88bf7d3488000000000bfae458b01078f80000000111e3363c8bee430 <|
  consChunk 288 0x8000000005c5d88fb32b99f28000000005eb7320dfa005b180000000022372e68635bb0b <|
  consChunk 288 0x8000000000280487f56ae0cc80000000055cacb890275c428000000000487be193e48bc9 <|
  consChunk 288 0x800000000000000020739a098000000000196050164f5e9d8000000002a457f35ad0d811 <|
  0x800000000007ca7595891bf7800000000007ca367c0eb17b8000000000000000027620c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4272` pass. -/
theorem node4272_first : firstCheck 4272 node4272 = true := by
  cega

/-- The fields `13` to `24` of the node `4272` pass. -/
theorem node4272_second : fieldsCheck 13 12 4272 node4272 = true := by
  cega

/-- The stored value of the node `4273`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4273 : ℕ :=
  consChunk 288 0x7fffffffffffff2b26f624fb7ffffffffffffeccacccc4e18000000000000159a9fbcb76 <|
  consChunk 288 0x7fffffffffffffedbe19c30b8000000000000031c343b9b6800000000000006f43a59ed9 <|
  consChunk 288 0x8000000000000008310968557ffffffffffffffe3a720f548000000000000004f32feeae <|
  consChunk 288 0x7ffffffffffffff8442e10c18000000000000011c26ad20e7ffffffffffffff2c0c325b4 <|
  consChunk 288 0x800000000000000e5f5427ba80000000000000185c14debc7fffffffffffffee22760b32 <|
  consChunk 288 0x8000000000000003edb97a687ffffffffffffff83b3773c27fffffffffffffffe1c502e6 <|
  consChunk 288 0x7ffffffffffffffe8e6cb00b7fffffffffffffff1d1b59f07ffffffffffffffcaeef6046 <|
  consChunk 288 0x7fffffffffffffffcc7dfab37fffffffffffffffd9baa4b07ffffffffffffffd4cd6a780 <|
  consChunk 288 0x800000077fe655ac1e20eb8480000007ae557feb580183087fffffffffffffffa5d6d62a <|
  consChunk 288 0x80000001ddb84d71b5f78f6f800000032642b01d833ddbca800000058de9262a4327846b <|
  consChunk 288 0x80000000113a823518238c22800000009dde6f69f9d7054980000001254f5e3a355b911c <|
  consChunk 288 0x800000001ffe847ae277efad8000000039df2feb3ef8a30f800000006301f0f56b465f78 <|
  consChunk 288 0x800000000bbe1493688303c480000000136b8fffec2317b68000000009b4b4852dbad4e5 <|
  consChunk 288 0x800000000ec71fc9c9c638688000000000bd5e617930d3bd800000001119dbaf16d249a2 <|
  consChunk 288 0x8000000005be1dfff985342a8000000005df065731b00998800000000223b7272666e5f2 <|
  consChunk 288 0x800000000027750a4b6a38f1800000000552325febab3d6b800000000047e7388b03fb5d <|
  consChunk 288 0x800000000000000020845fa9800000000018bf82275ad2ae8000000002a25368cedd69e1 <|
  0x800000000007cd7122fbd88b800000000007cd32f6c6953b8000000000000000027790de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4273` pass. -/
theorem node4273_first : firstCheck 4273 node4273 = true := by
  cega

/-- The fields `13` to `24` of the node `4273` pass. -/
theorem node4273_second : fieldsCheck 13 12 4273 node4273 = true := by
  cega

/-- The stored value of the node `4274`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4274 : ℕ :=
  consChunk 288 0x7fffffffffffff3786a476947ffffffffffffeda4eb10e93800000000000014c59d1e3b0 <|
  consChunk 288 0x7ffffffffffffff3c5cf54d5800000000000002a020853d7800000000000006575a58ec5 <|
  consChunk 288 0x80000000000000050e68a0257fffffffffffffff991c45758000000000000000b3351b96 <|
  consChunk 288 0x7ffffffffffffff94084126a80000000000000100d1db0f17ffffffffffffff509c4be4a <|
  consChunk 288 0x800000000000000cdfb9656f800000000000001734c7d8487fffffffffffffef95abecd9 <|
  consChunk 288 0x80000000000000035ab52b217ffffffffffffff9b22ac54880000000000000002c254885 <|
  consChunk 288 0x7ffffffffffffffe6e3a93b98000000000000000059dc8fd7ffffffffffffffbca9c6ce0 <|
  consChunk 288 0x7fffffffffffffff6a34f8697fffffffffffffffcb3fed837ffffffffffffffc8e9ffb93 <|
  consChunk 288 0x80000007805098dcb1588f1680000007b012b75a0bc3187e7fffffffffffffffb467fda4 <|
  consChunk 288 0x80000001dc129a58b689a27080000003246765df085badb6800000058c937070dfae34b3 <|
  consChunk 288 0x800000001129f00dfd2d89bd800000009d3e739329d330f580000001241f315b3f507a4d <|
  consChunk 288 0x800000001ff9146b7c2f4dc08000000039c6b96d13145b6a8000000062b8e5f5036cbb3b <|
  consChunk 288 0x800000000bba8fdeac104db1800000001369695afd99b53a8000000009b2520fdaf15202 <|
  consChunk 288 0x800000000eb925012a1ff4328000000000bb1bd807e4ac6f8000000011152befe86f90a8 <|
  consChunk 288 0x8000000005b6350dc99c08a88000000005d2a0f75220f4c5800000000223e65411e604d3 <|
  consChunk 288 0x800000000026e0e9713b0bfb800000000547dc6e44e74bd280000000004752b18f5c3021 <|
  consChunk 288 0x80000000000000002095005d8000000000182121823c27df8000000002a07de4c1bc14da <|
  0x800000000007d061922d0873800000000007d02455379c1480000000000000000278fb19

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4274` pass. -/
theorem node4274_first : firstCheck 4274 node4274 = true := by
  cega

/-- The fields `13` to `24` of the node `4274` pass. -/
theorem node4274_second : fieldsCheck 13 12 4274 node4274 = true := by
  cega

/-- The stored value of the node `4275`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4275 : ℕ :=
  consChunk 288 0x7fffffffffffff43f32c91f37ffffffffffffee803e4baea800000000000013ef3ebd2e3 <|
  consChunk 288 0x7ffffffffffffff9cc3acde780000000000000223fcaacd2800000000000005ba1ff6567 <|
  consChunk 288 0x8000000000000001ebdfc80c8000000000000000f7518a297ffffffffffffffc74c446ef <|
  consChunk 288 0x7ffffffffffffffa3e7f720b800000000000000e552d6ac47ffffffffffffff7546b11ad <|
  consChunk 288 0x800000000000000b5e5f2a4c80000000000000160c09bca97ffffffffffffff10b94bc75 <|
  consChunk 288 0x8000000000000002c79e2f5a7ffffffffffffffb291a00f180000000000000007605af22 <|
  consChunk 288 0x7ffffffffffffffe4e0a803a8000000000000000ec9a5bef7ffffffffffffffae794b606 <|
  consChunk 288 0x7fffffffffffffff08a542cd7fffffffffffffffbc4b627b7ffffffffffffffbd28fe5aa <|
  consChunk 288 0x8000000780a6b19d6533a3a080000007b1bd1295d530b4267fffffffffffffffc3596726 <|
  consChunk 288 0x80000001da695325e48638d7800000032283bb319d104fc9800000058b2dc691f705fc62 <|
  consChunk 288 0x8000000011196d944625b9e7800000009c9ec8f46d23927a8000000122ee280691a64e32 <|
  consChunk 288 0x800000001ff38388e61e626a8000000039ae6091daae7bf08000000062704b21cecbd6d2 <|
  consChunk 288 0x800000000bb6dfa16acc15fe800000001367066774f41bb58000000009afdfb6a330e40a <|
  consChunk 288 0x800000000eaad796551c39418000000000b8e5fe5e4cb62180000000111027df5a202afe <|
  consChunk 288 0x8000000005ae21a2f41ac6498000000005c6442dc393b96480000000022400cac9c4e36e <|
  consChunk 288 0x80000000002648d8e3bdba2f80000000053dae60a31cd9e1800000000046be0bb8df248e <|
  consChunk 288 0x800000000000000020a57e1a80000000001785d378dcf39280000000029ed71ffa5e59c6 <|
  0x800000000007d3476e737c9b800000000007d30b22b692658000000000000000027a5f60

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4275` pass. -/
theorem node4275_first : firstCheck 4275 node4275 = true := by
  cega

/-- The fields `13` to `24` of the node `4275` pass. -/
theorem node4275_second : fieldsCheck 13 12 4275 node4275 = true := by
  cega

/-- The stored value of the node `4276`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4276 : ℕ :=
  consChunk 288 0x7fffffffffffff506c7775d97ffffffffffffef5cc5621e2800000000000013178535aad <|
  consChunk 288 0x7fffffffffffffffd16cab99800000000000001a7c8e7caf8000000000000051c8c4e269 <|
  consChunk 288 0x7ffffffffffffffec93f740480000000000000025520a9e17ffffffffffffff837bae711 <|
  consChunk 288 0x7ffffffffffffffb3e2db569800000000000000c9a7d8da47ffffffffffffff9a0e27d5c <|
  consChunk 288 0x8000000000000009db4a442f8000000000000014e1e3b4977ffffffffffffff284398b3f <|
  consChunk 288 0x8000000000000002347803907ffffffffffffffc9ffa05cf8000000000000000bf6141ed <|
  consChunk 288 0x7ffffffffffffffe2dde5fd08000000000000001d211843e7ffffffffffffffa05dbb5d4 <|
  consChunk 288 0x7ffffffffffffffea7ae52877ffffffffffffffface4f44a7ffffffffffffffb18932ec8 <|
  consChunk 288 0x8000000780e995b66c2b0cd480000007b35570754507682c7fffffffffffffffd2a01c25 <|
  consChunk 288 0x80000001d8bceca4593cd29c800000032098525ca9946dbb8000000589b90941d2bc7ea6 <|
  consChunk 288 0x800000001108ff806cc429bb800000009bff9bafb317c8a88000000121bc92831a0e4ecf <|
  consChunk 288 0x800000001fedd880b4f7660380000000399631da0eb77ab78000000062283932fe21a473 <|
  consChunk 288 0x800000000bb304caf3c6dbd08000000013646c1b3b77729c8000000009ad5fe9486c6a21 <|
  consChunk 288 0x800000000e9c3c80a0e6918e8000000000b6bc107ef8a0d780000000110ad48ffc276f45 <|
  consChunk 288 0x8000000005a5e8681e71cb438000000005b9f149a58dd562800000000224075fd9c6e311 <|
  consChunk 288 0x800000000025ad9fcbf6b893800000000533ac010245b1ed800000000046291fdf01a6ce <|
  consChunk 288 0x800000000000000020b5dae7800000000016ee394f1d528080000000029d5ee16b8f234c <|
  0x800000000007d6234eccb437800000000007d5e7f63ef6478000000000000000027bbda1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4276` pass. -/
theorem node4276_first : firstCheck 4276 node4276 = true := by
  cega

/-- The fields `13` to `24` of the node `4276` pass. -/
theorem node4276_second : fieldsCheck 13 12 4276 node4276 = true := by
  cega

/-- The stored value of the node `4277`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4277 : ℕ :=
  consChunk 288 0x7fffffffffffff5cf28a02d07fffffffffffff03a8109efb8000000000000123e6f68220 <|
  consChunk 288 0x8000000000000005d5899f068000000000000012b84173638000000000000047e9ef687d <|
  consChunk 288 0x7ffffffffffffffba64939748000000000000003b29e5c8d7ffffffffffffff3fbe5559f <|
  consChunk 288 0x7ffffffffffffffc3fa1e8e6800000000000000adce885b77ffffffffffffffbef638d75 <|
  consChunk 288 0x80000000000000085678aabb8000000000000013b65dcc5e7ffffffffffffff3ffaae70a <|
  consChunk 288 0x8000000000000001a14135db7ffffffffffffffe16c4ccaa80000000000000010831243a <|
  consChunk 288 0x7ffffffffffffffe0db9fd0d8000000000000002b609b15b7ffffffffffffff9257327b6 <|
  consChunk 288 0x7ffffffffffffffe472caf067fffffffffffffff9d16c5ad7ffffffffffffffa6091c608 <|
  consChunk 288 0x80000007811a3a54d9aba56c80000007b4dcaec4c58ca5307fffffffffffffffe22f86d1 <|
  consChunk 288 0x80000001d70ddbcad6c141cf800000031ea5cdf8b1007f4a800000058836195653597ab4 <|
  consChunk 288 0x8000000010f8aa80016965c7800000009b61179a4f11018380000001208ac0f74facc139 <|
  consChunk 288 0x800000001fe819eab4cbc67780000000397e398911b32a1b8000000061e0c881dce4a27c <|
  consChunk 288 0x800000000baf0064406983528000000013619f7065048ecb8000000009aad514ef1ed6dc <|
  consChunk 288 0x800000000e8d58cec69215358000000000b49d5b8946ac9f8000000011053721e19d2c8a <|
  consChunk 288 0x80000000059d8e1bf7982dd28000000005ada9acb1e49cc7800000000223fb007258dcda <|
  consChunk 288 0x8000000000251008f4f31b70800000000529d906f01889ae80000000004593db7b3c97be <|
  consChunk 288 0x800000000000000020c618db8000000000165ae4c16b7fc980000000029c14dd570719c8 <|
  0x800000000007d8f5b6538994800000000007d8bb52e99aee8000000000000000027d15c9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4277` pass. -/
theorem node4277_first : firstCheck 4277 node4277 = true := by
  cega

/-- The fields `13` to `24` of the node `4277` pass. -/
theorem node4277_second : fieldsCheck 13 12 4277 node4277 = true := by
  cega

/-- The stored value of the node `4278`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4278 : ℕ :=
  consChunk 288 0x7fffffffffffff6985666a1e7fffffffffffff11971c62e480000000000001163fc68dd8 <|
  consChunk 288 0x800000000000000bd8b5b8dd800000000000000af2d25b18800000000000003e057a271f <|
  consChunk 288 0x7ffffffffffffff882bf612880000000000000050fdf27c37fffffffffffffefc1106061 <|
  consChunk 288 0x7ffffffffffffffd42ee50b180000000000000091c49edc57ffffffffffffffe4025ba2e <|
  consChunk 288 0x8000000000000006cfe8f665800000000000001289805e247ffffffffffffff57df84dba <|
  consChunk 288 0x80000000000000010df80f047fffffffffffffff8d7439568000000000000001506e7e3e <|
  consChunk 288 0x7ffffffffffffffdeda19d228000000000000003988a20be7ffffffffffffff8465cb957 <|
  consChunk 288 0x7ffffffffffffffde6fce5ac7fffffffffffffff8ceb826f7ffffffffffffff9aa72dbbe <|
  consChunk 288 0x800000078139638a222a9a1e80000007b6537d1125151f7c7ffffffffffffffff1fad169 <|
  consChunk 288 0x80000001d55c812d4ad01062800000031cacb3f9ac8b810a8000000586a5ada5ef53db0c <|
  consChunk 288 0x8000000010e8723cc0c7c177800000009ac35f89613da48a800000011f58f4d390b69b18 <|
  consChunk 288 0x800000001fe24c63985eb24b800000003966804dc26c1c7780000000619a0b65f40450d9 <|
  consChunk 288 0x800000000baad37da714ae1280000000135ea40b00cdd8a98000000009a840fb2271e43d <|
  consChunk 288 0x800000000e7e30cd41d131358000000000b28961536eac0b8000000010ff537349a53cee <|
  consChunk 288 0x80000000059516ec0799a2d58000000005a16eb5cd37d950800000000223dc4f970fb748 <|
  consChunk 288 0x80000000002470d337c0b56380000000052038b94529e8eb800000000044fe388d63825a <|
  consChunk 288 0x800000000000000020d63a18800000000015cc4ed34edc0680000000029af8937fda8959 <|
  0x800000000007dbbefea6e0c7800000000007db8592534e528000000000000000027e67c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4278` pass. -/
theorem node4278_first : firstCheck 4278 node4278 = true := by
  cega

/-- The fields `13` to `24` of the node `4278` pass. -/
theorem node4278_second : fieldsCheck 13 12 4278 node4278 = true := by
  cega

/-- The stored value of the node `4279`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4279 : ℕ :=
  consChunk 288 0x7fffffffffffff7624ee02e47fffffffffffff1f995eb381800000000000010882d687eb <|
  consChunk 288 0x8000000000000011daffcdfc80000000000000032c47f5fb80000000000000341b7bf223 <|
  consChunk 288 0x7ffffffffffffff55e74765d80000000000000066cf150aa7fffffffffffffeb871aae7e <|
  consChunk 288 0x7ffffffffffffffe481e248480000000000000075888cd0780000000000000009352405c <|
  consChunk 288 0x800000000000000547a1ca1d80000000000000115b556e847ffffffffffffff6ff27af40 <|
  consChunk 288 0x80000000000000007a9f39a0800000000000000103fcfb8c800000000000000198146f0d <|
  consChunk 288 0x7ffffffffffffffdcd98928a80000000000000047995b6747ffffffffffffff7689badab <|
  consChunk 288 0x7ffffffffffffffd86fe75307fffffffffffffff7c6cb0797ffffffffffffff8f620eff8 <|
  consChunk 288 0x8000000781477ebd699d75ee80000007b7ba39bc61d60382800000000000000001f64abd <|
  consChunk 288 0x80000001d3a918fb7622d4bc800000031aad5720298047898000000585083247ee879c65 <|
  consChunk 288 0x8000000010d8589dc2e010c1800000009a2686a107dd9403800000011e275584e3863e80 <|
  consChunk 288 0x800000001fdc7116e07d1c1580000000394f08b7180b7fb880000000615409e8cfa69bb2 <|
  consChunk 288 0x800000000ba67f1accbd23de80000000135b7b2790957afe8000000009a5a42db7bcd10a <|
  consChunk 288 0x800000000e6ec75b1474ad478000000000b07fedd4ae215f8000000010f92b17e1cff343 <|
  consChunk 288 0x80000000058c85f3cc451bb480000000059541aadb659180800000000223ab553ee8b14d <|
  consChunk 288 0x800000000023d0a5c01f865a800000000516cda527fc9e4b80000000004468348f066f75 <|
  consChunk 288 0x800000000000000020e640ce80000000001542d2d3aab3c680000000029a0933eda6133b <|
  0x800000000007de7f3146b859800000000007de46bdf9df7a8000000000000000027fb380

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4279` pass. -/
theorem node4279_first : firstCheck 4279 node4279 = true := by
  cega

/-- The fields `13` to `24` of the node `4279` pass. -/
theorem node4279_second : fieldsCheck 13 12 4279 node4279 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
