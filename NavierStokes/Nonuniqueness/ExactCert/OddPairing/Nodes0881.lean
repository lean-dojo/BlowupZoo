/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0869
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7048` to `7055` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7048` to `7055`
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

* `node7048` to `node7055`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7048_first`, `_second` to `node7055_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7048`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7048 : ℕ :=
  consChunk 288 0x7fffffffffff22508366ab607ffffffffffe5b1b9d9f5bd6800000000001cd5cafa73c97 <|
  consChunk 288 0x7fffffffffffcbff7fb2b948800000000000b15d6acf1f88800000000000707f52fcda9b <|
  consChunk 288 0x80000000000022c235d5550a7ffffffffffffe1467eb73f28000000000007ac7472925b2 <|
  consChunk 288 0x80000000000020fe3ff2d492800000000000230706b7e4a57fffffffffffbb0654759039 <|
  consChunk 288 0x8000000000000fb9a20b2a8380000000000008b9ae1d2dfb7fffffffffffc0af6fc65eb2 <|
  consChunk 288 0x8000000000001d055044e0197ffffffffffff31eccd07b0c7fffffffffffdef155654422 <|
  consChunk 288 0x8000000000001ee4efe9713d7fffffffffffeecc3d632dbd800000000000055466a15361 <|
  consChunk 288 0x80000000000010b0e25948d17fffffffffffe53a6e9bf83f80000000000009132c380cf6 <|
  consChunk 288 0x80000018414d21950612a9f48000000c59fa149b6a2683f67fffffffffffe8d0c8fd5531 <|
  consChunk 288 0x800000038246a89ba2a9c14d800000034a525b6a87d0b8fa80000008be75965b1bda8fee <|
  consChunk 288 0x80000000231bdd4e00500fbc800000012cb9b76bbedb89af80000001649733a2a7c4106a <|
  consChunk 288 0x8000000042f74e51c6d22ef88000000064c56a2fe3a4de62800000009979a750aa5c9dc3 <|
  consChunk 288 0x800000000d394e7af2791f74800000002343f8b91f9a2ed98000000005063d894207f07a <|
  consChunk 288 0x800000001119991a3369d7308000000001d238d67ea63347800000001e036aa4b5d74dc9 <|
  consChunk 288 0x800000000d7aa62649b746cf8000000005906f1d72d070088000000002a45865eb57876d <|
  consChunk 288 0x80000000004cd2c9fca6fb428000000007729075a61a323680000000027fcdcdd6b92ed8 <|
  consChunk 288 0x800000000000272dac2deaac8000000000482e7254d5e00280000000068668065dd2a657 <|
  0x80000000001e76765cfd5a5280000000001f2d1a6f8c1580800000000000000609442fd5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7048` pass. -/
theorem node7048_first : firstCheck 7048 node7048 = true := by
  cega

/-- The fields `13` to `24` of the node `7048` pass. -/
theorem node7048_second : fieldsCheck 13 12 7048 node7048 = true := by
  cega

/-- The stored value of the node `7049`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7049 : ℕ :=
  consChunk 288 0x7ffffffffffefcc0a2793b347ffffffffffe176a28f589af80000000000203fd6b9de836 <|
  consChunk 288 0x7fffffffffffbe40631cfb1a800000000000cb20ac5c4d4680000000000086f73e2d0859 <|
  consChunk 288 0x8000000000002c4c436172737ffffffffffffae442eeac9c8000000000008a60cd01a1d4 <|
  consChunk 288 0x80000000000022552fee404d8000000000002ad37201d8f77fffffffffffb2cc3c3493c0 <|
  consChunk 288 0x80000000000014aafc835aa38000000000000af37bde01417fffffffffffbad0ff9566fb <|
  consChunk 288 0x8000000000001ebb1f3165857ffffffffffff073fd2ca47c7fffffffffffdc48b642bd36 <|
  consChunk 288 0x80000000000021c7cda3cc987fffffffffffeb0849bdf6e5800000000000067d59243bf9 <|
  consChunk 288 0x80000000000013273bf860d87fffffffffffe3ee5f75770e8000000000000abff640fb84 <|
  consChunk 288 0x8000001aec4cc860a108140c8000000d9d13c218bee283d27fffffffffffe7c96c89bf99 <|
  consChunk 288 0x80000003df8d504eced2cfff80000003a9924bf3595f6c8180000009ab23b8d670f2039c <|
  consChunk 288 0x800000002785b46f86cc96a9800000014aee36359ee6e387800000018dae4b883d0b6114 <|
  consChunk 288 0x800000004a3b20e2ef3d4228800000006f0fa2d1e9d0a8ef80000000aaf6fe96a652a6be <|
  consChunk 288 0x800000000ec129784b0671eb8000000026842fa891e0ae3a8000000005ddd2e6af6ee4b9 <|
  consChunk 288 0x800000001314bb4d2f2fe30e8000000001ebdb4f43c993fc800000002150f6bbcc2c5984 <|
  consChunk 288 0x800000000edb70301c95ffca800000000636f807656fc2bd8000000002d6223e0029cf6d <|
  consChunk 288 0x8000000000545797de194a3a8000000008537a18e75fc2d48000000002a8c03725313209 <|
  consChunk 288 0x8000000000002850b9f5c6bb80000000004b875f8c8a2c49800000000729f299d1b0b012 <|
  0x80000000001fa76067cd3479800000000020573e60a4ee1980000000000000062c9f1522

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7049` pass. -/
theorem node7049_first : firstCheck 7049 node7049 = true := by
  cega

/-- The fields `13` to `24` of the node `7049` pass. -/
theorem node7049_second : fieldsCheck 13 12 7049 node7049 = true := by
  cega

/-- The stored value of the node `7050`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7050 : ℕ :=
  consChunk 288 0x7ffffffffffed4615c9017c17ffffffffffdceaa49f309638000000000023e38f41f01bc <|
  consChunk 288 0x7fffffffffffaf5c50a06e90800000000000e6bbbc788c398000000000009f365f34e202 <|
  consChunk 288 0x80000000000036a18bfac1237ffffffffffff76429db43db8000000000009b09d2505a74 <|
  consChunk 288 0x80000000000023a5cc878bcf800000000000333b63abf0b97fffffffffffaa04e68ff133 <|
  consChunk 288 0x8000000000001a03353e78028000000000000d5ec4d4cfa27fffffffffffb49d400e080a <|
  consChunk 288 0x800000000000207fb0fe10667fffffffffffed8d9b5644007fffffffffffd98380f91fb6 <|
  consChunk 288 0x80000000000024cb60b3e44e7fffffffffffe6fe429f994f80000000000007c0b4824c50 <|
  consChunk 288 0x80000000000015c3e34a11b07fffffffffffe2a3cba836268000000000000c94a5c4b902 <|
  consChunk 288 0x8000001dc58f358624fd16b88000000ef22ce86a87a87a787fffffffffffe6c344987893 <|
  consChunk 288 0x8000000442b5a0bb6e88fe8c800000040fc9ee53691ea8188000000aa7a72e15fdc5bba8 <|
  consChunk 288 0x800000002c4f8d5f4b0bec0f800000016aeebf59f23a8f7c80000001b9e52250f97959f9 <|
  consChunk 288 0x8000000051fbfddefb68f2168000000079fe1ff1281eed6d80000000bdc11f8f7fcd746f <|
  consChunk 288 0x80000000106700bcd3f9d71a8000000029f04559ade766598000000006d01d7eb91c4af7 <|
  consChunk 288 0x800000001537888a6ed8850580000000020565a1429d01818000000024d762b643451002 <|
  consChunk 288 0x8000000010502c04df9ebdfd8000000006ea8d02720ec333800000000309fc2138017790 <|
  consChunk 288 0x80000000005cf6451bcacb8a80000000094728fb65a940448000000002d21426df7a84e1 <|
  consChunk 288 0x8000000000002975546c1a7780000000004ee5f55ac0ba878000000007d5c5b7d1495868 <|
  0x800000000020d6889953ce6580000000002178c09b92ef158000000000000006501c7972

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7050` pass. -/
theorem node7050_first : firstCheck 7050 node7050 = true := by
  cega

/-- The fields `13` to `24` of the node `7050` pass. -/
theorem node7050_second : fieldsCheck 13 12 7050 node7050 = true := by
  cega

/-- The stored value of the node `7051`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7051 : ℕ :=
  consChunk 288 0x7ffffffffffea90f2c44a8b07ffffffffffd809f1cf2b5eb8000000000027c35eb8441e8 <|
  consChunk 288 0x7fffffffffff9f43d862c6d980000000000104449b6094bb800000000000b9539d1b86dc <|
  consChunk 288 0x80000000000041cc851a98cf7ffffffffffff38ef6f46801800000000000acce4bc0ec98 <|
  consChunk 288 0x80000000000024ed02f282758000000000003c459f7875257fffffffffffa0a9be708060 <|
  consChunk 288 0x8000000000001fc6ccc32f6b8000000000000ffea0213e567fffffffffffae1136b932c2 <|
  consChunk 288 0x80000000000022531f6e0d517fffffffffffea67cd72273d7fffffffffffd6a21dafcd30 <|
  consChunk 288 0x80000000000027ef14cb8b9f7fffffffffffe2abd0ff948480000000000009207544a245 <|
  consChunk 288 0x8000000000001887c7d0e3ab7fffffffffffe15cb54a30308000000000000e9427621361 <|
  consChunk 288 0x80000020caf54f36e5ead4c88000001057d17c8d27987dc47fffffffffffe5bfa1bc47b0 <|
  consChunk 288 0x80000004ab714d63720bb2d2800000047cc0dab87ea8e4558000000bb35b80f23b18633e <|
  consChunk 288 0x8000000031786d94f34db7da800000018c9f64b447f8f6ca80000001e927a5e75dd71147 <|
  consChunk 288 0x800000005a3413131b30c4828000000085886505dcfe653080000000d1ce6a7bdc05552e <|
  consChunk 288 0x80000000122a25331dfe0dfe800000002d8502802855580d8000000007de46a0288c440e <|
  consChunk 288 0x80000000178154db47d4861080000000021eb42d40dead0c800000002893ce0fd80b249b <|
  consChunk 288 0x8000000011d72947973c7aa58000000007aaf2b959d2109a80000000033fbc6bc5003168 <|
  consChunk 288 0x800000000066c7168094c5f9800000000a4d8aea4c58bdef8000000002fb81c7b9d76273 <|
  consChunk 288 0x8000000000002a9b6f73bd36800000000052473fdc59b91380000000088906d2ee222764 <|
  0x800000000021fbf2f76591b98000000000228f1595e68fb8800000000000000673a75678

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7051` pass. -/
theorem node7051_first : firstCheck 7051 node7051 = true := by
  cega

/-- The fields `13` to `24` of the node `7051` pass. -/
theorem node7051_second : fieldsCheck 13 12 7051 node7051 = true := by
  cega

/-- The stored value of the node `7052`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7052 : ℕ :=
  consChunk 288 0x7ffffffffffe7aa26c076ef97ffffffffffd2d04e9adad7d800000000002be1f2aadec07 <|
  consChunk 288 0x7fffffffffff8de5a9fbb7e580000000000123d3bb7cabd3800000000000d5689e53b24a <|
  consChunk 288 0x8000000000004dd8ce868f507fffffffffffef5ec0a2e6cb800000000000bfbb7d937c10 <|
  consChunk 288 0x80000000000026271e7d372780000000000045f97756685f7fffffffffff96b3509ac993 <|
  consChunk 288 0x80000000000025faa4c15b9480000000000012d692c997b87fffffffffffa7298a8c1438 <|
  consChunk 288 0x8000000000002435985db3df7fffffffffffe6fe399a29427fffffffffffd3a51bc6a14b <|
  consChunk 288 0x8000000000002b322bd3b6627fffffffffffde0e7550c9b18000000000000a9eeb1284e1 <|
  consChunk 288 0x8000000000001b73f9c97a297fffffffffffe01b58a22a2f80000000000010c1c4d58a4d <|
  consChunk 288 0x80000023f98a9093acd2d17080000011cc34cf69c85860907fffffffffffe4bfeb30f063 <|
  consChunk 288 0x800000051957358dbacf331280000004f01fceee5ab5acde8000000ccd566e76c4b99fd8 <|
  consChunk 288 0x8000000036fdc9252aaf974480000001afdbe6e301b81be2800000021b54368b6cc7e90d <|
  consChunk 288 0x8000000062db51b3b8fc872d8000000091a30a67a6edbf3880000000e70f8aa8483f84ea <|
  consChunk 288 0x8000000014096697f962b4e980000000313e6be1b39f9aa88000000009091fa04e0e66d4 <|
  consChunk 288 0x8000000019f0d080bea5653b800000000237a72cbe6ed855800000002c8246dc9ec3f610 <|
  consChunk 288 0x80000000136e4f16e1918d67800000000877b69eafd124c6800000000377323fe63ba8a1 <|
  consChunk 288 0x800000000071deab69dbe7e0800000000b66460e5a44d287800000000324c1590b4989b2 <|
  consChunk 288 0x8000000000002bc30eab78b5800000000055a81d6b74d257800000000942af35c7ec576e <|
  0x80000000002314f926b876d280000000002397893fadaf428000000000000006973924f0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7052` pass. -/
theorem node7052_first : firstCheck 7052 node7052 = true := by
  cega

/-- The fields `13` to `24` of the node `7052` pass. -/
theorem node7052_second : fieldsCheck 13 12 7052 node7052 = true := by
  cega

/-- The stored value of the node `7053`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7053 : ℕ :=
  consChunk 288 0x7ffffffffffe48eee1bf28d17ffffffffffcd3905d6bccfc800000000003042421d916d6 <|
  consChunk 288 0x7fffffffffff7b2e5804a75d800000000001458442069d53800000000000f3921f7ea116 <|
  consChunk 288 0x8000000000005ad3561397c07fffffffffffeaccbfadbb19800000000000d3e01d12d9a1 <|
  consChunk 288 0x800000000000274fb29b13b7800000000000505eda4cd26e7fffffffffff8c1932f69285 <|
  consChunk 288 0x8000000000002ca40ad8a9d480000000000015ea9ccf38577fffffffffff9fe27a0a929e <|
  consChunk 288 0x800000000000262760a30db67fffffffffffe34bf77fa3177fffffffffffd08d36e2f1c0 <|
  consChunk 288 0x8000000000002e93ba6694617fffffffffffd92382c40d3e8000000000000c3ec290e5ae <|
  consChunk 288 0x8000000000001e89af3b0bc27fffffffffffdee230284e3b80000000000013212eb3df04 <|
  consChunk 288 0x800000274d87ec18e75556a8800000134d3746734aacfc387fffffffffffe3c59e6a677e <|
  consChunk 288 0x800000058be3ed1584e632858000000569705e0a2d1213c38000000df4680503c080c1a4 <|
  consChunk 288 0x800000003cdb6ffece43626880000001d477f9f8b19780db80000002503b5ce6cb89af1b <|
  consChunk 288 0x800000006be77736ff1f334c800000009e3fca0bb53695b780000000fd6f60ce643410f2 <|
  consChunk 288 0x8000000016030fee938b9b11800000003517cd591148aa2d800000000a51124c6faf6a21 <|
  consChunk 288 0x800000001c8402547ffd38df80000000025023ed2156889c80000000309dce10f2ff0d07 <|
  consChunk 288 0x800000001513222c9585cc458000000009502cc8b4045cc18000000003b026296477515a <|
  consChunk 288 0x80000000007e4cbea59e0a31800000000c90b4e82e04707480000000034d8d4016ec1b04 <|
  consChunk 288 0x8000000000002cec4585d1cd80000000005905347d55a02e800000000a018f756a6bcfc2 <|
  0x800000000024243d2bdeb225800000000024a303bbb6f7b58000000000000006babaf573

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7053` pass. -/
theorem node7053_first : firstCheck 7053 node7053 = true := by
  cega

/-- The fields `13` to `24` of the node `7053` pass. -/
theorem node7053_second : fieldsCheck 13 12 7053 node7053 = true := by
  cega

/-- The stored value of the node `7054`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7054 : ℕ :=
  consChunk 288 0x7ffffffffffe13c36f37181e7ffffffffffc73ee088dadf08000000000034e790589d07f <|
  consChunk 288 0x7fffffffffff67082a943c7180000000000169742f1c2fb480000000000113f032c0f289 <|
  consChunk 288 0x80000000000068ca7166be9e7fffffffffffe5d13a2f76de800000000000e94c63c18626 <|
  consChunk 288 0x80000000000028618686836a8000000000005b7e5c7bf9287fffffffffff80d1f3edb448 <|
  consChunk 288 0x80000000000033c8bea67bec800000000000193f436408017fffffffffff9837d607a1bc <|
  consChunk 288 0x8000000000002828d5fd91187fffffffffffdf4b856819987fffffffffffcd5b5ccf4560 <|
  consChunk 288 0x8000000000003212a3700d297fffffffffffd3e81dba434f8000000000000e030d6945d2 <|
  consChunk 288 0x80000000000021ca46fda76b7fffffffffffddb3f7f2bf2c80000000000015b683f62924 <|
  consChunk 288 0x8000002ac25e133579a74f8880000014d86f70653aa67b507fffffffffffe2d24e371776 <|
  consChunk 288 0x80000006027b31658cc5c46a80000005e81da563a054838d8000000f271d0b586ddb7350 <|
  consChunk 288 0x80000000430b8772cfb88ef080000001fa3fd5afaf8c56d480000002879ff053ea13da89 <|
  consChunk 288 0x80000000754c2a56ec24058880000000ab4da6401b58d36c8000000114d31db93decd212 <|
  consChunk 288 0x800000001814e7f2f829e5a080000000390bcc1b860e46d1800000000bb6133c669b4879 <|
  consChunk 288 0x800000001f384756c0bfdce480000000026815e05b24bf208000000034e06578d06188d5 <|
  consChunk 288 0x8000000016c2cef3c68826c5800000000a336f72d45aacbf8000000003ea5b0d0a8b857d <|
  consChunk 288 0x80000000008c1aef52b25335800000000dcbe4754ed6f269800000000375a413d0813a5d <|
  consChunk 288 0x8000000000002e1736e21feb80000000005c5ae9ca031080800000000ac454864945f45e <|
  0x800000000025396b57a45dbf800000000025a7e68cc338a48000000000000006de1c7103

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7054` pass. -/
theorem node7054_first : firstCheck 7054 node7054 = true := by
  cega

/-- The fields `13` to `24` of the node `7054` pass. -/
theorem node7054_second : fieldsCheck 13 12 7054 node7054 = true := by
  cega

/-- The stored value of the node `7055`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7055 : ℕ :=
  consChunk 288 0x7ffffffffffddae9f2b50c797ffffffffffc0dc2341c775e8000000000039d56bab80314 <|
  consChunk 288 0x7fffffffffff515b05f7c2948000000000018fc46631751780000000000136a65fa2d46f <|
  consChunk 288 0x80000000000077cdea501e3e7fffffffffffe0637525880580000000000100121045b784 <|
  consChunk 288 0x800000000000295683a1228280000000000067613638086e7fffffffffff74d314563f09 <|
  consChunk 288 0x8000000000003b6ef1b4616a8000000000001cd9973682947fffffffffff90250239314c <|
  consChunk 288 0x8000000000002a3a6fd7d2b17fffffffffffdaf6c1b439c37fffffffffffca10b41dec33 <|
  consChunk 288 0x80000000000035ad92f58c8d7fffffffffffce593e3dd9638000000000000fef47c127fb <|
  consChunk 288 0x8000000000002537492786e67fffffffffffdc93b03b7adf8000000000001886568b891c <|
  consChunk 288 0x8000002e52c762c547b2e540800000166b36622a75d857a47fffffffffffe1e7a1500645 <|
  consChunk 288 0x800000067c6a5119ddc98e82800000066b7617a2949bb4518000001063c3cc8b1ef20568 <|
  consChunk 288 0x8000000049869172a1e46d658000000220f9122c6ab040df80000002c137b640cec2cb28 <|
  consChunk 288 0x800000007efb2cd7b149f26180000000b8b92b3cd3eaa028800000012d1a9096083c9168 <|
  consChunk 288 0x800000001a3c35e76fcb2e9f800000003d1480276ff9e13f800000000d3796d2743ea7c6 <|
  consChunk 288 0x80000000220a57efcda50a3d80000000027f6f746233a56f80000000394327aa24d7309a <|
  consChunk 288 0x80000000187a378042411966800000000b206053618b856e8000000004258f6076994b0f <|
  consChunk 288 0x80000000009b4ba1298f07fa800000000f1694c9f749df0a80000000039cca8c0a8cb16d <|
  consChunk 288 0x8000000000002f44142203af80000000005fa558ab50f6c2800000000b898e611ced1013 <|
  0x8000000000263be080a5c7d6800000000026986359d50fef80000000000000070157fcda

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7055` pass. -/
theorem node7055_first : firstCheck 7055 node7055 = true := by
  cega

/-- The fields `13` to `24` of the node `7055` pass. -/
theorem node7055_second : fieldsCheck 13 12 7055 node7055 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
