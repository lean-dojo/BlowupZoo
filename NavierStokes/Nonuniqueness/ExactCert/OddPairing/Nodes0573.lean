/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0561
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4584` to `4591` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4584` to `4591`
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

* `node4584` to `node4591`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4584_first`, `_second` to `node4591_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4584`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4584 : ℕ :=
  consChunk 288 0x7ffffffffffffb0797adad877ffffffffffff8e9c4a0056080000000000006e21b0a46ec <|
  consChunk 288 0x7ffffffffffffdfdfbc11428800000000000019de5444fa2800000000000025d34532abd <|
  consChunk 288 0x80000000000000e95e0119937fffffffffffff7c40d9a53780000000000001be824d1b08 <|
  consChunk 288 0x7fffffffffffff90929cfe0680000000000000b7c9d551927fffffffffffff6c8a41d26b <|
  consChunk 288 0x800000000000004ec7acf2218000000000000067072d51977fffffffffffff5768241866 <|
  consChunk 288 0x8000000000000009d84888197fffffffffffffd156bdfea580000000000000023fff7534 <|
  consChunk 288 0x800000000000000fbc44f5bb7fffffffffffffa6cc5cb557800000000000005cd300646f <|
  consChunk 288 0x80000000000000014aa2cd2c7fffffffffffffefd35431ab800000000000005f1cea46aa <|
  consChunk 288 0x80000002dcddf6c5774f12f48000000309bc0222bc2d965b8000000000000001f5eeffd2 <|
  consChunk 288 0x800000007e5954813d773aec80000000f930244d615e1aae8000000202b2707bf174d72b <|
  consChunk 288 0x800000000648784b1ef6e028800000003d65d413f45846fa8000000059b403b51f2de9ca <|
  consChunk 288 0x800000000a70b455a0ff480580000000126b11e9a0d0b0758000000023d597cc6561e7a2 <|
  consChunk 288 0x8000000003a546d930166f5580000000075c45a460fb8ba18000000003cfd9fd4856cc3d <|
  consChunk 288 0x800000000366395a28502ada80000000002f700a3c7cdbbf80000000054dfa05d127c226 <|
  consChunk 288 0x8000000001cd13a23a21fbfc8000000001e82d180b75cce48000000000963fdd6a3aedd7 <|
  consChunk 288 0x80000000001457a8bd1dc3bb800000000292aff3d41b7a5980000000002f41e437e091fd <|
  consChunk 288 0x80000000000000057afb15e980000000000ba61c2c5167718000000000f8a29ddfd5fdda <|
  0x800000000008bf484f788afe800000000008c5f312b15a0d800000000000000011e56ccd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4584` pass. -/
theorem node4584_first : firstCheck 4584 node4584 = true := by
  cega

/-- The fields `13` to `24` of the node `4584` pass. -/
theorem node4584_second : fieldsCheck 13 12 4584 node4584 = true := by
  cega

/-- The stored value of the node `4585`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4585 : ℕ :=
  consChunk 288 0x7ffffffffffffaf7660685b27ffffffffffff8c9e999316880000000000007083521c1c8 <|
  consChunk 288 0x7ffffffffffffdf491c6ca9680000000000001a581f684168000000000000263fcf520b0 <|
  consChunk 288 0x80000000000000eb3230c16b7fffffffffffff7aee4fe4c980000000000001c3b3cd7bb2 <|
  consChunk 288 0x7fffffffffffff8f04da1f2080000000000000bc077b8f067fffffffffffff691ef42309 <|
  consChunk 288 0x800000000000004e6d92edda80000000000000688aaafd4d7fffffffffffff55ff2fcf22 <|
  consChunk 288 0x800000000000000ad4ded3e77fffffffffffffd016f5c6ec80000000000000020eecfd89 <|
  consChunk 288 0x800000000000000f8452338d7fffffffffffffa42e5bcd75800000000000005e8a0a2084 <|
  consChunk 288 0x8000000000000000b5782e107ffffffffffffff03701cace800000000000005f1e609a92 <|
  consChunk 288 0x80000002dc6f126df2cfa6d6800000030693807f95e4be76800000000000000149e7b943 <|
  consChunk 288 0x800000007e5e1152f035879280000000f95c242c00ef8ff380000002037b9352bc7cf872 <|
  consChunk 288 0x800000000648e7e613039218800000003d82f72e16920a728000000059e004ab0be38be3 <|
  consChunk 288 0x800000000a7a7b581b59cc4b80000000126c2249cbb0397e8000000023cd24dd7e13be6c <|
  consChunk 288 0x8000000003a674345e436d5180000000075d9f34c879ebb58000000003d59c2fcf49304f <|
  consChunk 288 0x8000000003654c882158fd3980000000002fd5663efc5c1580000000054a6120d995f9f8 <|
  consChunk 288 0x8000000001d12bd10ad7d8a98000000001e8ce76aed65f4e800000000095fb581ec25ffe <|
  consChunk 288 0x8000000000145f32efaa732a80000000029344d1ce74a61980000000002eafc1bfbcc56c <|
  consChunk 288 0x8000000000000005956ade8180000000000b9e5ba5b330588000000000f73a3f47e10a58 <|
  0x800000000008c832ea83466d800000000008cef1600f18f980000000000000001216b094

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4585` pass. -/
theorem node4585_first : firstCheck 4585 node4585 = true := by
  cega

/-- The fields `13` to `24` of the node `4585` pass. -/
theorem node4585_second : fieldsCheck 13 12 4585 node4585 = true := by
  cega

/-- The stored value of the node `4586`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4586 : ℕ :=
  consChunk 288 0x7ffffffffffffae76b10fee37ffffffffffff8aa17c06c03800000000000072e67bc2115 <|
  consChunk 288 0x7ffffffffffffdeb3357be0580000000000001ad0e772153800000000000026a98638151 <|
  consChunk 288 0x80000000000000ecf5415d637fffffffffffff79a505c5a580000000000001c8ca7bef70 <|
  consChunk 288 0x7fffffffffffff8d81eb9e8c80000000000000c04292c8527fffffffffffff65af404704 <|
  consChunk 288 0x800000000000004e0b34d3d4800000000000006a0abd8e2c7fffffffffffff54a820c187 <|
  consChunk 288 0x800000000000000bdc43870b7fffffffffffffced1072df18000000000000001e3455083 <|
  consChunk 288 0x800000000000000f502e465a7fffffffffffffa19376354980000000000000603fd672d3 <|
  consChunk 288 0x800000000000000025d86a577ffffffffffffff0a0cb4cb3800000000000005f0b7c72e5 <|
  consChunk 288 0x80000002dc1083bb0ac820478000000303779e5b6a8ccdc28000000000000000a1acc5d8 <|
  consChunk 288 0x800000007e64d842fe77ecd980000000f98a9f42d3f0ad4580000002044d1f13e5c44013 <|
  consChunk 288 0x80000000064962f31a60394a800000003da0bb974417476f800000005a0e025f99279b42 <|
  consChunk 288 0x800000000a849cf940275bfe80000000126dbd924169c38f8000000023c50c0384ff70c6 <|
  consChunk 288 0x8000000003a7b3c3fb4f3abd80000000075edd223eda96018000000003db6255de950498 <|
  consChunk 288 0x80000000036477a6daed227480000000003039066269f553800000000546d233e9607267 <|
  consChunk 288 0x8000000001d569427115381e8000000001e975f5c34a4cbf800000000095c4b985b4cbe8 <|
  consChunk 288 0x80000000001469da729c81f1800000000293bcfffb7d0d9780000000002e20bef8d97432 <|
  consChunk 288 0x8000000000000005b05ea54780000000000b989edf58458c8000000000f5d70f3abae2a0 <|
  0x800000000008d1286db02205800000000008d7fad29f7196800000000000000012486503

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4586` pass. -/
theorem node4586_first : firstCheck 4586 node4586 = true := by
  cega

/-- The fields `13` to `24` of the node `4586` pass. -/
theorem node4586_second : fieldsCheck 13 12 4586 node4586 = true := by
  cega

/-- The stored value of the node `4587`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4587 : ℕ :=
  consChunk 288 0x7ffffffffffffad7a7fa91487ffffffffffff88a4fe65c6b8000000000000754b23ad50e <|
  consChunk 288 0x7ffffffffffffde1e0e1ddac80000000000001b48a7c881e800000000000027105f3d435 <|
  consChunk 288 0x80000000000000eea739c52a7fffffffffffff786518cbea80000000000001cdc5de856a <|
  consChunk 288 0x7fffffffffffff8c0a21385d80000000000000c47aba69267fffffffffffff623b16128f <|
  consChunk 288 0x800000000000004da0eb7ecc800000000000006b87423bf77fffffffffffff53631df899 <|
  consChunk 288 0x800000000000000cee7807e97fffffffffffffcd84c8069a8000000000000001bd520e15 <|
  consChunk 288 0x800000000000000f200249577fffffffffffff9efc54b8408000000000000061f44b5fd0 <|
  consChunk 288 0x7fffffffffffffff9c67e73b7ffffffffffffff11060ff52800000000000005ee4277d09 <|
  consChunk 288 0x80000002dbc23d04ed371fda800000030068524e347a05c87ffffffffffffffffda7754b <|
  consChunk 288 0x800000007e6da69e09f7540380000000f9bb8ac13cf784f7800000020526f941b4a34f1d <|
  consChunk 288 0x800000000649e8e1545e7be0800000003dbf1b08e6c4cd8e800000005a3df7b398729e75 <|
  consChunk 288 0x800000000a8f16f60f14df8a80000000126fe4b0b994b8278000000023bd4bd1db638aca <|
  consChunk 288 0x8000000003a9057850f6f67780000000075ffe74e611baeb8000000003e12afd91978f14 <|
  consChunk 288 0x800000000363bb4f6a1f6fdd8000000000309a81d841b58f8000000005434dbf36241442 <|
  consChunk 288 0x8000000001d9ca2c513831b48000000001ea23b2af9f2fab8000000000959cd823164168 <|
  consChunk 288 0x80000000001477f1d43c348a800000000294183dbd27c9db80000000002d94e76f1a5242 <|
  consChunk 288 0x8000000000000005cbd9355080000000000b9471e1aae0948000000000f4792cb6693bdd <|
  0x800000000008da28e772117c800000000008e10f795da1f18000000000000000127a8aed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4587` pass. -/
theorem node4587_first : firstCheck 4587 node4587 = true := by
  cega

/-- The fields `13` to `24` of the node `4587` pass. -/
theorem node4587_second : fieldsCheck 13 12 4587 node4587 = true := by
  cega

/-- The stored value of the node `4588`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4588 : ℕ :=
  consChunk 288 0x7ffffffffffffac81e0bdc937ffffffffffff86a92f0add1800000000000077b13e8bf46 <|
  consChunk 288 0x7ffffffffffffdd89aedab2c80000000000001bbf5a3394c800000000000027744e265ac <|
  consChunk 288 0x80000000000000f0480921c67fffffffffffff772eaf17e480000000000001d2a5628c2b <|
  consChunk 288 0x7fffffffffffff8a9dd7673080000000000000c8af7d53d27fffffffffffff5ec27d570b <|
  consChunk 288 0x800000000000004d2f03f35c800000000000006d001958987fffffffffffff52305c5010 <|
  consChunk 288 0x800000000000000e0b6d0f257fffffffffffffcc3215c8ce80000000000000019d53941a <|
  consChunk 288 0x800000000000000ef3fd33b27fffffffffffff9c69abc9bd8000000000000063a752f09c <|
  consChunk 288 0x7fffffffffffffff19cae43b7ffffffffffffff18576d5b9800000000000005ea84e70c6 <|
  consChunk 288 0x80000002db8416908071815580000002fd657a0c4f6183f97fffffffffffffff5e389fa4 <|
  consChunk 288 0x800000007e78730734d3772280000000f9eed1a7fc7ee9aa800000020608f41562cd7fae <|
  consChunk 288 0x80000000064a78b16ace1adb800000003dde0b32061cccac800000005a6fd9a159560c47 <|
  consChunk 288 0x800000000a99e5e31fe2aad9800000001272971c3b70f1cd8000000023b5e07f3fe0b72f <|
  consChunk 288 0x8000000003aa6933a769b7288000000007610186bd1059978000000003e6f451d1bed5ad <|
  consChunk 288 0x80000000036317e48d8155fa800000000030f9762cc644af80000000053fd3d42c2e57b7 <|
  consChunk 288 0x8000000001de4c684c8f8d678000000001ead7bfe3485e24800000000095847d0dec065d <|
  consChunk 288 0x80000000001489c337c0fb68800000000294563a41ff4afb80000000002d0c4b5814dea4 <|
  consChunk 288 0x8000000000000005e7dd6ad480000000000b91610b08d2be8000000000f320a175f62fad <|
  0x800000000008e33465322c9f800000000008ea2f623aa598800000000000000012ad2325

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4588` pass. -/
theorem node4588_first : firstCheck 4588 node4588 = true := by
  cega

/-- The fields `13` to `24` of the node `4588` pass. -/
theorem node4588_second : fieldsCheck 13 12 4588 node4588 = true := by
  cega

/-- The stored value of the node `4589`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4589 : ℕ :=
  consChunk 288 0x7ffffffffffffab8cead30807ffffffffffff84ae1df478e80000000000007a18bf65028 <|
  consChunk 288 0x7ffffffffffffdcf6220fda780000000000001c34f6aa7a7800000000000027d544e647a <|
  consChunk 288 0x80000000000000f1d784f1907fffffffffffff7601f7ec7c80000000000001d7685a42a4 <|
  consChunk 288 0x7fffffffffffff893d78073380000000000000cce050af717fffffffffffff5b45976291 <|
  consChunk 288 0x800000000000004cb5be64ca800000000000006e7525ed357fffffffffffff51101f49fe <|
  consChunk 288 0x800000000000000f330243f57fffffffffffffcad8d66a6080000000000000018380ec75 <|
  consChunk 288 0x800000000000000ecc538de77fffffffffffff99dc3bf8af800000000000006558daedc8 <|
  consChunk 288 0x7ffffffffffffffe9ea4b64c7ffffffffffffff1ffc49da6800000000000005e57e06ae2 <|
  consChunk 288 0x80000002db55d94e69f8e47780000002fa6ee6a7718a16547ffffffffffffffec3b86c1e <|
  consChunk 288 0x800000007e852f6e64ee644080000000fa2457760f8646df8000000206f2d4937f7fa120 <|
  consChunk 288 0x80000000064b111cc8b62ada800000003dfd7f2a67ad4cc9800000005aa3994b36a8d0ab <|
  consChunk 288 0x800000000aa50594037ee2c6800000001275d34d2e79dd878000000023aec4b628cb80e8 <|
  consChunk 288 0x8000000003abdec97d286c03800000000761e454aee74e378000000003ecbc3cd6f2ae2b <|
  consChunk 288 0x8000000003628da22ad50db580000000003155899d94359280000000053c643c5b055e31 <|
  consChunk 288 0x8000000001e2ed8a206c68208000000001eb9224502e01f58000000000957c667e4f895e <|
  consChunk 288 0x8000000000149f93a95920ed80000000029476a117a793b980000000002c86fd578fd810 <|
  consChunk 288 0x8000000000000006046e33a180000000000b8efb90d02a998000000000f1cd64d8233dc2 <|
  0x800000000008ec4af296d72b800000000008f35a996449fa800000000000000012e02e80

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4589` pass. -/
theorem node4589_first : firstCheck 4589 node4589 = true := by
  cega

/-- The fields `13` to `24` of the node `4589` pass. -/
theorem node4589_second : fieldsCheck 13 12 4589 node4589 = true := by
  cega

/-- The stored value of the node `4590`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4590 : ℕ :=
  consChunk 288 0x7ffffffffffffaa9bb635bf17ffffffffffff82b3dca4d6c80000000000007c8197c9715 <|
  consChunk 288 0x7ffffffffffffdc6373ad46b80000000000001ca97391dd68000000000000283333d2049 <|
  consChunk 288 0x80000000000000f3556d5e407fffffffffffff74df29eb7b80000000000001dc0e00fc4b <|
  consChunk 288 0x7fffffffffffff87e977d9ad80000000000000d10c97700b7fffffffffffff57c49ac97b <|
  consChunk 288 0x800000000000004c3550b551800000000000006fe64cadb07fffffffffffff5002b5d0f3 <|
  consChunk 288 0x80000000000000106508c3ac7fffffffffffffc978f79d3180000000000000017009ca67 <|
  consChunk 288 0x800000000000000ea93d43617fffffffffffff9754d00a1b800000000000006708d3d38a <|
  consChunk 288 0x7ffffffffffffffe2b97263e7ffffffffffffff27f0451ab800000000000005df2cf33a4 <|
  consChunk 288 0x80000002db374ca31abcd32d80000002f7846b409fa4308f7ffffffffffffffe2e779105 <|
  consChunk 288 0x800000007e93cbfd4b27175680000000fa5bfc5de18d3c448000000207e45b431d727b11 <|
  consChunk 288 0x80000000064bb0caf9367126800000003e1d696b2b692989800000005ad926cf4ef4d964 <|
  consChunk 288 0x800000000ab071a6d34d42b08000000012799769a1a25a1c8000000023a7f2b4b8c26b01 <|
  consChunk 288 0x8000000003ad6600a9e10967800000000762a4e54304ca988000000003f28098871c0dbe <|
  consChunk 288 0x8000000003621cb58933659b800000000031ae6bb3b3ae1e800000000538fead42e520e5 <|
  consChunk 288 0x8000000001e7aafee1bd59548000000001ec52dd46ff4a9e800000000095854d24cb8e77 <|
  consChunk 288 0x800000000014b9a62d84ec33800000000294792cd88bd7f480000000002c0510fc9c2d4a <|
  consChunk 288 0x8000000000000006218e8f9580000000000b8cd4ec5a2e9a8000000000f07f617d505653 <|
  0x800000000008f56c992a10ad800000000008fc9128eb6a7780000000000000001313add0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4590` pass. -/
theorem node4590_first : firstCheck 4590 node4590 = true := by
  cega

/-- The fields `13` to `24` of the node `4590` pass. -/
theorem node4590_second : fieldsCheck 13 12 4590 node4590 = true := by
  cega

/-- The stored value of the node `4591`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4591 : ℕ :=
  consChunk 288 0x7ffffffffffffa9ae5c5280e7ffffffffffff80ba7d9058480000000000007eebb86e13e <|
  consChunk 288 0x7ffffffffffffdbd1b08ea5780000000000001d1cc661ba58000000000000288e0a3f549 <|
  consChunk 288 0x80000000000000f4c1771efc7fffffffffffff73c67f58f680000000000001e095850173 <|
  consChunk 288 0x7fffffffffffff86a2515dc980000000000000d533a9f42d7fffffffffffff543fca3f50 <|
  consChunk 288 0x800000000000004badebf9c4800000000000007153727d667fffffffffffff4f08738208 <|
  consChunk 288 0x8000000000000011a14816af7fffffffffffffc8126c94d98000000000000001631a2b6f <|
  consChunk 288 0x800000000000000e8af1fa637fffffffffffff94d4390ab58000000000000068b72f3b3b <|
  consChunk 288 0x7ffffffffffffffdc1420b6a7ffffffffffffff302eeeaa4800000000000005d79106e57 <|
  consChunk 288 0x80000002db28443671967c6680000002f4a5eaf64a10bd107ffffffffffffffd9ec1c055 <|
  consChunk 288 0x800000007ea43a579eafaa0e80000000fa95a217669f56728000000208dd4da1066c9681 <|
  consChunk 288 0x80000000064c568998d6e1e6800000003e3dbdded90c827a800000005b107442b1362ee6 <|
  consChunk 288 0x800000000abc2615a79e5bfc80000000127de2005b80c5908000000023a1657d87b539e8 <|
  consChunk 288 0x8000000003aefe97e941a7b080000000076341ae56b54abc8000000003f83f6230e7b729 <|
  consChunk 288 0x800000000361c558f1d6b7fb80000000003203d41a0bc099800000000535a2fdb8c1454f <|
  consChunk 288 0x8000000001ec822e92b13d418000000001ed19e254dec4b38000000000959feb15a0a0c5 <|
  consChunk 288 0x800000000014d83d9bcacd888000000002945dbbb4c3622080000000002b869a4441582d <|
  consChunk 288 0x80000000000000063f41911c80000000000b8a85238021ee8000000000ef367c97d34876 <|
  0x800000000008fe9960d0104180000000000905d3193a776a80000000000000001347a1e6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4591` pass. -/
theorem node4591_first : firstCheck 4591 node4591 = true := by
  cega

/-- The fields `13` to `24` of the node `4591` pass. -/
theorem node4591_second : fieldsCheck 13 12 4591 node4591 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
