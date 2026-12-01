/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0006
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `144` to `151` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `144` to `151`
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

* `node0144` to `node0151`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0144_first`, `_second` to `node0151_first`, `_second`: the two tests of a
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

/-- The stored value of the node `144`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0144 : ℕ :=
  consChunk 288 0x8000000000000027bf9f6a80800000000000003073744aee7fffffffffffffd008e5cfc6 <|
  consChunk 288 0x800000000000000abeeced1f7fffffffffffffecd4ab69727fffffffffffffe33f2606ad <|
  consChunk 288 0x800000000000000348e100597fffffffffffffffa9d8fa9d7ffffffffffffffcc1947adc <|
  consChunk 288 0x7ffffffffffffffafe15cdcc8000000000000009386c1f377ffffffffffffff89595eba0 <|
  consChunk 288 0x8000000000000008064ff5e980000000000000057d4b138d7ffffffffffffff5542f3d4c <|
  consChunk 288 0x8000000000000006112274e87ffffffffffffffbf34304d980000000000000063d26dfa9 <|
  consChunk 288 0x7ffffffffffffffc148023377ffffffffffffffb5c533ed17ffffffffffffffa79ea7e66 <|
  consChunk 288 0x7ffffffffffffffbbd4cd79c7ffffffffffffffc08aa81777ffffffffffffffe6e43fd17 <|
  consChunk 288 0x80000000020b80bca824b0748000000002033b4c3c818a368000000000000001e1eab809 <|
  consChunk 288 0x800000000054b05a3251fc6a8000000000b940151d2276568000000001663d097b2867fb <|
  consChunk 288 0x800000000002e8a0fddd9b03800000000010a5d0919e17d58000000000224fedd481dad6 <|
  consChunk 288 0x800000000026f90d2ab30685800000000024797a66c75d09800000000018da0d4e02ff40 <|
  consChunk 288 0x800000000018a3063db4afde80000000002af09b5838f10f80000000000ae9a548f22d88 <|
  consChunk 288 0x80000000000ee6a33d36e236800000000008e403bde6721080000000001a19d9789b82d1 <|
  consChunk 288 0x80000000000a24012a6077b980000000000a1f655862eefd8000000000097925f49455f0 <|
  consChunk 288 0x800000000003ff85aca834bc80000000000a2b74d01694318000000000048ac6b8a45e2c <|
  consChunk 288 0x800000000000000012c45da8800000000001c09b5550b2f5800000000011152b68bd6dff <|
  0x800000000000371934b18c7680000000000037c3ee281ccb8000000000000000014c1f8b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `144` pass. -/
theorem node0144_first : firstCheck 144 node0144 = true := by
  cega

/-- The fields `13` to `24` of the node `144` pass. -/
theorem node0144_second : fieldsCheck 13 12 144 node0144 = true := by
  cega

/-- The stored value of the node `145`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0145 : ℕ :=
  consChunk 288 0x8000000000000027ef3f85da8000000000000030cf20fcf77fffffffffffffcf9f989a90 <|
  consChunk 288 0x800000000000000a7d5d49017fffffffffffffecf89b46d17fffffffffffffe33d093c99 <|
  consChunk 288 0x80000000000000039f2e22717fffffffffffffff8ab827197ffffffffffffffd118980e1 <|
  consChunk 288 0x7ffffffffffffffae4a31cc5800000000000000969bf45ea7ffffffffffffff84a990133 <|
  consChunk 288 0x8000000000000007f9519a4c80000000000000055dabf1da7ffffffffffffff540c08310 <|
  consChunk 288 0x8000000000000005f85b8d4b7ffffffffffffffc1d1ff30480000000000000064e039103 <|
  consChunk 288 0x7ffffffffffffffc2fff14db7ffffffffffffffb9b914ab87ffffffffffffffa5fadce0a <|
  consChunk 288 0x7ffffffffffffffb878e0be77ffffffffffffffc3c4113c37ffffffffffffffe2b44602d <|
  consChunk 288 0x80000000020f242358c36e9e8000000002081312f3baccde8000000000000001a93b22fd <|
  consChunk 288 0x800000000052eb534e1df7a88000000000b7d86fe7208234800000000166b9fd6dbb1b52 <|
  consChunk 288 0x80000000000300c603650d1f800000000010946f1d9698ff8000000000212be3b298d05d <|
  consChunk 288 0x80000000002799616ff3a78780000000002592f2dd6e723b800000000019c2ee9a327099 <|
  consChunk 288 0x800000000018a41792f83b4d80000000002ad450b26bc1d080000000000b0187e5b728aa <|
  consChunk 288 0x80000000000e6080c9a0e16a800000000009008f3aed9916800000000019733dc741baac <|
  consChunk 288 0x8000000000097b4d63d3361580000000000a6f7327fdc4a980000000000911121eed1a13 <|
  consChunk 288 0x800000000003b5d73ea7351e80000000000aa22ffbb9c2e8800000000004737a9eddb764 <|
  consChunk 288 0x800000000000000012f1008a800000000001af224332f4ec800000000011dc69e5be4816 <|
  0x80000000000037679b2777c2800000000000380ff762e7c28000000000000000014e3f4a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `145` pass. -/
theorem node0145_first : firstCheck 145 node0145 = true := by
  cega

/-- The fields `13` to `24` of the node `145` pass. -/
theorem node0145_second : fieldsCheck 13 12 145 node0145 = true := by
  cega

/-- The stored value of the node `146`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0146 : ℕ :=
  consChunk 288 0x80000000000000281ddee8e980000000000000312a3faf8d7fffffffffffffcf3684c50a <|
  consChunk 288 0x800000000000000a3aa797987fffffffffffffed1de42e577fffffffffffffe33c3460a8 <|
  consChunk 288 0x8000000000000003f547da2f7fffffffffffffff6b7a228d7ffffffffffffffd621ddc3a <|
  consChunk 288 0x7ffffffffffffffacc8fbc868000000000000009994ef7497ffffffffffffff800b6f704 <|
  consChunk 288 0x8000000000000007e9aae21c80000000000000053dcb75787ffffffffffffff52fd871f9 <|
  consChunk 288 0x8000000000000005dd1d72c47ffffffffffffffc489685cf80000000000000065d651923 <|
  consChunk 288 0x7ffffffffffffffc4d18c9827ffffffffffffffbdce781d57ffffffffffffffa4623a46e <|
  consChunk 288 0x7ffffffffffffffb52d79ace7ffffffffffffffc71246a917ffffffffffffffde7fd779b <|
  consChunk 288 0x800000000212beae542aba9180000000020ce9dcf5cd01868000000000000001700b06ff <|
  consChunk 288 0x800000000051241f79467ae28000000000b6652fe72e3eee8000000001672744579a3aca <|
  consChunk 288 0x8000000000031a731f1ec77e8000000000108e9c4b8494d48000000000200fa310fd7c2a <|
  consChunk 288 0x8000000000282f3f842c3765800000000026aa2048e3703b80000000001ab3d55bbf87ad <|
  consChunk 288 0x800000000018a8084bb62aa980000000002aa8310d871ab780000000000b15420343e398 <|
  consChunk 288 0x80000000000ddbffdaaf005b80000000000919cf5eabf771800000000018c3fda9fdbcf5 <|
  consChunk 288 0x800000000008ddfd63c536e480000000000abf323813d319800000000008a916daa32df1 <|
  consChunk 288 0x80000000000372568213cf2880000000000b25003da87ae78000000000045d9b8622e932 <|
  consChunk 288 0x8000000000000000131d817f800000000001a496e44d61c8800000000012a4c2e99153a2 <|
  0x80000000000037c5fa4cbc41800000000000385f7ea36623800000000000000001505dad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `146` pass. -/
theorem node0146_first : firstCheck 146 node0146 = true := by
  cega

/-- The fields `13` to `24` of the node `146` pass. -/
theorem node0146_second : fieldsCheck 13 12 146 node0146 = true := by
  cega

/-- The stored value of the node `147`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0147 : ℕ :=
  consChunk 288 0x80000000000000284b202af98000000000000031846d5ace7fffffffffffffcece09d924 <|
  consChunk 288 0x8000000000000009f694a2807fffffffffffffed44c84f377fffffffffffffe33cf5a967 <|
  consChunk 288 0x80000000000000044b4e0afc7fffffffffffffff4c112da17ffffffffffffffdb37b2080 <|
  consChunk 288 0x7ffffffffffffffab5d04ea88000000000000009c72d1c657ffffffffffffff7b7d84b93 <|
  consChunk 288 0x8000000000000007d77335fc80000000000000051db22a387ffffffffffffff52164860b <|
  consChunk 288 0x8000000000000005bf8046277ffffffffffffffc758ddb7680000000000000066b4fc472 <|
  consChunk 288 0x7ffffffffffffffc6bba13247ffffffffffffffc202d94757ffffffffffffffa2d55d064 <|
  consChunk 288 0x7ffffffffffffffb1f50f6537ffffffffffffffca73487247ffffffffffffffda499991f <|
  consChunk 288 0x8000000002164beff9daf341800000000211bb614baceaef8000000000000001367da33e <|
  consChunk 288 0x80000000004f5b0f4524ab8c8000000000b4e53630551f8380000000016781cfee1ecb8b <|
  consChunk 288 0x80000000000335e00194867780000000001095c5a06cf25c80000000001efc6efc0f272c <|
  consChunk 288 0x800000000028bb73e0560de1800000000027c004f521892580000000001bae1d2743414d <|
  consChunk 288 0x800000000018aec598726bbb80000000002a6d532679ae5280000000000b251d40e44f5f <|
  consChunk 288 0x80000000000d59e9bf6e31758000000000092fd1bbcf060d8000000000180d5edcf9530e <|
  consChunk 288 0x8000000000084ceb9013fe3780000000000b0e8c8775067a80000000000841f61b728b58 <|
  consChunk 288 0x8000000000033543f45121a580000000000bb34d3a75cbf78000000000044968034e5c63 <|
  consChunk 288 0x80000000000000001349df46800000000001a0d31e9072258000000000136d03299a9836 <|
  0x8000000000003823bbf3999080000000000038bdd1735ed9800000000000000001527aae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `147` pass. -/
theorem node0147_first : firstCheck 147 node0147 = true := by
  cega

/-- The fields `13` to `24` of the node `147` pass. -/
theorem node0147_second : fieldsCheck 13 12 147 node0147 = true := by
  cega

/-- The stored value of the node `148`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0148 : ℕ :=
  consChunk 288 0x800000000000002876a41d108000000000000031dd4495d17fffffffffffffce6689e44e <|
  consChunk 288 0x8000000000000009b0ed61ae7fffffffffffffed6d8a2d857fffffffffffffe33f9c45b4 <|
  consChunk 288 0x8000000000000004a15fdd7c7fffffffffffffff2c6fc4ed7ffffffffffffffe05ca5898 <|
  consChunk 288 0x7ffffffffffffffaa059b9958000000000000009f36b2add7ffffffffffffff76fe63323 <|
  consChunk 288 0x8000000000000007c2c23f878000000000000004fd695d107ffffffffffffff515525f13 <|
  consChunk 288 0x80000000000000059f9c3b287ffffffffffffffca3ec5501800000000000000677c7726c <|
  consChunk 288 0x7ffffffffffffffc8bd011c07ffffffffffffffc653aa2ca7ffffffffffffffa154ed67d <|
  consChunk 288 0x7ffffffffffffffaed21cf9e7ffffffffffffffcde51c0e47ffffffffffffffd6143c9ab <|
  consChunk 288 0x800000000219c815c041412a80000000021683e17e8091958000000000000000fcb5a439 <|
  consChunk 288 0x80000000004d90c0c1fda9ba8000000000b357cd5e9c9de4800000000167c71ee23d22e3 <|
  consChunk 288 0x80000000000353457f0bcb6f800000000010ab6d275741d280000000001df3bd0e4a8569 <|
  consChunk 288 0x8000000000293ebb199fb20a800000000028d593b04c1eb080000000001cb31edce67872 <|
  consChunk 288 0x800000000018b83b374a37d780000000002a24bd0a7cc0bb80000000000b315c7c9b18f2 <|
  consChunk 288 0x80000000000cdafc39b8735a800000000009429fdf1305c88000000000175095fd04dd6d <|
  consChunk 288 0x800000000007c8ceb9abe14b80000000000b5d6c3c0419f4800000000007dc5e10b5ddbb <|
  consChunk 288 0x800000000002fecc617612e480000000000c4c6667eedc5c800000000004371405921856 <|
  consChunk 288 0x8000000000000000137618a1800000000001a3a0827e8b6680000000001433f1bd715000 <|
  0x800000000000388005b4de32800000000000391aa9c21f8e800000000000000001549645

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `148` pass. -/
theorem node0148_first : firstCheck 148 node0148 = true := by
  cega

/-- The fields `13` to `24` of the node `148` pass. -/
theorem node0148_second : fieldsCheck 13 12 148 node0148 = true := by
  cega

/-- The stored value of the node `149`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0149 : ℕ :=
  consChunk 288 0x8000000000000028a01e16c080000000000000323472f77f7fffffffffffffce0054d54f <|
  consChunk 288 0x80000000000000096988ba807fffffffffffffed985d52e97fffffffffffffe34467061e <|
  consChunk 288 0x8000000000000004f791746f7fffffffffffffff0c8ca6b57ffffffffffffffe59287747 <|
  consChunk 288 0x7ffffffffffffffa8c25474f800000000000000a1e1367dc7ffffffffffffff728d34388 <|
  consChunk 288 0x8000000000000007abab00758000000000000004dcfa20bb7ffffffffffffff50b9557e0 <|
  consChunk 288 0x80000000000000057d8689607ffffffffffffffcd39b0b94800000000000000682ce5c91 <|
  consChunk 288 0x7ffffffffffffffcad4917ea7ffffffffffffffcabe8b1647ffffffffffffff9fe18c291 <|
  consChunk 288 0x7ffffffffffffffabc700cd77ffffffffffffffd165ddad17ffffffffffffffd1e24f4aa <|
  consChunk 288 0x80000000021d30bc990357c680000000021b40fae485c4408000000000000000c2d43a4a <|
  consChunk 288 0x80000000004bc6133c35a5c88000000000b1bce031bda08a800000000167f5ccfd8b5ef9 <|
  consChunk 288 0x80000000000372cf04af4ba6800000000010d0d21d8bbe5d80000000001cf6f5147a5ec0 <|
  consChunk 288 0x800000000029b97dd7b58028800000000029eb4eeaf57d8180000000001dc3c57feba61a <|
  consChunk 288 0x800000000018c454d3e5e90c800000000029cf324f435ab980000000000b3a27b5a09b17 <|
  consChunk 288 0x80000000000c5fdec41cfdbf800000000009523d931781f98000000000168eab8090b757 <|
  consChunk 288 0x800000000007523d2d3dc64a80000000000babbbcdfb423780000000000778e9290f3b40 <|
  consChunk 288 0x800000000002cf0c0a7b369680000000000cef8e10312eb680000000000426cbf9ed295b <|
  consChunk 288 0x800000000000000013a22c56800000000001acbca3d3a541800000000014f859c9eb250c <|
  0x80000000000038da3c8c635080000000000039756c86539c80000000000000000156b06e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `149` pass. -/
theorem node0149_first : firstCheck 149 node0149 = true := by
  cega

/-- The fields `13` to `24` of the node `149` pass. -/
theorem node0149_second : fieldsCheck 13 12 149 node0149 = true := by
  cega

/-- The stored value of the node `150`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0150 : ℕ :=
  consChunk 288 0x8000000000000028c764698d800000000000003289ca83c77fffffffffffffcd9b979fb7 <|
  consChunk 288 0x800000000000000920565b9e7fffffffffffffedc55a19dd7fffffffffffffe34b766b95 <|
  consChunk 288 0x80000000000000054de3f5417ffffffffffffffeec65f4da7ffffffffffffffead9d4c89 <|
  consChunk 288 0x7ffffffffffffffa7933c0e0800000000000000a4723c8337ffffffffffffff6e2a21867 <|
  consChunk 288 0x8000000000000007923817158000000000000004bc6c59117ffffffffffffff5042abe09 <|
  consChunk 288 0x8000000000000005594f36477ffffffffffffffd0488938e80000000000000068c6456ca <|
  consChunk 288 0x7ffffffffffffffcd015281e7ffffffffffffffcf4174e4b7ffffffffffffff9e7bc0588 <|
  consChunk 288 0x7ffffffffffffffa8d5e08357ffffffffffffffd4f3cae587ffffffffffffffcdb61a223 <|
  consChunk 288 0x800000000220857ce275bc0780000000021ff233a312a66a800000000000000088f88724 <|
  consChunk 288 0x800000000049fc0e4cfd73038000000000b015109063a1168000000001680deafbb47d83 <|
  consChunk 288 0x800000000003948eee45bea280000000001106a7e6da582780000000001c0733f71385e3 <|
  consChunk 288 0x80000000002a2ba31bf37fe480000000002b0102e5e1795780000000001ee03b85c591fa <|
  consChunk 288 0x800000000018d2ff39b4c82f8000000000296d165f3dcb9c80000000000b3f7ffab6f5c8 <|
  consChunk 288 0x80000000000be91d80d516b48000000000095ea999f3e7b6800000000015c86ef0e6dd26 <|
  consChunk 288 0x800000000006e9b4e5db4a1780000000000bf9664e1b6b71800000000007182405bb9804 <|
  consChunk 288 0x800000000002a613318f06eb80000000000d9c03ffa770c980000000000418b926a748d8 <|
  consChunk 288 0x800000000000000013ce1931800000000001bbddc50ea6b6800000000015b912cb6e4b19 <|
  0x800000000000393229ec570e80000000000039cde32d18d480000000000000000158c920

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `150` pass. -/
theorem node0150_first : firstCheck 150 node0150 = true := by
  cega

/-- The fields `13` to `24` of the node `150` pass. -/
theorem node0150_second : fieldsCheck 13 12 150 node0150 = true := by
  cega

/-- The stored value of the node `151`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0151 : ℕ :=
  consChunk 288 0x8000000000000028ec7955c08000000000000032dd4b48df7fffffffffffffcd3852e12a <|
  consChunk 288 0x8000000000000008d5644d217fffffffffffffedf477482a7fffffffffffffe354c53269 <|
  consChunk 288 0x8000000000000005a441a9587ffffffffffffffecc02c0d47fffffffffffffff03170166 <|
  consChunk 288 0x7ffffffffffffffa678ed55f800000000000000a6e8b91917ffffffffffffff69d6875be <|
  consChunk 288 0x8000000000000007766a040e80000000000000049bc602eb7ffffffffffffff4ff1bba04 <|
  consChunk 288 0x8000000000000005330034dc7ffffffffffffffd36aa716b80000000000000069486b40b <|
  consChunk 288 0x7ffffffffffffffcf425f0aa7ffffffffffffffd3dacd3217ffffffffffffff9d23e9f4a <|
  consChunk 288 0x7ffffffffffffffa600977707ffffffffffffffd88d448c77ffffffffffffffc9918aa0b <|
  consChunk 288 0x800000000223c8076debf53c800000000224991d1ed1205680000000000000004f3f7ec8 <|
  consChunk 288 0x80000000004833bea59dc5e98000000000ae61a5812dd6ee80000000016811044811ff11 <|
  consChunk 288 0x800000000003b87820683cbf8000000000114ce9d87bc1f080000000001b251d17bb5c7c <|
  consChunk 288 0x80000000002a9481e42a7dd880000000002c15a92042a1a280000000002007c185dfe6fb <|
  consChunk 288 0x800000000018e429134a68fa800000000028fe68252b1b5480000000000b413d870f69af <|
  consChunk 288 0x80000000000b772a2ef6a29080000000000967e07d5c1cc3800000000014fe79c835651a <|
  consChunk 288 0x8000000000068fa5c4993df980000000000c4657b5dd4cee800000000006ba96f30b32f4 <|
  consChunk 288 0x80000000000283eab0e4d1c480000000000e510d1d8dbf5f8000000000040d05efdcf2a9 <|
  consChunk 288 0x800000000000000013f9de05800000000001d0b6b35d45868000000000167505d824427b <|
  0x8000000000003988179990ff8000000000003a245776586f8000000000000000015ae057

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `151` pass. -/
theorem node0151_first : firstCheck 151 node0151 = true := by
  cega

/-- The fields `13` to `24` of the node `151` pass. -/
theorem node0151_second : fieldsCheck 13 12 151 node0151 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
