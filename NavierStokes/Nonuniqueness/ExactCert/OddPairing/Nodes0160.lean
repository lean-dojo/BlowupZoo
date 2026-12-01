/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0148
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1280` to `1287` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1280` to `1287`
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

* `node1280` to `node1287`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1280_first`, `_second` to `node1287_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1280`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1280 : ℕ :=
  consChunk 288 0x8000000000000007bd18ff81800000000000002a97f055197fffffffffffffda10514742 <|
  consChunk 288 0x80000000000000064ced20547ffffffffffffff764f911927ffffffffffffff421ecc70b <|
  consChunk 288 0x7ffffffffffffffc5c10bf49800000000000000368195a8c7ffffffffffffffb0e677fed <|
  consChunk 288 0x8000000000000001bc1752757ffffffffffffffe279515cb80000000000000037b6f621f <|
  consChunk 288 0x7ffffffffffffffe961d0a3c7ffffffffffffffea6965f708000000000000001b743c18c <|
  consChunk 288 0x7fffffffffffffff94ccbb11800000000000000196795cfc7fffffffffffffffff638fff <|
  consChunk 288 0x7fffffffffffffffcbf8c9798000000000000000f30f63267fffffffffffffff2d6c93c2 <|
  consChunk 288 0x7fffffffffffffff4b4796757fffffffffffffffc8e890a77ffffffffffffffefe222553 <|
  consChunk 288 0x80000000000000009c330d0180000000000000008e91f6507ffffffffffffffff956ceec <|
  consChunk 288 0x80000000000000005599c77880000000000000006a7f066580000000000000008de8729d <|
  consChunk 288 0x8000000000000000065dcd5980000000000000003526c8bf800000000000000047741268 <|
  consChunk 288 0x80000000000000001419d1b680000000000000001f85d50e80000000000000002a922902 <|
  consChunk 288 0x8000000000000000005ff60380000000000000000e1c76fd8000000000000000077a6f4e <|
  consChunk 288 0x800000000000000004530ea0800000000000000001680c7380000000000000000aa1c971 <|
  consChunk 288 0x80000000000000000524de2580000000000000000082a2da800000000000000004e83174 <|
  consChunk 288 0x800000000000000001241735800000000000000002841ea980000000000000000108fc1b <|
  consChunk 288 0x8000000000000004687b27b9800000000000000000bd746780000000000000000133680c <|
  0x80000000000000769c319a4a8000000000000a6164aa87088000000000000001a7a7e839

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1280` pass. -/
theorem node1280_first : firstCheck 1280 node1280 = true := by
  cega

/-- The fields `13` to `24` of the node `1280` pass. -/
theorem node1280_second : fieldsCheck 13 12 1280 node1280 = true := by
  cega

/-- The stored value of the node `1281`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1281 : ℕ :=
  consChunk 288 0x80000000000000079b4778e78000000000000029e2b064917fffffffffffffdab1c50787 <|
  consChunk 288 0x8000000000000006316b768a7ffffffffffffff78a47fe427ffffffffffffff4551a6e42 <|
  consChunk 288 0x7ffffffffffffffc6c2cc4748000000000000003596a8dd97ffffffffffffffb2414a2f0 <|
  consChunk 288 0x8000000000000001b470f2697ffffffffffffffe2fe5713b80000000000000036c11f1cd <|
  consChunk 288 0x7ffffffffffffffe9c76cbac7ffffffffffffffeac46bb518000000000000001af90ffb6 <|
  consChunk 288 0x7fffffffffffffff96da198b80000000000000018f8d91377fffffffffffffffff90b39d <|
  consChunk 288 0x7fffffffffffffffccaf005e8000000000000000eec9d67a7fffffffffffffff30e34bf9 <|
  consChunk 288 0x7fffffffffffffff4e54b78e7fffffffffffffffc9ab400a7fffffffffffffff0288c7c1 <|
  consChunk 288 0x8000000000000000912862258000000000000000819ef4227ffffffffffffffff992c10d <|
  consChunk 288 0x800000000000000057bc645f80000000000000006963ccb2800000000000000086d88227 <|
  consChunk 288 0x8000000000000000071df0c080000000000000003ab9560a80000000000000004c37ec6a <|
  consChunk 288 0x80000000000000001860ea968000000000000000255ab5ac800000000000000030f163f3 <|
  consChunk 288 0x80000000000000000034ed158000000000000000117505418000000000000000093f5672 <|
  consChunk 288 0x8000000000000000046c39ed800000000000000002441ddf80000000000000000cf07814 <|
  consChunk 288 0x80000000000000000632b861800000000000000000451546800000000000000006bb3dfb <|
  consChunk 288 0x800000000000000001d5bcf38000000000000000024ad884800000000000000001bbe46d <|
  consChunk 288 0x800000000000000455d76090800000000000000001355bdd800000000000000000dab790 <|
  0x800000000000008d82947e878000000000000a4a4e117d448000000000000001a7aa0a54

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1281` pass. -/
theorem node1281_first : firstCheck 1281 node1281 = true := by
  cega

/-- The fields `13` to `24` of the node `1281` pass. -/
theorem node1281_second : fieldsCheck 13 12 1281 node1281 = true := by
  cega

/-- The stored value of the node `1282`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1282 : ℕ :=
  consChunk 288 0x80000000000000077aff8a2b800000000000002931a257b77fffffffffffffdb4f6f26dc <|
  consChunk 288 0x8000000000000006172479437ffffffffffffff7ae2423857ffffffffffffff486876e91 <|
  consChunk 288 0x7ffffffffffffffc7b61212a80000000000000034b3a3e217ffffffffffffffb38b70ad8 <|
  consChunk 288 0x8000000000000001ad33dc217ffffffffffffffe379eb93380000000000000035d85288b <|
  consChunk 288 0x7ffffffffffffffea2613b667ffffffffffffffeb1e10c648000000000000001a860eb38 <|
  consChunk 288 0x7fffffffffffffff98a05df6800000000000000188ee7f157fffffffffffffffff973086 <|
  consChunk 288 0x7fffffffffffffffcd8353cc8000000000000000eacfcd967fffffffffffffff344dbc08 <|
  consChunk 288 0x7fffffffffffffff51460d3c7fffffffffffffffca8bea967fffffffffffffff06bcb57c <|
  consChunk 288 0x80000000000000006a0d015480000000000000005c9d2ef97ffffffffffffffff9b209ab <|
  consChunk 288 0x800000000000000046114a8e800000000000000051952f5c8000000000000000649154eb <|
  consChunk 288 0x80000000000000000608c9cd800000000000000031e294d580000000000000003ed7dbc8 <|
  consChunk 288 0x800000000000000015ee458080000000000000002105184b80000000000000002a4aa9d2 <|
  consChunk 288 0x8000000000000000000d4f8980000000000000000fe47f8e800000000000000008618e99 <|
  consChunk 288 0x80000000000000000385494680000000000000000254445780000000000000000baa5391 <|
  consChunk 288 0x80000000000000000594fe8f8000000000000000000dcfeb80000000000000000674be0b <|
  consChunk 288 0x800000000000000001e67aa0800000000000000001a46290800000000000000001cef8dd <|
  consChunk 288 0x8000000000000004438942898000000000000000013e8be9800000000000000000724bfc <|
  0x800000000000008c69ec69cf8000000000000a337cf4e8398000000000000001a7aaf939

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1282` pass. -/
theorem node1282_first : firstCheck 1282 node1282 = true := by
  cega

/-- The fields `13` to `24` of the node `1282` pass. -/
theorem node1282_second : fieldsCheck 13 12 1282 node1282 = true := by
  cega

/-- The stored value of the node `1283`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1283 : ℕ :=
  consChunk 288 0x80000000000000075c402408800000000000002884b9acc77fffffffffffffdbe95cec10 <|
  consChunk 288 0x8000000000000005fe174b607ffffffffffffff7d08efa8b7ffffffffffffff4b635c218 <|
  consChunk 288 0x7ffffffffffffffc89ae709380000000000000033d87ec277ffffffffffffffb4c4ef69c <|
  consChunk 288 0x8000000000000001a65f8b097ffffffffffffffe3ec11ed580000000000000034fc92d4f <|
  consChunk 288 0x7ffffffffffffffea7dc6fd37ffffffffffffffeb765c1088000000000000001a1b3f04c <|
  consChunk 288 0x7fffffffffffffff9a1f46118000000000000001829bf00a7fffffffffffffffff77230c <|
  consChunk 288 0x7fffffffffffffffce75cd6f8000000000000000e72169837fffffffffffffff37ac1d17 <|
  consChunk 288 0x7fffffffffffffff541b95df7fffffffffffffffcb8ab4b17fffffffffffffff0abe005d <|
  consChunk 288 0x8000000000000000470a55d080000000000000003df6a2fa7ffffffffffffffff9b497ae <|
  consChunk 288 0x80000000000000002f3e7fc4800000000000000036b6b78680000000000000004349c50a <|
  consChunk 288 0x80000000000000000401ad318000000000000000220bd07080000000000000002a730dc4 <|
  consChunk 288 0x80000000000000000ed31a9280000000000000001623d0a980000000000000001c1e6a71 <|
  consChunk 288 0x800000000000000000094aff80000000000000000abdefd68000000000000000059adeb3 <|
  consChunk 288 0x8000000000000000025d33bb8000000000000000018c2977800000000000000007e28211 <|
  consChunk 288 0x800000000000000003d1a21080000000000000000009d65380000000000000000451bf44 <|
  consChunk 288 0x80000000000000000149b585800000000000000001198fbc80000000000000000133217c <|
  consChunk 288 0x8000000000000004318f1ada800000000000000000d1c88e8000000000000000004fdb33 <|
  0x800000000000007c2e4226c78000000000000a1cfffec23c8000000000000001a7a8247e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1283` pass. -/
theorem node1283_first : firstCheck 1283 node1283 = true := by
  cega

/-- The fields `13` to `24` of the node `1283` pass. -/
theorem node1283_second : fieldsCheck 13 12 1283 node1283 = true := by
  cega

/-- The stored value of the node `1284`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1284 : ℕ :=
  consChunk 288 0x80000000000000073ed390768000000000000027dbb469467fffffffffffffdc7fcd8e1f <|
  consChunk 288 0x8000000000000005e6196ef27ffffffffffffff7f1b618747ffffffffffffff4e456c19b <|
  consChunk 288 0x7ffffffffffffffc97380a0980000000000000033045fa427ffffffffffffffb5f01adfa <|
  consChunk 288 0x80000000000000019fe4136e7ffffffffffffffe4565b0b6800000000000000342bf85d8 <|
  consChunk 288 0x7ffffffffffffffeacfa9c467ffffffffffffffebcd463fb80000000000000019b755051 <|
  consChunk 288 0x7fffffffffffffff9b64315d80000000000000017c8bbcf67fffffffffffffffff38eccf <|
  consChunk 288 0x7fffffffffffffffcf7f26668000000000000000e3b26c407fffffffffffffff3afde05d <|
  consChunk 288 0x7fffffffffffffff56d865107fffffffffffffffcca066de7fffffffffffffff0e937c4d <|
  consChunk 288 0x800000000000000045276a6380000000000000003f1306aa7ffffffffffffffff9a06b87 <|
  consChunk 288 0x80000000000000002646f4e080000000000000002f16bf7380000000000000003e9b4fb4 <|
  consChunk 288 0x800000000000000002b3ddc180000000000000001873e586800000000000000020072fc1 <|
  consChunk 288 0x800000000000000008fa6deb80000000000000000dbf3a33800000000000000012255d2f <|
  consChunk 288 0x8000000000000000002bfedc8000000000000000064ad24a800000000000000003389469 <|
  consChunk 288 0x800000000000000001ea03db800000000000000000912560800000000000000004be7972 <|
  consChunk 288 0x800000000000000002619a338000000000000000003c4e5280000000000000000217a53a <|
  consChunk 288 0x8000000000000000008184718000000000000000011d751e80000000000000000068ec22 <|
  consChunk 288 0x80000000000000041fe7403d80000000000000000048a21e800000000000000000904592 <|
  0x800000000000007e5c13cc8d8000000000000a06c0b931448000000000000001a7a5065d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1284` pass. -/
theorem node1284_first : firstCheck 1284 node1284 = true := by
  cega

/-- The fields `13` to `24` of the node `1284` pass. -/
theorem node1284_second : fieldsCheck 13 12 1284 node1284 = true := by
  cega

/-- The stored value of the node `1285`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1285 : ℕ :=
  consChunk 288 0x8000000000000007225b0b9e8000000000000027362683aa7fffffffffffffdd13270b00 <|
  consChunk 288 0x8000000000000005cedfed177ffffffffffffff811e982b07ffffffffffffff51140e431 <|
  consChunk 288 0x7ffffffffffffffca43c41f08000000000000003235c7e157ffffffffffffffb71116a3f <|
  consChunk 288 0x800000000000000199a59d347ffffffffffffffe4bb8cc9c80000000000000033631c081 <|
  consChunk 288 0x7ffffffffffffffeb1dc09647ffffffffffffffec22bd4888000000000000001957fb970 <|
  consChunk 288 0x7fffffffffffffff9c871d2e800000000000000176abfcfc7ffffffffffffffffeeb4c4b <|
  consChunk 288 0x7fffffffffffffffd09274148000000000000000e06cef327fffffffffffffff3e41e1ae <|
  consChunk 288 0x7fffffffffffffff5981ff427fffffffffffffffcdc0176c7fffffffffffffff124945d7 <|
  consChunk 288 0x80000000000000006666df5880000000000000005f73d66d7ffffffffffffffff980398a <|
  consChunk 288 0x800000000000000032e02879800000000000000041510b7d80000000000000005acd4779 <|
  consChunk 288 0x8000000000000000033364aa80000000000000001d414edd8000000000000000286ea5ed <|
  consChunk 288 0x80000000000000000947825a80000000000000000ed857a3800000000000000014aacde8 <|
  consChunk 288 0x80000000000000000058ffcb800000000000000006423f06800000000000000003362780 <|
  consChunk 288 0x8000000000000000028e3edc800000000000000000321952800000000000000004ddba05 <|
  consChunk 288 0x80000000000000000279b2f38000000000000000007bffb68000000000000000019ea9af <|
  consChunk 288 0x800000000000000000336eb5800000000000000001aec7e280000000000000000016bbf6 <|
  consChunk 288 0x80000000000000040e9012bb80000000000000000013c0e1800000000000000000ffcde7 <|
  0x800000000000007f87d153fc80000000000009f0b4c9bde18000000000000001a7a334c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1285` pass. -/
theorem node1285_first : firstCheck 1285 node1285 = true := by
  cega

/-- The fields `13` to `24` of the node `1285` pass. -/
theorem node1285_second : fieldsCheck 13 12 1285 node1285 = true := by
  cega

/-- The stored value of the node `1286`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1286 : ℕ :=
  consChunk 288 0x8000000000000007066310558000000000000026938e49f67fffffffffffffdda3e2ba03 <|
  consChunk 288 0x8000000000000005b80f60317ffffffffffffff8318ab5637ffffffffffffff53d5d9d0c <|
  consChunk 288 0x7ffffffffffffffcb106f347800000000000000316ae42547ffffffffffffffb82cf1c12 <|
  consChunk 288 0x8000000000000001938264ce7ffffffffffffffe51f07ad3800000000000000329dd3306 <|
  consChunk 288 0x7ffffffffffffffeb6a812347ffffffffffffffec76aa24880000000000000018fa561ec <|
  consChunk 288 0x7fffffffffffffff9da56129800000000000000170e6d94f7ffffffffffffffffea01c31 <|
  consChunk 288 0x7fffffffffffffffd1a0061d8000000000000000dd3625707fffffffffffffff4176b923 <|
  consChunk 288 0x7fffffffffffffff5c1f30907fffffffffffffffceda08777fffffffffffffff15ee29ef <|
  consChunk 288 0x80000000000000008feb64ca800000000000000084ebb12c7ffffffffffffffff9610daf <|
  consChunk 288 0x80000000000000004afde50980000000000000005ebd6f9a800000000000000081215c0f <|
  consChunk 288 0x80000000000000000519348380000000000000002cbb3afa80000000000000003d016311 <|
  consChunk 288 0x80000000000000000f8bc0788000000000000000189f1346800000000000000021b27f61 <|
  consChunk 288 0x8000000000000000006b8e9480000000000000000ab750ef8000000000000000059a7db7 <|
  consChunk 288 0x800000000000000003c67ef6800000000000000000bd6de08000000000000000082efabf <|
  consChunk 288 0x8000000000000000040b0c1c80000000000000000094fb548000000000000000034cfc8a <|
  consChunk 288 0x800000000000000000a04833800000000000000002580e978000000000000000008020f7 <|
  consChunk 288 0x8000000000000003fd87fb808000000000000000005e695c8000000000000000014407b4 <|
  0x800000000000007fb078d2cd80000000000009dad6130c6f8000000000000001a7a39e6c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1286` pass. -/
theorem node1286_first : firstCheck 1286 node1286 = true := by
  cega

/-- The fields `13` to `24` of the node `1286` pass. -/
theorem node1286_second : fieldsCheck 13 12 1286 node1286 = true := by
  cega

/-- The stored value of the node `1287`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1287 : ℕ :=
  consChunk 288 0x8000000000000006ea7bdd878000000000000025f36d43b57fffffffffffffde3275e338 <|
  consChunk 288 0x8000000000000005a14f56b87ffffffffffffff850f81ac17ffffffffffffff569135806 <|
  consChunk 288 0x7ffffffffffffffcbde14a0580000000000000030a1edd917ffffffffffffffb94893205 <|
  consChunk 288 0x80000000000000018d59ef8c7ffffffffffffffe5840d37480000000000000031d813695 <|
  consChunk 288 0x7ffffffffffffffebb84b1a87ffffffffffffffecc8f7842800000000000000189b9dcf2 <|
  consChunk 288 0x7fffffffffffffff9edb556c80000000000000016b272dc17ffffffffffffffffe68720e <|
  consChunk 288 0x7fffffffffffffffd298d3bd8000000000000000d9f41d077fffffffffffffff449b19c4 <|
  consChunk 288 0x7fffffffffffffff5eb6a0577fffffffffffffffcfdf18767fffffffffffffff19908193 <|
  consChunk 288 0x80000000000000009fc69021800000000000000090df37417ffffffffffffffff94f75e0 <|
  consChunk 288 0x80000000000000005aefb5e780000000000000006f4f8dae80000000000000009245dadf <|
  consChunk 288 0x800000000000000006d6631f80000000000000003a42c79e80000000000000004cf180ef <|
  consChunk 288 0x800000000000000016a76e2380000000000000002314223f80000000000000002e8f64fd <|
  consChunk 288 0x800000000000000000548d038000000000000000100571e2800000000000000008706b26 <|
  consChunk 288 0x80000000000000000493a5d3800000000000000001c0c20b80000000000000000bfb873b <|
  consChunk 288 0x800000000000000005cdbac480000000000000000072edba800000000000000005c21b10 <|
  consChunk 288 0x8000000000000000016ef0578000000000000000028efb128000000000000000014e7d25 <|
  consChunk 288 0x8000000000000003eccd6ca1800000000000000000eb1948800000000000000001256194 <|
  0x8000000000000084083b663780000000000009c52253b6068000000000000001a7a692d2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1287` pass. -/
theorem node1287_first : firstCheck 1287 node1287 = true := by
  cega

/-- The fields `13` to `24` of the node `1287` pass. -/
theorem node1287_second : fieldsCheck 13 12 1287 node1287 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
