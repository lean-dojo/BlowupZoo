/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0881
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7144` to `7151` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7144` to `7151`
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

* `node7144` to `node7151`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7144_first`, `_second` to `node7151_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7144`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7144 : ℕ :=
  consChunk 288 0x80000000000b6631462008218000000000144c2734ec12aa7ffffffffff24d274d7b5285 <|
  consChunk 288 0x800000000004b70666145f187ffffffffff89da5ec4e703f7ffffffffff8b8b57f24f708 <|
  consChunk 288 0x7ffffffffffcd7e59c03bc37800000000001a0ec6f1630ee7ffffffffffbd6794931bc8a <|
  consChunk 288 0x800000000000a437927d368a7ffffffffffdd96a5f299d5180000000000254bbe3cd7dc1 <|
  consChunk 288 0x7ffffffffffe9579ed41db727fffffffffff1572b824e05280000000000141b71e5a8f7a <|
  consChunk 288 0x7fffffffffffb6546bca6f868000000000011cfba57258608000000000002f6682ceab2f <|
  consChunk 288 0x7fffffffffffc194f72a6ca2800000000000d0876bb724ff7fffffffffff6f205ab2f375 <|
  consChunk 288 0x7fffffffffff8d0f888bd0347fffffffffffe49b307ed0fd7fffffffffff2bd5dea87997 <|
  consChunk 288 0x800000c63ed3d60229c6c620800000503db6a19bcb243f708000000000000e42354e776f <|
  consChunk 288 0x8000001b9a4c2b47c6d947308000001db6cec7f912e476188000004b4d2117699ad5fc80 <|
  consChunk 288 0x800000017e4e6db0e553adb9800000087516f45cea8f3bcc8000000dac367e29127c989c <|
  consChunk 288 0x800000021f0de7a762ea03e980000002f4f5511698aef56e80000005d71e7ea05a97c417 <|
  consChunk 288 0x80000000879d5db53b62597180000000e9b4e15060a0983480000000794152388c88ab5e <|
  consChunk 288 0x80000000c1a6bf656d624ebb8000000001d93f476c87d4a080000000d89de0df38bc8461 <|
  consChunk 288 0x80000000452b17c2c29b68b6800000003cd01008bd0fc9db800000001471213e20afbdbf <|
  consChunk 288 0x8000000001e0d62f9ec06ae580000000611afcdcc5a6f61f80000000042959c61ffb4ad2 <|
  consChunk 288 0x8000000000002fb0e0a245288000000000adb8451931794380000000236b2b349d450705 <|
  0x8000000000895d988d81fd6280000000008af9cd1419e7728000000000000006c08ed3c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7144` pass. -/
theorem node7144_first : firstCheck 7144 node7144 = true := by
  cega

/-- The fields `13` to `24` of the node `7144` pass. -/
theorem node7144_second : fieldsCheck 13 12 7144 node7144 = true := by
  cega

/-- The stored value of the node `7145`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7145 : ℕ :=
  consChunk 288 0x80000000000bc4d0fe6751d6800000000014d252d102624c7ffffffffff20bd053cfd25e <|
  consChunk 288 0x800000000004e1c5b5c5a6dd7ffffffffff869e84617c3bf7ffffffffff87da6ff098e2e <|
  consChunk 288 0x7ffffffffffcbc85ab8e8a5e800000000001b066c0ad25727ffffffffffbbbea4254bb45 <|
  consChunk 288 0x800000000000b05dbbe417ed7ffffffffffdcbf946e9f15c80000000000265d7074bf6ba <|
  consChunk 288 0x7ffffffffffe8e2c8236b9097fffffffffff0cad55c4cf028000000000014ad551b5a1a2 <|
  consChunk 288 0x7fffffffffffb27c0548b5a580000000000127fadb1d98d68000000000002df3a544ee54 <|
  consChunk 288 0x7fffffffffffc218abac39d7800000000000d357460252207fffffffffff68ff71e7edb3 <|
  consChunk 288 0x7fffffffffff89bb2c1d20127fffffffffffe34e8fe9a9107fffffffffff23f59e5791dc <|
  consChunk 288 0x800000c282f62cd8bec83f808000004e6a04c312cd213c208000000000000ee5b7f526e1 <|
  consChunk 288 0x8000001b1fa96d769438fdb48000001d38c0074fdf3d5fe88000004a2bf83ca4748754e0 <|
  consChunk 288 0x800000017943229394b5ea53800000084b9df8638541796e8000000d79423c0374920f3a <|
  consChunk 288 0x8000000215494b6b5628b81480000002e74e4eea3983505080000005c15f250befcfef9e <|
  consChunk 288 0x8000000085ad9ce34a13aec580000000e597a0018866fac780000000788c6be1911f1171 <|
  consChunk 288 0x80000000bf109f8d6429302f8000000001bfd84bd62f48d680000000d417cb3066351434 <|
  consChunk 288 0x8000000043721cd2e2f66e82800000003bfa4bded3362ad980000000144c4d9b0efec676 <|
  consChunk 288 0x8000000001d28a7a777b585a800000005fcd57d3404352e280000000040934bbe056ba68 <|
  consChunk 288 0x8000000000002e58cf6774708000000000ae10a4cbe27a778000000022d4264bfe1f6061 <|
  0x800000000087a4c9497bcfb980000000008946ebe4d81a148000000000000006a7633aae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7145` pass. -/
theorem node7145_first : firstCheck 7145 node7145 = true := by
  cega

/-- The fields `13` to `24` of the node `7145` pass. -/
theorem node7145_second : fieldsCheck 13 12 7145 node7145 = true := by
  cega

/-- The stored value of the node `7146`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7146 : ℕ :=
  consChunk 288 0x80000000000c198d35708e1c800000000015477a12e2ec127ffffffffff1d57e604a7bed <|
  consChunk 288 0x8000000000050850bbbaf31d7ffffffffff83c5f48115aca7ffffffffff848f95b4164d7 <|
  consChunk 288 0x7ffffffffffca3eb708033ff800000000001be6885328c1f7ffffffffffba4d1b533eda3 <|
  consChunk 288 0x800000000000bbc6dd0db0f27ffffffffffdc0517777026d80000000000274f56ab64991 <|
  consChunk 288 0x7ffffffffffe88092b11e6287fffffffffff04be013dd26e80000000000152ee2b98db18 <|
  consChunk 288 0x7fffffffffffaedeac7c6b4380000000000131f33c8ec2f98000000000002c75c2639d9a <|
  consChunk 288 0x7fffffffffffc2b0a1a8572f800000000000d58b6060df197fffffffffff6368cc90430f <|
  consChunk 288 0x7fffffffffff86bac7f3d5467fffffffffffe22db354c9447fffffffffff1cde6af0b188 <|
  consChunk 288 0x800000bea6f45cba5974bf408000004c8c336ffc74f571508000000000000f80a87c1c4d <|
  consChunk 288 0x8000001aa029f75201a918748000001cb56b287e2da3fba880000048fcaab60065c0ad00 <|
  consChunk 288 0x8000000173eda3a6af7c74928000000820b9ab4b1465f7988000000d43c7d28be79d3bc4 <|
  consChunk 288 0x800000020b21038dd1f36d9580000002d9296ec6ddf7aa1680000005aa88e10d76a21ad2 <|
  consChunk 288 0x8000000083a3cab9a74f130c80000000e15a712d0248c35d8000000077bd4ce3a5af2ae8 <|
  consChunk 288 0x80000000bc548087118bb71e8000000001a75da48a83221580000000cf6a9bf7830f8d33 <|
  consChunk 288 0x8000000041b1c34054bf1706800000003b18b693fa16d47780000000142490966a140c0f <|
  consChunk 288 0x8000000001c405054dfc8605800000005e69b0969981c84a8000000003e99ed30a314f56 <|
  consChunk 288 0x8000000000002d081ad56cc28000000000ae1bde710223b1800000002239f3dcd4b32799 <|
  0x800000000085db5b49cd49518000000000878322b3f334e680000000000000068e2ba338

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7146` pass. -/
theorem node7146_first : firstCheck 7146 node7146 = true := by
  cega

/-- The fields `13` to `24` of the node `7146` pass. -/
theorem node7146_second : fieldsCheck 13 12 7146 node7146 = true := by
  cega

/-- The stored value of the node `7147`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7147 : ℕ :=
  consChunk 288 0x80000000000c648861c27bb3800000000015abee2df8703b7ffffffffff1a9e8ac4930fb <|
  consChunk 288 0x8000000000052ab3f33c3eb57ffffffffff814ef6b2f3cb27ffffffffff81a9547859713 <|
  consChunk 288 0x7ffffffffffc8e0e29063efe800000000001caf4ab5b1a7a7ffffffffffb911e1c00854e <|
  consChunk 288 0x800000000000c67038893efc7ffffffffffdb66a04be2bd9800000000002821fd978b94e <|
  consChunk 288 0x7ffffffffffe83089bc3bef97ffffffffffefda2baac54608000000000015a06a9ddd7ba <|
  consChunk 288 0x7fffffffffffab7d046123028000000000013ae6a039a29c8000000000002aef514a3956 <|
  consChunk 288 0x7fffffffffffc35b0462270b800000000000d729907d52b67fffffffffff5e5b78358fa2 <|
  consChunk 288 0x7fffffffffff840c4eb9a7047fffffffffffe1375403cba67fffffffffff168f1568b3df <|
  consChunk 288 0x800000baad50735f12ff35408000004aa57288314bb5a260800000000000101209724e88 <|
  consChunk 288 0x8000001a1c21497e092667a08000001c2d25d92027821a1480000047bffebe8996e0a8f0 <|
  consChunk 288 0x800000016e50e146d522335e80000007f4871eb5b9209e108000000d0be9a73e2f0e959e <|
  consChunk 288 0x80000002009b9376a38d085d80000002ca907cef451a913f8000000592a9fede98e6c7ae <|
  consChunk 288 0x8000000081813282c6b9d50e80000000dd002a02bee6e7148000000076d4366e39839b31 <|
  consChunk 288 0x80000000b973daaee94bfb8d80000000018fd51acc0fef0380000000ca99bfb6e7a003ea <|
  consChunk 288 0x800000003feb6f6232c45174800000003a2be8821be7ec228000000013f9f5189f77e381 <|
  consChunk 288 0x8000000001b553d7ab7e7678800000005cf0ae936133ba908000000003caa1b1e02bf547 <|
  consChunk 288 0x8000000000002bbef23794c48000000000add566e82e4be480000000219d04e790857f64 <|
  0x800000000084025d0d269206800000000085af8084a3380580000000000000067589b7df

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7147` pass. -/
theorem node7147_first : firstCheck 7147 node7147 = true := by
  cega

/-- The fields `13` to `24` of the node `7147` pass. -/
theorem node7147_second : fieldsCheck 13 12 7147 node7147 = true := by
  cega

/-- The stored value of the node `7148`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7148 : ℕ :=
  consChunk 288 0x80000000000ca5ed0fe61f13800000000016000d2523b76e7ffffffffff188bf1381c8b4 <|
  consChunk 288 0x80000000000548ff654ec8347ffffffffff7f37863f0d6b77ffffffffff7f25e4c118d09 <|
  consChunk 288 0x7ffffffffffc7ae2c6197ade800000000001d60f798a9b177ffffffffffb80bb6477f3ca <|
  consChunk 288 0x800000000000d057f67afbd17ffffffffffdae38af10600d8000000000028d60a7c0c535 <|
  consChunk 288 0x7ffffffffffe7f22b2a9278d7ffffffffffef758c5436b9280000000000160248030aab8 <|
  consChunk 288 0x7fffffffffffa8577f0b063f80000000000142d7c9b968a58000000000002962a891d039 <|
  consChunk 288 0x7fffffffffffc41615b446c8800000000000d837fdbee24c7fffffffffff59d6024cb73d <|
  consChunk 288 0x7fffffffffff81ad8a86b8e17fffffffffffe069fdd0800a7fffffffffff1105ae4c6908 <|
  consChunk 288 0x800000b6989d65954a7d306080000048b6f5a116a12385f08000000000001098f2871982 <|
  consChunk 288 0x8000001993e60f04219cf4ac8000001ba048f8b21ea771148000004676c48680a0575320 <|
  consChunk 288 0x8000000168700df850fd096680000007c7242cf542f2566a8000000cd1cbcf0f3bef1bde <|
  consChunk 288 0x80000001f5bfd050e7f31b1480000002bb8d82cc918cde7b8000000579d19240e7fe50e2 <|
  consChunk 288 0x800000007f47315a2f74e6d380000000d88ba39cee24f27f8000000075d17ee296bc1764 <|
  consChunk 288 0x80000000b670450e4ca4921d80000000017942a4c3053cae80000000c5a8c0fbbfadd2d9 <|
  consChunk 288 0x800000003e208205543cfbea8000000039348177d5356b738000000013cc85aae9adff50 <|
  consChunk 288 0x8000000001a6854b03b92c51800000005b6311c3101c8c9a8000000003ac453b0c90efeb <|
  consChunk 288 0x8000000000002a7d7c0b00db8000000000ad395ec61f61d28000000020fdc6230f5ba82b <|
  0x8000000000821adac1a39ca4800000000083cd1212f6267480000000000000065d9e4706

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7148` pass. -/
theorem node7148_first : firstCheck 7148 node7148 = true := by
  cega

/-- The fields `13` to `24` of the node `7148` pass. -/
theorem node7148_second : fieldsCheck 13 12 7148 node7148 = true := by
  cega

/-- The stored value of the node `7149`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7149 : ℕ :=
  consChunk 288 0x80000000000cdded41389ea18000000000164440ac1a71857ffffffffff171aadb930853 <|
  consChunk 288 0x800000000005634665c72f327ffffffffff7d7d58a2f0d3d7ffffffffff7d0332d03167e <|
  consChunk 288 0x7ffffffffffc6a5c17d1f7ed800000000001dfbe76ab5deb7ffffffffffb73932a6deb11 <|
  consChunk 288 0x800000000000d97d1b2c451b7ffffffffffda7b201740c2580000000000296c391908489 <|
  consChunk 288 0x7ffffffffffe7c4e8e0374d47ffffffffffef1dcb4897edd800000000001654e07bd4585 <|
  consChunk 288 0x7fffffffffffa56e5ed8acfc80000000000149ca5a7e8ebc80000000000027d1fd03551b <|
  consChunk 288 0x7fffffffffffc4e02ed6c3db800000000000d8bd1455b13b7fffffffffff55d680b605fa <|
  consChunk 288 0x7fffffffffff7f9c228bff057fffffffffffdfc414b577cb7fffffffffff0c3f91248a5f <|
  consChunk 288 0x800000b26b7b7a8e326abb4080000046c1f281f96f2d8930800000000000111491d49cfa <|
  consChunk 288 0x8000001907d1994bec0f1fe48000001b0f300df08045a3f08000004521d5057c635f4eb0 <|
  consChunk 288 0x80000001624e99987855c3b48000000798af45a1fb0bb0408000000c9593d617854076e4 <|
  consChunk 288 0x80000001ea94d5b743accfef80000002ac2ab35bd73be70680000005600f5fac0ced6235 <|
  consChunk 288 0x800000007cf73498a85d6a8580000000d3ffb594e12a095d8000000074b591774a747bdb <|
  consChunk 288 0x80000000b34b73beb7445850800000000163a88541524ec580000000c09b40fe47e2a037 <|
  consChunk 288 0x800000003c52553f75a405d380000000383327ec8058738c80000000139c4c63eab3edcb <|
  consChunk 288 0x800000000197a7dc7417caa18000000059c1b24a130067d380000000038e8fb3ff090f01 <|
  consChunk 288 0x8000000000002943d668e3ed8000000000ac44b3afc744e480000000205c9f2de0b2d982 <|
  0x80000000008025dc5d238ec6800000000081dcdff8321bbe800000000000000645a73319

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7149` pass. -/
theorem node7149_first : firstCheck 7149 node7149 = true := by
  cega

/-- The fields `13` to `24` of the node `7149` pass. -/
theorem node7149_second : fieldsCheck 13 12 7149 node7149 = true := by
  cega

/-- The stored value of the node `7150`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7150 : ℕ :=
  consChunk 288 0x80000000000d0cc1c8b1ced580000000001678fd0b173a677ffffffffff1644f7abbbfd0 <|
  consChunk 288 0x800000000005799f4f8951307ffffffffff7c1de41393bfc7ffffffffff7b3ee51a94c55 <|
  consChunk 288 0x7ffffffffffc5c6afa9adfb8800000000001e8085261a5537ffffffffffb698cf1c09710 <|
  consChunk 288 0x800000000000e1df7caca2dd7ffffffffffda2c9704a63158000000000029e559a486ab1 <|
  consChunk 288 0x7ffffffffffe7a82a142a5917ffffffffffeed2a79c900b9800000000001698a2f45dd7c <|
  consChunk 288 0x7fffffffffffa2c1b7d9b92b8000000000014fc2c1ee167a800000000000263f60c85e04 <|
  consChunk 288 0x7fffffffffffc5b7c0d7d96c800000000000d8bf78f8e3dc7fffffffffff525a9a5cd19f <|
  consChunk 288 0x7fffffffffff7dd5a03e808a7fffffffffffdf43da15c9a37fffffffffff083970873743 <|
  consChunk 288 0x800000ae2894c9e6166aef0080000044c79f86e92c63f4c080000000000011842ca4519b <|
  consChunk 288 0x80000018783f56156e6c12588000001a7a38bf9fb9a666c880000043c210b2b354e45600 <|
  consChunk 288 0x800000015bf02b84d263ff608000000769473ba95a49f41c8000000c576885947a81ac9c <|
  consChunk 288 0x80000001df21f91cbad62ca7800000029c72591091e865ad800000054573c34650c47bb5 <|
  consChunk 288 0x800000007a92b821017dfb2280000000cf5f315a4f5a6f92800000007380ed8bce35d909 <|
  consChunk 288 0x80000000b00735d0584e5d2780000000014f0770d64df13280000000bb74f028b1f8641b <|
  consChunk 288 0x800000003a8239a8869e60e4800000003728883507727d7480000000136952e0fbe1603c <|
  consChunk 288 0x800000000188ca0224090af480000000580d7f915b87376880000000037185eef46e5260 <|
  consChunk 288 0x80000000000028121774d33c8000000000aaf538bc3e72ea800000001fb9f1fee66889b1 <|
  0x80000000007e246564e367a280000000007fdfee5efd8cb580000000000000062e10ac0f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7150` pass. -/
theorem node7150_first : firstCheck 7150 node7150 = true := by
  cega

/-- The fields `13` to `24` of the node `7150` pass. -/
theorem node7150_second : fieldsCheck 13 12 7150 node7150 = true := by
  cega

/-- The stored value of the node `7151`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7151 : ℕ :=
  consChunk 288 0x80000000000d32a9a7044a2b8000000000169ec005e9f3577ffffffffff1604b5c0eac13 <|
  consChunk 288 0x8000000000058c234050bd9d7ffffffffff7b1665f81cbff7ffffffffff79d662b73a16a <|
  consChunk 288 0x7ffffffffffc50fe84e68ce5800000000001eef4ccd348277ffffffffffb628e5f836c64 <|
  consChunk 288 0x800000000000e97fb7a252c37ffffffffffd9f7177f4163d800000000002a424ec9df0d6 <|
  consChunk 288 0x7ffffffffffe79b4c9f9247a7ffffffffffee93d719bfa498000000000016ce06b842665 <|
  consChunk 288 0x7fffffffffffa051717b2fed80000000000154c62d1b6c1e80000000000024acc3037f63 <|
  consChunk 288 0x7fffffffffffc69b54d4e465800000000000d845fd4d06b37fffffffffff4f5f8fe9efb3 <|
  consChunk 288 0x7fffffffffff7c57741cdcce7fffffffffffdee771b8a2617fffffffffff04ef62a6c4bb <|
  consChunk 288 0x800000a9d299dbc57a1da10080000042c931fa607242df2080000000000011e71fc8f05e <|
  consChunk 288 0x80000017e58c4585653cee9480000019e1c255385865de3080000042585e30c844538410 <|
  consChunk 288 0x8000000155589c34f8d3520a80000007390b1707cd24bc6a8000000c1771ab293e4c773e <|
  consChunk 288 0x80000001d36ebccbcbe85571800000028c6ec61e5f108dcb800000052a0f97558a4c673e <|
  consChunk 288 0x80000000781b448fd79839d780000000caacde9078a5176380000000723425e3a0fa5daf <|
  consChunk 288 0x80000000aca572e19034616e80000000013b5eb4b2b0bf9d80000000b63986ef4e3c234c <|
  consChunk 288 0x8000000038b174189397028580000000361553b9469a71e6800000001333a257269fed47 <|
  consChunk 288 0x800000000179fa0300cf16f48000000056477ef3ddd63c478000000003552b7364d3d395 <|
  consChunk 288 0x80000000000026e84dcde9378000000000a949b48cfa1fab800000001f161a9672ae2c37 <|
  0x80000000007c177551bccd8b80000000007dd73d7437c80880000000000000061689003e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7151` pass. -/
theorem node7151_first : firstCheck 7151 node7151 = true := by
  cega

/-- The fields `13` to `24` of the node `7151` pass. -/
theorem node7151_second : fieldsCheck 13 12 7151 node7151 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
