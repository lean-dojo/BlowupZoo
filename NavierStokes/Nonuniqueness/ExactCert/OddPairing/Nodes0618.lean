/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0606
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4944` to `4951` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4944` to `4951`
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

* `node4944` to `node4951`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4944_first`, `_second` to `node4951_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4944`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4944 : ℕ :=
  consChunk 288 0x7ffffffffffef7f6485eef947ffffffffffc78fe8d0fe928800000000004b51574a74476 <|
  consChunk 288 0x7fffffffffffd0fdf3340172800000000001332b77b165c0800000000000af2d25ac2428 <|
  consChunk 288 0x80000000000030c5fdb86f6680000000000016df74decd52800000000000de36903725fa <|
  consChunk 288 0x80000000000066373b6dfd528000000000005c7acd71b7537fffffffffff9d086585dd11 <|
  consChunk 288 0x800000000000382c03188ba980000000000001827fadef287fffffffffffa3d1a5298df0 <|
  consChunk 288 0x800000000000132131682c607ffffffffffff60c3729743b7fffffffffffc06f20a261e3 <|
  consChunk 288 0x8000000000003557ea4499987fffffffffffc6ed794ac3bf7ffffffffffff84c5444501f <|
  consChunk 288 0x8000000000001ca7167e8fbe7fffffffffffed8054061c3380000000000003c1b4408b19 <|
  consChunk 288 0x8000002bc8c8e335093348d08000001a7b106e686d4562287fffffffffffffd09c945b23 <|
  consChunk 288 0x800000057eb09c312325e93680000005038aa0e518b8597a8000000c0dcef567040778e4 <|
  consChunk 288 0x8000000030c73095ec4b782d80000001d9e7cbef16c87fd080000001fed04791aa5995dd <|
  consChunk 288 0x800000006f3a46a141ee60d98000000092354e12ae889c9f80000000e85321945b0630c5 <|
  consChunk 288 0x8000000013a294a62c58bc6c8000000030cb24151c01f52a8000000007cbd5e1b259d45c <|
  consChunk 288 0x800000001b872a1f5d2dc68a80000000025ce26e21338c6e80000000308b27216cea92d2 <|
  consChunk 288 0x8000000013f7504f8f4ed7ef8000000007fb0cc3ab1247f2800000000281f64609e74e49 <|
  consChunk 288 0x80000000004e9b86de27577b800000000d491e5b763f24b880000000029afc855b138da7 <|
  consChunk 288 0x8000000000006285fb606cfc800000000007080db1d0caa4800000000791f2f1ffbc50b4 <|
  0x80000000002ced124d4c35d980000000002a5b5a7d7ccc058000000000000009d840e8ba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4944` pass. -/
theorem node4944_first : firstCheck 4944 node4944 = true := by
  cega

/-- The fields `13` to `24` of the node `4944` pass. -/
theorem node4944_second : fieldsCheck 13 12 4944 node4944 = true := by
  cega

/-- The stored value of the node `4945`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4945 : ℕ :=
  consChunk 288 0x7fffffffffffa5dc87e1dd057ffffffffffda29132f36f77800000000003f057b732abad <|
  consChunk 288 0x8000000000001b5208a9e36b800000000000c6d3029347448000000000003ed9ca846b2c <|
  consChunk 288 0x800000000000004c9571075e8000000000002fed5fb60d1d800000000000a15f51877e28 <|
  consChunk 288 0x8000000000007338a9e309b58000000000003e4bb66099117fffffffffffc0bf4f5c4359 <|
  consChunk 288 0x8000000000002410267e6a557ffffffffffff2c3f7ca8cc57fffffffffffb6ca70f7c5b3 <|
  consChunk 288 0x8000000000000ed5f959c034800000000000074a3ca7e5a47fffffffffffc1acd5902771 <|
  consChunk 288 0x800000000000335d993ed1307fffffffffffd2d182eba1837fffffffffffee81ff8e9c19 <|
  consChunk 288 0x80000000000014f0efe01a977fffffffffffea766dd7e4a07ffffffffffff7b1ba4ab0a0 <|
  consChunk 288 0x80000027779b09ff59ce4a208000001847aa6daebe21f15c7fffffffffffffb525313257 <|
  consChunk 288 0x80000004f46309c2cff1dd968000000477544f66d28eeca18000000acb01663c81c6875e <|
  consChunk 288 0x800000002a9f6f73e280402a80000001ad3026899d3dd27a80000001c50d531bb937c470 <|
  consChunk 288 0x800000006487e4c01a71b5ec8000000083624b9d7ff4b63d80000000cefa7046af236c3b <|
  consChunk 288 0x80000000116410acb8f2f3db800000002c3c1466c5b57ff88000000006f2f9e7b52b88a9 <|
  consChunk 288 0x800000001855d31c8ae55f0f80000000025daa699cad0377800000002bf3635bf903e387 <|
  consChunk 288 0x8000000012505275c935d67980000000070c85a0e45ca01380000000023eb1ed0790a904 <|
  consChunk 288 0x8000000000464a2091ab4d01800000000bb4d7bf2af1468d80000000028c3f86a28b9555 <|
  consChunk 288 0x80000000000062c2ebce3e9c800000000006ba313c1a5eac8000000006e42f1836d8f9a5 <|
  0x80000000002a9ac7086a41cf80000000002819987ae829278000000000000009e1d9aba3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4945` pass. -/
theorem node4945_first : firstCheck 4945 node4945 = true := by
  cega

/-- The fields `13` to `24` of the node `4945` pass. -/
theorem node4945_second : fieldsCheck 13 12 4945 node4945 = true := by
  cega

/-- The stored value of the node `4946`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4946 : ℕ :=
  consChunk 288 0x80000000000054dbba459deb7ffffffffffecf832eab9a6380000000000327982197d297 <|
  consChunk 288 0x80000000000065e87f0c679d80000000000059567d5e56c57fffffffffffcdd61ddf65f8 <|
  consChunk 288 0x7fffffffffffcf954923667780000000000048f6e7b6a30c80000000000063c2c6c8f76b <|
  consChunk 288 0x8000000000007ff13cbef50c8000000000001fbf4d9e2a7b7fffffffffffe4ccb6e9e5b9 <|
  consChunk 288 0x8000000000000faf973c37967fffffffffffe3fe5200e3ab7fffffffffffca05cb0dfd3f <|
  consChunk 288 0x8000000000000a86c63c6bc6800000000000188ea5dee99a7fffffffffffc31ab1ce5561 <|
  consChunk 288 0x800000000000313750c8fb8a7fffffffffffdef6d6e748987fffffffffffe4ba0774aaff <|
  consChunk 288 0x8000000000000d186ae22ab37fffffffffffe7743a1822a27fffffffffffeba4ba7c7969 <|
  consChunk 288 0x800000234dfddde399cdc778800000161accea13256450947fffffffffffff921af9d713 <|
  consChunk 288 0x800000046fccd1d383a2c9a680000003f2c06a330dd6ceaf800000099ab64bd007cd9d38 <|
  consChunk 288 0x8000000024f8b1a2bed450918000000182098d0f38555e11800000018f0e3ba5dcaff940 <|
  consChunk 288 0x800000005a3bdbcc3ac0aaa180000000753963dea0fe758380000000b72206392e0386b2 <|
  consChunk 288 0x800000000f4d46a7f18af7128000000027d42e628d5184b780000000065094fc9e7c5262 <|
  consChunk 288 0x80000000155c21e52367ad8480000000025c540a6ee1447c8000000027847bac7ef9cc21 <|
  consChunk 288 0x8000000010afeae9c4a33a4d8000000006310901c116ab128000000001ff3cee432d4706 <|
  consChunk 288 0x80000000003fef0edb063e1b800000000a3dbde453b2f8da80000000027b7b01475844cf <|
  consChunk 288 0x80000000000062e8093f719e8000000000067b822d45e58b80000000063bb33350e5d4ab <|
  0x80000000002838cd8b185f6c800000000025c936ec84f3c88000000000000009ea8861de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4946` pass. -/
theorem node4946_first : firstCheck 4946 node4946 = true := by
  cega

/-- The fields `13` to `24` of the node `4946` pass. -/
theorem node4946_second : fieldsCheck 13 12 4946 node4946 = true := by
  cega

/-- The stored value of the node `4947`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4947 : ℕ :=
  consChunk 288 0x800000000001041dcba9e9aa7ffffffffffffe6c10208ff28000000000025bbb44f4ebd7 <|
  consChunk 288 0x800000000000b0642ce93f517fffffffffffeb38f74294377fffffffffff5cad146d1036 <|
  consChunk 288 0x7fffffffffff9edca36dafc080000000000061dba72caa3780000000000025a97485dc13 <|
  consChunk 288 0x8000000000008c4e805730c280000000000000fa51eee0eb8000000000000905989c7f0a <|
  consChunk 288 0x7ffffffffffffb22c8751a277fffffffffffd544282726e07fffffffffffdd6dc2cb8867 <|
  consChunk 288 0x80000000000006387742ecd580000000000029c38b31d0937fffffffffffc4b89bcadeaa <|
  consChunk 288 0x8000000000002ee61472e2bb7fffffffffffeb4fd53d0add7fffffffffffdb00df61b7bb <|
  consChunk 288 0x8000000000000525f888025b7fffffffffffe47e519ec5677fffffffffffdfaa77388b55 <|
  consChunk 288 0x8000001f540d96117dfc8cd880000013f87b8338b797fed87fffffffffffff67b23839fb <|
  consChunk 288 0x80000003f1f295f7cf2908b38000000376d7602bb8b7fe58800000087f4ed4703a866c60 <|
  consChunk 288 0x800000001fde8d7ed21495a68000000158c8556216bd76c7800000015d3fa20598d5c260 <|
  consChunk 288 0x80000000506b1a7b6b8209388000000067d638d220bd1c8d80000000a0f9a77217d8df5e <|
  consChunk 288 0x800000000d625c50ca46819c80000000239b754ab8c154848000000005e5bf05e3d8a8c3 <|
  consChunk 288 0x80000000129fbaa8196d397d800000000258cb1abe9c4698800000002347fab44135380e <|
  consChunk 288 0x800000000f199a0dfa910bd280000000056a4826523017768000000001c3e5d7b6c262c2 <|
  consChunk 288 0x80000000003bae5be1e7ebc28000000008e68b0c95101a55800000000268b817ee35de79 <|
  consChunk 288 0x80000000000062f51d2d73168000000000064a32bd825dbc800000000599ca84bad41ada <|
  0x800000000025c95492e68a4e8000000000236b2a1b8f30a68000000000000009f22a4560

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4947` pass. -/
theorem node4947_first : firstCheck 4947 node4947 = true := by
  cega

/-- The fields `13` to `24` of the node `4947` pass. -/
theorem node4947_second : fieldsCheck 13 12 4947 node4947 = true := by
  cega

/-- The stored value of the node `4948`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4948 : ℕ :=
  consChunk 288 0x800000000001b2c5c69cf22d8000000000012dd50d2ea15a8000000000018db1fed9c1b3 <|
  consChunk 288 0x800000000000fa65468758717fffffffffff7d0289e05c1f7ffffffffffeebee1876992b <|
  consChunk 288 0x7fffffffffff6e6108a7e1038000000000007a7a86db35797fffffffffffe75eeb0a9e8b <|
  consChunk 288 0x800000000000983e19c832977fffffffffffe2230c980aa08000000000002d3d5d00ff57 <|
  consChunk 288 0x7fffffffffffe6834a23e6027fffffffffffc6a88d461ef87ffffffffffff0eb795d0538 <|
  consChunk 288 0x80000000000001f001b158cf8000000000003ad281966d957fffffffffffc6862552af30 <|
  consChunk 288 0x8000000000002c6b3a7b26ea7ffffffffffff7ce069a62cb7fffffffffffd1633fc6a4f8 <|
  consChunk 288 0x7ffffffffffffd2282a8261a7fffffffffffe1996559b6357fffffffffffd3d2fe670d0b <|
  consChunk 288 0x8000001b91af68608d3d152480000011e4be81e825e0d9487fffffffffffff363b484e3d <|
  consChunk 288 0x800000037bd06c94d8d898a380000003049475a87340eca3800000077b0c168e5c6ec8d0 <|
  consChunk 288 0x800000001b5b8c95cb1fa8c78000000131becf342d94275d8000000130073addf46cf9d2 <|
  consChunk 288 0x80000000472a073450246ad1800000005b53657d64f3782b800000008cae6aa1b5be1c53 <|
  consChunk 288 0x800000000ba729faf23979b0800000001f99c0f4214f26f38000000005b305ad27270d4a <|
  consChunk 288 0x800000001025d09ebe6801a08000000002530000323591c3800000001f473cbeb4c38d44 <|
  consChunk 288 0x800000000d90eb4619fcc5d58000000004b9cd8fb1cb563180000000018cf5259facc122 <|
  consChunk 288 0x800000000039a63bdcc772078000000007b1b80a78cdd77580000000025405a139903631 <|
  consChunk 288 0x80000000000062ea0ac6445180000000000624864a70142f8000000004ffc0c5edf8e709 <|
  0x8000000000234cabd51b935f80000000002101444fcee1d78000000000000009f8b88fb3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4948` pass. -/
theorem node4948_first : firstCheck 4948 node4948 = true := by
  cega

/-- The fields `13` to `24` of the node `4948` pass. -/
theorem node4948_second : fieldsCheck 13 12 4948 node4948 = true := by
  cega

/-- The stored value of the node `4949`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4949 : ℕ :=
  consChunk 288 0x8000000000025ff1445a85968000000000025c3b5750cc1c800000000000be781e7a72ec <|
  consChunk 288 0x800000000001438a0433b5467fffffffffff0f3f7d2aa5967ffffffffffe7c2c173888dc <|
  consChunk 288 0x7fffffffffff3e624b23a3e480000000000092b1f9f039227fffffffffffa9314d5a0054 <|
  consChunk 288 0x800000000000a3adef34a0077fffffffffffc36112f047548000000000005146232ee4d5 <|
  consChunk 288 0x7fffffffffffd1eb9fc7aaa47fffffffffffb83eeca331de800000000000046745e1efa1 <|
  consChunk 288 0x7ffffffffffffdb267d241528000000000004ba4c331b42d7fffffffffffc882867486b5 <|
  consChunk 288 0x80000000000029c86fc64239800000000000046230bf99de7fffffffffffc7ee0f79b501 <|
  consChunk 288 0x7ffffffffffff51760cff3ce7fffffffffffdeca347a9aca7fffffffffffc82e8ac4956b <|
  consChunk 288 0x800000180e7961e41db558ac8000000fe3983b969a6710c07ffffffffffffefe2180da7c <|
  consChunk 288 0x800000030e56cacbd3faab94800000029ce26f91ecda4e4e8000000690076d16c37fbbb1 <|
  consChunk 288 0x800000001779025e0ec5d16e800000010d3c4958cb0555f18000000107c261791ccb115f <|
  consChunk 288 0x800000003e8c401f10826bcd800000004fca283cbf91cb5b800000007a6a1b9f98a7248d <|
  consChunk 288 0x800000000a1f2c90d0626a67800000001bd6a6cc7fbd0c988000000005b864d5aed69b26 <|
  consChunk 288 0x800000000df312ecf49dd31380000000024ae86a09c88a11800000001b8b52395dde41b6 <|
  consChunk 288 0x800000000c196b1388b8ffec800000000420f7016b69df3080000000015aac6accd454a9 <|
  consChunk 288 0x800000000039ee2ffa6e500e8000000006a172d81043a6b380000000023d78a3251f99fb <|
  consChunk 288 0x80000000000062c6cfc3533680000000000608d9a19a6b8980000000046edeb6d69cfff5 <|
  0x800000000020c3ee7898ca7b80000000001e8ce27d45c7df8000000000000009fe2cc9b4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4949` pass. -/
theorem node4949_first : firstCheck 4949 node4949 = true := by
  cega

/-- The fields `13` to `24` of the node `4949` pass. -/
theorem node4949_second : fieldsCheck 13 12 4949 node4949 = true := by
  cega

/-- The stored value of the node `4950`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4950 : ℕ :=
  consChunk 288 0x8000000000030ab9fdcd34c48000000000038812acf1594b7fffffffffffef12dc4baeaf <|
  consChunk 288 0x8000000000018b6f55e071677ffffffffffea27f55dab7527ffffffffffe0dfc79849129 <|
  consChunk 288 0x7fffffffffff0f213688ffaa800000000000aa603e5b127a7fffffffffff6b70cc06003b <|
  consChunk 288 0x800000000000ae8c5196fb3b7fffffffffffa4dd01cf9b2580000000000074f111ead3fe <|
  consChunk 288 0x7fffffffffffbd7712b57e437fffffffffffaa1ae61f631e80000000000017c8dd10c529 <|
  consChunk 288 0x7ffffffffffff984af96549b8000000000005c235ad1a58b7fffffffffffcaac98f16722 <|
  consChunk 288 0x80000000000026ffbb3a5b3580000000000010fc6dd101ad7fffffffffffbeae4b599038 <|
  consChunk 288 0x7fffffffffffed0e4b5e9af27fffffffffffdc1581c56eb17fffffffffffbccd635dd7b7 <|
  consChunk 288 0x80000014d1997d1d7c56d0f08000000df8f9c56443ed1de47ffffffffffffebfe9cffe3f <|
  consChunk 288 0x80000002aa675c873b499b3e800000024098373ba26a3dfb80000005c02ac5893e060b5c <|
  consChunk 288 0x80000000143ee3fe1abfd57280000000eb8c0ff56d3d1b1180000000e4c4ac0379d4bc1c <|
  consChunk 288 0x8000000036a4598b537e46b28000000045520be9d1f1ae6d800000006a529de89a245d9e <|
  consChunk 288 0x8000000008cd77a51cc0798c8000000018596240bb36d6cd8000000005f540916564086c <|
  consChunk 288 0x800000000c0b99ef80fae8938000000002407ffb1cdcc51580000000181ce12e5a119799 <|
  consChunk 288 0x800000000ab69c73c1f270708000000003a0ef9f3b77a50980000000012d458891a3b6e1 <|
  consChunk 288 0x80000000003c9631019d68018000000005b7959502c2a25e8000000002252cc106cbbdcc <|
  consChunk 288 0x800000000000628b8512aeeb800000000005f5a9b218c2b88000000003e8666280685d14 <|
  0x80000000001e30a511ee9edd80000000001d9d3ec83549df800000000000000a02e6d016

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4950` pass. -/
theorem node4950_first : firstCheck 4950 node4950 = true := by
  cega

/-- The fields `13` to `24` of the node `4950` pass. -/
theorem node4950_second : fieldsCheck 13 12 4950 node4950 = true := by
  cega

/-- The stored value of the node `4951`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4951 : ℕ :=
  consChunk 288 0x800000000003b2377abd9c3c800000000004afc8231b43cc7fffffffffff208f25671f30 <|
  consChunk 288 0x800000000001d1b1a2734fe97ffffffffffe3753d03521d37ffffffffffda1f609c5713b <|
  consChunk 288 0x7ffffffffffee0df13822277800000000000c163a0feab217fffffffffff2e6f15388322 <|
  consChunk 288 0x800000000000b8c82790a8c37fffffffffff86c033a28420800000000000980eae7f189c <|
  consChunk 288 0x7fffffffffffa941809f182b7fffffffffff9c50280cb0608000000000002af77bc23de7 <|
  consChunk 288 0x7ffffffffffff56bd92d15e08000000000006c3751dc1a2a7fffffffffffcd02d4838091 <|
  consChunk 288 0x8000000000002413802f76338000000000001d8c464240fb7fffffffffffb5b0ec502649 <|
  consChunk 288 0x7fffffffffffe5114ce7c1597fffffffffffd98007ffbe7e7fffffffffffb1bfb9888201 <|
  consChunk 288 0x80000011e1bc39e9dd6e437c8000000c28b70ef185d816ae7ffffffffffffe7c3144748f <|
  consChunk 288 0x8000000250d1d446b3eac50f80000001f075822cd36cc072800000050d28f9231050b9e3 <|
  consChunk 288 0x8000000011b3a1ce925e770c80000000ccf466adc719064080000000c7568649fdba4e6c <|
  consChunk 288 0x800000002f839b77dbf7cc7f800000003c0091119ad34802800000005c89514c5ccc9b24 <|
  consChunk 288 0x8000000007b4a7cb9ebdc586800000001528bcd6c2466d5980000000066860c4ac9f3ddb <|
  consChunk 288 0x800000000a72d542afc3d1aa800000000233c8e7d5f1384d800000001504062194c57485 <|
  consChunk 288 0x80000000096bed9d5e787d5d80000000033aaa3e47cc0836800000000104f1fb4d192d55 <|
  consChunk 288 0x800000000041a5e71623b9fb8000000004f59e121976f80180000000020b449454f6af03 <|
  consChunk 288 0x80000000000062385f4e317d800000000005e998d7cde23e80000000036d8f211eb6b897 <|
  0x80000000001b941cacb7430180000000001dd673a2591e32800000000000000a06e7980a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4951` pass. -/
theorem node4951_first : firstCheck 4951 node4951 = true := by
  cega

/-- The fields `13` to `24` of the node `4951` pass. -/
theorem node4951_second : fieldsCheck 13 12 4951 node4951 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
