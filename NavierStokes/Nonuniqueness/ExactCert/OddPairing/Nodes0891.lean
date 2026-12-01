/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0879
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7128` to `7135` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7128` to `7135`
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

* `node7128` to `node7135`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7128_first`, `_second` to `node7135_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7128`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7128 : ℕ :=
  consChunk 288 0x8000000000006966364cb7f9800000000002de78128b05fd7ffffffffffc88b9de9e5435 <|
  consChunk 288 0x7fffffffffffeb5ffd126cb77fffffffffff1e9e47054e627fffffffffffb278410b4485 <|
  consChunk 288 0x7ffffffffffff6d900d443547ffffffffffff0bab056349f7fffffffffff5a6117f71a14 <|
  consChunk 288 0x7fffffffffff9513aaa5570f7fffffffffffa555e4c9babe800000000000378a1c28d29f <|
  consChunk 288 0x7fffffffffffae829273845d8000000000000c0443d5070480000000000023db342791fe <|
  consChunk 288 0x8000000000000e059875f2007fffffffffffec83d0202a99800000000000379fe0e4eef4 <|
  consChunk 288 0x7fffffffffffcaccca402f62800000000000466393015090800000000000145d3ce990cb <|
  consChunk 288 0x7ffffffffffff16bf985ebf180000000000010ccbe43fb158000000000000b174e22f0a1 <|
  consChunk 288 0x800000ea9b766a5921f843c080000064c7baa90083af58208000000000000337ccf70cb2 <|
  consChunk 288 0x8000001fe863187a0cab50e08000002201bce5f732284d3080000054246781ad45b5dc70 <|
  consChunk 288 0x80000001a241ff075299e9648000000a038a1f5b3b4859d68000000f380f53cd87813bf4 <|
  consChunk 288 0x80000002778ed905cc81ded8800000037457183ec7d583a9800000067f862097827b4736 <|
  consChunk 288 0x8000000095f0c16ee9de27638000000112e478f6a14434698000000076d5fe45b027d91e <|
  consChunk 288 0x80000000d3f60a848e0f7d568000000003c08b53ed7c62cb8000000104203630f63e6719 <|
  consChunk 288 0x8000000058da9661455417468000000042979124512cdf9080000000150c3c0367984ce7 <|
  consChunk 288 0x8000000002890b42e46fde858000000069692da2dc7235d980000000063fc3e5622f37d4 <|
  consChunk 288 0x80000000000047ebe045dde380000000008ff26e38300bfb8000000029c4aa1afdf79cd1 <|
  0x800000000098c29fc9eb8d7a800000000099d8300fb783fb8000000000000008414bd250

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7128` pass. -/
theorem node7128_first : firstCheck 7128 node7128 = true := by
  cega

/-- The fields `13` to `24` of the node `7128` pass. -/
theorem node7128_second : fieldsCheck 13 12 7128 node7128 = true := by
  cega

/-- The stored value of the node `7129`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7129 : ℕ :=
  consChunk 288 0x80000000000156aca84d43f38000000000046789c9fbe6d97ffffffffffb92f68193cf6b <|
  consChunk 288 0x800000000000514b787bb1107ffffffffffe8d9dbcc6b4327fffffffffff1af137f42c77 <|
  consChunk 288 0x7fffffffffffb403547e562180000000000013f11c5fd4cd7fffffffffff0a76f50d7824 <|
  consChunk 288 0x7fffffffffffa86cdab6d2cd7fffffffffff7c5f483b4d578000000000006660bdaa3242 <|
  consChunk 288 0x7fffffffffff9487e2e4bc297ffffffffffff7cd6488eb578000000000003cb4e34eebf3 <|
  consChunk 288 0x80000000000007807469fa7f80000000000005421d8422b68000000000003865f97f13a4 <|
  consChunk 288 0x7fffffffffffc8ed0f6489fe800000000000542f69a91b9480000000000007188df25b44 <|
  consChunk 288 0x7fffffffffffe8ac8e86a1298000000000000cf2bfc513e87ffffffffffff8e1127a798f <|
  consChunk 288 0x800000e9d7691e5b95cdc180800000641c062c86ce39877080000000000003c6a1910cb8 <|
  consChunk 288 0x8000001fd9485dfdb38b1d5080000021f5d4779b408386608000005425793694cefaf800 <|
  consChunk 288 0x80000001a293022375baba9980000009fbb11ae4d49111888000000f388e461542213048 <|
  consChunk 288 0x800000027636f516b316b504800000037234748b639ae2fd800000067fc5f5fd0f8d7592 <|
  consChunk 288 0x800000009609bd63178141718000000111f7316136ee8bca8000000077b33be00c400706 <|
  consChunk 288 0x80000000d4280889eccbb7ef8000000003a0b391b0873f42800000010340a014e8e2c114 <|
  consChunk 288 0x800000005836491cd92dac118000000042aef2fcc834c60880000000151c445014a12fae <|
  consChunk 288 0x8000000002828ca0a9b0a76b80000000699519938ac33289800000000620c33835ee203b <|
  consChunk 288 0x8000000000004657b587ca028000000000926365b4cc5bc2800000002999fff7c20132d3 <|
  0x8000000000989f424a143d80800000000099bf6ecf6dfecd80000000000000082ad1b027

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7129` pass. -/
theorem node7129_first : firstCheck 7129 node7129 = true := by
  cega

/-- The fields `13` to `24` of the node `7129` pass. -/
theorem node7129_second : fieldsCheck 13 12 7129 node7129 = true := by
  cega

/-- The stored value of the node `7130`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7130 : ℕ :=
  consChunk 288 0x8000000000023dd0d0c2ff5c800000000005e47b774f999f7ffffffffffaa696145fe369 <|
  consChunk 288 0x800000000000b4cabb79be177ffffffffffe00e92f760e627ffffffffffe8768d95e68d3 <|
  consChunk 288 0x7fffffffffff72d5c4c07d42800000000000366c5c5c02e77ffffffffffebd19faad069d <|
  consChunk 288 0x7fffffffffffbbbbbde4fc637fffffffffff54bb13f4785b80000000000093dd4fbe299c <|
  consChunk 288 0x7fffffffffff7b7de93edb8f7fffffffffffe407c24122f180000000000054cd6766fa85 <|
  consChunk 288 0x800000000000010ec6cd9f878000000000001d7d56e6294c80000000000038f2e2f436a4 <|
  consChunk 288 0x7fffffffffffc742f3e15a83800000000000615982f52b1b7ffffffffffffa14d2a59c33 <|
  consChunk 288 0x7fffffffffffe03653d93e198000000000000931e2c45d447fffffffffffe709f17aa6c3 <|
  consChunk 288 0x800000e8dc0c48268b79eb80800000635859960150099950800000000000045e78d5cc8c <|
  consChunk 288 0x8000001fc2a54510a9d4ae3080000021e2086689231a3bf880000054132316431c394200 <|
  consChunk 288 0x80000001a28dccf60c79470e80000009f168d59df3b21d628000000f359db475ad93d850 <|
  consChunk 288 0x80000002744a74ebfe7de601800000036f3dc7b6c75dcfc0800000067e8e84b20250da36 <|
  consChunk 288 0x800000009600522c760f46308000000110cbdaab7c04973780000000787a3971928f2cba <|
  consChunk 288 0x80000000d42c33b6b63fe6308000000003809f21b54cd85880000001021e82e4c6aad4ee <|
  consChunk 288 0x80000000577aa5ee79c27bab8000000042b6a590fbb145a6800000001528b8b0eaaac627 <|
  consChunk 288 0x80000000027b80b74c35b1f08000000069aa723dfb363bd4800000000600fcd33a1ecde7 <|
  consChunk 288 0x80000000000044c26d8ac000800000000094d4b0de8cfb588000000029660f9f08344c7f <|
  0x8000000000985b9860c776f18000000000998617365c1b19800000000000000813fafcc6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7130` pass. -/
theorem node7130_first : firstCheck 7130 node7130 = true := by
  cega

/-- The fields `13` to `24` of the node `7130` pass. -/
theorem node7130_second : fieldsCheck 13 12 7130 node7130 = true := by
  cega

/-- The stored value of the node `7131`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7131 : ℕ :=
  consChunk 288 0x8000000000031e3669f5002f800000000007545646cf03697ffffffffff9c4210abc96dd <|
  consChunk 288 0x800000000001159817ced06e7ffffffffffd78dbdc15c8f47ffffffffffdf8441f8ba4ad <|
  consChunk 288 0x7fffffffffff337d166aef7d800000000000581249556e117ffffffffffe727ada3abdd1 <|
  consChunk 288 0x7fffffffffffceee1610f7417fffffffffff2e820d7f05d1800000000000bfe1e3f7e4bd <|
  consChunk 288 0x7fffffffffff637407e76efc7fffffffffffd0c1d9a208378000000000006c1682a0e5ac <|
  consChunk 288 0x7ffffffffffffab4b1821c8480000000000035237dd363578000000000003949250cc5a3 <|
  consChunk 288 0x7fffffffffffc5ccc4b9b7fe8000000000006ddba0b4a5507fffffffffffed5bf930c242 <|
  consChunk 288 0x7fffffffffffd80d469cb84e800000000000058de51c0e8b7fffffffffffd59fdf24f142 <|
  consChunk 288 0x800000e7a9b625d86ebaaa80800000627d28762cf76e139080000000000004fe9826fe80 <|
  consChunk 288 0x8000001fa47b0ab4922d0ad080000021c6573c791adbcb6880000053ed49aa1bf63d9c20 <|
  consChunk 288 0x80000001a231627a5f2f374a80000009e4b3f8b25dc161128000000f2f39138c1363b180 <|
  consChunk 288 0x8000000271c9063bd16b4cd2800000036b73ce86151ad5db800000067bddcfa1f8ba214e <|
  consChunk 288 0x8000000095d44ce99431729c800000010f632263b44d2c8580000000792a60829c036d3d <|
  consChunk 288 0x80000000d40237b6b157151c8000000003606729fd378c668000000100b9d5abffe409e6 <|
  consChunk 288 0x8000000056a8144d90b7d5638000000042ae9162c52933788000000015319b81dd4dd2c1 <|
  consChunk 288 0x800000000273e6d24be69efe8000000069a8d8e807e338358000000005e08a592e44e377 <|
  consChunk 288 0x800000000000432ce046485d800000000097426a127757f9800000002929111e63d77052 <|
  0x800000000097f86a72ea89728000000000992cf13b0190298000000000000007fcce2647

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7131` pass. -/
theorem node7131_first : firstCheck 7131 node7131 = true := by
  cega

/-- The fields `13` to `24` of the node `7131` pass. -/
theorem node7131_second : fieldsCheck 13 12 7131 node7131 = true := by
  cega

/-- The stored value of the node `7132`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7132 : ℕ :=
  consChunk 288 0x800000000003f74e6a77543c800000000008b63b41e874987ffffffffff8ec0f5eac2ea3 <|
  consChunk 288 0x8000000000017373704636c77ffffffffffcf5c8727cad4c7ffffffffffd6ddf66de6856 <|
  consChunk 288 0x7ffffffffffef6225f17395e80000000000078ca9d01804f7ffffffffffe2ac56b8b462b <|
  consChunk 288 0x7fffffffffffe1f26a1500257fffffffffff09ca7b9ed360800000000000ea5349471489 <|
  consChunk 288 0x7fffffffffff4c77e9f5e2cd7fffffffffffbe0910fdd0698000000000008283628fa228 <|
  consChunk 288 0x7ffffffffffff47623ea93e88000000000004c23dc8ac0e0800000000000396b6d5b1dd7 <|
  consChunk 288 0x7fffffffffffc488ab10a08c80000000000079b08bea855f7fffffffffffe0f73eb51f62 <|
  consChunk 288 0x7fffffffffffd034e24110d4800000000000020a2a6a60fd7fffffffffffc4afddd11771 <|
  consChunk 288 0x800000e640e361bd57216440800000618af7328b4572ffe080000000000005a62d3e46e1 <|
  consChunk 288 0x8000001f7ed0a3bba76f8d3880000021a2c53621044eea8880000053b3e067c16210cc20 <|
  consChunk 288 0x80000001a17cf6e1da90bdf980000009d59718087745ad288000000f255e60d8ccd10444 <|
  consChunk 288 0x800000026eb2d0cb16a089ed8000000366d7eb588aaf54eb8000000677b2f3d4a828b673 <|
  consChunk 288 0x8000000095859199c672891d800000010dbde602be5f7b778000000079c324f14dacaf0f <|
  consChunk 288 0x80000000d3a9da48003b4f6b8000000003402480cfe6e3cb80000000ff12ce3d7ef38765 <|
  consChunk 288 0x8000000055bf14dc1e789eeb800000004296a9b4eae4fa49800000001536f179ebb00e7a <|
  consChunk 288 0x80000000026bbe5bbfe37e5580000000698ff909b038fe838000000005bf8580af0a346f <|
  consChunk 288 0x8000000000004197dbc91c63800000000099a88738b6b7968000000028e3443438382fa3 <|
  0x800000000097768e7d098aea800000000098b4d284b4413d8000000000000007e5517a7e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7132` pass. -/
theorem node7132_first : firstCheck 7132 node7132 = true := by
  cega

/-- The fields `13` to `24` of the node `7132` pass. -/
theorem node7132_second : fieldsCheck 13 12 7132 node7132 = true := by
  cega

/-- The stored value of the node `7133`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7133 : ℕ :=
  consChunk 288 0x800000000004c8972f50584880000000000a0963716422397ffffffffff81ec8b34f8189 <|
  consChunk 288 0x800000000001ce22516f38137ffffffffffc77f90812c6397ffffffffffce88e4f84e50e <|
  consChunk 288 0x7ffffffffffebaeaf83eb3f5800000000000987efd74bf047ffffffffffde620a87260bf <|
  consChunk 288 0x7ffffffffffff4b8161a8d597ffffffffffee6a82681ed948000000000011319130cf015 <|
  consChunk 288 0x7fffffffffff369584a309bb7fffffffffffabe9b1ea8e298000000000009808a187a772 <|
  consChunk 288 0x7fffffffffffee56d845a654800000000000626f0e024c53800000000000395c894268d6 <|
  consChunk 288 0x7fffffffffffc374b1756da280000000000084d40feeb0657fffffffffffd4ef29c2a21c <|
  consChunk 288 0x7fffffffffffc8b02202ddd17ffffffffffffea9ba4a58357fffffffffffb445f70e4c20 <|
  consChunk 288 0x800000e4a2379966bcded2c080000060825b13e32a78fee08000000000000654503a8db7 <|
  consChunk 288 0x8000001f51b2dd206d865c9080000021775c60e10b24b6208000005366ea24f3d93fd900 <|
  consChunk 288 0x80000001a06ff4d77c7a045880000009c418b66bf0db1d9e8000000f180e35966d6f6f34 <|
  consChunk 288 0x800000026b0879d44f3e116980000003616c279f1127ffd480000006720e3118ea5c9f0b <|
  consChunk 288 0x8000000095141be7bfaefb22800000010bdd324fe0937ba9800000007a4405e9f5a42320 <|
  consChunk 288 0x80000000d322fcccc2fb0a3180000000031fef7c2d8e13f380000000fd29e25c2ea96507 <|
  consChunk 288 0x8000000054c040bc8a1de49380000000426eecbf5f2956ec800000001538c199a7b70ca7 <|
  consChunk 288 0x80000000026306f4d6a0e2aa80000000695f89b64f0db66a80000000059e07e632392139 <|
  consChunk 288 0x800000000000400423cfec3480000000009c02e05c68c903800000002894efd1848d052d <|
  0x800000000096d6e1d9c1a6068000000000981e982113534b8000000000000007cd8b26ae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7133` pass. -/
theorem node7133_first : firstCheck 7133 node7133 = true := by
  cega

/-- The fields `13` to `24` of the node `7133` pass. -/
theorem node7133_second : fieldsCheck 13 12 7133 node7133 = true := by
  cega

/-- The stored value of the node `7134`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7134 : ℕ :=
  consChunk 288 0x800000000005919c8ef1555480000000000b4d1fd8cbd7447ffffffffff75ca48fe6de39 <|
  consChunk 288 0x800000000002257000a466397ffffffffffbffaf18425d197ffffffffffc689bad8e3db4 <|
  consChunk 288 0x7ffffffffffe81f878aeb270800000000000b71b05788f617ffffffffffda4aeaf4e6c39 <|
  consChunk 288 0x800000000000072f59e580f97ffffffffffec52c5bb291ab8000000000013a1d9c725387 <|
  consChunk 288 0x7fffffffffff21d71af20a587fffffffffff9a6ee50439e2800000000000ac9c464f0de1 <|
  consChunk 288 0x7fffffffffffe85a5142e44180000000000077f70366b14d800000000000391f60088dd8 <|
  consChunk 288 0x7fffffffffffc28ec92df35d8000000000008f42f4b767a87fffffffffffc94b864543e3 <|
  consChunk 288 0x7fffffffffffc18182dcffd67ffffffffffffb6f3f61e9c67fffffffffffa46d368a73d5 <|
  consChunk 288 0x800000e2ce7dbcadfdbe69a08000005f63fa04168a7148108000000000000708059d0261 <|
  consChunk 288 0x8000001f1d3466f699bc5a8880000021442cae9b3882a1108000005306795542f6ee5c00 <|
  consChunk 288 0x800000019f0a013787c544bc80000009b041442b0c3c9bb68000000f074bd0b7dd45b868 <|
  consChunk 288 0x8000000266cb244bac128887800000035b333399c59ca39e800000066af0ec9d39176aba <|
  consChunk 288 0x80000000947fffe11ecf6dec8000000109c2424590c6e923800000007aac8e5de83ab2cf <|
  consChunk 288 0x80000000d26d9d314d8f7b888000000002ffdfd169d1575280000000faffc7b25c6a2e66 <|
  consChunk 288 0x8000000053ac48a9f35cd31180000000423763e9d0b308a280000000153714f687955ca6 <|
  consChunk 288 0x800000000259c09b00ac9cfb8000000069174e9fc5f98db280000000057c2aeb459912df <|
  consChunk 288 0x8000000000003e727171309980000000009e4d335f9a276980000000283e61aafd1d507d <|
  0x8000000000961a4b2caa6ef28000000000976b2879f0cd638000000000000007b5a06df5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7134` pass. -/
theorem node7134_first : firstCheck 7134 node7134 = true := by
  cega

/-- The fields `13` to `24` of the node `7134` pass. -/
theorem node7134_second : fieldsCheck 13 12 7134 node7134 = true := by
  cega

/-- The stored value of the node `7135`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7135 : ℕ :=
  consChunk 288 0x80000000000651f7d657d30780000000000c80d94cfaf4c77ffffffffff6a5eab0d9607c <|
  consChunk 288 0x800000000002792d81ab61277ffffffffffb8d2391ca40bf7ffffffffffbee498700fd16 <|
  consChunk 288 0x7ffffffffffe4b68b409f389800000000000d48c49a90bd77ffffffffffd668ccc4c222e <|
  consChunk 288 0x80000000000019496501b41c7ffffffffffea565f56fdd748000000000015f4e07efdcd9 <|
  consChunk 288 0x7fffffffffff0e454368cdc97fffffffffff89a2afc4907f800000000000c035c206706a <|
  consChunk 288 0x7fffffffffffe283d7ed139f8000000000008caf0737acea80000000000038b6ecfee41e <|
  consChunk 288 0x7fffffffffffc1d4cf72fe1780000000000098faf84905aa7fffffffffffbe1362e0de3c <|
  consChunk 288 0x7fffffffffffbaab060786f37ffffffffffff85d0734958d7fffffffffff952fa6d440a0 <|
  consChunk 288 0x800000e0c6a844967d40a7208000005e3089fe825ccd3e4080000000000007c04043a241 <|
  consChunk 288 0x8000001ee16dcbb1a9a38bd880000021094c00c96757d5088000005292b012e44020b380 <|
  consChunk 288 0x800000019d4afd2a5b7501f2800000099a1b1943c0bfda8e8000000ef31d18954d338ba4 <|
  consChunk 288 0x8000000261fc6e69094c4a3b80000003543064c620eb3a7580000006625dade9fd12b473 <|
  consChunk 288 0x8000000093c96a918889666980000001076e7d95a91f427d800000007afc54f506daf741 <|
  consChunk 288 0x80000000d189d628ab845c3c8000000002e00c80077c406780000000f89572d5cc3ceabb <|
  consChunk 288 0x800000005283f3ead09311078000000041f0240a309db87b800000001531f664d686def5 <|
  consChunk 288 0x80000000024febd909ae79bd8000000068b718b458a27eaf80000000055a079e31c3a371 <|
  consChunk 288 0x8000000000003ce372dd3e4f8000000000a08323f9d86fd68000000027dfedd9d363b2fe <|
  0x80000000009541b86cf830dd8000000000969b715cec8ab880000000000000079ded48cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7135` pass. -/
theorem node7135_first : firstCheck 7135 node7135 = true := by
  cega

/-- The fields `13` to `24` of the node `7135` pass. -/
theorem node7135_second : fieldsCheck 13 12 7135 node7135 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
