/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0001
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `104` to `111` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `104` to `111`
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

* `node0104` to `node0111`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0104_first`, `_second` to `node0111_first`, `_second`: the two tests of a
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

/-- The stored value of the node `104`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0104 : ℕ :=
  consChunk 288 0x800000000000001cbba9d99880000000000000200ba52f7a7fffffffffffffe1877a3297 <|
  consChunk 288 0x800000000000000fcb6f87197fffffffffffffec70c3f7cf7fffffffffffffe834a011ec <|
  consChunk 288 0x7ffffffffffffff82517eabc8000000000000003449493597ffffffffffffff4682455d2 <|
  consChunk 288 0x80000000000000014462c0627fffffffffffffff0c05f7658000000000000004663fe31f <|
  consChunk 288 0x800000000000000339401e3d8000000000000008d154e5ce7ffffffffffffffdba797393 <|
  consChunk 288 0x80000000000000027b4704c27ffffffffffffffac8a7f57a800000000000000033e7275b <|
  consChunk 288 0x7ffffffffffffffdc6ad60ae7ffffffffffffffa00c3c1f47fffffffffffffffb541c9d9 <|
  consChunk 288 0x8000000000000002a4a9eacc7ffffffffffffffae95dc7d680000000000000044a1624fa <|
  consChunk 288 0x8000000001625a61c753e1728000000001410b830b7ff2f7800000000000000522c7e936 <|
  consChunk 288 0x80000000008638da3450c5d08000000000c611af5550b7dd800000000122b32cfcd44c7a <|
  consChunk 288 0x800000000004615c25bd56358000000000323cde8502f0ce800000000058da618862b71f <|
  consChunk 288 0x80000000000aab9bbeb09c848000000000102a065bf8cf0780000000001c25484602c6c4 <|
  consChunk 288 0x80000000002114eae211e66a80000000000f8385559658d680000000000490b01d4c143c <|
  consChunk 288 0x800000000015e671f14d0f5d800000000000c01837841dc6800000000011c68314b17a70 <|
  consChunk 288 0x80000000001bc22f44ea58d78000000000010000248b5988800000000008e408cc9006e0 <|
  consChunk 288 0x80000000000c0ba3a7e6b6c6800000000011cae257a521df8000000000029b86f400f066 <|
  consChunk 288 0x80000000000000000b9a353a80000000000b872c7dde9c1c80000000000a06ba17bb7584 <|
  0x8000000000002a7440c3de6c8000000000002afcb167197b800000000000000000f3c4ba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `104` pass. -/
theorem node0104_first : firstCheck 104 node0104 = true := by
  cega

/-- The fields `13` to `24` of the node `104` pass. -/
theorem node0104_second : fieldsCheck 13 12 104 node0104 = true := by
  cega

/-- The stored value of the node `105`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0105 : ℕ :=
  consChunk 288 0x800000000000001d15862f3380000000000000207eb26d6d7fffffffffffffe1135bd3bd <|
  consChunk 288 0x800000000000000fcf01ee947fffffffffffffec529b29707fffffffffffffe7fa00278a <|
  consChunk 288 0x7ffffffffffffff8503b883b800000000000000338ef7deb7ffffffffffffff47c0a102f <|
  consChunk 288 0x80000000000000011ba100647fffffffffffffff4942c4c180000000000000042c2c7e82 <|
  consChunk 288 0x8000000000000003714a829c8000000000000008ca8cc5fe7ffffffffffffffd77c10d10 <|
  consChunk 288 0x8000000000000002b30a80f47ffffffffffffffab3c38ecb80000000000000006327579d <|
  consChunk 288 0x7ffffffffffffffd9c5bf42f7ffffffffffffff9d84310fe7fffffffffffffff949ea994 <|
  consChunk 288 0x8000000000000002960924e97ffffffffffffffac3267e2f80000000000000044bece37e <|
  consChunk 288 0x8000000001671b01463256e2800000000145ea72950faadb80000000000000053b349fed <|
  consChunk 288 0x800000000085de6ac14eb88e8000000000c6f36fddb824a28000000001258800ee1d18d8 <|
  consChunk 288 0x80000000000441348ea8088980000000003111c408a46b69800000000057cafe3d128b4a <|
  consChunk 288 0x80000000000ada8249a7847f80000000000fbc29f1a11d3f80000000001b3145cc67d577 <|
  consChunk 288 0x800000000020bee8664c50ee80000000001040d50d5cc0c08000000000048749afe675d4 <|
  consChunk 288 0x80000000001641dec90dbef9800000000000c923ebbc2288800000000012789b7af3cb6b <|
  consChunk 288 0x80000000001c369b489130808000000000010eecb04332e68000000000093cd889785ef2 <|
  consChunk 288 0x80000000000c58708074d94f800000000011a38652a1f9eb800000000002ce6a378b249a <|
  consChunk 288 0x80000000000000000bc7c27b80000000000b9decdcd1a99b800000000009cc9d2275b04f <|
  0x8000000000002ad36a81e5c38000000000002b5ce5c6124a800000000000000000f609fa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `105` pass. -/
theorem node0105_first : firstCheck 105 node0105 = true := by
  cega

/-- The fields `13` to `24` of the node `105` pass. -/
theorem node0105_second : fieldsCheck 13 12 105 node0105 = true := by
  cega

/-- The stored value of the node `106`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0106 : ℕ :=
  consChunk 288 0x800000000000001d6eff888b8000000000000020f1db1e907fffffffffffffe09ee089f4 <|
  consChunk 288 0x800000000000000fd0f459af7fffffffffffffec35bc03da7fffffffffffffe7c03ee769 <|
  consChunk 288 0x7ffffffffffffff87d212d4a80000000000000032ca8e66a7ffffffffffffff491ac32bc <|
  consChunk 288 0x8000000000000000f252e5077fffffffffffffff8772b51f8000000000000003f09a4988 <|
  consChunk 288 0x8000000000000003a8f391928000000000000008c2ce4e927ffffffffffffffd34c05fec <|
  consChunk 288 0x8000000000000002ea0f7f247ffffffffffffffa9fefc375800000000000000092a825de <|
  consChunk 288 0x7ffffffffffffffd72ffb7f77ffffffffffffff9b1a099ac7fffffffffffffff7385a23b <|
  consChunk 288 0x8000000000000002855ee21e7ffffffffffffffa9ece78a380000000000000044bb223e9 <|
  consChunk 288 0x80000000016bd967abb3320780000000014accf469c4d1248000000000000005516a783a <|
  consChunk 288 0x80000000008574b09213b76c8000000000c7c59e450fb550800000000128515be31b46f5 <|
  consChunk 288 0x800000000004212d63b617d780000000002fe2d89dd7298c800000000056b0575420d8a6 <|
  consChunk 288 0x80000000000b1335eb38dc8580000000000f5886302b542780000000001a41e3bc346b9a <|
  consChunk 288 0x80000000002068bff8cc72a280000000001105100dfcc3b4800000000004821de875e2da <|
  consChunk 288 0x80000000001696761005b9e7800000000000d7890635cdbe8000000000132ae93ea3475c <|
  consChunk 288 0x80000000001c9da010a7892f80000000000120c9c5acf7b0800000000009968827ebbfe0 <|
  consChunk 288 0x80000000000c9dde43c469358000000000117335ad3f88518000000000030233ca7490f0 <|
  consChunk 288 0x80000000000000000bf5670180000000000babfe7dd593a1800000000009906d4758f9c9 <|
  0x8000000000002b333b2c7e4b8000000000002bbdbf13586d800000000000000000f84ea0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `106` pass. -/
theorem node0106_first : firstCheck 106 node0106 = true := by
  cega

/-- The fields `13` to `24` of the node `106` pass. -/
theorem node0106_second : fieldsCheck 13 12 106 node0106 = true := by
  cega

/-- The stored value of the node `107`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0107 : ℕ :=
  consChunk 288 0x800000000000001dc7c9eac7800000000000002164d0859d7fffffffffffffe02a536a0f <|
  consChunk 288 0x800000000000000fd113b8ba7fffffffffffffec1a60c34c7fffffffffffffe7879e35cd <|
  consChunk 288 0x7ffffffffffffff8abe7f43480000000000000031fb361047ffffffffffffff4a9331783 <|
  consChunk 288 0x8000000000000000c8751bd87fffffffffffffffc69f61608000000000000003b3751e29 <|
  consChunk 288 0x8000000000000003e03719ca8000000000000008ba1eef857ffffffffffffffcf1777eaf <|
  consChunk 288 0x80000000000000032048c69c7ffffffffffffffa8d2d2fa08000000000000000c25fb042 <|
  consChunk 288 0x7ffffffffffffffd4aa8af5e7ffffffffffffff98ce7b93b7fffffffffffffff52016311 <|
  consChunk 288 0x800000000000000272afc3637ffffffffffffffa7c65cf0980000000000000044964b54e <|
  consChunk 288 0x80000000017091de95dd65bf80000000014fafa9e01a524e8000000000000005655dbdab <|
  consChunk 288 0x800000000084faea4cfd38af8000000000c8866767e7e40180000000012b0c2adde2ce08 <|
  consChunk 288 0x800000000004017418d1f53e80000000002eb10d68e5eedf8000000000558aa89107e351 <|
  consChunk 288 0x80000000000b56bbc59f495e80000000000f009f360b717b80000000001958a7084d62e0 <|
  consChunk 288 0x80000000002012a1057cd320800000000011d0c59d0461b68000000000048187389919f4 <|
  consChunk 288 0x800000000016e46cda6b6cc8800000000000eb35f585c0dd800000000013ddaa0aeafef2 <|
  consChunk 288 0x80000000001cf7494b1c26cb800000000001359582b52782800000000009f0e3661dc048 <|
  consChunk 288 0x80000000000cdbaf4d6f22328000000000113a861995251b800000000003368fb5fd0bf9 <|
  consChunk 288 0x80000000000000000c23212e80000000000bb16f441d5a2f80000000000952e54f763592 <|
  0x8000000000002b9238c77d128000000000002c1dc34d55b7800000000000000000fa92a7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `107` pass. -/
theorem node0107_first : firstCheck 107 node0107 = true := by
  cega

/-- The fields `13` to `24` of the node `107` pass. -/
theorem node0107_second : fieldsCheck 13 12 107 node0107 = true := by
  cega

/-- The stored value of the node `108`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0108 : ℕ :=
  consChunk 288 0x800000000000001e1f974c438000000000000021d74153bf7fffffffffffffdfb6023395 <|
  consChunk 288 0x800000000000000fcf2cd30b7fffffffffffffec00c4564f7fffffffffffffe75061454f <|
  consChunk 288 0x7ffffffffffffff8dcae46e880000000000000031201accf7ffffffffffffff4c2c6cb57 <|
  consChunk 288 0x80000000000000009e04f0a1800000000000000006d187be800000000000000374a9befc <|
  consChunk 288 0x8000000000000004171088e38000000000000008b084ef887ffffffffffffffcade73aa6 <|
  consChunk 288 0x800000000000000355a8baac7ffffffffffffffa7b7bfc128000000000000000f2434601 <|
  consChunk 288 0x7ffffffffffffffd2367231a7ffffffffffffff96a2348327fffffffffffffff301d7a11 <|
  consChunk 288 0x80000000000000025e0231d27ffffffffffffffa5bfc499080000000000000044504c484 <|
  consChunk 288 0x8000000001754101ebadcbc68000000001548f784c45d6668000000000000005770379fb <|
  consChunk 288 0x80000000008470a5babb5c158000000000c934496bff263180000000012db5b202175b1a <|
  consChunk 288 0x800000000003e23de49e672d80000000002d7d92d082c0038000000000545a7b075ade8b <|
  consChunk 288 0x80000000000ba6286c19d1d480000000000eb61b84ca44c080000000001877494014025d <|
  consChunk 288 0x80000000001fbcba194e5c68800000000012a4897ff0404080000000000485e4fc2d4ef3 <|
  consChunk 288 0x8000000000172bfcb1842dfb80000000000104153bdaac99800000000014911e635f631b <|
  consChunk 288 0x80000000001d43acb32a56d28000000000014d4bc62f522a80000000000a4bb4ea935e38 <|
  consChunk 288 0x80000000000d11add86dff66800000000010fa16d23f94be8000000000036b29966f3efd <|
  consChunk 288 0x80000000000000000c50ef6980000000000bae576716f62380000000000914c3c51e7ab2 <|
  0x8000000000002bef1584fa148000000000002c7ba4a0b6f5800000000000000000fcd60d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `108` pass. -/
theorem node0108_first : firstCheck 108 node0108 = true := by
  cega

/-- The fields `13` to `24` of the node `108` pass. -/
theorem node0108_second : fieldsCheck 13 12 108 node0108 = true := by
  cega

/-- The stored value of the node `109`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0109 : ℕ :=
  consChunk 288 0x800000000000001e76276ac9800000000000002248ea4e507fffffffffffffdf422d40b5 <|
  consChunk 288 0x800000000000000fcb1714b77fffffffffffffebe9165da27fffffffffffffe71abf0880 <|
  consChunk 288 0x7ffffffffffffff90f89bc5880000000000000030389e0567ffffffffffffff4de85f159 <|
  consChunk 288 0x80000000000000007303920e8000000000000000480bb4c78000000000000003342cb582 <|
  consChunk 288 0x80000000000000044d770f398000000000000008a606b2607ffffffffffffffc6a15905e <|
  consChunk 288 0x80000000000000038a1ef48c7ffffffffffffffa6ade8b01800000000000000122466883 <|
  consChunk 288 0x7ffffffffffffffcfd4c53607ffffffffffffff9496041407fffffffffffffff0de572ae <|
  consChunk 288 0x8000000000000002475ce1327ffffffffffffffa3da2309480000000000000043e91c6b7 <|
  consChunk 288 0x800000000179e477e72594fb8000000001596a34d8a1695980000000000000058650cb22 <|
  consChunk 288 0x800000000083d5e4881ad9028000000000c9ce6847b7bb248000000001304c1f0679c7a1 <|
  consChunk 288 0x800000000003c3c04b22832880000000002c49b58244087c80000000005320a072c6bc45 <|
  consChunk 288 0x80000000000c025bdb44d3d380000000000e7a7717e74d038000000000179f7738ce775a <|
  consChunk 288 0x80000000001f673943adb80b80000000001380b00a7eec588000000000048f81b5178a39 <|
  consChunk 288 0x8000000000176d473099ef3b8000000000012206ce183fb480000000001545513987cac4 <|
  consChunk 288 0x80000000001d82c64122441980000000000167e668689bd180000000000aa6aa59cdf1df <|
  consChunk 288 0x80000000000d3fa1a04273f3800000000010b282f52229548000000000039fa6b9925af2 <|
  consChunk 288 0x80000000000000000c7ed01780000000000ba2d21f43e087800000000008d6c6a0ce0e7c <|
  0x8000000000002c48d17fa89f8000000000002cd66322dbb5800000000000000000ff18ce

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `109` pass. -/
theorem node0109_first : firstCheck 109 node0109 = true := by
  cega

/-- The fields `13` to `24` of the node `109` pass. -/
theorem node0109_second : fieldsCheck 13 12 109 node0109 = true := by
  cega

/-- The stored value of the node `110`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0110 : ℕ :=
  consChunk 288 0x800000000000001ecb54e03c8000000000000022b9a423d27fffffffffffffdecefa240b <|
  consChunk 288 0x800000000000000fc4bd40d27fffffffffffffebd3716c597fffffffffffffe6e6d7160a <|
  consChunk 288 0x7ffffffffffffff94480ae1d8000000000000002f447ee6f7ffffffffffffff4fc7e800b <|
  consChunk 288 0x80000000000000004778943180000000000000008a4620948000000000000002f1ffae5c <|
  consChunk 288 0x8000000000000004835aa4a980000000000000089aa9fe507ffffffffffffffc26110ce3 <|
  consChunk 288 0x8000000000000003bd9682737ffffffffffffffa5b5ba3b18000000000000001525a2c69 <|
  consChunk 288 0x7ffffffffffffffcd86ad7847ffffffffffffff92aafcdde7ffffffffffffffeeb63f6f0 <|
  consChunk 288 0x80000000000000022ec582907ffffffffffffffa2168c89680000000000000043608bd8a <|
  consChunk 288 0x80000000017e7b7e9a16de9480000000015e3f2a9a6dcb558000000000000005933a7d33 <|
  consChunk 288 0x8000000000832b2e65fa9a0e8000000000ca54c76d0937d2800000000132cef6255d4216 <|
  consChunk 288 0x800000000003a629c5a9fb8380000000002b16b79b5b787b800000000051de234a8685d8 <|
  consChunk 288 0x80000000000c6bc7aaecbfc480000000000e4ebed0067324800000000016d292f108af5f <|
  consChunk 288 0x80000000001f124c662bd43880000000001465174e8677fd8000000000049e7d56039cc2 <|
  consChunk 288 0x800000000017a840d19ca73780000000000144db18c5ddbe800000000015f9ec2e56ffab <|
  consChunk 288 0x80000000001db45fb032f7a3800000000001855d924e0c0b80000000000b01407c2c1ccb <|
  consChunk 288 0x80000000000d6549f2635abb80000000001064591070c3bc800000000003d3a2ebd8c7a0 <|
  consChunk 288 0x80000000000000000cacc1a380000000000b8ef9d12303c180000000000899a8fe5383ec <|
  0x8000000000002c9f086ff5c58000000000002d2d9a870699800000000000000001015ae5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `110` pass. -/
theorem node0110_first : firstCheck 110 node0110 = true := by
  cega

/-- The fields `13` to `24` of the node `110` pass. -/
theorem node0110_second : fieldsCheck 13 12 110 node0110 = true := by
  cega

/-- The stored value of the node `111`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0111 : ℕ :=
  consChunk 288 0x800000000000001f1f1c85f88000000000000023296b55607fffffffffffffde5c6bf51f <|
  consChunk 288 0x800000000000000fbc22136e7fffffffffffffebbfd5b9177fffffffffffffe6b4ab7df6 <|
  consChunk 288 0x7ffffffffffffff97b86f8908000000000000002e43ef22b7ffffffffffffff51ca9fa71 <|
  consChunk 288 0x80000000000000001b731ef88000000000000000cd6cb0028000000000000002ae341d72 <|
  consChunk 288 0x8000000000000004b8a29c6280000000000000088e7369b97ffffffffffffffbe1f265f9 <|
  consChunk 288 0x8000000000000003eff534377ffffffffffffffa4cff9e928000000000000001826d204a <|
  consChunk 288 0x7ffffffffffffffcb4d692cb7ffffffffffffff90e283fa07ffffffffffffffec8a223dc <|
  consChunk 288 0x8000000000000002143ff2487ffffffffffffffa07625b6480000000000000042b633a1b <|
  consChunk 288 0x8000000001830720e999c3f28000000001630f4fb906195d80000000000000059db5016f <|
  consChunk 288 0x8000000000827184e8c605ad8000000000cac8520d42919f8000000001353f342471aac2 <|
  consChunk 288 0x800000000003899ba6ee22e0800000000029e5aa4c6a4e308000000000509428fe9563ba <|
  consChunk 288 0x80000000000ce24af8dc8db380000000000e33611b3752d3800000000016118321ee2763 <|
  consChunk 288 0x80000000001ebe2154882bc78000000000155108c14980c4800000000004b2bfeaf85ded <|
  consChunk 288 0x800000000017dca74aa0c0eb8000000000016c50c0751c7f800000000016ae2193dc87d6 <|
  consChunk 288 0x80000000001dd8085530fc5a800000000001a5a81964964780000000000b5abb9c43ba3a <|
  consChunk 288 0x80000000000d825d62d371ff80000000001010193b56f37c80000000000406b0aadce634 <|
  consChunk 288 0x80000000000000000cdac27c80000000000b72e84fd634a98000000000085e22da43358a <|
  0x8000000000002cf20b98475d8000000000002d819c0aa45f800000000000000001039c50

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `111` pass. -/
theorem node0111_first : firstCheck 111 node0111 = true := by
  cega

/-- The fields `13` to `24` of the node `111` pass. -/
theorem node0111_second : fieldsCheck 13 12 111 node0111 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
