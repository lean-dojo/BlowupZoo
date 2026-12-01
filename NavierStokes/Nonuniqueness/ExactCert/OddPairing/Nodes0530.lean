/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0518
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4240` to `4247` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4240` to `4247`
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

* `node4240` to `node4247`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4240_first`, `_second` to `node4247_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4240`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4240 : ℕ :=
  consChunk 288 0x7ffffffffffffdbd953638e57ffffffffffffd43a02f525680000000000002d430c0c8d8 <|
  consChunk 288 0x7fffffffffffff2b89394dbe80000000000001251f5555c78000000000000199ceede7ea <|
  consChunk 288 0x800000000000006dcdef3c967fffffffffffffd147378509800000000000009023dd0bf1 <|
  consChunk 288 0x7fffffffffffffdc26c1cbc580000000000000437a1e06217fffffffffffffabccbe366d <|
  consChunk 288 0x8000000000000038e61aa73a8000000000000039c38c56c47fffffffffffffc61e12ef70 <|
  consChunk 288 0x800000000000001462c9ca8b7fffffffffffffcb2e51be3c7ffffffffffffff51dafe329 <|
  consChunk 288 0x8000000000000003572d59bd7fffffffffffffe0a1e89da5800000000000001b94b75349 <|
  consChunk 288 0x800000000000000f732609bf800000000000000104214b748000000000000019b2052060 <|
  consChunk 288 0x800000074556021f8af308e4800000074b9bede05d701f2a7ffffffffffffffecda62a01 <|
  consChunk 288 0x800000020a745bb4e67624de800000034f1369e67c55029c80000005953ec9a7baad6bf9 <|
  consChunk 288 0x80000000137bfeca6b87eb4880000000b2df0d587651b53e80000001498760ad70225cc7 <|
  consChunk 288 0x8000000020b159f7a99617ee800000003da78ee17cdb8198800000006d95c3f391172502 <|
  consChunk 288 0x800000000bc1c3b53aff893280000000135af5a102f0599f8000000009f6b596098a10d1 <|
  consChunk 288 0x800000000fd63e2938ecfc0480000000011c8796206e1292800000001121e34fe90cdd85 <|
  consChunk 288 0x8000000006578cee30ace4d380000000076cd69d3baa2a8180000000020e0db509a8d97a <|
  consChunk 288 0x80000000002dddf5888f440f8000000006c1a4bbb1fad6bc800000000068272ed686684a <|
  consChunk 288 0x80000000000000001debcc5c8000000000260b4c617b4785800000000340f0f526d4911a <|
  0x8000000000075eddfa507ec58000000000075e7aa0a6424d8000000000000000023d9365

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4240` pass. -/
theorem node4240_first : firstCheck 4240 node4240 = true := by
  cega

/-- The fields `13` to `24` of the node `4240` pass. -/
theorem node4240_second : fieldsCheck 13 12 4240 node4240 = true := by
  cega

/-- The stored value of the node `4241`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4241 : ℕ :=
  consChunk 288 0x7ffffffffffffdc71e1464997ffffffffffffd4d9a8177e180000000000002cabb8163c0 <|
  consChunk 288 0x7fffffffffffff311a81ed7e800000000000011e591616af8000000000000191c36754b8 <|
  consChunk 288 0x800000000000006ad0b81ade7fffffffffffffd29addee09800000000000008c0e2d60ea <|
  consChunk 288 0x7fffffffffffffdce0c1273a8000000000000042274c2fee7fffffffffffffadd32c801e <|
  consChunk 288 0x8000000000000037dc5189408000000000000038ebf451937fffffffffffffc716f74bdc <|
  consChunk 288 0x800000000000001402076b557fffffffffffffcc6052ec297ffffffffffffff577980b75 <|
  consChunk 288 0x800000000000000328ed039d7fffffffffffffe17e021ffc800000000000001aa4d6fc90 <|
  consChunk 288 0x800000000000000edee60c558000000000000000fba9884d8000000000000018c419f1bd <|
  consChunk 288 0x800000074870c2af12682c40800000074fcf3bd38cb075d27ffffffffffffffecd7d9608 <|
  consChunk 288 0x80000002097130ef10d5c213800000034e8087730b80e728800000059625844d788acbbc <|
  consChunk 288 0x80000000136a17d270fb282380000000b23ebed6a26cb772800000014890830893ba5640 <|
  consChunk 288 0x8000000020aa5592d3bd3d11800000003d84015e17223d77800000006d3bf33b38c5eb3d <|
  consChunk 288 0x800000000bc5575c6bd9068680000000135ce3140148682c8000000009f48a2db0e8fe9b <|
  consChunk 288 0x800000000fd3945c57e0db728000000001196db0e7b48b8f800000001124ee5dc7912ec0 <|
  consChunk 288 0x800000000655ee3d07af3e1e8000000007621045ca76360780000000020e74ececd746cf <|
  consChunk 288 0x80000000002dd71e2a9fb8568000000006b77aead6f8d74080000000006659e66abc7dc6 <|
  consChunk 288 0x80000000000000001e04094a8000000000261f4b5632101380000000033a1c52fc378de0 <|
  0x80000000000762aac46242b88000000000076248295e503a8000000000000000023f9ca7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4241` pass. -/
theorem node4241_first : firstCheck 4241 node4241 = true := by
  cega

/-- The fields `13` to `24` of the node `4241` pass. -/
theorem node4241_second : fieldsCheck 13 12 4241 node4241 = true := by
  cega

/-- The stored value of the node `4242`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4242 : ℕ :=
  consChunk 288 0x7ffffffffffffdd0c505880c7ffffffffffffd57b8ecdf6780000000000002c1216dc9fb <|
  consChunk 288 0x7fffffffffffff36b44aa5fa800000000000011784f8130a8000000000000189a2f5bb9b <|
  consChunk 288 0x8000000000000067d0eb45cf7fffffffffffffd3efbe860b8000000000000087f4242ab7 <|
  consChunk 288 0x7fffffffffffffdd9cc946768000000000000040d18059b97fffffffffffffafdbf32502 <|
  consChunk 288 0x8000000000000036cdced0798000000000000038111252bd7fffffffffffffc813eaa866 <|
  consChunk 288 0x80000000000000139e9b95ab7fffffffffffffcd96362b107ffffffffffffff5d14c414c <|
  consChunk 288 0x8000000000000002fb8f7ece7fffffffffffffe25c831fea8000000000000019b43b2732 <|
  consChunk 288 0x800000000000000e4c2b60538000000000000000f39c88578000000000000017d63855f2 <|
  consChunk 288 0x800000074b767085fc8c27848000000753efa057514b6e727ffffffffffffffecd7c965f <|
  consChunk 288 0x800000020867de1362c7c04f800000034de267db5c7536088000000596f9f7f2a1ae11c0 <|
  consChunk 288 0x800000001358331dc3fbba3580000000b19e1134005ed86080000001479704414faac3a1 <|
  consChunk 288 0x8000000020a38a72931fc737800000003d60f9a6e37690ee800000006ce2a34c54063cd3 <|
  consChunk 288 0x800000000bc8aa0486290b7d80000000135ecf9ab27a20068000000009f26c6bc124c58e <|
  consChunk 288 0x800000000fd0975fe263a0108000000001164e3822078562800000001127d78b9758e4f9 <|
  consChunk 288 0x80000000065428cb8187805c80000000075726a9ef896dbc80000000020ee8fe939dd31d <|
  consChunk 288 0x80000000002dd5784814442d8000000006ad2d24f0fbc62e800000000064a077d49a40d5 <|
  consChunk 288 0x80000000000000001e1bfc298000000000262b46320be88a800000000333570b007a0510 <|
  0x800000000007666ba1ea90a28000000000076609c80abaab80000000000000000241a20e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4242` pass. -/
theorem node4242_first : firstCheck 4242 node4242 = true := by
  cega

/-- The fields `13` to `24` of the node `4242` pass. -/
theorem node4242_second : fieldsCheck 13 12 4242 node4242 = true := by
  cega

/-- The stored value of the node `4243`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4243 : ℕ :=
  consChunk 288 0x7ffffffffffffdda893023977ffffffffffffd61fa99f17380000000000002b7634cb937 <|
  consChunk 288 0x7fffffffffffff3c55fe05a98000000000000110a3a982fd80000000000001816e5c665d <|
  consChunk 288 0x8000000000000064ced7dfd67fffffffffffffd545b4fcd48000000000000083d63112ca <|
  consChunk 288 0x7fffffffffffffde5ac98b5b800000000000003f78d806b17fffffffffffffb1e6e0e20b <|
  consChunk 288 0x8000000000000035bab3312e800000000000003732f839247fffffffffffffc914d4a035 <|
  consChunk 288 0x800000000000001338a109037fffffffffffffcecfd2f34f7ffffffffffffff62ac9e70b <|
  consChunk 288 0x8000000000000002cf0a36237fffffffffffffe33d3b02dc8000000000000018c2fd57e5 <|
  consChunk 288 0x800000000000000dbb0c25328000000000000000ebe85fa38000000000000016e88d4828 <|
  consChunk 288 0x800000074e662eabdb7d2e108000000757fc4883e3aae77e7ffffffffffffffecdb154d9 <|
  consChunk 288 0x80000002075814917f409995800000034d3896cd5650cc8a8000000597bb6ebcd3a759c6 <|
  consChunk 288 0x8000000013464c5fd900c15b80000000b0fcdfd51528172c80000001469aac0c31865263 <|
  consChunk 288 0x80000000209ced4752029d0d800000003d3e64a059e949b5800000006c89b86829f3475d <|
  consChunk 288 0x800000000bcbbbf4c6f9d140800000001360b418789d4aa38000000009f0589220363be6 <|
  consChunk 288 0x800000000fcd42d590851b998000000001132b562ddf52bf80000000112a9859b8ab0e61 <|
  consChunk 288 0x80000000065238b55a9bed1680000000074c1b012e118b6280000000020f68a69a24a895 <|
  consChunk 288 0x80000000002dd7d0754fb18f8000000006a2bafde750ef15800000000062faadbda34de4 <|
  consChunk 288 0x80000000000000001e33a57a8000000000262e974da4ad1780000000032ca24d5a4ef150 <|
  0x8000000000076a1fe4a1731780000000000769bece61763a80000000000000000243a38b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4243` pass. -/
theorem node4243_first : firstCheck 4243 node4243 = true := by
  cega

/-- The fields `13` to `24` of the node `4243` pass. -/
theorem node4243_second : fieldsCheck 13 12 4243 node4243 = true := by
  cega

/-- The stored value of the node `4244`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4244 : ℕ :=
  consChunk 288 0x7ffffffffffffde469a48b3e7ffffffffffffd6c5e99c43080000000000002ad81fb410b <|
  consChunk 288 0x7fffffffffffff41fef800078000000000000109b5e921d48000000000000179267187c3 <|
  consChunk 288 0x8000000000000061cad7e6007fffffffffffffd69c98d1bb800000000000007fb4cfe274 <|
  consChunk 288 0x7fffffffffffffdf1aac4b9d800000000000003e1d7897a87fffffffffffffb3f3baf8aa <|
  consChunk 288 0x8000000000000034a3260013800000000000003651b8a2687fffffffffffffca19959770 <|
  consChunk 288 0x8000000000000012d0371f837fffffffffffffd00cfc6ecf7ffffffffffffff68410a07f <|
  consChunk 288 0x8000000000000002a350d6537fffffffffffffe41ff4d5e68000000000000017d137b5a2 <|
  consChunk 288 0x800000000000000d2b9f17e68000000000000000e479aaee8000000000000015fb47f0ab <|
  consChunk 288 0x80000007513f2df366c08308800000075bf46e795b3588dc7ffffffffffffffece2ad78b <|
  consChunk 288 0x8000000206418b88c88128cc800000034c82a7f83e01ccc68000000598693e9097ec1bc2 <|
  consChunk 288 0x8000000013345f9b8b0d106f80000000b05b08cc30b6ec8d80000001459b464a809b6e3d <|
  consChunk 288 0x800000002096737a11415c32800000003d1c307624a4fe0a800000006c3118c3ae44cdfb <|
  consChunk 288 0x800000000bce8d61ca68e73680000000136289dabf8efb0c8000000009ee4b20c56116e5 <|
  consChunk 288 0x800000000fc99293d753858c800000000110070a85cea45280000000112d2a9854a3c681 <|
  consChunk 288 0x8000000006501a34afa38b80800000000740ee6d2bd4d26180000000020ff28add51db27 <|
  consChunk 288 0x80000000002ddce8a596b9e980000000069824306acb92d9800000000061682a65de0c2e <|
  consChunk 288 0x80000000000000001e4b05c380000000002628a66623e714800000000325ff4ac6a2220d <|
  0x8000000000076dc706beb97d8000000000076d66b6983d1180000000000000000245a110

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4244` pass. -/
theorem node4244_first : firstCheck 4244 node4244 = true := by
  cega

/-- The fields `13` to `24` of the node `4244` pass. -/
theorem node4244_second : fieldsCheck 13 12 4244 node4244 = true := by
  cega

/-- The stored value of the node `4245`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4245 : ℕ :=
  consChunk 288 0x7ffffffffffffdee657a8baa7ffffffffffffd76e40546a880000000000002a37e4ec3cb <|
  consChunk 288 0x7fffffffffffff47ae9a32748000000000000102bc6faf408000000000000170cc04d36d <|
  consChunk 288 0x800000000000005ec540eb847fffffffffffffd7f4434747800000000000007b90776a33 <|
  consChunk 288 0x7fffffffffffffdfdc5cf78e800000000000003cbf8541787fffffffffffffb6024a13ba <|
  consChunk 288 0x8000000000000033874de0c980000000000000356d6596d17fffffffffffffcb220f14ee <|
  consChunk 288 0x8000000000000012657d2b597fffffffffffffd14d868ae77ffffffffffffff6dd206272 <|
  consChunk 288 0x80000000000000027856bfac7fffffffffffffe5047c6f658000000000000016df036f15 <|
  consChunk 288 0x800000000000000c9df8c39e8000000000000000dd3d3e2280000000000000150e95a675 <|
  consChunk 288 0x800000075400dd874d25e1a8800000075fd78662f34f2e847ffffffffffffffecef7a268 <|
  consChunk 288 0x800000020524159706ff6c32800000034bc054f7488ebf8f800000059902f3bb8552a88a <|
  consChunk 288 0x8000000013226a3f0475db2a80000000afb876aba7f09f4a800000014498b301bebef712 <|
  consChunk 288 0x80000000209014ffae8f8a29800000003cfa503c08911b18800000006bd8b2f24c652188 <|
  consChunk 288 0x800000000bd11e827ee00c9f8000000013644baafda32c5a8000000009ec4168d41f42e2 <|
  consChunk 288 0x800000000fc583771c26baa980000000010ce2effb142eb880000000112f89724af45372 <|
  consChunk 288 0x80000000064dca3e5c0c27d4800000000735a211b180df3c800000000210856d4c114aa5 <|
  consChunk 288 0x80000000002de385be3e649680000000068d69118b19aab980000000005fe86186bb58fc <|
  consChunk 288 0x80000000000000001e621d9780000000002618f934aa6bf580000000031f6f64aa378de0 <|
  0x8000000000077160c79d137c80000000000771014007b4d4800000000000000002479a8f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4245` pass. -/
theorem node4245_first : firstCheck 4245 node4245 = true := by
  cega

/-- The fields `13` to `24` of the node `4245` pass. -/
theorem node4245_second : fieldsCheck 13 12 4245 node4245 = true := by
  cega

/-- The stored value of the node `4246`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4246 : ℕ :=
  consChunk 288 0x7ffffffffffffdf87bed41197ffffffffffffd818a1a7e9b800000000000029958f8dab4 <|
  consChunk 288 0x7fffffffffffff4d645f075c80000000000000fbb7dabca080000000000001685fc7971c <|
  consChunk 288 0x800000000000005bbe55a02b7fffffffffffffd94c9504bb800000000000007769895511 <|
  consChunk 288 0x7fffffffffffffe09fcdf70d800000000000003b5f157fc67fffffffffffffb812668700 <|
  consChunk 288 0x80000000000000326749cdac8000000000000034860f5b557fffffffffffffcc2e2bb7cf <|
  consChunk 288 0x8000000000000011f88dfff77fffffffffffffd2914abfb97ffffffffffffff735f787f1 <|
  consChunk 288 0x80000000000000024e107a407fffffffffffffe5eaa352918000000000000015ec774a3c <|
  consChunk 288 0x800000000000000c1228e5858000000000000000d621cf9e8000000000000014229e2f03 <|
  consChunk 288 0x8000000756ab0dd4318c25128000000763a55ec9416cf8d87ffffffffffffffed0245b4d <|
  consChunk 288 0x8000000203ffb0889514c05a800000034af192e18e8e16648000000599886fb2a49042be <|
  consChunk 288 0x8000000013106bebf5960c6f80000000af15277acad857ff800000014392f1c746d3680f <|
  consChunk 288 0x800000002089cd9a885e7f9d800000003cd8be6daa145d40800000006b808260d0f550f4 <|
  consChunk 288 0x800000000bd36fa545b8e113800000001365f691546bc82d8000000009ea39f27c4fbbe0 <|
  consChunk 288 0x800000000fc113fc45dea9cb800000000109c0194b2d290c800000001131b23067051a73 <|
  consChunk 288 0x80000000064b46f8fe7c7cbe80000000072a372be57c3e8f8000000002112059241823a8 <|
  consChunk 288 0x80000000002dea7f1baec2d58000000006828ae5f98b76c580000000005e7a9ba58290f8 <|
  consChunk 288 0x80000000000000001e78ed96800000000025ff413af3f2d3800000000318f450d1dc268f <|
  0x80000000000774ed276d32f3800000000007748e6ade9944800000000000000002498ffa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4246` pass. -/
theorem node4246_first : firstCheck 4246 node4246 = true := by
  cega

/-- The fields `13` to `24` of the node `4246` pass. -/
theorem node4246_second : fieldsCheck 13 12 4246 node4246 = true := by
  cega

/-- The stored value of the node `4247`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4247 : ℕ :=
  consChunk 288 0x7ffffffffffffe02ac6f00af7ffffffffffffd8c50516a3f800000000000028f12734c4a <|
  consChunk 288 0x7fffffffffffff531fe781ab80000000000000f4a89d7014800000000000015fe23b9732 <|
  consChunk 288 0x8000000000000058b63b52637fffffffffffffdaa57a280e8000000000000073404677b7 <|
  consChunk 288 0x7fffffffffffffe164fcf0bc8000000000000039fc2e20907fffffffffffffba240134fa <|
  consChunk 288 0x8000000000000031432c023580000000000000339bc3ab957fffffffffffffcd3de506a3 <|
  consChunk 288 0x8000000000000011897ca2057fffffffffffffd3d82b80bc7ffffffffffffff78e9159f2 <|
  consChunk 288 0x80000000000000022474dbb17fffffffffffffe6d24444128000000000000014f9a6ae82 <|
  consChunk 288 0x800000000000000b883895a38000000000000000cf1943b0800000000000001337810d32 <|
  consChunk 288 0x80000007593dfe2b3180677480000007675e2d1e75029abc7ffffffffffffffed1babc5a <|
  consChunk 288 0x8000000202d48b8213ca795c800000034a169acc830f3d3c8000000599f9f52d42aca74a <|
  consChunk 288 0x8000000012fe66c13144f1f780000000ae712f4eeff7fd0c80000001428a26283b7eac3b <|
  consChunk 288 0x8000000020839d452e6e4064800000003cb77dc4b94be3e4800000006b2890eb677d08df <|
  consChunk 288 0x800000000bd581409ffc31678000000013678a1c7b5fce9c8000000009e8349f6ae01004 <|
  consChunk 288 0x800000000fbc44827f2137d78000000001069f0b40db5d75800000001133a488cb120251 <|
  consChunk 288 0x8000000006488ff3bd50b78f80000000071eaf23a2ac0c9e800000000211c2bf3aa495c6 <|
  consChunk 288 0x80000000002df0cc298b4e438000000006778c0654f5c1bf80000000005d1e017fd1c35f <|
  consChunk 288 0x80000000000000001e8f766e800000000025db6366da3a218000000003129028eff385ed <|
  0x800000000007786c74728a8e800000000007780e855e7b8f8000000000000000024b8142

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4247` pass. -/
theorem node4247_first : firstCheck 4247 node4247 = true := by
  cega

/-- The fields `13` to `24` of the node `4247` pass. -/
theorem node4247_second : fieldsCheck 13 12 4247 node4247 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
