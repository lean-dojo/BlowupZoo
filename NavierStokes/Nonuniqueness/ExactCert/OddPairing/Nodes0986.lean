/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0974
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7888` to `7895` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7888` to `7895`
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

* `node7888` to `node7895`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7888_first`, `_second` to `node7895_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7888`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7888 : ℕ :=
  consChunk 288 0x7fffffffffffff7ee3c9d38a7fffffffffffff7e0834b25b800000000000007c6752eebc <|
  consChunk 288 0x7fffffffffffffadf1e66ad280000000000000605e6250dc800000000000006f3471e555 <|
  consChunk 288 0x8000000000000031590a76c47fffffffffffffea8514ebcd800000000000003edd1739b3 <|
  consChunk 288 0x7ffffffffffffff3d84ea8588000000000000018afce7f897fffffffffffffdc4fde207e <|
  consChunk 288 0x800000000000000e92fb5863800000000000000d28cdeae17fffffffffffffede9c5a3e4 <|
  consChunk 288 0x8000000000000005ed7e69c77ffffffffffffff26cf717f880000000000000005f9a934f <|
  consChunk 288 0x8000000000000000fee10f887ffffffffffffff5114775e2800000000000000647f65cb4 <|
  consChunk 288 0x8000000000000008a3deb4707ffffffffffffffe77cd842d800000000000000af33dfd41 <|
  consChunk 288 0x80000000cb659ca15683644f80000000bcb34845fbe2e8ff8000000000000001814ebc59 <|
  consChunk 288 0x80000000649e63b5de0d75818000000084613d5132a4ecf180000000b74b6d7e8d140ad4 <|
  consChunk 288 0x80000000061f0d7a2202388b8000000033c2625b4e38a719800000004ded40d30be1d8eb <|
  consChunk 288 0x800000000cb5e2b6b590d6a58000000017cb9bf349a9c0dd80000000258b0b5202f92798 <|
  consChunk 288 0x8000000000cf514b4752cd2f800000000732153dfdfaa0b980000000043da9968c9fba08 <|
  consChunk 288 0x80000000028e0f66df239d6880000000003ea53b27e12cb88000000004c719cce5a168d4 <|
  consChunk 288 0x80000000018975dcedf5e13b8000000000c454d2598c07038000000001219011ece31048 <|
  consChunk 288 0x800000000013b511b905c92580000000015b4398cf0392e5800000000017efec8e6eb42a <|
  consChunk 288 0x800000000000000012c45da88000000000137fc9d7ddd4dd8000000000d295e7c3ab1523 <|
  0x800000000002e8c9383a0993800000000002e8327ecf5f858000000000000000017990be

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7888` pass. -/
theorem node7888_first : firstCheck 7888 node7888 = true := by
  cega

/-- The fields `13` to `24` of the node `7888` pass. -/
theorem node7888_second : fieldsCheck 13 12 7888 node7888 = true := by
  cega

/-- The stored value of the node `7889`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7889 : ℕ :=
  consChunk 288 0x7fffffffffffff80160b209d7fffffffffffff7f4c05fbe5800000000000007b28d38190 <|
  consChunk 288 0x7fffffffffffffae5a41e1e3800000000000005fb59b64fa800000000000006e48e8dc54 <|
  consChunk 288 0x80000000000000315843fb7d7fffffffffffffea8dfae300800000000000003eb1a92461 <|
  consChunk 288 0x7ffffffffffffff3c8909e568000000000000018c7da46d17fffffffffffffdc39982bd2 <|
  consChunk 288 0x800000000000000e9a76e779800000000000000d290c95e37fffffffffffffedd738ba81 <|
  consChunk 288 0x8000000000000005ecc34ee57ffffffffffffff27293b47e80000000000000006669c8f0 <|
  consChunk 288 0x8000000000000000f9374e847ffffffffffffff51cca91948000000000000006391a7aeb <|
  consChunk 288 0x800000000000000894132fb57ffffffffffffffe6f8ef99b800000000000000adebc9c5a <|
  consChunk 288 0x80000000c6a9d82ed53a296f80000000b8435d00228daa1d80000000000000018ebeb41c <|
  consChunk 288 0x80000000627ffb31c8893ae580000000817743085138120880000000b31f40fb538f88e4 <|
  consChunk 288 0x80000000060363718b2381018000000032cea0ac004a284d800000004c60cf56ae62c27c <|
  consChunk 288 0x800000000c8f5c7581b5c03480000000177547c30712d7758000000024ece6f651eb830a <|
  consChunk 288 0x8000000000cb342da2e80e468000000007226caca6506dd8800000000432a1494baefd26 <|
  consChunk 288 0x800000000284e9922731b65280000000003f96675f5ab7f38000000004bd2079ecd9d8f3 <|
  consChunk 288 0x8000000001868d98af8477988000000000be72bbb02ba74080000000012246173288e617 <|
  consChunk 288 0x800000000013048d6e1f8f6b8000000001547a0da2ddc54c80000000001748e334f0dc11 <|
  consChunk 288 0x800000000000000012979a1a800000000012a8ee801d256f8000000000cd5d6cad7d17d1 <|
  0x800000000002deb89e3da554800000000002de2256dc1bdf80000000000000000176dd7e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7889` pass. -/
theorem node7889_first : firstCheck 7889 node7889 = true := by
  cega

/-- The fields `13` to `24` of the node `7889` pass. -/
theorem node7889_second : fieldsCheck 13 12 7889 node7889 = true := by
  cega

/-- The stored value of the node `7890`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7890 : ℕ :=
  consChunk 288 0x7fffffffffffff814fa9b3b67fffffffffffff8096cf925c8000000000000079e405fd35 <|
  consChunk 288 0x7fffffffffffffaec9d22dd6800000000000005f05870b44800000000000006d561e152b <|
  consChunk 288 0x8000000000000031522178ac7fffffffffffffea991be1d3800000000000003e7ff25b03 <|
  consChunk 288 0x7ffffffffffffff3b9eceec88000000000000018dd7bb58f7fffffffffffffdc273de74b <|
  consChunk 288 0x800000000000000ea15f7570800000000000000d287ddd327fffffffffffffedc5e6d439 <|
  consChunk 288 0x8000000000000005ec22d5877ffffffffffffff278936a1b80000000000000006d5844ef <|
  consChunk 288 0x8000000000000000f359f7317ffffffffffffff528704f0a800000000000000629fcef64 <|
  consChunk 288 0x8000000000000008837101067ffffffffffffffe675e81b1800000000000000ac9b82900 <|
  consChunk 288 0x80000000c1fdd2f6a854f01c80000000b3e2b95ee4602c6a80000000000000019bf6f388 <|
  consChunk 288 0x80000000606677fe0b3bd089800000007e9549ec26e0e78a80000000aefffaf4209bd337 <|
  consChunk 288 0x8000000005e7cb198a2f2b6b8000000031dbd5c762ad076e800000004ad71524b83117bb <|
  consChunk 288 0x800000000c6867a37f63d7ac80000000171e7a830c5baad280000000244ebd58ae49b115 <|
  consChunk 288 0x8000000000c72a3855caa326800000000712744bddc6b6e980000000042769ed04f4d5a4 <|
  consChunk 288 0x80000000027bdd7a918d97bc80000000004083470be761d68000000004b30a34fbbb4686 <|
  consChunk 288 0x800000000183b678892c7bc28000000000b8b61457a007d7800000000122f5a2bb2a17cc <|
  consChunk 288 0x80000000001260d0afca0e8880000000014dd62516853996800000000016b2249a880ae9 <|
  consChunk 288 0x8000000000000000126ab71f800000000011d735a425f3a38000000000c844e5766b6983 <|
  0x800000000002d4b0294ab06f800000000002d41a564cece6800000000000000001742986

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7890` pass. -/
theorem node7890_first : firstCheck 7890 node7890 = true := by
  cega

/-- The fields `13` to `24` of the node `7890` pass. -/
theorem node7890_second : fieldsCheck 13 12 7890 node7890 = true := by
  cega

/-- The stored value of the node `7891`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7891 : ℕ :=
  consChunk 288 0x7fffffffffffff829045e5f67fffffffffffff81e82f2c5c80000000000000789947ad9e <|
  consChunk 288 0x7fffffffffffffaf405d9782800000000000005e4e6ba420800000000000006c5c63d6b1 <|
  consChunk 288 0x800000000000003146bd392f7fffffffffffffeaa66af2bc800000000000003e481b86c1 <|
  consChunk 288 0x7ffffffffffffff3ac62330f8000000000000018f0b800467fffffffffffffdc18c1fdca <|
  consChunk 288 0x800000000000000ea7b76e39800000000000000d2725da5a7fffffffffffffedb5ceca21 <|
  consChunk 288 0x8000000000000005eb9f8db87ffffffffffffff27ef025be800000000000000074637a93 <|
  consChunk 288 0x8000000000000000ed4915bf7ffffffffffffff5342f561c80000000000000061aa4e2c4 <|
  consChunk 288 0x80000000000000087205d0d67ffffffffffffffe5f3a5a97800000000000000ab43f6b65 <|
  consChunk 288 0x80000000bd6175da826488f280000000af91439e47340ea18000000000000001a8f823f2 <|
  consChunk 288 0x800000005e51dd0d9c8e2fde800000007bbb4f5d59cada9980000000aaed8e8165e563fa <|
  consChunk 288 0x8000000005cc4526b4e21ec98000000030ea07375114ebde80000000495017eed2731d73 <|
  consChunk 288 0x800000000c41033324c711c48000000016c73588615ff02a8000000023b092a413af6ca6 <|
  consChunk 288 0x8000000000c33318ed55ad768000000007022937965b589c80000000041c029b7987ab73 <|
  consChunk 288 0x800000000272e971546432f48000000000416b28cf3987a58000000004a8d3dd0286a2ed <|
  consChunk 288 0x800000000180ef4a87c8f2aa8000000000b31e315f3dfc788000000001239d2c9a621d7f <|
  consChunk 288 0x800000000011ca9e8db8ac5d8000000001475701f5c1a0c78000000000162bd589481f4e <|
  consChunk 288 0x8000000000000000123db5f98000000000110b86ad2f998f8000000000c34bb40bd075e5 <|
  0x800000000002cab00334f6f1800000000002ca1aa6f67b338000000000000000017174dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7891` pass. -/
theorem node7891_first : firstCheck 7891 node7891 = true := by
  cega

/-- The fields `13` to `24` of the node `7891` pass. -/
theorem node7891_second : fieldsCheck 13 12 7891 node7891 = true := by
  cega

/-- The stored value of the node `7892`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7892 : ℕ :=
  consChunk 288 0x7fffffffffffff83d75dd94e7fffffffffffff833f9e8f45800000000000007749188b34 <|
  consChunk 288 0x7fffffffffffffafbd92c547800000000000005d90a9abb6800000000000006b5c29c5da <|
  consChunk 288 0x80000000000000313643679e7fffffffffffffeab5d423f8800000000000003e0a615514 <|
  consChunk 288 0x7ffffffffffffff39fe81d3c8000000000000019019fd0147fffffffffffffdc0e081f6e <|
  consChunk 288 0x800000000000000ead890760800000000000000d250a619d7fffffffffffffeda6e64636 <|
  consChunk 288 0x8000000000000005eb407e957ffffffffffffff2859e724080000000000000007b8aa1ad <|
  consChunk 288 0x8000000000000000e703b6c87ffffffffffffff53ff9532b80000000000000060b1b79c2 <|
  consChunk 288 0x80000000000000085fe27eac7ffffffffffffffe571f7f05800000000000000a9e654acc <|
  consChunk 288 0x80000000b8d485a36f259f5580000000ab4ec0411ffad3858000000000000001b5c40588 <|
  consChunk 288 0x800000005c421be96ba94b3f8000000078e93a1e7b08d38280000000a6e7cf188866f2a4 <|
  consChunk 288 0x8000000005b0d118a1d9b45f800000002ff930a3e1f855868000000047cbcf5cf813713c <|
  consChunk 288 0x800000000c192b24b057351e80000000166f74eeddda51ef800000002312634c363eeb7d <|
  consChunk 288 0x8000000000bf4e4b771b3c738000000006f186c836512fa28000000004106977e7a55bb9 <|
  consChunk 288 0x80000000026a0af8b9736d008000000000424d60b946cd9380000000049e7918642fec63 <|
  consChunk 288 0x80000000017e36864d9a42f58000000000adaa252c05578f8000000001243b0e2fcd34c3 <|
  consChunk 288 0x80000000001142deb1058f12800000000140fb67288df678800000000015b635ca8afbe5 <|
  consChunk 288 0x8000000000000000121097e580000000001046ef6d5172958000000000be70fe77ec7796 <|
  0x800000000002c0b85659c8a5800000000002c0237336e81c8000000000000000016ebf8a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7892` pass. -/
theorem node7892_first : firstCheck 7892 node7892 = true := by
  cega

/-- The fields `13` to `24` of the node `7892` pass. -/
theorem node7892_second : fieldsCheck 13 12 7892 node7892 = true := by
  cega

/-- The stored value of the node `7893`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7893 : ℕ :=
  consChunk 288 0x7fffffffffffff85246022ff7fffffffffffff849c8717338000000000000075f4087852 <|
  consChunk 288 0x7fffffffffffffb04115c15d800000000000005cccad5fdd800000000000006a55eccca5 <|
  consChunk 288 0x800000000000003120e817777fffffffffffffeac74064f0800000000000003dc70965cc <|
  consChunk 288 0x7ffffffffffffff394738c7880000000000000191048a1cb7fffffffffffffdc06ed7b11 <|
  consChunk 288 0x800000000000000eb2e17001800000000000000d22324f5e7fffffffffffffed991f4b8f <|
  consChunk 288 0x8000000000000005eb0e04477ffffffffffffff28c90aee9800000000000000082cd48eb <|
  consChunk 288 0x8000000000000000e08900bc7ffffffffffffff54bbe4e7a8000000000000005fb6afa35 <|
  consChunk 288 0x80000000000000084d196c7b7ffffffffffffffe4f0ae1c5800000000000000a883e51ab <|
  consChunk 288 0x80000000b456b3c2bb0dcef680000000a71ae19f9e61c2078000000000000001c25c6cf6 <|
  consChunk 288 0x800000005a371d0fb7d649f080000000761ee5173110e37780000000a2ee7f64360a30a9 <|
  consChunk 288 0x8000000005956dce33c557a7800000002f09489b20e500f280000000464a2bd6016d3ec9 <|
  consChunk 288 0x800000000bf0d9e89bd2755c80000000161732186d5cc89480000000227427c3d3160ad0 <|
  consChunk 288 0x8000000000bb7b2f02ab34828000000006e0875d5c87fda68000000004049c250bd59cba <|
  consChunk 288 0x8000000002613f18042c3972800000000043294379a8698e800000000493f4da68ab6ec1 <|
  consChunk 288 0x80000000017b8a67df97001a8000000000a858d91b2459c6800000000124cd876d8e4468 <|
  consChunk 288 0x800000000010ca863564119080000000013ac1e0f0d0b426800000000015518c7a7395e4 <|
  consChunk 288 0x800000000000000011e35e2580000000000f8a92d5b2ec758000000000b9b3ca4d3687c2 <|
  0x800000000002b6c9507b256f800000000002b634e8d0fa8d8000000000000000016c0993

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7893` pass. -/
theorem node7893_first : firstCheck 7893 node7893 = true := by
  cega

/-- The fields `13` to `24` of the node `7893` pass. -/
theorem node7893_second : fieldsCheck 13 12 7893 node7893 = true := by
  cega

/-- The stored value of the node `7894`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7894 : ℕ :=
  consChunk 288 0x7fffffffffffff8676c18b787fffffffffffff85fe5886d280000000000000749aa14c95 <|
  consChunk 288 0x7fffffffffffffb0ca8efc05800000000000005c02de25f480000000000000694a2469a4 <|
  consChunk 288 0x800000000000003106dbe13b7fffffffffffffeada99f494800000000000003d7e559657 <|
  consChunk 288 0x7ffffffffffffff389fb2c3b80000000000000191cc53eb07fffffffffffffdc0352655b <|
  consChunk 288 0x800000000000000eb7cb5a09800000000000000d1ea4a0147fffffffffffffed8c6e7a63 <|
  consChunk 288 0x8000000000000005eb0e52707ffffffffffffff293bac76b80000000000000008a29d01a <|
  consChunk 288 0x8000000000000000d9d956ff7ffffffffffffff5577077928000000000000005eb9db161 <|
  consChunk 288 0x800000000000000839bc75577ffffffffffffffe46fabaf3800000000000000a71ddc6b5 <|
  consChunk 288 0x80000000afe7b30625cf59c580000000a2f55b2eb454a8df8000000000000001cec2328e <|
  consChunk 288 0x800000005830ca2d191400bb80000000735c2c7fec05f45c800000009f016386b71b0f05 <|
  consChunk 288 0x80000000057a1a3d23cdb60d800000002e1a46726dc966128000000044cb1ecb757506b8 <|
  consChunk 288 0x800000000bc80a2a9eb8d0258000000015be66d70237f9448000000021d5d91c89bce872 <|
  consChunk 288 0x8000000000b7b92036063b608000000006cf256ddafae83b8000000003f8985efe8f431b <|
  consChunk 288 0x80000000025882cbc9e57c56800000000043fe22e675c5638000000004894218e725145e <|
  consChunk 288 0x800000000178e916283eec938000000000a3292f5ebb825d80000000012552cb066bc67b <|
  consChunk 288 0x800000000010627a7a4e4e89800000000134a8f97a2ac40a800000000014fe1016c97593 <|
  consChunk 288 0x800000000000000011b609fb80000000000ed791a4725b658000000000b5131ebe3bad1b <|
  0x800000000002ace324d439f9800000000002ac4f3b009c268000000000000000016952ff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7894` pass. -/
theorem node7894_first : firstCheck 7894 node7894 = true := by
  cega

/-- The fields `13` to `24` of the node `7894` pass. -/
theorem node7894_second : fieldsCheck 13 12 7894 node7894 = true := by
  cega

/-- The stored value of the node `7895`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7895 : ℕ :=
  consChunk 288 0x7fffffffffffff87ce111a8d7fffffffffffff87649e1a5280000000000000733d5282ae <|
  consChunk 288 0x7fffffffffffffb159b8fc03800000000000005b338f57af80000000000000683931849a <|
  consChunk 288 0x8000000000000030e841942f7fffffffffffffeaefd066d0800000000000003d30787688 <|
  consChunk 288 0x7ffffffffffffff3807b98848000000000000019271ef8ec7fffffffffffffdc03230bff <|
  consChunk 288 0x800000000000000ebc4a1269800000000000000d1a6785b17fffffffffffffed80d0acc4 <|
  consChunk 288 0x8000000000000005eb42610d7ffffffffffffff29b159b048000000000000000919c212c <|
  consChunk 288 0x8000000000000000d2f746357ffffffffffffff563078e468000000000000005dbbcd917 <|
  consChunk 288 0x800000000000000825db00de7ffffffffffffffe3eef9d80800000000000000a5b52fdbb <|
  consChunk 288 0x80000000ab874bbeb1ab6244800000009eddf44ee1ca2ea98000000000000001daf44ee5 <|
  consChunk 288 0x80000000562f17f60bf0a9bf8000000070a0fa98ffaf883c800000009b2052cddd969ab9 <|
  consChunk 288 0x80000000055ed624e21a227f800000002d2c27fa225e8fd580000000434ea2ba9f04c7e8 <|
  consChunk 288 0x800000000b9eb8a2d9862ad280000000156510922694fee2800000002137758f3a436c9a <|
  consChunk 288 0x8000000000b407941dc66b3c8000000006bd5ca3cd785b208000000003ec5c984d7381e9 <|
  consChunk 288 0x80000000024fd37b162aba19800000000044cb4d2192dd7480000000047e5c8cc9f51207 <|
  consChunk 288 0x80000000017650ce609e018b80000000009e1a25b55642e8800000000125c9109d2002bc <|
  consChunk 288 0x8000000000100b74a99999aa80000000012eaf6dcbf77a9a800000000014bbd003454d1e <|
  consChunk 288 0x800000000000000011889cb080000000000e2ef23a3c335c8000000000b08e262e4eb00d <|
  0x800000000002a30614cb563f800000000002a272ab2ccfdd800000000000000001669bd5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7895` pass. -/
theorem node7895_first : firstCheck 7895 node7895 = true := by
  cega

/-- The fields `13` to `24` of the node `7895` pass. -/
theorem node7895_second : fieldsCheck 13 12 7895 node7895 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
