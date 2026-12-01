/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0356
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2944` to `2951` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2944` to `2951`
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

* `node2944` to `node2951`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2944_first`, `_second` to `node2951_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2944`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2944 : ℕ :=
  consChunk 288 0x800000000000035258fbab8d7ffffffffffffdd40060eb0e7ffffffffffffad1d8b249c9 <|
  consChunk 288 0x7fffffffffffff06dcd9da767ffffffffffffdd29111e07280000000000001ed64fa6e41 <|
  consChunk 288 0x7fffffffffffffd8f98e49837ffffffffffffe7b9318df657ffffffffffffea3fe281703 <|
  consChunk 288 0x7ffffffffffffe23853255147ffffffffffffedfa2626ceb7fffffffffffffeaf94a662a <|
  consChunk 288 0x7fffffffffffff77eabb3ef0800000000000005ec96135b6800000000000008c85327f50 <|
  consChunk 288 0x7fffffffffffffc1dd714c1f7fffffffffffff96eda7cf2380000000000000f27b8bc349 <|
  consChunk 288 0x7fffffffffffff26cfc1f58b8000000000000082ceb5bc79800000000000004f7e6ce635 <|
  consChunk 288 0x7fffffffffffffaf99701b66800000000000009ef3414bf6800000000000004a47c54f5c <|
  consChunk 288 0x8000000022f458ca4f1be2c0800000001012661d7ff2c85e800000000000004c2b2bc9b3 <|
  consChunk 288 0x8000000004905ef41b5119328000000005d8afba41164f36800000000c6c3bfb78ec8a0d <|
  consChunk 288 0x80000000003c9b36073405718000000001ac0ea9ef200f8580000000025ad02294bb9a88 <|
  consChunk 288 0x80000000005e16b6f20318cf80000000009cc7ac0fb9ee388000000000e83d266598ec89 <|
  consChunk 288 0x80000000001403f582221018800000000046dee37158976d80000000001502f77b70b5e1 <|
  consChunk 288 0x80000000001cf07e965faa00800000000008c592a697dea48000000000200ce0f5ca9b77 <|
  consChunk 288 0x80000000000b7b282f526a3a800000000009edac94b009e780000000000b5e153ed77a3d <|
  consChunk 288 0x8000000000048fc1915c52cd800000000010f41da89464488000000000085e1746a9eede <|
  consChunk 288 0x800000000000018b48f10dac80000000000477c4635c51de80000000000609e6cc1f9674 <|
  0x8000000000023ca6895d85308000000000023d3838c3b29f8000000000000000cda6275a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2944` pass. -/
theorem node2944_first : firstCheck 2944 node2944 = true := by
  cega

/-- The fields `13` to `24` of the node `2944` pass. -/
theorem node2944_second : fieldsCheck 13 12 2944 node2944 = true := by
  cega

/-- The stored value of the node `2945`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2945 : ℕ :=
  consChunk 288 0x80000000000003ab9317df767ffffffffffffe3f27973d6c7ffffffffffffa7408e53c40 <|
  consChunk 288 0x7fffffffffffff22ee2fd1d97ffffffffffffd9cdea0081d80000000000001c722d220bd <|
  consChunk 288 0x7fffffffffffffc1b8efb9817ffffffffffffe7e752e5f797ffffffffffffe864fcbbdc1 <|
  consChunk 288 0x7ffffffffffffe1b9d1c77e17ffffffffffffec8814febd67ffffffffffffff61fdefde2 <|
  consChunk 288 0x7fffffffffffff685e3614f9800000000000005bdd25cc298000000000000094fa3c5979 <|
  consChunk 288 0x7fffffffffffffc0b56fe0cb7fffffffffffff995c1bbb3980000000000000fa1c1a934b <|
  consChunk 288 0x7fffffffffffff1da8ee537b800000000000008ec7e01646800000000000004edbcd9298 <|
  consChunk 288 0x7fffffffffffffa83824e04080000000000000a2e86a89048000000000000049c517a400 <|
  consChunk 288 0x8000000023d01592f9129ba980000000106c035001e1fb93800000000000004d8c5bfa17 <|
  consChunk 288 0x8000000004b19edef0e833108000000005fa601cf15ba96a800000000cc5e8772f9ee0df <|
  consChunk 288 0x80000000003d842164d984a28000000001b816088d216409800000000268bf12c8070153 <|
  consChunk 288 0x800000000060f1139b74900a8000000000a0d6a504f1d2198000000000ee202608a74783 <|
  consChunk 288 0x800000000014740456ce9a79800000000048c7557b61910280000000001549db63a79064 <|
  consChunk 288 0x80000000001d9b35d37ecfc68000000000090bb0e3af8a6a8000000000210ab94afb9c61 <|
  consChunk 288 0x80000000000beb4da1f2cd1180000000000a20045a762cc080000000000ba2585b678968 <|
  consChunk 288 0x800000000004b2a55c3bab71800000000011546989c2713f800000000008b7ebc3bf5feb <|
  consChunk 288 0x80000000000001979d16ee8280000000000494a2afb8d5dc8000000000063ecaa6085fdf <|
  0x80000000000245b67ddabcfe80000000000247423a0f70c18000000000000000d1560a2c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2945` pass. -/
theorem node2945_first : firstCheck 2945 node2945 = true := by
  cega

/-- The fields `13` to `24` of the node `2945` pass. -/
theorem node2945_second : fieldsCheck 13 12 2945 node2945 = true := by
  cega

/-- The stored value of the node `2946`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2946 : ℕ :=
  consChunk 288 0x800000000000040959d612547ffffffffffffeb11176ce337ffffffffffffa119e3834ee <|
  consChunk 288 0x7fffffffffffff40d9ebc4527ffffffffffffd6479b859b0800000000000019e41ebba78 <|
  consChunk 288 0x7fffffffffffffa91ead0f2c7ffffffffffffe81d3dcd6bc7ffffffffffffe67320fe322 <|
  consChunk 288 0x7ffffffffffffe13aae8884f7ffffffffffffeb03f1bff978000000000000001ebb03503 <|
  consChunk 288 0x7fffffffffffff58013cb8068000000000000058af76ca4b800000000000009dc66157a4 <|
  consChunk 288 0x7fffffffffffffbf9275bed17fffffffffffff9c07d2df4d8000000000000101f46cba43 <|
  consChunk 288 0x7fffffffffffff142c804474800000000000009b5b74bc1a800000000000004e1f828374 <|
  consChunk 288 0x7fffffffffffffa07a49c00780000000000000a6edd1262880000000000000492ac84839 <|
  consChunk 288 0x8000000024b3e17ebdad9c7f8000000010c8dbb4f81fd09f800000000000004eeac05e92 <|
  consChunk 288 0x8000000004d4226c91ec2a2280000000061d3e89f0f1b9af800000000d22fb4916051503 <|
  consChunk 288 0x80000000003e745146b3f5548000000001c48e02d2ea5fdb8000000002772fd3c2a56f51 <|
  consChunk 288 0x800000000063ea7e30dc6ed68000000000a5097e694d581c8000000000f43d5f8e17b93d <|
  consChunk 288 0x800000000014e7ce24c2b2c680000000004abfa145b2aada80000000001590e4bf3b52d4 <|
  consChunk 288 0x80000000001e4b40494db16880000000000953f0a5f854d780000000002215090c992d18 <|
  consChunk 288 0x80000000000c61b30223385680000000000a53cb364b8b2a80000000000be85413a6fb50 <|
  consChunk 288 0x800000000004d660158bbc11800000000011b75734cc1f4580000000000915650e0c675d <|
  consChunk 288 0x80000000000001a464ddd4ab800000000004b20b69c10c3e800000000006766368882029 <|
  0x8000000000024efc9054bbe2800000000002518c3ab918108000000000000000d51c5a4b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2946` pass. -/
theorem node2946_first : firstCheck 2946 node2946 = true := by
  cega

/-- The fields `13` to `24` of the node `2946` pass. -/
theorem node2946_second : fieldsCheck 13 12 2946 node2946 = true := by
  cega

/-- The stored value of the node `2947`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2947 : ℕ :=
  consChunk 288 0x800000000000046be4e47c3b7fffffffffffff2a17c998ac7ffffffffffff9aa60b634e4 <|
  consChunk 288 0x7fffffffffffff60ba44eee67ffffffffffffd29414afbd080000000000001729d931a89 <|
  consChunk 288 0x7fffffffffffff8f183dfa277ffffffffffffe85b78c28fe7ffffffffffffe469385f6bc <|
  consChunk 288 0x7ffffffffffffe0bb1489b807ffffffffffffe96cda6c66c800000000000000e65965831 <|
  consChunk 288 0x7fffffffffffff46c941adc980000000000000553c9d1cfb80000000000000a6ed67845e <|
  consChunk 288 0x7fffffffffffffbe750890817fffffffffffff9ef4ccc928800000000000010a0568f18c <|
  consChunk 288 0x7fffffffffffff0a57eed10480000000000000a890fa21b9800000000000004d47f07fca <|
  consChunk 288 0x7fffffffffffff985bb1896380000000000000ab032b422180000000000000487704567c <|
  consChunk 288 0x8000000025a0175696ba199b80000000112913d4e8ff1b35800000000000005045135395 <|
  consChunk 288 0x8000000004f7f6aae5927a6680000000064156bd1a1faa96800000000d8398831acf10df <|
  consChunk 288 0x80000000003f6c15c0b7ca628000000001d17aa3eea29fab8000000002862759888e18f6 <|
  consChunk 288 0x800000000067043ac51eef748000000000a9614d3bc840c48000000000fa97077a0887b0 <|
  consChunk 288 0x8000000000155f8045572eac80000000004cc82f4a3c6e52800000000015d7f3fd34d097 <|
  consChunk 288 0x80000000001f00c6b9e372998000000000099e623de8e01a8000000000232c629e9e56cd <|
  consChunk 288 0x80000000000cdea7f42f3b3280000000000a8910b0c5639980000000000c30094acd6868 <|
  consChunk 288 0x800000000004faf4a708130c8000000000121cf5fcc3824580000000000976a6efbeee92 <|
  consChunk 288 0x80000000000001b1a52e4eb5800000000004cfff25262119800000000006b0d39a89106f <|
  0x800000000002587a2f56aeed8000000000025c1804b1c3c48000000000000000d8f9c304

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2947` pass. -/
theorem node2947_first : firstCheck 2947 node2947 = true := by
  cega

/-- The fields `13` to `24` of the node `2947` pass. -/
theorem node2947_second : fieldsCheck 13 12 2947 node2947 = true := by
  cega

/-- The stored value of the node `2948`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2948 : ℕ :=
  consChunk 288 0x80000000000004d36e4cd91e7fffffffffffffaa987a4a667ffffffffffff93e160c37dc <|
  consChunk 288 0x7fffffffffffff82aa9cf7107ffffffffffffceb12f3137880000000000001440f71b7e8 <|
  consChunk 288 0x7fffffffffffff73924e9c4c7ffffffffffffe8a291c88fb7ffffffffffffe2462273c1e <|
  consChunk 288 0x7ffffffffffffe03b320e6e67ffffffffffffe7c1e3ca6c7800000000000001b96af84d3 <|
  consChunk 288 0x7fffffffffffff34ab46bc6e800000000000005180ae87d880000000000000b0731b8881 <|
  consChunk 288 0x7fffffffffffffbd5dcd20d67fffffffffffffa2273a98ac80000000000001124ff39bd8 <|
  consChunk 288 0x7fffffffffffff00289fae8a80000000000000b6704191e0800000000000004c53660588 <|
  consChunk 288 0x7fffffffffffff8fd80834e380000000000000af2811036f8000000000000047a7e04c75 <|
  consChunk 288 0x80000000269517d5a49a128780000000118cd2d340161709800000000000005199f519a2 <|
  consChunk 288 0x80000000051d29a71b254cc5800000000666b589bbb5b580800000000de7e6b94f39e5b3 <|
  consChunk 288 0x8000000000406bcaa09481c08000000001dee0543e2f1acd800000000295ab20f0913173 <|
  consChunk 288 0x80000000006a3fac383751468000000000addf4ab93050288000000001012f93506a1f7e <|
  consChunk 288 0x800000000015db4a55fbdcdf80000000004ee175bf1a60c78000000000161eeb81ed37c7 <|
  consChunk 288 0x80000000001fbbf763db3447800000000009eb15c1ca1e928000000000245166de3f38ee <|
  consChunk 288 0x80000000000d6282ce69fcb580000000000abfe4f972d4d680000000000c797b0cb24957 <|
  consChunk 288 0x8000000000052065975bbe498000000000128557887dd0cd800000000009dbd60646047d <|
  consChunk 288 0x80000000000001bf632ddffd800000000004ee7e3eee47aa800000000006ee400a2fa12a <|
  0x8000000000026230e9d17f2580000000000266e786828d388000000000000000dceef5d3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2948` pass. -/
theorem node2948_first : firstCheck 2948 node2948 = true := by
  cega

/-- The fields `13` to `24` of the node `2948` pass. -/
theorem node2948_second : fieldsCheck 13 12 2948 node2948 = true := by
  cega

/-- The stored value of the node `2949`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2949 : ℕ :=
  consChunk 288 0x8000000000000540322f1c668000000000000032f56474f07ffffffffffff8cc81cab3dc <|
  consChunk 288 0x7fffffffffffffa6c7443bcd7ffffffffffffca9cb39255280000000000001126fce690f <|
  consChunk 288 0x7fffffffffffff5678f4e2de7ffffffffffffe8f31d301367ffffffffffffe008b90d677 <|
  consChunk 288 0x7ffffffffffffdfbb37232c17ffffffffffffe6021bf70888000000000000029882d0a6e <|
  consChunk 288 0x7fffffffffffff219bf96f0e800000000000004d7788862380000000000000ba5b2aa704 <|
  consChunk 288 0x7fffffffffffffbc4da207b27fffffffffffffa5a36f7c28800000000000011ad4fb6941 <|
  consChunk 288 0x7ffffffffffffef59bdbf96780000000000000c50154559e800000000000004b40170f9b <|
  consChunk 288 0x7fffffffffffff86ead54df180000000000000b35beb23978000000000000046bb63f260 <|
  consChunk 288 0x8000000027934b0cc3ede0648000000011f442f802216c658000000000000052e7f36902 <|
  consChunk 288 0x800000000543cac18b19622080000000068d694d09cf70ef800000000e500faa6d67e3a9 <|
  consChunk 288 0x80000000004173dcdb04b6528000000001ecc4043ca42b988000000002a5c16bde2a41d0 <|
  consChunk 288 0x80000000006d9e5f741b7e9e8000000000b284eaa23b38a980000000010809d6e3521ef1 <|
  consChunk 288 0x8000000000165b5e1ea948398000000000510c02002d507f80000000001665b337120022 <|
  consChunk 288 0x8000000000207d092c67e86b80000000000a3a1acd32602680000000002584ca461d21aa <|
  consChunk 288 0x80000000000deda2a702f89480000000000af858ccabe0d380000000000cc4b0b366e969 <|
  consChunk 288 0x80000000000546b4bc614ebb800000000012f091661ef05280000000000a451796bbf465 <|
  consChunk 288 0x80000000000001cda44255148000000000050d889a36e75f8000000000072ed04c4f55cc <|
  0x8000000000026c226d82db0780000000000271fccf20c3968000000000000000e0fcaaa4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2949` pass. -/
theorem node2949_first : firstCheck 2949 node2949 = true := by
  cega

/-- The fields `13` to `24` of the node `2949` pass. -/
theorem node2949_second : fieldsCheck 13 12 2949 node2949 = true := by
  cega

/-- The stored value of the node `2950`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2950 : ℕ :=
  consChunk 288 0x80000000000005b26e93110180000000000000c3944124017ffffffffffff855659240b7 <|
  consChunk 288 0x7fffffffffffffcd2d5224927ffffffffffffc6545c2515980000000000000dd95b53a58 <|
  consChunk 288 0x7fffffffffffff37b7d5ebf07ffffffffffffe94db4a75347ffffffffffffddafd2e804d <|
  consChunk 288 0x7ffffffffffffdf3b54b90667ffffffffffffe42c8c4c4aa8000000000000038432f4bbd <|
  consChunk 288 0x7fffffffffffff0d8fc73e4380000000000000491ccb5b6e80000000000000c4a9069e53 <|
  consChunk 288 0x7fffffffffffffbb45b430c17fffffffffffffa96dd53cab80000000000001239582464a <|
  consChunk 288 0x7ffffffffffffeeaaec8638780000000000000d44c66f7a1800000000000004a0c18b781 <|
  consChunk 288 0x7fffffffffffff7d8f7c5fad80000000000000b79de46ab38000000000000045af93bd46 <|
  consChunk 288 0x80000000289b2165322e9d7d80000000125f920896d5c60380000000000000542d8db19a <|
  consChunk 288 0x80000000056beae4501277838000000006b58238119a276a800000000ebc40aca1ad7621 <|
  consChunk 288 0x80000000004284cdf53e641e8000000001fb2b48777d88868000000002b67166c5dfa26d <|
  consChunk 288 0x80000000007122120a2dc8e18000000000b753e98f9ef36380000000010f29162e42d430 <|
  consChunk 288 0x800000000016dfef90a55638800000000053487e9a858a77800000000016ac3acb106755 <|
  consChunk 288 0x800000000021443da33b01ab80000000000a8b8066e272da800000000026c758054b2d9a <|
  consChunk 288 0x80000000000e80709eefd3eb80000000000b327d6810abc280000000000d11b73e2a7a1e <|
  consChunk 288 0x8000000000056de2fd1a40ed8000000000135ebe0a308c1780000000000ab291771a90f0 <|
  consChunk 288 0x80000000000001dc6e154b828000000000052d1d6331404d80000000000772af145f0540 <|
  0x800000000002765039e1328d8000000000027d59c5940df08000000000000000e523a01b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2950` pass. -/
theorem node2950_first : firstCheck 2950 node2950 = true := by
  cega

/-- The fields `13` to `24` of the node `2950` pass. -/
theorem node2950_second : fieldsCheck 13 12 2950 node2950 = true := by
  cega

/-- The stored value of the node `2951`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2951 : ℕ :=
  consChunk 288 0x800000000000062a6360b7cf800000000000015cdebf98257ffffffffffff7d8811c5d50 <|
  consChunk 288 0x7ffffffffffffff5fa9dbef37ffffffffffffc1d5d5f081f80000000000000a556f99968 <|
  consChunk 288 0x7fffffffffffff173a30e8097ffffffffffffe9b2f6ddb767ffffffffffffdb3a4494dba <|
  consChunk 288 0x7ffffffffffffdebbbc79d1e7ffffffffffffe2403a1a4378000000000000047d0b8bd44 <|
  consChunk 288 0x7ffffffffffffef87ae3a89a80000000000000446bd5c35b80000000000000cf5fd95e64 <|
  consChunk 288 0x7fffffffffffffba478950dc7fffffffffffffad8ae7f7a3800000000000012c92a02c2a <|
  consChunk 288 0x7ffffffffffffedf5e62ded980000000000000e459d63dd28000000000000048b55d4894 <|
  consChunk 288 0x7fffffffffffff73c13af5ff80000000000000bbece07b38800000000000004482754f07 <|
  consChunk 288 0x8000000029ad141a8e5152208000000012cef16300a1d26f800000000000005569345fd3 <|
  consChunk 288 0x8000000005959c929c0c623d8000000006df1263195ae379800000000f2caacc12851425 <|
  consChunk 288 0x8000000000439f34c59d870f80000000020a1c60f33c4c388000000002c7c330271faa1e <|
  consChunk 288 0x800000000074ccb2ed50a31d8000000000bc4e5051388c1e8000000001169108335a9ce4 <|
  consChunk 288 0x8000000000176934e73473d180000000005597b4aa5f1dc9800000000016f27a1d016109 <|
  consChunk 288 0x80000000002211e1766957d980000000000adf5511bf852680000000002819f2764f6a90 <|
  consChunk 288 0x80000000000f1b602ecaeeee80000000000b6e649354512080000000000d60a18b50cba4 <|
  consChunk 288 0x80000000000595f02e03574e800000000013cffd0482fa5380000000000b246a108b3d83 <|
  consChunk 288 0x80000000000001ebc697f00b8000000000054d3ae406015b800000000007ba0a56feb573 <|
  0x80000000000280bbd9ee020b80000000000289005f37d06c8000000000000000e9649bdc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2951` pass. -/
theorem node2951_first : firstCheck 2951 node2951 = true := by
  cega

/-- The fields `13` to `24` of the node `2951` pass. -/
theorem node2951_second : fieldsCheck 13 12 2951 node2951 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
