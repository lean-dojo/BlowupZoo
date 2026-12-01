/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0634
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5168` to `5175` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5168` to `5175`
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

* `node5168` to `node5175`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5168_first`, `_second` to `node5175_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5168`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5168 : ℕ :=
  consChunk 288 0x80000000000000661227194880000000000001af73eaaffd7ffffffffffffda98337bcb4 <|
  consChunk 288 0x800000000000003900984cdf7fffffffffffff94143b7a6b7fffffffffffff8c8d0bf734 <|
  consChunk 288 0x7fffffffffffffe0a46c3366800000000000001d530543c67fffffffffffffbcb3e962d1 <|
  consChunk 288 0x80000000000000159c677c907ffffffffffffff7dc8293df8000000000000030b527c2ab <|
  consChunk 288 0x7ffffffffffffffd69bb43aa7fffffffffffffefd02e154c800000000000001db0c99d8f <|
  consChunk 288 0x7ffffffffffffff48aa44d78800000000000001836986a617ffffffffffffffeab9a1f4a <|
  consChunk 288 0x8000000000000002866e3069800000000000000036dea1527ffffffffffffff5723bd986 <|
  consChunk 288 0x7ffffffffffffffe955909a37ffffffffffffffcea9b71677fffffffffffffedb2fb0f2d <|
  consChunk 288 0x80000000001f66d395164b6580000000032a900c1ecc0e508000000000000003461fd3b4 <|
  consChunk 288 0x800000000000878a5e98e8f5800000000001c7885d81f6a18000000000012f90c72960ca <|
  consChunk 288 0x8000000000005c1778c551c080000000000088b1cb166809800000000000858f01f96ba9 <|
  consChunk 288 0x8000000000002081be390c50800000000000355ef95c87728000000000003641bcc5417f <|
  consChunk 288 0x8000000000000543fa765928800000000000333054f1daa280000000000008c6cb2280e2 <|
  consChunk 288 0x80000000000014bb0eb1c5f5800000000000011a1f7dac4880000000000028ed8a1aa39c <|
  consChunk 288 0x8000000000001ee3d0473c1380000000000004d19875894380000000000014deaa0220a5 <|
  consChunk 288 0x80000000000000e467db532c80000000000016a8e2f32a78800000000000070d19181729 <|
  consChunk 288 0x8000000000000031fa9c07d88000000000000787f8fc69778000000000000bbc38597839 <|
  0x800000000000eefc9c60bf9780000000000091f2aef5a84680000000000000007036044a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5168` pass. -/
theorem node5168_first : firstCheck 5168 node5168 = true := by
  cega

/-- The fields `13` to `24` of the node `5168` pass. -/
theorem node5168_second : fieldsCheck 13 12 5168 node5168 = true := by
  cega

/-- The stored value of the node `5169`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5169 : ℕ :=
  consChunk 288 0x8000000000000063a984c5f280000000000001a61d9553527ffffffffffffdb56248920a <|
  consChunk 288 0x8000000000000037e91fdae57fffffffffffff9697e189697fffffffffffff8eeadb3c78 <|
  consChunk 288 0x7fffffffffffffe1377f4dae800000000000001cd8c6dc3a7fffffffffffffbe5b9282a8 <|
  consChunk 288 0x80000000000000151c5b07377ffffffffffffff7e0c520fa800000000000002f829debe3 <|
  consChunk 288 0x7ffffffffffffffd4e9e55967ffffffffffffff02f6d39eb800000000000001ce7be6fd2 <|
  consChunk 288 0x7ffffffffffffff4e10ff46880000000000000179b7d6fef7ffffffffffffffeb4545d67 <|
  consChunk 288 0x80000000000000026d27acb38000000000000000553609bb7ffffffffffffff5b22e33a9 <|
  consChunk 288 0x7ffffffffffffffe8a70b5097ffffffffffffffcfc7db2ad7fffffffffffffee2ebdf686 <|
  consChunk 288 0x80000000001f2014f297449f80000000032543e0898c82f7800000000000000329c3ef86 <|
  consChunk 288 0x80000000000081f38f82961d800000000001c1ec75d5037280000000000124aeed612a4b <|
  consChunk 288 0x80000000000059eed46ee5428000000000008354b15a6e34800000000000839564c62dfb <|
  consChunk 288 0x8000000000001f65b995c5ff80000000000032e90111be488000000000003585222602f2 <|
  consChunk 288 0x800000000000051aa880423480000000000030dd450fd25580000000000008416b3fc077 <|
  consChunk 288 0x80000000000013da6ea716a980000000000001078927e28d800000000000272effcb5f17 <|
  consChunk 288 0x8000000000001d89eb8fa7be80000000000004b05bff247a80000000000013e1a3621cfc <|
  consChunk 288 0x80000000000000d7eb68fe0c80000000000015b05af1f1b880000000000006c5c3063bcd <|
  consChunk 288 0x8000000000000030e2164960800000000000072da06d28828000000000000b3bbc181f3c <|
  0x800000000000ee76fe7c2e308000000000009109f561b67080000000000000006f88b194

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5169` pass. -/
theorem node5169_first : firstCheck 5169 node5169 = true := by
  cega

/-- The fields `13` to `24` of the node `5169` pass. -/
theorem node5169_second : fieldsCheck 13 12 5169 node5169 = true := by
  cega

/-- The stored value of the node `5170`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5170 : ℕ :=
  consChunk 288 0x80000000000000614e8b92a2800000000000019d02517faf7ffffffffffffdc0fe4369fb <|
  consChunk 288 0x8000000000000036d75b84867fffffffffffff990cddadf57fffffffffffff913aea0422 <|
  consChunk 288 0x7fffffffffffffe1c7f5dd68800000000000001c61257d457fffffffffffffbff9d43e4c <|
  consChunk 288 0x80000000000000149ea00a147ffffffffffffff7e5722e50800000000000002e56a94c4c <|
  consChunk 288 0x7ffffffffffffffd3474816c7ffffffffffffff08c5b98a7800000000000001c2305fc70 <|
  consChunk 288 0x7ffffffffffffff535b239fc8000000000000017039f26c07ffffffffffffffebd6e395d <|
  consChunk 288 0x800000000000000253f3ba55800000000000000072a72c427ffffffffffffff5f088051f <|
  consChunk 288 0x7ffffffffffffffe7fb5a4b87ffffffffffffffd0de2598a7fffffffffffffeea7d9b724 <|
  consChunk 288 0x80000000001eda12505d3b7a80000000031ffe5cadcb89af80000000000000030e356440 <|
  consChunk 288 0x8000000000007c9c8d61311b800000000001bc6b30d39dc28000000000011a4b65e001d0 <|
  consChunk 288 0x80000000000057d352fef9818000000000007e2f38ec791f80000000000081a710531424 <|
  consChunk 288 0x8000000000001e51d98a4dbd800000000000308f35e3286780000000000034ccc27fe147 <|
  consChunk 288 0x80000000000004f27a35c7e58000000000002ea22b13ccac80000000000007c36630d069 <|
  consChunk 288 0x80000000000013019191358980000000000000f605d24a47800000000000257d098db860 <|
  consChunk 288 0x8000000000001c39d2298904800000000000048fe5ff60e180000000000012ef18076b8b <|
  consChunk 288 0x80000000000000cc09c3275380000000000014c01818fc968000000000000680545e157e <|
  consChunk 288 0x800000000000002fd08fd81880000000000006d68fa565398000000000000abf1c757cbd <|
  0x800000000000edf19223e4678000000000009023c4591f2580000000000000006edcd97e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5170` pass. -/
theorem node5170_first : firstCheck 5170 node5170 = true := by
  cega

/-- The fields `13` to `24` of the node `5170` pass. -/
theorem node5170_second : fieldsCheck 13 12 5170 node5170 = true := by
  cega

/-- The stored value of the node `5171`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5171 : ℕ :=
  consChunk 288 0x800000000000005f006cc6a980000000000001941fe3751d7ffffffffffffdcc59465f3e <|
  consChunk 288 0x8000000000000035cac17e987fffffffffffff9b73f77cf77fffffffffffff937e0d9521 <|
  consChunk 288 0x7fffffffffffffe25631cdcf800000000000001bebee0dea7fffffffffffffc18f414cae <|
  consChunk 288 0x8000000000000014230cd7027ffffffffffffff7eac53025800000000000002d30da367d <|
  consChunk 288 0x7ffffffffffffffd1b6578727ffffffffffffff0e70665dc800000000000001b6253a1db <|
  consChunk 288 0x7ffffffffffffff588b54cba80000000000000166ed55e357ffffffffffffffec6f1fa82 <|
  consChunk 288 0x80000000000000023ac649d380000000000000008f1818fe7ffffffffffffff62d52bb64 <|
  consChunk 288 0x7ffffffffffffffe75315ab07ffffffffffffffd1ebb6f0f7fffffffffffffef1e6c8c29 <|
  consChunk 288 0x80000000001e94e8ca5f35cd80000000031abf0b0e10f0488000000000000002f37cf40c <|
  consChunk 288 0x800000000000778869e42dc1800000000001b70c2358f82f800000000001106ac3c22e3f <|
  consChunk 288 0x80000000000055c42cae29128000000000007943ab15d2a48000000000007fc7779ca5c3 <|
  consChunk 288 0x8000000000001d46168b31878000000000002e52c864b704800000000000341a4774ca03 <|
  consChunk 288 0x80000000000004cb62424c528000000000002c7f7130d43d800000000000074cdc547c98 <|
  consChunk 288 0x8000000000001230af22945580000000000000e5926be84380000000000023d734900cc3 <|
  consChunk 288 0x8000000000001af324ce582980000000000004702d2d88e980000000000012071120012d <|
  consChunk 288 0x80000000000000c0ae01f30a80000000000013d825a30e77800000000000063ce68280bf <|
  consChunk 288 0x800000000000002ec5d621fe800000000000068293e2c6c98000000000000a46465188f4 <|
  0x800000000000ed6c0f0995dd8000000000008f3fb62fc30580000000000000006e32be2b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5171` pass. -/
theorem node5171_first : firstCheck 5171 node5171 = true := by
  cega

/-- The fields `13` to `24` of the node `5171` pass. -/
theorem node5171_second : fieldsCheck 13 12 5171 node5171 = true := by
  cega

/-- The stored value of the node `5172`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5172 : ℕ :=
  consChunk 288 0x800000000000005cbeda7a13800000000000018b74981f4e7ffffffffffffdd774e8891a <|
  consChunk 288 0x8000000000000034c32a9c157fffffffffffff9dcd8a85b67fffffffffffff95b4aa9231 <|
  consChunk 288 0x7fffffffffffffe2e242262f800000000000001b790c3d907fffffffffffffc31c13462d <|
  consChunk 288 0x8000000000000013a99c44227ffffffffffffff7f0be4583800000000000002c1109817e <|
  consChunk 288 0x7ffffffffffffffd036e96d77ffffffffffffff13f7c7c61800000000000001aa58cfea4 <|
  consChunk 288 0x7ffffffffffffff5da22bb8e8000000000000015dd10668b7ffffffffffffffed0d655e2 <|
  consChunk 288 0x800000000000000221a4e1528000000000000000aa8ae18e7ffffffffffffff6689950e2 <|
  consChunk 288 0x7ffffffffffffffe6ae7100f7ffffffffffffffd2f0c631c7fffffffffffffef92836894 <|
  consChunk 288 0x80000000001e50a21392a77880000000031585c7f94bd6e18000000000000002d995d913 <|
  consChunk 288 0x80000000000072b67411b928800000000001b1d2dd546b80800000000001070b77e37b5c <|
  consChunk 288 0x80000000000053c12b6882eb800000000000749136674c088000000000007df89570fd48 <|
  consChunk 288 0x8000000000001c42d2d977328000000000002c333e445a1e800000000000336ebbcc8b0f <|
  consChunk 288 0x80000000000004a556a325078000000000002a748b7d6a6180000000000006dd9dd279ae <|
  consChunk 288 0x8000000000001167ab77b05980000000000000d622a82ef6800000000000223d8f251a8a <|
  consChunk 288 0x80000000000019b5d65979d280000000000004512ac7f86080000000000011294678cea6 <|
  consChunk 288 0x80000000000000b5cc74573e80000000000012f85ba6b3f080000000000005fb7a49f4c4 <|
  consChunk 288 0x800000000000002dc1b82f1180000000000006318ff772ba80000000000009d133096032 <|
  0x800000000000ece6b693a28e8000000000008e5e44afcfba80000000000000006d89f60b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5172` pass. -/
theorem node5172_first : firstCheck 5172 node5172 = true := by
  cega

/-- The fields `13` to `24` of the node `5172` pass. -/
theorem node5172_second : fieldsCheck 13 12 5172 node5172 = true := by
  cega

/-- The stored value of the node `5173`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5173 : ℕ :=
  consChunk 288 0x800000000000005a8a003fac8000000000000182ff4176017ffffffffffffde252428158 <|
  consChunk 288 0x8000000000000033c0cda1af7fffffffffffffa0198bbb717fffffffffffff97deb934af <|
  consChunk 288 0x7fffffffffffffe36be7a192800000000000001b0889d0127fffffffffffffc4a02ec489 <|
  consChunk 288 0x8000000000000013326b60c17ffffffffffffff7f7255b53800000000000002af75587dd <|
  consChunk 288 0x7ffffffffffffffcec64c8507ffffffffffffff195ce4f468000000000000019ecc7cdcf <|
  consChunk 288 0x7ffffffffffffff629e544e080000000000000154e57ac277ffffffffffffffedaffce9f <|
  consChunk 288 0x800000000000000208a55ad68000000000000000c51cbedb7ffffffffffffff6a26850e3 <|
  consChunk 288 0x7ffffffffffffffe60d3a9a67ffffffffffffffd3ee903297ffffffffffffff0041b13d0 <|
  consChunk 288 0x80000000001e0d324837096280000000031052c65ed953c98000000000000002c06e3bc2 <|
  consChunk 288 0x8000000000006e2234c14d2b800000000001acbe13965f8d800000000000fe25b36428b9 <|
  consChunk 288 0x80000000000051ca9bf5c3208000000000007013fb04ea588000000000007c3a6c10b6af <|
  consChunk 288 0x8000000000001b48aa11a90f8000000000002a2e8120774d80000000000032ca466446a2 <|
  consChunk 288 0x8000000000000480513f5cfa800000000000288002dfafba80000000000006752e68a230 <|
  consChunk 288 0x80000000000010a61b08be1d80000000000000c7a28604cc80000000000020b08a36ec02 <|
  consChunk 288 0x80000000000018821c82bcd38000000000000432dae783a5800000000000105521fe7f0b <|
  consChunk 288 0x80000000000000ab62d42e0f8000000000001220620692ea80000000000005bbf949834b <|
  consChunk 288 0x800000000000002cc40692d580000000000005e37a8190e1800000000000095fe4c99faa <|
  0x800000000000ec61969711fe8000000000008d7e640bd03780000000000000006ce34389

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5173` pass. -/
theorem node5173_first : firstCheck 5173 node5173 = true := by
  cega

/-- The fields `13` to `24` of the node `5173` pass. -/
theorem node5173_second : fieldsCheck 13 12 5173 node5173 = true := by
  cega

/-- The stored value of the node `5174`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5174 : ℕ :=
  consChunk 288 0x80000000000000586262b355800000000000017abf1956857ffffffffffffdecf20edeb1 <|
  consChunk 288 0x8000000000000032c426e6e27fffffffffffffa257a3f7e97fffffffffffff99fbdff6a5 <|
  consChunk 288 0x7fffffffffffffe3f2a9c2a9800000000000001a9a8797c47fffffffffffffc61b39230d <|
  consChunk 288 0x8000000000000012bdaff8bd7ffffffffffffff7fd993b788000000000000029e410a605 <|
  consChunk 288 0x7ffffffffffffffcd5ff0e8c7ffffffffffffff1ea0d69b88000000000000019383dbb78 <|
  consChunk 288 0x7ffffffffffffff677d116cc8000000000000014c2c38d517ffffffffffffffee545fcf2 <|
  consChunk 288 0x8000000000000001efe9255d8000000000000000deff630c7ffffffffffffff6dacd717c <|
  consChunk 288 0x7ffffffffffffffe56ef05917ffffffffffffffd4e70fa527ffffffffffffff073249706 <|
  consChunk 288 0x80000000001dca7a75b9734180000000030b2681e25f20df8000000000000002a7ea801d <|
  consChunk 288 0x80000000000069c437ce3445800000000001a7c7da6d7831800000000000f5aca4d9230c <|
  consChunk 288 0x8000000000004fe123ff49498000000000006bc5bacf08cb8000000000007a8af20b6bf0 <|
  consChunk 288 0x8000000000001a58342f7bea80000000000028414166873c800000000000322c1472fd8e <|
  consChunk 288 0x800000000000045c4fc1140c800000000000269fb0a49d918000000000000612d86bca9a <|
  consChunk 288 0x8000000000000feb5763a4ad80000000000000b9f90c382c8000000000001f30c5f20e9d <|
  consChunk 288 0x80000000000017585294273280000000000004153c5e10038000000000000f89d347e934 <|
  consChunk 288 0x80000000000000a1762a6414800000000000114fbdcb14ae800000000000057e3b9d9415 <|
  consChunk 288 0x800000000000002bcc935e6780000000000005985804386280000000000008f26155f658 <|
  0x800000000000ebdc819b3df58000000000008ca0718338f780000000000000006c3e537e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5174` pass. -/
theorem node5174_first : firstCheck 5174 node5174 = true := by
  cega

/-- The fields `13` to `24` of the node `5174` pass. -/
theorem node5174_second : fieldsCheck 13 12 5174 node5174 = true := by
  cega

/-- The stored value of the node `5175`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5175 : ℕ :=
  consChunk 288 0x800000000000005648ad2bfb8000000000000172b3914cd07ffffffffffffdf754db7946 <|
  consChunk 288 0x8000000000000031cdd1b9517fffffffffffffa48759aa0b7fffffffffffff9c0b9eb426 <|
  consChunk 288 0x7fffffffffffffe475f7ac45800000000000001a2f31b2887fffffffffffffc78cbb0091 <|
  consChunk 288 0x80000000000000124baa052e7ffffffffffffff803a727638000000000000028d7a52454 <|
  consChunk 288 0x7ffffffffffffffcbfe74c277ffffffffffffff23c4b9b0c80000000000000188838ebc2 <|
  consChunk 288 0x7ffffffffffffff6c3b0a83080000000000000143a73cb617ffffffffffffffeef7b8d2a <|
  consChunk 288 0x8000000000000001d79618e68000000000000000f86df8df7ffffffffffffff711d6db97 <|
  consChunk 288 0x7ffffffffffffffe4d2e56447ffffffffffffffd5dc8dc517ffffffffffffff0df8bfe4d <|
  consChunk 288 0x80000000001d884f4717e5e180000000030601a15cf77eff80000000000000028feaab38 <|
  consChunk 288 0x800000000000659372604a84800000000001a2e6e8851f36800000000000ed90c05e0e0b <|
  consChunk 288 0x8000000000004e05877c2d3e800000000000679f049e4e1180000000000078e676694148 <|
  consChunk 288 0x8000000000001971cdf79caf800000000000266796d42e3e80000000000031927d076b16 <|
  consChunk 288 0x800000000000043952ba66c380000000000024d11d0e1e8680000000000005b5cad78b12 <|
  consChunk 288 0x8000000000000f369fa2e6c180000000000000ad0bd017348000000000001dbed7d461db <|
  consChunk 288 0x8000000000001638d5f71c5d80000000000003f8502193d28000000000000ec66ed9ffa7 <|
  consChunk 288 0x80000000000000980f2c240e8000000000001085e593bc98800000000000054210eee959 <|
  consChunk 288 0x800000000000002adb32132180000000000005503281a1738000000000000888ac82f04d <|
  0x800000000000eb580e77e5fb8000000000008bc4cf143df580000000000000006b9acf42

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5175` pass. -/
theorem node5175_first : firstCheck 5175 node5175 = true := by
  cega

/-- The fields `13` to `24` of the node `5175` pass. -/
theorem node5175_second : fieldsCheck 13 12 5175 node5175 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
