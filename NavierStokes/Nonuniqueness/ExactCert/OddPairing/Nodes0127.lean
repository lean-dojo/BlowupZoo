/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0115
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1016` to `1023` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1016` to `1023`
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

* `node1016` to `node1023`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1016_first`, `_second` to `node1023_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1016`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1016 : ℕ :=
  consChunk 288 0x8000000000001aca747d7f0080000000000067c27a39e5ec7fffffffffff906440568bc1 <|
  consChunk 288 0x8000000000000cc2423107077fffffffffffe48f957bf6dc7fffffffffffe5d4fc235df6 <|
  consChunk 288 0x7ffffffffffff872642bb7d0800000000000060a3fdd0b307fffffffffffeecc2d954ab4 <|
  consChunk 288 0x80000000000002883c6b7cf27ffffffffffffc2af5dc30ae8000000000000b4904e8c809 <|
  consChunk 288 0x7ffffffffffffd61990e59427ffffffffffffcb4b4d5b4dd80000000000007041facda4a <|
  consChunk 288 0x7ffffffffffffd7eb19fa6aa800000000000040202ffce9a8000000000000136bbd5c51a <|
  consChunk 288 0x7ffffffffffffed092af8d18800000000000022843a2e2867ffffffffffffdc6756b51c9 <|
  consChunk 288 0x7ffffffffffffdddf1a8dcc9800000000000002a85bf91fc7ffffffffffffd6ee73732c7 <|
  consChunk 288 0x80000000004e4997cea7c28f800000000074d7a9073dbcc780000000000000127c3ce8be <|
  consChunk 288 0x800000000014d83ef0e3138080000000001b0bdb09a23b50800000000024f7f22a5650e4 <|
  consChunk 288 0x80000000000ca9daa54737338000000000113508321f1c2680000000000f9bb80cb13b9a <|
  consChunk 288 0x8000000000020a8ea3a25f5b800000000004308d105205728000000000048c29ea7ea498 <|
  consChunk 288 0x800000000000990e8440774f800000000009fab732e5931b80000000000f0164850c998d <|
  consChunk 288 0x80000000000046041833d424800000000005e46fa537722980000000000195c184019dc3 <|
  consChunk 288 0x8000000000006ff6713dccb18000000000005ad18c5e295a800000000004f85382de4b39 <|
  consChunk 288 0x80000000000763a06918847880000000000011e99d555b7d8000000000049bbc3802c75d <|
  consChunk 288 0x8000000000000bada69aaed3800000000006a39b0c6084c08000000000001532fe2e092b <|
  0x800000000000562fc5bc0f0b800000000001b1024b34c62f8000000000000002a50f6720

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1016` pass. -/
theorem node1016_first : firstCheck 1016 node1016 = true := by
  cega

/-- The fields `13` to `24` of the node `1016` pass. -/
theorem node1016_second : fieldsCheck 13 12 1016 node1016 = true := by
  cega

/-- The stored value of the node `1017`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1017 : ℕ :=
  consChunk 288 0x80000000000019afcfff88ff800000000000638502927c197fffffffffff94f1823a1512 <|
  consChunk 288 0x8000000000000c3c142844537fffffffffffe5b00533a4eb7fffffffffffe6e4532a1601 <|
  consChunk 288 0x7ffffffffffff8c56504844880000000000005c76e26db777fffffffffffef7cb5290739 <|
  consChunk 288 0x8000000000000276c7512e217ffffffffffffc605c8841588000000000000ada8e1215db <|
  consChunk 288 0x7ffffffffffffd8b447c46e47ffffffffffffcd4c564ef0680000000000006c31f484e62 <|
  consChunk 288 0x7ffffffffffffd901898f1ba80000000000003dff72d5cc18000000000000127554222f2 <|
  consChunk 288 0x7ffffffffffffee2d20f9a828000000000000203bf78caa87ffffffffffffddb26cab4fb <|
  consChunk 288 0x7ffffffffffffdfe0721059480000000000000292bc7b8087ffffffffffffd7f77da85ac <|
  consChunk 288 0x80000000004b091db7800814800000000070470eca46da8280000000000000169384cce9 <|
  consChunk 288 0x800000000013eeb73d15cffc800000000019d4ec49ba5afd80000000002354fcbbbd2784 <|
  consChunk 288 0x80000000000c3c144e9f41c0800000000010990d16ee0dab80000000000efb2221aec5f4 <|
  consChunk 288 0x8000000000020b2c8f535f76800000000004225944f1bdf88000000000046c85249a5e74 <|
  consChunk 288 0x8000000000008f615e7f9253800000000009c3506927e14780000000000e2ccbf2ad7a1a <|
  consChunk 288 0x8000000000003d982269d4c68000000000059596b6a1ed5d800000000001aaa3c13dc22d <|
  consChunk 288 0x8000000000007d532ec6cee7800000000000546d77a4f648800000000004e97a7b824944 <|
  consChunk 288 0x8000000000070665d93327a080000000000011babdc598a280000000000449f7b60ad3be <|
  consChunk 288 0x8000000000000b336bbae8668000000000066776eece635580000000000011f4a3f01caf <|
  0x80000000000056652b0e234c800000000001a63f20d72c078000000000000002940dcf05

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1017` pass. -/
theorem node1017_first : firstCheck 1017 node1017 = true := by
  cega

/-- The fields `13` to `24` of the node `1017` pass. -/
theorem node1017_second : fieldsCheck 13 12 1017 node1017 = true := by
  cega

/-- The stored value of the node `1018`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1018 : ℕ :=
  consChunk 288 0x80000000000018a1c63af7078000000000005f7603323cee7fffffffffff994bf58086c3 <|
  consChunk 288 0x8000000000000bbb917256e07fffffffffffe6c3bc1bd1ce7fffffffffffe7e84b6deec7 <|
  consChunk 288 0x7ffffffffffff914aa1b9bfb80000000000005878148c9197ffffffffffff0259f679e37 <|
  consChunk 288 0x80000000000002659adc822c7ffffffffffffc92ceb93fd18000000000000a7084d3f0c0 <|
  consChunk 288 0x7ffffffffffffdb274fad0537ffffffffffffcf390b9244c800000000000068485e0ec10 <|
  consChunk 288 0x7ffffffffffffda13f79413880000000000003bf0f62ab168000000000000118ad8e76b1 <|
  consChunk 288 0x7ffffffffffffef418f09f5e80000000000001e179c47ece7ffffffffffffdef1562c472 <|
  consChunk 288 0x7ffffffffffffe1c4e3e07218000000000000027bbfa51fa7ffffffffffffd8fc5b4ee5f <|
  consChunk 288 0x800000000047ef6bdc00796980000000006bea6b4fbe0a58800000000000001a3a506abf <|
  consChunk 288 0x800000000013102ff50cce0c800000000018ad3908a5fe52800000000021c66e9337c0c4 <|
  consChunk 288 0x80000000000bd2abc151008c800000000010029f5b5ebd4a80000000000e615aa2ab7d3d <|
  consChunk 288 0x8000000000020c111757a18a8000000000041379f39842238000000000044d63ea4c5339 <|
  consChunk 288 0x800000000000865635a743888000000000098bab56856e7e80000000000d649017c7edee <|
  consChunk 288 0x80000000000036526c69448d8000000000054aabc958337a800000000001be54d725bcdd <|
  consChunk 288 0x8000000000008b24374f768f8000000000004e94a83ce76a800000000004d97fdc7ff56d <|
  consChunk 288 0x800000000006ad0b45910c4680000000000012955d8782b6800000000003fd8de411808a <|
  consChunk 288 0x8000000000000abe79fe59eb8000000000062cc3050644f18000000000000feca0dd8a54 <|
  0x800000000000569957ed90758000000000019bced67651e88000000000000002839229b7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1018` pass. -/
theorem node1018_first : firstCheck 1018 node1018 = true := by
  cega

/-- The fields `13` to `24` of the node `1018` pass. -/
theorem node1018_second : fieldsCheck 13 12 1018 node1018 = true := by
  cega

/-- The stored value of the node `1019`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1019 : ℕ :=
  consChunk 288 0x800000000000179fd145aee88000000000005b93e4e8f3a37fffffffffff9d758692bf51 <|
  consChunk 288 0x8000000000000b408b209d8f7fffffffffffe7cb3b48ee9a7fffffffffffe8e14176764d <|
  consChunk 288 0x7ffffffffffff96058ea7fa3800000000000054a62dfebb37ffffffffffff0c737cdf2a7 <|
  consChunk 288 0x8000000000000254bede98d97ffffffffffffcc2758c453d8000000000000a0ac53cb94e <|
  consChunk 288 0x7ffffffffffffdd74ee595457ffffffffffffd11200024f48000000000000648437ca7d7 <|
  consChunk 288 0x7ffffffffffffdb21f660f1b800000000000039f46ae1bca800000000000010abcb258ed <|
  consChunk 288 0x7fffffffffffff047219de8180000000000001c1516a6aee7ffffffffffffe0245b01e47 <|
  consChunk 288 0x7ffffffffffffe38de5db9f680000000000000263aa21c3b7ffffffffffffd9fcbd32836 <|
  consChunk 288 0x800000000044fa5ac273a2bb800000000067bfbc7de48a0a800000000000001d79ad62de <|
  consChunk 288 0x8000000000123c501390318580000000001793dfc746cf0b8000000000204b808fd6500e <|
  consChunk 288 0x80000000000b6d6612fe018780000000000f71b8cf3cdcc780000000000dce0bcc503dd9 <|
  consChunk 288 0x8000000000020d17f64aab91800000000004041553ce7e3f8000000000042ec6f6cdec71 <|
  consChunk 288 0x8000000000007de2f99a003780000000000953ff9e22ea5180000000000ca7ff3271f783 <|
  consChunk 288 0x800000000000301721d9efac8000000000050388684f24b8800000000001d0c950663f48 <|
  consChunk 288 0x800000000000993684784a7f800000000000493be41b3f8f800000000004c885fc41bbed <|
  consChunk 288 0x8000000000065781cdae5b1180000000000014525d8f0ed4800000000003b637db231ad2 <|
  consChunk 288 0x8000000000000a4ea0da4cf3800000000005f38d37c161ee8000000000000ef43be7f0c8 <|
  0x80000000000056cc5c66dae980000000000191af25e860a4800000000000000273988d3e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1019` pass. -/
theorem node1019_first : firstCheck 1019 node1019 = true := by
  cega

/-- The fields `13` to `24` of the node `1019` pass. -/
theorem node1019_second : fieldsCheck 13 12 1019 node1019 = true := by
  cega

/-- The stored value of the node `1020`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1020 : ℕ :=
  consChunk 288 0x80000000000016a96eb0cdd580000000000057dd0a72b1067fffffffffffa1701ef00a7b <|
  consChunk 288 0x8000000000000acad1a8a3767fffffffffffe8c701c5da2f7fffffffffffe9cf9407e148 <|
  consChunk 288 0x7ffffffffffff9a8960c07c0800000000000050ffbaee33b7ffffffffffff161c8d10ed9 <|
  consChunk 288 0x800000000000024439e483887ffffffffffffcef77d2c15080000000000009a92ac88b58 <|
  consChunk 288 0x7ffffffffffffdf9f499a9bf7ffffffffffffd2d7cd7811c800000000000060e476fca5c <|
  consChunk 288 0x7ffffffffffffdc2b27f231d8000000000000380977cd6f080000000000000fd7a9e8aa6 <|
  consChunk 288 0x7fffffffffffff13e842507a80000000000001a326ef52ba7ffffffffffffe14bc90101f <|
  consChunk 288 0x7ffffffffffffe53ce1eb5108000000000000024abcaaeb07ffffffffffffdaf860ed024 <|
  consChunk 288 0x80000000004227f06e63b3bd800000000063c4fba390d13380000000000000205a18087f <|
  consChunk 288 0x80000000001172b5905a64c280000000001688123e14894b80000000001ee3638e1130ab <|
  consChunk 288 0x80000000000b0c0cbf05b61c80000000000ee64822e14aa680000000000d40e6d0810a42 <|
  consChunk 288 0x8000000000020e232c0c6215800000000003f44bf2191a7080000000000410b00ebc866a <|
  consChunk 288 0x80000000000075fe1500a1898000000000091c7d93f8919c80000000000bf66f5f1f0578 <|
  consChunk 288 0x8000000000002acc8f696fd0800000000004c005db318099800000000001e1fa603a6c2e <|
  consChunk 288 0x800000000000a75db672d1b28000000000004458adc480d7800000000004b6ad693b315b <|
  consChunk 288 0x80000000000605b709cc6fb180000000000016ce4e82da5680000000000373afc21f6e15 <|
  consChunk 288 0x80000000000009e3af70fd0f800000000005bbe0277504cb8000000000000ee7a50335da <|
  0x80000000000056fe4d7bf5ff80000000000187ddcb20f3da8000000000000002641d108a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1020` pass. -/
theorem node1020_first : firstCheck 1020 node1020 = true := by
  cega

/-- The fields `13` to `24` of the node `1020` pass. -/
theorem node1020_second : fieldsCheck 13 12 1020 node1020 = true := by
  cega

/-- The stored value of the node `1021`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1021 : ℕ :=
  consChunk 288 0x80000000000015be2033f0e0800000000000544fd4255d817fffffffffffa53da2298419 <|
  consChunk 288 0x8000000000000a5a357b067c7fffffffffffe9b78bc9085d7fffffffffffeab3a301e9dd <|
  consChunk 288 0x7ffffffffffff9ed84f2830a80000000000004d833fa71a37ffffffffffff1f59b53dd79 <|
  consChunk 288 0x8000000000000234117345b27ffffffffffffd19fa03442d800000000000094b90dd2f08 <|
  consChunk 288 0x7ffffffffffffe1a866a6f787ffffffffffffd48b12de2d080000000000005d680ab2090 <|
  consChunk 288 0x7ffffffffffffdd2f3b662498000000000000362fbca41c280000000000000f0df3a3704 <|
  consChunk 288 0x7fffffffffffff22861238b98000000000000186dc8217977ffffffffffffe267f2bc16f <|
  consChunk 288 0x7ffffffffffffe6d33540ca8800000000000002313487efa7ffffffffffffdbef0ed0d91 <|
  consChunk 288 0x80000000003f766c944e4b9480000000005ff814afe6a42e8000000000000022e37a9cdb <|
  consChunk 288 0x800000000010b2f2729c1033800000000015891b4e0c635480000000001d8d3afda2ed60 <|
  consChunk 288 0x80000000000aae6e555eda2180000000000e602e93ae5f9c80000000000cb9a7f5c249a8 <|
  consChunk 288 0x8000000000020f1bad1e44fe800000000003e43720fd1991800000000003f323f9c9b657 <|
  consChunk 288 0x8000000000006e9e6e5b91e6800000000008e54d7bc5de1180000000000b4f3ec9388e2b <|
  consChunk 288 0x800000000000265aefc3f5328000000000047ffd73d6b70f800000000001f1e6113f0a80 <|
  consChunk 288 0x800000000000b573cee40aac8000000000003fe1416b4d71800000000004a41468c47ca9 <|
  consChunk 288 0x800000000005b79598a1f3f480000000000019e937bbc89580000000000335b125b13a03 <|
  consChunk 288 0x800000000000097d74ebb13f80000000000585c36670efb98000000000000fa5e7d9c85b <|
  0x800000000000572f4572a8a98000000000017e58870814c18000000000000002551bcfca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1021` pass. -/
theorem node1021_first : firstCheck 1021 node1021 = true := by
  cega

/-- The fields `13` to `24` of the node `1021` pass. -/
theorem node1021_second : fieldsCheck 13 12 1021 node1021 = true := by
  cega

/-- The stored value of the node `1022`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1022 : ℕ :=
  consChunk 288 0x80000000000014dd6be5a15080000000000050eaa31645cb7fffffffffffa8dfebb48c1e <|
  consChunk 288 0x80000000000009ee8758e5f17fffffffffffea9d52435ca77fffffffffffeb8dce85e947 <|
  consChunk 288 0x7ffffffffffffa2f47d7ad6980000000000004a2f3cb1ed17ffffffffffff282f656b776 <|
  consChunk 288 0x80000000000002244a263af57ffffffffffffd421e51bf6680000000000008f1d31bc7cd <|
  consChunk 288 0x7ffffffffffffe3922b0101c7ffffffffffffd62c7280b1680000000000005a0ddefe917 <|
  consChunk 288 0x7ffffffffffffde2deba79f980000000000003466d3ba66c80000000000000e4e26eb7a5 <|
  consChunk 288 0x7fffffffffffff3056197bda800000000000016c55f86b267ffffffffffffe3792e5cd4a <|
  consChunk 288 0x7ffffffffffffe8522fc2aea800000000000002174b57d827ffffffffffffdce098c1cf5 <|
  consChunk 288 0x80000000003ce44aa570c7e880000000005c56e39dd7fb7780000000000000251d2e03a1 <|
  consChunk 288 0x80000000000ffc8cdb6bce98800000000014966043ecf45280000000001c481c04ecae26 <|
  consChunk 288 0x80000000000a545e9c542eeb80000000000ddf3fef0d488880000000000c3817f854accb <|
  consChunk 288 0x8000000000020ff17ad949c4800000000003d3e88d5c8a9a800000000003d62b4ba72568 <|
  consChunk 288 0x80000000000067bb67a3fb5e800000000008ae8f7cc7882a80000000000ab1d396f2c4d8 <|
  consChunk 288 0x80000000000022ac38091d6b8000000000044348c7293e32800000000002008f2a225b80 <|
  consChunk 288 0x800000000000c358e08db0148000000000003bcc8f30089680000000000490d6ad101091 <|
  consChunk 288 0x8000000000056d05a61c84b08000000000001d86550d9b72800000000002fbf93bcfa35e <|
  consChunk 288 0x800000000000091bc0c953ee800000000005513bc8f362cd8000000000001110dcd54d5e <|
  0x800000000000575f64718d48800000000001751d2206a20d80000000000000024690f05f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1022` pass. -/
theorem node1022_first : firstCheck 1022 node1022 = true := by
  cega

/-- The fields `13` to `24` of the node `1022` pass. -/
theorem node1022_second : fieldsCheck 13 12 1022 node1022 = true := by
  cega

/-- The stored value of the node `1023`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1023 : ℕ :=
  consChunk 288 0x8000000000001406dc114d138000000000004dabdbb73e6a7fffffffffffac58cd78ad99 <|
  consChunk 288 0x8000000000000987986f2d227fffffffffffeb78cabfaf417fffffffffffec5e76611878 <|
  consChunk 288 0x7ffffffffffffa6dffde1def8000000000000470231602e67ffffffffffff30a1edd7331 <|
  consChunk 288 0x8000000000000214e7b4439a7ffffffffffffd6804e9cb64800000000000089bcd89b9ff <|
  consChunk 288 0x7ffffffffffffe55e5ed4fdf7ffffffffffffd7bc90903b6800000000000056d4deaaa84 <|
  consChunk 288 0x7ffffffffffffdf26ff1bcbe800000000000032ae52a987280000000000000d97c3fbeff <|
  consChunk 288 0x7fffffffffffff3d62bbafcf800000000000015378be60cb7ffffffffffffe47fd49f2bc <|
  consChunk 288 0x7ffffffffffffe9bb13aff85800000000000001fd36514477ffffffffffffddccd9d817a <|
  consChunk 288 0x80000000003a703a0c99523a800000000058df38bd33dc0d80000000000000270dfd6351 <|
  consChunk 288 0x80000000000f4f0200706682800000000013af5d879e417480000000001b13114a597151 <|
  consChunk 288 0x800000000009fdb61b2af04c80000000000d6344f42e7dbc80000000000bbc0a9fe5e8dd <|
  consChunk 288 0x800000000002109aff69eb43800000000003c36b0782b175800000000003b9d1e6e8ee0f <|
  consChunk 288 0x800000000000614cdcce5d8a800000000008785c592b9c4480000000000a1d9ba3b84d80 <|
  consChunk 288 0x8000000000001fabecac275f80000000000409c1d6c085a98000000000020dfcaacb31de <|
  consChunk 288 0x800000000000d0f2a210c1978000000000003812330600d48000000000047d0d4aa40e6a <|
  consChunk 288 0x80000000000525ed68b4b982800000000000218bd31136b9800000000002c6471aa40364 <|
  consChunk 288 0x80000000000008be632212b28000000000051e4bc29cd2fd800000000000130d1744a46d <|
  0x800000000000578ec4ef20568000000000016c29638e793c80000000000000023878a43d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1023` pass. -/
theorem node1023_first : firstCheck 1023 node1023 = true := by
  cega

/-- The fields `13` to `24` of the node `1023` pass. -/
theorem node1023_second : fieldsCheck 13 12 1023 node1023 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
