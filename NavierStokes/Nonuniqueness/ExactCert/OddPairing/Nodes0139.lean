/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0127
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1112` to `1119` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1112` to `1119`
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

* `node1112` to `node1119`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1112_first`, `_second` to `node1119_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1112`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1112 : ℕ :=
  consChunk 288 0x80000000000001219153a0758000000000000480360976f47ffffffffffffb22a78c86c8 <|
  consChunk 288 0x800000000000008d752cbfa17ffffffffffffed441e1ba127ffffffffffffed6a05b99e8 <|
  consChunk 288 0x7fffffffffffffb35d71a253800000000000003c377a108f7fffffffffffff3bd6ae5957 <|
  consChunk 288 0x80000000000000390b0b18c77ffffffffffffff480433cb7800000000000008c56dedaf9 <|
  consChunk 288 0x8000000000000003da4800d67fffffffffffffd41c317cf8800000000000005addbd9fb9 <|
  consChunk 288 0x7fffffffffffffd92fd561f68000000000000044a25de7127ffffffffffffffe2b653a29 <|
  consChunk 288 0x800000000000000835d663407ffffffffffffff8694e220e7fffffffffffffe259451505 <|
  consChunk 288 0x8000000000000000c3157d347ffffffffffffff972a562a87fffffffffffffc9d667c12f <|
  consChunk 288 0x800000000002b69e6ae4104a800000000004d4aaf4637a73800000000000000b3410f701 <|
  consChunk 288 0x800000000000a043875e903b800000000000c054da61a535800000000001145d02f29953 <|
  consChunk 288 0x8000000000009e72f5c7c1a3800000000000c429222967aa8000000000008dbdd383b5e0 <|
  consChunk 288 0x800000000000852528dd900080000000000069bdfb1d504780000000000044b437f9e742 <|
  consChunk 288 0x80000000000001e688257cd18000000000009b34e7f58fbd80000000000027016eb494bb <|
  consChunk 288 0x80000000000023632d1b1c3580000000000009e5ad7b3e4a800000000000a8568c573507 <|
  consChunk 288 0x8000000000007b8a1e0a70fd80000000000004663eb7a24d80000000000056481bf8eade <|
  consChunk 288 0x80000000000008c30a721bd680000000000039bc20f4335080000000000012b03d84b328 <|
  consChunk 288 0x8000000000000081678a126880000000000027317b6c314b8000000000002e77254f0a15 <|
  0x8000000000004e608ac0c04180000000000044dde95fae6e800000000000000193292057

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1112` pass. -/
theorem node1112_first : firstCheck 1112 node1112 = true := by
  cega

/-- The fields `13` to `24` of the node `1112` pass. -/
theorem node1112_second : fieldsCheck 13 12 1112 node1112 = true := by
  cega

/-- The stored value of the node `1113`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1113 : ℕ :=
  consChunk 288 0x8000000000000119fd490dca8000000000000463a2713afc7ffffffffffffb428cdeefe0 <|
  consChunk 288 0x800000000000008a169fa9d47ffffffffffffedc01f6f9257ffffffffffffedddbbc043e <|
  consChunk 288 0x7fffffffffffffb52e989eb2800000000000003ad4242c787fffffffffffff40f4db8056 <|
  consChunk 288 0x8000000000000037be34f9117ffffffffffffff4be6e98948000000000000088b72c87e8 <|
  consChunk 288 0x8000000000000003b6bc114b7fffffffffffffd530bc55c4800000000000005873f0d8b3 <|
  consChunk 288 0x7fffffffffffffda457ca6b68000000000000042f50a89057ffffffffffffffe19dcb451 <|
  consChunk 288 0x800000000000000814dc4b677ffffffffffffff89fa0de437fffffffffffffe319639caf <|
  consChunk 288 0x8000000000000000bfedc5ec7ffffffffffffff988db9e427fffffffffffffcb30dd1709 <|
  consChunk 288 0x8000000000029ea61d294c81800000000004aa2caf833168800000000000000aec05db3d <|
  consChunk 288 0x8000000000009ab2ee364d45800000000000b9a94b8f2d398000000000010a992355f5e6 <|
  consChunk 288 0x80000000000099366d7e5f37800000000000bdb76627943b80000000000089034bf362fd <|
  consChunk 288 0x800000000000817b6f38eceb800000000000667bfdd18e3380000000000042807cca340c <|
  consChunk 288 0x80000000000001d85511f71d80000000000096107bb3bd03800000000000253d1ff867c3 <|
  consChunk 288 0x80000000000022a605ed67758000000000000967018ebcb6800000000000a3ca41debe5c <|
  consChunk 288 0x800000000000782a319374c780000000000004457c098b8480000000000053392cbe7ac5 <|
  consChunk 288 0x800000000000083b86ee8349800000000000383d9c5deb75800000000000124efee4defa <|
  consChunk 288 0x800000000000007e24c3569180000000000025a35486d5ee8000000000002d40e1301c60 <|
  0x8000000000004dad3856611680000000000043d730b46f128000000000000001936160c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1113` pass. -/
theorem node1113_first : firstCheck 1113 node1113 = true := by
  cega

/-- The fields `13` to `24` of the node `1113` pass. -/
theorem node1113_second : fieldsCheck 13 12 1113 node1113 = true := by
  cega

/-- The stored value of the node `1114`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1114 : ℕ :=
  consChunk 288 0x80000000000001129e5dfc7f8000000000000447e1eae35a7ffffffffffffb618ae5cc45 <|
  consChunk 288 0x8000000000000086cfaf5d8e7ffffffffffffee38b1e158a7ffffffffffffee4e33ea986 <|
  consChunk 288 0x7fffffffffffffb6f3339a8780000000000000397b021fa77fffffffffffff45ef9b97f3 <|
  consChunk 288 0x80000000000000367829776b7ffffffffffffff4f9c515f480000000000000852fbcf5bd <|
  consChunk 288 0x800000000000000392dc219d7fffffffffffffd63dc15c7680000000000000561a43d5a9 <|
  consChunk 288 0x7fffffffffffffdb54190332800000000000004151de76587ffffffffffffffe0a86f76a <|
  consChunk 288 0x8000000000000007f306e8bf7ffffffffffffff8d5ae44a07fffffffffffffe3d419ccee <|
  consChunk 288 0x8000000000000000bb8f5abf7ffffffffffffff99ecfaf487fffffffffffffcc832e1e46 <|
  consChunk 288 0x8000000000028748bcd3661f80000000000480f8339795e8800000000000000aa5ace6ba <|
  consChunk 288 0x8000000000009555cc2e0ec3800000000000b32763cf3a46800000000001012efe9acb98 <|
  consChunk 288 0x800000000000941e9e960f86800000000000b77ba70e1fab800000000000846456257eff <|
  consChunk 288 0x8000000000007ddd841838bd80000000000063528559efe08000000000004057380f3367 <|
  consChunk 288 0x80000000000001ca81fe5d1d8000000000009114ca750b23800000000000238b9e4cc17e <|
  consChunk 288 0x80000000000021ea1176fe0f80000000000008ee9a5ce07d8000000000009f4f2dba2330 <|
  consChunk 288 0x80000000000074d79f79361b80000000000004255c4f06e580000000000050433995e01e <|
  consChunk 288 0x80000000000007bbb47d5dd880000000000036c532c5754e80000000000011eefa7cb371 <|
  consChunk 288 0x800000000000007afa2e316e8000000000002423f7b596608000000000002c0ed2ddac36 <|
  0x8000000000004cfa565ebec780000000000042d51a23cbfe8000000000000001939bf6f2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1114` pass. -/
theorem node1114_first : firstCheck 1114 node1114 = true := by
  cega

/-- The fields `13` to `24` of the node `1114` pass. -/
theorem node1114_second : fieldsCheck 13 12 1114 node1114 = true := by
  cega

/-- The stored value of the node `1115`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1115 : ℕ :=
  consChunk 288 0x800000000000010b7280acdc800000000000042cecfd4a277ffffffffffffb7fa9709618 <|
  consChunk 288 0x80000000000000839f444dda7ffffffffffffeeadf7162777ffffffffffffeebb8f966dd <|
  consChunk 288 0x7fffffffffffffb8abedfed280000000000000382b9940c57fffffffffffff4ac8557768 <|
  consChunk 288 0x800000000000003538a6d92f7ffffffffffffff5329e18168000000000000081bf949794 <|
  consChunk 288 0x80000000000000036ee1e0207fffffffffffffd7437a1cf18000000000000053d010e821 <|
  consChunk 288 0x7fffffffffffffdc5bf50e96800000000000003fb881b7cd7ffffffffffffffdfd56592b <|
  consChunk 288 0x8000000000000007d05e7e437ffffffffffffff90b4bd0527fffffffffffffe489902960 <|
  consChunk 288 0x8000000000000000b61b094d7ffffffffffffff9b473d39e7fffffffffffffcdcd9a1fa5 <|
  consChunk 288 0x80000000000270821e60d8c480000000000459063d7d516b800000000000000a6109abc8 <|
  consChunk 288 0x800000000000902ae1ad2190800000000000accd880ab973800000000000f81c5098ea26 <|
  consChunk 288 0x8000000000008f2a886fbbca800000000000b174cbe8965a8000000000007fdfba1c7b33 <|
  consChunk 288 0x8000000000007a4b2ad8e52880000000000060415c0b91db8000000000003e37de9c4565 <|
  consChunk 288 0x80000000000001bd084529f08000000000008c4106b2e62880000000000021ec323889a1 <|
  consChunk 288 0x800000000000212f7a78fb57800000000000087c2e2ff29b8000000000009ae51519fee2 <|
  consChunk 288 0x800000000000719255ed98e48000000000000405dfbe4b638000000000004d65bf0cccf8 <|
  consChunk 288 0x800000000000074327114a448000000000003553003fe65080000000000011903cf124b5 <|
  consChunk 288 0x8000000000000077e6fe39e580000000000022b2c6212fea8000000000002ae10dd5644b <|
  0x8000000000004c481a5a88cc80000000000041d792ffb1d7800000000000000193d8b848

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1115` pass. -/
theorem node1115_first : firstCheck 1115 node1115 = true := by
  cega

/-- The fields `13` to `24` of the node `1115` pass. -/
theorem node1115_second : fieldsCheck 13 12 1115 node1115 = true := by
  cega

/-- The stored value of the node `1116`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1116 : ℕ :=
  consChunk 288 0x8000000000000104785410d78000000000000412bd0d9e497ffffffffffffb9cef66d252 <|
  consChunk 288 0x800000000000008084cc4e0e7ffffffffffffef2007272157ffffffffffffef25e65db1d <|
  consChunk 288 0x7fffffffffffffba5903f00b8000000000000036e59afcc47fffffffffffff4f7ff638e3 <|
  consChunk 288 0x8000000000000033ff9be6f87ffffffffffffff5690161b8800000000000007e66193f03 <|
  consChunk 288 0x80000000000000034ace17057fffffffffffffd84220bfbe800000000000005194f4eab5 <|
  consChunk 288 0x7fffffffffffffdd5d30c5c3800000000000003e28bd9a8a7ffffffffffffffdf22449d0 <|
  consChunk 288 0x8000000000000007ad00fb3d7ffffffffffffff940748e057fffffffffffffe539f05c9e <|
  consChunk 288 0x8000000000000000afa83b377ffffffffffffff9c9d139647fffffffffffffcf10492c57 <|
  consChunk 288 0x8000000000025a539d8024c98000000000043249f2176d86800000000000000a1e0ed645 <|
  consChunk 288 0x8000000000008b2f185faca9800000000000a69c9cadf1f6800000000000ef5bfaf620f2 <|
  consChunk 288 0x8000000000008a59a481e679800000000000aba0048dfd838000000000007b760eb9d107 <|
  consChunk 288 0x80000000000076c52f1a38cf8000000000005d473145f2ff8000000000003c22f06f25e6 <|
  consChunk 288 0x80000000000001afe22817db80000000000087939be83594800000000000205e09756a05 <|
  consChunk 288 0x800000000000207635c11df5800000000000080f6f56a075800000000000968c84fd8ecf <|
  consChunk 288 0x8000000000006e5aaf7636b380000000000003e707bdde288000000000004a9fee1e5fe8 <|
  consChunk 288 0x80000000000006d17c24bc6f80000000000033e6f8be9b848000000000001132ba8c2f5a <|
  consChunk 288 0x8000000000000074ea6e9f28800000000000214f3b1a3e1e80000000000029b7b4860da1 <|
  0x8000000000004b974b3f966180000000000040deccbfc9e880000000000000019415d32c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1116` pass. -/
theorem node1116_first : firstCheck 1116 node1116 = true := by
  cega

/-- The fields `13` to `24` of the node `1116` pass. -/
theorem node1116_second : fieldsCheck 13 12 1116 node1116 = true := by
  cega

/-- The stored value of the node `1117`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1117 : ℕ :=
  consChunk 288 0x80000000000000fdaf177eb980000000000003f94c4dfeb97ffffffffffffbb962e50f63 <|
  consChunk 288 0x800000000000007d802a06fd7ffffffffffffef8ef1ca5457ffffffffffffef8d471fa62 <|
  consChunk 288 0x7fffffffffffffbbfa5177188000000000000035a8e0d22d7fffffffffffff5416ff663c <|
  consChunk 288 0x8000000000000032cd20c60c7ffffffffffffff59cb1a9cb800000000000007b23075206 <|
  consChunk 288 0x8000000000000003266f91727fffffffffffffd939efe930800000000000004f68c7c3ee <|
  consChunk 288 0x7fffffffffffffde57c743fb800000000000003ca27839307ffffffffffffffde8b551d9 <|
  consChunk 288 0x8000000000000007891e8ce87ffffffffffffff9754554427fffffffffffffe5e565329e <|
  consChunk 288 0x8000000000000000a84584217ffffffffffffff9df04a12f7fffffffffffffd04b4f7cc9 <|
  consChunk 288 0x80000000000244c27cd148408000000000040cb22a97a2648000000000000009dc9fdab2 <|
  consChunk 288 0x800000000000865df4728b3e800000000000a0975b82acef800000000000e6e6b4c305eb <|
  consChunk 288 0x80000000000085abc56d6ea9800000000000a5f92ef25bcb80000000000077294c1b9671 <|
  consChunk 288 0x800000000000734d2b530c878000000000005a61d6a5ddd58000000000003a19be503743 <|
  consChunk 288 0x80000000000001a30b27e18c800000000000830a5818e8a38000000000001ee03debd20a <|
  consChunk 288 0x8000000000001fbe0d45842380000000000007a80ced73768000000000009246a64281f1 <|
  consChunk 288 0x8000000000006b315a513d3d80000000000003c8d647ae6580000000000047f0b95f0f4a <|
  consChunk 288 0x800000000000066659dfdb628000000000003280f01752c580000000000010d652796dd9 <|
  consChunk 288 0x800000000000007203c1d8368000000000001ff8e7a937118000000000002892f3b1f1c6 <|
  0x8000000000004ae7c2582b138000000000003fea87f66b42800000000000000194542770

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1117` pass. -/
theorem node1117_first : firstCheck 1117 node1117 = true := by
  cega

/-- The fields `13` to `24` of the node `1117` pass. -/
theorem node1117_second : fieldsCheck 13 12 1117 node1117 = true := by
  cega

/-- The stored value of the node `1118`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1118 : ℕ :=
  consChunk 288 0x80000000000000f716710a3e80000000000003e0958e73d07ffffffffffffbd50975bdf5 <|
  consChunk 288 0x800000000000007a918d835a7ffffffffffffeffac106b787ffffffffffffeff1baaae7d <|
  consChunk 288 0x7fffffffffffffbd8f74dc2f80000000000000347560a5ad7fffffffffffff588da9a439 <|
  consChunk 288 0x8000000000000031a16774ad7ffffffffffffff5cd4533028000000000000077f6562564 <|
  consChunk 288 0x8000000000000003017433817fffffffffffffda2b220d8f800000000000004d4b8957b5 <|
  consChunk 288 0x7fffffffffffffdf4b9bdbaa800000000000003b25aa75d77ffffffffffffffde0c1a68b <|
  consChunk 288 0x800000000000000764f21a987ffffffffffffff9a9f218f27fffffffffffffe68c1a086d <|
  consChunk 288 0x80000000000000009ffac0557ffffffffffffff9f43702287fffffffffffffd17eb4abed <|
  consChunk 288 0x8000000000022fd58f1d6099800000000003e82bb53b113880000000000000099c95f392 <|
  consChunk 288 0x80000000000081b24f3357588000000000009ac14fde5d2c800000000000deb4326e695c <|
  consChunk 288 0x8000000000008120e5484246800000000000a07b7f85c84780000000000072fc15fbda48 <|
  consChunk 288 0x8000000000006fe5225c37da800000000000578ea78a00f4800000000000381e01edfe36 <|
  consChunk 288 0x8000000000000196803b75e18000000000007ea2b4da62e28000000000001d71e1a6f002 <|
  consChunk 288 0x8000000000001f06b3d2830f8000000000000745b4b6e2a18000000000008e14f0334538 <|
  consChunk 288 0x80000000000068172d7da52c80000000000003ab4d4dee868000000000004556eefb0f1b <|
  consChunk 288 0x80000000000006016d2db6cf8000000000003120a829c465800000000000107ad608f3d9 <|
  consChunk 288 0x800000000000006f324157008000000000001eaf6acac79e8000000000002772fb45be9c <|
  0x8000000000004a3933880b568000000000003efaa16df1ce80000000000000019493f27a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1118` pass. -/
theorem node1118_first : firstCheck 1118 node1118 = true := by
  cega

/-- The fields `13` to `24` of the node `1118` pass. -/
theorem node1118_second : fieldsCheck 13 12 1118 node1118 = true := by
  cega

/-- The stored value of the node `1119`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1119 : ℕ :=
  consChunk 288 0x80000000000000f0ae26309680000000000003c893fa16837ffffffffffffbefe85a03e0 <|
  consChunk 288 0x8000000000000077b93e71c37fffffffffffff0637cdcd507fffffffffffff05347741df <|
  consChunk 288 0x7fffffffffffffbf17fcae9e80000000000000334b1bfda97fffffffffffff5ce4144bb3 <|
  consChunk 288 0x80000000000000307ca74fcf7ffffffffffffff5fa4700518000000000000074e0118853 <|
  consChunk 288 0x8000000000000002db8082877fffffffffffffdb15f0653b800000000000004b3d4712b2 <|
  consChunk 288 0x7fffffffffffffe0388bb24a8000000000000039b25295b87ffffffffffffffdda006e59 <|
  consChunk 288 0x800000000000000740b7591b7ffffffffffffff9deb6bd567fffffffffffffe72e39d545 <|
  consChunk 288 0x800000000000000096cc4ffd7ffffffffffffffa0993caa17fffffffffffffd2aa7d39ee <|
  consChunk 288 0x8000000000021b92b5587c29800000000003c4a407610d0a80000000000000095dc750a7 <|
  consChunk 288 0x8000000000007d27350e317e800000000000951db9268eb8800000000000d6bc86229c73 <|
  consChunk 288 0x8000000000007cb8ef040e278000000000009b224a69f61d8000000000006ef0ecdb6776 <|
  consChunk 288 0x8000000000006c8f0600e76780000000000054cb06c6d023800000000000363164bfc7ae <|
  consChunk 288 0x800000000000018a3fcfc51f8000000000007a5a30d5d92e8000000000001c120dfd209f <|
  consChunk 288 0x8000000000001e4fdd0a140c80000000000006e815eb7f1580000000000089f8ccb502f7 <|
  consChunk 288 0x800000000000650cf5ea6c91800000000000038e6e34a78d80000000000042d15a4b23d1 <|
  consChunk 288 0x80000000000005a2676a9a028000000000002fc5e1f904f480000000000010201290fc09 <|
  consChunk 288 0x800000000000006c753d3f0d8000000000001d72684578f38000000000002657f63f8ead <|
  0x800000000000498b721b58ea8000000000003e0efda96007800000000000000194d5478f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1119` pass. -/
theorem node1119_first : firstCheck 1119 node1119 = true := by
  cega

/-- The fields `13` to `24` of the node `1119` pass. -/
theorem node1119_second : fieldsCheck 13 12 1119 node1119 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
