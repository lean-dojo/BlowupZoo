/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0457
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3752` to `3759` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3752` to `3759`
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

* `node3752` to `node3759`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3752_first`, `_second` to `node3759_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3752`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3752 : ℕ :=
  consChunk 288 0x7ffffffffffffe8105c1f4d57ffffffffffffe118eb2febb800000000000020cc1363f4f <|
  consChunk 288 0x7fffffffffffff7fbc25eab580000000000000af6771d39c80000000000000fe7ea884fe <|
  consChunk 288 0x80000000000000475dae169a7fffffffffffffe1ebfeed4b8000000000000059d46c899f <|
  consChunk 288 0x7fffffffffffffec5c125728800000000000002ac15101427fffffffffffffc9cc998813 <|
  consChunk 288 0x80000000000000218539377a800000000000002d8102f3237fffffffffffffdccd99a713 <|
  consChunk 288 0x800000000000000f7018c9c87fffffffffffffe4d3f1c53f7ffffffffffffffb85563dbd <|
  consChunk 288 0x7ffffffffffffff9c421d4f77fffffffffffffeca5bcb8ed80000000000000061158df06 <|
  consChunk 288 0x800000000000000c0d6516047ffffffffffffffac82e3dda800000000000000e5313b804 <|
  consChunk 288 0x8000000546cfb421bbc968fb800000052d7ff935e782e6878000000000000001eb938475 <|
  consChunk 288 0x80000001af79cbcac9aaf6db800000029da17d3cfb409b3b800000043436d75483dba559 <|
  consChunk 288 0x80000000105c5852244c8ce58000000098065894bf2e164680000001174c9bf5b3cb658a <|
  consChunk 288 0x80000000175fb1595f8293e7800000002f302b209c31830d80000000595f6c256bfe27ef <|
  consChunk 288 0x8000000007d6c72014a9a403800000000d7309446c963e7980000000072c848ef7d230f4 <|
  consChunk 288 0x800000000c8b1cc016dfd4c0800000000099f6f9e69c7209800000000cd56a89d66ac7ae <|
  consChunk 288 0x80000000060497acf8bba8d680000000065a50f53a99f1b18000000001decf8b6cdde7c4 <|
  consChunk 288 0x80000000001a7c67d6bf306a8000000006b13549b5e8fefd800000000058b0ff074bc5ae <|
  consChunk 288 0x800000000000000020f62f328000000000083c78fdb7973480000000033aa1a231eed0d0 <|
  0x800000000009a04b389538928000000000099fb697a2b96780000000000000000226c20e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3752` pass. -/
theorem node3752_first : firstCheck 3752 node3752 = true := by
  cega

/-- The fields `13` to `24` of the node `3752` pass. -/
theorem node3752_second : fieldsCheck 13 12 3752 node3752 = true := by
  cega

/-- The stored value of the node `3753`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3753 : ℕ :=
  consChunk 288 0x7ffffffffffffe786435d2007ffffffffffffe082d6c593a8000000000000215dc65cc63 <|
  consChunk 288 0x7fffffffffffff7b439effa280000000000000b501cfea7a800000000000010572029521 <|
  consChunk 288 0x8000000000000049d7477c3a7fffffffffffffe0dc1e9aff800000000000005d17e43394 <|
  consChunk 288 0x7fffffffffffffebb032a347800000000000002bfac79ad17fffffffffffffc804a33390 <|
  consChunk 288 0x800000000000002266a69b46800000000000002e5b7001657fffffffffffffdbecb209c0 <|
  consChunk 288 0x800000000000000fa25e4d017fffffffffffffe3d48b84117ffffffffffffffb1d948984 <|
  consChunk 288 0x7ffffffffffffff9df5774347fffffffffffffec140f866e8000000000000006d02e9661 <|
  consChunk 288 0x800000000000000c6fbc5c4b7ffffffffffffffab16df3cb800000000000000eeae69911 <|
  consChunk 288 0x8000000543add597b91df598800000052a4150f1a837791a800000000000000217baa702 <|
  consChunk 288 0x80000001af5703f253313816800000029cbdf3d83f2b1a998000000432119cb74def64f3 <|
  consChunk 288 0x8000000010689f70c4b962fb800000009862ed61913f7f0a8000000117939a6a20c9d9af <|
  consChunk 288 0x8000000017638ab02e884573800000002f52de8fed391af18000000059aa3f8ab3b06981 <|
  consChunk 288 0x8000000007d3325b14f4277f800000000d65da399a57c21880000000072aac5026b55d4f <|
  consChunk 288 0x800000000c7bb771a300392d80000000009b72394535e881800000000cc0b7087d3e8cab <|
  consChunk 288 0x8000000005fe00107398539f80000000065a42fe135c726a8000000001d891f258c221ad <|
  consChunk 288 0x80000000001b151c93d490948000000006b7ec52100dd3cb8000000000599211c3042747 <|
  consChunk 288 0x800000000000000020e640ce8000000000086461ad17de74800000000344949fba87dbd5 <|
  0x80000000000999de7c35cd30800000000009994893a2e9368000000000000000022358e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3753` pass. -/
theorem node3753_first : firstCheck 3753 node3753 = true := by
  cega

/-- The fields `13` to `24` of the node `3753` pass. -/
theorem node3753_second : fieldsCheck 13 12 3753 node3753 = true := by
  cega

/-- The stored value of the node `3754`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3754 : ℕ :=
  consChunk 288 0x7ffffffffffffe6fd4b0d4977ffffffffffffdfee2a6abf9800000000000021ee024589c <|
  consChunk 288 0x7fffffffffffff76d049948380000000000000ba942a5be0800000000000010c59383c56 <|
  consChunk 288 0x800000000000004c4ec65e677fffffffffffffdfcd301db78000000000000060584e3fcc <|
  consChunk 288 0x7fffffffffffffeb053878dc800000000000002d32a6c0f67fffffffffffffc63e4dc20d <|
  consChunk 288 0x800000000000002345bd873f800000000000002f33d2c23d7fffffffffffffdb0dae0228 <|
  consChunk 288 0x800000000000000fd28ee85b7fffffffffffffe2d7037fbd7ffffffffffffffab582ea5c <|
  consChunk 288 0x7ffffffffffffff9fc891b217fffffffffffffeb84a8142580000000000000078f7ebc8d <|
  consChunk 288 0x800000000000000cd1b160557ffffffffffffffa9c679c15800000000000000f81ceacfa <|
  consChunk 288 0x800000054088843509fbd8808000000526ffe6e41b5ca20680000000000000024335d280 <|
  consChunk 288 0x80000001af304406811361ed800000029bd6125f44579d0f800000042fe81bb281dfdf67 <|
  consChunk 288 0x800000001074d023f90e01f08000000098be596d6c6e85b08000000117d7b3eaeb0475b0 <|
  consChunk 288 0x80000000176815a4b1daa5a0800000002f765995540837d88000000059f53e00d2e5e21d <|
  consChunk 288 0x8000000007cf97797ab74375800000000d592addfcbfcccd8000000007291ab4112246a1 <|
  consChunk 288 0x800000000c6c2ac7f3ad281a80000000009cf384d3dbf4ba800000000cac3ee18e2f1d44 <|
  consChunk 288 0x8000000005f6e81633dc81b880000000065a119b700bc4378000000001d2449bc7b13df9 <|
  consChunk 288 0x80000000001bb2008742fb598000000006be114b0eb1f40780000000005a77b09b606fba <|
  consChunk 288 0x800000000000000020d63a188000000000089576426c2b0c80000000034e6a0a40d92ff3 <|
  0x800000000009936911fa36c280000000000992d1e79eb1cb8000000000000000021fee43

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3754` pass. -/
theorem node3754_first : firstCheck 3754 node3754 = true := by
  cega

/-- The fields `13` to `24` of the node `3754` pass. -/
theorem node3754_second : fieldsCheck 13 12 3754 node3754 = true := by
  cega

/-- The stored value of the node `3755`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3755 : ℕ :=
  consChunk 288 0x7ffffffffffffe675748627f7ffffffffffffdf5ae7363d98000000000000227cc6468ee <|
  consChunk 288 0x7fffffffffffff726235ee9c80000000000000c01e6d6c5e800000000000011334341340 <|
  consChunk 288 0x800000000000004ec426e5a87fffffffffffffdebf3666a2800000000000006395a0282a <|
  consChunk 288 0x7fffffffffffffea5b1d1b43800000000000002e68f65b5b7fffffffffffffc479962241 <|
  consChunk 288 0x80000000000000242288549e80000000000000300a25bcb07fffffffffffffda308152ca <|
  consChunk 288 0x800000000000001000b32f737fffffffffffffe1db592ae57ffffffffffffffa4d2c3926 <|
  consChunk 288 0x7ffffffffffffffa1bbb93f57fffffffffffffeaf787cb0680000000000000084f43f838 <|
  consChunk 288 0x800000000000000d333affca7ffffffffffffffa892c0adc800000000000001017c39df0 <|
  consChunk 288 0x800000053d5f8858165202578000000523bb8461fcd9a87880000000000000026deded80 <|
  consChunk 288 0x80000001af0571142e8be9c1800000029ae9b9a6f8ec2773800000042dba2765c5d2be39 <|
  consChunk 288 0x800000001080e7a3a93c695d80000000991886520d5fe212800000011818cd8551774412 <|
  consChunk 288 0x80000000176d4e5705bd63a3800000002f9a9257074d0a97800000005a4055ebb33ee653 <|
  consChunk 288 0x8000000007cbf653109f77e5800000000d4cfb2fd8e144a5800000000727ceea2eec3c33 <|
  consChunk 288 0x800000000c5c7a33c5d60f3280000000009e7a94104df0ae800000000c9804eb69a3f4df <|
  consChunk 288 0x8000000005ef525254cd8e68800000000659bd3d8ebd6fc58000000001cbe9c2a50f9757 <|
  consChunk 288 0x80000000001c52cc776fcbce8000000006c3a119fb8a0a8280000000005b620e44c87e5c <|
  consChunk 288 0x800000000000000020c618db800000000008cf64edcaa2e68000000003581cdd2b88a82d <|
  0x8000000000098ceab8a741438000000000098c52525132288000000000000000021c8234

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3755` pass. -/
theorem node3755_first : firstCheck 3755 node3755 = true := by
  cega

/-- The fields `13` to `24` of the node `3755` pass. -/
theorem node3755_second : fieldsCheck 13 12 3755 node3755 = true := by
  cega

/-- The stored value of the node `3756`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3756 : ℕ :=
  consChunk 288 0x7ffffffffffffe5eebdaeb177ffffffffffffdec90aa04518000000000000230a150437c <|
  consChunk 288 0x7fffffffffffff6df94ef8c380000000000000c5a0aeeb37800000000000011a030fb94d <|
  consChunk 288 0x8000000000000051378125187fffffffffffffddb2297e038000000000000066cfeecc94 <|
  consChunk 288 0x7fffffffffffffe9b1ce9f0f800000000000002f9dd0920a7fffffffffffffc2b661caec <|
  consChunk 288 0x8000000000000024fd1efe248000000000000030de66170d7fffffffffffffd955107217 <|
  consChunk 288 0x80000000000000102cdcaf367fffffffffffffe0e18253fb7ffffffffffffff9e49eeee7 <|
  consChunk 288 0x7ffffffffffffffa3cf084087fffffffffffffea6ca5ea3d80000000000000090f7bddef <|
  consChunk 288 0x800000000000000d9455712d7ffffffffffffffa77c887d78000000000000010acc4f4d3 <|
  consChunk 288 0x800000053a32ecfd8094170780000005207431de8c37ac70800000000000000297ce6dba <|
  consChunk 288 0x80000001aed68c79a10016578000000299f8f2415ab3835e800000042b87ccfd0d23587a <|
  consChunk 288 0x80000000108ce48a030947ab8000000099716a092533131a800000011856e098e18d33dc <|
  consChunk 288 0x80000000177333b5af7cd95a800000002fbf83f5f0c626c7800000005a8b7dec15bdbae3 <|
  consChunk 288 0x8000000007c84ead6cfa345f800000000d414d0b11b1b089800000000726c91b261286d7 <|
  consChunk 288 0x800000000c4caa2ea282c51e8000000000a006dad6348513800000000c840db371351d4f <|
  consChunk 288 0x8000000005e7427799050561800000000659464fde3111998000000001c58431d95fe038 <|
  consChunk 288 0x80000000001cf74a687fb5db8000000006c8996119d23d4980000000005c515fc460a45d <|
  consChunk 288 0x800000000000000020b5dae780000000000911dbd108ce50800000000361a839562a8426 <|
  0x80000000000986637b34dc9f80000000000985c9deab5e868000000000000000021914cb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3756` pass. -/
theorem node3756_first : firstCheck 3756 node3756 = true := by
  cega

/-- The fields `13` to `24` of the node `3756` pass. -/
theorem node3756_second : fieldsCheck 13 12 3756 node3756 = true := by
  cega

/-- The stored value of the node `3757`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3757 : ℕ :=
  consChunk 288 0x7ffffffffffffe569221235e7ffffffffffffde388fa7f8080000000000002395f383aa9 <|
  consChunk 288 0x7fffffffffffff6995657d1180000000000000cb1b2186a08000000000000120c6054549 <|
  consChunk 288 0x8000000000000053a900f5af7fffffffffffffdca5f9b5d7800000000000006a07652890 <|
  consChunk 288 0x7fffffffffffffe909330ca48000000000000030d15c9b8d7fffffffffffffc0f4857a7f <|
  consChunk 288 0x8000000000000025d5a356b18000000000000031b09281ff7fffffffffffffd87b34cd8c <|
  consChunk 288 0x80000000000000105723c54d7fffffffffffffdfe96e033a7ffffffffffffff97bec7dd4 <|
  consChunk 288 0x7ffffffffffffffa6026c0267fffffffffffffe9e3f22a738000000000000009d025a6af <|
  consChunk 288 0x800000000000000df5007af17ffffffffffffffa68474877800000000000001140d7c476 <|
  consChunk 288 0x800000053702feda2e8c058f800000051d2a35dd8defb1ec8000000000000002c0c4f811 <|
  consChunk 288 0x80000001aea3b448d310a8cd800000029903ec88b6d515c6800000042951532a6033bf45 <|
  consChunk 288 0x800000001098c6e6c53539f58000000099c907776d4548c6800000011891fb6c0409231f <|
  consChunk 288 0x800000001779c79f4b111686800000002fe52eda9e6bd269800000005ad6b5563bb273cc <|
  consChunk 288 0x8000000007c4a03c9bd9017c800000000d362433e11927788000000007260a721e1a3cb9 <|
  consChunk 288 0x800000000c3cc03cef98a4dc8000000000a197879dde2cc7800000000c705f7d01f6dea8 <|
  consChunk 288 0x8000000005debd580d5d3498800000000658ad381b87e1158000000001bf173c0c5a78cc <|
  consChunk 288 0x80000000001d9f52f346a25f8000000006ccf8892dad984480000000005d45d53607eedc <|
  consChunk 288 0x800000000000000020a57e1a8000000000095c89b6c5adb380000000036b076caed0ce75 <|
  0x8000000000097fd3a714acbb8000000000097f38da15d38680000000000000000215a618

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3757` pass. -/
theorem node3757_first : firstCheck 3757 node3757 = true := by
  cega

/-- The fields `13` to `24` of the node `3757` pass. -/
theorem node3757_second : fieldsCheck 13 12 3757 node3757 = true := by
  cega

/-- The stored value of the node `3758`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3758 : ℕ :=
  consChunk 288 0x7ffffffffffffe4e49c75c0c7ffffffffffffdda97080a6e80000000000002420678d082 <|
  consChunk 288 0x7fffffffffffff65364101c580000000000000d08e01e88980000000000001277d59bad9 <|
  consChunk 288 0x800000000000005618d9829c7fffffffffffffdb9a9488e2800000000000006d3c363f0c <|
  consChunk 288 0x7fffffffffffffe8612d465f800000000000003203c6ad267fffffffffffffbf33cfa146 <|
  consChunk 288 0x8000000000000026ac3b2a2b800000000000003280a9d1307fffffffffffffd7a2c371e4 <|
  consChunk 288 0x80000000000000107fa41f287fffffffffffffdef308bfe07ffffffffffffff913280fcd <|
  consChunk 288 0x7ffffffffffffffa855b15287fffffffffffffe95d58d2ae800000000000000a914082b0 <|
  consChunk 288 0x800000000000000e553cec587ffffffffffffffa5ab06d288000000000000011d403406a <|
  consChunk 288 0x8000000533d03ceb8be632518000000519de062b783b01058000000000000002e8c0961c <|
  consChunk 288 0x80000001ae6d1d58f4f6c49f80000002980af7e27ac4e8ea8000000427172ce6b608ee86 <|
  consChunk 288 0x8000000010a48ffffe564304800000009a1f6c1f4431f0308000000118ca3d29cf6e4051 <|
  consChunk 288 0x8000000017810e5a21a348f580000000300b97d20c09e077800000005b2202b8727cd8af <|
  consChunk 288 0x8000000007c0eaa7d1539470800000000d2b85f0452d6e2180000000072594eb42024d51 <|
  consChunk 288 0x800000000c2cc2b45459f8bb8000000000a32b90c4766261800000000c5d01d908092ee0 <|
  consChunk 288 0x8000000005d5c8b1e76ec8f3800000000657f257f3c3b1cb8000000001b8a694dda6bd07 <|
  consChunk 288 0x80000000001e4ac857d78edf8000000006d0bdaf70248adb80000000005e3f93d0d4b4bc <|
  consChunk 288 0x80000000000000002095005d800000000009af1d2ce3a09880000000037435f0edbc817c <|
  0x800000000009793bbaab71e4800000000009789fc2ec7a7480000000000000000212362c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3758` pass. -/
theorem node3758_first : firstCheck 3758 node3758 = true := by
  cega

/-- The fields `13` to `24` of the node `3758` pass. -/
theorem node3758_second : fieldsCheck 13 12 3758 node3758 = true := by
  cega

/-- The stored value of the node `3759`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3759 : ℕ :=
  consChunk 288 0x7ffffffffffffe4612896d077ffffffffffffdd1ba869545800000000000024a975e54c3 <|
  consChunk 288 0x7fffffffffffff60dbb29e0680000000000000d5f981b86d800000000000012e2945359c <|
  consChunk 288 0x800000000000005887373c047fffffffffffffda8fea16e780000000000000706e8d4c89 <|
  consChunk 288 0x7fffffffffffffe7b9a2a23780000000000000333536cd517fffffffffffffbd74143270 <|
  consChunk 288 0x800000000000002781098e2280000000000000334ea990467fffffffffffffd6cb94a719 <|
  consChunk 288 0x8000000000000010a678a22e7fffffffffffffddfe414f6b7ffffffffffffff8aa64eee8 <|
  consChunk 288 0x7ffffffffffffffaac8959787fffffffffffffe8d8c75c3f800000000000000b52c9e67a <|
  consChunk 288 0x800000000000000eb509e7877ffffffffffffffa4f0b49758000000000000012664cfe94 <|
  consChunk 288 0x80000005309b3ddf5dcd13888000000516902e99d5689a1380000000000000030fb0af7f <|
  consChunk 288 0x80000001ae33084e099093d680000002970e731eb5d4aafb8000000424d9e25d963af8a4 <|
  consChunk 288 0x8000000010b041cd9d23ad1d800000009a74ab77d54039eb8000000118ffce2453998db8 <|
  consChunk 288 0x8000000017890d7fb24121a0800000003032c62ae8e9d84f800000005b6d70c17224ebd9 <|
  consChunk 288 0x8000000007bd2d91227712ac800000000d21784798b4295d8000000007256af28d1abc84 <|
  consChunk 288 0x800000000c1cb852d7b86a538000000000a4c1ce65fe60b4800000000c49fcedd0537ee1 <|
  consChunk 288 0x8000000005cc6ad38643287d8000000006571610cf75d2bf8000000001b2361481ff7830 <|
  consChunk 288 0x80000000001ef990836e3bfb8000000006d3e87c1409f55f80000000005f3eb2a2f6bf4e <|
  consChunk 288 0x800000000000000020845fa980000000000a094246d2e8c280000000037d2f625ce47e18 <|
  0x800000000009729c536b529880000000000971ff3699cfc08000000000000000020ec518

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3759` pass. -/
theorem node3759_first : firstCheck 3759 node3759 = true := by
  cega

/-- The fields `13` to `24` of the node `3759` pass. -/
theorem node3759_second : fieldsCheck 13 12 3759 node3759 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
