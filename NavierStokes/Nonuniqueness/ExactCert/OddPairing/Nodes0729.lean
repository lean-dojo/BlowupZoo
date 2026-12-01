/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0717
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5832` to `5839` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5832` to `5839`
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

* `node5832` to `node5839`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5832_first`, `_second` to `node5839_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5832`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5832 : ℕ :=
  consChunk 288 0x8000000000000000001b8c6180000000000000000069dacc7ffffffffffffffffe7a8538 <|
  consChunk 288 0x8000000000000000000dac7a7fffffffffffffffffe552c17fffffffffffffffffe2e964 <|
  consChunk 288 0x7ffffffffffffffffffaae1a8000000000000000000eaef87ffffffffffffffffff48e99 <|
  consChunk 288 0x80000000000000000003bd867ffffffffffffffffffe32c48000000000000000000801d8 <|
  consChunk 288 0x7ffffffffffffffffffe284c7ffffffffffffffffffb0d2a80000000000000000002d16f <|
  consChunk 288 0x80000000000000000000d131800000000000000000041686800000000000000000019074 <|
  consChunk 288 0x7ffffffffffffffffffdb9ab8000000000000000000166067ffffffffffffffffffd2b5c <|
  consChunk 288 0x7ffffffffffffffffffe28877ffffffffffffffffffe24f87ffffffffffffffffffd8230 <|
  consChunk 288 0x80000000000029c37daf5f18800000000007c31862007cb880000000000000000000e4d3 <|
  consChunk 288 0x8000000000000052a75e56ed80000000000000c555056f39800000000000027a128a52bf <|
  consChunk 288 0x80000000000000b08e000c928000000000000000852ff9418000000000000018a2af6af3 <|
  consChunk 288 0x80000000000000033efef39d80000000000000056036cd32800000000000001021808f56 <|
  consChunk 288 0x800000000000000001d2b855800000000000000077dfbb5b800000000000000061e8ea10 <|
  consChunk 288 0x80000000000000001efb3bf58000000000000000221ce45f800000000000000041e4ef59 <|
  consChunk 288 0x80000000000000000547f2d880000000000000006ccfae6e800000000000000009c11a3b <|
  consChunk 288 0x80000000000000001f5f726880000000000000000ed2aece800000000000000088c5bfea <|
  consChunk 288 0x8000000000000000000fe80b800000000000000014d812128000000000000000244f032d <|
  0x800000000000403a14b386cd800000000000081f97ced1c7800000000000000003eee40a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5832` pass. -/
theorem node5832_first : firstCheck 5832 node5832 = true := by
  cega

/-- The fields `13` to `24` of the node `5832` pass. -/
theorem node5832_second : fieldsCheck 13 12 5832 node5832 = true := by
  cega

/-- The stored value of the node `5833`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5833 : ℕ :=
  consChunk 288 0x8000000000000000001db441800000000000000000698a5a7ffffffffffffffffe83c207 <|
  consChunk 288 0x8000000000000000000fa23d7fffffffffffffffffe3a3327fffffffffffffffffe11ead <|
  consChunk 288 0x7ffffffffffffffffff8dbec8000000000000000000ef8077ffffffffffffffffff2cb16 <|
  consChunk 288 0x8000000000000000000483ab7ffffffffffffffffffcd5b6800000000000000000098303 <|
  consChunk 288 0x7ffffffffffffffffffd2de27ffffffffffffffffffb413380000000000000000003f1b6 <|
  consChunk 288 0x8000000000000000000001f88000000000000000000486d78000000000000000000109d1 <|
  consChunk 288 0x7ffffffffffffffffffe378f80000000000000000002108f7ffffffffffffffffffd4c2f <|
  consChunk 288 0x7ffffffffffffffffffe08867ffffffffffffffffffea0737ffffffffffffffffffd346e <|
  consChunk 288 0x800000000000294d19036cce800000000007ace481331ff6800000000000000000008558 <|
  consChunk 288 0x80000000000000517d4ec4b280000000000000c31a4910c8800000000000027272b07230 <|
  consChunk 288 0x80000000000000ae86fc017b80000000000000006d8ba2a780000000000000184948b779 <|
  consChunk 288 0x80000000000000032f0fd47a80000000000000053d81c228800000000000000fe81c3bcb <|
  consChunk 288 0x800000000000000001aaad6480000000000000006f0196cf80000000000000005c966ee8 <|
  consChunk 288 0x80000000000000001c88071b80000000000000002129d2a880000000000000003cbd8494 <|
  consChunk 288 0x800000000000000002d627b180000000000000006b6324b78000000000000000070f9753 <|
  consChunk 288 0x80000000000000001e41bc8580000000000000000d8475ec80000000000000008702a6b8 <|
  consChunk 288 0x8000000000000000000f67258000000000000000141ccac6800000000000000023879495 <|
  0x800000000000400a48212d84800000000000081358a5e6fe800000000000000003e4d0eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5833` pass. -/
theorem node5833_first : firstCheck 5833 node5833 = true := by
  cega

/-- The fields `13` to `24` of the node `5833` pass. -/
theorem node5833_second : fieldsCheck 13 12 5833 node5833 = true := by
  cega

/-- The stored value of the node `5834`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5834 : ℕ :=
  consChunk 288 0x800000000000000000212ced8000000000000000006aa3d17ffffffffffffffffe8b7039 <|
  consChunk 288 0x80000000000000000012a0fa7fffffffffffffffffe0d91d7fffffffffffffffffde22e4 <|
  consChunk 288 0x7ffffffffffffffffff62ea48000000000000000000f96a87ffffffffffffffffff01cab <|
  consChunk 288 0x80000000000000000005abbc7ffffffffffffffffffadd158000000000000000000bc695 <|
  consChunk 288 0x7ffffffffffffffffffbc1c17ffffffffffffffffffb793e8000000000000000000597a9 <|
  consChunk 288 0x7ffffffffffffffffffedd42800000000000000000053636800000000000000000004fd2 <|
  consChunk 288 0x7ffffffffffffffffffee29e8000000000000000000309107ffffffffffffffffffd708d <|
  consChunk 288 0x7ffffffffffffffffffdd3f37fffffffffffffffffff498e7ffffffffffffffffffcbc19 <|
  consChunk 288 0x80000000000028d80ab3f08d80000000000796dbd8dd44f6800000000000000000000045 <|
  consChunk 288 0x800000000000005060f6e53880000000000000c101cb7f71800000000000026aed60d1f5 <|
  consChunk 288 0x80000000000000ac8288812680000000000000005fec766c800000000000001800a38ffd <|
  consChunk 288 0x8000000000000003231a6a6580000000000000051f96f851800000000000000fb88030f5 <|
  consChunk 288 0x8000000000000000019a9b3580000000000000006855bd388000000000000000586c3091 <|
  consChunk 288 0x80000000000000001ae67fa48000000000000000206dfd4e8000000000000000397eddd1 <|
  consChunk 288 0x8000000000000000013f47a580000000000000006a197a1380000000000000000515fbc8 <|
  consChunk 288 0x80000000000000001d3b5b2280000000000000000cb9d89980000000000000008574eeab <|
  consChunk 288 0x8000000000000000000ee9b480000000000000001371e79d800000000000000023101ac6 <|
  0x8000000000003fdb00f21eb480000000000008074472159f800000000000000003dab7c6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5834` pass. -/
theorem node5834_first : firstCheck 5834 node5834 = true := by
  cega

/-- The fields `13` to `24` of the node `5834` pass. -/
theorem node5834_second : fieldsCheck 13 12 5834 node5834 = true := by
  cega

/-- The stored value of the node `5835`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5835 : ℕ :=
  consChunk 288 0x80000000000000000024ed0e8000000000000000006c187e7ffffffffffffffffe928e62 <|
  consChunk 288 0x80000000000000000015d6c27fffffffffffffffffddd2467fffffffffffffffffdae4fd <|
  consChunk 288 0x7ffffffffffffffffff355108000000000000000001049007fffffffffffffffffed3d7e <|
  consChunk 288 0x80000000000000000006e79d7ffffffffffffffffff8c5498000000000000000000e3250 <|
  consChunk 288 0x7ffffffffffffffffffa3eb87ffffffffffffffffffbb1448000000000000000000758c9 <|
  consChunk 288 0x7ffffffffffffffffffda7b780000000000000000005f2cb7fffffffffffffffffff8c1c <|
  consChunk 288 0x7fffffffffffffffffff961f80000000000000000004115b7ffffffffffffffffffd951f <|
  consChunk 288 0x7ffffffffffffffffffd9aed7ffffffffffffffffffffb4f7ffffffffffffffffffc3ad4 <|
  consChunk 288 0x80000000000028641d6369838000000000078101ecf336307fffffffffffffffffff73dd <|
  consChunk 288 0x800000000000004f6b03a08680000000000000bf162393018000000000000263b4ccec5c <|
  consChunk 288 0x80000000000000aa8587b070800000000000000067f751c58000000000000017d4f9add1 <|
  consChunk 288 0x80000000000000031f8797e380000000000000050fa4cf64800000000000000f9acc7a25 <|
  consChunk 288 0x800000000000000001aacd35800000000000000067cdd19380000000000000005794a970 <|
  consChunk 288 0x80000000000000001b0cae118000000000000000205f446480000000000000003abd422c <|
  consChunk 288 0x800000000000000001ce425f800000000000000068fe863680000000000000000556c278 <|
  consChunk 288 0x80000000000000001cbf297380000000000000000cecfb418000000000000000846a3810 <|
  consChunk 288 0x8000000000000000000e6fa6800000000000000013237cb680000000000000002308b70e <|
  0x8000000000003fab81da5c6880000000000007fb2bd3e564800000000000000003d0af67

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5835` pass. -/
theorem node5835_first : firstCheck 5835 node5835 = true := by
  cega

/-- The fields `13` to `24` of the node `5835` pass. -/
theorem node5835_second : fieldsCheck 13 12 5835 node5835 = true := by
  cega

/-- The stored value of the node `5836`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5836 : ℕ :=
  consChunk 288 0x80000000000000000027e6068000000000000000006cd4007ffffffffffffffffe9a2027 <|
  consChunk 288 0x800000000000000000186d6d7fffffffffffffffffdb70e77fffffffffffffffffd858d5 <|
  consChunk 288 0x7ffffffffffffffffff1016e80000000000000000010cbd17fffffffffffffffffeaeb7a <|
  consChunk 288 0x80000000000000000007e7b37ffffffffffffffffff70d348000000000000000001028d5 <|
  consChunk 288 0x7ffffffffffffffffff901647ffffffffffffffffffbe52680000000000000000008c86d <|
  consChunk 288 0x7ffffffffffffffffffca7618000000000000000000689bf7ffffffffffffffffffee919 <|
  consChunk 288 0x800000000000000000002ca680000000000000000004e9fe7ffffffffffffffffffdb681 <|
  consChunk 288 0x7ffffffffffffffffffd6dea80000000000000000000900a7ffffffffffffffffffbd2f5 <|
  consChunk 288 0x80000000000027f0e41865838000000000076b582044e7857ffffffffffffffffffefefd <|
  consChunk 288 0x800000000000004e96ee643980000000000000bd3ee79bb3800000000000025cca76d432 <|
  consChunk 288 0x80000000000000a89250274780000000000000007f5f515f8000000000000017ba7fc4eb <|
  consChunk 288 0x800000000000000321c2731780000000000000050b969406800000000000000f8842124a <|
  consChunk 288 0x800000000000000001c8eaf980000000000000006c534a0e80000000000000005983a93a <|
  consChunk 288 0x80000000000000001c7b9037800000000000000020e37ab980000000000000003f532cf0 <|
  consChunk 288 0x800000000000000004080e5e800000000000000067f9c27e8000000000000000077e1ca7 <|
  consChunk 288 0x80000000000000001ccf093b80000000000000000dc7b2dc800000000000000083c4cadc <|
  consChunk 288 0x8000000000000000000df8e680000000000000001331de2c80000000000000002336110e <|
  0x8000000000003f7ba210110380000000000007ef04cc3db7800000000000000003c6bc8d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5836` pass. -/
theorem node5836_first : firstCheck 5836 node5836 = true := by
  cega

/-- The fields `13` to `24` of the node `5836` pass. -/
theorem node5836_second : fieldsCheck 13 12 5836 node5836 = true := by
  cega

/-- The stored value of the node `5837`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5837 : ℕ :=
  consChunk 288 0x800000000000000000293e908000000000000000006bf8127ffffffffffffffffea2f661 <|
  consChunk 288 0x80000000000000000019b8ff7fffffffffffffffffda6ab47fffffffffffffffffd74262 <|
  consChunk 288 0x7fffffffffffffffffefc2d480000000000000000010e90f7fffffffffffffffffe9bf2c <|
  consChunk 288 0x800000000000000000086c257ffffffffffffffffff61ab6800000000000000000112bba <|
  consChunk 288 0x7ffffffffffffffffff854267ffffffffffffffffffc1194800000000000000000098f49 <|
  consChunk 288 0x7ffffffffffffffffffc147a80000000000000000006d23e7ffffffffffffffffffe88c9 <|
  consChunk 288 0x8000000000000000000088318000000000000000000560047ffffffffffffffffffdd1fc <|
  consChunk 288 0x7ffffffffffffffffffd5a2480000000000000000000e9807ffffffffffffffffffba00f <|
  consChunk 288 0x800000000000277ddece8b7e80000000000755dd6dc795887ffffffffffffffffffeba71 <|
  consChunk 288 0x800000000000004dca77217080000000000000bb4e6a69f780000000000002560ab06e63 <|
  consChunk 288 0x80000000000000a6a899d8f7800000000000000092d3846780000000000000179514cd2a <|
  consChunk 288 0x800000000000000321ee9ca680000000000000050877c13e800000000000000f6f7e099a <|
  consChunk 288 0x800000000000000001d73e9e800000000000000070cc576f80000000000000005b816468 <|
  consChunk 288 0x80000000000000001daec5348000000000000000215df0488000000000000000433c8623 <|
  consChunk 288 0x80000000000000000611ab27800000000000000066e35354800000000000000009ab1e3f <|
  consChunk 288 0x80000000000000001d00fed180000000000000000e6d93e8800000000000000083061687 <|
  consChunk 288 0x8000000000000000000d856280000000000000001355434e8000000000000000232e34c7 <|
  0x8000000000003f4b5c54fccd80000000000007e2ce43e188800000000000000003bcdf88

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5837` pass. -/
theorem node5837_first : firstCheck 5837 node5837 = true := by
  cega

/-- The fields `13` to `24` of the node `5837` pass. -/
theorem node5837_second : fieldsCheck 13 12 5837 node5837 = true := by
  cega

/-- The stored value of the node `5838`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5838 : ℕ :=
  consChunk 288 0x800000000000000000287feb800000000000000000690ab57ffffffffffffffffead8406 <|
  consChunk 288 0x800000000000000000195b6f7fffffffffffffffffdb230f7fffffffffffffffffd80cf0 <|
  consChunk 288 0x7fffffffffffffffffefe7678000000000000000001083177fffffffffffffffffea0c07 <|
  consChunk 288 0x8000000000000000000852227ffffffffffffffffff6257980000000000000000010f5d7 <|
  consChunk 288 0x7ffffffffffffffffff85fa47ffffffffffffffffffc34c0800000000000000000097d9a <|
  consChunk 288 0x7ffffffffffffffffffc0dbb80000000000000000006b5fb7ffffffffffffffffffe7dae <|
  consChunk 288 0x80000000000000000000986680000000000000000005578d7ffffffffffffffffffde616 <|
  consChunk 288 0x7ffffffffffffffffffd66dc80000000000000000000f7337ffffffffffffffffffbb13a <|
  consChunk 288 0x800000000000270ab72a5da0800000000007408eba287f097ffffffffffffffffffeb3c2 <|
  consChunk 288 0x800000000000004cedf2776c80000000000000b922ab4191800000000000024f52e3f36e <|
  consChunk 288 0x80000000000000a4c6fada11800000000000000091bd3d1380000000000000174dfaa8b0 <|
  consChunk 288 0x8000000000000003191858c98000000000000004fbf9b388800000000000000f41db3752 <|
  consChunk 288 0x800000000000000001c54ffb800000000000000070682af080000000000000005af997c8 <|
  consChunk 288 0x80000000000000001d61bfe68000000000000000212ae8d7800000000000000042d69690 <|
  consChunk 288 0x800000000000000006388d97800000000000000065a56a67800000000000000009ffc7b6 <|
  consChunk 288 0x80000000000000001cdbc5ef80000000000000000e33de15800000000000000081ac8fd4 <|
  consChunk 288 0x8000000000000000000d15088000000000000000133c0ccd800000000000000022aca6e9 <|
  0x8000000000003f1abfaa69fa80000000000007d68c263951800000000000000003b316a8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5838` pass. -/
theorem node5838_first : firstCheck 5838 node5838 = true := by
  cega

/-- The fields `13` to `24` of the node `5838` pass. -/
theorem node5838_second : fieldsCheck 13 12 5838 node5838 = true := by
  cega

/-- The stored value of the node `5839`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5839 : ℕ :=
  consChunk 288 0x80000000000000000025ac49800000000000000000640d287ffffffffffffffffeb9c8c0 <|
  consChunk 288 0x80000000000000000017566a7fffffffffffffffffdd98477fffffffffffffffffdab6df <|
  consChunk 288 0x7ffffffffffffffffff16d9c8000000000000000000f9a497fffffffffffffffffebd09d <|
  consChunk 288 0x800000000000000000079a757ffffffffffffffffff72c6f8000000000000000000f885b <|
  consChunk 288 0x7ffffffffffffffffff9231d7ffffffffffffffffffc4eb580000000000000000008942f <|
  consChunk 288 0x7ffffffffffffffffffc928c80000000000000000006355d7ffffffffffffffffffec74f <|
  consChunk 288 0x800000000000000000005dab80000000000000000004d1157ffffffffffffffffffdf2d9 <|
  consChunk 288 0x7ffffffffffffffffffd93f580000000000000000000b9827ffffffffffffffffffc0634 <|
  consChunk 288 0x80000000000026976cc026388000000000072b6792acd59b7ffffffffffffffffffeeab2 <|
  consChunk 288 0x800000000000004c00d1914280000000000000b6bf53f5468000000000000248a134022a <|
  consChunk 288 0x80000000000000a2ec7521e280000000000000007bddcd2e8000000000000016e5ffe893 <|
  consChunk 288 0x800000000000000306d3cf1c8000000000000004e52693bb800000000000000eff256623 <|
  consChunk 288 0x8000000000000000019d8f6080000000000000006aa1f771800000000000000057a3691e <|
  consChunk 288 0x80000000000000001b9d5f228000000000000000202445a380000000000000003dd9d852 <|
  consChunk 288 0x800000000000000004599fc68000000000000000644e6dd98000000000000000082d1021 <|
  consChunk 288 0x80000000000000001c3d4ebb80000000000000000d2f3f8f80000000000000007f99a5bd <|
  consChunk 288 0x8000000000000000000ca7c7800000000000000012cf9754800000000000000021c9285a <|
  0x8000000000003ee9fd3c70db80000000000007ca4ab7c737800000000000000003a95bda

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5839` pass. -/
theorem node5839_first : firstCheck 5839 node5839 = true := by
  cega

/-- The fields `13` to `24` of the node `5839` pass. -/
theorem node5839_second : fieldsCheck 13 12 5839 node5839 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
