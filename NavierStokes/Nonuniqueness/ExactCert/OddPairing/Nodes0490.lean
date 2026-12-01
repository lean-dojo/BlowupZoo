/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0478
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3920` to `3927` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3920` to `3927`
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

* `node3920` to `node3927`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3920_first`, `_second` to `node3927_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3920`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3920 : ℕ :=
  consChunk 288 0x7ffffffffffffde2df9e6d517ffffffffffffdaeb923f9bf800000000000024520c30686 <|
  consChunk 288 0x7ffffffffffffec993e687c4800000000000016f1d74871d80000000000001b7f6c2c4d7 <|
  consChunk 288 0x80000000000000c8f9c865547fffffffffffffadbc40bc0080000000000000f3b9f9272f <|
  consChunk 288 0x7fffffffffffffbf3f8a387b80000000000000715a51c42e7fffffffffffff63e43f3fb0 <|
  consChunk 288 0x800000000000004c5cf456ef80000000000000297c948cd17fffffffffffffaa5e804c62 <|
  consChunk 288 0x800000000000001ddda81fa67fffffffffffffbd01fafe2f7ffffffffffffffa971be497 <|
  consChunk 288 0x800000000000000ae5b1860e7fffffffffffffd14e81b38f800000000000002d8b2f9483 <|
  consChunk 288 0x80000000000000275241dc6c8000000000000007184f6b4d80000000000000329cc3e61f <|
  consChunk 288 0x8000000251941dbea569bc4e800000023733391f3157778d7ffffffffffffffa39646220 <|
  consChunk 288 0x80000000eb6a8ba0f4830550800000014d14cf4d2716120a80000001f19ad50664737b13 <|
  consChunk 288 0x800000000c740c3115bac78c800000006c28b836b11eddd780000000ab6666b791cf0d07 <|
  consChunk 288 0x8000000019e2ba516701bc12800000002f71892150c53148800000004bc4921e036e2bf9 <|
  consChunk 288 0x8000000002bc5ddb2afb1f47800000000f9a50d3dfbe67718000000008d81421d64fea34 <|
  consChunk 288 0x80000000083b757a3f0467ed800000000087eb7d1a06a0ed800000000c3b355b3039f9ef <|
  consChunk 288 0x80000000050806bd2fca0c048000000003614b50a8687b408000000003000a5d46cbc2a6 <|
  consChunk 288 0x800000000075d8a14c28a4738000000004e38bcbbde9e12b80000000008980e1b1dad352 <|
  consChunk 288 0x80000000000000000a31d0fe800000000050a6935367181d8000000002ebe16a67f89ae9 <|
  0x800000000004010a24f93ae3800000000004008a4ec8f694800000000000000000e18692

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3920` pass. -/
theorem node3920_first : firstCheck 3920 node3920 = true := by
  cega

/-- The fields `13` to `24` of the node `3920` pass. -/
theorem node3920_second : fieldsCheck 13 12 3920 node3920 = true := by
  cega

/-- The stored value of the node `3921`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3921 : ℕ :=
  consChunk 288 0x7ffffffffffffde9c54515407ffffffffffffdb683c1a078800000000000023d629ad965 <|
  consChunk 288 0x7ffffffffffffecd07868c8f800000000000016ad24e2b1d80000000000001b293bb8a26 <|
  consChunk 288 0x80000000000000c6fffe0b1d7fffffffffffffae93db78c680000000000000f12bb4b7c7 <|
  consChunk 288 0x7fffffffffffffbfc56e283880000000000000705c59f2b67fffffffffffff6552dd0820 <|
  consChunk 288 0x800000000000004bb00a616b8000000000000028c97ab5007fffffffffffffab135603e1 <|
  consChunk 288 0x800000000000001dbfaba9067fffffffffffffbdc195d3767ffffffffffffffae3075c64 <|
  consChunk 288 0x800000000000000aa214fb107fffffffffffffd1b2dcfbeb800000000000002ce86902fa <|
  consChunk 288 0x8000000000000026f1d7a1a48000000000000006e7a0edd98000000000000032187f8c0c <|
  consChunk 288 0x800000024a5835ac943d7774800000023025f39164fc18e47ffffffffffffffa5c764261 <|
  consChunk 288 0x80000000e8f162d15224e6018000000149613fdd3f2a3e3080000001ebc7bbd56b963c61 <|
  consChunk 288 0x800000000c56dda4641032e8800000006b25ae4e65c073dd80000000a9b30b01e598ee45 <|
  consChunk 288 0x8000000019ab9e3ea8c66d0b800000002f0a7b8d81014182800000004b1896c80693294e <|
  consChunk 288 0x8000000002afdc95848db409800000000f79d532b03bfdc18000000008c5cc4c5ab834c4 <|
  consChunk 288 0x8000000008271fca21db580380000000008461509f9e8455800000000c213f60bceed2df <|
  consChunk 288 0x8000000004ff039a0056fffa800000000355d9ed205d44508000000002fa68790b935356 <|
  consChunk 288 0x800000000074f64ddad656258000000004d9e94a77929a268000000000875b065c3a7fb3 <|
  consChunk 288 0x80000000000000000a055d4880000000005093425e74833e8000000002e7472358a3d994 <|
  0x800000000003f6caf8a9d809800000000003f64c3e2dd81c800000000000000000df3c78

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3921` pass. -/
theorem node3921_first : firstCheck 3921 node3921 = true := by
  cega

/-- The fields `13` to `24` of the node `3921` pass. -/
theorem node3921_second : fieldsCheck 13 12 3921 node3921 = true := by
  cega

/-- The stored value of the node `3922`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3922 : ℕ :=
  consChunk 288 0x7ffffffffffffdf0b7b1fa607ffffffffffffdbe5a7518b6800000000000023599914d30 <|
  consChunk 288 0x7ffffffffffffed08621626580000000000001667b8f7e5580000000000001ad24928492 <|
  consChunk 288 0x80000000000000c4fdb89a7d7fffffffffffffaf6ec7d1a680000000000000ee93e9f46e <|
  consChunk 288 0x7fffffffffffffc04e76fc45800000000000006f593ce6507fffffffffffff66c877f0d9 <|
  consChunk 288 0x800000000000004affee13ad8000000000000028166ce8bc7fffffffffffffabcc16ab77 <|
  consChunk 288 0x800000000000001d9fdcc3b97fffffffffffffbe8363827b7ffffffffffffffb2e1a6079 <|
  consChunk 288 0x800000000000000a5e5706d47fffffffffffffd2196fb68d800000000000002c444c3774 <|
  consChunk 288 0x80000000000000268ec5ef728000000000000006b6daa8c2800000000000003191a6e3a0 <|
  consChunk 288 0x8000000243124cfdd34497b880000002290feca698c4974d7ffffffffffffffa7fa8ab52 <|
  consChunk 288 0x80000000e672994406a96bf18000000145a665bcba28413780000001e5eb05c5081e8937 <|
  consChunk 288 0x800000000c395d2a52aee890800000006a1fdcdd351491d780000000a7fb5f696833996a <|
  consChunk 288 0x800000001973d0b845ed3f97800000002ea2375befa2194f800000004a6aab9dc2a548dd <|
  consChunk 288 0x8000000002a35e86d52262b3800000000f58d7a7e0f7cee68000000008b343f22b6d4ab1 <|
  consChunk 288 0x8000000008127785e274331a800000000080d25eae92e378800000000c06ce297ecb8aa3 <|
  consChunk 288 0x8000000004f596d602642dad80000000034a48943420bc2a8000000002f486bea3be3cf9 <|
  consChunk 288 0x800000000073f27a5f54fd298000000004cfe254b50fd78e8000000000851a1d110e4176 <|
  consChunk 288 0x800000000000000009d910fa8000000000506670bb4ad9c48000000002e25bae156cb447 <|
  0x800000000003ec8bb70a5818800000000003ec0e1a10ae83800000000000000000dcf1e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3922` pass. -/
theorem node3922_first : firstCheck 3922 node3922 = true := by
  cega

/-- The fields `13` to `24` of the node `3922` pass. -/
theorem node3922_second : fieldsCheck 13 12 3922 node3922 = true := by
  cega

/-- The stored value of the node `3923`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3923 : ℕ :=
  consChunk 288 0x7ffffffffffffdf7b69f2f547ffffffffffffdc63cefe187800000000000022dc5f37679 <|
  consChunk 288 0x7ffffffffffffed40f9b5782800000000000016219607c8c80000000000001a7a97d5653 <|
  consChunk 288 0x80000000000000c2f2fcdef47fffffffffffffb04d01d13f80000000000000ebf2a7d9ca <|
  consChunk 288 0x7fffffffffffffc0daaa9a5d800000000000006e50f418597fffffffffffff6845130319 <|
  consChunk 288 0x800000000000004a4c99d65680000000000000276376e2007fffffffffffffac88cb15df <|
  consChunk 288 0x800000000000001d7e30c58e7fffffffffffffbf475e7a287ffffffffffffffb7846f432 <|
  consChunk 288 0x800000000000000a1a8496f47fffffffffffffd2823b1ed4800000000000002b9ee8f20a <|
  consChunk 288 0x80000000000000262917dbc380000000000000068606d28d800000000000003108441d74 <|
  consChunk 288 0x800000023bc25e09c9893eea8000000221f124a06b52c49d7ffffffffffffffaa2f41697 <|
  consChunk 288 0x80000000e3ee146c2574997e8000000141e42923d57b215380000001e004a111936d05f8 <|
  consChunk 288 0x800000000c1b8835b4f9342b8000000069172efa5fc9f6a980000000a63f496d6e47cc80 <|
  consChunk 288 0x80000000193b4e1cc6db665d800000002e38b30135f595bb8000000049bac06cac78906b <|
  consChunk 288 0x800000000296e4b5a82f8dc3800000000f37584bac9c4cf58000000008a07a4f989f5044 <|
  consChunk 288 0x8000000007fd7da9ffd857c580000000007d40461a7a5ec6800000000bebe31008ff3090 <|
  consChunk 288 0x8000000004ebc2b4ffa7b0bc80000000033e9863640cf9158000000002ee67b832a4614c <|
  consChunk 288 0x800000000072cdda17f13d0d8000000004c5785b51df6de5800000000082bf6f680d1dea <|
  consChunk 288 0x800000000000000009acedbd800000000050201400b650748000000002dd1fbc207d717f <|
  0x800000000003e24b84ff92b9800000000003e1cf07510e3a800000000000000000daa6d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3923` pass. -/
theorem node3923_first : firstCheck 3923 node3923 = true := by
  cega

/-- The fields `13` to `24` of the node `3923` pass. -/
theorem node3923_second : fieldsCheck 13 12 3923 node3923 = true := by
  cega

/-- The stored value of the node `3924`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3924 : ℕ :=
  consChunk 288 0x7ffffffffffffdfec1d3d6357ffffffffffffdce2af10ee28000000000000225e8015c9b <|
  consChunk 288 0x7ffffffffffffed7a3e21ebd800000000000015dabdee9f380000000000001a222a64950 <|
  consChunk 288 0x80000000000000c0dfc825447fffffffffffffb12e88600580000000000000e947f5453e <|
  consChunk 288 0x7fffffffffffffc16a123f77800000000000006d4373b3a07fffffffffffff69c8b7da96 <|
  consChunk 288 0x8000000000000049960400698000000000000026b0a4083d7fffffffffffffad4980b642 <|
  consChunk 288 0x800000000000001d5a9a17957fffffffffffffc00d83aec47ffffffffffffffbc17d8de9 <|
  consChunk 288 0x8000000000000009d6ac03d97fffffffffffffd2ed434516800000000000002af84ec33c <|
  consChunk 288 0x8000000000000025c0d7f50480000000000000065531143780000000000000307c5fd773 <|
  consChunk 288 0x800000023468480a05fee655800000021ac982eebddadaa47ffffffffffffffac64fe622 <|
  consChunk 288 0x80000000e163a9e906f4b64b800000013e1a5eed9aa142e580000001da1462a39c4b027c <|
  consChunk 288 0x800000000bfd5b0247d225eb80000000680b85d974ac04ba80000000a47ea12b18a76165 <|
  consChunk 288 0x8000000019020f3d869bab49800000002dcddf09c519232f800000004908bcdf1c8d043e <|
  consChunk 288 0x80000000028a702c77464497800000000f1554e0d66cf6bc80000000088d6d4b5613d1eb <|
  consChunk 288 0x8000000007e8328a0721f33b800000000079ac96e1b85331800000000bd07dc959b2e0f3 <|
  consChunk 288 0x8000000004e188f95afe0179800000000332ca893235744a8000000002e80d6f99c611b8 <|
  consChunk 288 0x800000000071895473f1769f8000000004baac997dcdf6608000000000804c6e8c0ffb20 <|
  consChunk 288 0x80000000000000000980f53f80000000004fc051d3e426dd8000000002d79404fb94914f <|
  0x800000000003d808e98c406e800000000003d78d8cec4a27800000000000000000d85b51

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3924` pass. -/
theorem node3924_first : firstCheck 3924 node3924 = true := by
  cega

/-- The fields `13` to `24` of the node `3924` pass. -/
theorem node3924_second : fieldsCheck 13 12 3924 node3924 = true := by
  cega

/-- The stored value of the node `3925`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3925 : ℕ :=
  consChunk 288 0x7ffffffffffffe05d9166e8b7ffffffffffffdd62436e170800000000000021dfffbe149 <|
  consChunk 288 0x7ffffffffffffedb42e37a6380000000000001593328b0c2800000000000019c90380702 <|
  consChunk 288 0x80000000000000bec417441c7fffffffffffffb2135a86f880000000000000e693d8d3c4 <|
  consChunk 288 0x7fffffffffffffc1fcb7a8b8800000000000006c30af36427fffffffffffff6b5370b35a <|
  consChunk 288 0x8000000000000048dc2235d08000000000000025fe0010fd7fffffffffffffae0e45c663 <|
  consChunk 288 0x800000000000001d350a52017fffffffffffffc0d5d044287ffffffffffffffc09adf7b4 <|
  consChunk 288 0x800000000000000992dc701a7fffffffffffffd35a8cba7c800000000000002a508dcd5c <|
  consChunk 288 0x800000000000002556118bfc80000000000000062465cebb800000000000002fee02ee24 <|
  consChunk 288 0x800000022d03dfc746376db9800000021398e575976ad98c7ffffffffffffffae9b2fb7b <|
  consChunk 288 0x80000000ded3292ef66acdd7800000013a48d48e0db3aa3d80000001d41a15c090b6d1e1 <|
  consChunk 288 0x800000000bded143783155f18000000066fcbe7555583f2a80000000a2b939541c23bb26 <|
  consChunk 288 0x8000000018c80b0e05a6c356800000002d61a91a1be8545180000000485484e6dbafbc67 <|
  consChunk 288 0x80000000027e01f738d581ac800000000ef2c9d4dcbd826380000000087a1a10f60582da <|
  consChunk 288 0x8000000007d2962399e73be580000000007618c82f8065c3800000000bb49d15507674f9 <|
  consChunk 288 0x8000000004d6eb152583a6a1800000000326e040741737f18000000002e1798da7429bba <|
  consChunk 288 0x80000000007025e19bdcd2b48000000004af803a7eec0aab80000000007dc293686e51b0 <|
  consChunk 288 0x80000000000000000955292d80000000004f4763639746988000000002d1b954a4e6fb45 <|
  0x800000000003cdc23646c45d800000000003cd47fc7356f3800000000000000000d60f5c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3925` pass. -/
theorem node3925_first : firstCheck 3925 node3925 = true := by
  cega

/-- The fields `13` to `24` of the node `3925` pass. -/
theorem node3925_second : fieldsCheck 13 12 3925 node3925 = true := by
  cega

/-- The stored value of the node `3926`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3926 : ℕ :=
  consChunk 288 0x7ffffffffffffe0cfc1f1c1a7ffffffffffffdde2870680480000000000002160e32972c <|
  consChunk 288 0x7ffffffffffffedeec83b3558000000000000154af6665e88000000000000196f269689f <|
  consChunk 288 0x80000000000000bc9fede64b7fffffffffffffb2fb749bab80000000000000e3d660fb16 <|
  consChunk 288 0x7fffffffffffffc292a215fa800000000000006b189e4ccf7fffffffffffff6ce542357e <|
  consChunk 288 0x80000000000000481eecef7280000000000000254b978b727fffffffffffffaed72537ed <|
  consChunk 288 0x800000000000001d0d7482ad7fffffffffffffc1a03f2e817ffffffffffffffc50c855ec <|
  consChunk 288 0x80000000000000094f2503e37fffffffffffffd3ca1a22d38000000000000029a7b76b80 <|
  consChunk 288 0x8000000000000024e8d1ed398000000000000005f3b13f8a800000000000002f5d384a03 <|
  consChunk 288 0x80000002259502e7d15b266b800000020c5f323b851df6647ffffffffffffffb0d1468e3 <|
  consChunk 288 0x80000000dc3c66a796339d4d80000001366f5dd81a9265df80000001ce158e22ad2068c4 <|
  consChunk 288 0x800000000bbfe6f0bfffc82b8000000065eab829a0b7959180000000a0eee8642e5c4610 <|
  consChunk 288 0x80000000188d38b3fc49572d800000002cf3ff877fd988df80000000479dfdf1313d806d <|
  consChunk 288 0x8000000002719b21566c94ec800000000ecfb386acd6aa1a8000000008667dd12450f04a <|
  consChunk 288 0x8000000007bca88564d53eb18000000000728635d49b8a93800000000b983fa41307d049 <|
  consChunk 288 0x8000000004cbea754b5549b980000000031adacbddc3889d8000000002daad93fa354252 <|
  consChunk 288 0x80000000006ea46ced455eb18000000004a3f48a79a1e9e680000000007b234449157855 <|
  consChunk 288 0x800000000000000009298b3580000000004eb57cce8496d68000000002cb909e234c7c0a <|
  0x800000000003c375e44d7189800000000003c2fcceff2b95800000000000000000d3c2f6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3926` pass. -/
theorem node3926_first : firstCheck 3926 node3926 = true := by
  cega

/-- The fields `13` to `24` of the node `3926` pass. -/
theorem node3926_second : fieldsCheck 13 12 3926 node3926 = true := by
  cega

/-- The stored value of the node `3927`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3927 : ℕ :=
  consChunk 288 0x7ffffffffffffe142a8ce2607ffffffffffffde637324a35800000000000020e130e85a8 <|
  consChunk 288 0x7ffffffffffffee2a095ef5b800000000000015020d3ab0f80000000000001914986cddf <|
  consChunk 288 0x80000000000000ba735c809b7fffffffffffffb3e6cdf31580000000000000e10faa9a31 <|
  consChunk 288 0x7fffffffffffffc32bd3cc358000000000000069fb40d8887fffffffffffff6e7e265813 <|
  consChunk 288 0x80000000000000475e6268538000000000000024997838c57fffffffffffffafa42352c7 <|
  consChunk 288 0x800000000000001ce3cf1f4a7fffffffffffffc26cc74dcb7ffffffffffffffc96be1a57 <|
  consChunk 288 0x80000000000000090b942f847fffffffffffffd43bea344e8000000000000028fdde9996 <|
  consChunk 288 0x8000000000000024792944938000000000000005c31eb4b1800000000000002eca0e4396 <|
  consChunk 288 0x800000021e1ba99782d5811a80000002051c6794f7121a967ffffffffffffffb306c14b2 <|
  consChunk 288 0x80000000d99f45d2b15d420280000001328de186037de12780000001c806b875cce8d562 <|
  consChunk 288 0x800000000ba09902299b0b848000000064d55ac33c8a6c04800000009f1f910a315b68fe <|
  consChunk 288 0x8000000018519181811a5423800000002c84d4bb5e70fd688000000046e513bbcb270b2b <|
  consChunk 288 0x8000000002653cb465c57e71800000000eac0f89aeec2096800000000852967c3c1c1b06 <|
  consChunk 288 0x8000000007a66a32b1abe13180000000006ef625357875a4800000000b7b64fc05124d22 <|
  consChunk 288 0x8000000004c088d4fde18f9580000000030ebb72a7902ee68000000002d3ab237c20b866 <|
  consChunk 288 0x80000000006d05c3ace6180f8000000004980b26d219d5d58000000000786fc55caa13d7 <|
  consChunk 288 0x800000000000000008fe1d0380000000004e0abde61b3e7e8000000002c51b0da8e61458 <|
  0x800000000003b922ece48f9b800000000003b8aafdd4483d800000000000000000d17622

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3927` pass. -/
theorem node3927_first : firstCheck 3927 node3927 = true := by
  cega

/-- The fields `13` to `24` of the node `3927` pass. -/
theorem node3927_second : fieldsCheck 13 12 3927 node3927 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
