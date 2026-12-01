/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0933
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7560` to `7567` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7560` to `7567`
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

* `node7560` to `node7567`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7560_first`, `_second` to `node7567_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7560`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7560 : ℕ :=
  consChunk 288 0x7ffffffffffffdd92e2f520e7ffffffffffffdce560f437580000000000001a8ea0389b8 <|
  consChunk 288 0x7fffffffffffff44e7ed235980000000000001095cabf446800000000000019bf1e72e43 <|
  consChunk 288 0x80000000000000aa74a18c9e7fffffffffffffbe01c0286180000000000000a9a9b97f62 <|
  consChunk 288 0x7fffffffffffffe40af24edd800000000000003ed88132657fffffffffffff86b994fec4 <|
  consChunk 288 0x800000000000003be19e1e7d80000000000000314a329d0d7fffffffffffffd5d7fcc3a7 <|
  consChunk 288 0x80000000000000280d81b9e67fffffffffffffc8bec023547ffffffffffffffaeae6fc43 <|
  consChunk 288 0x8000000000000007555d99b47fffffffffffffdeb3cc9999800000000000001a04acc5ae <|
  consChunk 288 0x800000000000001804145ee080000000000000158bd113f68000000000000018154c3023 <|
  consChunk 288 0x80000005718d15278f77e7e08000000623ea5bf1cf7ef50a7ffffffffffffff4ebae6f24 <|
  consChunk 288 0x80000000e8eef4e6247a847c80000001bed6c19c44703beb800000039de5721ff42ad3be <|
  consChunk 288 0x800000000ad9af2bd8810660800000005f17739e3d2a10388000000093a1bb09f0f8b730 <|
  consChunk 288 0x8000000011e089de952f04be8000000025db54bcff8050028000000045412b33ca975f72 <|
  consChunk 288 0x80000000071940c02427e937800000000a01f33655f13d8780000000050b786b884d8771 <|
  consChunk 288 0x800000000729ddf7cd85d64080000000004730bfc19537128000000009d3b79fb01fb904 <|
  consChunk 288 0x80000000030397b9246aa2a680000000021c51d1e1f0369c8000000001e0bc65537566c3 <|
  consChunk 288 0x8000000000515ac31552133a80000000035da624151f67208000000000419ed8a4830a9f <|
  consChunk 288 0x8000000000000000ef98418780000000002800ffe037f2658000000002644bd66963269d <|
  0x8000000000096c52a5ce9c2e8000000000096af97ea2cd298000000000000000065b58b0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7560` pass. -/
theorem node7560_first : firstCheck 7560 node7560 = true := by
  cega

/-- The fields `13` to `24` of the node `7560` pass. -/
theorem node7560_second : fieldsCheck 13 12 7560 node7560 = true := by
  cega

/-- The stored value of the node `7561`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7561 : ℕ :=
  consChunk 288 0x7ffffffffffffde8539e9ebe7ffffffffffffde021b36383800000000000019840ef965a <|
  consChunk 288 0x7fffffffffffff4a97facc5a8000000000000102975c71c38000000000000191c67cfcfe <|
  consChunk 288 0x80000000000000a60ca2228e7fffffffffffffbfea6ed9ca80000000000000a465a93d0e <|
  consChunk 288 0x7fffffffffffffe4e66f0572800000000000003d5a83b4767fffffffffffff89400abc16 <|
  consChunk 288 0x8000000000000039c8c5da8c80000000000000300bed0ee17fffffffffffffd79af03a1d <|
  consChunk 288 0x800000000000002749319a207fffffffffffffca1f8c4e837ffffffffffffffabe2b96b0 <|
  consChunk 288 0x8000000000000006ae6df2cc7fffffffffffffdefd910d33800000000000001946f66734 <|
  consChunk 288 0x8000000000000016fc152d458000000000000015187bfd7b800000000000001765e73dee <|
  consChunk 288 0x80000005752608b7de8f00b5800000062691294e433af0237ffffffffffffff4a9bebca8 <|
  consChunk 288 0x80000000ea4f540eaa87124980000001c140229db7a66e2f80000003a1732d41031c78c4 <|
  consChunk 288 0x800000000ae0d6ad36c2538c800000005f5193d37021c79f800000009440369ab63826e7 <|
  consChunk 288 0x8000000011ff9ad332b0691080000000261bf0d8eb30a73a800000004582b10ccfc7728f <|
  consChunk 288 0x8000000007219e57a7e4362b800000000a07cad9bc8b8fc48000000005131dc0ccb78dde <|
  consChunk 288 0x8000000007345858d65de05a8000000000487a633de3bef98000000009d5e5dc6a002010 <|
  consChunk 288 0x80000000030bc0622c7a815180000000021e17376c8727fa8000000001e2df47949abebb <|
  consChunk 288 0x80000000005127aa2aa362ed80000000035ffae3e4244c4e800000000040118cd9837252 <|
  consChunk 288 0x8000000000000000eb4af908800000000029177bac8562ce800000000264d2f2930ce6fb <|
  0x80000000000972dbf3a14fde8000000000097187b5c5d1ab8000000000000000064a6097

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7561` pass. -/
theorem node7561_first : firstCheck 7561 node7561 = true := by
  cega

/-- The fields `13` to `24` of the node `7561` pass. -/
theorem node7561_second : fieldsCheck 13 12 7561 node7561 = true := by
  cega

/-- The stored value of the node `7562`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7562 : ℕ :=
  consChunk 288 0x7ffffffffffffdf7557f0ed37ffffffffffffdf1b901c9418000000000000187d0c053de <|
  consChunk 288 0x7fffffffffffff503856d3f080000000000000fbde1c0fdf8000000000000187aca45653 <|
  consChunk 288 0x80000000000000a1abcf2fee7fffffffffffffc1ce478b7e800000000000009f30bf5277 <|
  consChunk 288 0x7fffffffffffffe5bdc4c8ec800000000000003be03ff7c37fffffffffffff8bc5c16da7 <|
  consChunk 288 0x8000000000000037b63f23d7800000000000002ed00515377fffffffffffffd954b9ec9a <|
  consChunk 288 0x800000000000002681749ebd7fffffffffffffcb8056d54c7ffffffffffffffa91cee0a0 <|
  consChunk 288 0x800000000000000609d87d337fffffffffffffdf4ae3bfb480000000000000188bf0be98 <|
  consChunk 288 0x8000000000000015f9f88bd18000000000000014a15fd8888000000000000016bbe9ffbf <|
  consChunk 288 0x8000000578b5f244da562bd480000006292bf08f4983df007ffffffffffffff46d844ad1 <|
  consChunk 288 0x80000000ebb05eac1d2e9c0080000001c3a8dd6388d3413e80000003a4fc851e2f3168e6 <|
  consChunk 288 0x800000000ae7e83d423b9d67800000005f8b68967dc0b6c58000000094df41005d43dfde <|
  consChunk 288 0x80000000121ee2f08dc1d15c80000000265c4a4b4980694d8000000045c32e5720576f9d <|
  consChunk 288 0x800000000729ef034c3c4a7c800000000a0ddd88710fd7ff80000000051ae0962da3f9c0 <|
  consChunk 288 0x80000000073eb4f0c4f59b7a800000000049ca2bdd2585848000000009d806d5e1b449be <|
  consChunk 288 0x800000000313e89c83bc54c580000000021feb3e56f373148000000001e4d2dad35169d1 <|
  consChunk 288 0x800000000050dda9b5642ccf80000000036268ceac2bf1d080000000003e859597dc3fa8 <|
  consChunk 288 0x8000000000000000e712772c80000000002a31bcba9cd7698000000002655b2c8aa17598 <|
  0x800000000009794bc02ef26780000000000977fc577fbffa800000000000000006398730

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7562` pass. -/
theorem node7562_first : firstCheck 7562 node7562 = true := by
  cega

/-- The fields `13` to `24` of the node `7562` pass. -/
theorem node7562_second : fieldsCheck 13 12 7562 node7562 = true := by
  cega

/-- The stored value of the node `7563`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7563 : ℕ :=
  consChunk 288 0x7ffffffffffffe06334fbe447ffffffffffffe031ba6191380000000000001779995b021 <|
  consChunk 288 0x7fffffffffffff55c8d7580680000000000000f531393c1a800000000000017da4d7fe2c <|
  consChunk 288 0x800000000000009d5280a56f7fffffffffffffc3ad315bb0800000000000009a0b334034 <|
  consChunk 288 0x7fffffffffffffe690fd50bc800000000000003a69b20ea17fffffffffffff8e4a8275f2 <|
  consChunk 288 0x8000000000000035aa42747e800000000000002d968035507fffffffffffffdb05581b4c <|
  consChunk 288 0x8000000000000025b68592777fffffffffffffcce0ea12d97ffffffffffffffa65ee8af7 <|
  consChunk 288 0x800000000000000567bf56127fffffffffffffdf9bcbc2cf8000000000000017d39898cd <|
  consChunk 288 0x8000000000000014fdd770f3800000000000001426af079880000000000000161722c9b7 <|
  consChunk 288 0x800000057c3ca84123daee82800000062bba9526b96c3aa27ffffffffffffff4370aff79 <|
  consChunk 288 0x80000000ed120cf1336f019780000001c610de3b9bb6275e80000003a881550faedc9cf4 <|
  consChunk 288 0x800000000aeee3dfea1126e3800000005fc4f2775445949280000000957ed80f62f2e597 <|
  consChunk 288 0x80000000123e609b4b4358a380000000269c5b76ca7f50b9800000004602a0111e673fe7 <|
  consChunk 288 0x8000000007323224c65d0cec800000000a142bb5a4daf088800000000522c0ac5ec168a4 <|
  consChunk 288 0x800000000748f3f216ebde3a80000000004b203a5597767e8000000009da1d33ec064cd6 <|
  consChunk 288 0x80000000031c0dfff6d48201800000000221ce21fc5b7a4e8000000001e6963c9d90ccf1 <|
  consChunk 288 0x8000000000507cd5b1112bf0800000000364ef4318fd742e80000000003cfbfd6d79004b <|
  consChunk 288 0x8000000000000000e2ee5e6b80000000002b4ec34e8207ac800000000265e524d7706325 <|
  0x8000000000097fa20ab256708000000000097e57634b40e780000000000000000628cc48

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7563` pass. -/
theorem node7563_first : firstCheck 7563 node7563 = true := by
  cega

/-- The fields `13` to `24` of the node `7563` pass. -/
theorem node7563_second : fieldsCheck 13 12 7563 node7563 = true := by
  cega

/-- The stored value of the node `7564`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7564 : ℕ :=
  consChunk 288 0x7ffffffffffffe14ecb855967ffffffffffffe144978241e80000000000001679b661e2d <|
  consChunk 288 0x7fffffffffffff5b496a015f80000000000000ee90e72b5c8000000000000173af71c320 <|
  consChunk 288 0x800000000000009900fe48257fffffffffffffc5871a226d8000000000000094f528f62c <|
  consChunk 288 0x7fffffffffffffe760278c438000000000000038f6cdbac17fffffffffffff90ce22c135 <|
  consChunk 288 0x8000000000000033a4ffc452800000000000002c5f605ac67fffffffffffffdcacd1900e <|
  consChunk 288 0x8000000000000024e89d6fed7fffffffffffffce411693ab7ffffffffffffffa3aa824a5 <|
  consChunk 288 0x8000000000000004c8420fa37fffffffffffffdff051f78480000000000000171de680ec <|
  consChunk 288 0x800000000000001407c2cca78000000000000013a89c4b918000000000000015775aaabf <|
  consChunk 288 0x800000057fba2459430badda800000062e3d1aeb956de7037ffffffffffffff4065c00cd <|
  consChunk 288 0x80000000ee74624befdc11e980000001c878238f24d8fbe480000003ac0196154e328085 <|
  consChunk 288 0x800000000af5ca548963ff12800000005ffe38152b37f67b80000000961f01c672051d57 <|
  consChunk 288 0x80000000125e1389b99f98f18000000026dc219fcbdc843280000000464108341f6fffa6 <|
  consChunk 288 0x80000000073a6730cfb07ccc800000000a1ab6a672dd7aab80000000052abe3004e468be <|
  consChunk 288 0x800000000753161c13d4a7f480000000004c7cb1957837448000000009dc2c71c34698a6 <|
  consChunk 288 0x8000000003242e702c34c747800000000223c02d3bcdbc588000000001e828f2f21cd7e0 <|
  consChunk 288 0x80000000005005460947fa3b8000000003678dd5337a3c8980000000003b75b52315f62b <|
  consChunk 288 0x8000000000000000dede52e880000000002c6d7ff4659833800000000266718d6fcc4d07 <|
  0x80000000000985deff35939b800000000009849905719e28800000000000000006182fac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7564` pass. -/
theorem node7564_first : firstCheck 7564 node7564 = true := by
  cega

/-- The fields `13` to `24` of the node `7564` pass. -/
theorem node7564_second : fieldsCheck 13 12 7564 node7564 = true := by
  cega

/-- The stored value of the node `7565`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7565 : ℕ :=
  consChunk 288 0x7ffffffffffffe23818f6f2d7ffffffffffffe25428231728000000000000157d5f8cbbb <|
  consChunk 288 0x7fffffffffffff60ba1987ad80000000000000e7fd382c268000000000000169cca49409 <|
  consChunk 288 0x8000000000000094b77acd1e7fffffffffffffc75bf83984800000000000008feeabce85 <|
  consChunk 288 0x7fffffffffffffe82b59e20c8000000000000037877ada0a7fffffffffffff93508723e1 <|
  consChunk 288 0x8000000000000031a69be670800000000000002b2aa43a4c7fffffffffffffde4b38a828 <|
  consChunk 288 0x800000000000002417f128307fffffffffffffcfa0b46abe7ffffffffffffffa1017a3b4 <|
  consChunk 288 0x80000000000000042b7ef67f7fffffffffffffe04882dae480000000000000166acf2673 <|
  consChunk 288 0x800000000000001317c35bb48000000000000013275beef88000000000000014dc54bffb <|
  consChunk 288 0x80000005832e7e4cc8020e3d8000000630b3a19f8679bb827ffffffffffffff3db7cb10d <|
  consChunk 288 0x80000000efd76b37e7850eb580000001cadebae555c5b44480000003af7d5a8741ce5178 <|
  consChunk 288 0x800000000afc9cf9c65226568000000060374520eabc43ff8000000096bfcaafd7cb9f96 <|
  consChunk 288 0x80000000127dfc7604de84b480000000271b9c7b9e840b2580000000467e6d0dbdbb6870 <|
  consChunk 288 0x8000000007428dae3fa52eab800000000a21803843f02e5e800000000532d99c364050ae <|
  consChunk 288 0x80000000075d1ca70844800c80000000004ddfb997600d5a8000000009de38b2497c8ec9 <|
  consChunk 288 0x80000000032c48151dee0d34800000000225c1b9933469508000000001e98ae7bffbc652 <|
  consChunk 288 0x80000000004f77147108ba6b80000000036a4446757c9b62800000000039f392eea53a42 <|
  consChunk 288 0x8000000000000000dae1fa6f80000000002d8cd3acc6aeea8000000002670124fc2d65c4 <|
  0x8000000000098c02bdb78e928000000000098ac15e300b7a80000000000000000607b12a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7565` pass. -/
theorem node7565_first : firstCheck 7565 node7565 = true := by
  cega

/-- The fields `13` to `24` of the node `7565` pass. -/
theorem node7565_second : fieldsCheck 13 12 7565 node7565 = true := by
  cega

/-- The stored value of the node `7566`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7566 : ℕ :=
  consChunk 288 0x7ffffffffffffe31f1d7189e7ffffffffffffe3606fca454800000000000014848e9eefb <|
  consChunk 288 0x7fffffffffffff661b0ce54980000000000000e1761f27f0800000000000015ffc7ee83c <|
  consChunk 288 0x80000000000000907613756c7fffffffffffffc92bca7a90800000000000008af7aeb817 <|
  consChunk 288 0x7fffffffffffffe8f2b2c3f380000000000000361b94a8207fffffffffffff95d1a5077a <|
  consChunk 288 0x800000000000002faf2ff4578000000000000029f84867b07fffffffffffffdfe0ac132c <|
  consChunk 288 0x800000000000002344b0809b7fffffffffffffd0ffa2e7d27ffffffffffffff9e6562cf3 <|
  consChunk 288 0x8000000000000003919445bb7fffffffffffffe0a46ee53f8000000000000015ba44952e <|
  consChunk 288 0x80000000000000122dda905d8000000000000012a324c3bd800000000000001445cee307 <|
  consChunk 288 0x800000058699e03b781e702b80000006331e5a5d82cfd2cd7ffffffffffffff3b66dd388 <|
  consChunk 288 0x80000000f13b390dac3b665680000001cd44ba8eaa02673f80000003b2f4c43859f89fd7 <|
  consChunk 288 0x800000000b035d8ecfcc6e6280000000607028419c86612980000000976142cfa2648d88 <|
  consChunk 288 0x80000000129e1c952de2fbb080000000275acd366c977e688000000046bad7ac9ee65967 <|
  consChunk 288 0x80000000074aa5313c84fbe9800000000a288a821a993bac80000000053b138b3d81df69 <|
  consChunk 288 0x800000000767091933cc6a4180000000004f4980c332b1128000000009e0466cc079959e <|
  consChunk 288 0x80000000033459421f804b83800000000227d32af87d9ea78000000001eabc53ee9993b2 <|
  consChunk 288 0x80000000004ed25f19f44e9e80000000036d1272267b1f1f800000000038765628446296 <|
  consChunk 288 0x8000000000000000d6f8fc6880000000002eab9132e01bc980000000026794acdc122dfc <|
  0x800000000009920d4023213a80000000000990d067aef524800000000000000005f75091

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7566` pass. -/
theorem node7566_first : firstCheck 7566 node7566 = true := by
  cega

/-- The fields `13` to `24` of the node `7566` pass. -/
theorem node7566_second : fieldsCheck 13 12 7566 node7566 = true := by
  cega

/-- The stored value of the node `7567`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7567 : ℕ :=
  consChunk 288 0x7ffffffffffffe403db014cc7ffffffffffffe46973fd2de8000000000000138f3b85aec <|
  consChunk 288 0x7fffffffffffff6b6c804fce80000000000000dafb7817ca80000000000001563ef50e48 <|
  consChunk 288 0x800000000000008c3cd4517a7fffffffffffffcaf6966caa800000000000008610119b6c <|
  consChunk 288 0x7fffffffffffffe9b6576e008000000000000034b2ec0bdc7fffffffffffff98517f317d <|
  consChunk 288 0x800000000000002dbecaef9e8000000000000028c848e2947fffffffffffffe16d550fc1 <|
  consChunk 288 0x80000000000000226f0649357fffffffffffffd25dc6bc7e7ffffffffffffff9bd796094 <|
  consChunk 288 0x8000000000000002faa100ea7fffffffffffffe10429620980000000000000150c37fb58 <|
  consChunk 288 0x80000000000000114a04634e80000000000000121c30b1f98000000000000013b3839747 <|
  consChunk 288 0x8000000589fc76eea686fc3580000006357d793c0a227cb97ffffffffffffff3972b0f99 <|
  consChunk 288 0x80000000f29fdcb5e98a36dc80000001cfaa3954c9e00cce80000003b667f72a52efa819 <|
  consChunk 288 0x800000000b0a0ddf9c6f38b38000000060a8f050c4ba642580000000980379c924d830cf <|
  consChunk 288 0x8000000012be74efd07d0402800000002799b524b7d49ea58000000046f651b792efdc41 <|
  consChunk 288 0x800000000752ad538a7b87d3800000000a2fd765f69ebd0c8000000005436c7fe43db36d <|
  consChunk 288 0x800000000770dd0dafe0e9eb800000000050ba3b971644618000000009e25a045dbec526 <|
  consChunk 288 0x80000000033c6050c1382a93800000000229f4e94b2d3b298000000001ebbd9e804a272f <|
  consChunk 288 0x80000000004e174fbe3d6cb680000000036ff8320c0b2ecf800000000036feae574fb28a <|
  consChunk 288 0x8000000000000000d32301cd80000000002fc87f9ff3cc308000000002682cdc2da4c7bc <|
  0x80000000000997fe8613be3b80000000000996c621c6bcf1800000000000000005e70dae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7567` pass. -/
theorem node7567_first : firstCheck 7567 node7567 = true := by
  cega

/-- The fields `13` to `24` of the node `7567` pass. -/
theorem node7567_second : fieldsCheck 13 12 7567 node7567 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
