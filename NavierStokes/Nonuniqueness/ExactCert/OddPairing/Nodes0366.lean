/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0354
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2928` to `2935` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2928` to `2935`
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

* `node2928` to `node2935`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2928_first`, `_second` to `node2935_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2928`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2928 : ℕ :=
  consChunk 288 0x7fffffffffffff9d229ae9b67ffffffffffff9d6f52a45257ffffffffffffec9f0e45db9 <|
  consChunk 288 0x7ffffffffffffe02a4fb6ae0800000000000001142449e238000000000000346d08b4c48 <|
  consChunk 288 0x80000000000000c1bc69bf9c7ffffffffffffe7c0bf95ab67fffffffffffffe64f41c33e <|
  consChunk 288 0x7ffffffffffffe98443643c27fffffffffffffda75ccdd2b7fffffffffffff7bfdf08314 <|
  consChunk 288 0x800000000000001b8c93d249800000000000007442047fc6800000000000002afbb5bbfc <|
  consChunk 288 0x7fffffffffffffd4d9d994cb7fffffffffffff87757d38ad8000000000000092429c9174 <|
  consChunk 288 0x7fffffffffffff93acdf88e48000000000000002ca65ff15800000000000005020cbd530 <|
  consChunk 288 0x7fffffffffffffff4d3b078a8000000000000068fb7064ca8000000000000049bac13a7b <|
  consChunk 288 0x80000000188c607a955cb7c1800000000bce3ec920d780018000000000000036bb30f4e3 <|
  consChunk 288 0x80000000030311863d3c8ff280000000043b163f5409e52380000000083bdbb780cc9e5d <|
  consChunk 288 0x800000000030eb9e38b38b8c80000000011af1bb363932958000000001b18197a78c8f9d <|
  consChunk 288 0x80000000003d2d29ca56ccea80000000006b08099ecce1be8000000000a205360610e87b <|
  consChunk 288 0x80000000000e8f586fba18fd80000000002f361907e79faa800000000010c925e552f1a3 <|
  consChunk 288 0x8000000000148a78bfab6a7580000000000559bf5df7a9828000000000152314b73a9726 <|
  consChunk 288 0x800000000006eb578303f1458000000000076560fd2dde89800000000007e3fdbfd21958 <|
  consChunk 288 0x800000000002cba0861d9e7880000000000c18b69297a830800000000004507afb115d1f <|
  consChunk 288 0x80000000000000f6c3662967800000000002f219f44ac5cc800000000003cf0819bc1b9e <|
  0x800000000001e137e56dab42800000000001bfbe313eae9b80000000000000009cc0037a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2928` pass. -/
theorem node2928_first : firstCheck 2928 node2928 = true := by
  cega

/-- The fields `13` to `24` of the node `2928` pass. -/
theorem node2928_second : fieldsCheck 13 12 2928 node2928 = true := by
  cega

/-- The stored value of the node `2929`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2929 : ℕ :=
  consChunk 288 0x7fffffffffffffc3c69c007c7ffffffffffff9f996cc85ca7ffffffffffffe9f6ded89c5 <|
  consChunk 288 0x7ffffffffffffe0b01050df87ffffffffffffff9acbb9caf800000000000033c5dc36ad9 <|
  consChunk 288 0x80000000000000b918a8b0267ffffffffffffe7a35ba76ea7fffffffffffffd8d6225587 <|
  consChunk 288 0x7ffffffffffffe91a2c5729a7fffffffffffffcff69183ba7fffffffffffff80082bed6e <|
  consChunk 288 0x8000000000000014fc16da858000000000000073f02f7dbc800000000000002f5b580421 <|
  consChunk 288 0x7fffffffffffffd3b6fcaf4d7fffffffffffff877d55094e8000000000000097083eaf33 <|
  consChunk 288 0x7fffffffffffff8e98dcafe780000000000000080945ec4b800000000000005074d51bda <|
  consChunk 288 0x7ffffffffffffffbff219abb800000000000006bd5b2a365800000000000004a18c008e0 <|
  consChunk 288 0x80000000190db25681792155800000000c039acbff88d3a48000000000000037f91125b7 <|
  consChunk 288 0x8000000003160016ce41d6e480000000044f751e351256b980000000086efca2404e55d0 <|
  consChunk 288 0x800000000031881d3905084f800000000121ec697f6b0f858000000001b9c39c1bd16ae8 <|
  consChunk 288 0x80000000003eafe31d5b507180000000006d77d621a4b4278000000000a5606882f4ff04 <|
  consChunk 288 0x80000000000ed52425efb6d98000000000306109ea65649280000000001108fca5ac8b1d <|
  consChunk 288 0x800000000014f6d4177f99ac80000000000584cd8855549c8000000000159d318e77d4fb <|
  consChunk 288 0x8000000000071ac52f1c2d0380000000000786bbff2ba233800000000008121659e4b9b2 <|
  consChunk 288 0x800000000002e2816a65ef3d80000000000c58b26723898a8000000000047f55e3cc5d2f <|
  consChunk 288 0x80000000000000fddf42060080000000000306a5b8d2d9ce800000000003e73e23c55d03 <|
  0x800000000001e494fd614ef9800000000001c64eae987f3480000000000000009f53b202

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2929` pass. -/
theorem node2929_first : firstCheck 2929 node2929 = true := by
  cega

/-- The fields `13` to `24` of the node `2929` pass. -/
theorem node2929_second : fieldsCheck 13 12 2929 node2929 = true := by
  cega

/-- The stored value of the node `2930`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2930 : ℕ :=
  consChunk 288 0x7fffffffffffffec998191f07ffffffffffffa1f379dc7357ffffffffffffe72b286ab84 <|
  consChunk 288 0x7ffffffffffffe1429bb944e7fffffffffffffe0c9f3c26f8000000000000330ca7fabc5 <|
  consChunk 288 0x80000000000000afd9d5590b7ffffffffffffe7889e597f37fffffffffffffcaa83d7c08 <|
  consChunk 288 0x7ffffffffffffe8ae761d6ab7fffffffffffffc4eb8b08977fffffffffffff845e593054 <|
  consChunk 288 0x800000000000000e09d429268000000000000073847750408000000000000033eab62c4e <|
  consChunk 288 0x7fffffffffffffd291c12d307fffffffffffff879bcb2cb6800000000000009bf3b3f973 <|
  consChunk 288 0x7fffffffffffff89529dc0a8800000000000000d926286ed8000000000000050c006661f <|
  consChunk 288 0x7ffffffffffffff8832ef4bc800000000000006ec0bb9cf8800000000000004a6f688777 <|
  consChunk 288 0x8000000019931431d5f24b3e800000000c3a97aaf89bf32980000000000000393be242d6 <|
  consChunk 288 0x800000000329956b8a6558af800000000464706cb279d9728000000008a3dcf1e4d49e74 <|
  consChunk 288 0x80000000003227ff416bcd2f8000000001292332e74b84ef8000000001c248070860485c <|
  consChunk 288 0x80000000004041eb65756c7d80000000006ffb6c1d633e778000000000a8d90bd79c992b <|
  consChunk 288 0x80000000000f1cd6ef3d38df8000000000319544489c58fc80000000001149912a4c7d56 <|
  consChunk 288 0x8000000000156633f146f071800000000005b133635cccc68000000000161ce332323bb0 <|
  consChunk 288 0x8000000000074cd8198f8cf0800000000007a8e421d4934580000000000841623103c6d1 <|
  consChunk 288 0x800000000002fa07dfa5623380000000000c9a501d158f2b800000000004b02ae4fdad54 <|
  consChunk 288 0x800000000000010538628c0a8000000000031baaa377b81b80000000000400a56aaafcff <|
  0x800000000001e7feae8435d5800000000001cd03cb267a4e8000000000000000a1f5b413

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2930` pass. -/
theorem node2930_first : firstCheck 2930 node2930 = true := by
  cega

/-- The fields `13` to `24` of the node `2930` pass. -/
theorem node2930_second : fieldsCheck 13 12 2930 node2930 = true := by
  cega

/-- The stored value of the node `2931`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2931 : ℕ :=
  consChunk 288 0x8000000000000017b6282fa27ffffffffffffa48010dc4a97ffffffffffffe43a3a2dbd0 <|
  consChunk 288 0x7ffffffffffffe1e2ac92fe97fffffffffffffc689ec5d6880000000000003240640506d <|
  consChunk 288 0x80000000000000a5f794d4e97ffffffffffffe770bca77a37fffffffffffffbbbcf99232 <|
  consChunk 288 0x7ffffffffffffe84126ba7be7fffffffffffffb94e0668de7fffffffffffff89049ccc36 <|
  consChunk 288 0x8000000000000006b0de7e4f8000000000000072fd3e41c38000000000000038abdece0d <|
  consChunk 288 0x7fffffffffffffd16a4257067fffffffffffff87d27da83480000000000000a105f1f1ad <|
  consChunk 288 0x7fffffffffffff83d87289928000000000000013695aba81800000000000005101b3865d <|
  consChunk 288 0x7ffffffffffffff4d744f2668000000000000071bcc8814b800000000000004abe102051 <|
  consChunk 288 0x800000001a1caf2ef2029dae800000000c73459d15d5fdec800000000000003a836cb1c5 <|
  consChunk 288 0x80000000033dd7b321d425f980000000047a0d87fb64ddca8000000008da8db5a232afae <|
  consChunk 288 0x800000000032cb5f5d9aa82e800000000130981a63d6fe788000000001cb11106f5ebf8e <|
  consChunk 288 0x800000000041e3d6549e3a1c8000000000729359e7897d6a8000000000ac701c7c222f99 <|
  consChunk 288 0x80000000000f6684af4515d9800000000032d3054b68aaa68000000000118ad82ee99684 <|
  consChunk 288 0x800000000015d8ac8003cde2800000000005defc284476be800000000016a266ea97ce41 <|
  consChunk 288 0x80000000000781b1ad151563800000000007cbe0a87c942d80000000000871e4413c72e5 <|
  consChunk 288 0x8000000000031237ab385aa480000000000cdd98da4ddbcb800000000004e30eabdea8ac <|
  consChunk 288 0x800000000000010cd12978df800000000003312a7b5134888000000000041b4d25fe44f0 <|
  0x800000000001eb753cc9c676800000000001d3de91dcde1d8000000000000000a4a66d85

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2931` pass. -/
theorem node2931_first : firstCheck 2931 node2931 = true := by
  cega

/-- The fields `13` to `24` of the node `2931` pass. -/
theorem node2931_second : fieldsCheck 13 12 2931 node2931 = true := by
  cega

/-- The stored value of the node `2932`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2932 : ℕ :=
  consChunk 288 0x8000000000000045394afab27ffffffffffffa741f3ec7937ffffffffffffe12245cdb27 <|
  consChunk 288 0x7ffffffffffffe2910efb77c7fffffffffffffaadb609dd38000000000000315ff1f5250 <|
  consChunk 288 0x800000000000009b68b5fbd37ffffffffffffe75bf1722f37fffffffffffffac0aeb22a5 <|
  consChunk 288 0x7ffffffffffffe7d248209587fffffffffffffad16b092f57fffffffffffff8dffa8a920 <|
  consChunk 288 0x7ffffffffffffffeebd35179800000000000007258d42e29800000000000003da133da17 <|
  consChunk 288 0x7fffffffffffffd04075f12d7fffffffffffff882341510c80000000000000a63fd970b8 <|
  consChunk 288 0x7fffffffffffff7e28b2139d8000000000000019921d668e8000000000000051392b129d <|
  consChunk 288 0x7ffffffffffffff0f92722168000000000000074ca2bab8a800000000000004b03eadffa <|
  consChunk 288 0x800000001aaaacab1fa10bb3800000000cadb4fb06b230dc800000000000003bcf5fd7b9 <|
  consChunk 288 0x800000000352ccede692b326800000000490516493d536fa8000000009131fdf4b5c9204 <|
  consChunk 288 0x8000000000337251e319ce288000000001384cf9b75caebb8000000001d420b05b9396ad <|
  consChunk 288 0x800000000043962d8be4491e8000000000754011bc8407bb8000000000b026762cb187a0 <|
  consChunk 288 0x80000000000fb242af49592f8000000000341a7de2e577da800000000011ccbfa8eee100 <|
  consChunk 288 0x8000000000164e4dee113f068000000000060e33c4a1d7878000000000172df57f7029b9 <|
  consChunk 288 0x800000000007b9722dfd1b4a800000000007efb9677d6073800000000008a39c33b8b0b6 <|
  consChunk 288 0x8000000000032b150c2f292780000000000d22939531c6ec8000000000051816f85517f2 <|
  consChunk 288 0x8000000000000114ac1391f7800000000003472760fa573f8000000000043744b5e64f6f <|
  0x800000000001eef8df9ff8e1800000000001dadff4d34c388000000000000000a7664576

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2932` pass. -/
theorem node2932_first : firstCheck 2932 node2932 = true := by
  cega

/-- The fields `13` to `24` of the node `2932` pass. -/
theorem node2932_second : fieldsCheck 13 12 2932 node2932 = true := by
  cega

/-- The stored value of the node `2933`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2933 : ℕ :=
  consChunk 288 0x8000000000000075415848027ffffffffffffaa3c0dfe1a87ffffffffffffdde161f0478 <|
  consChunk 288 0x7ffffffffffffe34e9e086007fffffffffffff8dabefc71e8000000000000306a1fd4aef <|
  consChunk 288 0x800000000000009023535d317ffffffffffffe74a7ce33477fffffffffffff9b87fb33c7 <|
  consChunk 288 0x7ffffffffffffe761e734a967fffffffffffffa03dae255d7fffffffffffff93549b18a0 <|
  consChunk 288 0x7ffffffffffffff6b4ec7ac18000000000000071957462a78000000000000042cd52b6bb <|
  consChunk 288 0x7fffffffffffffcf143c4aa07fffffffffffff88901883a680000000000000aba23f7379 <|
  consChunk 288 0x7fffffffffffff7841b23b63800000000000002010dcda92800000000000005165b56972 <|
  consChunk 288 0x7fffffffffffffece67dcf308000000000000077e943c8c0800000000000004b4011d563 <|
  consChunk 288 0x800000001b3d373d845d2f17800000000ce9f6b47b259598800000000000003d1f588b9c <|
  consChunk 288 0x8000000003687b318b9c7ad78000000004a740ec13ecaf3e80000000094da4cf2674e978 <|
  consChunk 288 0x8000000000341ce91f95d2af80000000014043a33779f7768000000001dd78d262786be3 <|
  consChunk 288 0x800000000045597b0c1c28ee80000000007801fb53b2c5008000000000b3fced92452201 <|
  consChunk 288 0x80000000001000277c8cab688000000000356bda17f106528000000000120f31a47e7cbf <|
  consChunk 288 0x800000000016c726e7c171878000000000063ee68cda347c800000000017bfc7f76a1891 <|
  consChunk 288 0x800000000007f43a8e95d9358000000000081476ab13c7a2800000000008d6880d6b057b <|
  consChunk 288 0x80000000000344a48e607cfa80000000000d6946592b08768000000000054f5a7208aaf0 <|
  consChunk 288 0x800000000000011ccbb9fec98000000000035da3b8379b1f800000000004549c0a505f27 <|
  0x800000000001f289cc1011f2800000000001e208ea4c8cac8000000000000000aa35a66d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2933` pass. -/
theorem node2933_first : firstCheck 2933 node2933 = true := by
  cega

/-- The fields `13` to `24` of the node `2933` pass. -/
theorem node2933_second : fieldsCheck 13 12 2933 node2933 = true := by
  cega

/-- The stored value of the node `2934`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2934 : ℕ :=
  consChunk 288 0x80000000000000a7ee2e34dc7ffffffffffffad716ef556e7ffffffffffffda758e1ef3e <|
  consChunk 288 0x7ffffffffffffe41c4016f9f7fffffffffffff6ee85a0e2b80000000000002f5dac3773b <|
  consChunk 288 0x80000000000000841d0580cf7ffffffffffffe73ca35d14e7fffffffffffff8a299e42d6 <|
  consChunk 288 0x7ffffffffffffe6f01269c617fffffffffffff92babfbe4b7fffffffffffff9908d0476d <|
  consChunk 288 0x7fffffffffffffee061aab5a8000000000000070b142b7a9800000000000004832f2ea26 <|
  consChunk 288 0x7fffffffffffffcde5768eb37fffffffffffff891b250c6280000000000000b12df99da3 <|
  consChunk 288 0x7fffffffffffff7221bc22b38000000000000026e9fcb69080000000000000518692bce6 <|
  consChunk 288 0x7fffffffffffffe89cd9bd19800000000000007b1a6f323e800000000000004b718d13fc <|
  consChunk 288 0x800000001bd47bf4aaf48acc800000000d281cd9a7b35a49800000000000003e72ea2594 <|
  consChunk 288 0x80000000037ee8fc4f90a35f8000000004bee170cee92bc980000000098a2efccb26e6c0 <|
  consChunk 288 0x800000000034cb3b19c81ff98000000001487e0bffe6da598000000001e71b94a3ae9d74 <|
  consChunk 288 0x8000000000472e55abebcfa480000000007ad989f9b2e7988000000000b7f46f7dd819aa <|
  consChunk 288 0x800000000010504ab9907e23800000000036c74a4bc956048000000000125217ee1d29fc <|
  consChunk 288 0x8000000000174347ca8818ce8000000000067120e6e60626800000000018581d435b0c2a <|
  consChunk 288 0x800000000008322e9f3ed6b58000000000083a21162049aa8000000000090aa64fc064ed <|
  consChunk 288 0x8000000000035eeacbc27afc80000000000db1b7de9321d480000000000588f075d7c1c0 <|
  consChunk 288 0x800000000000012532d3b5f080000000000374a1ffa71d9680000000000473641df8a3e5 <|
  0x800000000001f62842a9e0cd800000000001e95a7f4951318000000000000000ad14fe7a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2934` pass. -/
theorem node2934_first : firstCheck 2934 node2934 = true := by
  cega

/-- The fields `13` to `24` of the node `2934` pass. -/
theorem node2934_second : fieldsCheck 13 12 2934 node2934 = true := by
  cega

/-- The stored value of the node `2935`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2935 : ℕ :=
  consChunk 288 0x80000000000000dd60d072907ffffffffffffb0e5477d9337ffffffffffffd6dcb718417 <|
  consChunk 288 0x7ffffffffffffe4fae2ce7b77fffffffffffff4e7cc390a380000000000002e394aa8d84 <|
  consChunk 288 0x80000000000000774b19bda77ffffffffffffe732ac39e2d7fffffffffffff77e50f71ed <|
  consChunk 288 0x7ffffffffffffe67cd84453b7fffffffffffff84856a7b017fffffffffffff9f21b06c19 <|
  consChunk 288 0x7fffffffffffffe4d9228b73800000000000006faa483b23800000000000004dd4c278f2 <|
  consChunk 288 0x7fffffffffffffccb41ebf047fffffffffffff89c69879ce80000000000000b6e3ebc821 <|
  consChunk 288 0x7fffffffffffff6bc6ffd9c3800000000000002e21fe6f7a80000000000000519af866b0 <|
  consChunk 288 0x7fffffffffffffe419b785ad800000000000007e5dfe00f5800000000000004b975f2360 <|
  consChunk 288 0x800000001c70ab9590d1622c800000000d683b1dfb93d693800000000000003fc9a8129a <|
  consChunk 288 0x8000000003961d86a8656fb08000000004d7391f82dde3278000000009c8d29b2ef1de62 <|
  consChunk 288 0x8000000000357d6730c36fec800000000150fe75d57e27518000000001f10b8524602782 <|
  consChunk 288 0x800000000049156cfa89b0bc80000000007dc7528e1bc9798000000000bc0e1f2c418cf5 <|
  consChunk 288 0x800000000010a2c4ef76e60c8000000000382d0c73d17b26800000000012955fbf0ef67c <|
  consChunk 288 0x800000000017c2c5cd677f42800000000006a4ef007a77f0800000000018f73fa8678ab8 <|
  consChunk 288 0x8000000000087377283211bd80000000000860c180f4da6c8000000000093ff817523903 <|
  consChunk 288 0x80000000000379ec28d6e2ff80000000000dfbf11fac9aa0800000000005c4f0e82299df <|
  consChunk 288 0x800000000000012de436feb88000000000038c249e31a34380000000000493af6dad7b4d <|
  0x800000000001f9d47e73dcf2800000000001f0d5bffd73e88000000000000000b004bf5d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2935` pass. -/
theorem node2935_first : firstCheck 2935 node2935 = true := by
  cega

/-- The fields `13` to `24` of the node `2935` pass. -/
theorem node2935_second : fieldsCheck 13 12 2935 node2935 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
