/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0406
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3344` to `3351` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3344` to `3351`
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

* `node3344` to `node3351`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3344_first`, `_second` to `node3351_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3344`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3344 : ℕ :=
  consChunk 288 0x800000000000073b1f68885880000000000014db0e27636a7fffffffffffecbe24f3c644 <|
  consChunk 288 0x80000000000004be6f66b9f87ffffffffffffa71f03dd3b07ffffffffffffde39b3c0686 <|
  consChunk 288 0x7ffffffffffffded50e1bf1c80000000000000fa244003297fffffffffffff23bff61a24 <|
  consChunk 288 0x7fffffffffffffdead87a29f7fffffffffffff26ab2cef8980000000000002a41af82af6 <|
  consChunk 288 0x7ffffffffffffea63e20d8cf7fffffffffffff848aaee4bc800000000000008acf199828 <|
  consChunk 288 0x7fffffffffffffcc2cbef501800000000000011f10d232b87fffffffffffffeca13d9ef1 <|
  consChunk 288 0x7fffffffffffffdeccbb862c7fffffffffffffdbc3c6fec37fffffffffffffbe190e2ae0 <|
  consChunk 288 0x7fffffffffffff522c3610ef800000000000001659a7c1df7fffffffffffff45bfeff9d6 <|
  consChunk 288 0x80000002d744ce056f4dbc2b800000035e5f89b8492c74b27ffffffffffffff24c4a81ef <|
  consChunk 288 0x800000004ec2418c420044c08000000071dd7c7d6c41b570800000011b2d4bec5ac0f182 <|
  consChunk 288 0x8000000002f95979821e6ccb800000001e7d309f761ed6be800000003ec3196a4383a00e <|
  consChunk 288 0x8000000006ece8fe65cdb449800000000df1faee45e966238000000011b12acf659536d1 <|
  consChunk 288 0x800000000241c55a62c6bbec800000000344f25e0c976d148000000001a18cb14b609c54 <|
  consChunk 288 0x80000000029828b8870f5bf58000000000289d83b1288ce98000000002bcbf957fe8af26 <|
  consChunk 288 0x8000000000f668da6a85d15f8000000001a61fb30871450c80000000008f986f9fc694cc <|
  consChunk 288 0x800000000013f2f52f3fb1118000000000e7c79c60628b2b80000000001ce21717eba61c <|
  consChunk 288 0x800000000000002c0939dd3b800000000006cf1da2fe71f48000000000d848eda253826a <|
  0x80000000000aa5eaa5db2cf780000000000abeb6e8ad4e0880000000000000003686ba5d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3344` pass. -/
theorem node3344_first : firstCheck 3344 node3344 = true := by
  cega

/-- The fields `13` to `24` of the node `3344` pass. -/
theorem node3344_second : fieldsCheck 13 12 3344 node3344 = true := by
  cega

/-- The stored value of the node `3345`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3345 : ℕ :=
  consChunk 288 0x8000000000000741e65b178480000000000014bcf2a37e797fffffffffffeccefe6bc571 <|
  consChunk 288 0x80000000000004c0e6ea1fae7ffffffffffffa7d6a9be1127ffffffffffffddecd4e06cd <|
  consChunk 288 0x7ffffffffffffdf5e8aa56bb80000000000000f858ef782c7fffffffffffff1c90c0deb0 <|
  consChunk 288 0x7fffffffffffffe05f99bba07fffffffffffff2014d9a35b80000000000002a3e07b21ed <|
  consChunk 288 0x7ffffffffffffeababcca1077fffffffffffff83c3b271dc80000000000000866079d6bc <|
  consChunk 288 0x7fffffffffffffc6f0d3ea908000000000000121b36644ce7fffffffffffffebbbcffaf6 <|
  consChunk 288 0x7fffffffffffffdcc40ebd587fffffffffffffdcaf28223f7fffffffffffffbd1965ee19 <|
  consChunk 288 0x7fffffffffffff4ec29573fb8000000000000014ac2e7cf87fffffffffffff4bae3bedbf <|
  consChunk 288 0x80000002da2343ded424924a8000000362a2a8b2cc16ce837fffffffffffffefe717312c <|
  consChunk 288 0x800000004f27d7d56defe3268000000072c4451a501b1d2b800000011d9292c8aa5b7e47 <|
  consChunk 288 0x8000000002fe815a95d183bb800000001ec3392033c388a8800000003f3cc30d0d155198 <|
  consChunk 288 0x8000000006ffac773fdece9f800000000e05d69dba5badf58000000011c91acef627bc33 <|
  consChunk 288 0x800000000246ccc67d1d9623800000000349601ddf26f3988000000001a5ea7d72539ade <|
  consChunk 288 0x80000000029c97a6a550b6598000000000289a725da746068000000002bdbc307f58968b <|
  consChunk 288 0x8000000000fa378ef844c8968000000001a7fd66e1a9b293800000000090ab72d61be88a <|
  consChunk 288 0x80000000001381e04dc3d2388000000000e80fab8f4a4b4380000000001d9773f1a5ec56 <|
  consChunk 288 0x800000000000002b1149dfee800000000006d24ebbe3030b8000000000d95582d6548e73 <|
  0x80000000000aab2c97b5ff1c80000000000ac3c04e30a565800000000000000035fa8a8e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3345` pass. -/
theorem node3345_first : firstCheck 3345 node3345 = true := by
  cega

/-- The fields `13` to `24` of the node `3345` pass. -/
theorem node3345_second : fieldsCheck 13 12 3345 node3345 = true := by
  cega

/-- The stored value of the node `3346`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3346 : ℕ :=
  consChunk 288 0x80000000000007488e218a6c800000000000149ee62c993b7fffffffffffecdfdd02a966 <|
  consChunk 288 0x80000000000004c32a20af5a7ffffffffffffa88cf9c5f127ffffffffffffdd9ee53a7b9 <|
  consChunk 288 0x7ffffffffffffdfe5a013a8d80000000000000f69f69952b7fffffffffffff1551bb6646 <|
  consChunk 288 0x7fffffffffffffe234aa1f2f7fffffffffffff1984d086e680000000000002a3668a2e43 <|
  consChunk 288 0x7ffffffffffffeb1343965887fffffffffffff82fbb4c8c18000000000000082238af839 <|
  consChunk 288 0x7fffffffffffffc1ca0832db80000000000001242a42d4e77fffffffffffffeaf795797b <|
  consChunk 288 0x7fffffffffffffdacf1706d77fffffffffffffdddd08d7487fffffffffffffbc1837333a <|
  consChunk 288 0x7fffffffffffff4b94d4d4888000000000000012e04e17b87fffffffffffff519ab5b07a <|
  consChunk 288 0x80000002dd0e8e95bb1955818000000366ec5993f276eea97fffffffffffffed9f6ff0e3 <|
  consChunk 288 0x800000004f8f1638d393241e8000000073ae135a3ce31f3e800000011fff297372576850 <|
  consChunk 288 0x800000000303d0ffbd959718800000001f0a2c307c9e300e800000003fb7598f815d9d59 <|
  consChunk 288 0x800000000712aa7b6213c3df800000000e199133786bca638000000011e1bbe5ab45b309 <|
  consChunk 288 0x80000000024be1a4bd874e9c80000000034e14cb9c8ad90d8000000001aa4f8362818d84 <|
  consChunk 288 0x8000000002a0f90dcc5746cc80000000002891176913ec828000000002beb2e9500cc4d6 <|
  consChunk 288 0x8000000000fe12c80aaf91298000000001a9dbf12a2db8f2800000000091d0f04fd61e3b <|
  consChunk 288 0x8000000000130c3b163e39ed8000000000e870f55867280080000000001e54ac43c168ea <|
  consChunk 288 0x800000000000002a1f742a40800000000006df57ac9de7678000000000da4fbce057c43b <|
  0x80000000000ab06b2bd88d6680000000000ac8c6ac2d842b8000000000000000356ef0fd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3346` pass. -/
theorem node3346_first : firstCheck 3346 node3346 = true := by
  cega

/-- The fields `13` to `24` of the node `3346` pass. -/
theorem node3346_second : fieldsCheck 13 12 3346 node3346 = true := by
  cega

/-- The stored value of the node `3347`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3347 : ℕ :=
  consChunk 288 0x800000000000074f1976e8b78000000000001480ef3f24f87fffffffffffecf0bd1e12c9 <|
  consChunk 288 0x80000000000004c53b4cfe8b7ffffffffffffa941c6fcb727ffffffffffffdd4fd13fc45 <|
  consChunk 288 0x7ffffffffffffe06a2bf53e080000000000000f4f816e92e7fffffffffffff0e03326328 <|
  consChunk 288 0x7fffffffffffffe42bda53b47fffffffffffff12fc48e44480000000000002a2af71833b <|
  consChunk 288 0x7ffffffffffffeb6d47c1e357fffffffffffff8232e1d20b800000000000007e19a36d79 <|
  consChunk 288 0x7fffffffffffffbcba3c62968000000000000126758c0f7f7fffffffffffffea53dc1f5d <|
  consChunk 288 0x7fffffffffffffd8ef127fb77fffffffffffffdf4bf83fbe7fffffffffffffbb15a2ba62 <|
  consChunk 288 0x7fffffffffffff48a38d6a468000000000000010f7ed54bb7fffffffffffff57821c9446 <|
  consChunk 288 0x80000002e006a49ebadeb7df800000036b3c96646e04374d7fffffffffffffeb768df2a1 <|
  consChunk 288 0x800000004ff7fe673ae9918f80000000749aea12d71b6ce38000000122730f410dd269d4 <|
  consChunk 288 0x800000000309486ab2c2ae4e800000001f520c7753a267d5800000004032daf83c1870d6 <|
  consChunk 288 0x800000000725e3604819b45f800000000e2d2a11d37f0da88000000011fb0f9c48bd47d9 <|
  consChunk 288 0x80000000025103cd148956a08000000003530ff801adf6c38000000001aebc45da55a662 <|
  consChunk 288 0x8000000002a54be08bd9f4ed8000000000288140e14894a58000000002bfa60849a7b216 <|
  consChunk 288 0x800000000101fa6370d0d44d8000000001abbb2b8b56030a80000000009308cd6ee74062 <|
  consChunk 288 0x800000000012928a0a7b668b8000000000e8ecfe4fd3e48680000000001f193eddfb2747 <|
  consChunk 288 0x8000000000000029338d9feb800000000006f5a3922702f78000000000db365790fa3e46 <|
  0x80000000000ab5a6980f8cb180000000000acdca39d099fb800000000000000034e3f43b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3347` pass. -/
theorem node3347_first : firstCheck 3347 node3347 = true := by
  cega

/-- The fields `13` to `24` of the node `3347` pass. -/
theorem node3347_second : fieldsCheck 13 12 3347 node3347 = true := by
  cega

/-- The stored value of the node `3348`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3348 : ℕ :=
  consChunk 288 0x80000000000007558b3d8a56800000000000146314437eb07fffffffffffed019b1087a3 <|
  consChunk 288 0x80000000000004c71cdcf61b7ffffffffffffa9f4e312ba67ffffffffffffdcff829bd9f <|
  consChunk 288 0x7ffffffffffffe0ec0aec94e80000000000000f36366fed07fffffffffffff06a546999d <|
  consChunk 288 0x7fffffffffffffe64457f89c7fffffffffffff0c7c53264380000000000002a1bda7f884 <|
  consChunk 288 0x7ffffffffffffebc8997d4947fffffffffffff8169668b01800000000000007a4415eef6 <|
  consChunk 288 0x7fffffffffffffb7c32957e1800000000000012895823c237fffffffffffffe9cfdb6511 <|
  consChunk 288 0x7fffffffffffffd725323cce7fffffffffffffe0fa786e7e7fffffffffffffba11c8eabf <|
  consChunk 288 0x7fffffffffffff45ef2a6904800000000000000ef509aefd7fffffffffffff5d613cb3a1 <|
  consChunk 288 0x80000002e30b81c0015daf8a800000036f935e51fa70b9d77fffffffffffffe96d84ba67 <|
  consChunk 288 0x8000000050629390664e352e80000000758acdd83ffe515a8000000124ee46d860e61c27 <|
  consChunk 288 0x80000000030ee7b3ff3f72f8800000001f9add4573ce43318000000040af46b46ef74004 <|
  consChunk 288 0x80000000073957a0dd54ee99800000000e40a13fa1b5d6da80000000121517ebaff87d5c <|
  consChunk 288 0x8000000002563316479a0a468000000003585149c83633278000000001b3315d95096119 <|
  consChunk 288 0x8000000002a98f27c8747c468000000000286ac84364dbda8000000002c097fc4de36bf7 <|
  consChunk 288 0x800000000105ee65d0b0dd318000000001ad9af171b8969880000000009452da8148742b <|
  consChunk 288 0x800000000012155eacf1a8a18000000000e985385147c81c80000000001fe49dc56f8d69 <|
  consChunk 288 0x80000000000000284d6c740b8000000000071491605035788000000000dc08210747a17e <|
  0x80000000000abadf1ade4f7d80000000000ad2cb36e43b01800000000000000034599a84

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3348` pass. -/
theorem node3348_first : firstCheck 3348 node3348 = true := by
  cega

/-- The fields `13` to `24` of the node `3348` pass. -/
theorem node3348_second : fieldsCheck 13 12 3348 node3348 = true := by
  cega

/-- The stored value of the node `3349`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3349 : ℕ :=
  consChunk 288 0x800000000000075be638550b80000000000014455b4892e87fffffffffffed12735d2c9f <|
  consChunk 288 0x80000000000004c8d1313a3a7ffffffffffffaaa62208eca7ffffffffffffdcade433977 <|
  consChunk 288 0x7ffffffffffffe16b1b90e0080000000000000f1e1bedcae7ffffffffffffeff381e9e97 <|
  consChunk 288 0x7fffffffffffffe87d483ae07fffffffffffff0605f9475e80000000000002a093a47b39 <|
  consChunk 288 0x7ffffffffffffec25096d8df7fffffffffffff809f7008f68000000000000076a4154bf7 <|
  consChunk 288 0x7fffffffffffffb2e6722a89800000000000012a8a7412267fffffffffffffe96ac00fac <|
  consChunk 288 0x7fffffffffffffd5729069e57fffffffffffffe2e6ef908b7fffffffffffffb90cc92e4e <|
  consChunk 288 0x7fffffffffffff4377ee26a0800000000000000cd9aba9837fffffffffffff6334f9269f <|
  consChunk 288 0x80000002e61d2142f1bcff6f8000000373f0afb922a8ed257fffffffffffffe78549bc3b <|
  consChunk 288 0x8000000050ced939624ee88f80000000767dc3ff9b55f365800000012770d3a1661bb2e8 <|
  consChunk 288 0x800000000314aef8af7a2a04800000001fe4a223899dfa7c80000000412c9c839397fe5d <|
  consChunk 288 0x80000000074d07aa7c69f412800000000e53f70847928c7c80000000122fd6dd5ce2ef68 <|
  consChunk 288 0x80000000025b6f56ac2419de80000000035dd867bac175a98000000001b7af7508955298 <|
  consChunk 288 0x8000000002adc1f56c66e3978000000000284d8f932fb34d8000000002c18b43a71a5f55 <|
  consChunk 288 0x800000000109eef5114acb468000000001af7b20797778f7800000000095aecc7a015397 <|
  consChunk 288 0x8000000000119554fd89bbe68000000000ea3afe2c8a9e96800000000020b6305fd3dd02 <|
  consChunk 288 0x80000000000000276ce81e3c8000000000073b756f61c3168000000000dcc3f920b14903 <|
  0x80000000000ac014ef3e63f880000000000ad7c9df90ed4e800000000000000033cfe9c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3349` pass. -/
theorem node3349_first : firstCheck 3349 node3349 = true := by
  cega

/-- The fields `13` to `24` of the node `3349` pass. -/
theorem node3349_second : fieldsCheck 13 12 3349 node3349 = true := by
  cega

/-- The stored value of the node `3350`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3350 : ℕ :=
  consChunk 288 0x80000000000007622cc6a24a8000000000001427c9c064187fffffffffffed2342f826a2 <|
  consChunk 288 0x80000000000004ca5a66cecb7ffffffffffffab555db5eef7ffffffffffffdc5ae601cf0 <|
  consChunk 288 0x7ffffffffffffe1e7412dd6b80000000000000f073680cc47ffffffffffffef7bc16b933 <|
  consChunk 288 0x7fffffffffffffead5b441d57ffffffffffffeff9a5dce1b800000000000029f33b518aa <|
  consChunk 288 0x7ffffffffffffec826a2f19a7fffffffffffff7fd52aa40880000000000000733a996a61 <|
  consChunk 288 0x7fffffffffffffae25b53fb6800000000000012c54b1947d7fffffffffffffe923b7693d <|
  consChunk 288 0x7fffffffffffffd3d82706e67fffffffffffffe50f99a50c7fffffffffffffb806c17072 <|
  consChunk 288 0x7fffffffffffff413df75975800000000000000aa7dbbe947fffffffffffff68fa55bcde <|
  consChunk 288 0x80000002e93b781298708db380000003785482527299fea77fffffffffffffe5bebbb7f0 <|
  consChunk 288 0x80000000513cd1fa40eff915800000007773d17413c618fd8000000129fab6fe56e72217 <|
  consChunk 288 0x80000000031a9e46b88490cb80000000202f5e4ecd75ca088000000041aadb4df3a47707 <|
  consChunk 288 0x800000000760f3a55110dbfe800000000e672b93d31c211280000000124b4e23bdd16fff <|
  consChunk 288 0x800000000260b864e02bb00a800000000363a4e086fe4ab18000000001bc37417a4580ec <|
  consChunk 288 0x8000000002b1e356768c84fc800000000028297ebbbb17458000000002c28253a56f63f3 <|
  consChunk 288 0x80000000010dfc510fd8efaf8000000001b15b98a8295bd58000000000971c3562e7929b <|
  consChunk 288 0x80000000001113114ced52e68000000000eb0f8f677f381b8000000000218d56150d2185 <|
  consChunk 288 0x800000000000002691d9500d800000000007699ae78d84e98000000000dd68d0955a8cdb <|
  0x80000000000ac54840bc84f280000000000adcc6607b42f280000000000000003346e799

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3350` pass. -/
theorem node3350_first : firstCheck 3350 node3350 = true := by
  cega

/-- The fields `13` to `24` of the node `3350` pass. -/
theorem node3350_second : fieldsCheck 13 12 3350 node3350 = true := by
  cega

/-- The stored value of the node `3351`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3351 : ℕ :=
  consChunk 288 0x800000000000076860b10030800000000000140a644d19ee7fffffffffffed34077613e4 <|
  consChunk 288 0x80000000000004cbba2e2c457ffffffffffffac02786a7187ffffffffffffdc068003852 <|
  consChunk 288 0x7ffffffffffffe26065ceeac80000000000000ef1883c4aa7ffffffffffffef031e4ecd8 <|
  consChunk 288 0x7fffffffffffffed4c7ac4b57ffffffffffffef93ad2dd1f800000000000029d9fdff553 <|
  consChunk 288 0x7ffffffffffffece0917be2b7fffffffffffff7f0ac16d458000000000000070084b2d9b <|
  consChunk 288 0x7fffffffffffffa98298e28b800000000000012df4821bd47fffffffffffffe8f9f7aef7 <|
  consChunk 288 0x7fffffffffffffd256c925c07fffffffffffffe7727e199a7fffffffffffffb6ffcddd0a <|
  consChunk 288 0x7fffffffffffff3f41457ae380000000000000086199d6877fffffffffffff6eae7e7da3 <|
  consChunk 288 0x80000002ec667018245d4a65800000037cbec2ce071fd6317fffffffffffffe41aa840ff <|
  consChunk 288 0x8000000051ac7e6b295439cd80000000786cf9a0cb3591b8800000012c8beded859720c0 <|
  consChunk 288 0x800000000320b58c7835aaf580000000207b14412234f59d80000000422a00284d7fff95 <|
  consChunk 288 0x8000000007751b4478777332800000000e7a3e8e537602098000000012677ec196611d9d <|
  consChunk 288 0x8000000002660e1855b08763800000000369b61600c391328000000001c0c97acf2d8992 <|
  consChunk 288 0x8000000002b5f247cae7fb7e800000000027fe81d57c1e4a8000000002c37f83eabd59b2 <|
  consChunk 288 0x80000000011216cbffec81aa8000000001b33c3c65ecdf4d8000000000989a7d6f623c91 <|
  consChunk 288 0x8000000000108f3e89ccacff8000000000ec040ccdae78388000000000226969003a55f8 <|
  consChunk 288 0x8000000000000025bc19ead28000000000079e4519180bcd8000000000ddf5a87da893e2 <|
  0x80000000000aca7922a4a8e980000000000ae1c0cdf0ccf7800000000000000032be9955

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3351` pass. -/
theorem node3351_first : firstCheck 3351 node3351 = true := by
  cega

/-- The fields `13` to `24` of the node `3351` pass. -/
theorem node3351_second : fieldsCheck 13 12 3351 node3351 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
