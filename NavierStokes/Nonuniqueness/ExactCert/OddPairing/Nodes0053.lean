/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0041
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `424` to `431` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `424` to `431`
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

* `node0424` to `node0431`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0424_first`, `_second` to `node0431_first`, `_second`: the two tests of a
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

/-- The stored value of the node `424`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0424 : ℕ :=
  consChunk 288 0x800000000000001b329d43bb7fffffffffffffe9564d9f7680000000000000412a28aa48 <|
  consChunk 288 0x7fffffffffffffec841bf2b77ffffffffffffffdd9663e717fffffffffffffe3a5e1f954 <|
  consChunk 288 0x7ffffffffffffffa2aff561e7ffffffffffffffd8ebb56db800000000000000e79b5d2ac <|
  consChunk 288 0x80000000000000013e2eb3897ffffffffffffff89b82b43b800000000000001059f49d14 <|
  consChunk 288 0x800000000000000af66db4b68000000000000003d29f566b7ffffffffffffff80e1274a7 <|
  consChunk 288 0x80000000000000039eb5897d8000000000000000c7ca77eb8000000000000007e1fbfc2d <|
  consChunk 288 0x80000000000000075dfb3a108000000000000007c50c36e97ffffffffffffffd3f141f6e <|
  consChunk 288 0x80000000000000022700dec9800000000000000736991dc67ffffffffffffffb9fce02a5 <|
  consChunk 288 0x8000000000baa2695ad81bad80000000047e6d4628351a3c80000000000000006a32408d <|
  consChunk 288 0x8000000000075b9d4845b40f8000000000bb8a7f29ca0c8d8000000000a9ab68f1df49ca <|
  consChunk 288 0x80000000000267efda538a0e80000000003a922ad2b0b8c180000000005e28d31481314b <|
  consChunk 288 0x8000000000101680a321f3a080000000003b4ae7b87b3b01800000000009a00435072180 <|
  consChunk 288 0x80000000000aa3005a75958380000000000efb0e8bb5de65800000000001633692d081a6 <|
  consChunk 288 0x800000000004794bc2c0190880000000000e31a6ce12388e800000000021e5e069819e46 <|
  consChunk 288 0x800000000010c4fbac40936a80000000000ac67797d2520e800000000005001a1b029dc5 <|
  consChunk 288 0x80000000000c2820b24c0c57800000000009f62484093ead80000000000e2762b0e5ff4d <|
  consChunk 288 0x800000000000000068288a638000000000019a34cdb51601800000000009a9ec6aaa2ce6 <|
  0x80000000000102ff494b02138000000000008176df9f34b58000000000000000078405ea

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `424` pass. -/
theorem node0424_first : firstCheck 424 node0424 = true := by
  cega

/-- The fields `13` to `24` of the node `424` pass. -/
theorem node0424_second : fieldsCheck 13 12 424 node0424 = true := by
  cega

/-- The stored value of the node `425`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0425 : ℕ :=
  consChunk 288 0x800000000000001bff8051187fffffffffffffe8fa1df2578000000000000042ae01682f <|
  consChunk 288 0x7fffffffffffffebf50355a27ffffffffffffffe1a7d471c7fffffffffffffe322681edf <|
  consChunk 288 0x7ffffffffffffff9b44c88387ffffffffffffffd9c85adb9800000000000000e8ffedb03 <|
  consChunk 288 0x80000000000000010b2203897ffffffffffffff8bf2e70228000000000000010b7b4e876 <|
  consChunk 288 0x800000000000000b1f0aeb958000000000000003d00d3ec27ffffffffffffff79cfff51f <|
  consChunk 288 0x8000000000000003534bd4848000000000000000faa495888000000000000007fdb1fb41 <|
  consChunk 288 0x80000000000000079921018b80000000000000082757c7b17ffffffffffffffd5038c42a <|
  consChunk 288 0x800000000000000267a7114c80000000000000071bc071587ffffffffffffffbb073a9f2 <|
  consChunk 288 0x8000000000b8012ddb24d8bc80000000047e7babede28acf8000000000000000c36c5144 <|
  consChunk 288 0x80000000000705995dd76e298000000000ba00c77a4eb0838000000000ac5c81d0dabe39 <|
  consChunk 288 0x8000000000024618675a2fac8000000000391113d91cfafc80000000005fbe0f0a19971e <|
  consChunk 288 0x80000000000f1c462169418580000000003b9f876f62dea980000000000a72e6ad13fe3c <|
  consChunk 288 0x80000000000a944711c97ec480000000000ff53079bc147680000000000150cf0212fe61 <|
  consChunk 288 0x8000000000049799b1c0280a80000000000dfc9804ccdefe800000000021b591f3901071 <|
  consChunk 288 0x800000000011a0b8b78f89d180000000000aa82807036fa9800000000004658320ef6b4c <|
  consChunk 288 0x80000000000b6d7ecf0cd824800000000009c49c8260cda080000000000e5197b74445ce <|
  consChunk 288 0x800000000000000069da3539800000000001a98d4ffe9a73800000000009f01b5d6a3d7f <|
  0x80000000000103309934c95680000000000081a2b46cdf29800000000000000007990697

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `425` pass. -/
theorem node0425_first : firstCheck 425 node0425 = true := by
  cega

/-- The fields `13` to `24` of the node `425` pass. -/
theorem node0425_second : fieldsCheck 13 12 425 node0425 = true := by
  cega

/-- The stored value of the node `426`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0426 : ℕ :=
  consChunk 288 0x800000000000001cd0c2f6ca7fffffffffffffe8a0a026148000000000000044335cd85d <|
  consChunk 288 0x7fffffffffffffeb6535a5a17ffffffffffffffe5e5f35af7fffffffffffffe29ec6f492 <|
  consChunk 288 0x7ffffffffffffff9399ae4e97ffffffffffffffdabf192f8800000000000000ea2a94807 <|
  consChunk 288 0x8000000000000000d5e6a4787ffffffffffffff8e6891eb9800000000000001114c03f8c <|
  consChunk 288 0x800000000000000b44935dda8000000000000003cd66ccd67ffffffffffffff72aafac11 <|
  consChunk 288 0x800000000000000303a5f13980000000000000013059b1d18000000000000008174b3ba5 <|
  consChunk 288 0x8000000000000007d2906a25800000000000000889e688eb7ffffffffffffffd62217645 <|
  consChunk 288 0x8000000000000002aa0f34358000000000000006fc809b277ffffffffffffffbc495fa56 <|
  consChunk 288 0x8000000000b561e3841f0dbc80000000047e8278863d7ef780000000000000011f0440c6 <|
  consChunk 288 0x800000000006bd20991f1f518000000000b86ff8cbd141688000000000af101eb71ecb9b <|
  consChunk 288 0x800000000002254503f422008000000000378b40ede7d63980000000006149d922c16163 <|
  consChunk 288 0x80000000000e2773d171e5c580000000003be39b2f06049580000000000b53d98d174bf9 <|
  consChunk 288 0x80000000000a85ff5c820fe2800000000010f2f76f89c5f5800000000001449c1b566238 <|
  consChunk 288 0x800000000004bad4d897b97380000000000dc38731e5f268800000000021762453941cb0 <|
  consChunk 288 0x80000000001279730515084e80000000000a897bb79041ab800000000003d8135fec6354 <|
  consChunk 288 0x80000000000ab2bd7d1480c480000000000991a2eb69019a80000000000e74cbebf6098f <|
  consChunk 288 0x80000000000000006b9500a8800000000001c4171515c4ee80000000000a3a284bc2647b <|
  0x800000000001036157e7b99f80000000000081cdf4571ac4800000000000000007ae2c97

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `426` pass. -/
theorem node0426_first : firstCheck 426 node0426 = true := by
  cega

/-- The fields `13` to `24` of the node `426` pass. -/
theorem node0426_second : fieldsCheck 13 12 426 node0426 = true := by
  cega

/-- The stored value of the node `427`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0427 : ℕ :=
  consChunk 288 0x800000000000001da5dc4b8c7fffffffffffffe8494953fd8000000000000045bac84b33 <|
  consChunk 288 0x7fffffffffffffead4653d367ffffffffffffffea57d3b697fffffffffffffe21b8385fd <|
  consChunk 288 0x7ffffffffffffff8bb3a81fb7ffffffffffffffdbce9602b800000000000000eb1ed351b <|
  consChunk 288 0x80000000000000009e6449e47ffffffffffffff911d3a4fe800000000000001170b522d1 <|
  consChunk 288 0x800000000000000b66fd16f88000000000000003cab7df9a7ffffffffffffff6b71ccff3 <|
  consChunk 288 0x8000000000000002afe2a82f800000000000000168d84afb80000000000000082ebe3c49 <|
  consChunk 288 0x80000000000000080a1bd2dd8000000000000008ec6756087ffffffffffffffd74d3e1a7 <|
  consChunk 288 0x8000000000000002ee263ec68000000000000006d8c5a23e7ffffffffffffffbdc65e7b6 <|
  consChunk 288 0x8000000000b2c34c983af1c780000000047e7e03a37d308380000000000000017cd796d3 <|
  consChunk 288 0x8000000000068233776af27f8000000000b6d9c1b80ffb298000000000b1c7efa05feeed <|
  consChunk 288 0x80000000000205806e63b050800000000036009af8d211ab800000000062cabba6579a6b <|
  consChunk 288 0x80000000000d38fd3f16ddd480000000003c1787ee6efc8d80000000000c42b194aacbb9 <|
  consChunk 288 0x80000000000a78277069ac05800000000011f3441acb8e4a8000000000013e9d61b01204 <|
  consChunk 288 0x800000000004e32cb613752d80000000000d86a5ec2ede02800000000021278f6f7f3e9c <|
  consChunk 288 0x8000000000134e123848adee80000000000a6a77c36bb2e2800000000003582f7bcabc23 <|
  consChunk 288 0x800000000009f8e9a03a88e98000000000095ddd6b3de4ab80000000000e90d0ca00369b <|
  consChunk 288 0x80000000000000006d59179f800000000001e962bf220aee80000000000a87c0a1b20e4a <|
  0x80000000000103914a62382580000000000081f8632a20ca800000000000000007c37bdd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `427` pass. -/
theorem node0427_first : firstCheck 427 node0427 = true := by
  cega

/-- The fields `13` to `24` of the node `427` pass. -/
theorem node0427_second : fieldsCheck 13 12 427 node0427 = true := by
  cega

/-- The stored value of the node `428`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0428 : ℕ :=
  consChunk 288 0x800000000000001e7e2813d07fffffffffffffe7f3726faa800000000000004744ec181d <|
  consChunk 288 0x7fffffffffffffea42311db47ffffffffffffffef05dc8be7fffffffffffffe1993ac6ad <|
  consChunk 288 0x7ffffffffffffff8398bfd047ffffffffffffffdcf514580800000000000000ebe13f056 <|
  consChunk 288 0x8000000000000000647d06bb7ffffffffffffff941588fb28000000000000011cb243886 <|
  consChunk 288 0x800000000000000b86460bd68000000000000003c80d02b87ffffffffffffff6423af64e <|
  consChunk 288 0x800000000000000258285bcb8000000000000001a408ce6180000000000000084404eb80 <|
  consChunk 288 0x80000000000000083f93986280000000000000094e82242e7ffffffffffffffd885658e8 <|
  consChunk 288 0x800000000000000333d8b65f8000000000000006b07ba10c7ffffffffffffffbf816574d <|
  consChunk 288 0x8000000000b024e014a9722380000000047e6c66e1466f8c8000000000000001dcc348a7 <|
  consChunk 288 0x80000000000654bf31768ada8000000000b53f19ffe8844d8000000000b484e1de8422b6 <|
  consChunk 288 0x800000000001e6da6422b45e800000000034716169869afe8000000000643fb4f04aeb09 <|
  consChunk 288 0x80000000000c51b181f0179f80000000003c3b7901cf23e380000000000d3f2b75447776 <|
  consChunk 288 0x80000000000a6abd3071acea800000000012f50517ffcf8a8000000000013ec96813a760 <|
  consChunk 288 0x80000000000510ce7d027e1980000000000d462f79c550f6800000000020c9f9f99432ab <|
  consChunk 288 0x8000000000141d7733b3e8df80000000000a4b215a870aa4800000000002e634b2fd8064 <|
  consChunk 288 0x8000000000094104f517fbf880000000000929f241d1179280000000000ea57de731974c <|
  consChunk 288 0x80000000000000006f26a5c980000000000218ed7a3b8c8780000000000ad8851f1e33ed <|
  0x80000000000103c05a16c0638000000000008221e9846bd3800000000000000007d8f64f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `428` pass. -/
theorem node0428_first : firstCheck 428 node0428 = true := by
  cega

/-- The fields `13` to `24` of the node `428` pass. -/
theorem node0428_second : fieldsCheck 13 12 428 node0428 = true := by
  cega

/-- The stored value of the node `429`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0429 : ℕ :=
  consChunk 288 0x800000000000001f590a94c57fffffffffffffe79e7e08ae8000000000000048d267aa4d <|
  consChunk 288 0x7fffffffffffffe9ae3da7427fffffffffffffff3f8138df7fffffffffffffe11882b8ef <|
  consChunk 288 0x7ffffffffffffff7b4edbef07ffffffffffffffde30e9110800000000000000ec76313a4 <|
  consChunk 288 0x80000000000000002814ea7b7ffffffffffffff9755fa1a4800000000000001223a03dc3 <|
  consChunk 288 0x800000000000000ba26b264e8000000000000003c571e78a7ffffffffffffff5cc0068df <|
  consChunk 288 0x8000000000000001fc9f4e208000000000000001e1d3b52b8000000000000008571a36fa <|
  consChunk 288 0x800000000000000872c801d88000000000000009afde5f6a7ffffffffffffffd9cadffa2 <|
  consChunk 288 0x80000000000000037b0f5bd480000000000000068390f5937ffffffffffffffc17d73c1d <|
  consChunk 288 0x8000000000ad86e710103a1d80000000047e4de7b5c5f7de80000000000000023ea20da0 <|
  consChunk 288 0x80000000000634a87b6515478000000000b3a0197182f3e38000000000b746e08a756de2 <|
  consChunk 288 0x800000000001c967370053e5800000000032de38ea6c44d3800000000065a85b765d478a <|
  consChunk 288 0x80000000000b7238d77ee10d80000000003c4f4ef075c27780000000000e48dcc501176b <|
  consChunk 288 0x80000000000a5dbe18a91f04800000000013f740524c0722800000000001451142244872 <|
  consChunk 288 0x80000000000543e464f0c5d780000000000d02683010c8358000000000205dc10ce6da37 <|
  consChunk 288 0x800000000014e6786457b5fd80000000000a2b7ddd4eee7c8000000000028276cac8a922 <|
  consChunk 288 0x8000000000088c04b4fa3485800000000008f685eac7f0da80000000000eb2b01b91e3d4 <|
  consChunk 288 0x800000000000000070fdd7908000000000025223b147e11f80000000000b2c0ae70b8624 <|
  0x80000000000103ee94565d19800000000000824a9461bab8800000000000000007ee9ba8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `429` pass. -/
theorem node0429_first : firstCheck 429 node0429 = true := by
  cega

/-- The fields `13` to `24` of the node `429` pass. -/
theorem node0429_second : fieldsCheck 13 12 429 node0429 = true := by
  cega

/-- The stored value of the node `430`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0430 : ℕ :=
  consChunk 288 0x80000000000000203612ac857fffffffffffffe749fc1c67800000000000004a63af5e60 <|
  consChunk 288 0x7fffffffffffffe9184c5b7d7fffffffffffffff9347a42f7fffffffffffffe099ccfc86 <|
  consChunk 288 0x7ffffffffffffff72da9d6277ffffffffffffffdf80eb763800000000000000ece085a3a <|
  consChunk 288 0x7fffffffffffffffe91973ce7ffffffffffffff9ae21b41a800000000000001279cd86d1 <|
  consChunk 288 0x800000000000000bbb5f8be98000000000000003c2f011887ffffffffffffff554703dec <|
  consChunk 288 0x80000000000000019d6bf24c800000000000000222275ec6800000000000000867f784da <|
  consChunk 288 0x8000000000000008a38b4b7e800000000000000a10291e807ffffffffffffffdb1dd3097 <|
  consChunk 288 0x8000000000000003c3ac1805800000000000000651f885e57ffffffffffffffc3bd0f4a2 <|
  consChunk 288 0x8000000000aaea6c0c6ac88380000000047e24e7452ad4408000000000000002a24aa518 <|
  consChunk 288 0x80000000000621d842f346ad8000000000b1fc013d1b96d38000000000ba0cce687fb3e6 <|
  consChunk 288 0x800000000001ad3e390820df800000000031482393f52b1680000000006704e0ccd8c1c0 <|
  consChunk 288 0x80000000000a9b1a361250e480000000003c52a1a0cda79780000000000f5f2c0960184e <|
  consChunk 288 0x80000000000a512741529ee5800000000014f916cd2e11a880000000000151640fbc74d0 <|
  consChunk 288 0x8000000000057c946f5b64fb80000000000cbb9b7f68346d80000000001fe376dd79ae79 <|
  consChunk 288 0x800000000015a7e1eb41a76180000000000a0b92ec77a9228000000000022d3bf3a9ad4a <|
  consChunk 288 0x800000000007dad200ec05a3800000000008c43a633c91dd80000000000eb84a1f679a33 <|
  consChunk 288 0x800000000000000072deda278000000000029463a1b268e480000000000b81dc9f42993c <|
  0x800000000001041c2d88fa43800000000000827298812ea780000000000000000804692f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `430` pass. -/
theorem node0430_first : firstCheck 430 node0430 = true := by
  cega

/-- The fields `13` to `24` of the node `430` pass. -/
theorem node0430_second : fieldsCheck 13 12 430 node0430 = true := by
  cega

/-- The stored value of the node `431`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0431 : ℕ :=
  consChunk 288 0x80000000000000211512ca4c7fffffffffffffe6f5c4324d800000000000004bf8f39805 <|
  consChunk 288 0x7fffffffffffffe8804d83ef7fffffffffffffffebdd866e7fffffffffffffe01d512806 <|
  consChunk 288 0x7ffffffffffffff6a3e8566b7ffffffffffffffe0e4c9695800000000000000ed20a9225 <|
  consChunk 288 0x7fffffffffffffffa7873c2d7ffffffffffffff9ebbf87bc8000000000000012cd6db4e5 <|
  consChunk 288 0x800000000000000bd10607e38000000000000003c08dffbd7ffffffffffffff4dba2027a <|
  consChunk 288 0x80000000000000013aaa852e800000000000000264fc624480000000000000087692a3eb <|
  consChunk 288 0x8000000000000008d1b36390800000000000000a6f19dacd7ffffffffffffffdc7e27932 <|
  consChunk 288 0x80000000000000040d87d4db80000000000000061bab9f697ffffffffffffffc6420e4c6 <|
  consChunk 288 0x8000000000a8510017a9ee2c80000000047df55b753165e68000000000000003078e70b1 <|
  consChunk 288 0x8000000000061c4620b56ef08000000000b051746dde63af8000000000bcd4ba67637b81 <|
  consChunk 288 0x80000000000192776e62464b80000000002fb064de7f01ac80000000006855f26e6c6f40 <|
  consChunk 288 0x800000000009ccc6c660151a80000000003c44d52b34c0c380000000001081525c04ed31 <|
  consChunk 288 0x80000000000a44f57813012c800000000015f9c1b5d586ac80000000000163b18cdd65e5 <|
  consChunk 288 0x800000000005bafef9f000c280000000000c7219100e6d2a80000000001f5bd8cb6da15d <|
  consChunk 288 0x800000000016607a2d9520c7800000000009eb666a5a2995800000000001e6b7d882e83a <|
  consChunk 288 0x8000000000072e4b7d99f98d80000000000893afda458dcb80000000000eb63682683ad5 <|
  consChunk 288 0x800000000000000074c9db8b800000000002deff59b82ce980000000000bd97b770febd5 <|
  0x8000000000010449732b36f6800000000000829a4449021d8000000000000000081a5a71

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `431` pass. -/
theorem node0431_first : firstCheck 431 node0431 = true := by
  cega

/-- The fields `13` to `24` of the node `431` pass. -/
theorem node0431_second : fieldsCheck 13 12 431 node0431 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
