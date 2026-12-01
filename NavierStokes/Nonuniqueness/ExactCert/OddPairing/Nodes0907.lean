/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0895
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7256` to `7263` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7256` to `7263`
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

* `node7256` to `node7263`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7256_first`, `_second` to `node7263_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7256`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7256 : ℕ :=
  consChunk 288 0x7fffffffffff7a339c00f04b7ffffffffffe92589c186f8880000000000118fe6783ef73 <|
  consChunk 288 0x7fffffffffffc4942e50f18180000000000076fa82883a848000000000005b6b03dd704b <|
  consChunk 288 0x80000000000037f8cba794e77fffffffffffe1471a2310068000000000002fe4cca11529 <|
  consChunk 288 0x7ffffffffffff105de1d531d8000000000001c3a396ec41e7fffffffffffe99bb1da28ef <|
  consChunk 288 0x8000000000000933d65ced1f8000000000000c95344951157fffffffffffe7a6465187d0 <|
  consChunk 288 0x800000000000084b98a0575e7fffffffffffeceea86c67977ffffffffffffa31c1de9ef5 <|
  consChunk 288 0x80000000000004f52d03f5c17ffffffffffff35f04f56616800000000000054e5b341bf5 <|
  consChunk 288 0x8000000000000a8ebf839914800000000000058170d7b8b6800000000000088b53fc887a <|
  consChunk 288 0x8000000682740a28217110a5800000040bb1666740037c828000000000000378ca9aa423 <|
  consChunk 288 0x80000000c298779ae24a4f7080000000c117087b2763eb3d80000001b19d418a600d6a3b <|
  consChunk 288 0x800000000ac2644acfd24b1a80000000354644ce2c98a48b8000000053b33526b1e86513 <|
  consChunk 288 0x800000000db28663ab6f70de8000000010ea2d80f56f23a6800000002b3ba6b9a69a1404 <|
  consChunk 288 0x800000000370c69379151cc18000000007d154ce78dcfb8b8000000003eadf7d3fa3198a <|
  consChunk 288 0x8000000005159dcace9a557180000000004649e7fd9486b28000000003e24dbf5a51cbdd <|
  consChunk 288 0x80000000021cad68effb075e800000000190885f0c1c467180000000013a6cfdb8b4b858 <|
  consChunk 288 0x80000000004774f30c701bdd8000000001f0c5ac0073c00a800000000085aeaf2ab50383 <|
  consChunk 288 0x800000000000027b44657f2f80000000002fef5b1dcd6ae180000000017333eab962675d <|
  0x80000000001161a85f3b732b8000000000114b778ea63e2a80000000000000013a1e808d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7256` pass. -/
theorem node7256_first : firstCheck 7256 node7256 = true := by
  cega

/-- The fields `13` to `24` of the node `7256` pass. -/
theorem node7256_second : fieldsCheck 13 12 7256 node7256 = true := by
  cega

/-- The stored value of the node `7257`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7257 : ℕ :=
  consChunk 288 0x7fffffffffff7ca5ac02bb5c7ffffffffffe9a49d7de561d80000000000112a9b86d698f <|
  consChunk 288 0x7fffffffffffc563b2d2cfa880000000000074614f1fa84f800000000000595ca6e49df0 <|
  consChunk 288 0x80000000000036f950dee4be7fffffffffffe1efc4b24e858000000000002e7a1f65be82 <|
  consChunk 288 0x7ffffffffffff16055a315808000000000001b3af589c7497fffffffffffe9dc1c8a29da <|
  consChunk 288 0x800000000000090b80d04de28000000000000c50095964bc7fffffffffffe7d4c83fd52b <|
  consChunk 288 0x80000000000007e6c1f5aab47fffffffffffed7e1e6fdf847ffffffffffffa4424d04410 <|
  consChunk 288 0x80000000000004a48098ff247ffffffffffff3601a08f26080000000000005411c864ec8 <|
  consChunk 288 0x8000000000000a58c7e5cfdf800000000000059be266fb3580000000000008438aa602b9 <|
  consChunk 288 0x800000068289d47f9c1eadec800000040b1e419c517ee4df8000000000000348fe5e26dc <|
  consChunk 288 0x80000000c3157ef6dc43877080000000c1b741d3bfb6073380000001b33dd86868940b36 <|
  consChunk 288 0x800000000abad0c3d26abaa1800000003554906b5dc7ffd5800000005402d30aabb13943 <|
  consChunk 288 0x800000000da44a8d24ff16918000000010f4a4d6dc6b9c62800000002b7a647b2878d810 <|
  consChunk 288 0x8000000003730dfc09542cea8000000007e5d62f53992ea08000000003eefe5bf510440a <|
  consChunk 288 0x800000000511857ad67067af80000000004796d608692b388000000003e3953ba4ac799c <|
  consChunk 288 0x800000000225ae48a3c8c0d68000000001904c409c074d56800000000138d8391c2cf9f1 <|
  consChunk 288 0x800000000048d612faaaa2e78000000001f00fd8930d5db7800000000084b7bef2839f70 <|
  consChunk 288 0x8000000000000269ee7a43b880000000002fa930f040675880000000017224259dca5528 <|
  0x80000000001178157e8e7ac780000000001163ec6af1dc4a80000000000000013442197d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7257` pass. -/
theorem node7257_first : firstCheck 7257 node7257 = true := by
  cega

/-- The fields `13` to `24` of the node `7257` pass. -/
theorem node7257_second : fieldsCheck 13 12 7257 node7257 = true := by
  cega

/-- The stored value of the node `7258`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7258 : ℕ :=
  consChunk 288 0x7fffffffffff7f2e89cdc1b77ffffffffffea24a3bc225428000000000010c5ab84932c6 <|
  consChunk 288 0x7fffffffffffc63fa7d893af80000000000071bfe2813d98800000000000574443e37bc7 <|
  consChunk 288 0x80000000000035f16d2bf3567fffffffffffe29bb22798268000000000002d0f7820f97e <|
  consChunk 288 0x7ffffffffffff1be6bcf270d8000000000001a3e1fb4f5e97fffffffffffea207bc4bd0e <|
  consChunk 288 0x80000000000008e40e0229908000000000000c09324443007fffffffffffe80a6a39211f <|
  consChunk 288 0x8000000000000781956625697fffffffffffee0d55fd42cf7ffffffffffffa587992446e <|
  consChunk 288 0x80000000000004545c0ef9837ffffffffffff366d4f39ad180000000000005326372db9c <|
  consChunk 288 0x8000000000000a1f7ed4fdda80000000000005b23eb557dd80000000000007fe80f8d71f <|
  consChunk 288 0x80000006824bda7047aa1d8b800000040a60c078bca391eb8000000000000317a9dae8fd <|
  consChunk 288 0x80000000c38a39e7656e794080000000c25627ad1b8fc63b80000001b4ee6fe36fe34e69 <|
  consChunk 288 0x800000000ab2f371dbfac27f800000003560f74dadc8342780000000545743f47092557a <|
  consChunk 288 0x800000000d9542d5fc4cd1228000000011005ed879525cf8800000002bb80542b86ffe4b <|
  consChunk 288 0x80000000037551b48596efb98000000007fa9727a0aa753a8000000003f2efdc3f3739af <|
  consChunk 288 0x80000000050d35a7a1520012800000000048d6077bc1cc1f8000000003e51fdfdaca745e <|
  consChunk 288 0x80000000022ed7abbdaca1c88000000001902a67df1520d880000000013709647bb5f733 <|
  consChunk 288 0x80000000004a3c01d3594eef8000000001ef790184196af1800000000083aa70c697d580 <|
  consChunk 288 0x80000000000002590d1a1af680000000002f566e50f4804d800000000170e397d4b4faa0 <|
  0x8000000000118c9f6fbe08388000000000117a6d0210defe80000000000000012e740339

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7258` pass. -/
theorem node7258_first : firstCheck 7258 node7258 = true := by
  cega

/-- The fields `13` to `24` of the node `7258` pass. -/
theorem node7258_second : fieldsCheck 13 12 7258 node7258 = true := by
  cega

/-- The stored value of the node `7259`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7259 : ℕ :=
  consChunk 288 0x7fffffffffff81cae0e9c4417ffffffffffeaa54724b04ed80000000000106143d4f63cc <|
  consChunk 288 0x7fffffffffffc7269813f9018000000000006f1847667bc88000000000005523ea14ac91 <|
  consChunk 288 0x80000000000034e23fb200387fffffffffffe34a4856505c8000000000002ba5c6b74879 <|
  consChunk 288 0x7ffffffffffff21fa082d3cb80000000000019443a7b8cf57fffffffffffea68548b03ba <|
  consChunk 288 0x80000000000008bd8a9e4d408000000000000bc0fe1415907fffffffffffe846b0dbe85d <|
  consChunk 288 0x800000000000071c6cd603127fffffffffffee9be8b095be7ffffffffffffa6ea6b80897 <|
  consChunk 288 0x8000000000000404f42c47187ffffffffffff372fb991b5780000000000005225c65df39 <|
  consChunk 288 0x80000000000009e34eb2ca8580000000000005c49518b9cf80000000000007bc3edd09ec <|
  consChunk 288 0x8000000681b994298278b7fa80000004097a32d41339c74680000000000002e505b24b9c <|
  consChunk 288 0x80000000c3f63fcd6ab40d6b80000000c2f3059f6a3a0eaf80000001b6ac09196cbceef5 <|
  consChunk 288 0x800000000aaac6155e3fbe7a80000000356b71302c9592488000000054afe739043cd9a8 <|
  consChunk 288 0x800000000d8579c26f4c3db880000000110d45a3b060cd49800000002bf44bb83a57977a <|
  consChunk 288 0x8000000003778d69b239574580000000080f800eac0246988000000003f6ac219917ab4e <|
  consChunk 288 0x800000000508b0929daec23480000000004a0683c705d8028000000003e6edc5631bd8e0 <|
  consChunk 288 0x8000000002381e6813bd7eb8800000000190201687f69ab18000000001350355dd83c617 <|
  consChunk 288 0x80000000004ba40eb5e544948000000001ef0210a919e53980000000008288ab916747ba <|
  consChunk 288 0x80000000000002489dce789280000000002ef86ee624806780000000016f70c941e812da <|
  0x8000000000119f5517c07a798000000000118f08a045fc9a800000000000000128bebfcf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7259` pass. -/
theorem node7259_first : firstCheck 7259 node7259 = true := by
  cega

/-- The fields `13` to `24` of the node `7259` pass. -/
theorem node7259_second : fieldsCheck 13 12 7259 node7259 = true := by
  cega

/-- The stored value of the node `7260`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7260 : ℕ :=
  consChunk 288 0x7fffffffffff84778cf0adaa7ffffffffffeb2637ec9259d800000000000ffd8e813a4e8 <|
  consChunk 288 0x7fffffffffffc817207dadb38000000000006c6c69f1edd280000000000052fd89f333c2 <|
  consChunk 288 0x80000000000033ccdab757ba7fffffffffffe3faf54064028000000000002a3deb2a4196 <|
  consChunk 288 0x7ffffffffffff28378d8c4c3800000000000184dbea47c1e7fffffffffffeab331bb2001 <|
  consChunk 288 0x80000000000008980124a70f8000000000000b77b6bfd6d67fffffffffffe889229e01ed <|
  consChunk 288 0x80000000000006b79df7185d7fffffffffffef2977b87f3d7ffffffffffffa8692e7d37f <|
  consChunk 288 0x80000000000003b67a20d2657ffffffffffff384519f45f2800000000000051130edc65f <|
  consChunk 288 0x80000000000009a49e5bb43980000000000005d2f77a6e45800000000000077cc78b6807 <|
  consChunk 288 0x8000000680d2fc69e30c873080000004086c037661c6eeb080000000000002b14a7ed074 <|
  consChunk 288 0x80000000c45940cd53d0464a80000000c38d4123f962061b80000001b873ede09aa3b268 <|
  consChunk 288 0x800000000aa2444d88010275800000003573fb0eebf5ebeb80000000550c2b461c77167f <|
  consChunk 288 0x800000000d74fae617f4f73a80000000111b45aecdd923fa800000002c2f02e7ef590820 <|
  consChunk 288 0x800000000379bd45e74a824a8000000008247b0c69726eea8000000003fa2c94256da569 <|
  consChunk 288 0x800000000503f919fb81f57880000000004b275610ef18a58000000003e8ff42f0fdf4e6 <|
  consChunk 288 0x80000000024177b887610e7f8000000001902ac6c9d06bb1800000000132c92e28555c79 <|
  consChunk 288 0x80000000004d0b78af2d7e998000000001eeabfe255eeaa0800000000081544c7d5a4368 <|
  consChunk 288 0x80000000000002389e25863580000000002e90a74638f78880000000016dcaeff241f850 <|
  0x800000000011b0451ab2fa9d800000000011a1ce4f81e18b800000000000000123492035

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7260` pass. -/
theorem node7260_first : firstCheck 7260 node7260 = true := by
  cega

/-- The fields `13` to `24` of the node `7260` pass. -/
theorem node7260_second : fieldsCheck 13 12 7260 node7260 = true := by
  cega

/-- The stored value of the node `7261`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7261 : ℕ :=
  consChunk 288 0x7fffffffffff8731993e668d7ffffffffffeba72bb59b08c800000000000f9ab24957da2 <|
  consChunk 288 0x7fffffffffffc90ff0cf46ba80000000000069be17a64f9280000000000050d2f51f2d7a <|
  consChunk 288 0x80000000000032b2431448577fffffffffffe4ad2f2a679980000000000028d8b5529635 <|
  consChunk 288 0x7ffffffffffff2e97f806098800000000000175b1afcbf517fffffffffffeb00a48ec7b5 <|
  consChunk 288 0x800000000000087379c1090d8000000000000b2da15b46097fffffffffffe8d1486f497f <|
  consChunk 288 0x800000000000065379e672197fffffffffffefb5abd077fe7ffffffffffffaa024bd1d8e <|
  consChunk 288 0x80000000000003691bb161457ffffffffffff39a98f7032c80000000000004ff07da3080 <|
  consChunk 288 0x8000000000000963d0e1b7e980000000000005dd7a58a927800000000000074019d39dd0 <|
  consChunk 288 0x800000067f9877b4d0b48ed2800000040737abfecb1a56e2800000000000027cb062eb6b <|
  consChunk 288 0x80000000c4b300e3ceb5069680000000c42454c1f309397480000001ba43a6e6e415045d <|
  consChunk 288 0x800000000a996b3a00b314eb80000000357a959bbd537b7b80000000556b8b2dcabf72c2 <|
  consChunk 288 0x800000000d63d259be3f9b3380000000112a4d3f5e67bc3b800000002c67fcbcd25c84af <|
  consChunk 288 0x80000000037bdde47a453b3f80000000083973cf0a3c82f08000000003fd6bae395cd8f6 <|
  consChunk 288 0x8000000004ff12888def96c080000000004c3793456abc2a8000000003eb54cc3b3330ef <|
  consChunk 288 0x80000000024ad931c4a98f468000000001904824e9c8f5528000000001305e3dd3e36558 <|
  consChunk 288 0x80000000004e6f7815877cd28000000001ee77c355deab0d8000000000800f287b6d1469 <|
  consChunk 288 0x80000000000002290bb2748f80000000002e209d5e9c969b80000000016bf1ddb209bde7 <|
  0x800000000011bf7dd9deed4d800000000011b2ccd56410c680000000000000011de04dd6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7261` pass. -/
theorem node7261_first : firstCheck 7261 node7261 = true := by
  cega

/-- The fields `13` to `24` of the node `7261` pass. -/
theorem node7261_second : fieldsCheck 13 12 7261 node7261 = true := by
  cega

/-- The stored value of the node `7262`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7262 : ℕ :=
  consChunk 288 0x7fffffffffff89f6412fec6e7ffffffffffec27dd7743e8c800000000000f38d2ab79973 <|
  consChunk 288 0x7fffffffffffca0fcc6ae2d3800000000000670efee81d088000000000004ea5ddc757a2 <|
  consChunk 288 0x80000000000031936f48b10f7fffffffffffe56074d399f38000000000002776e437b8b7 <|
  consChunk 288 0x7ffffffffffff35145416d1a800000000000166cb3e1da9b7fffffffffffeb50456d46c3 <|
  consChunk 288 0x800000000000084ff9ef38ff8000000000000ae2fe489c827fffffffffffe91eae9264fc <|
  consChunk 288 0x80000000000005f04cab11767ffffffffffff0403553bf207ffffffffffffabb42934864 <|
  consChunk 288 0x800000000000031d037a0a807ffffffffffff3b59286a88480000000000004ec055bb3ff <|
  consChunk 288 0x80000000000009214543debc80000000000005e434da47868000000000000706304da451 <|
  consChunk 288 0x800000067e0abb389ebd7d958000000405dea8c997357fcc80000000000002476e8e8a90 <|
  consChunk 288 0x80000000c50352ae7e6c674480000000c4b7cb24da88efc580000001bc18f1c676b6a894 <|
  consChunk 288 0x800000000a903912cda403ff80000000357f43ad278531908000000055cd8c0e9a710a1b <|
  consChunk 288 0x800000000d520c30b5cc9cf880000000113a4bd2c9701f5c800000002c9f10512cbda0e5 <|
  consChunk 288 0x80000000037dec46a8a4b17080000000084e572d460b92f880000000040064c45abdcdc6 <|
  consChunk 288 0x8000000004fa006500e67b7080000000004d36627fec56128000000003edeecfed4e5eee <|
  consChunk 288 0x80000000025438afeccb361080000000019076099f6dbf9e80000000012dc5e9ebd70bd8 <|
  consChunk 288 0x80000000004fcd4af42e65fb8000000001ee664dac65692780000000007ebb0dcc537a5c <|
  consChunk 288 0x8000000000000219e40dcc5b80000000002da9e09efe0cb1800000000169e5ecee616633 <|
  0x800000000011cd0d73622368800000000011c212b2df158980000000000000011884abe1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7262` pass. -/
theorem node7262_first : firstCheck 7262 node7262 = true := by
  cega

/-- The fields `13` to `24` of the node `7262` pass. -/
theorem node7262_second : fieldsCheck 13 12 7262 node7262 = true := by
  cega

/-- The stored value of the node `7263`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7263 : ℕ :=
  consChunk 288 0x7fffffffffff8cc2f079dcd67ffffffffffeca80d68b30b5800000000000ed80fe932bd3 <|
  consChunk 288 0x7fffffffffffcb158b5270258000000000006460ae6d56db8000000000004c77d60228ee <|
  consChunk 288 0x800000000000307146864e937fffffffffffe6144db4616c80000000000026192558eedc <|
  consChunk 288 0x7ffffffffffff3ba618441f08000000000001582e2c37c7b7fffffffffffeba1b4cb3e0b <|
  consChunk 288 0x800000000000082d841406708000000000000a98096a73447fffffffffffe970e57bcd22 <|
  consChunk 288 0x800000000000058e5cb431307ffffffffffff0c8cc52f4007ffffffffffffad7d24ba0fa <|
  consChunk 288 0x80000000000002d25936dfa47ffffffffffff3d4fed9401480000000000004d84b2382d9 <|
  consChunk 288 0x80000000000008dd562a58ec80000000000005e740e4e2a280000000000006cf01854471 <|
  consChunk 288 0x800000067c2ab654ea72bd018000000404626ed7f8f79aa78000000000000211bac8d9f5 <|
  consChunk 288 0x80000000c54a12b09505d6f680000000c5473ad031e4607c80000001bdf1b83b30110959 <|
  consChunk 288 0x800000000a86acc650edeac380000000358208eac4f46efc800000005631babd8579c727 <|
  consChunk 288 0x800000000d3fb4069aec715180000000114b319387e600b5800000002cd4185e235f6429 <|
  consChunk 288 0x80000000037fe5ca3076232e80000000086312c90043240a80000000040313d0a1b658b4 <|
  consChunk 288 0x8000000004f4c6476c2e4d2880000000004e2305faa24e0f8000000003f0cd99ff06bfb6 <|
  consChunk 288 0x80000000025d8c432e743e99800000000190b275ab72cf3880000000012b03959956464e <|
  consChunk 288 0x8000000000512242d9a4d5548000000001ee7873d2ac977380000000007d59c44469f0d4 <|
  consChunk 288 0x800000000000020b24d5bec280000000002d2e02e558a069800000000167a7eeab80eff0 <|
  0x800000000011d901c34c79cc800000000011cfae2552b136800000000000000113369c5a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7263` pass. -/
theorem node7263_first : firstCheck 7263 node7263 = true := by
  cega

/-- The fields `13` to `24` of the node `7263` pass. -/
theorem node7263_second : fieldsCheck 13 12 7263 node7263 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
