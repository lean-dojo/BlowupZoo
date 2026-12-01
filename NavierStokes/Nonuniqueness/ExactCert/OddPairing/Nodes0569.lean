/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0557
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4552` to `4559` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4552` to `4559`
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

* `node4552` to `node4559`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4552_first`, `_second` to `node4559_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4552`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4552 : ℕ :=
  consChunk 288 0x7ffffffffffffd6008ca6c6e7ffffffffffffcdffe49d7f880000000000002637bf8bfe9 <|
  consChunk 288 0x7fffffffffffff36f06edea980000000000000926c654708800000000000013983970c8c <|
  consChunk 288 0x800000000000008df0cd56ac7fffffffffffffb614fbbb9c80000000000000ee691ce08a <|
  consChunk 288 0x7fffffffffffffd09ab95f9e800000000000003395ab92c97fffffffffffffd170c347fd <|
  consChunk 288 0x8000000000000044012886428000000000000032724dddc27fffffffffffffa2e2512cbd <|
  consChunk 288 0x7ffffffffffffffdff768d0a7ffffffffffffff0bb5b3929800000000000000d8a711648 <|
  consChunk 288 0x800000000000001951009a1c7ffffffffffffff38ed8126f8000000000000025989513af <|
  consChunk 288 0x8000000000000011d9bb12df7ffffffffffffff2e3439f8f800000000000003baa6c1ebc <|
  consChunk 288 0x800000030a0e60aacca8af02800000038562c83f49e520a88000000000000015bdf27d21 <|
  consChunk 288 0x8000000081b72652f1c51d6780000000f92dc8e584f6388480000001fb7649c94d0b8b51 <|
  consChunk 288 0x8000000006547d61882c40fa800000003b32846cd0a609eb80000000581b6af2f5046113 <|
  consChunk 288 0x8000000009f80ec9ccc67b7b8000000013347c060998119680000000258c240585014030 <|
  consChunk 288 0x8000000003a6a21f2e76c74d80000000070367c8daf8c7e9800000000336b3314e209ff5 <|
  consChunk 288 0x8000000003a70eef3abe4dd38000000000267ff345f5ae138000000005bddd360c5e2d49 <|
  consChunk 288 0x8000000001a0250f089650588000000001de94e7a010cbb08000000000addebfab768028 <|
  consChunk 288 0x8000000000124afed090518a80000000025c00f4b953472580000000004908d82d2d1e93 <|
  consChunk 288 0x80000000000000030769341180000000001460945941f265800000000126716f4f8cbbed <|
  0x8000000000094dcce0a573c280000000000949186c19b72b80000000000000000c9234bd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4552` pass. -/
theorem node4552_first : firstCheck 4552 node4552 = true := by
  cega

/-- The fields `13` to `24` of the node `4552` pass. -/
theorem node4552_second : fieldsCheck 13 12 4552 node4552 = true := by
  cega

/-- The stored value of the node `4553`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4553 : ℕ :=
  consChunk 288 0x7ffffffffffffd4bb68d3f587ffffffffffffcc1286e724b8000000000000284e5db64ce <|
  consChunk 288 0x7fffffffffffff2d28d19738800000000000009b322a4edc8000000000000144481822fa <|
  consChunk 288 0x8000000000000091a5ddb6687fffffffffffffb3ee32cc8a80000000000000f5c079e54d <|
  consChunk 288 0x7fffffffffffffce680f63348000000000000037653e86bc7fffffffffffffce86666b33 <|
  consChunk 288 0x80000000000000450da44316800000000000003424595bd27fffffffffffff9fde5a191b <|
  consChunk 288 0x7ffffffffffffffdea85b24d7fffffffffffffefe21101d2800000000000000d2dc854a9 <|
  consChunk 288 0x80000000000000191ac14ba77ffffffffffffff1a72df5a6800000000000002746f5abce <|
  consChunk 288 0x8000000000000011b36834ad7ffffffffffffff25cf604b2800000000000003d888f863c <|
  consChunk 288 0x8000000307c387fa11d575808000000380eccf9e625cc9ac800000000000001567bc403b <|
  consChunk 288 0x80000000817e442f8c46bcd780000000f8ff30cd5f29e11c80000001fb2192c68c71179b <|
  consChunk 288 0x8000000006532371c438cf4b800000003b3738fb6e18ffbf80000000580ae3120b23ab53 <|
  consChunk 288 0x8000000009f61d2265641fb580000000132818bbb6dfdd9c8000000025791c42956f2172 <|
  consChunk 288 0x8000000003a56c3edc061ea8800000000706a7b724a53d5a800000000339ec0d85cfb317 <|
  consChunk 288 0x8000000003a4400a4df2d0a68000000000268868c9ffcd308000000005baf753a0453b50 <|
  consChunk 288 0x80000000019f4d1cbfe888088000000001de9d4d01b4f8fc8000000000acd16b2150d959 <|
  consChunk 288 0x80000000001270e5657376da80000000025db38e274f5dfc80000000004805a8e8955109 <|
  consChunk 288 0x800000000000000315d8c5fa800000000013fd7af87e37f38000000001256593dbb9e0de <|
  0x800000000009463efae39ccc80000000000941750ad73d0780000000000000000cb70f93

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4553` pass. -/
theorem node4553_first : firstCheck 4553 node4553 = true := by
  cega

/-- The fields `13` to `24` of the node `4553` pass. -/
theorem node4553_second : fieldsCheck 13 12 4553 node4553 = true := by
  cega

/-- The stored value of the node `4554`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4554 : ℕ :=
  consChunk 288 0x7ffffffffffffd3771130bd57ffffffffffffca2395586d780000000000002a681dfa062 <|
  consChunk 288 0x7fffffffffffff235c410c5f80000000000000a3f56a9d30800000000000014ef98d6276 <|
  consChunk 288 0x80000000000000954ee8fc227fffffffffffffb1cb60bed280000000000000fd0fde206b <|
  consChunk 288 0x7fffffffffffffcc35884d94800000000000003b3cb325ce7fffffffffffffcb98a6e74f <|
  consChunk 288 0x80000000000000460e2e3f538000000000000035d68b2c7c7fffffffffffff9ce14facba <|
  consChunk 288 0x7ffffffffffffffdda3c1de97fffffffffffffef087c0d3b800000000000000ccf4bca88 <|
  consChunk 288 0x8000000000000018e0bf50417fffffffffffffefb47233f08000000000000028f6f927ae <|
  consChunk 288 0x800000000000001183a63e2b7ffffffffffffff1dc1b4fb1800000000000003f5f4b7a74 <|
  consChunk 288 0x800000030585f1d897c9387e800000037c7f1414584960f880000000000000150a0ab4c0 <|
  consChunk 288 0x8000000081472bb8a9eec21180000000f8d3ac43956918e380000001fad5fface1a41ffb <|
  consChunk 288 0x800000000651da3f7da9bdf5800000003b3cc64ac445b2f78000000057fc17343d44d5c3 <|
  consChunk 288 0x8000000009f4800c2fe606cb80000000131c0734b353cae080000000256663ac9ab76ea1 <|
  consChunk 288 0x8000000003a449651e2dadab800000000709ec2dc56899df80000000033d4478687026c5 <|
  consChunk 288 0x8000000003a179659afe24c380000000002695ceda8f19568000000005b7fdb517fcf247 <|
  consChunk 288 0x80000000019e8e7ef78663c68000000001dea959fdf5e0bf8000000000abca03017c17d3 <|
  consChunk 288 0x800000000012978a47748c9c80000000025f7857f1197cf38000000000470495626a6fe9 <|
  consChunk 288 0x8000000000000003248dcc938000000000139797705868d78000000001244c0bb0fc72a9 <|
  0x8000000000093e93e575d2aa80000000000939b43a01141680000000000000000cdc419c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4554` pass. -/
theorem node4554_first : firstCheck 4554 node4554 = true := by
  cega

/-- The fields `13` to `24` of the node `4554` pass. -/
theorem node4554_second : fieldsCheck 13 12 4554 node4554 = true := by
  cega

/-- The stored value of the node `4555`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4555 : ℕ :=
  consChunk 288 0x7ffffffffffffd2339c392a47ffffffffffffc83323e1a7980000000000002c84f17d7fd <|
  consChunk 288 0x7fffffffffffff198b4eea3580000000000000acb59c9425800000000000015997056cca <|
  consChunk 288 0x8000000000000098eb9df5e57fffffffffffffafacba45138000000000000104569f9bc4 <|
  consChunk 288 0x7fffffffffffffca03743e5a800000000000003f1bc947197fffffffffffffc8a784e8e4 <|
  consChunk 288 0x800000000000004702aaa101800000000000003788cb4ec97fffffffffffff99eba85e8e <|
  consChunk 288 0x7ffffffffffffffdcee6dbde7fffffffffffffee2e755718800000000000000c6f21679b <|
  consChunk 288 0x8000000000000018a32fb8597fffffffffffffedb6d0a39d800000000000002aa887d436 <|
  consChunk 288 0x80000000000000114aa189cb7ffffffffffffff160fa841f80000000000000412e0b7da3 <|
  consChunk 288 0x800000030355f95780a65910800000037819fe0cd75e39c18000000000000014a5090420 <|
  consChunk 288 0x800000008111ebd6e9dabc5880000000f8ab4a8a4d8680df80000001fa93b73ec54f60b4 <|
  consChunk 288 0x800000000650a2a71fa8f65d800000003b43349a90f395be8000000057ef16bc329fea6e <|
  consChunk 288 0x8000000009f33ae0a1711eee8000000013104be331442f5c800000002554005fb10dad9d <|
  consChunk 288 0x8000000003a339998b692e1780000000070d356e04b2dc7e800000000340bcc980788eef <|
  consChunk 288 0x80000000039ebbd5a9375dfb800000000026a8448ae806008000000005b4f23bbdf380f8 <|
  consChunk 288 0x80000000019deb106bacc9b48000000001deb91b1ec783418000000000aac86ad2717dfb <|
  consChunk 288 0x800000000012be76b92b69208000000002614de63761a71380000000004605c4fe682304 <|
  consChunk 288 0x80000000000000033389a2898000000000132f9db0fdbf80800000000123257d582d784e <|
  0x80000000000936cbaa16a64f80000000000931d602a040c980000000000000000d01cb96

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4555` pass. -/
theorem node4555_first : firstCheck 4555 node4555 = true := by
  cega

/-- The fields `13` to `24` of the node `4555` pass. -/
theorem node4555_second : fieldsCheck 13 12 4555 node4555 = true := by
  cega

/-- The stored value of the node `4556`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4556 : ℕ :=
  consChunk 288 0x7ffffffffffffd0f11fc82357ffffffffffffc64145ed5a880000000000002ea4c9e3dd5 <|
  consChunk 288 0x7fffffffffffff0fb680560980000000000000b57243409680000000000001641f9a492c <|
  consChunk 288 0x800000000000009c7bba8a717fffffffffffffad926f07fe800000000000010b9421490d <|
  consChunk 288 0x7fffffffffffffc7d21d432280000000000000430249a23f7fffffffffffffc5b2f3d7f7 <|
  consChunk 288 0x8000000000000047eb08c35980000000000000393afe6d4e7fffffffffffff96fdd07365 <|
  consChunk 288 0x7ffffffffffffffdc8d9c37f7fffffffffffffed53d216d0800000000000000c0d76a33f <|
  consChunk 288 0x80000000000000186243b4ec7fffffffffffffebae74e32d800000000000002c5b86a4b3 <|
  consChunk 288 0x8000000000000011088b5c8b7ffffffffffffff0ebd2650c8000000000000042f43c9cb6 <|
  consChunk 288 0x8000000301340485dae1a85d8000000373bdfe1615f9717d800000000000001438eb2dfd <|
  consChunk 288 0x8000000080de979f07fee0ef80000000f88621b3ca80514080000001fa5aeae7353eec69 <|
  consChunk 288 0x80000000064f7dc0bb395846800000003b4a8e3d5b00121d8000000057e3f3ffb7108d83 <|
  consChunk 288 0x8000000009f25168da347a26800000001304ec0fe71d6a00800000002541f9e2a2742487 <|
  consChunk 288 0x8000000003a23cf21d4cddbe80000000071084195cece4d38000000003445583ae432974 <|
  consChunk 288 0x80000000039c0857258d601b800000000026bfde0f3d42aa8000000005b1d7192d44b734 <|
  consChunk 288 0x80000000019d64c1a9b38d798000000001decca8424de37b8000000000a9cc8e4bd1c4a8 <|
  consChunk 288 0x800000000012e53efc9d7b1b80000000026332db342e0fda800000000045095bd3c647d3 <|
  consChunk 288 0x800000000000000342cdaa1b800000000012c64030575f22800000000121f2ab4aab064b <|
  0x8000000000092ee65716372980000000000929da72516fe880000000000000000d27ae3e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4556` pass. -/
theorem node4556_first : firstCheck 4556 node4556 = true := by
  cega

/-- The fields `13` to `24` of the node `4556` pass. -/
theorem node4556_second : fieldsCheck 13 12 4556 node4556 = true := by
  cega

/-- The stored value of the node `4557`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4557 : ℕ :=
  consChunk 288 0x7ffffffffffffcfafb0aad247ffffffffffffc44e0ddb7d2800000000000030c799bfe2c <|
  consChunk 288 0x7fffffffffffff05de4adc5080000000000000be2af25474800000000000016e9276c6fc <|
  consChunk 288 0x800000000000009fff0d0cf87fffffffffffffab7ca9108d8000000000000112c7d511df <|
  consChunk 288 0x7fffffffffffffc5a1c75e398000000000000046f00630d17fffffffffffffc2bad9b0a4 <|
  consChunk 288 0x8000000000000048c7437962800000000000003aed0717167fffffffffffff941829cd0a <|
  consChunk 288 0x7ffffffffffffffdc86ec3d77fffffffffffffec7862eded800000000000000baa7f6890 <|
  consChunk 288 0x80000000000000181e299ef17fffffffffffffe99b8a2cd2800000000000002e0fd89fea <|
  consChunk 288 0x8000000000000010bd9b08ab7ffffffffffffff07cda3d398000000000000044b14eb5e0 <|
  consChunk 288 0x80000002ff2072ccb58af09b800000036f6b7abd2d6df63e8000000000000013c5ed3806 <|
  consChunk 288 0x8000000080ad422ee72d934280000000f864484b6846c34580000001fa2bca84cd2a91da <|
  consChunk 288 0x80000000064e6c928eda8b11800000003b52dcded3f730908000000057dac09cbd8ff923 <|
  consChunk 288 0x8000000009f1c73a7f928ce28000000012f9ece3dd6e01b9800000002530575e52308e39 <|
  consChunk 288 0x8000000003a1538f8767caa4800000000713d8a869e1c4ea8000000003480f1a5678245b <|
  consChunk 288 0x8000000003995fe86fff768e800000000026dca17e2d88a28000000005aeae711abf87e6 <|
  consChunk 288 0x80000000019cfd79e646720f8000000001dee422102760a18000000000a8d6550e202a3c <|
  consChunk 288 0x8000000000130b7fe0f75aa980000000026525cd8622eb598000000000440f82a74edbc2 <|
  consChunk 288 0x8000000000000003525b4d508000000000125c2a1b24cc0b800000000120b4694a69c424 <|
  0x80000000000926e40028235a80000000000921c19c12e18a80000000000000000d4dea54

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4557` pass. -/
theorem node4557_first : firstCheck 4557 node4557 = true := by
  cega

/-- The fields `13` to `24` of the node `4557` pass. -/
theorem node4557_second : fieldsCheck 13 12 4557 node4557 = true := by
  cega

/-- The stored value of the node `4558`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4558 : ℕ :=
  consChunk 288 0x7ffffffffffffce6f627fcc27ffffffffffffc2598cc647c800000000000032ed54c2eab <|
  consChunk 288 0x7ffffffffffffefc03158e8f80000000000000c6df4dd7548000000000000178eed77c66 <|
  consChunk 288 0x80000000000000a37571cf917fffffffffffffa96b8d929e8000000000000119f13a0dbe <|
  consChunk 288 0x7fffffffffffffc372b25531800000000000004ae4d7c0b97fffffffffffffbfbf11b893 <|
  consChunk 288 0x8000000000000049975f42ca800000000000003c9ec7559c7fffffffffffff913b0e2108 <|
  consChunk 288 0x7ffffffffffffffdce037e177fffffffffffffeb9bf40eac800000000000000b4673d75d <|
  consChunk 288 0x8000000000000017d70f12347fffffffffffffe77e3c8930800000000000002fc560af85 <|
  consChunk 288 0x80000000000000106a0eef367ffffffffffffff01443b765800000000000004664b52838 <|
  consChunk 288 0x80000002fd1b8ce4cdf2b62f800000036b22c0c6d1a21bcb80000000000000134c517f59 <|
  consChunk 288 0x80000000807dfa989dd3324e80000000f845cefccc6b08e480000001fa0678a6221de122 <|
  consChunk 288 0x80000000064d6fc88c5c2a40800000003b5c26f487dce8b68000000057d389fd0a284e07 <|
  consChunk 288 0x8000000009f19f1e273afef68000000012ef527fdf31f7e480000000251f1df3afdf5a3c <|
  consChunk 288 0x8000000003a07d971c62f1c880000000071732eceaf7c17980000000034be9b8160ffd31 <|
  consChunk 288 0x800000000396c363c34f5342800000000026fe85ea9181db8000000005ab7a02a874edc6 <|
  consChunk 288 0x80000000019cb6f9386df0828000000001deffad9ff1ac558000000000a7e5990dd0634f <|
  consChunk 288 0x80000000001330dc00ad0f96800000000267252eb23b4a30800000000043186c19b6141c <|
  consChunk 288 0x80000000000000036233fe1f800000000011f1fb12a11f7780000000011f6b90adb3a2a0 <|
  0x8000000000091ec4b069b127800000000009198b8a4a973180000000000000000d74809a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4558` pass. -/
theorem node4558_first : firstCheck 4558 node4558 = true := by
  cega

/-- The fields `13` to `24` of the node `4558` pass. -/
theorem node4558_second : fieldsCheck 13 12 4558 node4558 = true := by
  cega

/-- The stored value of the node `4559`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4559 : ℕ :=
  consChunk 288 0x7ffffffffffffcd3047e97817ffffffffffffc063d29db8580000000000003515ef9d96a <|
  consChunk 288 0x7ffffffffffffef2253e17c380000000000000cf8f0598cb8000000000000183340723da <|
  consChunk 288 0x80000000000000a6decd774d7fffffffffffffa75f3eecd780000000000001210fd73e47 <|
  consChunk 288 0x7fffffffffffffc1451ce2a9800000000000004ee0993b6f7fffffffffffffbcbf720086 <|
  consChunk 288 0x800000000000004a5b66d591800000000000003e5022473a7fffffffffffff8e66d3199c <|
  consChunk 288 0x7ffffffffffffffdd9f5a9c87fffffffffffffeabe4e57b9800000000000000ae18d54ba <|
  consChunk 288 0x80000000000000178d23a1057fffffffffffffe556bb21af80000000000000317c036d5d <|
  consChunk 288 0x80000000000000100e2d25517fffffffffffffefb23d573280000000000000480de6d1b7 <|
  consChunk 288 0x80000002fb2579d6ab424c0a8000000366e3f9283920bcad8000000000000012cc5e8349 <|
  consChunk 288 0x800000008050c8bb6cde06ab80000000f82abb948e96610180000001f9eb01bbbda1c7ea <|
  consChunk 288 0x80000000064c8780594e4eb1800000003b666de53dc6378a8000000057ce56c82fe0e1f4 <|
  consChunk 288 0x8000000009f1daa03670f5ed8000000012e51f52d1a22fc880000000250e4f8aa3ffbf5a <|
  consChunk 288 0x80000000039fbb2b977f4dc380000000071a91ba3e5ff3bb80000000034fe513633e2156 <|
  consChunk 288 0x80000000039433620cf3e8b98000000000272574f7941f488000000005a83aeb8d7542b2 <|
  consChunk 288 0x80000000019c92c228948c5b8000000001df1f6f43d6d8658000000000a6fa21a3cb2783 <|
  consChunk 288 0x80000000001354f9955a37ff8000000002692f37beab934d80000000004224560212d7c6 <|
  consChunk 288 0x8000000000000003725936a680000000001188452312107280000000011e18f5d90dafd6 <|
  0x80000000000916887579483f800000000009113849ddbd4b80000000000000000d9b71d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4559` pass. -/
theorem node4559_first : firstCheck 4559 node4559 = true := by
  cega

/-- The fields `13` to `24` of the node `4559` pass. -/
theorem node4559_second : fieldsCheck 13 12 4559 node4559 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
