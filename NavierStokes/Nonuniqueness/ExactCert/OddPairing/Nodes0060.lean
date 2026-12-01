/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0048
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `480` to `487` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `480` to `487`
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

* `node0480` to `node0487`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0480_first`, `_second` to `node0487_first`, `_second`: the two tests of a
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

/-- The stored value of the node `480`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0480 : ℕ :=
  consChunk 288 0x800000000000005c16952da37fffffffffffffe22f6abb6580000000000000a66c9e6933 <|
  consChunk 288 0x7fffffffffffffcde709ce698000000000000023b34baa087fffffffffffffd1fbbb4a05 <|
  consChunk 288 0x7fffffffffffffd4aa53ceca800000000000000a551408477ffffffffffffff912361e1f <|
  consChunk 288 0x7fffffffffffffef1dced9608000000000000019621fdf06800000000000000df18a9d2f <|
  consChunk 288 0x7ffffffffffffff5d2fcd30a800000000000000535c40b947fffffffffffffe97fbd085e <|
  consChunk 288 0x7fffffffffffffeaa5a8675780000000000000167aa569cc7fffffffffffffffbe5aa374 <|
  consChunk 288 0x7fffffffffffffff6e13404c8000000000000003ed9cbcd4800000000000000485730eb7 <|
  consChunk 288 0x800000000000000469f8adbc7ffffffffffffff06eb551e08000000000000013fa4eb5f6 <|
  consChunk 288 0x800000000040ad42a261058380000000046a139952823681800000000000000a036720d5 <|
  consChunk 288 0x80000000003c1f7c1b9a44a080000000004a3dab99a28f6180000000013660223e8b0a74 <|
  consChunk 288 0x800000000004c139db056a9f800000000005be5c3ec3852d80000000006877044afd7e09 <|
  consChunk 288 0x80000000001c7ddb59f5b8438000000000096b746e27bbfb800000000047db8074d9a4a6 <|
  consChunk 288 0x8000000000091f5b129e3404800000000013cf7c8dbabe1580000000000e19cebf206836 <|
  consChunk 288 0x80000000001d1337ddbab25c80000000000463b393f98a7b80000000000823e4747b7233 <|
  consChunk 288 0x80000000000537a2809f4dff800000000004296ebea2599d80000000000ffb327818dc42 <|
  consChunk 288 0x800000000009b8faac46d2bd80000000001acc359894e427800000000003f7516b1dddaf <|
  consChunk 288 0x8000000000000001151c8c178000000000042512bb7bc9b98000000000069ccad563ec24 <|
  0x8000000000008cb59145a9128000000000008969b6c3403c800000000000000006f918d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `480` pass. -/
theorem node0480_first : firstCheck 480 node0480 = true := by
  cega

/-- The fields `13` to `24` of the node `480` pass. -/
theorem node0480_second : fieldsCheck 13 12 480 node0480 = true := by
  cega

/-- The stored value of the node `481`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0481 : ℕ :=
  consChunk 288 0x800000000000005da1ae851c7fffffffffffffe265204dea80000000000000a888f6bcb4 <|
  consChunk 288 0x7fffffffffffffcd99eacb598000000000000024cc0c7a9a7fffffffffffffd1fce4c470 <|
  consChunk 288 0x7fffffffffffffd40b3f310d800000000000000abcec1ac17ffffffffffffff815989265 <|
  consChunk 288 0x7fffffffffffffeeead26ce8800000000000001a44c0cbbb800000000000000d3b5cf30c <|
  consChunk 288 0x7ffffffffffffff4d39da47a80000000000000054ca147927fffffffffffffe9d664a205 <|
  consChunk 288 0x7fffffffffffffea85c02b3e8000000000000016cd6645f97fffffffffffffff6fa3ac70 <|
  consChunk 288 0x7ffffffffffffffeeb63565580000000000000030a3424a38000000000000004af1002f8 <|
  consChunk 288 0x8000000000000003c8edc84c7ffffffffffffff02b3dbe638000000000000014724e134b <|
  consChunk 288 0x80000000003f0fec7f3676e68000000004696150f722871980000000000000099287289f <|
  consChunk 288 0x80000000003dfc63483d49ac8000000000482e77d89e2ea48000000001385b91620fbf87 <|
  consChunk 288 0x800000000004f54fecc026928000000000062ac92eff8d77800000000067209f1fbd8695 <|
  consChunk 288 0x80000000001d96bc0adad8d1800000000008996a44b7a6ce800000000047f7678bffed04 <|
  consChunk 288 0x8000000000091c5d3fd70643800000000012c33c9652f41480000000000e131d21422271 <|
  consChunk 288 0x80000000001d2456b321fc23800000000004801693287ea5800000000008c3a7fc253e6f <|
  consChunk 288 0x80000000000501d90435ce8b800000000004143b94aa0fa680000000000fb9b06df7496e <|
  consChunk 288 0x800000000009caec159a429280000000001b12c7fbc014ff80000000000418742ff25e16 <|
  consChunk 288 0x80000000000000011a3663db800000000003c42b9e55ff178000000000065cdcb75028ff <|
  0x8000000000008cdd3759ffc08000000000008987e1394f7e8000000000000000070a926b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `481` pass. -/
theorem node0481_first : firstCheck 481 node0481 = true := by
  cega

/-- The fields `13` to `24` of the node `481` pass. -/
theorem node0481_second : fieldsCheck 13 12 481 node0481 = true := by
  cega

/-- The stored value of the node `482`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0482 : ℕ :=
  consChunk 288 0x800000000000005f2f7a42357fffffffffffffe29e05bff180000000000000aaa8ce1d80 <|
  consChunk 288 0x7fffffffffffffcd50e9032d8000000000000025e89df0617fffffffffffffd202b6c147 <|
  consChunk 288 0x7fffffffffffffd37039eeac800000000000000b25d4439b7ffffffffffffff7139852b0 <|
  consChunk 288 0x7fffffffffffffeebbe458b5800000000000001b2727d082800000000000000c7d86ae26 <|
  consChunk 288 0x7ffffffffffffff3d0c51f378000000000000005642833c37fffffffffffffea356a5ed7 <|
  consChunk 288 0x7fffffffffffffea6df14f9080000000000000171bd67a0b7fffffffffffffff21db2c77 <|
  consChunk 288 0x7ffffffffffffffe6808e6f880000000000000021f0d999c8000000000000004d8b77178 <|
  consChunk 288 0x80000000000000031fe947f47fffffffffffffefee9f7a5f8000000000000014e49cb697 <|
  consChunk 288 0x80000000003d7658175a776a800000000468a3c4508e7a5880000000000000091aad6cdf <|
  consChunk 288 0x80000000003fda24e14a910c80000000004625aa8886eef380000000013a54d60a68afdb <|
  consChunk 288 0x8000000000052a118ea6097d800000000006a63b84a32d7d800000000065bd8680e1b713 <|
  consChunk 288 0x80000000001eaafe144599fe800000000007d64d0db3930d80000000004803d2972d5d9b <|
  consChunk 288 0x8000000000091959c6c0a32e800000000011b6be55134d8d80000000000e06329f227249 <|
  consChunk 288 0x80000000001d2b8f8a39d7bf8000000000049e13c9d869058000000000096fb1a6833308 <|
  consChunk 288 0x800000000004dd786d042fda800000000003ff96618c819680000000000f6e5b390cd807 <|
  consChunk 288 0x800000000009d483f43e292d80000000001b4b4538935f618000000000043e063d385098 <|
  consChunk 288 0x80000000000000011f690c3080000000000367b718de968c800000000006274a28ec0a15 <|
  0x8000000000008d04094aa2e280000000000089a526e6d6db8000000000000000071c29cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `482` pass. -/
theorem node0482_first : firstCheck 482 node0482 = true := by
  cega

/-- The fields `13` to `24` of the node `482` pass. -/
theorem node0482_second : fieldsCheck 13 12 482 node0482 = true := by
  cega

/-- The stored value of the node `483`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0483 : ℕ :=
  consChunk 288 0x8000000000000060bf590dc77fffffffffffffe2d984ca3a80000000000000acccc18c11 <|
  consChunk 288 0x7fffffffffffffcd0bb4cb5c8000000000000027096edb997fffffffffffffd20dca65e9 <|
  consChunk 288 0x7fffffffffffffd2d9cfad43800000000000000b8f9ff29b7ffffffffffffff60c9e3102 <|
  consChunk 288 0x7fffffffffffffee910c25a8800000000000001c0952182a800000000000000bb7bd10aa <|
  consChunk 288 0x7ffffffffffffff2cadfd72180000000000000057c5939ae7fffffffffffffea9caf5e9a <|
  consChunk 288 0x7fffffffffffffea5e92472b800000000000001765a344377ffffffffffffffed53fed79 <|
  consChunk 288 0x7ffffffffffffffde43cb97d80000000000000012c43e47e8000000000000005026b5932 <|
  consChunk 288 0x80000000000000026f19f0577fffffffffffffefb90f9ae9800000000000001550e7f2c1 <|
  consChunk 288 0x80000000003be11313fe82d4800000000467dd08f0664f8380000000000000089c0cd164 <|
  consChunk 288 0x800000000041b8c076bfe83f80000000004422f526e29af680000000013c4abe9e5934c2 <|
  consChunk 288 0x8000000000055f645302f86380000000000730889cad54ad8000000000644ea454dbfe50 <|
  consChunk 288 0x80000000001fb9f3806cf7ce800000000007226c4981b343800000000048005f10bf5e21 <|
  consChunk 288 0x800000000009164d143f84a8800000000010ab1c95cbd1bf80000000000df3301892dd69 <|
  consChunk 288 0x80000000001d28c52f2cfb25800000000004bd7d41115d3d80000000000a274974141a8f <|
  consChunk 288 0x800000000004cac0a12e3672800000000003eb80eb403cd880000000000f19994a6efd05 <|
  consChunk 288 0x800000000009d5cd7965958480000000001b753807e6003b80000000000467b126fa340a <|
  consChunk 288 0x800000000000000124b4f72a80000000000310589e8a651b800000000005fcb782e95f3b <|
  0x8000000000008d2a37e33b5a80000000000089c1b883a60a8000000000000000072ddf2b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `483` pass. -/
theorem node0483_first : firstCheck 483 node0483 = true := by
  cega

/-- The fields `13` to `24` of the node `483` pass. -/
theorem node0483_second : fieldsCheck 13 12 483 node0483 = true := by
  cega

/-- The stored value of the node `484`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0484 : ℕ :=
  consChunk 288 0x800000000000006250e8d3507fffffffffffffe31748535480000000000000aef530ec02 <|
  consChunk 288 0x7fffffffffffffccca28e0df80000000000000282ebecea57fffffffffffffd21e83d0d8 <|
  consChunk 288 0x7fffffffffffffd2486c3227800000000000000bfa2eaeb37ffffffffffffff500f01a89 <|
  consChunk 288 0x7fffffffffffffee6a5e0d5b800000000000001ceb267739800000000000000ae9d26170 <|
  consChunk 288 0x7ffffffffffffff1c24d7d5280000000000000059531cdbf7fffffffffffffeb0c240d74 <|
  consChunk 288 0x7fffffffffffffea57ed49f38000000000000017aa84da987ffffffffffffffe8a0d347e <|
  consChunk 288 0x7ffffffffffffffd603c3eec800000000000000032016fab80000000000000052c2aa711 <|
  consChunk 288 0x8000000000000001b6ae7b1c7fffffffffffffef8ac3ee088000000000000015b6d56f56 <|
  consChunk 288 0x80000000003a50ec8fb62e0e80000000046710a4f9362f16800000000000000816da73ef <|
  consChunk 288 0x800000000043988ff10e214780000000004225bc7fb5f79680000000013e3b391fd7aa30 <|
  consChunk 288 0x800000000005952574d3a620800000000007c96d1c1c979e800000000062d54308e33efb <|
  consChunk 288 0x800000000020c3112165e2728000000000067e0562771303800000000047ec6fcf46552f <|
  consChunk 288 0x8000000000091333694aa3cb80000000000fa17f0ff3de5580000000000dda4ab63fca9f <|
  consChunk 288 0x80000000001d1bda787e1d89800000000004de2126fc052080000000000ae9a2091da4db <|
  consChunk 288 0x800000000004c9d6edf6c8c2800000000003d7fcc6ad4fd080000000000ebbd53bcfdba4 <|
  consChunk 288 0x800000000009cee9726c90a280000000001b90446a28f32c800000000004951d8d3fd950 <|
  consChunk 288 0x80000000000000012a1a9903800000000002bea81a8dff69800000000005ddb71369683b <|
  0x8000000000008d5011e8499580000000000089dde4c081cc8000000000000000073fb2aa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `484` pass. -/
theorem node0484_first : firstCheck 484 node0484 = true := by
  cega

/-- The fields `13` to `24` of the node `484` pass. -/
theorem node0484_second : fieldsCheck 13 12 484 node0484 = true := by
  cega

/-- The stored value of the node `485`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0485 : ℕ :=
  consChunk 288 0x8000000000000063e4198be37fffffffffffffe35751d7a480000000000000b1222a8606 <|
  consChunk 288 0x7fffffffffffffcc8c59d3e18000000000000029588d7ce57fffffffffffffd234ffce78 <|
  consChunk 288 0x7fffffffffffffd1bc4f066a800000000000000c6570cf467ffffffffffffff3f0a3b237 <|
  consChunk 288 0x7fffffffffffffee4800434b800000000000001dcc6cfe41800000000000000a13c0b114 <|
  consChunk 288 0x7ffffffffffffff0b75aa3928000000000000005aeac271e7fffffffffffffeb83cf4e4b <|
  consChunk 288 0x7fffffffffffffea5a3bca498000000000000017ea42404d7ffffffffffffffe40784a48 <|
  consChunk 288 0x7ffffffffffffffcdc4b777a7fffffffffffffff30848a1b800000000000000555f0cfe9 <|
  consChunk 288 0x8000000000000000f6d408317fffffffffffffef63f4dc9a80000000000000161600b989 <|
  consChunk 288 0x800000000038c6c6959c96f480000000046642c850f9355b80000000000000078b4bf6a7 <|
  consChunk 288 0x8000000000457a214705eb288000000000402d4a50be6c0980000000014023c2dfd4f985 <|
  consChunk 288 0x800000000005cb2ce7f2b16c800000000008708ebcbf3ef480000000006152d811506028 <|
  consChunk 288 0x800000000021c5e171fca703800000000005e95005504003800000000047c750e8a949e7 <|
  consChunk 288 0x8000000000091009066d997c80000000000e9b0cb452b04080000000000dbbc476b87b7b <|
  consChunk 288 0x80000000001d04b7b95039ff800000000004ffcae88cf98d80000000000bb5db1d714a13 <|
  consChunk 288 0x800000000004dac87a8c64dc800000000003c50b5a510e1280000000000e5583eb734b57 <|
  consChunk 288 0x800000000009c00b21b86d1b80000000001b9c25a37c5cdf800000000004c5f358e8ccd5 <|
  consChunk 288 0x80000000000000012f9a6822800000000002732f407e9114800000000005cac70df8e6da <|
  0x8000000000008d75db29f34480000000000089f9ef59dd8580000000000000000751a47c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `485` pass. -/
theorem node0485_first : firstCheck 485 node0485 = true := by
  cega

/-- The fields `13` to `24` of the node `485` pass. -/
theorem node0485_second : fieldsCheck 13 12 485 node0485 = true := by
  cega

/-- The stored value of the node `486`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0486 : ℕ :=
  consChunk 288 0x80000000000000657930517c7fffffffffffffe399fc288880000000000000b353682556 <|
  consChunk 288 0x7fffffffffffffcc5298ff1c800000000000002a8697c4c87fffffffffffffd25110edc8 <|
  consChunk 288 0x7fffffffffffffd13588a854800000000000000cd16883867ffffffffffffff2db9b858f <|
  consChunk 288 0x7fffffffffffffee2a2c4ff3800000000000001eacccef93800000000000000935ac72e3 <|
  consChunk 288 0x7fffffffffffffefaa3f266e8000000000000005c8bf9a4d7fffffffffffffec03d04736 <|
  consChunk 288 0x7fffffffffffffea65a4f7ae800000000000001824b2082c7ffffffffffffffdf8af6a79 <|
  consChunk 288 0x7ffffffffffffffc58b5c1557ffffffffffffffe28206c2b80000000000000057fb6323c <|
  consChunk 288 0x80000000000000002fb624217fffffffffffffef44de170580000000000000166dfb2d58 <|
  consChunk 288 0x80000000003743646c3625528000000004657760f6a8192f8000000000000006f996c4b1 <|
  consChunk 288 0x8000000000475e0330817d5980000000003e39028dc8b29380000000014201f0b9702b95 <|
  consChunk 288 0x8000000000060151ac90e5398000000000092583849e038c80000000005fc8c6564ade0e <|
  consChunk 288 0x800000000022c1f2d1312b818000000000056487f8d24d7580000000004790623a41c637 <|
  consChunk 288 0x8000000000090cca533ebe0f80000000000d98de4819c0c080000000000d97e32fbacb71 <|
  consChunk 288 0x80000000001ce3510db8f0ac800000000005224528f1507f80000000000c8b0654c4c25c <|
  consChunk 288 0x800000000004fd8b9a1993a9800000000003b2ade597e6e780000000000de72b14ce8141 <|
  consChunk 288 0x800000000009a97472a60eca80000000001b98ab7fe2a28a800000000004f9d9140bf107 <|
  consChunk 288 0x80000000000000013534dd288000000000022e675f7edd69800000000005c44fcdc58897 <|
  0x8000000000008d9be5552a598000000000008a1629e9132b80000000000000000763b4cd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `486` pass. -/
theorem node0486_first : firstCheck 486 node0486 = true := by
  cega

/-- The fields `13` to `24` of the node `486` pass. -/
theorem node0486_second : fieldsCheck 13 12 486 node0486 = true := by
  cega

/-- The stored value of the node `487`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0487 : ℕ :=
  consChunk 288 0x800000000000006710b7ffdd7fffffffffffffe3dfead9cd80000000000000b5885e7eeb <|
  consChunk 288 0x7fffffffffffffcc1d6a56de800000000000002bb86318187fffffffffffffd2724ca697 <|
  consChunk 288 0x7fffffffffffffd0b401f11a800000000000000d3e26ea037ffffffffffffff1c18f848e <|
  consChunk 288 0x7fffffffffffffee112c297b800000000000001f8bd195b980000000000000084fde4f2e <|
  consChunk 288 0x7fffffffffffffee9b219a0b8000000000000005e36181b77fffffffffffffec8c5a601c <|
  consChunk 288 0x7fffffffffffffea7a3f9f50800000000000001859b7dcf17ffffffffffffffdb2da54da <|
  consChunk 288 0x7ffffffffffffffbd5cd59c07ffffffffffffffd193abfad8000000000000005a971299f <|
  consChunk 288 0x7fffffffffffffff618065627fffffffffffffef2dbdd8c68000000000000016be4e4a93 <|
  consChunk 288 0x800000000035c74100c7bda4800000000464b13ec9a883d3800000000000000661f07b0b <|
  consChunk 288 0x80000000004944906a6ec7df80000000003c48909fc7f4a9800000000143d3f1ff42edeb <|
  consChunk 288 0x800000000006376e75f287ae800000000009e7dd047cdde880000000005e38267cfa3ceb <|
  consChunk 288 0x800000000023b6c54f3db841800000000004eff23b3e3012800000000047473f21ac3e5a <|
  consChunk 288 0x8000000000090973f8d204ba80000000000c9bf4386b5e4580000000000d6ee815dda59e <|
  consChunk 288 0x80000000001cb7ac16323d7f800000000005455c31be45dc80000000000d682d9f9987cc <|
  consChunk 288 0x80000000000531ffa5a265b4800000000003a0e58bb11cb180000000000d7166aa573904 <|
  consChunk 288 0x8000000000098b7257206b5e80000000001b85b7b17c31e98000000000053072aff45514 <|
  consChunk 288 0x80000000000000013aea72fa800000000001f0b806333457800000000005caa28d670add <|
  0x8000000000008dc25aa88ddf8000000000008a32be9930a580000000000000000775e3cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `487` pass. -/
theorem node0487_first : firstCheck 487 node0487 = true := by
  cega

/-- The fields `13` to `24` of the node `487` pass. -/
theorem node0487_second : fieldsCheck 13 12 487 node0487 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
