/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0109
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `968` to `975` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `968` to `975`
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

* `node0968` to `node0975`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0968_first`, `_second` to `node0975_first`, `_second`: the two tests of a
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

/-- The stored value of the node `968`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0968 : ℕ :=
  consChunk 288 0x800000000000963c495f72b2800000000001f16b7c51d5ef7ffffffffffdbc9cfd5797af <|
  consChunk 288 0x8000000000003d25f174069a7fffffffffff6ea71127de1f7fffffffffff8a3c5adaa0c9 <|
  consChunk 288 0x7fffffffffffd157742440e180000000000019669764e7f37fffffffffffab8cf55d9c97 <|
  consChunk 288 0x7fffffffffffff85c512a5957fffffffffffd4e5ea2db266800000000000295f7ff9aa40 <|
  consChunk 288 0x7fffffffffffdcef11d534157ffffffffffff2a37eadc2a580000000000012d2c52d2533 <|
  consChunk 288 0x80000000000003c8b5fb5b5d8000000000000b8ddca23bfc80000000000005d059330093 <|
  consChunk 288 0x7ffffffffffff89faf24d5df8000000000001bc87c7c85017ffffffffffff8183bfa4746 <|
  consChunk 288 0x7fffffffffffedf14cea24a77ffffffffffffa63d3e91c867ffffffffffffcd1d6926ac1 <|
  consChunk 288 0x800000000194f29a795fd1008000000002226b90b57b19ff7ffffffffffff9daa0b5879f <|
  consChunk 288 0x8000000000575fda932cf40b80000000008ba3c60e5937f18000000000cac7364d634a44 <|
  consChunk 288 0x800000000046f72f01dc8c1b8000000000231e998c06606680000000002d4fda91d6e2a1 <|
  consChunk 288 0x800000000031596e3a5f5976800000000003de3f5dec6ba6800000000001bb117af69ae7 <|
  consChunk 288 0x8000000000061eb24bcfa00a8000000000068b5c02e6f76880000000007480f8ce935e4f <|
  consChunk 288 0x80000000000cc9342b057d0880000000001a32ae92a5abf580000000001b7179ded08208 <|
  consChunk 288 0x80000000001b838efa1b4853800000000005ff4d33a641e88000000000093733aea3b2b6 <|
  consChunk 288 0x8000000000140fe10173048a80000000000c4d9365469ae480000000001ffd7d302d35e1 <|
  consChunk 288 0x8000000000003a5ff176aace800000000008e8d75be70ead80000000000854f8f73ef67f <|
  0x800000000000a5a60b0eddd180000000000509670b0b7c8880000000000000083173f09c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `968` pass. -/
theorem node0968_first : firstCheck 968 node0968 = true := by
  cega

/-- The fields `13` to `24` of the node `968` pass. -/
theorem node0968_second : fieldsCheck 13 12 968 node0968 = true := by
  cega

/-- The stored value of the node `969`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0969 : ℕ :=
  consChunk 288 0x80000000000092bb0bbb64de800000000001e69da5c848cc7ffffffffffdc9b50afc2928 <|
  consChunk 288 0x8000000000003b8ed704fbef7fffffffffff71cac38214427fffffffffff8ccb645a2496 <|
  consChunk 288 0x7fffffffffffd2dd0620848280000000000018f9156a81b57fffffffffffad1a122b0317 <|
  consChunk 288 0x7fffffffffffff913d823ab27fffffffffffd68691577eba800000000000290ec07e6030 <|
  consChunk 288 0x7fffffffffffde33542e931d7ffffffffffff2ec807fa93f80000000000013059ae760f0 <|
  consChunk 288 0x80000000000003451826dd4f8000000000000b55d2cc797e80000000000005e7eaa7c583 <|
  consChunk 288 0x7ffffffffffff89066ce6f3f8000000000001b039b0862c07ffffffffffff83fe1a344f5 <|
  consChunk 288 0x7fffffffffffee32ca4087a97ffffffffffffaca3841a2a37ffffffffffffcf0056bea97 <|
  consChunk 288 0x800000000190c6bc27e0e11b80000000021d7f141f3c68f97ffffffffffffa0b6836e646 <|
  consChunk 288 0x800000000057cabf6812bfea80000000008afc901b979bca8000000000c8e3659e263222 <|
  consChunk 288 0x8000000000451e7b982c3f468000000000242fd2835d215780000000002e3d1a9cb3eb45 <|
  consChunk 288 0x80000000002e76f01bacafef800000000003437a0989ae58800000000001d3a74847e018 <|
  consChunk 288 0x8000000000060d6cfa74c2f180000000000657eae14ae5e4800000000073769fb0e8bf8f <|
  consChunk 288 0x80000000000c9a2219e3e61c80000000001a6fa9444fb6a4800000000019b3f2b6cd33ca <|
  consChunk 288 0x80000000001ab9e828c5f818800000000005e6b214c141d7800000000008a670c4830a13 <|
  consChunk 288 0x8000000000149045de99d65680000000000c4998f582d5e0800000000020500cc239dfd9 <|
  consChunk 288 0x8000000000003913e81a8d8d800000000009435916f516188000000000088ae387527d4a <|
  0x800000000000a4d2c0946b1e800000000004f7a91fce2ace800000000000000811f2aa3f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `969` pass. -/
theorem node0969_first : firstCheck 969 node0969 = true := by
  cega

/-- The fields `13` to `24` of the node `969` pass. -/
theorem node0969_second : fieldsCheck 13 12 969 node0969 = true := by
  cega

/-- The stored value of the node `970`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0970 : ℕ :=
  consChunk 288 0x8000000000008f3b0281ca42800000000001dc068176da647ffffffffffdd6af467f3339 <|
  consChunk 288 0x8000000000003a0844b194a67fffffffffff74ee567eadde7fffffffffff8f45ac1c4bb4 <|
  consChunk 288 0x7fffffffffffd4557cf99620800000000000188fec7848c37fffffffffffaeabef5af0cb <|
  consChunk 288 0x7fffffffffffffa5c83c5d397fffffffffffd82045b4c03680000000000028b9010750ce <|
  consChunk 288 0x7fffffffffffdf7564eb40027ffffffffffff3328ca11b1f80000000000013325b131385 <|
  consChunk 288 0x80000000000002c2e8fe04a48000000000000b234f208bde80000000000005f9af5e2844 <|
  consChunk 288 0x7ffffffffffff88740713ae78000000000001a39d7fe3ada7ffffffffffff865605c2a73 <|
  consChunk 288 0x7fffffffffffee7bac92f47f7ffffffffffffb2d9235dac77ffffffffffffd0635403110 <|
  consChunk 288 0x80000000018c149ac41529cf800000000217dfbbe6afad697ffffffffffffa3f0204b6dd <|
  consChunk 288 0x800000000058096478730e8680000000008a19d91bbab7668000000000c6b79ec8bf8c3c <|
  consChunk 288 0x80000000004340220d2624f98000000000252fde0723033380000000002f0fda5ae6c06b <|
  consChunk 288 0x80000000002ba09451dc2b0d800000000002bc8158825783800000000001f63139ec4942 <|
  consChunk 288 0x800000000005f8ec7196e48c80000000000634985495fc4a80000000007232f893e69cf5 <|
  consChunk 288 0x80000000000c62111e9169cf80000000001a9d5f64229ae3800000000017f7cf1af278f5 <|
  consChunk 288 0x800000000019dca968f92f0e800000000005caeaad7e653d8000000000081a53dcf47f0b <|
  consChunk 288 0x80000000001507243c9dbec080000000000c380d86d768ac8000000000208c98d4c874a6 <|
  consChunk 288 0x80000000000037cc98bc43c68000000000099dd906620bd0800000000008b554f0b635d3 <|
  0x800000000000a3e89cb30b58800000000004e56f70f5c7608000000000000007f1d75a6a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `970` pass. -/
theorem node0970_first : firstCheck 970 node0970 = true := by
  cega

/-- The fields `13` to `24` of the node `970` pass. -/
theorem node0970_second : fieldsCheck 13 12 970 node0970 = true := by
  cega

/-- The stored value of the node `971`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0971 : ℕ :=
  consChunk 288 0x8000000000008bbce60efe3f800000000001d1a1e8e2fcd37ffffffffffde38c1e365766 <|
  consChunk 288 0x80000000000038913a1c08c07fffffffffff7811778d65b27fffffffffff91acf5ac36af <|
  consChunk 288 0x7fffffffffffd5c10f4113d5800000000000182a7835580b7fffffffffffb04265a8ab64 <|
  consChunk 288 0x7fffffffffffffc278a90ed27fffffffffffd9b249b2dcc3800000000000285db92c6d3a <|
  consChunk 288 0x7fffffffffffe0b46727e6247ffffffffffff375e413bdf080000000000013587267d757 <|
  consChunk 288 0x8000000000000242ead1c6938000000000000af5bf3efd288000000000000605c5b5e741 <|
  consChunk 288 0x7ffffffffffff8841a83bee6800000000000196c11d7b3817ffffffffffff888ed387b3f <|
  consChunk 288 0x7fffffffffffeecb7a8dbf4b7ffffffffffffb8d8c478beb7ffffffffffffd15123b48e0 <|
  consChunk 288 0x800000000186e13d66f0014480000000021191a19f646b2a7ffffffffffffa75005d727a <|
  consChunk 288 0x8000000000581af0376986b2800000000088fcc64f1ba3ef8000000000c44531d2e48b38 <|
  consChunk 288 0x8000000000415df1914a70088000000000261ce58914fe4580000000002fc6f22efb97e1 <|
  consChunk 288 0x800000000028d9527ce06c5d80000000000248eddee134f380000000000221a5a8795e81 <|
  consChunk 288 0x800000000005e15a6012c3b1800000000006212a7b33e9f8800000000070b8706a9c89e2 <|
  consChunk 288 0x80000000000c2186bafa39ad80000000001abbbc2c38088b8000000000163fbd10f85d97 <|
  consChunk 288 0x800000000018edc0c9f90a0e800000000005ac26b5b6e0b980000000000793f12772414f <|
  consChunk 288 0x800000000015738bfa3f5a5780000000000c1943b75dbb4e800000000020b2c7bfe5b463 <|
  consChunk 288 0x8000000000003689c1244d03800000000009f75396622919800000000008d3f2dc96da43 <|
  0x800000000000a2e680a50c74800000000004d2bf91eff0b08000000000000007d11411f1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `971` pass. -/
theorem node0971_first : firstCheck 971 node0971 = true := by
  cega

/-- The fields `13` to `24` of the node `971` pass. -/
theorem node0971_second : fieldsCheck 13 12 971 node0971 = true := by
  cega

/-- The stored value of the node `972`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0972 : ℕ :=
  consChunk 288 0x80000000000088415f29d266800000000001c76b3f66f7c67ffffffffffdf04c5df90503 <|
  consChunk 288 0x800000000000372898f20e1c7fffffffffff7b33e01f883c7fffffffffff94032b301fa8 <|
  consChunk 288 0x7fffffffffffd7200e86d93780000000000017c80d46c4bd7fffffffffffb1dd4b7f0595 <|
  consChunk 288 0x7fffffffffffffe65682ba9f7fffffffffffdb3bf5e9977d80000000000027fc6b045c0d <|
  consChunk 288 0x7fffffffffffe1ef8d2630f47ffffffffffff3b6cce446e180000000000013775e06dd5c <|
  consChunk 288 0x80000000000001c5d51429e68000000000000acc8a4df3bd800000000000060c56cbfa0d <|
  consChunk 288 0x7ffffffffffff886c8793f1c800000000000189b260d42697ffffffffffff8aac0aaea3b <|
  consChunk 288 0x7fffffffffffef21b1ca390c7ffffffffffffbe9db714c8c7ffffffffffffd1d52202721 <|
  consChunk 288 0x8000000001813293dbd08ee280000000020a9a12dc8126957ffffffffffffaacf45b9b33 <|
  consChunk 288 0x800000000057fee98083a5c9800000000087a6f078c5e4f48000000000c18df8dccf75d3 <|
  consChunk 288 0x80000000003f79a697e300fe800000000026f53819beb1768000000000306179b95ac5bc <|
  consChunk 288 0x80000000002623ef72d613c9800000000001e828fb1dfda080000000000254ef4ac34837 <|
  consChunk 288 0x800000000005c6e548334f868000000000061d349df1760680000000006f09c3f995612e <|
  consChunk 288 0x80000000000bd918b509f9ae80000000001acac598848d048000000000148e51cca4bf4c <|
  consChunk 288 0x800000000017ef42dcc67a768000000000058a9bc81320dd80000000000714488313bb3c <|
  consChunk 288 0x800000000015d4ae47df481180000000000bedb3bb6e314c800000000020c275e8c02f54 <|
  consChunk 288 0x800000000000354b1360d9fb80000000000a4eccfb98118d800000000008e68cfc658f4f <|
  0x800000000000a1cd4ed0d3ed800000000004bfb1e06ebfb38000000000000007afb08998

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `972` pass. -/
theorem node0972_first : firstCheck 972 node0972 = true := by
  cega

/-- The fields `13` to `24` of the node `972` pass. -/
theorem node0972_second : fieldsCheck 13 12 972 node0972 = true := by
  cega

/-- The stored value of the node `973`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0973 : ℕ :=
  consChunk 288 0x80000000000084c90a9e0421800000000001bd5d9ca40a0b7ffffffffffdfcf114909be1 <|
  consChunk 288 0x80000000000035cd2d5c9e4e7fffffffffff7e55506b29717fffffffffff964a4ed964d2 <|
  consChunk 288 0x7fffffffffffd872e2fd1d3e8000000000001767fd36fef87fffffffffffb37c71abe155 <|
  consChunk 288 0x800000000000001061bd23257fffffffffffdcbcb8badc908000000000002794a7012e2d <|
  consChunk 288 0x7fffffffffffe32618fb98bb7ffffffffffff3f5909c4b0b800000000000138eae377e5f <|
  consChunk 288 0x800000000000014c51e0eeed8000000000000aa713d211c4800000000000060d95e37b41 <|
  consChunk 288 0x7ffffffffffff88f13563bb680000000000017c7ef81cb8b7ffffffffffff8cb156df9c2 <|
  consChunk 288 0x7fffffffffffef7dc824f4347ffffffffffffc423fecbef27ffffffffffffd1fb14a4335 <|
  consChunk 288 0x80000000017b0f28b8006fed800000000202ffa3052fd3eb7ffffffffffffae66f2c6c2f <|
  consChunk 288 0x800000000057b549566996d88000000000861a44c3cd4b8b8000000000be946cfc17c7c2 <|
  consChunk 288 0x80000000003d94e7aea84ae2800000000027b7589d1f2cb8800000000030debfbf84f086 <|
  consChunk 288 0x80000000002382f71fd19bc08000000000019970f57371718000000000028eee5176e88f <|
  consChunk 288 0x800000000005a9bfe6d744b98000000000062816127ec37480000000006d29f89ef8276a <|
  consChunk 288 0x80000000000b896ab03cb82280000000001aca9ba65bddbf800000000012e6038d6a7189 <|
  consChunk 288 0x800000000016e3651e5c88e280000000000566848fe02f238000000000069c3ebe660cae <|
  consChunk 288 0x80000000001629de256c511c80000000000bb5f8a69f1f22800000000020bbb4a182e03b <|
  consChunk 288 0x800000000000341039770e1f80000000000aa3570bd683f8800000000008ed1d77715108 <|
  0x800000000000a09c03c4ee95800000000004ac438f6fc0b380000000000000078dd0d692

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `973` pass. -/
theorem node0973_first : firstCheck 973 node0973 = true := by
  cega

/-- The fields `13` to `24` of the node `973` pass. -/
theorem node0973_second : fieldsCheck 13 12 973 node0973 = true := by
  cega

/-- The stored value of the node `974`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0974 : ℕ :=
  consChunk 288 0x80000000000081547cd3a34f800000000001b373f5f0351f7ffffffffffe097b78a14b7b <|
  consChunk 288 0x800000000000347db63cd1ab7fffffffffff81758a83a9d17fffffffffff98846cf41da3 <|
  consChunk 288 0x7fffffffffffd9ba070da04080000000000017099a4e93af7fffffffffffb51fa0b1de2b <|
  consChunk 288 0x800000000000003f967e8ff77fffffffffffde3415cb081080000000000027260f1a737a <|
  consChunk 288 0x7fffffffffffe4575d287a897ffffffffffff4327aa56a0d800000000000139e08788564 <|
  consChunk 288 0x80000000000000d6fbea33c98000000000000a84be7d4ff88000000000000609bfa0305f <|
  consChunk 288 0x7ffffffffffff89cba6aeccf80000000000016f344d22fbb7ffffffffffff8ea2760d976 <|
  consChunk 288 0x7fffffffffffefdf2d39ab827ffffffffffffc9685bf52a37ffffffffffffd1cefa8c1b4 <|
  consChunk 288 0x8000000001747de2e91ae5858000000001faca34fa1581067ffffffffffffb2103662835 <|
  consChunk 288 0x8000000000573e8715f3c99e80000000008458eb47e4d7598000000000bb5bb2eb361637 <|
  consChunk 288 0x80000000003bb14302a4efb0800000000028620a11dc2b048000000000313e4343dd64c2 <|
  consChunk 288 0x800000000020f8b646916d108000000000015bdeb7319c14800000000002ce798fcd194e <|
  consChunk 288 0x8000000000058a2096ced9a980000000000640fba02c74d180000000006b1c54d8387a4b <|
  consChunk 288 0x80000000000b332bbca1ddc680000000001abb77768b90e48000000000114923098d1dec <|
  consChunk 288 0x800000000015cc773da76dfe800000000005401fef0a6c378000000000062c980b2f5ba5 <|
  consChunk 288 0x800000000016729034e5fcd080000000000b72cd3a5529d68000000000209ec85df11302 <|
  consChunk 288 0x80000000000032d8d918d77f80000000000af4163481c163800000000008e7c87b581b3d <|
  0x8000000000009f5381144df78000000000049878f2c5b46980000000000000076b7d9030

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `974` pass. -/
theorem node0974_first : firstCheck 974 node0974 = true := by
  cega

/-- The fields `13` to `24` of the node `974` pass. -/
theorem node0974_second : fieldsCheck 13 12 974 node0974 = true := by
  cega

/-- The stored value of the node `975`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0975 : ℕ :=
  consChunk 288 0x8000000000007de445459f85800000000001a9a945897d6a7ffffffffffe15eccdcad0d1 <|
  consChunk 288 0x8000000000003338ecf173337fffffffffff84944deee3d37fffffffffff9ab38f069353 <|
  consChunk 288 0x7fffffffffffdaf60305b6ae80000000000016ac3b42520c7fffffffffffb6c696d1be69 <|
  consChunk 288 0x8000000000000072f113b81e7fffffffffffdfa1a55b90c280000000000026b05927e0db <|
  consChunk 288 0x7fffffffffffe582bd182ab17ffffffffffff46dd6a6f4f780000000000013a528cf4f35 <|
  consChunk 288 0x80000000000000665cdc81b48000000000000a64eee1d5028000000000000601191321da <|
  consChunk 288 0x7ffffffffffff8af74357939800000000000161df68d1dee7ffffffffffff908325df9aa <|
  consChunk 288 0x7ffffffffffff0454c0049a17ffffffffffffce6850372087ffffffffffffd15cdc492f1 <|
  consChunk 288 0x80000000016d85e0bd3641c98000000001f202f5ecaac8907ffffffffffffb5c4676de0d <|
  consChunk 288 0x8000000000569b9c478a79378000000000826537d811915b8000000000b7e79b06a67389 <|
  consChunk 288 0x800000000039d02c9f97a984800000000028f4581247b6d08000000000317fb014428b7a <|
  consChunk 288 0x80000000001e87346702bb548000000000012e6c61e13dde800000000003126075fd9c98 <|
  consChunk 288 0x8000000000056840b2c9ab5080000000000666e3708b6db7800000000068e4588e03dc87 <|
  consChunk 288 0x80000000000ad713fad41d7c80000000001a9daa505c6e1e80000000000fb9d460ac0d6d <|
  consChunk 288 0x800000000014acdb193d63cb80000000000517b02268ab7b800000000005c5f417cc996d <|
  consChunk 288 0x800000000016ae5a237d838e80000000000b2508646ee25a8000000000206c265495a8c6 <|
  consChunk 288 0x80000000000031a49745508980000000000b40453e934661800000000008d6daddaf4050 <|
  0x8000000000009df3691eeb068000000000048467c6d36cc2800000000000000748bab668

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `975` pass. -/
theorem node0975_first : firstCheck 975 node0975 = true := by
  cega

/-- The fields `13` to `24` of the node `975` pass. -/
theorem node0975_second : fieldsCheck 13 12 975 node0975 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
