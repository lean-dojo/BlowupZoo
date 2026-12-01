/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0138
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1200` to `1207` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1200` to `1207`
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

* `node1200` to `node1207`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1200_first`, `_second` to `node1207_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1200`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1200 : ℕ :=
  consChunk 288 0x8000000000000021358e2a9280000000000000b15e7f225f7fffffffffffff5f7f5eabe4 <|
  consChunk 288 0x8000000000000019d98316067fffffffffffffdb524b73997fffffffffffffcedf5c238f <|
  consChunk 288 0x7ffffffffffffff11caf9418800000000000000d859d53877fffffffffffffea856cb3b4 <|
  consChunk 288 0x800000000000000750260a117ffffffffffffff8dee95eee800000000000000f23d52951 <|
  consChunk 288 0x7ffffffffffffffadafc32417ffffffffffffffa4574fb4b8000000000000007e0e42fbc <|
  consChunk 288 0x7ffffffffffffffdc605d1f480000000000000070fccfda47fffffffffffffffee085f46 <|
  consChunk 288 0x7fffffffffffffff7ec0d21280000000000000034ca0ded27ffffffffffffffc6b455107 <|
  consChunk 288 0x7ffffffffffffffd7546cb517fffffffffffffff0e05ce817ffffffffffffffb4bb19d59 <|
  consChunk 288 0x800000000000022a95759b358000000000000396ac22513180000000000000002f85632c <|
  consChunk 288 0x800000000000009b4fc01fad80000000000000ada0dd580980000000000000f0a354c5ee <|
  consChunk 288 0x80000000000000cea59f647780000000000000e451b29e16800000000000008fc9170c6a <|
  consChunk 288 0x80000000000000a298043b4d800000000000007e1d81e92f800000000000004667b0a4e2 <|
  consChunk 288 0x80000000000000020634199c80000000000000d059b463f380000000000000023eb3c45a <|
  consChunk 288 0x8000000000000041b85a7dda8000000000000000d505ff78800000000000010c2d1fe59c <|
  consChunk 288 0x80000000000000d43645d0e68000000000000007bb7328f8800000000000006b194262cb <|
  consChunk 288 0x800000000000000091682cfa800000000000006988377e3f800000000000002d977b81f1 <|
  consChunk 288 0x80000000000000127932fe97800000000000002e0798b6a1800000000000005440798053 <|
  0x80000000000015baf779c29980000000000015b3803abdfd8000000000000001b26855dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1200` pass. -/
theorem node1200_first : firstCheck 1200 node1200 = true := by
  cega

/-- The fields `13` to `24` of the node `1200` pass. -/
theorem node1200_second : fieldsCheck 13 12 1200 node1200 = true := by
  cega

/-- The stored value of the node `1201`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1201 : ℕ :=
  consChunk 288 0x80000000000000207fbd3ea080000000000000ae0de280d07fffffffffffff62b905163e <|
  consChunk 288 0x8000000000000019661f8f367fffffffffffffdc156758657fffffffffffffcfc433c751 <|
  consChunk 288 0x7ffffffffffffff15e09c1e3800000000000000d52e9888c7fffffffffffffeb00949543 <|
  consChunk 288 0x80000000000000072ab1190a7ffffffffffffff8f4c627ba800000000000000ecc9185b6 <|
  consChunk 288 0x7ffffffffffffffae372e6bd7ffffffffffffffa63543d568000000000000007aabb1e2f <|
  consChunk 288 0x7ffffffffffffffddb65009d8000000000000006e3edb8c77fffffffffffffffefe01b68 <|
  consChunk 288 0x7fffffffffffffff799bf15a80000000000000034af7ab4b7ffffffffffffffc7fc46dbd <|
  consChunk 288 0x7ffffffffffffffd78c74f447fffffffffffffff139f9d567ffffffffffffffb6d761198 <|
  consChunk 288 0x80000000000001dad75541c88000000000000313ed51f85a80000000000000002897658b <|
  consChunk 288 0x8000000000000085c4e60a778000000000000094dceed1f080000000000000cee13acd6c <|
  consChunk 288 0x80000000000000b03a7ab26980000000000000c40069b6f6800000000000007b4f39f234 <|
  consChunk 288 0x800000000000008bb64873e4800000000000006cbfda6f66800000000000003c95cf35fb <|
  consChunk 288 0x8000000000000001bb11ddba80000000000000b352bd0d528000000000000001f3cf3898 <|
  consChunk 288 0x8000000000000038759946078000000000000000af4a033d80000000000000e66d5c99a2 <|
  consChunk 288 0x80000000000000b691378aa98000000000000006a3e5ff5a800000000000005c5e54a768 <|
  consChunk 288 0x8000000000000000741c9a24800000000000005ae55faf93800000000000002718dd36ca <|
  consChunk 288 0x80000000000000121e3988ca8000000000000027c1ef71558000000000000048a937e87b <|
  0x8000000000001492c4924c9e80000000000015846f52db788000000000000001b18882d0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1201` pass. -/
theorem node1201_first : firstCheck 1201 node1201 = true := by
  cega

/-- The fields `13` to `24` of the node `1201` pass. -/
theorem node1201_second : fieldsCheck 13 12 1201 node1201 = true := by
  cega

/-- The stored value of the node `1202`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1202 : ℕ :=
  consChunk 288 0x800000000000001fd09a4a0480000000000000aacf5f24127fffffffffffff65dcec04d4 <|
  consChunk 288 0x8000000000000018f5a2eba17fffffffffffffdcd2120f067fffffffffffffd0a3a3ffda <|
  consChunk 288 0x7ffffffffffffff19d8356c3800000000000000d20c7270f7fffffffffffffeb76eb8041 <|
  consChunk 288 0x800000000000000706ae86597ffffffffffffff90a5276da800000000000000e78e361b9 <|
  consChunk 288 0x7ffffffffffffffaec399fbb7ffffffffffffffa8077c0578000000000000007773ed3cc <|
  consChunk 288 0x7ffffffffffffffdef55f7e68000000000000006b9db3dba7ffffffffffffffff14dd1df <|
  consChunk 288 0x7fffffffffffffff753c9d6f800000000000000348dd27ce7ffffffffffffffc93b17bbe <|
  consChunk 288 0x7ffffffffffffffd7ca2214a7fffffffffffffff193beadc7ffffffffffffffb8db1a536 <|
  consChunk 288 0x8000000000000194baeb02fe800000000000029f1b4a58a3800000000000000021ecd100 <|
  consChunk 288 0x80000000000000722fff9ce2800000000000007f1e0619b680000000000000b051c90199 <|
  consChunk 288 0x8000000000000095204a851680000000000000a6ce9da607800000000000006944f63c86 <|
  consChunk 288 0x8000000000000077712d75ac800000000000005cfc4d5aa98000000000000033f1b2cd69 <|
  consChunk 288 0x800000000000000178af6f3d80000000000000991b52e56b8000000000000001adbbc6bf <|
  consChunk 288 0x800000000000003020ee570880000000000000008de734ee80000000000000c4b92af3e2 <|
  consChunk 288 0x800000000000009c019354278000000000000005a8c9b13b800000000000004f0adf216c <|
  consChunk 288 0x80000000000000005bc2192d800000000000004db50f38e7800000000000002141eedc08 <|
  consChunk 288 0x8000000000000011c5364bd780000000000000221be1e3a3800000000000003e3ee73c8c <|
  0x8000000000001366515190158000000000001555d45a43648000000000000001b0ab4029

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1202` pass. -/
theorem node1202_first : firstCheck 1202 node1202 = true := by
  cega

/-- The fields `13` to `24` of the node `1202` pass. -/
theorem node1202_second : fieldsCheck 13 12 1202 node1202 = true := by
  cega

/-- The stored value of the node `1203`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1203 : ℕ :=
  consChunk 288 0x800000000000001f27dfb50f80000000000000a7a2885b2c7fffffffffffff68ebc5247d <|
  consChunk 288 0x800000000000001887f3665b7fffffffffffffdd8888de7b7fffffffffffffd17dd43926 <|
  consChunk 288 0x7ffffffffffffff1db303689800000000000000cef3178cf7fffffffffffffebe8a0fcf9 <|
  consChunk 288 0x8000000000000006e40aa4507ffffffffffffff91f9272b8800000000000000e28a60ec5 <|
  consChunk 288 0x7ffffffffffffffaf5500c467ffffffffffffffa9ce4b15c80000000000000074655a302 <|
  consChunk 288 0x7ffffffffffffffe01e718738000000000000006918404137ffffffffffffffff259b3e3 <|
  consChunk 288 0x7fffffffffffffff7199ba81800000000000000346526bea7ffffffffffffffca70f90bc <|
  consChunk 288 0x7ffffffffffffffd80d45ca17fffffffffffffff1ed8dc4a7ffffffffffffffbac71a9f6 <|
  consChunk 288 0x80000000000001575b5a2e7880000000000002374e5dac5580000000000000001b8706f4 <|
  consChunk 288 0x80000000000000608a7e948d800000000000006c21cbf8b08000000000000094e63ad07b <|
  consChunk 288 0x800000000000007d19a7d413800000000000008c9e692c48800000000000005975ab6fee <|
  consChunk 288 0x80000000000000658f5e7ee1800000000000004ec4acb3ed800000000000002c61a098f4 <|
  consChunk 288 0x80000000000000013e70166a8000000000000081911498c480000000000000016bf00c1e <|
  consChunk 288 0x8000000000000028add20a4c80000000000000007044e12f80000000000000a6c420cb4d <|
  consChunk 288 0x800000000000008451519b708000000000000004c897a75b80000000000000430cef6645 <|
  consChunk 288 0x8000000000000000478768b68000000000000041e38400c5800000000000001c092ba4c1 <|
  consChunk 288 0x80000000000000116e1d1ea3800000000000001d0b1e7f1c8000000000000034ee13e6fd <|
  0x8000000000001235f456009480000000000015273459b3098000000000000001afda380b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1203` pass. -/
theorem node1203_first : firstCheck 1203 node1203 = true := by
  cega

/-- The fields `13` to `24` of the node `1203` pass. -/
theorem node1203_second : fieldsCheck 13 12 1203 node1203 = true := by
  cega

/-- The stored value of the node `1204`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1204 : ℕ :=
  consChunk 288 0x800000000000001e84f5dd5e80000000000000a4869e69917fffffffffffff6be68cd9ae <|
  consChunk 288 0x80000000000000181cb5b1a57fffffffffffffde394dd62b7fffffffffffffd253364ac7 <|
  consChunk 288 0x7ffffffffffffff2175b198d800000000000000cbe0f5a117fffffffffffffec561e70f5 <|
  consChunk 288 0x8000000000000006c29a540b7ffffffffffffff934b1ff46800000000000000ddb852cfd <|
  consChunk 288 0x7ffffffffffffffafed275427ffffffffffffffab89ea2fb800000000000000717c49285 <|
  consChunk 288 0x7ffffffffffffffe133c5dc780000000000000066ac6fba97ffffffffffffffff318ba19 <|
  consChunk 288 0x7fffffffffffffff6e9e87768000000000000003434552407ffffffffffffffcb9e08275 <|
  consChunk 288 0x7ffffffffffffffd855fabea7fffffffffffffff2468f7ea7ffffffffffffffbc9ce50d3 <|
  consChunk 288 0x8000000000000121c07feb4380000000000001dbb8ff16c080000000000000001570af10 <|
  consChunk 288 0x8000000000000050d7bd46cc800000000000005b9b828445800000000000007c968236ef <|
  consChunk 288 0x8000000000000067e98bf52c80000000000000755dbd35c8800000000000004ba8b4efa1 <|
  consChunk 288 0x8000000000000055d6e4a7b2800000000000004215cf5ca48000000000000025cb5087e5 <|
  consChunk 288 0x80000000000000010b8e2be8800000000000006c982d59b0800000000000000130ccfd72 <|
  consChunk 288 0x800000000000002210e3e0a1800000000000000056d3939f800000000000008c409801a8 <|
  consChunk 288 0x800000000000006f490ec6ef8000000000000004018047f5800000000000003855de90e9 <|
  consChunk 288 0x800000000000000037360af480000000000000375d34999180000000000000176623def8 <|
  consChunk 288 0x800000000000001118e22c308000000000000018850e63d4800000000000002ca2aea7a0 <|
  0x80000000000011141c21fa3f80000000000014f92f2ea1938000000000000001af08a2ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1204` pass. -/
theorem node1204_first : firstCheck 1204 node1204 = true := by
  cega

/-- The fields `13` to `24` of the node `1204` pass. -/
theorem node1204_second : fieldsCheck 13 12 1204 node1204 = true := by
  cega

/-- The stored value of the node `1205`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1205 : ℕ :=
  consChunk 288 0x800000000000001de70c77ad80000000000000a17aa632c57fffffffffffff6ece7174bf <|
  consChunk 288 0x8000000000000017b3604f467fffffffffffffdee512c6037fffffffffffffd32470ed21 <|
  consChunk 288 0x7ffffffffffffff252750ab6800000000000000c8d38ca987fffffffffffffecbff5835f <|
  consChunk 288 0x8000000000000006a2225ff87ffffffffffffff949f90218800000000000000d910b05a2 <|
  consChunk 288 0x7ffffffffffffffb08f187947ffffffffffffffad3a7fcd88000000000000006eb397d16 <|
  consChunk 288 0x7ffffffffffffffe23889e258000000000000006457872857ffffffffffffffff3a89404 <|
  consChunk 288 0x7fffffffffffffff6c2e656780000000000000033f95cd847ffffffffffffffccc2538b7 <|
  consChunk 288 0x7ffffffffffffffd8a493d057fffffffffffffff29d6b2657ffffffffffffffbe5e7261c <|
  consChunk 288 0x80000000000000f2e9273232800000000000018b8d21e1a380000000000000000fbb1263 <|
  consChunk 288 0x8000000000000043123591de800000000000004d3256a751800000000000006749a48ace <|
  consChunk 288 0x8000000000000055557379848000000000000060f644ddd0800000000000003f9e2c0090 <|
  consChunk 288 0x80000000000000480dabec178000000000000036ebb98aa580000000000000200fd4acaa <|
  consChunk 288 0x8000000000000000df2e5928800000000000005a14cef18a8000000000000000ff21ce94 <|
  consChunk 288 0x800000000000001c3e9555528000000000000000424040678000000000000074e27ad4de <|
  consChunk 288 0x800000000000005cb28848d580000000000000035193d9eb800000000000002ed7a822ef <|
  consChunk 288 0x80000000000000002ab800ee800000000000002e0e7006d9800000000000001350c70920 <|
  consChunk 288 0x8000000000000010c579f11d80000000000000147f5b388380000000000000254909e148 <|
  0x8000000000000fe93c75ad3480000000000014cae990d02b8000000000000001ae480698

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1205` pass. -/
theorem node1205_first : firstCheck 1205 node1205 = true := by
  cega

/-- The fields `13` to `24` of the node `1205` pass. -/
theorem node1205_second : fieldsCheck 13 12 1205 node1205 = true := by
  cega

/-- The stored value of the node `1206`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1206 : ℕ :=
  consChunk 288 0x800000000000001d4d400467800000000000009e7d8dc9ef7fffffffffffff71a4af1957 <|
  consChunk 288 0x80000000000000174b58969b7fffffffffffffdf8c9a031e7fffffffffffffd3f23f061c <|
  consChunk 288 0x7ffffffffffffff28cfce74a800000000000000c5c7fad8e7fffffffffffffed26c5f0d3 <|
  consChunk 288 0x800000000000000682624c857ffffffffffffff95fb9dead800000000000000d48b600e7 <|
  consChunk 288 0x7ffffffffffffffb13e5e0747ffffffffffffffaee02a0c78000000000000006c05a17b5 <|
  consChunk 288 0x7ffffffffffffffe3303af638000000000000006216941967ffffffffffffffff429bfa1 <|
  consChunk 288 0x7fffffffffffffff6a2a408280000000000000033b1e2a287ffffffffffffffcddde30d8 <|
  consChunk 288 0x7ffffffffffffffd8f97f54b7fffffffffffffff2f09a9457ffffffffffffffc00de005e <|
  consChunk 288 0x80000000000000c9e46e43728000000000000145f589be5480000000000000000a7a0e68 <|
  consChunk 288 0x800000000000003722f4255580000000000000408a6464cf8000000000000054d0fbda99 <|
  consChunk 288 0x800000000000004526f156f8800000000000004f433849a6800000000000003511b169d7 <|
  consChunk 288 0x800000000000003bfabf109e800000000000002d38a5a8ca800000000000001b0ab77183 <|
  consChunk 288 0x8000000000000000b886f2c38000000000000049e607077d8000000000000000d813776f <|
  consChunk 288 0x80000000000000172a6ff5e2800000000000000032a2282b800000000000006061cf1801 <|
  consChunk 288 0x800000000000004c5abaf5da8000000000000002b7033ded80000000000000268281c13f <|
  consChunk 288 0x8000000000000000219378448000000000000025e3668fc6800000000000000fc0a495ef <|
  consChunk 288 0x800000000000001073d9394b8000000000000010f04d5622800000000000001eced94891 <|
  0x8000000000000ec7b20b00ef800000000000149cf0596f798000000000000001ad8d15a0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1206` pass. -/
theorem node1206_first : firstCheck 1206 node1206 = true := by
  cega

/-- The fields `13` to `24` of the node `1206` pass. -/
theorem node1206_second : fieldsCheck 13 12 1206 node1206 = true := by
  cega

/-- The stored value of the node `1207`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1207 : ℕ :=
  consChunk 288 0x800000000000001cb6c32546800000000000009b8e55e15a7fffffffffffff746a6843a3 <|
  consChunk 288 0x8000000000000016e41310347fffffffffffffe03093cef57fffffffffffffd4bd4af502 <|
  consChunk 288 0x7ffffffffffffff2c7643a64800000000000000c2bb9cb887fffffffffffffed8b2088b7 <|
  consChunk 288 0x8000000000000006632040b37ffffffffffffff9763dfe01800000000000000d02108419 <|
  consChunk 288 0x7ffffffffffffffb1fe215407ffffffffffffffb07b0a1c0800000000000000696d494f8 <|
  consChunk 288 0x7ffffffffffffffe41df97748000000000000005fe6eae4b7ffffffffffffffff4b913cc <|
  consChunk 288 0x7fffffffffffffff68766cac800000000000000335bc6dbe7ffffffffffffffcef0c1566 <|
  consChunk 288 0x7ffffffffffffffd95524b687fffffffffffffff33ec65a07ffffffffffffffc1ad17d65 <|
  consChunk 288 0x80000000000000a5f1018565800000000000010a1e8cb72f800000000000000005bf8321 <|
  consChunk 288 0x800000000000002ce6538d37800000000000003556a8de1b8000000000000044f48c4b11 <|
  consChunk 288 0x80000000000000372cdc88f1800000000000004011f1918e800000000000002bc5436c8f <|
  consChunk 288 0x80000000000000316a0ee4168000000000000024e3a0b1fd800000000000001697af042b <|
  consChunk 288 0x800000000000000096ff3714800000000000003be499aa978000000000000000bab22644 <|
  consChunk 288 0x8000000000000012c7280f7f800000000000000027366984800000000000004e7d9f6f4c <|
  consChunk 288 0x800000000000003e13b8afe78000000000000002304ea734800000000000001f44126690 <|
  consChunk 288 0x80000000000000001acce7b2800000000000001ec87c3dcc800000000000000cac9fd0d2 <|
  consChunk 288 0x800000000000001023f51d82800000000000000dcf24d4c1800000000000001923d870b0 <|
  0x8000000000000da226a03fff800000000000146ec0876baf8000000000000001ace27b83

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1207` pass. -/
theorem node1207_first : firstCheck 1207 node1207 = true := by
  cega

/-- The fields `13` to `24` of the node `1207` pass. -/
theorem node1207_second : fieldsCheck 13 12 1207 node1207 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
