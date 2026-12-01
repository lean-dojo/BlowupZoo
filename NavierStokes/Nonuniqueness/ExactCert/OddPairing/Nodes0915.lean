/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0903
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7320` to `7327` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7320` to `7327`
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

* `node7320` to `node7327`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7320_first`, `_second` to `node7327_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7320`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7320 : ℕ :=
  consChunk 288 0x7fffffffffffed9ea79ddedc7fffffffffffcb7040973a0b800000000000375f3afb4ebf <|
  consChunk 288 0x7ffffffffffff40946a50fca8000000000000d9d858f91be8000000000000844c7b6e463 <|
  consChunk 288 0x8000000000000608879e7bfa7ffffffffffffd7ce4fbe535800000000000030c096ec7d5 <|
  consChunk 288 0x80000000000000a978e7155a8000000000000192804247877ffffffffffff96c370b281a <|
  consChunk 288 0x800000000000033b64c9dfe2800000000000017c24b6228c7ffffffffffffceb896e7116 <|
  consChunk 288 0x7fffffffffffff1e01f9759b7ffffffffffffda0fa92d28a80000000000000d5ad9a17c0 <|
  consChunk 288 0x7ffffffffffffebc4a0a19997fffffffffffff9dd1b2453880000000000001c80d26135e <|
  consChunk 288 0x8000000000000196536e71987fffffffffffff7d883bcf5180000000000001b7361046a6 <|
  consChunk 288 0x80000004e6da6a6b75d79290800000035ef6dca8771d5ed27ffffffffffffe51efa7ba44 <|
  consChunk 288 0x80000000a559ce37527987d080000000c2ec7c86313fc45b80000001e308dec494329347 <|
  consChunk 288 0x8000000007347aacd37e20f9800000002eda468ec591ae4080000000638320d1b7d8dfae <|
  consChunk 288 0x80000000091c2ed391603d4d800000001650771d23a83b8180000000289c6ecb89e8bea2 <|
  consChunk 288 0x80000000034c8d250b5b140a80000000084f21eec8590a8980000000030393fc3d67fc74 <|
  consChunk 288 0x800000000418792bcf39757b8000000000322026c5f6294f800000000595c41d66a0216d <|
  consChunk 288 0x80000000021f8d16f38c5c2b8000000001a4a697aa2b1a03800000000082ec49cdbf8a59 <|
  consChunk 288 0x80000000002a0a9b2f1872548000000002949988462d5ea3800000000029d7d8b34144b4 <|
  consChunk 288 0x800000000000007141ab40ae80000000002753a588bd53b18000000000e5fe58f8e1a799 <|
  0x80000000000fdb0f9351f15b80000000000ff47f7c3036d0800000000000000061348fe6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7320` pass. -/
theorem node7320_first : firstCheck 7320 node7320 = true := by
  cega

/-- The fields `13` to `24` of the node `7320` pass. -/
theorem node7320_second : fieldsCheck 13 12 7320 node7320 = true := by
  cega

/-- The stored value of the node `7321`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7321 : ℕ :=
  consChunk 288 0x7fffffffffffee102c96cabb7fffffffffffccd993cfc7a280000000000036515b80ce33 <|
  consChunk 288 0x7ffffffffffff449588ce6df8000000000000d2c6bba4d9b800000000000080125eb4529 <|
  consChunk 288 0x80000000000005ca583161467ffffffffffffd99244605e480000000000002f99941968f <|
  consChunk 288 0x80000000000000adde6239a18000000000000190a831f56f7ffffffffffff98a6c660393 <|
  consChunk 288 0x8000000000000328b691d7358000000000000173dc91c12f7ffffffffffffd12b678569f <|
  consChunk 288 0x7fffffffffffff2c4e6385717ffffffffffffda9e2eb643f80000000000000dc75e1957d <|
  consChunk 288 0x7ffffffffffffec9d64040d57fffffffffffffb09074567580000000000001c3a7a9af18 <|
  consChunk 288 0x8000000000000196e015c0407fffffffffffff71b3a899f980000000000001a667e0ca6b <|
  consChunk 288 0x80000004de536c28342f1ec9800000035c8eb6278924e6f77ffffffffffffe616cb2a499 <|
  consChunk 288 0x80000000a45eeed147becf3380000000c276a8659486251780000001e26b545e15f91334 <|
  consChunk 288 0x8000000007257a9c38f3afad800000002eb57084ae7a2d1b800000006380b1bb96de2bce <|
  consChunk 288 0x800000000912c3bb7c24023d80000000165fe97ca6937b27800000002857dba586b6cb34 <|
  consChunk 288 0x80000000034a41a83a2e726080000000083b85efbfb3b0fe8000000002fca952ccbd0ea8 <|
  consChunk 288 0x800000000418bc0e4f18aa498000000000318cb8504a31fc80000000059ae05e0cdd5319 <|
  consChunk 288 0x800000000216cb3a60393c428000000001a4e36cd27ff69a80000000008183e5c3d7ddc8 <|
  consChunk 288 0x8000000000294023e2f0547a800000000295ec003a7591d9800000000028800ba58e540c <|
  consChunk 288 0x800000000000006e74f7e05c800000000026800239edaab48000000000e764a3a4d1f586 <|
  0x80000000000fc58c694e2d1680000000000fdeee38e032db80000000000000005fa8a3bc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7321` pass. -/
theorem node7321_first : firstCheck 7321 node7321 = true := by
  cega

/-- The fields `13` to `24` of the node `7321` pass. -/
theorem node7321_second : fieldsCheck 13 12 7321 node7321 = true := by
  cega

/-- The stored value of the node `7322`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7322 : ℕ :=
  consChunk 288 0x7fffffffffffee7b6429b6067fffffffffffce33cc68f2fb800000000000354cfa418b81 <|
  consChunk 288 0x7ffffffffffff486c0b9e6218000000000000cc0a38998b780000000000007c1d81e50c5 <|
  consChunk 288 0x800000000000058f10d4c6997ffffffffffffdb3d82de4bc80000000000002e91fb4d1b6 <|
  consChunk 288 0x80000000000000b14f361939800000000000018fb33816ed7ffffffffffff9a7df27582a <|
  consChunk 288 0x800000000000031635f233a0800000000000016c22df37e37ffffffffffffd382d34e990 <|
  consChunk 288 0x7fffffffffffff3abf8d720a7ffffffffffffdb256ad41a080000000000000e299593781 <|
  consChunk 288 0x7ffffffffffffed76678fc057fffffffffffffc1e593c75480000000000001bf6bf0ba5d <|
  consChunk 288 0x8000000000000197895e7e2e7fffffffffffff66dfd2aaac8000000000000195c2d2d459 <|
  consChunk 288 0x80000004d5d8ffe141619e2c800000035a35d962da99fe2e7ffffffffffffe7105396219 <|
  consChunk 288 0x80000000a363d346d1bfc71680000000c1ffb21779a4e93980000001e1c80bb863a9c4be <|
  consChunk 288 0x80000000071698edb262116d800000002e912461b9c36aed80000000637ca4f684f80d7a <|
  consChunk 288 0x800000000909d32eba34e34c80000000166ec79943eef6ad800000002812ba1d81860e35 <|
  consChunk 288 0x800000000347fb01ef55a4cc800000000827a9bdd4cddc688000000002f5d21338c08c37 <|
  consChunk 288 0x80000000041922041e005a9380000000003100984c504cef80000000059f9ef1e917d280 <|
  consChunk 288 0x80000000020e12921c593ac78000000001a520f6db5e93c98000000000802f09a77c3935 <|
  consChunk 288 0x800000000028836802b5d6c7800000000296fbf1452d5a6e8000000000272ec9dbe9700d <|
  consChunk 288 0x800000000000006bbc11a3bb8000000000259fcdd77e93f28000000000e8efbd74be84c8 <|
  0x80000000000fafe80523e04280000000000fc939e25383fc80000000000000005e20c40a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7322` pass. -/
theorem node7322_first : firstCheck 7322 node7322 = true := by
  cega

/-- The fields `13` to `24` of the node `7322` pass. -/
theorem node7322_second : fieldsCheck 13 12 7322 node7322 = true := by
  cega

/-- The stored value of the node `7323`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7323 : ℕ :=
  consChunk 288 0x7fffffffffffeee094ea56f37fffffffffffcf7f80ad9ec58000000000003451b4676cdc <|
  consChunk 288 0x7ffffffffffff4c19a9b575e8000000000000c59f577cda18000000000000786ab2518cf <|
  consChunk 288 0x8000000000000556960b5e837ffffffffffffdcd10cf225b80000000000002da7efdc8c7 <|
  consChunk 288 0x80000000000000b3d91e8c9b800000000000018f8e5751727ffffffffffff9c4966b77da <|
  consChunk 288 0x8000000000000303e48647988000000000000164f0ae1b157ffffffffffffd5bf93a33cd <|
  consChunk 288 0x7fffffffffffff49492fdc387ffffffffffffdba5fa0bec480000000000000e81ce0a1ab <|
  consChunk 288 0x7ffffffffffffee4f2613f6f7fffffffffffffd1dc2a582580000000000001bb57d28e68 <|
  consChunk 288 0x800000000000019844d52e9c7fffffffffffff5d062998b380000000000001854b3bc27c <|
  consChunk 288 0x80000004cd6bfca067e2a2a88000000357ec90dd2a2102117ffffffffffffe80ad451801 <|
  consChunk 288 0x80000000a268a13beabb55c180000000c187c2ad72c2931f80000001e11f6e71e70c10ad <|
  consChunk 288 0x800000000707d6ea0e2a0e84800000002e6d6c6dea6cb01380000000637709b1cf6fbc45 <|
  consChunk 288 0x8000000009015ebf8bc0612a80000000167d0e66f0bae4ad8000000027cd1a322d23b3b3 <|
  consChunk 288 0x800000000345b9eea4d0acee800000000813947e298813628000000002ef10032b4cba59 <|
  consChunk 288 0x800000000419a9fc4f409fdd8000000000307ba9043c1ea48000000005a3fd2162385488 <|
  consChunk 288 0x8000000002056700fc15bf378000000001a55f4d3df20f4680000000007eee6c43b1c752 <|
  consChunk 288 0x800000000027d3f564af6d63800000000297c7c612469a5b800000000025e4b70adbe37d <|
  consChunk 288 0x80000000000000691660bf8b800000000024b3e97a36c5e78000000000ea9eb0b963fcb6 <|
  0x80000000000f9a24ff86fff880000000000fb365262279fa80000000000000005c9cfef2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7323` pass. -/
theorem node7323_first : firstCheck 7323 node7323 = true := by
  cega

/-- The fields `13` to `24` of the node `7323` pass. -/
theorem node7323_second : fieldsCheck 13 12 7323 node7323 = true := by
  cega

/-- The stored value of the node `7324`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7324 : ℕ :=
  consChunk 288 0x7fffffffffffef40021a285a7fffffffffffd0bd4157e5dd800000000000335f2bbfd147 <|
  consChunk 288 0x7ffffffffffff4f9ffd5feb08000000000000bf82cb573fb800000000000074f6e9eb5bc <|
  consChunk 288 0x8000000000000520cdd9f2e87ffffffffffffde4dd872c0e80000000000002cd9b7006f3 <|
  consChunk 288 0x80000000000000b58908d5cb8000000000000190281ce6547ffffffffffff9e098435395 <|
  consChunk 288 0x80000000000002f1c45f84db800000000000015e3f3fc0577ffffffffffffd7e259c1f24 <|
  consChunk 288 0x7fffffffffffff57e00f7bb77ffffffffffffdc206bceaa780000000000000ed059ef4ff <|
  consChunk 288 0x7ffffffffffffef271f76e667fffffffffffffe07f30306980000000000001b7693661c6 <|
  consChunk 288 0x800000000000019908c8ece47fffffffffffff541f9922508000000000000175058cb038 <|
  consChunk 288 0x80000004c50d46f1b6cb2e6f8000000355b333363578830b7ffffffffffffe90599e74a5 <|
  consChunk 288 0x80000000a16d82a4fbbe771a80000000c10f083c228e7e5c80000001e071efc6aa9a10e8 <|
  consChunk 288 0x8000000006f93623fc3f6245800000002e4a54719874579f80000000636ff2db3b78ed4e <|
  consChunk 288 0x8000000008f96860978e8ae180000000168abc3b96135bd88000000027870d753aaa8d97 <|
  consChunk 288 0x8000000003437f2b77507c948000000007ff4dc746ebcc458000000002e864f453ab7abb <|
  consChunk 288 0x80000000041a53038492f89380000000002ffdc558aa2e348000000005a7f8c02b79634b <|
  consChunk 288 0x8000000001fccc5ee9dea4818000000001a59e8d178f7b7d80000000007dc2c77acdd6f8 <|
  consChunk 288 0x800000000027314462ae7c5e8000000002984e3614b1f4f1800000000024a27ff89ef72a <|
  consChunk 288 0x800000000000006683520d4a800000000023bd40a2b35b628000000000ec708172d1befa <|
  0x80000000000f8445d764757d80000000000f9d72977752a180000000000000005b1d6164

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7324` pass. -/
theorem node7324_first : firstCheck 7324 node7324 = true := by
  cega

/-- The fields `13` to `24` of the node `7324` pass. -/
theorem node7324_second : fieldsCheck 13 12 7324 node7324 = true := by
  cega

/-- The stored value of the node `7325`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7325 : ℕ :=
  consChunk 288 0x7fffffffffffef99eb69c92f7fffffffffffd1ed995545d5800000000000327506e9e191 <|
  consChunk 288 0x7ffffffffffff53008137f468000000000000b9b175a38ce800000000000071bf52875f7 <|
  consChunk 288 0x80000000000004ed9ff077837ffffffffffffdfb4ce4f1f280000000000002c25ba11dd3 <|
  consChunk 288 0x80000000000000b66b00f432800000000000019170b4d27c7ffffffffffff9fbe992e11a <|
  consChunk 288 0x80000000000002dfd816372180000000000001580806ea7e7ffffffffffffd9ebcce102b <|
  consChunk 288 0x7fffffffffffff667a08c4327ffffffffffffdc95421481280000000000000f159079a47 <|
  consChunk 288 0x7ffffffffffffeffdd817e867fffffffffffffedd963cb2980000000000001b39e12f641 <|
  consChunk 288 0x8000000000000199cc4e1bdb7fffffffffffff4c248bba7c8000000000000164f653aff5 <|
  consChunk 288 0x80000004bcbdcd044751fd2380000003538a20357d6754db7ffffffffffffe9fffd4c035 <|
  consChunk 288 0x80000000a072a491ac9960f480000000c095b3ec22b528c080000001dfc009729d1c449c <|
  consChunk 288 0x8000000006eab85f3ade7d06800000002e27e8ff986cde5e80000000636776412f52e8d9 <|
  consChunk 288 0x8000000008f1f22db28fa828800000001697d09c21b714de800000002740a68c8808e8fb <|
  consChunk 288 0x8000000003414b74fe65270e8000000007eadd7b407efe3a8000000002e1d2b0591a5ca3 <|
  consChunk 288 0x80000000041b1c3a46ac3f7e80000000002f86c4325337c48000000005ab901fe1281a48 <|
  consChunk 288 0x8000000001f446684c07f3058000000001a5ded7d0a7f02980000000007cacd03784e998 <|
  consChunk 288 0x8000000000269abc17d1da158000000002988e40fb4136d280000000002368dc5f653cdc <|
  consChunk 288 0x80000000000000640256e9d8800000000022bcc69584df248000000000ee642b95633027 <|
  0x80000000000f6e4cf077696280000000000f8764ada7c413800000000000000059a1f724

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7325` pass. -/
theorem node7325_first : firstCheck 7325 node7325 = true := by
  cega

/-- The fields `13` to `24` of the node `7325` pass. -/
theorem node7325_second : fieldsCheck 13 12 7325 node7325 = true := by
  cega

/-- The stored value of the node `7326`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7326 : ℕ :=
  consChunk 288 0x7fffffffffffefee8d23b4847fffffffffffd3110df5c36a8000000000003192f11e65d2 <|
  consChunk 288 0x7ffffffffffff563c923d7e88000000000000b42863ece8780000000000006ec143474fa <|
  consChunk 288 0x80000000000004bcf58ee7d97ffffffffffffe106cb26d1f80000000000002b8a8440c0c <|
  consChunk 288 0x80000000000000b68a3df8bb800000000000019359ce28e17ffffffffffffa168e2b590c <|
  consChunk 288 0x80000000000002ce22b7b2bc800000000000015244a890d07ffffffffffffdbdc8ae189e <|
  consChunk 288 0x7fffffffffffff750e00a6807ffffffffffffdd04f22f5fa80000000000000f51ccf2c74 <|
  consChunk 288 0x7fffffffffffff0d2d90f21e7ffffffffffffff9f54a511480000000000001aff46f1a69 <|
  consChunk 288 0x800000000000019a8739eaa27fffffffffffff450cfae63d800000000000015522308c3b <|
  consChunk 288 0x80000004b47e7f0d542087a6800000035171bae0e39bb46f7ffffffffffffeaf9638e05b <|
  consChunk 288 0x800000009f7835140f14e0d980000000c01bf74254398ab480000001df0a36f60bc491ac <|
  consChunk 288 0x8000000006dc5f6bb3a63e58800000002e0636856e3d522080000000635dab0f0e5b1638 <|
  consChunk 288 0x8000000008eafe26e24320ef8000000016a44bcb94562dd08000000026f9f8688f6e9242 <|
  consChunk 288 0x80000000033f1f84f41875888000000007d64b8c097586f28000000002db5ae3d1c189cc <|
  consChunk 288 0x80000000041c04c36486a3a580000000002f167b1425cae38000000005aec1f0bf8ab7cb <|
  consChunk 288 0x8000000001ebd8aaa3e3d6978000000001a620508927cd1680000000007bad30bf2835f4 <|
  consChunk 288 0x8000000000260fb66febce838000000002988725345eeb03800000000022388e637496e0 <|
  consChunk 288 0x800000000000006192e514b6800000000021b375ef9c649a8000000000f0789f202cc47f <|
  0x80000000000f583c925cebbc80000000000f713dc34cd0c98000000000000000582acad7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7326` pass. -/
theorem node7326_first : firstCheck 7326 node7326 = true := by
  cega

/-- The fields `13` to `24` of the node `7326` pass. -/
theorem node7326_second : fieldsCheck 13 12 7326 node7326 = true := by
  cega

/-- The stored value of the node `7327`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7327 : ℕ :=
  consChunk 288 0x7ffffffffffff03e20b264557fffffffffffd4281f780cdd80000000000030b8999eaf69 <|
  consChunk 288 0x7ffffffffffff595576628d58000000000000aee4c8b3cfd80000000000006bfa38ee17a <|
  consChunk 288 0x800000000000048eb92f0ec37ffffffffffffe244a14bcc080000000000002b06bc5d30e <|
  consChunk 288 0x80000000000000b5f14956078000000000000195d65633667ffffffffffffa3089199156 <|
  consChunk 288 0x80000000000002bca7969d23800000000000014ceefd8ee77ffffffffffffddb52b4677b <|
  consChunk 288 0x7fffffffffffff8393bdf9c17ffffffffffffdd6fe6aa4cf80000000000000f856d2ab21 <|
  consChunk 288 0x7fffffffffffff1a5b12c42d8000000000000004dd4546a380000000000001ac6a62da6e <|
  consChunk 288 0x800000000000019b321780607fffffffffffff3ed08b877480000000000001458dbee1ec <|
  consChunk 288 0x80000004ac5045a2815c583d800000034f6a61ed9447933e7ffffffffffffebf13cdebe9 <|
  consChunk 288 0x800000009e7e60bbe4c9605f80000000bfa2013784584b5580000001de50f03e906917e3 <|
  consChunk 288 0x8000000006ce2cfd074f3c42800000002de54855c0b30250800000006352a7f733924d02 <|
  consChunk 288 0x8000000008e48dec587696528000000016b02e34a7b577a08000000026b3155d5bfd1623 <|
  consChunk 288 0x80000000033cfc0f2427132f8000000007c19fb7598d62cf8000000002d4ff0d0854ff4a <|
  consChunk 288 0x80000000041d0bae2e520d5480000000002eacbf2c5c3bcc8000000005b18d17aa3733c9 <|
  consChunk 288 0x8000000001e38672d7fd7bcf8000000001a66318d829752b80000000007ac4862edcff7b <|
  consChunk 288 0x8000000000258f8353dc4fbf8000000002983853ef8d917b800000000021125f96b7c816 <|
  consChunk 288 0x800000000000005f34768fee800000000020a2521022d5678000000000f2acbac3208405 <|
  0x80000000000f4216e882eb0a80000000000f5b001635d67d800000000000000056cf628e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7327` pass. -/
theorem node7327_first : firstCheck 7327 node7327 = true := by
  cega

/-- The fields `13` to `24` of the node `7327` pass. -/
theorem node7327_second : fieldsCheck 13 12 7327 node7327 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
