/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0867
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7032` to `7039` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7032` to `7039`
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

* `node7032` to `node7039`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7032_first`, `_second` to `node7039_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7032`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7032 : ℕ :=
  consChunk 288 0x80000000000050de5cf71c2f8000000000007a1e940fb32d7fffffffffffef41784d12dd <|
  consChunk 288 0x800000000000308c4b874f277fffffffffffdb03eae3f1557fffffffffffc494e311aa09 <|
  consChunk 288 0x7fffffffffffdce628ebcd32800000000000119a4e057ef37ffffffffffff47575160aa5 <|
  consChunk 288 0x8000000000000ce592f133e07fffffffffffe6f46f786a308000000000000293c3c4f5f8 <|
  consChunk 288 0x7fffffffffffeb59734887f77ffffffffffff8bf7def789b7ffffffffffff879e9e1fe08 <|
  consChunk 288 0x800000000000098121b0e6d28000000000000689226c2ee97ffffffffffffaab45dd30b2 <|
  consChunk 288 0x80000000000001dcec1c99738000000000000ca9024b6b7f7ffffffffffffcf8a591648c <|
  consChunk 288 0x7ffffffffffffb097f4977b97ffffffffffff6e4ba1c0fa67ffffffffffffd2e73968b97 <|
  consChunk 288 0x800000038ab966887e1e71db80000001d9eeab1151e99e6c7ffffffffffff70ac1187c41 <|
  consChunk 288 0x8000000090eee56a51d888cf800000007b25b0bcc775a869800000016abdcf08b212c990 <|
  consChunk 288 0x8000000004310c13d43c17b48000000032fff710c7a0884e800000003343c3ef7c7afb1e <|
  consChunk 288 0x800000000a646530a49432d68000000010e86fc5185d6ab7800000001650feae690ded02 <|
  consChunk 288 0x8000000001d68e9405c33a098000000006eadc62296d867c80000000005578c0e4ae5f15 <|
  consChunk 288 0x8000000002705b9d998f0d4c800000000091b5adcf0ac2598000000004780bc621e17eae <|
  consChunk 288 0x80000000022d0e31d31cb0bf8000000000c27f21c2e989f08000000000bcb83b774de3d7 <|
  consChunk 288 0x80000000001e1ee45510b0308000000001170728499245988000000000b7005e461adb62 <|
  consChunk 288 0x8000000000001697aa55d66180000000001d1806292c478080000000011301e5ac56a03c <|
  0x80000000000e5ef3bd6fea2f80000000000f42a03162a13d800000000000000409908930

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7032` pass. -/
theorem node7032_first : firstCheck 7032 node7032 = true := by
  cega

/-- The fields `13` to `24` of the node `7032` pass. -/
theorem node7032_second : fieldsCheck 13 12 7032 node7032 = true := by
  cega

/-- The stored value of the node `7033`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7033 : ℕ :=
  consChunk 288 0x8000000000004aa2b324f27e8000000000006f1e1a34736c7ffffffffffffbc300b0e881 <|
  consChunk 288 0x8000000000002f35bab41b807fffffffffffdfebb63454487fffffffffffc7765070bf8f <|
  consChunk 288 0x7fffffffffffddd8747cf52180000000000011a5e01e3eb27ffffffffffff7d766deea62 <|
  consChunk 288 0x8000000000000df3f68e825a7fffffffffffe7ff172fef7c80000000000000bc9e793bc9 <|
  consChunk 288 0x7fffffffffffebd77286c6c07ffffffffffff8f1a467dd5b7ffffffffffff6bbff13dab9 <|
  consChunk 288 0x8000000000000a4df270b56e80000000000006421d9473c37ffffffffffff9ad0a5f81ab <|
  consChunk 288 0x80000000000002d2aa4d62058000000000000c1c23fddf067ffffffffffffd1436c0c972 <|
  consChunk 288 0x7ffffffffffffb9188e0f67a7ffffffffffff61118a93df57ffffffffffffd59935dcd13 <|
  consChunk 288 0x80000003f9dbfcec213b8e948000000217f4725bc3e612a07ffffffffffff65cc76d1647 <|
  consChunk 288 0x80000000a20edd787e35a39f8000000089b5a826f945dbbf80000001948a1767c7fd57b7 <|
  consChunk 288 0x8000000004bc34726bfbccf28000000038e572c592fb585680000000394d645ed974bb30 <|
  consChunk 288 0x800000000b956a0a24b8cf2a8000000012dbb433e87a81468000000018f196725548d413 <|
  consChunk 288 0x800000000210ba515640d9728000000007a6e33c72532ce48000000000622918d941d62e <|
  consChunk 288 0x8000000002bb583e3140c41c80000000009df63c8d103b2c8000000004fee0b05ba4f3d1 <|
  consChunk 288 0x80000000026dc96b969feb358000000000dae501dec767a58000000000cc4280534b3552 <|
  consChunk 288 0x80000000001f7d02f08261d8800000000136e7d73dbde1de8000000000c641853385fcad <|
  consChunk 288 0x800000000000177db4cb4cdf80000000001ef2788b0d8b3e8000000001342f96dc38ba1f <|
  0x80000000000f19cc5800d6b980000000001007aa089c71c7800000000000000425487bd1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7033` pass. -/
theorem node7033_first : firstCheck 7033 node7033 = true := by
  cega

/-- The fields `13` to `24` of the node `7033` pass. -/
theorem node7033_second : fieldsCheck 13 12 7033 node7033 = true := by
  cega

/-- The stored value of the node `7034`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7034 : ℕ :=
  consChunk 288 0x800000000000432a0af67fd680000000000061e34d3dec3f8000000000000a07918ab79a <|
  consChunk 288 0x8000000000002d6842139b627fffffffffffe5aa940d43727fffffffffffcb17ceea781e <|
  consChunk 288 0x7fffffffffffdf1cd4efed13800000000000119471907da57ffffffffffffbba5d467be4 <|
  consChunk 288 0x8000000000000f0bb3d4193b7fffffffffffe94c1c8ad9db7ffffffffffffea13a971ac6 <|
  consChunk 288 0x7fffffffffffec80870f957b7ffffffffffff936e6424d9a7ffffffffffff4ce8560dd90 <|
  consChunk 288 0x8000000000000b27f8e49fc780000000000005e51765ca667ffffffffffff899232b14e5 <|
  consChunk 288 0x80000000000003e11450a2438000000000000b6e1e5341337ffffffffffffd39abf03d01 <|
  consChunk 288 0x7ffffffffffffc2fbe84c5b77ffffffffffff53285637fa17ffffffffffffd91a5d26b58 <|
  consChunk 288 0x800000047a39b3ab289e4052800000025f0814f3ebadb57c7ffffffffffff5a661b0227e <|
  consChunk 288 0x80000000b5a4c646ba44e7d7800000009a90524cbf2cd0ce80000001c462df796971feec <|
  consChunk 288 0x80000000055fbea23d905e3f800000003f9cd2e4c0db544780000000404db70f5efc6ae2 <|
  consChunk 288 0x800000000cf56ea171071b3e800000001514de2ec18900ac800000001bfcbd072eff15e3 <|
  consChunk 288 0x80000000025419a76e04b5be80000000087ac29224475a90800000000071e50fe64738cb <|
  consChunk 288 0x80000000031217e0e82063d58000000000ab4de4e7c7765580000000059aef62c77a6de2 <|
  consChunk 288 0x8000000002b82e483a33b9668000000000f729c4ac56a1f08000000000dd52051abbcd2e <|
  consChunk 288 0x800000000020eb8b8c91aeae80000000015bc946eab48fb78000000000d71b0ce6a894fe <|
  consChunk 288 0x8000000000001869d856fbf5800000000020edc7fa4d031080000000015a1ae7fc15bb02 <|
  0x80000000000fdda6516ec282800000000010d5ea0cdab770800000000000000441a9a862

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7034` pass. -/
theorem node7034_first : firstCheck 7034 node7034 = true := by
  cega

/-- The fields `13` to `24` of the node `7034` pass. -/
theorem node7034_second : fieldsCheck 13 12 7034 node7034 = true := by
  cega

/-- The stored value of the node `7035`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7035 : ℕ :=
  consChunk 288 0x8000000000003a5ae7ee6021800000000000523f1ea49d7c8000000000001a2f6b107fcc <|
  consChunk 288 0x8000000000002b18fc962ccd7fffffffffffec51198d41497fffffffffffcf8a2b63a9bd <|
  consChunk 288 0x7fffffffffffe0bac9b97b1b8000000000001162e9a012ec8000000000000027c5b88cbc <|
  consChunk 288 0x800000000000102c6341bc6b7fffffffffffeae12e6210f27ffffffffffffc3cad248cdc <|
  consChunk 288 0x7fffffffffffed588b0418a27ffffffffffff9910fd9e2b57ffffffffffff2aea374010a <|
  consChunk 288 0x8000000000000c0f9993fac4800000000000056ff671fbaf7ffffffffffff76e9b6b33ea <|
  consChunk 288 0x800000000000050961cc31848000000000000a9c48e65a9b7ffffffffffffd69f3992a87 <|
  consChunk 288 0x7ffffffffffffce597a1a00b7ffffffffffff4490d765b597ffffffffffffdd80230cd33 <|
  consChunk 288 0x800000050e2dab4bcc8d62e080000002b040a504b726659e7ffffffffffff4e79e1fc658 <|
  consChunk 288 0x80000000cbff9a5a97e664a080000000ae09901a9e59ac9c80000001fb102af374662407 <|
  consChunk 288 0x80000000061f9f7ee0bb68fb80000000473f44626c1e20df800000004868f610b1fef2fb <|
  consChunk 288 0x800000000e8ae782edcd9f3e80000000179c7f0295202122800000001f81e4135e02ca10 <|
  consChunk 288 0x8000000002a200bed8fdabb980000000096906fb2aa123e8800000000085603977a28ea5 <|
  consChunk 288 0x8000000003764ee4b9032c518000000000b9c5e1c63fb2d680000000064f336867da8e1c <|
  consChunk 288 0x80000000030d79c4245edff0800000000117dc733e607c2d8000000000f0053d8e7b73a5 <|
  consChunk 288 0x8000000000226c7b8ba0d05a80000000018669b3461a0c9d8000000000e9a6693de4dcd6 <|
  consChunk 288 0x800000000000195bdae9945580000000002309e34cb6389280000000018551c7aa22a89e <|
  0x800000000010b31c2e23ee2a800000000011ad2faef20dd380000000000000045eb1df97

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7035` pass. -/
theorem node7035_first : firstCheck 7035 node7035 = true := by
  cega

/-- The fields `13` to `24` of the node `7035` pass. -/
theorem node7035_second : fieldsCheck 13 12 7035 node7035 = true := by
  cega

/-- The stored value of the node `7036`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7036 : ℕ :=
  consChunk 288 0x800000000000301bc1e9146080000000000040026b03481f8000000000002c5a9673e19e <|
  consChunk 288 0x800000000000283cf34298ae7ffffffffffff3efdaf136e07fffffffffffd4de43b3d11b <|
  consChunk 288 0x7fffffffffffe2b9e2e9bb2b800000000000110e29fb838180000000000005290590d8eb <|
  consChunk 288 0x800000000000115592612ec67fffffffffffecc4083e07c77ffffffffffff98a154d2dd6 <|
  consChunk 288 0x7fffffffffffee6360bcde6d7ffffffffffffa01f04431cf7ffffffffffff0598e06e56f <|
  consChunk 288 0x8000000000000d052e0f7d8980000000000004e09a4234227ffffffffffff62c892102a1 <|
  consChunk 288 0x800000000000064cbce9f31d80000000000009a3fc45b3c77ffffffffffffda5fc766d10 <|
  consChunk 288 0x7ffffffffffffdb48169cd227ffffffffffff354cfecc31a7ffffffffffffe2e08ac7b14 <|
  consChunk 288 0x80000005b83fb1334027961b800000030cc3224fe529db897ffffffffffff42099debbbe <|
  consChunk 288 0x80000000e5735823c2a857b580000000c47c4e3e1a103661800000023968181619cf43ba <|
  consChunk 288 0x8000000007003671f7f699d3800000004fe760508cb2f8838000000051c6959ee4574674 <|
  consChunk 288 0x80000000105cc14bb8403ae6800000001a7bb0b8e52d78c6800000002391d13b2cdc2116 <|
  consChunk 288 0x8000000002fbe23214893da2800000000a74575941f6b81880000000009d6e07e8cb425d <|
  consChunk 288 0x8000000003e9d9e7a87c63ec8000000000c9648772ceba0280000000071ee12994a1623a <|
  consChunk 288 0x80000000036efa2c4d60289680000000013d9940c23b4b328000000001047ac14ae1e9d0 <|
  consChunk 288 0x80000000002402fbaa0876518000000001b79a802f2ad5fb8000000000fdfa3b510a51d5 <|
  consChunk 288 0x8000000000001a537a410de8800000000025466e8d6b8cea8000000001b667d43ac6b8a2 <|
  0x800000000011957232632d118000000000128d2cb0f8a23980000000000000047c5d7f72

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7036` pass. -/
theorem node7036_first : firstCheck 7036 node7036 = true := by
  cega

/-- The fields `13` to `24` of the node `7036` pass. -/
theorem node7036_second : fieldsCheck 13 12 7036 node7036 = true := by
  cega

/-- The stored value of the node `7037`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7037 : ℕ :=
  consChunk 288 0x8000000000002453339b5d8c8000000000002afe55d0535980000000000040a8a8876e37 <|
  consChunk 288 0x80000000000024c932ea45587ffffffffffffc974d53bfd37fffffffffffdb24e507a9a0 <|
  consChunk 288 0x7fffffffffffe521b2ec8ddb800000000000109315914d248000000000000ac768cc3c08 <|
  consChunk 288 0x8000000000001286c5181b097fffffffffffeefa681a8ced7ffffffffffff684a62c88c6 <|
  consChunk 288 0x7fffffffffffefa4eb7dd01d7ffffffffffffa8b55dc65c97fffffffffffedcc8d93a268 <|
  consChunk 288 0x8000000000000e0903ca02248000000000000434def467da7ffffffffffff4d20f28a0a7 <|
  consChunk 288 0x80000000000007ac3f3740708000000000000882976ff9b57ffffffffffffdeeb3adcc4c <|
  consChunk 288 0x7ffffffffffffe9ddb20fbd17ffffffffffff255fed3d4137ffffffffffffe9520993b49 <|
  consChunk 288 0x800000067b1e4362f217796d8000000375be7d1372e320f87ffffffffffff35181ed00f8 <|
  consChunk 288 0x80000001025821482a3ff54880000000de49dc057fd8d59080000002804cf81be86f0cce <|
  consChunk 288 0x800000000806499d2cb59e218000000059b0dc28a48d302e800000005c91049403b66fd3 <|
  consChunk 288 0x8000000012724f3fa4bc3220800000001dbbfd693a17830e80000000283e801e63416d78 <|
  consChunk 288 0x8000000003634cffd1bc487e800000000b9f6b452eb5d8dc8000000000bb0444ebabe89c <|
  consChunk 288 0x80000000046ebb621aac43a68000000000da2ccadbcbdca980000000080d5dc0aab8ca31 <|
  consChunk 288 0x8000000003de0a6ed80ed21c80000000016908d20184055780000000011ad0bab41054d1 <|
  consChunk 288 0x800000000025b3aac624cd6e8000000001f03fa1983ed65f800000000114296e3d984119 <|
  consChunk 288 0x8000000000001b506c9e34fa800000000027a2c5350541948000000001edf40676d627ee <|
  0x80000000001280fdc090714c80000000001375722754c26e80000000000000049aa8f315

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7037` pass. -/
theorem node7037_first : firstCheck 7037 node7037 = true := by
  cega

/-- The fields `13` to `24` of the node `7037` pass. -/
theorem node7037_second : fieldsCheck 13 12 7037 node7037 = true := by
  cega

/-- The stored value of the node `7038`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7038 : ℕ :=
  consChunk 288 0x80000000000016e82365fb8c80000000000013049b24df7c80000000000057388c70026a <|
  consChunk 288 0x80000000000020b2dfc704178000000000000657ac2f8ad87fffffffffffe26eadb5acb1 <|
  consChunk 288 0x7fffffffffffe7f9c18ec4d78000000000000fee96c069a8800000000000110c13079fc9 <|
  consChunk 288 0x80000000000013bf76b516cf7ffffffffffff18a04e3dbfb7ffffffffffff327af29aadb <|
  consChunk 288 0x7ffffffffffff12108acae7f7ffffffffffffb2f0b48bd657fffffffffffeb0503255ddb <|
  consChunk 288 0x8000000000000f1b5b3718d8800000000000036aa05fae4c7ffffffffffff35e5f10e277 <|
  consChunk 288 0x8000000000000928eead46b6800000000000073584e9801d7ffffffffffffe4503596e6c <|
  consChunk 288 0x7fffffffffffffa2f2d3c8c97ffffffffffff14ce06078ce7fffffffffffff0eb6d755c1 <|
  consChunk 288 0x8000000759962361aab7657a80000003ec6680333c59dc3c7ffffffffffff27a94181c2e <|
  consChunk 288 0x8000000123090c9b3421af5a80000000fbd8eba59803937180000002d0aaa6a9a349d57a <|
  consChunk 288 0x800000000936fde3219b08918000000064b8219a93e4f7d08000000068f54788a16c9642 <|
  consChunk 288 0x8000000014d33324919dfffe8000000021673e29757dac0f800000002d9af4562f48818b <|
  consChunk 288 0x8000000003d9e92baffb9750800000000cecff2bb8931e778000000000df3ce7cd2c9e8d <|
  consChunk 288 0x80000000050717917c1674238000000000ec1dd2fdef9b5880000000091e3394b67a3760 <|
  consChunk 288 0x80000000045c0c16333d02c380000000019adefacdf064588000000001332441be86c484 <|
  consChunk 288 0x80000000002784eb7211da678000000002314e4f672d06ae80000000012c424f1e2c17f1 <|
  consChunk 288 0x8000000000001c5261b5298580000000002a1dfdeba6e63180000000022c8dceffdf130b <|
  0x800000000013753c7dbb6c03800000000014656dbbab182e8000000000000004b98ee098

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7038` pass. -/
theorem node7038_first : firstCheck 7038 node7038 = true := by
  cega

/-- The fields `13` to `24` of the node `7038` pass. -/
theorem node7038_second : fieldsCheck 13 12 7038 node7038 = true := by
  cega

/-- The stored value of the node `7039`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7039 : ℕ :=
  consChunk 288 0x80000000000007c1e32c23ee7ffffffffffff7e7d180701b80000000000070285a75c53d <|
  consChunk 288 0x8000000000001bef457930458000000000001140e4c2a1c57fffffffffffeacbf4d41f36 <|
  consChunk 288 0x7fffffffffffeb498148e0948000000000000f1da456e24780000000000017fff3fe7f68 <|
  consChunk 288 0x80000000000014ff1a7158487ffffffffffff4788650bcea7fffffffffffef6ea22ac92b <|
  consChunk 288 0x7ffffffffffff2db89fdad027ffffffffffffbeed541c8b27fffffffffffe8006be71fd1 <|
  consChunk 288 0x800000000000103c67455538800000000000027fbc6c32f27ffffffffffff1d0bac0a9e7 <|
  consChunk 288 0x8000000000000ac3baf1869080000000000005ba3f20391a7ffffffffffffea9d19ed402 <|
  consChunk 288 0x80000000000000c502ab6cf07ffffffffffff039d01e29b87fffffffffffff9c3cb8459a <|
  consChunk 288 0x8000000856874f565b14762a8000000471ed9eb9fc6940487ffffffffffff19c1fe34bf2 <|
  consChunk 288 0x8000000147e2a75a6071288b800000011d9434cadc75c131800000032b7313c2f2baec35 <|
  consChunk 288 0x800000000a97ca49b5ddef96800000007119cd55cb1b668a8000000077226b45337ac1f1 <|
  consChunk 288 0x8000000017873e19c14c669b800000002587715efb0425d28000000033bafa30ad9dbab2 <|
  consChunk 288 0x80000000046172e5e6b2ab81800000000e5fc62ec0440a4780000000010b57126cfbcdde <|
  consChunk 288 0x8000000005b52e84ae8a242c8000000000ff3298e6705514800000000a550396183055a8 <|
  consChunk 288 0x8000000004ea5ff0a6d0646c8000000001d3d8df395ea7fa80000000014d90a888482cd0 <|
  consChunk 288 0x8000000000297f3091d54bdc80000000027bcaed462092df8000000001464da6bf2a33dc <|
  consChunk 288 0x8000000000001d5903d8d49480000000002cb6ef3c6b2cdb800000000272c9a8df03e2f3 <|
  0x800000000014718591cf98238000000000155c670e28ca5f8000000000000004d90a3217

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7039` pass. -/
theorem node7039_first : firstCheck 7039 node7039 = true := by
  cega

/-- The fields `13` to `24` of the node `7039` pass. -/
theorem node7039_second : fieldsCheck 13 12 7039 node7039 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
