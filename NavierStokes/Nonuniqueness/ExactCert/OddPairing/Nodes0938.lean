/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0926
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7504` to `7511` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7504` to `7511`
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

* `node7504` to `node7511`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7504_first`, `_second` to `node7511_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7504`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7504 : ℕ :=
  consChunk 288 0x7ffffffffffff9df5c1d19067ffffffffffff8c34a5ddae880000000000006ad5be7d3e3 <|
  consChunk 288 0x7ffffffffffffdab994e5e7880000000000002bac67144d2800000000000041634cd1d0c <|
  consChunk 288 0x80000000000001af292737767fffffffffffff3e40874be7800000000000021b6d401d2b <|
  consChunk 288 0x7fffffffffffff928d81d57880000000000000b82628e3337ffffffffffffefbe8c3c171 <|
  consChunk 288 0x80000000000000bad6636dde80000000000000836bda0df07fffffffffffff3ef25cc1ff <|
  consChunk 288 0x80000000000000334245d5e97fffffffffffff8ceda4ea497ffffffffffffffb05a59367 <|
  consChunk 288 0x8000000000000024213cc1567fffffffffffffcb2efaeda080000000000000556b750e76 <|
  consChunk 288 0x8000000000000057638b4ca3800000000000000c19835880800000000000007064928f16 <|
  consChunk 288 0x8000000483ba21005b56b032800000055171a1867b97fdae80000000000000107e7d4303 <|
  consChunk 288 0x80000000a418d012daf45dd2800000013ca6ad6229b478fa80000002cbdb95428641260e <|
  consChunk 288 0x8000000008cad0e6c63f97e480000000505b5ed78de1fa048000000075de41cc19c2f54a <|
  consChunk 288 0x800000000d2596d35cd7e148800000001884b37d8e40e77b80000000326e2554c5d8c6c3 <|
  consChunk 288 0x800000000535ab789fd9a4e08000000009942eb639e7d7458000000004317654d421b65b <|
  consChunk 288 0x80000000047957e09844ec02800000000018083190b9391c800000000805bf25de64b97c <|
  consChunk 288 0x8000000001df6a64e4289d888000000001f580d203607ae58000000000f2d6addc159943 <|
  consChunk 288 0x80000000002499d5d6398d9780000000037a378f7390eab580000000005013903bbda026 <|
  consChunk 288 0x80000000000000029d17c81580000000001025d9203999558000000001d124d64a61476c <|
  0x8000000000091b7b55c3161d8000000000091a002657d99980000000000000000b774a0a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7504` pass. -/
theorem node7504_first : firstCheck 7504 node7504 = true := by
  cega

/-- The fields `13` to `24` of the node `7504` pass. -/
theorem node7504_second : fieldsCheck 13 12 7504 node7504 = true := by
  cega

/-- The stored value of the node `7505`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7505 : ℕ :=
  consChunk 288 0x7ffffffffffff9f35761db4e7ffffffffffff8de9b0f4d1880000000000006909c568f1f <|
  consChunk 288 0x7ffffffffffffdb440553be380000000000002b2829f508d800000000000040aa2e0ada9 <|
  consChunk 288 0x80000000000001aacfefb7407fffffffffffff40b0edd92b800000000000021402145b44 <|
  consChunk 288 0x7fffffffffffff949d3ed01a80000000000000b51aad50687ffffffffffffefe527288b0 <|
  consChunk 288 0x80000000000000b90127e9718000000000000081c6b8ff1f7fffffffffffff423c2059c9 <|
  consChunk 288 0x8000000000000033860cc79d7fffffffffffff8d872306877ffffffffffffffb598a105a <|
  consChunk 288 0x800000000000002411846f697fffffffffffffcc3101701c80000000000000540b24a30e <|
  consChunk 288 0x8000000000000056e2f37fef800000000000000cba8b79f5800000000000006e00f6565b <|
  consChunk 288 0x80000004884d3c3efe684e6480000005561667adbac6e24c800000000000001051f6103f <|
  consChunk 288 0x80000000a5250a89b82660b0800000013ec9c670a3057c5880000002cf94ddaf254b11f0 <|
  consChunk 288 0x8000000008d63ea9fd57750a8000000050aa45222a89657480000000764f71bf83ca99cd <|
  consChunk 288 0x800000000d30c7943aa217c28000000018b6bc7588b7e6668000000032cf40c4e7aa9ca0 <|
  consChunk 288 0x80000000053da7e17e5da8d3800000000997352a924e476c8000000004323f0244592668 <|
  consChunk 288 0x800000000484fcca71a1cb7080000000001862526405b3f9800000000816032794f5f57c <|
  consChunk 288 0x8000000001e0806904354c7a8000000001f5a8d318c3ea058000000000f679555fd4652f <|
  consChunk 288 0x800000000025120b9e07e044800000000378be53212d46d8800000000051291f1a139d17 <|
  consChunk 288 0x800000000000000290e0ec6280000000001092d1c8f204728000000001d7447694f1cf6b <|
  0x80000000000916a6b910226680000000000915300b219e0680000000000000000b555f7d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7505` pass. -/
theorem node7505_first : firstCheck 7505 node7505 = true := by
  cega

/-- The fields `13` to `24` of the node `7505` pass. -/
theorem node7505_second : fieldsCheck 13 12 7505 node7505 = true := by
  cega

/-- The stored value of the node `7506`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7506 : ℕ :=
  consChunk 288 0x7ffffffffffffa074ee092e27ffffffffffff8f9ced84da580000000000006740e27234a <|
  consChunk 288 0x7ffffffffffffdbcde5e1bbd80000000000002aa3ed2ec0080000000000003ff099fb406 <|
  consChunk 288 0x80000000000001a66e87649f7fffffffffffff43222f6950800000000000020c9896c2e0 <|
  consChunk 288 0x7fffffffffffff96a8579cb880000000000000b218a258287fffffffffffff00bc63bd8b <|
  consChunk 288 0x80000000000000b7223a0a49800000000000008022c840ab7fffffffffffff458534f34f <|
  consChunk 288 0x8000000000000033c89662a37fffffffffffff8e2531b3ed7ffffffffffffffba9ab84e9 <|
  consChunk 288 0x8000000000000023fc15c1b97fffffffffffffcd2751dbf78000000000000052ad9f842b <|
  consChunk 288 0x800000000000005655cb4493800000000000000d5b58dc94800000000000006ba0acf4f1 <|
  consChunk 288 0x800000048ce07ea8bb4593ec800000055ab51304bc88081280000000000000101db903ed <|
  consChunk 288 0x80000000a6334d8d65a730018000000140ef88c4419e73f180000002d35080070484b826 <|
  consChunk 288 0x8000000008e19ef23b57f05d8000000050f8bf458b7460f38000000076c18652fd59c620 <|
  consChunk 288 0x800000000d3c5b18bb7da3d38000000018e9610992296bab8000000033305a1ae8c296c0 <|
  consChunk 288 0x800000000545b0ebee559ea180000000099a009581495fb780000000043318a878febaa4 <|
  consChunk 288 0x800000000490c2250377aabc800000000018c32ee08feb1680000000082609153ccc7309 <|
  consChunk 288 0x8000000001e1c3cbe7fbb8628000000001f5d1f584cdf5258000000000fa2f2fab7a7a93 <|
  consChunk 288 0x8000000000258ee22201d3168000000003772c2782f6de368000000000523b40d9279d38 <|
  consChunk 288 0x800000000000000284e37552800000000010fd9a24b2bb4c8000000001dd4a15b0466d3d <|
  0x80000000000911c8aeb557ce800000000009105675bab6e580000000000000000b33c500

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7506` pass. -/
theorem node7506_first : firstCheck 7506 node7506 = true := by
  cega

/-- The fields `13` to `24` of the node `7506` pass. -/
theorem node7506_second : fieldsCheck 13 12 7506 node7506 = true := by
  cega

/-- The stored value of the node `7507`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7507 : ℕ :=
  consChunk 288 0x7ffffffffffffa1b41ad57387ffffffffffff914e4e17acf8000000000000657b1cc6198 <|
  consChunk 288 0x7ffffffffffffdc573256ef680000000000002a1fb624e9f80000000000003f369af234b <|
  consChunk 288 0x80000000000001a20532f8bb7fffffffffffff4594271d9480000000000002053129b928 <|
  consChunk 288 0x7fffffffffffff98aeb10b7f80000000000000af1ffcdbb57fffffffffffff0326ad1eea <|
  consChunk 288 0x80000000000000b539dbe712800000000000007e8018674c7fffffffffffff48cd45c46e <|
  consChunk 288 0x8000000000000034098ed3097fffffffffffff8ec7e390057ffffffffffffffbf5fab67b <|
  consChunk 288 0x8000000000000023e0f2143c7fffffffffffffce122e87b0800000000000005152f259a3 <|
  consChunk 288 0x8000000000000055bc5cbde5800000000000000dfb9bbec28000000000000069442dfa67 <|
  consChunk 288 0x80000004917373841c843624800000055f4d430968915036800000000000000fe1e8256f <|
  consChunk 288 0x80000000a7438157351cf499800000014317c9eff5347e7680000002d70e2999bd5930d3 <|
  consChunk 288 0x8000000008eceffccb0abdd6800000005146c0c54ed7cadc8000000077346f3c886dfa05 <|
  consChunk 288 0x800000000d484f7e1a046a1d80000000191c9aaf72efc4a9800000003391635abdb99ff1 <|
  consChunk 288 0x80000000054dc6367484556280000000099c914c61776f338000000004340369cf030b8b <|
  consChunk 288 0x80000000049ca5d818bcb6ea8000000000192aaf8ac93baf800000000835cce3516aed81 <|
  consChunk 288 0x8000000001e333c9e23e526b8000000001f5fc4db53e85ac8000000000fdf7eea3d3a389 <|
  consChunk 288 0x80000000002610cda69b626c800000000375834e7b30104c800000000053495179b96fcc <|
  consChunk 288 0x8000000000000002791e505880000000001165b3bd5dacc68000000001e333a6fc1f8d1f <|
  0x8000000000090ce0ae4bdab58000000000090b72ddfaed4f80000000000000000b1279e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7507` pass. -/
theorem node7507_first : firstCheck 7507 node7507 = true := by
  cega

/-- The fields `13` to `24` of the node `7507` pass. -/
theorem node7507_second : fieldsCheck 13 12 7507 node7507 = true := by
  cega

/-- The stored value of the node `7508`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7508 : ℕ :=
  consChunk 288 0x7ffffffffffffa2f2ecc753d7ffffffffffff92fdc447e22800000000000063b87c7cb52 <|
  consChunk 288 0x7ffffffffffffdcdfe594f958000000000000299b8b2d0af80000000000003e7c3c35144 <|
  consChunk 288 0x800000000000019d94453f487fffffffffffff4806ab77db80000000000001fdcc3ca6d4 <|
  consChunk 288 0x7fffffffffffff9ab02b054180000000000000ac30ba7b627fffffffffffff059157ba10 <|
  consChunk 288 0x80000000000000b34858752f800000000000007cdeb8a48a7fffffffffffff4c13f6b86f <|
  consChunk 288 0x800000000000003448aa328e7fffffffffffff8f6f45d00d7ffffffffffffffc3e6e0393 <|
  consChunk 288 0x8000000000000023c019b9f47fffffffffffffcef1d7a473800000000000004ffb2879ce <|
  consChunk 288 0x800000000000005516f6d892800000000000000e9b01d01c8000000000000066ebef4131 <|
  consChunk 288 0x800000049605b34842eb458a8000000563dea268c9992705800000000000000f9eac3650 <|
  consChunk 288 0x80000000a85592ebf2f78d1280000001454266657134177580000002dacd921b3d60fabe <|
  consChunk 288 0x8000000008f8304b1ea64a2a8000000051943f5b935644218000000077a81fa2b2444299 <|
  consChunk 288 0x800000000d54a388006bcf8680000000195063fc06dc85608000000033f25020784b09fc <|
  consChunk 288 0x800000000555e7617276f40a80000000099ee8214a150815800000000434ff9a926aff26 <|
  consChunk 288 0x8000000004a8a5ed47fb821780000000001998b32b871b508000000008454ae70daee118 <|
  consChunk 288 0x8000000001e4cfbfb20010018000000001f627f4ea3abc65800000000101d34dbed95d3e <|
  consChunk 288 0x800000000026983e2b84edd9800000000373c61d4956f86480000000005452acea2e49c1 <|
  consChunk 288 0x80000000000000026d90708f800000000011caa395b3ad878000000001e8ff430f35d7a8 <|
  0x80000000000907ee46785cbf8000000000090684d2c3de6180000000000000000af17d76

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7508` pass. -/
theorem node7508_first : firstCheck 7508 node7508 = true := by
  cega

/-- The fields `13` to `24` of the node `7508` pass. -/
theorem node7508_second : fieldsCheck 13 12 7508 node7508 = true := by
  cega

/-- The stored value of the node `7509`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7509 : ℕ :=
  consChunk 288 0x7ffffffffffffa43153bcc857ffffffffffff94ab416c59d800000000000061f909fa945 <|
  consChunk 288 0x7ffffffffffffdd67f9e26ca800000000000029177330dbf80000000000003dc189891b6 <|
  consChunk 288 0x80000000000001991c1c96f47fffffffffffff4a798f7c8a80000000000001f66a4895d2 <|
  consChunk 288 0x7fffffffffffff9caca0f81880000000000000a94ae07c587fffffffffffff07fc618f46 <|
  consChunk 288 0x80000000000000b14e02ae60800000000000007b3eb560c37fffffffffffff4f58e52bc6 <|
  consChunk 288 0x800000000000003485a4e5997fffffffffffff901b6192097ffffffffffffffc83024fb9 <|
  consChunk 288 0x8000000000000023998ae28a7fffffffffffffcfc68babbb800000000000004ea64a4ef7 <|
  consChunk 288 0x800000000000005465ebad59800000000000000f3935715c8000000000000064986372ed <|
  consChunk 288 0x800000049a96ef39d8253331800000056868f211321ffd6e800000000000000f54354395 <|
  consChunk 288 0x80000000a969773d8ac0c9bb80000001476f46992a11f8b180000002de8e84f11ed5c2d4 <|
  consChunk 288 0x8000000009035edda46a91258000000051e1350c97f2574a80000000781c90bfc2bd4aeb <|
  consChunk 288 0x800000000d61570446681034800000001984b94f64f3dd87800000003453170327c05875 <|
  consChunk 288 0x80000000055e14152c1436be8000000009a106c3101065688000000004360deb120216d2 <|
  consChunk 288 0x8000000004b4c0b088b69a0780000000001a0d1100219832800000000854802599b08082 <|
  consChunk 288 0x8000000001e6973bebd227bf8000000001f6550d9e698b52800000000105c11a779c1262 <|
  consChunk 288 0x800000000027259fe31d91ba800000000371f70fd8b60d8980000000005556a7db2c7d1e <|
  consChunk 288 0x80000000000000026238ce9a8000000000122bf894a4fc898000000001eeab32aae0aa88 <|
  0x80000000000902f113c773bd800000000009018bf0dd5bd180000000000000000ad27796

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7509` pass. -/
theorem node7509_first : firstCheck 7509 node7509 = true := by
  cega

/-- The fields `13` to `24` of the node `7509` pass. -/
theorem node7509_second : fieldsCheck 13 12 7509 node7509 = true := by
  cega

/-- The stored value of the node `7510`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7510 : ℕ :=
  consChunk 288 0x7ffffffffffffa56f3fe87ae7ffffffffffff9656b76338c8000000000000603ccd3497d <|
  consChunk 288 0x7ffffffffffffddef6960faa8000000000000289375271f780000000000003d068e96930 <|
  consChunk 288 0x80000000000001949d1db00f7fffffffffffff4ceca4c56480000000000001ef0bca25b3 <|
  consChunk 288 0x7fffffffffffff9ea3ebb54a80000000000000a66e78804f7fffffffffffff0a67c1c2e5 <|
  consChunk 288 0x80000000000000af4b331da48000000000000079a01762a17fffffffffffff529baa91a9 <|
  consChunk 288 0x8000000000000034c04279c77fffffffffffff90cc3dc3467ffffffffffffffcc3bac65e <|
  consChunk 288 0x80000000000000236d419ac47fffffffffffffd09088dc4a800000000000004d545c5623 <|
  consChunk 288 0x8000000000000053a98f089b800000000000000fd5de0233800000000000006249f84f6c <|
  consChunk 288 0x800000049f26f7cce246ae49800000056cec0f942525d58b800000000000000f02ba5c73 <|
  consChunk 288 0x80000000aa7f2c98d622e3ca80000001499e6191ed8505fd80000002e250e648ed169add <|
  consChunk 288 0x80000000090e7b54373ea66b80000000522da1533847f0c5800000007891c334ef4db2c4 <|
  consChunk 288 0x800000000d6e6af0b8ba76a48000000019b9991cb8ce1b2f8000000034b3b25743718546 <|
  consChunk 288 0x8000000005664c05abb4ef148000000009a2eff0eb92a88b8000000004372f7b9c4f5f28 <|
  consChunk 288 0x8000000004c0f4c1795ba69880000000001a879c24e12a2f8000000008636a83f9269489 <|
  consChunk 288 0x8000000001e88a04b21bb41d8000000001f683c6323f17f6800000000109c1376d20b7cd <|
  consChunk 288 0x800000000027b95b297b0e2580000000037018d23455c9e88000000000565489540aad67 <|
  consChunk 288 0x80000000000000025716688580000000001289520f6dc8f78000000001f435f501c7875f <|
  0x800000000008fde8dca39946800000000008fc87feeb81c480000000000000000ab41aaf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7510` pass. -/
theorem node7510_first : firstCheck 7510 node7510 = true := by
  cega

/-- The fields `13` to `24` of the node `7510` pass. -/
theorem node7510_second : fieldsCheck 13 12 7510 node7510 = true := by
  cega

/-- The stored value of the node `7511`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7511 : ℕ :=
  consChunk 288 0x7ffffffffffffa6aca2869747ffffffffffff9800194c8d080000000000005e83cd029b1 <|
  consChunk 288 0x7ffffffffffffde762e92f008000000000000280f978386980000000000003c4b564ac73 <|
  consChunk 288 0x800000000000019017acd1b87fffffffffffff4f5fbe04c880000000000001e7b13a4d8e <|
  consChunk 288 0x7fffffffffffffa095e4483f80000000000000a39b8be1077fffffffffffff0cd36e50b3 <|
  consChunk 288 0x80000000000000ad40446a4f800000000000007802e3b39e7fffffffffffff55dbe05d8f <|
  consChunk 288 0x8000000000000034f84b569d7fffffffffffff9181e127577ffffffffffffffd009f889e <|
  consChunk 288 0x80000000000000233b38dffd7fffffffffffffd1500f5e75800000000000004c055eef75 <|
  consChunk 288 0x8000000000000052e23561cf800000000000001070a12dce80000000000000600115196b <|
  consChunk 288 0x80000004a3b5bc5fdf4d7527800000057167f56c7770d627800000000000000eaa787c10 <|
  consChunk 288 0x80000000ab96ba0c17afdafa800000014bcfbc4ef85cdeb580000002e614b2d3501d684e <|
  consChunk 288 0x80000000091985ecdc1f48ad8000000052798922f0c6fadc800000007907bec18961ce09 <|
  consChunk 288 0x800000000d7be15aa20887438000000019ef03bd3498aa2e800000003514202476f03916 <|
  consChunk 288 0x80000000056e8ef3a6f1ce728000000009a4a775ee3ee00680000000043865d5f03a132f <|
  consChunk 288 0x8000000004cd41116910d36d80000000001b08277aa2be4280000000087208ccfcc22ce0 <|
  consChunk 288 0x8000000001eaa810c8db38078000000001f6b45940e89eed80000000010dd399279b6cf1 <|
  consChunk 288 0x80000000002853d3c0efe6f180000000036e2e3d9e38ee9f8000000000574b86b4183b16 <|
  consChunk 288 0x80000000000000024c2841a6800000000012e265231952138000000001f99e4031c6e026 <|
  0x800000000008f8d5ac991527800000000008f77908b2bfdd80000000000000000a9602ed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7511` pass. -/
theorem node7511_first : firstCheck 7511 node7511 = true := by
  cega

/-- The fields `13` to `24` of the node `7511` pass. -/
theorem node7511_second : fieldsCheck 13 12 7511 node7511 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
