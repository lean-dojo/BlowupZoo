/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0857
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6952` to `6959` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6952` to `6959`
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

* `node6952` to `node6959`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6952_first`, `_second` to `node6959_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6952`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6952 : ℕ :=
  consChunk 288 0x80000000000000e11683fdee7ffffffffffffb30f9fbe0707ffffffffffffd44b3ef1dd3 <|
  consChunk 288 0x7ffffffffffffe5918c3ee877fffffffffffff4be0998fb680000000000002dba1bba001 <|
  consChunk 288 0x800000000000006b63fadcf47ffffffffffffe739bb6f9ef7fffffffffffff7c0d10ae3d <|
  consChunk 288 0x7ffffffffffffe5aa99c78d87fffffffffffff70a0aae7887fffffffffffff94b84aee95 <|
  consChunk 288 0x7fffffffffffffd63e266e3b800000000000007281f41d0a8000000000000047aa97feb9 <|
  consChunk 288 0x7fffffffffffffd1c4af78cf7fffffffffffff835ef4888b80000000000000bc75e7736f <|
  consChunk 288 0x7fffffffffffff649ac02bd580000000000000393d72427e800000000000005452a3af1e <|
  consChunk 288 0x7fffffffffffffdd7f4874b58000000000000081360ce4798000000000000051fc06ceef <|
  consChunk 288 0x800000001dfd2a6db1e0bf8e800000000762a2a226bafe8f800000000000003fb5b6d0be <|
  consChunk 288 0x8000000003ceb970b56d1238800000000506d33ce9ce0210800000000a57895168f2e424 <|
  consChunk 288 0x8000000000326000a914eed280000000016c7d4fe847a3d08000000001ff988975f896fc <|
  consChunk 288 0x800000000048e45baf3f8a3e8000000000891f5ecdb485e28000000000c11e8202655285 <|
  consChunk 288 0x800000000011b9d7e3740aa280000000003d8353e513cf60800000000013e6cd27fe053e <|
  consChunk 288 0x80000000001a0791650540e3800000000006d4c18ff3a28080000000001845dae70108e0 <|
  consChunk 288 0x80000000000834c233b814d8800000000008f0353680eee780000000000a46e0cc87d347 <|
  consChunk 288 0x800000000003944c8f8b047280000000000f7b8fc6f9de23800000000005f81be5ba3966 <|
  consChunk 288 0x8000000000000136e2db0873800000000003ada967ef45598000000000047c2f80aa77de <|
  0x8000000000021388975e4cd880000000000210e29a8601c08000000000000000b3ea266d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6952` pass. -/
theorem node6952_first : firstCheck 6952 node6952 = true := by
  cega

/-- The fields `13` to `24` of the node `6952` pass. -/
theorem node6952_second : fieldsCheck 13 12 6952 node6952 = true := by
  cega

/-- The stored value of the node `6953`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6953 : ℕ :=
  consChunk 288 0x800000000000011b0e7113637ffffffffffffb71cc0f0c327ffffffffffffd0c7e931570 <|
  consChunk 288 0x7ffffffffffffe697a7abd457fffffffffffff28ba14dde780000000000002c5e51a28f4 <|
  consChunk 288 0x800000000000005cb4d12d277ffffffffffffe738261bf3d7fffffffffffff686d4c0c8e <|
  consChunk 288 0x7ffffffffffffe533aab061e7fffffffffffff60b60adb517fffffffffffff9b3cbe5d08 <|
  consChunk 288 0x7fffffffffffffcbd7b8644680000000000000713e4d2c0b800000000000004d7a125822 <|
  consChunk 288 0x7fffffffffffffd0bf1602b97fffffffffffff8433c05c0380000000000000c273ac4f2f <|
  consChunk 288 0x7fffffffffffff5dcd08e68e800000000000004159c74593800000000000005456310d26 <|
  consChunk 288 0x7fffffffffffffd875b485d480000000000000848faaac95800000000000005225664703 <|
  consChunk 288 0x800000001ea497959528ea1e80000000079d8933b689d74e80000000000000410ab71f57 <|
  consChunk 288 0x8000000003e89dab746d0b098000000005209aa11196fbb6800000000a9d57aee31a5662 <|
  consChunk 288 0x8000000000330c7f1263e0e08000000001761ec80648c8f980000000020a0ca9063940b9 <|
  consChunk 288 0x80000000004adf3910de8d6a80000000008c7d2670b4f3bc8000000000c56f7aaa3e2cbc <|
  consChunk 288 0x800000000012153035bf7c9a80000000003f1f3cb79cefa88000000000142f1353c7c480 <|
  consChunk 288 0x80000000001a98466c7510858000000000070bfe0636dc04800000000018eb137f045579 <|
  consChunk 288 0x8000000000087abde14bebfc8000000000091af4c92b293780000000000a86762418bbb3 <|
  consChunk 288 0x800000000003b0985031ff9380000000000fd1249d1064b58000000000063928c5f4cfbd <|
  consChunk 288 0x800000000000014031d998e9800000000003c68fc0e004968000000000049e7981c384d9 <|
  0x8000000000021b3142887e7d80000000000218cfd33e8b568000000000000000b6fee591

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6953` pass. -/
theorem node6953_first : firstCheck 6953 node6953 = true := by
  cega

/-- The fields `13` to `24` of the node `6953` pass. -/
theorem node6953_second : fieldsCheck 13 12 6953 node6953 = true := by
  cega

/-- The stored value of the node `6954`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6954 : ℕ :=
  consChunk 288 0x80000000000001582ab551127ffffffffffffbb73f85344f7ffffffffffffcd17055f07d <|
  consChunk 288 0x7ffffffffffffe7b1dc0fc1f7fffffffffffff03b3682a9580000000000002ae62abae5a <|
  consChunk 288 0x800000000000004d1725a7ef7ffffffffffffe73b537df257fffffffffffff53caafcf93 <|
  consChunk 288 0x7ffffffffffffe4bb8bde7e97fffffffffffff4ffdc980b57fffffffffffffa232a633d0 <|
  consChunk 288 0x7fffffffffffffc0df2ec47d800000000000006fd10b245a80000000000000538a5eaa47 <|
  consChunk 288 0x7fffffffffffffcfb99fb6ba7fffffffffffff852fc0f6b580000000000000c89dc7cea0 <|
  consChunk 288 0x7fffffffffffff56bf1104a98000000000000049e317b65d80000000000000544a9712e4 <|
  consChunk 288 0x7fffffffffffffd32abb08a38000000000000087fae069aa8000000000000052405a5b3b <|
  consChunk 288 0x800000001f518bed001e91828000000007dab88141e6ac43800000000000004261bfba2e <|
  consChunk 288 0x8000000004036d1732a98fb380000000053b2ee61b0bd86c800000000ae5a0d33223dac6 <|
  consChunk 288 0x800000000033bd3d447e2f8380000000018014576a42b74c800000000214d7583e85c1cc <|
  consChunk 288 0x80000000004ceec9f5a32e2a80000000008ff62a14ef776e8000000000c9e715e4a4fa1d <|
  consChunk 288 0x800000000012733a71f2f1b7800000000040c7dfaa85640b8000000000147790b68fb49d <|
  consChunk 288 0x80000000001b2ceb46e3969080000000000744f65744dafd8000000000199839ba073daa <|
  consChunk 288 0x800000000008c4ae1a9fb22980000000000946d1a4800ea180000000000ac7aeb07bbb21 <|
  consChunk 288 0x800000000003cda6c1127c7480000000001028d73b911d438000000000067ce9e4c778dd <|
  consChunk 288 0x8000000000000149d470d350800000000003e00295a4d8c6800000000004c28789f37beb <|
  0x8000000000022305b55ba3d280000000000220ea432bb47e8000000000000000ba258490

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6954` pass. -/
theorem node6954_first : firstCheck 6954 node6954 = true := by
  cega

/-- The fields `13` to `24` of the node `6954` pass. -/
theorem node6954_second : fieldsCheck 13 12 6954 node6954 = true := by
  cega

/-- The stored value of the node `6955`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6955 : ℕ :=
  consChunk 288 0x80000000000001988f774ed87ffffffffffffc01902b550a7ffffffffffffc9368f45836 <|
  consChunk 288 0x7ffffffffffffe8e126b33bd7ffffffffffffedcb79ff5168000000000000295039da626 <|
  consChunk 288 0x800000000000003c7ff6e8567ffffffffffffe74390727d07fffffffffffff3e1aba753f <|
  consChunk 288 0x7ffffffffffffe44247b503b7fffffffffffff3e6f44eb1b7fffffffffffffa99ea6c058 <|
  consChunk 288 0x7fffffffffffffb54e26bf89800000000000006e37a596038000000000000059dd44f53b <|
  consChunk 288 0x7fffffffffffffceb53408337fffffffffffff865528f65580000000000000cef586514e <|
  consChunk 288 0x7fffffffffffff4f6e7469e48000000000000052de02d59280000000000000542ec2ab5a <|
  consChunk 288 0x7fffffffffffffcd9b8ff421800000000000008b77664e5c80000000000000524c044ab3 <|
  consChunk 288 0x8000000020044ba1f21a423e80000000081a4d393e57e6cb8000000000000043ba8c6ead <|
  consChunk 288 0x80000000041f33889d48dc948000000005569b1227e2eacd800000000b308368e7a81633 <|
  consChunk 288 0x800000000034728e9db6aa3c80000000018a625d964366e380000000021ffda1194838d9 <|
  consChunk 288 0x80000000004f143ee1eaa25b8000000000938bf9da1ae3fc8000000000ce87ad149d451b <|
  consChunk 288 0x800000000012d4120aa312db8000000000427de913e6acfd800000000014c04cd9c1543f <|
  consChunk 288 0x80000000001bc5b60732db198000000000077fb61710987080000000001a4dd286d9f72a <|
  consChunk 288 0x80000000000912d4eca2716280000000000973d5508e72db80000000000b0aa442053a3f <|
  consChunk 288 0x800000000003eb7a24005faf80000000001082c0fdeb8d67800000000006c3794d2df632 <|
  consChunk 288 0x8000000000000153ce051972800000000003fa023ca0e3f4800000000004e873c87e6929 <|
  0x8000000000022b071c1af10b800000000002293317c3b6b58000000000000000bd5e8591

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6955` pass. -/
theorem node6955_first : firstCheck 6955 node6955 = true := by
  cega

/-- The fields `13` to `24` of the node `6955` pass. -/
theorem node6955_second : fieldsCheck 13 12 6955 node6955 = true := by
  cega

/-- The stored value of the node `6956`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6956 : ℕ :=
  consChunk 288 0x80000000000001dc623d20907ffffffffffffc50fc7e6fa87ffffffffffffc5246fbf98b <|
  consChunk 288 0x7ffffffffffffea268e7bf727ffffffffffffeb3b11482728000000000000279b02e85e8 <|
  consChunk 288 0x800000000000002ae3e70eef7ffffffffffffe7512cc4a337fffffffffffff2752a4544c <|
  consChunk 288 0x7ffffffffffffe3c7e946fc97fffffffffffff2c019dcb2d7fffffffffffffb185770178 <|
  consChunk 288 0x7fffffffffffffa91e0b4366800000000000006c6f6e5d078000000000000060748164a6 <|
  consChunk 288 0x7fffffffffffffcdb2db45b77fffffffffffff87a63c7b3980000000000000d57c43092a <|
  consChunk 288 0x7fffffffffffff47d8b40cb9800000000000005c4f4dd7fa8000000000000054018c90b6 <|
  consChunk 288 0x7fffffffffffffc7c54871ae800000000000008f04db7f1f80000000000000524782f9a6 <|
  consChunk 288 0x8000000020bd1ed24e52c64880000000085c65835a13524b800000000000004514d3864c <|
  consChunk 288 0x80000000043bfd7de15c1e6e800000000572eadab4bacc3b800000000b7e1fb7723448ed <|
  consChunk 288 0x8000000000352ccd159362228000000001950d7d0ce589d480000000022b84de958fad02 <|
  consChunk 288 0x80000000005150d962f7fab280000000009740403a4815a98000000000d353bf0d196227 <|
  consChunk 288 0x80000000001337d3c79c2b5f8000000000444210294508318000000000150950b191d80e <|
  consChunk 288 0x80000000001c62e046f3eece800000000007bc49292375f180000000001b0c6aec1a93be <|
  consChunk 288 0x80000000000965786970c5d5800000000009a209bd12926c80000000000b4f72782ca6bf <|
  consChunk 288 0x8000000000040a146b562453800000000010defccd911d8c8000000000070cf1e31e1719 <|
  consChunk 288 0x800000000000015e2223088e800000000004148e9cfa0cde8000000000051059eab78775 <|
  0x8000000000023336ad61a23080000000000231ab893c68068000000000000000c0aa6f37

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6956` pass. -/
theorem node6956_first : firstCheck 6956 node6956 = true := by
  cega

/-- The fields `13` to `24` of the node `6956` pass. -/
theorem node6956_second : fieldsCheck 13 12 6956 node6956 = true := by
  cega

/-- The stored value of the node `6957`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6957 : ℕ :=
  consChunk 288 0x8000000000000223ca5dee4e7ffffffffffffca5c635a5337ffffffffffffc0de7633042 <|
  consChunk 288 0x7ffffffffffffeb832964e727ffffffffffffe88890f3e68800000000000025c4f4662f1 <|
  consChunk 288 0x800000000000001836f497627ffffffffffffe7647ce3c8f7fffffffffffff0f6716fa7d <|
  consChunk 288 0x7ffffffffffffe34c7e32a227fffffffffffff18ab84384a7fffffffffffffb9ec1ad2d7 <|
  consChunk 288 0x7fffffffffffff9c47ef4e27800000000000006a7591c359800000000000006751eb0654 <|
  consChunk 288 0x7fffffffffffffccb3a6d9ad7fffffffffffff892564c9b380000000000000dc3358db7e <|
  consChunk 288 0x7fffffffffffff3ffb42d4f380000000000000663bfd6cf08000000000000053c1ba2c07 <|
  consChunk 288 0x7fffffffffffffc1a4d4763f8000000000000092a2d25abd800000000000005231e58cf8 <|
  consChunk 288 0x80000000217c50785d10afda8000000008a120b565d0b46d80000000000000467038e930 <|
  consChunk 288 0x800000000459d7c74580da048000000005902a30f8346d2a800000000bce96fb76b8eb95 <|
  consChunk 288 0x800000000035ec5420bbc90c8000000001a01a6ac5d321c4800000000237727dfd6deee3 <|
  consChunk 288 0x800000000053a5e167211e2880000000009b14a7684c25d78000000000d84dd13a4c0f26 <|
  consChunk 288 0x8000000000139e9e26e2a843800000000046150b5a6310d480000000001552a1f071ae11 <|
  consChunk 288 0x80000000001d04a3533684b0800000000007fabc196b5a6780000000001bd49394bf9567 <|
  consChunk 288 0x800000000009bce1199b986b800000000009d17976a1a2c380000000000b9633c91e34a0 <|
  consChunk 288 0x8000000000042977716c27c78000000000113da51d6a52b0800000000007596f94d67197 <|
  consChunk 288 0x8000000000000168d48193c18000000000042fa76d4c0dd98000000000053a56c926cbc8 <|
  0x8000000000023b958fc35e9b8000000000023a54bcd5449b8000000000000000c409ccca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6957` pass. -/
theorem node6957_first : firstCheck 6957 node6957 = true := by
  cega

/-- The fields `13` to `24` of the node `6957` pass. -/
theorem node6957_second : fieldsCheck 13 12 6957 node6957 = true := by
  cega

/-- The stored value of the node `6958`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6958 : ℕ :=
  consChunk 288 0x800000000000026ef174364a7ffffffffffffd0032cb735c7ffffffffffffbc625205460 <|
  consChunk 288 0x7ffffffffffffecf821eb91b7ffffffffffffe5b276fbfb8800000000000023cc6111bf2 <|
  consChunk 288 0x80000000000000046c3331bc7ffffffffffffe77ddbb784d7ffffffffffffef64be5d807 <|
  consChunk 288 0x7ffffffffffffe2d01876f0e7fffffffffffff046303996b7fffffffffffffc2d81bb4ee <|
  consChunk 288 0x7fffffffffffff8ec46809f080000000000000684716bec8800000000000006e77995408 <|
  consChunk 288 0x7fffffffffffffcbb89a30237fffffffffffff8ad54448f380000000000000e31c1332b7 <|
  consChunk 288 0x7fffffffffffff37d39256eb8000000000000070a96ed88680000000000000536dfefb50 <|
  consChunk 288 0x7fffffffffffffbb36f93439800000000000009650dcac5680000000000000520a1d6a71 <|
  consChunk 288 0x8000000022422d7583e6873a8000000008e89f194388ebf98000000000000047cc418c42 <|
  consChunk 288 0x800000000478cf3a3aefbc358000000005ae64db6d7dd122800000000c220ad63c655211 <|
  consChunk 288 0x800000000036b17c35b125538000000001ab8dc2a4f72db6800000000243cbc7da611b73 <|
  consChunk 288 0x800000000056149c24b8821f80000000009f0ac15d5be1408000000000dd7854b60f1f0f <|
  consChunk 288 0x8000000000140891b86b4b98800000000047f785cedeb39e8000000000159c3ed0b1aa27 <|
  consChunk 288 0x80000000001dab34c3e5aef18000000000083b1c666bf1e180000000001ca6dd00cb5dcd <|
  consChunk 288 0x80000000000a1958a35b72d980000000000a022fd74a464f80000000000bdefed595122e <|
  consChunk 288 0x80000000000449a52ea98b528000000000119ed21b45a794800000000007a90f88b57dfe <|
  consChunk 288 0x8000000000000173e9043dcd8000000000044b4c7744575a80000000000566881effd42f <|
  0x8000000000024425109f1a5580000000000243300026044e8000000000000000c77d2e6d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6958` pass. -/
theorem node6958_first : firstCheck 6958 node6958 = true := by
  cega

/-- The fields `13` to `24` of the node `6958` pass. -/
theorem node6958_second : fieldsCheck 13 12 6958 node6958 = true := by
  cega

/-- The stored value of the node `6959`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6959 : ℕ :=
  consChunk 288 0x80000000000002be03bc8bef7ffffffffffffd608bf0b6ab7ffffffffffffb7ad8d38cea <|
  consChunk 288 0x7ffffffffffffee86bb6f3467ffffffffffffe2b726190f6800000000000021af7ac94f0 <|
  consChunk 288 0x7fffffffffffffef759243e77ffffffffffffe79dac3db757ffffffffffffedbf3d689c8 <|
  consChunk 288 0x7ffffffffffffe252cfe94097ffffffffffffeef1d57c8867fffffffffffffcc4fb48124 <|
  consChunk 288 0x7fffffffffffff808b6dfb398000000000000065e0decf4b8000000000000075e8007109 <|
  consChunk 288 0x7fffffffffffffcac29986ec7fffffffffffff8cb8c707cc80000000000000ea37a1d2b0 <|
  consChunk 288 0x7fffffffffffff2f5f1cbc95800000000000007b9d6bc669800000000000005304fdfce8 <|
  consChunk 288 0x7fffffffffffffb4784d59c2800000000000009a0e94c6478000000000000051cef25f8b <|
  consChunk 288 0x80000000230f03fbb3484e2b80000000093301d5dcd5d45a80000000000000492849862f <|
  consChunk 288 0x800000000498f0817875d42b8000000005cda6347f041ad6800000000c789cf860bc7c3a <|
  consChunk 288 0x8000000000377c97fd3810678000000001b76beb0e46b08080000000025095bd54aba3ea <|
  consChunk 288 0x8000000000589e46b0a1416e8000000000a323f80440f5f18000000000e2d59579fae95b <|
  consChunk 288 0x80000000001475d165d3fb99800000000049ea18662aee9f800000000015e61b3e407874 <|
  consChunk 288 0x80000000001e56c4444afce88000000000087d78abea145080000000001d83d53fd991fd <|
  consChunk 288 0x80000000000a7b28faf702b480000000000a343929ba5bce80000000000c29e4a16ae7de <|
  consChunk 288 0x8000000000046a9fe143e25880000000001202987f6810fe800000000007fbf03e63200e <|
  consChunk 288 0x800000000000017f63bd742f800000000004677dd070ee97800000000005950c5f8d1c61 <|
  0x8000000000024ce6aee8a5388000000000024c3ed2ed91c58000000000000000cb05294d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6959` pass. -/
theorem node6959_first : firstCheck 6959 node6959 = true := by
  cega

/-- The fields `13` to `24` of the node `6959` pass. -/
theorem node6959_second : fieldsCheck 13 12 6959 node6959 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
