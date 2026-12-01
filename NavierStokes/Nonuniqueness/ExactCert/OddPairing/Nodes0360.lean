/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0348
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2880` to `2887` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2880` to `2887`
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

* `node2880` to `node2887`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2880_first`, `_second` to `node2887_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2880`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2880 : ℕ :=
  consChunk 288 0x7ffffffffffffd9fb87f8ca77ffffffffffff9eede11a426800000000000015edc4db727 <|
  consChunk 288 0x7ffffffffffffe2f5105acd08000000000000154c327167280000000000002d183d3c02f <|
  consChunk 288 0x80000000000000fc6430b0827fffffffffffff1412f3dc2c80000000000000ad34922824 <|
  consChunk 288 0x7fffffffffffff6e5159eed2800000000000007a93d5ffb17fffffffffffff6c2e1276e2 <|
  consChunk 288 0x800000000000006d65bcac508000000000000052cda2d3d07fffffffffffffdb159ddf71 <|
  consChunk 288 0x7ffffffffffffff7f7aec49f7fffffffffffffaf7a01402e800000000000001c7e8e71e0 <|
  consChunk 288 0x7ffffffffffffffeb58b98ef7fffffffffffffbab4a1f1d080000000000000337ebd3a1e <|
  consChunk 288 0x800000000000002dbfc66e6d800000000000001c45fdb11e800000000000002d80c5dae4 <|
  consChunk 288 0x800000000af680d7d747d6bd800000000612eed69bffdd1580000000000000113b84bc88 <|
  consChunk 288 0x80000000012630829e8235e58000000002026f85ef409a058000000003318760976d1f4e <|
  consChunk 288 0x80000000001c0d5ad9a2167e8000000000694cdfa05797778000000000ce7cb17f96d147 <|
  consChunk 288 0x800000000019a3fa7f09e75d80000000002a3658c8001cda80000000004a12c70b95c7ef <|
  consChunk 288 0x800000000006bf5ef9b8b73d8000000000108cf9449fa37f800000000007d6d3747ded51 <|
  consChunk 288 0x80000000000888aab0ac39158000000000013e3e7d425aa380000000000a7a3c10139839 <|
  consChunk 288 0x80000000000375b80cee337680000000000383eceddf51aa800000000002c7e7a6e19ac1 <|
  consChunk 288 0x8000000000009538527611a9800000000004db0181daf7d3800000000000a7244ab962c7 <|
  consChunk 288 0x8000000000000047f7fa87d5800000000000c0cf4c6d524b800000000001e14ecd3ff23f <|
  0x8000000000016b34e2ba15d4800000000000f75280be032b800000000000000050a69857

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2880` pass. -/
theorem node2880_first : firstCheck 2880 node2880 = true := by
  cega

/-- The fields `13` to `24` of the node `2880` pass. -/
theorem node2880_second : fieldsCheck 13 12 2880 node2880 = true := by
  cega

/-- The stored value of the node `2881`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2881 : ℕ :=
  consChunk 288 0x7ffffffffffffd9da5d113117ffffffffffff9e10e8882ac800000000000015e5f0da355 <|
  consChunk 288 0x7ffffffffffffe2afe1d38b38000000000000155b668315b80000000000002d87e576f2b <|
  consChunk 288 0x80000000000000fe36a5407c7fffffffffffff10f4a050f080000000000000ad6c68c09f <|
  consChunk 288 0x7fffffffffffff6b8991e4ef800000000000007a94b772f17fffffffffffff6afc5fb431 <|
  consChunk 288 0x800000000000006dd99bab158000000000000053c14bcc4c7fffffffffffffdb5a321510 <|
  consChunk 288 0x7ffffffffffffff793e1cb207fffffffffffffae79abdab6800000000000001d92a00250 <|
  consChunk 288 0x7ffffffffffffffe03d42bfc7fffffffffffffba81f90595800000000000003416233805 <|
  consChunk 288 0x800000000000002ddc42d39a800000000000001d0afd962d800000000000002e10ee38f4 <|
  consChunk 288 0x800000000b1f745f0312a5f4800000000624ddbd840486118000000000000011a71f1971 <|
  consChunk 288 0x80000000012b4024aac3899a8000000002097a7b834bf73f80000000033f472ed8f9f4a7 <|
  consChunk 288 0x80000000001c60e451c00dab80000000006b31143a3a098b8000000000d145818eb5c553 <|
  consChunk 288 0x800000000019ff4689dc3c5d80000000002af1bf3df7945180000000004b1839245af6f6 <|
  consChunk 288 0x800000000006d886582c2d88800000000010e1aaa2abb837800000000007f84f40e009b9 <|
  consChunk 288 0x800000000008adf856c32ef280000000000147c88b6e2bd880000000000a96528f99c4ef <|
  consChunk 288 0x8000000000037d264517f52f80000000000390c0c00fee0e800000000002d70d969b05d8 <|
  consChunk 288 0x8000000000009a3f6fae40d5800000000004f18951a990f7800000000000ad138f48ee14 <|
  consChunk 288 0x8000000000000049ad029190800000000000c68744b96692800000000001e5d58b6a5ae5 <|
  0x8000000000016d049c8c14a4800000000000f9f2fda2b9e4800000000000000050dbb001

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2881` pass. -/
theorem node2881_first : firstCheck 2881 node2881 = true := by
  cega

/-- The fields `13` to `24` of the node `2881` pass. -/
theorem node2881_second : fieldsCheck 13 12 2881 node2881 = true := by
  cega

/-- The stored value of the node `2882`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2882 : ℕ :=
  consChunk 288 0x7ffffffffffffd9bc99844067ffffffffffff9d35e2952aa800000000000015da59d3481 <|
  consChunk 288 0x7ffffffffffffe26b2c7097680000000000001568782d3f580000000000002df7165a9ed <|
  consChunk 288 0x80000000000000fffe23f8247fffffffffffff0dcff251cb80000000000000ad8f70a57c <|
  consChunk 288 0x7fffffffffffff68b49ead42800000000000007a85b7b6e47fffffffffffff69d07bf894 <|
  consChunk 288 0x800000000000006e442855658000000000000054b5f8e0b57fffffffffffffdba6e4901a <|
  consChunk 288 0x7ffffffffffffff72cc6315a7fffffffffffffad783a1db6800000000000001eaf188079 <|
  consChunk 288 0x7ffffffffffffffd49e97dbb7fffffffffffffba56e8e94f8000000000000034aecfea03 <|
  consChunk 288 0x800000000000002df40b61f2800000000000001dd5f8985d800000000000002ea21aa6b0 <|
  consChunk 288 0x800000000b4927fbfb84c73280000000063719d927dbe821800000000000001215318baa <|
  consChunk 288 0x8000000001306b50f893ec37800000000210a1c87b980e7180000000034d527ca2c75f0f <|
  consChunk 288 0x80000000001cb525e7451e3b80000000006d1f711ba794528000000000d4190d20da4282 <|
  consChunk 288 0x80000000001a5c4c368fe06580000000002bb09bc1cf83de80000000004c21be380ba478 <|
  consChunk 288 0x800000000006f22019312451800000000011382491d8b10d8000000000081a37bf9002e1 <|
  consChunk 288 0x800000000008d3ec33520d5980000000000151a27891325a80000000000ab2c2c28ae8f0 <|
  consChunk 288 0x80000000000384a7055ac9ca8000000000039dcd6fe721f0800000000002e67d83539eb7 <|
  consChunk 288 0x8000000000009f732b40c29f800000000005087ba84cef15800000000000b34842f62ba1 <|
  consChunk 288 0x800000000000004b6dfa2b7d800000000000cc6a1b1ae8e5800000000001ea6f313f580d <|
  0x8000000000016ed9d7050481800000000000fc9f279e6e4e800000000000000051108ca3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2882` pass. -/
theorem node2882_first : firstCheck 2882 node2882 = true := by
  cega

/-- The fields `13` to `24` of the node `2882` pass. -/
theorem node2882_second : fieldsCheck 13 12 2882 node2882 = true := by
  cega

/-- The stored value of the node `2883`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2883 : ℕ :=
  consChunk 288 0x7ffffffffffffd9a271790467ffffffffffff9c5d0ee5902800000000000015cacb53fd5 <|
  consChunk 288 0x7ffffffffffffe227026b17180000000000001573473a7e780000000000002e65b71a411 <|
  consChunk 288 0x8000000000000101b9c122ed7fffffffffffff0aa51efcba80000000000000ad9c813a88 <|
  consChunk 288 0x7fffffffffffff65d24892e1800000000000007a65f4411e7fffffffffffff68aaeae505 <|
  consChunk 288 0x800000000000006ea4c7e6748000000000000055ab91649c7fffffffffffffdbfc169a4d <|
  consChunk 288 0x7ffffffffffffff6c241d87e7fffffffffffffac75caf7e5800000000000001fd436e264 <|
  consChunk 288 0x7ffffffffffffffc877b67ac7fffffffffffffba33e778de800000000000003548c089c9 <|
  consChunk 288 0x800000000000002e06dc5cf5800000000000001ea71f0748800000000000002f34404912 <|
  consChunk 288 0x800000000b73a0f711b53fbb800000000649a557aeb16e3c800000000000001285c7eac9 <|
  consChunk 288 0x800000000135b2e1c4570fa1800000000217e627f13d487e80000000035baba62b2180bd <|
  consChunk 288 0x80000000001d0a205a11454580000000006f18444d5872f98000000000d6f79ed6d6a177 <|
  consChunk 288 0x80000000001abb1d774d721980000000002c7305d6152b3780000000004d2f769b5c2f8b <|
  consChunk 288 0x8000000000070c2f01d951838000000000119073c593ce4f8000000000083c8d775852ee <|
  consChunk 288 0x800000000008fa89f63bfbad8000000000015bceb645c0e880000000000acf9185b54ee1 <|
  consChunk 288 0x8000000000038c3c529b080e800000000003ab1457ee7007800000000002f6392daad65d <|
  consChunk 288 0x800000000000a4d504849ae38000000000051fdad8b22f46800000000000b9c56ad328c5 <|
  consChunk 288 0x800000000000004d3b40c792800000000000d2792095168b800000000001ef1cedbe9876 <|
  0x80000000000170b424204827800000000000ff5686732c4f80000000000000005145686d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2883` pass. -/
theorem node2883_first : firstCheck 2883 node2883 = true := by
  cega

/-- The fields `13` to `24` of the node `2883` pass. -/
theorem node2883_second : fieldsCheck 13 12 2883 node2883 = true := by
  cega

/-- The stored value of the node `2884`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2884 : ℕ :=
  consChunk 288 0x7ffffffffffffd98c12b9db67ffffffffffff9b86a76a6e6800000000000015b716d47b6 <|
  consChunk 288 0x7ffffffffffffe1e36ff94098000000000000157bb9611bc80000000000002ed3b5875b9 <|
  consChunk 288 0x800000000000010368e2cfab7fffffffffffff07743c5fba80000000000000ad92c82818 <|
  consChunk 288 0x7fffffffffffff62e22ecbe2800000000000007a34c414307fffffffffffff678be48252 <|
  consChunk 288 0x800000000000006efb09bb818000000000000056a1f81d007fffffffffffffdc59f4a478 <|
  consChunk 288 0x7ffffffffffffff6545e6e7b7fffffffffffffab7264f2ed80000000000000210251e21c <|
  consChunk 288 0x7ffffffffffffffbbc23728d7fffffffffffffba194e56828000000000000035e3ef2b56 <|
  consChunk 288 0x800000000000002e14769e95800000000000001f7e8ea7f7800000000000002fc765c5d0 <|
  consChunk 288 0x800000000b9ee699ef1f9ebf80000000065c833c536b3c038000000000000012f8fefe52 <|
  consChunk 288 0x80000000013b18345261905a80000000021f49101753fa7680000000036a56148003a191 <|
  consChunk 288 0x80000000001d5fde3fc825098000000000711c1cf87fe96a8000000000d9e1e7dcdc5647 <|
  consChunk 288 0x80000000001b1be164da901280000000002d3936ce15565e80000000004e41b5ab2a15ad <|
  consChunk 288 0x80000000000726b590c2be84800000000011eab2b1cb316e8000000000085f56d0e18413 <|
  consChunk 288 0x80000000000921da35942ee0800000000001664f3eb0b6aa80000000000aeccd9684fef0 <|
  consChunk 288 0x80000000000393ec103ffdbc800000000003b896a360e0cb800000000003064553909e2e <|
  consChunk 288 0x800000000000aa6624bca82d80000000000537aba497ad94800000000000c08db959eea8 <|
  consChunk 288 0x800000000000004f153937fd800000000000d8b581d30e74800000000001f3e0bca65a3d <|
  0x8000000000017293cea64a4f8000000000010219a5c9ff38800000000000000052254820

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2884` pass. -/
theorem node2884_first : firstCheck 2884 node2884 = true := by
  cega

/-- The fields `13` to `24` of the node `2884` pass. -/
theorem node2884_second : fieldsCheck 13 12 2884 node2884 = true := by
  cega

/-- The stored value of the node `2885`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2885 : ℕ :=
  consChunk 288 0x7ffffffffffffd979a5f8bce7ffffffffffff9ab2e1b0dde8000000000000159f1276010 <|
  consChunk 288 0x7ffffffffffffe1a07c42c9880000000000001581b94171180000000000002f4104f52e5 <|
  consChunk 288 0x80000000000001050b3472e47fffffffffffff043d450e5e80000000000000ad71bb9b70 <|
  consChunk 288 0x7fffffffffffff5fe3cd205f8000000000000079f1af94637fffffffffffff6673608a90 <|
  consChunk 288 0x800000000000006f46a14a698000000000000057990b38b07fffffffffffffdcc07e27ae <|
  consChunk 288 0x7ffffffffffffff5e3446bbe7fffffffffffffaa6df9a67d800000000000002239d5431c <|
  consChunk 288 0x7ffffffffffffffae7674eb07fffffffffffffba075f3e86800000000000003680527f85 <|
  consChunk 288 0x800000000000002e1c9e0df880000000000000205c5540ef80000000000000305ba108ad <|
  consChunk 288 0x800000000bcb01e51bf11d0d80000000066fb73a7f00706c80000000000000136f029170 <|
  consChunk 288 0x8000000001409d13c516743d800000000226cc92fd2338cf8000000003795612338deec7 <|
  consChunk 288 0x80000000001db6725a5672fb8000000000732bc0d4b786d88000000000dcd8ee3edfbcab <|
  consChunk 288 0x80000000001b7ed07459899680000000002e0384373df92f80000000004f58f8e22e4fc5 <|
  consChunk 288 0x80000000000741b60e8fa5e080000000001247074c5de24a800000000008829f1ebdaa2b <|
  consChunk 288 0x80000000000949e9a308ca268000000000017125b429c1e980000000000b0a8dc89d4677 <|
  consChunk 288 0x8000000000039bbf4c8c72a1800000000003c6555810aa3980000000000316a92fe0791f <|
  consChunk 288 0x800000000000b0276c5927338000000000054ff4d925ee1f800000000000c7a3a6266d88 <|
  consChunk 288 0x8000000000000050fc49d165800000000000df20485efae5800000000001f8bd41982a22 <|
  0x8000000000017478c49a0c1380000000000104e88d1a7dcd8000000000000000533fd228

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2885` pass. -/
theorem node2885_first : firstCheck 2885 node2885 = true := by
  cega

/-- The fields `13` to `24` of the node `2885` pass. -/
theorem node2885_second : fieldsCheck 13 12 2885 node2885 = true := by
  cega

/-- The stored value of the node `2886`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2886 : ℕ :=
  consChunk 288 0x7ffffffffffffd96b51b60a77ffffffffffff99e1f1eb0078000000000000158296379b6 <|
  consChunk 288 0x7ffffffffffffe15e2ba55e9800000000000015853401fab80000000000002fad9b9c292 <|
  consChunk 288 0x8000000000000106a088f39a7fffffffffffff0100227d1980000000000000ad38f9f85b <|
  consChunk 288 0x7fffffffffffff5cd68913be80000000000000799c5b82d87fffffffffffff656130f8e9 <|
  consChunk 288 0x800000000000006f8756c42e800000000000005890a4da2f7fffffffffffffdd2f981b1c <|
  consChunk 288 0x7ffffffffffffff56f2f3bbf7fffffffffffffa9686e235880000000000000237b3b0792 <|
  consChunk 288 0x7ffffffffffffffa08bedcd37fffffffffffffb9fe4eaa3a80000000000000371dde29a3 <|
  consChunk 288 0x800000000000002e1f16b38580000000000000214076f2838000000000000030f11192b2 <|
  consChunk 288 0x800000000bf7fcf159fdf9c1800000000683456ee210cc458000000000000013e8085e65 <|
  consChunk 288 0x800000000146438dc698041780000000022e731ec1392d67800000000388b073dc72a732 <|
  consChunk 288 0x80000000001e0df428fae52280000000007548164783b80c8000000000dfdde94a760141 <|
  consChunk 288 0x80000000001be42d0b784c7a80000000002ed25441646f5380000000005075d5feb416cf <|
  consChunk 288 0x8000000000075d32afddb20c800000000012a59e5f5b657e800000000008a674904eb605 <|
  consChunk 288 0x80000000000972c7614858d88000000000017c539929cf3880000000000b28ed8684e642 <|
  consChunk 288 0x800000000003a3c0e4744c49800000000003d4516ad93db5800000000003276d6ff49f6d <|
  consChunk 288 0x800000000000b61992eb567c80000000000568be7bd3c75a800000000000cf099a69225e <|
  consChunk 288 0x8000000000000052f0dc8eb9800000000000e5ba6547fff9800000000001fdb582a4dfc1 <|
  0x800000000001766387fdae9d80000000000107c426258c298000000000000000545f5460

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2886` pass. -/
theorem node2886_first : firstCheck 2886 node2886 = true := by
  cega

/-- The fields `13` to `24` of the node `2886` pass. -/
theorem node2886_second : fieldsCheck 13 12 2886 node2886 = true := by
  cega

/-- The stored value of the node `2887`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2887 : ℕ :=
  consChunk 288 0x7ffffffffffffd9613e34b737ffffffffffff99140f19d70800000000000015617830e17 <|
  consChunk 288 0x7ffffffffffffe11c82d27d080000000000001586160537a800000000000030196f055c7 <|
  consChunk 288 0x800000000000010828b144b07ffffffffffffefdbcbc089780000000000000ace81d9d5e <|
  consChunk 288 0x7fffffffffffff59b9c3cf558000000000000079346b66747fffffffffffff64552660e9 <|
  consChunk 288 0x800000000000006fbcf1867d8000000000000059889c12027fffffffffffffdda7262ab2 <|
  consChunk 288 0x7ffffffffffffff4f85d094b7fffffffffffffa861a69b5d8000000000000024c70204f9 <|
  consChunk 288 0x7ffffffffffffff91f9c7dd87fffffffffffffb9fe52959e8000000000000037bc839631 <|
  consChunk 288 0x800000000000002e1ba101d280000000000000222af70b20800000000000003187d87e76 <|
  consChunk 288 0x800000000c25e21ee22246a08000000006973205d42d685b80000000000000146448e0d5 <|
  consChunk 288 0x80000000014c0dba48a9b9c18000000002363f2ad04726088000000003986a272e788829 <|
  consChunk 288 0x80000000001e667b700ba73d8000000000777207dd7a25c48000000000e2f2139a04568f <|
  consChunk 288 0x80000000001c4c3a0d3a928780000000002fa60e9cec572180000000005198e40b302044 <|
  consChunk 288 0x800000000007792dc1c52f9080000000001306a56a85ce85800000000008cae57f2c3aa0 <|
  consChunk 288 0x8000000000099c82d3a2dd0280000000000187da951d8c8180000000000b48085f465e09 <|
  consChunk 288 0x800000000003abfbcac2777b800000000003e28bda4d3625800000000003389ad7fda5d2 <|
  consChunk 288 0x800000000000bc3d539c05ba8000000000058210b4033fea800000000000d6c22933898d <|
  consChunk 288 0x8000000000000054f35f3698800000000000ec84c37b668080000000000202cc9141548f <|
  0x80000000000178540199d7bc8000000000010aac5e81579080000000000000005583eac3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2887` pass. -/
theorem node2887_first : firstCheck 2887 node2887 = true := by
  cega

/-- The fields `13` to `24` of the node `2887` pass. -/
theorem node2887_second : fieldsCheck 13 12 2887 node2887 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
