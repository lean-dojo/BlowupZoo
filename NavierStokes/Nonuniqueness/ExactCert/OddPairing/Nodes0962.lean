/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0950
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7696` to `7703` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7696` to `7703`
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

* `node7696` to `node7703`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7696_first`, `_second` to `node7703_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7696`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7696 : ℕ :=
  consChunk 288 0x80000000000000e93a79b3fa80000000000000fe3e3035187fffffffffffff075dbee21d <|
  consChunk 288 0x800000000000007ebf21c0b67fffffffffffff61e9fcf8a07fffffffffffff4011c85e13 <|
  consChunk 288 0x7fffffffffffffbb3b617bad800000000000001efd53dfc07fffffffffffffa54d1cb72b <|
  consChunk 288 0x8000000000000014a80e85e97fffffffffffffd8a62ec4ec80000000000000335b2bc857 <|
  consChunk 288 0x7fffffffffffffe2b0f6e5967fffffffffffffe6aab3da978000000000000020aa6fcd5a <|
  consChunk 288 0x7ffffffffffffff5926bdd80800000000000001accdf8fdb80000000000000028ae04dc4 <|
  consChunk 288 0x7ffffffffffffffd049d45bf8000000000000010729737577ffffffffffffff198f6a1fd <|
  consChunk 288 0x7ffffffffffffff5852043b67fffffffffffffff004009bb7ffffffffffffff16da294ba <|
  consChunk 288 0x8000000595bc544350939bf980000005a4c4e70723bde34e8000000000000000bd8a743b <|
  consChunk 288 0x8000000186dc1ead83daf6d1800000028c6723cb9f1d63ec80000004561615bc1ffef31a <|
  consChunk 288 0x800000000d890b9d3d4b83cd800000007d0f6aeaeca513e780000000ebf40b84831cd97f <|
  consChunk 288 0x800000001b4f05e7d3da2003800000002fff6261ba3f4ba5800000004f146be638da0fb7 <|
  consChunk 288 0x8000000007844ab72e0438b9800000001095096406a22e798000000008df111746a6322e <|
  consChunk 288 0x800000000c790d055ad4af1c8000000000b702abe6be420a800000000e26ee4a4abb3be3 <|
  consChunk 288 0x80000000041af0a0c99185638000000005aabfbe3f0287a380000000015125a210f7ec4b <|
  consChunk 288 0x80000000000f0974622b78d380000000040a007d7a91beee80000000003d19dab9b91616 <|
  consChunk 288 0x800000000000000027f5ada180000000000c0fcdb3cd01d8800000000217f6590d6f674d <|
  0x8000000000099d48718c50bc8000000000099cd621b441a9800000000000000002fa0db0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7696` pass. -/
theorem node7696_first : firstCheck 7696 node7696 = true := by
  cega

/-- The fields `13` to `24` of the node `7696` pass. -/
theorem node7696_second : fieldsCheck 13 12 7696 node7696 = true := by
  cega

/-- The stored value of the node `7697`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7697 : ℕ :=
  consChunk 288 0x80000000000000e76976152880000000000000fbd32f1d877fffffffffffff0a25333042 <|
  consChunk 288 0x800000000000007e6b4e54b57fffffffffffff6270c348937fffffffffffff4113638d4d <|
  consChunk 288 0x7fffffffffffffbb98e73e48800000000000001ee231fdf17fffffffffffffa597dfaaf7 <|
  consChunk 288 0x80000000000000148a3dd6097fffffffffffffd8e688af58800000000000003302a94c84 <|
  consChunk 288 0x7fffffffffffffe2c37188547fffffffffffffe6c234331c8000000000000020892b594f <|
  consChunk 288 0x7ffffffffffffff59869a432800000000000001abfbeb338800000000000000286c5ecd5 <|
  consChunk 288 0x7ffffffffffffffcff689692800000000000001062f1aeb47ffffffffffffff19a0bdfc8 <|
  consChunk 288 0x7ffffffffffffff5a60cc3587ffffffffffffffefe25cd727ffffffffffffff186ef29c0 <|
  consChunk 288 0x8000000591ef946e1756712a800000059ffcf1d7a797847d8000000000000000b5f2f55e <|
  consChunk 288 0x80000001873db39a9a492f0d800000028c2dd5311e31a1e180000004543f27f794d20dd4 <|
  consChunk 288 0x800000000d8d5ea9e527ad5e800000007d403a5e1625eb7b80000000ec5f76d2671b2a8d <|
  consChunk 288 0x800000001b3ef4e1909cb9bc800000002feaabd1fe0fb1c2800000004f132f207f5b14e9 <|
  consChunk 288 0x80000000077c77908e5db440800000001092feeb10c0a74e8000000008db3e553e4181aa <|
  consChunk 288 0x800000000c8017bcf02ec41b8000000000b5b542d2463782800000000e2b5468559c092a <|
  consChunk 288 0x80000000041e6aa9c3c4f55b8000000005b2fec9effbe6398000000001526341f7b448ed <|
  consChunk 288 0x80000000000f50e354560ac380000000040e1ab843827f6280000000003e7f615eac57d6 <|
  consChunk 288 0x800000000000000027c2fa7c80000000000bf1a80e38c1d48000000002160f90e7fe9add <|
  0x8000000000099816bf2b685180000000000997a4633851df800000000000000002f7daf4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7697` pass. -/
theorem node7697_first : firstCheck 7697 node7697 = true := by
  cega

/-- The fields `13` to `24` of the node `7697` pass. -/
theorem node7697_second : fieldsCheck 13 12 7697 node7697 = true := by
  cega

/-- The stored value of the node `7698`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7698 : ℕ :=
  consChunk 288 0x80000000000000e58752d67780000000000000f957f07e957fffffffffffff0cfa033857 <|
  consChunk 288 0x800000000000007e0f7c426a7fffffffffffff63035a0d617fffffffffffff42241a8c1d <|
  consChunk 288 0x7fffffffffffffbbfa083e59800000000000001ec57e491f7fffffffffffffa5e74b3d96 <|
  consChunk 288 0x80000000000000146a1b92057fffffffffffffd92aaedb1d8000000000000032a6539f45 <|
  consChunk 288 0x7fffffffffffffe2d82930e67fffffffffffffe6db42e867800000000000002064b0b34e <|
  consChunk 288 0x7ffffffffffffff59e4e570a800000000000001ab10e2f98800000000000000282358d51 <|
  consChunk 288 0x7ffffffffffffffcfa69c7ae8000000000000010532e82ab7ffffffffffffff19c300cb6 <|
  consChunk 288 0x7ffffffffffffff5c80de4de7ffffffffffffffefb901a4b7ffffffffffffff1a0bce4c4 <|
  consChunk 288 0x800000058e12e59569766b4f800000059b2751e48db6069e8000000000000000af327e20 <|
  consChunk 288 0x800000018799e9d4bf31c626800000028beb379cb308d3bc800000045259e0f9df5ab1c2 <|
  consChunk 288 0x800000000d91a979f1a8cbea800000007d707e987c293b5280000000ecc8871f7fe26528 <|
  consChunk 288 0x800000001b2e822c65f77644800000002fd5d42dc95f4252800000004f11e550223c2ca9 <|
  consChunk 288 0x8000000007748c5a45d9c88480000000109069263e8380788000000008d7350d0336eca2 <|
  consChunk 288 0x800000000c86df29bf3473f98000000000b46701775ddff4800000000e2f5097c0426f90 <|
  consChunk 288 0x800000000421f2ff91eb6ef18000000005bb206ac8d086a3800000000153ad9dd208a20c <|
  consChunk 288 0x80000000000f9e70fcefa6e180000000041254b61fc4cc1280000000003fe66e942fdfe7 <|
  consChunk 288 0x80000000000000002791a64f80000000000bd581fa587731800000000214508e9f8abd33 <|
  0x80000000000992d3a5c33f9280000000000992613b2708bb800000000000000002f5a0cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7698` pass. -/
theorem node7698_first : firstCheck 7698 node7698 = true := by
  cega

/-- The fields `13` to `24` of the node `7698` pass. -/
theorem node7698_second : fieldsCheck 13 12 7698 node7698 = true := by
  cega

/-- The stored value of the node `7699`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7699 : ℕ :=
  consChunk 288 0x80000000000000e394cd99ee80000000000000f6cd436a977fffffffffffff0fdb69d5b6 <|
  consChunk 288 0x800000000000007dac0066d27fffffffffffff63a154e3f47fffffffffffff43435be32a <|
  consChunk 288 0x7fffffffffffffbc5e76373b800000000000001ea753ac4b7fffffffffffffa63b1654a2 <|
  consChunk 288 0x800000000000001447c405527fffffffffffffd9726b347f80000000000000324674ed1f <|
  consChunk 288 0x7fffffffffffffe2ef0be8517fffffffffffffe6f5d2e50a80000000000000203d1d87b8 <|
  consChunk 288 0x7ffffffffffffff5a4107ea0800000000000001aa0dcf9c680000000000000027d32ad12 <|
  consChunk 288 0x7ffffffffffffffcf5ae357a80000000000000104365b8527ffffffffffffff19f5c118a <|
  consChunk 288 0x7ffffffffffffff5eb077b017ffffffffffffffef88ff0977ffffffffffffff1baecef3e <|
  consChunk 288 0x800000058a26a83296a93dfc8000000596446536625cf77e8000000000000000a9410b3f <|
  consChunk 288 0x8000000187f0da0d8d14934e800000028b9f770c305ed80d8000000450668c943cc4fc6e <|
  consChunk 288 0x800000000d95ed63f8cf7707800000007da0421ecef5a36580000000ed2f4b70f4d2b764 <|
  consChunk 288 0x800000001b1db5b9715a9e61800000002fc0e54819a23cab800000004f1098932bd75d9b <|
  consChunk 288 0x80000000076c89ac72ec1a1780000000108d4bc2da53fcd68000000008d2f80f65284a14 <|
  consChunk 288 0x800000000c8d62a213d5df808000000000b317e411508ad5800000000e32e3131de86439 <|
  consChunk 288 0x8000000004258a446f0e6ca78000000005c323c5709d9d0480000000015504de85b51630 <|
  consChunk 288 0x80000000000ff1d00c25c04f800000000416ae2c8f3ce3d68000000000414e95e3fbc72a <|
  consChunk 288 0x80000000000000002761a7c980000000000bbb8ef7a48aac800000000212ba0bcf3fc534 <|
  0x8000000000098d7f3fc0d9e88000000000098d0cc3fc3e75800000000000000002f35f5a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7699` pass. -/
theorem node7699_first : firstCheck 7699 node7699 = true := by
  cega

/-- The fields `13` to `24` of the node `7699` pass. -/
theorem node7699_second : fieldsCheck 13 12 7699 node7699 = true := by
  cega

/-- The stored value of the node `7700`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7700 : ℕ :=
  consChunk 288 0x80000000000000e192c2e47080000000000000f4341710807fffffffffffff12c88345ae <|
  consChunk 288 0x800000000000007d41451f6f7fffffffffffff644a2f63ce7fffffffffffff44707b3159 <|
  consChunk 288 0x7fffffffffffffbcc5d30fec800000000000001e87d343557fffffffffffffa692e601ee <|
  consChunk 288 0x8000000000000014235a94167fffffffffffffd9bd7c5f0e8000000000000031e3652c47 <|
  consChunk 288 0x7fffffffffffffe307ff85ad7fffffffffffffe711d5e7cd800000000000002012993caa <|
  consChunk 288 0x7ffffffffffffff5a9a219d2800000000000001a8f3f3377800000000000000277be8b6f <|
  consChunk 288 0x7ffffffffffffffcf1449d90800000000000001033b3e43a7ffffffffffffff1a3874f78 <|
  consChunk 288 0x7ffffffffffffff60eda27b17ffffffffffffffef5386cf27ffffffffffffff1d55cd111 <|
  consChunk 288 0x80000005862b4708059c49d3800000059154932e35bbc2388000000000000000a4144547 <|
  consChunk 288 0x800000018842a0d2e269d859800000028b4ac5db809a0f7d800000044e65800c03d837ce <|
  consChunk 288 0x800000000d9a2bc904ffa9ea800000007dcf8fdaad0c679180000000ed93d49783f9f198 <|
  consChunk 288 0x800000001b0c97e99fe68619800000002fabe927e2118d4a800000004f0f53167f4dbcbe <|
  consChunk 288 0x8000000007647032c2ff5207800000001089ab0a4981716a8000000008ce8a602aded10e <|
  consChunk 288 0x800000000c93a19efb142a2f8000000000b1c7f3938cff3b800000000e360c77a3855a67 <|
  consChunk 288 0x800000000429310eb74d9b718000000005cb08114a61c4d78000000001566925d12d2cf4 <|
  consChunk 288 0x8000000000104aae3b07197780000000041b26cdaf755a67800000000042b770ea4e6818 <|
  consChunk 288 0x80000000000000002732f5c780000000000ba3facaf8abc28000000002114cacb0702bbd <|
  0x8000000000098819ad7028e480000000000987a71e12933f800000000000000002f116ae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7700` pass. -/
theorem node7700_first : firstCheck 7700 node7700 = true := by
  cega

/-- The fields `13` to `24` of the node `7700` pass. -/
theorem node7700_second : fieldsCheck 13 12 7700 node7700 = true := by
  cega

/-- The stored value of the node `7701`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7701 : ℕ :=
  consChunk 288 0x80000000000000df820f70a680000000000000f18d5a512d7fffffffffffff15c06c4aaf <|
  consChunk 288 0x800000000000007ccfb5a7d17fffffffffffff64fd64263d7fffffffffffff45aacb593f <|
  consChunk 288 0x7fffffffffffffbd2fc03ec6800000000000001e671e59437fffffffffffffa6ee5ed198 <|
  consChunk 288 0x8000000000000013fd039ccf7fffffffffffffda0b9fc40a80000000000000317d7d28d4 <|
  consChunk 288 0x7fffffffffffffe322e8f2267fffffffffffffe72f3e184b800000000000001fe54ca456 <|
  consChunk 288 0x7ffffffffffffff5aef50901800000000000001a7c490162800000000000000271d9dad3 <|
  consChunk 288 0x7ffffffffffffffced3bef81800000000000001024351a2f7ffffffffffffff1a8a97ddc <|
  consChunk 288 0x7ffffffffffffff633666a267ffffffffffffffef19d50307ffffffffffffff1efea96eb <|
  consChunk 288 0x80000005822123263c6da281800000058c583a4dc625dc1d80000000000000009fa0b437 <|
  consChunk 288 0x80000001888f55fb313844f4800000028aed5048d88f6d5a800000044c570822cfb51797 <|
  consChunk 288 0x800000000d9e65b58ef0bd86800000007dfe6fde82519cd580000000edf62f7b3529078f <|
  consChunk 288 0x800000001afb306beabdb95c800000002f96e85e063e4276800000004f0e1cd29b89be22 <|
  consChunk 288 0x80000000075c409a7f3e7f908000000010858b11ebefe6578000000008c9eeccc966670e <|
  consChunk 288 0x800000000c999b6aa8bd2f618000000000b07749340a854b800000000e38cd3067593a24 <|
  consChunk 288 0x80000000042ce7c955399b508000000005d2cc86ab83d00b800000000157da7b9e6a1719 <|
  consChunk 288 0x800000000010a8b82c588a2e80000000041fbe2bcfb9fe4e80000000004420a4489b3dc6 <|
  consChunk 288 0x80000000000000002705874c80000000000b8eea7a5282ce80000000021008eb335a0d15 <|
  0x80000000000982a30fd286c880000000000982306a79ea2d800000000000000002eec6e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7701` pass. -/
theorem node7701_first : firstCheck 7701 node7701 = true := by
  cega

/-- The fields `13` to `24` of the node `7701` pass. -/
theorem node7701_second : fieldsCheck 13 12 7701 node7701 = true := by
  cega

/-- The stored value of the node `7702`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7702 : ℕ :=
  consChunk 288 0x80000000000000dd63716db980000000000000eed9db4d6d7fffffffffffff18c26150e3 <|
  consChunk 288 0x800000000000007c57a944257fffffffffffff65ba83f7f67fffffffffffff46f1b8ce52 <|
  consChunk 288 0x7fffffffffffffbd9bee68f4800000000000001e455050de7fffffffffffffa74d364edb <|
  consChunk 288 0x8000000000000013d4de366f7fffffffffffffda5c9bd4c98000000000000031150954db <|
  consChunk 288 0x7fffffffffffffe33fb393f17fffffffffffffe74dff85a1800000000000001fb5597f14 <|
  consChunk 288 0x7ffffffffffffff5b3ffa1cd800000000000001a6809582380000000000000026b869515 <|
  consChunk 288 0x7ffffffffffffffce9a1fb7e800000000000001014ffc3537ffffffffffffff1aebc70c3 <|
  consChunk 288 0x7ffffffffffffff6588fa3b07ffffffffffffffeedd167267ffffffffffffff20a78f8a9 <|
  consChunk 288 0x800000057e08821f5196711680000005874f9ffb0f8dd7ff80000000000000009bdb0db7 <|
  consChunk 288 0x8000000188d70513fa5a6b8a800000028a87315344f1994c800000044a3b59098cdfae28 <|
  consChunk 288 0x800000000da29b942400554e800000007e2ce4c04582705d80000000ee566035f7dbcde1 <|
  consChunk 288 0x800000001ae9854469c1b961800000002f81e8acee1f358d800000004f0cf9c20c699e65 <|
  consChunk 288 0x800000000753fb8019542917800000001080eefc8989273c8000000008c527910a8d79b8 <|
  consChunk 288 0x800000000c9f4ed7d5aa2d408000000000af260d2faa6cfd800000000e3b24eef30456fb <|
  consChunk 288 0x800000000430ae9c46dc06888000000005da704cd6ed1c8080000000015958bca66d877e <|
  consChunk 288 0x8000000000110b9cff1b90a780000000042473a4ddafc2da80000000004589e2fa15e87b <|
  consChunk 288 0x800000000000000026d9538580000000000b7c7dbfdf790080000000020eef0573224ef8 <|
  0x8000000000097d1b7147c3ae8000000000097ca8b3a07693800000000000000002ec7017

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7702` pass. -/
theorem node7702_first : firstCheck 7702 node7702 = true := by
  cega

/-- The fields `13` to `24` of the node `7702` pass. -/
theorem node7702_second : fieldsCheck 13 12 7702 node7702 = true := by
  cega

/-- The stored value of the node `7703`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7703 : ℕ :=
  consChunk 288 0x80000000000000db37706b8c80000000000000ec1a2e0d0c7fffffffffffff1bcdd6bd3d <|
  consChunk 288 0x800000000000007bd952cee57fffffffffffff6681481b3e7fffffffffffff4844de39f6 <|
  consChunk 288 0x7fffffffffffffbe0a29cd03800000000000001e2279cf2f7fffffffffffffa7af40e3e7 <|
  consChunk 288 0x8000000000000013aaff2bd27fffffffffffffdab0483f218000000000000030aa3f433f <|
  consChunk 288 0x7fffffffffffffe35e573c0a7fffffffffffffe76e113c34800000000000001f82d3acda <|
  consChunk 288 0x7ffffffffffffff5b8c066a6800000000000001a5285e5e4800000000000000264c9893e <|
  consChunk 288 0x7ffffffffffffffce6824967800000000000001006207e297ffffffffffffff1b5bd6536 <|
  consChunk 288 0x7ffffffffffffff67e3e6c987ffffffffffffffee9e52adf7ffffffffffffff224f29834 <|
  consChunk 288 0x8000000579e1824b9db6e05780000005823ae5cac0e1bb99800000000000000098b9553c <|
  consChunk 288 0x800000018919a87ac9a5140d800000028a186b62e2d0b8ef80000004481283c03788f6ea <|
  consChunk 288 0x800000000da6cd02a413b95b800000007e5aea1f40fa1e8380000000eeb45f0fc3ecfc4c <|
  consChunk 288 0x800000001ad79a32d1cb0828800000002f6cec4d2e07de6a800000004f0be8f5956a38bc <|
  consChunk 288 0x80000000074ba16041f8c15980000000107bd87755173fb08000000008c0361db6cc6df1 <|
  consChunk 288 0x800000000ca4ba1222596eca8000000000add4711e65441c800000000e3d124f402612dd <|
  consChunk 288 0x8000000004348561d2fd9fd88000000005e1f26bbb10765c80000000015ae38e0b840aca <|
  consChunk 288 0x8000000000117310d2b5f0da800000000429465a3e58af90800000000046f2ef3dba836f <|
  consChunk 288 0x800000000000000026ae51be80000000000b6cd08e565d7980000000020dfef38ea71856 <|
  0x8000000000097782ddc054ad80000000000977100584ebaa800000000000000002ea125e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7703` pass. -/
theorem node7703_first : firstCheck 7703 node7703 = true := by
  cega

/-- The fields `13` to `24` of the node `7703` pass. -/
theorem node7703_second : fieldsCheck 13 12 7703 node7703 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
