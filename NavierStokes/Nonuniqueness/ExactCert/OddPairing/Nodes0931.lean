/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0919
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7448` to `7455` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7448` to `7455`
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

* `node7448` to `node7455`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7448_first`, `_second` to `node7455_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7448`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7448 : ℕ :=
  consChunk 288 0x7ffffffffffff5d5614dd6c57ffffffffffff27436234f3b8000000000000e015fe63c46 <|
  consChunk 288 0x7ffffffffffffbb1380f99a680000000000004635cc3c7ef8000000000000626ead9df96 <|
  consChunk 288 0x80000000000002524bdec54b7ffffffffffffecd9d2e960a8000000000000392cfa4fe76 <|
  consChunk 288 0x7fffffffffffff1ab0bc7b70800000000000019588e4d3d47ffffffffffffe6b5505f087 <|
  consChunk 288 0x80000000000000d33fee2b3380000000000000e0ceb492d97ffffffffffffeb17b672c76 <|
  consChunk 288 0x8000000000000045ab1e84997fffffffffffff730318eacc7fffffffffffffdf6f1a1f78 <|
  consChunk 288 0x8000000000000017db4d37c47fffffffffffff488b2119ec80000000000000b1387acb7f <|
  consChunk 288 0x800000000000002c2a478d388000000000000009cf583da680000000000000c6250e6073 <|
  consChunk 288 0x80000003a03624eb5351a550800000043be80ba7797a3f157ffffffffffffff4f8b768fd <|
  consChunk 288 0x80000000788f629cf6c8da2b80000000dafd59ff35170c2e8000000218187d9e1bec385d <|
  consChunk 288 0x80000000064239a7797726ce800000003d902b24fde9726880000000634acd6d93fba22c <|
  consChunk 288 0x800000000c601f6dde0dec9380000000122f4309651c0347800000001fe769e45e4630a7 <|
  consChunk 288 0x8000000003d5fa261bb21d5b8000000007243079744d88718000000003de58a4573e5095 <|
  consChunk 288 0x80000000032628af0e334e7980000000001d9c33c426cddc8000000004595e024ec0d364 <|
  consChunk 288 0x800000000268d6337d8d3bb58000000001e67f1dfb9e51b98000000000a3fd4dac24f2c9 <|
  consChunk 288 0x800000000012f4a8fc68f13a80000000027b0e4f2027ceb980000000002c6943dcf0fefb <|
  consChunk 288 0x800000000000000766751cb080000000000cadb5a798d9038000000000c158d127cecd33 <|
  0x800000000009ea1a9c06d61a800000000009e726099c88de800000000000000015304395

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7448` pass. -/
theorem node7448_first : firstCheck 7448 node7448 = true := by
  cega

/-- The fields `13` to `24` of the node `7448` pass. -/
theorem node7448_second : fieldsCheck 13 12 7448 node7448 = true := by
  cega

/-- The stored value of the node `7449`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7449 : ℕ :=
  consChunk 288 0x7ffffffffffff5e47895e41e7ffffffffffff290f01016c18000000000000ddbe24c8cc4 <|
  consChunk 288 0x7ffffffffffffbba0113ebe1800000000000045d1ee38fdd8000000000000620cf7ab7ba <|
  consChunk 288 0x800000000000025131e3a5d67ffffffffffffecee0e364d9800000000000038db694ae78 <|
  consChunk 288 0x7fffffffffffff1c5af91bc980000000000001910930ab4d7ffffffffffffe6e46e48608 <|
  consChunk 288 0x80000000000000d42c8d1e1480000000000000df4031b8927ffffffffffffeb27aac0760 <|
  consChunk 288 0x800000000000004428fea5317fffffffffffff73cf84f0597fffffffffffffdfafa6d434 <|
  consChunk 288 0x8000000000000017d632141b7fffffffffffff4b9ccc8f0b80000000000000af617e432f <|
  consChunk 288 0x800000000000002d63e98c818000000000000009076fa52080000000000000c692f397f7 <|
  consChunk 288 0x80000003a3476907f81dfcb78000000440c46f134ff5e3437ffffffffffffff5823b6ff0 <|
  consChunk 288 0x80000000790a45689c2ab86c80000000dc47f05dcf27bd7a800000021a9835d5d6060fbf <|
  consChunk 288 0x80000000064c878171207721800000003de6170458b631f580000000638225b14cd132e7 <|
  consChunk 288 0x800000000c6127609d1b7db680000000123618acb2fe6dbb800000002025f378ef703b81 <|
  consChunk 288 0x8000000003da87cdd3dda67e8000000007350853fca9b37c8000000003e27ac328ca112f <|
  consChunk 288 0x800000000325de2fad07fca880000000001d936933277ff880000000046544839ed0d0e4 <|
  consChunk 288 0x800000000266ef67f23ec9ab8000000001e6faa93d19d4d08000000000a2eb9c2533820a <|
  consChunk 288 0x800000000012df7ab0fee7be8000000002846fe545dd759d80000000002c75a78403ffc1 <|
  consChunk 288 0x80000000000000074303116280000000000c955327efa76f8000000000c2aaf532b27bfb <|
  0x800000000009e780a2bf5ead800000000009e496257085f5800000000000000014f81019

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7449` pass. -/
theorem node7449_first : firstCheck 7449 node7449 = true := by
  cega

/-- The fields `13` to `24` of the node `7449` pass. -/
theorem node7449_second : fieldsCheck 13 12 7449 node7449 = true := by
  cega

/-- The stored value of the node `7450`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7450 : ℕ :=
  consChunk 288 0x7ffffffffffff5f3bf6231ef7ffffffffffff2adb686bbbb8000000000000db687fb66b4 <|
  consChunk 288 0x7ffffffffffffbc2d147204c8000000000000456cf78cd9a800000000000061a8a7ee148 <|
  consChunk 288 0x800000000000025004bceb2c7ffffffffffffed02e6703ee800000000000038886c6c8ff <|
  consChunk 288 0x7fffffffffffff1e0f41b47f800000000000018c8a7ea1917ffffffffffffe7132af12a3 <|
  consChunk 288 0x80000000000000d50f9f248e80000000000000ddaf2670667ffffffffffffeb38e5030a8 <|
  consChunk 288 0x8000000000000042b5c937187fffffffffffff7493d487c57fffffffffffffdff77a44df <|
  consChunk 288 0x8000000000000017d81ed20e7fffffffffffff4eb141208b80000000000000ad8bcc951a <|
  consChunk 288 0x800000000000002ea56914c08000000000000008451f4c5980000000000000c6e6e05ca3 <|
  consChunk 288 0x80000003a667306a813511868000000445a6166bf415a5c07ffffffffffffff61327d1f0 <|
  consChunk 288 0x8000000079886070a45a718880000000dd977770b2145ef9800000021d209f86e143fdca <|
  consChunk 288 0x800000000656f1110b864723800000003e3c630fb1ad5ffa8000000063bac27f074b679c <|
  consChunk 288 0x800000000c62184322c294b680000000123dc58d8ba81df2800000002065a2de2978d2ea <|
  consChunk 288 0x8000000003df2511ec3f8cb3800000000745dc68458ba1b98000000003e67dff7e5a08af <|
  consChunk 288 0x800000000325d101f89b09b780000000001d861acfd8deee8000000004717ddc02dcbe6f <|
  consChunk 288 0x800000000264d323d2f6a6728000000001e7744c767495928000000000a1f369e39c70b3 <|
  consChunk 288 0x800000000012cf5592d1318a80000000028dd0ae533a4fa080000000002c870919e6802f <|
  consChunk 288 0x80000000000000072042ec4380000000000c791debf5e0588000000000c4225e546d1a14 <|
  0x800000000009e4dde386453a800000000009e1fd4cd7d9ae800000000000000014c0589f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7450` pass. -/
theorem node7450_first : firstCheck 7450 node7450 = true := by
  cega

/-- The fields `13` to `24` of the node `7450` pass. -/
theorem node7450_second : fieldsCheck 13 12 7450 node7450 = true := by
  cega

/-- The stored value of the node `7451`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7451 : ℕ :=
  consChunk 288 0x7ffffffffffff6033508764d7ffffffffffff2ca89467c5f8000000000000d9150adde6e <|
  consChunk 288 0x7ffffffffffffbcba892a38680000000000004506e9a941d80000000000006141c4db6bf <|
  consChunk 288 0x800000000000024ec45d5c107ffffffffffffed185994f7e8000000000000383408b375b <|
  consChunk 288 0x7fffffffffffff1fcd4a9bb180000000000001880d07f9b77ffffffffffffe7418ad6af4 <|
  consChunk 288 0x80000000000000d5e8bc08d080000000000000dc1bacae697ffffffffffffeb4b61d5a06 <|
  consChunk 288 0x80000000000000415161808b7fffffffffffff755057a9d17fffffffffffffe04638127a <|
  consChunk 288 0x8000000000000017e0e2111d7fffffffffffff51c7c069f080000000000000abb770e359 <|
  consChunk 288 0x800000000000002fede59b0f800000000000000788d0238280000000000000c721004bff <|
  consChunk 288 0x80000003a99517e5ecfb4163800000044a8caf368f64951b7ffffffffffffff6ab0101a4 <|
  consChunk 288 0x800000007a09a52bc9b828ab80000000deebda8405de2329800000021fb18eec52d58368 <|
  consChunk 288 0x80000000066174fc1eaec12f800000003e9305a7084f9a808000000063f49b912c502f1b <|
  consChunk 288 0x800000000c62f381b16dfbb880000000124647e9d8436da08000000020a6710173f427d7 <|
  consChunk 288 0x8000000003e3d1febb0fc174800000000756a873f288cf6b8000000003ea61ae076a34fc <|
  consChunk 288 0x800000000326012f38a759c980000000001d744eab8e60df80000000047e0842517f35c1 <|
  consChunk 288 0x8000000002628398048a23928000000001e7ebf6252ff0578000000000a114d4c58c6f56 <|
  consChunk 288 0x800000000012c49bde30a0cd8000000002972d02f521aedf80000000002c9d6bdf6e8332 <|
  consChunk 288 0x8000000000000006fe30db8f80000000000c5930664d0f408000000000c5bf384d0a39d0 <|
  0x800000000009e2325f2903e9800000000009df5b81cffa26800000000000000014891c5e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7451` pass. -/
theorem node7451_first : firstCheck 7451 node7451 = true := by
  cega

/-- The fields `13` to `24` of the node `7451` pass. -/
theorem node7451_second : fieldsCheck 13 12 7451 node7451 = true := by
  cega

/-- The stored value of the node `7452`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7452 : ℕ :=
  consChunk 288 0x7ffffffffffff612d8f6047b7ffffffffffff2e7681f9def8000000000000d6c3c0bc70e <|
  consChunk 288 0x7ffffffffffffbd486f77a858000000000000449fc48d645800000000000060d8536d0e2 <|
  consChunk 288 0x800000000000024d70a2588b7ffffffffffffed2e663222e800000000000037de41ae3a6 <|
  consChunk 288 0x7fffffffffffff2194d3df13800000000000018390f2edf17ffffffffffffe76f93b996b <|
  consChunk 288 0x80000000000000d6b772a71f80000000000000da85e131ab7ffffffffffffeb5f1eb152c <|
  consChunk 288 0x800000000000003ffb9b7e517fffffffffffff7605645fee7fffffffffffffe09b7c7a40 <|
  consChunk 288 0x8000000000000017f04fe8187fffffffffffff54df98806d80000000000000a9e478c34a <|
  consChunk 288 0x80000000000000313c8022458000000000000006d2ecc3b580000000000000c741828690 <|
  consChunk 288 0x80000003acd0a9573302d1e0800000044f77d440bb69e89e7ffffffffffffff74943c87f <|
  consChunk 288 0x800000007a8e0081fb4581a380000000e044fdef9cfa809f80000002224aca244ddd6f27 <|
  consChunk 288 0x80000000066c119b25de4d42800000003ee9f21d22327b9080000000642fa42cb2cfd56e <|
  consChunk 288 0x800000000c63b9bc054a3a0480000000124f9cef59490ebe8000000020e8553acdfbccee <|
  consChunk 288 0x8000000003e88e978a2cba3180000000076767a844b746aa8000000003ee24de2dee01c5 <|
  consChunk 288 0x8000000003266e8f3313e8e580000000001d5e16f0392fb580000000048ae19edc25396e <|
  consChunk 288 0x80000000026002dfc3e7d66c8000000001e8618da9d3422f8000000000a04fdfae43a981 <|
  consChunk 288 0x800000000012bfa0ab93e2868000000002a081189d5c7c5d80000000002cb8d3c4d6244c <|
  consChunk 288 0x8000000000000006dcc9251a80000000000c35b16856872d8000000000c781a9bbdf6314 <|
  0x800000000009df7ddc939082800000000009dcb08c6c8b9b800000000000000014525a8b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7452` pass. -/
theorem node7452_first : firstCheck 7452 node7452 = true := by
  cega

/-- The fields `13` to `24` of the node `7452` pass. -/
theorem node7452_second : fieldsCheck 13 12 7452 node7452 = true := by
  cega

/-- The stored value of the node `7453`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7453 : ℕ :=
  consChunk 288 0x7ffffffffffff622aa9d3f7c7ffffffffffff30452e20e2d8000000000000d4749ba68ab <|
  consChunk 288 0x7ffffffffffffbdd6c7e26b98000000000000443787cd9908000000000000606c5830c3b <|
  consChunk 288 0x800000000000024c09623d727ffffffffffffed450b14fa5800000000000037871a67ae6 <|
  consChunk 288 0x7fffffffffffff2365a24db0800000000000017f165d4f6c7ffffffffffffe79d4bd1fa6 <|
  consChunk 288 0x80000000000000d77b50b5ab80000000000000d8ede24dac7ffffffffffffeb74195d758 <|
  consChunk 288 0x800000000000003eb4426bb37fffffffffffff76b352fdfc7fffffffffffffe0f6e0ab15 <|
  consChunk 288 0x8000000000000018063e036d7fffffffffffff57f81ee0c280000000000000a812f2ed22 <|
  consChunk 288 0x8000000000000032905c0b23800000000000000623dd72f880000000000000c7489bd26c <|
  consChunk 288 0x80000003b0196646853de90280000004546716eedf8c214c7ffffffffffffff7ed689b3a <|
  consChunk 288 0x800000007b155dfbd200052380000000e1a2c3cc66fc02508000000224ec113d51ffaff1 <|
  consChunk 288 0x800000000676c529f27e3edb800000003f411a682a2123c480000000646bcdb07fb423de <|
  consChunk 288 0x800000000c646b4256f7bd71800000001259c184342ec0eb80000000212b466caacbe845 <|
  consChunk 288 0x8000000003ed5adac46da1ec80000000077814f671dd6cb88000000003f1c682a625d864 <|
  consChunk 288 0x80000000032718e64722adfb80000000001d43901ffbbbfb80000000049807bc5c2dbaaf <|
  consChunk 288 0x80000000025d531a966396cd8000000001e8d4f6da71276880000000009fa4830c27f899 <|
  consChunk 288 0x800000000012c0a4feb5c5d38000000002a9c914fe348e7380000000002cd94429eb185c <|
  consChunk 288 0x8000000000000006bc0825b080000000000c0ed210bd53278000000000c969da70bd07ae <|
  0x800000000009dcbff4139365800000000009d9fc061ac85b8000000000000000141c125b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7453` pass. -/
theorem node7453_first : firstCheck 7453 node7453 = true := by
  cega

/-- The fields `13` to `24` of the node `7453` pass. -/
theorem node7453_second : fieldsCheck 13 12 7453 node7453 = true := by
  cega

/-- The stored value of the node `7454`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7454 : ℕ :=
  consChunk 288 0x7ffffffffffff632a96235447ffffffffffff321494b573c8000000000000d22796e53bd <|
  consChunk 288 0x7ffffffffffffbe659252b68800000000000043ce33adcb580000000000005ffdd86a060 <|
  consChunk 288 0x800000000000024a8e7c29f37ffffffffffffed5c46efa548000000000000372e96682cb <|
  consChunk 288 0x7fffffffffffff253f77cb54800000000000017a9d6847a07ffffffffffffe7cab8ecd13 <|
  consChunk 288 0x80000000000000d833eb551080000000000000d753ce54827ffffffffffffeb8a4f4d930 <|
  consChunk 288 0x800000000000003d7b20262c7fffffffffffff775a7a18fe7fffffffffffffe157ffcf07 <|
  consChunk 288 0x8000000000000018227f13387fffffffffffff5b10aacbc480000000000000a642eda06a <|
  consChunk 288 0x8000000000000033e89fc8d180000000000000057c03930480000000000000c73688c6a7 <|
  consChunk 288 0x80000003b36ed45f9a81809980000004595a0aa28c1d5d927ffffffffffffff896e77675 <|
  consChunk 288 0x800000007b9fab4195da091980000000e30511278845d960800000022795278d53f1295f <|
  consChunk 288 0x8000000006818dfeb5ce8fe0800000003f9871236606b3498000000064a90a8ff9d253cf <|
  consChunk 288 0x800000000c6508a661e31df0800000001264b31abbba31e780000000216f3c3c365cf175 <|
  consChunk 288 0x8000000003f236c71e22e4ac800000000788ab6c3a2569a28000000003f545a4308a96a5 <|
  consChunk 288 0x80000000032800052cedc81480000000001d24de39f2945c8000000004a5787ccf3416f9 <|
  consChunk 288 0x80000000025a768baea01d428000000001e946166e2081d680000000009f12bba4a09b26 <|
  consChunk 288 0x800000000012c7d6a4b3f1db8000000002b30124fce7f38280000000002cfebf0c0fe7d2 <|
  consChunk 288 0x80000000000000069bea507c80000000000be4cbb0ae58488000000000cb77f9b1b8d52c <|
  0x800000000009d9f823a64842800000000009d73d6def9655800000000000000013e64301

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7454` pass. -/
theorem node7454_first : firstCheck 7454 node7454 = true := by
  cega

/-- The fields `13` to `24` of the node `7454` pass. -/
theorem node7454_second : fieldsCheck 13 12 7454 node7454 = true := by
  cega

/-- The stored value of the node `7455`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7455 : ℕ :=
  consChunk 288 0x7ffffffffffff642d48ae06d7ffffffffffff33e4af829678000000000000cfdcafa1e65 <|
  consChunk 288 0x7ffffffffffffbef4cd2389880000000000004363ca0e0a480000000000005f8cdb01ca5 <|
  consChunk 288 0x8000000000000248ffe58d1f7ffffffffffffed741809183800000000000036d4ba916e5 <|
  consChunk 288 0x7fffffffffffff27220caa33800000000000017626428fff7ffffffffffffe7f7dfa66c4 <|
  consChunk 288 0x80000000000000d8e0e6779d80000000000000d5b7c1f9c27ffffffffffffeba1bd124c1 <|
  consChunk 288 0x800000000000003c5003c82f7fffffffffffff77fb2b254c7fffffffffffffe1be7ba723 <|
  consChunk 288 0x800000000000001844de959d7fffffffffffff5e2890618f80000000000000a47475174d <|
  consChunk 288 0x800000000000003544755aa78000000000000004dbb5805a80000000000000c70b8f764c <|
  consChunk 288 0x80000003b6d0890ee2567e00800000045e504fbf9cae82647ffffffffffffff9453b7259 <|
  consChunk 288 0x800000007c2cdb2820c943eb80000000e46bd29430f466b1800000022a45dc4ef51f1068 <|
  consChunk 288 0x80000000068c6abb9f4e8a8e800000003fefeb7390afbe338000000064e7511378cda48d <|
  consChunk 288 0x800000000c659340621a05e180000000127070626b1a95d98000000021b4301f448493e9 <|
  consChunk 288 0x8000000003f7226097b0c773800000000799268d471936198000000003f8a1938b7f11e0 <|
  consChunk 288 0x80000000032923e38d4dedd580000000001d02296c5a7a5a8000000004b33207219f1393 <|
  consChunk 288 0x8000000002576fb728f870048000000001e9b4d64f25fb1a80000000009e9a9479fba099 <|
  consChunk 288 0x800000000012d55121ae73ae8000000002bc2592cb0d3bf580000000002d2944ce16e8ee <|
  consChunk 288 0x80000000000000067c6c2e7080000000000bb7de282d6a278000000000cdac42ee4f6608 <|
  0x800000000009d725ea4b54f5800000000009d47443fa957d800000000000000013b0ebaf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7455` pass. -/
theorem node7455_first : firstCheck 7455 node7455 = true := by
  cega

/-- The fields `13` to `24` of the node `7455` pass. -/
theorem node7455_second : fieldsCheck 13 12 7455 node7455 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
