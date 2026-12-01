/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0928
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7520` to `7527` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7520` to `7527`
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

* `node7520` to `node7527`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7520_first`, `_second` to `node7527_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7520`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7520 : ℕ :=
  consChunk 288 0x7ffffffffffffb1b5dc6f3137ffffffffffffa69157e42a980000000000004f96842d6b3 <|
  consChunk 288 0x7ffffffffffffe31349b5d3180000000000002374e4e5a13800000000000035b09bdcec6 <|
  consChunk 288 0x8000000000000166735c0daa7fffffffffffff6556ce42ae80000000000001a66a79612c <|
  consChunk 288 0x7fffffffffffffb1194a62c9800000000000008bd32ae9817fffffffffffff22b1826889 <|
  consChunk 288 0x8000000000000099a3f812158000000000000069bd3981fc7fffffffffffff727592d786 <|
  consChunk 288 0x8000000000000036576b33d07fffffffffffff98c272e4ee7ffffffffffffffe7decbe21 <|
  consChunk 288 0x800000000000002079d6b4a37fffffffffffffd66823bc4d8000000000000040c0f94562 <|
  consChunk 288 0x800000000000004a2acd3c28800000000000001557d752b5800000000000004c9f618286 <|
  consChunk 288 0x80000004cc7ff706d1239bbc800000059884a19323621f4a800000000000000a8a5b1915 <|
  consChunk 288 0x80000000b5c2f53c1be49168800000015ff675c59a841df080000003083ae4ddfd2f9375 <|
  consChunk 288 0x80000000097a183470b48c68800000005512538d57583605800000007d5729150352e41a <|
  consChunk 288 0x800000000e0784ee62568fe0800000001be8553ae4c421e380000000386fad5714400547 <|
  consChunk 288 0x8000000005bab1c591fc1e3f8000000009ae2851aeafa15c800000000447f1fd133bd688 <|
  consChunk 288 0x80000000053f8c3ab4cbe330800000000020855b5dcf59758000000008e7f6c20952c7de <|
  consChunk 288 0x80000000020544b672151c5c8000000001f8e8c0bc05f2cd8000000001358e0a825d7710 <|
  consChunk 288 0x80000000002f2091dcceddd080000000035c8a7c57baaa4b80000000005e326c9fa33469 <|
  consChunk 288 0x8000000000000001f25ec02b8000000000153d55e6905434800000000223a7df1e1ab528 <|
  0x800000000008c97c2eb3a220800000000008c843ada43d0180000000000000000992e6fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7520` pass. -/
theorem node7520_first : firstCheck 7520 node7520 = true := by
  cega

/-- The fields `13` to `24` of the node `7520` pass. -/
theorem node7520_second : fieldsCheck 13 12 7520 node7520 = true := by
  cega

/-- The stored value of the node `7521`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7521 : ℕ :=
  consChunk 288 0x7ffffffffffffb2eb8d4b16f7ffffffffffffa824121e31780000000000004dfe9100c18 <|
  consChunk 288 0x7ffffffffffffe392d5b672e800000000000022f30d6398d800000000000034f4a3a9558 <|
  consChunk 288 0x8000000000000161bc22e5747fffffffffffff67c33f57cb800000000000019f48a23a53 <|
  consChunk 288 0x7fffffffffffffb2d1fae7d380000000000000895b114aef7fffffffffffff252377187f <|
  consChunk 288 0x800000000000009758954d8780000000000000682f0392b57fffffffffffff758ba67dca <|
  consChunk 288 0x80000000000000366923b8a17fffffffffffff99a9daff047ffffffffffffffe960dc2d0 <|
  consChunk 288 0x800000000000002010a3c9ab7fffffffffffffd6d0d3fa6d800000000000003f8f2f3b63 <|
  consChunk 288 0x80000000000000490965137c8000000000000015cf3fb910800000000000004a9eaf48a0 <|
  consChunk 288 0x80000004d0fde59d6c7d90ec800000059cb739228d4d96f98000000000000009fcce60fd <|
  consChunk 288 0x80000000b6ed8596586d1f9980000001623e3c1a7806eb5b800000030c0b426b92b873c2 <|
  consChunk 288 0x8000000009847ac51008cd6c80000000555a124bb225af02800000007dd62a1d0490d4cc <|
  consChunk 288 0x800000000e190bdb75bdd010800000001c22f0f207ed395d8000000038cdc5801b87c81a <|
  consChunk 288 0x8000000005c353d16dc8d24c8000000009aebfd6ce32882e80000000044a3b99eaada235 <|
  consChunk 288 0x80000000054c872a25a1ef418000000000213ab3dd4354188000000008f375da8dada847 <|
  consChunk 288 0x80000000020907ff1556a06e8000000001f9395aedc20f5b80000000013a442326244b41 <|
  consChunk 288 0x8000000000300b969b42607680000000035ab16040359d4b80000000005eb60442abf28c <|
  consChunk 288 0x8000000000000001e948fc068000000000156c65088b8b478000000002278abd634c2ec6 <|
  0x800000000008c40c9a0dc6b1800000000008c2d7ec27d309800000000000000009775e8e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7521` pass. -/
theorem node7521_first : firstCheck 7521 node7521 = true := by
  cega

/-- The fields `13` to `24` of the node `7521` pass. -/
theorem node7521_second : fieldsCheck 13 12 7521 node7521 = true := by
  cega

/-- The stored value of the node `7522`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7522 : ℕ :=
  consChunk 288 0x7ffffffffffffb4203625af37ffffffffffffa9b44f59a2480000000000004c6a070429c <|
  consChunk 288 0x7ffffffffffffe41197a637a8000000000000227181fd56780000000000003438c8f81b2 <|
  consChunk 288 0x800000000000015d017df0bb7fffffffffffff6a2e52700680000000000001982e41ea50 <|
  consChunk 288 0x7fffffffffffffb484b1238c8000000000000086eb8b33b77fffffffffffff27964ba5d6 <|
  consChunk 288 0x8000000000000095087b5f858000000000000066a284498a7fffffffffffff789c0c2f05 <|
  consChunk 288 0x800000000000003675e55aa47fffffffffffff9a963274e47ffffffffffffffeaaa1a874 <|
  consChunk 288 0x800000000000001fa2812e0c7fffffffffffffd732ba86a9800000000000003e607221ae <|
  consChunk 288 0x8000000000000047e1483d6b800000000000001641d1cbc48000000000000048a69dda23 <|
  consChunk 288 0x80000004d57877d06aa7291380000005a0e133e622fa874680000000000000096b77a2dc <|
  consChunk 288 0x80000000b819a92393fd190b800000016487a07e6ce9fb28800000030fdbab5b6a51a42a <|
  consChunk 288 0x80000000098ec732e5ef58218000000055a147a8e4e981bf800000007e55e25259f9a559 <|
  consChunk 288 0x800000000e2af2ec4dad7f3c800000001c5df42477efe4e680000000392b6b271bb6544f <|
  consChunk 288 0x8000000005cbfd145d6bfe5f8000000009af457f9a48f71480000000044ca20437c339f1 <|
  consChunk 288 0x8000000005598894ba6bc5b6800000000021f46554689be68000000008fe9ba9de37ac5a <|
  consChunk 288 0x80000000020cf2310d995cf38000000001f98e17cf8d854080000000013f05c45e4d76a7 <|
  consChunk 288 0x800000000030fedebe6dca22800000000358e413055119d680000000005f2aa39611af65 <|
  consChunk 288 0x8000000000000001e05dd628800000000015983b3c96f0ab80000000022b43fb98e8bf24 <|
  0x800000000008be92f8a655a9800000000008bd6214992d1c8000000000000000095c1439

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7522` pass. -/
theorem node7522_first : firstCheck 7522 node7522 = true := by
  cega

/-- The fields `13` to `24` of the node `7522` pass. -/
theorem node7522_second : fieldsCheck 13 12 7522 node7522 = true := by
  cega

/-- The stored value of the node `7523`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7523 : ℕ :=
  consChunk 288 0x7ffffffffffffb553c8bb9087ffffffffffffab4203479a080000000000004ad8ed1c3f8 <|
  consChunk 288 0x7ffffffffffffe48f8a78f86800000000000021f0493d7348000000000000337d16c54e2 <|
  consChunk 288 0x800000000000015843d5013e7fffffffffffff6c97dd1e2980000000000001911bc6dfa5 <|
  consChunk 288 0x7fffffffffffffb63158f31080000000000000848493d2d77fffffffffffff2a09ed292e <|
  consChunk 288 0x8000000000000092b40d3ff4800000000000006517c313bc7fffffffffffff7ba67419bf <|
  consChunk 288 0x80000000000000367d92dac57fffffffffffff9b8767d6fc7ffffffffffffffebbbb7e03 <|
  consChunk 288 0x800000000000001f2f8acdaa7fffffffffffffd78e27c84f800000000000003d34c5768c <|
  consChunk 288 0x8000000000000046b2e97bfd8000000000000016af54669f8000000000000046b7624101 <|
  consChunk 288 0x80000004d9ef7941e853403780000005a5026b89949fc9318000000000000008d6ab5fb4 <|
  consChunk 288 0x80000000b9475ab48a1dd9eb8000000166d293b4cb651e208000000313abfb5c07022ae1 <|
  consChunk 288 0x800000000998fd0f8a5f89af8000000055e7f265f6b60e14800000007ed65002b25c75e5 <|
  consChunk 288 0x800000000e3d3a085be5d020800000001c995bab19f7dbd48000000039889796cf80982d <|
  consChunk 288 0x8000000005d4ad213cf8aa0b8000000009afbc2568969e7480000000044f25cd8fedbadb <|
  consChunk 288 0x8000000005668ec7b6c7e45e800000000022b2325b8297e980000000090967994ed1eb6b <|
  consChunk 288 0x8000000002110308d77a706c8000000001f9e72c1c30f694800000000143d1eb67c343bf <|
  consChunk 288 0x800000000031fa364e750c26800000000357243d318f8fe580000000005f8fd7d11b8081 <|
  consChunk 288 0x8000000000000001d79c884a800000000015c13111947d8580000000022ed3bb97313f89 <|
  0x800000000008b90f03c16a00800000000008b7e1e0653708800000000000000009410765

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7523` pass. -/
theorem node7523_first : firstCheck 7523 node7523 = true := by
  cega

/-- The fields `13` to `24` of the node `7523` pass. -/
theorem node7523_second : fieldsCheck 13 12 7523 node7523 = true := by
  cega

/-- The stored value of the node `7524`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7524 : ℕ :=
  consChunk 288 0x7ffffffffffffb68638227a27ffffffffffffaccd232d7318000000000000494b48bdae3 <|
  consChunk 288 0x7ffffffffffffe50ca9bb0fb8000000000000216f68efbb8800000000000032c1970d7a5 <|
  consChunk 288 0x8000000000000153838c7b9d7fffffffffffff6effb72952800000000000018a1198ac49 <|
  consChunk 288 0x7fffffffffffffb7d7df7b5f80000000000000822624b0ed7fffffffffffff2c7e49c2df <|
  consChunk 288 0x80000000000000905bad9eca80000000000000638ec3a42b7fffffffffffff7eaa908a02 <|
  consChunk 288 0x800000000000003680136f2d7fffffffffffff9c7d6a82417ffffffffffffffec9725dfd <|
  consChunk 288 0x800000000000001eb7db3bba7fffffffffffffd7e36cf5ea800000000000003c0c287ce7 <|
  consChunk 288 0x80000000000000457eb8f9cf8000000000000017178e9cd58000000000000044d12a2eb3 <|
  consChunk 288 0x80000004de62d64d00bfdacd80000005a91ad809b0a5fdaa80000000000000083ec15c4e <|
  consChunk 288 0x80000000ba769ec6ef0a8ddb80000001691f15f2655b934680000003177c288813182f25 <|
  consChunk 288 0x8000000009a31c97caed68c680000000562e170d36eb3d4f800000007f5779150d506189 <|
  consChunk 288 0x800000000e4fe23f3f1d341c800000001cd5268b0b956c688000000039e54841146e0d86 <|
  consChunk 288 0x8000000005dd6398b8491ffb8000000009b0279f5cfd6909800000000451c7f19864bec5 <|
  consChunk 288 0x8000000005739876100a8f4280000000002373e24e9a77f0800000000913da11dfe73fb4 <|
  consChunk 288 0x8000000002153a7c647e97368000000001fa44d98360b628800000000148a7af9bd3f340 <|
  consChunk 288 0x800000000032fd54dc5b9c1a80000000035573a871b8862d80000000005fe525287a9a10 <|
  consChunk 288 0x8000000000000001cf04500e800000000015e7b42ee7ae278000000002323a5ac3566f3b <|
  0x800000000008b380b6eb6641800000000008b2574b401adf80000000000000000926377a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7524` pass. -/
theorem node7524_first : firstCheck 7524 node7524 = true := by
  cega

/-- The fields `13` to `24` of the node `7524` pass. -/
theorem node7524_second : fieldsCheck 13 12 7524 node7524 = true := by
  cega

/-- The stored value of the node `7525`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7525 : ℕ :=
  consChunk 288 0x7ffffffffffffb7b77955fe17ffffffffffffae55a66fed9800000000000047c11d6c153 <|
  consChunk 288 0x7ffffffffffffe588f206cca800000000000020eee5a765b80000000000003206524da3c <|
  consChunk 288 0x800000000000014ec0fef0ff7fffffffffffff7165bcdfd4800000000000018310116547 <|
  consChunk 288 0x7fffffffffffffb978361361800000000000007fd03111917fffffffffffff2ef356364b <|
  consChunk 288 0x800000000000008dffbb6b03800000000000006207865c057fffffffffffff81a819e5f0 <|
  consChunk 288 0x80000000000000367d5014867fffffffffffff9d782c5dbb7ffffffffffffffed3dfa070 <|
  consChunk 288 0x800000000000001e3b8d39d47fffffffffffffd832de3856800000000000003ae696a23d <|
  consChunk 288 0x80000000000000444523b16480000000000000177a4960a18000000000000042f41ae8dc <|
  consChunk 288 0x80000004e2d2972b761d9aa880000005ad2a8ba5abf57d408000000000000007a41325ef <|
  consChunk 288 0x80000000bba7818be06a208a800000016b6d341b808a1596800000031b4c3f69f59ec33e <|
  consChunk 288 0x8000000009ad269af1f3ca7a800000005673bf1dc59aa350800000007fd969a0e066062a <|
  consChunk 288 0x800000000e62ed7a81576f0c800000001d11557fc6c744b5800000003a417e2889098e04 <|
  consChunk 288 0x8000000005e6202819c05e848000000009b08c92fe0843ba80000000045489bc2de46b95 <|
  consChunk 288 0x800000000580a4a9ba2e6420800000000024394565c16c7c80000000091df460859a4ca6 <|
  consChunk 288 0x80000000021998ace6390c628000000001faa76d7266514780000000014d863dd8ab6cbc <|
  consChunk 288 0x80000000003407dbe7bc82d6800000000353d435e6fadbef8000000000602a0500a00929 <|
  consChunk 288 0x8000000000000001c6946eeb8000000000160c4892496d4c800000000235786c0b02cac9 <|
  0x800000000008ade84a5bff7a800000000008acc28d8869eb8000000000000000090ba3e4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7525` pass. -/
theorem node7525_first : firstCheck 7525 node7525 = true := by
  cega

/-- The fields `13` to `24` of the node `7525` pass. -/
theorem node7525_second : fieldsCheck 13 12 7525 node7525 = true := by
  cega

/-- The stored value of the node `7526`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7526 : ℕ :=
  consChunk 288 0x7ffffffffffffb8e783605297ffffffffffffafdb86af93b8000000000000463a6ca0b93 <|
  consChunk 288 0x7ffffffffffffe60461413348000000000000206ec288e0f8000000000000314b4f54bce <|
  consChunk 288 0x8000000000000149fc78f85f7fffffffffffff73c9d07978800000000000017c1779c53e <|
  consChunk 288 0x7fffffffffffffbb125481e0800000000000007d82a2998c7fffffffffffff316911cc50 <|
  consChunk 288 0x800000000000008ba08f41e780000000000000608209648d7fffffffffffff849ed1b62d <|
  consChunk 288 0x800000000000003675311ded7fffffffffffff9e77a2a46a7ffffffffffffffedb1ccfd4 <|
  consChunk 288 0x800000000000001dbabd95d47fffffffffffffd87cd429168000000000000039c408afd9 <|
  consChunk 288 0x80000000000000430693a5c68000000000000017d751689e800000000000004120511c31 <|
  consChunk 288 0x80000004e73ed519a456861a80000005b131a9255c893320800000000000000706fa6749 <|
  consChunk 288 0x80000000bcda133afc16bcc7800000016dbd02348677d8cc800000031f1c5a16c338e37a <|
  consChunk 288 0x8000000009b71c42adc1cecd8000000056b8f7249743f9bf80000000805c3128b057a30c <|
  consChunk 288 0x800000000e765dfd084fdad7800000001d4dea21cfde4b6a800000003a9d3c854e3a0413 <|
  consChunk 288 0x8000000005eee284ea63985e8000000009b0f0163d43b46c8000000004576c9bd5cdbde3 <|
  consChunk 288 0x80000000058db2a22410220e800000000025023726ed9a97800000000927b87051460351 <|
  consChunk 288 0x80000000021e1dcf6a53e37b8000000001fb0f3d7469a7908000000001526ccb97534ce9 <|
  consChunk 288 0x800000000035195655cd7f2280000000035247ca41ab08438000000000605de904d46bf7 <|
  consChunk 288 0x8000000000000001be4c2a138000000000162f873803ae728000000002388eaca680fbac <|
  0x800000000008a84631a164ed800000000008a7241af245cd800000000000000008f14c12

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7526` pass. -/
theorem node7526_first : firstCheck 7526 node7526 = true := by
  cega

/-- The fields `13` to `24` of the node `7526` pass. -/
theorem node7526_second : fieldsCheck 13 12 7526 node7526 = true := by
  cega

/-- The stored value of the node `7527`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7527 : ℕ :=
  consChunk 288 0x7ffffffffffffba164f136f37ffffffffffffb15ebf6d21c800000000000044b73621750 <|
  consChunk 288 0x7ffffffffffffe67ef68e83780000000000001fef01657d78000000000000309093735c6 <|
  consChunk 288 0x800000000000014536384b787fffffffffffff762bda31008000000000000175280908cc <|
  consChunk 288 0x7fffffffffffffbca63a0400800000000000007b3d580c067fffffffffffff33df87898b <|
  consChunk 288 0x80000000000000893e7a6056800000000000005efe4a3d077fffffffffffff878e8400b1 <|
  consChunk 288 0x8000000000000036679c97887fffffffffffff9f7bc588117ffffffffffffffedf41d707 <|
  consChunk 288 0x800000000000001d358cec637fffffffffffffd8c1ac45c78000000000000038a4768512 <|
  consChunk 288 0x8000000000000041c370d77880000000000000182e78e6c1800000000000003f55e1a7dc <|
  consChunk 288 0x80000004eba7abd007dab6e780000005b530568de7477127800000000000000667cf64b5 <|
  consChunk 288 0x80000000be0e637c19a7132a80000001700e9435ca27ce7e8000000322ec94496e14bf58 <|
  consChunk 288 0x8000000009c0fec7a0177a4a8000000056fdcc2c3dfe24aa8000000080dfdf11f2403737 <|
  consChunk 288 0x800000000e8a35cc48833ddb800000001d8ae5d7d0ce9694800000003af886eeb1309ae7 <|
  consChunk 288 0x8000000005f7aa66516723b08000000009b157379047f91980000000045a71eaa08a6ca6 <|
  consChunk 288 0x80000000059ac1a713a8fd9b800000000025ce9ea52e58ae800000000931286986e9cd29 <|
  consChunk 288 0x800000000222ca1108a1338d8000000001fb7ca1ebb3311c8000000001575a8419f6e864 <|
  consChunk 288 0x800000000036313955e5f1a1800000000350d034001162fd8000000000608042b25edfd5 <|
  consChunk 288 0x8000000000000001b62aca60800000000016521a589f497c80000000023b7df5d237d04c <|
  0x800000000008a29b0b83e61c800000000008a17c926b0faa800000000000000008d72f70

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7527` pass. -/
theorem node7527_first : firstCheck 7527 node7527 = true := by
  cega

/-- The fields `13` to `24` of the node `7527` pass. -/
theorem node7527_second : fieldsCheck 13 12 7527 node7527 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
