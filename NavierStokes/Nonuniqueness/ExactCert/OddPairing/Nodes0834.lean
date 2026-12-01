/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0822
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6672` to `6679` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6672` to `6679`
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

* `node6672` to `node6679`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6672_first`, `_second` to `node6679_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6672`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6672 : ℕ :=
  consChunk 288 0x7fffffffffffffced864c7a27fffffffffffffa1cab229858000000000000013c2392642 <|
  consChunk 288 0x7fffffffffffffe49f11581a800000000000001c511850d1800000000000002a79785791 <|
  consChunk 288 0x800000000000001062a72c3e7ffffffffffffff6a99d86ce800000000000001068f4d86d <|
  consChunk 288 0x7ffffffffffffffbb05530b18000000000000009e401bca67ffffffffffffff5747e6e5b <|
  consChunk 288 0x8000000000000006d7ef70678000000000000004a91fd97a7ffffffffffffffa69843643 <|
  consChunk 288 0x8000000000000001a2258ef07ffffffffffffffb43303c1f7fffffffffffffff4b84c355 <|
  consChunk 288 0x8000000000000001076443437ffffffffffffffbee5e2cbc80000000000000035b31df28 <|
  consChunk 288 0x8000000000000002f4f4760f80000000000000007d58796780000000000000034aac41f7 <|
  consChunk 288 0x8000000000a761f9a6073f1080000000000d122cb9063a747ffffffffffffffffaee1017 <|
  consChunk 288 0x80000000000f32a8101d0a1480000000001fda05c2bcd36080000000002b09652310b23e <|
  consChunk 288 0x80000000000172714ae428c08000000000054738ac36acdc80000000000ce309e87d85ef <|
  consChunk 288 0x800000000001a94d5dc59ab28000000000022427586d7146800000000004a6dc204bce36 <|
  consChunk 288 0x80000000000064d00348ea11800000000000a8669d1b74ac800000000000523401fee98b <|
  consChunk 288 0x8000000000006da3470b88d680000000000002e0fb1e37fa800000000000c3aca64aae19 <|
  consChunk 288 0x8000000000004420d38d3543800000000000359f957e959e8000000000001147404477a9 <|
  consChunk 288 0x80000000000001361cd4422d800000000000372c876b8f75800000000000041d6aa468f2 <|
  consChunk 288 0x80000000000000013cab0653800000000000002f13fa8fba800000000000256210a4912d <|
  0x800000000000a87bba9abc5980000000000032aec1f837cf80000000000000002d445cb1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6672` pass. -/
theorem node6672_first : firstCheck 6672 node6672 = true := by
  cega

/-- The fields `13` to `24` of the node `6672` pass. -/
theorem node6672_second : fieldsCheck 13 12 6672 node6672 = true := by
  cega

/-- The stored value of the node `6673`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6673 : ℕ :=
  consChunk 288 0x7fffffffffffffce3698b4367fffffffffffffa08b5bece9800000000000001407cc529a <|
  consChunk 288 0x7fffffffffffffe442b84ad3800000000000001cadd80d2f800000000000002b08c1948a <|
  consChunk 288 0x8000000000000010996af3507ffffffffffffff68865922c80000000000000109da7a864 <|
  consChunk 288 0x7ffffffffffffffba15d5690800000000000000a050794927ffffffffffffff55257086f <|
  consChunk 288 0x8000000000000006ef50d04c8000000000000004b8d7b3b17ffffffffffffffa584c0b6a <|
  consChunk 288 0x8000000000000001a69b97477ffffffffffffffb33b0308c7fffffffffffffff494431a2 <|
  consChunk 288 0x80000000000000010b3f69877ffffffffffffffbe04a41ad8000000000000003664d81cb <|
  consChunk 288 0x8000000000000002ff217f6080000000000000007f308b2480000000000000035530cc37 <|
  consChunk 288 0x8000000000a983dacc1e86ff80000000000d412de5e7c2787ffffffffffffffffaf7c256 <|
  consChunk 288 0x80000000000f632998e51d3580000000002040af731e16d680000000002b936648eabb50 <|
  consChunk 288 0x800000000001774eca5d9ff680000000000557dd5044565a80000000000d0c5b474f42a1 <|
  consChunk 288 0x800000000001ae8c0ef262ba8000000000022adbfef5558a800000000004b59da5fd3039 <|
  consChunk 288 0x8000000000006619ae8d3362800000000000aa728342d574800000000000533cbf4b7354 <|
  consChunk 288 0x8000000000006efe9f4b6e8b80000000000002ec859d1844800000000000c61c2e857503 <|
  consChunk 288 0x80000000000044fb3db45b2e800000000000364e0a861f96800000000000117c6bf2eb2d <|
  consChunk 288 0x800000000000013af3efba2d80000000000037db8f040f4f800000000000042cead788a5 <|
  consChunk 288 0x8000000000000001418c7516800000000000003077bc640780000000000025db93367b33 <|
  0x800000000000a90a1e5fc8028000000000003304ebe9f15680000000000000002d5239d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6673` pass. -/
theorem node6673_first : firstCheck 6673 node6673 = true := by
  cega

/-- The fields `13` to `24` of the node `6673` pass. -/
theorem node6673_second : fieldsCheck 13 12 6673 node6673 = true := by
  cega

/-- The stored value of the node `6674`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6674 : ℕ :=
  consChunk 288 0x7fffffffffffffcd92e8ffa27fffffffffffff9f47fc14d580000000000000144e2f6818 <|
  consChunk 288 0x7fffffffffffffe3e543a54c800000000000001d0ba32357800000000000002b99cba082 <|
  consChunk 288 0x8000000000000010d0ceee267ffffffffffffff666bd2afa8000000000000010d2e63753 <|
  consChunk 288 0x7ffffffffffffffb9238e500800000000000000a266b7f697ffffffffffffff52fd6ac29 <|
  consChunk 288 0x800000000000000706f7d5748000000000000004c8c4051e7ffffffffffffffa46ef74e8 <|
  consChunk 288 0x8000000000000001ab1328207ffffffffffffffb2404ccc57fffffffffffffff46f8fd4d <|
  consChunk 288 0x80000000000000010f2d21127ffffffffffffffbd20bfe998000000000000003718d2d54 <|
  consChunk 288 0x800000000000000309700e7280000000000000008113bf2b80000000000000035fd11ee1 <|
  consChunk 288 0x8000000000ababfc44be1f9680000000000d70c651afcb907ffffffffffffffffaff2f28 <|
  consChunk 288 0x80000000000f94222c9ff5a0800000000020a8698d8cb57780000000002c1ed41c847c7a <|
  consChunk 288 0x8000000000017c39ff9b62af80000000000568a580020f8080000000000d3612ab37d116 <|
  consChunk 288 0x800000000001b3d5386f420d800000000002319d1779639d800000000004c47f608f4b94 <|
  consChunk 288 0x800000000000676779e7dc31800000000000ac819889b52e8000000000005447653e236f <|
  consChunk 288 0x800000000000705cf8da668480000000000002f866cb2014800000000000c8909ba2790f <|
  consChunk 288 0x80000000000045d74c861ce380000000000036feab55e0e980000000000011b1a1fc7fac <|
  consChunk 288 0x800000000000013ff47e4f7a800000000000388c2176307b800000000000043cc89c3e1f <|
  consChunk 288 0x800000000000000146820a238000000000000031ea607770800000000000265661794bc9 <|
  0x800000000000a998e417899a800000000000335b9c68bdbf80000000000000002d603b4a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6674` pass. -/
theorem node6674_first : firstCheck 6674 node6674 = true := by
  cega

/-- The fields `13` to `24` of the node `6674` pass. -/
theorem node6674_second : fieldsCheck 13 12 6674 node6674 = true := by
  cega

/-- The stored value of the node `6675`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6675 : ℕ :=
  consChunk 288 0x7fffffffffffffcced0845737fffffffffffff9e003b540e800000000000001495a90311 <|
  consChunk 288 0x7fffffffffffffe3867691f2800000000000001d6ab8b6b8800000000000002c2cdd601d <|
  consChunk 288 0x80000000000000110904cf097ffffffffffffff64490f432800000000000001108e488bd <|
  consChunk 288 0x7ffffffffffffffb82d2267b800000000000000a4850c0977ffffffffffffff50cd29415 <|
  consChunk 288 0x80000000000000071efe48d28000000000000004d8e446947ffffffffffffffa35514382 <|
  consChunk 288 0x8000000000000001af9ed3a77ffffffffffffffb1420166e7fffffffffffffff44ae5666 <|
  consChunk 288 0x80000000000000011323b1c47ffffffffffffffbc391d18480000000000000037cf05234 <|
  consChunk 288 0x800000000000000313e4eba6800000000000000082f827fe80000000000000036a96a03e <|
  consChunk 288 0x8000000000addb7190a41a5580000000000da138118f6a347ffffffffffffffffb0cade7 <|
  consChunk 288 0x80000000000fc5d315d40e0a800000000021119a6ea919ed80000000002cac33bfc18b56 <|
  consChunk 288 0x8000000000018138a1849eeb80000000000579b16a2c3ca980000000000d6068981983c8 <|
  consChunk 288 0x800000000001b934c90e8aa5800000000002387b752a6862800000000004d39d6c2156fa <|
  consChunk 288 0x80000000000068b94172e4c4800000000000ae9a5538c64380000000000055571d7e1a2f <|
  consChunk 288 0x80000000000071c0c4a0878480000000000003044e473799800000000000cb0fc2fd2d92 <|
  consChunk 288 0x80000000000046b753f2db6980000000000037b1619b33ab80000000000011e8341edf72 <|
  consChunk 288 0x8000000000000144ef5164eb800000000000393f6c6cd6db800000000000044cb293d879 <|
  consChunk 288 0x80000000000000014b8c1f57800000000000003364daba2e80000000000026d2f26080c0 <|
  0x800000000000aa280a34266b80000000000033b2d39393de80000000000000002d6e61ff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6675` pass. -/
theorem node6675_first : firstCheck 6675 node6675 = true := by
  cega

/-- The fields `13` to `24` of the node `6675` pass. -/
theorem node6675_second : fieldsCheck 13 12 6675 node6675 = true := by
  cega

/-- The stored value of the node `6676`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6676 : ℕ :=
  consChunk 288 0x7fffffffffffffcc44afee4d7fffffffffffff9cb3c90fc08000000000000014de78f88a <|
  consChunk 288 0x7fffffffffffffe32619906e800000000000001dcb5252c6800000000000002cc237ab91 <|
  consChunk 288 0x80000000000000114239dc807ffffffffffffff621cf318380000000000000113fd1f62c <|
  consChunk 288 0x7ffffffffffffffb731562be800000000000000a6ad780457ffffffffffffff4e923d4f8 <|
  consChunk 288 0x8000000000000007377bab338000000000000004e93802617ffffffffffffffa2356ed10 <|
  consChunk 288 0x8000000000000001b44f78347ffffffffffffffb03f5523f7fffffffffffffff426e65cd <|
  consChunk 288 0x8000000000000001171a46b67ffffffffffffffbb4cbbc20800000000000000388766ab4 <|
  consChunk 288 0x80000000000000031e8467f7800000000000000084d4c30d80000000000000037589e158 <|
  consChunk 288 0x8000000000b0133a2a2bd44f80000000000dd2bc8c1ac4907ffffffffffffffffb27db38 <|
  consChunk 288 0x80000000000ff8786685e2208000000000217ca061bb969a80000000002d3bffc43b374a <|
  consChunk 288 0x800000000001864feb2e63318000000000058b1ea901c8d180000000000d8b90fe66186d <|
  consChunk 288 0x800000000001beb5b482a75f8000000000023f8688df2abd800000000004e31197b1584d <|
  consChunk 288 0x8000000000006a0ee56fd9f3800000000000b0c2aa6e9735800000000000566ecb186876 <|
  consChunk 288 0x800000000000732c414c4a41800000000000030ff18942ed800000000000cd9efca8fb5d <|
  consChunk 288 0x800000000000479d74c20bd9800000000000386619a2073e800000000000122158107950 <|
  consChunk 288 0x8000000000000149b8a08ed380000000000039f685fd97f6800000000000045c5df7a7f1 <|
  consChunk 288 0x800000000000000150ab103c8000000000000034e0417d4a8000000000002751b2dc19aa <|
  0x800000000000aab799699a4a800000000000340a9875236080000000000000002d7ca8d7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6676` pass. -/
theorem node6676_first : firstCheck 6676 node6676 = true := by
  cega

/-- The fields `13` to `24` of the node `6676` pass. -/
theorem node6676_second : fieldsCheck 13 12 6676 node6676 = true := by
  cega

/-- The stored value of the node `6677`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6677 : ℕ :=
  consChunk 288 0x7fffffffffffffcb99ae52237fffffffffffff9b6269f471800000000000001528caf5f2 <|
  consChunk 288 0x7fffffffffffffe2c405bf79800000000000001e2d980df8800000000000002d5a0874ba <|
  consChunk 288 0x80000000000000117c8d84a87ffffffffffffff5fe6b46bb800000000000001177cf3036 <|
  consChunk 288 0x7ffffffffffffffb62f50655800000000000000a8e160b807ffffffffffffff4c4afa23b <|
  consChunk 288 0x800000000000000750804b478000000000000004f9bf14017ffffffffffffffa10ee46a6 <|
  consChunk 288 0x8000000000000001b9308c7c7ffffffffffffffaf37bae1f7fffffffffffffff404010a9 <|
  consChunk 288 0x80000000000000011b0aea5b7ffffffffffffffba5aeae618000000000000003941f307a <|
  consChunk 288 0x8000000000000003295185bf800000000000000086a37940800000000000000380b0cfe6 <|
  consChunk 288 0x8000000000b2540e29848d0780000000000e05784d5c09ef7ffffffffffffffffb55f09b <|
  consChunk 288 0x8000000000102c3c2ea6bd29800000000021e9bdc7e3d51f80000000002dce8e5ff68389 <|
  consChunk 288 0x8000000000018b83826a52c28000000000059d01e73fe72880000000000db7b02d2f455b <|
  consChunk 288 0x800000000001c45f986b20ed80000000000246c90d4d3863800000000004f2eddbc876f2 <|
  consChunk 288 0x8000000000006b6853f5ec78800000000000b2feb9f77a2a80000000000057906b731016 <|
  consChunk 288 0x80000000000074a1000347f0800000000000031b1ccb8cd5800000000000d041fd427108 <|
  consChunk 288 0x800000000000488b274d6e7c800000000000391cc8017fd2800000000000125de4d7d39b <|
  consChunk 288 0x800000000000014e3201bd828000000000003ab230fba578800000000000046b977b63db <|
  consChunk 288 0x800000000000000155df3a1780000000000000365797621380000000000027d2eecf205b <|
  0x800000000000ab479f7887608000000000003462f3a32ace80000000000000002d8b0c90

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6677` pass. -/
theorem node6677_first : firstCheck 6677 node6677 = true := by
  cega

/-- The fields `13` to `24` of the node `6677` pass. -/
theorem node6677_second : fieldsCheck 13 12 6677 node6677 = true := by
  cega

/-- The stored value of the node `6678`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6678 : ℕ :=
  consChunk 288 0x7fffffffffffffcaebf071cd7fffffffffffff9a0c020a75800000000000001574ad5e6f <|
  consChunk 288 0x7fffffffffffffe2602ca72d800000000000001e91985869800000000000002df461e884 <|
  consChunk 288 0x8000000000000011b80ad9867ffffffffffffff5da6022428000000000000011b0e75386 <|
  consChunk 288 0x7ffffffffffffffb526c7f50800000000000000ab21426397ffffffffffffff49f6d06e2 <|
  consChunk 288 0x80000000000000076a11dec080000000000000050a79d7767ffffffffffffff9fe117d3b <|
  consChunk 288 0x8000000000000001be458db77ffffffffffffffae2b018df7fffffffffffffff3e256b29 <|
  consChunk 288 0x80000000000000011ef3e8a67ffffffffffffffb9636d7b480000000000000039feac545 <|
  consChunk 288 0x8000000000000003344d68638000000000000000886282e580000000000000038c0d75f8 <|
  consChunk 288 0x8000000000b49e39fb43c31880000000000e3973554ab73d7ffffffffffffffffb989c07 <|
  consChunk 288 0x800000000010612d82ffacad800000000022590b26d5d4cf80000000002e63ff543251db <|
  consChunk 288 0x80000000000190d4b4299d3f800000000005af626a197d7880000000000de4d313362c38 <|
  consChunk 288 0x800000000001ca35164a394c8000000000024e46b337da5280000000000503387a330318 <|
  consChunk 288 0x8000000000006cc58fd3d2a1800000000000b54ff08be97b80000000000058bca82cf415 <|
  consChunk 288 0x800000000000761f8df44eb68000000000000325bf4a77dd800000000000d2fa08b5a9bf <|
  consChunk 288 0x8000000000004980ea0d281e80000000000039d56da66cc5800000000000129e24615db4 <|
  consChunk 288 0x800000000000015251a6efa48000000000003b72b3100658800000000000047a4f549a62 <|
  consChunk 288 0x80000000000000015b28fbf98000000000000037c93ba8118000000000002856c124e165 <|
  0x800000000000abd827977f2680000000000034bbec76468880000000000000002d9986fb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6678` pass. -/
theorem node6678_first : firstCheck 6678 node6678 = true := by
  cega

/-- The fields `13` to `24` of the node `6678` pass. -/
theorem node6678_second : fieldsCheck 13 12 6678 node6678 = true := by
  cega

/-- The stored value of the node `6679`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6679 : ℕ :=
  consChunk 288 0x7fffffffffffffca3b8518f37fffffffffffff98b09806538000000000000015c20e7335 <|
  consChunk 288 0x7fffffffffffffe1fa9ac3f4800000000000001ef7454cda800000000000002e913789ca <|
  consChunk 288 0x8000000000000011f4a66cc27ffffffffffffff5b5b107e38000000000000011eb0d9f65 <|
  consChunk 288 0x7ffffffffffffffb41812aa1800000000000000ad6c97c0e7ffffffffffffff47966ca33 <|
  consChunk 288 0x8000000000000007842a621a80000000000000051b693db97ffffffffffffff9eac868ba <|
  consChunk 288 0x8000000000000001c38923527ffffffffffffffad195ddb67fffffffffffffff3c1b33b9 <|
  consChunk 288 0x800000000000000122d847db7ffffffffffffffb866869b38000000000000003abd9c5c7 <|
  consChunk 288 0x80000000000000033f772b4580000000000000008a14df318000000000000003979d8f3b <|
  consChunk 288 0x8000000000b6f1913f8ef05a80000000000e6e97950003427ffffffffffffffffbed9a2e <|
  consChunk 288 0x800000000010973d4ee434c1800000000022ca72358bd18e80000000002efc35899b74fa <|
  consChunk 288 0x800000000001964231c5c357800000000005c23879b65f5480000000000e12ec83900ca6 <|
  consChunk 288 0x800000000001d0333df747d680000000000255fb4e91f52080000000000513ea9f69a011 <|
  consChunk 288 0x8000000000006e26b31cd5a6800000000000b7b4b3bbab3680000000000059f2b169fa23 <|
  consChunk 288 0x80000000000077a755b970e8800000000000032fefbcadb8800000000000d5c5aa600bb7 <|
  consChunk 288 0x8000000000004a7e25780aba8000000000003a901957b98480000000000012e1c2c4db97 <|
  consChunk 288 0x800000000000015624f6e6378000000000003c37c5ccdeb980000000000004889d6a459c <|
  consChunk 288 0x80000000000000016088b6ca8000000000000039377b34fa80000000000028dd0e92fd04 <|
  0x800000000000ac692a3a86c780000000000035157d3b66ac80000000000000002da81c8c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6679` pass. -/
theorem node6679_first : firstCheck 6679 node6679 = true := by
  cega

/-- The fields `13` to `24` of the node `6679` pass. -/
theorem node6679_second : fieldsCheck 13 12 6679 node6679 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
