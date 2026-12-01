/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0448
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3680` to `3687` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3680` to `3687`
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

* `node3680` to `node3687`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3680_first`, `_second` to `node3687_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3680`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3680 : ℕ :=
  consChunk 288 0x800000000000016f45a90f4b800000000000016424fcd2607ffffffffffffebfa814eb80 <|
  consChunk 288 0x80000000000000d3ad68d3ee7ffffffffffffef4ec7ee7fb7ffffffffffffebf2e9de475 <|
  consChunk 288 0x7fffffffffffff8c8b4d263c8000000000000030fac628f87fffffffffffff675d4e0702 <|
  consChunk 288 0x8000000000000027795821677fffffffffffffc0f8b57ea380000000000000573583d32b <|
  consChunk 288 0x7fffffffffffffce0ce12b0b7fffffffffffffe320fafe5b8000000000000031223cf4d8 <|
  consChunk 288 0x7ffffffffffffff25aceacff8000000000000034cdfd39cd8000000000000010a6b24568 <|
  consChunk 288 0x7ffffffffffffffaf1666dfe800000000000001c73eaa8317fffffffffffffda87547895 <|
  consChunk 288 0x7ffffffffffffff14cd1cbd280000000000000011bdc1b497fffffffffffffe72f65f3c0 <|
  consChunk 288 0x80000006056d4f191fe0973e80000005fda4490b5bbee3337ffffffffffffffde9ec7063 <|
  consChunk 288 0x80000001953288f3af95026980000002b07205e61e90eb6280000004a04e7f4f3ce9400f <|
  consChunk 288 0x800000000d27cbd463af2f83800000007b83ddc134b094b580000000ef57f40b560c3373 <|
  consChunk 288 0x800000001c217ab0e7acc5dc800000002f190eefdb52ac0e800000004c59e9aa58ccb2f9 <|
  consChunk 288 0x8000000008c9740e777e490b8000000012601b2d58fcb98b800000000963d066be6d67dd <|
  consChunk 288 0x800000000c8dad43d17c0f2880000000009e30ae63aa2a36800000000ffce1379482efa6 <|
  consChunk 288 0x8000000003c57b1571310372800000000500e82bac146a958000000001af2245a71b5c1b <|
  consChunk 288 0x80000000002876fe8f1a1fc2800000000388acf2c1f1fb9f8000000000427fb40a8424e8 <|
  consChunk 288 0x800000000000000027f5ada180000000001c9a99da7bd92c8000000002227c042924982e <|
  0x80000000000b3cb792a192f380000000000b3cc376a26201800000000000000002fa0db0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3680` pass. -/
theorem node3680_first : firstCheck 3680 node3680 = true := by
  cega

/-- The fields `13` to `24` of the node `3680` pass. -/
theorem node3680_second : fieldsCheck 13 12 3680 node3680 = true := by
  cega

/-- The stored value of the node `3681`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3681 : ℕ :=
  consChunk 288 0x8000000000000163b028f4c4800000000000015687d735fd7ffffffffffffecd6f264c43 <|
  consChunk 288 0x80000000000000cf0883bc327ffffffffffffefb29fbdb307ffffffffffffec7ac29803f <|
  consChunk 288 0x7fffffffffffff8f3c6a0dd4800000000000002fe273f6b77fffffffffffff6aaaf139a0 <|
  consChunk 288 0x80000000000000267d4af7277fffffffffffffc2bbe919a3800000000000005500d0bfd2 <|
  consChunk 288 0x7fffffffffffffcf56ffb3d17fffffffffffffe44053f0b5800000000000002fb58d7827 <|
  consChunk 288 0x7ffffffffffffff2c9ea1b9a8000000000000033c3a99ea380000000000000107589dad5 <|
  consChunk 288 0x7ffffffffffffffaf3f94527800000000000001be88e03717fffffffffffffdafb0d712c <|
  consChunk 288 0x7ffffffffffffff1c4487f25800000000000000124e3ca787fffffffffffffe7a5d9b20d <|
  consChunk 288 0x80000006036810e3e298429380000005fb37e340c06635507ffffffffffffffdd4118e5f <|
  consChunk 288 0x800000019602c6aa6bef662980000002b0db438d746431c2800000049f958bd289328051 <|
  consChunk 288 0x800000000d2fef9fb511b86f800000007bdbefea998de3db80000000f010d80de88b49ca <|
  consChunk 288 0x800000001c08b296f8c0760c800000002efce6d62e19c3ed800000004c639b00ba064794 <|
  consChunk 288 0x8000000008c5f4fa4286590f80000000125b50df1ee618ea80000000095cddd4282183d1 <|
  consChunk 288 0x800000000c9dcebea8b32f7980000000009caaa0a82a630c800000001007d6494098e829 <|
  consChunk 288 0x8000000003cfd01043b08c58800000000508f7983129812f8000000001b4ffb83d0aab48 <|
  consChunk 288 0x8000000000287de07153e41780000000038ba0d1b6d63e23800000000042ab902abdb29f <|
  consChunk 288 0x800000000000000027c2fa7c80000000001cf5583e58bfac80000000021d70f675350600 <|
  0x80000000000b37b635c964de80000000000b37bf20182569800000000000000002f7daf4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3681` pass. -/
theorem node3681_first : firstCheck 3681 node3681 = true := by
  cega

/-- The fields `13` to `24` of the node `3681` pass. -/
theorem node3681_second : fieldsCheck 13 12 3681 node3681 = true := by
  cega

/-- The stored value of the node `3682`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3682 : ℕ :=
  consChunk 288 0x80000000000001581e1d3d3d8000000000000148f2bc24c97ffffffffffffedb2c1dc882 <|
  consChunk 288 0x80000000000000ca607463f87fffffffffffff016a6d12b57ffffffffffffed02a7335e7 <|
  consChunk 288 0x7fffffffffffff91ed04cc10800000000000002ec9d40eaa7fffffffffffff6dfa4d50b0 <|
  consChunk 288 0x800000000000002581e38b947fffffffffffffc47d5a603f8000000000000052cdf4e7d7 <|
  consChunk 288 0x7fffffffffffffd0a23576d87fffffffffffffe55f920a8c800000000000002e494fd28f <|
  consChunk 288 0x7ffffffffffffff33a56cc9a8000000000000032b743c01680000000000000104430b545 <|
  consChunk 288 0x7ffffffffffffffaf5da655c800000000000001b5b7078217fffffffffffffdb6fc6e6e6 <|
  consChunk 288 0x7ffffffffffffff239a21a9d80000000000000012d3d4bfb7fffffffffffffe81bfaf865 <|
  consChunk 288 0x80000006015e2d3ba0b9de0780000005f8c822473c1902857ffffffffffffffdbe72b7d0 <|
  consChunk 288 0x8000000196d0a3208f9eff3580000002b13ffff5869584a0800000049ed6dc8abf4b1946 <|
  consChunk 288 0x800000000d383a1297551931800000007c34feb5ebd6a7d480000000f0c989fe03ffb1b0 <|
  consChunk 288 0x800000001befb5a0c330b45c800000002ee14982b2bc6a75800000004c6e78a14b19aa4a <|
  consChunk 288 0x8000000008c274f0d0a9608a800000001255cee5958153ed800000000955b162eb689171 <|
  consChunk 288 0x800000000cadb285d4f6b65380000000009b2a7e5fef184580000000101222671f31eadc <|
  consChunk 288 0x8000000003da6da6d08433d0800000000510ff840c2ca09c8000000001bae4df82c2185c <|
  consChunk 288 0x8000000000287d2f923e865c80000000038efa5ed698e853800000000042d2affcaaf2b9 <|
  consChunk 288 0x80000000000000002791a64f80000000001d4c887ef88e5b8000000002189bfae34eebbe <|
  0x80000000000b32aeb9075ad580000000000b32b4b1b2dbb9800000000000000002f5a0cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3682` pass. -/
theorem node3682_first : firstCheck 3682 node3682 = true := by
  cega

/-- The fields `13` to `24` of the node `3682` pass. -/
theorem node3682_second : fieldsCheck 13 12 3682 node3682 = true := by
  cega

/-- The stored value of the node `3683`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3683 : ℕ :=
  consChunk 288 0x800000000000014c90217c74800000000000013b664d022e7ffffffffffffee8de615103 <|
  consChunk 288 0x80000000000000c5b5984ccf7fffffffffffff07ad5f93fa7ffffffffffffed8a8f4c5c3 <|
  consChunk 288 0x7fffffffffffff949cebaeb1800000000000002db0fb93da7fffffffffffff714b202b86 <|
  consChunk 288 0x80000000000000248742ab347fffffffffffffc63cdc622780000000000000509d1c7e74 <|
  consChunk 288 0x7fffffffffffffd1ee4eca8f7fffffffffffffe67eab2642800000000000002cddb8bae8 <|
  consChunk 288 0x7ffffffffffffff3abfb18998000000000000031a8ead8c0800000000000001012997888 <|
  consChunk 288 0x7ffffffffffffffaf709924b800000000000001acc9c2e867fffffffffffffdbe57dea68 <|
  consChunk 288 0x7ffffffffffffff2ace30cde800000000000000134e0630e7fffffffffffffe891d32833 <|
  consChunk 288 0x80000005ff4fae9db57da73d80000005f6550e4e31e617d07ffffffffffffffda9186579 <|
  consChunk 288 0x80000001979c198870ea958780000002b1a03c76a1afa071800000049e127a3fa88cd445 <|
  consChunk 288 0x800000000d40ab37a422a9fb800000007c8f08ab153183b680000000f182044fca1b4d1d <|
  consChunk 288 0x800000001bd68a35584caf2f800000002ec63d667a998e01800000004c7a85954879529a <|
  consChunk 288 0x8000000008bef4369eb7297e80000000124f977984ac463680000000094e4d62ab507c44 <|
  consChunk 288 0x800000000cbd54cd807088b3800000000099b091f14db46080000000101bc2989436a539 <|
  consChunk 288 0x8000000003e551f5bd2fc6ba800000000518ff1f493563ca8000000001c0cfa672a27360 <|
  consChunk 288 0x80000000002874a631e64157800000000392b9ee8b3d3db1800000000042f52b8706ac27 <|
  consChunk 288 0x80000000000000002761a7c980000000001d9fc8120a9152800000000213feab094dfbf3 <|
  0x80000000000b2da123ff3d7a80000000000b2da4330927fd800000000000000002f35f5a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3683` pass. -/
theorem node3683_first : firstCheck 3683 node3683 = true := by
  cega

/-- The fields `13` to `24` of the node `3683` pass. -/
theorem node3683_second : fieldsCheck 13 12 3683 node3683 = true := by
  cega

/-- The stored value of the node `3684`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3684 : ℕ :=
  consChunk 288 0x800000000000014106ecceaa800000000000012de348325d7ffffffffffffef6853b1184 <|
  consChunk 288 0x80000000000000c108600fc07fffffffffffff0df24b66b97ffffffffffffee12710502f <|
  consChunk 288 0x7fffffffffffff974bdeb3fc800000000000002c98054e767fffffffffffff749d1773e0 <|
  consChunk 288 0x80000000000000238d8e6a697fffffffffffffc7fa396ea7800000000000004e6e7f64d6 <|
  consChunk 288 0x7fffffffffffffd33b112ff27fffffffffffffe79d93cff4800000000000002b730433d9 <|
  consChunk 288 0x7ffffffffffffff41eb847ef800000000000003098c35846800000000000000fe0b4e51c <|
  consChunk 288 0x7ffffffffffffffaf78861d8800000000000001a3c2141237fffffffffffffdc5c2dedd3 <|
  consChunk 288 0x7ffffffffffffff31e0dfb4380000000000000013bc688fa7fffffffffffffe907678b61 <|
  consChunk 288 0x80000005fd3c6533c1ade33c80000005f3de7757ac58aaf67ffffffffffffffd940a41d4 <|
  consChunk 288 0x8000000198650f90dbc98abe80000002b1fbdab2f68049da800000049d483cea544dbb3b <|
  consChunk 288 0x800000000d49420443743ab0800000007cea02e14592f0fe80000000f23a325c3752897e <|
  consChunk 288 0x800000001bbd33919b50d5cc800000002eabc3eb5176bd89800000004c87bddde60e4201 <|
  consChunk 288 0x8000000008bb731c80ecce91800000001248aac3a43e5510800000000946b304ecdcefac <|
  consChunk 288 0x800000000cccb102f95abbe68000000000983d3eb5fbec11800000001024b24afcf99895 <|
  consChunk 288 0x8000000003f07a6f1305ff40800000000520f5a0ac5fd3358000000001c6bd706dc4d70c <|
  consChunk 288 0x8000000000286419d40c702f800000000396df7d772529f980000000004313324fc2eac0 <|
  consChunk 288 0x80000000000000002732f5c780000000001deebd6f1b418580000000020f9a6d601576b6 <|
  0x80000000000b288d43696a2480000000000b288d70c64ea9800000000000000002f116ae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3684` pass. -/
theorem node3684_first : firstCheck 3684 node3684 = true := by
  cega

/-- The fields `13` to `24` of the node `3684` pass. -/
theorem node3684_second : fieldsCheck 13 12 3684 node3684 = true := by
  cega

/-- The stored value of the node `3685`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3685 : ℕ :=
  consChunk 288 0x80000000000001358333436f80000000000001206a68c8d57fffffffffffff041ff8779f <|
  consChunk 288 0x80000000000000bc593abd537fffffffffffff1438aa92697ffffffffffffee9a42a7377 <|
  consChunk 288 0x7fffffffffffff99f99ee8a4800000000000002b7f0bac2a7fffffffffffff77efe1eace <|
  consChunk 288 0x800000000000002294ec08b27fffffffffffffc9b53d1a66800000000000004c42544170 <|
  consChunk 288 0x7fffffffffffffd48842a4fa7fffffffffffffe8bc40d2fd800000000000002a096d39db <|
  consChunk 288 0x7ffffffffffffff4926f0ddd800000000000002f86f1af82800000000000000fae7394d6 <|
  consChunk 288 0x7ffffffffffffffaf759152a8000000000000019aa10ab8f7fffffffffffffdcd3d2a1b6 <|
  consChunk 288 0x7ffffffffffffff38d26b548800000000000000141e98ae27fffffffffffffe97cbd653a <|
  consChunk 288 0x80000005fb23f3d3fb013a1980000005f16402032fa7f9dd7ffffffffffffffd7f5048be <|
  consChunk 288 0x80000001992b596968afcda080000002b252a2f70d148f82800000049c77d6361e20cbda <|
  consChunk 288 0x800000000d51fc8613104ad9800000007d45da97e8feb9ff80000000f2f1f301bb11354a <|
  consChunk 288 0x800000001ba3b26b7491c1e2800000002e91da6627309d46800000004c9617b3a8c01f06 <|
  consChunk 288 0x8000000008b7f1fc93a43e65800000001241074ec0be363780000000093ee298df358f43 <|
  consChunk 288 0x800000000cdbc1ee054518cf800000000096d0fd5e6cb62c80000000102ceba99347702b <|
  consChunk 288 0x8000000003fbe3eb1e1e4081800000000528e244c7094dc08000000001ccab2fcb3e4a65 <|
  consChunk 288 0x8000000000284b78489f167780000000039b6aba510e16458000000000432d0928f5a7fe <|
  consChunk 288 0x80000000000000002705874c80000000001e39169b9c201980000000020b707c10e24d3a <|
  0x80000000000b2372bc20a69580000000000b23700fb80e36800000000000000002eec6e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3685` pass. -/
theorem node3685_first : firstCheck 3685 node3685 = true := by
  cega

/-- The fields `13` to `24` of the node `3685` pass. -/
theorem node3685_second : fieldsCheck 13 12 3685 node3685 = true := by
  cega

/-- The stored value of the node `3686`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3686 : ℕ :=
  consChunk 288 0x800000000000012a05880d478000000000000112fc470cdb7fffffffffffff11ae086ae2 <|
  consChunk 288 0x80000000000000b7a881b2957fffffffffffff1a800f936f7ffffffffffffef21fc3c7cd <|
  consChunk 288 0x7fffffffffffff9ca5fd76f6800000000000002a6622df257fffffffffffff7b4340586e <|
  consChunk 288 0x80000000000000219d79ef9f7fffffffffffffcb6dbe1635800000000000004a18c3d5c4 <|
  consChunk 288 0x7fffffffffffffd5d5b0d4e07fffffffffffffe9daa8b6918000000000000028a1259694 <|
  consChunk 288 0x7ffffffffffffff50703f4b2800000000000002e73953ae0800000000000000f7bc7b82f <|
  consChunk 288 0x7ffffffffffffffaf67d6d9e8000000000000019167750bf7fffffffffffffdd4c69bde8 <|
  consChunk 288 0x7ffffffffffffff3fa35102d8000000000000001474225ff7fffffffffffffe9f1dde8ef <|
  consChunk 288 0x80000005f905e7184245d3e680000005eee53dfba9e8037c7ffffffffffffffd6af3e7ac <|
  consChunk 288 0x8000000199eec1b6f969cbf080000002b2a4504d58e2d384800000049ba0e4932affced8 <|
  consChunk 288 0x800000000d5ad842fca94157800000007da27888c813c96a80000000f3a91e0cf931ce9d <|
  consChunk 288 0x800000001b8a0623f1740a30800000002e787be9799ebb66800000004ca586068cb566c5 <|
  consChunk 288 0x8000000008b4713463fc6177800000001238aae20dd506a3800000000936dbfbe04b75ff <|
  consChunk 288 0x800000000cea81f9b586ffff8000000000956c52fbdacbba800000001034684a276e82f4 <|
  consChunk 288 0x8000000004078ad412dd37a7800000000530c44bb3efc1b68000000001d295936c4adb7e <|
  consChunk 288 0x8000000000282ac1458591768000000003a05b1c0c0a642e8000000000434304bfbc223c <|
  consChunk 288 0x800000000000000026d9538580000000001e7e8578e8df5580000000020781f04d3b4f1f <|
  0x80000000000b1e511faaa5e980000000000b1e4ba1572b10800000000000000002ec7017

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3686` pass. -/
theorem node3686_first : firstCheck 3686 node3686 = true := by
  cega

/-- The fields `13` to `24` of the node `3686` pass. -/
theorem node3686_second : fieldsCheck 13 12 3686 node3686 = true := by
  cega

/-- The stored value of the node `3687`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3687 : ℕ :=
  consChunk 288 0x800000000000011e8e46e81880000000000001059940a2987fffffffffffff1f2f122d1f <|
  consChunk 288 0x80000000000000b2f6693d8a7fffffffffffff20c8366e787ffffffffffffefa998c3780 <|
  consChunk 288 0x7fffffffffffff9f50e7278880000000000000294d54606e7fffffffffffff7e971276fa <|
  consChunk 288 0x8000000000000020a74b186b7fffffffffffffcd23a5b7e38000000000000047f1df4e46 <|
  consChunk 288 0x7fffffffffffffd723369b8d7fffffffffffffeaf8c4d62d80000000000000273a4f9b2e <|
  consChunk 288 0x7ffffffffffffff57c62c946800000000000002d5ec462c7800000000000000f48a67667 <|
  consChunk 288 0x7ffffffffffffffaf4f5bde48000000000000018815a2b427fffffffffffffddc5f4525e <|
  consChunk 288 0x7ffffffffffffff46547089580000000000000014bc6f0997fffffffffffffea66d93784 <|
  consChunk 288 0x80000005f6e1d17e61ed7af280000005ec61c11efd446f8d7ffffffffffffffd5700de32 <|
  consChunk 288 0x800000019aaf13be7bbb7cd780000002b2f09fa398938953800000049ac30aafc698e7bc <|
  consChunk 288 0x800000000d63d2b7277d50df800000007dffc53b437347e980000000f45f8b3e179b0f0d <|
  consChunk 288 0x800000001b702e448916a273800000002e5fa39145bde000800000004cb5fbb3842c3cd7 <|
  consChunk 288 0x8000000008b0f11d964112c680000000122f93937508bdf580000000092e9f25c4eb4a16 <|
  consChunk 288 0x800000000cf8eb956f88f6858000000000940fc4a85ba12e80000000103b220963538934 <|
  consChunk 288 0x8000000004136b6346dd48028000000005389af5fdca16848000000001d87941e365dfb8 <|
  consChunk 288 0x80000000002801fe21d7d6028000000003a5afff773ad26a80000000004355821dc2053a <|
  consChunk 288 0x800000000000000026ae51be80000000001ebebac51fe78a800000000203cfcfe1a36922 <|
  0x80000000000b192804792d6880000000000b191fbc27bee1800000000000000002ea125e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3687` pass. -/
theorem node3687_first : firstCheck 3687 node3687 = true := by
  cega

/-- The fields `13` to `24` of the node `3687` pass. -/
theorem node3687_second : fieldsCheck 13 12 3687 node3687 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
