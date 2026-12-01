/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0870
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7056` to `7063` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7056` to `7063`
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

* `node7056` to `node7063`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7056_first`, `_second` to `node7063_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7056`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7056 : ℕ :=
  consChunk 288 0x7ffffffffffd9e27624d00967ffffffffffba0a92285260d800000000003f0fa76e28c9a <|
  consChunk 288 0x7fffffffffff3a0c6ab1bf7e800000000001b898906e075f8000000000015bdb9bf17f59 <|
  consChunk 288 0x80000000000087eefa93a6337fffffffffffda79ae6835748000000000011844518107a6 <|
  consChunk 288 0x8000000000002a27a7c30a9e80000000000074113870483f7fffffffffff68110e232d19 <|
  consChunk 288 0x800000000000439d40019eaf80000000000020bf35d2c23a7fffffffffff87a4fcabdcd9 <|
  consChunk 288 0x8000000000002c5cbeab38947fffffffffffd646ea13df387fffffffffffc6aea3707ee3 <|
  consChunk 288 0x8000000000003962f8149ff27fffffffffffc873b73e682780000000000012075a6f8cbe <|
  consChunk 288 0x80000000000028d2646572337fffffffffffdb849ea4d2ea8000000000001b95ac2a12ab <|
  consChunk 288 0x80000031f8e1576168bd98d08000001802b71b642e6420247fffffffffffe1075034e517 <|
  consChunk 288 0x80000006f8eb80d31627b65180000006f2ae619dd1b556ca80000011a87349ffaa8f22cc <|
  consChunk 288 0x800000005043825a0e8b7d88800000024863ce4c91abc96b80000002fcac7defaacef795 <|
  consChunk 288 0x8000000088e4a191f03fe41280000000c66ccaf10d89b838800000014620a9d436a3fa24 <|
  consChunk 288 0x800000001c75caee30d329d880000000412b94517f924a62800000000ed4899f292c8443 <|
  consChunk 288 0x8000000024f6532a9859c74d8000000002962aa5d97f7506800000003dbe69b31ca70236 <|
  consChunk 288 0x800000001a36051695f4063a800000000c15abe323dbab778000000004617e9fb6a691af <|
  consChunk 288 0x8000000000abd9050a4ac4e980000000106f3c512dbd0d7f8000000003c2cd3e81d5589d <|
  consChunk 288 0x80000000000030731bba99df800000000062e04fa8070543800000000c4fb80ec1093b9a <|
  0x80000000002728e5c1c0a0be80000000002771d6e849cd0d8000000000000007244ef5d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7056` pass. -/
theorem node7056_first : firstCheck 7056 node7056 = true := by
  cega

/-- The fields `13` to `24` of the node `7056` pass. -/
theorem node7056_second : fieldsCheck 13 12 7056 node7056 = true := by
  cega

/-- The stored value of the node `7057`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7057 : ℕ :=
  consChunk 288 0x7ffffffffffd5d3c2b1ca5137ffffffffffb2c37cbd91d9c80000000000449a50ae95366 <|
  consChunk 288 0x7fffffffffff20ff932840c1800000000001e416d386057880000000000183ba171379c5 <|
  consChunk 288 0x8000000000009940345f94757fffffffffffd40920b37e6980000000000131f798e7f715 <|
  consChunk 288 0x8000000000002accfca3f0778000000000008198b4e71bd87fffffffffff5a7f69b48bb0 <|
  consChunk 288 0x8000000000004c5aa01be04280000000000024f6452e29f97fffffffffff7eb26ce26e30 <|
  consChunk 288 0x8000000000002e9069e8313b7fffffffffffd134a16b941f7fffffffffffc336d937d829 <|
  consChunk 288 0x8000000000003d30fe57183c7fffffffffffc234431bb31f800000000000144f994c0e3b <|
  consChunk 288 0x8000000000002c9d67deebea7fffffffffffda8a4ddd92a18000000000001ee9faa8dff1 <|
  consChunk 288 0x80000035ae4d09b5ff333228800000199c0085b420151be07fffffffffffe033223a1c5a <|
  consChunk 288 0x80000007772a0b436c16d0f0800000077ce55e88189fe5d680000012f314b64a436c25c8 <|
  consChunk 288 0x800000005737e56b1803468680000002703c1858f8489a2a80000003399db5989228c2d1 <|
  consChunk 288 0x8000000092f76517ff660beb80000000d45150f3f3f845b0800000015fbc30b83abf9962 <|
  consChunk 288 0x800000001ebe0fef30c5ab2f80000000454a6bf7e2a075fc80000000108b4cbe82e39c34 <|
  consChunk 288 0x8000000027f7cfe3286944768000000002ac49458859ce9f800000004249e5b5802a4b1e <|
  consChunk 288 0x800000001bf2bcb9092de4d3800000000d11cea06886075680000000049de2f0246c9719 <|
  consChunk 288 0x8000000000bdb45b6eac58328000000011d40dc53c562c9f8000000003e782168cf7316e <|
  consChunk 288 0x80000000000031a4974550898000000000660752d5a4d2a0800000000d1540dd0d7acbb4 <|
  0x8000000000280e7132831b628000000000284cfd1f211ef6800000000000000746f8cd36

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7057` pass. -/
theorem node7057_first : firstCheck 7057 node7057 = true := by
  cega

/-- The fields `13` to `24` of the node `7057` pass. -/
theorem node7057_second : fieldsCheck 13 12 7057 node7057 = true := by
  cega

/-- The stored value of the node `7058`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7058 : ℕ :=
  consChunk 288 0x7ffffffffffd17e4db8c8e387ffffffffffaaffd21edf253800000000004a799d285f679 <|
  consChunk 288 0x7fffffffffff0615b283ec9f8000000000021267590b8aaf800000000001ae6ed2b2aef9 <|
  consChunk 288 0x800000000000abd5554da00e7fffffffffffcd061329ccd78000000000014d415210173b <|
  consChunk 288 0x8000000000002b3d9574898e8000000000009002592e2a537fffffffffff4c10e319f101 <|
  consChunk 288 0x80000000000055ae4a0ab1fe8000000000002985689910d97fffffffffff7547bb1b7fe4 <|
  consChunk 288 0x80000000000030d62c5a9d617fffffffffffcbb7fd417ebf7fffffffffffbfab53b19ab7 <|
  consChunk 288 0x8000000000004115868b0e917fffffffffffbb9795d1e1d580000000000016ccbd0b3a34 <|
  consChunk 288 0x800000000000309a396bf4a27fffffffffffd9a88b4711ca80000000000022891f48529b <|
  consChunk 288 0x800000396c55d1113abaa1208000001b3419791429aa052c7fffffffffffdf6ce9ba8812 <|
  consChunk 288 0x80000007f6473e63016dd9a28000000809290290617d77d680000014416efdbba3f7274c <|
  consChunk 288 0x800000005e580f6a326387e980000002983b8e0d57d414748000000377a26f9b6c3fb743 <|
  consChunk 288 0x800000009d217635c601325580000000e24e6b190d11ae5f8000000179c0a708d0c58932 <|
  consChunk 288 0x80000000211117d3e3cb807480000000496a4d041b7ec4c9800000001259b698b4a9dc18 <|
  consChunk 288 0x800000002b09f3968806c2538000000002c1d4eb86cca11c8000000046dced18e45cc449 <|
  consChunk 288 0x800000001dacd5faeb3856b0800000000e131c40ac0093968000000004da76dbfad16a91 <|
  consChunk 288 0x8000000000d0c581f8b34aff80000000134300d09df7bdd980000000040ac977088bf53e <|
  consChunk 288 0x80000000000032d8d918d77f80000000006915a52ca4c587800000000dd8966c3bbb5919 <|
  0x800000000028ea5dc66b018e800000000029153492c99a188000000000000007694ac330

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7058` pass. -/
theorem node7058_first : firstCheck 7058 node7058 = true := by
  cega

/-- The fields `13` to `24` of the node `7058` pass. -/
theorem node7058_second : fieldsCheck 13 12 7058 node7058 = true := by
  cega

/-- The stored value of the node `7059`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7059 : ℕ :=
  consChunk 288 0x7ffffffffffccddb1d1a04827ffffffffffa2b83e3abb4d98000000000050b1d45ce41b7 <|
  consChunk 288 0x7ffffffffffee92e5716e5fd80000000000243b3a3f71ac4800000000001dc290574814c <|
  consChunk 288 0x800000000000bfc3029120c67fffffffffffc563f56328378000000000016a377e7bffa0 <|
  consChunk 288 0x8000000000002b6f939d4a218000000000009f58fbe0d4937fffffffffff3cb79ff9dddf <|
  consChunk 288 0x8000000000005f9f94b19b3a8000000000002e73ae85a2297fffffffffff6b5f2fdb1001 <|
  consChunk 288 0x800000000000332ecf16d8887fffffffffffc5c89b4afd097fffffffffffbc0e68da086f <|
  consChunk 288 0x800000000000450e1f5d2d0f7fffffffffffb49a74d41f0a8000000000001983d83d61a2 <|
  consChunk 288 0x80000000000034cac80d4aa17fffffffffffd8e362474a4a800000000000267950728dd2 <|
  consChunk 288 0x8000003d2c1cd016972f48b08000001cc8160d3d354871107fffffffffffdeb67f6bd588 <|
  consChunk 288 0x80000008755fecf5bb96ada880000008967c15c29961116c8000001591340538a1c467c8 <|
  consChunk 288 0x8000000065975e145f3adf3480000002c01b25a1f29ac03b80000003b64bc8890ae0b522 <|
  consChunk 288 0x80000000a7506a9da65b2dd480000000f04b41faff2001fa8000000193ff53c3a33c14ff <|
  consChunk 288 0x80000000236ab5ab33eb1057800000004d848c9f6720b9d180000000143d18417d1c59ae <|
  consChunk 288 0x800000002e278e37a8a5abeb8000000002d6de962a81cabd800000004b6ea08b4e61cb6e <|
  consChunk 288 0x800000001f60d3353d0f0d44800000000f17c8ac430aa6f5800000000516f710db7c78e4 <|
  consChunk 288 0x8000000000e4eadb5dda432b8000000014b9dd259defd4de80000000042c8ef9434cdeed <|
  consChunk 288 0x800000000000341039770e1e80000000006c065933796283800000000e982f364602f2f0 <|
  0x800000000029ab1f148930b4800000000029c07dc213dd5d80000000000000078b251f4b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7059` pass. -/
theorem node7059_first : firstCheck 7059 node7059 = true := by
  cega

/-- The fields `13` to `24` of the node `7059` pass. -/
theorem node7059_second : fieldsCheck 13 12 7059 node7059 = true := by
  cega

/-- The stored value of the node `7060`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7060 : ℕ :=
  consChunk 288 0x7ffffffffffc7ed6ff20aef17ffffffffff99e55010147ad80000000000574732e3353a1 <|
  consChunk 288 0x7ffffffffffeca27f148ac9d8000000000027825b426994d8000000000020d194696ae1e <|
  consChunk 288 0x800000000000d51e6dd66cac7fffffffffffbd1588b110df80000000000188f035d90c20 <|
  consChunk 288 0x8000000000002b58336ab424800000000000afa75c2d25e17fffffffffff2c657621b8fc <|
  consChunk 288 0x8000000000006a35c9b7691180000000000033c876d3a11b7fffffffffff60f31b765d8d <|
  consChunk 288 0x800000000000359b230d15727fffffffffffbf5dbf6c150f7fffffffffffb862cdfb3e2d <|
  consChunk 288 0x8000000000004917fe03b1227fffffffffffad39d45a18da8000000000001c7a472f37c8 <|
  consChunk 288 0x8000000000003930fac649be7fffffffffffd83f150064da8000000000002ac109abbdd1 <|
  consChunk 288 0x80000040e6c7e34f10bc49908000001e552d66f3ab4db4387fffffffffffde11bce110f6 <|
  consChunk 288 0x80000008f39252e6dcd804988000000923dc8d95288a38e680000016e00f2fe09459dc98 <|
  consChunk 288 0x800000006ce88283d6b1287180000002e7950f17f2dd90f980000003f52799bb8443eadc <|
  consChunk 288 0x80000000b171eb653226b4e480000000fe2f1bf3b8ea8f8180000001ae486bbaad6016a8 <|
  consChunk 288 0x8000000025c696123036550b800000005192bcd82b89da2b8000000016324780352d717d <|
  consChunk 288 0x80000000314b3a2b11b8361f8000000002eb7df5deb31bc1800000004ff62bb43943396d <|
  consChunk 288 0x80000000210b5a217310b77c80000000101df287a24c5c54800000000553240d03ce2f0d <|
  consChunk 288 0x8000000000f9f99d29f4ef2f80000000163647bb966842b880000000044cc9bf38ec8b82 <|
  consChunk 288 0x800000000000354b1360d9fb80000000006ed468a5f5a6c2800000000f529528dc4b4b3c <|
  0x80000000002a64ba8fe2104580000000002a67c600be300e8000000000000007ac83a582

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7060` pass. -/
theorem node7060_first : firstCheck 7060 node7060 = true := by
  cega

/-- The fields `13` to `24` of the node `7060` pass. -/
theorem node7060_second : fieldsCheck 13 12 7060 node7060 = true := by
  cega

/-- The stored value of the node `7061`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7061 : ℕ :=
  consChunk 288 0x7ffffffffffc2a9090c21d9b7ffffffffff907fa8a9cc780800000000005e3dc84bbba40 <|
  consChunk 288 0x7ffffffffffea8e07e8cba7b800000000002afe6f9b8efc680000000000241708392b5d1 <|
  consChunk 288 0x800000000000ebfce349cbc57fffffffffffb40d16c42960800000000001a9810c1a5b6c <|
  consChunk 288 0x8000000000002aebe138e1bc800000000000c0f7d457de3e7fffffffffff1b0c420f9df8 <|
  consChunk 288 0x8000000000007577f06f747a800000000000398b519b83847fffffffffff55fe050501e6 <|
  consChunk 288 0x800000000000381bf96c7cd07fffffffffffb86e7a29a19f7fffffffffffb4ab9e7692ec <|
  consChunk 288 0x8000000000004d2ff75819d77fffffffffffa572f99d6c0c8000000000001fb59a9cb247 <|
  consChunk 288 0x8000000000003dce9c2608577fffffffffffd7c0123e1dfc8000000000002f66f19e061e <|
  consChunk 288 0x8000004495b2306cc3e17f808000001fd8cf21cad65bb3607fffffffffffdd8076510361 <|
  consChunk 288 0x80000009700424fd52e9f60a80000009b04a4ad8e3b48b64800000182bb4a95ce55592a0 <|
  consChunk 288 0x80000000743dd40c6c6bb8d7800000030e669b9c591918018000000433c3604c113cbd48 <|
  consChunk 288 0x80000000bb74348ba9aff910800000010be20478c8817f0480000001c86c4d7d7ef3ab63 <|
  consChunk 288 0x8000000028205b0d61faba5380000000558ed9716402293b800000001835ad5b98a87295 <|
  consChunk 288 0x80000000346f7f55b793143f8000000002ffd06a55b5acac80000000546b024d36eaebd8 <|
  consChunk 288 0x8000000022a94bd9ae60e034800000001123aef79c17bc2580000000058ec3aabdce1d51 <|
  consChunk 288 0x80000000010fbe8950fb0d198000000017b5d1c5beb06aa180000000046b7c537d542d60 <|
  consChunk 288 0x8000000000003689c1244d028000000000717ad218e3e24d8000000010066fe79013a826 <|
  0x80000000002b0e070712c57080000000002afb33c75605a38000000000000007cd5d86bf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7061` pass. -/
theorem node7061_first : firstCheck 7061 node7061 = true := by
  cega

/-- The fields `13` to `24` of the node `7061` pass. -/
theorem node7061_second : fieldsCheck 13 12 7061 node7061 = true := by
  cega

/-- The stored value of the node `7062`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7062 : ℕ :=
  consChunk 288 0x7ffffffffffbd0c1c48a44747ffffffffff8680321fda1328000000000065995038fcd34 <|
  consChunk 288 0x7ffffffffffe85365666ab01800000000002eb1f1c5db04e800000000002795ec3430e31 <|
  consChunk 288 0x8000000000010473423325377fffffffffffaa3cb559de83800000000001cbfe600e3789 <|
  consChunk 288 0x8000000000002a1e577109a1800000000000d3540082e1687fffffffffff089e4c1a79ac <|
  consChunk 288 0x800000000000816c90ad7f498000000000003fc3d6c528d07fffffffffff4a7adfc7e4dc <|
  consChunk 288 0x8000000000003ab21b0509547fffffffffffb0f1d73a0b837fffffffffffb0ec615b1aad <|
  consChunk 288 0x800000000000515279cb1fda7fffffffffff9d43a14233c5800000000000233b7d5c8778 <|
  consChunk 288 0x80000000000042a542f95a307fffffffffffd76ae886ea7a8000000000003471ba65ee79 <|
  consChunk 288 0x80000048329c732945fa18008000002150b7747c552e2fd07fffffffffffdd0473bc6fb9 <|
  consChunk 288 0x80000009e9e8914f908e519e8000000a3acdfc1a25ce3b668000001971f0e6742a46f9b4 <|
  consChunk 288 0x800000007b89a8acdcd8167f80000003345218698cb2e4cb8000000471af3d949da0715e <|
  consChunk 288 0x80000000c54692a27695462f80000001194d71ab3224579280000001e23cc509aebc9e28 <|
  consChunk 288 0x800000002a73b956ccddd56f800000005973722af9041586800000001a4358d7e582d2fa <|
  consChunk 288 0x80000000378ef8041c989e56800000000313f7b9142bb87d8000000058c51c4557cf4420 <|
  consChunk 288 0x800000002437db480c4e83aa800000001227163aa7b232298000000005c9a27ea5528bce <|
  consChunk 288 0x800000000125ff12abe76b9180000000193608e1f010e907800000000488b415fdf93a6b <|
  consChunk 288 0x80000000000037cc98bc43c5800000000073f4bb212c22918000000010b28e4ea6b0a3da <|
  0x80000000002ba44aed4cefea80000000002b793dda9c97b58000000000000007ed8e7ab9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7062` pass. -/
theorem node7062_first : firstCheck 7062 node7062 = true := by
  cega

/-- The fields `13` to `24` of the node `7062` pass. -/
theorem node7062_second : fieldsCheck 13 12 7062 node7062 = true := by
  cega

/-- The stored value of the node `7063`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7063 : ℕ :=
  consChunk 288 0x7ffffffffffb712894f460ca7ffffffffff7be05d812c9c0800000000006d5d0791e0a95 <|
  consChunk 288 0x7ffffffffffe5f0916002bd680000000000329f29cd20e24800000000002b511bc52bcb6 <|
  consChunk 288 0x8000000000011e95628526d17fffffffffff9f96960a80ec800000000001f07a9629b6d6 <|
  consChunk 288 0x80000000000028e2c5655050800000000000e6c45b8f96dc7ffffffffffef50eba3c10fb <|
  consChunk 288 0x8000000000008e196ed164358000000000004679770b45e77fffffffffff3e6545cfda77 <|
  consChunk 288 0x8000000000003d5e3ed795c07fffffffffffa8df138999787fffffffffffad290d56cbe1 <|
  consChunk 288 0x800000000000557b88a8a5277fffffffffff94aa28ecb77980000000000027119562d467 <|
  consChunk 288 0x80000000000047b638c6d6067fffffffffffd7443660e57280000000000039e7fc7fd085 <|
  consChunk 288 0x8000004bb7db1b8a210ed4a080000022bb013759f08140407fffffffffffdc9f69931360 <|
  consChunk 288 0x8000000a6085f5a6e722afd68000000ac27fe205940d4cd28000001ab0b7c813f10334dc <|
  consChunk 288 0x8000000082beafe8925ba3398000000359208b0ecd8e129080000004ae80f5173e5388e8 <|
  consChunk 288 0x80000000ced9d9cd18ebb39580000001265ce20e29a6f37980000001fb8e4b64eda007fa <|
  consChunk 288 0x800000002cbc9608771fe17a800000005d3bd0fbbe157ca4800000001c57156c5d98ade3 <|
  consChunk 288 0x800000003aa4765650815dda80000000032818893819489b800000005cfd2ea4ef60d196 <|
  consChunk 288 0x8000000025b4a125795badbe80000000132650a27d0274d5800000000603950264cc8240 <|
  consChunk 288 0x80000000013c7ae3ff8e024c800000001ab487ee1fd105418000000004a4883a3e691a39 <|
  consChunk 288 0x8000000000003913e81a8d8e8000000000763d95416e014c800000001155eed7180a53b1 <|
  0x80000000002c46c79d7784a480000000002bf3a33de529a080000000000000080d0e9aa8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7063` pass. -/
theorem node7063_first : firstCheck 7063 node7063 = true := by
  cega

/-- The fields `13` to `24` of the node `7063` pass. -/
theorem node7063_second : fieldsCheck 13 12 7063 node7063 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
