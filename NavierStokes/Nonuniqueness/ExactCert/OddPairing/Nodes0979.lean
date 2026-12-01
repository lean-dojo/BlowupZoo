/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0967
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7832` to `7839` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7832` to `7839`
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

* `node7832` to `node7839`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7832_first`, `_second` to `node7839_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7832`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7832 : ℕ :=
  consChunk 288 0x7fffffffffffff75b26be1827fffffffffffff6f368bafaa800000000000008eb5b89897 <|
  consChunk 288 0x7fffffffffffffc4bcd7b24f8000000000000052975b7e18800000000000006ca1330a5c <|
  consChunk 288 0x80000000000000180363b8bb7ffffffffffffff48561c9b080000000000000250c142a9f <|
  consChunk 288 0x7ffffffffffffff8fdbfcd29800000000000000cb658d3297fffffffffffffeffa24ec8f <|
  consChunk 288 0x800000000000000c8be825cf80000000000000079646f6de7ffffffffffffff382a83e4c <|
  consChunk 288 0x8000000000000006f1dfa3fc7ffffffffffffff3f05d15048000000000000001606426db <|
  consChunk 288 0x8000000000000000fca64c6f7ffffffffffffff5df425ac88000000000000005f483cff7 <|
  consChunk 288 0x800000000000000490c407c78000000000000000c82c207b80000000000000085945a00c <|
  consChunk 288 0x8000000223706817ed0166768000000204c0a3de133b75fe7ffffffffffffffdf91e122b <|
  consChunk 288 0x80000000ea625629332dfb708000000147ca65037316a95080000001dcd0a404d18bb1f2 <|
  consChunk 288 0x800000000b8d25982486bad980000000660f99395c60663b80000000a873749e3ec96a24 <|
  consChunk 288 0x80000000121640edf30e503980000000252cb24b9bc93a13800000004219d3fd9ba0f11d <|
  consChunk 288 0x800000000230b46f9e8a82b6800000000961730447d594b78000000005a60822200a7feb <|
  consChunk 288 0x800000000566b030e306a21c800000000026ee7e7b48d2a58000000006ee01bf2c811a2d <|
  consChunk 288 0x8000000002b08b8023a42a988000000002fc9889aba78436800000000112658ef44f5f1f <|
  consChunk 288 0x8000000000424ae8d3650f8f8000000003ce86750de29ad180000000006bbc2f4b221eae <|
  consChunk 288 0x80000000000000001b4c0a3c800000000032dc5dc85a92b380000000029d2558bcc19e36 <|
  0x800000000005364296176ca180000000000535a0de4bbd0080000000000000000208b47f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7832` pass. -/
theorem node7832_first : firstCheck 7832 node7832 = true := by
  cega

/-- The fields `13` to `24` of the node `7832` pass. -/
theorem node7832_second : fieldsCheck 13 12 7832 node7832 = true := by
  cega

/-- The stored value of the node `7833`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7833 : ℕ :=
  consChunk 288 0x7fffffffffffff74aa0def747fffffffffffff6e4915ebb5800000000000008f7e6a24d3 <|
  consChunk 288 0x7fffffffffffffc3912825318000000000000053c4a43563800000000000006dbd78f353 <|
  consChunk 288 0x8000000000000018c5d4da447ffffffffffffff42d24272f80000000000000260730284b <|
  consChunk 288 0x7ffffffffffffff8e891d97a800000000000000cf56ad7e67fffffffffffffef7fe836fe <|
  consChunk 288 0x800000000000000c9e4893788000000000000007c898593b7ffffffffffffff367dcdb5a <|
  consChunk 288 0x8000000000000006f8450d047ffffffffffffff3d016226b8000000000000001536d26a1 <|
  consChunk 288 0x8000000000000000fcc1224a7ffffffffffffff5b853cd6280000000000000060c9c0ae0 <|
  consChunk 288 0x8000000000000004c324d2f38000000000000000b8ddb477800000000000000891aa3553 <|
  consChunk 288 0x800000021c3d278b4854468e80000001fdc55c363ea6d2017ffffffffffffffe08413a2d <|
  consChunk 288 0x80000000e7f565ee4d35fbb7800000014403e31fba68c9aa80000001d6dd7d2e83736741 <|
  consChunk 288 0x800000000b79f4604f84dc99800000006551f77683137cdf80000000a6f1f11c92c8c8db <|
  consChunk 288 0x80000000120769eb0d6d20fc800000002508ae8b60ed75ba8000000041be9ae4e03552fb <|
  consChunk 288 0x8000000002284253812e49ba8000000009588d9b53248c908000000005a1f984c41ceae5 <|
  consChunk 288 0x8000000005551188c954746d8000000000269f3549bf5db18000000006e1b8754e38236d <|
  consChunk 288 0x8000000002a87e53c7de40228000000002eef3553693d317800000000112257b96a60f31 <|
  consChunk 288 0x800000000041d252f45cc0578000000003bfa77d410be77f80000000006a76ad32557ff7 <|
  consChunk 288 0x80000000000000001b2c402e8000000000329d905348054a80000000029487028673eef0 <|
  0x8000000000052baece934ac48000000000052b0d0febc7b9800000000000000002065b0f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7833` pass. -/
theorem node7833_first : firstCheck 7833 node7833 = true := by
  cega

/-- The fields `13` to `24` of the node `7833` pass. -/
theorem node7833_second : fieldsCheck 13 12 7833 node7833 = true := by
  cega

/-- The stored value of the node `7834`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7834 : ℕ :=
  consChunk 288 0x7fffffffffffff73ae252ef67fffffffffffff6d685ea2b780000000000000903b0d1591 <|
  consChunk 288 0x7fffffffffffffc26be1e1eb8000000000000054e94ec386800000000000006ecf313338 <|
  consChunk 288 0x8000000000000019869529f57ffffffffffffff3d6038a408000000000000026fe8a8b09 <|
  consChunk 288 0x7ffffffffffffff8d36036f8800000000000000d3468ab267fffffffffffffef060a1f4a <|
  consChunk 288 0x800000000000000caf89abaa8000000000000007fa150b5d7ffffffffffffff34d8ccbf0 <|
  consChunk 288 0x8000000000000006fd7b33577ffffffffffffff3b1614f1580000000000000014668afda <|
  consChunk 288 0x8000000000000000fd0f04817ffffffffffffff59357eeb9800000000000000623c41ec7 <|
  consChunk 288 0x8000000000000004f4f09bf28000000000000000a9b095088000000000000008c869c31f <|
  consChunk 288 0x800000021510d122974963a380000001f6d21c8a07e4bbab7ffffffffffffffe17ac70b3 <|
  consChunk 288 0x80000000e586f88a4803d36280000001403dae7a43e5ab8380000001d0edf24b4a442a60 <|
  consChunk 288 0x800000000b667fc3cea57c948000000064923bc5df0d74b380000000a56e1862934b4e1e <|
  consChunk 288 0x8000000011f86dc739b12ebe8000000024e3f1a9e8083330800000004161d473abb98e34 <|
  consChunk 288 0x80000000021fe2eb2f60a1d180000000094fc065ef284f2880000000059de9f4827e448d <|
  consChunk 288 0x800000000543a2da5bdd3cd48000000000265440710738c48000000006d5952681cd6924 <|
  consChunk 288 0x8000000002a0935e662970868000000002e1616c731df0e3800000000111eb396f91caa7 <|
  consChunk 288 0x80000000004158d40a3667ce8000000003b0d49f814b1d398000000000692abfed2dc403 <|
  consChunk 288 0x80000000000000001b0c29178000000000325d79f9ba94ee80000000028bc2c5d951041e <|
  0x80000000000521182ca27bb2800000000005207668fefd1680000000000000000203ff04

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7834` pass. -/
theorem node7834_first : firstCheck 7834 node7834 = true := by
  cega

/-- The fields `13` to `24` of the node `7834` pass. -/
theorem node7834_second : fieldsCheck 13 12 7834 node7834 = true := by
  cega

/-- The stored value of the node `7835`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7835 : ℕ :=
  consChunk 288 0x7fffffffffffff72bf0d9f727fffffffffffff6c94c167828000000000000090eb4be95c <|
  consChunk 288 0x7fffffffffffffc14d5a745e800000000000005605052150800000000000006fd604df03 <|
  consChunk 288 0x800000000000001a45625b9c7ffffffffffffff3801ad3458000000000000027f1d70f21 <|
  consChunk 288 0x7ffffffffffffff8be3933ec800000000000000d7334c3ef7fffffffffffffee8cbb75ce <|
  consChunk 288 0x800000000000000cbfa2408a80000000000000082ab60a7d7ffffffffffffff333c6dba3 <|
  consChunk 288 0x8000000000000007017d64be7ffffffffffffff3944703c0800000000000000139578ea6 <|
  consChunk 288 0x8000000000000000fd9398047ffffffffffffff5705bf244800000000000000639f5ef7f <|
  consChunk 288 0x8000000000000005260f004b80000000000000009aae18128000000000000008fd6ea369 <|
  consChunk 288 0x800000020debe219a5e75d3680000001efe7557a594af14f7ffffffffffffffe2755f25c <|
  consChunk 288 0x80000000e3174d556d0d8027800000013c781ba00f4cb62e80000001cb0276be10ce2576 <|
  consChunk 288 0x800000000b52ca7167fa67718000000063d07f637d3ef4e980000000a3e8182ea1a703f7 <|
  consChunk 288 0x8000000011e94c8f0377c7058000000024be7e84912089b48000000041038c7045574dd6 <|
  consChunk 288 0x80000000021796cc8fe88b7c8000000009470b365cba70b6800000000599d91996caeb14 <|
  consChunk 288 0x800000000532654e0098b2478000000000260d6800ab668d8000000006c997fe1bdfd8f7 <|
  consChunk 288 0x800000000298caa1baed5c648000000002d3e47541cdba04800000000111b5c05e9d81f2 <|
  consChunk 288 0x800000000040de2a453c9c6e8000000003a2115dfdded93a800000000067d80869d792ac <|
  consChunk 288 0x80000000000000001aebc5458000000000321c58ef92569b800000000282dc47a8759746 <|
  0x800000000005167ee598f56d80000000000515dd1edce33580000000000000000201a068

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7835` pass. -/
theorem node7835_first : firstCheck 7835 node7835 = true := by
  cega

/-- The fields `13` to `24` of the node `7835` pass. -/
theorem node7835_second : fieldsCheck 13 12 7835 node7835 = true := by
  cega

/-- The stored value of the node `7836`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7836 : ℕ :=
  consChunk 288 0x7fffffffffffff71dcf0f37f7fffffffffffff6bce6526ad80000000000000918f03a2fd <|
  consChunk 288 0x7fffffffffffffc035c4b93280000000000000571797c6a38000000000000070d1c86215 <|
  consChunk 288 0x800000000000001b0213eada7ffffffffffffff32b7ac6a98000000000000028e0e69037 <|
  consChunk 288 0x7ffffffffffffff8a920d45d800000000000000db1c25c1f7fffffffffffffee141775c8 <|
  consChunk 288 0x800000000000000cce95b04180000000000000085a7668237ffffffffffffff31a8bc0e1 <|
  consChunk 288 0x8000000000000007044f5b1d7ffffffffffffff378c6e65a80000000000000012c3e2377 <|
  consChunk 288 0x8000000000000000fe4f8c2e7ffffffffffffff54f63a17e80000000000000064f2df72a <|
  consChunk 288 0x8000000000000005566c741c80000000000000008bdc3d57800000000000000930aa70c4 <|
  consChunk 288 0x8000000206ceaf8a57c7103f80000001e905529a4a2bef6f7ffffffffffffffe37368d82 <|
  consChunk 288 0x80000000e0a68fd2162b8edf8000000138b365245da887d880000001c51b5a154185e9b9 <|
  consChunk 288 0x800000000b3ed5ecd272017a80000000630cd18e99d8487080000000a2600ee58aad1afa <|
  consChunk 288 0x8000000011da04528ab92dd680000000249853ee29eadbfb8000000040a3c7bd1ce47b28 <|
  consChunk 288 0x80000000020f5e5e2760ae3680000000093e6ce2ac416f60800000000595c60968534510 <|
  consChunk 288 0x800000000521595569cc22d6800000000025ca9b17647e018000000006bdc07012ccf5f0 <|
  consChunk 288 0x80000000029123a63d3b862e8000000002c67dda99f8de438000000001118414b31b187e <|
  consChunk 288 0x8000000000406209adbea52f800000000393609d651567708000000000667e3d32b13490 <|
  consChunk 288 0x80000000000000001acb1506800000000031da55408b2817800000000279d6e76fcb8b35 <|
  0x8000000000050be31f50e9258000000000050b4157632ce3800000000000000001ff3f46

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7836` pass. -/
theorem node7836_first : firstCheck 7836 node7836 = true := by
  cega

/-- The fields `13` to `24` of the node `7836` pass. -/
theorem node7836_second : fieldsCheck 13 12 7836 node7836 = true := by
  cega

/-- The stored value of the node `7837`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7837 : ℕ :=
  consChunk 288 0x7fffffffffffff7107bd828d7fffffffffffff6b153290e58000000000000092264d14e2 <|
  consChunk 288 0x7fffffffffffffbf252adee38000000000000058210465618000000000000071c2832c04 <|
  consChunk 288 0x800000000000001bbc9f82977ffffffffffffff2d8284ff08000000000000029cbac08ea <|
  consChunk 288 0x7ffffffffffffff8940f1da9800000000000000df01840ec7fffffffffffffed9c2019b9 <|
  consChunk 288 0x800000000000000cdc75e9ea80000000000000088953d11f7ffffffffffffff301cbd003 <|
  consChunk 288 0x800000000000000705fe6a0e7ffffffffffffff35ed65c4a80000000000000011f24c823 <|
  consChunk 288 0x8000000000000000ff405bc57ffffffffffffff53067f1fe8000000000000006636be5c7 <|
  consChunk 288 0x800000000000000585fb384780000000000000007d3d569080000000000000096217429c <|
  consChunk 288 0x80000001ffb95f1fcc48e6de80000001e22c3397cf2f2b1a7ffffffffffffffe4749eca7 <|
  consChunk 288 0x80000000de34d42ab1aec5b48000000134efa7107191f9ee80000001bf38c1a931ff1c42 <|
  consChunk 288 0x800000000b2aa256c777a39e80000000624735b8270481a280000000a0d608cea58d03b5 <|
  consChunk 288 0x8000000011ca90edc52371608000000024716c0f7afd4700800000004042831f68e4322f <|
  consChunk 288 0x80000000020739c98781cb47800000000935e3454c5bf138800000000591af451e7cfbb4 <|
  consChunk 288 0x8000000005107e96659c45978000000000258c00876e62cc8000000006b20d46bd8d949f <|
  consChunk 288 0x8000000002899d89e3ebe4318000000002b92ebc4f2e70e480000000011155710ab2555c <|
  consChunk 288 0x80000000003fe42431163ecd800000000384c493e31a25668000000000651d38e47c621e <|
  consChunk 288 0x80000000000000001aaa18ad80000000003197809b216078800000000270b5ae5f3217ce <|
  0x8000000000050144ff973b5580000000000500a3386231f4800000000000000001fcdbaa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7837` pass. -/
theorem node7837_first : firstCheck 7837 node7837 = true := by
  cega

/-- The fields `13` to `24` of the node `7837` pass. -/
theorem node7837_second : fieldsCheck 13 12 7837 node7837 = true := by
  cega

/-- The stored value of the node `7838`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7838 : ℕ :=
  consChunk 288 0x7fffffffffffff703f2a0d787fffffffffffff6a68d7fcc38000000000000092b179377c <|
  consChunk 288 0x7fffffffffffffbe1b71380780000000000000592172e0a48000000000000072a86c5c59 <|
  consChunk 288 0x800000000000001c7516b6a07ffffffffffffff2861d5e02800000000000002ab23a1da9 <|
  consChunk 288 0x7ffffffffffffff87ef11778800000000000000e2e4f39777fffffffffffffed24c01837 <|
  consChunk 288 0x800000000000000ce9623cd08000000000000008b74e87227ffffffffffffff2e9685b3e <|
  consChunk 288 0x800000000000000706a0a2627ffffffffffffff346613eee80000000000000011217543c <|
  consChunk 288 0x80000000000000010060b41b7ffffffffffffff51357d5b4800000000000000676b29637 <|
  consChunk 288 0x8000000000000005b4b31d3d80000000000000006ed06e6a800000000000000991b733ad <|
  consChunk 288 0x80000001f8abea0cc2e982c780000001db5beee0db939e597ffffffffffffffe578e44d6 <|
  consChunk 288 0x80000000dbc218cf03bc98dd80000001312ce0fc95bd4fae80000001b95aab63e8b92426 <|
  consChunk 288 0x800000000b162e840af0463080000000617fa450d0807c1d800000009f4a01503bf3363c <|
  consChunk 288 0x8000000011baec4650873c19800000002449bccb63018c3b800000003fdfb3d2a14860b0 <|
  consChunk 288 0x8000000001ff28fabd8c956c80000000092d6b6ed66a73fd80000000058d92d58ab87f0a <|
  consChunk 288 0x8000000004ffd4006fbac0a880000000002551fb719ca8a98000000006a67cd32a014de0 <|
  consChunk 288 0x8000000002823723db448cef8000000002abf7edc147cdff800000000111296612443a05 <|
  consChunk 288 0x80000000003f6431913c6dee8000000003763ed810224f9d800000000063b5020f815ec5 <|
  consChunk 288 0x80000000000000001a88d08a80000000003153d9f5b39f898000000002677b51d326d63f <|
  0x800000000004f6a4ad5a0505800000000004f602e8cb70e9800000000000000001fa759c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7838` pass. -/
theorem node7838_first : firstCheck 7838 node7838 = true := by
  cega

/-- The fields `13` to `24` of the node `7838` pass. -/
theorem node7838_second : fieldsCheck 13 12 7838 node7838 = true := by
  cega

/-- The stored value of the node `7839`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7839 : ℕ :=
  consChunk 288 0x7fffffffffffff6f82c570307fffffffffffff69c8d9d2f8800000000000009331016ac8 <|
  consChunk 288 0x7fffffffffffffbd18613339800000000000005a192938e4800000000000007383dd3701 <|
  consChunk 288 0x800000000000001d2b9e99337ffffffffffffff2354c244a800000000000002b94b9c815 <|
  consChunk 288 0x7ffffffffffffff869ac4688800000000000000e6c8c62f17fffffffffffffecadd2117f <|
  consChunk 288 0x800000000000000cf58337b68000000000000008e468cf8c7ffffffffffffff2d1386e84 <|
  consChunk 288 0x800000000000000706521d137ffffffffffffff32f4c98b280000000000000010523dc16 <|
  consChunk 288 0x800000000000000101a96b1f7ffffffffffffff4f81b1574800000000000000689075c4e <|
  consChunk 288 0x8000000000000005e290237280000000000000006092567f8000000000000009bf925069 <|
  consChunk 288 0x80000001f1a6299e063ea08880000001d4945d305ed942597ffffffffffffffe68037b70 <|
  consChunk 288 0x80000000d94e4cd5a2e733dc800000012d6afe5af6dbc0bd80000001b380f914324c9203 <|
  consChunk 288 0x800000000b01785ee8c50dde8000000060b60e0cdcb99f2a800000009dbbe7e88afd0b90 <|
  consChunk 288 0x8000000011ab0ef4567dc7ec8000000024213915928e51c5800000003f7b49cdb885e081 <|
  consChunk 288 0x8000000001f72bace435ae5780000000092501ff66d79f328000000005896e7f53cfe2d0 <|
  consChunk 288 0x8000000004ef5808265d096a8000000000251d22a7e1106c80000000069b0d357af88584 <|
  consChunk 288 0x80000000027aef345bd1052780000000029eda03c9d8cfc3800000000110ffe85b25c4d8 <|
  consChunk 288 0x80000000003ee1f4c9783674800000000367d08bf9da255380000000006245ca444fe457 <|
  consChunk 288 0x80000000000000001a673cf48000000000310f53a45834dd80000000025e2a47f8177d78 <|
  0x800000000004ec0250579970800000000004eb60906094fd800000000000000001f80d29

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7839` pass. -/
theorem node7839_first : firstCheck 7839 node7839 = true := by
  cega

/-- The fields `13` to `24` of the node `7839` pass. -/
theorem node7839_second : fieldsCheck 13 12 7839 node7839 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
