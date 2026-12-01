/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0683
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5560` to `5567` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5560` to `5567`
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

* `node5560` to `node5567`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5560_first`, `_second` to `node5567_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5560`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5560 : ℕ :=
  consChunk 288 0x80000000000000002ca53e6e800000000000000093615b877ffffffffffffffe3838914d <|
  consChunk 288 0x80000000000000001a3856c87fffffffffffffffd5e63ddb7fffffffffffffffd0c97222 <|
  consChunk 288 0x7ffffffffffffffff13a85a58000000000000000148860d07fffffffffffffffea05a6ac <|
  consChunk 288 0x8000000000000000081110887ffffffffffffffff85628f18000000000000000109cd0c8 <|
  consChunk 288 0x7ffffffffffffffff9c602a77ffffffffffffffffa1569ef8000000000000000080dcdf8 <|
  consChunk 288 0x7ffffffffffffffffdf618998000000000000000073edd928000000000000000000baacc <|
  consChunk 288 0x7ffffffffffffffffee218868000000000000000045841807ffffffffffffffffca43452 <|
  consChunk 288 0x7ffffffffffffffffd01148f7fffffffffffffffff4387a67ffffffffffffffffb65b4bf <|
  consChunk 288 0x8000000000016ca110b8143f80000000004180e3ff901b6d7fffffffffffffffffb6a546 <|
  consChunk 288 0x80000000000002659106a2ff800000000000074bca5d0e408000000000001344368dc680 <|
  consChunk 288 0x80000000000005af2ce9c7c580000000000000080e006cc380000000000000feaa3890ff <|
  consChunk 288 0x80000000000000213d4d159c80000000000000250790571d800000000000009e4044ccba <|
  consChunk 288 0x80000000000000004cf814de8000000000000002778ecfd9800000000000000258da2ccc <|
  consChunk 288 0x80000000000000008617b3338000000000000000fa5cabe6800000000000000324fb09cf <|
  consChunk 288 0x800000000000000009a6c82d800000000000000467cd63dc80000000000000001a9fe64f <|
  consChunk 288 0x80000000000000010dc418cd80000000000000003d9b03df800000000000000442435e41 <|
  consChunk 288 0x8000000000000000138e93d18000000000000000acbe2979800000000000000192e4ac22 <|
  0x80000000000072d0e57c028f8000000000001aeaa892b17f800000000000000014f36673

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5560` pass. -/
theorem node5560_first : firstCheck 5560 node5560 = true := by
  cega

/-- The fields `13` to `24` of the node `5560` pass. -/
theorem node5560_second : fieldsCheck 13 12 5560 node5560 = true := by
  cega

/-- The stored value of the node `5561`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5561 : ℕ :=
  consChunk 288 0x80000000000000002ba468a3800000000000000090b864d67ffffffffffffffe3f6bd14b <|
  consChunk 288 0x8000000000000000198f3ccc7fffffffffffffffd6d1648f7fffffffffffffffd1d0180b <|
  consChunk 288 0x7ffffffffffffffff1ab3c37800000000000000014233d6e7fffffffffffffffea9647c0 <|
  consChunk 288 0x800000000000000007d902be7ffffffffffffffff89ae96b8000000000000000102b8a23 <|
  consChunk 288 0x7ffffffffffffffff9faa5d57ffffffffffffffffa2bc640800000000000000007cd2ffc <|
  consChunk 288 0x7ffffffffffffffffe1334ab80000000000000000712b75a800000000000000000184997 <|
  consChunk 288 0x7ffffffffffffffffedb39dd80000000000000000433f2fa7ffffffffffffffffcb092f4 <|
  consChunk 288 0x7ffffffffffffffffd11e8c07fffffffffffffffff3b31767ffffffffffffffffb825b15 <|
  consChunk 288 0x8000000000016a3932a3cd7280000000004117057463c6e07fffffffffffffffffc112f8 <|
  consChunk 288 0x800000000000026238128ce0800000000000073e53f07ade800000000000132846a60134 <|
  consChunk 288 0x80000000000005a64127f93b8000000000000007efd3b84180000000000000fca6cd60ae <|
  consChunk 288 0x8000000000000020fa5970c88000000000000024cfe4a30e800000000000009d131c290e <|
  consChunk 288 0x80000000000000004baa7c63800000000000000271ca167d8000000000000002543be7bc <|
  consChunk 288 0x8000000000000000855681e58000000000000000f8bb74e780000000000000031bef4d60 <|
  consChunk 288 0x800000000000000008942be080000000000000045ea091328000000000000000191f7402 <|
  consChunk 288 0x80000000000000010b37881c80000000000000003d64aa7c80000000000000043c01f9d9 <|
  consChunk 288 0x8000000000000000134026548000000000000000ab13bf7f80000000000000018f934f18 <|
  0x800000000000729be3651e7d8000000000001ad09a1a8107800000000000000014dd68d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5561` pass. -/
theorem node5561_first : firstCheck 5561 node5561 = true := by
  cega

/-- The fields `13` to `24` of the node `5561` pass. -/
theorem node5561_second : fieldsCheck 13 12 5561 node5561 = true := by
  cega

/-- The stored value of the node `5562`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5562 : ℕ :=
  consChunk 288 0x80000000000000002aa09c7e80000000000000008e1296d87ffffffffffffffe468bea12 <|
  consChunk 288 0x800000000000000018e3561d7fffffffffffffffd7beb5257fffffffffffffffd2d8f9be <|
  consChunk 288 0x7ffffffffffffffff21ea2ea800000000000000013bdde307fffffffffffffffeb297b46 <|
  consChunk 288 0x8000000000000000079fe0087ffffffffffffffff8e1c0b580000000000000000fb8083e <|
  consChunk 288 0x7ffffffffffffffffa30c86d7ffffffffffffffffa41b80c8000000000000000078ad488 <|
  consChunk 288 0x7ffffffffffffffffe31977d800000000000000006e5f66a80000000000000000025b643 <|
  consChunk 288 0x7ffffffffffffffffed394fe8000000000000000040e9adc7ffffffffffffffffcbcb138 <|
  consChunk 288 0x7ffffffffffffffffd22ea5a7fffffffffffffffff3213ce7ffffffffffffffffb9f70ad <|
  consChunk 288 0x80000000000167d78393b57a800000000040adaa3b467cf77fffffffffffffffffcc18d2 <|
  consChunk 288 0x800000000000025edcbbb8fb800000000000073169c251e1800000000000130c278d723f <|
  consChunk 288 0x800000000000059d510616948000000000000007eb05f47d80000000000000fadd0443b8 <|
  consChunk 288 0x8000000000000020c5fbbfa480000000000000249f223da7800000000000009c0a8e1f49 <|
  consChunk 288 0x80000000000000004a6bab038000000000000002710595f18000000000000002520aced4 <|
  consChunk 288 0x800000000000000085f902d58000000000000000f821181e800000000000000318c6f63e <|
  consChunk 288 0x800000000000000009b0bd2380000000000000045585f1bf800000000000000019cd0a08 <|
  consChunk 288 0x800000000000000108fb991f80000000000000003deb9188800000000000000436db41ee <|
  consChunk 288 0x800000000000000012f2df1d8000000000000000a9a4dc4e80000000000000018cb6f264 <|
  0x8000000000007266df29ad688000000000001ab6997e35ed800000000000000014c78065

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5562` pass. -/
theorem node5562_first : firstCheck 5562 node5562 = true := by
  cega

/-- The fields `13` to `24` of the node `5562` pass. -/
theorem node5562_second : fieldsCheck 13 12 5562 node5562 = true := by
  cega

/-- The stored value of the node `5563`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5563 : ℕ :=
  consChunk 288 0x800000000000000029acf0e480000000000000008b8358817ffffffffffffffe4d86f465 <|
  consChunk 288 0x80000000000000001843c53d7fffffffffffffffd89e364b7fffffffffffffffd3d2e11f <|
  consChunk 288 0x7ffffffffffffffff2881bfe8000000000000000135d00707fffffffffffffffebb1d256 <|
  consChunk 288 0x8000000000000000076b47657ffffffffffffffff921aef580000000000000000f4d6c96 <|
  consChunk 288 0x7ffffffffffffffffa61d9d67ffffffffffffffffa578eff8000000000000000074e6d4d <|
  consChunk 288 0x7ffffffffffffffffe4c4a2d800000000000000006bc329080000000000000000030ee69 <|
  consChunk 288 0x7ffffffffffffffffecdd2e1800000000000000003ecb7407ffffffffffffffffcc8d1a9 <|
  consChunk 288 0x7ffffffffffffffffd32f39b7fffffffffffffffff2adc007ffffffffffffffffbba87d3 <|
  consChunk 288 0x800000000001657a894de29d80000000004044da36b58bdb7fffffffffffffffffd583fe <|
  consChunk 288 0x800000000000025b7e451f638000000000000724c7db8af480000000000012eff81138fb <|
  consChunk 288 0x8000000000000594631c3e4c8000000000000007f1ce0d4080000000000000f92f180c5d <|
  consChunk 288 0x80000000000000209957437780000000000000247200e950800000000000009b14c803b4 <|
  consChunk 288 0x8000000000000000491d63a68000000000000002731b922680000000000000025134e170 <|
  consChunk 288 0x80000000000000008710d6908000000000000000f8478d13800000000000000318c6aff5 <|
  consChunk 288 0x80000000000000000bf7c16680000000000000044c54f0e380000000000000001bed6ec4 <|
  consChunk 288 0x80000000000000010713269680000000000000003e92d6718000000000000004327a1b5f <|
  consChunk 288 0x800000000000000012a6b9fe8000000000000000a876091f800000000000000189e10dda <|
  0x8000000000007231d39659548000000000001a9ca45b548d800000000000000014b1aebf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5563` pass. -/
theorem node5563_first : firstCheck 5563 node5563 = true := by
  cega

/-- The fields `13` to `24` of the node `5563` pass. -/
theorem node5563_second : fieldsCheck 13 12 5563 node5563 = true := by
  cega

/-- The stored value of the node `5564`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5564 : ℕ :=
  consChunk 288 0x800000000000000028d93c328000000000000000891aca0a7ffffffffffffffe544e1d85 <|
  consChunk 288 0x800000000000000017bd18e87fffffffffffffffd962a71a7fffffffffffffffd4af81f5 <|
  consChunk 288 0x7ffffffffffffffff2dd32958000000000000000130494457fffffffffffffffec24277a <|
  consChunk 288 0x8000000000000000073fdf8d7ffffffffffffffff9533ea780000000000000000ef4f3aa <|
  consChunk 288 0x7ffffffffffffffffa8868a97ffffffffffffffffa6d8c6d8000000000000000071e5cda <|
  consChunk 288 0x7ffffffffffffffffe5f2f9b8000000000000000069866b48000000000000000003775e7 <|
  consChunk 288 0x7ffffffffffffffffecc25f5800000000000000003d202a17ffffffffffffffffcd52a80 <|
  consChunk 288 0x7ffffffffffffffffd410f797fffffffffffffffff27c1157ffffffffffffffffbd19c62 <|
  consChunk 288 0x8000000000016320a46df3aa80000000003fdca02e6d8e517fffffffffffffffffdb8275 <|
  consChunk 288 0x80000000000002581778e2f180000000000007181cc2544e80000000000012d3d9885069 <|
  consChunk 288 0x800000000000058b7f3ea00c8000000000000007ef81c84780000000000000f7757e9f94 <|
  consChunk 288 0x800000000000002069ab23ee800000000000002440c3a9eb800000000000009a185f722d <|
  consChunk 288 0x800000000000000047afb7f58000000000000002736b65a280000000000000024f5db6fa <|
  consChunk 288 0x80000000000000008753b5188000000000000000f862c10980000000000000031740d2bb <|
  consChunk 288 0x80000000000000000d89de4f800000000000000442fc917d80000000000000001d95c911 <|
  consChunk 288 0x800000000000000105245b1380000000000000003ea80fca80000000000000042e1753da <|
  consChunk 288 0x8000000000000000125bb2d68000000000000000a74b7beb800000000000000186b309a4 <|
  0x80000000000071fcc24d57198000000000001a82bb6bacdc8000000000000000149bf33b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5564` pass. -/
theorem node5564_first : firstCheck 5564 node5564 = true := by
  cega

/-- The fields `13` to `24` of the node `5564` pass. -/
theorem node5564_second : fieldsCheck 13 12 5564 node5564 = true := by
  cega

/-- The stored value of the node `5565`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5565 : ℕ :=
  consChunk 288 0x8000000000000000282eb11f800000000000000086e24ca47ffffffffffffffe5ad8e234 <|
  consChunk 288 0x800000000000000017569cd77fffffffffffffffda0455017fffffffffffffffd5668953 <|
  consChunk 288 0x7ffffffffffffffff317d68e800000000000000012b6e4757fffffffffffffffec7a009d <|
  consChunk 288 0x80000000000000000720588d7ffffffffffffffff9721c6080000000000000000eb3fb9f <|
  consChunk 288 0x7ffffffffffffffffaa14c417ffffffffffffffffa83d5b4800000000000000006fe596b <|
  consChunk 288 0x7ffffffffffffffffe67e52b8000000000000000067c4db480000000000000000037de8b <|
  consChunk 288 0x7ffffffffffffffffecfd230800000000000000003c0a7fd7ffffffffffffffffce1da3c <|
  consChunk 288 0x7ffffffffffffffffd4cae1a7fffffffffffffffff2a0add7ffffffffffffffffbe38222 <|
  consChunk 288 0x80000000000160c883b732bc80000000003f750760e877f87fffffffffffffffffdd0671 <|
  consChunk 288 0x8000000000000254b04335e7800000000000070b2ef0679a80000000000012b802a606b1 <|
  consChunk 288 0x8000000000000582ae1c97f68000000000000007d7b01a4680000000000000f59586438a <|
  consChunk 288 0x80000000000000202efcc087800000000000002407b843ea800000000000009902d56708 <|
  consChunk 288 0x8000000000000000462fe0f580000000000000026ef8e31e80000000000000024b0f1d90 <|
  consChunk 288 0x80000000000000008637d01d8000000000000000f7b13b12800000000000000310e6b5fa <|
  consChunk 288 0x80000000000000000d2bc0548000000000000004399645e580000000000000001d47289f <|
  consChunk 288 0x800000000000000102dab96080000000000000003dfb128a800000000000000428f0f45d <|
  consChunk 288 0x80000000000000001211c5928000000000000000a5eb1c868000000000000001831ea8fa <|
  0x80000000000071c7c08979cf8000000000001a68e81b4d9980000000000000001486464b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5565` pass. -/
theorem node5565_first : firstCheck 5565 node5565 = true := by
  cega

/-- The fields `13` to `24` of the node `5565` pass. -/
theorem node5565_second : fieldsCheck 13 12 5565 node5565 = true := by
  cega

/-- The stored value of the node `5566`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5566 : ℕ :=
  consChunk 288 0x800000000000000027adf8f5800000000000000084da8dcd7ffffffffffffffe6126df05 <|
  consChunk 288 0x80000000000000001710d8b57fffffffffffffffda82b2927fffffffffffffffd5f755d9 <|
  consChunk 288 0x7ffffffffffffffff3379c12800000000000000012741d027fffffffffffffffecb2e4c8 <|
  consChunk 288 0x8000000000000000070cde1c7ffffffffffffffff97dfaab80000000000000000e8ae920 <|
  consChunk 288 0x7ffffffffffffffffaac4b337ffffffffffffffffa9a6cd6800000000000000006eea941 <|
  consChunk 288 0x7ffffffffffffffffe66405780000000000000000668071580000000000000000032133b <|
  consChunk 288 0x7ffffffffffffffffed8eaa3800000000000000003b8d08b7ffffffffffffffffceee197 <|
  consChunk 288 0x7ffffffffffffffffd55c2967fffffffffffffffff31ceaa7ffffffffffffffffbf022af <|
  consChunk 288 0x8000000000015e71719171f180000000003f0e18f3270b877fffffffffffffffffd9fdd3 <|
  consChunk 288 0x8000000000000251634b55b180000000000006fdf0b65fa2800000000000129cbce42802 <|
  consChunk 288 0x8000000000000579f822e9e88000000000000007ae75dac680000000000000f38dd7e870 <|
  consChunk 288 0x800000000000001fe896a0908000000000000023cc3935f78000000000000097d1bb2db5 <|
  consChunk 288 0x800000000000000044bf923480000000000000026727077d800000000000000245278dc0 <|
  consChunk 288 0x8000000000000000846e7f978000000000000000f6044fb1800000000000000305fbf9b7 <|
  consChunk 288 0x80000000000000000b3bb99f80000000000000043057a0fb80000000000000001b2f6029 <|
  consChunk 288 0x80000000000000010044b17d80000000000000003d08b126800000000000000422be932f <|
  consChunk 288 0x800000000000000011c8ee298000000000000000a45bee8d80000000000000017f64efc7 <|
  0x80000000000071931751eed38000000000001a4f4ac1503c800000000000000014708ebb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5566` pass. -/
theorem node5566_first : firstCheck 5566 node5566 = true := by
  cega

/-- The fields `13` to `24` of the node `5566` pass. -/
theorem node5566_second : fieldsCheck 13 12 5566 node5566 = true := by
  cega

/-- The stored value of the node `5567`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5567 : ℕ :=
  consChunk 288 0x8000000000000000274f2e7f800000000000000082fb7cec7ffffffffffffffe673fd6fc <|
  consChunk 288 0x800000000000000016e58c1c7fffffffffffffffdae45bed7fffffffffffffffd668fe9d <|
  consChunk 288 0x7ffffffffffffffff341bd7d8000000000000000123a49107fffffffffffffffecd45fc1 <|
  consChunk 288 0x8000000000000000070317a67ffffffffffffffff97a935a80000000000000000e752450 <|
  consChunk 288 0x7ffffffffffffffffaac1c757ffffffffffffffffab130dc800000000000000006ec208e <|
  consChunk 288 0x7ffffffffffffffffe5c4f428000000000000000065a162a80000000000000000027573f <|
  consChunk 288 0x7ffffffffffffffffee6520e800000000000000003b8a2827ffffffffffffffffcfc23f8 <|
  consChunk 288 0x7ffffffffffffffffd5cc3eb7fffffffffffffffff3def697ffffffffffffffffbf87e45 <|
  consChunk 288 0x8000000000015c1b6464234c80000000003ea7d9c4172c107fffffffffffffffffd35236 <|
  consChunk 288 0x800000000000024e506135c280000000000006f077e06a51800000000000128245b8848e <|
  consChunk 288 0x80000000000005716344122e80000000000000078395bba380000000000000f1708a52c0 <|
  consChunk 288 0x800000000000001f9c16f345800000000000002399a7dcee8000000000000096903674bd <|
  consChunk 288 0x8000000000000000437b68f5800000000000000260bf980a8000000000000002404c32f3 <|
  consChunk 288 0x8000000000000000835624148000000000000000f3d48d5a8000000000000002f9b7b006 <|
  consChunk 288 0x80000000000000000956e0de8000000000000004276d25f080000000000000001905a813 <|
  consChunk 288 0x8000000000000000fdda958d80000000000000003c9488a480000000000000041bcbf415 <|
  consChunk 288 0x8000000000000000118128a28000000000000000a2eb5a5b80000000000000017bd70977 <|
  0x800000000000715ea4b72f5b8000000000001a35d41a3d898000000000000000145ad83b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5567` pass. -/
theorem node5567_first : firstCheck 5567 node5567 = true := by
  cega

/-- The fields `13` to `24` of the node `5567` pass. -/
theorem node5567_second : fieldsCheck 13 12 5567 node5567 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
