/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0503
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4120` to `4127` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4120` to `4127`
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

* `node4120` to `node4127`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4120_first`, `_second` to `node4127_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4120`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4120 : ℕ :=
  consChunk 288 0x7ffffffffffffd651d6233087ffffffffffffd28b319c3b980000000000002c6fb4e16d3 <|
  consChunk 288 0x7ffffffffffffe7c8dd8048180000000000001c911546934800000000000022142536654 <|
  consChunk 288 0x80000000000000f9d6c1b7697fffffffffffff9956dce923800000000000013032f49faa <|
  consChunk 288 0x7fffffffffffffb1d727a0f4800000000000008a1ac9fc4f7fffffffffffff3f7e435f7a <|
  consChunk 288 0x80000000000000590e5275df80000000000000306c4ec98b7fffffffffffff99deead425 <|
  consChunk 288 0x8000000000000021484d35e07fffffffffffffb33025b91e7ffffffffffffff9b69a28b6 <|
  consChunk 288 0x800000000000000dcfb6929a7fffffffffffffcc7e4a9c7d80000000000000344a475ea7 <|
  consChunk 288 0x800000000000002af6f19d508000000000000009d247be478000000000000037cdf9176a <|
  consChunk 288 0x80000003791d2f3e9d1cc22f800000034f0857c66da9b80a7ffffffffffffff8024a3c25 <|
  consChunk 288 0x8000000167c897e6d8e4d01580000001faadfdca1521003580000002ef683422c8b12e3b <|
  consChunk 288 0x8000000012d746e726bba33980000000a4293b61179167208000000105e441b8a87a6463 <|
  consChunk 288 0x800000002469160bd4bb802a8000000044fa0e83d95220f6800000007124135b206b76e8 <|
  consChunk 288 0x8000000003d7c49c0dd334098000000014bd68301d1fa342800000000c07780defb12d59 <|
  consChunk 288 0x800000000af595d197bf347380000000004a78742798730c800000000fcd624dd20d71f3 <|
  consChunk 288 0x8000000005c98e8f1391d5c38000000004ab5e463f061211800000000304cb84023dfc7f <|
  consChunk 288 0x80000000006a3c6efeadc164800000000617eb474d11c9d180000000008070714eb6f065 <|
  consChunk 288 0x80000000000000000b9a353a80000000005224279ff9083a8000000003a56ffadd13027b <|
  0x8000000000044c049fe5ab458000000000044b946753aaf18000000000000000010c52ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4120` pass. -/
theorem node4120_first : firstCheck 4120 node4120 = true := by
  cega

/-- The fields `13` to `24` of the node `4120` pass. -/
theorem node4120_second : fieldsCheck 13 12 4120 node4120 = true := by
  cega

/-- The stored value of the node `4121`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4121 : ℕ :=
  consChunk 288 0x7ffffffffffffd5db39def407ffffffffffffd205911fb0880000000000002cf485f4739 <|
  consChunk 288 0x7ffffffffffffe78f5e0858080000000000001cda207d6d980000000000002270a06672a <|
  consChunk 288 0x80000000000000fbb1cc17887fffffffffffff9882cbbfd58000000000000132c2a1851e <|
  consChunk 288 0x7fffffffffffffb17e151318800000000000008add51641a7fffffffffffff3e4563cc36 <|
  consChunk 288 0x80000000000000597ea5b01b80000000000000312b79500f7fffffffffffff996b27a322 <|
  consChunk 288 0x8000000000000021354a42e67fffffffffffffb291439f277ffffffffffffff94a9ff8ab <|
  consChunk 288 0x800000000000000e288593e67fffffffffffffcc42541a138000000000000034efa00eb3 <|
  consChunk 288 0x800000000000002b55b30ddb800000000000000a11edce4b800000000000003840ae5d74 <|
  consChunk 288 0x800000038515a0639693947c800000035aae87d747bb08c27ffffffffffffff7d9c50d09 <|
  consChunk 288 0x800000016bd23d5c20f301bc8000000200d4715100f4096e80000002f91c317e2a570997 <|
  consChunk 288 0x8000000012ffbd3be6c42e6c80000000a59f56afa4e6493d80000001088d95c8c17a7034 <|
  consChunk 288 0x800000002494488ee3642ca880000000456206c242d646498000000071fbd3e85378e7b6 <|
  consChunk 288 0x8000000003ec3145a9f9144e8000000014cd70b67d9a71a8800000000c11780ea6ebf683 <|
  consChunk 288 0x800000000b0c0a5d3c56884580000000004cbf166ef7f63b800000000fdb83dada3c4393 <|
  consChunk 288 0x8000000005cce605894f7f108000000004bec52fc008bcb5800000000301ac01678b7730 <|
  consChunk 288 0x80000000006cd8069c4fa91e8000000006238ebd6aa08d0080000000008462a10806dc7e <|
  consChunk 288 0x80000000000000000bc7c27b800000000053d5b06db086f08000000003ad0902d2aa2eaf <|
  0x80000000000455302143925980000000000454bf5ce177338000000000000000010f103e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4121` pass. -/
theorem node4121_first : firstCheck 4121 node4121 = true := by
  cega

/-- The fields `13` to `24` of the node `4121` pass. -/
theorem node4121_second : fieldsCheck 13 12 4121 node4121 = true := by
  cega

/-- The stored value of the node `4122`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4122 : ℕ :=
  consChunk 288 0x7ffffffffffffd5660aeb58d7ffffffffffffd1815908af080000000000002d780aab41c <|
  consChunk 288 0x7ffffffffffffe7570dd5b6880000000000001d21ecd4a64800000000000022cbca68cc9 <|
  consChunk 288 0x80000000000000fd7dc62c197fffffffffffff97b4909e80800000000000013541ab2245 <|
  consChunk 288 0x7fffffffffffffb12a859dac800000000000008b969f5fee7fffffffffffff3d190cdc46 <|
  consChunk 288 0x8000000000000059e9ca2f6d8000000000000031ea27e3f37fffffffffffff98fe27561f <|
  consChunk 288 0x80000000000000212020fba17fffffffffffffb1f5ab5bb87ffffffffffffff8dda6dd76 <|
  consChunk 288 0x800000000000000e8068e6137fffffffffffffcc08708ea8800000000000003592f85173 <|
  consChunk 288 0x800000000000002bb2b9f35d800000000000000a5046fee88000000000000038b14db86a <|
  consChunk 288 0x800000039108369a59927bd68000000366516116668d05ce7ffffffffffffff7b2a965bd <|
  consChunk 288 0x800000016fd2d19591db7c838000000206f1c4aeff5ab3f28000000302c7910d3858e106 <|
  consChunk 288 0x8000000013276178fc25cf8680000000a70ec65df818fa8e800000010b2e56c519b00e8b <|
  consChunk 288 0x8000000024bd685d9a92fe258000000045c641065d7153a48000000072ce237611a008de <|
  consChunk 288 0x800000000400c881aff86ff58000000014dc4709c1434864800000000c1abe3bfa086e3f <|
  consChunk 288 0x800000000b2225bdf66ecf8380000000004f1c97b1002286800000000fe8d67a60db0609 <|
  consChunk 288 0x8000000005d0001ce71b61d68000000004d229e7e6b7fc3f8000000002fe64f906f2a060 <|
  consChunk 288 0x80000000006f778ed16ff4bb80000000062efedb5e02aa108000000000885f1b0356caf3 <|
  consChunk 288 0x80000000000000000bf56701800000000055864472bf67fa8000000003b47c36a7eb9de7 <|
  0x8000000000045e526b302f8b8000000000045de11dd5396280000000000000000111cdba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4122` pass. -/
theorem node4122_first : firstCheck 4122 node4122 = true := by
  cega

/-- The fields `13` to `24` of the node `4122` pass. -/
theorem node4122_second : fieldsCheck 13 12 4122 node4122 = true := by
  cega

/-- The stored value of the node `4123`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4123 : ℕ :=
  consChunk 288 0x7ffffffffffffd4f24f5fa8a7ffffffffffffd0fe9003a2480000000000002dfa3c8c095 <|
  consChunk 288 0x7ffffffffffffe71fefaa37580000000000001d68768195a800000000000023259e63038 <|
  consChunk 288 0x80000000000000ff3aa98c2b7fffffffffffff96ec32144a8000000000000137aff8ca7c <|
  consChunk 288 0x7fffffffffffffb0dc673838800000000000008c46c800727fffffffffffff3bf9344e24 <|
  consChunk 288 0x800000000000005a4fdd9a398000000000000032a8496f997fffffffffffff9897cbb3fa <|
  consChunk 288 0x800000000000002108f6f3927fffffffffffffb15d5377317ffffffffffffff86fcce1be <|
  consChunk 288 0x800000000000000ed741d2e97fffffffffffffcbd08335b88000000000000036343ca146 <|
  consChunk 288 0x800000000000002c0e052af6800000000000000a8d37090d80000000000000391fde461b <|
  consChunk 288 0x800000039cf3d03ae4f944618000000371efda2cef86ce607ffffffffffffff78d0baa4d <|
  consChunk 288 0x8000000173c9c86cfd3975d3800000020d053c906ac5e419800000030c694eb4ea5114cc <|
  consChunk 288 0x80000000134e2c0a8c7482ea80000000a8774826db537238800000010dc61b65b4d1839c <|
  consChunk 288 0x8000000024e46a89d48be949800000004626a5082995454980000000739ad628abaa4117 <|
  consChunk 288 0x80000000041588ce2a939ff58000000014e9e6f3b38acdd2800000000c23478879273f23 <|
  consChunk 288 0x800000000b37e593f77116cf8000000000519104c6dd90ae800000000ff557dc2cfded87 <|
  consChunk 288 0x8000000005d2dd777b18b7058000000004e58a1f8473f0cb8000000002faf7541191f1ca <|
  consChunk 288 0x8000000000721b1d92d97dd280000000063a3a9cec2599c380000000008c65a3f3146d8e <|
  consChunk 288 0x80000000000000000c23212e80000000005735fa70fb185a8000000003bbc8afce4306d6 <|
  0x8000000000046769fab7960280000000000466f8273aeb8f800000000000000001148b5b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4123` pass. -/
theorem node4123_first : firstCheck 4123 node4123 = true := by
  cega

/-- The fields `13` to `24` of the node `4123` pass. -/
theorem node4123_second : fieldsCheck 13 12 4123 node4123 = true := by
  cega

/-- The stored value of the node `4124`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4124 : ℕ :=
  consChunk 288 0x7ffffffffffffd4800bf7ec57ffffffffffffd07d3b5788e80000000000002e7b1670db0 <|
  consChunk 288 0x7ffffffffffffe6ea05413b780000000000001dadbad25948000000000000237e18ad55b <|
  consChunk 288 0x8000000000000100e87d2b8f7fffffffffffff9629b19ca9800000000000013a0d8034e8 <|
  consChunk 288 0x7fffffffffffffb093a21dcb800000000000008cede88cd57fffffffffffff3ae5c438a3 <|
  consChunk 288 0x800000000000005ab103fc9d800000000000003365cd19387fffffffffffff9837eedd39 <|
  consChunk 288 0x8000000000000020eff5e13b7fffffffffffffb0c82eb49a7ffffffffffffff801326416 <|
  consChunk 288 0x800000000000000f2cf04f417fffffffffffffcb9a6b80398000000000000036d35a2007 <|
  consChunk 288 0x800000000000002c6794e962800000000000000ac8a0890380000000000000398c697d9d <|
  consChunk 288 0x80000003a8d74921e99afe55800000037d88e75a0bde728d7ffffffffffffff76900e77f <|
  consChunk 288 0x8000000177b6956e30b9fd6f80000002130e1cbc696efb498000000316006487fadb74b6 <|
  consChunk 288 0x8000000013741569d6c1869480000000a9d89a1b9f0de76c8000000110547a7cdfc3e9e1 <|
  consChunk 288 0x80000000250944864ded38728000000046831afe5921b50b800000007461c0a0c579b9a6 <|
  consChunk 288 0x80000000042a708aeae419a68000000014f64c95ae279a72800000000c2b11116603552f <|
  consChunk 288 0x800000000b4d4785e87f1d908000000000541c6ecc28bced80000000100105f7a57cc56f <|
  consChunk 288 0x8000000005d57ee6a04394108000000004f8e36c400b88cf8000000002f76430f64982e3 <|
  consChunk 288 0x800000000074c2d94a16605780000000064540fcf2e9a352800000000090760b48df84f2 <|
  consChunk 288 0x80000000000000000c50ef69800000000058e4f44589146d8000000003c2ed7fffc1a87d <|
  0x8000000000047075788dbe8d800000000004700321c66a5780000000000000000117491c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4124` pass. -/
theorem node4124_first : firstCheck 4124 node4124 = true := by
  cega

/-- The fields `13` to `24` of the node `4124` pass. -/
theorem node4124_second : fieldsCheck 13 12 4124 node4124 = true := by
  cega

/-- The stored value of the node `4125`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4125 : ℕ :=
  consChunk 288 0x7ffffffffffffd40f451c8067ffffffffffffcffd5ffadbf80000000000002efa937ca8e <|
  consChunk 288 0x7ffffffffffffe6b5500454680000000000001df1b765981800000000000023d535f0bf4 <|
  consChunk 288 0x8000000000000102874cce2a7fffffffffffff956d0ef2d6800000000000013c5a3bf1a0 <|
  consChunk 288 0x7fffffffffffffb0501c4891800000000000008d8c21d8cc7fffffffffffff39dea24ae9 <|
  consChunk 288 0x800000000000005b0d63a329800000000000003422a18b307fffffffffffff97de680773 <|
  consChunk 288 0x8000000000000020d548f9417fffffffffffffb0362eeabf7ffffffffffffff791f8f513 <|
  consChunk 288 0x800000000000000f8153d33e7fffffffffffffcb6607fa0b8000000000000037703db92d <|
  consChunk 288 0x800000000000002cbf692a26800000000000000b0265f6f88000000000000039f6f8f4e3 <|
  consChunk 288 0x80000003b4b1a2d86bfa12ef80000003891b9f40c2d4a1367ffffffffffffff7469e08eb <|
  consChunk 288 0x800000017b98c0b4bf13684e80000002190bc2be44bf6aa9800000031f8bef00b1b647ec <|
  consChunk 288 0x800000001399178d62f98bba80000000ab3286925dd87fc88000000112d91bddfc107e90 <|
  consChunk 288 0x80000000252befe51b88d0268000000046db9215f21f7702800000007522c154afcb0050 <|
  consChunk 288 0x80000000043f7e0dbe3d19ce80000000150176c23c592e05800000000c321978d509d855 <|
  consChunk 288 0x800000000b624a1d0d49176d800000000056beeb8c4a61de80000000100be0bd73845d91 <|
  consChunk 288 0x8000000005d7e5f9b9f9bbf180000000050c33627760a09a8000000002f3ad4a2d17fe0e <|
  consChunk 288 0x8000000000776ec81e9ed61980000000065011668c0618088000000000949004fb6ab2ba <|
  consChunk 288 0x80000000000000000c7ed01780000000005a9333c9c178578000000003c9e9ea5f7200c6 <|
  0x8000000000047973db67a7398000000000047901042cac1a8000000000000000011a06f7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4125` pass. -/
theorem node4125_first : firstCheck 4125 node4125 = true := by
  cega

/-- The fields `13` to `24` of the node `4125` pass. -/
theorem node4125_second : fieldsCheck 13 12 4125 node4125 = true := by
  cega

/-- The stored value of the node `4126`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4126 : ℕ :=
  consChunk 288 0x7ffffffffffffd39ffff8bbf7ffffffffffffcf7f03b768f80000000000002f78ae02870 <|
  consChunk 288 0x7ffffffffffffe681d1cceea80000000000001e346954e4d8000000000000242af2370d7 <|
  consChunk 288 0x8000000000000104171fc4447fffffffffffff94b64ba900800000000000013e962120c9 <|
  consChunk 288 0x7fffffffffffffb011bd44a8800000000000008e219213347fffffffffffff38e3b7b1e0 <|
  consChunk 288 0x800000000000005b652091eb8000000000000034deb44ed37fffffffffffff978b10aed8 <|
  consChunk 288 0x8000000000000020b919f6117fffffffffffffafa7480c867ffffffffffffff72241fcda <|
  consChunk 288 0x800000000000000fd44c67787fffffffffffffcb333974cb80000000000000380ad3546a <|
  consChunk 288 0x800000000000002d15801446800000000000000b3a6ad35b800000000000003a5f940805 <|
  consChunk 288 0x80000003c0822570bd06a7338000000394a7590b3668197e7ffffffffffffff725f6e442 <|
  consChunk 288 0x800000017f6ff7dd16d27b47800000021efdbb9cddd9cfe080000003290b4a97d9c990f3 <|
  consChunk 288 0x8000000013bd2f109018dbc180000000ac84edbf1c45114a800000011553c608a23e8cda <|
  consChunk 288 0x80000000254c6d430c436c3b800000004730058e3ef9d15d8000000075ddc80741b225d9 <|
  consChunk 288 0x800000000454afb74f531e2f80000000150b68c698a6b4a7800000000c3861f01991b0bf <|
  consChunk 288 0x800000000b76ed72deb02800800000000059788fdc0649f2800000001015eb5d4c5f4b43 <|
  consChunk 288 0x8000000005da155eaf4f2c4d80000000051f77af0f086ef48000000002efd533e3be40da <|
  consChunk 288 0x80000000007a1ea0873e953480000000065aac0cd325da8e800000000098b3041a4606d4 <|
  consChunk 288 0x80000000000000000cacc1a380000000005c4072603ce6858000000003d0bd91dc3ad169 <|
  0x8000000000048264b64eca6680000000000481f161774a258000000000000000011cc4e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4126` pass. -/
theorem node4126_first : firstCheck 4126 node4126 = true := by
  cega

/-- The fields `13` to `24` of the node `4126` pass. -/
theorem node4126_second : fieldsCheck 13 12 4126 node4126 = true := by
  cega

/-- The stored value of the node `4127`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4127 : ℕ :=
  consChunk 288 0x7ffffffffffffd3324362cfe7ffffffffffffcf022e1c57580000000000002ff55e9d7d8 <|
  consChunk 288 0x7ffffffffffffe64f8d8814480000000000001e75cc812368000000000000247f4822334 <|
  consChunk 288 0x800000000000010597f0fc3d7fffffffffffff94056e37a58000000000000140c116b2e2 <|
  consChunk 288 0x7fffffffffffffafd871832e800000000000008eae4f6a5b7fffffffffffff37f4f7e51d <|
  consChunk 288 0x800000000000005bb858958d800000000000003599f15f3b7fffffffffffff973dc91a59 <|
  consChunk 288 0x80000000000000209b8e708b7fffffffffffffaf1b72b63a7ffffffffffffff6b22d7272 <|
  consChunk 288 0x800000000000001025bbae9b7fffffffffffffcb01e5c7f28000000000000038a305479d <|
  consChunk 288 0x800000000000002d69d4af1f800000000000000b7094c7c3800000000000003ac63de5c2 <|
  consChunk 288 0x80000003cc4871aa0bd3ca0e80000003a02bbd121e93b3537ffffffffffffff7071d4d78 <|
  consChunk 288 0x80000001833c17349f3566328000000224e3cfb7465f90dd80000003327e2407d8fb246b <|
  consChunk 288 0x8000000013e05bcfcde7c45380000000adcfcacd0b901bfc8000000117c4658198804a26 <|
  consChunk 288 0x80000000256ac5b822080d7e8000000047807f529bba0ad4800000007692d9ad470c4df7 <|
  consChunk 288 0x80000000046a04041c64ab738000000015142b3dd6582bd5800000000c3deeb6cef7965e <|
  consChunk 288 0x800000000b8b33894028504e80000000005c4965a142309180000000101f2cd7558c55f6 <|
  consChunk 288 0x8000000005dc10ff04fef64a800000000532ae2b8b31fb998000000002ebdf63a601933f <|
  consChunk 288 0x80000000007cd1a68441b86c8000000006651215df9a863180000000009cde1f3a70bf9e <|
  consChunk 288 0x80000000000000000cdac27c80000000005dec04d9a6d7018000000003d768929a0a7704 <|
  0x8000000000048b485308d5e98000000000048ad4836c40038000000000000000011f82e6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4127` pass. -/
theorem node4127_first : firstCheck 4127 node4127 = true := by
  cega

/-- The fields `13` to `24` of the node `4127` pass. -/
theorem node4127_second : fieldsCheck 13 12 4127 node4127 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
