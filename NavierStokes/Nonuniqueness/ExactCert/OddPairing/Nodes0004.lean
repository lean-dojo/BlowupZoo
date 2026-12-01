/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `32` to `39` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `32` to `39`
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

* `node0032` to `node0039`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0032_first`, `_second` to `node0039_first`, `_second`: the two tests of a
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

/-- The stored value of the node `32`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0032 : ℕ :=
  consChunk 288 0x8000000000000003f5068e9a800000000000000412344a687ffffffffffffffc47df6fe6 <|
  consChunk 288 0x8000000000000003608f4c457ffffffffffffffc87b1ed127ffffffffffffffc57674cfe <|
  consChunk 288 0x7ffffffffffffffce1a6b2f480000000000000011258418d7ffffffffffffffcd74fa1b8 <|
  consChunk 288 0x8000000000000001eb3229297ffffffffffffffd82e982fd8000000000000002fa5d463b <|
  consChunk 288 0x7ffffffffffffffdfb3fcd9f80000000000000025b6b453780000000000000024c131825 <|
  consChunk 288 0x7ffffffffffffffd580ea52680000000000000003c6487597ffffffffffffffde6cd5421 <|
  consChunk 288 0x800000000000000263fff3ee8000000000000001d3553d2d800000000000000134725f00 <|
  consChunk 288 0x7fffffffffffffff6314d0c180000000000000023d72cc607fffffffffffffff4970b93c <|
  consChunk 288 0x80000000002edb42edc4c92980000000002721d4eff4d9dd7ffffffffffffffdfd427444 <|
  consChunk 288 0x800000000022b6d154730eb680000000002684fc3002854780000000002d34c65c6b8cda <|
  consChunk 288 0x8000000000034e5c474f67b580000000001cd66f6ffd8c63800000000020eee0c3954438 <|
  consChunk 288 0x800000000011f4ee49968c8d800000000019ab0fb17aae5680000000001c235f5f5049ed <|
  consChunk 288 0x80000000001027c8e3048b4b80000000000f5349069727c980000000000aaaefed1025da <|
  consChunk 288 0x80000000000038de5169a48b80000000000cc7af3d62150a80000000000bdcc0dfe1f0a4 <|
  consChunk 288 0x800000000009cc9937e572c18000000000043973eab821488000000000148352e7178e86 <|
  consChunk 288 0x80000000000ea07df8152a018000000000019f950fa3acc38000000000109ad004fc5a98 <|
  consChunk 288 0x800000000000000001611d5580000000000bcf92b5db74cf800000000001412fb4cbf153 <|
  0x8000000000000dfdbc60a83a8000000000000e2b92717f1a8000000000000000004c4578

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `32` pass. -/
theorem node0032_first : firstCheck 32 node0032 = true := by
  cega

/-- The fields `13` to `24` of the node `32` pass. -/
theorem node0032_second : fieldsCheck 13 12 32 node0032 = true := by
  cega

/-- The stored value of the node `33`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0033 : ℕ :=
  consChunk 288 0x800000000000000431cc2bcf8000000000000004514aaef07ffffffffffffffc0dfae92a <|
  consChunk 288 0x8000000000000003923573627ffffffffffffffc53c667d47ffffffffffffffc1fddbbb4 <|
  consChunk 288 0x7ffffffffffffffcb5f8d5a680000000000000012192d0167ffffffffffffffca9d51812 <|
  consChunk 288 0x8000000000000002045c574a7ffffffffffffffd624dccd8800000000000000322d5b399 <|
  consChunk 288 0x7ffffffffffffffde35d555b80000000000000027d1135a68000000000000002687746a0 <|
  consChunk 288 0x7ffffffffffffffd3891baba80000000000000003c73ad427ffffffffffffffdcc5cebe8 <|
  consChunk 288 0x80000000000000027fa2d8d78000000000000001e5afb5ef800000000000000143c8c0e2 <|
  consChunk 288 0x7fffffffffffffff5fdcf249800000000000000254a34de87fffffffffffffff44eb5514 <|
  consChunk 288 0x800000000031abcee3ad2214800000000029812a0a5d83417ffffffffffffffde9e58332 <|
  consChunk 288 0x800000000024a7ba75083bd5800000000028bd0058215efa80000000002fdf89a52caccb <|
  consChunk 288 0x80000000000378cb1307cb8180000000001e5304550019b0800000000022b546ae1a129f <|
  consChunk 288 0x800000000012b51a49d7335880000000001ad5821eb1cd3380000000001d814a33a7d1a1 <|
  consChunk 288 0x800000000010f883f120f37180000000000fe20029ce06f280000000000b1d078042b0b8 <|
  consChunk 288 0x8000000000003a3c3dd0947280000000000d4272a76dd45680000000000c404180519772 <|
  consChunk 288 0x80000000000a00bd99643353800000000004631fc94d81e18000000000152cc4dc6fdbe4 <|
  consChunk 288 0x80000000000eef0cde38d8ca800000000001a3765299bd1180000000001118d8a6166641 <|
  consChunk 288 0x80000000000000000176bd2f80000000000bff8f074c44fc8000000000014403d1a45889 <|
  0x8000000000000e55e452d6008000000000000e85224e4cbe8000000000000000004ea3c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `33` pass. -/
theorem node0033_first : firstCheck 33 node0033 = true := by
  cega

/-- The fields `13` to `24` of the node `33` pass. -/
theorem node0033_second : fieldsCheck 13 12 33 node0033 = true := by
  cega

/-- The stored value of the node `34`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0034 : ℕ :=
  consChunk 288 0x80000000000000047017c7ac80000000000000049207c7077ffffffffffffffbd289ca45 <|
  consChunk 288 0x8000000000000003c4d322a77ffffffffffffffc1eb9e1287ffffffffffffffbe704e39f <|
  consChunk 288 0x7ffffffffffffffc89b84ada8000000000000001310826977ffffffffffffffc7b97a5e6 <|
  consChunk 288 0x80000000000000021da169517ffffffffffffffd418fd76580000000000000034bac1c28 <|
  consChunk 288 0x7ffffffffffffffdcbba583880000000000000029f37ed86800000000000000284bd9bd6 <|
  consChunk 288 0x7ffffffffffffffd19661af280000000000000003c1c100b7ffffffffffffffdb1f73d59 <|
  consChunk 288 0x80000000000000029ae4cdfa8000000000000001f760a78c8000000000000001531d4444 <|
  consChunk 288 0x7fffffffffffffff5d3ebca880000000000000026b1c85ad7fffffffffffffff41017f08 <|
  consChunk 288 0x80000000003490d531a43ef580000000002bf2974e6f945e7ffffffffffffffdd75cac6a <|
  consChunk 288 0x800000000026a216928151ff80000000002b0209b8744ec68000000000329c266e0abe67 <|
  consChunk 288 0x800000000003a36e7936a40880000000001fd2ba1a5f8108800000000024821e0467d713 <|
  consChunk 288 0x800000000013715e204f462880000000001bfd4c0aa09fcd80000000001edf4e9ac024a4 <|
  consChunk 288 0x800000000011c9ce2b0ef8648000000000106af186152e0780000000000b8cb8627856db <|
  consChunk 288 0x8000000000003be1b3aa371e80000000000db8855a80fd2880000000000c9e31846c8916 <|
  consChunk 288 0x80000000000a2da435c321e28000000000048b5752f0be33800000000015cbf3b44f5bf9 <|
  consChunk 288 0x80000000000f32437216b479800000000001a66504ec09ab8000000000118d541b3dc8b2 <|
  consChunk 288 0x8000000000000000018cf06380000000000c253543840335800000000001465296cab770 <|
  0x8000000000000eb1178a09bb8000000000000ee1bcd11c7f8000000000000000005101bd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `34` pass. -/
theorem node0034_first : firstCheck 34 node0034 = true := by
  cega

/-- The fields `13` to `24` of the node `34` pass. -/
theorem node0034_second : fieldsCheck 13 12 34 node0034 = true := by
  cega

/-- The stored value of the node `35`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0035 : ℕ :=
  consChunk 288 0x8000000000000004aff134618000000000000004d47557ca7ffffffffffffffb958195e5 <|
  consChunk 288 0x8000000000000003f86707137ffffffffffffffbe88ab02e7ffffffffffffffbacd83818 <|
  consChunk 288 0x7ffffffffffffffc5cece7d6800000000000000140b6688c7ffffffffffffffc4c9bb006 <|
  consChunk 288 0x800000000000000236f78f667ffffffffffffffd20bb857d800000000000000374d5997c <|
  consChunk 288 0x7ffffffffffffffdb4655e038000000000000002c1d468c68000000000000002a0d785ee <|
  consChunk 288 0x7ffffffffffffffcfaa0bb7980000000000000003b5945ec7ffffffffffffffd97ab4d21 <|
  consChunk 288 0x8000000000000002b5b0eaff8000000000000002085571ad800000000000000162661481 <|
  consChunk 288 0x7fffffffffffffff5b430cbb800000000000000280c71cb77fffffffffffffff3dbd1167 <|
  consChunk 288 0x8000000000378a031c08b2c580000000002e75e37092f01b7ffffffffffffffdc5be7e8f <|
  consChunk 288 0x800000000028a54325e8909e80000000002d5391b6839cba8000000000356a2a57b798d1 <|
  consChunk 288 0x800000000003ce29d6148f5080000000002154bb16e92ea2800000000026549f680e508b <|
  consChunk 288 0x80000000001428e7f66e0fbd80000000001d21651a5fa77d8000000000203c6ec8a23f6e <|
  consChunk 288 0x8000000000129b409926ab2e800000000010ed56c6d1401b80000000000bf991905a83b5 <|
  consChunk 288 0x8000000000003dbcb8a8bf1680000000000e296d98af65b180000000000cf5f0c49c4c7a <|
  consChunk 288 0x80000000000a52e6391ecb47800000000004b1f2f245e42e800000000016600a529189ff <|
  consChunk 288 0x80000000000f69b095014cfb800000000001a860011df22c800000000011f7abc3080584 <|
  consChunk 288 0x800000000000000001a3b53980000000000c40425677c29a8000000000014830d06e22c6 <|
  0x8000000000000f1301818b508000000000000f450d718b8a800000000000000000535f6e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `35` pass. -/
theorem node0035_first : firstCheck 35 node0035 = true := by
  cega

/-- The fields `13` to `24` of the node `35` pass. -/
theorem node0035_second : fieldsCheck 13 12 35 node0035 = true := by
  cega

/-- The stored value of the node `36`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0036 : ℕ :=
  consChunk 288 0x8000000000000004f15ccf1380000000000000051899ae907ffffffffffffffb56db127b <|
  consChunk 288 0x80000000000000042cecf8b77ffffffffffffffbb13a21317ffffffffffffffb715650d6 <|
  consChunk 288 0x7ffffffffffffffc2fa0e7318000000000000001509ad25e7ffffffffffffffc1ce824a1 <|
  consChunk 288 0x80000000000000025053ebab7ffffffffffffffcffde674180000000000000039e4527d1 <|
  consChunk 288 0x7ffffffffffffffd9d6e08868000000000000002e4db84f38000000000000002bcb51224 <|
  consChunk 288 0x7ffffffffffffffcdc574b7580000000000000003a2660857ffffffffffffffd7d88a5d6 <|
  consChunk 288 0x8000000000000002cff20b6b8000000000000002187afab1800000000000000171994ebd <|
  consChunk 288 0x7fffffffffffffff59f27b868000000000000002958bb16e7fffffffffffffff3b27f4e6 <|
  consChunk 288 0x80000000003a9649bf0025c98000000000310a2cdb4500af7ffffffffffffffdb5215b8d <|
  consChunk 288 0x80000000002ab02b0410477180000000002fb0885c9c7b8180000000003848732a458188 <|
  consChunk 288 0x800000000003f8d74a32d7d3800000000022d7e4a5ce56858000000000282b9fc7b64054 <|
  consChunk 288 0x800000000014dac81a25426c80000000001e4092ff0d09d3800000000021976b106935aa <|
  consChunk 288 0x8000000000136c74b48999f980000000001168577d3434f180000000000c63155fbbfa67 <|
  consChunk 288 0x8000000000003fb9f2b4e52180000000000e94b093084e1280000000000d46d47f3d0491 <|
  consChunk 288 0x80000000000a7021ba9c8125800000000004d6cc5cbccf51800000000016e8335731d6b4 <|
  consChunk 288 0x80000000000f94f20691072b800000000001a968ec78f12780000000001257512f7b00ec <|
  consChunk 288 0x800000000000000001bb09f380000000000c5083e2fb709280000000000149b68af401fd <|
  0x8000000000000f7d9aa44d878000000000000fb10c967b7480000000000000000055bcd4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `36` pass. -/
theorem node0036_first : firstCheck 36 node0036 = true := by
  cega

/-- The fields `13` to `24` of the node `36` pass. -/
theorem node0036_second : fieldsCheck 13 12 36 node0036 = true := by
  cega

/-- The stored value of the node `37`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0037 : ℕ :=
  consChunk 288 0x80000000000000053458661480000000000000055e745bd27ffffffffffffffb169577aa <|
  consChunk 288 0x8000000000000004625be97b7ffffffffffffffb78cec6a97ffffffffffffffb34838c60 <|
  consChunk 288 0x7ffffffffffffffc01e26f17800000000000000160b11fd97ffffffffffffffbec883559 <|
  consChunk 288 0x800000000000000269a9fb157ffffffffffffffcdf08b3e08000000000000003c7ea60c9 <|
  consChunk 288 0x7ffffffffffffffd86e5c412800000000000000308422ea88000000000000002d84421bf <|
  consChunk 288 0x7ffffffffffffffcbea096c88000000000000000387d6c7c7ffffffffffffffd639f7a9a <|
  consChunk 288 0x8000000000000002e992bff4800000000000000227bd3d36800000000000000180ad37f0 <|
  consChunk 288 0x7fffffffffffffff5955a18e8000000000000002a952c6317fffffffffffffff394c804e <|
  consChunk 288 0x80000000003db4a8b2ad511c800000000033aea2e3afc8dc7ffffffffffffffda59b828f <|
  consChunk 288 0x80000000002cc1bcfc26b87280000000003217e3c16a4fba80000000003b35ea6b8f27a3 <|
  consChunk 288 0x80000000000423521fa962dc8000000000245b17d191b3db80000000002a05f7fafdcf7b <|
  consChunk 288 0x800000000015861b4c28c43480000000001f59a5638a5880800000000022ef0ac4f028c2 <|
  consChunk 288 0x8000000000143d058938bda9800000000011db2d9959a96e80000000000cc8ca62321968 <|
  consChunk 288 0x80000000000041d38782703280000000000ef9d72c06fcd580000000000d90464903dce5 <|
  consChunk 288 0x80000000000a8510a98ba1ce800000000004f9bfa826198d80000000001763abc3d114dc <|
  consChunk 288 0x80000000000fb3bcff7e1845800000000001a98fee055544800000000012abc422238315 <|
  consChunk 288 0x800000000000000001d2ecd280000000000c55df4fe6bb5f8000000000014b046f4c2bba <|
  0x8000000000000ff101c125728000000000001025d90a25f58000000000000000005819f0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `37` pass. -/
theorem node0037_first : firstCheck 37 node0037 = true := by
  cega

/-- The fields `13` to `24` of the node `37` pass. -/
theorem node0037_second : fieldsCheck 13 12 37 node0037 = true := by
  cega

/-- The stored value of the node `38`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0038 : ℕ :=
  consChunk 288 0x800000000000000578d957498000000000000005a5fc2e567ffffffffffffffad4b86974 <|
  consChunk 288 0x800000000000000498a4be437ffffffffffffffb3f55ce657ffffffffffffffaf66b9f0d <|
  consChunk 288 0x7ffffffffffffffbd3c45a7d800000000000000170f33aef7ffffffffffffffbbb8c44ce <|
  consChunk 288 0x800000000000000282eb50927ffffffffffffffcbe4dc0358000000000000003f1b0db03 <|
  consChunk 288 0x7ffffffffffffffd70e0186a80000000000000032bfd8cd18000000000000002f3700e92 <|
  consChunk 288 0x7ffffffffffffffca194a47b8000000000000000365729a77ffffffffffffffd4a00a327 <|
  consChunk 288 0x8000000000000003027d608a80000000000000023607173c80000000000000018f986f1d <|
  consChunk 288 0x7fffffffffffffff597543a48000000000000002bc04d17e7fffffffffffffff3835b03b <|
  consChunk 288 0x800000000040e4960a43502b80000000003662e4ac050a337ffffffffffffffd9742fef2 <|
  consChunk 288 0x80000000002ed929de7ba71d80000000003488e9fb663c3280000000003e31e570be91ad <|
  consChunk 288 0x8000000000044d7ca6115968800000000025dd663d8b11b380000000002be2bc4d41f7da <|
  consChunk 288 0x8000000000162a265a9c960f8000000000206b9b1f272a6d8000000000244246e74b7f14 <|
  consChunk 288 0x8000000000150c90b2b8c3b5800000000012453ebf0a732280000000000d2a46fe17f297 <|
  consChunk 288 0x800000000000441b4cee6ca180000000000f58724312665680000000000dd1da35b0a29c <|
  consChunk 288 0x80000000000a919a98f94ed28000000000051aac17be335e800000000017d1d21d5c53e9 <|
  consChunk 288 0x80000000000fc5e5b64c13bb800000000001a8fc8398baa7800000000012f49818e4418a <|
  consChunk 288 0x800000000000000001eb5c1480000000000c5057db964fe98000000000014c47d0819f73 <|
  0x800000000000106b7b2075f480000000000010a1b70fc2e08000000000000000005a76c1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `38` pass. -/
theorem node0038_first : firstCheck 38 node0038 = true := by
  cega

/-- The fields `13` to `24` of the node `38` pass. -/
theorem node0038_second : fieldsCheck 13 12 38 node0038 = true := by
  cega

/-- The stored value of the node `39`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0039 : ℕ :=
  consChunk 288 0x8000000000000005becc74e58000000000000005ef1f05f57ffffffffffffffa91542d62 <|
  consChunk 288 0x8000000000000004cfb26d157ffffffffffffffb04e2f3a67ffffffffffffffab7219787 <|
  consChunk 288 0x7ffffffffffffffba55e0498800000000000000181594c4f7ffffffffffffffb8a09bd2a <|
  consChunk 288 0x80000000000000029c07baf37ffffffffffffffc9dc3c99780000000000000041b8063ce <|
  consChunk 288 0x7ffffffffffffffd5b727c98800000000000000350031fc980000000000000030e21e011 <|
  consChunk 288 0x7ffffffffffffffc854c8082800000000000000033ab12fc7ffffffffffffffd30bd6d6c <|
  consChunk 288 0x80000000000000031a9c4036800000000000000243426f5e80000000000000019e521004 <|
  consChunk 288 0x7fffffffffffffff5a5a59b88000000000000002cd8a72407fffffffffffffff37ef2398 <|
  consChunk 288 0x80000000004425be6ba6dcbc80000000003926c5f27169de7ffffffffffffffd8a2d79e8 <|
  consChunk 288 0x800000000030f5c4a2c82b1e800000000037030705df255d8000000000413beb342911eb <|
  consChunk 288 0x800000000004773e8e5476f68000000000275e03bd656b8580000000002dc12491d428d2 <|
  consChunk 288 0x800000000016c657e8c4f64b80000000002175a0707f148e80000000002590422fb9253a <|
  consChunk 288 0x800000000015dab6e158ae91800000000012a6212ec92b2180000000000d87334fefd83c <|
  consChunk 288 0x80000000000046bc7687e24c80000000000fb01d6757fb6080000000000e0b5460073140 <|
  consChunk 288 0x80000000000a95dbba9a9a92800000000005397445fc208b800000000018322d7863e622 <|
  consChunk 288 0x80000000000fcb63c9647e70800000000001a7f05b6e22fc800000000013317806c1e41e <|
  consChunk 288 0x8000000000000000020455f480000000000c4012061611218000000000014dbbdc8917ac <|
  0x80000000000010e9e198c986800000000000112181783a658000000000000000005cd348

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `39` pass. -/
theorem node0039_first : firstCheck 39 node0039 = true := by
  cega

/-- The fields `13` to `24` of the node `39` pass. -/
theorem node0039_second : fieldsCheck 13 12 39 node0039 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
