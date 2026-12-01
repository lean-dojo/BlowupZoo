/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0462
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3792` to `3799` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3792` to `3799`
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

* `node3792` to `node3799`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3792_first`, `_second` to `node3799_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3792`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3792 : ℕ :=
  consChunk 288 0x7ffffffffffffd6228b4a12e7ffffffffffffce1d5d48f01800000000000032f46673666 <|
  consChunk 288 0x7ffffffffffffedf3168482080000000000001741278a40680000000000001ec28a59bdb <|
  consChunk 288 0x80000000000000a34d4014d97fffffffffffffbac3e73b7780000000000000d177defb44 <|
  consChunk 288 0x7fffffffffffffd34914374a8000000000000057ef7e61d87fffffffffffff8732ded3f8 <|
  consChunk 288 0x800000000000003f6af1678480000000000000487cfffbaf7fffffffffffffbd91ce7ad5 <|
  consChunk 288 0x8000000000000013160462687fffffffffffffc24cfb22e67fffffffffffffec5c72f17b <|
  consChunk 288 0x80000000000000038ef857227fffffffffffffdbe33d785880000000000000241c297534 <|
  consChunk 288 0x80000000000000192d34fa2a7ffffffffffffffda67319d38000000000000022bcd11de6 <|
  consChunk 288 0x80000004c22af07e1dfb3dff80000004a5e44ca71699464380000000000000042e004719 <|
  consChunk 288 0x800000019f79fd485ef86e7b800000026f81db437d8d630280000003d4dae41543da2531 <|
  consChunk 288 0x8000000011e54c87c9e220ab80000000a241b26cbb352d258000000119c895885c61afe9 <|
  consChunk 288 0x8000000019fd4674e3d69b7b800000003672df9d4e824aeb8000000064a207c3dfc9dbb3 <|
  consChunk 288 0x80000000072d1ed5180006fc800000000d272c97f47aa8f88000000007c2384d3738b11a <|
  consChunk 288 0x800000000a52df7d381ac1398000000000cf84d382262b4f800000000ae2c5f3c2938610 <|
  consChunk 288 0x800000000436d3648652aa0d8000000006016d276dbce25380000000011425ba7e255258 <|
  consChunk 288 0x80000000003dc81165d9a7de80000000060e7fd6b68a7c5480000000008bf960c61ecc00 <|
  consChunk 288 0x80000000000000001debcc5c80000000001e83a7ab279d1f8000000003db6b52a5b9bd5b <|
  0x800000000008882f606ffa6580000000000887781e217ec4800000000000000001db96ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3792` pass. -/
theorem node3792_first : firstCheck 3792 node3792 = true := by
  cega

/-- The fields `13` to `24` of the node `3792` pass. -/
theorem node3792_second : fieldsCheck 13 12 3792 node3792 = true := by
  cega

/-- The stored value of the node `3793`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3793 : ℕ :=
  consChunk 288 0x7ffffffffffffd5cb15bc6e87ffffffffffffcdc477536508000000000000334766b6767 <|
  consChunk 288 0x7ffffffffffffedbc8e07fe080000000000001781f76806e80000000000001f0e1443c72 <|
  consChunk 288 0x80000000000000a5592113d27fffffffffffffb9e75d7b5c80000000000000d4141b11ca <|
  consChunk 288 0x7fffffffffffffd2b40c35e48000000000000058f4ca20fd7fffffffffffff85b1322556 <|
  consChunk 288 0x80000000000000400d413ab58000000000000048f2bd9aaa7fffffffffffffbcdf5c9729 <|
  consChunk 288 0x80000000000000131fcce14f7fffffffffffffc194c8e35f7fffffffffffffec0f802fdd <|
  consChunk 288 0x8000000000000003e94a511a7fffffffffffffdb975bc8e18000000000000024d284c97a <|
  consChunk 288 0x80000000000000196daadf3d7ffffffffffffffde3b5afe3800000000000002328cc4232 <|
  consChunk 288 0x80000004bead69609dca045c80000004a25ae3fee581fdaa80000000000000041217f1a5 <|
  consChunk 288 0x800000019ed2a854d5498ef4800000026e1dacc4991b4af780000003d2426822d2906027 <|
  consChunk 288 0x8000000011eb8a700feeb8e080000000a2605ff555887fd280000001199dd41521494f51 <|
  consChunk 288 0x800000001a1941a17f7bd6848000000036a7bcbb907f1a468000000064de99070106fa17 <|
  consChunk 288 0x80000000072808a80f4c41e0800000000d315f685ac32c0f8000000007cb6dd40ce703b3 <|
  consChunk 288 0x800000000a49761a040093558000000000d02d68b46d8049800000000ae12f8b9b02f982 <|
  consChunk 288 0x80000000042ba4333c6970368000000005fda908b96036ab8000000001121a0193c62aff <|
  consChunk 288 0x80000000003f1b1b9c8fe05d80000000060242dad7c3fcf180000000008d8ddb23afac4c <|
  consChunk 288 0x80000000000000001dd344e780000000001f57bdc63d3ce88000000003d72186bcf61957 <|
  0x800000000008809c98bdde708000000000087fe4dfe572c9800000000000000001da45de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3793` pass. -/
theorem node3793_first : firstCheck 3793 node3793 = true := by
  cega

/-- The fields `13` to `24` of the node `3793` pass. -/
theorem node3793_second : fieldsCheck 13 12 3793 node3793 = true := by
  cega

/-- The stored value of the node `3794`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3794 : ℕ :=
  consChunk 288 0x7ffffffffffffd575287a4467ffffffffffffcd6d598700b800000000000033989c3d022 <|
  consChunk 288 0x7ffffffffffffed86a4aaa54800000000000017c1ef146b180000000000001f587add54f <|
  consChunk 288 0x80000000000000a760583d207fffffffffffffb90ced50f380000000000000d6a9aec08f <|
  consChunk 288 0x7fffffffffffffd21fe432c98000000000000059f81539987fffffffffffff84329662c1 <|
  consChunk 288 0x8000000000000040ae1bc49780000000000000496573e3d37fffffffffffffbc2e32900a <|
  consChunk 288 0x80000000000000132988ba6b7fffffffffffffc0de9df97e7fffffffffffffebc4113e7e <|
  consChunk 288 0x80000000000000044437586a7fffffffffffffdb4c8a0fd4800000000000002587b09e13 <|
  consChunk 288 0x8000000000000019ad2d9c307ffffffffffffffe229ac17d800000000000002393c8c448 <|
  consChunk 288 0x80000004bb2c6c43ae466396800000049ece4c504a06500f8000000000000003f40589a1 <|
  consChunk 288 0x800000019e27e65ef1e56a6e800000026cb626b68dcd9d4080000003cfa6739e3ca636be <|
  consChunk 288 0x8000000011f187f7aa5f6e9e80000000a27cd0ff9e3a061080000001196fd09232fe651e <|
  consChunk 288 0x800000001a358d0b4eac5b068000000036dc6f3b73e86c51800000006519f8cf9df515e6 <|
  consChunk 288 0x800000000722e6f4a6b1cdfe800000000d3c15589b7369178000000007d4d71edb2a61a5 <|
  consChunk 288 0x800000000a4062024e80c3958000000000d0cb6660ecfe25800000000ae0229b2b67a800 <|
  consChunk 288 0x800000000420b6ea301c6c938000000005f9dc8af3d3cb898000000001103f4dfadd70d7 <|
  consChunk 288 0x80000000004075660efa366b8000000005f5e47b6fe03b8080000000008f2136f8c68438 <|
  consChunk 288 0x80000000000000001dba7274800000000020305ee3e437f38000000003d277bbbf4da90e <|
  0x8000000000087901986510b080000000000878496da2641e800000000000000001d8f098

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3794` pass. -/
theorem node3794_first : firstCheck 3794 node3794 = true := by
  cega

/-- The fields `13` to `24` of the node `3794` pass. -/
theorem node3794_second : fieldsCheck 13 12 3794 node3794 = true := by
  cega

/-- The stored value of the node `3795`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3795 : ℕ :=
  consChunk 288 0x7ffffffffffffd520c4ab81f7ffffffffffffcd1804a30b1800000000000033e80694aea <|
  consChunk 288 0x7ffffffffffffed515bb8dc8800000000000018010d2d5e880000000000001fa1bccf10a <|
  consChunk 288 0x80000000000000a962d81c0c7fffffffffffffb8349c685f80000000000000d93888fc45 <|
  consChunk 288 0x7fffffffffffffd18c9ebd7d800000000000005af95a7d7e7fffffffffffff82b7152669 <|
  consChunk 288 0x80000000000000414d83a7148000000000000049d52100807fffffffffffffbb7e50f592 <|
  consChunk 288 0x80000000000000133344819b7fffffffffffffc02a7a17f57fffffffffffffeb7a2dc3af <|
  consChunk 288 0x80000000000000049fae96fc7fffffffffffffdb02ba0f3a80000000000000263ba34098 <|
  consChunk 288 0x8000000000000019ebc80ce77ffffffffffffffe6311cb388000000000000023fdd15c26 <|
  consChunk 288 0x80000004b7a7be7cabfa2494800000049b3e4c9c5b5a44718000000000000003d3d1beed <|
  consChunk 288 0x800000019d79a23143b76d2b800000026b4b2bce808eeac780000003cd06d7d60c3dda38 <|
  consChunk 288 0x8000000011f742b4347b520a80000000a296f38113f992bc80000001193e7790a72bec48 <|
  consChunk 288 0x800000001a52209070d5f2c3800000003710e87cc9f285b7800000006554147eee6bb81a <|
  consChunk 288 0x80000000071db9b7474c89e5800000000d474a5c6bed89c68000000007de7193339e9c77 <|
  consChunk 288 0x800000000a37a312948770008000000000d15f1166f17486800000000adf9ccc48cca2f0 <|
  consChunk 288 0x8000000004160e13a6a846398000000005f6087b8b2e6bfe80000000010e958657b3d4f6 <|
  consChunk 288 0x800000000041d6e5a0d956268000000005e96a5f934e69f6800000000090b2fb19e1e182 <|
  consChunk 288 0x80000000000000001da154928000000000210dd29e4185f98000000003cd71201637f884 <|
  0x800000000008715e26050d6080000000000870a58df0d04d800000000000000001d79727

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3795` pass. -/
theorem node3795_first : firstCheck 3795 node3795 = true := by
  cega

/-- The fields `13` to `24` of the node `3795` pass. -/
theorem node3795_second : fieldsCheck 13 12 3795 node3795 = true := by
  cega

/-- The stored value of the node `3796`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3796 : ℕ :=
  consChunk 288 0x7ffffffffffffd4cde835f707ffffffffffffccc475f92cd80000000000003435a8986d2 <|
  consChunk 288 0x7ffffffffffffed1cb2464868000000000000183f52c864380000000000001fe9db8bc90 <|
  consChunk 288 0x80000000000000ab60adffdf7fffffffffffffb75e65ff7180000000000000dbc0b6b292 <|
  consChunk 288 0x7fffffffffffffd0fa33b9c2800000000000005bf8a63de67fffffffffffff813ea178ab <|
  consChunk 288 0x8000000000000041eb880624800000000000004a41c5903f7fffffffffffffbacfa9f179 <|
  consChunk 288 0x80000000000000133d148ee57fffffffffffffbf785443977fffffffffffffeb31e08dcb <|
  consChunk 288 0x8000000000000004fb9c970c7fffffffffffffdab9d4ced48000000000000026ee55c509 <|
  consChunk 288 0x800000000000001a298a65de7ffffffffffffffea506dd4c800000000000002466f7c084 <|
  consChunk 288 0x80000004b41f6a03aac190508000000497aaec46eae53ec38000000000000003b1888046 <|
  consChunk 288 0x800000019cc7e65d8b60e5928000000269dcc9d4156f42fd80000003ca63a326f5b19347 <|
  consChunk 288 0x8000000011fcb9f108521c4b80000000a2aec473b2b3d18a800000011909cd54a9341462 <|
  consChunk 288 0x800000001a6ef713baa1b7fb8000000037451fd606ae56be80000000658ce3aa043288a2 <|
  consChunk 288 0x80000000071880d953dd29fe800000000d52fc162ee889478000000007e83b8e104c0481 <|
  consChunk 288 0x800000000a2f3a0b941f54f48000000000d1e84beac2d86c800000000adf9d3dfb01e226 <|
  consChunk 288 0x80000000040bacc7c7b7e2208000000005f22d974d81e5b180000000010d1cc13eacf27d <|
  consChunk 288 0x8000000000433f7b5bf82c958000000005dcdaa5e6d085eb80000000009242850a73416e <|
  consChunk 288 0x80000000000000001d87ead3800000000021f06620621a7f8000000003c81146015b9760 <|
  0x80000000000869b26126180d80000000000868f960521ef0800000000000000001d63999

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3796` pass. -/
theorem node3796_first : firstCheck 3796 node3796 = true := by
  cega

/-- The fields `13` to `24` of the node `3796` pass. -/
theorem node3796_second : fieldsCheck 13 12 3796 node3796 = true := by
  cega

/-- The stored value of the node `3797`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3797 : ℕ :=
  consChunk 288 0x7ffffffffffffd47c8eb34dd7ffffffffffffcc72a873a78800000000000034818772d49 <|
  consChunk 288 0x7ffffffffffffece8a5cc9668000000000000187cc2bebf680000000000002030da81412 <|
  consChunk 288 0x80000000000000ad59fad5c27fffffffffffffb68a3db64480000000000000de425a9a3d <|
  consChunk 288 0x7fffffffffffffd0689317b4800000000000005cf611c5db7fffffffffffff7fc91db605 <|
  consChunk 288 0x800000000000004288413e67800000000000004aab63a6d47fffffffffffffba2224f763 <|
  consChunk 288 0x8000000000000013471325ab7fffffffffffffbec81d5d217fffffffffffffeaeb3711cf <|
  consChunk 288 0x800000000000000557eb853c7fffffffffffffda71bcf0ac80000000000000279fc2d333 <|
  consChunk 288 0x800000000000001a6688836c7ffffffffffffffee86308218000000000000024cf52828e <|
  consChunk 288 0x80000004b093b981018e6fcb8000000494146f3d395d2d7a80000000000000038d38a19b <|
  consChunk 288 0x800000019c12dc091b1cdb4880000002686b379235c01f3e80000003c7bd1d9ef4ff9be0 <|
  consChunk 288 0x800000001201eeb00454ab2280000000a2c44fb6696228fe8000000118d1ed41fad42a55 <|
  consChunk 288 0x800000001a8c0e9bce44c35280000000377912c301bb16ba8000000065c46835a1140372 <|
  consChunk 288 0x8000000007133c330554c8bd800000000d5f29e822662e5f8000000007f2346fecbfdd84 <|
  consChunk 288 0x800000000a27288a20835fce8000000000d2669eabc857c4800000000ae0248254fc7d8b <|
  consChunk 288 0x80000000040196a3965dc8988000000005ee4c8a6df83a2180000000010bd5437f741ed8 <|
  consChunk 288 0x800000000044aeeb61a9b5218000000005d03bdecd148aa5800000000093cf02ca02a203 <|
  consChunk 288 0x80000000000000001d6e34cd800000000022d86493dc73098000000003c25c209bf08f0d <|
  0x80000000000861feb473c55980000000000861454f6b26de800000000000000001d4d7fa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3797` pass. -/
theorem node3797_first : firstCheck 3797 node3797 = true := by
  cega

/-- The fields `13` to `24` of the node `3797` pass. -/
theorem node3797_second : fieldsCheck 13 12 3797 node3797 = true := by
  cega

/-- The stored value of the node `3798`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3798 : ℕ :=
  consChunk 288 0x7ffffffffffffd42cb2e43cc7ffffffffffffcc22961e55d800000000000034cba922cf9 <|
  consChunk 288 0x7ffffffffffffecb533224e9800000000000018b96098e7480000000000002076bddcc66 <|
  consChunk 288 0x80000000000000af4ee7c5b67fffffffffffffb5b814044880000000000000e0bda0525b <|
  consChunk 288 0x7fffffffffffffcfd7a94c67800000000000005df1bbfe007fffffffffffff7e566513c5 <|
  consChunk 288 0x800000000000004323cb8b1d800000000000004b11fd82857fffffffffffffb975a4d603 <|
  consChunk 288 0x8000000000000013515d41487fffffffffffffbe19c4083d7fffffffffffffeaa64047dd <|
  consChunk 288 0x8000000000000005b483ef467fffffffffffffda2a5272d280000000000000284fe51d1b <|
  consChunk 288 0x800000000000001aa2d7864a7fffffffffffffff2d0d52f5800000000000002536f9e04e <|
  consChunk 288 0x80000004ad052608d882f1d880000004907b44b9282be6a8800000000000000366f3121d <|
  consChunk 288 0x800000019b5ac2f6938658468000000266f6c9b0b0d5657380000003c513b8d6e52165a6 <|
  consChunk 288 0x800000001206e34a5ad4036180000000a2d7acaab9e9166380000001189704322ada4aea <|
  consChunk 288 0x800000001aa967bcbc0c9ee58000000037acc3b644007d328000000065faac2f3cf7e2b6 <|
  consChunk 288 0x80000000070deb9128246495800000000d6bd49f60fd4c8f8000000007fc5c6dae56be2e <|
  consChunk 288 0x800000000a1f70c7a8d506ef8000000000d2d958a4a749c2800000000ae1344659d76e56 <|
  consChunk 288 0x8000000003f7cf99ad6163d78000000005ea65f3a8dc0fbc80000000010abf739daba1e8 <|
  consChunk 288 0x80000000004624d78bd59b458000000005c394eb54f5f8758000000000955776b8dd5378 <|
  consChunk 288 0x80000000000000001d543220800000000023c60ed618b0f88000000003bc55f64471db3f <|
  0x8000000000085a43c2a3120d8000000000085989fdea3caa800000000000000001d37258

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3798` pass. -/
theorem node3798_first : firstCheck 3798 node3798 = true := by
  cega

/-- The fields `13` to `24` of the node `3798` pass. -/
theorem node3798_second : fieldsCheck 13 12 3798 node3798 = true := by
  cega

/-- The stored value of the node `3799`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3799 : ℕ :=
  consChunk 288 0x7ffffffffffffd3de504fd0d7ffffffffffffcbd439dc8cb8000000000000351412d5880 <|
  consChunk 288 0x7ffffffffffffec825793c3a800000000000018f52f55abc800000000000020bb89287a8 <|
  consChunk 288 0x80000000000000b13f990f1b7fffffffffffffb4e7db589f80000000000000e332ada087 <|
  consChunk 288 0x7fffffffffffffcf4764912a800000000000005eebc0d5267fffffffffffff7ce656af61 <|
  consChunk 288 0x8000000000000043be40c669800000000000004b759443037fffffffffffffb8ca0ed603 <|
  consChunk 288 0x80000000000000135c0eb8be7fffffffffffffbd6d3915e47fffffffffffffea630b24a7 <|
  consChunk 288 0x8000000000000006114dd7a47fffffffffffffd9e3770deb8000000000000028feb5d4d2 <|
  consChunk 288 0x800000000000001ade8b41687fffffffffffffff72ec08f080000000000000259e043daa <|
  consChunk 288 0x80000004a9743a8da7547bab800000048cdfec70bc81299f80000000000000033ec9cc71 <|
  consChunk 288 0x800000019a9fe48a2808230380000002657fe0e924ca302780000003c267f691680d0854 <|
  consChunk 288 0x80000000120b9ac5e585aabe80000000a2e8f84a7d92644480000001185946ef5e0e75a0 <|
  consChunk 288 0x800000001ac7046c6b9d4ba28000000037e037cd8d0ccb2680000000662fbdd971d6f596 <|
  consChunk 288 0x8000000007088ebd706ae8d1800000000d78fdcb69f70e6f800000000806b4307a4c4f55 <|
  consChunk 288 0x800000000a181531b27649ba8000000000d33fbe31200b97800000000ae2ceb7e4a8e028 <|
  consChunk 288 0x8000000003ee5ba7f5063f728000000005e67a69cd1a2200800000000109dbc63afaa5cb <|
  consChunk 288 0x800000000047a0bf6c16ae768000000005b6ecc7a4660165800000000096dac562714537 <|
  consChunk 288 0x80000000000000001d39e274800000000024b994641cc8078000000003b6034ac0788178 <|
  0x8000000000085282487549eb80000000000851c8288a0dc7800000000000000001d208be

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3799` pass. -/
theorem node3799_first : firstCheck 3799 node3799 = true := by
  cega

/-- The fields `13` to `24` of the node `3799` pass. -/
theorem node3799_second : fieldsCheck 13 12 3799 node3799 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
