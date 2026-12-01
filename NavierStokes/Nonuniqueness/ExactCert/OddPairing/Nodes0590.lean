/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0578
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4720` to `4727` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4720` to `4727`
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

* `node4720` to `node4727`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4720_first`, `_second` to `node4727_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4720`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4720 : ℕ :=
  consChunk 288 0x7ffffffffffffadf66c86de37fffffffffffde20dfad506680000000000022bc2f5c12b4 <|
  consChunk 288 0x7ffffffffffffab4ae00b6aa800000000000068ca8ffe5977fffffffffffffec4baef8df <|
  consChunk 288 0x8000000000000288cab83d017fffffffffffff1db0c303477fffffffffffff63078c30b5 <|
  consChunk 288 0x8000000000000128443a5e6f7ffffffffffffffc19ff14c67ffffffffffffccda4e1e88b <|
  consChunk 288 0x800000000000017777bff5638000000000000066428604bf7ffffffffffffe94b7c5f4be <|
  consChunk 288 0x7fffffffffffff14ced93e497ffffffffffffecb6d249f5680000000000000ae6bcf978d <|
  consChunk 288 0x7ffffffffffffef5ab08ffd3800000000000003199c1ef3a80000000000000c5943c2cf4 <|
  consChunk 288 0x80000000000000f5e963a6617fffffffffffff9ef564490880000000000000a53cde99a7 <|
  consChunk 288 0x80000004d5041436897a3b02800000031d56c6032ce2a00f7ffffffffffffedbc453817c <|
  consChunk 288 0x80000000be2202862ff983c9800000012d1de258d9853b1680000002f34f4a77d7ad9c99 <|
  consChunk 288 0x80000000070f9aa1b6c56372800000004c4cb01fa0d5d351800000009639ce4b31eb1aaa <|
  consChunk 288 0x800000000e70c5405a81bc1080000000230b07594bb613c2800000002dee7b0b692ae687 <|
  consChunk 288 0x800000000542e4f9538af71480000000085d15f0239d8a0f80000000046e1750fb044700 <|
  consChunk 288 0x8000000005af4f5145c48bda80000000001118d1fdd855d280000000081d2ee714b3af91 <|
  consChunk 288 0x80000000022548ed14af88f3800000000325517fd379ea408000000000fdf5b7b820d788 <|
  consChunk 288 0x800000000008221a94f737098000000003034a9fa8e932ac800000000042831806b68ea2 <|
  consChunk 288 0x800000000000005ce68980ac80000000001d403a2a80f0c98000000001a0be5f67d28f71 <|
  0x80000000001124a8efd1ec288000000000113d78b5164aa4800000000000000055925578

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4720` pass. -/
theorem node4720_first : firstCheck 4720 node4720 = true := by
  cega

/-- The fields `13` to `24` of the node `4720` pass. -/
theorem node4720_second : fieldsCheck 13 12 4720 node4720 = true := by
  cega

/-- The stored value of the node `4721`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4721 : ℕ :=
  consChunk 288 0x7ffffffffffffab344b9ca307fffffffffffdd500273a447800000000000234828c95c62 <|
  consChunk 288 0x7ffffffffffffa97c3ddcbb280000000000006c927eb052f800000000000000650479dc8 <|
  consChunk 288 0x80000000000002aab572b6b37fffffffffffff0e931d7d587fffffffffffff65ee108899 <|
  consChunk 288 0x8000000000000127aef4590b7ffffffffffffff9122857077ffffffffffffcbf7ca45e50 <|
  consChunk 288 0x8000000000000181a1d40eb5800000000000006963f945037ffffffffffffe7eb0dc71ce <|
  consChunk 288 0x7fffffffffffff0adccce15b7ffffffffffffec7fb32127980000000000000aa6d1c7246 <|
  consChunk 288 0x7ffffffffffffeec7eba269a800000000000002853006f9580000000000000c6ee7a1a16 <|
  consChunk 288 0x80000000000000f5368591337fffffffffffffa5705e00fd80000000000000aef167a402 <|
  consChunk 288 0x80000004de05a0f1d0f021388000000320d5a89dfcc1c58d7ffffffffffffed16620f3dc <|
  consChunk 288 0x80000000bf21829d0df20106800000012d87385ac9efbc5780000002f52d6bb30134f9ac <|
  consChunk 288 0x8000000007165318d6aaa535800000004c5992765c6904fe8000000096b76900c4b6b67c <|
  consChunk 288 0x800000000e6d424be742dd6080000000232a8b9ff598b14b800000002e320e6d67d1f385 <|
  consChunk 288 0x800000000545f623472dc26d800000000870446a1ebacd1880000000046dc9a03e29e1e9 <|
  consChunk 288 0x8000000005b05bbdb375118a80000000001070ddd57b3d0c800000000827a96695330360 <|
  consChunk 288 0x800000000227d438314e8bc0800000000328b06fcb5958b58000000000fc66f8f8677953 <|
  consChunk 288 0x8000000000078e6acac1e7ce800000000307fdfab8a9aec18000000000423bf40c822a1c <|
  consChunk 288 0x800000000000005f34768fee80000000001eca35ff36a3af80000000019fbca905d758e1 <|
  0x80000000001139a3f161d055800000000011528d1f14bbc4800000000000000056cf628e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4721` pass. -/
theorem node4721_first : firstCheck 4721 node4721 = true := by
  cega

/-- The fields `13` to `24` of the node `4721` pass. -/
theorem node4721_second : fieldsCheck 13 12 4721 node4721 = true := by
  cega

/-- The stored value of the node `4722`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4722 : ℕ :=
  consChunk 288 0x7ffffffffffffa82df87d9007fffffffffffdc75dabe0ec380000000000023d97cfc49ce <|
  consChunk 288 0x7ffffffffffffa790629eadc8000000000000708fa5761ca80000000000000233c5d8911 <|
  consChunk 288 0x80000000000002ce756f24447ffffffffffffefe808ed92c7fffffffffffff6a2476e6cf <|
  consChunk 288 0x80000000000001267f8f4bbb7ffffffffffffff699f679f17ffffffffffffcb0bf07a1b9 <|
  consChunk 288 0x800000000000018c000026b6800000000000006ce3de4e3f7ffffffffffffe67983965e6 <|
  consChunk 288 0x7fffffffffffff00fbdba66b7ffffffffffffec4416fb19180000000000000a60fc9cef3 <|
  consChunk 288 0x7ffffffffffffee34c67edf8800000000000001e331b9c3980000000000000c86d6619bf <|
  consChunk 288 0x80000000000000f491139b307fffffffffffffac79ce5a6880000000000000b8d289be86 <|
  consChunk 288 0x80000004e730a17561333a928000000324678065af435e7c7ffffffffffffec702f58658 <|
  consChunk 288 0x80000000c025477b9779da69800000012df23db65f63461b80000002f70d0e424526481d <|
  consChunk 288 0x80000000071d68cf1adfe697800000004c66af362c5ff16f8000000097352f67cdb2a393 <|
  consChunk 288 0x800000000e69d05b35bfed6b800000002349977ef34e2d0e800000002e77111f994148ed <|
  consChunk 288 0x8000000005490f0328a93c9e800000000884144b5af3aace80000000046d92ffea703960 <|
  consChunk 288 0x8000000005b15efef2e7c0d880000000000fc996f3829863800000000831dc7a6ece6aea <|
  consChunk 288 0x80000000022aa4b018da50b880000000032c0faf5247a8f18000000000fae136ce50d73e <|
  consChunk 288 0x800000000006fd23ac08bad680000000030c948bf8738f90800000000041f78dba57ad1b <|
  consChunk 288 0x800000000000006192e514b6800000000020585187a41b5480000000019eb809230e3ff0 <|
  0x8000000000114ec3866594cf80000000001167c4b75579d58000000000000000582acad7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4722` pass. -/
theorem node4722_first : firstCheck 4722 node4722 = true := by
  cega

/-- The fields `13` to `24` of the node `4722` pass. -/
theorem node4722_second : fieldsCheck 13 12 4722 node4722 = true := by
  cega

/-- The stored value of the node `4723`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4723 : ℕ :=
  consChunk 288 0x7ffffffffffffa4e02ab63527fffffffffffdb920603707e800000000000247069da6127 <|
  consChunk 288 0x7ffffffffffffa5861500083800000000000074c435d00d080000000000000433290f643 <|
  consChunk 288 0x80000000000002f41b44b75e7ffffffffffffeed6f9bcea87fffffffffffff6fbc8f28e5 <|
  consChunk 288 0x8000000000000124ae8ffed57ffffffffffffff4bb43ef907ffffffffffffca1672cc852 <|
  consChunk 288 0x800000000000019691a37be58000000000000070c790a43e7ffffffffffffe4f6703e092 <|
  consChunk 288 0x7ffffffffffffef731632f987ffffffffffffec03a7ce8c380000000000000a15013e222 <|
  consChunk 288 0x7ffffffffffffeda18f4ac7c80000000000000133361560c80000000000000ca13745a4a <|
  consChunk 288 0x80000000000000f3fe8892ec7fffffffffffffb416a2556e80000000000000c2de721ccc <|
  consChunk 288 0x80000004f086599902b2168480000003280cb62fc4d54d337ffffffffffffebc9fdb3cf8 <|
  consChunk 288 0x80000000c12d74c9c835959a800000012e5f139cd9aa256680000002f8ee6a4cb02b22dd <|
  consChunk 288 0x800000000724e021b27e2d8e800000004c740e976d08d4618000000097b32809f33e1691 <|
  consChunk 288 0x800000000e667227e5098bb580000000236829b164a0d2b9800000002ebd8aa0b38b3771 <|
  consChunk 288 0x80000000054c304b3937295180000000089887226e05f7e680000000046d74f56666c7ae <|
  consChunk 288 0x8000000005b25afdebb4686580000000000f23a4b709e38e80000000083bc568feb72621 <|
  consChunk 288 0x80000000022dbd1523fb2d5a80000000032f6f2f530ea9988000000000f963fee8fd853a <|
  consChunk 288 0x8000000000066feb6c111a798000000003110bd71f9b8b8f800000000041b530783812ce <|
  consChunk 288 0x80000000000000640256e9d8800000000021e8c0dc9f88f580000000019db261b9ff75a1 <|
  0x8000000000116408ce54303e8000000000117d208b848ae3800000000000000059a1f724

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4723` pass. -/
theorem node4723_first : firstCheck 4723 node4723 = true := by
  cega

/-- The fields `13` to `24` of the node `4723` pass. -/
theorem node4723_second : fieldsCheck 13 12 4723 node4723 = true := by
  cega

/-- The stored value of the node `4724`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4724 : ℕ :=
  consChunk 288 0x7ffffffffffffa14775473e47fffffffffffdaa41df73e27800000000000250d303216c2 <|
  consChunk 288 0x7ffffffffffffa35c0b9ebc5800000000000079327a16eb080000000000000665721844c <|
  consChunk 288 0x800000000000031bb84c8b5b7ffffffffffffedb56654c1d7fffffffffffff76c935643c <|
  consChunk 288 0x80000000000001223418e99b7ffffffffffffff3809a8bda7ffffffffffffc916fc05e95 <|
  consChunk 288 0x80000000000001a15641ba9c8000000000000075149e88297ffffffffffffe361629f657 <|
  consChunk 288 0x7ffffffffffffeed8335426a7ffffffffffffebbe093bf85800000000000009c2a401e86 <|
  consChunk 288 0x7ffffffffffffed0e98216ae80000000000000074d0aa12180000000000000cbe333a2c1 <|
  consChunk 288 0x80000000000000f384ca84007fffffffffffffbc4ba4a22f80000000000000cd134e84ad <|
  consChunk 288 0x80000004fa0819a190c307fa800000032bc5ba1f8a928d6d7ffffffffffffeb242341570 <|
  consChunk 288 0x80000000c23a2e8850e40a95800000012ecdd9f406aa43c080000002fad1b6e6615f8fcc <|
  consChunk 288 0x80000000072cbd7f843d7006800000004c81b83087ddd6e28000000098315902c9e99110 <|
  consChunk 288 0x800000000e632a4bb289739280000000238640e9a613db77800000002f05821e59cb4481 <|
  consChunk 288 0x80000000054f5ab28a993cb98000000008ad9e40a4407ff280000000046d70efc49217ee <|
  consChunk 288 0x8000000005b351ae62b7b40880000000000e7fbdc982a81280000000084561800ed0b56b <|
  consChunk 288 0x800000000231201226ee2a94800000000332ceddeee5a1d88000000000f7eec261b674b2 <|
  consChunk 288 0x800000000005e8815ef3e7358000000003156167a3a9b450800000000041741f846e1667 <|
  consChunk 288 0x800000000000006683520d4a80000000002379a006e6a65780000000019cad938c888c14 <|
  0x8000000000117974efd2647280000000001192a1afe5418f80000000000000005b1d6164

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4724` pass. -/
theorem node4724_first : firstCheck 4724 node4724 = true := by
  cega

/-- The fields `13` to `24` of the node `4724` pass. -/
theorem node4724_second : fieldsCheck 13 12 4724 node4724 = true := by
  cega

/-- The stored value of the node `4725`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4725 : ℕ :=
  consChunk 288 0x7ffffffffffff9d603a0f13a7fffffffffffd9abb7b99dcf80000000000025b014882d0d <|
  consChunk 288 0x7ffffffffffffa110e365f2580000000000007ddcdfdc4ed800000000000008cd0a0114d <|
  consChunk 288 0x80000000000003455f20a7257ffffffffffffec82a7813d47fffffffffffff7f5edd41f9 <|
  consChunk 288 0x800000000000011f07b0898e7ffffffffffffff2f5911cff7ffffffffffffc80d289ae01 <|
  consChunk 288 0x80000000000001ac4dc598348000000000000079d0c762ac7ffffffffffffe1b9e16d65b <|
  consChunk 288 0x7ffffffffffffee3f7cbb6507ffffffffffffeb72d617e9580000000000000969abd3af6 <|
  consChunk 288 0x7ffffffffffffec7c3589c7f7ffffffffffffffa7913814980000000000000cddf4c2d85 <|
  consChunk 288 0x80000000000000f32a38facf7fffffffffffffc51d5e47c380000000000000d76f6820cb <|
  consChunk 288 0x8000000503b745c31b5bfd5d800000032f93097eaf9671887ffffffffffffea7efcffc2f <|
  consChunk 288 0x80000000c34b9ad7112c8808800000012f3eb142b81fc81180000002fcb72dce2ae9edde <|
  consChunk 288 0x800000000735057faeb081df800000004c8fb389a1b8ca1f8000000098afc953a0afe5b4 <|
  consChunk 288 0x800000000e5ffb638b8336358000000023a3dc449cbaed9c800000002f4eff0ce5cd8e42 <|
  consChunk 288 0x8000000005528ef8c7c87a6d8000000008c35ae173167c3380000000046d884eff3193a6 <|
  consChunk 288 0x8000000005b4451e402af9e380000000000ddea8892a7f8e80000000084eae381585cff4 <|
  consChunk 288 0x800000000234d0408df6e1218000000003362eaa245c74a48000000000f680d54d0cc454 <|
  consChunk 288 0x80000000000568bbf89f805a80000000031992dd3feaef6e800000000041339a610f9850 <|
  consChunk 288 0x80000000000000691660bf8a80000000002508f25c8a1e4580000000019bab827a44427c <|
  0x8000000000118f09190d58ec800000000011a8493fa8d2e580000000000000005c9cfef2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4725` pass. -/
theorem node4725_first : firstCheck 4725 node4725 = true := by
  cega

/-- The fields `13` to `24` of the node `4725` pass. -/
theorem node4725_second : fieldsCheck 13 12 4725 node4725 = true := by
  cega

/-- The stored value of the node `4726`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4726 : ℕ :=
  consChunk 288 0x7ffffffffffff9926a0cca5f7fffffffffffd8a86340f3e980000000000026595facaf56 <|
  consChunk 288 0x7ffffffffffff9ea318b8b14800000000000082c5ff52d5880000000000000b6c86dbecb <|
  consChunk 288 0x800000000000037123f5ed3c7ffffffffffffeb3e0aae2627fffffffffffff8993f5efd2 <|
  consChunk 288 0x800000000000011b2018dd737ffffffffffffff3270f38307ffffffffffffc6f881ae81a <|
  consChunk 288 0x80000000000001b778b08e96800000000000007f01fab0df7ffffffffffffdfff67f9d3b <|
  consChunk 288 0x7ffffffffffffeda966dd64f7ffffffffffffeb219e9de5880000000000000909e3a8133 <|
  consChunk 288 0x7ffffffffffffebeabd654fb7fffffffffffffecb02049c480000000000000d00a7ee926 <|
  consChunk 288 0x80000000000000f2f5b752597fffffffffffffce8ffec9cc80000000000000e1f137a8c2 <|
  consChunk 288 0x800000050d955c430809c38a80000003337532f805eb34f37ffffffffffffe9daefc694c <|
  consChunk 288 0x80000000c461e3af4ab71669800000012fb1bcebfd65bf3880000002fe9f0f7bfbad9fe5 <|
  consChunk 288 0x80000000073dbcf90b8a21fd800000004c9e08d33c4c443880000000992e82285e95643a <|
  consChunk 288 0x800000000e5ce83a1310cdad8000000023c0fbaf71bf0bf4800000002f9a09c36e303d65 <|
  consChunk 288 0x800000000555cde9fbd0a6238000000008d9be51b9d640ca80000000046dbc744af91a08 <|
  consChunk 288 0x8000000005b5378307039c8b80000000000d413939842b4d800000000857a955078f1d77 <|
  consChunk 288 0x800000000238d0304f4745948000000003398e8793e8fe9e8000000000f5197224383149 <|
  consChunk 288 0x800000000004f28567074f0780000000031d9df8b912723f800000000040f2df13236631 <|
  consChunk 288 0x800000000000006bbc11a3bb80000000002694a3a8f72e4b80000000019aae193762d5ec <|
  0x800000000011a4c6804f51b3800000000011be185d7ef56880000000000000005e20c40a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4726` pass. -/
theorem node4726_first : firstCheck 4726 node4726 = true := by
  cega

/-- The fields `13` to `24` of the node `4726` pass. -/
theorem node4726_second : fieldsCheck 13 12 4726 node4726 = true := by
  cega

/-- The stored value of the node `4727`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4727 : ℕ :=
  consChunk 288 0x7ffffffffffff949693cae9f7fffffffffffd799ab1df0ca80000000000027095ef75e77 <|
  consChunk 288 0x7ffffffffffff9c110505224800000000000087f09e080fb80000000000000e46aead8d9 <|
  consChunk 288 0x800000000000039f1cbb7eee7ffffffffffffe9e6d1331a27fffffffffffff95810fd3f2 <|
  consChunk 288 0x80000000000001167341ad017ffffffffffffff42367f5cf7ffffffffffffc5d87b50180 <|
  consChunk 288 0x80000000000001c2d82ca16b8000000000000084ae57e5297ffffffffffffde31653d4e4 <|
  consChunk 288 0x7ffffffffffffed1673ed22a7ffffffffffffeac9e7aeb75800000000000008a31b14163 <|
  consChunk 288 0x7ffffffffffffeb5a869fb4b7fffffffffffffddea77f02580000000000000d267a574fc <|
  consChunk 288 0x80000000000000f2eeb104bc7fffffffffffffd8a7504a1580000000000000ec976ead30 <|
  consChunk 288 0x8000000517a3f8ee64558ecd80000003376cd857e65865f07ffffffffffffe938689efaa <|
  consChunk 288 0x80000000c57d3831d02941d8800000013027253f1c1dc95f800000030089a6a5ba9e87a0 <|
  consChunk 288 0x800000000746e91553ae9d3b800000004cacc199f608de038000000099ad8fc7d668d0f0 <|
  consChunk 288 0x800000000e59f3f1831f7d808000000023dda029f2824754800000002fe6abf8dc3acedb <|
  consChunk 288 0x80000000055918619618e4f28000000008f0ca0d10fc2d7380000000046e0ed819492af5 <|
  consChunk 288 0x8000000005b62b42c23014ae80000000000ca84e5d38bb8880000000086050fdbd4c264a <|
  consChunk 288 0x80000000023d2270f9c6a7ea80000000033cee7191dc79b68000000000f3b7c108b2c804 <|
  consChunk 288 0x80000000000487d71555028e80000000032180a681158476800000000040b129ded1ab71 <|
  consChunk 288 0x800000000000006e74f7e05c8000000000281a8ba5b19631800000000199b74ba60c7e3d <|
  0x800000000011baae64b144d8800000000011d41034434a9380000000000000005fa8a3bc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4727` pass. -/
theorem node4727_first : firstCheck 4727 node4727 = true := by
  cega

/-- The fields `13` to `24` of the node `4727` pass. -/
theorem node4727_second : fieldsCheck 13 12 4727 node4727 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
