/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0482
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3952` to `3959` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3952` to `3959`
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

* `node3952` to `node3959`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3952_first`, `_second` to `node3959_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3952`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3952 : ℕ :=
  consChunk 288 0x7ffffffffffffecf46c4af6b7ffffffffffffeb59eec7c618000000000000141d89a2f39 <|
  consChunk 288 0x7fffffffffffff488442fdf880000000000000d53ad14faa80000000000000fb6a49707c <|
  consChunk 288 0x800000000000007bb93a10f07fffffffffffffce0510922b8000000000000092e9cdc25b <|
  consChunk 288 0x7fffffffffffffd5c20cbd2f80000000000000486b1e73147fffffffffffff9dcb1bfa7e <|
  consChunk 288 0x8000000000000030f2414f39800000000000001437476a157fffffffffffffc83dba1f8a <|
  consChunk 288 0x800000000000001638a307e07fffffffffffffd83e7aa3788000000000000001901fca0a <|
  consChunk 288 0x800000000000000324f1b06b7fffffffffffffe1bbf4c90180000000000000180f29b085 <|
  consChunk 288 0x80000000000000177fe5dd0080000000000000018db4f57f800000000000001e5c6a24ab <|
  consChunk 288 0x800000015a07c2e54684157f80000001480903eba18fc2227ffffffffffffffe58cd9d19 <|
  consChunk 288 0x800000009155037e9606169380000000c94888f7c62668c98000000126ba797ee1d37ef4 <|
  consChunk 288 0x8000000008194a12fe442adc8000000045c18a5c42179e22800000006c1f008f09b3c100 <|
  consChunk 288 0x80000000117ca420aec7e8ba800000001fc9e637c339299a8000000031e499154d90823d <|
  consChunk 288 0x80000000014669f2b44b8512800000000a957eab3c4bf513800000000608d9495c357642 <|
  consChunk 288 0x80000000052d4c5c319c387b8000000000268e010345b00a80000000082b70f4ac24f539 <|
  consChunk 288 0x800000000350005d4436f86b8000000001cfc42bdc83cc8f8000000001fda2b712e8b9c6 <|
  consChunk 288 0x80000000002e584042fb8d798000000003191cadbba0fe8f80000000002be799cddd36d9 <|
  consChunk 288 0x8000000000000000051050de800000000025bb1784d994128000000001db780d173ea5f3 <|
  0x800000000002b3381c4953d0800000000002b2dedae2b523800000000000000000978092

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3952` pass. -/
theorem node3952_first : firstCheck 3952 node3952 = true := by
  cega

/-- The fields `13` to `24` of the node `3952` pass. -/
theorem node3952_second : fieldsCheck 13 12 3952 node3952 = true := by
  cega

/-- The stored value of the node `3953`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3953 : ℕ :=
  consChunk 288 0x7ffffffffffffed6c8a532727ffffffffffffebddb56ac0c8000000000000139c6e738b1 <|
  consChunk 288 0x7fffffffffffff4ccbe2a5f080000000000000d027344d6480000000000000f551a7212a <|
  consChunk 288 0x8000000000000078fb5c1a077fffffffffffffcf258adb73800000000000008f914b9ea8 <|
  consChunk 288 0x7fffffffffffffd69eda437b8000000000000046e592327a7fffffffffffff9fe7fc7863 <|
  consChunk 288 0x800000000000002feea9c04c80000000000000139fd9f88c7fffffffffffffc96083ca2d <|
  consChunk 288 0x8000000000000015da58c8807fffffffffffffd9287617ed8000000000000001ac953719 <|
  consChunk 288 0x8000000000000002f4c56ac97fffffffffffffe259bc1e6e800000000000001767751094 <|
  consChunk 288 0x8000000000000016f00ebfdf80000000000000016c0c0ecf800000000000001da89e0949 <|
  consChunk 288 0x80000001520260909a21fe1780000001405ad53a912661c37ffffffffffffffe735db020 <|
  consChunk 288 0x800000008e386381511528c980000000c4d647f55320c70a80000001200955d475e8b209 <|
  consChunk 288 0x8000000007f0a241c5a1f1ec80000000445de1a85717eb1f8000000069e239bdb69ae6b6 <|
  consChunk 288 0x80000000112c472d2defcd84800000001f343d544f055fdd8000000030f05dcf2da94c1b <|
  consChunk 288 0x80000000013c4955ac06548f800000000a65b5f2bcf456268000000005eddaa073c287fa <|
  consChunk 288 0x800000000511cbcce48ec0b6800000000024b3ca1f8897da8000000008053ad9b4e534cb <|
  consChunk 288 0x80000000033f4b693e31c3478000000001c322a1ed98e2d38000000001f469d6fbaa6ef6 <|
  consChunk 288 0x80000000002bc66f989d28ff800000000307c6cacdaa1a008000000000293c97d254fe40 <|
  consChunk 288 0x800000000000000004ec1175800000000023c705fcaf09758000000001d06d49cad27214 <|
  0x800000000002a8a0d05d3040800000000002a848dace3e6b800000000000000000952b0b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3953` pass. -/
theorem node3953_first : firstCheck 3953 node3953 = true := by
  cega

/-- The fields `13` to `24` of the node `3953` pass. -/
theorem node3953_second : fieldsCheck 13 12 3953 node3953 = true := by
  cega

/-- The stored value of the node `3954`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3954 : ℕ :=
  consChunk 288 0x7ffffffffffffede45484df67ffffffffffffec6108a8dcd8000000000000131bcf67d3a <|
  consChunk 288 0x7fffffffffffff5113f923ea80000000000000cb148e709380000000000000ef3bd3640a <|
  consChunk 288 0x80000000000000763b30f3817fffffffffffffd046b139b4800000000000008c3744d1e5 <|
  consChunk 288 0x7fffffffffffffd77d5cc56c80000000000000455da652aa7fffffffffffffa207821387 <|
  consChunk 288 0x800000000000002ee96b288480000000000000130a1726187fffffffffffffca8584faca <|
  consChunk 288 0x80000000000000157a2e6d237fffffffffffffda129729108000000000000001c720019d <|
  consChunk 288 0x8000000000000002c5e81b557fffffffffffffe2f89d5bcc8000000000000016c0dd59da <|
  consChunk 288 0x80000000000000166023e24780000000000000014b6afee6800000000000001cf4a40926 <|
  consChunk 288 0x8000000149fdd612b81bd5ed8000000138ae8021bb36bf3e7ffffffffffffffe8d41f40e <|
  consChunk 288 0x800000008b18d9a83dec578e80000000c061a43dd0d3b5a98000000119570854f27c08cb <|
  consChunk 288 0x8000000007c7aa31b63018148000000042f7b80fa41239f68000000067a26a654df6f381 <|
  consChunk 288 0x8000000010db11d6475a906e800000001e9d129122017f1b800000002ffa01f09deb7098 <|
  consChunk 288 0x8000000001324b29ea34982b800000000a3570d04958d60a8000000005d28f1454ae9f6e <|
  consChunk 288 0x8000000004f62f2e722ecb87800000000022f0719a4186298000000007deb355974cedf4 <|
  consChunk 288 0x80000000032e82cb0af4362a8000000001b6936e0338c2538000000001eb2aaff8439624 <|
  consChunk 288 0x80000000002943ab298aaab68000000002f6620e876f9135800000000026a653e9ea1099 <|
  consChunk 288 0x800000000000000004c83032800000000021da2b759a92cd8000000001c558ea069df7b1 <|
  0x8000000000029e020eff98e18000000000029dab66779a1280000000000000000092d53d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3954` pass. -/
theorem node3954_first : firstCheck 3954 node3954 = true := by
  cega

/-- The fields `13` to `24` of the node `3954` pass. -/
theorem node3954_second : fieldsCheck 13 12 3954 node3954 = true := by
  cega

/-- The stored value of the node `3955`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3955 : ℕ :=
  consChunk 288 0x7ffffffffffffee5bbe922887ffffffffffffece3db8e31d8000000000000129bb8ec17f <|
  consChunk 288 0x7fffffffffffff555c060b7180000000000000c60371fc3480000000000000e92975f5d7 <|
  consChunk 288 0x80000000000000737910396e7fffffffffffffd1686032ad8000000000000088dc2185ee <|
  consChunk 288 0x7fffffffffffffd85d7813228000000000000043d38bb28b7fffffffffffffa429683d45 <|
  consChunk 288 0x800000000000002de2a3457e8000000000000012760a77637fffffffffffffcbac9a40ae <|
  consChunk 288 0x8000000000000015182ef81f7fffffffffffffdafcc4c4b38000000000000001dfbf5975 <|
  consChunk 288 0x8000000000000002986178887fffffffffffffe39886aa9c80000000000000161b7646ff <|
  consChunk 288 0x8000000000000015d03d009680000000000000012bd85f61800000000000001c4093df1e <|
  consChunk 288 0x8000000141facd9676bd7de0800000013104a514a12fb6e07ffffffffffffffea6751087 <|
  consChunk 288 0x8000000087f6aa2524b115c580000000bbeb0003970927188000000112a4229e49da18b5 <|
  consChunk 288 0x80000000079e64be24bb8d5280000000418f28178ba9d04380000000655fc182622373f2 <|
  consChunk 288 0x80000000108906383948e90a800000001e046c73c48bec97800000002f01947b853b5ccd <|
  consChunk 288 0x80000000012870286059eb10800000000a04af9d31026bc98000000005b6f6e4ecb0dc8f <|
  consChunk 288 0x8000000004da78883434732d800000000021439e5cd50c408000000007b7db3acb1717c1 <|
  consChunk 288 0x80000000031da7f5bca87e998000000001aa1847da4f8d568000000001e1e51a1ed99105 <|
  consChunk 288 0x800000000026d122b23565598000000002e4f117018b607f800000000024259421dfbe9f <|
  consChunk 288 0x800000000000000004a4aed480000000001ff5bb2b95734f8000000001ba3d798f9e79aa <|
  0x800000000002935bd3b645338000000000029306795fb256800000000000000000907f28

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3955` pass. -/
theorem node3955_first : firstCheck 3955 node3955 = true := by
  cega

/-- The fields `13` to `24` of the node `3955` pass. -/
theorem node3955_second : fieldsCheck 13 12 3955 node3955 = true := by
  cega

/-- The stored value of the node `3956`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3956 : ℕ :=
  consChunk 288 0x7ffffffffffffeed2bafc8417ffffffffffffed661fec18d8000000000000121c3899ef6 <|
  consChunk 288 0x7fffffffffffff59a37ae31680000000000000c0f4805b6a80000000000000e31b4740f8 <|
  consChunk 288 0x8000000000000070b55cd1077fffffffffffffd28a6ffc6e800000000000008580561e63 <|
  consChunk 288 0x7fffffffffffffd93f0b1c1c8000000000000042477b01387fffffffffffffa64d6092e5 <|
  consChunk 288 0x800000000000002cda757f5a8000000000000011e3bfcd417fffffffffffffccd5998dd7 <|
  consChunk 288 0x8000000000000014b4694c287fffffffffffffdbe6e264ac8000000000000001f6748523 <|
  consChunk 288 0x80000000000000026c37a4047fffffffffffffe4396277cf800000000000001577540bbc <|
  consChunk 288 0x800000000000001540732b1480000000000000010d593a95800000000000001b8c879d3e <|
  consChunk 288 0x8000000139fa0ffbb606237580000001295e008b75156c767ffffffffffffffebef2d5f3 <|
  consChunk 288 0x8000000084d22b3cfe13b00e80000000b772d39e7ec4a84f800000010bf1532d3bf8c1c9 <|
  consChunk 288 0x800000000774d61a9a4c06f5800000004024574f4bb9373c80000000631a7d3ace1f055c <|
  consChunk 288 0x8000000010362a12be4a5bb3800000001d6a57c012a4535e800000002e072d4f5ffb7aa1 <|
  consChunk 288 0x80000000011eb90394c8aec28000000009d374febc7a007f80000000059b13a832f56aa7 <|
  consChunk 288 0x8000000004beaa8dd292de3880000000001facfd70822b3e800000000790b4f5dea2071b <|
  consChunk 288 0x80000000030cbcdfe63079ac80000000019db2e02bba39b38000000001d89961b9333e14 <|
  consChunk 288 0x8000000000246fe3b6869ce68000000002d376c8bdcce075800000000021baff8a852436 <|
  consChunk 288 0x800000000000000004818f1d80000000001e1acbd1a5f4938000000001af1d970d261905 <|
  0x80000000000288af4685fa9d800000000002885b3b86d4498000000000000000008e28cd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3956` pass. -/
theorem node3956_first : firstCheck 3956 node3956 = true := by
  cega

/-- The fields `13` to `24` of the node `3956` pass. -/
theorem node3956_second : fieldsCheck 13 12 3956 node3956 = true := by
  cega

/-- The stored value of the node `3957`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3957 : ℕ :=
  consChunk 288 0x7ffffffffffffef493b768c97ffffffffffffede7c6c08938000000000000119d5cd411b <|
  consChunk 288 0x7fffffffffffff5de9bf2c6c80000000000000bbe86599fe80000000000000dd120b313f <|
  consChunk 288 0x800000000000006df081f32a7fffffffffffffd3acb5a6a98000000000000082245fdd24 <|
  consChunk 288 0x7fffffffffffffda21f117278000000000000040b9b2d7947fffffffffffffa873155518 <|
  consChunk 288 0x800000000000002bd109891e80000000000000115343113c7fffffffffffffce0053c617 <|
  consChunk 288 0x80000000000000144eef5bfd7fffffffffffffdcd0d10f9c80000000000000020b429917 <|
  consChunk 288 0x8000000000000002416f57987fffffffffffffe4db1869098000000000000014d48aeb7d <|
  consChunk 288 0x8000000000000014b0e0221c8000000000000000eff146a3800000000000001ad89ad97e <|
  consChunk 288 0x8000000131fc7f2490ea451a8000000121bb65cdc4877e6a7ffffffffffffffed6b80b93 <|
  consChunk 288 0x8000000081abc1c2f0a82d5080000000b2f9a94943a76b6c80000001053f5fe441af8d4b <|
  consChunk 288 0x80000000074b038fa0886cf8800000003eb77426e8f9007c8000000060d2e7e67bcd9d88 <|
  consChunk 288 0x800000000fe2861865ad0efc800000001ccee64463b0db55800000002d0aeb6fadfb780b <|
  consChunk 288 0x8000000001152667fd7a85918000000009a1c579409ded7380000000057ee8091a0f898a <|
  consChunk 288 0x8000000004a2c87f8baf0f1b80000000001e2c403275ade48000000007694442fc57bd83 <|
  consChunk 288 0x8000000002fbc3ead093db9f80000000019164e18a02af098000000001cf4832cf24c214 <|
  consChunk 288 0x80000000002220e3c937d7c78000000002c1f63d02e4c9d480000000001f6726bea91469 <|
  consChunk 288 0x8000000000000000045ed2cb80000000001c4a60889f37078000000001a3fbeb4a1bf536 <|
  0x8000000000027dfe7d76825a8000000000027dabc30040b08000000000000000008bd22a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3957` pass. -/
theorem node3957_first : firstCheck 3957 node3957 = true := by
  cega

/-- The fields `13` to `24` of the node `3957` pass. -/
theorem node3957_second : fieldsCheck 13 12 3957 node3957 = true := by
  cega

/-- The stored value of the node `3958`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3958 : ℕ :=
  consChunk 288 0x7ffffffffffffefbf316682a7ffffffffffffee68c0bf5548000000000000111f3441c95 <|
  consChunk 288 0x7fffffffffffff622e35f35d80000000000000b6dfd236e880000000000000d70e8a3866 <|
  consChunk 288 0x800000000000006b2aeefdfb7fffffffffffffd4cf04bbf2800000000000007ec8c032d3 <|
  consChunk 288 0x7fffffffffffffdb06033044800000000000003f2a74fa9c7fffffffffffffaa9a2cef02 <|
  consChunk 288 0x800000000000002ac68964d18000000000000010c49fd7227fffffffffffffcf2c97047f <|
  consChunk 288 0x8000000000000013e7d4edc87fffffffffffffddba70b97380000000000000021e2df4b0 <|
  consChunk 288 0x8000000000000002180c419e7fffffffffffffe57d8ebbbe8000000000000014332ec492 <|
  consChunk 288 0x8000000000000014219d8c848000000000000000d3a351c6800000000000001a24e997df <|
  consChunk 288 0x800000012a030c624284dfca800000011a1db6302ff46d677ffffffffffffffeedc2167a <|
  consChunk 288 0x800000007e83db55fa83a88980000000ae80161e2b3927c180000000fe8f1cf562a5e018 <|
  consChunk 288 0x800000000720f30c1cd0a2a2800000003d48b263ec7a0e92800000005e895336110f5fd5 <|
  consChunk 288 0x800000000f8e24bdc71aaa7f800000001c322cd2c8a60a8b800000002c0cf228314ffb27 <|
  consChunk 288 0x80000000010bb8fc1ead98d380000000096fa6abb1a255258000000005627755d830c9bf <|
  consChunk 288 0x800000000486d5f0cff64c6780000000001cc114cafa644c8000000007418da3782e213b <|
  consChunk 288 0x8000000002eabfadd14895118000000001852ff17e71eda08000000001c5f269fc4d5e49 <|
  consChunk 288 0x80000000001fe508d90739748000000002b072a2d1af083f80000000001d2a8a99108ff4 <|
  consChunk 288 0x8000000000000000043c7ba180000000001a8570eecb4441800000000198db1b899aad9a <|
  0x800000000002734c039e8d2180000000000272fa9abc96e1800000000000000000897b42

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3958` pass. -/
theorem node3958_first : firstCheck 3958 node3958 = true := by
  cega

/-- The fields `13` to `24` of the node `3958` pass. -/
theorem node3958_second : fieldsCheck 13 12 3958 node3958 = true := by
  cega

/-- The stored value of the node `3959`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3959 : ℕ :=
  consChunk 288 0x7fffffffffffff0348e6c1107ffffffffffffeee8fede118800000000000010a1cd48254 <|
  consChunk 288 0x7fffffffffffff6670439fbf80000000000000b1db74b96e80000000000000d1118a1a6c <|
  consChunk 288 0x8000000000000068651303237fffffffffffffd5f130fb6d800000000000007b6df7cdcc <|
  consChunk 288 0x7fffffffffffffdbeb1a592a800000000000003d9a0368427fffffffffffffacc24dbd03 <|
  consChunk 288 0x8000000000000029bb1f414d800000000000001037e1085b7fffffffffffffd05a311041 <|
  consChunk 288 0x80000000000000137f2e3cd47fffffffffffffdea3a1b26280000000000000022f3ba495 <|
  consChunk 288 0x8000000000000001f01179337fffffffffffffe620abbc2180000000000000139352a954 <|
  consChunk 288 0x800000000000001392c435738000000000000000b871c4c58000000000000019718f31c5 <|
  consChunk 288 0x80000001220ead6ad1236edf800000011285d6f92ea7c9d07fffffffffffffff040e8f88 <|
  consChunk 288 0x800000007b5ae7d4520db5a580000000aa06b216445d3c8980000000f7e16277a8cd9ebd <|
  consChunk 288 0x8000000006f6aaa75dff5457800000003bd8471a1a92049e800000005c3e12b0dfa5bd0a <|
  consChunk 288 0x800000000f3910d823026637800000001b9440ed4cf98f0c800000002b0d65ca0b8950ec <|
  consChunk 288 0x80000000010271606b4dbc5e80000000093d1e67e456035e800000000545c4fb725ae4e0 <|
  consChunk 288 0x80000000046ad68442d7ccbf80000000001b6b1b6f7e4be980000000071995b8765a4fd2 <|
  consChunk 288 0x8000000002d9b2b43e0b3c7b80000000017915b199226e438000000001bc98d807a0fac7 <|
  consChunk 288 0x80000000001dbd2dddc223e380000000029eef1a7e068dc680000000001b059feb6929b5 <|
  consChunk 288 0x8000000000000000041a8b62800000000018ccee73c56f1a80000000018dbdba4437d00f <|
  0x800000000002689a618e41d2800000000002684a4b5a854a800000000000000000872413

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3959` pass. -/
theorem node3959_first : firstCheck 3959 node3959 = true := by
  cega

/-- The fields `13` to `24` of the node `3959` pass. -/
theorem node3959_second : fieldsCheck 13 12 3959 node3959 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
