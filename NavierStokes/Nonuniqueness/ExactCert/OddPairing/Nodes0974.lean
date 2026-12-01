/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0962
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7792` to `7799` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7792` to `7799`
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

* `node7792` to `node7799`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7792_first`, `_second` to `node7799_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7792`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7792 : ℕ :=
  consChunk 288 0x7fffffffffffffc3192b31457fffffffffffffba3cc2f4b2800000000000004ae41ded04 <|
  consChunk 288 0x8000000000000001dd7687d5800000000000000da855a1f3800000000000002334e192a2 <|
  consChunk 288 0x7ffffffffffffff8208e2f5d8000000000000004012455807ffffffffffffff7388dd1ae <|
  consChunk 288 0x7ffffffffffffffcf6cc94ce800000000000000267b1f7e180000000000000029ce915cd <|
  consChunk 288 0x8000000000000004c14964e17ffffffffffffffdb0ccc8aa7ffffffffffffffaaa1d9ec2 <|
  consChunk 288 0x8000000000000001dc869ee87ffffffffffffffe2d768a56800000000000000283fbc4d6 <|
  consChunk 288 0x800000000000000110767fb68000000000000000d74ae7cf7fffffffffffffffb011e806 <|
  consChunk 288 0x7ffffffffffffffdab164f768000000000000002549d48687ffffffffffffffd1741fbef <|
  consChunk 288 0x800000034e9b52fbd0f34037800000032c16c23f17c8de477ffffffffffffffd846fbb15 <|
  consChunk 288 0x80000001417fc069fe06d6a980000001d8675a002ff0066b80000002cc16bcc43cc32541 <|
  consChunk 288 0x800000000da10fab48433dca800000007bd7484054736d8b80000000da1326db9ac48e51 <|
  consChunk 288 0x80000000143c9b15e5a55580800000002902914e26b18aa5800000004b84924419776286 <|
  consChunk 288 0x8000000003b31b263466c42b800000000b23963cdbfeafe8800000000658b1f6918b4891 <|
  consChunk 288 0x8000000008a42627e1d61bcc80000000003d7a792db63e33800000000953d338e9e41ab0 <|
  consChunk 288 0x80000000043a9063edd8f8b380000000051e326d6f81a191800000000141910f49fbb732 <|
  consChunk 288 0x80000000004c82f9a2e9e79b8000000005acd546acfe251480000000008ddc8da25a2fe3 <|
  consChunk 288 0x80000000000000001f4e4c7680000000002c173009f5f76180000000031d8b881cb2b23d <|
  0x800000000006cc555a256fa3800000000006cbb9fa15d3d68000000000000000025c3919

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7792` pass. -/
theorem node7792_first : firstCheck 7792 node7792 = true := by
  cega

/-- The fields `13` to `24` of the node `7792` pass. -/
theorem node7792_second : fieldsCheck 13 12 7792 node7792 = true := by
  cega

/-- The stored value of the node `7793`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7793 : ℕ :=
  consChunk 288 0x7fffffffffffffc05e34be8e7fffffffffffffb77faa31ae800000000000004d6ed1453e <|
  consChunk 288 0x80000000000000001b5b7bbc800000000000000fcb2579998000000000000025a4ba7f7d <|
  consChunk 288 0x7ffffffffffffff8eb634cee80000000000000039a9f1adf7ffffffffffffff8707d5504 <|
  consChunk 288 0x7ffffffffffffffcd0f28b498000000000000002b5d2ae138000000000000002264579e6 <|
  consChunk 288 0x8000000000000005186f1b8b7ffffffffffffffdf92059627ffffffffffffffa5e979498 <|
  consChunk 288 0x8000000000000002144174727ffffffffffffffdcd84ead88000000000000002854c7d2b <|
  consChunk 288 0x8000000000000001136abeb480000000000000007f1ae9507fffffffffffffffe3efd53f <|
  consChunk 288 0x7ffffffffffffffdc5b7981a8000000000000002560b05f07ffffffffffffffd5d9258b4 <|
  consChunk 288 0x80000003471014c60f1e4ea880000003247ff2df587670307ffffffffffffffd791e5c3e <|
  consChunk 288 0x800000013fa2db1518f9652d80000001d510eef301abc22880000002c642ae7d3ba92fcb <|
  consChunk 288 0x800000000d9920d2fdb64a2a800000007b7c3324e073fe7c80000000d91fef83a84bd972 <|
  consChunk 288 0x80000000142e088582d478a68000000028f0afc42c7d59a4800000004b6150d66eae3663 <|
  consChunk 288 0x8000000003a887f754021f90800000000b1596d6cbdc685b800000000653666ffbc93e5c <|
  consChunk 288 0x80000000088d68ecb031e05280000000003caf3552b389bd800000000941681419fb19cc <|
  consChunk 288 0x800000000430c356a0b881e3800000000511fbd464bf68f380000000013f3fc627a16b1c <|
  consChunk 288 0x80000000004cc16987aa6b638000000005a6e03a221a83a580000000008d719b41094f6a <|
  consChunk 288 0x80000000000000001f3a1dcb80000000002ccbc04565051480000000031ff769d0b7cb23 <|
  0x800000000006c2c07d30a94c800000000006c224d953b01f8000000000000000025a6fab

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7793` pass. -/
theorem node7793_first : firstCheck 7793 node7793 = true := by
  cega

/-- The fields `13` to `24` of the node `7793` pass. -/
theorem node7793_second : fieldsCheck 13 12 7793 node7793 = true := by
  cega

/-- The stored value of the node `7794`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7794 : ℕ :=
  consChunk 288 0x7fffffffffffffbdac9c8bbc7fffffffffffffb4cd229ddf800000000000004feee94b9f <|
  consChunk 288 0x7ffffffffffffffe5aed87348000000000000011e9ff997b80000000000000280e02a107 <|
  consChunk 288 0x7ffffffffffffff9b6825f02800000000000000334054c2b7ffffffffffffff9a8567de4 <|
  consChunk 288 0x7ffffffffffffffcac288b0e800000000000000302c1bc1d8000000000000001aff587dc <|
  consChunk 288 0x80000000000000056d8a54737ffffffffffffffe4129602a7ffffffffffffffa15103e2d <|
  consChunk 288 0x80000000000000024b1eb11c7ffffffffffffffd6ede0bb180000000000000028620198a <|
  consChunk 288 0x800000000000000115fb321580000000000000002711749e8000000000000000176a18c3 <|
  consChunk 288 0x7ffffffffffffffde184919f800000000000000256affda67ffffffffffffffda4bcc792 <|
  consChunk 288 0x800000033f836025034541de800000031ce9c78c0cd533b67ffffffffffffffd6e7a8294 <|
  consChunk 288 0x800000013dc1138cd5b4b38480000001d1b58c2b276f0c5380000002c06a8e92623e34d8 <|
  consChunk 288 0x800000000d90f3098044929f800000007b1ec5e625bae1dc80000000d828a87c87c8da40 <|
  consChunk 288 0x80000000141f957ac7f2b00a8000000028dead1d3388ec1b800000004b3d1216fdb7c2de <|
  consChunk 288 0x80000000039dfd7c8ef0f2f5800000000b07c2b3ed8d564280000000064e2b231bfc0e95 <|
  consChunk 288 0x800000000876b38033a9019e80000000003be7ccd9ba195a80000000092f264c2eeef3df <|
  consChunk 288 0x800000000426d60d64f3c1f3800000000505a0f60684baf880000000013cfc427e440cb4 <|
  consChunk 288 0x80000000004cf5e3ab2e37858000000005a07f715e5b9ee180000000008cff09558554c6 <|
  consChunk 288 0x80000000000000001f25affb80000000002d7acd7bd8cb8c800000000322282d19236d7b <|
  0x800000000006b922313d2f5a800000000006b8864ab3478980000000000000000258a191

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7794` pass. -/
theorem node7794_first : firstCheck 7794 node7794 = true := by
  cega

/-- The fields `13` to `24` of the node `7794` pass. -/
theorem node7794_second : fieldsCheck 13 12 7794 node7794 = true := by
  cega

/-- The stored value of the node `7795`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7795 : ℕ :=
  consChunk 288 0x7fffffffffffffbb04f1f4f17fffffffffffffb225bb7c7c800000000000005263e12363 <|
  consChunk 288 0x7ffffffffffffffc9c95be308000000000000014046cd9a2800000000000002a703799f1 <|
  consChunk 288 0x7ffffffffffffffa81b06dac8000000000000002cd71adf07ffffffffffffffadfc8dc82 <|
  consChunk 288 0x7ffffffffffffffc887ec98280000000000000034e6418c180000000000000013a209406 <|
  consChunk 288 0x8000000000000005c07befec7ffffffffffffffe88df185a7ffffffffffffff9cda22003 <|
  consChunk 288 0x80000000000000028101e7b67ffffffffffffffd119ef7568000000000000002866de392 <|
  consChunk 288 0x80000000000000011830acfe7fffffffffffffffcf53b9f080000000000000004a754fda <|
  consChunk 288 0x7ffffffffffffffdfe73c6ef8000000000000002569336657ffffffffffffffdeca5bbc0 <|
  consChunk 288 0x8000000337f5b1e118cbcd84800000031554b26ba95bea677ffffffffffffffd648435f3 <|
  consChunk 288 0x800000013bda9c364719e9dc80000001ce557cc0036ae6d080000002ba8ecb3000f6e7cc <|
  consChunk 288 0x800000000d888775cbf976d6800000007abf0ce9175c2c1d80000000d72d70293a7accbd <|
  consChunk 288 0x800000001411429f7f8928408000000028cc8a4780277313800000004b17d9be6cbbb59c <|
  consChunk 288 0x8000000003937c68c5df8a9c800000000afa1a6df2aac7cb8000000006490010133b8b27 <|
  consChunk 288 0x800000000860096ecfe64f5380000000003b23f33cc9359380000000091d0f710c831f33 <|
  consChunk 288 0x80000000041cccaf7d9849918000000004f9239192520b0280000000013ac766ad3798f2 <|
  consChunk 288 0x80000000004d20c5fdcda08d800000000599b4cebb29be2e80000000008c852aced6c7e7 <|
  consChunk 288 0x80000000000000001f11020680000000002e242d88407fab8000000003241bc4c02ea0ab <|
  0x800000000006af7aa3b936e2800000000006aede7ba8dcef80000000000000000256cedd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7795` pass. -/
theorem node7795_first : firstCheck 7795 node7795 = true := by
  cega

/-- The fields `13` to `24` of the node `7795` pass. -/
theorem node7795_second : fieldsCheck 13 12 7795 node7795 = true := by
  cega

/-- The stored value of the node `7796`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7796 : ℕ :=
  consChunk 288 0x7fffffffffffffb8678fcdb17fffffffffffffaf89ccdf338000000000000054cd68ee90 <|
  consChunk 288 0x7ffffffffffffffae099b39880000000000000161a1dbd2f800000000000002ccb040c2c <|
  consChunk 288 0x7ffffffffffffffb4ccd0acf800000000000000266f4b11f7ffffffffffffffc16a1bef9 <|
  consChunk 288 0x7ffffffffffffffc65fa515a800000000000000398b0b54f8000000000000000c4d74f78 <|
  consChunk 288 0x800000000000000611326b557ffffffffffffffed03af8927ffffffffffffff98858591c <|
  consChunk 288 0x8000000000000002b5d73f257ffffffffffffffcb5db75ea80000000000000028630efa5 <|
  consChunk 288 0x80000000000000011a1198eb7fffffffffffffff77fdf35680000000000000007d08d66b <|
  consChunk 288 0x7ffffffffffffffe1c7fc26a800000000000000255b92e3d7ffffffffffffffe3537f93a <|
  consChunk 288 0x8000000330675f4345b2eccb800000030dc1015501fd8b3d7ffffffffffffffd5b3d7f5d <|
  consChunk 288 0x8000000139ef944bbd94de0080000001caf0f2302dd4839780000002b4afaf11de245b35 <|
  consChunk 288 0x800000000d7fde39be608b8e800000007a5d0bb22aa10eef80000000d62e569e8afe9293 <|
  consChunk 288 0x8000000014030ef0730428b08000000028ba44e0c1189fe1800000004af1a5af42a9a816 <|
  consChunk 288 0x8000000003890544d82fb74a800000000aec9d8bc8a762ce800000000643e4b3b12b3c38 <|
  consChunk 288 0x8000000008496d68809c62f080000000003a636b9209295c80000000090b24022ea1560d <|
  consChunk 288 0x800000000412aabdab7ed7428000000004ec853d8222ebae800000000138a1b9c3dd54df <|
  consChunk 288 0x80000000004d4264f60c588c80000000059281ebc2d72fef80000000008c044c1bf2ec03 <|
  consChunk 288 0x80000000000000001efc12f480000000002ec7b00ad52bd7800000000325d0038e96c8e8 <|
  0x800000000006a5c9f39e6cda800000000006a52d8b34185980000000000000000254f79d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7796` pass. -/
theorem node7796_first : firstCheck 7796 node7796 = true := by
  cega

/-- The fields `13` to `24` of the node `7796` pass. -/
theorem node7796_second : fieldsCheck 13 12 7796 node7796 = true := by
  cega

/-- The stored value of the node `7797`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7797 : ℕ :=
  consChunk 288 0x7fffffffffffffb5d490b8597fffffffffffffacf96b5b2d80000000000000572b71ad87 <|
  consChunk 288 0x7ffffffffffffff927139e5b80000000000000182af3366f800000000000002f1e498b10 <|
  consChunk 288 0x7ffffffffffffffc17d827be8000000000000002009228107ffffffffffffffd4cd2c6dd <|
  consChunk 288 0x7ffffffffffffffc4492b2958000000000000003e1b446df8000000000000000500ee2bb <|
  consChunk 288 0x80000000000000065faca65e7fffffffffffffff17394a087ffffffffffffff9452b7e8c <|
  consChunk 288 0x8000000000000002e9952a667ffffffffffffffc5b9c122580000000000000028568c63f <|
  consChunk 288 0x80000000000000011ba17ddf7fffffffffffffff21216cf98000000000000000af1f7cb6 <|
  consChunk 288 0x7ffffffffffffffe3ba83389800000000000000254234a437ffffffffffffffe7e662cbf <|
  consChunk 288 0x8000000328d88efddf923f4380000003062ed7390132c8d77ffffffffffffffd52aadb39 <|
  consChunk 288 0x800000013800047703d4e6f580000001c787ffda5749cd2780000002aecd5b372175d52f <|
  consChunk 288 0x800000000d76f6490439f7f18000000079f8bb7b4dfbf0f680000000d52b5b258ec069d2 <|
  consChunk 288 0x8000000013f4f7c5de182ce88000000028a7d7087c59da60800000004aca6d3f41748e6f <|
  consChunk 288 0x80000000037e986217c0c052800000000adf4a97b8ebb51080000000063ed81b0ae42dfd <|
  consChunk 288 0x800000000832e1238ee2a79b800000000039a61206e18db68000000008f96376ba683281 <|
  consChunk 288 0x80000000040872f800e93fa58000000004dfc758b86409bf8000000001368b718174e701 <|
  consChunk 288 0x80000000004d5afdbb6ba88c80000000058ae7fe4fc9887d80000000008b7cae7c9c5070 <|
  consChunk 288 0x80000000000000001ee6e1d280000000002f6512147c9630800000000327429166f76a39 <|
  0x8000000000069c1041cfab288000000000069b739a3dbc67800000000000000002531be0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7797` pass. -/
theorem node7797_first : firstCheck 7797 node7797 = true := by
  cega

/-- The fields `13` to `24` of the node `7797` pass. -/
theorem node7797_second : fieldsCheck 13 12 7797 node7797 = true := by
  cega

/-- The stored value of the node `7798`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7798 : ℕ :=
  consChunk 288 0x7fffffffffffffb34bd165cf7fffffffffffffaa746a5cf080000000000000597e2b0f05 <|
  consChunk 288 0x7ffffffffffffff76ff40598800000000000001a36fcda9180000000000000316a1ea055 <|
  consChunk 288 0x7ffffffffffffffce2f0b85680000000000000019a41c8957ffffffffffffffe82707342 <|
  consChunk 288 0x7ffffffffffffffc24329b7180000000000000042990501b7fffffffffffffffdba21f53 <|
  consChunk 288 0x8000000000000006abf9341a7fffffffffffffff5dd921ba7ffffffffffffff904026a79 <|
  consChunk 288 0x80000000000000031c3bf2277ffffffffffffffc02de7eef8000000000000002841920ca <|
  consChunk 288 0x80000000000000011ce1372d7ffffffffffffffecac4f29b8000000000000000e0b77ef1 <|
  consChunk 288 0x7ffffffffffffffe5bf1c58a800000000000000251d00e2c7ffffffffffffffec82aa93d <|
  consChunk 288 0x8000000321493c4076841b6e80000002fe9e2ee4ec44fc4d7ffffffffffffffd4ad3085b <|
  consChunk 288 0x80000001360be067841fde6d80000001c41a9d17247ef5de80000002a8e7c9bb09103fe7 <|
  consChunk 288 0x800000000d6dcd823964e8e48000000079920c0db5319e5280000000d4246d75620da298 <|
  consChunk 288 0x8000000013e6f933e84daba780000000289537ee29273730800000004aa221ea719bcc03 <|
  consChunk 288 0x80000000037435d8c43a0d64800000000ad21f6bad014e52800000000639d90eaef4222e <|
  consChunk 288 0x80000000081c65729ed2eb08800000000038ebe03c898b428000000008e7cc7c8428db64 <|
  consChunk 288 0x8000000003fe276f09ba15708000000004d2eb08a5413f10800000000134848c12f9568a <|
  consChunk 288 0x80000000004d6aafe102888b800000000582e7de2f18c35380000000008aee866a2fec31 <|
  consChunk 288 0x80000000000000001ed16db280000000002ffbf7930ff5c180000000032870ef76581fa8 <|
  0x800000000006924daf563fc380000000000691b0c9d4edd2800000000000000002513bb7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7798` pass. -/
theorem node7798_first : firstCheck 7798 node7798 = true := by
  cega

/-- The fields `13` to `24` of the node `7798` pass. -/
theorem node7798_second : fieldsCheck 13 12 7798 node7798 = true := by
  cega

/-- The stored value of the node `7799`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7799 : ℕ :=
  consChunk 288 0x7fffffffffffffb0cd0033137fffffffffffffa7fa6c8bbc800000000000005bc5f3b771 <|
  consChunk 288 0x7ffffffffffffff5bb0c8db2800000000000001c3e6cf3208000000000000033aec15d6f <|
  consChunk 288 0x7ffffffffffffffdae4c7552800000000000000133f25c597fffffffffffffffb7a8f7cf <|
  consChunk 288 0x7ffffffffffffffc04bb377080000000000000047075a41e7fffffffffffffff67588197 <|
  consChunk 288 0x8000000000000006f63260eb7fffffffffffffffa41bbde07ffffffffffffff8c4b6cf09 <|
  consChunk 288 0x80000000000000034dd32cb07ffffffffffffffbab9844c480000000000000028248c960 <|
  consChunk 288 0x80000000000000011dcfc81d7ffffffffffffffe74e78667800000000000000111d1c1a2 <|
  consChunk 288 0x7ffffffffffffffe7d64b19480000000000000024ebc0e5f7fffffffffffffff12855c7e <|
  consChunk 288 0x8000000319b9434cc609a2cb80000002f70ee6859a22cdb27ffffffffffffffd43be3ea4 <|
  consChunk 288 0x8000000134130d0e7395592a80000001c0a8ad7fe60a81ed80000002a2fed934628faeac <|
  consChunk 288 0x800000000d6461056dc69b21800000007928e6b510abc84c80000000d319726447648e95 <|
  consChunk 288 0x8000000013d90eae52e71e498000000028825cfe67dea786800000004a78b14d7da5cf0c <|
  consChunk 288 0x800000000369dd92f09657d1800000000ac519a1bd82da23800000000634e64bc163084d <|
  consChunk 288 0x800000000805fa88c40d111280000000003834eb245507d08000000008d65d5ed66e5019 <|
  consChunk 288 0x8000000003f3c9bb537e19288000000004c5f144d8cc9ab48000000001328cf296b7c7ed <|
  consChunk 288 0x80000000004d717ff009fb4f80000000057a822a2555d99380000000008a59fd0cfc4937 <|
  consChunk 288 0x80000000000000001ebbb5ab8000000000308bec3b5a259c800000000329588b7087fd45 <|
  0x80000000000688825e663de280000000000687e53c3384de8000000000000000024f572f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7799` pass. -/
theorem node7799_first : firstCheck 7799 node7799 = true := by
  cega

/-- The fields `13` to `24` of the node `7799` pass. -/
theorem node7799_second : fieldsCheck 13 12 7799 node7799 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
