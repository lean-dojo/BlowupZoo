/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0132
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1152` to `1159` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1152` to `1159`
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

* `node1152` to `node1159`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1152_first`, `_second` to `node1159_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1152`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1152 : ℕ :=
  consChunk 288 0x800000000000006828e1fdd080000000000001c928e3f5187ffffffffffffe2f0c56ddb6 <|
  consChunk 288 0x800000000000003bbb72c8f77fffffffffffff91d81777417fffffffffffff86d5249daf <|
  consChunk 288 0x7fffffffffffffdef3fb37be800000000000001aecc1f3327fffffffffffffb9c360da15 <|
  consChunk 288 0x80000000000000164615f1567ffffffffffffff79eb6880b800000000000003244f4e50a <|
  consChunk 288 0x7ffffffffffffffdb5fb79bc7fffffffffffffef2fc8e743800000000000001f02f8ac87 <|
  consChunk 288 0x7ffffffffffffff3dfe7c8328000000000000019362518f97ffffffffffffffe868c5bc3 <|
  consChunk 288 0x8000000000000002eac70feb7fffffffffffffffceed5f757ffffffffffffff4dfcd02db <|
  consChunk 288 0x7ffffffffffffffeb98fb5af7ffffffffffffffcbe98b1ac7fffffffffffffecd397b970 <|
  consChunk 288 0x80000000000083d64e271527800000000000e82ef36664b5800000000000000394105d07 <|
  consChunk 288 0x8000000000001fa4f6a974b880000000000025388696c2d480000000000034b6bc180035 <|
  consChunk 288 0x8000000000002281ea97a2498000000000002a12b3f2ae458000000000001ce4283022b3 <|
  consChunk 288 0x8000000000001fae87553ba38000000000001789bd4608ff8000000000000e3dd46cb886 <|
  consChunk 288 0x8000000000000074f07b7700800000000000216cb9940e1480000000000004359ef7e900 <|
  consChunk 288 0x8000000000000a9458f66c398000000000000111ac8017448000000000002ace71d8bf99 <|
  consChunk 288 0x8000000000001f435112df1b800000000000010f6329704c80000000000010dbfcee8f83 <|
  consChunk 288 0x800000000000009d15c3d70d8000000000000f440e7d19b780000000000006339fe0ed6d <|
  consChunk 288 0x8000000000000031fa9c07d880000000000006d477278eeb8000000000000c14a963cca6 <|
  0x8000000000000561bb6e5c6880000000000026fa54f98bae80000000000000003f940881

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1152` pass. -/
theorem node1152_first : firstCheck 1152 node1152 = true := by
  cega

/-- The fields `13` to `24` of the node `1152` pass. -/
theorem node1152_second : fieldsCheck 13 12 1152 node1152 = true := by
  cega

/-- The stored value of the node `1153`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1153 : ℕ :=
  consChunk 288 0x80000000000000659f13128480000000000001bf965a6f7b7ffffffffffffe39d26d83b7 <|
  consChunk 288 0x800000000000003a9ebfe3ff7fffffffffffff9472946b5c7fffffffffffff89413a319a <|
  consChunk 288 0x7fffffffffffffdf88ee7025800000000000001a7ab949c27fffffffffffffbb802113e5 <|
  consChunk 288 0x8000000000000015bf54b6317ffffffffffffff79c91fc4f800000000000003103b228a2 <|
  consChunk 288 0x7ffffffffffffffd93930f897fffffffffffffef92fac629800000000000001e2e9abbfe <|
  consChunk 288 0x7ffffffffffffff43c0f39f9800000000000001892aa05b57ffffffffffffffe90e796a9 <|
  consChunk 288 0x8000000000000002ce7e48d87ffffffffffffffff2e3b2677ffffffffffffff522801751 <|
  consChunk 288 0x7ffffffffffffffeab5fb9ca7ffffffffffffffcd15b0b9f7fffffffffffffed56954a5b <|
  consChunk 288 0x8000000000007d3cca56e81c800000000000dc2f7d5f68de80000000000000037588375e <|
  consChunk 288 0x8000000000001e1620054697800000000000236a60ffadc68000000000003210cdcd3d49 <|
  consChunk 288 0x80000000000020fa8947f2b8800000000000281c1ed0331a8000000000001b86e1e278a9 <|
  consChunk 288 0x8000000000001e3be0ddc903800000000000166e61c3bfd78000000000000d90c719502a <|
  consChunk 288 0x800000000000006f97893c5d8000000000001fe8a819eac180000000000003e96fa3bc27 <|
  consChunk 288 0x8000000000000a23bba0ae1f80000000000000fff6e3683a80000000000028f9d25d1c1c <|
  consChunk 288 0x8000000000001df0460bf5208000000000000103d463d7bc8000000000001011ba57fc8e <|
  consChunk 288 0x80000000000000922e5796378000000000000e9f0c72281580000000000005f74b87a4a6 <|
  consChunk 288 0x8000000000000030e216496080000000000006816b8045c88000000000000b9147ea03c2 <|
  0x80000000000005419f4b82008000000000002673124d548280000000000000003eccea0b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1153` pass. -/
theorem node1153_first : firstCheck 1153 node1153 = true := by
  cega

/-- The fields `13` to `24` of the node `1153` pass. -/
theorem node1153_second : fieldsCheck 13 12 1153 node1153 = true := by
  cega

/-- The stored value of the node `1154`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1154 : ℕ :=
  consChunk 288 0x800000000000006323fd25fe80000000000001b63eca358a7ffffffffffffe4454ea410a <|
  consChunk 288 0x800000000000003987a3fcf97fffffffffffff96fdbd01067fffffffffffff8b9f9d706c <|
  consChunk 288 0x7fffffffffffffe01b66da64800000000000001a0b346b4a7fffffffffffffbd32f0637c <|
  consChunk 288 0x80000000000000153b19689f7ffffffffffffff79b267d76800000000000002fc970a546 <|
  consChunk 288 0x7ffffffffffffffd725f65247fffffffffffffeff3c499d9800000000000001d5edb68a0 <|
  consChunk 288 0x7ffffffffffffff4964746718000000000000017f2a238ba7ffffffffffffffe9b98ded7 <|
  consChunk 288 0x8000000000000002b25493e4800000000000000015c8d6eb7ffffffffffffff563900761 <|
  consChunk 288 0x7ffffffffffffffe9d7874457ffffffffffffffce39e84787fffffffffffffedd6bdc323 <|
  consChunk 288 0x80000000000076d7cec65bef800000000000d0acfbc897b8800000000000000357d8dd5b <|
  consChunk 288 0x8000000000001c98ad1f041080000000000021a8ab39ae858000000000002f88a1290534 <|
  consChunk 288 0x8000000000001f7f0a6bfe35800000000000263915a185208000000000001a32aac04bee <|
  consChunk 288 0x8000000000001cd2b050cb71800000000000155e1a1f628f8000000000000ce7f14b8ee6 <|
  consChunk 288 0x800000000000006a65d5ebbc8000000000001e72b3f3edeb80000000000003a198b43425 <|
  consChunk 288 0x80000000000009b62d1f2af480000000000000ef3479f2ed8000000000002730ebd09b84 <|
  consChunk 288 0x8000000000001ca6165697d680000000000000f89f50659c8000000000000f4f47f9040f <|
  consChunk 288 0x8000000000000087ef0523868000000000000dfed50a633180000000000005bc4cffcb05 <|
  consChunk 288 0x800000000000002fd08fd818800000000000063182ead5ae8000000000000b1174583cba <|
  0x8000000000000521dbd06f2880000000000025ee1afdf2b180000000000000003e08f178

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1154` pass. -/
theorem node1154_first : firstCheck 1154 node1154 = true := by
  cega

/-- The fields `13` to `24` of the node `1154` pass. -/
theorem node1154_second : fieldsCheck 13 12 1154 node1154 = true := by
  cega

/-- The stored value of the node `1155`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1155 : ℕ :=
  consChunk 288 0x8000000000000060b6d5310a80000000000001ad200a9faf7ffffffffffffe4e960103d4 <|
  consChunk 288 0x8000000000000038759fb6a97fffffffffffff997a53bf407fffffffffffff8df11753fe <|
  consChunk 288 0x7fffffffffffffe0abbda60880000000000000199e02fe217fffffffffffffbedc5cabfb <|
  consChunk 288 0x8000000000000014b93c6d1a7ffffffffffffff79aa81ccf800000000000002e95c4a2eb <|
  consChunk 288 0x7ffffffffffffffd5282d6767ffffffffffffff052343011800000000000001c9370ddea <|
  consChunk 288 0x7ffffffffffffff4eeb842dc800000000000001755e6adfb7ffffffffffffffea6a8c3f7 <|
  consChunk 288 0x8000000000000002963f74588000000000000000378662f87ffffffffffffff5a306968d <|
  consChunk 288 0x7ffffffffffffffe8fe244317ffffffffffffffcf55658ab7fffffffffffffee542ebfa3 <|
  consChunk 288 0x80000000000070a6503129ee800000000000c5a4bd4282b680000000000000033b097d49 <|
  consChunk 288 0x8000000000001b2c47ae43508000000000001ff306fbf4ba8000000000002d1d9679b94e <|
  consChunk 288 0x8000000000001e0f1dc01fc5800000000000246946b9344a80000000000018e72934d06f <|
  consChunk 288 0x8000000000001b72bb0a20868000000000001458c83baa288000000000000c431ca3769f <|
  consChunk 288 0x800000000000006559c758d88000000000001d0a9bfb3e19800000000000035df3cf57c5 <|
  consChunk 288 0x800000000000094bafba9f6480000000000000df5d81d77c80000000000025737ea92ab1 <|
  consChunk 288 0x8000000000001b649121394a80000000000000edc1dbf3d68000000000000e94783c7af6 <|
  consChunk 288 0x800000000000007e4b74c1e08000000000000d635b7a915d8000000000000582ae2eaae1 <|
  consChunk 288 0x800000000000002ec5d621fe80000000000005e49a5512c58000000000000a9524bc8041 <|
  0x8000000000000502384b9d27800000000000256ba5c9015080000000000000003d480ef8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1155` pass. -/
theorem node1155_first : firstCheck 1155 node1155 = true := by
  cega

/-- The fields `13` to `24` of the node `1155` pass. -/
theorem node1155_second : fieldsCheck 13 12 1155 node1155 = true := by
  cega

/-- The stored value of the node `1156`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1156 : ℕ :=
  consChunk 288 0x800000000000005e574f957080000000000001a438795e867ffffffffffffe58975e5d7e <|
  consChunk 288 0x80000000000000376894eefe7fffffffffffff9be8b07b327fffffffffffff903601de76 <|
  consChunk 288 0x7fffffffffffffe139fa54248000000000000019331325e27fffffffffffffc07c9bdd5b <|
  consChunk 288 0x800000000000001439ba46f37ffffffffffffff79b108c5e800000000000002d688a106c <|
  consChunk 288 0x7ffffffffffffffd33f6140a7ffffffffffffff0ae58f30e800000000000001bcc42ee65 <|
  consChunk 288 0x7ffffffffffffff5456a43bb8000000000000016bc688ede7ffffffffffffffeb20c8313 <|
  consChunk 288 0x80000000000000027a45c68980000000000000005821879d7ffffffffffffff5e0ef07d5 <|
  consChunk 288 0x7ffffffffffffffe829f486a7ffffffffffffffd068700447fffffffffffffeecef4d3b9 <|
  consChunk 288 0x8000000000006aa95e805ebf800000000000bb11e9d3bfb080000000000000031f1403cb <|
  consChunk 288 0x80000000000019cfea19ad208000000000001e4a0ee105878000000000002acdfe4bb323 <|
  consChunk 288 0x8000000000001caaa6d26dab80000000000022abbbfd080680000000000017a4be3f05fe <|
  consChunk 288 0x8000000000001a1c3942a180800000000000135de142fa5f8000000000000ba283159dbe <|
  consChunk 288 0x800000000000006072103d0d8000000000001bafd40818ee800000000000031e4b8092aa <|
  consChunk 288 0x80000000000008e42e7e014180000000000000d066b19a5c80000000000023c1a5c270b5 <|
  consChunk 288 0x8000000000001a2bb947a28580000000000000e33a5e767c8000000000000de1022f9e93 <|
  consChunk 288 0x80000000000000753a888dcf8000000000000ccc8388fbbe800000000000054a6e85f343 <|
  consChunk 288 0x800000000000002dc1b82f11800000000000059a99fb2f758000000000000a1c5810dbb6 <|
  0x80000000000004e357570e9980000000000024eb5ac4b66d80000000000000003c8a331c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1156` pass. -/
theorem node1156_first : firstCheck 1156 node1156 = true := by
  cega

/-- The fields `13` to `24` of the node `1156` pass. -/
theorem node1156_second : fieldsCheck 13 12 1156 node1156 = true := by
  cega

/-- The stored value of the node `1157`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1157 : ℕ :=
  consChunk 288 0x800000000000005c0596cb5f800000000000019b86f4d6ee7ffffffffffffe625a325862 <|
  consChunk 288 0x800000000000003660c081c47fffffffffffff9e48c76ea67fffffffffffff926e4e23da <|
  consChunk 288 0x7fffffffffffffe1c5d897ce8000000000000018ca704acf7fffffffffffffc213917f5e <|
  consChunk 288 0x8000000000000013bcb0bbe27ffffffffffffff79c232b99800000000000002c41e05180 <|
  consChunk 288 0x7ffffffffffffffd168ab3327ffffffffffffff10843d1fe800000000000001b09681acb <|
  consChunk 288 0x7ffffffffffffff59a4772c28000000000000016262f6d227ffffffffffffffebda7b1a1 <|
  consChunk 288 0x80000000000000025e7e3bc4800000000000000077b9be637ffffffffffffff61d56187e <|
  consChunk 288 0x7ffffffffffffffe75ab71407ffffffffffffffd1744dd687fffffffffffffef470ce9a1 <|
  consChunk 288 0x80000000000064e369bd1169800000000000b0ee0d1722a6800000000000000303e5cd08 <|
  consChunk 288 0x800000000000188209a504a88000000000001caf082cd8d9800000000000289758dcd511 <|
  consChunk 288 0x8000000000001b51ae39302080000000000020ff02597e0c800000000000166c5289f8c1 <|
  consChunk 288 0x80000000000018cfba69e3d5800000000000126c874633378000000000000b06b35ef8fc <|
  consChunk 288 0x800000000000005badd183898000000000001a619568b0ee80000000000002e25fa47b39 <|
  consChunk 288 0x800000000000087f82af33d680000000000000c24206be28800000000000221bc10c1136 <|
  consChunk 288 0x80000000000018fbb910085b80000000000000d9076a19a88000000000000d348664c98f <|
  consChunk 288 0x800000000000006cb613d6de8000000000000c3a252cfc5180000000000005138439aace <|
  consChunk 288 0x800000000000002cc40692d580000000000005537352b6ee80000000000009a713185bd2 <|
  0x80000000000004c451452da3800000000000246c6fd7f7e680000000000000003bcf4ecd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1157` pass. -/
theorem node1157_first : firstCheck 1157 node1157 = true := by
  cega

/-- The fields `13` to `24` of the node `1157` pass. -/
theorem node1157_second : fieldsCheck 13 12 1157 node1157 = true := by
  cega

/-- The stored value of the node `1158`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1158 : ℕ :=
  consChunk 288 0x8000000000000059c229c36a80000000000001930abddcd17ffffffffffffe6bdf5275cc <|
  consChunk 288 0x80000000000000355ea0ff937fffffffffffffa09a44b2e97fffffffffffff94999fff87 <|
  consChunk 288 0x7fffffffffffffe24ede25c78000000000000018643bbe587fffffffffffffc3a0e5422a <|
  consChunk 288 0x80000000000000134254fe997ffffffffffffff79d7c977b800000000000002b2218075a <|
  consChunk 288 0x7ffffffffffffffcf9f615757ffffffffffffff16006bbd6800000000000001a4b18e7c9 <|
  consChunk 288 0x7ffffffffffffff5ed249f5880000000000000159352e1bd7ffffffffffffffec951b0d6 <|
  consChunk 288 0x8000000000000002430a751780000000000000009681d3987ffffffffffffff6584995bc <|
  consChunk 288 0x7ffffffffffffffe68fde3707ffffffffffffffd27af8fa87fffffffffffffefbc68d2b2 <|
  consChunk 288 0x8000000000005f574cf102f9800000000000a731f8d8e8978000000000000002e963109f <|
  consChunk 288 0x8000000000001740d948dfdc8000000000001b2374c14a388000000000002676c1bab22b <|
  consChunk 288 0x8000000000001a044bb76bec8000000000001f6166f4808b800000000000153f06968925 <|
  consChunk 288 0x800000000000178df5e5e1008000000000001183afffb84c8000000000000a70613b50a2 <|
  consChunk 288 0x80000000000000570cb7ab42800000000000191ef9b51f0780000000000002a9eb1382f0 <|
  consChunk 288 0x800000000000081d7cad465c80000000000000b4dfc254d98000000000002082516ed7fa <|
  consChunk 288 0x80000000000017d4cdacad2180000000000000cf27b485e78000000000000c8e97da5c19 <|
  consChunk 288 0x8000000000000064b9b59f1b8000000000000bac12a878f680000000000004dddeefd8b8 <|
  consChunk 288 0x800000000000002bcc935e68800000000000050f1d2051dd80000000000009355c4bd152 <|
  0x80000000000004a57e9ea2f280000000000023ef4734500480000000000000003b175352

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1158` pass. -/
theorem node1158_first : firstCheck 1158 node1158 = true := by
  cega

/-- The fields `13` to `24` of the node `1158` pass. -/
theorem node1158_second : fieldsCheck 13 12 1158 node1158 = true := by
  cega

/-- The stored value of the node `1159`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1159 : ℕ :=
  consChunk 288 0x80000000000000578da976a6800000000000018ac3477a9f7ffffffffffffe75276b5f80 <|
  consChunk 288 0x800000000000003462cffb687fffffffffffffa2dcb6032c7fffffffffffff96b77949c2 <|
  consChunk 288 0x7fffffffffffffe2d47b9768800000000000001800a0e2f47fffffffffffffc524258dea <|
  consChunk 288 0x8000000000000012cae510967ffffffffffffff79eaa44ac800000000000002a0996e3c5 <|
  consChunk 288 0x7ffffffffffffffcdde2375e7ffffffffffffff1b5b3cb4b8000000000000019919c54ff <|
  consChunk 288 0x7ffffffffffffff63dce21cb800000000000001503f0fb3f7ffffffffffffffed4ddb1c0 <|
  consChunk 288 0x8000000000000002280fd46c8000000000000000b4b4dca37ffffffffffffff691d7a645 <|
  consChunk 288 0x7ffffffffffffffe5c8b5c8e7ffffffffffffffd37eaf6937ffffffffffffff02ef606b6 <|
  consChunk 288 0x8000000000005a075e7ba5968000000000009dd6cfa4c4dd8000000000000002cf6c43c6 <|
  consChunk 288 0x800000000000160a9b76550c80000000000019a8a56d0dab80000000000024697519e27d <|
  consChunk 288 0x80000000000018c28efb5b458000000000001dd1408b271f800000000000141ddea57ed2 <|
  consChunk 288 0x800000000000165795edc64c80000000000010a2533a05bc80000000000009e0314b7f40 <|
  consChunk 288 0x80000000000000528f0892b080000000000017e71b7089eb8000000000000274aa2b2764 <|
  consChunk 288 0x80000000000007bdee6971fa80000000000000a82faa391b8000000000001ef5cfc0f30f <|
  consChunk 288 0x80000000000016b72fee85fc80000000000000c59a1505698000000000000beec78fe670 <|
  consChunk 288 0x800000000000005d415faa228000000000000b221fc1d90180000000000004a96b854025 <|
  consChunk 288 0x800000000000002adb32132180000000000004cd8ed0d35080000000000008c737bef80a <|
  0x8000000000000488071835c2800000000000237435271eaf80000000000000003a623245

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1159` pass. -/
theorem node1159_first : firstCheck 1159 node1159 = true := by
  cega

/-- The fields `13` to `24` of the node `1159` pass. -/
theorem node1159_second : fieldsCheck 13 12 1159 node1159 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
