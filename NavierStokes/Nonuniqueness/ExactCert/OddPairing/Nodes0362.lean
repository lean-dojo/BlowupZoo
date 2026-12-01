/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0350
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2896` to `2903` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2896` to `2903`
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

* `node2896` to `node2903`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2896_first`, `_second` to `node2903_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2896`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2896 : ℕ :=
  consChunk 288 0x7ffffffffffffd9f0b21575d7ffffffffffff9297ba9183a8000000000000133bae4817c <|
  consChunk 288 0x7ffffffffffffdef9461adec800000000000014ffd55aab8800000000000033ad5d5796b <|
  consChunk 288 0x8000000000000112f229b6b97ffffffffffffedf67be94a480000000000000a4f62f76c7 <|
  consChunk 288 0x7fffffffffffff3ac8ebdf5e8000000000000071a179c3e67fffffffffffff5c54ca0167 <|
  consChunk 288 0x800000000000006f3a3f31d88000000000000062349473ec7fffffffffffffe39625b302 <|
  consChunk 288 0x7ffffffffffffff047ceb2397fffffffffffff9f0131566e80000000000000327fb2cf6d <|
  consChunk 288 0x7fffffffffffffeecb4781447fffffffffffffbbef9c2c43800000000000003d78f6efb2 <|
  consChunk 288 0x800000000000002cb690c7d4800000000000002ba6a1670c80000000000000370db8e85e <|
  consChunk 288 0x800000000df0e097c5a6945e80000000075cf33d420045718000000000000019649911f2 <|
  consChunk 288 0x80000000018737ee213c2310800000000283b87414561c2e800000000438cac2ac7d3db1 <|
  consChunk 288 0x800000000021b3bae08e10ef80000000008d9a52eb4130f08000000001019dfc7401317d <|
  consChunk 288 0x8000000000207ef8636646368000000000380d448674112a80000000005d0c3a1d8fd84a <|
  consChunk 288 0x8000000000088d721ef524d7800000000016e9e6c58ca1d080000000000a2f8591a9d754 <|
  consChunk 288 0x80000000000b3edb13eba8c580000000000201512ad2158780000000000c865321da64bd <|
  consChunk 288 0x8000000000040287a1397ef38000000000046e9940b66c40800000000003e76ec7a2abad <|
  consChunk 288 0x800000000000fd4d5c51a2638000000000068029a65be0aa8000000000012d632092a451 <|
  consChunk 288 0x8000000000000069cc0c1f7880000000000132fa0bcc2793800000000002372cf0612063 <|
  0x8000000000018adb627200e0800000000001274496d2a3ad800000000000000060c54a37

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2896` pass. -/
theorem node2896_first : firstCheck 2896 node2896 = true := by
  cega

/-- The fields `13` to `24` of the node `2896` pass. -/
theorem node2896_second : fieldsCheck 13 12 2896 node2896 = true := by
  cega

/-- The stored value of the node `2897`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2897 : ℕ :=
  consChunk 288 0x7ffffffffffffda2101c5f8c7ffffffffffff91fccefc963800000000000012dc43d9624 <|
  consChunk 288 0x7ffffffffffffdec3ea10c41800000000000014dd1d20e5e800000000000034099a0d1f7 <|
  consChunk 288 0x8000000000000113af2292a17ffffffffffffedbf695753a80000000000000a35c9c1fb8 <|
  consChunk 288 0x7fffffffffffff3703a0d24380000000000000703e16593e7fffffffffffff5bad6af8e6 <|
  consChunk 288 0x800000000000006ed3d39ec38000000000000063268b5a977fffffffffffffe47de158ba <|
  consChunk 288 0x7fffffffffffffefaf1fa2177fffffffffffff9df81eb2dc800000000000003445887c1b <|
  consChunk 288 0x7fffffffffffffed617ec2717fffffffffffffbc6ce8204b800000000000003e1fcb45f0 <|
  consChunk 288 0x800000000000002c62786c29800000000000002cdd72b9928000000000000037ae9a2a7c <|
  consChunk 288 0x800000000e2967439f261d8b80000000077522b840d055de800000000000001a05092731 <|
  consChunk 288 0x80000000018ea1085406646880000000028d295dd5c0302580000000044ce0e50927f817 <|
  consChunk 288 0x800000000022166ef624910680000000009060319bbd3bbb8000000001055ac1060d3aa2 <|
  consChunk 288 0x800000000021061413d15f518000000000391773e783fa0080000000005e741f65069660 <|
  consChunk 288 0x800000000008af2b4e24399280000000001766454a790b1d80000000000a59e6da72e2fa <|
  consChunk 288 0x80000000000b7216f4f415ba80000000000211148ca1d4df80000000000cadc9de3aaf55 <|
  consChunk 288 0x8000000000040d84bac553b48000000000047fa42bd6b87d800000000003fd08170e7bef <|
  consChunk 288 0x80000000000105cb88c84a668000000000069f5728e0323c800000000001394aad052ef6 <|
  consChunk 288 0x800000000000006c753d3f0d8000000000013bf7d196caba8000000000023dd04c5286f5 <|
  0x8000000000018d0b0bae6b088000000000012abd3f8313da800000000000000062235c21

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2897` pass. -/
theorem node2897_first : firstCheck 2897 node2897 = true := by
  cega

/-- The fields `13` to `24` of the node `2897` pass. -/
theorem node2897_second : fieldsCheck 13 12 2897 node2897 = true := by
  cega

/-- The stored value of the node `2898`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2898 : ℕ :=
  consChunk 288 0x7ffffffffffffda591bba9a17ffffffffffff91698dc4c0d80000000000001274aa24b4c <|
  consChunk 288 0x7ffffffffffffde908945ccb800000000000014b5a202c5a800000000000034633f807e2 <|
  consChunk 288 0x80000000000001144e7788267ffffffffffffed883708afa80000000000000a1971d8e28 <|
  consChunk 288 0x7fffffffffffff332c58d0bf800000000000006eb933c3277fffffffffffff5b155793db <|
  consChunk 288 0x800000000000006e58065219800000000000006416bb0ff67fffffffffffffe574683e22 <|
  consChunk 288 0x7fffffffffffffef121ea1e87fffffffffffff9cf04ab9848000000000000036197db64f <|
  consChunk 288 0x7fffffffffffffebe833dcf37fffffffffffffbcfb16e834800000000000003ec721e4b0 <|
  consChunk 288 0x800000000000002c03c333ac800000000000002e1d74c8d980000000000000384fe725b1 <|
  consChunk 288 0x800000000e63294e40dd412b80000000078dd0bac0bdc705800000000000001aa9595515 <|
  consChunk 288 0x8000000001963a3bd3e6c33b800000000296c966fe8cc2c580000000046179910cc167a1 <|
  consChunk 288 0x8000000000227a21e233442780000000009337d83e7d901e8000000001092a36c9480527 <|
  consChunk 288 0x80000000002190c7bac2c67c80000000003a27a0c494f32180000000005fe3a9fab6717a <|
  consChunk 288 0x800000000008d18fa6d40517800000000017e5af294ebc1b80000000000a84d5c9aa796b <|
  consChunk 288 0x80000000000ba65b7151054f800000000002215a05cf0de980000000000cd6377827be85 <|
  consChunk 288 0x80000000000418d9dfe0c4a28000000000049102421d2e938000000000041319cbd233fd <|
  consChunk 288 0x8000000000010e92a9545d5b800000000006bf279a66870580000000000145baac699443 <|
  consChunk 288 0x800000000000006f3241570080000000000145374ad4526f80000000000244a6c9224fdf <|
  0x8000000000018f41aea60fec8000000000012e4655c46f0b80000000000000006387ec53

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2898` pass. -/
theorem node2898_first : firstCheck 2898 node2898 = true := by
  cega

/-- The fields `13` to `24` of the node `2898` pass. -/
theorem node2898_second : fieldsCheck 13 12 2898 node2898 = true := by
  cega

/-- The stored value of the node `2899`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2899 : ℕ :=
  consChunk 288 0x7ffffffffffffda9953172487ffffffffffff90de6e0c819800000000000012048ca3a43 <|
  consChunk 288 0x7ffffffffffffde5f3a5cd7b80000000000001489368802e800000000000034ba29e1a44 <|
  consChunk 288 0x8000000000000114cf27b51f7ffffffffffffed50e869bac800000000000009fa46ce67b <|
  consChunk 288 0x7fffffffffffff2f426eea7a800000000000006d11c4552c7fffffffffffff5a8ccb0b95 <|
  consChunk 288 0x800000000000006dc6218edf800000000000006504d6fa287fffffffffffffe679db62de <|
  consChunk 288 0x7fffffffffffffee7104220c7fffffffffffff9be9bfdb158000000000000037fc33a5b4 <|
  consChunk 288 0x7fffffffffffffea5ea3cd807fffffffffffffbd9abb8bf9800000000000003f6ee01c06 <|
  consChunk 288 0x800000000000002b99f9fda8800000000000002f66beadbb8000000000000038f1b102ca <|
  consChunk 288 0x800000000e9e3501768c39728000000007a703200464ffa8800000000000001b51c1949a <|
  consChunk 288 0x80000000019e064d50aa7b878000000002a09b9d9ba998158000000004769b85280bd961 <|
  consChunk 288 0x800000000022deedf736ae53800000000096226f21ce456780000000010d0ddab1f8b888 <|
  consChunk 288 0x8000000000221f673592904280000000003b3e46cd2311a68000000000615b8fb0e127a4 <|
  consChunk 288 0x800000000008f4a32f36fa65800000000018685b406c40d580000000000ab0609db3a927 <|
  consChunk 288 0x80000000000bdbba9cc8264a80000000000232248694cb1880000000000cffbe072c9ced <|
  consChunk 288 0x80000000000424956ba71485800000000004a2b5270062d280000000000429addc1683be <|
  consChunk 288 0x80000000000117a4377a8a5f800000000006dfa46386b65380000000000152b835ec3155 <|
  consChunk 288 0x800000000000007203c1d8368000000000014eb9b1336b5d8000000000024bb50f73b5c7 <|
  0x800000000001917f4cf1d7e880000000000131e00def49f1800000000000000064f3215e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2899` pass. -/
theorem node2899_first : firstCheck 2899 node2899 = true := by
  cega

/-- The fields `13` to `24` of the node `2899` pass. -/
theorem node2899_second : fieldsCheck 13 12 2899 node2899 = true := by
  cega

/-- The stored value of the node `2900`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2900 : ℕ :=
  consChunk 288 0x7ffffffffffffdae1fcc31b07ffffffffffff905beaf1f098000000000000118b94c843a <|
  consChunk 288 0x7ffffffffffffde301399d1180000000000001457acf4ec38000000000000350e35372e6 <|
  consChunk 288 0x8000000000000115303bb0c77ffffffffffffed19807f60f800000000000009d834b8ddd <|
  consChunk 288 0x7fffffffffffff2b453169ff800000000000006b46c1002d7fffffffffffff5a13f1bb27 <|
  consChunk 288 0x800000000000006d1d740f628000000000000065f08ca7817fffffffffffffe78e4fe088 <|
  consChunk 288 0x7fffffffffffffedcc1461977fffffffffffff9ae483618c8000000000000039ee563a4f <|
  consChunk 288 0x7fffffffffffffe8c4000be37fffffffffffffbe4c67b3ab800000000000004016e754a9 <|
  consChunk 288 0x800000000000002b24a0e8888000000000000030b961b87e8000000000000039940e2198 <|
  consChunk 288 0x800000000eda997e72521bf28000000007c0c00b9213bfd4800000000000001bfe7f4b02 <|
  consChunk 288 0x8000000001a6082c2d6578aa8000000002aaa344085df0cd80000000048c4dde76d3ab94 <|
  consChunk 288 0x80000000002344efe9e752dc80000000009921321651a1788000000001110743b67bc96f <|
  consChunk 288 0x800000000022b24b84cbece280000000003c5beacaada34a800000000062dc92c1d4ca4e <|
  consChunk 288 0x800000000009186a075495c4800000000018ee843e60d69780000000000adc96f1354668 <|
  consChunk 288 0x80000000000c1247e24f4404800000000002437717d840af80000000000d2a81ecfb2a72 <|
  consChunk 288 0x80000000000430c6b0ebd8dd800000000004b4be81e1ee9680000000000440cef6d01073 <|
  consChunk 288 0x80000000000121019a65dd7b80000000000700d7985e811c8000000000016048907cb2ab <|
  consChunk 288 0x8000000000000074ea6e9f28800000000001588024d290b180000000000253000cec8dcb <|
  0x80000000000193c4465179b8800000000001358b37eec2158000000000000000666522e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2900` pass. -/
theorem node2900_first : firstCheck 2900 node2900 = true := by
  cega

/-- The fields `13` to `24` of the node `2900` pass. -/
theorem node2900_second : fieldsCheck 13 12 2900 node2900 = true := by
  cega

/-- The stored value of the node `2901`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2901 : ℕ :=
  consChunk 288 0x7ffffffffffffdb3374146737ffffffffffff8fe2888d13580000000000001109658ccba <|
  consChunk 288 0x7ffffffffffffde032e8a75b80000000000001420d36999f8000000000000355f3927729 <|
  consChunk 288 0x80000000000001157094e5e17ffffffffffffece203070db800000000000009b324f6554 <|
  consChunk 288 0x7fffffffffffff2733f67c0680000000000000695706341b7fffffffffffff59ab136f51 <|
  consChunk 288 0x800000000000006c5d3779ef8000000000000066d984fa117fffffffffffffe8b1ec3513 <|
  consChunk 288 0x7fffffffffffffed238cb4607fffffffffffff99e0a31e78800000000000003bf091444f <|
  consChunk 288 0x7fffffffffffffe7177824de7fffffffffffffbf10bd0d2a8000000000000040bf16326d <|
  consChunk 288 0x800000000000002aa33324f680000000000000321573b4c2800000000000003a3710a2ee <|
  consChunk 288 0x800000000f1865d493c5b0fc8000000007db0d8660a7498a800000000000001cafccde17 <|
  consChunk 288 0x8000000001ae42b34c18b13f8000000002b4e374b103c0a78000000004a2979ad7dac26b <|
  consChunk 288 0x800000000023ac41e8141a6680000000009c3550082279cd80000000011517efd352b9dd <|
  consChunk 288 0x80000000002349c885aba9ca80000000003d8109604212c68000000000646768666270c4 <|
  consChunk 288 0x8000000000093ce89d086ec3800000000019786194ca675a80000000000b0986aa2b7020 <|
  consChunk 288 0x80000000000c4a1583191cee8000000000025555252c591c80000000000d56a50c84b3fb <|
  consChunk 288 0x8000000000043d7c24c46af3800000000004c7201cf5f9838000000000045886ed5348e2 <|
  consChunk 288 0x8000000000012aac5b10b31b80000000000722cab835e3e98000000000016e716d5beb03 <|
  consChunk 288 0x8000000000000077e6fe39e5800000000001628bc7aea6ca8000000000025a8c972868ca <|
  0x80000000000196108f29573d8000000000013947edd925bd800000000000000067de19b2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2901` pass. -/
theorem node2901_first : firstCheck 2901 node2901 = true := by
  cega

/-- The fields `13` to `24` of the node `2901` pass. -/
theorem node2901_second : fieldsCheck 13 12 2901 node2901 = true := by
  cega

/-- The stored value of the node `2902`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2902 : ℕ :=
  consChunk 288 0x7ffffffffffffdb8e1f335f97ffffffffffff8f72d8a9e968000000000000107d974bafa <|
  consChunk 288 0x7ffffffffffffddd8ab75dc6800000000000013e47038bc9800000000000035ad0504cd5 <|
  consChunk 288 0x80000000000001158ebfb6737ffffffffffffecaa7590fec8000000000000098afb25b37 <|
  consChunk 288 0x7fffffffffffff230e2f535c8000000000000067413249a67fffffffffffff5952bad93a <|
  consChunk 288 0x800000000000006b84780f2e8000000000000067bf6562a37fffffffffffffe9e503847d <|
  consChunk 288 0x7fffffffffffffec779217547fffffffffffff98de425e4e800000000000003e03863b5d <|
  consChunk 288 0x7fffffffffffffe55842a6de7fffffffffffffbfe87db30c80000000000000416749f14b <|
  consChunk 288 0x800000000000002a151f517c80000000000000337b189a1c800000000000003adabd5756 <|
  consChunk 288 0x800000000f57a832c4d832ea8000000007f5f12ae6de7076800000000000001d65d9bfca <|
  consChunk 288 0x8000000001b6b871abf5c6048000000002bf5ed12bbb2cdb8000000004b97f2b82ec5931 <|
  consChunk 288 0x80000000002414f746ff0d2880000000009f5fce661ea4d380000000011941178ed22789 <|
  consChunk 288 0x800000000023e6241f08331a80000000003eae07c67d0731800000000065fca2bb9c0a0a <|
  consChunk 288 0x8000000000096223daf746df80000000001a062137bfd11b80000000000b37393ce3dde0 <|
  consChunk 288 0x80000000000c83325d19e18680000000000267c2ba2ffaee80000000000d8442af67c152 <|
  consChunk 288 0x8000000000044ac1cdb76498800000000004d9dc00f8912b80000000000470dd4b64f19c <|
  consChunk 288 0x80000000000134a65586df4980000000000745858ffd1e688000000000017d391ac8e9b7 <|
  consChunk 288 0x800000000000007afa2e316e8000000000016cdddb0dd127800000000002625f1d3565f8 <|
  0x80000000000198645b2dc1368000000000013d16bd1a8dce8000000000000000695e2fa5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2902` pass. -/
theorem node2902_first : firstCheck 2902 node2902 = true := by
  cega

/-- The fields `13` to `24` of the node `2902` pass. -/
theorem node2902_second : fieldsCheck 13 12 2902 node2902 = true := by
  cega

/-- The stored value of the node `2903`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2903 : ℕ :=
  consChunk 288 0x7ffffffffffffdbf272511737ffffffffffff8f0d7e4b36280000000000000fe7b4b9c17 <|
  consChunk 288 0x7ffffffffffffddb0b3d9525800000000000013a23f39acb800000000000035f75cf124d <|
  consChunk 288 0x800000000000011588d21e057ffffffffffffec72e059dac8000000000000095f92f9812 <|
  consChunk 288 0x7fffffffffffff1ed375a7c08000000000000065038c8a2b7fffffffffffff590bd1b145 <|
  consChunk 288 0x800000000000006a9202b3b48000000000000068a1d0da0e7fffffffffffffeb2828f2be <|
  consChunk 288 0x7fffffffffffffebc824e0137fffffffffffff97dda360e8800000000000004027c4f110 <|
  consChunk 288 0x7fffffffffffffe385a369bb7fffffffffffffc0d4981e7b80000000000000420f5facdf <|
  consChunk 288 0x800000000000002979c51e2a8000000000000034ea898bef800000000000003b7f0500a2 <|
  consChunk 288 0x800000000f986d61f0ec24af8000000008116ff3177670b2800000000000001e20c4a853 <|
  consChunk 288 0x8000000001bf6b8735cc84e78000000002ca174e938f16998000000004d10a30b795b800 <|
  consChunk 288 0x8000000000247f19bc00c9868000000000a2a176acbded2a80000000011d8391d0f6641a <|
  consChunk 288 0x8000000000248790d49d6a3580000000003fe329dffcb7848000000000679ca2d7cbca70 <|
  consChunk 288 0x800000000009882148cd872a80000000001a97e389f1fbe380000000000b65b1db2f21c2 <|
  consChunk 288 0x80000000000cbda876bd31458000000000027ac4a56e8ca180000000000db36d0100edb7 <|
  consChunk 288 0x80000000000458a04febac48800000000004ecf487e6517380000000000489d66c51cd06 <|
  consChunk 288 0x8000000000013ef1dc2ca005800000000007690d7ed801ce8000000000018ca6a3df18b9 <|
  consChunk 288 0x800000000000007e24c356918000000000017777d85538778000000000026a7b797805cf <|
  0x8000000000019abfd16d3a8b80000000000140f82780434e80000000000000006ae58fd9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2903` pass. -/
theorem node2903_first : firstCheck 2903 node2903 = true := by
  cega

/-- The fields `13` to `24` of the node `2903` pass. -/
theorem node2903_second : fieldsCheck 13 12 2903 node2903 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
