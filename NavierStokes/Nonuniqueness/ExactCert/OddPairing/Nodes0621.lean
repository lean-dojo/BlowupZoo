/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0609
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4968` to `4975` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4968` to `4975`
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

* `node4968` to `node4975`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4968_first`, `_second` to `node4975_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4968`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4968 : ℕ :=
  consChunk 288 0x800000000009dc5ac6724190800000000010755663cbd9fa7ffffffffff5cc5d64c1baf7 <|
  consChunk 288 0x800000000004421c4ff7efc17ffffffffff9fbf0f09112c27ffffffffff9af316a5338c2 <|
  consChunk 288 0x7ffffffffffd3b234863659c8000000000017b568b5a12727ffffffffffcaef70d396655 <|
  consChunk 288 0x800000000000dc82093b6a067ffffffffffe53a4253ac34a800000000001f83f62569118 <|
  consChunk 288 0x7ffffffffffed92ae645fdd67fffffffffff2536989fcc35800000000000fbb81cd1acef <|
  consChunk 288 0x7fffffffffffcbf84171da04800000000000f67971e4a709800000000000026a0a773d64 <|
  consChunk 288 0x7fffffffffffec3d0048d3f2800000000000ae6ed061d4e47fffffffffff6c545d335d78 <|
  consChunk 288 0x7fffffffffff8a5606857e287fffffffffffcd7ce98fc6527fffffffffff582f6ea2a15f <|
  consChunk 288 0x80000016963a453f4114257c8000000595684a5e90506a6b7ffffffffffffa2e63d2e9e3 <|
  consChunk 288 0x800000036f248d0d214aaf8c800000042b1d52bd9d5341db8000000ae1c229055c2d667e <|
  consChunk 288 0x800000004319f5467e19095b80000000ffb69dd04dd383c680000002119672d16a21aa0f <|
  consChunk 288 0x80000000439180327716098f8000000061aedb0a9187ad3480000000d64f03ecae67d00d <|
  consChunk 288 0x80000000152af189e8ef9a08800000001721c5f0c5e050a4800000001f4e94c60f7dda87 <|
  consChunk 288 0x800000001b2e01195e8bd4f98000000000910d8d8f4b14a5800000001f12104afefe0435 <|
  consChunk 288 0x800000000984183c26f147ef800000000a240cf70dcf02c38000000001578210aeb0b005 <|
  consChunk 288 0x800000000171f96aa677f4a2800000000d45e80f91cef3bc8000000000576e5e2d406094 <|
  consChunk 288 0x8000000000005122ca822bc0800000000006e24b48ceeadd8000000004a88ac857900050 <|
  0x80000000001419e23a27fde7800000000019edae276f7db98000000000000009a58d9e1c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4968` pass. -/
theorem node4968_first : firstCheck 4968 node4968 = true := by
  cega

/-- The fields `13` to `24` of the node `4968` pass. -/
theorem node4968_second : fieldsCheck 13 12 4968 node4968 = true := by
  cega

/-- The stored value of the node `4969`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4969 : ℕ :=
  consChunk 288 0x800000000009d1c96b383c73800000000010787d9b6d88197ffffffffff5ae735700ea7e <|
  consChunk 288 0x80000000000439f50dc6858b7ffffffffff9fb8c03f6f8487ffffffffff9b6ba648032e3 <|
  consChunk 288 0x7ffffffffffd3f8a4c3cf01a80000000000176e7e0629b447ffffffffffcac7a3c207df5 <|
  consChunk 288 0x800000000000d60cd166b7a17ffffffffffe537c24a4ca1e800000000001f83cb9eba0bd <|
  consChunk 288 0x7ffffffffffed8fc65b70a857fffffffffff271c65387344800000000000fd6921357f99 <|
  consChunk 288 0x7fffffffffffcbc2fd652686800000000000f44a275d50b7800000000000054ff71d6aea <|
  consChunk 288 0x7fffffffffffe9b33db43622800000000000affd231e4b577fffffffffff6df6e5a9d6ef <|
  consChunk 288 0x7fffffffffff896c2bb9896a7fffffffffffcef25ee7635c7fffffffffff5a2b90526f78 <|
  consChunk 288 0x8000001957748ed05f229a7c8000000695c61cc6cb946e1b7ffffffffffffa25f530a445 <|
  consChunk 288 0x80000003cef9b5013c2c94ef80000004967dc6645b7b25418000000be4f9a9a84429c9f0 <|
  consChunk 288 0x80000000489c875f953ad186800000011d3670775c32014c8000000241a180afbb00c6ef <|
  consChunk 288 0x800000004b1ad13ff1b5dc00800000006c3cec7b8dd5ceb080000000ea7643176023883d <|
  consChunk 288 0x800000001700a6c35958f5958000000019fae93d80ed2f9780000000207ccc6c7f7d8faa <|
  consChunk 288 0x800000001d93130760c0ba0d80000000007c61fcd1502ee480000000228a7e54fdc0c785 <|
  consChunk 288 0x800000000ac113e1ac9f7815800000000af0be3848a7688380000000017ca5a962e31a37 <|
  consChunk 288 0x80000000017f97afd540e08a800000000e610c36fd85c9b88000000000507fc4a5e619df <|
  consChunk 288 0x8000000000004fb268d0e763800000000006f765c2c9c751800000000539fc6ebf59a19e <|
  0x80000000001388cb12fb680f80000000001953073bc4a0f0800000000000000995cd4f0e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4969` pass. -/
theorem node4969_first : firstCheck 4969 node4969 = true := by
  cega

/-- The fields `13` to `24` of the node `4969` pass. -/
theorem node4969_second : fieldsCheck 13 12 4969 node4969 = true := by
  cega

/-- The stored value of the node `4970`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4970 : ℕ :=
  consChunk 288 0x800000000009bb47306c9f7480000000001066b35249ff7d7ffffffffff59ef74189f639 <|
  consChunk 288 0x8000000000042cc53f3b45337ffffffffffa02be723ede047ffffffffff9c5f476a84750 <|
  consChunk 288 0x7ffffffffffd474390d8072880000000000170d3b5a983ec7ffffffffffcae49f84e43cb <|
  consChunk 288 0x800000000000ceda3ef9d88d7ffffffffffe55804aa1a72a800000000001f5c378ba421d <|
  consChunk 288 0x7ffffffffffeda48c1ace93d7fffffffffff29fd6974e724800000000000fdc8741dd316 <|
  consChunk 288 0x7fffffffffffcbcf5b64eb3d800000000000f0fae1fcb3dc800000000000080e081ea50e <|
  consChunk 288 0x7fffffffffffe75e754cd04d800000000000b09da9af303a7fffffffffff703cf1436756 <|
  consChunk 288 0x7fffffffffff8918581338837fffffffffffd09b528497a37fffffffffff5ceae079555e <|
  consChunk 288 0x8000001c27362c8987e6561480000007aac429740b05a5be7ffffffffffffa27797a5940 <|
  consChunk 288 0x8000000430275442e2a35a9a80000005013dee3c68d41e0a8000000ce680dc8e6824e86c <|
  consChunk 288 0x800000004deabcfd880224b1800000013b703be6bfd760a68000000270d1343ae8b97a69 <|
  consChunk 288 0x8000000052c4c21ae87977b18000000076e6da9068d2883180000000fe622b735f47981c <|
  consChunk 288 0x8000000018cb2e26929ef791800000001cee21039222c73180000000217cf283beb6a34f <|
  consChunk 288 0x800000001fe92dd7c60fb03880000000006a3b77e4509d6b8000000026125f73a0417e45 <|
  consChunk 288 0x800000000c0da42adc95f2c9800000000bb63916936753d78000000001a2b2ea56835050 <|
  consChunk 288 0x80000000018a90111fdb0dec800000000f7259774cef37b580000000004d68177e561e81 <|
  consChunk 288 0x8000000000004e3dfb00e4778000000000070a81b6008d228000000005d11c9158b2bb9f <|
  0x8000000000143b1c03751304800000000018b21be6a7cbd2800000000000000985325322

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4970` pass. -/
theorem node4970_first : firstCheck 4970 node4970 = true := by
  cega

/-- The fields `13` to `24` of the node `4970` pass. -/
theorem node4970_second : fieldsCheck 13 12 4970 node4970 = true := by
  cega

/-- The stored value of the node `4971`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4971 : ℕ :=
  consChunk 288 0x800000000009994886ac7cd280000000001040a1208ec8107ffffffffff59da50111a202 <|
  consChunk 288 0x8000000000041ac55442a33c7ffffffffffa114a7fa4e5897ffffffffff9dc91a15827a2 <|
  consChunk 288 0x7ffffffffffd522bec687e3080000000000169302d39811c7ffffffffffcb44741071501 <|
  consChunk 288 0x800000000000c6fcfe31d26d7ffffffffffe599fbbf8bfaf800000000001f0e86941c6c1 <|
  consChunk 288 0x7ffffffffffedd051f2cd04a7fffffffffff2dcddbc7b256800000000000fcde46f896b6 <|
  consChunk 288 0x7fffffffffffcc1b283c609f800000000000ec99b952b2f08000000000000a9fc0813a99 <|
  consChunk 288 0x7fffffffffffe5426bd6decc800000000000b053f8da6ac77fffffffffff731e0768a915 <|
  consChunk 288 0x7fffffffffff895868eebcaa7fffffffffffd273195da5997fffffffffff606262b08624 <|
  consChunk 288 0x8000001ef8d7b2698013b11080000008cef18dc3a67c015a7ffffffffffffa32d701e137 <|
  consChunk 288 0x80000004910b2a9bbc4e4f698000000569970402fec6dd098000000de23067203088c944 <|
  consChunk 288 0x8000000052eeac13007440ff8000000159e099ca98527d95800000029e609cabee38ed86 <|
  consChunk 288 0x800000005a6db4ac692ddada80000000817f8d8d1628a00b8000000111be934a0220f4ac <|
  consChunk 288 0x800000001a8309162c4c9633800000001feef66761094de480000000224afbc437afa931 <|
  consChunk 288 0x800000002226678942cfc3e680000000005adab62f4e790880000000299a45038c2617d4 <|
  consChunk 288 0x800000000d642f1b66e43595800000000c714d3e4703225d8000000001c91d29fb4ae28f <|
  consChunk 288 0x800000000192a7bca3c14d38800000001075329dc773bd3280000000004e3c7c829d8dd7 <|
  consChunk 288 0x8000000000004cc6c58713f08000000000071b46dc241c5480000000066b9b2a05c93573 <|
  0x800000000015f8780ca2908b8000000000180ac97131faf78000000000000009734decec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4971` pass. -/
theorem node4971_first : firstCheck 4971 node4971 = true := by
  cega

/-- The fields `13` to `24` of the node `4971` pass. -/
theorem node4971_second : fieldsCheck 13 12 4971 node4971 = true := by
  cega

/-- The stored value of the node `4972`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4972 : ℕ :=
  consChunk 288 0x8000000000096c5cf05b56f080000000001007216690289a7ffffffffff5aa15e8308aec <|
  consChunk 288 0x8000000000040439236ef0ed7ffffffffffa26e0fb2d86ee7ffffffffff9fa324f05dc4c <|
  consChunk 288 0x7ffffffffffd6018a34ff0c680000000000160171267e0fb7ffffffffffcbe49288e71ae <|
  consChunk 288 0x800000000000be89362338647ffffffffffe5fc484046c70800000000001e9c5ee52e32f <|
  consChunk 288 0x7ffffffffffee1231e0320817fffffffffff327fbf3370c0800000000000fab5c861e39f <|
  consChunk 288 0x7fffffffffffcca3b3130abd800000000000e73741d6ed418000000000000d0112c58cb3 <|
  consChunk 288 0x7fffffffffffe3625b6524c1800000000000af25eb0ed49c7fffffffffff769045dcdf8b <|
  consChunk 288 0x7fffffffffff8a28d63322ea7fffffffffffd4748741f9877fffffffffff648573037172 <|
  consChunk 288 0x80000021bfa2ec7afb2d1cc880000009fc9fbd29649f2f4c7ffffffffffffa47c8a45ac6 <|
  consChunk 288 0x80000004f002a84ba3b694eb80000005cdca3b3a84a8a8238000000ed3f3370029da1ad8 <|
  consChunk 288 0x800000005793880d1c0ed040800000017802c8ecfa6cceb780000002c99072ba10adfe9d <|
  consChunk 288 0x8000000061f3d9557e4729c3800000008bda09408d83142180000001243936610484a9bd <|
  consChunk 288 0x800000001c21016ecd8e7bbc8000000022f0af12ea9c58a68000000022e3ac5fb0939b60 <|
  consChunk 288 0x8000000024413fffc447b86680000000004e748f34d8aaf7800000002d129be7d228397e <|
  consChunk 288 0x800000000ebed8682b4d6296800000000d1ef402979ddfc28000000001ef57118c03437f <|
  consChunk 288 0x800000000197b26210cb0a188000000011653f1a862f62a9800000000053003af4b198c2 <|
  consChunk 288 0x8000000000004b4dfc9ae4c8800000000007298d1aedf43b8000000007070db60dff9650 <|
  0x800000000017a5d9f90ebecd80000000001876e3665606d180000000000000096024e75d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4972` pass. -/
theorem node4972_first : firstCheck 4972 node4972 = true := by
  cega

/-- The fields `13` to `24` of the node `4972` pass. -/
theorem node4972_second : fieldsCheck 13 12 4972 node4972 = true := by
  cega

/-- The stored value of the node `4973`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4973 : ℕ :=
  consChunk 288 0x800000000009352d8e7327f380000000000fbb3d316f17927ffffffffff5c3c19a9560e4 <|
  consChunk 288 0x800000000003e96f368da9147ffffffffffa432202c287a17ffffffffffa1e664b717aa2 <|
  consChunk 288 0x7ffffffffffd70d7d7ddae1680000000000155a5919594af7ffffffffffccc1d35058f92 <|
  consChunk 288 0x800000000000b5944965fe8e7ffffffffffe67d3c8c7a4a9800000000001e07bc201145f <|
  consChunk 288 0x7ffffffffffee690f9ce23227fffffffffff38030a1725dc800000000000f75d0c84b044 <|
  consChunk 288 0x7fffffffffffcd65d32427b0800000000000e0e65e15357d8000000000000f2e7239d958 <|
  consChunk 288 0x7fffffffffffe1c0e3406a85800000000000ad1b98223f0e7fffffffffff7a887d05069b <|
  consChunk 288 0x7fffffffffff8b84b5e124e17fffffffffffd69a011217017fffffffffff6945ebb5b589 <|
  consChunk 288 0x800000246f100339b18bfda88000000b2dfcea3ea6b7fce47ffffffffffffa65de5a0565 <|
  consChunk 288 0x800000054b72a1873fba400e800000062c293f6f6049a6048000000fb7d9eac8e947fb6c <|
  consChunk 288 0x800000005bc6097ff1b3a688800000019553179c4781ae4780000002f1aac0b7d73b07b7 <|
  consChunk 288 0x800000006935d11bec9d2c6e8000000095ca3f2a4916e55b80000001358346a538e486dd <|
  consChunk 288 0x800000001d9e4cf3b5cc906a8000000025e68546d2306ef0800000002344a9dadbba7936 <|
  consChunk 288 0x800000002630cf26eb42595f800000000045304abe2bff7c80000000306bf85dbff94cb1 <|
  consChunk 288 0x8000000010179ce3fd8c31cf800000000dbc5f4efa10678a800000000214d4882c565f8d <|
  consChunk 288 0x800000000199939cde62778180000000123e801d612d29a180000000005ba3992272481b <|
  consChunk 288 0x80000000000049d4c1221480800000000007356c1a6450a88000000007a0f9d8286de71b <|
  0x80000000001932b6fe56f63880000000001996e50ccbbf3280000000000000094bbb0ba0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4973` pass. -/
theorem node4973_first : firstCheck 4973 node4973 = true := by
  cega

/-- The fields `13` to `24` of the node `4973` pass. -/
theorem node4973_second : fieldsCheck 13 12 4973 node4973 = true := by
  cega

/-- The stored value of the node `4974`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4974 : ℕ :=
  consChunk 288 0x800000000008f47b3988664680000000000f5e294ccac0c07ffffffffff5e9ff7bf60e80 <|
  consChunk 288 0x800000000003cabfe65d31667ffffffffffa659e116273757ffffffffffa48ae069d5129 <|
  consChunk 288 0x7ffffffffffd84311a4ac58080000000000149fbe01ada927ffffffffffcdd87eaca2125 <|
  consChunk 288 0x800000000000ac349036fd037ffffffffffe71ae149281c8800000000001d52e9d8345fd <|
  consChunk 288 0x7ffffffffffeed39ba0943f77fffffffffff3e45d6b57348800000000000f2e4e9b457e8 <|
  consChunk 288 0x7fffffffffffce5deebfac00800000000000d9bc054296d38000000000001124e29b44bf <|
  consChunk 288 0x7fffffffffffe05ff9eb115c800000000000aa3f437c533f7fffffffffff7efa52780c28 <|
  consChunk 288 0x7fffffffffff8d65c58d6cdd7fffffffffffd8dd91f676737fffffffffff6e94520d0a2d <|
  consChunk 288 0x80000026fb04508181288e008000000c5d306fdefb7841747ffffffffffffa8c7ec4ca8b <|
  consChunk 288 0x80000005a1cf317b647b9c1e80000006831eb83e14776eff800000108a2e4284302c9e5c <|
  consChunk 288 0x800000005f74d1bf6a3ad4e380000001b151654f2cd3e30d8000000316068132a6d0fc45 <|
  consChunk 288 0x800000007013556e8ab6f427800000009f25e59b16912960800000014552fc15c9b7f348 <|
  consChunk 288 0x800000001ef4afb4da1ba8ce8000000028c3e33a94c27aac80000000236c889c010de6f5 <|
  consChunk 288 0x8000000027ecf19961e02c4080000000003f2636441878e280000000339764d5163ef8ff <|
  consChunk 288 0x800000001168707e62c55efa800000000e4707e047877c088000000002390cc0ca7ef8a4 <|
  consChunk 288 0x8000000001983feb81b213c08000000012fd64705d0ac18b800000000068032b1b16aae2 <|
  consChunk 288 0x800000000000485c1de2958f8000000000073f49d2d30a40800000000836e10a9c4caba7 <|
  0x80000000001a9da9188831fb80000000001aac7dd44e510a8000000000000009363b483d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4974` pass. -/
theorem node4974_first : firstCheck 4974 node4974 = true := by
  cega

/-- The fields `13` to `24` of the node `4974` pass. -/
theorem node4974_second : fieldsCheck 13 12 4974 node4974 = true := by
  cega

/-- The stored value of the node `4975`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4975 : ℕ :=
  consChunk 288 0x800000000008ab1c29d5715280000000000ef14282ddc63b7ffffffffff61c08b3f2442a <|
  consChunk 288 0x800000000003a88c467a6d807ffffffffffa8dd756bb1f137ffffffffffa787c2245d8a3 <|
  consChunk 288 0x7ffffffffffd99e6185ea05b8000000000013d3cd5192bcf7ffffffffffcf24580981b26 <|
  consChunk 288 0x800000000000a2810d1050127ffffffffffe7d2fb553c1d7800000000001c807c9dbd0d0 <|
  consChunk 288 0x7ffffffffffef5057143d47a7fffffffffff45349cf73dee800000000000ed60c8bfcab7 <|
  consChunk 288 0x7fffffffffffcf8803d53419800000000000d1ceffb0e62780000000000012e2058ba18c <|
  consChunk 288 0x7fffffffffffdf40e1bd64b9800000000000a69d40345d277fffffffffff83d8696bb45a <|
  consChunk 288 0x7fffffffffff8fc47a0c041b7fffffffffffdb39031426e67fffffffffff746009a6ca7d <|
  consChunk 288 0x800000295811332a9eaa54b08000000d84788ae5b692ca667ffffffffffffabae9e40016 <|
  consChunk 288 0x80000005f1a39730a951569e80000006d1369526192473dc8000001147860ded9bbc981c <|
  consChunk 288 0x800000006290c756843fdb1180000001cb83aaf72d815b3980000003360b190c3941f2e4 <|
  consChunk 288 0x80000000766de105d8a6988e80000000a7c54e1d3e1bbaf88000000153651873dd02e897 <|
  consChunk 288 0x80000000201e9c6a3cf5e34f800000002b7ca06375a3d14e80000000235ad489e462d232 <|
  consChunk 288 0x80000000296e72775dd6f86780000000003c5e8e8c0f96b9800000003686b1aff6872780 <|
  consChunk 288 0x8000000012ab5e1da575d072800000000ebcba57194534ca80000000025b7c6137b16dd0 <|
  consChunk 288 0x800000000193bd26ac279a8780000000139eda719e8a65e4800000000077e7a1712e029d <|
  consChunk 288 0x80000000000046e5050b24dd80000000000747e6a64662d58000000008c64d1e71c247b8 <|
  0x80000000001be58faf606d2780000000001babfed1f4965180000000000000091fca235b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4975` pass. -/
theorem node4975_first : firstCheck 4975 node4975 = true := by
  cega

/-- The fields `13` to `24` of the node `4975` pass. -/
theorem node4975_second : fieldsCheck 13 12 4975 node4975 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
