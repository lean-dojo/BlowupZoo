/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0401
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3304` to `3311` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3304` to `3311`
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

* `node3304` to `node3311`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3304_first`, `_second` to `node3311_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3304`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3304 : ℕ :=
  consChunk 288 0x800000000000053dd59c100980000000000017de85c6e2437fffffffffffeb1217025912 <|
  consChunk 288 0x800000000000036839f80bde7ffffffffffff90e84fb25117ffffffffffffea611e12dcc <|
  consChunk 288 0x7ffffffffffffc97dc8bf8fa8000000000000158988ee33e7ffffffffffffff2bb0ef18c <|
  consChunk 288 0x80000000000000251758da457ffffffffffffff1e82d98e580000000000001acb97b0cc8 <|
  consChunk 288 0x7ffffffffffffe86822cb31e7fffffffffffff9ee02be8e980000000000001757c9a178d <|
  consChunk 288 0x8000000000000067243ebe8b80000000000000486e095578800000000000006ddb5a8e6b <|
  consChunk 288 0x8000000000000024013abe3180000000000000878ca7a83f7fffffffffffffda9365f715 <|
  consChunk 288 0x8000000000000037bee8cd137fffffffffffffe23722de907ffffffffffffee5c948a5f5 <|
  consChunk 288 0x8000000291b63fdc3c17ba6180000002cebdd5c415aee3c780000000000000506a017cf7 <|
  consChunk 288 0x80000000448002bc1f1b51988000000057e6e182aebc917580000000d5352b3875a992b8 <|
  consChunk 288 0x8000000002b1d840f302478b80000000165c1512068d5bf0800000002ff6ed5d84cbb89a <|
  consChunk 288 0x8000000004af1e828e2a055f800000000b0f9ca03699a979800000000ff7ad14fda5ab5d <|
  consChunk 288 0x8000000001a9f8076770c0f680000000036c882f705bb57480000000010abd2fc010c499 <|
  consChunk 288 0x8000000001efde1e8a1d320780000000002a8112db5f12e280000000025c5c24d271d03d <|
  consChunk 288 0x8000000000b3f371f19061f48000000001675380e285ae69800000000079db9f97fb2328 <|
  consChunk 288 0x80000000001fc922102a50be8000000000e2e8009194889c8000000000189cf7ac3fd3de <|
  consChunk 288 0x800000000000007141ab40ae800000000020c56446b36d928000000000a4d568992a1ca7 <|
  0x800000000009c38cf9a75d9f800000000009e5c0feadd84b800000000000000059f570d7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3304` pass. -/
theorem node3304_first : firstCheck 3304 node3304 = true := by
  cega

/-- The fields `13` to `24` of the node `3304` pass. -/
theorem node3304_second : fieldsCheck 13 12 3304 node3304 = true := by
  cega

/-- The stored value of the node `3305`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3305 : ℕ :=
  consChunk 288 0x80000000000005552f7e044080000000000017e73fbd76087fffffffffffeb0e19beb20d <|
  consChunk 288 0x8000000000000378a7b3f8377ffffffffffff90e775c9b227ffffffffffffe9e5439344a <|
  consChunk 288 0x7ffffffffffffc9bdf863c848000000000000157540b48787fffffffffffffef2fcecb04 <|
  consChunk 288 0x800000000000002073649d967fffffffffffffef8ebaf5da80000000000001b99b3b3f1b <|
  consChunk 288 0x7ffffffffffffe815df819c07fffffffffffff9e298a9caa8000000000000171efd4d713 <|
  consChunk 288 0x80000000000000672a784657800000000000004f5486356380000000000000699da84c86 <|
  consChunk 288 0x8000000000000024617f0e5680000000000000808657618d7fffffffffffffda550c36b2 <|
  consChunk 288 0x8000000000000032f478da357fffffffffffffe53ee6e6b27ffffffffffffee213675c17 <|
  consChunk 288 0x800000029258191639fd594480000002d1904518ca3bc876800000000000005046331124 <|
  consChunk 288 0x80000000449fc6baa5db2af480000000584b00e740d469a680000000d643df26828402c2 <|
  consChunk 288 0x8000000002b08091fb8ec7a180000000167f28dfbade139d800000003033786a17fd2d19 <|
  consChunk 288 0x8000000004b9ba683700b92b800000000b1be518f5bf0e43800000000ff8f64e3d9ff1a9 <|
  consChunk 288 0x8000000001ac6c53019c2112800000000367ef5aa075776a80000000010d80a49065bab7 <|
  consChunk 288 0x8000000001f3029c850c9f6a800000000029f685eb20f48480000000025f98ad622f61fe <|
  consChunk 288 0x8000000000b298dc5af802d0800000000168547b617cb7a080000000007b23d7eca5bc5d <|
  consChunk 288 0x80000000001f0a8be17c38978000000000e3faef13163c0280000000001880894af26db0 <|
  consChunk 288 0x800000000000006e74f7e05c80000000002005a424fcb8928000000000a5d2fa6830315b <|
  0x800000000009c9e68f0d5f39800000000009ebdfb5115de58000000000000000588a8af9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3305` pass. -/
theorem node3305_first : firstCheck 3305 node3305 = true := by
  cega

/-- The fields `13` to `24` of the node `3305` pass. -/
theorem node3305_second : fieldsCheck 13 12 3305 node3305 = true := by
  cega

/-- The stored value of the node `3306`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3306 : ℕ :=
  consChunk 288 0x800000000000056bab632df380000000000017ed4f85970a7fffffffffffeb0b81c8efb8 <|
  consChunk 288 0x8000000000000388921b49007ffffffffffff90f536d0a247ffffffffffffe96f51cc9b6 <|
  consChunk 288 0x7ffffffffffffca069f46c538000000000000155e09fa6547fffffffffffffeba41a05c3 <|
  consChunk 288 0x800000000000001be0576c1f7fffffffffffffed0f3a8e3980000000000001c627bcf37f <|
  consChunk 288 0x7ffffffffffffe7c8cc0b38e7fffffffffffff9d78d61067800000000000016e08e60f01 <|
  consChunk 288 0x8000000000000066e8d10229800000000000005634612484800000000000006552eaa4ab <|
  consChunk 288 0x800000000000002495703b3980000000000000796e4f518d7fffffffffffffda0d20612a <|
  consChunk 288 0x800000000000002df506ec7c7fffffffffffffe851e439b97ffffffffffffedec0506e0c <|
  consChunk 288 0x8000000293080dc3c9e7f06680000002d46e4dee04411fb2800000000000004ff5bccaa6 <|
  consChunk 288 0x8000000044c12a894c3aebb28000000058b2ecc78d5e32d780000000d75d265cb0353e65 <|
  consChunk 288 0x8000000002af4d4f86006e498000000016a3256eba6024098000000030724f0328d9696d <|
  consChunk 288 0x8000000004c48537d6154b21800000000b28c7f056b60a45800000000ffa9179db12ea24 <|
  consChunk 288 0x8000000001aef5094ed2144a80000000036363fde1707e6c80000000011059f6e5bc9b9c <|
  consChunk 288 0x8000000001f63b3f59a4f49780000000002974b8778ae517800000000262e1e7831380f9 <|
  consChunk 288 0x8000000000b165d6ae5fae93800000000169619c8555f8f580000000007c57c2fc397e0f <|
  consChunk 288 0x80000000001e57446281cf498000000000e5011b7b9e20cf8000000000186274b3e4f3f3 <|
  consChunk 288 0x800000000000006bbc11a3bb80000000001f41ce4ba16d6c8000000000a6d4d675464471 <|
  0x800000000009d02fba901bfa800000000009f1ed94b3783680000000000000005723293e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3306` pass. -/
theorem node3306_first : firstCheck 3306 node3306 = true := by
  cega

/-- The fields `13` to `24` of the node `3306` pass. -/
theorem node3306_second : fieldsCheck 13 12 3306 node3306 = true := by
  cega

/-- The stored value of the node `3307`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3307 : ℕ :=
  consChunk 288 0x8000000000000581524849a780000000000017f0d695438c7fffffffffffeb0a3c0f3a04 <|
  consChunk 288 0x8000000000000397fc4b48ff7ffffffffffff9110bff7d237ffffffffffffe8fed2785fb <|
  consChunk 288 0x7ffffffffffffca5737f9521800000000000015442345e777fffffffffffffe813891aa0 <|
  consChunk 288 0x800000000000001761ad7c987fffffffffffffea6778c47380000000000001d25e9e71b3 <|
  consChunk 288 0x7ffffffffffffe780f0707467fffffffffffff9ccd6a99318000000000000169cdb73c4d <|
  consChunk 288 0x80000000000000665ed7e8fb800000000000005d0d31446c8000000000000060fdb85804 <|
  consChunk 288 0x80000000000000249d7e9d0b80000000000000724abd5a407fffffffffffffd9bc0b1ab1 <|
  consChunk 288 0x8000000000000028c2e277277fffffffffffffeb6c60a5c97ffffffffffffedbd016dc41 <|
  consChunk 288 0x8000000293c6397951bc52ee80000002d757de4116a02b16800000000000004f77eeaf20 <|
  consChunk 288 0x8000000044e4326ceae8e6fa80000000591e96874c28716480000000d880d1c850f01d97 <|
  consChunk 288 0x8000000002ae3f2f147aad8e8000000016c808890f13558c8000000030b36264861412c0 <|
  consChunk 288 0x8000000004cf7e868e06abbf800000000b363e975ea36960800000000ffc831583088246 <|
  consChunk 288 0x8000000001b191d7632fc7e780000000035ee97e39fcc0898000000001134867322482d5 <|
  consChunk 288 0x8000000001f987cd6f5328d1800000000028fbf6d8ebf7c380000000026634f81dac990e <|
  consChunk 288 0x8000000000b05bf8ee9277a280000000016a7a6622c0dfdf80000000007d772e3b7a3263 <|
  consChunk 288 0x80000000001daf8eed781d8a8000000000e5f95fd4ce108980000000001842c43b9ed606 <|
  consChunk 288 0x80000000000000691660bf8a80000000001e79b88e30dc5c8000000000a7db03aaa8a3a5 <|
  0x800000000009d6697f168a94800000000009f7ebaa8e6e35800000000000000055bf5b54

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3307` pass. -/
theorem node3307_first : firstCheck 3307 node3307 = true := by
  cega

/-- The fields `13` to `24` of the node `3307` pass. -/
theorem node3307_second : fieldsCheck 13 12 3307 node3307 = true := by
  cega

/-- The stored value of the node `3308`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3308 : ℕ :=
  consChunk 288 0x80000000000005962d72282c80000000000017f1f5fa27d97fffffffffffeb0a35c9b4f1 <|
  consChunk 288 0x80000000000003a6e9afb4077ffffffffffff91393f4646b7ffffffffffffe8934da9cfc <|
  consChunk 288 0x7ffffffffffffcaaf3c087e280000000000001527caab3b47fffffffffffffe479be9a09 <|
  consChunk 288 0x8000000000000012face2bd17fffffffffffffe79565b6bd80000000000001de3fcacaa1 <|
  consChunk 288 0x7ffffffffffffe73e50713a27fffffffffffff9c26aae3b88000000000000165444f4519 <|
  consChunk 288 0x80000000000000658c503a598000000000000063de82815e800000000000005ca08fe9c1 <|
  consChunk 288 0x80000000000000247a5319e4800000000000006b21c62a897fffffffffffffd9623035a9 <|
  consChunk 288 0x800000000000002360855c397fffffffffffffee8abd3d667ffffffffffffed9428cc00f <|
  consChunk 288 0x800000029492be7c4c22833480000002da4ce925339ba87f800000000000004ecc58b63f <|
  consChunk 288 0x800000004508e47981774b5880000000598df20f9eb299de80000000d9aeb881fb61c193 <|
  consChunk 288 0x8000000002ad56fc10940f258000000016edd0b2b1897f768000000030f6a5d73b7fc982 <|
  consChunk 288 0x8000000004daa632b7e2afe9800000000b444315ad8804dd800000000ffed0496261e5c5 <|
  consChunk 288 0x8000000001b4426e2e20b35180000000035a83748706ba418000000001164b35223c78d8 <|
  consChunk 288 0x8000000001fce81c4cb570078000000000288c7e5bd324508000000002698f379b4cf35d <|
  consChunk 288 0x8000000000af7cb02d5c745380000000016b9e5ee65a22c680000000007e8210369a22dd <|
  consChunk 288 0x80000000001d13915a9158b18000000000e6e2b8c2ac752a8000000000182193c584a85b <|
  consChunk 288 0x800000000000006683520d4a80000000001dad4f4e98fb048000000000a8e59a2ef2aabb <|
  0x800000000009dc94dcff0193800000000009fddb00b178738000000000000000545f2fb5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3308` pass. -/
theorem node3308_first : firstCheck 3308 node3308 = true := by
  cega

/-- The fields `13` to `24` of the node `3308` pass. -/
theorem node3308_second : fieldsCheck 13 12 3308 node3308 = true := by
  cega

/-- The stored value of the node `3309`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3309 : ℕ :=
  consChunk 288 0x80000000000005aa45da19b480000000000017f0cdc4fbf77fffffffffffeb0b5d040b16 <|
  consChunk 288 0x80000000000003b55d9167cd7ffffffffffff916deb038097ffffffffffffe82c51c3e1a <|
  consChunk 288 0x7ffffffffffffcb0e29d4e35800000000000015093b928d87fffffffffffffe0d2c6e259 <|
  consChunk 288 0x800000000000000eaee242347fffffffffffffe497522fde80000000000001e9cb282118 <|
  consChunk 288 0x7ffffffffffffe700ee760637fffffffffffff9b83fef604800000000000016072976aa3 <|
  consChunk 288 0x800000000000006471522120800000000000006aa7bd856b80000000000000583deb9fe3 <|
  consChunk 288 0x80000000000000242cba063d8000000000000063f960f3817fffffffffffffd8ffedf848 <|
  consChunk 288 0x800000000000001dd0997dd57ffffffffffffff1a96712de7ffffffffffffed71754f0dd <|
  consChunk 288 0x80000002956dc0fc4a68219c80000002dd4d6238032be4a3800000000000004df2d73d45 <|
  consChunk 288 0x80000000452f47a281450fb5800000005a00f53edcf5746e80000000dae6b61d4ab8ab6e <|
  consChunk 288 0x8000000002ac95885fea9f178000000017147cf9ec4b1bfc80000000313c0dfe0612cd25 <|
  consChunk 288 0x8000000004e5fc4d66df9b7f800000000b52cfcfc141d8ff8000000010017e8fb69a9124 <|
  consChunk 288 0x8000000001b70682853c643e8000000003563590016b596f80000000011961a28eb8e2dd <|
  consChunk 288 0x8000000002005c0773a26c3f800000000028267c078b9a3480000000026cee23165d057c <|
  consChunk 288 0x8000000000aec93996782d8d80000000016ccd124e93d31d80000000007f788a6208d6ac <|
  consChunk 288 0x80000000001c8353dbf3706b8000000000e7bc439b443177800000000017ff0ea6086fbd <|
  consChunk 288 0x80000000000000640256e9d880000000001cdc977f47c12a8000000000a9f4bff778669e <|
  0x800000000009e2b2ce7f567e80000000000a03bc9aa3da5f80000000000000005302b3b6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3309` pass. -/
theorem node3309_first : firstCheck 3309 node3309 = true := by
  cega

/-- The fields `13` to `24` of the node `3309` pass. -/
theorem node3309_second : fieldsCheck 13 12 3309 node3309 = true := by
  cega

/-- The stored value of the node `3310`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3310 : ℕ :=
  consChunk 288 0x80000000000005bda3b4ecc580000000000017ed7c8ef1287fffffffffffeb0da10bd035 <|
  consChunk 288 0x80000000000003c35ab913017ffffffffffff91ae07ca44c7ffffffffffffe7c97a04dfe <|
  consChunk 288 0x7ffffffffffffcb73895cde2800000000000014e8acde9407fffffffffffffdd1b6678b1 <|
  consChunk 288 0x800000000000000a80b1ca977fffffffffffffe16c20ea8880000000000001f50053ef31 <|
  consChunk 288 0x7ffffffffffffe6c8cdfe6637fffffffffffff9ae4d34c1d800000000000015b5e2a12c1 <|
  consChunk 288 0x80000000000000630e64e6f98000000000000071681480858000000000000053d851caff <|
  consChunk 288 0x8000000000000023b59149e7800000000000005cd738e5137fffffffffffffd8959c6f46 <|
  consChunk 288 0x800000000000001815fcb4107ffffffffffffff4c4cb0fec7ffffffffffffed54df17f53 <|
  consChunk 288 0x80000002965761d21cc52cc180000002e05938e5efb9838f800000000000004ceb9cb629 <|
  consChunk 288 0x800000004557629e902f0408800000005a77971f62f5afbe80000000dc28a8a210731360 <|
  consChunk 288 0x8000000002abfb9a7fed1b2380000000173c0cb287ec96a78000000031838ffd24676b5b <|
  consChunk 288 0x8000000004f180fd6f77b5e8800000000b61df3e1e49cace800000001004934dad19175d <|
  consChunk 288 0x8000000001b9ddcd427caf7480000000035203751b2c060480000000011c8af48c24d307 <|
  consChunk 288 0x800000000203e3656ddc6bc9800000000027ca0b5b12a1df8000000002704f49b39fb30b <|
  consChunk 288 0x8000000000ae429d3942b97380000000016e06107abb86fd8000000000805ae967c30e49 <|
  consChunk 288 0x80000000001bfec0f9cf14668000000000e8853ba63061b0800000000017db6dbb4e8611 <|
  consChunk 288 0x800000000000006192e514b680000000001c07b0562e23928000000000ab08a4b907f283 <|
  0x800000000009e8c438af33f380000000000a099166722019800000000000000051a9f38e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3310` pass. -/
theorem node3310_first : firstCheck 3310 node3310 = true := by
  cega

/-- The fields `13` to `24` of the node `3310` pass. -/
theorem node3310_second : fieldsCheck 13 12 3310 node3310 = true := by
  cega

/-- The stored value of the node `3311`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3311 : ℕ :=
  consChunk 288 0x80000000000005d04e2ae22b80000000000017e81f2fd4207fffffffffffeb10f2ae4bde <|
  consChunk 288 0x80000000000003d0e337a8ce7ffffffffffff91f8ec18d497ffffffffffffe76a7264b16 <|
  consChunk 288 0x7ffffffffffffcbdeef0ee02800000000000014c64fcfcc87fffffffffffffd951474526 <|
  consChunk 288 0x800000000000000672903c8b7fffffffffffffde1361dbde80000000000001ffde7a8b34 <|
  consChunk 288 0x7ffffffffffffe695f512f297fffffffffffff9a48985ad780000000000001560c348895 <|
  consChunk 288 0x8000000000000061648ce31580000000000000781e78f325800000000000004f725dc867 <|
  consChunk 288 0x800000000000002315bce33f8000000000000055c099be2f7fffffffffffffd8238d0d7c <|
  consChunk 288 0x800000000000001233c1b7927ffffffffffffff7d95011ab7ffffffffffffed3e5cc4916 <|
  consChunk 288 0x80000002974fb9e1c96336b380000002e370548b20268631800000000000004bb7361834 <|
  consChunk 288 0x8000000045813adb79910f80800000005af1cf0e5838226a80000000dd746e95e3276fc1 <|
  consChunk 288 0x8000000002ab89dcfc29fa6a8000000017647f2ab1e6c4fc8000000031cd20aacf370538 <|
  consChunk 288 0x8000000004fd346250cf8e0d800000000b716ba584879c5980000000100813732f83ae5e <|
  consChunk 288 0x8000000001bcc80b5c6372df80000000034df09f112e3e9580000000011fc67291c2d4f2 <|
  consChunk 288 0x8000000002077dfd4518fa3c800000000027773556b3fe0b800000000273b03ad617519a <|
  consChunk 288 0x8000000000ade9a9899f289e80000000016f48edcf6abce280000000008129a3b605583d <|
  consChunk 288 0x80000000001b85a5e1d7f6d38000000000e93cf79299960c800000000017b6f601988330 <|
  consChunk 288 0x800000000000005f34768fee80000000001b2ed4378092368000000000ac217da1225cd7 <|
  0x800000000009eec9e280fd6480000000000a0f5a33a9d8d08000000000000000506c76e4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3311` pass. -/
theorem node3311_first : firstCheck 3311 node3311 = true := by
  cega

/-- The fields `13` to `24` of the node `3311` pass. -/
theorem node3311_second : fieldsCheck 13 12 3311 node3311 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
