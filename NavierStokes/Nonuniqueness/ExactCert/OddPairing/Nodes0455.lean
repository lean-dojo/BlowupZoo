/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0443
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3640` to `3647` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3640` to `3647`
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

* `node3640` to `node3647`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3640_first`, `_second` to `node3647_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3640`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3640 : ℕ :=
  consChunk 288 0x800000000000034560047e7f800000000000039a785b29a97ffffffffffffc7bed60059b <|
  consChunk 288 0x8000000000000182d5168be87ffffffffffffe078a2c5e017ffffffffffffd71e6ff6ffb <|
  consChunk 288 0x7fffffffffffff1c7b56c2fd800000000000005cbd4e99b77ffffffffffffee6e05326de <|
  consChunk 288 0x800000000000004f028dd2c07fffffffffffff766a68e7a080000000000000b65c197dd4 <|
  consChunk 288 0x7fffffffffffffa0f1070f257fffffffffffffb67848c9fc8000000000000067f8e82035 <|
  consChunk 288 0x7fffffffffffffe49c6a8bcd800000000000005766e2cbb28000000000000018458b3d17 <|
  consChunk 288 0x7ffffffffffffff9cec56b60800000000000003083fff2c97fffffffffffffca9f5216a5 <|
  consChunk 288 0x7fffffffffffffd73467dfcb7fffffffffffffff9939efd67fffffffffffffcf2e931ba4 <|
  consChunk 288 0x8000000641d92e8bf20603e1800000064e8ed8c7c85a73b9800000000000000119fbb0a0 <|
  consChunk 288 0x800000016d315cf0b433592f800000029019e51c5a016db080000004a6af3aa179d92990 <|
  consChunk 288 0x800000000c4f7a692cd931b98000000070b93c6194d0a90880000000d23dc68d0ca8a949 <|
  consChunk 288 0x800000001e3219e246f4a2378000000033c3cb58971d5fc2800000004da12d443b8f372e <|
  consChunk 288 0x800000000941d0458813cac18000000010c0dbe0e41dba7680000000096d3fb4a1a5b3f1 <|
  consChunk 288 0x8000000009e047f87d878ff98000000000daa2a0083f0f5a800000000ce02f18aad45175 <|
  consChunk 288 0x8000000003327d7ed04a138f8000000003c7d41875f2bd178000000001154fdf65459bca <|
  consChunk 288 0x80000000001f28a2a7ace6e3800000000420fa1714f3a1f1800000000033301d68dc8c96 <|
  consChunk 288 0x80000000000000003642ff6e80000000000bdd7cfe92f29d800000000322ece48634fdfb <|
  0x80000000000beddb1e4a32cc80000000000bee7a582eb7878000000000000000033592c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3640` pass. -/
theorem node3640_first : firstCheck 3640 node3640 = true := by
  cega

/-- The fields `13` to `24` of the node `3640` pass. -/
theorem node3640_second : fieldsCheck 13 12 3640 node3640 = true := by
  cega

/-- The stored value of the node `3641`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3641 : ℕ :=
  consChunk 288 0x80000000000003399cc2d4d9800000000000038bf0312d617ffffffffffffc8af6b89144 <|
  consChunk 288 0x800000000000017ebdc2de3e7ffffffffffffe0d15eabed57ffffffffffffd79f2e6d2cc <|
  consChunk 288 0x7fffffffffffff1f6b14c264800000000000005ba222561b7ffffffffffffeea06315f8a <|
  consChunk 288 0x800000000000004e15b910647fffffffffffff784c28844280000000000000b3d701dba0 <|
  consChunk 288 0x7fffffffffffffa1dc26f5ca7fffffffffffffb790941bdd8000000000000066bfef330e <|
  consChunk 288 0x7fffffffffffffe4e9e3b67e8000000000000056b1025bf18000000000000018154d9cc2 <|
  consChunk 288 0x7ffffffffffffff9d232020e800000000000002ff2e9edb77fffffffffffffcafdae2e0f <|
  consChunk 288 0x7fffffffffffffd7fbb4a3977fffffffffffffff9e7913977fffffffffffffcffac86ab5 <|
  consChunk 288 0x8000000640dbad08c08a8cde800000064cf35e83b4c4810e800000000000000102ea4a24 <|
  consChunk 288 0x800000016e557d44b0a50a8d800000029144c266a95ef4b580000004a713884571ffe3e7 <|
  consChunk 288 0x800000000c525e6316735e2c8000000070eb0b2153d7296e80000000d2f24078da7147bf <|
  consChunk 288 0x800000001e34286f1ca8f7d88000000033ab777d34095752800000004d8c298245f0b5ce <|
  consChunk 288 0x80000000093fbf360d295dec8000000010d721df4707a2c5800000000973f33dc6330d80 <|
  consChunk 288 0x8000000009ef1c96b39a639f8000000000d9b85a3b0bfedd800000000cf724b84bc649fd <|
  consChunk 288 0x80000000032fb23a9080c8748000000003cecb55adbe3c328000000001166df21cf29be3 <|
  consChunk 288 0x80000000001f691040ff2a17800000000418d812936eda1b8000000000337d7f13a5da49 <|
  consChunk 288 0x800000000000000035b2e3c980000000000c45729b2f218080000000031e7987d0fc60b3 <|
  0x80000000000be9fa5f8b013580000000000bea952e2d3e5b80000000000000000334df7d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3641` pass. -/
theorem node3641_first : firstCheck 3641 node3641 = true := by
  cega

/-- The fields `13` to `24` of the node `3641` pass. -/
theorem node3641_second : fieldsCheck 13 12 3641 node3641 = true := by
  cega

/-- The stored value of the node `3642`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3642 : ℕ :=
  consChunk 288 0x800000000000032dd6a9bd6f800000000000037d69ff5ebb7ffffffffffffc99fbc26d34 <|
  consChunk 288 0x800000000000017aa19b25577ffffffffffffe12a8c2ae587ffffffffffffd82052e2dc6 <|
  consChunk 288 0x7fffffffffffff225957744f800000000000005a8715e7787ffffffffffffeed2d26e446 <|
  consChunk 288 0x800000000000004d26e7f6407fffffffffffff7a2f48ff7a80000000000000b152aea13b <|
  consChunk 288 0x7fffffffffffffa2ca917f847fffffffffffffb8a96c807d80000000000000658397b507 <|
  consChunk 288 0x7fffffffffffffe5371416ac8000000000000055f970dda08000000000000017e4db384e <|
  consChunk 288 0x7ffffffffffffff9d60b2b2b800000000000002f63e91cd27fffffffffffffcb5c2f7d45 <|
  consChunk 288 0x7fffffffffffffd8c2cf04dc7fffffffffffffffa3b4ae7b7fffffffffffffd0c441a6a4 <|
  consChunk 288 0x800000063fd7b2d618086cc8800000064b52c45727ddb41b8000000000000000eca2e76f <|
  consChunk 288 0x800000016f787788f01d851a80000002926b96af5121d17d80000004a77115ac93bd9eef <|
  consChunk 288 0x800000000c5563da7e26366280000000711df2e105f2555680000000d3a77bfd47b6f1da <|
  consChunk 288 0x800000001e3556ac8931b01b800000003392909a9ecd62a4800000004d77a35f888d0f7b <|
  consChunk 288 0x80000000093d9afff25696798000000010ed06a749f83d8680000000097a53cde51e1145 <|
  consChunk 288 0x8000000009fe2fdece849bb68000000000d8be28de674d3e800000000d0e3ac8ca2ccf52 <|
  consChunk 288 0x80000000032d36e29854cdaf8000000003d5d42c9c3daec7800000000117b56b2c20e8a6 <|
  consChunk 288 0x80000000001fa8358f20332c800000000410c985d8bb815d800000000033cf60a217a9f5 <|
  consChunk 288 0x80000000000000003526434880000000000caf455aa43f4b800000000319c48f6e7e14da <|
  0x80000000000be613039042cb80000000000be6a9716fd92a800000000000000003342062

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3642` pass. -/
theorem node3642_first : firstCheck 3642 node3642 = true := by
  cega

/-- The fields `13` to `24` of the node `3642` pass. -/
theorem node3642_second : fieldsCheck 13 12 3642 node3642 = true := by
  cega

/-- The stored value of the node `3643`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3643 : ℕ :=
  consChunk 288 0x80000000000003220e5f032a800000000000036ee66fed917ffffffffffffca8fbd9f637 <|
  consChunk 288 0x800000000000017680fa13077ffffffffffffe18423cf43f7ffffffffffffd8a1d45be08 <|
  consChunk 288 0x7fffffffffffff2545df651b80000000000000596c3f07317ffffffffffffef054f35957 <|
  consChunk 288 0x800000000000004c36487ffa7fffffffffffff7c1381996580000000000000aecf6a8ffd <|
  consChunk 288 0x7fffffffffffffa3bc2b3c777fffffffffffffb9c2c746ba80000000000000644417fbd9 <|
  consChunk 288 0x7fffffffffffffe584024c0f80000000000000554032cd6e8000000000000017b435c9a2 <|
  consChunk 288 0x7ffffffffffffff9da566213800000000000002ed6f9d88f7fffffffffffffcbbad53785 <|
  consChunk 288 0x7fffffffffffffd9898368367fffffffffffffffa90120737fffffffffffffd18ae5a402 <|
  consChunk 288 0x800000063ecd530fa2c8ef918000000649ad1c8c07ca84268000000000000000d70d87da <|
  consChunk 288 0x80000001709a493faadd468e80000002938e63a700e5917380000004a7c7ef41dd6e17a7 <|
  consChunk 288 0x800000000c588b8b39dde26b800000007151f7c8a688230e80000000d45d794711b91687 <|
  consChunk 288 0x800000001e35a69ed5faa5748000000033791f41af278d05800000004d63a335b6a8b034 <|
  consChunk 288 0x80000000093b6426d9671c9480000000110285b822473a5e8000000009806093e0926738 <|
  consChunk 288 0x800000000a0d80992c0dc8498000000000d7b489ae396d62800000000d256d1d1a224af3 <|
  consChunk 288 0x80000000032b0cc49dd421e18000000003dcee3d723e051a8000000001192641b1ddacd0 <|
  consChunk 288 0x80000000001fe65567d58a79800000000408d2685396cfa88000000000342590b663c1a9 <|
  consChunk 288 0x8000000000000000349d0b9280000000000d1a97455d8b07800000000314d07779ed81a8 <|
  0x80000000000be2251c7dec0280000000000be2b734081907800000000000000003335594

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3643` pass. -/
theorem node3643_first : firstCheck 3643 node3643 = true := by
  cega

/-- The fields `13` to `24` of the node `3643` pass. -/
theorem node3643_second : fieldsCheck 13 12 3643 node3643 = true := by
  cega

/-- The stored value of the node `3644`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3644 : ℕ :=
  consChunk 288 0x800000000000031644a1472c800000000000036066476b167ffffffffffffcb7f6425f05 <|
  consChunk 288 0x80000000000001725c4b57807ffffffffffffe1de1cf8efc7ffffffffffffd923a888c34 <|
  consChunk 288 0x7fffffffffffff28306132fc800000000000005851b846b47ffffffffffffef37d484d1d <|
  consChunk 288 0x800000000000004b440d99007fffffffffffff7df881dec080000000000000ac4d8a03eb <|
  consChunk 288 0x7fffffffffffffa4b0d1b9357fffffffffffffbadc987a21800000000000006301adb415 <|
  consChunk 288 0x7fffffffffffffe5d0b10792800000000000005485517fdc8000000000000017835d36a2 <|
  consChunk 288 0x7ffffffffffffff9df192e2e800000000000002e4c1badc57fffffffffffffcc199cf6a4 <|
  consChunk 288 0x7fffffffffffffda4f9ca3f57fffffffffffffffae72c6e07fffffffffffffd24e99994e <|
  consChunk 288 0x800000063dbc6b9d0cd490f3800000064802458b2f4391b38000000000000000c2119e3a <|
  consChunk 288 0x8000000171bade16c69c50558000000294ad0fee729c949680000004a817f632f6b8bf05 <|
  consChunk 288 0x800000000c5bd53df4d128fc80000000718715e7e3b355a980000000d5142c08d6a08a90 <|
  consChunk 288 0x800000001e3517787805417180000000335f27477ca65262800000004d502ada5e2931a5 <|
  consChunk 288 0x8000000009391b3c6445907380000000111798b3e487e18b80000000098617c61e91fdb4 <|
  consChunk 288 0x800000000a1d0cdfc2b8ef6d8000000000d69c1b3df33349800000000d3cb60cf3d85f5e <|
  consChunk 288 0x80000000032934af9d9272e18000000003e4192a4ed7d31a80000000011ac01eccb56efd <|
  consChunk 288 0x80000000002023b98ac20d2b800000000400f655835c6ae28000000000347fe569dc9337 <|
  consChunk 288 0x800000000000000034172aa180000000000d8716f2cb817280000000030f9fc1433584e4 <|
  0x80000000000bde308844aa1a80000000000bdebe53d4631a800000000000000003327f33

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3644` pass. -/
theorem node3644_first : firstCheck 3644 node3644 = true := by
  cega

/-- The fields `13` to `24` of the node `3644` pass. -/
theorem node3644_second : fieldsCheck 13 12 3644 node3644 = true := by
  cega

/-- The stored value of the node `3645`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3645 : ℕ :=
  consChunk 288 0x800000000000030a7a272ee98000000000000351ea4229027ffffffffffffcc6ea46d682 <|
  consChunk 288 0x800000000000016e33f549787ffffffffffffe2386f686de7ffffffffffffd9a5c588acb <|
  consChunk 288 0x7fffffffffffff2b1896510e8000000000000057379a86ee7ffffffffffffef6a5dc05a1 <|
  consChunk 288 0x800000000000004a50685d267fffffffffffff7fddfcb15e80000000000000a9cd5ccbf0 <|
  consChunk 288 0x7fffffffffffffa5a86383667fffffffffffffbbf6d470908000000000000061bc94b32c <|
  consChunk 288 0x7fffffffffffffe61d23f9728000000000000053c8d58f1d800000000000001752519522 <|
  consChunk 288 0x7ffffffffffffff9e457bb9c800000000000002dc34be07e7fffffffffffffcc78849990 <|
  consChunk 288 0x7fffffffffffffdb14e73df77fffffffffffffffb41c457d7fffffffffffffd30f458104 <|
  consChunk 288 0x800000063ca4ae6c1cd839eb800000064651f327cfebb9148000000000000000ad97859d <|
  consChunk 288 0x8000000172da124454f81a2c8000000295c76b1063e4a68580000004a860e7833fe1365d <|
  consChunk 288 0x800000000c5f3fe709e2680c8000000071bd4241aaa85dfa80000000d5cb7d08ce43de96 <|
  consChunk 288 0x800000001e33a60cb417326a800000003344a87bcac89cd3800000004d3d368c6277b735 <|
  consChunk 288 0x800000000936c0de7e77213880000000112c37a267718ccc80000000098b76c89a7da601 <|
  consChunk 288 0x800000000a2cd22bd143333c8000000000d5759a388915b1800000000d540e9f4b718681 <|
  consChunk 288 0x800000000327af030ead63848000000003eb549660a053aa80000000011c82682b689508 <|
  consChunk 288 0x80000000002060b0dec768438000000003f93898660d01b0800000000034de3bdda4feb9 <|
  consChunk 288 0x800000000000000033948ebd80000000000df47ea971253580000000030a34f70e6a47ec <|
  0x80000000000bda3500e31a4480000000000bdabe8ac12ba5800000000000000003319d5f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3645` pass. -/
theorem node3645_first : firstCheck 3645 node3645 = true := by
  cega

/-- The fields `13` to `24` of the node `3645` pass. -/
theorem node3645_second : fieldsCheck 13 12 3645 node3645 = true := by
  cega

/-- The stored value of the node `3646`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3646 : ℕ :=
  consChunk 288 0x80000000000002feaf806880800000000000034372f381fc7ffffffffffffcd5d759d860 <|
  consChunk 288 0x800000000000016a0843ddf07ffffffffffffe29314b52ec7ffffffffffffda282391c6a <|
  consChunk 288 0x7fffffffffffff2dfe4cc42f80000000000000561df6d43c7ffffffffffffef9ce7b2e25 <|
  consChunk 288 0x80000000000000495b81c8407fffffffffffff81c3b29ee580000000000000a74f20e40f <|
  consChunk 288 0x7fffffffffffffa6a2c7ad5d7fffffffffffffbd11714b98800000000000006074fe5f6f <|
  consChunk 288 0x7fffffffffffffe66964679580000000000000530ac19aa180000000000000172115027b <|
  consChunk 288 0x7ffffffffffffff9ea139870800000000000002d3c80484a7fffffffffffffccd78c1362 <|
  consChunk 288 0x7fffffffffffffdbd93481317fffffffffffffffba0cf6ac7fffffffffffffd3ccd83e1b <|
  consChunk 288 0x800000063b85b478ec384e4680000006449bc164787b8e6980000000000000009989d5e1 <|
  consChunk 288 0x8000000173f7b85870fe73328000000296dd36ab5174b7eb80000004a8a26b3885dd22ba <|
  consChunk 288 0x800000000c62c9f3bbd11ade8000000071f46d631eb4c99380000000d6834e18c6bfe93e <|
  consChunk 288 0x800000001e314dd52f5136a3800000003329a0473666f4ae800000004d2abf193ab0c5c1 <|
  consChunk 288 0x80000000093455b2ed9f2b148000000011405994d148454a8000000009907a87171c480b <|
  consChunk 288 0x800000000a3ccd81f21340558000000000d441d8b91f0515800000000d6b6efae1ba47eb <|
  consChunk 288 0x8000000003267bd1df2766438000000003f2a023e869c84780000000011e6c590abe513a <|
  consChunk 288 0x8000000000209d8c03e3ad258000000003f19c44266ae4118000000000354074caa56b1f <|
  consChunk 288 0x80000000000000003315267480000000000e6292fa33c7b380000000030492b612cbb105 <|
  0x80000000000bd63224c2058980000000000bd6b7772537f680000000000000000330b037

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3646` pass. -/
theorem node3646_first : firstCheck 3646 node3646 = true := by
  cega

/-- The fields `13` to `24` of the node `3646` pass. -/
theorem node3646_second : fieldsCheck 13 12 3646 node3646 = true := by
  cega

/-- The stored value of the node `3647`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3647 : ℕ :=
  consChunk 288 0x80000000000002f2e4ff360f800000000000033500ae1c6c7ffffffffffffce4bd2be460 <|
  consChunk 288 0x8000000000000165d95978187ffffffffffffe2ee095c3da7ffffffffffffdaaabe24868 <|
  consChunk 288 0x7fffffffffffff30e172759f800000000000005504d1f97d7ffffffffffffefcf715955b <|
  consChunk 288 0x800000000000004865762ef17fffffffffffff83a9794dd880000000000000a4d2f8eca8 <|
  consChunk 288 0x7fffffffffffffa79ff333a27fffffffffffffbe2c68195a800000000000005f2b0b84f5 <|
  consChunk 288 0x7fffffffffffffe6b5846dd580000000000000524b0e7b528000000000000016efacea75 <|
  consChunk 288 0x7ffffffffffffff9f04adc15800000000000002cb7a3a5387fffffffffffffcd36b6c5d2 <|
  consChunk 288 0x7fffffffffffffdc9c5cc3b77fffffffffffffffc04fd7477fffffffffffffd4874a9ca5 <|
  consChunk 288 0x800000063a5f167e1bf94aa48000000642df4c992e6bd11b800000000000000085d65328 <|
  consChunk 288 0x800000017513a143a5fb598c8000000297ee32cf6b384d2b80000004a8dc2854ed2ee3df <|
  consChunk 288 0x800000000c6671b50a50fcd580000000722c86f680003a4680000000d73b7f9dc3f450d4 <|
  consChunk 288 0x800000001e2e0a513d29e02980000000330e0bd605d8841b800000004d18bcc1ebcda3e1 <|
  consChunk 288 0x800000000931da611b54a76e800000001153f58718dd7fb08000000009951feffb066535 <|
  consChunk 288 0x800000000a4cfbb344084b658000000000d301b194bdd549800000000d82cf055380b1bc <|
  consChunk 288 0x8000000003259b11ce4eb2278000000003f9fb718b33402c8000000001207d2451268c10 <|
  consChunk 288 0x800000000020da98abca259b8000000003ea24543ab15b70800000000035a66ed0258ffc <|
  consChunk 288 0x80000000000000003298e09c80000000000ed1210e9f45408000000002febbbbe81d472b <|
  0x80000000000bd22791469dd780000000000bd2a8b653e20d8000000000000000032fb7da

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3647` pass. -/
theorem node3647_first : firstCheck 3647 node3647 = true := by
  cega

/-- The fields `13` to `24` of the node `3647` pass. -/
theorem node3647_second : fieldsCheck 13 12 3647 node3647 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
