/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0952
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7712` to `7719` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7712` to `7719`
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

* `node7712` to `node7719`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7712_first`, `_second` to `node7719_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7712`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7712 : ℕ :=
  consChunk 288 0x80000000000000c55388ef9480000000000000d13e6424b87fffffffffffff38dd1fe0fe <|
  consChunk 288 0x800000000000007634a5cf047fffffffffffff6f41d351367fffffffffffff565dbb2ffb <|
  consChunk 288 0x7fffffffffffffc2518b3a8f800000000000001cb3ff2c617fffffffffffffabc69eb1c4 <|
  consChunk 288 0x8000000000000011e13d89327fffffffffffffde1c3bf84d800000000000002c7d868c77 <|
  consChunk 288 0x7fffffffffffffe4d3dbf1077fffffffffffffe8c81c90c3800000000000001d3ec644b7 <|
  consChunk 288 0x7ffffffffffffff5e346ceac80000000000000194d2ef14880000000000000021dd02533 <|
  consChunk 288 0x7ffffffffffffffce2ae396e800000000000000f87765c6d7ffffffffffffff22175edd8 <|
  consChunk 288 0x7ffffffffffffff7e1c151467ffffffffffffffec6e988cc7ffffffffffffff30e63aa13 <|
  consChunk 288 0x8000000551e2de3bd480a52280000005524ba20bbb7304038000000000000000958c24ac <|
  consChunk 288 0x800000018a77c1f7ab4e31db800000028493c609488831ba80000004323613faf87bf8a4 <|
  consChunk 288 0x800000000dcac82524a5a086800000007fdc441f5d16911180000000f18e63fcab26af2e <|
  consChunk 288 0x800000001a2b246395107f94800000002eaed8b3c3d3e632800000004f00c3a8eeb00eca <|
  consChunk 288 0x8000000006fce07745f40813800000001037ecf3ff61586980000000088c67711c3cba4f <|
  consChunk 288 0x800000000cc6e8e34ca418238000000000a1f22e7dbb5671800000000e399fa14cf1d6a8 <|
  consChunk 288 0x800000000459825963cab12f80000000061ecb37513956df80000000016a717b1d675b3f <|
  consChunk 288 0x800000000015b7d0de0a28c48000000004592152f6eea753800000000053802f3ca13b81 <|
  consChunk 288 0x8000000000000000255bb0b280000000000b669781e0b1fc80000000020c89854995d60e <|
  0x8000000000094237eb51dce280000000000941c3c6962b36800000000000000002d39ef4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7712` pass. -/
theorem node7712_first : firstCheck 7712 node7712 = true := by
  cega

/-- The fields `13` to `24` of the node `7712` pass. -/
theorem node7712_second : fieldsCheck 13 12 7712 node7712 = true := by
  cega

/-- The stored value of the node `7713`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7713 : ℕ :=
  consChunk 288 0x80000000000000c2a453a30480000000000000ce089a95f87fffffffffffff3c44a8fec9 <|
  consChunk 288 0x8000000000000075706a1f077fffffffffffff706d8597237fffffffffffff582bb4a540 <|
  consChunk 288 0x7fffffffffffffc2d73a33d1800000000000001c84fa0b3e7fffffffffffffac4ec1f929 <|
  consChunk 288 0x8000000000000011a5687e317fffffffffffffde8ad9d07f800000000000002bfb2cebef <|
  consChunk 288 0x7fffffffffffffe5095e58077fffffffffffffe8f4a16497800000000000001cefe5f5ed <|
  consChunk 288 0x7ffffffffffffff5e94169fa800000000000001927ba9ca0800000000000000215a1b19c <|
  consChunk 288 0x7ffffffffffffffce52c26c0800000000000000f7962f9c97ffffffffffffff2328a8eea <|
  consChunk 288 0x7ffffffffffffff80a18ba667ffffffffffffffec3b838ba7ffffffffffffff3278fa1ff <|
  consChunk 288 0x800000054d265e27cb47104c800000054cb994549ebfeec78000000000000000976f2254 <|
  consChunk 288 0x800000018a818f6b3345f8098000000283c74ce3df199744800000042f8246eebc78faed <|
  consChunk 288 0x800000000dce8941fb27d9c180000000800360bd7dd919cb80000000f1d18b280109403e <|
  consChunk 288 0x800000001a16e2a6ad48e032800000002e99a4f81cac980b800000004eff3550387caf54 <|
  consChunk 288 0x8000000006f3be78efae32de80000000102df7f154f1846b800000000885e734a8210a27 <|
  consChunk 288 0x800000000cc8ecbc85bda31b8000000000a09e49c7a04106800000000e36cb1f25611c7c <|
  consChunk 288 0x80000000045dddb82a91da16800000000624b9193170080e80000000016c4c5c6185ad51 <|
  consChunk 288 0x8000000000163de8d69c83ea80000000045ee4a8c7654fa5800000000054ddcb9dfe27ae <|
  consChunk 288 0x8000000000000000253ae1ca80000000000b74bf1f61290f80000000020d1a919c3fc419 <|
  0x8000000000093bfa7ad9e7d18000000000093b8627c49b07800000000000000002d1012a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7713` pass. -/
theorem node7713_first : firstCheck 7713 node7713 = true := by
  cega

/-- The fields `13` to `24` of the node `7713` pass. -/
theorem node7713_second : fieldsCheck 13 12 7713 node7713 = true := by
  cega

/-- The stored value of the node `7714`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7714 : ℕ :=
  consChunk 288 0x80000000000000bfea66877380000000000000cac99c99037fffffffffffff3fb2f78c12 <|
  consChunk 288 0x8000000000000074a5f0aed67fffffffffffff71a220911a7fffffffffffff5a042e2c8d <|
  consChunk 288 0x7fffffffffffffc35e87e759800000000000001c54f521bc7fffffffffffffacda22f36a <|
  consChunk 288 0x80000000000000116828406b7fffffffffffffdefb74e818800000000000002b77514b8b <|
  consChunk 288 0x7fffffffffffffe5410f2d1a7fffffffffffffe922370782800000000000001c9e8d2c2f <|
  consChunk 288 0x7ffffffffffffff5ef7d43d1800000000000001900b7c28980000000000000020d73b9d0 <|
  consChunk 288 0x7ffffffffffffffce8577486800000000000000f6b69b64f7ffffffffffffff244908f59 <|
  consChunk 288 0x7ffffffffffffff8323ecd5d7ffffffffffffffec0df41cb7ffffffffffffff340540c3e <|
  consChunk 288 0x80000005485bfbfa440f37a680000005471c14ca41142090800000000000000099939f8f <|
  consChunk 288 0x800000018a85c45ea3ba68638000000282f1c763e3a3f2fc800000042cc15084033a5da6 <|
  consChunk 288 0x800000000dd2408a60ff20e0800000008029d342b7f4579480000000f21203963124217c <|
  consChunk 288 0x800000001a027f2825be110a800000002e848462609ae563800000004efdad074931e00e <|
  consChunk 288 0x8000000006ea8ad2c6f6b29280000000102396e6c21c42d180000000087f49fe2894a82a <|
  consChunk 288 0x800000000cca9252a156967f80000000009f49b7211b26a3800000000e337ca08bd63d03 <|
  consChunk 288 0x80000000046245d773ed5f9680000000062a7954167db59380000000016e2badb5b5c6c6 <|
  consChunk 288 0x800000000016c567d7468828800000000464be17c9a40e11800000000056393ce60c7e52 <|
  consChunk 288 0x8000000000000000251aee4c80000000000b857db1230e9980000000020dceeb98454e34 <|
  0x80000000000935ad28025bc18000000000093538a4e19c0d800000000000000002ce5d7b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7714` pass. -/
theorem node7714_first : firstCheck 7714 node7714 = true := by
  cega

/-- The fields `13` to `24` of the node `7714` pass. -/
theorem node7714_second : fieldsCheck 13 12 7714 node7714 = true := by
  cega

/-- The stored value of the node `7715`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7715 : ℕ :=
  consChunk 288 0x80000000000000bd268b354c80000000000000c78240d4bc7fffffffffffff432740fa82 <|
  consChunk 288 0x8000000000000073d59b0ba17fffffffffffff72df2704257fffffffffffff5be686725a <|
  consChunk 288 0x7fffffffffffffc3e725ced5800000000000001c240c663a7fffffffffffffad6873aa55 <|
  consChunk 288 0x800000000000001129a28be27fffffffffffffdf6dcccc54800000000000002af241881d <|
  consChunk 288 0x7fffffffffffffe57ad0ba367fffffffffffffe950d18050800000000000001c4ae94580 <|
  consChunk 288 0x7ffffffffffffff5f5f2d4278000000000000018d8381b9480000000000000020546337f <|
  consChunk 288 0x7ffffffffffffffcec3806ec800000000000000f5d98562d7ffffffffffffff2577fe6ed <|
  consChunk 288 0x7ffffffffffffff85a16ce9c7ffffffffffffffebe6f2ff17ffffffffffffff3589b42c6 <|
  consChunk 288 0x8000000543840ffc57b81e1d800000054173791c24632b9980000000000000009be8f344 <|
  consChunk 288 0x800000018a8474acb88319b28000000282135cd76a01beef8000000429f37640eb57f5d7 <|
  consChunk 288 0x800000000dd5ee94cb5dfa1d80000000804fa013b4403cc280000000f24fd606eb471b9b <|
  consChunk 288 0x8000000019edffecb2eee16e800000002e6f7c66926b5c25800000004efc2f764ed2a4bf <|
  consChunk 288 0x8000000006e1462dd07ab612800000001018ced94a47fbcd800000000878925b0d2cfe94 <|
  consChunk 288 0x800000000ccbd925a9598f7f80000000009df48994cf2d57800000000e2fb5d4d73429cf <|
  consChunk 288 0x800000000466ba78cfb178248000000006300b3aeb2bbb538000000001700eda371757c6 <|
  consChunk 288 0x8000000000174e11906f539c80000000046aad6100cf75bf800000000057926ef3c8c156 <|
  consChunk 288 0x800000000000000024fbcf3780000000000b98a9e045c77480000000020ea5e6b5a20461 <|
  0x8000000000092f50064676ca8000000000092edb51750bad800000000000000002cbb3fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7715` pass. -/
theorem node7715_first : firstCheck 7715 node7715 = true := by
  cega

/-- The fields `13` to `24` of the node `7715` pass. -/
theorem node7715_second : fieldsCheck 13 12 7715 node7715 = true := by
  cega

/-- The stored value of the node `7716`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7716 : ℕ :=
  consChunk 288 0x80000000000000ba595a14ba80000000000000c43329aaf77fffffffffffff46a0ed153e <|
  consChunk 288 0x8000000000000072ffaa134d7fffffffffffff74244016e67fffffffffffff5dd245bedf <|
  consChunk 288 0x7fffffffffffffc470de5d5a800000000000001bf25225277fffffffffffffadf981e420 <|
  consChunk 288 0x8000000000000010e9f3ae4a7fffffffffffffdfe1b0dde8800000000000002a6c3695e7 <|
  consChunk 288 0x7fffffffffffffe5b6903d9f7fffffffffffffe9806780b1800000000000001bf51b1513 <|
  consChunk 288 0x7ffffffffffffff5fca19d178000000000000018ae454cb78000000000000001fd1b7da6 <|
  consChunk 288 0x7ffffffffffffffcf0d37d8f800000000000000f4ff3f2cc7ffffffffffffff26b53893f <|
  consChunk 288 0x7ffffffffffffff8818945ab7ffffffffffffffebc75f29a7ffffffffffffff3705706b5 <|
  consChunk 288 0x800000053e9ecdbbafe20337800000053bbff56a0a42f31e80000000000000009e6024c8 <|
  consChunk 288 0x800000018a7da3b947dccd6980000002812c1d55cc3a6115800000042718dcb2f3d16f19 <|
  consChunk 288 0x800000000dd9932ea5601b44800000008074c4b71d00f5e380000000f28affb288e091f0 <|
  consChunk 288 0x8000000019d968d95f4ccb14800000002e5a8f2c3dc04028800000004efabc86c1629c71 <|
  consChunk 288 0x8000000006d7f1156f8f3b4980000000100da365767ce2ee800000000871c216174a3c7b <|
  consChunk 288 0x800000000cccc0192d5ccaf980000000009c9eddf561f460800000000e2b776384b7886c <|
  consChunk 288 0x80000000046b3af9688741fe8000000006356e05d43469b2800000000171f50fec7a80c7 <|
  consChunk 288 0x800000000017d7b911efaf19800000000470b20b1e0bdc33800000000058e95ca61ed2aa <|
  consChunk 288 0x800000000000000024dd7da580000000000bae1cb6d0d7d580000000020f9eaaad50a00c <|
  0x80000000000928e31feeb6a6800000000009286e37d3e620800000000000000002c904c7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7716` pass. -/
theorem node7716_first : firstCheck 7716 node7716 = true := by
  cega

/-- The fields `13` to `24` of the node `7716` pass. -/
theorem node7716_second : fieldsCheck 13 12 7716 node7716 = true := by
  cega

/-- The stored value of the node `7717`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7717 : ℕ :=
  consChunk 288 0x80000000000000b7832a612380000000000000c0dcb46de17fffffffffffff4a1fa61ba8 <|
  consChunk 288 0x80000000000000722432f4337fffffffffffff75714381087fffffffffffff5fc72bb368 <|
  consChunk 288 0x7fffffffffffffc4fb9d5891800000000000001bbfcbc1487fffffffffffffae8d40711d <|
  consChunk 288 0x8000000000000010a92b1d827fffffffffffffe05705df9d8000000000000029e54d6683 <|
  consChunk 288 0x7fffffffffffffe5f449eeec7fffffffffffffe9b0f30fbe800000000000001b9d32423f <|
  consChunk 288 0x7ffffffffffffff60392b561800000000000001882de2e658000000000000001f4f97c75 <|
  consChunk 288 0x7ffffffffffffffcf62c5dc7800000000000000f427637647ffffffffffffff2800a3411 <|
  consChunk 288 0x7ffffffffffffff8a885855f7ffffffffffffffebafde1297ffffffffffffff38782a201 <|
  consChunk 288 0x8000000539ac3dc056d745378000000536019682d783d3db8000000000000000a0ecbecb <|
  consChunk 288 0x800000018a7141ce5ae6105b80000002803bfdc3f9e7bd7580000004243181b30312d0ad <|
  consChunk 288 0x800000000ddd2d4ce4e944628000000080993742da8aed3280000000f2c370c70262d40a <|
  consChunk 288 0x8000000019c4bb7f477494bf800000002e45bb6adcf076b1800000004ef94f317c598b12 <|
  consChunk 288 0x8000000006ce8bec299443958000000010021679d574c19680000000086ada22aaab2e11 <|
  consChunk 288 0x800000000ccd4556496e660f80000000009b48d1925cbb51800000000e26c0b42690b64a <|
  consChunk 288 0x80000000046fc6489ca5f75580000000063aa0c7a75757cb800000000173dd3143c629cf <|
  consChunk 288 0x800000000018624094b31223800000000476cb6177fb7d7380000000005a3e0c7e878823 <|
  consChunk 288 0x800000000000000024bff2c980000000000bc5b3a0685b4c800000000210b83227b99aba <|
  0x800000000009226685fe3ea780000000000921f1690dad00800000000000000002c64ff2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7717` pass. -/
theorem node7717_first : firstCheck 7717 node7717 = true := by
  cega

/-- The fields `13` to `24` of the node `7717` pass. -/
theorem node7717_second : fieldsCheck 13 12 7717 node7717 = true := by
  cega

/-- The stored value of the node `7718`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7718 : ℕ :=
  consChunk 288 0x80000000000000b4a41071d380000000000000bd7ef7a5c67fffffffffffff4da35a62be <|
  consChunk 288 0x8000000000000071431dd1347fffffffffffff76c63afcbe7fffffffffffff61c530d6e6 <|
  consChunk 288 0x7fffffffffffffc58770fcb3800000000000001b8c7143e97fffffffffffffaf23c86034 <|
  consChunk 288 0x8000000000000010674aedde7fffffffffffffe0cdc6ce2580000000000000295d85dff4 <|
  consChunk 288 0x7fffffffffffffe63409975c7fffffffffffffe9e2717dea800000000000001b432c8f5a <|
  consChunk 288 0x7ffffffffffffff60ad937f9800000000000001855f67ec08000000000000001ece9e11e <|
  consChunk 288 0x7ffffffffffffffcfc41d02d800000000000000f350cfec27ffffffffffffff295a664f3 <|
  consChunk 288 0x7ffffffffffffff8cf01d0877ffffffffffffffeba0d71357ffffffffffffff39e231f2a <|
  consChunk 288 0x8000000534ac40bb307d474d80000005303844c76c9b97f88000000000000000a38510d0 <|
  consChunk 288 0x800000018a5f2daa462d4d5d800000027f42d9d701d0794f80000004213d3f3261b05af2 <|
  consChunk 288 0x800000000de0bb2b206319fd8000000080bce76304e75daf80000000f2f90dba639c7a51 <|
  consChunk 288 0x8000000019aff768b6eda1e5800000002e30fd04a6a05d20800000004ef7de5dc11d988a <|
  consChunk 288 0x8000000006c516e941dc597e800000000ff628751bc8b1de800000000863dab7e2cac168 <|
  consChunk 288 0x800000000ccd6658d38308b1800000000099f278b0d71c68800000000e2190037edc6f6d <|
  consChunk 288 0x8000000004745af0bb5c62c280000000063fa26c53391b34800000000175c5d44dd62d56 <|
  consChunk 288 0x800000000018ed96cfe6a8f780000000047cf8805050617f80000000005b908b0627c7f6 <|
  consChunk 288 0x800000000000000024a327f080000000000bdf50e4c200a3800000000211f15277be20b6 <|
  0x8000000000091bda4af654718000000000091b64f7afe459800000000000000002c39593

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7718` pass. -/
theorem node7718_first : firstCheck 7718 node7718 = true := by
  cega

/-- The fields `13` to `24` of the node `7718` pass. -/
theorem node7718_second : fieldsCheck 13 12 7718 node7718 = true := by
  cega

/-- The stored value of the node `7719`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7719 : ℕ :=
  consChunk 288 0x80000000000000b1bbeaa92480000000000000ba19d0c91c7fffffffffffff512c2f2070 <|
  consChunk 288 0x80000000000000705c2e58be7fffffffffffff782358a7aa7fffffffffffff63cc7b9988 <|
  consChunk 288 0x7fffffffffffffc61483a94b800000000000001b582fd6587fffffffffffffafbd51d3fc <|
  consChunk 288 0x8000000000000010244a46ae7fffffffffffffe14600d17f8000000000000028d4c82014 <|
  consChunk 288 0x7fffffffffffffe675e79a677fffffffffffffea14e2a596800000000000001ae6f931cd <|
  consChunk 288 0x7ffffffffffffff612907d378000000000000018277911588000000000000001e4f98c40 <|
  consChunk 288 0x7ffffffffffffffd031000ee800000000000000f279c6a6d7ffffffffffffff2ac2d78e0 <|
  consChunk 288 0x7ffffffffffffff8f4fa158b7ffffffffffffffeb9a7ae2a7ffffffffffffff3b4458ab8 <|
  consChunk 288 0x800000052f9e9b80aa50841f800000052a63cf1544838b578000000000000000a621d27b <|
  consChunk 288 0x800000018a4739ee086cda7d800000027e407baa0ffd97bc800000041e3bd5f95da85437 <|
  consChunk 288 0x800000000de43a929db696a08000000080dfc0c3fc337cdd80000000f32bb32e7a26d9d9 <|
  consChunk 288 0x80000000199b1ad56010b202800000002e1c4e3c51562d5c800000004ef65ea06bf23263 <|
  consChunk 288 0x8000000006bb921fc9a0ee47800000000fe9d8a0e420251b80000000085cc394f301b6c2 <|
  consChunk 288 0x800000000ccd2025a21ec5cf8000000000989bd712cd9a5f800000000e1be2c1e5ad96cc <|
  consChunk 288 0x800000000478f730a54cf16c80000000064471c0b4b715ec800000000177ad50d3649672 <|
  consChunk 288 0x80000000001979b27dec7855800000000483386ba17c69e480000000005ce0e43e0c887c <|
  consChunk 288 0x80000000000000002487168180000000000bfada88fc37d080000000021348caf3bfeee7 <|
  0x800000000009153e8508e7ef80000000000914c8f9f89b0f800000000000000002c0d5c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7719` pass. -/
theorem node7719_first : firstCheck 7719 node7719 = true := by
  cega

/-- The fields `13` to `24` of the node `7719` pass. -/
theorem node7719_second : fieldsCheck 13 12 7719 node7719 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
