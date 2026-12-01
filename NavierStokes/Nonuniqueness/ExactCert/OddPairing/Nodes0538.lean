/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0526
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4304` to `4311` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4304` to `4311`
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

* `node4304` to `node4311`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4304_first`, `_second` to `node4311_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4304`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4304 : ℕ :=
  consChunk 288 0x80000000000000ba71982220800000000000008e9dd3de497fffffffffffff9c7be79537 <|
  consChunk 288 0x80000000000000a3ccdf53ea7fffffffffffff43fe3d42897fffffffffffff3b42146004 <|
  consChunk 288 0x7fffffffffffffa6e2a5d9158000000000000027c6bb349d7fffffffffffff84bce35291 <|
  consChunk 288 0x80000000000000194f5d38d77fffffffffffffd85de2bb3e800000000000003cdd0eac6e <|
  consChunk 288 0x7fffffffffffffde900e54ee7ffffffffffffff2e893d449800000000000001eb3b500e6 <|
  consChunk 288 0x7ffffffffffffff2e190a53c800000000000002406d98be080000000000000080231b869 <|
  consChunk 288 0x7ffffffffffffffab73fb73a80000000000000180db8ecc97fffffffffffffe3cde8abcf <|
  consChunk 288 0x7ffffffffffffff38fc4aafa7ffffffffffffffda4694c277fffffffffffffe938a4caf8 <|
  consChunk 288 0x800000076bb796a79ec724f880000007c4d9c7d15ec7ac60800000000000000191fc6724 <|
  consChunk 288 0x80000001a67697da4d45283f80000002e0aeb351200ac0e8800000054b7801030b5c8c79 <|
  consChunk 288 0x800000000f60ff31d82f32b8800000008b9e1ce2855a87dd80000001004f5be74724b9d4 <|
  consChunk 288 0x800000001f0b33d1c3bb67b080000000370a3104cf9659bf800000005b0a7294fd62905b <|
  consChunk 288 0x800000000b0f09dc43ab67268000000012b5fd624733c03780000000094afa20f4bf755e <|
  consChunk 288 0x800000000ca288bb392040fd80000000008a39db7375b40b800000000ff2ab521dcf9a62 <|
  consChunk 288 0x8000000004a85fe7735e620e80000000047e7475e3f49de68000000001ffc4a3dfa32355 <|
  consChunk 288 0x800000000017994106397625800000000475eae6c82b11e3800000000035ba27ea694ca3 <|
  consChunk 288 0x80000000000000002272829c80000000000e99d03c871f598000000002a83b5d778dbb90 <|
  0x8000000000081624afeb193c8000000000081606e95c7dca800000000000000002973b7f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4304` pass. -/
theorem node4304_first : firstCheck 4304 node4304 = true := by
  cega

/-- The fields `13` to `24` of the node `4304` pass. -/
theorem node4304_second : fieldsCheck 13 12 4304 node4304 = true := by
  cega

/-- The stored value of the node `4305`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4305 : ℕ :=
  consChunk 288 0x80000000000000c780b5399a800000000000009db228062f7fffffffffffff8d5a68b862 <|
  consChunk 288 0x80000000000000a95f6ef8aa7fffffffffffff3ca008504f7fffffffffffff3178e80275 <|
  consChunk 288 0x7fffffffffffffa3c5e817718000000000000029119172b37fffffffffffff80c95ace6c <|
  consChunk 288 0x800000000000001a6b3c732a7fffffffffffffd66a37f58e800000000000003f5535085f <|
  consChunk 288 0x7fffffffffffffdd0edf97167ffffffffffffff1adf3a00e800000000000002050e1d9e8 <|
  consChunk 288 0x7ffffffffffffff263f0ed6c800000000000002552a6e1e380000000000000083ee1219c <|
  consChunk 288 0x7ffffffffffffffa98d9ca108000000000000018bccce1607fffffffffffffe31c3fb5d9 <|
  consChunk 288 0x7ffffffffffffff31be360b67ffffffffffffffd91c18fc07fffffffffffffe8a37ddf0e <|
  consChunk 288 0x8000000769fb650dd137870880000007c4877181a06737ec80000000000000019fec63c0 <|
  consChunk 288 0x80000001a494f54f2fd6441680000002de1722b214d07cda800000054889833f0414bf04 <|
  consChunk 288 0x800000000f53068fbd90f33c800000008b11cbd330dcfb0280000000ff21dcd076164637 <|
  consChunk 288 0x800000001eff99a17e904dfc8000000036f1dc3366e9595a800000005ace67fb27cae939 <|
  consChunk 288 0x800000000b0784859ecf298f8000000012ab8d9af94059c780000000094623b68e2010be <|
  consChunk 288 0x800000000c8e0105caf693ae8000000000890f013345cfa0800000000fe3d6c14ee42492 <|
  consChunk 288 0x80000000049fcfa96116cb7b80000000047493f94f1c3f168000000001fd2f3acb29d705 <|
  consChunk 288 0x8000000000175e4681606e658000000004727d666d73254780000000003537a678599f27 <|
  consChunk 288 0x8000000000000000228391db80000000000e881c33f798aa8000000002a9830810edcb57 <|
  0x80000000000817dacba059c780000000000817be2d3d53e080000000000000000297c781

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4305` pass. -/
theorem node4305_first : firstCheck 4305 node4305 = true := by
  cega

/-- The fields `13` to `24` of the node `4305` pass. -/
theorem node4305_second : fieldsCheck 13 12 4305 node4305 = true := by
  cega

/-- The stored value of the node `4306`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4306 : ℕ :=
  consChunk 288 0x80000000000000d48dc5082b80000000000000acca56f5157fffffffffffff7e3161cb79 <|
  consChunk 288 0x80000000000000aeec09cfa67fffffffffffff354912a3b37fffffffffffff27b5da42e7 <|
  consChunk 288 0x7fffffffffffffa0a985e9ad800000000000002a5ba3a3197fffffffffffff7cd8fc4983 <|
  consChunk 288 0x800000000000001b873571137fffffffffffffd475a148a98000000000000041ce5f310f <|
  consChunk 288 0x7fffffffffffffdb8f511fb67ffffffffffffff0738ec87b8000000000000021edc57661 <|
  consChunk 288 0x7ffffffffffffff1e7662c6280000000000000269bfab79e80000000000000087b21169f <|
  consChunk 288 0x7ffffffffffffffa7ab5d87e80000000000000196a527fb67fffffffffffffe26c5ee975 <|
  consChunk 288 0x7ffffffffffffff2a66951287ffffffffffffffd7f602ee27fffffffffffffe80e7a4b0f <|
  consChunk 288 0x800000076830d8fb68ebf45480000007c426d649e212fe048000000000000001ad915c62 <|
  consChunk 288 0x80000001a2b3436460c3514f80000002db7c49c2fe0bd92f80000005459172a1275f6b18 <|
  consChunk 288 0x800000000f4529ddf1a99473800000008a867473791563ce80000000fdf57b10e27f89f7 <|
  consChunk 288 0x800000001ef3c9307078c2e98000000036d97bcbb72da4cd800000005a92cd2620cae6df <|
  consChunk 288 0x800000000affe7f473a89e738000000012a0dddebae4f9378000000009413a05250b0c6b <|
  consChunk 288 0x800000000c796b3a3ad73cbf800000000087e78113a371c8800000000fd4c0180188ddd7 <|
  consChunk 288 0x80000000049764a03124c96a80000000046ad0cffd292a798000000001fa8d80a0e71de3 <|
  consChunk 288 0x80000000001728af97b0cfd380000000046f46687e5c2aae800000000034b8c9bfeb2a43 <|
  consChunk 288 0x80000000000000002294d8cb80000000000e77976ab1d26a8000000002aacb950f5e239e <|
  0x8000000000081987dbb2240f800000000008196c6729ab53800000000000000002984aea

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4306` pass. -/
theorem node4306_first : firstCheck 4306 node4306 = true := by
  cega

/-- The fields `13` to `24` of the node `4306` pass. -/
theorem node4306_second : fieldsCheck 13 12 4306 node4306 = true := by
  cega

/-- The stored value of the node `4307`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4307 : ℕ :=
  consChunk 288 0x80000000000000e1984eef5980000000000000bbe5de5fec7fffffffffffff6f014cb6f5 <|
  consChunk 288 0x80000000000000b472965ef37fffffffffffff2df99374187fffffffffffff1df943a539 <|
  consChunk 288 0x7fffffffffffff9d8d838636800000000000002ba4f0c7747fffffffffffff78ebcdedac <|
  consChunk 288 0x800000000000001ca33719127fffffffffffffd28035a14e8000000000000044487efffc <|
  consChunk 288 0x7fffffffffffffda11780c147fffffffffffffef3972bdee80000000000000238a457c82 <|
  consChunk 288 0x7ffffffffffffff16bee367a8000000000000027e2cbcf928000000000000008b6ef6def <|
  consChunk 288 0x7ffffffffffffffa5cd8721b800000000000001a1658111d7fffffffffffffe1be454a42 <|
  consChunk 288 0x7ffffffffffffff22f4fe2ab7ffffffffffffffd6d4a309c7fffffffffffffe779862590 <|
  consChunk 288 0x800000076657d3bbd24264a280000007c3b7d09dc45b86248000000000000001baeb2018 <|
  consChunk 288 0x80000001a0d17db360a1e6a980000002d8de24e880c1b73f80000005428fc1a3d74eeca5 <|
  consChunk 288 0x800000000f3767dcfe7dd8958000000089fc0d6767c1b59480000000fcca2e735327c3aa <|
  consChunk 288 0x800000001ee7bed1f2b698bd8000000036c1092ccf503c85800000005a5798a1780a1653 <|
  consChunk 288 0x800000000af834cc146b6493800000001295ec04d41a5fa380000000093c3bd68b0dde03 <|
  consChunk 288 0x800000000c64c8c6ea615578800000000086c34ea8c6045f800000000fc566a6d0819939 <|
  consChunk 288 0x80000000048f1fee5d8b10508000000004612b4ad6947aa68000000001f7e002aab2f8e9 <|
  consChunk 288 0x800000000016f831167def9580000000046c44173fb69c8c8000000000343db69dc1e7bd <|
  consChunk 288 0x800000000000000022a65b7e80000000000e67e8304247d88000000002ac13cceee2a4d0 <|
  0x8000000000081b2b852b68fe8000000000081b113c29bd2380000000000000000298c59f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4307` pass. -/
theorem node4307_first : firstCheck 4307 node4307 = true := by
  cega

/-- The fields `13` to `24` of the node `4307` pass. -/
theorem node4307_second : fieldsCheck 13 12 4307 node4307 = true := by
  cega

/-- The stored value of the node `4308`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4308 : ℕ :=
  consChunk 288 0x80000000000000ee9f96650780000000000000cb03f40a227fffffffffffff5fcae8b4c7 <|
  consChunk 288 0x80000000000000b9f2cd9bd87fffffffffffff26b1f49fcd7fffffffffffff1443b65b36 <|
  consChunk 288 0x7fffffffffffff9a7208398b800000000000002ced6a5a3c7fffffffffffff7501fc999d <|
  consChunk 288 0x800000000000001dbf2244ea7fffffffffffffd08a23237b8000000000000046c3685e91 <|
  consChunk 288 0x7fffffffffffffd89579563c7fffffffffffffedffb021ef80000000000000252634dcee <|
  consChunk 288 0x7ffffffffffffff0f190778d800000000000002927061cd28000000000000008f24ded07 <|
  consChunk 288 0x7ffffffffffffffa3f431bcb800000000000001ac0e0e88f7fffffffffffffe111f575d8 <|
  consChunk 288 0x7ffffffffffffff1b69833247ffffffffffffffd5b80b3067fffffffffffffe6e49701ff <|
  consChunk 288 0x80000007646fdee00fc0b60680000007c339e8ec945a25148000000000000001c7fcde5f <|
  consChunk 288 0x800000019eef7c26dce7d38680000002d63c7d3b5af4f01a800000053f841713892a3824 <|
  consChunk 288 0x800000000f29bdafc4c1e5488000000089727ed64fe29cd280000000fb9fd60fef3f14ef <|
  consChunk 288 0x800000001edb72ff5ed5cd308000000036a8778f0eaea9db800000005a1cb7619be7422d <|
  consChunk 288 0x800000000af06b8822bf8b3680000000128ab2fe3373f4a2800000000937268849487f2f <|
  consChunk 288 0x800000000c5019a2a1b7d88e800000000085a282409f8478800000000fb5c731258c7bc5 <|
  consChunk 288 0x80000000048701abd38752a6800000000457a389d18029288000000001f5269a65615db5 <|
  consChunk 288 0x800000000016cc776f50a35a800000000469740c550c21e9800000000033c6847aba5f32 <|
  consChunk 288 0x800000000000000022b81e1580000000000e58bfdd39ac668000000002ad5a56faabbd13 <|
  0x8000000000081cc5540223cd8000000000081cac3830c2ff800000000000000002993788

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4308` pass. -/
theorem node4308_first : firstCheck 4308 node4308 = true := by
  cega

/-- The fields `13` to `24` of the node `4308` pass. -/
theorem node4308_second : fieldsCheck 13 12 4308 node4308 = true := by
  cega

/-- The stored value of the node `4309`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4309 : ℕ :=
  consChunk 288 0x80000000000000fba2a4dcd180000000000000da239032507fffffffffffff508f304610 <|
  consChunk 288 0x80000000000000bf6c41a75e7fffffffffffff1f72cb2c767fffffffffffff0a95f5c8f9 <|
  consChunk 288 0x7fffffffffffff975759561a800000000000002e34f64a167fffffffffffff711bd63587 <|
  consChunk 288 0x800000000000001edacbd2d77fffffffffffffce93abcd2980000000000000493ed59287 <|
  consChunk 288 0x7fffffffffffffd71b8760c97fffffffffffffecc65a50a78000000000000026c156a33f <|
  consChunk 288 0x7ffffffffffffff0785c70e2800000000000002a688c729380000000000000092d41a54b <|
  consChunk 288 0x7ffffffffffffffa21f4bef4800000000000001b69e705de7fffffffffffffe067751b19 <|
  consChunk 288 0x7ffffffffffffff13c4a2efc7ffffffffffffffd4a016e7b7fffffffffffffe64faaaea3 <|
  consChunk 288 0x8000000762784cba6903165a80000007c2ac7459efb360b08000000000000001d4ccb857 <|
  consChunk 288 0x800000019d0cff91059b046880000002d396fad0d5a9e302800000053c6de985657e4fe5 <|
  consChunk 288 0x800000000f1c2771e95851cb8000000088e9a7a67d7f343a80000000fa76410fd89f4842 <|
  consChunk 288 0x800000001ecedbc39dded1bf80000000368fb64f57f0e23a8000000059e2105167d398a8 <|
  consChunk 288 0x800000000ae88c7cfee599d380000000127f2be547f8bdd1800000000931f68f3434abfa <|
  consChunk 288 0x800000000c3b5cd3b21ce1ef8000000000848542f2bd671a800000000fa5dce5087848b3 <|
  consChunk 288 0x80000000047f0947b7ef3bba80000000044e397fac38201b8000000001f260b6d1e5b4e0 <|
  consChunk 288 0x800000000016a52cfdcef326800000000466d37d4437f4cb8000000000335341ac9afe7c <|
  consChunk 288 0x800000000000000022ca24c280000000000e49dd092c37978000000002ae9dc7d26ff73c <|
  0x8000000000081e54c8eff7e78000000000081e3cdbf5930980000000000000000299a08a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4309` pass. -/
theorem node4309_first : firstCheck 4309 node4309 = true := by
  cega

/-- The fields `13` to `24` of the node `4309` pass. -/
theorem node4309_second : fieldsCheck 13 12 4309 node4309 = true := by
  cega

/-- The stored value of the node `4310`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4310 : ℕ :=
  consChunk 288 0x8000000000000108a060700080000000000000e943856e0f7fffffffffffff414f423fdd <|
  consChunk 288 0x80000000000000c4de6d325a7fffffffffffff183cc6278c7fffffffffffff00f0e3228b <|
  consChunk 288 0x7fffffffffffff943dcea49f800000000000002f7b737d217fffffffffffff6d39bcbeb3 <|
  consChunk 288 0x800000000000001ff601529d7fffffffffffffcc9d1dd4d0800000000000004bba7105a3 <|
  consChunk 288 0x7fffffffffffffd5a3dc68d47fffffffffffffeb8d8651a280000000000000285b6450e6 <|
  consChunk 288 0x7ffffffffffffff0006648f3800000000000002ba73c5d77800000000000000967d187a0 <|
  consChunk 288 0x7ffffffffffffffa04eaa87d800000000000001c115edff47fffffffffffffdfbecbb8ff <|
  consChunk 288 0x7ffffffffffffff0c0726e0a7ffffffffffffffd38c7e2dd7fffffffffffffe5bac43e30 <|
  consChunk 288 0x80000007607064d1bd3d0da880000007c20ebe96ff1785948000000000000001e162c657 <|
  consChunk 288 0x800000019b29c322c5d1aed380000002d0ed3e104dbd82df80000005394ca5334ea3a3d7 <|
  consChunk 288 0x800000000f0ea105b02f7ceb80000000886164aa09cc8c7c80000000f94d3ac7c71e4f12 <|
  consChunk 288 0x800000001ec1eeb323dcaed4800000003676b4148adbe46b8000000059a7892a6fe1201a <|
  consChunk 288 0x800000000ae097e049845ff28000000012734f796387f5fe80000000092ca82fa881e96c <|
  consChunk 288 0x800000000c26912a3141eef78000000000836baeb8cae071800000000f95a2afd1c18c95 <|
  consChunk 288 0x8000000004773606f3ac15f0800000000444ecfe347b82dc8000000001ef8dbea9ee0dae <|
  consChunk 288 0x80000000001681fed0f1755d8000000004645f7851eca76f800000000032e3f8d15152a9 <|
  consChunk 288 0x800000000000000022dc73cb80000000000e3b0b4872b22f8000000002afdcb89142d0fa <|
  0x8000000000081fd97aa3f8a78000000000081fc2be2470298000000000000000029a008b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4310` pass. -/
theorem node4310_first : firstCheck 4310 node4310 = true := by
  cega

/-- The fields `13` to `24` of the node `4310` pass. -/
theorem node4310_second : fieldsCheck 13 12 4310 node4310 = true := by
  cega

/-- The stored value of the node `4311`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4311 : ℕ :=
  consChunk 288 0x800000000000011597aa4daa80000000000000f862a0bb617fffffffffffff320c42f573 <|
  consChunk 288 0x80000000000000ca48c827767fffffffffffff111097a8857ffffffffffffef75563625c <|
  consChunk 288 0x7fffffffffffff9125c2e02a8000000000000030c0bfde077fffffffffffff695c14e36a <|
  consChunk 288 0x8000000000000021108f48267fffffffffffffcaa6c9702f800000000000004e35e2628f <|
  consChunk 288 0x7fffffffffffffd42eb315c17fffffffffffffea55496a7a8000000000000029f4165e26 <|
  consChunk 288 0x7fffffffffffffef89c2302e800000000000002ce2f34e4d8000000000000009a2047f77 <|
  consChunk 288 0x7ffffffffffffff9e821dd4b800000000000001cb73c7e167fffffffffffffdf1800eadd <|
  consChunk 288 0x7ffffffffffffff0431f4e877ffffffffffffffd27ceead07fffffffffffffe525e805c1 <|
  consChunk 288 0x800000075e579288b80ee4de80000007c16035aac2059eb88000000000000001edc7c974 <|
  consChunk 288 0x8000000199458eec2070ac7680000002ce3efa841777e09a80000005361fd3ebf0d542fe <|
  consChunk 288 0x800000000f0126ec06b644c38000000087d99828cc3d289e80000000f824977f84e0b1bf <|
  consChunk 288 0x800000001eb4a302aea98df180000000365d621fa6e6824780000000596d0b883b5db7e8 <|
  consChunk 288 0x800000000ad88dd793aa7d5780000000126717b2d13a135080000000092738425d04474b <|
  consChunk 288 0x800000000c11b603f49cadd780000000008255c5d157c215800000000f8514a4bf7cd553 <|
  consChunk 288 0x80000000046f8782facddcd480000000043bbdc865273aa98000000001ecad7547998e90 <|
  consChunk 288 0x800000000016629ef0cf006f8000000004621524a7ba6e6d80000000003278b5bef4aae0 <|
  consChunk 288 0x800000000000000022ef0f8b80000000000e2c20a392137c8000000002b115e1b2e4ba90 <|
  0x80000000000821532da858a2800000000008213da344cc7c8000000000000000029a5770

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4311` pass. -/
theorem node4311_first : firstCheck 4311 node4311 = true := by
  cega

/-- The fields `13` to `24` of the node `4311` pass. -/
theorem node4311_second : fieldsCheck 13 12 4311 node4311 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
