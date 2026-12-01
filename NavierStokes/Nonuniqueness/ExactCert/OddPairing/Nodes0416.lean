/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0404
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3328` to `3335` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3328` to `3335`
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

* `node3328` to `node3335`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3328_first`, `_second` to `node3335_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3328`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3328 : ℕ :=
  consChunk 288 0x80000000000006b7fc60a3d780000000000016ae3a4ec9ae7fffffffffffebbd6d12f15c <|
  consChunk 288 0x8000000000000476f14902707ffffffffffff9b691f0f0527ffffffffffffe288e8b0038 <|
  consChunk 288 0x7ffffffffffffd552b5cdcac800000000000011f5c5897677fffffffffffff8a942ce12f <|
  consChunk 288 0x7fffffffffffffd99d010f507fffffffffffff8d1a8d2f388000000000000281b18f6e5c <|
  consChunk 288 0x7ffffffffffffe65617f04ea7fffffffffffff900c10fcf080000000000000e7b70c6880 <|
  consChunk 288 0x8000000000000022d1354f2280000000000000df03c2b574800000000000000d2ee12fa1 <|
  consChunk 288 0x80000000000000054ceb87f07ffffffffffffff3daaa6e9a7fffffffffffffccdd190a28 <|
  consChunk 288 0x7fffffffffffffa3f2b257fa800000000000001ce6ade11c7ffffffffffffef08c96b11f <|
  consChunk 288 0x80000002b0989298ad449fc6800000031e1a084c585f0d5180000000000000224e6fc792 <|
  consChunk 288 0x800000004954b214e376b7ca80000000651263208dfc7a4380000000f8e4cb95157e1d58 <|
  consChunk 288 0x8000000002bcf02bcde04116800000001a971f0c050f55158000000037bd199a0c1ca388 <|
  consChunk 288 0x8000000005e0371d4be0f6ea800000000cac55f3c632856f80000000108f8e8d7b0280e9 <|
  consChunk 288 0x8000000001f8e1af3770604f8000000003256d881938386680000000015eb8ef805f8092 <|
  consChunk 288 0x80000000024e4e1493f30d5a800000000026c7248193f2918000000002a4e986084be068 <|
  consChunk 288 0x8000000000c286856d8161808000000001893db3b9a6b5ec8000000000870a8660fb0396 <|
  consChunk 288 0x8000000000180c1363db1af88000000000eb1727d14fffe880000000001682fa0e7bab1b <|
  consChunk 288 0x800000000000003f6656666a80000000000cab3f2de282da8000000000c22e7c41e0bee3 <|
  0x80000000000a4ff45a95c4fe80000000000a6c7066ff2cca80000000000000003fb7be1b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3328` pass. -/
theorem node3328_first : firstCheck 3328 node3328 = true := by
  cega

/-- The fields `13` to `24` of the node `3328` pass. -/
theorem node3328_second : fieldsCheck 13 12 3328 node3328 = true := by
  cega

/-- The stored value of the node `3329`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3329 : ℕ :=
  consChunk 288 0x80000000000006c1e6a2ced98000000000001693556b4ea87fffffffffffebcc0a4c1f35 <|
  consChunk 288 0x800000000000047d77220ae27ffffffffffff9c1eeb745547ffffffffffffe247f5b745f <|
  consChunk 288 0x7ffffffffffffd5f126a1f1e800000000000011cab0447437fffffffffffff84edbb1f72 <|
  consChunk 288 0x7fffffffffffffd8997a04737fffffffffffff872646602480000000000002862d0efe28 <|
  consChunk 288 0x7ffffffffffffe67d467c8f67fffffffffffff8f64873e2680000000000000e107747350 <|
  consChunk 288 0x800000000000001dac998fde80000000000000e421dde0bd800000000000000a275c2b7b <|
  consChunk 288 0x8000000000000002d6f365fd7ffffffffffffff02a9480c17fffffffffffffcc078db064 <|
  consChunk 288 0x7fffffffffffff9daa0d5bcd800000000000001dbf72831d7ffffffffffffef4c9e994ea <|
  consChunk 288 0x80000002b299be3eee047b6d8000000321e262e7c04b54e8800000000000001f1e5fef52 <|
  consChunk 288 0x80000000499e5d7d6998adf68000000065c7ee2ce68f5d8480000000face8fcb580249cb <|
  consChunk 288 0x8000000002bf78c449c9f88f800000001acef1c397a11b9d8000000038245b37e8c4b884 <|
  consChunk 288 0x8000000005ef569b69773369800000000cc0a4143d2394e180000000109cb3875225d285 <|
  consChunk 288 0x8000000001fcff9aba29e83b8000000003253c02512ed3f6800000000162beaaf4996b18 <|
  consChunk 288 0x800000000252e3fd7dc0bbf5800000000026ec881ba1083a8000000002a70a437475acdb <|
  consChunk 288 0x8000000000c517e085b1326580000000018af68cec8433998000000000873d0a0436b357 <|
  consChunk 288 0x800000000017ee6c1cc3e6a68000000000eac034dba39e18800000000016a1ee089849e6 <|
  consChunk 288 0x800000000000003df0f10edf80000000000bfa5b0439c3118000000000c3a7b697067e5a <|
  0x80000000000a5571fb327e0880000000000a71b134f954e580000000000000003f1c747a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3329` pass. -/
theorem node3329_first : firstCheck 3329 node3329 = true := by
  cega

/-- The fields `13` to `24` of the node `3329` pass. -/
theorem node3329_second : fieldsCheck 13 12 3329 node3329 = true := by
  cega

/-- The stored value of the node `3330`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3330 : ℕ :=
  consChunk 288 0x80000000000006cb832fb56f8000000000001677e93256177fffffffffffebdaf4f1e7ce <|
  consChunk 288 0x8000000000000483abbf6ad27ffffffffffff9cd6d5a5bcb7ffffffffffffe207147c4e5 <|
  consChunk 288 0x7ffffffffffffd68fc6b420d800000000000011a0169ca587fffffffffffff7f2c070a05 <|
  consChunk 288 0x7fffffffffffffd7c4e21d647fffffffffffff811b502f63800000000000028a5176c4e8 <|
  consChunk 288 0x7ffffffffffffe6a89f1e7c67fffffffffffff8eba988ee680000000000000da68938299 <|
  consChunk 288 0x8000000000000018719d99be80000000000000e91d46978f80000000000000074071e1bd <|
  consChunk 288 0x8000000000000000596685227fffffffffffffecc2736dcb7fffffffffffffcb2e427ab3 <|
  consChunk 288 0x7fffffffffffff977d4c67b3800000000000001e6b473bb37ffffffffffffef93d1aa5d4 <|
  consChunk 288 0x80000002b4a93ac91294c1688000000325b32a9c40d4acd7800000000000001be9618f79 <|
  consChunk 288 0x8000000049e9ca0e4c9cd4a3800000006680948de1c2349880000000fcc0579364db73f6 <|
  consChunk 288 0x8000000002c22c041ec78047800000001b079e1d5da0bb0580000000388ced7308e78da8 <|
  consChunk 288 0x8000000005feab77adfbf53f800000000cd503920d550a658000000010aa78bfa36a8f7e <|
  consChunk 288 0x8000000002012d238de8e9ed80000000032551dd7ab15d60800000000166ca475c88e470 <|
  consChunk 288 0x800000000257800dc21a533b8000000000271386abe67dbc8000000002a9114df7d3f79f <|
  consChunk 288 0x8000000000c7c6da48fd19c980000000018cb33f24680d57800000000087752f78ef706b <|
  consChunk 288 0x800000000017cdfa42ad91ad8000000000ea64d4bc6361d3800000000016c97e439578a4 <|
  consChunk 288 0x800000000000003c8532b5d180000000000b52efd17b7b4c8000000000c522ecbac8d949 <|
  0x80000000000a5aea7fe5180780000000000a76ed167ecdc180000000000000003e818e42

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3330` pass. -/
theorem node3330_first : firstCheck 3330 node3330 = true := by
  cega

/-- The fields `13` to `24` of the node `3330` pass. -/
theorem node3330_second : fieldsCheck 13 12 3330 node3330 = true := by
  cega

/-- The stored value of the node `3331`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3331 : ℕ :=
  consChunk 288 0x80000000000006d4d5b4eac4800000000000165c02bcfba17fffffffffffebea26cf98dd <|
  consChunk 288 0x800000000000048990e0e5df7ffffffffffff9d90938abf07ffffffffffffe1c62b2dbbc <|
  consChunk 288 0x7ffffffffffffd72e5ffeaf98000000000000117608cd9e67fffffffffffff794fb1b18d <|
  consChunk 288 0x7fffffffffffffd71eded05c7fffffffffffff7afba1ce75800000000000028e1fa77d2e <|
  consChunk 288 0x7ffffffffffffe6d80112ffe7fffffffffffff8e0e3f065680000000000000d3dd55033d <|
  consChunk 288 0x80000000000000132363932580000000000000edf4ebae9880000000000000047adb0052 <|
  consChunk 288 0x7ffffffffffffffdd64c343e7fffffffffffffe9a340dfc07fffffffffffffca515f720f <|
  consChunk 288 0x7fffffffffffff916f88905e800000000000001ee9fd79c47ffffffffffffefde2be58de <|
  consChunk 288 0x80000002b6c6ed5e4898660680000003298c36f710a43cf68000000000000018b224947a <|
  consChunk 288 0x800000004a36f4417cfd854880000000673c50e6d57f090e80000000feba0fcc8b7ba701 <|
  consChunk 288 0x8000000002c509abf08e832d800000001b4123ca633708128000000038f6c70eca651c69 <|
  consChunk 288 0x80000000060e3606bcc1492c800000000ce96f57c009a3108000000010b8df22c3b30c1f <|
  consChunk 288 0x8000000002056a27e44b9f8c800000000325afb03492c37480000000016adb68286428a0 <|
  consChunk 288 0x80000000025c2119dc5a1e188000000000273b7d1a3027358000000002aafeb873d9300f <|
  consChunk 288 0x8000000000ca91d0ddf263fe80000000018e738d0fc489a7800000000087b469ab7378eb <|
  consChunk 288 0x800000000017aa11cee406c58000000000ea06cc87aa960b800000000016fa0767514881 <|
  consChunk 288 0x800000000000003b22d4321380000000000ab5940c80519f8000000000c69f3452cc98b3 <|
  0x80000000000a605e06981c2180000000000a7c242d051f2380000000000000003de71610

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3331` pass. -/
theorem node3331_first : firstCheck 3331 node3331 = true := by
  cega

/-- The fields `13` to `24` of the node `3331` pass. -/
theorem node3331_second : fieldsCheck 13 12 3331 node3331 = true := by
  cega

/-- The stored value of the node `3332`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3332 : ℕ :=
  consChunk 288 0x80000000000006dde27b5a07800000000000163faf4c28b67fffffffffffebf99940cfb6 <|
  consChunk 288 0x800000000000048f28db5fd57ffffffffffff9e4bd45e0d37ffffffffffffe18516dda55 <|
  consChunk 288 0x7ffffffffffffd7ccb6c53ac8000000000000114c98fac167fffffffffffff7358e25533 <|
  consChunk 288 0x7fffffffffffffd6a73ab17b7fffffffffffff74c8dda61f800000000000029199061292 <|
  consChunk 288 0x7ffffffffffffe70b465108f7fffffffffffff8d5f7be06980000000000000cd68d113d0 <|
  consChunk 288 0x800000000000000dc4d7a12880000000000000f2a7ee2ba78000000000000001d7193164 <|
  consChunk 288 0x7ffffffffffffffb4fbfd65c7fffffffffffffe6cdee577c7fffffffffffffc9710d9f21 <|
  consChunk 288 0x7fffffffffffff8b83afb873800000000000001f3bacb3ef7fffffffffffff02b7451d39 <|
  consChunk 288 0x80000002b8f2c54b50e46715800000032d6d6b64829fc8da80000000000000157b3c01d8 <|
  consChunk 288 0x800000004a85dabb1dbcd4368000000067fb1fccc28bf18c8000000100bbaa66798ce5a2 <|
  consChunk 288 0x8000000002c8119bf6f26e54800000001b7b8344d5224b00800000003961e0ebafb5c4e5 <|
  consChunk 288 0x80000000061df6ea93ab0a74800000000cfde3272aa7d5508000000010c7e843cc98fcfd <|
  consChunk 288 0x800000000209b684f97cc73a80000000032656211a7bae9f80000000016ef1bf5239d7fe <|
  consChunk 288 0x800000000260c60759ae41a880000000002763cf177d8b8c8000000002acd2ea3492157c <|
  consChunk 288 0x8000000000cd772ee41597dd800000000190373a6f7cec74800000000087fc22f709197b <|
  consChunk 288 0x8000000000178219ebcd5f968000000000e9a7f7d6a4142980000000001733d9caba294f <|
  consChunk 288 0x8000000000000039c99091cc80000000000a22cbc7e117968000000000c81b93793cabe3 <|
  0x80000000000a65ccc3fb95f780000000000a81570b3acb4680000000000000003d4d1603

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3332` pass. -/
theorem node3332_first : firstCheck 3332 node3332 = true := by
  cega

/-- The fields `13` to `24` of the node `3332` pass. -/
theorem node3332_second : fieldsCheck 13 12 3332 node3332 = true := by
  cega

/-- The stored value of the node `3333`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3333 : ℕ :=
  consChunk 288 0x80000000000006e6ae4d92938000000000001622fc344a317fffffffffffec09454ac466 <|
  consChunk 288 0x8000000000000494768406a27ffffffffffff9f0841edfcd7ffffffffffffe143ace084b <|
  consChunk 288 0x7ffffffffffffd86a8aa3a4c80000000000001123dad79e27fffffffffffff6d47572fc4 <|
  consChunk 288 0x7fffffffffffffd65dde92547fffffffffffff6e845c3d728000000000000294bf6c2028 <|
  consChunk 288 0x7ffffffffffffe742442cb937fffffffffffff8cae56d98a80000000000000c70e422578 <|
  consChunk 288 0x800000000000000858b4cf2880000000000000f7359ccc447fffffffffffffff557bd8da <|
  consChunk 288 0x7ffffffffffffff8c7eba3ee7fffffffffffffe44360853d7fffffffffffffc88d76cb81 <|
  consChunk 288 0x7fffffffffffff85bc841de0800000000000001f60ad4d277fffffffffffff07b7015a96 <|
  consChunk 288 0x80000002bb2cbc1f7503c04a800000033156b6b35af1a5258000000000000012471e40d4 <|
  consChunk 288 0x800000004ad67e77ef86a8c68000000068bd00185aafd3878000000102c51eb3990cf092 <|
  consChunk 288 0x8000000002cb43d677afd036800000001bb6bdeda3cb58838000000039ce36297afd313c <|
  consChunk 288 0x80000000062def185c0e6540800000000d125ba9709982fb8000000010d7966b7d0115cc <|
  consChunk 288 0x80000000020e121708dae45980000000032745eb150d7ef48000000001730d1224819256 <|
  consChunk 288 0x8000000002656dcebcfac6118000000000278be78272ff728000000002ae8ea0d0a9fb6b <|
  consChunk 288 0x8000000000d075707cff904c800000000191fe0c804607198000000000884dbd89da2f6b <|
  consChunk 288 0x800000000017558db4ac2cd08000000000e94a462f15c5728000000000177737d649f3b7 <|
  consChunk 288 0x80000000000000387925084b8000000000099b07fb0350038000000000c997026ad28c25 <|
  0x80000000000a6b3786e741da80000000000a868613609d8480000000000000003cb397c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3333` pass. -/
theorem node3333_first : firstCheck 3333 node3333 = true := by
  cega

/-- The fields `13` to `24` of the node `3333` pass. -/
theorem node3333_second : fieldsCheck 13 12 3333 node3333 = true := by
  cega

/-- The stored value of the node `3334`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3334 : ℕ :=
  consChunk 288 0x80000000000006ef3e3aa0378000000000001605f6a489b97fffffffffffec1923d780be <|
  consChunk 288 0x80000000000004997cff68197ffffffffffff9fc583b82487ffffffffffffe101be2fbbc <|
  consChunk 288 0x7ffffffffffffd907990efd6800000000000010fbe2bf0497fffffffffffff671a8f565f <|
  consChunk 288 0x7fffffffffffffd642c00ab67fffffffffffff682f477791800000000000029795037ebf <|
  consChunk 288 0x7ffffffffffffe77cccbabcd7fffffffffffff8bfadd23a380000000000000c0d0ec4824 <|
  consChunk 288 0x8000000000000002e19333f580000000000000fb9d68d97d7ffffffffffffffcf62a59e1 <|
  consChunk 288 0x7ffffffffffffff640feb4f37fffffffffffffe2046254e97fffffffffffffc7a6c4eb97 <|
  consChunk 288 0x7fffffffffffff801c9e6bf0800000000000001f598e86367fffffffffffff0cde31bc5e <|
  consChunk 288 0x80000002bd74d3391e30da74800000033548101f71915621800000000000000f18298586 <|
  consChunk 288 0x800000004b28e26e1fba7aca800000006981f2c27be62ded8000000104d668a118ade9c2 <|
  consChunk 288 0x8000000002cea079aea55dda800000001bf2d5fa1e689d1f800000003a3bc3cfd3363092 <|
  consChunk 288 0x80000000063e1fc9fda12247800000000d26d6530f0800118000000010e7ec780bdcb8e7 <|
  consChunk 288 0x8000000002127cb98b36156b8000000003287fd5c002b2548000000001772d3c9e6d723a <|
  consChunk 288 0x80000000026a177731db58e9800000000027b3378a980e588000000002b032e719aac1ba <|
  consChunk 288 0x8000000000d38b264ffa4304800000000193c7ca722c0829800000000088aa91cfa9e1f0 <|
  consChunk 288 0x80000000001723fc2654281d8000000000e8efb68190ce6c800000000017c454d0cd9da3 <|
  consChunk 288 0x80000000000000373150dc648000000000091ea64778a83c8000000000cb106c0fea4bb9 <|
  0x80000000000a709e6260748580000000000a8bb12916bde380000000000000003c1aa483

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3334` pass. -/
theorem node3334_first : firstCheck 3334 node3334 = true := by
  cega

/-- The fields `13` to `24` of the node `3334` pass. -/
theorem node3334_second : fieldsCheck 13 12 3334 node3334 = true := by
  cega

/-- The stored value of the node `3335`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3335 : ℕ :=
  consChunk 288 0x80000000000006f79743599580000000000015e8ab57547c7fffffffffffec292e051fb3 <|
  consChunk 288 0x800000000000049e3f7f67817ffffffffffffa08343276207ffffffffffffe0bf1c09405 <|
  consChunk 288 0x7ffffffffffffd9a3a0b60d7800000000000010d4c46f7697fffffffffffff60d203f911 <|
  consChunk 288 0x7fffffffffffffd655c997057fffffffffffff61cabfb645800000000000029a1c14e9c9 <|
  consChunk 288 0x7ffffffffffffe7bab0a92b07fffffffffffff8b4520224780000000000000bab3fbb038 <|
  consChunk 288 0x7ffffffffffffffd61fbb40180000000000000ffded6ea537ffffffffffffffab931b16c <|
  consChunk 288 0x7ffffffffffffff3bd203ef37fffffffffffffe01192dacb7fffffffffffffc6bd21568c <|
  consChunk 288 0x7fffffffffffff7aa6717add800000000000001f2709731c7fffffffffffff12290e0680 <|
  consChunk 288 0x80000002bfcb0f4a97e0ff5580000003394172840c5a485a800000000000000bf0aac375 <|
  consChunk 288 0x800000004b7d0ab4d54d530f800000006a49fa4ff28ae8428000000106ef86f98f9bfb4a <|
  consChunk 288 0x8000000002d227b27ef55303800000001c2fce33eba8e52e800000003aaa880e481523a6 <|
  consChunk 288 0x80000000064e8a5dab6c1182800000000d3b5121a448f1e28000000010f8ed94fbf9caf4 <|
  consChunk 288 0x800000000216f647ae180d2380000000032a04a3d2b3b08980000000017b5232976d8444 <|
  consChunk 288 0x80000000026ec20d0b204682800000000027d934eddbb9bd8000000002b1c102e18e35f2 <|
  consChunk 288 0x8000000000d6b6f67426a65e800000000195943dd346028680000000008913ea8ae0a9c2 <|
  consChunk 288 0x800000000016ed07865275ed8000000000e89a512f332fd98000000000181b5447b7079a <|
  consChunk 288 0x8000000000000035f1d5574e800000000008adf10156dc668000000000cc86ad804434c9 <|
  0x80000000000a76016c2cd1c380000000000a90d8ac92093180000000000000003b89e657

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3335` pass. -/
theorem node3335_first : firstCheck 3335 node3335 = true := by
  cega

/-- The fields `13` to `24` of the node `3335` pass. -/
theorem node3335_second : fieldsCheck 13 12 3335 node3335 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
