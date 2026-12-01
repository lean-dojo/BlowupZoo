/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0877
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7112` to `7119` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7112` to `7119`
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

* `node7112` to `node7119`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7112_first`, `_second` to `node7119_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7112`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7112 : ℕ :=
  consChunk 288 0x7ffffffffff0ecb66af2a3df7fffffffffe82a76a44f8f3480000000000e46608842bc3d <|
  consChunk 288 0x7ffffffffff9663475e14363800000000008e3ce5ee4af2f8000000000099b1c97062045 <|
  consChunk 288 0x8000000000044874407c24517ffffffffffdc35c415328d1800000000004d7cc7ae49000 <|
  consChunk 288 0x7ffffffffffe9a2100d6627f80000000000277d5e35b49977ffffffffffd1562303956c0 <|
  consChunk 288 0x800000000001854acdf02462800000000001506bead493f77ffffffffffe70397315d5cc <|
  consChunk 288 0x8000000000007175d8622cde7ffffffffffe63746ff49c66800000000000087e62954cc9 <|
  consChunk 288 0x800000000000074e1b2da6e47fffffffffff371adf23b5fc800000000000e390e3db656b <|
  consChunk 288 0x80000000000090109f10c2218000000000004b9968dd3ada80000000000129d40d1352dc <|
  consChunk 288 0x800000da7900ce01cc415c40800000623fcf49a903e6fc907fffffffffffff88f9fc836d <|
  consChunk 288 0x8000001d1e91a36704c7a6a08000001edfa9d71a77c626888000004ad66399241b3acac0 <|
  consChunk 288 0x80000001747935d06ef0df638000000946e40c3dfe8661128000000d8b7a66b444b8c830 <|
  consChunk 288 0x800000024489de3ffa63ad39800000032c393957f67f7db580000005c7d81cd55af6f1e8 <|
  consChunk 288 0x8000000083ef89a42d92efd9800000010152de9efe1efc48800000005f936d6a7b78c43c <|
  consChunk 288 0x80000000babac559adca908180000000055a7f10ebb3ce6980000000f1c28081da04c2d5 <|
  consChunk 288 0x8000000056d900576857e30b8000000039b03a981ba490f78000000012409115a0e1c34b <|
  consChunk 288 0x8000000002a60d0388e100f4800000005c28bbf939bd7a8e800000000787123cc3b0dd4d <|
  consChunk 288 0x8000000000005d7bf077d8108000000000724bb6f54a908b80000000275c902359078a0e <|
  0x8000000000881897545cd1bb8000000000885f7e49ac2cc180000000000000096d76aeef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7112` pass. -/
theorem node7112_first : firstCheck 7112 node7112 = true := by
  cega

/-- The fields `13` to `24` of the node `7112` pass. -/
theorem node7112_second : fieldsCheck 13 12 7112 node7112 = true := by
  cega

/-- The stored value of the node `7113`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7113 : ℕ :=
  consChunk 288 0x7ffffffffff1c7efe273bdaa7fffffffffe9b34fe8773b0880000000000d321358ec8326 <|
  consChunk 288 0x7ffffffffff9c055907e520f80000000000854f5881184ea8000000000090eea9a535cc8 <|
  consChunk 288 0x8000000000040c090ea2a0867ffffffffffde01d7099917380000000000485f990c72a21 <|
  consChunk 288 0x7ffffffffffea378769a833f8000000000024da90b7df2357ffffffffffd42d7511566a9 <|
  consChunk 288 0x800000000001693c9996c03d8000000000013f5b3d1c9d1c7ffffffffffe89b855235743 <|
  consChunk 288 0x8000000000006c4c5fac0f1d7ffffffffffe77e9232ebbd98000000000000d5956f4775f <|
  consChunk 288 0x80000000000001f016677bc97fffffffffff48801485cc6d800000000000d90ab1c53d9d <|
  consChunk 288 0x8000000000008666f0cb410e80000000000048fea4ec14188000000000011b21128f8424 <|
  consChunk 288 0x800000dcea088bfb60f31a2080000063200a0aeb29494c807fffffffffffff8cbdd0381c <|
  consChunk 288 0x8000001d79a80bda2215cc688000001f419dd516cba2faf88000004bd913955032788e20 <|
  consChunk 288 0x80000001793e53702ad1813b8000000962339833e5c841b08000000db9eb9b6c6e7a36e4 <|
  consChunk 288 0x800000024b3937c5f2f943488000000335ee9bb2309cc0f580000005dbc14c3c8f3c915e <|
  consChunk 288 0x8000000085d3fa4f89549ab8800000010410ee7816c853b480000000616674c352e96bad <|
  consChunk 288 0x80000000bd5d29699b894848800000000548a8de413fa50980000000f47262499b3de180 <|
  consChunk 288 0x800000005797237b3cbd4952800000003a96282fca029d038000000012837bd9bcc8fcec <|
  consChunk 288 0x8000000002a8a0fb47e04842800000005d7b57bb5822b03b80000000077dc238beddb729 <|
  consChunk 288 0x8000000000005c806c7c6e588000000000735047462436a08000000027c5fa9274031369 <|
  0x80000000008a377703dc34af80000000008a8d27425d0d1b80000000000000095cba652d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7113` pass. -/
theorem node7113_first : firstCheck 7113 node7113 = true := by
  cega

/-- The fields `13` to `24` of the node `7113` pass. -/
theorem node7113_second : fieldsCheck 13 12 7113 node7113 = true := by
  cega

/-- The stored value of the node `7114`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7114 : ℕ :=
  consChunk 288 0x7ffffffffff2aba7ca7c91cb7fffffffffeb48f08a10c80180000000000c17574f5ee27a <|
  consChunk 288 0x7ffffffffffa1e5a05b2fd60800000000007c15a8b64e62e8000000000087d3c1eca8ad1 <|
  consChunk 288 0x800000000003cd24c8077cbb7ffffffffffdfe5d2b46f1a180000000000431b00c512082 <|
  consChunk 288 0x7ffffffffffeadfc577f356e800000000002223b59a2eca47ffffffffffd71dfe5496f28 <|
  consChunk 288 0x8000000000014c6ceaa8faa38000000000012d7842f405587ffffffffffea3eff6e42a3b <|
  consChunk 288 0x80000000000066e80fafbc237ffffffffffe8d62f673c76780000000000011fa708dec26 <|
  consChunk 288 0x7ffffffffffffcbf09d69e767fffffffffff5a29830fe1a9800000000000cdf08c9ed7d1 <|
  consChunk 288 0x8000000000007c883b409d218000000000004622d21be0808000000000010ba6cb788744 <|
  consChunk 288 0x800000df303b9cbf226cc22080000063e94cfe4ea63d9d007fffffffffffff92efb84649 <|
  consChunk 288 0x8000001dcf8e3278b971e4408000001f9e4a8f45d0dc10c08000004cd039926a9542fc10 <|
  consChunk 288 0x800000017dcf6e952bd7fa69800000097bbf6d94b0fe4d288000000de647c7ca8ba41ab6 <|
  consChunk 288 0x800000025184ba566811ad66800000033f0ef6a79bfcb19d80000005eec43ebf35f95e63 <|
  consChunk 288 0x8000000087a3be0bc032309580000001069e008d07da69ee8000000063328a4c010cd15f <|
  consChunk 288 0x80000000bfe1eed01977b18f8000000005359f27778f0f1e80000000f6f72633fb23f433 <|
  consChunk 288 0x8000000058432a70055f2386800000003b7322541fc1d4f88000000012c4048b99d2da7e <|
  consChunk 288 0x8000000002aa904d32fcb9a9800000005ec01a8b1b84347e800000000772e4793a0e2422 <|
  consChunk 288 0x8000000000005b73a7d18a6b800000000074775cea80b615800000002827ad0d693109c9 <|
  0x80000000008c31c1943f22d480000000008c960188087dae80000000000000094d4804ae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7114` pass. -/
theorem node7114_first : firstCheck 7114 node7114 = true := by
  cega

/-- The fields `13` to `24` of the node `7114` pass. -/
theorem node7114_second : fieldsCheck 13 12 7114 node7114 = true := by
  cega

/-- The stored value of the node `7115`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7115 : ℕ :=
  consChunk 288 0x7ffffffffff396ddbfd4c9f07fffffffffece98dcebfafbc80000000000af76654800213 <|
  consChunk 288 0x7ffffffffffa7fd5d8b8793580000000000729a26aca659b800000000007e6b7c07bebea <|
  consChunk 288 0x8000000000038c0f16fe90b87ffffffffffe1df794e039b5800000000003db4d8acc2f2b <|
  consChunk 288 0x7ffffffffffeb99dbc2a2945800000000001f5bd2d6b602f7ffffffffffda2471ed0e4a5 <|
  consChunk 288 0x8000000000012efc8e9161458000000000011ad7f40ec68a7ffffffffffebec48e9e1c75 <|
  consChunk 288 0x800000000000614d782a7fe77ffffffffffea3c8ff96c2b4800000000000165e9e43dcb4 <|
  consChunk 288 0x7ffffffffffff7be37625e927fffffffffff6c0395506865800000000000c24fca967505 <|
  consChunk 288 0x800000000000727ec71b04cb800000000000430bddfecf42800000000000fb775dbea05e <|
  consChunk 288 0x800000e149e3b60618bd9e60800000649b0a27339d4aca207fffffffffffff9d1f3ae732 <|
  consChunk 288 0x8000001e1fff3f346b795c388000001ff565e5dfacfb37108000004dbb0add1a4bf5c0f0 <|
  consChunk 288 0x80000001822906eca172014780000009937273131c16f86c8000000e106b67fb67d27796 <|
  consChunk 288 0x80000002576767a30e733b39800000034792918ff37661b78000000600d219eaf98353a1 <|
  consChunk 288 0x80000000895d6413936d1c318000000108f80b02e81fe6828000000064f62f89ff3dc07b <|
  consChunk 288 0x80000000c247573ed010f5e280000000052166dfd29ce01080000000f94e6d0490e7cb2a <|
  consChunk 288 0x8000000058dc440ec7af3316800000003c4673b85500961c80000000130202017c4a3ede <|
  consChunk 288 0x8000000002abddf3f27b189a800000005ff63c8ec73408c6800000000766761ba3a3ab27 <|
  consChunk 288 0x8000000000005a569af2fefe800000000075c074477492e78000000028814892009a6cfc <|
  0x80000000008e0720d616202780000000008e79b55362e97180000000000000093da0629d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7115` pass. -/
theorem node7115_first : firstCheck 7115 node7115 = true := by
  cega

/-- The fields `13` to `24` of the node `7115` pass. -/
theorem node7115_second : fieldsCheck 13 12 7115 node7115 = true := by
  cega

/-- The stored value of the node `7116`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7116 : ℕ :=
  consChunk 288 0x7ffffffffff4888d33acefcf7fffffffffee935921ad5bbd800000000009d37986ec9732 <|
  consChunk 288 0x7ffffffffffae45addf3fe128000000000068e73cf07b8e28000000000074c06bda743b1 <|
  consChunk 288 0x8000000000034910eae740567ffffffffffe3ec7acc5036f80000000000383303a7736df <|
  consChunk 288 0x7ffffffffffec64c69b440ab800000000001c85f2266303c7ffffffffffdd3d7928297c2 <|
  consChunk 288 0x800000000001110c5b4ef390800000000001078fd48291e27ffffffffffeda1a37358485 <|
  consChunk 288 0x8000000000005b8154521fc47ffffffffffebb019a4d9c3f8000000000001a834cab774b <|
  consChunk 288 0x7ffffffffffff2f074b03d9c7fffffffffff7dfb050b04ca800000000000b63630b01f8c <|
  consChunk 288 0x8000000000006854bf8203ea8000000000003fbfe58792f2800000000000eaa5901e4d7e <|
  consChunk 288 0x800000e3356d2fce7369d3408000006534c6922e759b2d507fffffffffffffacb6ef2910 <|
  consChunk 288 0x8000001e6aba91d68a2601988000002046aa291ddf79fd188000004e98c682aa78339420 <|
  consChunk 288 0x800000018647d5181f6e8fd280000009a938eab295b54cda8000000e3834ce299471ef22 <|
  consChunk 288 0x800000025cdc7fe5d796341a800000034f7232134dd0f0048000000611dcc88117844093 <|
  consChunk 288 0x800000008aff916c6ea8fb40800000010b1d29e497cf7a9f8000000066affb54e73d7e97 <|
  consChunk 288 0x80000000c48bc2ed5fb9f5ae80000000050c05ea704f854880000000fb75f15a4ffc8c17 <|
  consChunk 288 0x800000005961ab51d472e7e7800000003d0f71bb196d104f80000000133d4d6949ace5cd <|
  consChunk 288 0x8000000002ac8dcdc58bb22e80000000611d0299752968af800000000758760f5dc8b501 <|
  consChunk 288 0x800000000000592a4666c71a8000000000772ab5d64734208000000028d276816b13021e <|
  0x80000000008fb756091c02db80000000009038025f23db9580000000000000092d41eaf4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7116` pass. -/
theorem node7116_first : firstCheck 7116 node7116 = true := by
  cega

/-- The fields `13` to `24` of the node `7116` pass. -/
theorem node7116_second : fieldsCheck 13 12 7116 node7116 = true := by
  cega

/-- The stored value of the node `7117`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7117 : ℕ :=
  consChunk 288 0x7ffffffffff57faf3659176c7ffffffffff044832d0d468f800000000008acc742fa713d <|
  consChunk 288 0x7ffffffffffb4b79803b7c38800000000005f075eba6b132800000000006add3cbfdfc73 <|
  consChunk 288 0x8000000000030473f80e46027ffffffffffe60a79458c2c780000000000329b63e080bd5 <|
  consChunk 288 0x7ffffffffffed3f6f8f252918000000000019a51c0d707a57ffffffffffe065b92dba54d <|
  consChunk 288 0x800000000000f2bcfa08a79c800000000000f3b5cbdce1927ffffffffffef5d51b9c431c <|
  consChunk 288 0x80000000000055888494d7677ffffffffffed2f2980d27f98000000000001e6664a37dc1 <|
  consChunk 288 0x7fffffffffffee582c6e8b057fffffffffff8ffcf774d39a800000000000a9b1d759cab6 <|
  consChunk 288 0x8000000000005e1423466e338000000000003c45256cfa00800000000000d944a62a0d6a <|
  consChunk 288 0x800000e4f1655802aa30cb0080000065b619ec22fa6cedd07fffffffffffffc2f9d3139b <|
  consChunk 288 0x8000001eaf83be74633137d08000002091d5f951b86a0ba88000004f68b57b30126a1cc0 <|
  consChunk 288 0x800000018a28cbfb5d0b04d380000009bd006dabb39118d88000000e5d842343fef35f14 <|
  consChunk 288 0x8000000261df831546ade2838000000356a71c2df6fc6ce68000000621d6fd3e0132eade <|
  consChunk 288 0x800000008c8900551df24568800000010d0b9fef4154197680000000685e9b0d9aff134b <|
  consChunk 288 0x80000000c6adb02a7cc548388000000004f5832d7da28b4a80000000fd6b885af43deb9b <|
  consChunk 288 0x8000000059d2a81098519fee800000003dcd7c0e0cb02246800000001375c2afb163401e <|
  consChunk 288 0x8000000002aca42105e9b615800000006233bd8091301cbb800000000748e52e45a395b9 <|
  consChunk 288 0x80000000000057efb11ca65e800000000078b503de4bebcd80000000291ae8c9f0ede3b4 <|
  0x80000000009142395ca9b7f5800000000091d0bf6b7f5e8080000000000000091c340a36

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7117` pass. -/
theorem node7117_first : firstCheck 7117 node7117 = true := by
  cega

/-- The fields `13` to `24` of the node `7117` pass. -/
theorem node7117_second : fieldsCheck 13 12 7117 node7117 = true := by
  cega

/-- The stored value of the node `7118`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7118 : ℕ :=
  consChunk 288 0x7ffffffffff67b3c32c40e3d7ffffffffff1fb3ece3c251980000000000784814619c657 <|
  consChunk 288 0x7ffffffffffbb4c18001dcf4800000000005504f6e85eb3b8000000000060cc9f94752e9 <|
  consChunk 288 0x800000000002be823bd722ad7ffffffffffe8370d4c8dc80800000000002cf3d17bb487b <|
  consChunk 288 0x7ffffffffffee28afeec82b58000000000016bc5327b824e7ffffffffffe399d87582ed1 <|
  consChunk 288 0x800000000000d42eb492cc4c800000000000df5ffd431fe27fffffffffff11d9a030bebc <|
  consChunk 288 0x8000000000004f680826124c7ffffffffffeeb816ef6024f800000000000220648c6f98e <|
  consChunk 288 0x7fffffffffffe9f7606239167fffffffffffa1f71731a2718000000000009cd10f9e9b1e <|
  consChunk 288 0x80000000000053c6b713f4b480000000000038a1eb73c862800000000000c7683ce875c8 <|
  consChunk 288 0x800000e67c79196191f93a00800000661eae16cb1055a3a07fffffffffffffe101b1f200 <|
  consChunk 288 0x8000001eee228a8cfc24bff080000020d6ac2f5f1cb0e510800000502a2acf3d67e448f0 <|
  consChunk 288 0x800000018dc918ef6931b47580000009ceb7ea84b99fc45e8000000e803b689f3092edd8 <|
  consChunk 288 0x80000002666c32303f178eb0800000035d2b12b894e605168000000630b4355e4c3de8d3 <|
  consChunk 288 0x800000008df87facf4b4119f800000010ec1d7b0035a5064800000006a00d35091aefdba <|
  consChunk 288 0x80000000c8abbaafa92eb42e8000000004dde6af8c0bba8580000000ff2d2290b828a4d7 <|
  consChunk 288 0x800000005a2e8fe9481860ea800000003e7ffc5c9140bde28000000013ab40e20360286d <|
  consChunk 288 0x8000000002ac252b266ccb2e800000006339c94b70e9eb44800000000737c6553c42727f <|
  consChunk 288 0x80000000000056a7e6d74f2f80000000007a5e07785447a080000000295a5a1ee0d42790 <|
  0x800000000092a7bb707be72680000000009343dbbc8fcfcf80000000000000090a7e2e1b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7118` pass. -/
theorem node7118_first : firstCheck 7118 node7118 = true := by
  cega

/-- The fields `13` to `24` of the node `7118` pass. -/
theorem node7118_second : fieldsCheck 13 12 7118 node7118 = true := by
  cega

/-- The stored value of the node `7119`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7119 : ℕ :=
  consChunk 288 0x7ffffffffff77a2d987744d87ffffffffff3b5c3e1540e9e8000000000065bd2ef649ca3 <|
  consChunk 288 0x7ffffffffffc1fc2abd49244800000000004aea57c04c50780000000000569939853e478 <|
  consChunk 288 0x80000000000277858571030c7ffffffffffea6fca41058d080000000000274211c26ac4d <|
  consChunk 288 0x7ffffffffffef1f5363a2a678000000000013ce8fb4af4b77ffffffffffe6d684054d59a <|
  consChunk 288 0x800000000000b58145dc527b800000000000caa4a0f0390f7fffffffffff2e0c8a3c0715 <|
  consChunk 288 0x8000000000004924f62bbc057fffffffffff0493679f75d58000000000002561d1c5b8ae <|
  consChunk 288 0x7fffffffffffe5cfac369c9e7fffffffffffb3d7ac36df3e8000000000008fa24938b857 <|
  consChunk 288 0x8000000000004975f8a95f5580000000000034dc88d127be800000000000b52428320fe7 <|
  consChunk 288 0x800000e7d573ff060e0e4a00800000666e3eab0d3ffedec08000000000000007be69cc6d <|
  consChunk 288 0x8000001f2662e78cc14061808000002114f3cd250c79bcf880000050dc83b0feb0cd8bd0 <|
  consChunk 288 0x8000000191262254bd55a1f380000009de4fa4920b77979c8000000ea03e78b3d21faf24 <|
  consChunk 288 0x800000026a7e9006bf6415bf8000000362f857ff4131a732800000063e68b990957cd6aa <|
  consChunk 288 0x800000008f4cf25d9724c79880000001103e64b4ebc18574800000006b957ff1579c3d88 <|
  consChunk 288 0x80000000ca849a8f2959b4ab8000000004c539c04b7808898000000100b8ccc90665990a <|
  consChunk 288 0x800000005a74c74767f9f2c4800000003f2665fcfbb0cf368000000013ddaa7a2f177ecc <|
  consChunk 288 0x8000000002ab14c38d65e41e80000000642e8c2a61baf4248000000007251e7e6f8c2a53 <|
  consChunk 288 0x8000000000005553f6a185c480000000007c243b1557ba498000000029908e3d97a70286 <|
  0x800000000093e7e137582e85800000000094915b01866e908000000000000008f82f5e45

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7119` pass. -/
theorem node7119_first : firstCheck 7119 node7119 = true := by
  cega

/-- The fields `13` to `24` of the node `7119` pass. -/
theorem node7119_second : fieldsCheck 13 12 7119 node7119 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
