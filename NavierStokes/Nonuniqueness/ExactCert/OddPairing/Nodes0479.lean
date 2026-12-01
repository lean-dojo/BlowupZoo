/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0467
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3832` to `3839` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3832` to `3839`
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

* `node3832` to `node3839`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3832_first`, `_second` to `node3839_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3832`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3832 : ℕ :=
  consChunk 288 0x7ffffffffffffcd426584f437ffffffffffffc5b6b20475580000000000003a721758f09 <|
  consChunk 288 0x7ffffffffffffe779e44d42380000000000001ea4f6ff03b800000000000026f109ebe4c <|
  consChunk 288 0x80000000000000e57ffcf7a37fffffffffffff9f567463548000000000000123a2d211e9 <|
  consChunk 288 0x7fffffffffffffbee6c153d3800000000000007a313556d67fffffffffffff553c9e0bbd <|
  consChunk 288 0x8000000000000054a3fc7f4d8000000000000051671162e87fffffffffffffa59547422e <|
  consChunk 288 0x800000000000001628b8ccbe7fffffffffffffabd6e37faa7fffffffffffffe6073df602 <|
  consChunk 288 0x8000000000000010b51980dc7fffffffffffffd160caf9ea800000000000003b568f0ace <|
  consChunk 288 0x800000000000002226f04cf58000000000000009058357f78000000000000031f93d69f0 <|
  consChunk 288 0x800000042d19b88e814bf4ee800000040f6a0e43abb173477ffffffffffffffbb40b3de9 <|
  consChunk 288 0x800000017cc4a448f81f9c7e800000022fb93d99802bd9588000000364487c1a1b4c8786 <|
  consChunk 288 0x800000001214cb593bbda9f580000000a064597e8afc9b85800000010a612f54f135fb26 <|
  consChunk 288 0x800000001ea101e4f0930f85800000003d310880e75823388000000069bb15fe4f8a99f1 <|
  consChunk 288 0x80000000063b72f5ef72a99f800000000ff1a45bfb5606ca8000000009938dd036ef4e30 <|
  consChunk 288 0x8000000009db9523b80faa9a8000000000d100779561f2de800000000c14b8c7b090f56a <|
  consChunk 288 0x800000000387dfe58cd26df4800000000567f3089ee732c8800000000158ab055becf225 <|
  consChunk 288 0x8000000000719705c4414a77800000000489b82f115d4fc78000000000ace7e748ee465d <|
  consChunk 288 0x8000000000000000192c0cd1800000000049d37171b091ce8000000002b554780ba1c7a9 <|
  0x80000000000744854c30d47580000000000743c89a44df698000000000000000019be584

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3832` pass. -/
theorem node3832_first : firstCheck 3832 node3832 = true := by
  cega

/-- The fields `13` to `24` of the node `3832` pass. -/
theorem node3832_second : fieldsCheck 13 12 3832 node3832 = true := by
  cega

/-- The stored value of the node `3833`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3833 : ℕ :=
  consChunk 288 0x7ffffffffffffcd2b8a45aa87ffffffffffffc5a72a5d56380000000000003a7c3603315 <|
  consChunk 288 0x7ffffffffffffe7600a3f38d80000000000001ebff10cede8000000000000270b29432c1 <|
  consChunk 288 0x80000000000000e6aa7573967fffffffffffff9ede5c10ae800000000000012502f42714 <|
  consChunk 288 0x7fffffffffffffbe7e6d90c7800000000000007ad5991a4f7fffffffffffff54517fb245 <|
  consChunk 288 0x80000000000000550a769a7780000000000000515f19900f7fffffffffffffa51d62025d <|
  consChunk 288 0x80000000000000164b2ce4b87fffffffffffffab77e49b5c7fffffffffffffe608749169 <|
  consChunk 288 0x8000000000000010f1a36f3d7fffffffffffffd12186202a800000000000003bbb72d4da <|
  consChunk 288 0x800000000000002262cece5b8000000000000009449a7ddc8000000000000032533151a2 <|
  consChunk 288 0x800000042912d8ff0cae87e4800000040b5bfa790a63ae287ffffffffffffffb76f35772 <|
  consChunk 288 0x800000017bb1bcd9fc0fe94b800000022debd7b0e8d31dde8000000361371bbeaac9fad5 <|
  consChunk 288 0x8000000012105ff31c2d92d580000000a02b263ffe05e6048000000109c7d00a805f4410 <|
  consChunk 288 0x800000001eba7a0587e9fa74800000003d4a04798808e6118000000069b8a13651b804d6 <|
  consChunk 288 0x8000000006345117607afcc5800000001007b2d82ec58c8580000000099f7553b2aca4c9 <|
  consChunk 288 0x8000000009de00a4a249f8d38000000000d0e403709d4f7b800000000c236f5875c5c5bb <|
  consChunk 288 0x80000000038b0dc346d08fd6800000000564701136d0ce5080000000015e3a1424db3dfb <|
  consChunk 288 0x800000000071f89861432d7c8000000004866c4abe2a73258000000000ac7c72e2e02972 <|
  consChunk 288 0x800000000000000019079f1180000000004aa087c51c51a88000000002af775d9c1067c2 <|
  0x8000000000073bed7cf4b4f68000000000073b30f973e6c28000000000000000019a0f82

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3833` pass. -/
theorem node3833_first : firstCheck 3833 node3833 = true := by
  cega

/-- The fields `13` to `24` of the node `3833` pass. -/
theorem node3833_second : fieldsCheck 13 12 3833 node3833 = true := by
  cega

/-- The stored value of the node `3834`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3834 : ℕ :=
  consChunk 288 0x7ffffffffffffcd1677f89ec7ffffffffffffc5999bd135880000000000003a8465aa9bc <|
  consChunk 288 0x7ffffffffffffe74713a84e380000000000001ed9cb02cf780000000000002723dea6a75 <|
  consChunk 288 0x80000000000000e7cd4d485d7fffffffffffff9e69939105800000000000012658d95e4a <|
  consChunk 288 0x7fffffffffffffbe17f6b60b800000000000007b76644c147fffffffffffff536bbde837 <|
  consChunk 288 0x80000000000000556ea6765c800000000000005153f17de07fffffffffffffa4a7e0d72f <|
  consChunk 288 0x80000000000000166e2721cd7fffffffffffffab1bda21c07fffffffffffffe60ba6a62d <|
  consChunk 288 0x80000000000000112c636f147fffffffffffffd0e2ae8cce800000000000003c1d610927 <|
  consChunk 288 0x80000000000000229efd29858000000000000009824dad548000000000000032ac85c36c <|
  consChunk 288 0x800000042505fb05bc01b7c380000004074811e1a34dc5967ffffffffffffffb3a94b93c <|
  consChunk 288 0x800000017a9bc360795e930f800000022c1ae264dda59b2b800000035e20cdd96df4fed7 <|
  consChunk 288 0x80000000120ba42997d988ed800000009fef786bc5486f2f80000001092b7a00e3d6bf92 <|
  consChunk 288 0x800000001ed35936f597e1eb800000003d619da35f2207898000000069b409dcdf19734e <|
  consChunk 288 0x80000000062d20579856b1db80000000101dad6eb226c76e8000000009ab383798a78ab5 <|
  consChunk 288 0x8000000009e08d0262c7b2c08000000000d0cf2287234252800000000c32477e15b3b25a <|
  consChunk 288 0x80000000038e8df276073c20800000000560f2a5e7d20f14800000000163f6d18d44394f <|
  consChunk 288 0x800000000072469f946f9eb68000000004838402f98f71f28000000000ac04278b721957 <|
  consChunk 288 0x800000000000000018e2eb6280000000004b5fb334fa2d448000000002a9dd3f69ea816a <|
  0x800000000007334e01d73ac58000000000073291b061207a800000000000000001983702

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3834` pass. -/
theorem node3834_first : firstCheck 3834 node3834 = true := by
  cega

/-- The fields `13` to `24` of the node `3834` pass. -/
theorem node3834_second : fieldsCheck 13 12 3834 node3834 = true := by
  cega

/-- The stored value of the node `3835`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3835 : ℕ :=
  consChunk 288 0x7ffffffffffffcd032e804527ffffffffffffc58e05a5e5f80000000000003a8aa751b08 <|
  consChunk 288 0x7ffffffffffffe72f018952080000000000001ef284101648000000000000273b29a3b41 <|
  consChunk 288 0x80000000000000e8e875ef0c7fffffffffffff9df82090358000000000000127a471f39a <|
  consChunk 288 0x7fffffffffffffbdb363849d800000000000007c138d6e0e7fffffffffffff528b64fca7 <|
  consChunk 288 0x8000000000000055d083c3858000000000000051459d8c2a7fffffffffffffa434cc795c <|
  consChunk 288 0x800000000000001691a1934c7fffffffffffffaac2ca8ac27fffffffffffffe610d0091d <|
  consChunk 288 0x80000000000000116553735c7fffffffffffffd0a44ac3e6800000000000003c7c533472 <|
  consChunk 288 0x8000000000000022db7c119d8000000000000009be91a62b80000000000000330533e872 <|
  consChunk 288 0x8000000420f2df559010ccc280000004032e190803fb06e37ffffffffffffffafeffafa8 <|
  consChunk 288 0x800000017982a22479cb8132800000022a463bdb6219742c800000035b055d34018e94dc <|
  consChunk 288 0x8000000012069693fb722ef1800000009fb1454cc8379fde80000001088c1e5f0fabd87b <|
  consChunk 288 0x800000001eeb95d6db72fc30800000003d77c7db271024738000000069ad444c3636867a <|
  consChunk 288 0x800000000625e092e634a2a08000000010338c6cb4d8f0ca8000000009b6d27566bd63d3 <|
  consChunk 288 0x8000000009e336a1308b2d998000000000d0c234e681ef46800000000c413b36eb2a90c8 <|
  consChunk 288 0x8000000003925e60cf9ab2a480000000055d7a8b3cc91986800000000169e068953ecd15 <|
  consChunk 288 0x80000000007281403462d092800000000480fe636d207bea8000000000ab7fe9f9fa62ae <|
  consChunk 288 0x800000000000000018bdf26480000000004c1066ad7f20418000000002a487ce7639f731 <|
  0x8000000000072aa6ab6b342b80000000000729ea8f997183800000000000000001965c0d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3835` pass. -/
theorem node3835_first : firstCheck 3835 node3835 = true := by
  cega

/-- The fields `13` to `24` of the node `3835` pass. -/
theorem node3835_second : fieldsCheck 13 12 3835 node3835 = true := by
  cega

/-- The stored value of the node `3836`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3836 : ℕ :=
  consChunk 288 0x7ffffffffffffccf1aac19ca7ffffffffffffc58463fd6f080000000000003a8eff00f11 <|
  consChunk 288 0x7ffffffffffffe717d2d74de80000000000001f0a1da975d800000000000027510c58116 <|
  consChunk 288 0x80000000000000e9fbf9980e7fffffffffffff9d89ff1b678000000000000128e5c9c34d <|
  consChunk 288 0x7fffffffffffffbd50b0b605800000000000007cad1b5a117fffffffffffff51b06c4da0 <|
  consChunk 288 0x80000000000000563012058b8000000000000051342446047fffffffffffffa3c42008d1 <|
  consChunk 288 0x8000000000000016b59d80a47fffffffffffffaa6cb433fb7fffffffffffffe617ef9efa <|
  consChunk 288 0x80000000000000119c6b7fd97fffffffffffffd066598eb0800000000000003cd8457f2e <|
  consChunk 288 0x8000000000000023184fcc1d8000000000000009f959051180000000000000335d3a90a4 <|
  consChunk 288 0x800000041cd9892adce573c280000003ff0e1258fbabd78e7ffffffffffffffac4463e6c <|
  consChunk 288 0x800000017866648fca56226080000002286dedceefb604e88000000357e4d0d11330833f <|
  consChunk 288 0x80000000120137c291786c7f800000009f70931db0c9eaa08000000107e9c7e2fb2ae480 <|
  consChunk 288 0x800000001f032a128bbbb849800000003d8c7e79fc5924718000000069a451023ece4515 <|
  consChunk 288 0x80000000061e91932bf3f1168000000010494a08ec34dbfd8000000009c2413e75d703cb <|
  consChunk 288 0x8000000009e5fad343a6d56e8000000000d0bd177b63d92d800000000c5045eb287ce103 <|
  consChunk 288 0x8000000003967d5be3a1239d80000000055a076c452b347f80000000016ff5e9982220d6 <|
  consChunk 288 0x800000000072a86d354182c180000000047edab58f48b5c28000000000aaf04cda9cb27e <|
  consChunk 288 0x80000000000000001898b4b480000000004cb1ff51d4874480000000029f78b2837272d8 <|
  0x80000000000721f7b8ef3479800000000007213bd655a7c2800000000000000001947eac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3836` pass. -/
theorem node3836_first : firstCheck 3836 node3836 = true := by
  cega

/-- The fields `13` to `24` of the node `3836` pass. -/
theorem node3836_second : fieldsCheck 13 12 3836 node3836 = true := by
  cega

/-- The stored value of the node `3837`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3837 : ℕ :=
  consChunk 288 0x7ffffffffffffcce1e77e7237ffffffffffffc57cb0bec9c80000000000003a9172e569c <|
  consChunk 288 0x7ffffffffffffe701850809f80000000000001f209ae99c2800000000000027658aba383 <|
  consChunk 288 0x80000000000000eb07f4d9507fffffffffffff9d1f241eb8800000000000012a1d010c26 <|
  consChunk 288 0x7fffffffffffffbcefd36304800000000000007d432143527fffffffffffff50dabb7ee7 <|
  consChunk 288 0x80000000000000568d5daf0a80000000000000511f8d7b3a7fffffffffffffa355cc4d56 <|
  consChunk 288 0x8000000000000016da21cff97fffffffffffffaa198f9c8c7fffffffffffffe62106ef0a <|
  consChunk 288 0x8000000000000011d1a1db0b7fffffffffffffd028d40095800000000000003d31359b70 <|
  consChunk 288 0x8000000000000023557eb347800000000000000a32949bf78000000000000033b49c559c <|
  consChunk 288 0x8000000418ba37bd0856422280000003fae837f51e643d967ffffffffffffffa8a7bd258 <|
  consChunk 288 0x800000017747344db32858138000000226922977a5faf8378000000354bf6603947d1e13 <|
  consChunk 288 0x8000000011fb8a23f92fec2c800000009f2d77feebe5626880000001074498f05fc27dc0 <|
  consChunk 288 0x800000001f1a13eefcbe4b5e800000003d9fc4353712ef718000000069993c1f44e2f742 <|
  consChunk 288 0x8000000006173312f184d11480000000105ee27d002db5c08000000009cd83062f5b036c <|
  consChunk 288 0x8000000009e8d7cc549c0cfc8000000000d0bf3cfd4ed73b800000000c5f64761db9834d <|
  consChunk 288 0x80000000039ae99527d8e30580000000055698dca8c6b59a80000000017636614c5c7345 <|
  consChunk 288 0x800000000072bbeae930296680000000047d187d4454af5b8000000000aa5598c66f44e4 <|
  consChunk 288 0x8000000000000000187332f480000000004d43c371596a7380000000029ab188a5caefbd <|
  0x8000000000071941bd6fb5028000000000071886179c9576800000000000000001929ee9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3837` pass. -/
theorem node3837_first : firstCheck 3837 node3837 = true := by
  cega

/-- The fields `13` to `24` of the node `3837` pass. -/
theorem node3837_second : fieldsCheck 13 12 3837 node3837 = true := by
  cega

/-- The stored value of the node `3838`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3838 : ℕ :=
  consChunk 288 0x7ffffffffffffccd3dea223a7ffffffffffffc576e4f5e7b80000000000003a9209fcabb <|
  consChunk 288 0x7ffffffffffffe6ec14efcdf80000000000001f35ff98ed380000000000002778a97e789 <|
  consChunk 288 0x80000000000000ec0c8c6c7b7fffffffffffff9cb7816899800000000000012b4a40d9cf <|
  consChunk 288 0x7fffffffffffffbc90bd0e58800000000000007dd5b811067fffffffffffff500a331078 <|
  consChunk 288 0x8000000000000056e8774f55800000000000005107e11e637fffffffffffffa2e9bd317c <|
  consChunk 288 0x8000000000000016ff3824207fffffffffffffa9c952e2887fffffffffffffe62c191714 <|
  consChunk 288 0x800000000000001204ebbc4b7fffffffffffffcfebb0d0e8800000000000003d87216ad9 <|
  consChunk 288 0x8000000000000023930f1a50800000000000000a6a34519380000000000000340b5ccc55 <|
  consChunk 288 0x800000041495527910a2395180000003f6bce941ed3c77d17ffffffffffffffa51b485b0 <|
  consChunk 288 0x8000000176254fb23167bd658000000224b33ab20a1b9f678000000351957e842f0d7dce <|
  consChunk 288 0x8000000011f59181827b34c2800000009ee8156caa6a121680000001069cc461a5484532 <|
  consChunk 288 0x800000001f30547b49b4f1b6800000003db1a166ff7e45f480000000698c1a5be77f134e <|
  consChunk 288 0x80000000060fc4c3a1a57c8080000000107453abcf52c7cb8000000009d897458a766812 <|
  consChunk 288 0x8000000009ebcc61b1371f908000000000d0c7dc6ef48ae7800000000c6e94dad423128c <|
  consChunk 288 0x80000000039fa20e4a7e5aef8000000005532e5e12fa790480000000017ca0eef3a88823 <|
  consChunk 288 0x800000000072bb62eebe5f1c80000000047bb75fa38fead88000000000a9afe857226a2a <|
  consChunk 288 0x8000000000000000184d6dca80000000004dc4ead217fceb80000000029633d9d8820bc4 <|
  0x80000000000710858ad61e5e8000000000070fca25520ee980000000000000000190bccb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3838` pass. -/
theorem node3838_first : firstCheck 3838 node3838 = true := by
  cega

/-- The fields `13` to `24` of the node `3838` pass. -/
theorem node3838_second : fieldsCheck 13 12 3838 node3838 = true := by
  cega

/-- The stored value of the node `3839`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3839 : ℕ :=
  consChunk 288 0x7ffffffffffffccc78ab7d2d7ffffffffffffc572fa5db8380000000000003a90ca98ddb <|
  consChunk 288 0x7ffffffffffffe6d77fbfab480000000000001f4a4f12c9b8000000000000278a6cd6fa1 <|
  consChunk 288 0x80000000000000ed09e13db27fffffffffffff9c530a516f800000000000012c6dada277 <|
  consChunk 288 0x7fffffffffffffbc33607044800000000000007e64f687ab7fffffffffffff4f3eb6721d <|
  consChunk 288 0x8000000000000057416de1848000000000000050ed26272e7fffffffffffffa27fe0438e <|
  consChunk 288 0x800000000000001724e954ad7fffffffffffffa97bf5bd2c7fffffffffffffe639295bcc <|
  consChunk 288 0x8000000000000012363e4faf7fffffffffffffcfaee84c34800000000000003dda05a8a8 <|
  consChunk 288 0x8000000000000023d1050974800000000000000aa028575c8000000000000034617d6436 <|
  consChunk 288 0x80000004106b4c6d786a0ebe80000003f28c9057a2efa9737ffffffffffffffa1a041f10 <|
  consChunk 288 0x800000017500fb8858a1a4988000000222d1753d96f5822b800000034e678681d7f0081a <|
  consChunk 288 0x8000000011ef522f5ba8a1aa800000009ea09133b30d41ab8000000105f282b04d61402a <|
  consChunk 288 0x800000001f45ee5a1e9acb9b800000003dc2211eda88cb0a80000000697d041fded777bc <|
  consChunk 288 0x80000000060846558b62f90a8000000010899c67c733e9a48000000009e37e04c8b537d4 <|
  consChunk 288 0x8000000009eed7a5307ce1458000000000d0d62aab0500f6800000000c7dd5b46cc1879d <|
  consChunk 288 0x8000000003a4a5f263d13d9480000000054fc767c80defcf80000000018334d49b357216 <|
  consChunk 288 0x800000000072a684e13f074580000000047ab6f9d92fdaaf8000000000a8ff5235b2482b <|
  consChunk 288 0x8000000000000000182765e280000000004e34af2f66da30800000000292010bd1c08468 <|
  0x80000000000707c40972a2748000000000070708e7c0b5ed8000000000000000018ed85d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3839` pass. -/
theorem node3839_first : firstCheck 3839 node3839 = true := by
  cega

/-- The fields `13` to `24` of the node `3839` pass. -/
theorem node3839_second : fieldsCheck 13 12 3839 node3839 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
