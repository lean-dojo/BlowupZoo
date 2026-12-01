/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0873
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7080` to `7087` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7080` to `7087`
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

* `node7080` to `node7087`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7080_first`, `_second` to `node7087_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7080`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7080 : ℕ :=
  consChunk 288 0x7ffffffffff1ac42c1201f577fffffffffe6c9d8162f4f808000000000125d0874fc984b <|
  consChunk 288 0x7ffffffffffa45ab7494dd618000000000095b8513789edc800000000008f2645d0b06cd <|
  consChunk 288 0x800000000003dd297e687d787ffffffffffe56b5cecb69ba80000000000570627699bb1a <|
  consChunk 288 0x7fffffffffffaa44b6e79e14800000000002c2112bcfd47a7ffffffffffd009cf601b115 <|
  consChunk 288 0x800000000001c5efbdd23ec08000000000010b99ac9dced57ffffffffffe26e49c69cbf0 <|
  consChunk 288 0x8000000000007647997720d87ffffffffffebc12474815747fffffffffff80431f2402f8 <|
  consChunk 288 0x8000000000008a6e0633fdac7ffffffffffed44ec4b5107a800000000000a1959d7229fc <|
  consChunk 288 0x800000000000b8992aafe3147ffffffffffffc8d57a0446e800000000000e0155394ad10 <|
  consChunk 288 0x80000075aeeb7085de6344e080000033f01587d1047b2f707fffffffffffe6580a2ed333 <|
  consChunk 288 0x8000000fd0cb2bbfe79c61f4800000110522be8aab79f5fc800000293101c7cd0eb8cdf8 <|
  consChunk 288 0x80000000d7dcfbbe5b51ada6800000050abf52484fd94ae9800000077c6003815593ef8e <|
  consChunk 288 0x8000000140cc70393174834780000001be79f956c06c99308000000327396d909fca31ab <|
  consChunk 288 0x80000000475a4a79b24caf83800000008cac0cfb227488a68000000036720edd72f079e7 <|
  consChunk 288 0x80000000616a6b21acb7caed8000000004c619dffc8dd25b800000008b05008ce200aa0d <|
  consChunk 288 0x800000003493fa382e20c5d8800000001ea8907a97bb63dc80000000095be5a8754266f1 <|
  consChunk 288 0x8000000002177388ae4119b8800000002ede911363de01b280000000063291da5fdb8ef3 <|
  consChunk 288 0x8000000000005122ca822bbf80000000007c732c38ea553c800000001753b58a8277429c <|
  0x8000000000589e2d4203e3ae800000000052eabe09bbc37d8000000000000009a58d9e1c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7080` pass. -/
theorem node7080_first : firstCheck 7080 node7080 = true := by
  cega

/-- The fields `13` to `24` of the node `7080` pass. -/
theorem node7080_second : fieldsCheck 13 12 7080 node7080 = true := by
  cega

/-- The stored value of the node `7081`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7081 : ℕ :=
  consChunk 288 0x7ffffffffff0fd2fe808ab047fffffffffe5a2e8573216388000000000131749917efcf7 <|
  consChunk 288 0x7ffffffffff9f95bca512c95800000000009c6aba0b738f880000000000963e0c60fb3d6 <|
  consChunk 288 0x8000000000040f4f613751507ffffffffffe3cd4bd054b11800000000005ab6839b8b14a <|
  consChunk 288 0x7fffffffffff9bedeb89a939800000000002e1269789773c7ffffffffffcde48ead0f9e0 <|
  consChunk 288 0x800000000001da48aa4200c58000000000011a9dcbf3047d7ffffffffffe1547f97df36e <|
  consChunk 288 0x80000000000079d22adc55ce7ffffffffffeaa016c1a66da7fffffffffff801e7c0d2ad1 <|
  consChunk 288 0x8000000000008b1614a4eb827ffffffffffec8fc6a1c188f800000000000ab6f9a0baf24 <|
  consChunk 288 0x800000000000bf5d1d5cba8d800000000000011e494f1690800000000000ed15e31ce7ec <|
  consChunk 288 0x80000077cc21713d021601e080000034f86d0fd2c7a97ab07fffffffffffe7ba867d2595 <|
  consChunk 288 0x80000010150436cb1092724c800000114d650da5bbe99b2880000029d75954ec27ca7018 <|
  consChunk 288 0x80000000db26d1408dceeca38000000520e44fba4c5ca6ec800000079b3b95a03d68472c <|
  consChunk 288 0x80000001465da3e9c32b499c80000001c5c46f3d9811c38980000003348e205119cfa8b0 <|
  consChunk 288 0x800000004878dfaf2235bc15800000008f4840641dbe4aac8000000037356d49c657cb1b <|
  consChunk 288 0x80000000633a05455db06c428000000004e00defd8bb0a2d800000008d0d00c85c647c66 <|
  consChunk 288 0x8000000035413e9bcdba364b800000001f1f2a2478aac77a80000000098f8a29568aff94 <|
  consChunk 288 0x8000000002181962752efd84800000002fda917a53c91166800000000649f1f8f73fb05c <|
  consChunk 288 0x800000000000528dceab88af80000000007b910e25f6deb2800000001797a819362612a7 <|
  0x80000000005a7dd1daeac79d800000000054c417c3c9c85f8000000000000009b40dc4d8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7081` pass. -/
theorem node7081_first : firstCheck 7081 node7081 = true := by
  cega

/-- The fields `13` to `24` of the node `7081` pass. -/
theorem node7081_second : fieldsCheck 13 12 7081 node7081 = true := by
  cega

/-- The stored value of the node `7082`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7082 : ℕ :=
  consChunk 288 0x7ffffffffff05054c2b1c0187fffffffffe48148c036022f800000000013cbfdbc378181 <|
  consChunk 288 0x7ffffffffff9ada2430d3daf80000000000a2fdf5814c05e800000000009d41885705b58 <|
  consChunk 288 0x80000000000440f2af3828647ffffffffffe22e796595019800000000005e52167e619c3 <|
  consChunk 288 0x7fffffffffff8d0742397cf1800000000002ff85fe9627f67ffffffffffcbc82820460ed <|
  consChunk 288 0x800000000001ee2330f0cc9f8000000000012999fb3b82a07ffffffffffe04265f547358 <|
  consChunk 288 0x8000000000007d492d09127a7ffffffffffe97f6f45993757fffffffffff8060772f5f32 <|
  consChunk 288 0x8000000000008b56a38c78057ffffffffffebe20999ab92f800000000000b554bf944a59 <|
  consChunk 288 0x800000000000c5e2d551a74180000000000005d9d83907c7800000000000fa1cb8856167 <|
  consChunk 288 0x80000079fe55f18266300280800000360f0400d927c052587fffffffffffe926c37071a7 <|
  consChunk 288 0x800000105bcd75ed71cbaf3080000011978e0480c6b116248000002a8250b04a8e9b5a78 <|
  consChunk 288 0x80000000de73480e60f0ab048000000537f35e8087f2ce8280000007bab6539ceedaeb4e <|
  consChunk 288 0x800000014c1d934aa754b2d980000001cd525cd01d124054800000034236c9acfdda6702 <|
  consChunk 288 0x80000000499dfe2921e577f38000000091fd9b5388edc4db8000000037ed70b267d8b1e2 <|
  consChunk 288 0x80000000651433fcc92fdc728000000004f93e48df2ca0f6800000008f27f540e91d2e87 <|
  consChunk 288 0x8000000035f7a6d8dc07d566800000001f984e5ba99674738000000009c4a015567065fd <|
  consChunk 288 0x80000000021837a68348bb7e8000000030db007e76e27cc28000000006611f70d9dc5db9 <|
  consChunk 288 0x80000000000053f21a5d216980000000007aaad43ec25acb8000000017e02244e3ad176a <|
  0x80000000005c367a24edcdb1800000000056773b96b91d2c8000000000000009c139de00

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7082` pass. -/
theorem node7082_first : firstCheck 7082 node7082 = true := by
  cega

/-- The fields `13` to `24` of the node `7082` pass. -/
theorem node7082_second : fieldsCheck 13 12 7082 node7082 = true := by
  cega

/-- The stored value of the node `7083`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7083 : ℕ :=
  consChunk 288 0x7fffffffffefa6db18d6bf6b7fffffffffe3670676e2046480000000001479c5f73d6ddc <|
  consChunk 288 0x7ffffffffff962febeb2dc7c80000000000a9663ec37d04f80000000000a42491f5635f0 <|
  consChunk 288 0x80000000000471bee6699bde7ffffffffffe091921f5d35f8000000000061d2474e86fc1 <|
  consChunk 288 0x7fffffffffff7da541be9f578000000000031cf869009ce37ffffffffffc9b8605c2cbd0 <|
  consChunk 288 0x800000000002015a4ff71a7580000000000138753b6cd09f7ffffffffffdf39f0ba8ff2c <|
  consChunk 288 0x80000000000080a758d0c1d77ffffffffffe86107b5080fe7fffffffffff810b23589f64 <|
  consChunk 288 0x8000000000008b2d2aa99ea87ffffffffffeb3d12ec93c7b800000000000bf34e5387b17 <|
  consChunk 288 0x800000000000cc1dfb6642018000000000000ab8187b63728000000000010714b8e7611b <|
  consChunk 288 0x8000007c4945c5ac4e54fc608000003734f2762bd9b5d0d87fffffffffffea99ad8934c4 <|
  consChunk 288 0x80000010a5ab07b1419ef35880000011e43ea7fc5726de988000002b336cf0db29711b88 <|
  consChunk 288 0x80000000e1cb9e9def48fcce800000055013109b342de2bd80000007db1c1ca2cb247b7c <|
  consChunk 288 0x800000015215e50e308dc1f580000001d532a67c4e75010b8000000350526f86e78d5298 <|
  consChunk 288 0x800000004acccc826bfbe7ee8000000094cf461b6485a36480000000389da28f1c26ed74 <|
  consChunk 288 0x8000000066fcd6a1b85ee82e8000000005117f33b70f7a3080000000915a9f87f3d3b4e9 <|
  consChunk 288 0x8000000036b8a6df790eaf4b80000000201580d0b25191648000000009fb4ec69a295606 <|
  consChunk 288 0x80000000021808574c84afa58000000031e1a35377bab4b2800000000677ffc589efc591 <|
  consChunk 288 0x800000000000554e4ca1c94f800000000079c4668cbf48c680000000182de026c214b05f <|
  0x80000000005dc5fdd327eb1780000000005802008a0f13c98000000000000009cd13a365

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7083` pass. -/
theorem node7083_first : firstCheck 7083 node7083 = true := by
  cega

/-- The fields `13` to `24` of the node `7083` pass. -/
theorem node7083_second : fieldsCheck 13 12 7083 node7083 = true := by
  cega

/-- The stored value of the node `7084`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7084 : ℕ :=
  consChunk 288 0x7fffffffffef01f20c7ef4c47fffffffffe2563426c646df8000000000151f448efa5274 <|
  consChunk 288 0x7ffffffffff919f42ede895780000000000af97b02a0850c80000000000aadac5190c2f2 <|
  consChunk 288 0x800000000004a15dcb2e13777ffffffffffdef95c7760d178000000000065307264d15ae <|
  consChunk 288 0x7fffffffffff6dde77044da28000000000033946a67a4fb97ffffffffffc7b909b8f96a5 <|
  consChunk 288 0x80000000000213c8f262aae78000000000014715c130ca697ffffffffffde3d14482ebab <|
  consChunk 288 0x80000000000083e74f2638277ffffffffffe746c9c8bac9f7fffffffffff821fbc666f06 <|
  consChunk 288 0x8000000000008a97f3f2b7af7ffffffffffeaa239f3724bf800000000000c8ff377d0189 <|
  consChunk 288 0x800000000000d20268a2a8978000000000000fb092e58d8a80000000000113e7ef6d0e54 <|
  consChunk 288 0x8000007eaffcc637e7fa3960800000386af0f5cc3bf2c5887fffffffffffec10299a15f1 <|
  consChunk 288 0x80000010f30b6d47573bc974800000123402e68fd378f1dc8000002bec0365b9b9032408 <|
  consChunk 288 0x80000000e53849e47008e192800000056962c933dd66c24780000007fcb0844f6d5bacc6 <|
  consChunk 288 0x80000001584e8ae12e0ff8b980000001dd71e3efc49176ec800000035efc630aab65cba7 <|
  consChunk 288 0x800000004c082102a3a712188000000097bfb58e24e40b9980000000394997da8ff37465 <|
  consChunk 288 0x8000000068f761b20de18601800000000528a8cc5c33ce028000000093a8f673f46cf043 <|
  consChunk 288 0x8000000037855c4a15eec1d3800000002098251395e8a9b4800000000a33b7372de50d95 <|
  consChunk 288 0x800000000217c3045a003b9b8000000032f012751002139580000000068e78bbef12e5fe <|
  consChunk 288 0x80000000000056a10204cf68800000000078e101cbaeed3b8000000018817847c77d92d9 <|
  0x80000000005f2a697f9f8d988000000000596272221bd0eb8000000000000009d79bbf03

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7084` pass. -/
theorem node7084_first : firstCheck 7084 node7084 = true := by
  cega

/-- The fields `13` to `24` of the node `7084` pass. -/
theorem node7084_second : fieldsCheck 13 12 7084 node7084 = true := by
  cega

/-- The stored value of the node `7085`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7085 : ℕ :=
  consChunk 288 0x7fffffffffee62caa2265b587fffffffffe150e3c4cded6f800000000015bb2150f86419 <|
  consChunk 288 0x7ffffffffff8d3071840c54280000000000b586667a28fab80000000000b157a5d59cec0 <|
  consChunk 288 0x800000000004cf786395dce67ffffffffffdd68b0d9b5b10800000000006865fcf35c21b <|
  consChunk 288 0x7fffffffffff5dcb371c24488000000000035439f144c1627ffffffffffc5cdf8fc36691 <|
  consChunk 288 0x800000000002254a5fe85923800000000001556140cbf62e7ffffffffffdd4dbfcaf4d16 <|
  consChunk 288 0x8000000000008703a5bd73b67ffffffffffe632a9c4a120b7fffffffffff839ea1874a60 <|
  consChunk 288 0x8000000000008996221180777ffffffffffea12cb752e07a800000000000d2a269cb200a <|
  consChunk 288 0x800000000000d7844c6e11d180000000000014ba609c396a800000000001207fcad82576 <|
  consChunk 288 0x8000008134cc0727559ae76080000039b15836f9aaded6a07fffffffffffed87207222ea <|
  consChunk 288 0x8000001144462266ad7a08b880000012874f7362a17176d08000002cad348bbc9b2caa68 <|
  consChunk 288 0x80000000e8c0cd390daf49138000000583fa62c6607cb8f4800000081fadb8eaa21ac218 <|
  consChunk 288 0x800000015ecda9fb202455d380000001e61a355446dc899d800000036e4bd2ea21aa002b <|
  consChunk 288 0x800000004d5274fdb7475b41800000009ad0a5998c6b41f28000000039f4db3dfac4e4c0 <|
  consChunk 288 0x800000006b06ce663000c3b880000000053e97c62f13f9c88000000096161b457e68c72a <|
  consChunk 288 0x80000000385e8df7fec8b7a98000000021217805016d9268800000000a6df39dd4b784da <|
  consChunk 288 0x8000000002179b26eb49685b800000003407b10c474c8b348000000006a471382511affd <|
  consChunk 288 0x80000000000057e8d80de0618000000000780335113aa56e8000000018db5b155d16a572 <|
  0x8000000000606201c5ca5ddf80000000005a96d37b8150148000000000000009e115d520

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7085` pass. -/
theorem node7085_first : firstCheck 7085 node7085 = true := by
  cega

/-- The fields `13` to `24` of the node `7085` pass. -/
theorem node7085_second : fieldsCheck 13 12 7085 node7085 = true := by
  cega

/-- The stored value of the node `7086`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7086 : ℕ :=
  consChunk 288 0x7fffffffffedca9443c5d8be7fffffffffe059205c34b6f68000000000164c0da8a8af12 <|
  consChunk 288 0x7ffffffffff88ebc0eb76ed180000000000bb26a409c393980000000000b78ec5529e6cd <|
  consChunk 288 0x800000000004fbb7f53b60537ffffffffffdbe2714e30474800000000006b6c689ab4758 <|
  consChunk 288 0x7fffffffffff4d855a59d9298000000000036d9c8f7cb6a57ffffffffffc3fafa06fd93b <|
  consChunk 288 0x80000000000235baab2dba7b800000000001633d3b92adc27ffffffffffdc6dd795de938 <|
  consChunk 288 0x80000000000089f6f4184ff07ffffffffffe526a0d722b2d7fffffffffff85875316e104 <|
  consChunk 288 0x8000000000008827b33fe31d7ffffffffffe990059f5d355800000000000dc0ce98c487b <|
  consChunk 288 0x800000000000dc98510d3a6580000000000019cc482f620f8000000000012cc55d805303 <|
  consChunk 288 0x80000083d94592168ceb55608000003b08235ce407bf9da07fffffffffffeefb8a691614 <|
  consChunk 288 0x80000011999ae286e8413f5880000012de806015b1fa88c48000002d77e8b3da7834d990 <|
  consChunk 288 0x80000000ec6b9b9a3b55ec75800000059fea0acbd09d49a7800000084443ba9883eb39e6 <|
  consChunk 288 0x800000016597914106e7d58880000001ef332a9951626eac800000037e538004bff59460 <|
  consChunk 288 0x800000004eaddb7ca1ab2be1800000009e03187108a79827800000003aa2d8b76dad13f7 <|
  consChunk 288 0x800000006d2d8e797d3254e98000000005532def4effc7fb8000000098a4551faf556734 <|
  consChunk 288 0x800000003944addae24c00268000000021b28ab1a9946907800000000aaa17268e5286b3 <|
  consChunk 288 0x800000000217bec4ef530362800000003529a64258fff0fa8000000006b9d1eb856afacb <|
  consChunk 288 0x800000000000592470a60ac98000000000772ce78f464fc480000000193bd342cf3cd516 <|
  0x8000000000616b4372460f1580000000005b9d9fa9dd93ea8000000000000009e98e8555

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7086` pass. -/
theorem node7086_first : firstCheck 7086 node7086 = true := by
  cega

/-- The fields `13` to `24` of the node `7086` pass. -/
theorem node7086_second : fieldsCheck 13 12 7086 node7086 = true := by
  cega

/-- The stored value of the node `7087`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7087 : ℕ :=
  consChunk 288 0x7fffffffffed3a794e6d8bf97fffffffffdf70e800a5a0b8800000000016d0c8900247b9 <|
  consChunk 288 0x7ffffffffff84d9632c2762a80000000000c06cf32dc458e80000000000bd73e64835bb8 <|
  consChunk 288 0x80000000000525c701785a227ffffffffffda69810729058800000000006e3d6686d13dd <|
  consChunk 288 0x7fffffffffff3d27f1d729e0800000000003853a703e07147ffffffffffc243c4a8996c1 <|
  consChunk 288 0x80000000000244f71cef6d27800000000001708f4d7383a57ffffffffffdb9f2fa25200b <|
  consChunk 288 0x8000000000008cbbe0f786647ffffffffffe424a769c89377fffffffffff87d874168db3 <|
  consChunk 288 0x800000000000864d807eda407ffffffffffe91b143875862800000000000e52d11d7b928 <|
  consChunk 288 0x800000000000e133bdd792588000000000001edcdb723a8f80000000000138a19eab8919 <|
  consChunk 288 0x800000869e3d36e91f1307008000003c6ef45a61effe83a07ffffffffffff06a7aaf5080 <|
  consChunk 288 0x80000011f3319088da54aed48000001339d86d048534bcf48000002e4cce49b39d3c4248 <|
  consChunk 288 0x80000000f03e0265645a5dc780000005bd3a4ef5c10b81d3800000086a97e1a9f3589460 <|
  consChunk 288 0x800000016caebc07865c71fe80000001f8c1bbdb941388c6800000038f21938c7e13dce2 <|
  consChunk 288 0x80000000501bfb25c0537a3780000000a15759e42dee2953800000003b56cb3b2fd99789 <|
  consChunk 288 0x800000006f6d8428a28bbe318000000005665270e9eabc8b800000009b55125b2a6debe3 <|
  consChunk 288 0x800000003a37dcac45cf5d3080000000224c3e9db1ef33c1800000000ae82dc7f6f72681 <|
  consChunk 288 0x80000000021855629533cd00800000003656d88f9ff18a918000000006ce85ccdbe5e526 <|
  consChunk 288 0x8000000000005a52755a6ff78000000000765f65ab9c68358000000019a306f847107280 <|
  0x80000000006244e6c83a637b80000000005c758cc5116d378000000000000009f0b60355

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7087` pass. -/
theorem node7087_first : firstCheck 7087 node7087 = true := by
  cega

/-- The fields `13` to `24` of the node `7087` pass. -/
theorem node7087_second : fieldsCheck 13 12 7087 node7087 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
