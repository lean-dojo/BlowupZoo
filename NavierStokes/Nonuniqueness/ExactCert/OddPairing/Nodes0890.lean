/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0878
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7120` to `7127` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7120` to `7127`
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

* `node7120` to `node7127`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7120_first`, `_second` to `node7127_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7120`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7120 : ℕ :=
  consChunk 288 0x7ffffffffff87b7f7200a6217ffffffffff57251e184860f80000000000533df9f40be85 <|
  consChunk 288 0x7ffffffffffc8c0d91709a1a8000000000040c1ab8d3cbc4800000000004c4d93b37f387 <|
  consChunk 288 0x8000000000022fc7037789ee7ffffffffffecb2428ae564880000000000218bced17041f <|
  consChunk 288 0x7fffffffffff0221a8d7d4638000000000010debb639f3e57ffffffffffea18747493550 <|
  consChunk 288 0x80000000000096d3ad466c93800000000000b599df5b6a357fffffffffff4a53259d10c3 <|
  consChunk 288 0x80000000000042c4767ae0d37fffffffffff1e0dc983c75d800000000000287849bb997d <|
  consChunk 288 0x7fffffffffffe1e249069c277fffffffffffc58db1a94d688000000000008233f9b9b109 <|
  consChunk 288 0x8000000000003f2b132126f780000000000030fb45beaa13800000000000a28c50fb95f2 <|
  consChunk 288 0x800000e8fb3f97a20e2c18c080000066a49861ae4634f0908000000000000037f5da920e <|
  consChunk 288 0x8000001f5814e91f20261fd0800000214c77f51cca2e1508800000517f2784b0d3f35610 <|
  consChunk 288 0x80000001943d84460a12ab5580000009ebb934589f4cac648000000ebd7305c47fed3f64 <|
  consChunk 288 0x800000026e12e12a6e075b8e800000036809ae148ea5da3d800000064ae99c80bfd70d18 <|
  consChunk 288 0x8000000090854ed0d9e96a22800000011180049b94d04957800000006d1b931ed66188a2 <|
  consChunk 288 0x80000000cc3722a7705054a98000000004ab8729cddd2cbd80000001020cb0dae3274552 <|
  consChunk 288 0x800000005aa4c27908e884bf800000003fc035b46b2a20e180000000140ce587dc043fd5 <|
  consChunk 288 0x8000000002a9761942fbac72800000006511752e8a45baca800000000710f4dc80625f61 <|
  consChunk 288 0x80000000000053f4f151747a80000000007e05f14fe22d188000000029bd523bb40dc0ac <|
  0x80000000009502c5ca60dee6800000000095b9571f981cf88000000000000008e5b6c36d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7120` pass. -/
theorem node7120_first : firstCheck 7120 node7120 = true := by
  cega

/-- The fields `13` to `24` of the node `7120` pass. -/
theorem node7120_second : fieldsCheck 13 12 7120 node7120 = true := by
  cega

/-- The stored value of the node `7121`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7121 : ℕ :=
  consChunk 288 0x7ffffffffff97e31e560af667ffffffffff72f325bbddd068000000000040dc1380dd2f2 <|
  consChunk 288 0x7ffffffffffcf934267f45b7800000000003694e629985d68000000000041f40bbebe220 <|
  consChunk 288 0x800000000001e78ed70ba1057ffffffffffeefc0bb5bf719800000000001bd68fcecdf35 <|
  consChunk 288 0x7fffffffffff12fbd9ee9e5f800000000000defad62686a97ffffffffffed5c72af2be58 <|
  consChunk 288 0x800000000000784405001615800000000000a055ae4a44297fffffffffff669368821159 <|
  consChunk 288 0x8000000000003c4bb9f25a097fffffffffff37d605c466bf8000000000002b4966aed43f <|
  consChunk 288 0x7fffffffffffde30118d1caf7fffffffffffd708e9b35160800000000000749484f80e68 <|
  consChunk 288 0x80000000000034eed45c975f8000000000002d04563f993a8000000000008fb494bdb115 <|
  consChunk 288 0x800000e9ece3364a481fef0080000066c198653d8ea002208000000000000072444e1116 <|
  consChunk 288 0x8000001f830cb80dc47aa3d8800000217d07e8c0415e1be8800000521187da3ba18c4c50 <|
  consChunk 288 0x80000001970d0b8bf212a5ce80000009f6e788c741e8081a8000000ed7c096342e8d2abc <|
  consChunk 288 0x800000027125ab1254eedef2800000036c5a56cb36d29feb80000006562cb6edcdbee727 <|
  consChunk 288 0x8000000091a09e7b589de5c98000000112859fdc211ba324800000006e9213adfccca074 <|
  consChunk 288 0x80000000cdc23ea4088d3567800000000490db63d38e2aba800000010327165c5d65f00d <|
  consChunk 288 0x800000005abe06c9bf6cabeb80000000404cf19226e38cce800000001438dbb00a0e485f <|
  consChunk 288 0x8000000002a74b8ec88e72928000000065e1faccbd3ebfc28000000006fb52f31229e3f2 <|
  consChunk 288 0x800000000000528be81c2407800000000080015785a713298000000029e07cd821159aef <|
  0x800000000095f89898e8c540800000000096bbfe657768368000000000000008d2efc04f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7121` pass. -/
theorem node7121_first : firstCheck 7121 node7121 = true := by
  cega

/-- The fields `13` to `24` of the node `7121` pass. -/
theorem node7121_second : fieldsCheck 13 12 7121 node7121 = true := by
  cega

/-- The stored value of the node `7122`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7122 : ℕ :=
  consChunk 288 0x7ffffffffffa814a9c1bc1b27ffffffffff8eabb316a25c1800000000002ea86c1d34a8f <|
  consChunk 288 0x7ffffffffffd66ca67d96d97800000000002c6db78bd5564800000000003796c549e63eb <|
  consChunk 288 0x8000000000019f23ad1ab8c97fffffffffff14ac25f3b026800000000001627b1b180bc7 <|
  consChunk 288 0x7fffffffffff246eeef08039800000000000b0426b321d667fffffffffff09f5c6d2d96e <|
  consChunk 288 0x80000000000059ef5b98511a8000000000008aedb0040f9e7fffffffffff82b414e59ce9 <|
  consChunk 288 0x80000000000035bff29fbc517fffffffffff51d1dff157b28000000000002dd5446906cc <|
  consChunk 288 0x7fffffffffffdab986e0e0fd7fffffffffffe839ef3a5da780000000000066d226e5dc11 <|
  consChunk 288 0x8000000000002ac9a3a8bb9a80000000000028fdd0027cd48000000000007cb0a630cc3e <|
  consChunk 288 0x800000eaa9840a8852e4314080000066c52b9a2e81f4e08080000000000000b71d330228 <|
  consChunk 288 0x8000001fa72284d0ca9acb1880000021a6770dd8b139d5408000005293205fd7e9433da0 <|
  consChunk 288 0x800000019992af523441f9da80000009ffcee9bfbd31b2fc8000000eef107f84aa377c0c <|
  consChunk 288 0x8000000273b3b2e02236be75800000036fe61386e8dd69b3800000066028a21686d4e382 <|
  consChunk 288 0x80000000929dfd835a7c0a9b80000001134e4a49aa016e3e800000006ff81aac6234fdec <|
  consChunk 288 0x80000000cf24f0b337c3b9df80000000047544c04eb9890a800000010406636e2c9ba682 <|
  consChunk 288 0x800000005ac02b9fc0012e0f8000000040cc28e3af46e9058000000014617a04b634d8eb <|
  consChunk 288 0x8000000002a496b33c85a7f380000000669f9946feb2b6c28000000006e444a77cd9f588 <|
  consChunk 288 0x8000000000005119eb3ac84b8000000000821474743fb8678000000029f9eec6f0a7006b <|
  0x800000000096c99ddf5ae635800000000097999406c0e6828000000000000008bf967ac8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7122` pass. -/
theorem node7122_first : firstCheck 7122 node7122 = true := by
  cega

/-- The fields `13` to `24` of the node `7122` pass. -/
theorem node7122_second : fieldsCheck 13 12 7122 node7122 = true := by
  cega

/-- The stored value of the node `7123`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7123 : ℕ :=
  consChunk 288 0x7ffffffffffb83d6109e59c67ffffffffffaa350a91fc83f800000000001cb3332afd382 <|
  consChunk 288 0x7ffffffffffdd466ee15b1788000000000022557f6b3ea26800000000002d3f9c91b68fe <|
  consChunk 288 0x80000000000156ca5ea5326a7fffffffffff39c0deb5eb6880000000000108460a6f051a <|
  consChunk 288 0x7fffffffffff3665d7691eb680000000000081ecece8a7177fffffffffff3de2854392b7 <|
  consChunk 288 0x8000000000003bf1910cf577800000000000757714cff5be7fffffffffff9e9cd7673e7e <|
  consChunk 288 0x8000000000002f264bef023c7fffffffffff6be79479cdbe800000000000301c5de437e7 <|
  consChunk 288 0x7fffffffffffd77ed5991ed37ffffffffffff9124549b9e080000000000058fadee8aa6e <|
  consChunk 288 0x80000000000020c379b40ad480000000000024eda13cad4e8000000000006993ef979e46 <|
  consChunk 288 0x800000eb30658621ce750e0080000066af4df176c6241f608000000000000106cc137afc <|
  consChunk 288 0x8000001fc4327ebbe1a40fd080000021c89cfb5ff969b5b0800000530376da790be71c70 <|
  consChunk 288 0x800000019bcc8a6c11ca459c8000000a0664fcc96ac0d9148000000f034de1fcfe66b5b4 <|
  consChunk 288 0x8000000275b9fc80e9e8387e8000000372a9254d18362d4e8000000668d4b201a21d8e34 <|
  consChunk 288 0x80000000937c9a8a45190ee78000000113d94359fb93c55e80000000714cd07e46dbce3b <|
  consChunk 288 0x80000000d05e4f31ba4fff01800000000458d387ddd85ceb8000000104a91dda677aa917 <|
  consChunk 288 0x800000005aaadb9b3a57b06380000000413d743f566140bf800000001486b0bdc6410a45 <|
  consChunk 288 0x8000000002a15853fea6e72e800000006749d126bda4448b8000000006cbd843c62fb115 <|
  consChunk 288 0x8000000000004fa008a351b98000000000843d23babf188f800000002a0992ef43f1a1e4 <|
  0x800000000097762b2a9ff218800000000098526c957d4beb8000000000000008abb21eec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7123` pass. -/
theorem node7123_first : firstCheck 7123 node7123 = true := by
  cega

/-- The fields `13` to `24` of the node `7123` pass. -/
theorem node7123_second : fieldsCheck 13 12 7123 node7123 = true := by
  cega

/-- The stored value of the node `7124`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7124 : ℕ :=
  consChunk 288 0x7ffffffffffc84e8bee823b27ffffffffffc57674b8abb09800000000000b0bc5d67c397 <|
  consChunk 288 0x7ffffffffffe41a37630e11d8000000000018554210daa6c8000000000022f81a29bf1a4 <|
  consChunk 288 0x8000000000010ec598d523bc7fffffffffff5eda3f28c456800000000000af19221ff38c <|
  consChunk 288 0x7fffffffffff48cb72f0f1a6800000000000542309a02aea7fffffffffff715e9b66188a <|
  consChunk 288 0x8000000000001e6537a2793f80000000000060067eda9a8a7fffffffffffba36630f2288 <|
  consChunk 288 0x8000000000002883e32c3a517fffffffffff85fdfc6f0460800000000000321f86832adb <|
  consChunk 288 0x7fffffffffffd47fdb3587d58000000000000984640486c98000000000004b1c5cc100f7 <|
  consChunk 288 0x80000000000016e3d9e5416780000000000020d9885a01af800000000000567176d3e3bc <|
  consChunk 288 0x800000eb80ea046c1ba9be80800000668009dcedabffb5a0800000000000016175bc4f6b <|
  consChunk 288 0x8000001fda1cd55dcd3ef92080000021e3558ed95d8202e880000053621b32e00083b830 <|
  consChunk 288 0x800000019db8d51eb9c7f6258000000a0aa0cce00b4c465c8000000f1465a78dc9f65df0 <|
  consChunk 288 0x800000027735cb02e94b30038000000374a04d9852d8d88e800000067028f18aeaefec72 <|
  consChunk 288 0x80000000943bb69d31913e92800000011425f6570490692d80000000728f69e2c6fcb6cb <|
  consChunk 288 0x80000000d16d829c5bf6c30a80000000043b99fe906a229f80000001050decc80e1b5eb4 <|
  consChunk 288 0x800000005a7dd5b8a7cba2a28000000041a075a0ac64fb508000000014a872e231798f32 <|
  consChunk 288 0x80000000029d909f235b03008000000067e025f8ecdd89088000000006b21e66e593e495 <|
  consChunk 288 0x8000000000004e1f4ad57470800000000086790f98950170800000002a0f5e92e5535444 <|
  0x800000000097feaa46a1061b800000000098e6f0f6dea9ce80000000000000089749cbbc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7124` pass. -/
theorem node7124_first : firstCheck 7124 node7124 = true := by
  cega

/-- The fields `13` to `24` of the node `7124` pass. -/
theorem node7124_second : fieldsCheck 13 12 7124 node7124 = true := by
  cega

/-- The stored value of the node `7125`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7125 : ℕ :=
  consChunk 288 0x7ffffffffffd83a036e6d5927ffffffffffe05858b4850df7fffffffffff9c0a06ddd45e <|
  consChunk 288 0x7ffffffffffeae1d5d52b73b800000000000e759e6438f308000000000018c967f15e0bd <|
  consChunk 288 0x800000000000c7558d99baa57fffffffffff83d4b5f8893b800000000000573ff9d6d604 <|
  consChunk 288 0x7fffffffffff5b8ab4ceba41800000000000270b7b75c1fc7fffffffffffa43d3e51543f <|
  consChunk 288 0x800000000000016378c80d3e8000000000004aafe894234c7fffffffffffd56a899ce0f3 <|
  consChunk 288 0x80000000000021ddc096e61f7fffffffffff9ffcae4e7a3b80000000000033dfe343b19c <|
  consChunk 288 0x7fffffffffffd1bc2ba705768000000000001983c2fa86158000000000003d43ef063982 <|
  consChunk 288 0x8000000000000d31cd17b31c8000000000001cc70c5fa465800000000000435bc37d4c21 <|
  consChunk 288 0x800000eb9a93a501316f3a40800000663777fa307e36dca080000000000001c71994460f <|
  consChunk 288 0x8000001fe8c5c8f0bc22bc8880000021f6810ac61915a7f880000053aea7a50fd884e810 <|
  consChunk 288 0x800000019f55e063691cc5ae8000000a0c7ad6140ddc5f148000000f2246887db360cac0 <|
  consChunk 288 0x800000027824a2e28d338cb28000000375c8d062adc0cd7080000006761e2211ae9fb3c9 <|
  consChunk 288 0x8000000094daa54f416e445e800000011433faa08b4fc5118000000073bf254042daf4b4 <|
  consChunk 288 0x80000000d251c415cdeac72680000000041dac4c8c659cbe8000000105339b363fed076d <|
  consChunk 288 0x800000005a38ee73f96d94778000000041f4d890b5ec31c98000000014c6b5f2abe7229a <|
  consChunk 288 0x8000000002993f4db7c9b8d18000000068621d7af4224caa80000000069729df85120237 <|
  consChunk 288 0x8000000000004c98b7bd186e800000000088c5aa798142cc800000002a0b5158c25bb360 <|
  0x8000000000986396919c9023800000000099579bb280197e800000000000000882648e54

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7125` pass. -/
theorem node7125_first : firstCheck 7125 node7125 = true := by
  cega

/-- The fields `13` to `24` of the node `7125` pass. -/
theorem node7125_second : fieldsCheck 13 12 7125 node7125 = true := by
  cega

/-- The stored value of the node `7126`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7126 : ℕ :=
  consChunk 288 0x7ffffffffffe7f240f82b49f7fffffffffffac45371ac2d37ffffffffffe8df522933fdb <|
  consChunk 288 0x7fffffffffff19760f05bbe28000000000004bec53d990ab800000000000ebc474bd5438 <|
  consChunk 288 0x80000000000080b7ad458ec07fffffffffffa88df376332180000000000001022173d3c3 <|
  consChunk 288 0x7fffffffffff6e8ec4fc06527ffffffffffffacae3343d967fffffffffffd653d1270366 <|
  consChunk 288 0x7fffffffffffe503fe33d07e80000000000035868d8de00a7ffffffffffff0245027120e <|
  consChunk 288 0x8000000000001b38d13338b77fffffffffffb9cc1b9c3d91800000000000355ee40c1cd8 <|
  consChunk 288 0x7fffffffffffcf3316dd5b978000000000002904e0d129fd8000000000002f7e73351a9f <|
  consChunk 288 0x80000000000003b3ddb1d38180000000000018bb75ec9f3f8000000000003064c72af1e1 <|
  consChunk 288 0x800000eb7d054a41e9f1d7c080000065d5bf014e8568489080000000000002379325f345 <|
  consChunk 288 0x8000001ff015ccb49e267e488000002202043e1a7691227080000053e8c11b596dfcf930 <|
  consChunk 288 0x80000001a0a2135f9e3744ae8000000a0bed1524eec6276e8000000f2ce117b247a37e2c <|
  consChunk 288 0x8000000278844ec548c64e4a80000003762077a824d4632e800000067aadc02253762564 <|
  consChunk 288 0x800000009558ccfe2164bd69800000011403141bd9f22fe78000000074db488f7db77e37 <|
  consChunk 288 0x80000000d30a5cbd4978a9908000000003ff204a6c8a81238000000105191b51ab0e317b <|
  consChunk 288 0x8000000059dc10e53585f4ac80000000423a5253da6e1b068000000014e171a57eedef1b <|
  consChunk 288 0x80000000029463cd5cda88378000000068cf3f5ba563dcd980000000067b0f717d156b77 <|
  consChunk 288 0x8000000000004b0d4faaebb280000000008b2029d09490c18000000029fd753602d50cb8 <|
  0x800000000098a57a043f1b22800000000099a4f6028f715080000000000000086d101cf7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7126` pass. -/
theorem node7126_first : firstCheck 7126 node7126 = true := by
  cega

/-- The fields `13` to `24` of the node `7126` pass. -/
theorem node7126_second : fieldsCheck 13 12 7126 node7126 = true := by
  cega

/-- The stored value of the node `7127`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7127 : ℕ :=
  consChunk 288 0x7fffffffffff76a6ba09c3638000000000014a54b6a0e7977ffffffffffd874735962424 <|
  consChunk 288 0x7fffffffffff835365a1c5277fffffffffffb3871ff457858000000000004d9089e976f8 <|
  consChunk 288 0x8000000000003b26696867a67fffffffffffcce5108f56d77fffffffffffaca2e4581d56 <|
  consChunk 288 0x7fffffffffff81c31e6d51e97fffffffffffcf83a94a6408800000000000077a0c06d6c0 <|
  consChunk 288 0x7fffffffffffc95cdf40e67c800000000000209cd5d74efa8000000000000a500003f009 <|
  consChunk 288 0x8000000000001499e16b13c87fffffffffffd355ab2dfc70800000000000369e3d255c12 <|
  consChunk 288 0x7fffffffffffcce3ae47aa2880000000000037fd48504f4b80000000000021d8474b7802 <|
  consChunk 288 0x7ffffffffffffa7014faae4e80000000000014bbc8d138118000000000001d9dc814837e <|
  consChunk 288 0x800000eb2803ab6c2d7b4ec0800000655b13f96861a0058080000000000002b29bdd97d7 <|
  consChunk 288 0x8000001feff9bb1c713841888000002205c8b37ea8412678800000541017b72b808e68c0 <|
  consChunk 288 0x80000001a19beb79f426794c8000000a08f31a819cb5bb728000000f3427d72c2de67788 <|
  consChunk 288 0x800000027852e6a7a65513248000000375a59854b1840912800000067dd20d960c9fcf8f <|
  consChunk 288 0x8000000095b5a73ede04644c80000001139333dc1a308ed38000000075e3201f9cfe3f49 <|
  consChunk 288 0x80000000d396a5f36f55fd338000000003e00d3589d3a1118000000104bd8a8beaa1a191 <|
  consChunk 288 0x8000000059673fc8d779e242800000004270a218a18fe25a8000000014f89fbe188cf0c1 <|
  consChunk 288 0x80000000028efd62e58730a5800000006927159fdc6b37a980000000065de58987814bd2 <|
  consChunk 288 0x800000000000497e0c6396ac80000000008d858375d3299d8000000029e5de34c151171f <|
  0x800000000098c4ef212b4caf800000000099cf99b6e7b2e380000000000000085762d8f5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7127` pass. -/
theorem node7127_first : firstCheck 7127 node7127 = true := by
  cega

/-- The fields `13` to `24` of the node `7127` pass. -/
theorem node7127_second : fieldsCheck 13 12 7127 node7127 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
