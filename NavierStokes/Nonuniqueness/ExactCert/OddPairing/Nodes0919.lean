/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0907
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7352` to `7359` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7352` to `7359`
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

* `node7352` to `node7359`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7352_first`, `_second` to `node7359_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7352`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7352 : ℕ :=
  consChunk 288 0x7ffffffffffff3c0687a98257fffffffffffe461b81bf03380000000000022517362574a <|
  consChunk 288 0x7ffffffffffff875ddd3e6a2800000000000068591df1d0480000000000005438bb8ab69 <|
  consChunk 288 0x8000000000000240127eac557ffffffffffffefcca5970a680000000000002f443414ef9 <|
  consChunk 288 0x8000000000000023b9755a1a800000000000021c37e02d5e7ffffffffffffc0efb16710c <|
  consChunk 288 0x80000000000001637f0be3c9800000000000011cd99ce8087fffffffffffff4813971f4c <|
  consChunk 288 0x800000000000009e7e3a502e7ffffffffffffe5257c1bc2580000000000000d2ce63fbda <|
  consChunk 288 0x800000000000000d52bd8107800000000000000921d2031c800000000000016c05281df0 <|
  consChunk 288 0x800000000000016b843dadcc7fffffffffffff5ce7836aa0800000000000003145efb27e <|
  consChunk 288 0x80000003fba9b27ce6f8b4b48000000333c8275659c9c0927fffffffffffffe2a1f877f5 <|
  consChunk 288 0x80000000880b7432beedb1ed80000000b4c73839306036f480000001cba49cd9cc247fbf <|
  consChunk 288 0x8000000005a61d6c3d77dde4800000002be528b3268ba7438000000061458e5226285c23 <|
  consChunk 288 0x8000000008e81f1f8cc272c080000000170463bc37ebd9e9800000002010cf3faf710538 <|
  consChunk 288 0x800000000317a6519240f3788000000005dc20b1edce640d8000000002644b8e9207861c <|
  consChunk 288 0x800000000449a608091bae0e800000000029361f99c0e56180000000056fd89e8ec78e7e <|
  consChunk 288 0x80000000014d098b67fb96178000000001aefc951c9faca4800000000086ab7ebaee3f65 <|
  consChunk 288 0x80000000001da07ad989f20d80000000023cfdb1eadbbcf58000000000174b68f098b0db <|
  consChunk 288 0x8000000000000034ba75b412800000000008faa9a546654b80000000013e1d85d6435e4d <|
  0x80000000000d10011cae64ae80000000000d255e644b3bee80000000000000003e4c8f12

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7352` pass. -/
theorem node7352_first : firstCheck 7352 node7352 = true := by
  cega

/-- The fields `13` to `24` of the node `7352` pass. -/
theorem node7352_second : fieldsCheck 13 12 7352 node7352 = true := by
  cega

/-- The stored value of the node `7353`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7353 : ℕ :=
  consChunk 288 0x7ffffffffffff3c9fdf3a5157fffffffffffe4bcb10dae3280000000000021edf3293f82 <|
  consChunk 288 0x7ffffffffffff886271136108000000000000671c1aed26e80000000000005458adf1161 <|
  consChunk 288 0x80000000000002379ac8ee737ffffffffffffefe64beba7780000000000002fbf1360c6a <|
  consChunk 288 0x800000000000001bc7f0fbbf800000000000022160f48b317ffffffffffffc1cdc320d0c <|
  consChunk 288 0x8000000000000159a4ab7771800000000000011cbdd85b377fffffffffffff4c08608725 <|
  consChunk 288 0x80000000000000a55874b84f7ffffffffffffe56c1b39eec80000000000000ce80026058 <|
  consChunk 288 0x8000000000000012f82706f18000000000000003067a695b8000000000000169f473c0b5 <|
  consChunk 288 0x80000000000001669cec3fa17fffffffffffff6236962e08800000000000002b54b88c49 <|
  consChunk 288 0x80000003f5e2212478e14f0e80000003339f386443bdc84d7fffffffffffffe94d51599c <|
  consChunk 288 0x8000000087430b40e8c03f6580000000b46f346287e3a85080000001cb0195c53fe6e9c2 <|
  consChunk 288 0x80000000059cfb52a63501b2800000002bdf187c3dd1bfec80000000612bd0673dccb34f <|
  consChunk 288 0x8000000008ee77210c97578b8000000016feedb48485e676800000001fd4a9179089bc4d <|
  consChunk 288 0x800000000316f0875c9687918000000005cc091c32cf82d9800000000261fbac7807a8ab <|
  consChunk 288 0x80000000044b4c462f4ace98800000000029061257fc1de280000000056841a69314f96c <|
  consChunk 288 0x800000000149d9ecd318160e8000000001af6b292bb21e238000000000889ec4d196f5b4 <|
  consChunk 288 0x80000000001d306ad22090b9800000000236e06f2487bc1f800000000017bf2461f681b7 <|
  consChunk 288 0x80000000000000338af70f7b800000000008908e7b7e8dbc800000000140f75a741fed06 <|
  0x80000000000cf9bc3a23619b80000000000d0eee352dd3c880000000000000003daade97

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7353` pass. -/
theorem node7353_first : firstCheck 7353 node7353 = true := by
  cega

/-- The fields `13` to `24` of the node `7353` pass. -/
theorem node7353_second : fieldsCheck 13 12 7353 node7353 = true := by
  cega

/-- The stored value of the node `7354`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7354 : ℕ :=
  consChunk 288 0x7ffffffffffff3d286cace007fffffffffffe51410af6b63800000000000218cda802319 <|
  consChunk 288 0x7ffffffffffff895d30ee49e800000000000065f1a9f5680800000000000054830f58933 <|
  consChunk 288 0x800000000000022fdc10a17d7ffffffffffffeffb1d96fdf8000000000000303b24e7b33 <|
  consChunk 288 0x8000000000000013d882a5df800000000000022663143c417ffffffffffffc2a6d4075b7 <|
  consChunk 288 0x80000000000001501881d16f800000000000011cafac2d977fffffffffffff4f743cb7ce <|
  consChunk 288 0x80000000000000abd61255b67ffffffffffffe5b2c01cb5880000000000000ca19d4005a <|
  consChunk 288 0x80000000000000185003dd837ffffffffffffffcb85f865d8000000000000167e7d447cb <|
  consChunk 288 0x8000000000000161857910427fffffffffffff679f3ff5b38000000000000025c77770fd <|
  consChunk 288 0x80000003f036623fad6e3cd980000003338922aab6e0b3047fffffffffffffef95f0fa57 <|
  consChunk 288 0x80000000867d8ca79c2dd2f480000000b419e7891790647580000001ca632671f2c44ca1 <|
  consChunk 288 0x80000000059415bb9181b77d800000002bda49eb7bc515f18000000061122293721d5055 <|
  consChunk 288 0x8000000008f53e575c6bb9b28000000016f8d445d9d121e1800000001f9972caaabd8900 <|
  consChunk 288 0x8000000003164ba858544f458000000005bc53d24259f64580000000025fdc97633439ea <|
  consChunk 288 0x80000000044cde8470808e3f800000000028d3c8f34c2a1f8000000005605ff3c46b3666 <|
  consChunk 288 0x800000000146e7b0b7b02afe8000000001afdb87b63393d980000000008aacbdbada69ca <|
  consChunk 288 0x80000000001cbb20b67ff57d800000000230acb0fd610c2480000000001841902b0d8b1f <|
  consChunk 288 0x80000000000000326320588880000000000834bf6bd6b3f0800000000143b8e1ebf8d885 <|
  0x80000000000ce3835547009180000000000cf889cb54ea1a80000000000000003d09c7f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7354` pass. -/
theorem node7354_first : firstCheck 7354 node7354 = true := by
  cega

/-- The fields `13` to `24` of the node `7354` pass. -/
theorem node7354_second : fieldsCheck 13 12 7354 node7354 = true := by
  cega

/-- The stored value of the node `7355`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7355 : ℕ :=
  consChunk 288 0x7ffffffffffff3da1476331c7fffffffffffe568020a2611800000000000212e117b1584 <|
  consChunk 288 0x7ffffffffffff8a4e86c6c77800000000000064d8e43c460800000000000054b729d2daa <|
  consChunk 288 0x8000000000000228ce36b98c7fffffffffffff00b620506d800000000000030b82905cdf <|
  consChunk 288 0x800000000000000beda70242800000000000022b3d74a8a37ffffffffffffc37af128704 <|
  consChunk 288 0x8000000000000146dabf5a18800000000000011cad73f97d7fffffffffffff525cfa9d4d <|
  consChunk 288 0x80000000000000b1f89d3f7a7ffffffffffffe5f9678182080000000000000c59ee1ab3b <|
  consChunk 288 0x800000000000001d5b720bfd7ffffffffffffff63d4cd8c78000000000000165dedc985c <|
  consChunk 288 0x800000000000015c4089939e7fffffffffffff6d1c88d1b380000000000000209d358d3d <|
  consChunk 288 0x80000003eaa6aef6cc4adadb800000033385f2de01bc30907ffffffffffffff57dcb5649 <|
  consChunk 288 0x8000000085bb09123e2ddd3c80000000b3c7693e34d993d080000001c9c98d4b37b71776 <|
  consChunk 288 0x80000000058b6d3d81473653800000002bd6c031b0555d2f8000000060f89269e1c3642f <|
  consChunk 288 0x8000000008fc72feb93958848000000016f21b19bb1e743f800000001f5f345def256c88 <|
  consChunk 288 0x800000000315b7c66ee8a8f08000000005ad03475a94d84c80000000025dee94ff07a215 <|
  consChunk 288 0x80000000044e5b1aa7f4d01c8000000000289f25daa3f0d7800000000558376b0115e288 <|
  consChunk 288 0x80000000014432fd63d6efe58000000001b04db64f44506880000000008cd49958f17a95 <|
  consChunk 288 0x80000000001c40cf6504b67a80000000022a65dc94c5d7bb800000000018d215c944ddf8 <|
  consChunk 288 0x800000000000003142ba4160800000000007e712054148e38000000001465fe942227a93 <|
  0x80000000000ccd56ff6ba0c180000000000ce231bee07cfe80000000000000003c6953c1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7355` pass. -/
theorem node7355_first : firstCheck 7355 node7355 = true := by
  cega

/-- The fields `13` to `24` of the node `7355` pass. -/
theorem node7355_second : fieldsCheck 13 12 7355 node7355 = true := by
  cega

/-- The stored value of the node `7356`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7356 : ℕ :=
  consChunk 288 0x7ffffffffffff3e0b807e7557fffffffffffe5b8aebdc69580000000000020d180cffd08 <|
  consChunk 288 0x7ffffffffffff8b36dde395d800000000000063d0e712e5b800000000000054f44a1b631 <|
  consChunk 288 0x8000000000000222691d81927fffffffffffff0175f40d3c80000000000003135df7e9c4 <|
  consChunk 288 0x800000000000000409d3714b800000000000022fef3ce8e37ffffffffffffc44a2bb9e00 <|
  consChunk 288 0x800000000000013deb531939800000000000011cb5a64b897fffffffffffff54c86f96a6 <|
  consChunk 288 0x80000000000000b7c19c80737ffffffffffffe6400e7b3d980000000000000c1120103ed <|
  consChunk 288 0x80000000000000221bbb64287fffffffffffffef9aec6b1b8000000000000163d928cddf <|
  consChunk 288 0x8000000000000156d0d0a6987fffffffffffff72a9c58a88800000000000001bd4ca0006 <|
  consChunk 288 0x80000003e5332939d2908fc2800000033395a4654e84270c7ffffffffffffffb06eb5ffb <|
  consChunk 288 0x8000000084fb8b47047382c780000000b377c9ac24ceb12580000001c934fae17e7105fb <|
  consChunk 288 0x8000000005830214c0b11b0a800000002bd47bf879bb4b0b8000000060df2922794f7bb7 <|
  consChunk 288 0x800000000904128dc240c7508000000016eac4a8c1680a00800000001f25f3b3a43987c4 <|
  consChunk 288 0x80000000031534e9099bc6a980000000059e194bc000f0d580000000025c31b891c82cf7 <|
  consChunk 288 0x80000000044fc03681c71d96800000000028680f861e5bcf80000000054fcbac87d2ba14 <|
  consChunk 288 0x800000000141bbd447c7500f8000000001b0c1b34065875e80000000008f1561b8a3b579 <|
  consChunk 288 0x80000000001bc1b9a0e38c2e8000000002240f3cb7f7a24380000000001970133ee8bd66 <|
  consChunk 288 0x8000000000000030298f30bf800000000007a74a0a0684f6800000000148ea3f6abb3367 <|
  0x80000000000cb737bfcb99c580000000000ccbe69d955c1b80000000000000003bc98a0b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7356` pass. -/
theorem node7356_first : firstCheck 7356 node7356 = true := by
  cega

/-- The fields `13` to `24` of the node `7356` pass. -/
theorem node7356_second : fieldsCheck 13 12 7356 node7356 = true := by
  cega

/-- The stored value of the node `7357`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7357 : ℕ :=
  consChunk 288 0x7ffffffffffff3e6828f6cb77fffffffffffe6063f6d1d64800000000000207711732432 <|
  consChunk 288 0x7ffffffffffff8c16a76ce07800000000000062d8cee3f0c80000000000005539ba2f105 <|
  consChunk 288 0x800000000000021ca46bd9607fffffffffffff01f5b75c23800000000000031b40356931 <|
  consChunk 288 0x7ffffffffffffffc2f9273b780000000000002347759ea157ffffffffffffc5149c60d70 <|
  consChunk 288 0x800000000000013549cdb994800000000000011cc6d4c34a7fffffffffffff56bc9bce48 <|
  consChunk 288 0x80000000000000bd327a27887ffffffffffffe686b398d1b80000000000000bc75c71922 <|
  consChunk 288 0x8000000000000026925f336a7fffffffffffffe8d6dc61a68000000000000161d65ec3cc <|
  consChunk 288 0x8000000000000151390522c27fffffffffffff7842a36f2080000000000000176cd0fd06 <|
  consChunk 288 0x80000003dfdbda6a312c4c2d8000000333b81f8ddb940fa48000000000000000336552c3 <|
  consChunk 288 0x80000000843f181c6c76dadf80000000b32b1208e466718580000001c8a591eeafc05019 <|
  consChunk 288 0x80000000057ad42d5768f16a800000002bd37b87a133aa7f8000000060c5eb5d84a08c70 <|
  consChunk 288 0x80000000090c19b9bf3ae7218000000016e2d21541cf7f24800000001eedb4ad6ea3c612 <|
  consChunk 288 0x800000000314c30c28dd7b4a80000000058f971df0e4607280000000025aa5ecf97c6d37 <|
  consChunk 288 0x8000000004510bd7b60075e38000000000282e6bffc51e8c800000000547200fe0217c85 <|
  consChunk 288 0x80000000013f821aec1785ee8000000001b13774c661c4f88000000000916df8f5973e97 <|
  consChunk 288 0x80000000001b3e2e5d92586080000000021dac0249325e8e80000000001a1adabee360b6 <|
  consChunk 288 0x800000000000002f176b33dd800000000007751a003ceec180000000014b55b4da4a4945 <|
  0x80000000000ca1261588c61480000000000cb5a8ecdec05d80000000000000003b2a7291

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7357` pass. -/
theorem node7357_first : firstCheck 7357 node7357 = true := by
  cega

/-- The fields `13` to `24` of the node `7357` pass. -/
theorem node7357_second : fieldsCheck 13 12 7357 node7357 = true := by
  cega

/-- The stored value of the node `7358`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7358 : ℕ :=
  consChunk 288 0x7ffffffffffff3eb85454fe47fffffffffffe650dbf3e505800000000000201eac689d0a <|
  consChunk 288 0x7ffffffffffff8cee5c577b4800000000000061efb4fb17780000000000005586bee501a <|
  consChunk 288 0x80000000000002177773ee0d7fffffffffffff0239d9d5a2800000000000032324907029 <|
  consChunk 288 0x7ffffffffffffff4619001648000000000000238d46bda7f7ffffffffffffc5da6487758 <|
  consChunk 288 0x800000000000012cf556cd1f800000000000011cdfab5dca7fffffffffffff583fb921bc <|
  consChunk 288 0x80000000000000c24c7784be7ffffffffffffe6cd57687cc80000000000000b7cc83a0d2 <|
  consChunk 288 0x800000000000002ac1147d727fffffffffffffe1f6b83022800000000000015fd62df69b <|
  consChunk 288 0x800000000000014b7bdbdaec7fffffffffffff7de32c61cf800000000000001363a9b6d2 <|
  consChunk 288 0x80000003daa0b6a5046b46f98000000333ed3badb442f6ac8000000000000005054f44d6 <|
  consChunk 288 0x800000008385af9d9b868def80000000b2e14670f511087f80000001c81b6a0621d5679e <|
  consChunk 288 0x800000000572e33d1e850769800000002bd3bb65033d04d18000000060acd9db1d32d44e <|
  consChunk 288 0x800000000914849e8c7e29c48000000016da435a6bd2bb7a800000001eb679b18a2a6fa7 <|
  consChunk 288 0x80000000031462212fea016b8000000005817d940e21280f8000000002594b055573402f <|
  consChunk 288 0x8000000004523bd8b67c81e7800000000027f21de5c74c0280000000053e37b6337d15f4 <|
  consChunk 288 0x80000000013d85a849fdf6d88000000001b1aeea00da70e3800000000093dd1a77003bd9 <|
  consChunk 288 0x80000000001ab685e20b67608000000002173f4a680172e480000000001ad1b288f2cc55 <|
  consChunk 288 0x800000000000002e0c1bf0c58000000000075023279db42480000000014da01e856827c7 <|
  0x80000000000c8b2279d1613c80000000000c9f792bf529cd80000000000000003a8c14aa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7358` pass. -/
theorem node7358_first : firstCheck 7358 node7358 = true := by
  cega

/-- The fields `13` to `24` of the node `7358` pass. -/
theorem node7358_second : fieldsCheck 13 12 7358 node7358 = true := by
  cega

/-- The stored value of the node `7359`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7359 : ℕ :=
  consChunk 288 0x7ffffffffffff3efd17b1de57fffffffffffe698ab60baa58000000000001fc83ad0248a <|
  consChunk 288 0x7ffffffffffff8dbe7c5ee2680000000000006114b0676e8800000000000055da98de644 <|
  consChunk 288 0x8000000000000212d9412d627fffffffffffff0246d413f6800000000000032b05f4e863 <|
  consChunk 288 0x7fffffffffffffeca2940953800000000000023d04cf730b7ffffffffffffc69bad884b4 <|
  consChunk 288 0x8000000000000124ecb64296800000000000011cfeeedbec7fffffffffffff5958322791 <|
  consChunk 288 0x80000000000000c710b1186a7ffffffffffffe713fc46f0e80000000000000b31845b9dc <|
  consChunk 288 0x800000000000002ea9c3f9f07fffffffffffffdb00140ac9800000000000015dd84eb11c <|
  consChunk 288 0x80000000000001459c056fb77fffffffffffff8387c259b2800000000000000fb77bb8ff <|
  consChunk 288 0x80000003d581a40025084b31800000033434c4c8fb1bde2e80000000000000097ec09e56 <|
  consChunk 288 0x8000000082cf4f1fb0db538380000000b29a68c68991c27580000001c7969462ea8ee708 <|
  consChunk 288 0x80000000056b2ee83e35ceb3800000002bd5374e2d3fe4f5800000006093f300c06fb527 <|
  consChunk 288 0x80000000091d4f026adae7678000000016d117c601fa3d7c800000001e8044762de67491 <|
  consChunk 288 0x80000000031412114658e0f7800000000573cd545f718e4080000000025820d0ede3e883 <|
  consChunk 288 0x8000000004534e0250d19d10800000000027b3039c6e068580000000053515ae73ae279a <|
  consChunk 288 0x80000000013bc653ccedf2c48000000001b227fd640951d5800000000096615faff9335a <|
  consChunk 288 0x80000000001a2b203616bdf9800000000210cc285daea9db80000000001b93d5099bb116 <|
  consChunk 288 0x800000000000002d0770991880000000000737f527295c4f80000000014fc75c32baaa16 <|
  0x80000000000c752d61c1f78980000000000c8957d5c24176800000000000000039ee774d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7359` pass. -/
theorem node7359_first : firstCheck 7359 node7359 = true := by
  cega

/-- The fields `13` to `24` of the node `7359` pass. -/
theorem node7359_second : fieldsCheck 13 12 7359 node7359 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
