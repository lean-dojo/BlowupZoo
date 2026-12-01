/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0584
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4768` to `4775` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4768` to `4775`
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

* `node4768` to `node4775`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4768_first`, `_second` to `node4775_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4768`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4768 : ℕ :=
  consChunk 288 0x7fffffffffffcb5fee45bbcd7fffffffffff68ea04445e768000000000006e42e17f9490 <|
  consChunk 288 0x7fffffffffffe549402fd4ab8000000000002e4c60ffd4e28000000000001f7df3151440 <|
  consChunk 288 0x80000000000017482579734a7ffffffffffff49390f88a158000000000000dbafe102adc <|
  consChunk 288 0x7ffffffffffffb75ddbe3d3280000000000006c9f39f92ea7ffffffffffff4eab00b9627 <|
  consChunk 288 0x80000000000004bd81a81915800000000000049df1b28a1a7ffffffffffff3c3ef509767 <|
  consChunk 288 0x8000000000000052125f8f7b7ffffffffffffa19575cf9017ffffffffffffdaea7264ecc <|
  consChunk 288 0x7fffffffffffff33badd04c27ffffffffffff9666255a1ef80000000000002a6ef34dd43 <|
  consChunk 288 0x80000000000003ab79d85f8f800000000000039030d035608000000000000334d7ac3e40 <|
  consChunk 288 0x80000007bf8f346839e1157c800000044f13866af2ce82967ffffffffffffeec7d41dbe1 <|
  consChunk 288 0x800000011129c33c4f5fbfec8000000158a5ccfe8cb2e462800000037209a21a6ba3318e <|
  consChunk 288 0x800000000b8a863b344f24da80000000546469fd0c8d8c6980000000b33500d42fca859c <|
  consChunk 288 0x800000000fa27d5007776f1f800000002788dcd30e9ee1718000000043ff4369c69628e6 <|
  consChunk 288 0x80000000064758b6ba9f6532800000000eb0f931503cca78800000000572a6a611aa2b59 <|
  consChunk 288 0x8000000006918edcfde323d5800000000024658aefcbf5c88000000008b30047baefb911 <|
  consChunk 288 0x80000000041e707b803afda08000000003cc762313f5cef58000000000d4e945dd27d37f <|
  consChunk 288 0x800000000050d6ac9cfa6d4780000000032d8941cf60f7f38000000000196d31e91350ad <|
  consChunk 288 0x800000000000014658262fc280000000001b77e9ee3c71eb8000000001f78991c68bc57a <|
  0x80000000001618d69e35c5b4800000000016295ccd8ee0358000000000000000c552f0f3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4768` pass. -/
theorem node4768_first : firstCheck 4768 node4768 = true := by
  cega

/-- The fields `13` to `24` of the node `4768` pass. -/
theorem node4768_second : fieldsCheck 13 12 4768 node4768 = true := by
  cega

/-- The stored value of the node `4769`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4769 : ℕ :=
  consChunk 288 0x7fffffffffffc8f8c87b205a7fffffffffff63c06cf07c3180000000000071ac14f42459 <|
  consChunk 288 0x7fffffffffffe447b349bb0f800000000000301ecef1ed5d800000000000211dd2df8616 <|
  consChunk 288 0x800000000000182ec6edca877ffffffffffff41a2d905f938000000000000e91faddebcb <|
  consChunk 288 0x7ffffffffffffb25e7e8931b800000000000073f1b08d04a7ffffffffffff48f1a0d6bd0 <|
  consChunk 288 0x80000000000004dd9abfb11a80000000000004d7140129837ffffffffffff35eee2d7a14 <|
  consChunk 288 0x800000000000007f9b2c04467ffffffffffff9d1da0136077ffffffffffffd924e4be40e <|
  consChunk 288 0x7fffffffffffff4fdeeba8bf7ffffffffffff9277dcd544c80000000000002c1decbd3af <|
  consChunk 288 0x80000000000003dc59e1ec0d80000000000003ac37fd8972800000000000034ca70570f7 <|
  consChunk 288 0x80000007d9726f7bd7bc0098800000045a206c3913460acd7fffffffffffff0418f582ad <|
  consChunk 288 0x80000001141c1b246ee37c10800000015a92f26e1ab6467f80000003766c66f76dab9337 <|
  consChunk 288 0x800000000bbe434cd581473e8000000054da3720ed393fd080000000b40fd21b30beaf50 <|
  consChunk 288 0x800000000fc30ba8c5097ba080000000279ffed272be98468000000044b9cc301c918527 <|
  consChunk 288 0x8000000006519eb6044e31e5800000000edc0ca9e257c45d80000000058324d9fc9992d5 <|
  consChunk 288 0x8000000006a1328b75516f5680000000002652c9ed1abc158000000008b0a0ab53b6b68e <|
  consChunk 288 0x80000000042dd424956a19568000000003d04a2618e766588000000000d7040c79d80808 <|
  consChunk 288 0x800000000054003ca636ab7880000000032c2451920550f680000000001870c5d7f46fc7 <|
  consChunk 288 0x800000000000014f7a06a68780000000001a283907789c3f80000000020034663a7f3b5a <|
  0x8000000000163ba26c7f48738000000000164b7b30097d188000000000000000c93c6be0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4769` pass. -/
theorem node4769_first : firstCheck 4769 node4769 = true := by
  cega

/-- The fields `13` to `24` of the node `4769` pass. -/
theorem node4769_second : fieldsCheck 13 12 4769 node4769 = true := by
  cega

/-- The stored value of the node `4770`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4770 : ℕ :=
  consChunk 288 0x7fffffffffffc67c9a795ad47fffffffffff5e6ed28d7f3680000000000075321b814b2e <|
  consChunk 288 0x7fffffffffffe33e06c3966f80000000000031ffd82f025f80000000000022cc3c62532b <|
  consChunk 288 0x800000000000191bc3c1d1d17ffffffffffff39d4daaea088000000000000f71b19a7498 <|
  consChunk 288 0x7ffffffffffffad34bdf75cc80000000000007b9a361f9c77ffffffffffff430728e0cf1 <|
  consChunk 288 0x80000000000004fef054166f800000000000051244130aa67ffffffffffff2f85b8642ac <|
  consChunk 288 0x80000000000000afacf3b5d77ffffffffffff987348ba0d57ffffffffffffd75c265002f <|
  consChunk 288 0x7fffffffffffff6dc5c028bf7ffffffffffff8e832061d2b80000000000002dde44d6266 <|
  consChunk 288 0x800000000000040f4435548280000000000003c797c40e7e8000000000000365a225f8ae <|
  consChunk 288 0x80000007f3e2809f88770572800000046572f45811c320ea7fffffffffffff1cdaf8e22c <|
  consChunk 288 0x80000001171f8b3ae4e04002800000015c9063f7d5231826800000037aeb861221079b06 <|
  consChunk 288 0x800000000bf36b3ae9176fc38000000055556b657a9c24e780000000b4ee70ec7d416dd5 <|
  consChunk 288 0x800000000fe5a885381cab888000000027b77baf0e07b6c3800000004577508b36b55675 <|
  consChunk 288 0x80000000065c31c6605f98bd800000000f06ee19e3849cf380000000059441ebadbdaa31 <|
  consChunk 288 0x8000000006b1acef3dea6eee80000000002845e964cabe658000000008ae3f2b3f5319cf <|
  consChunk 288 0x80000000043cf9778e5e8dcd8000000003d425235187be978000000000d9774167e638a8 <|
  consChunk 288 0x8000000000570da9358c217f80000000032ad97144754894800000000017919a860d3b35 <|
  consChunk 288 0x8000000000000158e034c944800000000018ed94c95413cf8000000002094c2ab1e1d45c <|
  0x8000000000165ee4d25a35e680000000001671e5c7b723d78000000000000000cd31ee97

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4770` pass. -/
theorem node4770_first : firstCheck 4770 node4770 = true := by
  cega

/-- The fields `13` to `24` of the node `4770` pass. -/
theorem node4770_second : fieldsCheck 13 12 4770 node4770 = true := by
  cega

/-- The stored value of the node `4771`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4771 : ℕ :=
  consChunk 288 0x7fffffffffffc3eb1a998a977fffffffffff58f4ab59bb2180000000000078d582c01558 <|
  consChunk 288 0x7fffffffffffe22c211e4b9e80000000000033efafa22017800000000000248968233337 <|
  consChunk 288 0x8000000000001a0f2686a8157ffffffffffff31ceba62eff800000000000105a5278b5ce <|
  consChunk 288 0x7ffffffffffffa7e079e27e78000000000000839aeadc4107ffffffffffff3cea6ae4d33 <|
  consChunk 288 0x800000000000052195792388800000000000054f890cebbd7ffffffffffff29044741158 <|
  consChunk 288 0x80000000000000e250f0a4327ffffffffffff9395370165a7ffffffffffffd590f6d6ae3 <|
  consChunk 288 0x7fffffffffffff8d7377f2367ffffffffffff8a894e8292d80000000000002fb0586fcca <|
  consChunk 288 0x8000000000000444381ef2fa80000000000003e2373ad939800000000000037fe0590fae <|
  consChunk 288 0x800000080edfd9d0a6e5420a80000004710c29c8d3c252637fffffffffffff36baeb3be4 <|
  consChunk 288 0x800000011a342a449ef6075e800000015e9e5cf2588c5660800000037f8752f8ff2da19c <|
  consChunk 288 0x800000000c29fc531b5303198000000055d62e2b12284aed80000000b5d0e20980b24d95 <|
  consChunk 288 0x80000000100a66b790ac6e098000000027cf5b27eb6429cf800000004637c2463cf44740 <|
  consChunk 288 0x80000000066712ba8b76ff0f800000000f318ff913b63e258000000005a5fd56367722e5 <|
  consChunk 288 0x8000000006c3049c5cbf0c4280000000002a3d22d8f70f518000000008abe131c65144b8 <|
  consChunk 288 0x80000000044bd648547669b18000000003d807511b151e358000000000dc476978ca1247 <|
  consChunk 288 0x800000000059fab004e02e3d800000000329ad3b8f6222a5800000000016d2bcbf660d43 <|
  consChunk 288 0x80000000000001628c8cfd5e800000000017ca6d40c726cc800000000212d089d9f5f3fd <|
  0x800000000016829f6ebcb23980000000001699a92687c6998000000000000000d133454c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4771` pass. -/
theorem node4771_first : firstCheck 4771 node4771 = true := by
  cega

/-- The fields `13` to `24` of the node `4771` pass. -/
theorem node4771_second : fieldsCheck 13 12 4771 node4771 = true := by
  cega

/-- The stored value of the node `4772`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4772 : ℕ :=
  consChunk 288 0x7fffffffffffc1440808fb227fffffffffff53517ab036ee8000000000007c96d025a6a5 <|
  consChunk 288 0x7fffffffffffe111edc24ad280000000000035ee81d71895800000000000265588496eaa <|
  consChunk 288 0x8000000000001b08f56954d37ffffffffffff29903fffd34800000000000114c0a151bd0 <|
  consChunk 288 0x7ffffffffffffa261b72dd8380000000000008bf5ca0f5ec7ffffffffffff369a5b0f8c8 <|
  consChunk 288 0x80000000000005459cf74ef4800000000000058ee984e8da7ffffffffffff226b882a0b6 <|
  consChunk 288 0x80000000000001178e3dfe0a7ffffffffffff8e82471f5ed7ffffffffffffd3c417bf3b2 <|
  consChunk 288 0x7fffffffffffffaeeb904d627ffffffffffff868bdf992bb8000000000000319481a28a9 <|
  consChunk 288 0x800000000000047b3304332480000000000003fbfd692785800000000000039b79754dee <|
  consChunk 288 0x800000082a6a93b860f94eb2800000047cecf6bf6fb66f837fffffffffffff51ae8d0202 <|
  consChunk 288 0x800000011d5a02788d3b5d298000000160bd0f3bec81bfc68000000384400d0d1211b8d7 <|
  consChunk 288 0x800000000c61f3a41687d42b80000000565ca516a4292dd980000000b6b725b197363262 <|
  consChunk 288 0x800000001031589f6e39d9908000000027e7a473fbc346928000000046fb0f44459755c1 <|
  consChunk 288 0x8000000006724238ea8c2bc2800000000f5be402e1c0df108000000005b855f52362a0b3 <|
  consChunk 288 0x8000000006d53fd7552bda8a80000000002c36a9bf7372c88000000008a98c2c5a3f1948 <|
  consChunk 288 0x80000000045a6055a1b4c9628000000003dbf0e05168d88b8000000000df78decf0bd441 <|
  consChunk 288 0x80000000005cc33f27201fa6800000000328a459b43b76fa8000000000163724c4418ae0 <|
  consChunk 288 0x800000000000016c80f4c628800000000016c10071e555db80000000021cc0a362ead4cf <|
  0x800000000016a6d3d1b09563800000000016c1dd46210d9e8000000000000000d5517b5c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4772` pass. -/
theorem node4772_first : firstCheck 4772 node4772 = true := by
  cega

/-- The fields `13` to `24` of the node `4772` pass. -/
theorem node4772_second : fieldsCheck 13 12 4772 node4772 = true := by
  cega

/-- The stored value of the node `4773`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4773 : ℕ :=
  consChunk 288 0x7fffffffffffbe872bda1fea7fffffffffff4d84d28b8d2880000000000080767fd40d06 <|
  consChunk 288 0x7fffffffffffdfef5da985d780000000000037fc7427f9978000000000002830c7bf0199 <|
  consChunk 288 0x8000000000001c0931a75cd57ffffffffffff211958ec94f800000000000124700d8e344 <|
  consChunk 288 0x7ffffffffffff9cb8a403e2d800000000000094aca376d217ffffffffffff301616218c4 <|
  consChunk 288 0x800000000000056b19157ab580000000000005d06b77b76f7ffffffffffff1bbc9f0c9c8 <|
  consChunk 288 0x800000000000014f6996997e7ffffffffffff89396db4ba37ffffffffffffd1f64a7ec9b <|
  consChunk 288 0x7fffffffffffffd230ea06ce7ffffffffffff828c6755ea78000000000000338b177136f <|
  consChunk 288 0x80000000000004b430444fd38000000000000414d16df1dc80000000000003b885bf5493 <|
  consChunk 288 0x80000008468262dcc3b4d8e68000000489161e5c2fe6d8c07fffffffffffff6da9a2490f <|
  consChunk 288 0x8000000120910f2c6fc9fba68000000162eca07c6730266a800000038915da888217f24f <|
  consChunk 288 0x800000000c9b4cd93cd58e1f8000000056e8f318462a19d980000000b7a1365924f74786 <|
  consChunk 288 0x80000000105a8fd9ac67ad118000000028005df02a84c4018000000047c120c9c52fb44d <|
  consChunk 288 0x80000000067dc0b57a9a619b800000000f85db1b7db27f828000000005cb49e484eb1e9a <|
  consChunk 288 0x8000000006e8647bdf036ebc80000000002e30b03b1c90be8000000008a745775f121dd4 <|
  consChunk 288 0x8000000004688d499b658c038000000003dfe1f8ce66a2788000000000e30fb9ebd6d92d <|
  consChunk 288 0x80000000005f637f61524e3d800000000327c37db6fd3d6f800000000015c1b2f1993b0c <|
  consChunk 288 0x8000000000000176bf5ab10c800000000015d35259bff43b8000000002271aff1379cdcf <|
  0x800000000016ce9f1a443220800000000016ea8372cc03bb8000000000000000d9ac0af4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4773` pass. -/
theorem node4773_first : firstCheck 4773 node4773 = true := by
  cega

/-- The fields `13` to `24` of the node `4773` pass. -/
theorem node4773_second : fieldsCheck 13 12 4773 node4773 = true := by
  cega

/-- The stored value of the node `4774`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4774 : ℕ :=
  consChunk 288 0x7fffffffffffbbb45946ce5b7fffffffffff478e543e398e800000000000847504321629 <|
  consChunk 288 0x7fffffffffffdec46766b92b8000000000003a19a495f0b48000000000002a1b4a099299 <|
  consChunk 288 0x8000000000001d0fd78a8c517ffffffffffff186a186f903800000000000134b5aec8f0b <|
  consChunk 288 0x7ffffffffffff96e5980e33d80000000000009dc11a7217e7ffffffffffff295ce067d72 <|
  consChunk 288 0x80000000000005921ba7e80c8000000000000614143b45417ffffffffffff14f8d9da2f6 <|
  consChunk 288 0x8000000000000189e54849b77ffffffffffff83b9b8e35ba7ffffffffffffd02850e7d16 <|
  consChunk 288 0x7ffffffffffffff745b0c22e7ffffffffffff7e8c930643e800000000000035946d55373 <|
  consChunk 288 0x80000000000004ef2927797a800000000000042c9a8cc57080000000000003d71de45dab <|
  consChunk 288 0x800000086326911268088ada80000004958839489974a0b87fffffffffffff8a9ded5ce1 <|
  consChunk 288 0x8000000123d93b825f2a63bc80000001652d282da1c0351d800000038e08c4dbcaf1c916 <|
  consChunk 288 0x800000000cd6022b803aa7c480000000577b37ab2199628e80000000b88f07ea684cdf76 <|
  consChunk 288 0x8000000010861d01ba5dad918000000028198cf3cfac0ef4800000004889db2a3efb45c7 <|
  consChunk 288 0x8000000006898e6c31419162800000000faf655686ab2b9e8000000005ded6690843eb04 <|
  consChunk 288 0x8000000006fc77ea5287d49980000000003029691c36f00e8000000008a51252c0e2789a <|
  consChunk 288 0x80000000047652c50610275e8000000003e3dab6aab214968000000000e70fbaa3afc274 <|
  consChunk 288 0x800000000061d7da64f9fcff8000000003270f5f7d0d7d53800000000015752d26874fd9 <|
  consChunk 288 0x800000000000018149b63d888000000000150324fa7b272e800000000231dd825ed1e479 <|
  0x800000000016f8506003b1de800000000017139ce3dddd1b8000000000000000de1519dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4774` pass. -/
theorem node4774_first : firstCheck 4774 node4774 = true := by
  cega

/-- The fields `13` to `24` of the node `4774` pass. -/
theorem node4774_second : fieldsCheck 13 12 4774 node4774 = true := by
  cega

/-- The stored value of the node `4775`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4775 : ℕ :=
  consChunk 288 0x7fffffffffffb8cb6d29b2367fffffffffff416db063bfb28000000000008892c6436725 <|
  consChunk 288 0x7fffffffffffdd91068e3acb8000000000003c462a49064d8000000000002c152bd71ed5 <|
  consChunk 288 0x8000000000001e1cdee897497ffffffffffff0f82b4ef029800000000000145938b6107a <|
  consChunk 288 0x7ffffffffffff90e910ec4d28000000000000a734aaee80e7ffffffffffff226e1d6de2e <|
  consChunk 288 0x80000000000005bab6627ce88000000000000659e86eb95a7ffffffffffff0e21aa4585c <|
  consChunk 288 0x80000000000001c7015ac3d37ffffffffffff7e024f18aab7ffffffffffffce5aef6cc7a <|
  consChunk 288 0x800000000000001e2b26b9ed7ffffffffffff7a8e24d5a4f800000000000037b0d2ae5d1 <|
  consChunk 288 0x800000000000052c14dc278080000000000004434020dbef80000000000003f75b0c05b9 <|
  consChunk 288 0x800000088055fb8af49f0ace80000004a243b56f48bcd2817fffffffffffffa87b418204 <|
  consChunk 288 0x8000000127326242c51dd08b80000001677eaebbaad4104d800000039318b6ef5ff565bd <|
  consChunk 288 0x800000000d120c68bf9ec4df8000000058138e6f9957983680000000b98087b22cce6bbe <|
  consChunk 288 0x8000000010b40f8e1c44dbba80000000283335d3f3e2986c8000000049551de8e30d4b36 <|
  consChunk 288 0x800000000695ab5c383a0b81800000000fd8722071d15dbd8000000005f2f7e46b03687b <|
  consChunk 288 0x8000000007117efd83ac7f468000000000321f07160c87f18000000008a2f7e1773c2da7 <|
  consChunk 288 0x800000000483a675e775eaf08000000003e7db28b4e6d7ed8000000000eb7c3414a7cae5 <|
  consChunk 288 0x8000000000641cfd57da3a448000000003268cbd7bcdd667800000000015543bc7eb1427 <|
  consChunk 288 0x800000000000018c2207c0e580000000001451f139a842c580000000023d05694250a92f <|
  0x800000000017227f0eab0b238000000000173d2ab9b73bb68000000000000000e28c4bd4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4775` pass. -/
theorem node4775_first : firstCheck 4775 node4775 = true := by
  cega

/-- The fields `13` to `24` of the node `4775` pass. -/
theorem node4775_second : fieldsCheck 13 12 4775 node4775 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
