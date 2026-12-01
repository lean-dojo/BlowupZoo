/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0411
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3384` to `3391` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3384` to `3391`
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

* `node3384` to `node3391`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3384_first`, `_second` to `node3391_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3384`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3384 : ℕ :=
  consChunk 288 0x80000000000008168ee6fd9880000000000010cec5a5b2397fffffffffffef30a6ab7317 <|
  consChunk 288 0x80000000000004b38e4f74707ffffffffffffbcf373530b67ffffffffffffcee8460146e <|
  consChunk 288 0x7ffffffffffffeb17d7e13ed80000000000000e5f16046a57ffffffffffffdf6a035efc0 <|
  consChunk 288 0x800000000000005e78ea40ac7ffffffffffffe60a45def52800000000000021ef2b11882 <|
  consChunk 288 0x7fffffffffffff7945910d6d7fffffffffffff684a54f6728000000000000074a4dddbd0 <|
  consChunk 288 0x7fffffffffffff69bea24175800000000000011514a4aa03800000000000000d17112b95 <|
  consChunk 288 0x7fffffffffffffd897500db0800000000000007576efafea7fffffffffffff9581cad8f6 <|
  consChunk 288 0x7fffffffffffff69eda8b0f47fffffffffffffbf463df8047fffffffffffffd8fb080fc6 <|
  consChunk 288 0x800000036c912773033bc18080000004193a4fefa52aa9047ffffffffffffff705f442aa <|
  consChunk 288 0x8000000063751911bf7f677b800000009f4a0a262ebb202b8000000190252a3bce37656d <|
  consChunk 288 0x80000000043a63338044390d800000002c6517abf65bee938000000053e84ffe72f0d041 <|
  consChunk 288 0x800000000a600f84b4463eaa80000000109d7fe7ae6b0b4380000000179241b4303c4044 <|
  consChunk 288 0x80000000032d5e7d778b9b308000000004b47501d0eb967880000000027e065bc5f2926f <|
  consChunk 288 0x800000000303a547c456fbb980000000001824885715b92a80000000032000c8f29bcd82 <|
  consChunk 288 0x8000000001c3d7fc7d6aa3368000000001ef657052ce89a28000000000cd2f89988ee2f5 <|
  consChunk 288 0x80000000000a6d2202e6ad3280000000015954b0b4a115a180000000003a09b0d4060303 <|
  consChunk 288 0x8000000000000012dc98b80080000000000d09ee3513c25a8000000000bbf5c8a86f3e00 <|
  0x80000000000b6eb50a9d784e80000000000b7fcc46ce128880000000000000002309b05e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3384` pass. -/
theorem node3384_first : firstCheck 3384 node3384 = true := by
  cega

/-- The fields `13` to `24` of the node `3384` pass. -/
theorem node3384_second : fieldsCheck 13 12 3384 node3384 = true := by
  cega

/-- The stored value of the node `3385`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3385 : ℕ :=
  consChunk 288 0x800000000000081b16a534ad80000000000010ba7fc1b5d27fffffffffffef3e66274155 <|
  consChunk 288 0x80000000000004b1573234b97ffffffffffffbd4bef248727ffffffffffffce7755a89b0 <|
  consChunk 288 0x7ffffffffffffeb27f9d8bb980000000000000e67a9e99c07ffffffffffffdefbb37f1af <|
  consChunk 288 0x8000000000000061f55017497ffffffffffffe5e487595a5800000000000021a08b8ae95 <|
  consChunk 288 0x7fffffffffffff7c9999fdd17fffffffffffff67c84530d980000000000000776cafe658 <|
  consChunk 288 0x7fffffffffffff6a9403e3df8000000000000112a901c72d800000000000000eae7f61a5 <|
  consChunk 288 0x7fffffffffffffda198605d68000000000000079cc7a312e7fffffffffffff94920a156a <|
  consChunk 288 0x7fffffffffffff6d27fdea6d7fffffffffffffbe44d5ab607fffffffffffffd927036bca <|
  consChunk 288 0x80000003710c98ac9c25621d800000041e34b63785d080517ffffffffffffff92006a34f <|
  consChunk 288 0x8000000064174a5a54f2738a80000000a0abb9f139cbe39880000001939484f6e4ef303f <|
  consChunk 288 0x8000000004453860d88fe60f800000002cd1e7bb788d8b0780000000547868b274447d3c <|
  consChunk 288 0x800000000a772f4a4f0118c28000000010ac57634b6f9b658000000017c5f65b2425026c <|
  consChunk 288 0x800000000333f6fdda8d19028000000004c2260b38b97cdb8000000002853df964e0c308 <|
  consChunk 288 0x8000000003045ef410858533800000000017a20088843922800000000325a675c7e77d89 <|
  consChunk 288 0x8000000001caa339f28624ac8000000001f11e8335da83ec8000000000cdd088823eecf5 <|
  consChunk 288 0x80000000000ab2f8eeffca2980000000015ee2bd7802063280000000003a511b45ca84f5 <|
  consChunk 288 0x80000000000000127bd34af680000000000cfb9a10a9075f8000000000ba23b0694a581f <|
  0x80000000000b736d5c69562380000000000b845b0380612b8000000000000000229f9332

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3385` pass. -/
theorem node3385_first : firstCheck 3385 node3385 = true := by
  cega

/-- The fields `13` to `24` of the node `3385` pass. -/
theorem node3385_second : fieldsCheck 13 12 3385 node3385 = true := by
  cega

/-- The stored value of the node `3386`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3386 : ℕ :=
  consChunk 288 0x800000000000081f90ed83b680000000000010a67d03ffb97fffffffffffef4c0e84ff85 <|
  consChunk 288 0x80000000000004af0fbd596e7ffffffffffffbda22b3e7a67ffffffffffffce0643af1c2 <|
  consChunk 288 0x7ffffffffffffeb3589c570780000000000000e70b07bead7ffffffffffffde8e9fd0086 <|
  consChunk 288 0x800000000000006566a992bc7ffffffffffffe5c1233819a80000000000002151d1d05d0 <|
  consChunk 288 0x7fffffffffffff7fc7894a607fffffffffffff6749913704800000000000007a4cdd5703 <|
  consChunk 288 0x7fffffffffffff6b8c65a1e4800000000000011030b1d367800000000000001042f8368d <|
  consChunk 288 0x7fffffffffffffdba5323eb0800000000000007e09aab29e7fffffffffffff93a45df20d <|
  consChunk 288 0x7fffffffffffff70679fa2457fffffffffffffbd60136f3f7fffffffffffffd927d5e7aa <|
  consChunk 288 0x80000003758f030dfdfac7dd8000000423310f580c903b7e7ffffffffffffffb41539e7e <|
  consChunk 288 0x8000000064babf4edda4818680000000a2106707f0a42c6a8000000197097510669a376e <|
  consChunk 288 0x8000000004502d7089e084a7800000002d3f9763ffee503a8000000055089da82fffbd74 <|
  consChunk 288 0x800000000a8e306808fa8ef48000000010bb26336eac7d398000000017fa5352f6af63f9 <|
  consChunk 288 0x80000000033a958f2094ee078000000004d00d8820843d8a80000000028c8bca23504400 <|
  consChunk 288 0x80000000030508b4c9162480800000000017238e4dc8028880000000032b7e32cbae156b <|
  consChunk 288 0x8000000001d179e279125f928000000001f2d5a2b8687f568000000000ce57ca76a3f434 <|
  consChunk 288 0x80000000000afc2267388b838000000001648fd14a612b0e80000000003a91a63ca291c0 <|
  consChunk 288 0x80000000000000121d2d09ee80000000000cec33ab39e34e8000000000b858f45d02f48f <|
  0x80000000000b7820b5f57c3180000000000b88e5250d4df08000000000000000223667fa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3386` pass. -/
theorem node3386_first : firstCheck 3386 node3386 = true := by
  cega

/-- The fields `13` to `24` of the node `3386` pass. -/
theorem node3386_second : fieldsCheck 13 12 3386 node3386 = true := by
  cega

/-- The stored value of the node `3387`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3387 : ℕ :=
  consChunk 288 0x8000000000000823fe0deb708000000000001092bd1254f67fffffffffffef599f94224d <|
  consChunk 288 0x80000000000004acb8d2e8d67ffffffffffffbdf6288ffb97ffffffffffffcd9512860ab <|
  consChunk 288 0x7ffffffffffffeb408ed898a80000000000000e7a2534ae77ffffffffffffde22cb79c76 <|
  consChunk 288 0x8000000000000068cc62c1d67ffffffffffffe5a0137af2e800000000000021031412f6c <|
  consChunk 288 0x7fffffffffffff82cee24f137fffffffffffff66ce3bfd6c800000000000007d44291296 <|
  consChunk 288 0x7fffffffffffff6ca68620fa800000000000010dacefaf428000000000000011d3a5dadc <|
  consChunk 288 0x7fffffffffffffdd39528c6980000000000000822d1ab3217fffffffffffff92b8da27e0 <|
  consChunk 288 0x7fffffffffffff73aa85169f7fffffffffffffbc98470ef37fffffffffffffd8fe71e1d4 <|
  consChunk 288 0x800000037a1857fadd03704d80000004282f57341509a7307ffffffffffffffd683f90c2 <|
  consChunk 288 0x80000000655f7aa35cc885e980000000a37815976653520c800000019a83f99833025615 <|
  consChunk 288 0x80000000045b42947506eec0800000002dae26d50d420931800000005598ef87d197949a <|
  consChunk 288 0x800000000aa510da048f96148000000010c9f0504bcfc5c180000000182f5a446280f383 <|
  consChunk 288 0x80000000034139fab41f1bc88000000004de2c4507e5ddec800000000293ef90ad68381f <|
  consChunk 288 0x800000000305a42116859d6e800000000016a97eba6a768680000000033188561b0aa568 <|
  consChunk 288 0x8000000001d85a1c6c42f5548000000001f48ac4e2c1e9938000000000cec5653773f587 <|
  consChunk 288 0x80000000000b47eeeaaa1d1580000000016a5bffc89d9c6180000000003acb9a65b0cf72 <|
  consChunk 288 0x8000000000000011c098a24c80000000000cdc2e74830d158000000000b6975ea9bcb982 <|
  0x80000000000b7ccf38cbf46b80000000000b8d6acc785aa1800000000000000021ce2e3f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3387` pass. -/
theorem node3387_first : firstCheck 3387 node3387 = true := by
  cega

/-- The fields `13` to `24` of the node `3387` pass. -/
theorem node3387_second : fieldsCheck 13 12 3387 node3387 = true := by
  cega

/-- The stored value of the node `3388`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3388 : ℕ :=
  consChunk 288 0x80000000000008285ea7d733800000000000107f3fe3d0077fffffffffffef6718d7eba8 <|
  consChunk 288 0x80000000000004aa539253817ffffffffffffbe47e3e31ce7ffffffffffffcd23bfc6621 <|
  consChunk 288 0x7ffffffffffffeb490d48c6e80000000000000e8404e30b27ffffffffffffddb835c3483 <|
  consChunk 288 0x800000000000006c260631167ffffffffffffe5814f52f35800000000000020b46af1b48 <|
  consChunk 288 0x7fffffffffffff85af1db4117fffffffffffff6656469b7c80000000000000805174d4b1 <|
  consChunk 288 0x7fffffffffffff6de107c4b3800000000000010b1f0386b780000000000000135fae6b07 <|
  consChunk 288 0x7fffffffffffffded4ed2a0d8000000000000086358af0c27fffffffffffff91cf9156ba <|
  consChunk 288 0x7fffffffffffff76eea969047fffffffffffffbbedb635067fffffffffffffd8abcf5603 <|
  consChunk 288 0x800000037ea88dabf50c57f6800000042d2f8dcec80027667fffffffffffffff932a2f07 <|
  consChunk 288 0x800000006605807da4e0e14780000000a4e2cb9425009363800000019e0414b8ebeb118f <|
  consChunk 288 0x8000000004667814ecd583f7800000002e1d96ecb9261e108000000056296056ee4ff3c0 <|
  consChunk 288 0x800000000abbceea3321f0458000000010d8ba264930da9c8000000018650d5ea40193c3 <|
  consChunk 288 0x800000000347e409f1e4709c8000000004ec83354d7ad34f80000000029b69164a180185 <|
  consChunk 288 0x80000000030632e6e477d19880000000001634175747eb34800000000337c540e4f6621e <|
  consChunk 288 0x8000000001df41fc6d22f53d8000000001f63de03cd701be8000000000cf199648b09236 <|
  consChunk 288 0x80000000000b95abc0d6a622800000000170476d52b33aae80000000003aff44e4748776 <|
  consChunk 288 0x800000000000001166091ea480000000000ccbfc035c3a888000000000b4e0addad1b65e <|
  0x80000000000b81790ddad62d80000000000b91ec222578c980000000000000002166e57e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3388` pass. -/
theorem node3388_first : firstCheck 3388 node3388 = true := by
  cega

/-- The fields `13` to `24` of the node `3388` pass. -/
theorem node3388_second : fieldsCheck 13 12 3388 node3388 = true := by
  cega

/-- The stored value of the node `3389`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3389 : ℕ :=
  consChunk 288 0x800000000000082cb38529d2800000000000106c059563337fffffffffffef7479b0de39 <|
  consChunk 288 0x80000000000004a7e1369cb97ffffffffffffbe975816e9e7ffffffffffffccb2469e281 <|
  consChunk 288 0x7ffffffffffffeb4f080c23780000000000000e8e4d020617ffffffffffffdd4edbf5534 <|
  consChunk 288 0x800000000000006f73303b9f7ffffffffffffe564cc6129e80000000000002065efe8392 <|
  consChunk 288 0x7fffffffffffff8867b79b057fffffffffffff65e1aff0a2800000000000008373b08702 <|
  consChunk 288 0x7fffffffffffff6f3a7c61fa8000000000000108883a5a378000000000000014e63a9ecf <|
  consChunk 288 0x7fffffffffffffe0770bad2e800000000000008a21d9aa2d7fffffffffffff90e894b173 <|
  consChunk 288 0x7fffffffffffff7a320f61a77fffffffffffffbb6096edf87fffffffffffffd830f04541 <|
  consChunk 288 0x80000003833f97be2bb76a50800000043231aface5bc6f5b8000000000000001c07433c4 <|
  consChunk 288 0x8000000066acd4f308dc14bd80000000a6508f0b4234921c80000001a189c7c4a599d884 <|
  consChunk 288 0x800000000471ce35e7d2613a800000002e8de863529a41218000000056b9f1f31a151380 <|
  consChunk 288 0x800000000ad268dd39c8582d8000000010e7881f2724913480000000189b6ed7210ca4d4 <|
  consChunk 288 0x80000000034e9387717e2d9b8000000004fb134b59af52958000000002a2f8193491dc5b <|
  consChunk 288 0x800000000306b6b8e28fe5a1800000000015c394b3fecfa180000000033e354caa8bad05 <|
  consChunk 288 0x8000000001e62f765e04ede18000000001f7eeec8a906aaa8000000000cf54b5e463963f <|
  consChunk 288 0x80000000000be4a65cf20547800000000176524a6bc503ae80000000003b2cf8a19619af <|
  consChunk 288 0x80000000000000110d71e3e480000000000cbc0ae049f5928000000000b336909794a83d <|
  0x80000000000b861e591c1b5480000000000b9669498115e0800000000000000021008d1e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3389` pass. -/
theorem node3389_first : firstCheck 3389 node3389 = true := by
  cega

/-- The fields `13` to `24` of the node `3389` pass. -/
theorem node3389_second : fieldsCheck 13 12 3389 node3389 = true := by
  cega

/-- The stored value of the node `3390`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3390 : ℕ :=
  consChunk 288 0x8000000000000830fd64de1780000000000010590e3539dc7fffffffffffef81c18df880 <|
  consChunk 288 0x80000000000004a562ee79637ffffffffffffbee480c3f6f7ffffffffffffcc40a2b513b <|
  consChunk 288 0x7ffffffffffffeb5282dd00980000000000000e98faef9b47ffffffffffffdce6bb9184e <|
  consChunk 288 0x8000000000000072b3806b167ffffffffffffe54a8027f3b80000000000002017bb7b6af <|
  consChunk 288 0x7fffffffffffff8af84025e67fffffffffffff65707484f38000000000000086a9c6dcd1 <|
  consChunk 288 0x7fffffffffffff70b17275398000000000000105e9dc14348000000000000016667d3541 <|
  consChunk 288 0x7fffffffffffffe21eb5596e800000000000008df0f7241b7fffffffffffff9003f3f1e9 <|
  consChunk 288 0x7fffffffffffff7d72c5e7a27fffffffffffffbaf10994de7fffffffffffffd78ee62f07 <|
  consChunk 288 0x8000000387dd603397df5782800000043735aed5f446b5998000000000000003ee859418 <|
  consChunk 288 0x8000000067557a84c2f8250180000000a7c1645db65a366680000001a5150f4e3de797bd <|
  consChunk 288 0x80000000047d451c57616da0800000002eff1af1bbbee07580000000574aa49156606a3e <|
  consChunk 288 0x800000000ae8dca0faf6964d8000000010f65e2c8e66d30c8000000018d280669cc4f83d <|
  consChunk 288 0x8000000003554840319857c3800000000509dd4f3f8a84938000000002aa9c393e9f19f4 <|
  consChunk 288 0x800000000307313d815139fc8000000000155829b10016e6800000000344d8b7c49cf14f <|
  consChunk 288 0x8000000001ed204de648225f8000000001f99de3530aa54e8000000000cf772a4dc8f62e <|
  consChunk 288 0x80000000000c342fcdf4f6b680000000017c7cce53084c2b80000000003b550f7bf4d3b6 <|
  consChunk 288 0x8000000000000010b6c6aea380000000000cacc586ede34b8000000000b19aa1b81b67e2 <|
  0x80000000000b8abf2b270ded80000000000b9ae25291bf1e8000000000000000209b2478

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3390` pass. -/
theorem node3390_first : firstCheck 3390 node3390 = true := by
  cega

/-- The fields `13` to `24` of the node `3390` pass. -/
theorem node3390_second : fieldsCheck 13 12 3390 node3390 = true := by
  cega

/-- The stored value of the node `3391`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3391 : ℕ :=
  consChunk 288 0x80000000000008353cca0e95800000000000104659902beb7fffffffffffef8ef01b57dc <|
  consChunk 288 0x80000000000004a2d9b6cc527ffffffffffffbf2f5cbc6377ffffffffffffcbced2ec882 <|
  consChunk 288 0x7ffffffffffffeb53841b1ac80000000000000ea40b2f70c7ffffffffffffdc7fd4662cd <|
  consChunk 288 0x8000000000000075e68bfaf67ffffffffffffe53261621dd80000000000001fc9e386567 <|
  consChunk 288 0x7fffffffffffff8d606accfc7fffffffffffff65028eaf488000000000000089f28b6486 <|
  consChunk 288 0x7fffffffffffff7244813af5800000000000010345222b7c8000000000000017dfb99400 <|
  consChunk 288 0x7fffffffffffffe3caea28aa8000000000000091a1dae9577fffffffffffff8f21bd98f8 <|
  consChunk 288 0x7fffffffffffff80aeec6e417fffffffffffffba9f1382a27fffffffffffffd6c6d742be <|
  consChunk 288 0x800000038c81c276b9e0386b800000043c3b6e058ded71a980000000000000061bd31f93 <|
  consChunk 288 0x8000000067ff70f16a9cfeac80000000a9354ccb6bc269c480000001a8a5e02f59d9fd04 <|
  consChunk 288 0x800000000488dcb993cc31df800000002f712ca384edff4d8000000057db759859a9ceb9 <|
  consChunk 288 0x800000000aff278f6b216e248000000011053f6de821530080000000190a42e11df70610 <|
  consChunk 288 0x80000000035c0204677a2da1800000000518e1bcccab0f278000000002b254e72fd93cec <|
  consChunk 288 0x800000000307a40276e66bb3800000000014f1ff9b247ead80000000034baf95aff1e3ce <|
  consChunk 288 0x8000000001f4120a7cecec428000000001fb4ac013d8f69e8000000000cf815e47e95611 <|
  consChunk 288 0x80000000000c839fc0c0809e800000000182c731e3e303b780000000003b77eaed298f5f <|
  consChunk 288 0x800000000000001061fb908080000000000c9e918bd219a78000000000b00e653e915725 <|
  0x80000000000b8f5b7ad1cc6280000000000b9f573399dc1980000000000000002036aad4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3391` pass. -/
theorem node3391_first : firstCheck 3391 node3391 = true := by
  cega

/-- The fields `13` to `24` of the node `3391` pass. -/
theorem node3391_second : fieldsCheck 13 12 3391 node3391 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
