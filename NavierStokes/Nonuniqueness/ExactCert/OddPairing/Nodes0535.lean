/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0523
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4280` to `4287` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4280` to `4287`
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

* `node4280` to `node4287`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4280_first`, `_second` to `node4287_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4280`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4280 : ℕ :=
  consChunk 288 0x7fffffffffffff82d0ca274f7fffffffffffff2dae8194e780000000000000fab072a237 <|
  consChunk 288 0x8000000000000017dc519ceb7ffffffffffffffb64d28ff9800000000000002a2c3b1841 <|
  consChunk 288 0x7ffffffffffffff2395747d08000000000000007c9d832607fffffffffffffe74e022721 <|
  consChunk 288 0x7fffffffffffffff4f30b7688000000000000005919f81578000000000000002e8f9f8f7 <|
  consChunk 288 0x8000000000000003bdb78be880000000000000102be9af667ffffffffffffff8832edde1 <|
  consChunk 288 0x7fffffffffffffffe7415ed880000000000000027a4aa0fc8000000000000001df2194ca <|
  consChunk 288 0x7ffffffffffffffdada019278000000000000005592701667ffffffffffffff68c3616a8 <|
  consChunk 288 0x7ffffffffffffffd27160c947fffffffffffffff6ba159137ffffffffffffff8438cf1ed <|
  consChunk 288 0x800000078144903c849ac66c80000007b910e0f965b8194c8000000000000000121882d8 <|
  consChunk 288 0x80000001d1f3b301745fcc488000000318a7cbb48dfba8d480000005835db8540b6d617c <|
  consChunk 288 0x8000000010c85d6ba040ad2280000000998a8d159116b8c5800000011cf5eade7d8e7859 <|
  consChunk 288 0x800000001fd68509c9707019800000003937ce0156933ddd80000000610ebfbd42dfa75e <|
  consChunk 288 0x800000000ba204212b2d5d81800000001358230efb3f60358000000009a2fdccb4ee95db <|
  consChunk 288 0x800000000e5f1d9243026f1f8000000000ae811a3142802d8000000010f2bcd18544e750 <|
  consChunk 288 0x800000000583dcfdff95f3b880000000058923a6a989ca8b8000000002236751fc97b519 <|
  consChunk 288 0x800000000023300a8693c5cd80000000050d99796d5c1662800000000043d1c8b477edef <|
  consChunk 288 0x800000000000000020f62f32800000000014beae689f464480000000029945902aaabaee <|
  0x800000000007e136058a62fa800000000007e0fe8d32678680000000000000000280f8e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4280` pass. -/
theorem node4280_first : firstCheck 4280 node4280 = true := by
  cega

/-- The fields `13` to `24` of the node `4280` pass. -/
theorem node4280_second : fieldsCheck 13 12 4280 node4280 = true := by
  cega

/-- The stored value of the node `4281`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4281 : ℕ :=
  consChunk 288 0x7fffffffffffff8f886133c47fffffffffffff3bd5e838ca80000000000000ecc92b4bb8 <|
  consChunk 288 0x800000000000001ddc6832e27ffffffffffffff39cd4649d80000000000000203836d898 <|
  consChunk 288 0x7fffffffffffffef1378b67d80000000000000092689ff8f7fffffffffffffe315ea65e7 <|
  consChunk 288 0x800000000000000058171d4c8000000000000003c79f9724800000000000000541106c0c <|
  consChunk 288 0x8000000000000002324f275a800000000000000efb4cf0647ffffffffffffffa09f0607b <|
  consChunk 288 0x7fffffffffffffff53f2eaf98000000000000003f03db7d180000000000000022598d366 <|
  consChunk 288 0x7ffffffffffffffd8db6bc628000000000000006372e4cf97ffffffffffffff5b13560b1 <|
  consChunk 288 0x7ffffffffffffffcc72ea2bf7fffffffffffffff5a8d54fd7ffffffffffffff792afc213 <|
  consChunk 288 0x80000007813037e3f8d569f280000007ba571159f8378e068000000000000000225ae2a5 <|
  consChunk 288 0x80000001d03c3459410d6a5680000003169be9f1b8106bc28000000581a5f99c7ce331eb <|
  consChunk 288 0x8000000010b87e6a705efae48000000098ef610a04a078ab800000011bc49e63feca1a93 <|
  consChunk 288 0x800000001fd0814f2c7930ed800000003920c47cc372505e8000000060ca1ce5aab85fe0 <|
  consChunk 288 0x800000000b9d634ceb49d27580000000135497301f5612858000000009a04b952948ed5f <|
  consChunk 288 0x800000000e4f32d6db40d3ec8000000000ac8d3d672e53e98000000010ec04a93cbee7cd <|
  consChunk 288 0x80000000057b1c9500c7101480000000057d158ed3777a298000000002230ec1c7aebcd1 <|
  consChunk 288 0x8000000000228f6fd373d7b58000000005049d0d28d94e678000000000433ae55d38d72a <|
  consChunk 288 0x80000000000000002106078580000000001440063853a434800000000298ac1c18ae15e5 <|
  0x800000000007e3e3097a2ab2800000000007e3ac8e02cfb88000000000000000028237e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4281` pass. -/
theorem node4281_first : firstCheck 4281 node4281 = true := by
  cega

/-- The fields `13` to `24` of the node `4281` pass. -/
theorem node4281_second : fieldsCheck 13 12 4281 node4281 = true := by
  cega

/-- The stored value of the node `4282`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4282 : ℕ :=
  consChunk 288 0x7fffffffffffff9c4ada1a047fffffffffffff4a0eb2c64f80000000000000decdd182b3 <|
  consChunk 288 0x8000000000000023dad640397fffffffffffffebd4defb7a800000000000001640245cff <|
  consChunk 288 0x7fffffffffffffebed0a0998800000000000000a82f06e5b7fffffffffffffdedf1acf52 <|
  consChunk 288 0x800000000000000162b4d4508000000000000001fab0b52780000000000000079b6d359a <|
  consChunk 288 0x8000000000000000a59d3b52800000000000000dc991e3927ffffffffffffffb933c5c65 <|
  consChunk 288 0x7ffffffffffffffec0d193f6800000000000000565ac6d0c80000000000000026b812d14 <|
  consChunk 288 0x7ffffffffffffffd6dd86926800000000000000713922e417ffffffffffffff4d7a610b7 <|
  consChunk 288 0x7ffffffffffffffc67392c187fffffffffffffff493161a67ffffffffffffff6e389c31d <|
  consChunk 288 0x800000078109cbc59593269e80000007bb8c24df718b388e800000000000000032b99ef2 <|
  consChunk 288 0x80000001ce82625ccc63a0b98000000314895d849d7367fc800000057fe06f7cb1f13c7f <|
  consChunk 288 0x8000000010a8b7e2bc8a6e33800000009854e350cc117230800000011a93431c9dd7bfbc <|
  consChunk 288 0x800000001fca5c19c4aec11e800000003909db75b8505fcc80000000608608deaf11475e <|
  consChunk 288 0x800000000b989d2e6e6ab857800000001350d0db39e58d3980000000099d8a3e64e611e1 <|
  consChunk 288 0x800000000e3f0548cbc9ac588000000000aaa4cea83139618000000010e4fca43dfb4f12 <|
  consChunk 288 0x800000000572445dc42dc53c8000000005711813c858a2ed8000000002229f8e0cd72bd7 <|
  consChunk 288 0x800000000021ef2ff3e6591b8000000004fbd88ebb8f1d7b800000000042a371c3dcd00d <|
  consChunk 288 0x80000000000000002115cc12800000000013c6edb4fb29f08000000002983afe160761cd <|
  0x800000000007e685af4e90c1800000000007e65032a1305f80000000000000000283706d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4282` pass. -/
theorem node4282_first : firstCheck 4282 node4282 = true := by
  cega

/-- The fields `13` to `24` of the node `4282` pass. -/
theorem node4282_second : fieldsCheck 13 12 4282 node4282 = true := by
  cega

/-- The stored value of the node `4283`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4283 : ℕ :=
  consChunk 288 0x7fffffffffffffa9172dc7947fffffffffffff5857d0ae9480000000000000d0bf652a14 <|
  consChunk 288 0x8000000000000029d70fddac7fffffffffffffe40da609d4800000000000000c44dfdc1b <|
  consChunk 288 0x7fffffffffffffe8c654241c800000000000000bdeec29aa7fffffffffffffdaa9f4ae63 <|
  consChunk 288 0x80000000000000026ee34dce80000000000000002b0ad7088000000000000009f7d36f3e <|
  consChunk 288 0x7fffffffffffffff17e1ddd8800000000000000c96cd42d47ffffffffffffffd1ed56639 <|
  consChunk 288 0x7ffffffffffffffe2e01ba748000000000000006da6586a48000000000000002b0e4b478 <|
  consChunk 288 0x7ffffffffffffffd4dff272e8000000000000007ee326f0b7ffffffffffffff3ff96c297 <|
  consChunk 288 0x7ffffffffffffffc072b010a7fffffffffffffff378bf9637ffffffffffffff636209338 <|
  consChunk 288 0x8000000780d082e7aeb0f64680000007bcaf590372418228800000000000000043330ba2 <|
  consChunk 288 0x80000001ccc5f465553d374780000003126fbead3d6d19b8800000057e0c77ad9877a473 <|
  consChunk 288 0x800000001099057a8616d0e28000000097baeefc1b349658800000011961a22c9a848fd6 <|
  consChunk 288 0x800000001fc40a71f2ac577f8000000038f300329fe4418d8000000060426798c13b64ee <|
  consChunk 288 0x800000000b93b230fdc2e16680000000134cc877d88763ad80000000099ab611e432c301 <|
  consChunk 288 0x800000000e2e927f3479d4cd8000000000a8c840738a503e8000000010dd9dee562bfff8 <|
  consChunk 288 0x80000000056953a84a8e22fc8000000005652bbadc3f372680000000022217648e7870b9 <|
  consChunk 288 0x8000000000214f9ce13494388000000004f34bcffd8cea008000000000420b4fea97212f <|
  consChunk 288 0x800000000000000021257f2d800000000013536feeaeb26f800000000297f02af0ff92a2 <|
  0x800000000007e91d73d09466800000000007e8e8f7d41ab080000000000000000284a262

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4283` pass. -/
theorem node4283_first : firstCheck 4283 node4283 = true := by
  cega

/-- The fields `13` to `24` of the node `4283` pass. -/
theorem node4283_second : fieldsCheck 13 12 4283 node4283 = true := by
  cega

/-- The stored value of the node `4284`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4284 : ℕ :=
  consChunk 288 0x7fffffffffffffb5ec4294b77fffffffffffff66b01d8f8b80000000000000c29ef93b91 <|
  consChunk 288 0x800000000000002fd07d30327fffffffffffffdc47eab6338000000000000002475520f3 <|
  consChunk 288 0x7fffffffffffffe59fa9895d800000000000000d3a5a46c27fffffffffffffd676e3851f <|
  consChunk 288 0x80000000000000037c7791527ffffffffffffffe58ed1a66800000000000000c55fd7e80 <|
  consChunk 288 0x7ffffffffffffffd8961e176800000000000000b631484937ffffffffffffffeac782cd5 <|
  consChunk 288 0x7ffffffffffffffd9baa374980000000000000084e3514788000000000000002f5ced37a <|
  consChunk 288 0x7ffffffffffffffd2e2450158000000000000008c6ecb3947ffffffffffffff329169f51 <|
  consChunk 288 0x7ffffffffffffffba6fb51ee7fffffffffffffff259abd1b7ffffffffffffff58a7b6eb5 <|
  consChunk 288 0x800000078083a6b6f2f1aa0680000007bdbffcebab5e6952800000000000000053c67740 <|
  consChunk 288 0x80000001cb06a86dcaa030bc80000003104eaf781f871b7d800000057c297f05719de22f <|
  consChunk 288 0x800000001089632e6cf2be0d80000000972162121aaa757a80000001182f896c54cb8727 <|
  consChunk 288 0x800000001fbd823043e1fe6f8000000038dc216084f4e558800000005fff1f27cd368ef3 <|
  consChunk 288 0x800000000b8ea2a91bbea8fd80000000134876f2af2dbf03800000000997cb9d4225778b <|
  consChunk 288 0x800000000e1dd863d76feae38000000000a6f7dcdbce36fb8000000010d5e239060c87b3 <|
  consChunk 288 0x8000000005604a1501ce4e7280000000055950f025bd5fe3800000000221742032f14a59 <|
  consChunk 288 0x800000000020b10cc508d9d98000000004eaf69e191e27f68000000000417263b0a40798 <|
  consChunk 288 0x80000000000000002135233a800000000012e597357998a3800000000297c987bfac50cc <|
  0x800000000007eba9f2b90166800000000007eb767951e68b80000000000000000285cdb3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4284` pass. -/
theorem node4284_first : firstCheck 4284 node4284 = true := by
  cega

/-- The fields `13` to `24` of the node `4284` pass. -/
theorem node4284_second : fieldsCheck 13 12 4284 node4284 = true := by
  cega

/-- The stored value of the node `4285`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4285 : ℕ :=
  consChunk 288 0x7fffffffffffffc2c90bbaff7fffffffffffff751682531b80000000000000b46d93ebdc <|
  consChunk 288 0x8000000000000035c68fd55d7fffffffffffffd48463c8957ffffffffffffff848649b41 <|
  consChunk 288 0x7fffffffffffffe27956430d800000000000000e951a8c667fffffffffffffd2464b015e <|
  consChunk 288 0x80000000000000048b48bcf47ffffffffffffffc8493234c800000000000000eb5aaaf63 <|
  consChunk 288 0x7ffffffffffffffbfa5f143b800000000000000a2e7c676980000000000000003be450e7 <|
  consChunk 288 0x7ffffffffffffffd09ef807e8000000000000009c0e9d27c80000000000000033a4a47a8 <|
  consChunk 288 0x7ffffffffffffffd0e41fe8080000000000000099da1d5ee7ffffffffffffff25433a067 <|
  consChunk 288 0x7ffffffffffffffb46a03a3e7fffffffffffffff135c1dca7ffffffffffffff4e09f08ca <|
  consChunk 288 0x800000078022c054928e953e80000007bebd9ba7b64356c680000000000000006472d19f <|
  consChunk 288 0x80000001c9445613612688e8800000030e25f6a9a8a69b72800000057a3728c57c2aec27 <|
  consChunk 288 0x800000001079ce347aed0fdc800000009688257d54f901c78000000116fcd8cb410a90f1 <|
  consChunk 288 0x800000001fb6bbce7581d39c8000000038c5322f31e0a83b800000005fbc1ceb288489ca <|
  consChunk 288 0x800000000b896ee74eb4f424800000001343d71381354437800000000994c85773d41fc2 <|
  consChunk 288 0x800000000e0cd5fe6b45599d8000000000a533aad4d4d53f8000000010cdc5026ec993ca <|
  consChunk 288 0x800000000557282a1ae510b580000000054d881c37e604b5800000000220b42c8f3ab1f3 <|
  consChunk 288 0x80000000002013e42fa517528000000004e2d91192510f5d800000000040d89b31b1a29b <|
  consChunk 288 0x80000000000000002144bab08000000000127d71c7663b80800000000297c50a991d8f70 <|
  0x800000000007ee2b04f9c289800000000007edf8900a1b3480000000000000000286f24b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4285` pass. -/
theorem node4285_first : firstCheck 4285 node4285 = true := by
  cega

/-- The fields `13` to `24` of the node `4285` pass. -/
theorem node4285_second : fieldsCheck 13 12 4285 node4285 = true := by
  cega

/-- The stored value of the node `4286`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4286 : ℕ :=
  consChunk 288 0x7fffffffffffffcfaca5ed397fffffffffffff838a13477480000000000000a62c11bcfe <|
  consChunk 288 0x800000000000003bb8d663e87fffffffffffffccc3a800c37fffffffffffffee48cae0ff <|
  consChunk 288 0x7fffffffffffffdf539133c4800000000000000fef152a017fffffffffffffce18768d2e <|
  consChunk 288 0x80000000000000059b35f5647ffffffffffffffaae2b6d2b800000000000001116ab9cd5 <|
  consChunk 288 0x7ffffffffffffffa6b112ac18000000000000008f917a53f8000000000000001cce478a3 <|
  consChunk 288 0x7ffffffffffffffc78ef3648800000000000000b325a0f1280000000000000037e5f4572 <|
  consChunk 288 0x7ffffffffffffffcee546374800000000000000a723ac9ae7ffffffffffffff180f90151 <|
  consChunk 288 0x7ffffffffffffffae60c1a5f7fffffffffffffff00d0e5fb7ffffffffffffff43889c5ee <|
  consChunk 288 0x800000077fadb7d989e9604e80000007bfa8193bc4cdcb14800000000000000075356bc2 <|
  consChunk 288 0x80000001c77efbd1e87f3b9e800000030bf5927d17bfdb9680000005783569e0b828a7ff <|
  consChunk 288 0x80000000106a459770e58c4c8000000095ef3280cca6417c8000000115c98b9686dbd0dd <|
  consChunk 288 0x800000001fafb3a905d7c6818000000038ae2c6fa60140c5800000005f79590f97b3d50b <|
  consChunk 288 0x800000000b84174b48e0c19e80000000133ee66f85101892800000000991ab14e59d855d <|
  consChunk 288 0x800000000dfb8c0341adeecb8000000000a37b6220279cce8000000010c5447be1b1b4ce <|
  consChunk 288 0x80000000054defb7bf328fbf800000000541d1b8f77f1c8a80000000021fd6cddc42596e <|
  consChunk 288 0x80000000001f789b80a62b5d8000000004daf3c5201e5c188000000000403df63f61a111 <|
  consChunk 288 0x8000000000000000215448198000000000121b129fae7d69800000000297e0d395b3a3f4 <|
  0x800000000007f0a0b4178db0800000000007f06f457f17a9800000000000000002881015

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4286` pass. -/
theorem node4286_first : firstCheck 4286 node4286 = true := by
  cega

/-- The fields `13` to `24` of the node `4286` pass. -/
theorem node4286_second : fieldsCheck 13 12 4286 node4286 = true := by
  cega

/-- The stored value of the node `4287`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4287 : ℕ :=
  consChunk 288 0x7fffffffffffffdc966ac8c17fffffffffffff920a24943f8000000000000097db11d956 <|
  consChunk 288 0x8000000000000041a709b6757fffffffffffffc5061f55bc7fffffffffffffe4491002d2 <|
  consChunk 288 0x7fffffffffffffdc2e7211ef8000000000000011483e9ca97fffffffffffffc9ed8e192f <|
  consChunk 288 0x8000000000000006ac2a777d7ffffffffffffff8d5d0a9e5800000000000001378eaab06 <|
  consChunk 288 0x7ffffffffffffff8dba0e4488000000000000007c2f6163b80000000000000035f53d9da <|
  consChunk 288 0x7ffffffffffffffbe8bd11db800000000000000ca26703428000000000000003c2122b04 <|
  consChunk 288 0x7ffffffffffffffcce5ab589800000000000000b44abf4507ffffffffffffff0af6e360b <|
  consChunk 288 0x7ffffffffffffffa852bd06a7ffffffffffffffeedfd4a977ffffffffffffff392312e53 <|
  consChunk 288 0x800000077f24dec1a94007c280000007c07fbc24805a98288000000000000000860919bc <|
  consChunk 288 0x80000001c5b6c3a264300aa78000000309bdbf294fd927ca800000057624925016377daf <|
  consChunk 288 0x80000000105aca6976be41428000000095569485b8c2ffdb800000011495bba6875034b8 <|
  consChunk 288 0x800000001fa86a6a2c7323c7800000003897113f388a8c21800000005f36d7ab3daa5cff <|
  consChunk 288 0x800000000b7e9c5343d209d5800000001339a5c1b0ae5d1d80000000098e743075d8932d <|
  consChunk 288 0x800000000de9fd063144f7368000000000a1ce70075a92a78000000010bc61dca39b4662 <|
  consChunk 288 0x800000000544a3f53db8cd3b8000000005362e61030d464480000000021edc3cfbb5b3ce <|
  consChunk 288 0x80000000001edfbe42a7bb788000000004d347e7e17395bd80000000003fa28b033db25b <|
  consChunk 288 0x80000000000000002163ce14800000000011be8e844903758000000002981b394a3552a6 <|
  0x800000000007f30b4d3efddc800000000007f2dae6db30208000000000000000028926fd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4287` pass. -/
theorem node4287_first : firstCheck 4287 node4287 = true := by
  cega

/-- The fields `13` to `24` of the node `4287` pass. -/
theorem node4287_second : fieldsCheck 13 12 4287 node4287 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
