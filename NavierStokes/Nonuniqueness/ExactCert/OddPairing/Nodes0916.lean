/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0904
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7328` to `7335` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7328` to `7335`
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

* `node7328` to `node7335`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7328_first`, `_second` to `node7335_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7328`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7328 : ℕ :=
  consChunk 288 0x7ffffffffffff088dd60cd207fffffffffffd53349d161c88000000000002fe5b2eadb04 <|
  consChunk 288 0x7ffffffffffff5c4c65ee6378000000000000a9e3f150d7580000000000006967caf58fa <|
  consChunk 288 0x8000000000000462d608cc497ffffffffffffe36f1badfb580000000000002a991c21f11 <|
  consChunk 288 0x80000000000000b4aa3778908000000000000198da19a6c37ffffffffffffa49dd159fd2 <|
  consChunk 288 0x80000000000002ab6a0861df80000000000001480114cfef7ffffffffffffdf76439f939 <|
  consChunk 288 0x7fffffffffffff9203b403517ffffffffffffddd681d262280000000000000fb0cf618cc <|
  consChunk 288 0x7fffffffffffff275f66c54a800000000000000e9bb6041a80000000000001a8fe19128a <|
  consChunk 288 0x800000000000019bc618dcb07fffffffffffff3966b18eab80000000000001363d79c505 <|
  consChunk 288 0x80000004a433f832318bb311800000034d74683719cce4d87ffffffffffffece703304a7 <|
  consChunk 288 0x800000009d85503592fec7b780000000bf27fbc2e61cb5ee80000001dd94a4dacfdb35f2 <|
  consChunk 288 0x8000000006c02287c3ef353a800000002dc527e2c8fc07258000000063468170b75ba2ce <|
  consChunk 288 0x8000000008dea289f34a572e8000000016bb77cf3a4ad35b80000000266c0e51ca514d93 <|
  consChunk 288 0x80000000033ae1be45e83d408000000007ace149549c3a658000000002cec072799cfcb7 <|
  consChunk 288 0x80000000041e2fe152b39a9f80000000002e4964a4179ab78000000005b3f08331c99ed9 <|
  consChunk 288 0x8000000001db52c133243fd48000000001a6a74d93d4797b800000000079f361335ca773 <|
  consChunk 288 0x800000000025196a82442224800000000297a16595466f9b80000000001ff71c10236027 <|
  consChunk 288 0x800000000000005ce68980ac80000000001f8a69841058998000000000f4ff462718a4ae <|
  0x80000000000f2bde031e406d80000000000f44adc8629ef3800000000000000055925578

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7328` pass. -/
theorem node7328_first : firstCheck 7328 node7328 = true := by
  cega

/-- The fields `13` to `24` of the node `7328` pass. -/
theorem node7328_second : fieldsCheck 13 12 7328 node7328 = true := by
  cega

/-- The stored value of the node `7329`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7329 : ℕ :=
  consChunk 288 0x7ffffffffffff0cef928cc8b7fffffffffffd63305849c318000000000002f19f1eac28e <|
  consChunk 288 0x7ffffffffffff5f22958aa878000000000000a5233b22760800000000000067079fdebae <|
  consChunk 288 0x8000000000000439378dcb0e7ffffffffffffe48701032e280000000000002a4066eca35 <|
  consChunk 288 0x80000000000000b2bee48edc800000000000019c596059f87ffffffffffffa628cfa4f9e <|
  consChunk 288 0x800000000000029a6d1eb30580000000000001437535677a7ffffffffffffe1206c4fa3f <|
  consChunk 288 0x7fffffffffffffa056c980fd7ffffffffffffde392064ab380000000000000fd45016b6e <|
  consChunk 288 0x7fffffffffffff343478603f80000000000000173b24c69880000000000001a5add0fdea <|
  consChunk 288 0x800000000000019c3d063cac7fffffffffffff34c6d4fae98000000000000127359e823f <|
  consChunk 288 0x800000049c2a55b89b9919dc800000034b900ee844129e0d7ffffffffffffedda38b683c <|
  consChunk 288 0x800000009c8d26941988066f80000000beae0a622b3d842180000001dcd5b8c2a0d7915e <|
  consChunk 288 0x8000000006b2412c241dc4eb800000002da5dc542ea70fac800000006339486b68f96eef <|
  consChunk 288 0x8000000008d93c5d7837f5c48000000016c627a3f29e3f54800000002624f233a35b13ba <|
  consChunk 288 0x800000000338d1316bb9825780000000079816f37879eaf28000000002c8a0233185116a <|
  consChunk 288 0x80000000041f700b0e16476380000000002dec3c618a85ef8000000005b5eb0990822293 <|
  consChunk 288 0x8000000001d34045c8c2ae388000000001a6ed0455d7d7ec8000000000793a495e06b176 <|
  consChunk 288 0x800000000024acac05eb444f800000000296c211884f539880000000001ee78c8574d4bd <|
  consChunk 288 0x800000000000005aa8a0107980000000001e6cd865906aff8000000000f76eed05bb6d02 <|
  0x80000000000f1593d9196ef080000000000f2e48e1f6104980000000000000005457e58a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7329` pass. -/
theorem node7329_first : firstCheck 7329 node7329 = true := by
  cega

/-- The fields `13` to `24` of the node `7329` pass. -/
theorem node7329_second : fieldsCheck 13 12 7329 node7329 = true := by
  cega

/-- The stored value of the node `7330`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7330 : ℕ :=
  consChunk 288 0x7ffffffffffff110a961db837fffffffffffd727c85a5b758000000000002e550d363d21 <|
  consChunk 288 0x7ffffffffffff61d93ebcce88000000000000a0a00a64684800000000000064d763494ba <|
  consChunk 288 0x8000000000000411c8fa66427ffffffffffffe58d16773f1800000000000029fb61df22d <|
  consChunk 288 0x80000000000000b03927fd0780000000000001a0489876487ffffffffffffa7a9c2a16eb <|
  consChunk 288 0x8000000000000289b36c616c800000000000013f45e00a047ffffffffffffe2b4448b776 <|
  consChunk 288 0x7fffffffffffffae8627f2397ffffffffffffde981bd896080000000000000ff0482e84f <|
  consChunk 288 0x7fffffffffffff40d4d29435800000000000001ec660d21680000000000001a277df5d16 <|
  consChunk 288 0x800000000000019c912ef5857fffffffffffff30e871de0d80000000000001187a142cdc <|
  consChunk 288 0x800000049434015052fc524c8000000349bd82a3a8c296987ffffffffffffeeca669c876 <|
  consChunk 288 0x800000009b9600a7087afa4c80000000be3449f26fdd908d80000001dc148365b58b69b4 <|
  consChunk 288 0x8000000006a489b310e983a1800000002d876a8fe311a75d80000000632b09c2da5c3e56 <|
  consChunk 288 0x8000000008d45b1d04488c968000000016d03b8a2802a6988000000025ddcdcf6aeaa42e <|
  consChunk 288 0x800000000336cafa9542f4ed80000000078346c08e0221d98000000002c29f00f46c1f2b <|
  consChunk 288 0x800000000420ca9a3f4ba1e380000000002d9510dacf0f978000000005b77b579cd57b6c <|
  consChunk 288 0x8000000001cb5165f9f2b1fd8000000001a7344a491f4bea80000000007899c1fdee1a9d <|
  consChunk 288 0x800000000024487fa033c35d8000000002959a2b36edccdc80000000001de47083181b19 <|
  consChunk 288 0x80000000000000587a404f2a80000000001d4ac9a99569648000000000f9fa3c1ba6d566 <|
  0x80000000000eff3a4ab7216180000000000f17d353dc886780000000000000005320222c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7330` pass. -/
theorem node7330_first : firstCheck 7330 node7330 = true := by
  cega

/-- The fields `13` to `24` of the node `7330` pass. -/
theorem node7330_second : fieldsCheck 13 12 7330 node7330 = true := by
  cega

/-- The stored value of the node `7331`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7331 : ℕ :=
  consChunk 288 0x7ffffffffffff14e232b089a7fffffffffffd81205d4fe188000000000002d96bca0ce96 <|
  consChunk 288 0x7ffffffffffff6471a4faa5080000000000009c57c49bc25800000000000062d4bfe3f30 <|
  consChunk 288 0x80000000000003ec7513cce47ffffffffffffe6822151730800000000000029c8cf05485 <|
  consChunk 288 0x80000000000000ad22f3803580000000000001a49c2202907ffffffffffffa920ecc23e6 <|
  consChunk 288 0x80000000000002793ee1eaef800000000000013b6dcf77317ffffffffffffe43274a5c67 <|
  consChunk 288 0x7fffffffffffffbc8b1ca5447ffffffffffffdef3cbd8d0c800000000000010050bca735 <|
  consChunk 288 0x7fffffffffffff4d3baa26f08000000000000025489113d8800000000000019f5aaee523 <|
  consChunk 288 0x800000000000019cbd5e34837fffffffffffff2dc32e4c90800000000000010a0e5c8556 <|
  consChunk 288 0x800000048c518362087013748000000347fcdc52732002697ffffffffffffefb71c300c7 <|
  consChunk 288 0x800000009a9ff581aef5122080000000bdbad1e303358fd080000001db515133d6fd5098 <|
  consChunk 288 0x800000000696fc9df120821a800000002d69d5b47abae17d80000000631bce8fa51a9169 <|
  consChunk 288 0x8000000008cffdfc44e2ff058000000016d9b02f6ea2455a800000002596ac14288fadb3 <|
  consChunk 288 0x800000000334cf9eb53172a680000000076e76279f505a508000000002bcbdd1efd0181e <|
  consChunk 288 0x8000000004223dc20ef8475980000000002d43a2dbc26da68000000005b89ff4e238a587 <|
  consChunk 288 0x8000000001c38849beb753338000000001a77d2486bf95bb800000000078124f2dd158fc <|
  consChunk 288 0x800000000023ec13caf0dfa480000000029429a53d6cbee980000000001cee79c91cfe8f <|
  consChunk 288 0x80000000000000565af4157080000000001c25769cdf492d8000000000fc9fa0a2a252e6 <|
  0x80000000000ee8d3247c3bcf80000000000f014efab9b8a1800000000000000051eb19c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7331` pass. -/
theorem node7331_first : firstCheck 7331 node7331 = true := by
  cega

/-- The fields `13` to `24` of the node `7331` pass. -/
theorem node7331_second : fieldsCheck 13 12 7331 node7331 = true := by
  cega

/-- The stored value of the node `7332`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7332 : ℕ :=
  consChunk 288 0x7ffffffffffff1879b7bb88f7fffffffffffd8f22f4b958d8000000000002cdeb91cd43d <|
  consChunk 288 0x7ffffffffffff66ed16579d980000000000009847cfa81b3800000000000060fd5e5c6e0 <|
  consChunk 288 0x80000000000003c92620ab127ffffffffffffe766e73bded800000000000029a76c63996 <|
  consChunk 288 0x80000000000000a98657e03980000000000001a948440d1f7ffffffffffffaa8e9d583aa <|
  consChunk 288 0x800000000000026910c893238000000000000137e7f79fb57ffffffffffffe59bae23de3 <|
  consChunk 288 0x7fffffffffffffca5f10d49e7ffffffffffffdf4c86add7c80000000000001012ea06610 <|
  consChunk 288 0x7fffffffffffff5964db54df800000000000002acd307aa9800000000000019c54bfd0ca <|
  consChunk 288 0x800000000000019cbcd5119a7fffffffffffff2b4ee3641380000000000000fbf590acef <|
  consChunk 288 0x8000000484834f3211415f7180000003464e257472ed28367fffffffffffff09feea6a49 <|
  consChunk 288 0x8000000099ab1814f144843580000000bd41b67ebcbf2a0780000001da8c6746ff59a7af <|
  consChunk 288 0x8000000006899a458bc5b511800000002d4d1feab702a4e880000000630b9d4552195cbe <|
  consChunk 288 0x8000000008cc23e878467ea28000000016e28167f298e44080000000254f96b3248be057 <|
  consChunk 288 0x800000000332df972bda49df800000000759aa38daac09cf8000000002b6fd56040f7494 <|
  consChunk 288 0x800000000423c78790640c4280000000002cf7a72dd0e0418000000005b9575c4781741a <|
  consChunk 288 0x8000000001bbe6ed9a338aa18000000001a7c791f1c5b0d4800000000077a479dd18fdb1 <|
  consChunk 288 0x800000000023968d15c43f338000000002927099e8decf2380000000001c064985c1294b <|
  consChunk 288 0x80000000000000544a48e81980000000001afe2444578db78000000000ff5d6a7def2f9f <|
  0x80000000000ed26021e5d14080000000000eeabda1a25248800000000000000050b8d9bf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7332` pass. -/
theorem node7332_first : firstCheck 7332 node7332 = true := by
  cega

/-- The fields `13` to `24` of the node `7332` pass. -/
theorem node7332_second : fieldsCheck 13 12 7332 node7332 = true := by
  cega

/-- The stored value of the node `7333`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7333 : ℕ :=
  consChunk 288 0x7ffffffffffff1bd46db0e3e7fffffffffffd9c8b3ab73008000000000002c2cbcf6547b <|
  consChunk 288 0x7ffffffffffff694ce7c87198000000000000946d957b6f380000000000005f4ee953337 <|
  consChunk 288 0x80000000000003a7c61c52507ffffffffffffe83c2d299c980000000000002995f6f0ce2 <|
  consChunk 288 0x80000000000000a56d6f14a980000000000001ae414b515a7ffffffffffffabf32de21f6 <|
  consChunk 288 0x800000000000025929dc002f8000000000000134af8393f47ffffffffffffe6f0a9986e5 <|
  consChunk 288 0x7fffffffffffffd7fb98e4647ffffffffffffdfa2a09a67a8000000000000101a2d9a6ec <|
  consChunk 288 0x7fffffffffffff654cdb0fc9800000000000002f5ff5ec1a800000000000019964a69c48 <|
  consChunk 288 0x800000000000019c8b4a1b157fffffffffffff298399649b80000000000000ee326988db <|
  consChunk 288 0x800000047cc9cb94667d47c28000000344b15f08416aff1a7fffffffffffff184797cdc9 <|
  consChunk 288 0x8000000098b779806c16057580000000bcc90bcadaf8341680000001d9c6085f96902e97 <|
  consChunk 288 0x80000000067c6300e104d25c800000002d314b60d98055698000000062fa7b5e3ef4e1c8 <|
  consChunk 288 0x8000000008c8cbce5a1c19aa8000000016eaaab6ab97667980000000250896f70566bc62 <|
  consChunk 288 0x800000000330fb5467a77dbd800000000744e7d971a865f68000000002b15e5af59c8a9d <|
  consChunk 288 0x80000000042565d697e39b9f80000000002cb0c5e1616ed48000000005b9a023fbf428d9 <|
  consChunk 288 0x8000000001b46f35252e43f28000000001a8138e2e37ec0c80000000007750d1ed45d6ff <|
  consChunk 288 0x80000000002347068f51d6878000000002906f571e1e38fc80000000001b2c6fb39c8153 <|
  consChunk 288 0x800000000000005247cfdbeb800000000019d61ed63582bb80000000010231d0b32cd7a1 <|
  0x80000000000ebbe2ef7a974880000000000ed42104311dd480000000000000004f896e98

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7333` pass. -/
theorem node7333_first : firstCheck 7333 node7333 = true := by
  cega

/-- The fields `13` to `24` of the node `7333` pass. -/
theorem node7333_second : fieldsCheck 13 12 7333 node7333 = true := by
  cega

/-- The stored value of the node `7334`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7334 : ℕ :=
  consChunk 288 0x7ffffffffffff1ef58d194557fffffffffffda95fef3bf568000000000002b8084525430 <|
  consChunk 288 0x7ffffffffffff6b926df30e2800000000000090c68b7448f80000000000005dc7153c751 <|
  consChunk 288 0x80000000000003883f177b1c7ffffffffffffe902b5269208000000000000299330a08c5 <|
  consChunk 288 0x80000000000000a0e2319ce980000000000001b37bc926ac7ffffffffffffad4efccc8c9 <|
  consChunk 288 0x80000000000002498a7bb44f8000000000000131bfd287fd7ffffffffffffe83222bf9ea <|
  consChunk 288 0x7fffffffffffffe55a95bb047ffffffffffffdff66a64edf8000000000000101b1e2fd86 <|
  consChunk 288 0x7fffffffffffff70f09e8f1280000000000000330cac4e108000000000000196890a2258 <|
  consChunk 288 0x800000000000019c24ed3f017fffffffffffff285979939a80000000000000e0c75140f9 <|
  consChunk 288 0x8000000475255cdf40459af68000000343268990aab1b2cc7fffffffffffff2645f4c610 <|
  consChunk 288 0x8000000097c52b9727d5960780000000bc50e858f1ab15c280000001d8fe7a181513fb2e <|
  consChunk 288 0x80000000066f574b1d17ead4800000002d165b3917b4f6a88000000062e86f375dd52875 <|
  consChunk 288 0x8000000008c5f4db03ace7aa8000000016f227eff0a131708000000024c1b6a17ed2c5a5 <|
  consChunk 288 0x80000000032f23411bae536f80000000073034003fa4edaf8000000002abe1cb1e0b12da <|
  consChunk 288 0x80000000042716996d17afe280000000002c6e9b9802cf7a8000000005b9792bdf79836f <|
  consChunk 288 0x8000000001ad22fa15248e358000000001a86115113e88d380000000007717edf4da5b3c <|
  consChunk 288 0x800000000022fc93a74f7ace80000000028e266ad1e2665b80000000001a616c67157374 <|
  consChunk 288 0x8000000000000050531d7a29800000000018aeb3f24d03758000000001051af74cf7dca8 <|
  0x80000000000ea55d2beaf90e80000000000ebd7acfaa9e4280000000000000004e5ce3e0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7334` pass. -/
theorem node7334_first : firstCheck 7334 node7334 = true := by
  cega

/-- The fields `13` to `24` of the node `7334` pass. -/
theorem node7334_second : fieldsCheck 13 12 7334 node7334 = true := by
  cega

/-- The stored value of the node `7335`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7335 : ℕ :=
  consChunk 288 0x7ffffffffffff21e03378ae77fffffffffffdb5a798d78d38000000000002ad9cdd1234b <|
  consChunk 288 0x7ffffffffffff6dbef43b10480000000000008d503b913a480000000000005c63aa440d5 <|
  consChunk 288 0x800000000000036a7bb0188f7ffffffffffffe9bb3b969768000000000000299de800e21 <|
  consChunk 288 0x800000000000009bee4131aa80000000000001b8ece2c3f77ffffffffffffaea266de16e <|
  consChunk 288 0x800000000000023a32e8c540800000000000012f147467057ffffffffffffe960d3b6608 <|
  consChunk 288 0x7ffffffffffffff2765f60177ffffffffffffe0482f7518d8000000000000101602123a2 <|
  consChunk 288 0x7fffffffffffff7c4d7df7638000000000000035df028bdb8000000000000193c0a17158 <|
  consChunk 288 0x800000000000019b866e00177fffffffffffff27c8baad2980000000000000d3b67972f3 <|
  consChunk 288 0x800000046d966def9addccc48000000341adac7d16fa36e67fffffffffffff33f4adc45a <|
  consChunk 288 0x8000000096d44308f2c5ed5f80000000bbd9676b96213f4f80000001d8360927e63bebe9 <|
  consChunk 288 0x80000000066277e00b269722800000002cfc5437199d45ec8000000062d581b2acbd6dbc <|
  consChunk 288 0x8000000008c39ea9d4fab31f8000000016f8f5d2d92cd46780000000247b009d819b59d2 <|
  consChunk 288 0x80000000032d57c55abfbe6680000000071b93e505d5c7c08000000002a688b376c7826d <|
  consChunk 288 0x800000000428d7ce56a2fd7580000000002c30bcb3319f978000000005b8e1c80bc50e7e <|
  consChunk 288 0x8000000001a6041491e9441b8000000001a8b025ccd2a594800000000076fa68b5ad014d <|
  consChunk 288 0x800000000022b64394e1dacc80000000028b96ad0d2a2dbd800000000019a5b270410690 <|
  consChunk 288 0x800000000000004e6bc9a5c2800000000017892c858662ab80000000010816f57505b7fe <|
  0x80000000000e8ed0682792e380000000000ea6cca31709f780000000000000004d334443

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7335` pass. -/
theorem node7335_first : firstCheck 7335 node7335 = true := by
  cega

/-- The fields `13` to `24` of the node `7335` pass. -/
theorem node7335_second : fieldsCheck 13 12 7335 node7335 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
