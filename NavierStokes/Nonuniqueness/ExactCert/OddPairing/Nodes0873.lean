/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0861
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6984` to `6991` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6984` to `6991`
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

* `node6984` to `node6991`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6984_first`, `_second` to `node6991_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6984`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6984 : ℕ :=
  consChunk 288 0x800000000000123cc9d3fc688000000000001310766066f17fffffffffffed2e9ee985bf <|
  consChunk 288 0x80000000000004bb0da8e5cd7ffffffffffff4ec8415b0aa7ffffffffffffa01ccdfab9f <|
  consChunk 288 0x7ffffffffffffb75a11b466d7fffffffffffffa07be5741d7ffffffffffff9e23fa17b35 <|
  consChunk 288 0x7ffffffffffffd7a5ef8b7c97ffffffffffffae7608648e280000000000001d39932c56a <|
  consChunk 288 0x7ffffffffffffcafc724b1ab7fffffffffffffae1f96591480000000000001b37a600c6f <|
  consChunk 288 0x7fffffffffffffc98b66d04280000000000000333dc82ba680000000000001e421bad22a <|
  consChunk 288 0x7ffffffffffffddcff0b0c5780000000000002971b79b995800000000000001614937557 <|
  consChunk 288 0x7ffffffffffffe70a97f4dea80000000000000fd6ed1d7b6800000000000001ac587dff0 <|
  consChunk 288 0x800000004505b9f5f3ae8adb80000000165c5603bd5204bc8000000000000057386a0f00 <|
  consChunk 288 0x800000000a0263036476e26d800000000adecebe0025fbec800000001b0532b08c968614 <|
  consChunk 288 0x80000000005890b82d4120048000000003abfdef21334ab880000000046f567c3c120315 <|
  consChunk 288 0x8000000000ce0d8a6a7e987380000000014b1ed4170bf5618000000001cdd4a04a653dd1 <|
  consChunk 288 0x800000000025b5f0f5c53a0480000000009790273dede8cc80000000001c222e869d32bd <|
  consChunk 288 0x80000000003836771745f0d08000000000124554900f8b56800000000049cc40a30c48f7 <|
  consChunk 288 0x80000000001f9703385b21348000000000119845ceaa6ba1800000000016f2db6f1b3de8 <|
  consChunk 288 0x800000000008ada8583453958000000000202501c64efed1800000000015e8413fabf207 <|
  consChunk 288 0x80000000000003632c19fa82800000000007cee99644af1580000000000f0a7bbc822538 <|
  0x8000000000037b0a20caeca08000000000039eaa67cd3294800000000000000146250505

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6984` pass. -/
theorem node6984_first : firstCheck 6984 node6984 = true := by
  cega

/-- The fields `13` to `24` of the node `6984` pass. -/
theorem node6984_second : fieldsCheck 13 12 6984 node6984 = true := by
  cega

/-- The stored value of the node `6985`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6985 : ℕ :=
  consChunk 288 0x80000000000013512506322380000000000014af192fadad7fffffffffffec34b3d7d74c <|
  consChunk 288 0x800000000000052cb163e5b37ffffffffffff448fa7a51527ffffffffffff9629cc5c872 <|
  consChunk 288 0x7ffffffffffffb21b158f49d7fffffffffffffbcc4216bb67ffffffffffff98bf2365730 <|
  consChunk 288 0x7ffffffffffffd77ae5ce21d7ffffffffffffaa0a5abdc5380000000000001f90755bfbb <|
  consChunk 288 0x7ffffffffffffc7d0c672c617fffffffffffff9ebdae5ef580000000000001c6c9ea8fde <|
  consChunk 288 0x7fffffffffffffcbc0a960d68000000000000041c213613e80000000000001f0ea2cb5f7 <|
  consChunk 288 0x7ffffffffffffdc9502e370480000000000002bc519d438480000000000000102d937b37 <|
  consChunk 288 0x7ffffffffffffe5ad362e77d800000000000010035dc00be8000000000000015223b42eb <|
  consChunk 288 0x80000000473f2404051c58bc80000000174216f232c6050380000000000000557208a914 <|
  consChunk 288 0x800000000a5d4b2b11c03aa6800000000b32814a3b1c77fa800000001bf8d6261e789246 <|
  consChunk 288 0x80000000005aceb61a3fc6b28000000003cc4af58718b60d800000000492ebf7b8c47396 <|
  consChunk 288 0x8000000000d6144928ee0eaf800000000155c53448ab2af48000000001dd84ac1e341b07 <|
  consChunk 288 0x800000000026cebb550b48ac80000000009c5a22f9938b7b80000000001c4945689d6b75 <|
  consChunk 288 0x800000000039ca7c3ec98536800000000012d443ac1ec06480000000004d0736543e7e35 <|
  consChunk 288 0x8000000000212d650d41ebf980000000001209f35466e1ca800000000017934729e946fe <|
  consChunk 288 0x800000000008e246798acc46800000000020f439cba82ac5800000000016c6becf62f228 <|
  consChunk 288 0x800000000000038236ff517e800000000007f68bbbc4985b80000000000fbac9d67ef59e <|
  0x8000000000038cb468260cd3800000000003b130384c571080000000000000014cea850e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6985` pass. -/
theorem node6985_first : firstCheck 6985 node6985 = true := by
  cega

/-- The fields `13` to `24` of the node `6985` pass. -/
theorem node6985_second : fieldsCheck 13 12 6985 node6985 = true := by
  cega

/-- The stored value of the node `6986`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6986 : ℕ :=
  consChunk 288 0x80000000000014724a52acbb800000000000166354b248637fffffffffffeb2fccc2b1f8 <|
  consChunk 288 0x80000000000005a47d8235357ffffffffffff39e0aa439b07ffffffffffff8bac2ec3010 <|
  consChunk 288 0x7ffffffffffffac977ea1c317fffffffffffffdb0d2b3f137ffffffffffff931f02c1a1d <|
  consChunk 288 0x7ffffffffffffd75b9f7067a7ffffffffffffa56b853eb1080000000000002203c55e14b <|
  consChunk 288 0x7ffffffffffffc47e63c50f77fffffffffffff8e6854d5f980000000000001daaa4306b1 <|
  consChunk 288 0x7fffffffffffffce5289e4bc800000000000005135bb072180000000000001fdd6094dd9 <|
  consChunk 288 0x7ffffffffffffdb51e02871080000000000002e3387b0d5f8000000000000009d8c86851 <|
  consChunk 288 0x7ffffffffffffe440f2228e18000000000000102ac411419800000000000000f1151fbbe <|
  consChunk 288 0x80000000499298adbcc444f580000000183327f76d651cdf800000000000005347e7fdc2 <|
  consChunk 288 0x800000000abc502a90c35814800000000b89ef1086b260c4800000001cf75dabd66fba7c <|
  consChunk 288 0x80000000005d2b269a1ec2af8000000003ee02552ea5881d8000000004b8245d2abede4b <|
  consChunk 288 0x8000000000de7d612f310a92800000000160e0235650f31b8000000001edf2519d90175b <|
  consChunk 288 0x800000000027f3c9b407a2318000000000a154d36bd7e06f80000000001c6d4256780e56 <|
  consChunk 288 0x80000000003b6ea6dd0677ca8000000000136748d709243b8000000000506e9414dd462e <|
  consChunk 288 0x800000000022da39418aa9708000000000127ff9e04ffd7c800000000018395de9eb8b2c <|
  consChunk 288 0x80000000000917419f8d433a800000000021ca5172f8a06a800000000017ad144168ff7a <|
  consChunk 288 0x80000000000003a2921a4b638000000000081e4586e123a780000000001074587089f9c9 <|
  0x8000000000039ed90e802a09800000000003c4307d5f8331800000000000000153dff17b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6986` pass. -/
theorem node6986_first : firstCheck 6986 node6986 = true := by
  cega

/-- The fields `13` to `24` of the node `6986` pass. -/
theorem node6986_second : fieldsCheck 13 12 6986 node6986 = true := by
  cega

/-- The stored value of the node `6987`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6987 : ℕ :=
  consChunk 288 0x80000000000015a0bb4cad5b800000000000182e1cc341077fffffffffffea1f8a131317 <|
  consChunk 288 0x8000000000000622bd5da52a7ffffffffffff2eb6d9360d57ffffffffffff809d78f59d6 <|
  consChunk 288 0x7ffffffffffffa6cc234b48e7ffffffffffffffb7429d4067ffffffffffff8d419f6846b <|
  consChunk 288 0x7ffffffffffffd7495b9cec57ffffffffffffa09777706098000000000000249489b6889 <|
  consChunk 288 0x7ffffffffffffc1039c4bf907fffffffffffff7d12bfe5c180000000000001ef1a6c0a12 <|
  consChunk 288 0x7fffffffffffffd149b211fe8000000000000061a5b2ea6e800000000000020adf40ade7 <|
  consChunk 288 0x7ffffffffffffda06a7cc281800000000000030be116db8f80000000000000030fafd444 <|
  consChunk 288 0x7ffffffffffffe2c54f691a88000000000000104c6c7d1ab80000000000000088c05ac43 <|
  consChunk 288 0x800000004c018c6d575a780280000000193032e79fed0b598000000000000050afe6a1ee <|
  consChunk 288 0x800000000b1fa9eca9c7e818800000000be54bc907ffd93a800000001e015ab6dee08b30 <|
  consChunk 288 0x80000000005fa818f77856cd80000000041136d7d041a89d8000000004df16465cc48f7a <|
  consChunk 288 0x8000000000e74db4d8ef291180000000016c759a1090ebe68000000001ff279c9b785476 <|
  consChunk 288 0x80000000002925d55dacafe68000000000a6828ed93f13d080000000001c8df4298e3411 <|
  consChunk 288 0x80000000003d23d181d9d195800000000013fe8358134bf880000000005404b93dbfa539 <|
  consChunk 288 0x8000000000249ea8ff7287c0800000000012fa98f1bd5320800000000018e55fa98466db <|
  consChunk 288 0x8000000000094c8ab8deb783800000000022a798f25dce758000000000189b73df88f177 <|
  consChunk 288 0x80000000000003c44dd48267800000000008460d7e560d1580000000001137a03bd681b2 <|
  0x800000000003b17b6b20760e800000000003d7ae4430831180000000000000015b06f2cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6987` pass. -/
theorem node6987_first : firstCheck 6987 node6987 = true := by
  cega

/-- The fields `13` to `24` of the node `6987` pass. -/
theorem node6987_second : fieldsCheck 13 12 6987 node6987 = true := by
  cega

/-- The stored value of the node `6988`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6988 : ℕ :=
  consChunk 288 0x80000000000016dcfc8119238000000000001a106bf04c407fffffffffffe9038c9a46b4 <|
  consChunk 288 0x80000000000006a7bfac28067ffffffffffff230dafc33b87ffffffffffff74f6ee12d7a <|
  consChunk 288 0x7ffffffffffffa0b5b53e516800000000000001e17f680a17ffffffffffff8724fc5c924 <|
  consChunk 288 0x7ffffffffffffd745788f9517ffffffffffff9b8c0df4a3880000000000002743cf4326d <|
  consChunk 288 0x7ffffffffffffbd5eb08baac7fffffffffffff6aafa51bd6800000000000020418d7f800 <|
  consChunk 288 0x7fffffffffffffd4af51e90f80000000000000731fada1518000000000000217feaa9637 <|
  consChunk 288 0x7ffffffffffffd8b3887ab3f80000000000003365ced4da67ffffffffffffffbcb7e30fe <|
  consChunk 288 0x7ffffffffffffe139d2aded580000000000001067945a12580000000000000018b0c980b <|
  consChunk 288 0x800000004e8d8a9e5e0a65b0800000001a39edc122fb1e4c800000000000004d9ef1f9e8 <|
  consChunk 288 0x800000000b8793811d0371c4800000000c44cdc4be80d254800000001f17671d15440ba8 <|
  consChunk 288 0x80000000006247bca34c1c33800000000435fc312e832c67800000000507d9561c77e6a9 <|
  consChunk 288 0x8000000000f08a57362d3a6f8000000001788bc8d83552bc8000000002112f0450ff704c <|
  consChunk 288 0x80000000002a65a671401f2c8000000000abe5be32391f5080000000001cab242857c6b1 <|
  consChunk 288 0x80000000003eeae0c37508f38000000000149a1565b2b58c800000000057cc1de83faf52 <|
  consChunk 288 0x8000000000267be8019f58318000000000137a15b6076378800000000019978b099566df <|
  consChunk 288 0x80000000000982128af2efa48000000000238c6360589c5380000000001992104018afd1 <|
  consChunk 288 0x80000000000003e77b79edb18000000000086ddb40f2a8f1800000000012051efe6b9af4 <|
  0x800000000003c49edc0a48cb800000000003ebac9f7e9d208000000000000001626142b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6988` pass. -/
theorem node6988_first : firstCheck 6988 node6988 = true := by
  cega

/-- The fields `13` to `24` of the node `6988` pass. -/
theorem node6988_second : fieldsCheck 13 12 6988 node6988 = true := by
  cega

/-- The stored value of the node `6989`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6989 : ℕ :=
  consChunk 288 0x800000000000182794a297288000000000001c0b4249498b7fffffffffffe7db76c93115 <|
  consChunk 288 0x8000000000000733d62cfe1e7ffffffffffff16e09ed6e117ffffffffffff68b1986e6dd <|
  consChunk 288 0x7ffffffffffff9a50c59b9a9800000000000004319183ea77ffffffffffff80c720614c3 <|
  consChunk 288 0x7ffffffffffffd751747d5477ffffffffffff9647163cbfd80000000000002a12a435c83 <|
  consChunk 288 0x7ffffffffffffb98dd2050c97fffffffffffff57313a47bd8000000000000219a324eae6 <|
  consChunk 288 0x7fffffffffffffd88d422b638000000000000085b210965080000000000002252bf3dbb7 <|
  consChunk 288 0x7ffffffffffffd758c1883578000000000000362bdce99b87ffffffffffffff4051e68d0 <|
  consChunk 288 0x7ffffffffffffdf9e03248b88000000000000107b67e67b67ffffffffffffffa069e234e <|
  consChunk 288 0x80000000513838cac96c02e9800000001b511c731df985d2800000000000004a08ffc31f <|
  consChunk 288 0x800000000bf44be29d86266b800000000ca8aea83882de8880000000203a26cae5f623c0 <|
  consChunk 288 0x8000000000650c68a2ea0b6880000000045c6759777efc2b8000000005328692a68e4be0 <|
  consChunk 288 0x8000000000fa38996680d8938000000001852941757e2fe280000000022413951f7d287c <|
  consChunk 288 0x80000000002bb41504bbd51c8000000000b180efd586e5ba80000000001cc49b4fedb778 <|
  consChunk 288 0x800000000040c4c9201ff8ac8000000000153a240efb1edc80000000005bc7580b0a3b79 <|
  consChunk 288 0x80000000002873363f841431800000000013febb778b2a8980000000001a5021a980204e <|
  consChunk 288 0x800000000009b7c9e6f56df08000000000247909abdeab6a80000000001a911c1735eec5 <|
  consChunk 288 0x800000000000040c2d44e25e80000000000895a7868f9fac800000000012dd584268df99 <|
  0x800000000003d846bb733b12800000000004002e95080f6f800000000000000169f0acbd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6989` pass. -/
theorem node6989_first : firstCheck 6989 node6989 = true := by
  cega

/-- The fields `13` to `24` of the node `6989` pass. -/
theorem node6989_second : fieldsCheck 13 12 6989 node6989 = true := by
  cega

/-- The stored value of the node `6990`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6990 : ℕ :=
  consChunk 288 0x80000000000019810b65af7b8000000000001e1fa3cb8e0a7fffffffffffe6a6ee45b396 <|
  consChunk 288 0x80000000000007c7552946ea7ffffffffffff0a2b1b2b0097ffffffffffff5bc654d9819 <|
  consChunk 288 0x7ffffffffffff9399cb5ee59800000000000006a99ade7677ffffffffffff7a26208d7fb <|
  consChunk 288 0x7ffffffffffffd76eede4edc7ffffffffffff90c654202ed80000000000002d02113d6fe <|
  consChunk 288 0x7ffffffffffffb58f26fd8677fffffffffffff4289371a7d800000000000022fb5c4a432 <|
  consChunk 288 0x7fffffffffffffdcee323fac80000000000000996bdd5ea080000000000002325d8f707c <|
  consChunk 288 0x7ffffffffffffd5f6a41c7ef800000000000039115ac17c17fffffffffffffebb5307e86 <|
  consChunk 288 0x7ffffffffffffddf16c320f080000000000001086ffc194b7ffffffffffffff1f67f2c70 <|
  consChunk 288 0x8000000054035a97534c7816800000001c7692e44826113e8000000000000045e109f2d8 <|
  consChunk 288 0x800000000c6616e477678cf7800000000d112c4cc96a2f8180000000216a49c5a948d7cb <|
  consChunk 288 0x800000000067f8a413e4497c8000000004848efd1b6a919780000000055f38d162c5ecb6 <|
  consChunk 288 0x8000000001045e1a2eec8192800000000192552b5abbe00a800000000237e1220cf51dcb <|
  consChunk 288 0x80000000002d120a594aa61d8000000000b756ef38228e9280000000001cda28c290e559 <|
  consChunk 288 0x800000000042b2961479d60a800000000015ded7215d065c80000000005ff9217dcd6d3f <|
  consChunk 288 0x80000000002a85e215a7e04880000000001488dc14cc2eb480000000001b0f6da1be60fb <|
  consChunk 288 0x800000000009eda1e71ffe8f8000000000256dee372e0eac80000000001b98ca024e6baa <|
  consChunk 288 0x8000000000000432766a74da800000000008bd6c00bf93cc800000000013c0d63ba5b692 <|
  0x800000000003ec7657bbb0cb800000000004153718ca5b93800000000000000171b70ef3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6990` pass. -/
theorem node6990_first : firstCheck 6990 node6990 = true := by
  cega

/-- The fields `13` to `24` of the node `6990` pass. -/
theorem node6990_second : fieldsCheck 13 12 6990 node6990 = true := by
  cega

/-- The stored value of the node `6991`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6991 : ℕ :=
  consChunk 288 0x8000000000001ae9e81b6d7c800000000000204e96770d9d7fffffffffffe5659dd3d170 <|
  consChunk 288 0x800000000000086292d7524e7fffffffffffefce8ae5ed5c7ffffffffffff4e2de03dcc1 <|
  consChunk 288 0x7ffffffffffff8c8d2b4f14b8000000000000094bd4b4dc87ffffffffffff73402ca1ddb <|
  consChunk 288 0x7ffffffffffffd79fa3a791b7ffffffffffff8b0788bfc8c80000000000003013119de64 <|
  consChunk 288 0x7ffffffffffffb160cf1ad107fffffffffffff2ca8d8742880000000000002464b98da02 <|
  consChunk 288 0x7fffffffffffffe1dddbe57880000000000000ae5c93aaee800000000000023f88a79cc1 <|
  consChunk 288 0x7ffffffffffffd48d94762cb80000000000003c1765d9a7d7fffffffffffffe2d407bb40 <|
  consChunk 288 0x7ffffffffffffdc339f3ce3c800000000000010895e10cd97fffffffffffffe95213f572 <|
  consChunk 288 0x8000000056f0d608c3e58cbf800000001dab3725b10f9eb680000000000000411909f8bf <|
  consChunk 288 0x800000000cdd3e2fb1295959800000000d7e89ab28f5657d8000000022a88e4b5ee23b2a <|
  consChunk 288 0x80000000006b0f2ea336a4af8000000004ae8bf4618f464980000000058e0d243f21cfc2 <|
  consChunk 288 0x80000000010f00d556e8edb28000000001a0177abca7d03680000000024ca4764d70259e <|
  consChunk 288 0x80000000002e80823b93c7098000000000bd6addfca5228680000000001ceba8379df6aa <|
  consChunk 288 0x800000000044b5715edf7d44800000000016885931513c05800000000064645def0800d2 <|
  consChunk 288 0x80000000002cb54a95b8288280000000001518d08fbbec6880000000001bd5c72aa1dcac <|
  consChunk 288 0x80000000000a238c39fa02e98000000000266b8089b6357a80000000001ca94c61898773 <|
  consChunk 288 0x800000000000045a6b272d09800000000008e5232f27a2c2800000000014b02acfcbb7b6 <|
  0x80000000000401310dca3fa08000000000042ac925c4f09b800000000000000179b65ab3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6991` pass. -/
theorem node6991_first : firstCheck 6991 node6991 = true := by
  cega

/-- The fields `13` to `24` of the node `6991` pass. -/
theorem node6991_second : fieldsCheck 13 12 6991 node6991 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
