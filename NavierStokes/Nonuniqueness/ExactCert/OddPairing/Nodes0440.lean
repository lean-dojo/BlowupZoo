/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0428
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3520` to `3527` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3520` to `3527`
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

* `node3520` to `node3527`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3520_first`, `_second` to `node3527_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3520`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3520 : ℕ :=
  consChunk 288 0x80000000000007df6f7826b18000000000000a2312ae27e27ffffffffffff57af792d171 <|
  consChunk 288 0x800000000000030d73ad38857ffffffffffffc6c130b8bbb7ffffffffffffae736f0bf00 <|
  consChunk 288 0x7ffffffffffffdd67b6fc1b680000000000000ecbd6d656f7ffffffffffffd65ba05c7c6 <|
  consChunk 288 0x800000000000007b34f4b2c07fffffffffffff0617e5932180000000000001720472e807 <|
  consChunk 288 0x7fffffffffffff2b7dad497b7fffffffffffff5d6c0de54980000000000000d88ad940b7 <|
  consChunk 288 0x7fffffffffffffab8651d80980000000000000b21b4284587ffffffffffffffb918bd55a <|
  consChunk 288 0x7fffffffffffffd00ba384ca8000000000000065c0c245d97fffffffffffff8e00eaab12 <|
  consChunk 288 0x7fffffffffffffa62f2b59227fffffffffffffe46b6440697fffffffffffff93f3af988d <|
  consChunk 288 0x80000005cca083b9446106e8800000063f4b84da45cce1047ffffffffffffffed1145522 <|
  consChunk 288 0x80000000dbcbe674d224385980000001abadab0cbf53e72d80000003ac8af243dab0fdfb <|
  consChunk 288 0x800000000b5aa3c0672608308000000064f1e0f5ed89da988000000093f23809ea9bbe4c <|
  consChunk 288 0x80000000108c2440e71b9812800000002358352037136e2980000000460945038d18eac1 <|
  consChunk 288 0x8000000007321b46e8d30da5800000000abce9d8aa66c2748000000004bf0007810dc697 <|
  consChunk 288 0x8000000006c7b5dad3e62da780000000003ba8d63827c4b1800000000a614ec055faf749 <|
  consChunk 288 0x8000000002b13a16e12ac02c80000000027a6422f62cdb328000000001cb547beaae4fc2 <|
  consChunk 288 0x80000000004fb44cbaf6e20380000000037eb5da596b6f278000000000746d837a820c63 <|
  consChunk 288 0x80000000000000017365433e800000000019d4a3186b4f74800000000262ac19c21a675a <|
  0x80000000000cda9566554edd80000000000cdee17070d8bc8000000000000000081f0d66

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3520` pass. -/
theorem node3520_first : firstCheck 3520 node3520 = true := by
  cega

/-- The fields `13` to `24` of the node `3520` pass. -/
theorem node3520_second : fieldsCheck 13 12 3520 node3520 = true := by
  cega

/-- The stored value of the node `3521`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3521 : ℕ :=
  consChunk 288 0x80000000000007d903382a048000000000000a16d68bcb0e7ffffffffffff588876f06b0 <|
  consChunk 288 0x800000000000030a8863ede27ffffffffffffc6d29eebff77ffffffffffffae8d488e5a0 <|
  consChunk 288 0x7ffffffffffffdd799210b1280000000000000eba36d42737ffffffffffffd68c13a5d65 <|
  consChunk 288 0x800000000000007ac592f6fa7fffffffffffff0675cceb1d800000000000017264e05ef3 <|
  consChunk 288 0x7fffffffffffff2ca8369c917fffffffffffff5da343040e80000000000000d6db4d0537 <|
  consChunk 288 0x7fffffffffffffaafa9c38a980000000000000b1c80e613e7ffffffffffffffbea29de56 <|
  consChunk 288 0x7fffffffffffffd0791f974b8000000000000066653100837fffffffffffff8ea4736778 <|
  consChunk 288 0x7fffffffffffffa6f8f0ba477fffffffffffffe3d67268d67fffffffffffff9449ced1ad <|
  consChunk 288 0x80000005cf9e30314fa02aa38000000641588d6334945e4c7fffffffffffffffa72fd6d6 <|
  consChunk 288 0x80000000dce58e727019ad3680000001adf3f7a6df344bab80000003b010a60b2c3332cf <|
  consChunk 288 0x800000000b6250fe5ec36b7d80000000651ff2d6ee0cc63680000000945273580d1c3e8b <|
  consChunk 288 0x8000000010a0a658e1865b1380000000239a889cee10163780000000465f542e7b02f579 <|
  consChunk 288 0x80000000073acfb5e912effd800000000ab8014c520183978000000004c1bce2e35164f3 <|
  consChunk 288 0x8000000006d387d1d251c72980000000003c816e8cc1d63d800000000a63e2442b864dfa <|
  consChunk 288 0x8000000002b95b5288d057fa80000000027ad49ba29078758000000001d11b13887d4a8e <|
  consChunk 288 0x800000000050d4ef5ba0fd8280000000037e26ed4efa7d7c800000000073c36c72c3642e <|
  consChunk 288 0x80000000000000016ca4628280000000001a8b7762c9f29580000000026246f9699009b2 <|
  0x80000000000cdaad682d285880000000000cdeed0306dbe78000000000000000080bc212

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3521` pass. -/
theorem node3521_first : firstCheck 3521 node3521 = true := by
  cega

/-- The fields `13` to `24` of the node `3521` pass. -/
theorem node3521_second : fieldsCheck 13 12 3521 node3521 = true := by
  cega

/-- The stored value of the node `3522`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3522 : ℕ :=
  consChunk 288 0x80000000000007d2812168508000000000000a0a8e7844347ffffffffffff59623484984 <|
  consChunk 288 0x80000000000003079d00a80b7ffffffffffffc6e4b00d0847ffffffffffffaea882490fe <|
  consChunk 288 0x7ffffffffffffdd8c5f5908e80000000000000ea86dff1ee7ffffffffffffd6bcdc81711 <|
  consChunk 288 0x800000000000007a5aa944b97fffffffffffff06cfd0abaa8000000000000172bc751532 <|
  consChunk 288 0x7fffffffffffff2dd8eb76b37fffffffffffff5ddcc63dc980000000000000d5306ddae2 <|
  consChunk 288 0x7fffffffffffffaa7985234e80000000000000b16dc869b57ffffffffffffffc479f7f1a <|
  consChunk 288 0x7fffffffffffffd0ed83fb638000000000000067087036e57fffffffffffff8f486a929f <|
  consChunk 288 0x7fffffffffffffa7c162cc0b7fffffffffffffe34ae331cc7fffffffffffff94995ab0ff <|
  consChunk 288 0x80000005d293c86bad8cf22780000006435d1a546d17d06480000000000000007d9cfadf <|
  consChunk 288 0x80000000de0027a93883745680000001b03a446fb864700d80000003b391e99066ba4f4d <|
  consChunk 288 0x800000000b69d3f21e4c484e80000000654cf70d023f5a8d8000000094b2e807816f5669 <|
  consChunk 288 0x8000000010b5a17f10367e968000000023dd2eb23f0a19de8000000046b46b3cb669ca66 <|
  consChunk 288 0x800000000743839b2df8e1ac800000000ab3296df7b893b08000000004c49daaec6c261c <|
  consChunk 288 0x8000000006df2f987e11d7c480000000003d5a2a07e1cec1800000000a660a6032cfbafa <|
  consChunk 288 0x8000000002c1aee41c292a4f80000000027b46314f93464e8000000001d6d13bd1461b0c <|
  consChunk 288 0x800000000051ecc508cd994180000000037dcbc74b417f5380000000007305ea80ec15ba <|
  consChunk 288 0x80000000000000016603618680000000001b4c20bf94a682800000000261c7a0882d70e1 <|
  0x80000000000cdabbfeb7f31980000000000cdeef4511e66c800000000000000007f89713

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3522` pass. -/
theorem node3522_first : firstCheck 3522 node3522 = true := by
  cega

/-- The fields `13` to `24` of the node `3522` pass. -/
theorem node3522_second : fieldsCheck 13 12 3522 node3522 = true := by
  cega

/-- The stored value of the node `3523`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3523 : ℕ :=
  consChunk 288 0x80000000000007cbea070c3880000000000009fe3b3023957ffffffffffff5a3ca5a0276 <|
  consChunk 288 0x8000000000000304b1f4c0137ffffffffffffc6f75cb63657ffffffffffffaec51127488 <|
  consChunk 288 0x7ffffffffffffdda015c4ea880000000000000e967fefa487ffffffffffffd6edf10f1ac <|
  consChunk 288 0x8000000000000079f44e5dff7fffffffffffff0725ef542880000000000001730b57408a <|
  consChunk 288 0x7fffffffffffff2f0f3ab6077fffffffffffff5e189b06b480000000000000d38aa23e0c <|
  consChunk 288 0x7fffffffffffffaa02f9673380000000000000b10ca5b5417ffffffffffffffca9ad3abd <|
  consChunk 288 0x7fffffffffffffd16894153d8000000000000067aa2b3bbf7fffffffffffff8fecbd3ec6 <|
  consChunk 288 0x7fffffffffffffa888155a797fffffffffffffe2c8dca4607fffffffffffff94e26858a2 <|
  consChunk 288 0x80000005d5816503d8b8852c8000000645594a1706dff55d800000000000000153d8f25e <|
  consChunk 288 0x80000000df1bbaef8b83677580000001b28096d588be68c680000003b70ec764e1466df6 <|
  consChunk 288 0x800000000b712d522035b023800000006578f64e15015807800000009513a15e879ef5a2 <|
  consChunk 288 0x8000000010cb178145c76bc380000000242025ba44575502800000004708886ce448612e <|
  consChunk 288 0x80000000074c3686c5470c38800000000aae66ebfc0134588000000004c7a382a6225ff2 <|
  consChunk 288 0x8000000006eaabd1799251af80000000003e332eff355016800000000a67ca1ff9069ab5 <|
  consChunk 288 0x8000000002ca33ddd4f137ab80000000027bb90b2fdcd9518000000001dc74b8058cd4cc <|
  consChunk 288 0x800000000052fa762792768e80000000037da59b40e9b1788000000000723564851a05ed <|
  consChunk 288 0x80000000000000015f81aef080000000001c16e49eb265b18000000002613076f8f93bf1 <|
  0x80000000000cdac145a77b3d80000000000cdee852071d27800000000000000007e58c39

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3523` pass. -/
theorem node3523_first : firstCheck 3523 node3523 = true := by
  cega

/-- The fields `13` to `24` of the node `3523` pass. -/
theorem node3523_second : fieldsCheck 13 12 3523 node3523 = true := by
  cega

/-- The stored value of the node `3524`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3524 : ℕ :=
  consChunk 288 0x80000000000007c53ec965be80000000000009f1dd7f3c567ffffffffffff5b17bd1f1dc <|
  consChunk 288 0x8000000000000301c7b8b8047ffffffffffffc70a9cebbba7ffffffffffffaee2e965967 <|
  consChunk 288 0x7ffffffffffffddb4abe9cb480000000000000e84705aa087ffffffffffffd71f472005c <|
  consChunk 288 0x8000000000000079929910197fffffffffffff077824fbc4800000000000017351b2c959 <|
  consChunk 288 0x7fffffffffffff304a91ecd87fffffffffffff5e56c3335f80000000000000d1ea4fa078 <|
  consChunk 288 0x7fffffffffffffa996e0fbd180000000000000b0a4df68a97ffffffffffffffd101342cb <|
  consChunk 288 0x7fffffffffffffd1ea11592c80000000000000684a1186e37fffffffffffff9091572679 <|
  consChunk 288 0x7fffffffffffffa94c9e3d847fffffffffffffe2507f0ec17fffffffffffff95250eefe8 <|
  consChunk 288 0x80000005d866fe11c39004b480000006474d1a109aad7b4180000000000000022963cb0b <|
  consChunk 288 0x80000000e03849267dfd768580000001b4c6e7aafb38af1780000003ba8732caf8b787e0 <|
  consChunk 288 0x800000000b785d3c78026fd98000000065a3f4625dcacb9f800000009574a4243642601d <|
  consChunk 288 0x8000000010e108e0038a78c18000000024636994c7c198a680000000475ba61c57c2964c <|
  consChunk 288 0x800000000754e80d5e8bbda8800000000aa9bd7e18190a748000000004cacf286f7be2fc <|
  consChunk 288 0x8000000006f5fadbc856af3d80000000003f0ca15e0d8744800000000a6923f38ba44cca <|
  consChunk 288 0x8000000002d2e8ee57f5a1c780000000027c2d5525fd4efc8000000001e203042c1c782b <|
  consChunk 288 0x800000000053fcba45e6273c80000000037db5607ef9b7688000000000715266f2f5900e <|
  consChunk 288 0x8000000000000001591ebc2580000000001cebf78e7ecc5580000000026083d9119ce2d7 <|
  0x80000000000cdabd4bc8810080000000000cded83877387e800000000000000007d2a155

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3524` pass. -/
theorem node3524_first : firstCheck 3524 node3524 = true := by
  cega

/-- The fields `13` to `24` of the node `3524` pass. -/
theorem node3524_second : fieldsCheck 13 12 3524 node3524 = true := by
  cega

/-- The stored value of the node `3525`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3525 : ℕ :=
  consChunk 288 0x80000000000007be802d3efd80000000000009e5761607a37ffffffffffff5bf36f87b6c <|
  consChunk 288 0x80000000000002fedeaf5b6d7ffffffffffffc71e6a15d517ffffffffffffaf0200c7915 <|
  consChunk 288 0x7ffffffffffffddca19691b980000000000000e72428634c7ffffffffffffd750d5c2625 <|
  consChunk 288 0x80000000000000793596f2cc7fffffffffffff07c67a4deb80000000000001738fa611fc <|
  consChunk 288 0x7fffffffffffff318a687c197fffffffffffff5e9740386e80000000000000d04fcdbabc <|
  consChunk 288 0x7fffffffffffffa93526639f80000000000000b036ab84f57ffffffffffffffd7a9512e8 <|
  consChunk 288 0x7fffffffffffffd271b8ab718000000000000068e7cf41137fffffffffffff9136243f3d <|
  consChunk 288 0x7fffffffffffffaa0e9910107fffffffffffffe1e1e20cc27fffffffffffff95616cca46 <|
  consChunk 288 0x80000005db446b95d5c62c5b80000006493867648c5f1fad8000000000000002fdc32526 <|
  consChunk 288 0x80000000e155cae3981b7c4f80000001b70d22b4e4be490080000003bdfb078d5e49089a <|
  consChunk 288 0x800000000b7f63339c839bca8000000065cdf00c00b276748000000095d5ee722b0e44f6 <|
  consChunk 288 0x8000000010f774c387bcb7968000000024a6f38d501594c18000000047adbaafec10f288 <|
  consChunk 288 0x80000000075d97c84a836a1c800000000aa52fe2f845ce9e8000000004ce20f1f20e8e81 <|
  consChunk 288 0x8000000007011ad0575823e480000000003fe6a52115ff9f800000000a6a19aa30ec2cba <|
  consChunk 288 0x8000000002dbcc5b60785c2080000000027ca33fadaab8a88000000001e77953e336e1a4 <|
  consChunk 288 0x800000000054f25b0f7bf32180000000037dfbd22f3d5e008000000000705da24aac0c70 <|
  consChunk 288 0x800000000000000152d9fd3380000000001dcb7d8187189c80000000025fc41514bc58b3 <|
  0x80000000000cdaaffefb632880000000000cdebee6073333800000000000000007bfd636

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3525` pass. -/
theorem node3525_first : firstCheck 3525 node3525 = true := by
  cega

/-- The fields `13` to `24` of the node `3525` pass. -/
theorem node3525_second : fieldsCheck 13 12 3525 node3525 = true := by
  cega

/-- The stored value of the node `3526`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3526 : ℕ :=
  consChunk 288 0x80000000000007b7aeb95e4a80000000000009d9056552b77ffffffffffff5ccfb52e77b <|
  consChunk 288 0x80000000000002fbf70da7f27ffffffffffffc732c0a9a057ffffffffffffaf2250755a4 <|
  consChunk 288 0x7ffffffffffffdde05817cfb80000000000000e5ff8d69707ffffffffffffd78296896f0 <|
  consChunk 288 0x8000000000000078dd44e84e7fffffffffffff081110c6668000000000000173c5323792 <|
  consChunk 288 0x7fffffffffffff32ce48a9d47fffffffffffff5eda1471ed80000000000000cebb5c3f6e <|
  consChunk 288 0x7fffffffffffffa8ddbc8fc780000000000000afc236da4e7ffffffffffffffde8fc2867 <|
  consChunk 288 0x7fffffffffffffd2ff40851d80000000000000698307307d7fffffffffffff91db124d7c <|
  consChunk 288 0x7fffffffffffffaacdaa7a847fffffffffffffe17d12596f7fffffffffffff9597abc739 <|
  consChunk 288 0x80000005de196d100a7a58ff800000064b1af6e605b68c738000000000000003d0844484 <|
  consChunk 288 0x80000000e27431ef0acf2ef580000001b953291ce5e7307980000003c16a0f1486300a45 <|
  consChunk 288 0x800000000b863e3ef67c2eb38000000065f6e4127b8f87b68000000096377900898f2d16 <|
  consChunk 288 0x80000000110e5939807dfad18000000024eabaccc3f9c7dd8000000047feb96605966c5e <|
  consChunk 288 0x8000000007664553dbfc1e38800000000aa0c011b238be708000000004d198de15107ed3 <|
  consChunk 288 0x80000000070c099352e559d2800000000040c1620d9d0feb800000000a6aac99887a2efb <|
  consChunk 288 0x8000000002e4dc0c8eea191380000000027d1afeed78d5be8000000001ecd4a156df20be <|
  consChunk 288 0x800000000055da33aab172d280000000037e79779d7567c580000000006f57e500f3b561 <|
  consChunk 288 0x80000000000000014cb2e8c780000000001eb589b28faaf780000000025ef36c2f39c9e3 <|
  0x80000000000cda99226c938680000000000cde9c1da8bca6800000000000000007ad2aae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3526` pass. -/
theorem node3526_first : firstCheck 3526 node3526 = true := by
  cega

/-- The fields `13` to `24` of the node `3526` pass. -/
theorem node3526_second : fieldsCheck 13 12 3526 node3526 = true := by
  cega

/-- The stored value of the node `3527`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3527 : ℕ :=
  consChunk 288 0x80000000000007b0caa1a1e580000000000009cc8b8808be7ffffffffffff5dac8b83a8a <|
  consChunk 288 0x80000000000002f910ccab407ffffffffffffc747a1254047ffffffffffffaf43d61a474 <|
  consChunk 288 0x7ffffffffffffddf764a7e1f80000000000000e4d948bbb77ffffffffffffd7b4864b996 <|
  consChunk 288 0x8000000000000078898afc0e7fffffffffffff0858298a128000000000000173f2322c00 <|
  consChunk 288 0x7fffffffffffff3415d4c7347fffffffffffff5f1f4429df80000000000000cd2d1d2544 <|
  consChunk 288 0x7fffffffffffffa890a206d980000000000000af47a167407ffffffffffffffe5b1946b3 <|
  consChunk 288 0x7fffffffffffffd392584b0a800000000000006a1b4f5b987fffffffffffff928012217e <|
  consChunk 288 0x7fffffffffffffab8982630a7fffffffffffffe12210e4457fffffffffffff95c803eef0 <|
  consChunk 288 0x80000005e0e5b6a4699b3981800000064cf482881d7b55f58000000000000004a13d17f2 <|
  consChunk 288 0x80000000e3936c47d50de6f680000001bb98d6484c2990e080000003c4d409a91e0e49d3 <|
  consChunk 288 0x800000000b8ced284b5b8d9980000000661ec938e28a37c980000000969939a62d7006fb <|
  consChunk 288 0x800000001125b3aebaf2d35f80000000252eb53ffc41701d80000000484e93e658d6caac <|
  consChunk 288 0x80000000076ef04c83cf54e9800000000a9c6f941f20e7438000000004d536b937c02662 <|
  consChunk 288 0x800000000716c4f5e77a0e9c8000000000419d07b75bbf61800000000a6adde84c4b156b <|
  consChunk 288 0x8000000002ee15a44041689f80000000027d94c9241451738000000001f211c9d5f21e99 <|
  consChunk 288 0x800000000056b32cf521ed3880000000037f2eb39683d91880000000006e421214dce2dc <|
  consChunk 288 0x800000000000000146a8f81380000000001faa1dd47e888080000000025e14165ae4a08d <|
  0x80000000000cda786a752d5f80000000000cde6f937ad63f8000000000000000079a9e8e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3527` pass. -/
theorem node3527_first : firstCheck 3527 node3527 = true := by
  cega

/-- The fields `13` to `24` of the node `3527` pass. -/
theorem node3527_second : fieldsCheck 13 12 3527 node3527 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
