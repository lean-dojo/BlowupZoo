/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0019
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `248` to `255` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `248` to `255`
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

* `node0248` to `node0255`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0248_first`, `_second` to `node0255_first`, `_second`: the two tests of a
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

/-- The stored value of the node `248`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0248 : ℕ :=
  consChunk 288 0x800000000000001d466406c8800000000000003a3dc19c297fffffffffffffbb90f1999c <|
  consChunk 288 0x7fffffffffffffed7c51cc2c800000000000000bfbb7c3e27ffffffffffffffbfbb7d1ec <|
  consChunk 288 0x800000000000000879631e167ffffffffffffffa72532f63800000000000000ffc08feb2 <|
  consChunk 288 0x8000000000000006148fd5567ffffffffffffff9a4d7310280000000000000009a1c5549 <|
  consChunk 288 0x7ffffffffffffff63f804a847ffffffffffffffbe5e15c7d800000000000000939ab5fa8 <|
  consChunk 288 0x7ffffffffffffffceaed191280000000000000050736be7180000000000000006ffd4f70 <|
  consChunk 288 0x8000000000000000eec9ff7d7ffffffffffffffe4e96c24a8000000000000000363efb5a <|
  consChunk 288 0x8000000000000007c48d9f4d7ffffffffffffffe4d08c9158000000000000007459d5666 <|
  consChunk 288 0x80000000028cbf5b7f9b676580000000039b5043c536875880000000000000025f0037e7 <|
  consChunk 288 0x8000000000498500b667f083800000000012789db80d742080000000009eaee022662ad5 <|
  consChunk 288 0x800000000009317ed597cca08000000000453ed775c1822680000000007219303f4bf567 <|
  consChunk 288 0x800000000015e5e72e4c33db800000000009762a38c4e082800000000011868fe3853cb2 <|
  consChunk 288 0x80000000001ecf20a801255180000000001b637c624996aa800000000016c00122eefa2a <|
  consChunk 288 0x80000000000cc020f566c7e7800000000009c42e75c1e2ae80000000001ef1a9cabdbca3 <|
  consChunk 288 0x80000000000550a692303ebb80000000001471b44527754d80000000000678283e717135 <|
  consChunk 288 0x80000000000b75fcbb1466a8800000000012cfaa18d0e636800000000007b6f54ede5db1 <|
  consChunk 288 0x80000000000000001fe767b3800000000007d93bf36506d4800000000015bed09cf63da7 <|
  0x800000000000587c366f5296800000000000590daf9cc666800000000000000001f5b1db

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `248` pass. -/
theorem node0248_first : firstCheck 248 node0248 = true := by
  cega

/-- The fields `13` to `24` of the node `248` pass. -/
theorem node0248_second : fieldsCheck 13 12 248 node0248 = true := by
  cega

/-- The stored value of the node `249`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0249 : ℕ :=
  consChunk 288 0x800000000000001cf0d071e2800000000000003a08dd4ef27fffffffffffffbba9174356 <|
  consChunk 288 0x7fffffffffffffed6d1e914a800000000000000c395112a27ffffffffffffffc525427a9 <|
  consChunk 288 0x80000000000000082dd7757c7ffffffffffffffa86604f20800000000000000fd938db4b <|
  consChunk 288 0x800000000000000626097bdb7ffffffffffffff970b831b38000000000000000ea0283fb <|
  consChunk 288 0x7ffffffffffffff66693fe4c7ffffffffffffffbdeda6f8480000000000000093ef5e675 <|
  consChunk 288 0x7ffffffffffffffd22e8d5f18000000000000004ce2e4c01800000000000000076cd0deb <|
  consChunk 288 0x8000000000000000d7632de77ffffffffffffffe030ab3e6800000000000000055970c8d <|
  consChunk 288 0x8000000000000007b4b87ad57ffffffffffffffe3aa5a0d080000000000000076f1b137b <|
  consChunk 288 0x80000000028bb2b0d7f7d1ff80000000039e2f7ce28a8290800000000000000260a4267c <|
  consChunk 288 0x80000000004b6481cb8b3e9380000000001282422b7b3d2f80000000009bc445033b1844 <|
  consChunk 288 0x800000000008f6203b2ed55480000000004416c063dc7c2a800000000072c54cec986ad0 <|
  consChunk 288 0x800000000016cdb8d75998f880000000000a173a04c2412c80000000001078d6d43e8cab <|
  consChunk 288 0x80000000001ea4a86136dbe980000000001b58a1a0149c5680000000001712bea8da7f00 <|
  consChunk 288 0x80000000000c1a5afb6d28ef80000000000a195186e60a9b80000000001dface0f0d862e <|
  consChunk 288 0x8000000000060116c6117ce38000000000145ac8a30b01ca80000000000641aaa6ce630c <|
  consChunk 288 0x80000000000b6ef232a2714d800000000013a1c2e49dec8a800000000007a653e5cabb38 <|
  consChunk 288 0x80000000000000001ff9932a800000000007bc98f24845428000000000158b2e74c3dc17 <|
  0x80000000000058c713deb2e18000000000005957acea152c800000000000000001f68776

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `249` pass. -/
theorem node0249_first : firstCheck 249 node0249 = true := by
  cega

/-- The fields `13` to `24` of the node `249` pass. -/
theorem node0249_second : fieldsCheck 13 12 249 node0249 = true := by
  cega

/-- The stored value of the node `250`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0250 : ℕ :=
  consChunk 288 0x800000000000001c9bb7964f8000000000000039d3a1dbaf7fffffffffffffbbc1e091e7 <|
  consChunk 288 0x7fffffffffffffed60787d59800000000000000c74c5c9e17ffffffffffffffca7928bed <|
  consChunk 288 0x8000000000000007e12874757ffffffffffffffa9b231a74800000000000000fb43ca6db <|
  consChunk 288 0x8000000000000006363b75437ffffffffffffff93e0b4b068000000000000001398e193a <|
  consChunk 288 0x7ffffffffffffff68f7fe35b7ffffffffffffffbd82414498000000000000009421c1d6a <|
  consChunk 288 0x7ffffffffffffffd5b2d193d8000000000000004948b348180000000000000007e1b60c9 <|
  consChunk 288 0x8000000000000000c0a99c577ffffffffffffffdb8e1472d8000000000000000747e3b23 <|
  consChunk 288 0x8000000000000007a19bef397ffffffffffffffe29dd69b18000000000000007958357ad <|
  consChunk 288 0x80000000028aa564daf3e8658000000003a113fb6270483280000000000000026093bf71 <|
  consChunk 288 0x80000000004d41b2d5f39e9e8000000000129630b9f1b655800000000098df21e229fd66 <|
  consChunk 288 0x800000000008b9c58b2f40f0800000000042e358a82046118000000000735f1c45bfff19 <|
  consChunk 288 0x800000000017b560836cc49280000000000ac79c8f6db91a80000000000f75d805cd93d2 <|
  consChunk 288 0x80000000001e79c970129f0080000000001b42974b717b0d800000000017601743e19431 <|
  consChunk 288 0x80000000000b782d184c29b080000000000a72319629206e80000000001cfcffbfa2cc3a <|
  consChunk 288 0x800000000006be4a415f5c0f8000000000144306d7308a768000000000061553911ff35e <|
  consChunk 288 0x80000000000b633610dc35578000000000146d03a67c282d80000000000794aef904891b <|
  consChunk 288 0x8000000000000000200b8c4c8000000000079e16599bd16b800000000015483c43a5702b <|
  0x800000000000591304ecbac480000000000059a2b9263525800000000000000001f75758

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `250` pass. -/
theorem node0250_first : firstCheck 250 node0250 = true := by
  cega

/-- The fields `13` to `24` of the node `250` pass. -/
theorem node0250_second : fieldsCheck 13 12 250 node0250 = true := by
  cega

/-- The stored value of the node `251`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0251 : ℕ :=
  consChunk 288 0x800000000000001c471f3bc080000000000000399e119b9e7fffffffffffffbbdb4de6cf <|
  consChunk 288 0x7fffffffffffffed565cd581800000000000000cae122bbb7ffffffffffffffcfb6c81e1 <|
  consChunk 288 0x80000000000000079368ee977ffffffffffffffab0966ec5800000000000000f8d1f3808 <|
  consChunk 288 0x8000000000000006452105237ffffffffffffff90cdd3288800000000000000188ab1bc4 <|
  consChunk 288 0x7ffffffffffffff6ba35d60e7ffffffffffffffbd1bd47f68000000000000009431f3559 <|
  consChunk 288 0x7ffffffffffffffd93a4349480000000000000045a602113800000000000000085e22c21 <|
  consChunk 288 0x8000000000000000aaa5c5887ffffffffffffffd70361c0f800000000000000092ee4a67 <|
  consChunk 288 0x80000000000000078b4500d07ffffffffffffffe1ab2e6038000000000000007b8c9c284 <|
  consChunk 288 0x80000000028994f2d7d522348000000003a3fad26769c61080000000000000025ed78818 <|
  consChunk 288 0x80000000004f1d128f354a92800000000012b48fbdb14336800000000095fe8aaa3cad0b <|
  consChunk 288 0x8000000000087c9d5c58059c800000000041a5ce7318cc66800000000073e77e08036c22 <|
  consChunk 288 0x8000000000189be0f91e1bdc80000000000b86c65d43fbc980000000000e7e658a6c698a <|
  consChunk 288 0x80000000001e4e931aeafd9280000000001b21245584dd1e800000000017a79de1f11e28 <|
  consChunk 288 0x80000000000ad9f90ac4adfb80000000000acee0012c1c5580000000001bf8d2cbb32741 <|
  consChunk 288 0x8000000000078752c8f113bf8000000000142a71f6d9f26f800000000005f34b65834d90 <|
  consChunk 288 0x80000000000b52db47f2991b8000000000153047e3c0076b80000000000781f64f2d8ac7 <|
  consChunk 288 0x8000000000000000201d54a18000000000077e0f790122ed800000000014f66d6f8556f5 <|
  0x800000000000595fa8e7b4d680000000000059ee7399b426800000000000000001fa0a03

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `251` pass. -/
theorem node0251_first : firstCheck 251 node0251 = true := by
  cega

/-- The fields `13` to `24` of the node `251` pass. -/
theorem node0251_second : fieldsCheck 13 12 251 node0251 = true := by
  cega

/-- The stored value of the node `252`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0252 : ℕ :=
  consChunk 288 0x800000000000001bf2d3ac81800000000000003967f221c37fffffffffffffbbf59a4643 <|
  consChunk 288 0x7fffffffffffffed4ea220b9800000000000000ce55da9bc7ffffffffffffffd4e0c89ef <|
  consChunk 288 0x800000000000000744c85db57ffffffffffffffac6a9e3fa800000000000000f640be01c <|
  consChunk 288 0x800000000000000652aa9c9c7ffffffffffffff8dd4ca0cb8000000000000001d72de0ad <|
  consChunk 288 0x7ffffffffffffff6e6b488c37ffffffffffffffbcba81dd3800000000000000941f1d490 <|
  consChunk 288 0x7ffffffffffffffdcc40957580000000000000041fb631f280000000000000008e1e1fcc <|
  consChunk 288 0x8000000000000000955d8ecc7ffffffffffffffd291ab29b8000000000000000b0e4bd01 <|
  consChunk 288 0x800000000000000771c804a27ffffffffffffffe0d253fcd8000000000000007d8eb2d18 <|
  consChunk 288 0x8000000002887d798749b2038000000003a6df60d52220df80000000000000025b7b281e <|
  consChunk 288 0x800000000050f806cd179c5d800000000012de151c02b2a48000000000932150ab3a0e4d <|
  consChunk 288 0x8000000000083ee4d62f64db8000000000405fc01bdd6540800000000074602d98d758c9 <|
  consChunk 288 0x8000000000197ff7a51b03f080000000000c53da42c7ebc980000000000d934f01413299 <|
  consChunk 288 0x80000000001e2312a243e19e80000000001af3eb9ebd1cdd800000000017e8bd2dbda277 <|
  consChunk 288 0x80000000000a40137a1906ca80000000000b2f74abc1878c80000000001aeeb9de3c6fe2 <|
  consChunk 288 0x8000000000085b481ae70207800000000014110f7308b6cc800000000005dbb1ac5919d0 <|
  consChunk 288 0x80000000000b3e0d5e81c624800000000015ea84c2b2f0ba8000000000076e25560301d2 <|
  consChunk 288 0x8000000000000000202eedb98000000000075cec908e52328000000000149653885746db <|
  0x80000000000059ac7b21df648000000000005a3a5790f89d800000000000000001fd80a5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `252` pass. -/
theorem node0252_first : firstCheck 252 node0252 = true := by
  cega

/-- The fields `13` to `24` of the node `252` pass. -/
theorem node0252_second : fieldsCheck 13 12 252 node0252 = true := by
  cega

/-- The stored value of the node `253`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0253 : ℕ :=
  consChunk 288 0x800000000000001b9e740666800000000000003930d908ff7fffffffffffffbc112f0b88 <|
  consChunk 288 0x7fffffffffffffed4900f23e800000000000000d1af149017ffffffffffffffd9fc37180 <|
  consChunk 288 0x8000000000000006f58c04567ffffffffffffffadd4473ab800000000000000f3946df54 <|
  consChunk 288 0x80000000000000065ec0bc637ffffffffffffff8af85ab9c800000000000000224d8f34d <|
  consChunk 288 0x7ffffffffffffff71504291b7ffffffffffffffbc5e969d380000000000000093e7bfc77 <|
  consChunk 288 0x7ffffffffffffffe04fa86ab8000000000000003e48f20b7800000000000000096cd9897 <|
  consChunk 288 0x800000000000000080d52cbc7ffffffffffffffce398b46e8000000000000000ce626763 <|
  consChunk 288 0x8000000000000007553f88f47ffffffffffffffe0131044f8000000000000007f5ec0f6f <|
  consChunk 288 0x8000000002875a98b3c4c8dc8000000003a9bc540420ed3f8000000000000002568c9446 <|
  consChunk 288 0x800000000052d477d8a42fbd80000000001313dd4048402b8000000000904651be218aac <|
  consChunk 288 0x80000000000800de3e1f35d180000000003f12f51a376696800000000074cb5321825ace <|
  consChunk 288 0x80000000001a603bf617d28380000000000d2dbdb13c91ff80000000000cb54999e04287 <|
  consChunk 288 0x80000000001df75399c7879580000000001aba89aed95ad480000000001822ccd30e6bb8 <|
  consChunk 288 0x800000000009aaccc9e2668180000000000b940abfaf2eda800000000019df217f5eed60 <|
  consChunk 288 0x80000000000939440bb1dafe800000000013f6e66dd3d7d5800000000005cea04da38b9b <|
  consChunk 288 0x80000000000b2509324245438000000000169ac510611489800000000007593f87f56e8e <|
  consChunk 288 0x8000000000000000204059278000000000073b1d5c1b8707800000000014289990038299 <|
  0x80000000000059f8e30c9d318000000000005a85cc7557ac80000000000000000200f685

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `253` pass. -/
theorem node0253_first : firstCheck 253 node0253 = true := by
  cega

/-- The fields `13` to `24` of the node `253` pass. -/
theorem node0253_second : fieldsCheck 13 12 253 node0253 = true := by
  cega

/-- The stored value of the node `254`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0254 : ℕ :=
  consChunk 288 0x800000000000001b49886bc28000000000000038f8433ee67fffffffffffffbc2e8d7d2d <|
  consChunk 288 0x7fffffffffffffed45232e8a800000000000000d4f26ba537ffffffffffffffdf0f5476d <|
  consChunk 288 0x8000000000000006a603549c7ffffffffffffffaf448fcec800000000000000f0d207747 <|
  consChunk 288 0x80000000000000066948abba7ffffffffffffff883ba17c480000000000000027166ecee <|
  consChunk 288 0x7ffffffffffffff74530d1f37ffffffffffffffbc087d189800000000000000938a16bf4 <|
  consChunk 288 0x7ffffffffffffffe3dccacb48000000000000003a8e9079480000000000000009fef195f <|
  consChunk 288 0x80000000000000006d1043a47ffffffffffffffc9fb5c6d68000000000000000eb6a4d01 <|
  consChunk 288 0x800000000000000735ca376c7ffffffffffffffdf6d1737a80000000000000080fd58e3b <|
  consChunk 288 0x80000000028628692a5eb56a8000000003ac8cd131f4f2738000000000000002501af3dc <|
  consChunk 288 0x800000000054b44d5bf1cbd080000000001357282948e6ca80000000008d6cc143e57872 <|
  consChunk 288 0x800000000007c2c6c7d3a94c80000000003dc110d31856f78000000000752afe0af99da0 <|
  consChunk 288 0x80000000001b3b489a51435780000000000e133b4e5b296580000000000be4dfe2917193 <|
  consChunk 288 0x80000000001dcb608e9d7d4880000000001a74b5f8cf9881800000000018552c0c6b4078 <|
  consChunk 288 0x8000000000091a790a5b368580000000000bfcbba0f24548800000000018ca8c5a06453a <|
  consChunk 288 0x80000000000a205977355d2b800000000013dbfec2ae5932800000000005cc2ba3f23f20 <|
  consChunk 288 0x80000000000b08140e40aa8280000000001740231d954b66800000000007434b76235d40 <|
  consChunk 288 0x80000000000000002051988e8000000000071913263ef301800000000013adfec79d0cf5 <|
  0x8000000000005a445f71414d8000000000005ad0510e6ee0800000000000000002046b92

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `254` pass. -/
theorem node0254_first : firstCheck 254 node0254 = true := by
  cega

/-- The fields `13` to `24` of the node `254` pass. -/
theorem node0254_second : fieldsCheck 13 12 254 node0254 = true := by
  cega

/-- The stored value of the node `255`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0255 : ℕ :=
  consChunk 288 0x800000000000001af39d492d8000000000000038bdb1c3437fffffffffffffbc4e33193e <|
  consChunk 288 0x7fffffffffffffed42b67ec6800000000000000d8253cd237ffffffffffffffe42021256 <|
  consChunk 288 0x8000000000000006567a1be47ffffffffffffffb0b9bab38800000000000000edfe565ac <|
  consChunk 288 0x8000000000000006722a00027ffffffffffffff85a184a378000000000000002bc961d2a <|
  consChunk 288 0x7ffffffffffffff77743fe9e7ffffffffffffffbbb8a773e800000000000000930491d49 <|
  consChunk 288 0x7ffffffffffffffe76b0019280000000000000036cc2fb098000000000000000a97fb13a <|
  consChunk 288 0x80000000000000005a1304637ffffffffffffffc5d780fbb800000000000000108000779 <|
  consChunk 288 0x8000000000000007138823a57ffffffffffffffdee01db0c800000000000000826b1d4b5 <|
  consChunk 288 0x800000000284e45ac9ffdb6b8000000003af4d86796d6fe0800000000000000248357bd5 <|
  consChunk 288 0x80000000005698eb62311bfa800000000013a90d04f6154980000000008a945d188f0f94 <|
  consChunk 288 0x80000000000784ce0b52252480000000003c6b5168afa3a680000000007580a7d19e2b40 <|
  consChunk 288 0x80000000001c0fe5b314d0c380000000000f032cb259498380000000000b226dcc715fa1 <|
  consChunk 288 0x80000000001d9f43d4ca1d7d80000000001a22602c8c2fe88000000000187f5ba192cd18 <|
  consChunk 288 0x8000000000088f75316c742280000000000c699922c4418e800000000017b1aa21ae2ab8 <|
  consChunk 288 0x80000000000b0f88865d58cd800000000013c05ffa3965b0800000000005d45f5f7c9e05 <|
  consChunk 288 0x80000000000ae7732f23b37f800000000017d9c24cd3f5f78000000000072c4db7b6d5e9 <|
  consChunk 288 0x80000000000000002062ad9a800000000006f73ba087c6028000000000132752021e5883 <|
  0x8000000000005a8e9863a09a8000000000005b198d68269b80000000000000000207dfba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `255` pass. -/
theorem node0255_first : firstCheck 255 node0255 = true := by
  cega

/-- The fields `13` to `24` of the node `255` pass. -/
theorem node0255_second : fieldsCheck 13 12 255 node0255 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
