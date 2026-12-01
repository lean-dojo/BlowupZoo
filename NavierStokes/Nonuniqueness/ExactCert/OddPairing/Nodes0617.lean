/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0605
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4936` to `4943` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4936` to `4943`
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

* `node4936` to `node4943`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4936_first`, `_second` to `node4943_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4936`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4936 : ℕ :=
  consChunk 288 0x7ffffffffffa083bdf8a061d7ffffffffff436b9f709bbed800000000009f2781b437b26 <|
  consChunk 288 0x7ffffffffffdae5f00b907de80000000000437f88a3d2475800000000003dfe893d2a7e4 <|
  consChunk 288 0x80000000000192e5a6b832277fffffffffff5b849049284e8000000000028c39ea248e4a <|
  consChunk 288 0x7ffffffffffffc45e0b7cf618000000000013227bad7eb767ffffffffffe9cec302ab8ba <|
  consChunk 288 0x800000000000c5b8389fe42e8000000000006eae221e631b7fffffffffff1e2a94fee2c2 <|
  consChunk 288 0x80000000000032d5f54c5efc7fffffffffff7636940421f47fffffffffffbcf6cceb4233 <|
  consChunk 288 0x8000000000003edf7a4700057fffffffffff76207cb6840a80000000000041b0b4679e42 <|
  consChunk 288 0x8000000000005240738e4ba280000000000004f494f37b4c8000000000005dfa45347eee <|
  consChunk 288 0x80000050113042e2d183feb08000002b4116c3747362f4e07fffffffffffffa5cd2948ec <|
  consChunk 288 0x8000000a22590b9205b5709e80000009f4bb3f2c714d4b76800000178dc1a8a9b1c1a828 <|
  consChunk 288 0x800000006ddf4a5e11fb81978000000350966e8ab4350edd800000041ccb416251e97f87 <|
  consChunk 288 0x80000000c961ccb59f406eb78000000113631898b75748e280000001d114e06dfdcd77d0 <|
  consChunk 288 0x8000000029015934795efa9880000000570a3002627b1ed08000000015241bfe5e73beee <|
  consChunk 288 0x8000000039e8c6357252d386800000000217dba3ec0cccc78000000056a3213bd9f7d6d5 <|
  consChunk 288 0x80000000209e9521bab7a0cf8000000011320fb28eb826698000000004fb2dc3e5fa003b <|
  consChunk 288 0x8000000000c21433443c6bc8800000001c87ada65a47d9358000000002c968e4f5284bc4 <|
  consChunk 288 0x8000000000005d7bf077d80f80000000000c6479a38ca361800000000d2c07e45d503f41 <|
  0x80000000003cde5b879778a6800000000039e9d65c88139b80000000000000096d76aeef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4936` pass. -/
theorem node4936_first : firstCheck 4936 node4936 = true := by
  cega

/-- The fields `13` to `24` of the node `4936` pass. -/
theorem node4936_second : fieldsCheck 13 12 4936 node4936 = true := by
  cega

/-- The stored value of the node `4937`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4937 : ℕ :=
  consChunk 288 0x7ffffffffffa93e62bcc34d17ffffffffff51b987c57b88680000000000966f66f377ab5 <|
  consChunk 288 0x7ffffffffffdeb685554f51b800000000003e3fee9693541800000000003859c2e6e5632 <|
  consChunk 288 0x8000000000016b9698e62bff7fffffffffff70b885ed7e8b8000000000025de15e72e606 <|
  consChunk 288 0x80000000000009170810a1708000000000011b1b1d2424c17ffffffffffeb8e6a0d9b9f4 <|
  consChunk 288 0x800000000000b6875e262ed9800000000000626b69c0dfac7fffffffffff2c89bb340e89 <|
  consChunk 288 0x8000000000002f4689c8f9a97fffffffffff849431e82c937fffffffffffbcd04d7a0615 <|
  consChunk 288 0x8000000000003e48110091537fffffffffff7e848960e42a800000000000395bcea5c8c2 <|
  consChunk 288 0x8000000000004c8b8aad16f9800000000000023d597a36d480000000000053c6208b7ef3 <|
  consChunk 288 0x8000004ba5dcd0fd74d2a720800000295c9f9e6f9f8440507fffffffffffffc20a39f46c <|
  consChunk 288 0x800000098f6d61bdbf3fd8b48000000952dc1d2fd47fc8be80000016127ae1dc5e0dff28 <|
  consChunk 288 0x80000000659a21cbfb47a1f080000003230bc09ef0245e7380000003d5b4a7693d29bdd2 <|
  consChunk 288 0x80000000be66447da757445980000001033a7eac6eb7e24780000001b2f6664ad52ea985 <|
  consChunk 288 0x80000000262d40917df23eb480000000525d3e1957ed75b58000000012f2fda808133431 <|
  consChunk 288 0x8000000035e23bd5e850c18e8000000002255fb317b1cf8980000000521131f841944421 <|
  consChunk 288 0x800000001f32061fc29e1a5c800000000ff2b045d2f301d38000000004a644f7035cfb90 <|
  consChunk 288 0x8000000000b0be6c1df3a494800000001a7e8867998bf0438000000002ca2214a4226ae2 <|
  consChunk 288 0x8000000000005e6544f94b0480000000000b632cedff285e800000000c7eedc24f60e7ef <|
  0x80000000003b28c0192bdd168000000000383caf7518c47080000000000000097d7219c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4937` pass. -/
theorem node4937_first : firstCheck 4937 node4937 = true := by
  cega

/-- The fields `13` to `24` of the node `4937` pass. -/
theorem node4937_second : fieldsCheck 13 12 4937 node4937 = true := by
  cega

/-- The stored value of the node `4938`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4938 : ℕ :=
  consChunk 288 0x7ffffffffffb25e389d1b7ce7ffffffffff60c4fbe964c50800000000008d271ded44c61 <|
  consChunk 288 0x7ffffffffffe2b04c61654c08000000000038bc70bd5b1c5800000000003273b2ed7df61 <|
  consChunk 288 0x800000000001428cc7e0bbb57fffffffffff86bc8f5a62328000000000022d13bb752098 <|
  consChunk 288 0x800000000000162690dd395680000000000102d68f014e567ffffffffffed63e8ebe9b0b <|
  consChunk 288 0x800000000000a682f4cfa6f880000000000055a9b36bb8e27fffffffffff3bae33810abb <|
  consChunk 288 0x8000000000002b926ba91e4f7fffffffffff938665519aff7fffffffffffbcd16c8105a1 <|
  consChunk 288 0x8000000000003d863e44b1387fffffffffff877359cc780580000000000030b7a2a50c99 <|
  consChunk 288 0x8000000000004684bb0dece37fffffffffffff6fe5048efc800000000000492cd254fde1 <|
  consChunk 288 0x800000472332554d9302baa0800000276322db9f8f3f5b207fffffffffffffd88a581e18 <|
  consChunk 288 0x80000008fa22b21371c7df3c80000008afe9c19cebe9767680000014956a9716e6d9a36c <|
  consChunk 288 0x800000005d6661bac7e9d5de80000002f48a2e7746699eb1800000038ea1c64d3d63a378 <|
  consChunk 288 0x80000000b32fd7c3dc5dbd9c80000000f2dd030abcbfa2478000000194bceb0deb3a80e6 <|
  consChunk 288 0x80000000235b0f00fafb01a1800000004d9a32b4ca2cfc3a8000000010e0dac183433ba2 <|
  consChunk 288 0x8000000031def8deba73c677800000000231c559f9c06d86800000004d60b8f0dc184b0d <|
  consChunk 288 0x800000001db4f7be90242967800000000eb61c7f2aeeaee88000000004523c6ce086113f <|
  consChunk 288 0x80000000009fd4752b904517800000001877fed486fa8f518000000002c91fc40d24f5a4 <|
  consChunk 288 0x8000000000005f3b8692a46080000000000a7c6224c6ea17800000000bce06725199de7f <|
  0x8000000000395d26f2d930938000000000367b17ba2aa7bb80000000000000098c9ebba0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4938` pass. -/
theorem node4938_first : firstCheck 4938 node4938 = true := by
  cega

/-- The fields `13` to `24` of the node `4938` pass. -/
theorem node4938_second : fieldsCheck 13 12 4938 node4938 = true := by
  cega

/-- The stored value of the node `4939`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4939 : ℕ :=
  consChunk 288 0x7ffffffffffbbdb81739b76e7ffffffffff708201825896d800000000008355099c1f47f <|
  consChunk 288 0x7ffffffffffe6cfc416d778d8000000000032f97bbc7003e800000000002c5160385c067 <|
  consChunk 288 0x80000000000117ebc35602197fffffffffff9d7bf30a19b7800000000001f9f6b0973a7d <|
  consChunk 288 0x8000000000002365cf678e99800000000000e96d1f075aee7ffffffffffef4dc355340cb <|
  consChunk 288 0x80000000000095b7270eaec480000000000048747894bcca7fffffffffff4b8c83e70841 <|
  consChunk 288 0x80000000000027bce9a1bc7b7fffffffffffa2ff74e9defc7fffffffffffbcfbefb67a10 <|
  consChunk 288 0x8000000000003c9905409fa47fffffffffff90e759049af080000000000027cc272aa028 <|
  consChunk 288 0x800000000000402fe6f5533f7ffffffffffffc8f192835968000000000003e38925bb158 <|
  consChunk 288 0x80000042903b1f85362806b0800000255765644b0737d2807fffffffffffffe8d7528302 <|
  consChunk 288 0x800000086365387447b878f2800000080cedb238b576eb3c800000131900a4c042cb6bd0 <|
  consChunk 288 0x80000000555274e1092d5aba80000002c559ca1382569587800000034808995d78b0c70b <|
  consChunk 288 0x80000000a7d079bc60cb3c1380000000e2646db1756032b580000001769a1ef6dc29b1c6 <|
  consChunk 288 0x80000000208f802ed88c069c8000000048c7e2b1a3476d8e800000000ef1aa63d822170d <|
  consChunk 288 0x800000002de59f56eced763b80000000023ce8299ce1f568800000004899743040f4648e <|
  consChunk 288 0x800000001c29a47a42d42054800000000d7e6c540618b2798000000003ff77b479675ea0 <|
  consChunk 288 0x80000000008f8a47f4fece45800000001677853403526d478000000002c64dc86c7fede9 <|
  consChunk 288 0x8000000000005ffddeddbe25800000000009af6c688fd768800000000b1a438d65e93d10 <|
  0x8000000000377c19f2c3cb69800000000034a52eed6d91ea80000000000000099af4b129

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4939` pass. -/
theorem node4939_first : firstCheck 4939 node4939 = true := by
  cega

/-- The fields `13` to `24` of the node `4939` pass. -/
theorem node4939_second : fieldsCheck 13 12 4939 node4939 = true := by
  cega

/-- The stored value of the node `4940`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4940 : ℕ :=
  consChunk 288 0x7ffffffffffc5ada83a028927ffffffffff80e31d63862878000000000079009da3dc529 <|
  consChunk 288 0x7ffffffffffeb11114962853800000000002cfc068c6e4a58000000000025f85c5c6c4ab <|
  consChunk 288 0x800000000000ebdad6a2c6c67fffffffffffb4e016254217800000000001c4b4ce6dc7c7 <|
  consChunk 288 0x80000000000030c54452ea04800000000000cef45558eb9f7fffffffffff14a50c94330f <|
  consChunk 288 0x8000000000008431ce887f4c8000000000003ad84ff2fa2c7fffffffffff5c17bf021386 <|
  consChunk 288 0x80000000000023c992e528bd7fffffffffffb2f05d3b27947fffffffffffbd517484ac50 <|
  consChunk 288 0x8000000000003b7f9b2f01757fffffffffff9ad9ebba3dd48000000000001ea20b908230 <|
  consChunk 288 0x800000000000399189282d9f7ffffffffffff99e1d4200f680000000000032f480b0a410 <|
  consChunk 288 0x8000003df45a90fe936ad500800000233c6742b7fcf023787ffffffffffffff284242ab0 <|
  consChunk 288 0x80000007cc2b76319ebdfb60800000076af9ba33af365b18800000119fbef47103bb4c58 <|
  consChunk 288 0x800000004d6ce9982010dfba8000000295c64d184d67ac5b800000030261c02980f3d86c <|
  consChunk 288 0x800000009c5b05efaef2fe8380000000d1eb8862db7ad5b18000000158c10972d8759060 <|
  consChunk 288 0x800000001dcf65bffb99b7278000000043ed775fe08acd9d800000000d292f13796d6613 <|
  consChunk 288 0x8000000029fce9a582b43f93800000000246a4119b1750f38000000043c3968ff2bf005c <|
  consChunk 288 0x800000001a927d4632e29b16800000000c4dbd4db46eeb818000000003ae59e22144fda3 <|
  consChunk 288 0x800000000080149d1bb1296f80000000148096beb1c409598000000002c19a45d5a7560d <|
  consChunk 288 0x80000000000060ab86253fe7800000000008fb549ffedc8d800000000a64a77268e87c70 <|
  0x80000000003586385496364d800000000032bb5af09665e58000000000000009a86c3121

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4940` pass. -/
theorem node4940_first : firstCheck 4940 node4940 = true := by
  cega

/-- The fields `13` to `24` of the node `4940` pass. -/
theorem node4940_second : fieldsCheck 13 12 4940 node4940 = true := by
  cega

/-- The stored value of the node `4941`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4941 : ℕ :=
  consChunk 288 0x7ffffffffffcfcb46d6dd6557ffffffffff91d959b2ec156800000000006e325d38e2ac1 <|
  consChunk 288 0x7ffffffffffef700180607d08000000000026c98ffbef0ef800000000001f6ec02a3a933 <|
  consChunk 288 0x800000000000be84eec5311d7fffffffffffccd09256902b8000000000018d7d780588af <|
  consChunk 288 0x8000000000003e34b1e6cf47800000000000b3842ca142d87fffffffffff357bd5cafd75 <|
  consChunk 288 0x80000000000072027190740b8000000000002ce2e2b552cd7fffffffffff6d4187d705c3 <|
  consChunk 288 0x8000000000001fbc33f752767fffffffffffc348dd8f0c887fffffffffffbdd36a3becf8 <|
  consChunk 288 0x8000000000003a396b722f077fffffffffffa5436d0f8b9e8000000000001542afb4769d <|
  consChunk 288 0x80000000000032aeb52d99937ffffffffffff6a05c4dba83800000000000276c9b096b5e <|
  consChunk 288 0x800000395740be58df62a2c080000021155fc804e15284787ffffffffffffff5312b62a1 <|
  consChunk 288 0x80000007357488ddc0987e2280000006cb25eb2cb4220e9d800000102c34ad4b0e1fff7c <|
  consChunk 288 0x8000000045c4511f4be2088680000002661ea14c4b6ddcfc80000002be2790ba3516e587 <|
  consChunk 288 0x8000000090e3226b4ee1bb4680000000c18df12f923ef594800000013b65a83f9f19cfe0 <|
  consChunk 288 0x800000001b1f9d072bf166b7800000003f126478acb2acc6800000000b8aeb4ce85e2c7d <|
  consChunk 288 0x80000000262b9c680e6acb7a80000000024ed5cc5fa41442800000003ee7bb52df4bee97 <|
  consChunk 288 0x8000000018f22766a96b60eb800000000b262dcbd278883f80000000035f450840defe4c <|
  consChunk 288 0x800000000071a83d53c8edf2800000001296add174b60bec8000000002baf60973e10801 <|
  consChunk 288 0x8000000000006143c506f3068000000000085ee0c0d81ee48000000009ae44344acb160b <|
  0x8000000000337c2b8a69aa4c800000000030be463dc517698000000000000009b59c8277

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4941` pass. -/
theorem node4941_first : firstCheck 4941 node4941 = true := by
  cega

/-- The fields `13` to `24` of the node `4941` pass. -/
theorem node4941_second : fieldsCheck 13 12 4941 node4941 = true := by
  cega

/-- The stored value of the node `4942`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4942 : ℕ :=
  consChunk 288 0x7ffffffffffda2a2dd1df02e7ffffffffffa3544f74d1ec28000000000062f3d7e7ffe91 <|
  consChunk 288 0x7fffffffffff3e80e88c40a48000000000020681b0385f038000000000018bb270060a8b <|
  consChunk 288 0x800000000000901878156f997fffffffffffe5334fe4acab8000000000015484c9f5d49e <|
  consChunk 288 0x8000000000004ba3339061cc800000000000973705ddc5707fffffffffff5740ade69c89 <|
  consChunk 288 0x8000000000005f3a3d337eb68000000000001ea2deef70507fffffffffff7efa1828e732 <|
  consChunk 288 0x8000000000001b98d3540d117fffffffffffd3f787e466847fffffffffffbe830c6c308b <|
  consChunk 288 0x80000000000038c61b7ec4f77fffffffffffb01b2d1756bd8000000000000bb81a10d0e7 <|
  consChunk 288 0x8000000000002b8d16b015297ffffffffffff39981acbb158000000000001badafb6eae9 <|
  consChunk 288 0x80000034c0dc6b22b1faf7988000001ee5b8e9f345dde9f87ffffffffffffff0906b090e <|
  consChunk 288 0x80000006a0464ecf2b0d28e5800000062e8e6a479bff6e0f8000000ec0f8f2a6759512a0 <|
  consChunk 288 0x800000003e671d235720c5688000000236b4585d412b58d4800000027bd5155e17570bf9 <|
  consChunk 288 0x80000000857d1dad080c798680000000b167e7dbbc70dd94800000011ebc85793555771c <|
  consChunk 288 0x80000000188503f76eabacd3800000003a3e5cb47559e817800000000a1a161544ee0219 <|
  consChunk 288 0x8000000022787750c6375f368000000002555b4eebba2ac5800000003a0ed7b3e058e5ef <|
  consChunk 288 0x80000000174b798e9370620e800000000a09d7f7a5c5fa8880000000031299adbce54782 <|
  consChunk 288 0x800000000064794103df08558000000010bd3ba9d3adbd7e8000000002b254e4ec32ccd3 <|
  consChunk 288 0x80000000000061c5f60bbc09800000000007d89de30e303e8000000008f83a4ead49a801 <|
  0x8000000000315eb05ebc7fb980000000002eaeae9ca558498000000000000009c21ad9d8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4942` pass. -/
theorem node4942_first : firstCheck 4942 node4942 = true := by
  cega

/-- The fields `13` to `24` of the node `4942` pass. -/
theorem node4942_second : fieldsCheck 13 12 4942 node4942 = true := by
  cega

/-- The stored value of the node `4943`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4943 : ℕ :=
  consChunk 288 0x7ffffffffffe4bf6e09a533a7ffffffffffb54233bf919c480000000000574fa41e27cb6 <|
  consChunk 288 0x7fffffffffff87462e5b61498000000000019de29d27d34c8000000000011e4a8c2e4548 <|
  consChunk 288 0x80000000000060c732d7a2c97ffffffffffffdeca432f07a8000000000011a0375c3f0ca <|
  consChunk 288 0x80000000000058ff57a1e4748000000000007a29961e48267fffffffffff79d1265b7a5d <|
  consChunk 288 0x8000000000004bebfb2b84ac8000000000001027e73f5c717fffffffffff91304a036a37 <|
  consChunk 288 0x8000000000001763adaa6b2f7fffffffffffe4e9d431c63a7fffffffffffbf615d5f2820 <|
  consChunk 288 0x80000000000037258eb46cf67fffffffffffbb57718d2262800000000000020cec03499d <|
  consChunk 288 0x8000000000002432efd9e2e97ffffffffffff08d74d7df8c8000000000000fc54e11bbc5 <|
  consChunk 288 0x80000030394b57deb70bb7888000001cb109ccb4c9285c987fffffffffffffe4697266a9 <|
  consChunk 288 0x800000060dab571f2851c31880000005965107ba30ce7d9c8000000d60a530321f8f134a <|
  consChunk 288 0x8000000037637b8b19e336548000000207db117c7d723681800000023be4f5383a39a78f <|
  consChunk 288 0x800000007a3dc7cdf6dfc14280000000a196158278f4e0318000000102fa43f0dec79a54 <|
  consChunk 288 0x8000000016046d64cd2e363d80000000357944b6780e9a7f8000000008d98f976f4006a7 <|
  consChunk 288 0x800000001eea2508e1fc222680000000025a143e5bafad858000000035422a27095db4f6 <|
  consChunk 288 0x8000000015a1781b746a3f2a8000000008facc71b87dd8398000000002c8b6389ce7e4ea <|
  consChunk 288 0x800000000058ba42829c3786800000000ef79fb04f3df82c8000000002a7ae0dfd41b014 <|
  consChunk 288 0x800000000000623187312b4080000000000766ec768185c1800000000843b7193b3d6cd1 <|
  0x80000000002f2ea0bcf27f8e80000000002c8d6b8836ff658000000000000009cda983e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4943` pass. -/
theorem node4943_first : firstCheck 4943 node4943 = true := by
  cega

/-- The fields `13` to `24` of the node `4943` pass. -/
theorem node4943_second : fieldsCheck 13 12 4943 node4943 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
