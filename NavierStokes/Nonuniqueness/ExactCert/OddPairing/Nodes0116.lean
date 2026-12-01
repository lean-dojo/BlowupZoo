/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0104
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `928` to `935` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `928` to `935`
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

* `node0928` to `node0935`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0928_first`, `_second` to `node0935_first`, `_second`: the two tests of a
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

/-- The stored value of the node `928`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0928 : ℕ :=
  consChunk 288 0x800000000000e6cc4f72f9d6800000000003639bb50c9d127ffffffffffc5019265723e2 <|
  consChunk 288 0x8000000000008818f54926bf7fffffffffff29476c5f57f67fffffffffff1f1c136e186c <|
  consChunk 288 0x7fffffffffff94a4cb03ad72800000000000315b721922357fffffffffff942a3c9124cd <|
  consChunk 288 0x8000000000001a17ff8d7bc37fffffffffffad46dfed0fae8000000000002c39e794548e <|
  consChunk 288 0x7fffffffffffca3bcbc65b727fffffffffffe3d24bb54c3d8000000000000b65042dabd7 <|
  consChunk 288 0x80000000000005e5cbe38de480000000000022911d5ed0497ffffffffffff8441d28b882 <|
  consChunk 288 0x80000000000005508d97714580000000000016b28767303c7fffffffffffee38231f0e04 <|
  consChunk 288 0x7ffffffffffffa5004e1a2047ffffffffffff30342e7d5337fffffffffffe2f57030d403 <|
  consChunk 288 0x800000000146fd07f60b738d8000000001a7cb16da07f220800000000000014fe1378011 <|
  consChunk 288 0x80000000001725dec85c3ad680000000004adaf4a493a4c8800000000095b410769f7179 <|
  consChunk 288 0x80000000004b1ed10c62837d800000000002a4d76047d212800000000002133db4a91c5f <|
  consChunk 288 0x80000000005d7ac997dd90e780000000003809bf84e5a5a8800000000021d718b37ad972 <|
  consChunk 288 0x800000000001881c830e2e30800000000021e3db8aab005280000000001a73bee83b6ca6 <|
  consChunk 288 0x8000000000011e0faac6e87a800000000005564cd1893da080000000001d760420bc3b17 <|
  consChunk 288 0x8000000000048a0d387c47fe80000000000321c664e589a980000000000cdba01e847d7f <|
  consChunk 288 0x800000000005b5b744725ca480000000000268fba3859703800000000008cfe08930cae9 <|
  consChunk 288 0x8000000000006285fb606cfc8000000000045b07981421e2800000000005efa95948a5b5 <|
  0x800000000000a7f7d40dcf45800000000005e14040061c938000000000000009c614d4d6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `928` pass. -/
theorem node0928_first : firstCheck 928 node0928 = true := by
  cega

/-- The fields `13` to `24` of the node `928` pass. -/
theorem node0928_second : fieldsCheck 13 12 928 node0928 = true := by
  cega

/-- The stored value of the node `929`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0929 : ℕ :=
  consChunk 288 0x800000000000e78fb5f9d99c80000000000365939f7abdcc7ffffffffffc4db072546fee <|
  consChunk 288 0x80000000000087bfb4f460ce7fffffffffff2830e656431a7fffffffffff1ef2811141d0 <|
  consChunk 288 0x7fffffffffff94e8e9524e14800000000000313c8e0134827fffffffffff932787eba0f8 <|
  consChunk 288 0x800000000000196072fdc15c7ffffffffffface8b9cd57988000000000002cb0efbcaf6f <|
  consChunk 288 0x7fffffffffffc980ccd659ff7fffffffffffe3ec00edb1b98000000000000b81f923f507 <|
  consChunk 288 0x800000000000065a1d54016280000000000022284a28dbd67ffffffffffff88d406c22bb <|
  consChunk 288 0x8000000000000516d83a61d6800000000000179d8fbb6b867fffffffffffee4f9f0a0045 <|
  consChunk 288 0x7ffffffffffff9d01e6932647ffffffffffff2b901af03ab7fffffffffffe380ed2bc7cb <|
  consChunk 288 0x800000000147ec78b1ee9da28000000001a926457807937f80000000000000e18e0241a6 <|
  consChunk 288 0x80000000001839921338f0bf80000000004c2f26134a5613800000000096b20a17f8b162 <|
  consChunk 288 0x80000000004c72f231633c998000000000028e53b3c407438000000000025882668e0e74 <|
  consChunk 288 0x80000000005eaa9a5e74d87c800000000036f284cd80629780000000002092e988ef411d <|
  consChunk 288 0x800000000001a31bd7a4936980000000002191ef93e198d180000000001cc59fe1bbe203 <|
  consChunk 288 0x80000000000146d2e5f4e35a800000000005599019b25c7b80000000001eeac174fd4639 <|
  consChunk 288 0x800000000004f4805767b35a8000000000032dfd5744d1c980000000000d6d3fefa3bccf <|
  consChunk 288 0x800000000005fbc277d5fe0f80000000000211880aa16597800000000008d5b51ad22bcd <|
  consChunk 288 0x80000000000062c2ebce3e9c80000000000470a4676cabba8000000000055ccbae80ef20 <|
  0x800000000000a7b48df70139800000000005e67fe52044f28000000000000009d08c3b6c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `929` pass. -/
theorem node0929_first : firstCheck 929 node0929 = true := by
  cega

/-- The fields `13` to `24` of the node `929` pass. -/
theorem node0929_second : fieldsCheck 13 12 929 node0929 = true := by
  cega

/-- The stored value of the node `930`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0930 : ℕ :=
  consChunk 288 0x800000000000e8288e81db3080000000000366a5d8efcde87ffffffffffc4c14590290f0 <|
  consChunk 288 0x8000000000008742f60175ce7fffffffffff27486696527f7fffffffffff1f08d6faf10b <|
  consChunk 288 0x7fffffffffff9546258481fd80000000000031107f4069687fffffffffff923e1741de61 <|
  consChunk 288 0x80000000000018a0e43fb7d17fffffffffffac9db8d3ac9b8000000000002d1c620cb869 <|
  consChunk 288 0x7fffffffffffc8d40d7b68c67fffffffffffe40cf3832e368000000000000b9df1abaafd <|
  consChunk 288 0x80000000000006cab8be0bd380000000000021b6c7f89bd77ffffffffffff8da36cba7a4 <|
  consChunk 288 0x80000000000004d7fb1c552b8000000000001883c09a68067fffffffffffee6c085c7d4f <|
  consChunk 288 0x7ffffffffffff94d4e5f12e87ffffffffffff275bbfe7c927fffffffffffe415de4eebdd <|
  consChunk 288 0x8000000001492a7cf32a52938000000001aaf47b3d56d1e98000000000000073977f8bca <|
  consChunk 288 0x8000000000195a220aff5aba80000000004d95938b7c349e800000000097d19bd6793df4 <|
  consChunk 288 0x80000000004dc5dd19970ea8800000000002854b925cb875800000000002a9b166f354e9 <|
  consChunk 288 0x80000000005fca5434c8bebc800000000035d4e5c991ba1280000000001f51e0d7d8310d <|
  consChunk 288 0x800000000001c00cf6098d2a80000000002133e264184d0e80000000001f39050f4b848d <|
  consChunk 288 0x80000000000177a64e14138280000000000564182b7bf4ee8000000000205c73b34816dc <|
  consChunk 288 0x80000000000573655602a2388000000000033c177dfcaa0380000000000dfa04aee77523 <|
  consChunk 288 0x8000000000063e0bf56ea757800000000001c4ac6ad68e08800000000008dde835978756 <|
  consChunk 288 0x80000000000062e8093f719e80000000000488d29a68552a800000000004cd507153027f <|
  0x800000000000a77cd72dcbad800000000005eb378e2911ce8000000000000009da1a12d5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `930` pass. -/
theorem node0930_first : firstCheck 930 node0930 = true := by
  cega

/-- The fields `13` to `24` of the node `930` pass. -/
theorem node0930_second : fieldsCheck 13 12 930 node0930 = true := by
  cega

/-- The stored value of the node `931`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0931 : ℕ :=
  consChunk 288 0x800000000000e895fe53bafb80000000000366d0cab5c93e7ffffffffffc4b47638ff9a3 <|
  consChunk 288 0x80000000000086a27fd5da1d7fffffffffff268ea5d98a3e7fffffffffff1f5f68fe8192 <|
  consChunk 288 0x7fffffffffff95bccd528f6780000000000030d7527dfcb27fffffffffff916e55e9f1bd <|
  consChunk 288 0x80000000000017d9b37e24977fffffffffffac666d76539e8000000000002d7c33ea8920 <|
  consChunk 288 0x7fffffffffffc83624bb421d7fffffffffffe43514e0b4208000000000000bb8f9123e54 <|
  consChunk 288 0x800000000000073752eca62f800000000000213ccd6051fa7ffffffffffff92ad8775b25 <|
  consChunk 288 0x80000000000004942631ac8a8000000000001964745c7f147fffffffffffee8d498e59ce <|
  consChunk 288 0x7ffffffffffff8c7eef8ca1d7ffffffffffff239993837627fffffffffffe4b3eb3b9ee0 <|
  consChunk 288 0x80000000014ab55c4160334a8000000001ad31abab79f9fc800000000000000646915ce1 <|
  consChunk 288 0x80000000001a87d795a2a97880000000004f0eb02dd8c8f580000000009911bbf6901705 <|
  consChunk 288 0x80000000004f15e25650d37080000000000289af9f0a20f080000000000307053a70467a <|
  consChunk 288 0x800000000060d8112a1bba72800000000034b095bc8b4e0e80000000001e13acbfe1cdba <|
  consChunk 288 0x800000000001deeb93e01fd2800000000020ca0926d3d30d800000000021cd138f05db83 <|
  consChunk 288 0x800000000001b068e2e4698c800000000005769f1e0292b3800000000021c96226a132ff <|
  consChunk 288 0x800000000006063849a33b3e8000000000034c145e0524d680000000000e8130e5a67f13 <|
  consChunk 288 0x8000000000067c590bf03ef380000000000182ff2563fba0800000000008e98ed7c3c2f0 <|
  consChunk 288 0x80000000000062f51d2d7315800000000004a2ef806cafb0800000000004423b7aa2b262 <|
  0x800000000000a74c6853e0b8800000000005ef62dbeefbbf8000000000000009e29b58d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `931` pass. -/
theorem node0931_first : firstCheck 931 node0931 = true := by
  cega

/-- The fields `13` to `24` of the node `931` pass. -/
theorem node0931_second : fieldsCheck 13 12 931 node0931 = true := by
  cega

/-- The stored value of the node `932`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0932 : ℕ :=
  consChunk 288 0x800000000000e8d7501c8e938000000000036613e82662ff7ffffffffffc4b4b4d090b63 <|
  consChunk 288 0x80000000000085de47f2c4307fffffffffff260430d6e9107fffffffffff1ff6399870ec <|
  consChunk 288 0x7fffffffffff964d127744748000000000003091268681137fffffffffff90b89598d2aa <|
  consChunk 288 0x800000000000170b4e6049aa7fffffffffffac435a67136a8000000000002dd06d0cf609 <|
  consChunk 288 0x7fffffffffffc7a7a15b2b967fffffffffffe4644e0f64c68000000000000bd323aff1e6 <|
  consChunk 288 0x800000000000079f9da935fa80000000000020ba9d6311cf7ffffffffffff97efaae3bb9 <|
  consChunk 288 0x800000000000044b8e9057998000000000001a3f0697bd6e7fffffffffffeeb3477e143c <|
  consChunk 288 0x7ffffffffffff8405f3400f67ffffffffffff204bb2a5f147fffffffffffe55aaebbf29e <|
  consChunk 288 0x80000000014c8b17aa3d14f78000000001afd9546294dfb97fffffffffffff99e2cdf625 <|
  consChunk 288 0x80000000001bc2f0e6a2361c8000000000509ad737297ccd80000000009a713587fbcee1 <|
  consChunk 288 0x800000000050613938a155ad8000000000029b774e4b507d80000000000370c1753b1375 <|
  consChunk 288 0x800000000061d1e5316bae30800000000033854c4f6422d480000000001cd80edfee3c43 <|
  consChunk 288 0x800000000001ffaf8f1acfab80000000002054c1bda5f9ea80000000002480ab49baf4e3 <|
  consChunk 288 0x800000000001f0ed02a8eec080000000000591d4b5e0b9d38000000000232fc8a9174182 <|
  consChunk 288 0x800000000006ac4d705e4fb78000000000035df0ac11138d80000000000f0210c78fab15 <|
  consChunk 288 0x800000000006b68c46b7ac008000000000014d05e3ad26c5800000000008f9c59746c2fb <|
  consChunk 288 0x80000000000062ea0ac64451800000000004be5292d2e3b1800000000003bc902338a9c2 <|
  0x800000000000a72292819cc9800000000005f301cea3d1148000000000000009ea090a02

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `932` pass. -/
theorem node0932_first : firstCheck 932 node0932 = true := by
  cega

/-- The fields `13` to `24` of the node `932` pass. -/
theorem node0932_second : fieldsCheck 13 12 932 node0932 = true := by
  cega

/-- The stored value of the node `933`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0933 : ℕ :=
  consChunk 288 0x800000000000e8ebf8e4a5a4800000000003646fbb9c22ba7ffffffffffc4c20f867e2d6 <|
  consChunk 288 0x80000000000084f67664f1737fffffffffff25a963825edd7fffffffffff20ccf3d046bd <|
  consChunk 288 0x7fffffffffff96f706f01334800000000000303e2d097eaa7fffffffffff901d0a9ca92d <|
  consChunk 288 0x800000000000163630c64e9e7fffffffffffac34f155e9838000000000002e1929d18fd6 <|
  consChunk 288 0x7fffffffffffc7290763a9017fffffffffffe49a7fae94fa8000000000000bec90474117 <|
  consChunk 288 0x8000000000000803473e0ef980000000000020308828d5807ffffffffffff9d66f2ff743 <|
  consChunk 288 0x80000000000003fe6f0f3f6d8000000000001b12d5d354c27fffffffffffeedde172e6b1 <|
  consChunk 288 0x7ffffffffffff7b7027aab797ffffffffffff1d73e04f01d7fffffffffffe609b64a5c78 <|
  consChunk 288 0x80000000014ea93855c737458000000001b2e68e6eff5f087fffffffffffff2eb18965c1 <|
  consChunk 288 0x80000000001d0ba6dcd3d1de8000000000523a3947ae423480000000009beeb9fd4ed942 <|
  consChunk 288 0x800000000051a602fae0f91b800000000002ba9e25c1d0ba800000000003e72efd01fc37 <|
  consChunk 288 0x800000000062b5e53e6cc88780000000003252c4940e216880000000001b9edfd0f2de64 <|
  consChunk 288 0x800000000002224ca54368a180000000001fd46fac23ad978000000000275264946ebc5e <|
  consChunk 288 0x80000000000238f7cfb16f4b800000000005b65c6cc8c7d58000000000248ddba09fc65c <|
  consChunk 288 0x80000000000764d0fe07e65880000000000371a60b5aba3580000000000f7bfa2fcac9ef <|
  consChunk 288 0x800000000006eca72a8acbee8000000000012333704179378000000000090fada3d9a749 <|
  consChunk 288 0x80000000000062c6cfc35335800000000004da4fe2bc6d018000000000033d4e57c52957 <|
  0x800000000000a70447dd733e800000000005f64d640ced018000000000000009f05c71b6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `933` pass. -/
theorem node0933_first : firstCheck 933 node0933 = true := by
  cega

/-- The fields `13` to `24` of the node `933` pass. -/
theorem node0933_second : fieldsCheck 13 12 933 node0933 = true := by
  cega

/-- The stored value of the node `934`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0934 : ℕ :=
  consChunk 288 0x800000000000e8d39bd6ffc180000000000361e5ef39bd2f7ffffffffffc4dc868632008 <|
  consChunk 288 0x80000000000083eb68c69d757fffffffffff257e65b3073d7fffffffffff21e2e741ba85 <|
  consChunk 288 0x7fffffffffff97ba9a5525788000000000002fdeab10e0957fffffffffff8f9bc96ac328 <|
  consChunk 288 0x800000000000155ae5397de17fffffffffffac3b9089d0f58000000000002e569c91b547 <|
  consChunk 288 0x7fffffffffffc6bace354f637fffffffffffe4d781e601ca8000000000000c0568a8ec90 <|
  consChunk 288 0x8000000000000861fa64ba308000000000001f9eeb573ced7ffffffffffffa3103d29a00 <|
  consChunk 288 0x80000000000003ad08b3b9498000000000001bdf44e45b587fffffffffffef0cf1129721 <|
  consChunk 288 0x7ffffffffffff72c403ac1b17ffffffffffff1b1382d008d7fffffffffffe6c081ef7af0 <|
  consChunk 288 0x8000000001510caa301813858000000001b65426f8e1ddc87ffffffffffffec4f52bf643 <|
  consChunk 288 0x80000000001e62320b8581ff800000000053eccce7031d9980000000009d88f22b6df84a <|
  consChunk 288 0x800000000052e25013a22bc3800000000002e721e708ded18000000000046a97b269b9e3 <|
  consChunk 288 0x800000000063822cde0ac9ea80000000003118bdfe97d12380000000001a68108f945cb0 <|
  consChunk 288 0x80000000000246b2345e0faf80000000001f4979bc083a3680000000002a408f454834ba <|
  consChunk 288 0x8000000000028840ac7eef2d800000000005e4cb7db9ac23800000000025e1cbf3433b5e <|
  consChunk 288 0x8000000000082ec77d6df637800000000003872ad1df464c80000000000fee4cc657df63 <|
  consChunk 288 0x8000000000071ecba933c1ab80000000000105e5904994708000000000092c698003f90b <|
  consChunk 288 0x800000000000628b8512aeec800000000004f63b4f3d90a2800000000002c56f9b6bd939 <|
  0x800000000000a6ebcdd89095800000000005f943567751b38000000000000009f5f52e9b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `934` pass. -/
theorem node0934_first : firstCheck 934 node0934 = true := by
  cega

/-- The fields `13` to `24` of the node `934` pass. -/
theorem node0934_second : fieldsCheck 13 12 934 node0934 = true := by
  cega

/-- The stored value of the node `935`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0935 : ℕ :=
  consChunk 288 0x800000000000e88e0c5e6bed8000000000035e7950a870857ffffffffffc5040b9793833 <|
  consChunk 288 0x80000000000082bdb365e1a37fffffffffff258329a83d5d7fffffffffff233706e52ac8 <|
  consChunk 288 0x7fffffffffff9897989b42a88000000000002f72f91ad1da7fffffffffff8f34c5f894f0 <|
  consChunk 288 0x800000000000147a04f1ece17fffffffffffac57818cfa298000000000002e890d94a68d <|
  consChunk 288 0x7fffffffffffc65d5f6702577fffffffffffe51b245112ce8000000000000c1de15d3d23 <|
  consChunk 288 0x80000000000008bb5eba67868000000000001f0631fcd0ab7ffffffffffffa8e82511bce <|
  consChunk 288 0x8000000000000357a2d09dde8000000000001ca3bbc3ccbd7fffffffffffef404a4e4b99 <|
  consChunk 288 0x7ffffffffffff6a08384950f7ffffffffffff192b9efef9b7fffffffffffe77e847cdd5a <|
  consChunk 288 0x800000000153b1ab2d3db8eb8000000001ba1cb9db1a421d7ffffffffffffe5cecfa5fca <|
  consChunk 288 0x80000000001fc6cddc11a6bb800000000055b24588caa9ce80000000009f3e8ad384c5c1 <|
  consChunk 288 0x8000000000541427159de5808000000000032101dd89df96800000000004fb4236fe7d64 <|
  consChunk 288 0x80000000006434e1fe7ee7ea80000000002fd6ff7fc68fc180000000001933a9c8a417c6 <|
  consChunk 288 0x8000000000026ccb0a420aba80000000001eb448eb19581280000000002d493324d6ca2b <|
  consChunk 288 0x800000000002de70dd50886f8000000000061da6db11c8e080000000002729ca97eee64c <|
  consChunk 288 0x800000000009090eafa386e68000000000039e71cf55c1e880000000001058727cc62850 <|
  consChunk 288 0x8000000000074d3d2891b0ea800000000000f562f3c671f1800000000009511959d3f18a <|
  consChunk 288 0x80000000000062385f4e317d800000000005116cad68e28580000000000255e40063892d <|
  0x800000000000a6e762fc02cd800000000005fb9f8111b9848000000000000009fad3f787

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `935` pass. -/
theorem node0935_first : firstCheck 935 node0935 = true := by
  cega

/-- The fields `13` to `24` of the node `935` pass. -/
theorem node0935_second : fieldsCheck 13 12 935 node0935 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
