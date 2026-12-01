/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0466
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3824` to `3831` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3824` to `3831`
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

* `node3824` to `node3831`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3824_first`, `_second` to `node3831_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3824`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3824 : ℕ :=
  consChunk 288 0x7ffffffffffffce3702d41627ffffffffffffc6779963f76800000000000039ddaa60f14 <|
  consChunk 288 0x7ffffffffffffe8668ff7e8780000000000001da6e53ba12800000000000025ef862d883 <|
  consChunk 288 0x80000000000000db33be5bf67fffffffffffffa38432313f80000000000001174e95c7d5 <|
  consChunk 288 0x7fffffffffffffc261cae02180000000000000749d7475257fffffffffffff5d40c289a0 <|
  consChunk 288 0x80000000000000512a800fbb80000000000000513483408e7fffffffffffffa99c4f683e <|
  consChunk 288 0x80000000000000152f82a2307fffffffffffffaf2f945bf07fffffffffffffe6484cbbe5 <|
  consChunk 288 0x800000000000000e92ceff197fffffffffffffd361ad2d8c8000000000000037caf131f6 <|
  consChunk 288 0x800000000000002055fd81378000000000000006df5e5bd4800000000000002f1afac9af <|
  consChunk 288 0x800000044cb4dcf9e9e84cdb800000042f40fb198b13aa717ffffffffffffffdafc3ec8f <|
  consChunk 288 0x800000018505d265c6007746800000023dc777af8ce6958a800000037c564c427e75742e <|
  consChunk 288 0x80000000122e443339be790e80000000a1e0764e647edd9e800000010ed310a8147d30c9 <|
  consChunk 288 0x800000001dc555688cd5f47b800000003c3f73b99bda95d180000000698bda6828149642 <|
  consChunk 288 0x8000000006726f20593b9a51800000000f424e5f0c269856800000000931536407390b76 <|
  consChunk 288 0x8000000009ced711f7d53c428000000000d26ca84268f874800000000ba6cf060f8212d1 <|
  consChunk 288 0x80000000037b009e50cb0704800000000584dab03e948cfd800000000132c54fe64b7b28 <|
  consChunk 288 0x80000000006bbb91ee21a81c8000000004b274cfe19d383b8000000000adf24b8370d56a <|
  consChunk 288 0x80000000000000001a455e42800000000041bf48e52cfaa68000000002ecad12b9e1d171 <|
  0x80000000000788761d94269c80000000000787b87d9ef5a9800000000000000001aa3786

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3824` pass. -/
theorem node3824_first : firstCheck 3824 node3824 = true := by
  cega

/-- The fields `13` to `24` of the node `3824` pass. -/
theorem node3824_second : fieldsCheck 13 12 3824 node3824 = true := by
  cega

/-- The stored value of the node `3825`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3825 : ℕ :=
  consChunk 288 0x7ffffffffffffce129b84efd7ffffffffffffc658fac5bd9800000000000039f6a003730 <|
  consChunk 288 0x7ffffffffffffe846397fe3f80000000000001dca36d32438000000000000261443a4429 <|
  consChunk 288 0x80000000000000dc93a917247fffffffffffffa2f49570bf8000000000000118f81057dd <|
  consChunk 288 0x7fffffffffffffc1eda07511800000000000007559c39aea7fffffffffffff5c310e4836 <|
  consChunk 288 0x80000000000000519f9e80a9800000000000005145de80997fffffffffffffa9155f28cf <|
  consChunk 288 0x80000000000000154ba8b60c7fffffffffffffaebbc4b8987fffffffffffffe638bd237d <|
  consChunk 288 0x800000000000000edcd108ab7fffffffffffffd32170a3e2800000000000003845a740a7 <|
  consChunk 288 0x80000000000000208e994b9480000000000000072811e42b800000000000002f77ab8b67 <|
  consChunk 288 0x8000000448ce02f8536f889b800000042b5293d3dc19d2c47ffffffffffffffd6f199d42 <|
  consChunk 288 0x80000001840531faac78f8d7800000023c0d5bf3241b253580000003795e8c50b6e831be <|
  consChunk 288 0x80000000122bffa0ca862edb80000000a1b81ff0af6036a6800000010e4cf45f6bc5284f <|
  consChunk 288 0x800000001de20dd66e896868800000003c6154e5598a04df800000006997e3f23622591e <|
  consChunk 288 0x80000000066bc288590016f0800000000f57e7252ed7593380000000093dc7b813124905 <|
  consChunk 288 0x8000000009cfac32544e5d5a8000000000d23acdda5e48ee800000000bb39f266a3ecf9b <|
  consChunk 288 0x80000000037b56bd6aeb78c380000000058129224b0b90db800000000136de5b860cda39 <|
  consChunk 288 0x80000000006cba10676d6e248000000004abf88926ccbf288000000000ae10df55eb4353 <|
  consChunk 288 0x80000000000000001a2334d4800000000042e39378eb6fc28000000002e508fd149a251f <|
  0x80000000000780096ec46ff78000000000077f4bdf613fb3800000000000000001a876c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3825` pass. -/
theorem node3825_first : firstCheck 3825 node3825 = true := by
  cega

/-- The fields `13` to `24` of the node `3825` pass. -/
theorem node3825_second : fieldsCheck 13 12 3825 node3825 = true := by
  cega

/-- The stored value of the node `3826`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3826 : ℕ :=
  consChunk 288 0x7ffffffffffffcdefdb7874b7ffffffffffffc63c35eee8d80000000000003a0dc299fb7 <|
  consChunk 288 0x7ffffffffffffe826a92418380000000000001dec8774e8980000000000002637b78b1a6 <|
  consChunk 288 0x80000000000000dded53b6317fffffffffffffa267bd268d800000000000011a98e020a5 <|
  consChunk 288 0x7fffffffffffffc17ac68d1280000000000000761357d4cf7fffffffffffff5b2593f99a <|
  consChunk 288 0x8000000000000052131b74c080000000000000515412f50f7fffffffffffffa8901901d0 <|
  consChunk 288 0x800000000000001568adc7c47fffffffffffffae4a61ab187fffffffffffffe62b4c0c8a <|
  consChunk 288 0x800000000000000f254998da7fffffffffffffd2e13689398000000000000038bdcf983e <|
  consChunk 288 0x8000000000000020c79f037580000000000000076fc993a5800000000000002fd424f93b <|
  consChunk 288 0x8000000444e36b81d081b8818000000427607ad9bbe7b8787ffffffffffffffd2e9c68c2 <|
  consChunk 288 0x8000000183023ea8051b0e49800000023a50e1eab2b417a9800000037663c4ebcdbe19f6 <|
  consChunk 288 0x80000000122975403f3342e680000000a18da2d517c518d9800000010dc45d8f850f55dd <|
  consChunk 288 0x800000001dfe6f7265ce40c0800000003c8229a75d669bad8000000069a22141345983e5 <|
  consChunk 288 0x80000000066507b2bce9c746800000000f6d9d260f2a836880000000094a320e23fe75a9 <|
  consChunk 288 0x8000000009d0bc73db7f50218000000000d2096573707fd4800000000bc0b7b798c3d07c <|
  consChunk 288 0x80000000037c0b323b3608c880000000057d7d99cd5f1fb280000000013b260736e252b5 <|
  consChunk 288 0x80000000006da6f333b90b5b8000000004a5e01e23e255ca8000000000ae1d04dbd39b44 <|
  consChunk 288 0x80000000000000001a00c110800000000044004837972d108000000002dd9354edb76f42 <|
  0x8000000000077797445940e980000000000776d9c9586cc4800000000000000001a6b338

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3826` pass. -/
theorem node3826_first : firstCheck 3826 node3826 = true := by
  cega

/-- The fields `13` to `24` of the node `3826` pass. -/
theorem node3826_second : fieldsCheck 13 12 3826 node3826 = true := by
  cega

/-- The stored value of the node `3827`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3827 : ℕ :=
  consChunk 288 0x7ffffffffffffcdcec09752b7ffffffffffffc62148348fb80000000000003a2314fa391 <|
  consChunk 288 0x7ffffffffffffe807de1c93f80000000000001e0dd81d9d080000000000002659e348a15 <|
  consChunk 288 0x80000000000000df40c928cf7fffffffffffffa1dda570f6800000000000011c310fb28b <|
  consChunk 288 0x7fffffffffffffc10937f5ae8000000000000076ca3a3e507fffffffffffff5a1e490204 <|
  consChunk 288 0x800000000000005284fd085580000000000000515f22dc5b7fffffffffffffa80c7537a9 <|
  consChunk 288 0x800000000000001586998f817fffffffffffffaddb6a05397fffffffffffffe61ffde163 <|
  consChunk 288 0x800000000000000f6c28f9797fffffffffffffd2a0f7ad878000000000000039336180b6 <|
  consChunk 288 0x8000000000000021011757b08000000000000007b66fc1718000000000000030306a1ca9 <|
  consChunk 288 0x8000000440f5738591dc6c9880000004236b050c51259a687ffffffffffffffcee648fa0 <|
  consChunk 288 0x8000000181fd3273cfb70a648000000238924facf9d23b968000000373664edcef171450 <|
  consChunk 288 0x800000001226a86f0591214280000000a1611d13f49bfa99800000010d397b3f3ca67bd8 <|
  consChunk 288 0x800000001e1a7b1ad2b0e257800000003ca1f8902e0bcb228000000069aaa3ef4c824bab <|
  consChunk 288 0x80000000065e3e652f5fb393800000000f836f68d91a2d6280000000095692213211913d <|
  consChunk 288 0x8000000009d2072b5bd1850f8000000000d1d84facbbbeab800000000bce17f29c53b110 <|
  consChunk 288 0x80000000037d1de98a4493ab800000000579d7fe2852d6cb80000000013f9c577448c7b8 <|
  consChunk 288 0x80000000006e811f40f091298000000004a02d479a3438a38000000000ae16636bb96bb8 <|
  consChunk 288 0x800000000000000019de03688000000000451442b070cfa98000000002d64fb4c3f013a9 <|
  0x8000000000076f204974c06f8000000000076e62e6a0bb0b800000000000000001a4eced

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3827` pass. -/
theorem node3827_first : firstCheck 3827 node3827 = true := by
  cega

/-- The fields `13` to `24` of the node `3827` pass. -/
theorem node3827_second : fieldsCheck 13 12 3827 node3827 = true := by
  cega

/-- The stored value of the node `3828`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3828 : ℕ :=
  consChunk 288 0x7ffffffffffffcdaf4be08197ffffffffffffc608322d41e80000000000003a3696d5bb3 <|
  consChunk 288 0x7ffffffffffffe7e9d9b8da680000000000001e2e27763078000000000000267ac5a0702 <|
  consChunk 288 0x80000000000000e08dfb4d237fffffffffffffa156543648800000000000011dc08d781a <|
  consChunk 288 0x7fffffffffffffc098f9819f80000000000000777e638f1e7fffffffffffff591b37dcd3 <|
  consChunk 288 0x8000000000000052f53d4a5c8000000000000051670e0d3e7fffffffffffffa78a79b02f <|
  consChunk 288 0x8000000000000015a56c11697fffffffffffffad6ee52ab57fffffffffffffe616d3fc8a <|
  consChunk 288 0x800000000000000fb161d1167fffffffffffffd260b5c1ea8000000000000039a65153d2 <|
  consChunk 288 0x80000000000000213b05512f8000000000000007fbf19c0c80000000000000308c7692c7 <|
  consChunk 288 0x800000043d0442a4f90254ae800000041f72559fb0e1d33d7ffffffffffffffcae881ed0 <|
  consChunk 288 0x8000000180f62db2cf5a7a8b8000000236d1c8cffa69606680000003706652bba4da2479 <|
  consChunk 288 0x8000000012239b2de630116d80000000a132a0bf2db5d28e800000010cac694fa54f0829 <|
  consChunk 288 0x800000001e362f5dd4bd9903800000003cc0c38b4e08595d8000000069b1758a85c67228 <|
  consChunk 288 0x8000000006576673ec631312800000000f995bc03353ff61800000000962e6efe45fc7eb <|
  consChunk 288 0x8000000009d38ae7c5e5faca8000000000d1a7d779da964b800000000bdbbe095a961edf <|
  consChunk 288 0x80000000037e8e703ffdac0e800000000576383b75a3d6448000000001444168deaa2108 <|
  consChunk 288 0x80000000006f47b2a27582d480000000049ae13b960eef2e8000000000adfcf32e2685fe <|
  consChunk 288 0x800000000000000019bafc568000000000461e6ca231d39c8000000002cf416d320423fe <|
  0x80000000000766a4dbe7e4a780000000000765e795052298800000000000000001a323eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3828` pass. -/
theorem node3828_first : firstCheck 3828 node3828 = true := by
  cega

/-- The fields `13` to `24` of the node `3828` pass. -/
theorem node3828_second : fieldsCheck 13 12 3828 node3828 = true := by
  cega

/-- The stored value of the node `3829`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3829 : ℕ :=
  consChunk 288 0x7ffffffffffffcd91816c8167ffffffffffffc5f0f7b0dc780000000000003a4844bb5dc <|
  consChunk 288 0x7ffffffffffffe7cc9f6bc1880000000000001e4d71ca6ee8000000000000269a5aacb16 <|
  consChunk 288 0x80000000000000e1d4c207927fffffffffffffa0d1d976a2800000000000011f472ae47c <|
  consChunk 288 0x7fffffffffffffc02a1a903780000000000000782fbb52d47fffffffffffff581c8105f2 <|
  consChunk 288 0x800000000000005363c9ab7f80000000000000516bd2437a7fffffffffffffa70a3aaa74 <|
  consChunk 288 0x8000000000000015c51d07627fffffffffffffad04e331c87fffffffffffffe60fcc251e <|
  consChunk 288 0x800000000000000ff4e9a5117fffffffffffffd2207bb705800000000000003a1690d866 <|
  consChunk 288 0x800000000000002175667b438000000000000008403fa53e8000000000000030e83e9187 <|
  consChunk 288 0x80000004390fbdc7a651d8a8800000041b7651b725dc065e7ffffffffffffffc6f1a8802 <|
  consChunk 288 0x800000017fed2ffb91490fce80000002350f4566c6550af2800000036d63bcbc71586370 <|
  consChunk 288 0x8000000012204da90f5d30f280000000a1022ff74e0f612c800000010c1d2ad2646d407f <|
  consChunk 288 0x800000001e518767612a6843800000003cde85eb5a48372a8000000069b6949e7a235498 <|
  consChunk 288 0x8000000006507fc426d73648800000000faf5e2b1cc6b4c580000000096f2e5e376e47bf <|
  consChunk 288 0x8000000009d54537c0e0983c8000000000d178bf64434e5b800000000be9a6b5d85ca1e3 <|
  consChunk 288 0x8000000003805bd1f55b2a818000000005729e4596f808f28000000001491560c2538923 <|
  consChunk 288 0x80000000006ffa18464c1bc8800000000495fc939526fab98000000000add11166e09b8d <|
  consChunk 288 0x80000000000000001997ac5f8000000000471dcb63312f758000000002c86b79aa035c13 <|
  0x8000000000075e24f9c1b55c8000000000075d67d28e9466800000000000000001a1583c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3829` pass. -/
theorem node3829_first : firstCheck 3829 node3829 = true := by
  cega

/-- The fields `13` to `24` of the node `3829` pass. -/
theorem node3829_second : fieldsCheck 13 12 3829 node3829 = true := by
  cega

/-- The stored value of the node `3830`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3830 : ℕ :=
  consChunk 288 0x7ffffffffffffcd7567c196e7ffffffffffffc5db9f206e480000000000003a5818c9ec3 <|
  consChunk 288 0x7ffffffffffffe7b0345f77c80000000000001e6bb184833800000000000026b89c6db18 <|
  consChunk 288 0x80000000000000e314e0037b7fffffffffffffa0504d69bb8000000000000120c4a1f53c <|
  consChunk 288 0x7fffffffffffffbfbcb34ad08000000000000078de1adc4f7fffffffffffff5722571950 <|
  consChunk 288 0x8000000000000053d085244f80000000000000516d6beaa37fffffffffffffa68bd85b80 <|
  consChunk 288 0x8000000000000015e59d00b07fffffffffffffac9d7b23e37fffffffffffffe60ae0c3e4 <|
  consChunk 288 0x800000000000001036b8d5ea7fffffffffffffd1e05c38ee800000000000003a84103564 <|
  consChunk 288 0x8000000000000021b03416598000000000000008834d929a800000000000003143b0645e <|
  consChunk 288 0x800000043517884558f2707f800000041776a195bd95f88e7ffffffffffffffc302cb89c <|
  consChunk 288 0x800000017ee2183fd523031e80000002334a927cbb715b17800000036a5e3dad9424c956 <|
  consChunk 288 0x80000000121cbe2806993bf080000000a0cfbc8696b73736800000010b8ba9d0f975d990 <|
  consChunk 288 0x800000001e6c7aad0461c074800000003cfb33eec72d971e8000000069b9f43242a5de47 <|
  consChunk 288 0x8000000006498a4a68161dc7800000000fc57096acb535a880000000097b65137c1edeff <|
  consChunk 288 0x8000000009d732a3f44088c38000000000d14c32c4394ead800000000bf7cd15d5d3f5b2 <|
  consChunk 288 0x800000000382848f9f23ad0580000000056f0a17a2bd8b8380000000014e185936ebf22d <|
  consChunk 288 0x800000000070980e7c95c7758000000004917f49d356018d8000000000ad9381b9cbb615 <|
  consChunk 288 0x80000000000000001974141380000000004811881c1b68748000000002c1d07e0feb917d <|
  0x80000000000755a04047b3d680000000000754e33c7c658e8000000000000000019f89eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3830` pass. -/
theorem node3830_first : firstCheck 3830 node3830 = true := by
  cega

/-- The fields `13` to `24` of the node `3830` pass. -/
theorem node3830_second : fieldsCheck 13 12 3830 node3830 = true := by
  cega

/-- The stored value of the node `3831`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3831 : ℕ :=
  consChunk 288 0x7ffffffffffffcd5b069f4af7ffffffffffffc5c8301f31980000000000003a660bec2e8 <|
  consChunk 288 0x7ffffffffffffe7949ea9c3f80000000000001e88e011d63800000000000026d583cf762 <|
  consChunk 288 0x80000000000000e44e0c0d417fffffffffffff9fd1ccd44c8000000000000122389fcce1 <|
  consChunk 288 0x7fffffffffffffbf50e0fcd6800000000000007989534c0c7fffffffffffff562cf705ff <|
  consChunk 288 0x80000000000000543b4c983f80000000000000516bd739fa7fffffffffffffa60f79f812 <|
  consChunk 288 0x800000000000001606d7f7ab7fffffffffffffac38c7c1ab7fffffffffffffe60809c522 <|
  consChunk 288 0x800000000000001076ca17267fffffffffffffd1a06e9ec8800000000000003aeebf46f1 <|
  consChunk 288 0x8000000000000021eb650f7f8000000000000008c5119ad380000000000000319eb70b77 <|
  consChunk 288 0x80000004311b135d51ce5294800000041372bf185dea1ca67ffffffffffffffbf1cda846 <|
  consChunk 288 0x800000017dd4ac09f62d6b2f8000000231835bf3ae73f12480000003675558e71199111d <|
  consChunk 288 0x800000001218e969c0d5db5c80000000a09b2b1d781e0e6f800000010af7bc965790c2c4 <|
  consChunk 288 0x800000001e86fd6c99dd16fc800000003d16bbdce8b14bd08000000069bb7ddca6422bfb <|
  consChunk 288 0x800000000642860550f8f3d7800000000fdb8b0fd6069013800000000987869d32b38696 <|
  consChunk 288 0x8000000009d94edf6d685c188000000000d1239e231ac2f5800000000c062adb42142b3b <|
  consChunk 288 0x80000000038506afea096fd380000000056b7bafca119bc78000000001534a4cafbce389 <|
  consChunk 288 0x800000000071219e61da2ac880000000048d68ce528c992d8000000000ad455b8e47f87c <|
  consChunk 288 0x800000000000000019503405800000000048f8f0c16550738000000002bb72cd6e151c16 <|
  0x8000000000074d15f711da608000000000074c591a6057e98000000000000000019db900

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3831` pass. -/
theorem node3831_first : firstCheck 3831 node3831 = true := by
  cega

/-- The fields `13` to `24` of the node `3831` pass. -/
theorem node3831_second : fieldsCheck 13 12 3831 node3831 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
