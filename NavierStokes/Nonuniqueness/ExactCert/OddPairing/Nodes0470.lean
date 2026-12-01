/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0458
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3760` to `3767` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3760` to `3767`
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

* `node3760` to `node3767`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3760_first`, `_second` to `node3767_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3760`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3760 : ℕ :=
  consChunk 288 0x7ffffffffffffe3dec4b26927ffffffffffffdc8f35481918000000000000253120c2731 <|
  consChunk 288 0x7fffffffffffff5c85a5b0bd80000000000000db5db5102b8000000000000134c9ddf5f8 <|
  consChunk 288 0x800000000000005af4333c2d7fffffffffffffd985f20d7780000000000000739e7fad11 <|
  consChunk 288 0x7fffffffffffffe71280009e800000000000003465c8856c7fffffffffffffbbb5374c70 <|
  consChunk 288 0x80000000000000285428d3e080000000000000341a8ce38a7fffffffffffffd5f58adb08 <|
  consChunk 288 0x8000000000000010cbb79eb57fffffffffffffdd0b0ce7d97ffffffffffffff841b4ef1b <|
  consChunk 288 0x7ffffffffffffffad5ad8c777fffffffffffffe85630a4a2800000000000000c14bc314e <|
  consChunk 288 0x800000000000000f146295e87ffffffffffffffa455faec78000000000000012f7b5b4c0 <|
  consChunk 288 0x800000052d649029cb89361180000005134132cc8e2f18b280000000000000033584023a <|
  consChunk 288 0x80000001adf5b3fbc66c11d080000002960eb95fd1210362800000042299f51307671cca <|
  consChunk 288 0x8000000010bbde4c89d0eb26800000009ac8d8ebc8f9cf09800000011932d60adf46e2d2 <|
  consChunk 288 0x800000001791ca9881176a1280000000305ac13bf31e2c9a800000005bb90a327d5294b7 <|
  consChunk 288 0x8000000007b9689e95bc7d86800000000d180112f574ba618000000007258ee83852fb1c <|
  consChunk 288 0x800000000c0ca7bd85486f468000000000a6591b5e227d20800000000c375897e39fbad1 <|
  consChunk 288 0x8000000005c2aa2a7927d70980000000065618c8f06a96238000000001abc9733866347d <|
  consChunk 288 0x80000000001fab8f8e9f26d28000000006d678eab6ca0244800000000060433adf5d5ae5 <|
  consChunk 288 0x800000000000000020739a0980000000000a6a9fb3ae84c3800000000385ef71730b8f55 <|
  0x8000000000096bf60772e92d8000000000096b57cb33bd788000000000000000020b52ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3760` pass. -/
theorem node3760_first : firstCheck 3760 node3760 = true := by
  cega

/-- The fields `13` to `24` of the node `3760` pass. -/
theorem node3760_second : fieldsCheck 13 12 3760 node3760 = true := by
  cega

/-- The stored value of the node `3761`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3761 : ℕ :=
  consChunk 288 0x7ffffffffffffe35d727fe747ffffffffffffdc0418b062d800000000000025b766cf8ed <|
  consChunk 288 0x7fffffffffffff58342adc4f80000000000000e0ba8666a4800000000000013b5f0ad7c0 <|
  consChunk 288 0x800000000000005d5fcad8b37fffffffffffffd87caeed9e8000000000000076cc03828e <|
  consChunk 288 0x7fffffffffffffe66bbd476b800000000000003595853da97fffffffffffffb9f7346af0 <|
  consChunk 288 0x800000000000002925a6699c8000000000000034e44bf2b07fffffffffffffd520975d10 <|
  consChunk 288 0x8000000000000010ef701ea77fffffffffffffdc1969ed6f7ffffffffffffff7d9272fdd <|
  consChunk 288 0x7ffffffffffffffb00c4c5bc7fffffffffffffe7d58fc5ee800000000000000cd70df805 <|
  consChunk 288 0x800000000000000f733cc8417ffffffffffffffa3db6f10680000000000000138837278d <|
  consChunk 288 0x800000052a2c9bcd603d5500800000050ff171bb5eccd36680000000000000035a27d547 <|
  consChunk 288 0x80000001adb55021312da48580000002950c0fbcb911d354800000042057c562f544d5ac <|
  consChunk 288 0x8000000010c766cf217f0b8f800000009b1c01d04a00cc1b800000011963723a19a50dd1 <|
  consChunk 288 0x80000000179b49b59fc0a4a68000000030838ddd4d3d9817800000005c04d5bffa0f41ed <|
  consChunk 288 0x8000000007b59b828d8810fa800000000d0f2512b2953ccf80000000072602a5a6ceaaaa <|
  consChunk 288 0x800000000bfc9702c0a7f2428000000000a7f07634e3e028800000000c251b94c3402cee <|
  consChunk 288 0x8000000005b88cd5f6b19906800000000654faf0b99eb4e48000000001a5640b76a864bc <|
  consChunk 288 0x80000000002060a426d7786d8000000006d86f1142f9950f8000000000614d2bb958d098 <|
  consChunk 288 0x80000000000000002062ad9a80000000000ad2d415a78cb780000000038e71d33d7e49ff <|
  0x80000000000965494832914680000000000964a9f2224f0480000000000000000207dfba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3761` pass. -/
theorem node3761_first : firstCheck 3761 node3761 = true := by
  cega

/-- The fields `13` to `24` of the node `3761` pass. -/
theorem node3761_second : fieldsCheck 13 12 3761 node3761 = true := by
  cega

/-- The stored value of the node `3762`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3762 : ℕ :=
  consChunk 288 0x7ffffffffffffe2dd37699f77ffffffffffffdb7a581ba938000000000000263c42f6fbc <|
  consChunk 288 0x7fffffffffffff53e77aea7480000000000000e60fb389598000000000000141e8801bec <|
  consChunk 288 0x800000000000005fc9dd30477fffffffffffffd7742efa378000000000000079f6ed1e6b <|
  consChunk 288 0x7fffffffffffffe5c55e818c8000000000000036c46279c07fffffffffffffb83a20962e <|
  consChunk 288 0x8000000000000029f5818c9b8000000000000035abdbfde47fffffffffffffd44cbbe6e5 <|
  consChunk 288 0x800000000000001111a8e3017fffffffffffffdb2960a5be7ffffffffffffff770c7797f <|
  consChunk 288 0x7ffffffffffffffb2dcdc08e7fffffffffffffe756e8f9c4800000000000000d99b21b6d <|
  consChunk 288 0x800000000000000fd188d02f7ffffffffffffffa381c6ba2800000000000001417c3bd44 <|
  consChunk 288 0x8000000526f38c7c2bafd7bd800000050ca1112cab0c20f480000000000000037d879424 <|
  consChunk 288 0x80000001ad71f36b356d703880000002940697aafe49311f800000041e137f314968fc4e <|
  consChunk 288 0x8000000010d2db71d3b64f45800000009b6e28a99d94f943800000011991ae4a016acadd <|
  consChunk 288 0x8000000017a58c55d34359518000000030ad2c6241b0712d800000005c50d2c8dfbf11a3 <|
  consChunk 288 0x8000000007b1c601b277e0a3800000000d06e73bb6d3c93f800000000726c71d72c719f7 <|
  consChunk 288 0x800000000bec8b3b9b4407e08000000000a9871a8719dad6800000000c134ae5c442a209 <|
  consChunk 288 0x8000000005ae18544bfd46c7800000000653bd06ec8e183880000000019f08afcfd02365 <|
  consChunk 288 0x80000000002118a6e8acca788000000006d9caf233e1e2b58000000000625c80e4787c5f <|
  consChunk 288 0x80000000000000002051988e80000000000b4174907a4e0e800000000396b234ed0712c5 <|
  0x8000000000095e96487523838000000000095df5de280395800000000000000002046b92

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3762` pass. -/
theorem node3762_first : firstCheck 3762 node3762 = true := by
  cega

/-- The fields `13` to `24` of the node `3762` pass. -/
theorem node3762_second : fieldsCheck 13 12 3762 node3762 = true := by
  cega

/-- The stored value of the node `3763`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3763 : ℕ :=
  consChunk 288 0x7ffffffffffffe25e1bf7a067ffffffffffffdaf1fc48f41800000000000026bfacfdc02 <|
  consChunk 288 0x7fffffffffffff4f9ff0fe2780000000000000eb5cd445ba800000000000014865c72f58 <|
  consChunk 288 0x8000000000000062322f38597fffffffffffffd66c8a9cf8800000000000007d1ef3b8f4 <|
  consChunk 288 0x7fffffffffffffe51f7267088000000000000037f244550b7fffffffffffffb67e271a1b <|
  consChunk 288 0x800000000000002ac3ad11568000000000000036713017fa7fffffffffffffd37a08a086 <|
  consChunk 288 0x8000000000000011326145df7fffffffffffffda3b01bb967ffffffffffffff7089e5896 <|
  consChunk 288 0x7ffffffffffffffb5cc8e5507fffffffffffffe6da4857bc800000000000000e5c98a49a <|
  consChunk 288 0x80000000000000102f329c487ffffffffffffffa349d69018000000000000014a647cb92 <|
  consChunk 288 0x8000000523b948e699c0920080000005094ff5b0899f31e580000000000000039f8ceb74 <|
  consChunk 288 0x80000001ad2b96f81eedcd588000000292fe49358d3157e2800000041bcd12116e9a165c <|
  consChunk 288 0x8000000010de3ad30c1bf1d6800000009bbf42cc2bc718598000000119bd80839af1e40a <|
  consChunk 288 0x8000000017b090d3fa5640b38000000030d79785dcf68293800000005c9cf7a04c672bee <|
  consChunk 288 0x8000000007ade7f51062cbfc800000000cff4862ef593cc7800000000727dc2b5214b023 <|
  consChunk 288 0x800000000bdc8860afb5282b8000000000ab1c8cfc051ccd800000000c01e98cb8104260 <|
  consChunk 288 0x8000000005a3515cbdcce6058000000006525f9adf628b21800000000198b99cf7a8d78b <|
  consChunk 288 0x800000000021d36d00470d348000000006da8c64b36b0eb2800000000063713a1be032c8 <|
  consChunk 288 0x80000000000000002040592780000000000bb60d4d7b974b80000000039eac363d2a38cf <|
  0x80000000000957dcf3d8a1ba800000000009573b7ada79d780000000000000000200f685

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3763` pass. -/
theorem node3763_first : firstCheck 3763 node3763 = true := by
  cega

/-- The fields `13` to `24` of the node `3763` pass. -/
theorem node3763_second : fieldsCheck 13 12 3763 node3763 = true := by
  cega

/-- The stored value of the node `3764`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3764 : ℕ :=
  consChunk 288 0x7ffffffffffffe1e02a8d9957ffffffffffffda6b0fe6b1e800000000000027419acdbc0 <|
  consChunk 288 0x7fffffffffffff4b5dfd5c5180000000000000f0a1694903800000000000014ed64fb646 <|
  consChunk 288 0x8000000000000064987565627fffffffffffffd565e09d01800000000000008043bc6b8a <|
  consChunk 288 0x7fffffffffffffe47a0ea0c680000000000000391f03b14e7fffffffffffffb4c3817f2f <|
  consChunk 288 0x800000000000002b9013dbb88000000000000037343a5ca67fffffffffffffd2a897107e <|
  consChunk 288 0x80000000000000115193cdd87fffffffffffffd94e62e8ae7ffffffffffffff6a0b1f0a6 <|
  consChunk 288 0x7ffffffffffffffb8db7ced17fffffffffffffe65fbeb743800000000000000f1fb0368d <|
  consChunk 288 0x80000000000000108c23d9f77ffffffffffffffa33487080800000000000001533ac56ea <|
  consChunk 288 0x80000005207d7929104b17ac8000000505fdc8e5000fba188000000000000003c02062bf <|
  consChunk 288 0x80000001ace21862c19f88798000000291f2f65037e25d3480000004198436a935a7704e <|
  consChunk 288 0x8000000010e9821f0d42dbb0800000009c0f38e61d3968558000000119e6cb0eeca2befa <|
  consChunk 288 0x8000000017bc527ec21a4d88800000003102c488a5ab5b9b800000005ce931ce04559a5a <|
  consChunk 288 0x8000000007aa0147f01148cf800000000cf84758b722f496800000000729409e337678bf <|
  consChunk 288 0x800000000bcc915bb2ce87df8000000000acb096c33a74e1800000000bf0f8b05368ccd1 <|
  consChunk 288 0x8000000005983bed704d398b800000000650e34c20dec4f68000000001927889f5315bb3 <|
  consChunk 288 0x80000000002290cd99e023388000000006dab318386453a98000000000648b61c1ca6e7d <|
  consChunk 288 0x8000000000000000202eedb980000000000c3024458072588000000003a65b6cf47375e4 <|
  0x800000000009511ce8998791800000000009507a666dc4f3800000000000000001fd80a5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3764` pass. -/
theorem node3764_first : firstCheck 3764 node3764 = true := by
  cega

/-- The fields `13` to `24` of the node `3764` pass. -/
theorem node3764_second : fieldsCheck 13 12 3764 node3764 = true := by
  cega

/-- The stored value of the node `3765`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3765 : ℕ :=
  consChunk 288 0x7ffffffffffffe1636dc243a7ffffffffffffd9e59dd1a3e800000000000027c20226802 <|
  consChunk 288 0x7fffffffffffff472213adda80000000000000f5dceff6f380000000000001553986235e <|
  consChunk 288 0x8000000000000066fc60d28d7fffffffffffffd46050fa88800000000000008364e9086f <|
  consChunk 288 0x7fffffffffffffe3d54a98c9800000000000003a4a76bed17fffffffffffffb30a6c84f7 <|
  consChunk 288 0x800000000000002c5a9f0cd78000000000000037f4ed5eaa7fffffffffffffd1d883139e <|
  consChunk 288 0x80000000000000116f39e1f77fffffffffffffd8639a806d7ffffffffffffff6390757e5 <|
  consChunk 288 0x7ffffffffffffffbc09c65b27fffffffffffffe5e75d63e5800000000000000fe2e7c412 <|
  consChunk 288 0x8000000000000010e846a76d7ffffffffffffffa342c20358000000000000015bfdaaa3f <|
  consChunk 288 0x800000051d3f9af5dc8b84b08000000502aa0ca7ef77fa978000000000000003df2a548b <|
  consChunk 288 0x80000001ac9541ec66ec6e538000000290e45696fccbcb7c8000000417388029c01fa772 <|
  consChunk 288 0x8000000010f4ad6dff9f5506800000009c5dea5a784355fd800000011a0d61a06e54c25c <|
  consChunk 288 0x8000000017c8ca54ff2e6b3c80000000312ea47b5fc8cdbd800000005d35683cc5a1fb0a <|
  consChunk 288 0x8000000007a611f1e8c0bea0800000000cf1e16dafdd8a7f80000000072af27a5b87c00f <|
  consChunk 288 0x800000000bbca8518a83b0278000000000ae433143fa2ca4800000000be0781f97aab81f <|
  consChunk 288 0x80000000058cdb8959178c4280000000064f48c78f9265c380000000018c46d1f4c85a92 <|
  consChunk 288 0x80000000002350a8f41cc0148000000006da3eb323f398d1800000000065ab10cba60081 <|
  consChunk 288 0x8000000000000000201d54a180000000000caf3e11ff655a8000000003adbb71b7d36c45 <|
  0x8000000000094a5599016a8a80000000000949b2132334d5800000000000000001fa0a03

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3765` pass. -/
theorem node3765_first : firstCheck 3765 node3765 = true := by
  cega

/-- The fields `13` to `24` of the node `3765` pass. -/
theorem node3765_second : fieldsCheck 13 12 3765 node3765 = true := by
  cega

/-- The stored value of the node `3766`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3766 : ℕ :=
  consChunk 288 0x7ffffffffffffe0e7eeacb0e7ffffffffffffd961af4a98f80000000000002840da569d1 <|
  consChunk 288 0x7fffffffffffff42ec98969480000000000000fb0ef6e700800000000000015b8eeaf046 <|
  consChunk 288 0x80000000000000695dad0d497fffffffffffffd35bf78d90800000000000008682279654 <|
  consChunk 288 0x7fffffffffffffe33139f756800000000000003b747a03667fffffffffffffb1531c8331 <|
  consChunk 288 0x800000000000002d233c8d8f8000000000000038b33d7e2a7fffffffffffffd109e363b5 <|
  consChunk 288 0x80000000000000118b4fcf6d7fffffffffffffd77abad4bc7ffffffffffffff5d1a4304d <|
  consChunk 288 0x7ffffffffffffffbf577c3427fffffffffffffe5713193c18000000000000010a6302a4c <|
  consChunk 288 0x8000000000000011438840fb7ffffffffffffffa3755d0ec80000000000000164abfff3e <|
  consChunk 288 0x8000000519ff1f1062a8948180000004ff543700bde906478000000000000003fc941185 <|
  consChunk 288 0x80000001ac44d700e8fa96dd800000028fd218ea530011708000000414e9760ccc3fbfc4 <|
  consChunk 288 0x8000000010ffb86037f9c439800000009cab32b671307c18800000011a31126d4ffa6f86 <|
  consChunk 288 0x8000000017d5f03dfd4c30c280000000315b2670780cb6d6800000005d817edffa6063c2 <|
  consChunk 288 0x8000000007a219ee7a0d6bbc800000000cec1343ac34b3ec80000000072cef6518898f55 <|
  consChunk 288 0x800000000baccf143d7638228000000000afd466438994da800000000bd06716ce8a6c35 <|
  consChunk 288 0x80000000058133978f4ff7d580000000064d90c27a11544280000000018625ada9b843e5 <|
  consChunk 288 0x80000000002412ef6d7adbd38000000006d92f05be92a989800000000066d06ec3b33f82 <|
  consChunk 288 0x8000000000000000200b8c4c80000000000d32e3f91eeb888000000003b4c7f44ba9471a <|
  0x80000000000943866b2baaa080000000000942e1e70d797e800000000000000001f75758

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3766` pass. -/
theorem node3766_first : firstCheck 3766 node3766 = true := by
  cega

/-- The fields `13` to `24` of the node `3766` pass. -/
theorem node3766_second : fieldsCheck 13 12 3766 node3766 = true := by
  cega

/-- The stored value of the node `3767`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3767 : ℕ :=
  consChunk 288 0x7ffffffffffffe06db385bdc7ffffffffffffd8df4a8657d800000000000028be1d9db25 <|
  consChunk 288 0x7fffffffffffff3ebdd29e6d8000000000000100372e96ee8000000000000161d6256f09 <|
  consChunk 288 0x800000000000006bbc2b87cf7fffffffffffffd258e7921480000000000000899b3f1503 <|
  consChunk 288 0x7fffffffffffffe28de7fed3800000000000003c9cf7ebbb7fffffffffffffaf9db3b5aa <|
  consChunk 288 0x800000000000002de9e48a4a80000000000000396f21dc9d7fffffffffffffd03cc34c5b <|
  consChunk 288 0x8000000000000011a5d840ef7fffffffffffffd693ce75587ffffffffffffff56a902511 <|
  consChunk 288 0x7ffffffffffffffc2c4919437fffffffffffffe4fd409ce48000000000000011697d569f <|
  consChunk 288 0x80000000000000119ddb16c47ffffffffffffffa3cd04e608000000000000016d4506c3d <|
  consChunk 288 0x8000000516bb899d127e6c2680000004fbfbd09d348f234480000000000000041848f225 <|
  consChunk 288 0x80000001abf0a2563729ed5e800000028ebbf70a19c43898800000041296b06d7309a356 <|
  consChunk 288 0x80000000110a9ed6ad96f87a800000009cf6f01031c7baec800000011a51b071070e01a7 <|
  consChunk 288 0x8000000017e3bc79b594a1a98000000031883a1a1e14e0b2800000005dcd5b05cb798b9a <|
  consChunk 288 0x80000000079e19340a2d763e800000000ce6d9bcd48beeee80000000072f35228a01039e <|
  consChunk 288 0x800000000b9d07a33b48c2508000000000b1642b80f1cd1b800000000bc0c51a79807c4e <|
  consChunk 288 0x80000000057547cde5f40a9a80000000064bbbf4ce57c653800000000180166f017a5005 <|
  consChunk 288 0x800000000024d7a6cf24e60c8000000006d7844643377328800000000067fbad8fc29d57 <|
  consChunk 288 0x80000000000000001ff9932a80000000000dbaaa022e0fa48000000003bb7cd39fe91ea1 <|
  0x8000000000093caed6c646e98000000000093c0959d2a162800000000000000001f68776

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3767` pass. -/
theorem node3767_first : firstCheck 3767 node3767 = true := by
  cega

/-- The fields `13` to `24` of the node `3767` pass. -/
theorem node3767_second : fieldsCheck 13 12 3767 node3767 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
