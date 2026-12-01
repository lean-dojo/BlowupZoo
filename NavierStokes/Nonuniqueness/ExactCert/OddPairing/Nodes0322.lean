/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0310
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2576` to `2583` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2576` to `2583`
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

* `node2576` to `node2583`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2576_first`, `_second` to `node2583_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2576`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2576 : ℕ :=
  consChunk 288 0x7fffffffffffffeec0859ee37fffffffffffffe0665051d9800000000000000a5b01eb70 <|
  consChunk 288 0x7ffffffffffffff6afa5549c8000000000000009eb3ded76800000000000000e71ac25cc <|
  consChunk 288 0x80000000000000059721e3d27ffffffffffffffcdf620dba8000000000000005c74885c6 <|
  consChunk 288 0x7ffffffffffffffe91f0d6c080000000000000035f6f75b67ffffffffffffffc4e3d01bc <|
  consChunk 288 0x80000000000000024bff287d80000000000000019a9eeb7d7ffffffffffffffdfcf96db4 <|
  consChunk 288 0x80000000000000009e364a857ffffffffffffffe597b52887fffffffffffffffbc072560 <|
  consChunk 288 0x800000000000000056c4a95b7ffffffffffffffea5ecdd7380000000000000012b0664f0 <|
  consChunk 288 0x8000000000000000fe8e17ae80000000000000002a6e329a80000000000000012a5d2826 <|
  consChunk 288 0x800000000039d6599e27e36f8000000000861526e8f26af27ffffffffffffffffa844f85 <|
  consChunk 288 0x8000000000057ca44263aedf80000000000b09e8436ae6bd80000000000fd4f377d110f1 <|
  consChunk 288 0x800000000000937970d8ce6d800000000001ddc1872232948000000000047d0851cd744d <|
  consChunk 288 0x8000000000009442a94d3488800000000000c4845ee1a7aa8000000000019e6b0fbb6636 <|
  consChunk 288 0x8000000000002385bfd51c7f8000000000003bf0e3e3b3e68000000000001c8898056c27 <|
  consChunk 288 0x80000000000026e756fe068c8000000000000100c855c25880000000000043ff1ec97a34 <|
  consChunk 288 0x800000000000179861d78f5180000000000012cf748547678000000000000603c4459b54 <|
  consChunk 288 0x8000000000000069aae8fc5080000000000013991c1ca2a2800000000000017b9765e505 <|
  consChunk 288 0x80000000000000005f2ec1d180000000000000077e7a9b2b8000000000000cfa727f2fa6 <|
  0x800000000000979a3f2b10858000000000002a921c9f6ddd80000000000000001d2f05c6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2576` pass. -/
theorem node2576_first : firstCheck 2576 node2576 = true := by
  cega

/-- The fields `13` to `24` of the node `2576` pass. -/
theorem node2576_second : fieldsCheck 13 12 2576 node2576 = true := by
  cega

/-- The stored value of the node `2577`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2577 : ℕ :=
  consChunk 288 0x7fffffffffffffee8517d5707fffffffffffffdff77d28f9800000000000000a7fdb5b63 <|
  consChunk 288 0x7ffffffffffffff68f4f46ce800000000000000a0d35e800800000000000000ea3f8f1f9 <|
  consChunk 288 0x8000000000000005aa5ca8cc7ffffffffffffffcd432d3af8000000000000005dac68ac2 <|
  consChunk 288 0x7ffffffffffffffe8cffc25180000000000000036b008e107ffffffffffffffc41ca568f <|
  consChunk 288 0x800000000000000253f358228000000000000001a0428f307ffffffffffffffdf66190d6 <|
  consChunk 288 0x8000000000000000a01440fd7ffffffffffffffe53dbcda57fffffffffffffffbb07c5fd <|
  consChunk 288 0x80000000000000005819ff487ffffffffffffffea13b1e8e80000000000000012f184c06 <|
  consChunk 288 0x8000000000000001020cfb1e80000000000000002b1b6e8880000000000000012e4c3e98 <|
  consChunk 288 0x80000000003a96f45534e7c6800000000086fc12d2dd937e7ffffffffffffffffa6519b3 <|
  consChunk 288 0x8000000000058ee44482eb2f80000000000b2efefe9f7c2c80000000001009f2ed2ce261 <|
  consChunk 288 0x800000000000956003089758800000000001e3dd8c7d33928000000000048c017ec64173 <|
  consChunk 288 0x8000000000009625a11898c1800000000000c6ff6eafe4e7800000000001a3bbe7dc5420 <|
  consChunk 288 0x8000000000002400aa4a94b58000000000003caf3443927e8000000000001ce4e0c30e2e <|
  consChunk 288 0x800000000000276768fa1e188000000000000105106cf24180000000000044dd60926b70 <|
  consChunk 288 0x80000000000017e53b32dc478000000000001310498ef41d80000000000006156f9ec6b3 <|
  consChunk 288 0x800000000000006b85dd0cee80000000000013d9a6f301a980000000000001819b710760 <|
  consChunk 288 0x8000000000000000609ce0618000000000000007b3f8763f8000000000000d265c6dc7b8 <|
  0x80000000000097ed5b3c6ce48000000000002abf60c3509b80000000000000001d482411

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2577` pass. -/
theorem node2577_first : firstCheck 2577 node2577 = true := by
  cega

/-- The fields `13` to `24` of the node `2577` pass. -/
theorem node2577_second : fieldsCheck 13 12 2577 node2577 = true := by
  cega

/-- The stored value of the node `2578`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2578 : ℕ :=
  consChunk 288 0x7fffffffffffffee48f6ab637fffffffffffffdf874625cc800000000000000aa5233535 <|
  consChunk 288 0x7ffffffffffffff66e98fe72800000000000000a2f900ffc800000000000000ed6e0224d <|
  consChunk 288 0x8000000000000005bdcd66267ffffffffffffffcc8e03d5a8000000000000005ee788858 <|
  consChunk 288 0x7ffffffffffffffe8801ffba800000000000000376b0f03c7ffffffffffffffc3538242d <|
  consChunk 288 0x80000000000000025bfd4f838000000000000001a5f940eb7ffffffffffffffdefbb4828 <|
  consChunk 288 0x8000000000000000a1f394f57ffffffffffffffe4e2cc3ca7fffffffffffffffba02e50b <|
  consChunk 288 0x800000000000000059763f357ffffffffffffffe9c7cca5580000000000000013337cc9a <|
  consChunk 288 0x80000000000000010596eefa80000000000000002bcd23fc80000000000000013245ff72 <|
  consChunk 288 0x80000000003b59bbf3382a02800000000087e475cf34cb397ffffffffffffffffa43d22c <|
  consChunk 288 0x800000000005a14e34d1605380000000000b5474d4678e8d8000000000103f79d2cd66a1 <|
  consChunk 288 0x800000000000974b51b153c5800000000001ea050a6a88568000000000049b1d5314ab09 <|
  consChunk 288 0x800000000000980bc46482c0800000000000c97e2d8f857d800000000001a9170de9e860 <|
  consChunk 288 0x800000000000247d2b89de098000000000003d6e40c535a98000000000001d4197c0877d <|
  consChunk 288 0x80000000000027e878edc44580000000000001097d37bd1580000000000045bd0c7c3160 <|
  consChunk 288 0x8000000000001832819b127b8000000000001351f45f0a898000000000000626fec76904 <|
  consChunk 288 0x800000000000006d72ddeb72800000000000141ab3881d488000000000000187c9371301 <|
  consChunk 288 0x800000000000000062107a3f8000000000000007ecc822bb8000000000000d52b919a16d <|
  0x8000000000009840906de1988000000000002aecc8d1300f80000000000000001d616145

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2578` pass. -/
theorem node2578_first : firstCheck 2578 node2578 = true := by
  cega

/-- The fields `13` to `24` of the node `2578` pass. -/
theorem node2578_second : fieldsCheck 13 12 2578 node2578 = true := by
  cega

/-- The stored value of the node `2579`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2579 : ℕ :=
  consChunk 288 0x7fffffffffffffee0bf5ef177fffffffffffffdf157bb69f800000000000000acb02ce6d <|
  consChunk 288 0x7ffffffffffffff64d5fdc67800000000000000a5270c070800000000000000f0a89ac1f <|
  consChunk 288 0x8000000000000005d190a1c27ffffffffffffffcbd5f66578000000000000006027cae4a <|
  consChunk 288 0x7ffffffffffffffe82eb02a280000000000000038294df057ffffffffffffffc286d8b95 <|
  consChunk 288 0x8000000000000002642bd4da8000000000000001abc28d217ffffffffffffffde8f57bfa <|
  consChunk 288 0x8000000000000000a3df37507ffffffffffffffe48661ec77fffffffffffffffb8ff12bc <|
  consChunk 288 0x80000000000000005ad3a4e77ffffffffffffffe97a7cc3f800000000000000137647e5c <|
  consChunk 288 0x8000000000000001092ea0cf80000000000000002c7d78958000000000000001364fe020 <|
  consChunk 288 0x80000000003c1f483d00e4e9800000000088ce93f3e11ce57ffffffffffffffffa254f70 <|
  consChunk 288 0x800000000005b408325fb1f780000000000b7a843afcf84180000000001075d607a336cb <|
  consChunk 288 0x800000000000993ed1850b4c800000000001f04aa7adc9a9800000000004aa7c5a848b58 <|
  consChunk 288 0x80000000000099fbf6009fdd800000000000cc0a73fecfc0800000000001ae8cb55cb8fb <|
  consChunk 288 0x80000000000024fb2c72983c8000000000003e31cdf2bc478000000000001da098a972f1 <|
  consChunk 288 0x800000000000286bf2a2c5a0800000000000010ddf01235e80000000000046a183f95288 <|
  consChunk 288 0x80000000000018818ff2d2ac800000000000139466ed0bc5800000000000063935e0a917 <|
  consChunk 288 0x800000000000006f56b82856800000000000145cf10d9a16800000000000018defad4bfd <|
  consChunk 288 0x80000000000000006389a53d8000000000000008250c58668000000000000d7fcd1f5ddd <|
  0x8000000000009893e8b90eb48000000000002b1a59650b5d80000000000000001d7aba94

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2579` pass. -/
theorem node2579_first : firstCheck 2579 node2579 = true := by
  cega

/-- The fields `13` to `24` of the node `2579` pass. -/
theorem node2579_second : fieldsCheck 13 12 2579 node2579 = true := by
  cega

/-- The stored value of the node `2580`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2580 : ℕ :=
  consChunk 288 0x7fffffffffffffedcdee313a7fffffffffffffdea1f30ce8800000000000000af19ee152 <|
  consChunk 288 0x7ffffffffffffff62b850031800000000000000a75f86394800000000000000f3f194425 <|
  consChunk 288 0x8000000000000005e5bfc4dc7ffffffffffffffcb1a6921e800000000000000616ede122 <|
  consChunk 288 0x7ffffffffffffffe7dafa46880000000000000038ebe6a577ffffffffffffffc1b5466d0 <|
  consChunk 288 0x80000000000000026c8c12828000000000000001b19e0f0a7ffffffffffffffde200f445 <|
  consChunk 288 0x8000000000000000a5e0e3bb7ffffffffffffffe4280aa967fffffffffffffffb80223bd <|
  consChunk 288 0x80000000000000005c2d0f8f7ffffffffffffffe92b32ab180000000000000013b9e03ac <|
  consChunk 288 0x80000000000000010cd66f9f80000000000000002d27388c80000000000000013a6ebdf9 <|
  consChunk 288 0x80000000003ce82226c208ac800000000089bab0c52925d97ffffffffffffffffa0de212 <|
  consChunk 288 0x800000000005c734a9d6388180000000000ba161df1b55d0800000000010ad4e0685a35f <|
  consChunk 288 0x8000000000009b3da3352cfb800000000001f6bf31e3b67b800000000004ba3bddd1472b <|
  consChunk 288 0x8000000000009bfc65387770800000000000cead1e7d742b800000000001b42b6c0bdc6d <|
  consChunk 288 0x800000000000257a98a7acc98000000000003efd3fd13c1f8000000000001e038ce43f50 <|
  consChunk 288 0x80000000000028f31dd0e85380000000000001120a0191a5800000000000478dcf6a0aa8 <|
  consChunk 288 0x80000000000018d39cedd9ab80000000000013d794de2401800000000000064cc4cd5699 <|
  consChunk 288 0x800000000000007118843be480000000000014a0fd9fa2c58000000000000193e2441fa2 <|
  consChunk 288 0x800000000000000065087781800000000000000858f0eb468000000000000dadd61cd791 <|
  0x80000000000098e772d9919c8000000000002b481b6e73c880000000000000001d942a3a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2580` pass. -/
theorem node2580_first : firstCheck 2580 node2580 = true := by
  cega

/-- The fields `13` to `24` of the node `2580` pass. -/
theorem node2580_second : fieldsCheck 13 12 2580 node2580 = true := by
  cega

/-- The stored value of the node `2581`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2581 : ℕ :=
  consChunk 288 0x7fffffffffffffed8ec4f0a47fffffffffffffde2c8e7ead800000000000000b190fca3e <|
  consChunk 288 0x7ffffffffffffff608f3c919800000000000000a9a3c992e800000000000000f74a6f808 <|
  consChunk 288 0x8000000000000005fa6baf087ffffffffffffffca5af333f80000000000000062bddf5e7 <|
  consChunk 288 0x7ffffffffffffffe78488cc780000000000000039b398f087ffffffffffffffc0dde0fd6 <|
  consChunk 288 0x80000000000000027526c3b38000000000000001b78b94407ffffffffffffffddad3a6ed <|
  consChunk 288 0x8000000000000000a7fefdcf7ffffffffffffffe3c779f5e7fffffffffffffffb70fe611 <|
  consChunk 288 0x80000000000000005d7f270e7ffffffffffffffe8d98f58a80000000000000013fe4276f <|
  consChunk 288 0x8000000000000001108feeb780000000000000002dc6fe4080000000000000013ea5d3fc <|
  consChunk 288 0x80000000003db4a74dcff98080000000008aa90130af69767ffffffffffffffffa006130 <|
  consChunk 288 0x800000000005daeaea1dc83780000000000bc9315bf92900800000000010e611d189d84c <|
  consChunk 288 0x8000000000009d49e7f686a9800000000001fd6dfa398bd1800000000004ca6f92f64153 <|
  consChunk 288 0x8000000000009e1137218d16800000000000d16c2211962f800000000001b9fcf429ba56 <|
  consChunk 288 0x80000000000025fb640cf6728000000000003fd2dddd95dc8000000000001e6b8f89b618 <|
  consChunk 288 0x800000000000297ed724852d8000000000000115e06dedb08000000000004883f617035b <|
  consChunk 288 0x800000000000192977cdc980800000000000141b76b7abbf8000000000000662216f628b <|
  consChunk 288 0x8000000000000072a773d89380000000000014e743f76677800000000000019983149f50 <|
  consChunk 288 0x8000000000000000668d078d800000000000000885b71fb18000000000000ddcfd655e50 <|
  0x800000000000993b4a7f9cc98000000000002b7620d4649180000000000000001dada465

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2581` pass. -/
theorem node2581_first : firstCheck 2581 node2581 = true := by
  cega

/-- The fields `13` to `24` of the node `2581` pass. -/
theorem node2581_second : fieldsCheck 13 12 2581 node2581 = true := by
  cega

/-- The stored value of the node `2582`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2582 : ℕ :=
  consChunk 288 0x7fffffffffffffed4e720bc37fffffffffffffddb5432094800000000000000b415c60bd <|
  consChunk 288 0x7ffffffffffffff5e5a62e13800000000000000abf43a326800000000000000fab3a3d48 <|
  consChunk 288 0x80000000000000060f9915b37ffffffffffffffc997746a380000000000000064151d65c <|
  consChunk 288 0x7ffffffffffffffe72b3cd3b8000000000000003a8099e207ffffffffffffffc0006932f <|
  consChunk 288 0x80000000000000027dfe50498000000000000001bd8b36097ffffffffffffffdd36aeef6 <|
  consChunk 288 0x8000000000000000aa3b224f7ffffffffffffffe3649a8ca7fffffffffffffffb6294308 <|
  consChunk 288 0x80000000000000005ec921497ffffffffffffffe885790eb80000000000000014436f295 <|
  consChunk 288 0x8000000000000001145b939680000000000000002e5bf891800000000000000142f608a3 <|
  consChunk 288 0x80000000003e84f6a6035bb080000000008b99a0a64ceca77ffffffffffffffff9fd8651 <|
  consChunk 288 0x800000000005ef321940cf2080000000000bf1fd9731dc6f8000000000112030a8dd8825 <|
  consChunk 288 0x8000000000009f644c6d8b1a800000000002045a5ee0749b800000000004db1d58ca2b04 <|
  consChunk 288 0x800000000000a03b9f837a6a800000000000d449401df31a800000000001c00424b5570e <|
  consChunk 288 0x800000000000267d8e9ecc8c80000000000040b354117e4c8000000000001ed8effbea58 <|
  consChunk 288 0x8000000000002a0f60495329800000000000011959a817d680000000000049848d322f01 <|
  consChunk 288 0x80000000000019835b58d69d80000000000014600c26440680000000000006796e6ff065 <|
  consChunk 288 0x8000000000000073fef78bd4800000000000152fe4410bd7800000000000019eca0344cf <|
  consChunk 288 0x800000000000000068176c448000000000000008aa8fc4598000000000000e0d4f2d71fe <|
  0x800000000000998f72c35b348000000000002ba46c6bfc4780000000000000001dc7278a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2582` pass. -/
theorem node2582_first : firstCheck 2582 node2582 = true := by
  cega

/-- The fields `13` to `24` of the node `2582` pass. -/
theorem node2582_second : fieldsCheck 13 12 2582 node2582 = true := by
  cega

/-- The stored value of the node `2583`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2583 : ℕ :=
  consChunk 288 0x7fffffffffffffed0d013ca37fffffffffffffdd3c1a5477800000000000000b6a7896a0 <|
  consChunk 288 0x7ffffffffffffff5c1a5f148800000000000000ae503211d800000000000000fe2c89351 <|
  consChunk 288 0x8000000000000006253f81e17ffffffffffffffc8d01b460800000000000000657406ce9 <|
  consChunk 288 0x7ffffffffffffffe6cf552188000000000000003b52881c17ffffffffffffffbf1d5954a <|
  consChunk 288 0x8000000000000002870e45068000000000000001c39d62957ffffffffffffffdcbcc2c82 <|
  consChunk 288 0x8000000000000000ac91bf5b7ffffffffffffffe2ff92f327fffffffffffffffb54c0070 <|
  consChunk 288 0x8000000000000000600cfae87ffffffffffffffe82f2118680000000000000014896b472 <|
  consChunk 288 0x80000000000000011838a17a80000000000000002ee8233d8000000000000001475dbc21 <|
  consChunk 288 0x80000000003f58eaa49fd84880000000008c8c8bae4f56c17ffffffffffffffffa03bda5 <|
  consChunk 288 0x80000000000603ffa11f7f7b80000000000c1bb66c3cb3518000000000115b95cd986ffb <|
  consChunk 288 0x800000000000a18be36b50d38000000000020b7f079a2c57800000000004ec3bea2e9411 <|
  consChunk 288 0x800000000000a2799a186ac3800000000000d7419f342854800000000001c63c442fa4b0 <|
  consChunk 288 0x800000000000270125c21995800000000000419d8b1d52a18000000000001f4b1fa59595 <|
  consChunk 288 0x8000000000002aa45135637d800000000000011c84986e3f8000000000004a8e958f325a <|
  consChunk 288 0x80000000000019e0e05b4ade80000000000014a55cd19beb80000000000006927344021e <|
  consChunk 288 0x800000000000007528069f6d800000000000157aad05dbc380000000000001a3c6f6e970 <|
  consChunk 288 0x800000000000000069a7bced8000000000000008c8e24d9a8000000000000e3eb81696f5 <|
  0x80000000000099e3d35782028000000000002bd2ef34923b80000000000000001de0be4e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2583` pass. -/
theorem node2583_first : firstCheck 2583 node2583 = true := by
  cega

/-- The fields `13` to `24` of the node `2583` pass. -/
theorem node2583_second : fieldsCheck 13 12 2583 node2583 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
