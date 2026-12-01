/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0295
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2456` to `2463` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2456` to `2463`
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

* `node2456` to `node2463`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2456_first`, `_second` to `node2463_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2456`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2456 : ℕ :=
  consChunk 288 0x7ffffffffffffffcf0970e3e7ffffffffffffffa7325bb458000000000000001b1675d97 <|
  consChunk 288 0x7ffffffffffffffe5df947288000000000000001c31cf1b480000000000000028975786b <|
  consChunk 288 0x8000000000000000fba5fe697fffffffffffffff783718b5800000000000000108fc5698 <|
  consChunk 288 0x7fffffffffffffffc1068b58800000000000000097931a7a7fffffffffffffff57a73c5f <|
  consChunk 288 0x8000000000000000660097478000000000000000487024947fffffffffffffffa2a7eaa2 <|
  consChunk 288 0x80000000000000001d873ee97fffffffffffffffb4f294ef7ffffffffffffffff388522d <|
  consChunk 288 0x80000000000000000e966f497fffffffffffffffc46df8fc80000000000000003543dde0 <|
  consChunk 288 0x80000000000000002c48f96880000000000000000788b01680000000000000003585a1c3 <|
  consChunk 288 0x80000000000b296bb81debb480000000003c8a051c6169687ffffffffffffffffea7986d <|
  consChunk 288 0x800000000000fda36889805b800000000001fe5d03bd833f800000000002e234613969ec <|
  consChunk 288 0x8000000000001ce921e5ddab8000000000005624b32e750d800000000000ce38a541336b <|
  consChunk 288 0x8000000000001aa311ebe63c800000000000236e494e20348000000000004aaa5f294957 <|
  consChunk 288 0x800000000000065eb579197a8000000000000ad22e9ad3cf800000000000050b0fa209d9 <|
  consChunk 288 0x80000000000006fee0729f89800000000000002ddf871d6c8000000000000c1b10e423a7 <|
  consChunk 288 0x800000000000042c8580a8c180000000000003655cbc00588000000000000114a780ddde <|
  consChunk 288 0x80000000000000137d2522af80000000000003881bd889688000000000000043d6518aac <|
  consChunk 288 0x80000000000000000f28ed47800000000000000130804ba08000000000000250ef8240c9 <|
  0x80000000000075ad387e26878000000000001a107ae50fc7800000000000000013005b50

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2456` pass. -/
theorem node2456_first : firstCheck 2456 node2456 = true := by
  cega

/-- The fields `13` to `24` of the node `2456` pass. -/
theorem node2456_second : fieldsCheck 13 12 2456 node2456 = true := by
  cega

/-- The stored value of the node `2457`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2457 : ℕ :=
  consChunk 288 0x7ffffffffffffffce49e16bf7ffffffffffffffa5d2d42668000000000000001b84b1b8a <|
  consChunk 288 0x7ffffffffffffffe57a427498000000000000001c9ed361b80000000000000029362785f <|
  consChunk 288 0x8000000000000000ff6737ac7fffffffffffffff7620c82680000000000000010ce9f9e5 <|
  consChunk 288 0x7fffffffffffffffc01dd7b8800000000000000099d11f777fffffffffffffff5530eb5a <|
  consChunk 288 0x8000000000000000678279e880000000000000004993e21b7fffffffffffffffa1526d59 <|
  consChunk 288 0x80000000000000001de864617fffffffffffffffb3d41a2c7ffffffffffffffff34b1b59 <|
  consChunk 288 0x80000000000000000edc4ee67fffffffffffffffc38e90d380000000000000003619cd7e <|
  consChunk 288 0x80000000000000002cf6dfbd800000000000000007b12e4c80000000000000003651d390 <|
  consChunk 288 0x80000000000b51f9ea1bd28d80000000003cf0efde55eee77ffffffffffffffffe9a1cc1 <|
  consChunk 288 0x80000000000101522683129180000000000205e197c9debe800000000002ed0df2ce49e3 <|
  consChunk 288 0x8000000000001d4bb8168a38800000000000575c0fa775e2800000000000d13747e47637 <|
  consChunk 288 0x8000000000001b015f1f9b3580000000000023ea5e74891f8000000000004bb76e8fca59 <|
  consChunk 288 0x80000000000006785a3127be8000000000000af6c630c894800000000000051c0b7615e5 <|
  consChunk 288 0x80000000000007185997e3d3800000000000002ee813b9108000000000000c45b0c1d6d3 <|
  consChunk 288 0x800000000000043aeca190ce8000000000000372fdb4226f8000000000000117a1aa3235 <|
  consChunk 288 0x8000000000000013f7d088c88000000000000395049ae2c480000000000000453653d8ee <|
  consChunk 288 0x80000000000000000f67b9c280000000000000013a7c39868000000000000259bdc84659 <|
  0x80000000000075ecbb1753f88000000000001a2bc3dcc24f800000000000000013138700

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2457` pass. -/
theorem node2457_first : firstCheck 2457 node2457 = true := by
  cega

/-- The fields `13` to `24` of the node `2457` pass. -/
theorem node2457_second : fieldsCheck 13 12 2457 node2457 = true := by
  cega

/-- The stored value of the node `2458`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2458 : ℕ :=
  consChunk 288 0x7ffffffffffffffcd87fadf87ffffffffffffffa46eb0b858000000000000001bf43a673 <|
  consChunk 288 0x7ffffffffffffffe513ca29b8000000000000001d0d12b3280000000000000029d6e3b9e <|
  consChunk 288 0x8000000000000001033234327fffffffffffffff74042f9c800000000000000110e193e8 <|
  consChunk 288 0x7fffffffffffffffbf3380eb80000000000000009c14834a7fffffffffffffff52b52a0f <|
  consChunk 288 0x80000000000000006907db4980000000000000004abbdd967fffffffffffffff9ffa916b <|
  consChunk 288 0x80000000000000001e49529f7fffffffffffffffb2b2af537ffffffffffffffff30c1cff <|
  consChunk 288 0x80000000000000000f2406817fffffffffffffffc2ad5484800000000000000036f2d8e4 <|
  consChunk 288 0x80000000000000002da6ec0f800000000000000007db12d58000000000000000372022e1 <|
  consChunk 288 0x80000000000b7b005ec42e2680000000003d585f890606057ffffffffffffffffe8bc161 <|
  consChunk 288 0x800000000001050826bd3fff8000000000020d7886cdd9fc800000000002f801fc42028e <|
  consChunk 288 0x8000000000001daf107008c08000000000005894f26d55c4800000000000d43bddaad71c <|
  consChunk 288 0x8000000000001b5ffb2d8d478000000000002466ad7268ab8000000000004cc5e27015b0 <|
  consChunk 288 0x80000000000006925f25a6528000000000000b1b4d5550fb800000000000052cff2a9004 <|
  consChunk 288 0x8000000000000731f6aaf814800000000000002ffcd9f7588000000000000c706b1901bf <|
  consChunk 288 0x80000000000004495505c91a8000000000000380d1be2a96800000000000011a89438a5b <|
  consChunk 288 0x800000000000001478bdc2e080000000000003a20084d57a8000000000000046a3bd4a77 <|
  consChunk 288 0x80000000000000000fa7773b80000000000000014589ca0a8000000000000262a1bedd16 <|
  0x800000000000762c3b98510c8000000000001a471762399780000000000000001326c79c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2458` pass. -/
theorem node2458_first : firstCheck 2458 node2458 = true := by
  cega

/-- The fields `13` to `24` of the node `2458` pass. -/
theorem node2458_second : fieldsCheck 13 12 2458 node2458 = true := by
  cega

/-- The stored value of the node `2459`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2459 : ℕ :=
  consChunk 288 0x7ffffffffffffffccc29c9947ffffffffffffffa304c31cd8000000000000001c661fe60 <|
  consChunk 288 0x7ffffffffffffffe4ab48cf38000000000000001d7d7c25b8000000000000002a7a90218 <|
  consChunk 288 0x80000000000000010712b0da7fffffffffffffff71dcde81800000000000000114ef9e43 <|
  consChunk 288 0x7fffffffffffffffbe42541280000000000000009e659e2c7fffffffffffffff5029ab3b <|
  consChunk 288 0x80000000000000006a96d0ca80000000000000004be7dd107fffffffffffffff9e993cf5 <|
  consChunk 288 0x80000000000000001eae99757fffffffffffffffb18afdaa7ffffffffffffffff2ce15fd <|
  consChunk 288 0x80000000000000000f6b2a5f7fffffffffffffffc1c61be0800000000000000037cece8b <|
  consChunk 288 0x80000000000000002e5a356c80000000000000000803eb9e800000000000000037f2d0d9 <|
  consChunk 288 0x80000000000ba4bc71745a0680000000003dc0724f6a0d217ffffffffffffffffe7e88d6 <|
  consChunk 288 0x80000000000108d525924af48000000000021539cb9ddd6480000000000303308f4366f4 <|
  consChunk 288 0x8000000000001e149b04776980000000000059d70df907d1800000000000d753cc845e8b <|
  consChunk 288 0x8000000000001bc1bd328bf880000000000024e7497b63b58000000000004ddc68bc7685 <|
  consChunk 288 0x80000000000006acba1fa61e8000000000000b41529c9926800000000000053eb060c1ed <|
  consChunk 288 0x800000000000074c4e1a50be800000000000003109ff64bc8000000000000c9ca5734291 <|
  consChunk 288 0x80000000000004584e436546800000000000038ed2c5d8d4800000000000011daf3580b0 <|
  consChunk 288 0x8000000000000014f4a5b6e580000000000003af580810ed800000000000004809f32e23 <|
  consChunk 288 0x80000000000000000fe82925800000000000000150131501800000000000026bb7b5c9ba <|
  0x800000000000766bc01088888000000000001a627842f1108000000000000000133a1b3f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2459` pass. -/
theorem node2459_first : firstCheck 2459 node2459 = true := by
  cega

/-- The fields `13` to `24` of the node `2459` pass. -/
theorem node2459_second : fieldsCheck 13 12 2459 node2459 = true := by
  cega

/-- The stored value of the node `2460`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2460 : ℕ :=
  consChunk 288 0x7ffffffffffffffcbf8c700c7ffffffffffffffa193fe4e78000000000000001cdb52616 <|
  consChunk 288 0x7ffffffffffffffe43ff5b5a8000000000000001df0e35618000000000000002b221320d <|
  consChunk 288 0x80000000000000010b130f367fffffffffffffff6fa6e5d28000000000000001191f2263 <|
  consChunk 288 0x7fffffffffffffffbd45ba188000000000000000a0cbd2227fffffffffffffff4d855257 <|
  consChunk 288 0x80000000000000006c34bbf380000000000000004d17adcd7fffffffffffffff9d282828 <|
  consChunk 288 0x80000000000000001f1c41237fffffffffffffffb05a11407ffffffffffffffff29372b9 <|
  consChunk 288 0x80000000000000000faf96f67fffffffffffffffc0d53a01800000000000000038ad82b2 <|
  consChunk 288 0x80000000000000002f11b1e9800000000000000008298fc3800000000000000038cbdc2c <|
  consChunk 288 0x80000000000bcf648c47050480000000003e29479f9a16847ffffffffffffffffe743a76 <|
  consChunk 288 0x8000000000010cc720005dc38000000000021d3aa77643df8000000000030eb646a7aa08 <|
  consChunk 288 0x8000000000001e7da1702c2e8000000000005b29321d85a5800000000000da8af02c0d6d <|
  consChunk 288 0x8000000000001c2926900843800000000000256fccebd8298000000000004f00e6b333a5 <|
  consChunk 288 0x80000000000006c7621691a88000000000000b6a35bcba998000000000000551cc9e3a16 <|
  consChunk 288 0x8000000000000767e505ebef8000000000000031fd30f7eb8000000000000ccb9aeb49e1 <|
  consChunk 288 0x800000000000046856a54841800000000000039cfb63df8e80000000000001215a23ffc4 <|
  consChunk 288 0x80000000000000156119083980000000000003bd4b46009a80000000000000495626a9ea <|
  consChunk 288 0x80000000000000001029d2fd80000000000000015865d05c800000000000027518a2deee <|
  0x80000000000076ab67fb373b8000000000001a7df588b0f38000000000000000134d770f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2460` pass. -/
theorem node2460_first : firstCheck 2460 node2460 = true := by
  cega

/-- The fields `13` to `24` of the node `2460` pass. -/
theorem node2460_second : fieldsCheck 13 12 2460 node2460 = true := by
  cega

/-- The stored value of the node `2461`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2461 : ℕ :=
  consChunk 288 0x7ffffffffffffffcb29d24037ffffffffffffffa01bae7f88000000000000001d546e298 <|
  consChunk 288 0x7ffffffffffffffe3d14db208000000000000001e67d29798000000000000002bce04142 <|
  consChunk 288 0x80000000000000010f3a122b7fffffffffffffff6d5fb18080000000000000011d775107 <|
  consChunk 288 0x7fffffffffffffffbc3ab9d98000000000000000a34bedcf7fffffffffffffff4ac23280 <|
  consChunk 288 0x80000000000000006de51d0880000000000000004e4b32977fffffffffffffff9ba33e82 <|
  consChunk 288 0x80000000000000001f94e6427fffffffffffffffaf1dfda07ffffffffffffffff25dc2ec <|
  consChunk 288 0x80000000000000000fefeb2e7fffffffffffffffbfd84b928000000000000000398edb3e <|
  consChunk 288 0x80000000000000002fce01e28000000000000000084a9a9d800000000000000039ac91e4 <|
  consChunk 288 0x80000000000bfb1c86610c7780000000003e92f984ff7c5f7ffffffffffffffffe6dfd4f <|
  consChunk 288 0x80000000000110e74b3044888000000000022589079a15768000000000031aa6155c8a5f <|
  consChunk 288 0x8000000000001eeaff90a87e8000000000005c8fd282490a800000000000dde90822260f <|
  consChunk 288 0x8000000000001c97d888f4ef800000000000260292652b648000000000005037325a8940 <|
  consChunk 288 0x80000000000006e2516ec5788000000000000b96dc1628868000000000000566c423b82f <|
  consChunk 288 0x80000000000007851261412f8000000000000032ca1319f38000000000000cfe1845e01a <|
  consChunk 288 0x8000000000000479c006790680000000000003ab482c354b8000000000000125b7bd715f <|
  consChunk 288 0x8000000000000015b71c3dc280000000000003cc041e3f6b800000000000004a7bcdac85 <|
  consChunk 288 0x8000000000000000106c784d80000000000000015d45e6de800000000000027ed4ae8e03 <|
  0x80000000000076eb670580228000000000001a99a9a6a72e80000000000000001360c7f7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2461` pass. -/
theorem node2461_first : firstCheck 2461 node2461 = true := by
  cega

/-- The fields `13` to `24` of the node `2461` pass. -/
theorem node2461_second : fieldsCheck 13 12 2461 node2461 = true := by
  cega

/-- The stored value of the node `2462`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2462 : ℕ :=
  consChunk 288 0x7ffffffffffffffca559281e7ffffffffffffff9e9b9e3fb8000000000000001dd199502 <|
  consChunk 288 0x7ffffffffffffffe35f2ff018000000000000001ee26c8ec8000000000000002c7e8a83b <|
  consChunk 288 0x800000000000000113895d6a7fffffffffffffff6b0698d8800000000000000121f9e8cf <|
  consChunk 288 0x7fffffffffffffffbb20a3398000000000000000a5e719eb7fffffffffffffff47dee1e7 <|
  consChunk 288 0x80000000000000006fa8cacf80000000000000004f826d987fffffffffffffff9a0989a0 <|
  consChunk 288 0x80000000000000002019221f7fffffffffffffffadd64b237ffffffffffffffff22d5dc4 <|
  consChunk 288 0x8000000000000000102bd9c57fffffffffffffffbecebfcc80000000000000003a72d7ff <|
  consChunk 288 0x8000000000000000308f4d4980000000000000000866bd9c80000000000000003a95438a <|
  consChunk 288 0x80000000000c27edfc7b7a4680000000003efd973710acf77ffffffffffffffffe6c14b1 <|
  consChunk 288 0x8000000000011538161391b48000000000022e2880fc1bdd80000000000327052d1e67d8 <|
  consChunk 288 0x8000000000001f5cf3dc84f88000000000005e0c10ec0194800000000000e17009d56aa2 <|
  consChunk 288 0x8000000000001d0e3a7e1bfc80000000000026a033ae37e680000000000051803e87d11a <|
  consChunk 288 0x80000000000006fd8792626a8000000000000bc77ff71eb0800000000000057db2362ce1 <|
  consChunk 288 0x80000000000007a3ec3ecccd80000000000000336d7971658000000000000d345009a4dc <|
  consChunk 288 0x800000000000048c9e697b5e80000000000003b9b8aa70e8800000000000012ad38d261d <|
  consChunk 288 0x8000000000000015f50f75ef80000000000003db8d39ab4a800000000000004b77ce4452 <|
  consChunk 288 0x800000000000000010b01ca780000000000000015e6a930a8000000000000288efc9c2a0 <|
  0x800000000000772ba2c5bc908000000000001ab585e7fb4c8000000000000000137418d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2462` pass. -/
theorem node2462_first : firstCheck 2462 node2462 = true := by
  cega

/-- The fields `13` to `24` of the node `2462` pass. -/
theorem node2462_second : fieldsCheck 13 12 2462 node2462 = true := by
  cega

/-- The stored value of the node `2463`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2463 : ℕ :=
  consChunk 288 0x7ffffffffffffffc97c6172a7ffffffffffffff9d14205eb8000000000000001e527ac40 <|
  consChunk 288 0x7ffffffffffffffe2e9e59338000000000000001f606423e8000000000000002d3355733 <|
  consChunk 288 0x800000000000000117fd0f617fffffffffffffff689d04fe800000000000000126a2c926 <|
  consChunk 288 0x7fffffffffffffffb9f93c368000000000000000a89a8fdd7fffffffffffffff44ded467 <|
  consChunk 288 0x8000000000000000717dbd26800000000000000050bd83797fffffffffffffff985d7033 <|
  consChunk 288 0x800000000000000020a7620b7fffffffffffffffac8413ec7ffffffffffffffff201494a <|
  consChunk 288 0x800000000000000010643f507fffffffffffffffbdb9fcf280000000000000003b59955b <|
  consChunk 288 0x800000000000000031553af28000000000000000087ed64080000000000000003b853382 <|
  consChunk 288 0x80000000000c55c64b023cb280000000003f6921f6c44e3c7ffffffffffffffffe6dcdc3 <|
  consChunk 288 0x80000000000119b49b9232b880000000000237118139bcbd80000000000333c9d61221b8 <|
  consChunk 288 0x8000000000001fd31118af818000000000005f9b7a6e92d1800000000000e51bad287e5c <|
  consChunk 288 0x8000000000001d8b61a23d498000000000002747661339f980000000000052d9e23b2516 <|
  consChunk 288 0x8000000000000719097dbeee8000000000000bfba31ba9a0800000000000059656dc1042 <|
  consChunk 288 0x80000000000007c442d65f618000000000000033ee58298b8000000000000d6dceac5bfc <|
  consChunk 288 0x80000000000004a0c35b7c9680000000000003c84fc5ec8b8000000000000130946b2982 <|
  consChunk 288 0x80000000000000161f31ba0380000000000003ebcfbdd7cd800000000000004c5164e9e3 <|
  consChunk 288 0x800000000000000010f4c3af80000000000000015c9dec23800000000000029360ef4d1b <|
  0x800000000000776bf2b06e078000000000001ad178c0071480000000000000001387768b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2463` pass. -/
theorem node2463_first : firstCheck 2463 node2463 = true := by
  cega

/-- The fields `13` to `24` of the node `2463` pass. -/
theorem node2463_second : fieldsCheck 13 12 2463 node2463 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
