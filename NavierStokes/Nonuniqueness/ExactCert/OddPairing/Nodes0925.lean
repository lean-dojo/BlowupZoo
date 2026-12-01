/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0913
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7400` to `7407` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7400` to `7407`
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

* `node7400` to `node7407`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7400_first`, `_second` to `node7407_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7400`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7400 : ℕ :=
  consChunk 288 0x7ffffffffffff411e882e3b27fffffffffffed40aac5197580000000000015d7d16687f1 <|
  consChunk 288 0x7ffffffffffffa3845ed6d898000000000000534fe107706800000000000066625ceff15 <|
  consChunk 288 0x800000000000022ecaea27067ffffffffffffec9656ece2e80000000000003f967625846 <|
  consChunk 288 0x7fffffffffffff19f9faebb380000000000002500b04925a7ffffffffffffdb28707336a <|
  consChunk 288 0x80000000000000a0bfb153bd8000000000000118ae8ae8a17ffffffffffffeec2eb71058 <|
  consChunk 288 0x80000000000000c149cf3fe17fffffffffffff16f55584ee800000000000000d51f909c4 <|
  consChunk 288 0x800000000000003deab9ef797fffffffffffff0888840f93800000000000010da14edced <|
  consChunk 288 0x80000000000000553579fc34800000000000001c447e54bb8000000000000048118a6d15 <|
  consChunk 288 0x8000000360a87b198fb57ae98000000379756b286d9dd4de800000000000000fe323bfc8 <|
  consChunk 288 0x8000000070c3e4af859efdb480000000b39bee20dba3db4a80000001ca3f5b0c564db511 <|
  consChunk 288 0x8000000005002dd8999999c2800000003030270646e37a5c800000005e3c7d258eb155aa <|
  consChunk 288 0x800000000b25b498f82c159b8000000013fdc3fca6397fa78000000019f6137b73a1851c <|
  consChunk 288 0x80000000033ae2522840b9c08000000004c5370301fb63c18000000002c3dd06ca10e70c <|
  consChunk 288 0x8000000003f2553f27ae3ff180000000001980342e36953d8000000003bd4230d68fd96b <|
  consChunk 288 0x8000000001b5eddbb5fccc4a8000000001c99b7d6c712fbe8000000000f178068e6213cb <|
  consChunk 288 0x80000000000fdd2e1b8dd43c80000000016bc9639fefa86c8000000000380091362fd999 <|
  consChunk 288 0x8000000000000012dc98b80080000000000dc7b39fd7e825800000000117358d056308a0 <|
  0x80000000000a3dc7bece2d2680000000000a3795b4716d17800000000000000023f4ffcc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7400` pass. -/
theorem node7400_first : firstCheck 7400 node7400 = true := by
  cega

/-- The fields `13` to `24` of the node `7400` pass. -/
theorem node7400_second : fieldsCheck 13 12 7400 node7400 = true := by
  cega

/-- The stored value of the node `7401`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7401 : ℕ :=
  consChunk 288 0x7ffffffffffff41547bcc9f77fffffffffffed5d06be1af580000000000015a802f27e02 <|
  consChunk 288 0x7ffffffffffffa3f54bac4778000000000000532275891788000000000000669ddadff12 <|
  consChunk 288 0x8000000000000230fc52d9107ffffffffffffec83fb16a5680000000000003fac697caa0 <|
  consChunk 288 0x7fffffffffffff17bb167d5b800000000000024d8700f9cb7ffffffffffffdb7bd14c893 <|
  consChunk 288 0x80000000000000a0e576cd6780000000000001180a5bde197ffffffffffffee8ef2814cf <|
  consChunk 288 0x80000000000000be719b90847fffffffffffff1a276321b4800000000000000ac25bfba6 <|
  consChunk 288 0x800000000000003ca6db2e7a7fffffffffffff06da129b93800000000000010ba9991244 <|
  consChunk 288 0x800000000000005163b3a4b2800000000000001d5a9dd6f7800000000000004bec1ac345 <|
  consChunk 288 0x800000035ffc609eb0399c40800000037c7275a19c57a2c8800000000000000e5cabff6e <|
  consChunk 288 0x80000000709c4f861cee84a680000000b3fb757e054f110f80000001cb00db50b8fc7f3d <|
  consChunk 288 0x80000000050284905dfdca4f800000003063b84e50f38d7c800000005e3dea03a2cd1933 <|
  consChunk 288 0x800000000b32316bd266fb028000000013e97ce4cd72bef68000000019f60e8cc26f8faf <|
  consChunk 288 0x80000000033cf3c8e310a2d98000000004ca57ea508623a18000000002c996e1abde5d3f <|
  consChunk 288 0x8000000003ecdaf7cd9bb47f80000000001955ebd5706b958000000003b81c514ca6a395 <|
  consChunk 288 0x8000000001bc7cc5cf2023798000000001ca3f03873f98188000000000f18fdca65da185 <|
  consChunk 288 0x8000000000102d0761911d7980000000016c0889abedcabb800000000037fa4df412a7ae <|
  consChunk 288 0x80000000000000127bd34af680000000000db1c8f54481ef8000000001136d5ae749c1ff <|
  0x80000000000a3cc8e6b7256d80000000000a36b28e708ba7800000000000000023823291

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7401` pass. -/
theorem node7401_first : firstCheck 7401 node7401 = true := by
  cega

/-- The fields `13` to `24` of the node `7401` pass. -/
theorem node7401_second : fieldsCheck 13 12 7401 node7401 = true := by
  cega

/-- The stored value of the node `7402`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7402 : ℕ :=
  consChunk 288 0x7ffffffffffff418e9613bc57fffffffffffed793915f6f3800000000000157894db3d80 <|
  consChunk 288 0x7ffffffffffffa466831305d800000000000052f4816dd1b800000000000066d5d24a8fe <|
  consChunk 288 0x8000000000000233249f8fda7ffffffffffffec727266fe080000000000003fbf81145a7 <|
  consChunk 288 0x7fffffffffffff159ca7ac28800000000000024ae95984f27ffffffffffffdbcdde48956 <|
  consChunk 288 0x80000000000000a12259a0f780000000000001175f1c54657ffffffffffffee5c057678a <|
  consChunk 288 0x80000000000000bb8ee49df37fffffffffffff1d4b63cea58000000000000008478a5de5 <|
  consChunk 288 0x800000000000003b6114cd4d7fffffffffffff0559244ff38000000000000109b1f2b951 <|
  consChunk 288 0x800000000000004db77c1039800000000000001e54a30b77800000000000004fc91c155f <|
  consChunk 288 0x800000035f68936e25d6a31f800000037f7d4f2ca7b7fc01800000000000000cd93bdf6b <|
  consChunk 288 0x80000000707825913cc2e2f480000000b45f829e09f89adb80000001cbcb5c18de2b108a <|
  consChunk 288 0x8000000005051189c2896ad680000000309846987306ee83800000005e40372021d91750 <|
  consChunk 288 0x800000000b3e79172e2b8a938000000013d55bf911b3934e8000000019f7651fb792d1ea <|
  consChunk 288 0x80000000033f116b842ad9908000000004cfe14941f97fff8000000002cf66f36b909dc2 <|
  consChunk 288 0x8000000003e74c69c56ae02780000000001930ccf82d6c668000000003b3489cff01e4eb <|
  consChunk 288 0x8000000001c319635677eda08000000001cae2ba00c161ab8000000000f1817c3f44a677 <|
  consChunk 288 0x80000000001080007e7dec0e80000000016c86a160823c05800000000037ea634a0d4656 <|
  consChunk 288 0x80000000000000121d2d09ee80000000000d99858a76e2b680000000010fa488966d7102 <|
  0x80000000000a3bc253d67b5780000000000a35c70b96259d800000000000000023107839

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7402` pass. -/
theorem node7402_first : firstCheck 7402 node7402 = true := by
  cega

/-- The fields `13` to `24` of the node `7402` pass. -/
theorem node7402_second : fieldsCheck 13 12 7402 node7402 = true := by
  cega

/-- The stored value of the node `7403`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7403 : ℕ :=
  consChunk 288 0x7ffffffffffff41cce8ac9fd7fffffffffffed954663358780000000000015498390a81b <|
  consChunk 288 0x7ffffffffffffa4d81582a0f800000000000052c5ebad7988000000000000670a36be084 <|
  consChunk 288 0x8000000000000235429e6d7d7ffffffffffffec61c2194ff80000000000003fcfbdcc4f8 <|
  consChunk 288 0x7fffffffffffff139e585a22800000000000024832a3ae537ffffffffffffdc1ea59f1b5 <|
  consChunk 288 0x80000000000000a1751d2a8d8000000000000116ace0b75a7ffffffffffffee2a3424908 <|
  consChunk 288 0x80000000000000b8a2c534667fffffffffffff20614df9e58000000000000005e1567244 <|
  consChunk 288 0x800000000000003a1a47dd7f7fffffffffffff0405477bdd8000000000000107ba655dc9 <|
  consChunk 288 0x800000000000004a30e8767c800000000000001f335e37a18000000000000053a700ca16 <|
  consChunk 288 0x800000035eecea36a660462b800000038295d03ba3972293800000000000000b59c3cf61 <|
  consChunk 288 0x8000000070576871b74580d880000000b4c81eee2c5314b680000001cc9ee91aa313c6c4 <|
  consChunk 288 0x800000000507d48f2fb3053c8000000030cdcfc527b2dc82800000005e43677500d42d08 <|
  consChunk 288 0x800000000b4a8920534d45a78000000013c166e85a2f67b98000000019fa1881f9165a65 <|
  consChunk 288 0x8000000003413b2d5b8002458000000004d5d27e961ac1608000000002d54be3779cf3a2 <|
  consChunk 288 0x8000000003e1abbf8ae4399180000000001910e012bc0ee68000000003aec8ae2f98bcb3 <|
  consChunk 288 0x8000000001c9c085805d0ed28000000001cb8695a608f27f8000000000f14d36ff5a13c9 <|
  consChunk 288 0x800000000010d56aa8f92c8c80000000016d440f380f92e5800000000037d13b3a4f7d7b <|
  consChunk 288 0x8000000000000011c098a24c80000000000d7f56c20120f780000000010bdd6775ff233e <|
  0x80000000000a3ab3a33c2d6280000000000a34d2cd06b8948000000000000000229fcfd5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7403` pass. -/
theorem node7403_first : firstCheck 7403 node7403 = true := by
  cega

/-- The fields `13` to `24` of the node `7403` pass. -/
theorem node7403_second : fieldsCheck 13 12 7403 node7403 = true := by
  cega

/-- The stored value of the node `7404`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7404 : ℕ :=
  consChunk 288 0x7ffffffffffff420f7ca5fe97fffffffffffedb132900790800000000000151acc12885b <|
  consChunk 288 0x7ffffffffffffa54a0cda0bc80000000000005296a2a6f998000000000000673b0333940 <|
  consChunk 288 0x8000000000000237557b5dd57ffffffffffffec51ed2904e80000000000003fdd25f60db <|
  consChunk 288 0x7fffffffffffff11bfabcc89800000000000024563abad547ffffffffffffdc6e30d75aa <|
  consChunk 288 0x80000000000000a1dcb2d01f8000000000000115f3bb02d27ffffffffffffedf98a7387e <|
  consChunk 288 0x80000000000000b5ae6fe4ea7fffffffffffff236905d01280000000000000038fa30b86 <|
  consChunk 288 0x8000000000000038d3396e6d7fffffffffffff02dde3e30e8000000000000105c2f77ec4 <|
  consChunk 288 0x8000000000000046d005c904800000000000001ff791636c80000000000000578454d447 <|
  consChunk 288 0x800000035e8951c48cee31bb8000000385bbe5977ca8f9e68000000000000009df34d974 <|
  consChunk 288 0x80000000703a1f93713d699f80000000b5355b92d29145a080000001cd7b9cb9ad85304b <|
  consChunk 288 0x80000000050acdb86fba7ee180000000310454b25fadc909800000005e4783258f9cea83 <|
  consChunk 288 0x800000000b56602527fd02a18000000013ada4f11dc2bd5b8000000019fe2bbf7c374f9e <|
  consChunk 288 0x800000000343710cae8dbfcb8000000004dc2b4de7db1b8d8000000002db44968f2f68fb <|
  consChunk 288 0x8000000003dbfb6cca6f5641800000000018f62a2051a9478000000003aa9e5734e8bfd4 <|
  consChunk 288 0x8000000001d06f1c890da2938000000001cc2a93a64ac7098000000000f0f3a591806fe8 <|
  consChunk 288 0x8000000000112c92fc753cf880000000016e4145cd22be5b800000000037af41b0fbb0d9 <|
  consChunk 288 0x800000000000001166091ea480000000000d63abf2b04c7c8000000001081a4a6b8126f9 <|
  0x80000000000a399ca23eb9ff80000000000a33d5a414ab8d800000000000000022303862

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7404` pass. -/
theorem node7404_first : firstCheck 7404 node7404 = true := by
  cega

/-- The fields `13` to `24` of the node `7404` pass. -/
theorem node7404_second : fieldsCheck 13 12 7404 node7404 = true := by
  cega

/-- The stored value of the node `7405`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7405 : ℕ :=
  consChunk 288 0x7ffffffffffff425652e69e27fffffffffffedcd00e2280880000000000014ec6be9e832 <|
  consChunk 288 0x7ffffffffffffa5bc6cb2e91800000000000052669bc07248000000000000676839b433a <|
  consChunk 288 0x80000000000002395cbb26847ffffffffffffec42f46c93a80000000000003fe7c50e55f <|
  consChunk 288 0x7fffffffffffff100000c1a280000000000002427d711df47ffffffffffffdcbc84fd7d2 <|
  consChunk 288 0x80000000000000a25837d6ec800000000000011533baf2e77ffffffffffffedca108c707 <|
  consChunk 288 0x80000000000000b2b32d66697fffffffffffff26625e590b800000000000000152629b7d <|
  consChunk 288 0x80000000000000378c93cb667fffffffffffff01e23cb6028000000000000103cbaccba9 <|
  consChunk 288 0x800000000000004394d916a88000000000000020a1f0deb0800000000000005b5fbccd20 <|
  consChunk 288 0x800000035e3dc830c7d296a88000000388ef8cd9c15ed03f80000000000000086a802025 <|
  consChunk 288 0x8000000070205688d75af81380000000b5a74ef65ea744b780000001ce619c5be97bef1c <|
  consChunk 288 0x80000000050dfd4da5df66d480000000313bd87cda42871d800000005e4c9662e18cab68 <|
  consChunk 288 0x800000000b61fdad3caac45c80000000139a1e7a262d1fd2800000001a03a2f67fdcb7c6 <|
  consChunk 288 0x800000000345b311570c01818000000004e2ebb769b3feaf8000000002e15022946bff22 <|
  consChunk 288 0x8000000003d63e1d23a71d53800000000018e0ac040fa8f18000000003a6cb7fb169c724 <|
  consChunk 288 0x8000000001d722330f7c720e8000000001ccceb7feddcd7b8000000000f075a140046579 <|
  consChunk 288 0x80000000001184c48ce9fdec80000000016f7ebbc00b20e680000000003784e5cc906404 <|
  consChunk 288 0x80000000000000110d71e3e480000000000d46f50b663dd18000000001045d7f97804919 <|
  0x80000000000a387d5749f16680000000000a32cf9b0fa734800000000000000021c1b0d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7405` pass. -/
theorem node7405_first : firstCheck 7405 node7405 = true := by
  cega

/-- The fields `13` to `24` of the node `7405` pass. -/
theorem node7405_second : fieldsCheck 13 12 7405 node7405 = true := by
  cega

/-- The stored value of the node `7406`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7406 : ℕ :=
  consChunk 288 0x7ffffffffffff42a1661da647fffffffffffede8b41a676480000000000014be610b2f61 <|
  consChunk 288 0x7ffffffffffffa62f33ed37480000000000005235d1c270c80000000000006791e1a320a <|
  consChunk 288 0x800000000000023b5825eca07ffffffffffffec34d71360780000000000003fefaa5feee <|
  consChunk 288 0x7fffffffffffff0e5e9b2a4f800000000000023f8117d4d77ffffffffffffdd09a3c43a9 <|
  consChunk 288 0x80000000000000a2e6ea92c080000000000001146ceee8e17ffffffffffffed9bcbab8a7 <|
  consChunk 288 0x80000000000000afb2541cfb7fffffffffffff294d1f27df7fffffffffffffff2991e837 <|
  consChunk 288 0x800000000000003646eb98c07fffffffffffff01117871188000000000000101d487031b <|
  consChunk 288 0x80000000000000407f5e9fb180000000000000213327ac49800000000000005f37f2173c <|
  consChunk 288 0x800000035e0a541deae2dce2800000038c30cd111b447a2c8000000000000006fc934424 <|
  consChunk 288 0x80000000700a1a7724bd5f9c80000000b61e1122a962bfd780000001cf51123239bdcd56 <|
  consChunk 288 0x800000000511639f28585cab8000000031745f3f817b4440800000005e52af67b1041fda <|
  consChunk 288 0x800000000b6d61cd84721617800000001386dc66e9f380d4800000001a0a826b95cfbdc1 <|
  consChunk 288 0x80000000034801499f4453058000000004ea13bfd4b7c0158000000002e76db66009da64 <|
  consChunk 288 0x8000000003d07698631ccf74800000000018d0618a5bc1c28000000003a351f7fd63e117 <|
  consChunk 288 0x8000000001ddd6e027bd9a878000000001cd730a5db51faa8000000000efd43583703950 <|
  consChunk 288 0x800000000011dd4b00f86f25800000000170fcdf076ed4bf800000000037529bf8a9f0dd <|
  consChunk 288 0x8000000000000010b6c6aea380000000000d29a10cbdf0f5800000000100a947c96cc484 <|
  0x80000000000a3755fb1f60fb80000000000a31c0ee858322800000000000000021543803

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7406` pass. -/
theorem node7406_first : firstCheck 7406 node7406 = true := by
  cega

/-- The fields `13` to `24` of the node `7406` pass. -/
theorem node7406_second : fieldsCheck 13 12 7406 node7406 = true := by
  cega

/-- The stored value of the node `7407`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7407 : ℕ :=
  consChunk 288 0x7ffffffffffff42f0adb9abc7fffffffffffee044ea49be18000000000001490a9a83522 <|
  consChunk 288 0x7ffffffffffffa6a25f1336e800000000000052044252df8800000000000067b80517ed3 <|
  consChunk 288 0x800000000000023d47a653997ffffffffffffec279368a1280000000000003ff4e6e50d0 <|
  consChunk 288 0x7fffffffffffff0cdab3324e800000000000023c6fd093d97ffffffffffffdd558d4b764 <|
  consChunk 288 0x80000000000000a388199abb80000000000001139f654cd27ffffffffffffed6ebf6564d <|
  consChunk 288 0x80000000000000acad3ade5b7fffffffffffff2c290d30b17ffffffffffffffd152fbe5d <|
  consChunk 288 0x800000000000003502c79e657fffffffffffff006aacd7a680000000000000ffdd874250 <|
  consChunk 288 0x800000000000003d8f87f9e48000000000000021abdea2ca80000000000000630bbcfebc <|
  consChunk 288 0x800000035deef9e63025b2b8800000038f7fad23eed97a9080000000000000059652a3b9 <|
  consChunk 288 0x800000006ff77721937377b680000000b699b7ac3561d50b80000001d04a25c803fbeb45 <|
  consChunk 288 0x80000000051500dabcce2c728000000031adec94395bcea5800000005e59dbfa4ee4358c <|
  consChunk 288 0x800000000b788cb260211c7b800000001373e74ce400998f800000001a12cd905186090c <|
  consChunk 288 0x80000000034a5bc6084531278000000004f1a334034d13e48000000002ed9c7a819496a5 <|
  consChunk 288 0x8000000003caa7a20ce9b01b800000000018c54058b166eb8000000003a0334cae657d93 <|
  consChunk 288 0x8000000001e48a334a1701c28000000001ce17922691b0ec8000000000ef108c9aaeb992 <|
  consChunk 288 0x80000000001235756f003685800000000172bc083f49f5f580000000003718e02dd3c4ff <|
  consChunk 288 0x800000000000001061fb908080000000000d0c1c7df4759e8000000000fcffcd430b7c03 <|
  0x80000000000a3626eaf3063880000000000a30a9ff5f74fc800000000000000020e7ccce

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7407` pass. -/
theorem node7407_first : firstCheck 7407 node7407 = true := by
  cega

/-- The fields `13` to `24` of the node `7407` pass. -/
theorem node7407_second : fieldsCheck 13 12 7407 node7407 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
