/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0034
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `368` to `375` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `368` to `375`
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

* `node0368` to `node0375`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0368_first`, `_second` to `node0375_first`, `_second`: the two tests of a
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

/-- The stored value of the node `368`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0368 : ℕ :=
  consChunk 288 0x80000000000000025960bb2d8000000000000004d0171c6a7ffffffffffffffaddf7fc09 <|
  consChunk 288 0x7ffffffffffffffe393056bd80000000000000009beefbc67ffffffffffffffee8312678 <|
  consChunk 288 0x7ffffffffffffffff661de107fffffffffffffffe59c7038800000000000000197971fe0 <|
  consChunk 288 0x8000000000000000c3a06bfc7ffffffffffffffe112ebce38000000000000001a90c9602 <|
  consChunk 288 0x80000000000000017292478e800000000000000247e51ff58000000000000000e3ba035d <|
  consChunk 288 0x8000000000000001d511ed6d7ffffffffffffffed722d07e7ffffffffffffffef3b4de46 <|
  consChunk 288 0x7ffffffffffffffdda508f647fffffffffffffff7eb7cf547ffffffffffffffe69ec089e <|
  consChunk 288 0x7fffffffffffffff45539db77ffffffffffffffff3ec99117ffffffffffffffe62f5899e <|
  consChunk 288 0x800000000160f441337d0bbd80000000046aa6f2e10238df7ffffffffffffffe7fc3cada <|
  consChunk 288 0x800000000058debec6180a7c8000000000cbebee99893d0c80000000002a3596168a7d2f <|
  consChunk 288 0x8000000000083920af4b7bb680000000004a9e3e9338db0d8000000000094f6e3939fdcc <|
  consChunk 288 0x80000000001cff42e9f35ad7800000000004398d7ba2b2908000000000320525b109d1e6 <|
  consChunk 288 0x800000000010f0a101d0d58a80000000001db698c564c52680000000000fa22e2275c6c6 <|
  consChunk 288 0x800000000003ce5ba749ad8f8000000000090eeaf3b8d3fa800000000004db8eaf384cb6 <|
  consChunk 288 0x80000000001103ccc225f18680000000000d3f3a66e18a0a800000000017bc20c0d4da74 <|
  consChunk 288 0x8000000000031acf305a95e6800000000008755246e22b0f8000000000103758830c430d <|
  consChunk 288 0x8000000000000000321fac4b80000000000e9f68dcc303a380000000000253e9c77a1b06 <|
  0x800000000000776db0ae04a880000000000076f4c104a4de8000000000000000032eb467

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `368` pass. -/
theorem node0368_first : firstCheck 368 node0368 = true := by
  cega

/-- The fields `13` to `24` of the node `368` pass. -/
theorem node0368_second : fieldsCheck 13 12 368 node0368 = true := by
  cega

/-- The stored value of the node `369`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0369 : ℕ :=
  consChunk 288 0x80000000000000027a3621df80000000000000043eb533657ffffffffffffffbe27415e5 <|
  consChunk 288 0x7ffffffffffffffe2cbb943c80000000000000005d76219b7ffffffffffffffe86e1391a <|
  consChunk 288 0x80000000000000001cca53227fffffffffffffffd3128d338000000000000001cc824501 <|
  consChunk 288 0x8000000000000000dce5bfa87ffffffffffffffdf27fdd238000000000000001b1f4d016 <|
  consChunk 288 0x80000000000000017589879880000000000000025b63a56f8000000000000000f86af3ce <|
  consChunk 288 0x8000000000000001f6a11ab47ffffffffffffffedb913c457fffffffffffffff065f155c <|
  consChunk 288 0x7ffffffffffffffdd746ea6a7fffffffffffffff6d31de437ffffffffffffffe5373fd2b <|
  consChunk 288 0x7fffffffffffffff46f9f60880000000000000000ca0d9c97ffffffffffffffe69aae4f3 <|
  consChunk 288 0x80000000015dd1fb9fe1f81380000000046b68e902b6157f7ffffffffffffffe60c3ddb1 <|
  consChunk 288 0x800000000056dd2ac98b9c598000000000ccdd0316d42fff80000000002bbd1b150521ff <|
  consChunk 288 0x80000000000841de3989873c80000000004bc1248b0a97b4800000000009ed16f1379090 <|
  consChunk 288 0x80000000001dea33e09acb24800000000004690515560f9180000000003092b13fea461b <|
  consChunk 288 0x800000000010caf40c5cbee380000000001ccaa906c530b080000000000fc021bdfa41c9 <|
  consChunk 288 0x800000000003d1507958139e800000000008ec1d9de05d20800000000004cdb171080073 <|
  consChunk 288 0x800000000010ce32e317708680000000000d481c5299aab2800000000018a8d1814edec9 <|
  consChunk 288 0x80000000000361519628ebe9800000000008361f281bfd5380000000000f8338a477ae20 <|
  consChunk 288 0x80000000000000003298e09c80000000000f31aa655e9c6680000000000276c219ef9f95 <|
  0x80000000000077a8184a9ef1800000000000772b3ec255f28000000000000000032fb7da

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `369` pass. -/
theorem node0369_first : firstCheck 369 node0369 = true := by
  cega

/-- The fields `13` to `24` of the node `369` pass. -/
theorem node0369_second : fieldsCheck 13 12 369 node0369 = true := by
  cega

/-- The stored value of the node `370`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0370 : ℕ :=
  consChunk 288 0x80000000000000029ec2e7d48000000000000003aecbfcd57ffffffffffffffce7f32b32 <|
  consChunk 288 0x7ffffffffffffffe1ea04bc580000000000000001f070e5b7ffffffffffffffe230d421f <|
  consChunk 288 0x8000000000000000418968937fffffffffffffffc085479a8000000000000002022db7f6 <|
  consChunk 288 0x8000000000000000f6bd2a987ffffffffffffffdd2161c6d8000000000000001bdc3fb29 <|
  consChunk 288 0x80000000000000017a0b392c80000000000000026e702c1780000000000000010c6e97cb <|
  consChunk 288 0x800000000000000219212c0d7ffffffffffffffedf63988d7fffffffffffffff1a7af124 <|
  consChunk 288 0x7ffffffffffffffdd5e9a85d7fffffffffffffff5c4e54da7ffffffffffffffe3d44be4c <|
  consChunk 288 0x7fffffffffffffff47647e88800000000000000027426a3e7ffffffffffffffe6f21b503 <|
  consChunk 288 0x80000000015ab4cef058e51480000000046c3016d2d282837ffffffffffffffe4124ad2d <|
  consChunk 288 0x800000000054d854eaaf3e1e8000000000cdbeb33b1b5dea80000000002d4b0f9f3c2ce4 <|
  consChunk 288 0x8000000000084917066c298a80000000004cdbec05d7f24080000000000a99db4599c2b9 <|
  consChunk 288 0x80000000001ece4ab6e9c9ab800000000004a958022e204680000000002f1d2e620dfc10 <|
  consChunk 288 0x800000000010a534813b0c3380000000001bd6e6621dc2b580000000000fd7845218775b <|
  consChunk 288 0x800000000003d68d1bfcca4a800000000008d06af2531ae6800000000004cb74066c87af <|
  consChunk 288 0x8000000000108cd0066dc58680000000000d507c7c628ffb8000000000198e88225ab20c <|
  consChunk 288 0x800000000003b407875175fa800000000007fa4aae67a2c880000000000ed0ce703cd84f <|
  consChunk 288 0x80000000000000003315267480000000000fbd44b4d1f1d38000000000029eb1e63af98b <|
  0x80000000000077e302d1aaeb800000000000776236c8295280000000000000000330b037

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `370` pass. -/
theorem node0370_first : firstCheck 370 node0370 = true := by
  cega

/-- The fields `13` to `24` of the node `370` pass. -/
theorem node0370_second : fieldsCheck 13 12 370 node0370 = true := by
  cega

/-- The stored value of the node `371`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0371 : ℕ :=
  consChunk 288 0x8000000000000002c726e5268000000000000003207cadaf7ffffffffffffffdee5ba963 <|
  consChunk 288 0x7ffffffffffffffe0eeac5f37fffffffffffffffe09b0bd77ffffffffffffffdbca49acf <|
  consChunk 288 0x8000000000000000647c371d7fffffffffffffffae0031348000000000000002387e57ea <|
  consChunk 288 0x8000000000000001111ca3de7ffffffffffffffdaff6f4b98000000000000001cc8c9744 <|
  consChunk 288 0x8000000000000001801bdf7180000000000000028106beef80000000000000011fb39bb1 <|
  consChunk 288 0x80000000000000023c78d95a7ffffffffffffffee2a3878d7fffffffffffffff3005b199 <|
  consChunk 288 0x7ffffffffffffffdd6494e9e7fffffffffffffff4c3217007ffffffffffffffe276201b8 <|
  consChunk 288 0x7fffffffffffffff469c7cdd800000000000000043ced5ea7ffffffffffffffe7348abab <|
  consChunk 288 0x8000000001579a9f11773a7a80000000046cf8a28b7d19b67ffffffffffffffe20fdbfef <|
  consChunk 288 0x800000000052d1a1d5b471988000000000ce929e5436b0dd80000000002ee03950a8ccc1 <|
  consChunk 288 0x8000000000084eaf3206897080000000004ded541c0c8b7280000000000b555a36f90dee <|
  consChunk 288 0x80000000001fab2dcf987de8800000000004fa6061d68e8b80000000002da4a605ca315a <|
  consChunk 288 0x8000000000107f6accf2be5c80000000001adc7f15d480dc80000000000fe86998cca467 <|
  consChunk 288 0x800000000003dddc301710cb800000000008bbbdd2c0c37a800000000004d5204bb2f233 <|
  consChunk 288 0x80000000001040008150447680000000000d585316c2245180000000001a6c1a95f9e2d9 <|
  consChunk 288 0x80000000000412849bd32088800000000007c245f7ef293e80000000000e20c2ce904177 <|
  consChunk 288 0x800000000000000033948ebd800000000010415e2b6c0828800000000002cb33a60cc042 <|
  0x800000000000781e13449c7d80000000000077994c0c9377800000000000000003319d5f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `371` pass. -/
theorem node0371_first : firstCheck 371 node0371 = true := by
  cega

/-- The fields `13` to `24` of the node `371` pass. -/
theorem node0371_second : fieldsCheck 13 12 371 node0371 = true := by
  cega

/-- The stored value of the node `372`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0372 : ℕ :=
  consChunk 288 0x8000000000000002f33b6f248000000000000002939e236a7ffffffffffffffef5db3bc1 <|
  consChunk 288 0x7ffffffffffffffdfd77bb547fffffffffffffffa260a6a37ffffffffffffffd53d31607 <|
  consChunk 288 0x800000000000000085a3c8907fffffffffffffff9b80fad580000000000000026f80dff6 <|
  consChunk 288 0x80000000000000012beb6cc37ffffffffffffffd8c4032bb8000000000000001de421d40 <|
  consChunk 288 0x800000000000000187d01cd880000000000000029326e56f8000000000000001321540b4 <|
  consChunk 288 0x800000000000000260985a307ffffffffffffffee54f83407fffffffffffffff47002575 <|
  consChunk 288 0x7ffffffffffffffdd872a71e7fffffffffffffff3cf63fe27ffffffffffffffe11d37e0c <|
  consChunk 288 0x7fffffffffffffff44b382d38000000000000000623e7e0c7ffffffffffffffe7619250d <|
  consChunk 288 0x80000000015480d0f31615b780000000046dbd9c088207197ffffffffffffffe006ab472 <|
  consChunk 288 0x800000000050cab6c1ba000d8000000000cf5aff18c19b368000000000307dd76c70b10c <|
  consChunk 288 0x8000000000085284b3203f6780000000004ef3cf222cfd7f80000000000c1f00bd15b0ed <|
  consChunk 288 0x80000000002080ad6ecf6be88000000000055c02d3cc519e80000000002c28fbf89f1fe2 <|
  consChunk 288 0x800000000010599f8fe14d23800000000019dcbcb2ab0ca580000000000ff2f4dc753f4f <|
  consChunk 288 0x800000000003e6ffeb28c7d9800000000008adfd2b3fe589800000000004eae88b3113d5 <|
  consChunk 288 0x80000000000fe82bcf5145a980000000000d5f98797cadcd80000000001b4056b656939a <|
  consChunk 288 0x8000000000047c4dd58be68e8000000000078e789058d1a480000000000d73b832a5d624 <|
  consChunk 288 0x800000000000000034172aa1800000000010bd2c59d8063b800000000002fbbf0223c7bd <|
  0x8000000000007858e01bcd2780000000000077d014fcd878800000000000000003327f33

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `372` pass. -/
theorem node0372_first : firstCheck 372 node0372 = true := by
  cega

/-- The fields `13` to `24` of the node `372` pass. -/
theorem node0372_second : fieldsCheck 13 12 372 node0372 = true := by
  cega

/-- The stored value of the node `373`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0373 : ℕ :=
  consChunk 288 0x8000000000000003229cb165800000000000000207c6cee97ffffffffffffffffedd4b7f <|
  consChunk 288 0x7ffffffffffffffde9fa92ef7fffffffffffffff64b4b1597ffffffffffffffce8f90b45 <|
  consChunk 288 0x8000000000000000a5207e457fffffffffffffff88f9444c8000000000000002a764b06d <|
  consChunk 288 0x80000000000000014703e68d7ffffffffffffffd6724f39a8000000000000001f2bcd908 <|
  consChunk 288 0x8000000000000001914a7c548000000000000002a4d324838000000000000001435de0b3 <|
  consChunk 288 0x800000000000000285781ea67ffffffffffffffee75c6f4c7fffffffffffffff5f6e2e10 <|
  consChunk 288 0x7ffffffffffffffddc6f043c7fffffffffffffff2ea991c97ffffffffffffffdfca45074 <|
  consChunk 288 0x7fffffffffffffff41c2748780000000000000008284fbfe7ffffffffffffffe7795f0bb <|
  consChunk 288 0x80000000015164e16534b8f480000000046e7a13429e4bdb7ffffffffffffffddf8ade57 <|
  consChunk 288 0x80000000004ec52ea64a90c28000000000d01a266f4576f48000000000322555cf6d0de4 <|
  consChunk 288 0x800000000008547679e64c4480000000004fedc4822f4bcb80000000000cf61decc241e7 <|
  consChunk 288 0x8000000000214ea8b85d9354800000000005ce2b35814e3280000000002aaa1e9c83bd2b <|
  consChunk 288 0x80000000001033db52ffa08f800000000018d8ea8a825ed280000000000ff74da889f03b <|
  consChunk 288 0x800000000003f1b508d9e5d9800000000008a709569c397a8000000000050ce6749dcd9b <|
  consChunk 288 0x80000000000f85ce1e8ab68e80000000000d664536571ffe80000000001c0a10176886d9 <|
  consChunk 288 0x800000000004f0d976bdf1ef8000000000075f41831192ce80000000000cca4eadbfc253 <|
  consChunk 288 0x8000000000000000349d0b928000000000112ff1d9ba63018000000000032fc979d7e72a <|
  0x800000000000789307c982458000000000007806300018a6800000000000000003335594

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `373` pass. -/
theorem node0373_first : firstCheck 373 node0373 = true := by
  cega

/-- The fields `13` to `24` of the node `373` pass. -/
theorem node0373_second : fieldsCheck 13 12 373 node0373 = true := by
  cega

/-- The stored value of the node `374`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0374 : ℕ :=
  consChunk 288 0x800000000000000354c04cd180000000000000017c64a07f800000000000000109f416c8 <|
  consChunk 288 0x7ffffffffffffffdd40ca9f87fffffffffffffff28113de87ffffffffffffffc7c9802ff <|
  consChunk 288 0x8000000000000000c326adf07fffffffffffffff765311918000000000000002e06efc00 <|
  consChunk 288 0x80000000000000016238215f7ffffffffffffffd40e62d61800000000000000209c37f18 <|
  consChunk 288 0x80000000000000019cb5fd418000000000000002b60fde688000000000000001534d25fb <|
  consChunk 288 0x8000000000000002ab1584d67ffffffffffffffee8b96d497fffffffffffffff7955719e <|
  consChunk 288 0x7ffffffffffffffde245199b7fffffffffffffff2154258f7ffffffffffffffde7e1a15b <|
  consChunk 288 0x7fffffffffffffff3de746f78000000000000000a49234b27ffffffffffffffe77c85398 <|
  consChunk 288 0x80000000014e44f49ab0943f80000000046f2a2df05d65f77ffffffffffffffdbe80525b <|
  consChunk 288 0x80000000004cc254232675748000000000d0d1f201b9515c800000000033d7f3e5bca16c <|
  consChunk 288 0x800000000008546b7877b6f5800000000050d9d641b3e56180000000000dd9ff6ffb5b85 <|
  consChunk 288 0x80000000002214efedf12de180000000000650c34632c72c8000000000292832ae4d9687 <|
  consChunk 288 0x8000000000100e26418669b5800000000017d23de2a7d04580000000000ff594c77602dd <|
  consChunk 288 0x800000000003fdb6d4766eef800000000008a6ba0c6a86018000000000053b1db5b55fdf <|
  consChunk 288 0x80000000000f198117dd9d3280000000000d6c5233e30ee380000000001cc82f254e37b3 <|
  consChunk 288 0x8000000000056f8dca2b248880000000000734f7adf779b080000000000c25272b7c2fb8 <|
  consChunk 288 0x80000000000000003526434880000000001198fbbd52221a80000000000366c694cc9615 <|
  0x80000000000078cc471b1462800000000000783b59d87eef800000000000000003342062

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `374` pass. -/
theorem node0374_first : firstCheck 374 node0374 = true := by
  cega

/-- The fields `13` to `24` of the node `374` pass. -/
theorem node0374_second : fieldsCheck 13 12 374 node0374 = true := by
  cega

/-- The stored value of the node `375`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0375 : ℕ :=
  consChunk 288 0x80000000000000038914603d8000000000000000f0ddd085800000000000000217b94c2e <|
  consChunk 288 0x7ffffffffffffffdbb425e997ffffffffffffffeecf633d67ffffffffffffffc0f382a78 <|
  consChunk 288 0x8000000000000000dfeee5567fffffffffffffff6376f0ca80000000000000031ae917c5 <|
  consChunk 288 0x80000000000000017d582c717ffffffffffffffd19c859c4800000000000000223187018 <|
  consChunk 288 0x8000000000000001aa3e8a568000000000000002c6e1d0c2800000000000000161a0a5c4 <|
  consChunk 288 0x8000000000000002d16e3feb7ffffffffffffffee95520b27fffffffffffffff94bb814e <|
  consChunk 288 0x7ffffffffffffffde9fa3a807fffffffffffffff14fc8b977ffffffffffffffdd398d3e6 <|
  consChunk 288 0x7fffffffffffffff3941f1828000000000000000c853e3277ffffffffffffffe76bbe9f7 <|
  consChunk 288 0x80000000014b203fe041749380000000046fcc0015ffafb07ffffffffffffffd9d6e90c7 <|
  consChunk 288 0x80000000004ac2efe8a537a38000000000d1835dacea07e080000000003596746faf0975 <|
  consChunk 288 0x80000000000852580b597ad3800000000051b71af3b3111080000000000eca10203868f6 <|
  consChunk 288 0x800000000022d32af8652700800000000006e3a5c303f1f2800000000027a3b1a97eb1ae <|
  consChunk 288 0x80000000000fe887f619de65800000000016c9c51ca517e380000000000feddc1e76494b <|
  consChunk 288 0x8000000000040ac370eb3eb6800000000008acdd49b8d45c800000000005758185ba2999 <|
  consChunk 288 0x80000000000ea401a2c9229380000000000d71b8ca11fdd780000000001d79be50bfe504 <|
  consChunk 288 0x800000000005f7bf65697e4e8000000000070fe922b6e4c580000000000b84e4f426943e <|
  consChunk 288 0x800000000000000035b2e3c9800000000011f79f8d27175b800000000003a027e8b10c99 <|
  0x800000000000790487b520cf800000000000786f7c1f78c480000000000000000334df7d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `375` pass. -/
theorem node0375_first : firstCheck 375 node0375 = true := by
  cega

/-- The fields `13` to `24` of the node `375` pass. -/
theorem node0375_second : fieldsCheck 13 12 375 node0375 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
