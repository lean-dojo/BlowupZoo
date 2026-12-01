/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0470
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3856` to `3863` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3856` to `3863`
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

* `node3856` to `node3863`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3856_first`, `_second` to `node3863_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3856`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3856 : ℕ :=
  consChunk 288 0x7ffffffffffffcd001b415067ffffffffffffc6532ffb4d7800000000000039605cd6e16 <|
  consChunk 288 0x7ffffffffffffe6039beb4bb80000000000001ff6fdd236f800000000000027e29835f62 <|
  consChunk 288 0x80000000000000f928021b047fffffffffffff97b0f95f5180000000000001398063f5c0 <|
  consChunk 288 0x7fffffffffffffb72e5f8f348000000000000085ae459b6c7fffffffffffff450c79a294 <|
  consChunk 288 0x800000000000005bb2ac7c56800000000000004d5ceb08787fffffffffffff9cfa4d8a3f <|
  consChunk 288 0x8000000000000019dcf001057fffffffffffffa6387128db7fffffffffffffe8354d6565 <|
  consChunk 288 0x8000000000000014439f1aff7fffffffffffffcc0e8f334b80000000000000416c244dc5 <|
  consChunk 288 0x80000000000000280225c27b800000000000000d1d8873ef80000000000000397cbe08a1 <|
  consChunk 288 0x80000003c6195922b2e9dc8280000003a7e36c9fc27d03e97ffffffffffffff739626db5 <|
  consChunk 288 0x80000001600ef801bd18732d8000000200ed77309fc8702f80000003158b8ddb43f4711e <|
  consChunk 288 0x80000000115b7c73068fe2828000000098a03e7c45fc3dcb80000000f930f0e7d82d6322 <|
  consChunk 288 0x80000000203f8cf6ce99fb9f800000003dfc42e2f1a3336280000000674fc037f6391452 <|
  consChunk 288 0x80000000057e99b4c5b552528000000011c77790e51174bf800000000a78947910519702 <|
  consChunk 288 0x800000000a2463506786ca458000000000d574559fbe26a9800000000d792658cc70e8f0 <|
  consChunk 288 0x80000000041f9af9d21c27488000000005160137719d4bc580000000020875bf3d2cf780 <|
  consChunk 288 0x8000000000682e471e8c605380000000049c2d10bc3edd6180000000009ad98cd32d09e1 <|
  consChunk 288 0x8000000000000000157c08fd80000000004b373ff3383c678000000002782e426a1c18da <|
  0x8000000000066fb686b3a52d8000000000066f01e981a7ff8000000000000000016d6a15

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3856` pass. -/
theorem node3856_first : firstCheck 3856 node3856 = true := by
  cega

/-- The fields `13` to `24` of the node `3856` pass. -/
theorem node3856_second : fieldsCheck 13 12 3856 node3856 = true := by
  cega

/-- The stored value of the node `3857`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3857 : ℕ :=
  consChunk 288 0x7ffffffffffffcd1310098347ffffffffffffc6715384eb28000000000000393e02168d7 <|
  consChunk 288 0x7ffffffffffffe5ff7fa286e80000000000001ff6cfe4d40800000000000027db1b386da <|
  consChunk 288 0x80000000000000f994100ace7fffffffffffff978b4744518000000000000139e2e6e40b <|
  consChunk 288 0x7fffffffffffffb6f619db9b8000000000000085f83c2e4e7fffffffffffff44a7dd0d4d <|
  consChunk 288 0x800000000000005bdd8f8d22800000000000004d0d65036b7fffffffffffff9cbfd8edae <|
  consChunk 288 0x800000000000001a072880a27fffffffffffffa6250d6e987fffffffffffffe862cdc118 <|
  consChunk 288 0x80000000000000144fdcd28f7fffffffffffffcbe0d47c1480000000000000418394ba25 <|
  consChunk 288 0x80000000000000283fa68c3b800000000000000d31cb53318000000000000039bceab62b <|
  consChunk 288 0x80000003c17e716c9aceec4c80000003a3450d5be716a45d7ffffffffffffff71c3d459e <|
  consChunk 288 0x800000015ebb476b339cd47b80000001fecf8d24eb9b0b92800000031203a13153dfb000 <|
  consChunk 288 0x800000001150634613ced074800000009833660b794f578680000000f85afd80a23ab50c <|
  consChunk 288 0x8000000020465524041bebcb800000003df1f71ee5e2796080000000671d53a3454f05c1 <|
  consChunk 288 0x800000000575db41567f5f4d8000000011d65f0825a1b911800000000a7eb23e6207881c <|
  consChunk 288 0x800000000a26ef68990e99c28000000000d5e15bc0bb8bf0800000000d865581c373360b <|
  consChunk 288 0x800000000428857b5486e47580000000051274e1e716efd48000000002113b161b6fda1a <|
  consChunk 288 0x800000000067482dec21d1218000000004a08b58b43a6d4b80000000009a1bb20a602373 <|
  consChunk 288 0x80000000000000001551de0d80000000004a8571f0754c1280000000027934d770af62ce <|
  0x8000000000066696dae20e0d80000000000665e2bce7d8ef8000000000000000016b616e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3857` pass. -/
theorem node3857_first : firstCheck 3857 node3857 = true := by
  cega

/-- The fields `13` to `24` of the node `3857` pass. -/
theorem node3857_second : fieldsCheck 13 12 3857 node3857 = true := by
  cega

/-- The stored value of the node `3858`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3858 : ℕ :=
  consChunk 288 0x7ffffffffffffcd27c4a407b7ffffffffffffc691591854a80000000000003919d55783b <|
  consChunk 288 0x7ffffffffffffe5fc5a7f62380000000000001ff573a00af800000000000027d22f824d6 <|
  consChunk 288 0x80000000000000f9f74e42937fffffffffffff97695ac4cd800000000000013a39e826cf <|
  consChunk 288 0x7fffffffffffffb6c03380b180000000000000863de1f89d7fffffffffffff444996a345 <|
  consChunk 288 0x800000000000005c05812de5800000000000004cbb1ba19e7fffffffffffff9c886da2a0 <|
  consChunk 288 0x800000000000001a313ff2397fffffffffffffa6152da5577fffffffffffffe891e178b6 <|
  consChunk 288 0x80000000000000145a0d1eb57fffffffffffffcbb475867280000000000000419783d346 <|
  consChunk 288 0x80000000000000287c897300800000000000000d4421f5698000000000000039fb33ca49 <|
  consChunk 288 0x80000003bcdc14596ecacb16800000039e9f79554d6b09c77ffffffffffffff700c8b8ec <|
  consChunk 288 0x800000015d64af975afbe44180000001fcadb4f32114ba93800000030e75b239ea018c32 <|
  consChunk 288 0x800000001145071d5d754f0e8000000097c4881141c37b5d80000000f7828fe56bbb9a69 <|
  consChunk 288 0x80000000204c272ad837e31a800000003de61b802c4ec2af8000000066e8f7448128cab7 <|
  consChunk 288 0x80000000056d09648346eb678000000011e4bc09a0dcd28d800000000a847831d4e1070a <|
  consChunk 288 0x800000000a295682e68aa5ec8000000000d65061d632baa9800000000d93385b9f7a2ffa <|
  consChunk 288 0x8000000004318f6bd36eb26a80000000050edf394ea435d080000000021a10382427f2f1 <|
  consChunk 288 0x80000000006663529bad546d8000000004a51abcdeefe1d7800000000099671fcfaf7e81 <|
  consChunk 288 0x800000000000000015278142800000000049ca8a2830dec280000000027a7b8d354668cb <|
  0x8000000000065d71f7136af48000000000065cbe5b6877fb80000000000000000169570c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3858` pass. -/
theorem node3858_first : firstCheck 3858 node3858 = true := by
  cega

/-- The fields `13` to `24` of the node `3858` pass. -/
theorem node3858_second : fieldsCheck 13 12 3858 node3858 = true := by
  cega

/-- The stored value of the node `3859`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3859 : ℕ :=
  consChunk 288 0x7ffffffffffffcd3e3df4a907ffffffffffffc6b3453efaa800000000000038f3d283ca4 <|
  consChunk 288 0x7ffffffffffffe5fa31304ab80000000000001ff2e443770800000000000027c7d04aa38 <|
  consChunk 288 0x80000000000000fa517e6a7a7fffffffffffff974b4bd04d800000000000013a85245344 <|
  consChunk 288 0x7fffffffffffffb68cc6932580000000000000867f0db7e37fffffffffffff43f1dbb2cc <|
  consChunk 288 0x800000000000005c2a62bc12800000000000004c6611acf77fffffffffffff9c542e5c1d <|
  consChunk 288 0x800000000000001a5b1daba97fffffffffffffa608e64d557fffffffffffffe8c27b0d0d <|
  consChunk 288 0x80000000000000146237a76c7fffffffffffffcb898f93868000000000000041a7ea97c8 <|
  consChunk 288 0x8000000000000028b8b374cb800000000000000d54943806800000000000003a377b5b0e <|
  consChunk 288 0x80000003b8319cb6ec4024a48000000399f2187b4051e2cc7ffffffffffffff6e7018c1d <|
  consChunk 288 0x800000015c0ae202220003c980000001fa87836819fca460800000030ae12ac6364cfc35 <|
  consChunk 288 0x80000000113963d6f3f858e780000000975380b1f420d18280000000f6a76ec1edcba725 <|
  consChunk 288 0x800000002050f716f3587286800000003dd89e00bd9495b78000000066b29169e110ff8f <|
  consChunk 288 0x80000000056424143979f2708000000011f284ec0b8d417a800000000a89e17d674dc608 <|
  consChunk 288 0x800000000a2b9372cb07672c8000000000d6c189dc7eb68a800000000d9fc659a1bea87c <|
  consChunk 288 0x80000000043ab4d1671f1a1c80000000050b3f786239694a800000000222f2c80c17dc70 <|
  consChunk 288 0x80000000006582108b31c7848000000004a9d6ed1d95ea68800000000098bd8bbcaf3b8f <|
  consChunk 288 0x800000000000000014fcf3ad800000000049084b530191ba80000000027c0026894a6b0f <|
  0x8000000000065446e6f400648000000000065393d0aa03cb800000000000000001674af8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3859` pass. -/
theorem node3859_first : firstCheck 3859 node3859 = true := by
  cega

/-- The fields `13` to `24` of the node `3859` pass. -/
theorem node3859_second : fieldsCheck 13 12 3859 node3859 = true := by
  cega

/-- The stored value of the node `3860`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3860 : ℕ :=
  consChunk 288 0x7ffffffffffffcd567ef35937ffffffffffffc6d71a77400800000000000038cbf77fa53 <|
  consChunk 288 0x7ffffffffffffe5f90726cf880000000000001fef1e76791800000000000027bbfa67146 <|
  consChunk 288 0x80000000000000faa27054747fffffffffffff97312cbd4b800000000000013ac4684718 <|
  consChunk 288 0x7fffffffffffffb65be7bb158000000000000086bb9f223d7fffffffffffff43a0d5dd1e <|
  consChunk 288 0x800000000000005c4c1c3702800000000000004c0e4bf2937fffffffffffff9c23366c2f <|
  consChunk 288 0x800000000000001a84acb0547fffffffffffffa60046bba87fffffffffffffe8f48dfc6d <|
  consChunk 288 0x80000000000000146863cc467fffffffffffffcb603b509d8000000000000041b4c48d3e <|
  consChunk 288 0x8000000000000028f40c4b83800000000000000d63298f45800000000000003a71a788f2 <|
  consChunk 288 0x80000003b37e79d54def9b5380000003953c65e4e1d42f767ffffffffffffff6cee49eb0 <|
  consChunk 288 0x800000015aad9a1fcbc213c980000001f85c9ab6f66791b8800000030745875b876bbe58 <|
  consChunk 288 0x80000000112d75d7703bea048000000096e030ba126c23fa80000000f5c9682a0b2787d4 <|
  consChunk 288 0x800000002054b9ba88775e7c800000003dc96e5a4bf9787780000000667a0b7ff26dba20 <|
  consChunk 288 0x80000000055b2b4026c2b2628000000011ffb03bd669fd7d800000000a8ee97fbd539a5e <|
  consChunk 288 0x800000000a2da14796aa58f88000000000d734a588c4eedd800000000dabf70f56db59b1 <|
  consChunk 288 0x800000000443f18685a1782280000000050794ce985bfc5380000000022be005bfa84352 <|
  consChunk 288 0x800000000064a6917eea894b8000000004aebb96f2a1fcd5800000000098206592f6c4f0 <|
  consChunk 288 0x800000000000000014d23663800000000048406c2b36e7db80000000027dc04f28944736 <|
  0x8000000000064b14e1dd25988000000000064a62540023d5800000000000000001653d37

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3860` pass. -/
theorem node3860_first : firstCheck 3860 node3860 = true := by
  cega

/-- The fields `13` to `24` of the node `3860` pass. -/
theorem node3860_second : fieldsCheck 13 12 3860 node3860 = true := by
  cega

/-- The stored value of the node `3861`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3861 : ℕ :=
  consChunk 288 0x7ffffffffffffcd7087deb4a7ffffffffffffc6fcd85f107800000000000038a244f64a7 <|
  consChunk 288 0x7ffffffffffffe5f8de041b580000000000001fea20e927a800000000000027aeacfe9c7 <|
  consChunk 288 0x80000000000000faea0930fd7fffffffffffff971b078139800000000000013af79913be <|
  consChunk 288 0x7fffffffffffffb62da32d248000000000000086f383c7b37fffffffffffff43569ce46a <|
  consChunk 288 0x800000000000005c6a9fce6e800000000000004bb3d19fbf7fffffffffffff9bf595a795 <|
  consChunk 288 0x800000000000001aadde1a507fffffffffffffa5fb56d3567fffffffffffffe9280ff64a <|
  consChunk 288 0x80000000000000146c97aca77fffffffffffffcb388a5f0a8000000000000041be1031f8 <|
  consChunk 288 0x80000000000000292e7f8987800000000000000d6fe7fa44800000000000003aa9a435a1 <|
  consChunk 288 0x80000003aec24851dd9a24bc80000003907e06b3e146790e7ffffffffffffff6b86fc413 <|
  consChunk 288 0x80000001594caa72a8eca08a80000001f62cbb3fd014dd028000000303a26de6cc253b0f <|
  consChunk 288 0x8000000011213ae287331e5c80000000966a84c007f4a73f80000000f4e85c040d8ffc4f <|
  consChunk 288 0x80000000205766925c3a3db3800000003db8818045571c6b80000000663f57666d13431c <|
  consChunk 288 0x8000000005521eccfcf4ab6f80000000120c35cf7b3fa80d800000000a938c72eacce93a <|
  consChunk 288 0x800000000a2f7bb6b8b33c6d8000000000d7a917ee436813800000000db7c2f5d4be20c2 <|
  consChunk 288 0x80000000044d416e4251eef1800000000503de5a64e0ac0b800000000234d4e00267d8fa <|
  consChunk 288 0x800000000063d2a390cc99738000000004b3c4922af89c7280000000009790ace109636b <|
  consChunk 288 0x800000000000000014a74a77800000000047747a353749c680000000027fb9ac288fa640 <|
  0x80000000000641db7724217f800000000006412974ba911a800000000000000001632dd2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3861` pass. -/
theorem node3861_first : firstCheck 3861 node3861 = true := by
  cega

/-- The fields `13` to `24` of the node `3861` pass. -/
theorem node3861_second : fieldsCheck 13 12 3861 node3861 = true := by
  cega

/-- The stored value of the node `3862`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3862 : ℕ :=
  consChunk 288 0x7ffffffffffffcd8c56039497ffffffffffffc7247b7be0680000000000003876be8e922 <|
  consChunk 288 0x7ffffffffffffe5f9b5696da80000000000001fe3ec858bd8000000000000279fe9bd59c <|
  consChunk 288 0x80000000000000fb28461da57fffffffffffff9708dcb9c3800000000000013b1eb6ad0c <|
  consChunk 288 0x7fffffffffffffb601fb7c1d800000000000008726b8ec8b7fffffffffffff4313346122 <|
  consChunk 288 0x800000000000005c85eb3d3f800000000000004b56ac23277fffffffffffff9bcb4eca9d <|
  consChunk 288 0x800000000000001ad6aa2cc47fffffffffffffa5fa1651a27fffffffffffffe95cf98c9e <|
  consChunk 288 0x80000000000000146ed787a97fffffffffffffcb128664a58000000000000041c3ceda22 <|
  consChunk 288 0x800000000000002967fcc8db800000000000000d7ad36341800000000000003adf637877 <|
  consChunk 288 0x80000003a9fce0c1a62f2640800000038bb6d7957c647b0f7ffffffffffffff6a3a2441f <|
  consChunk 288 0x8000000157e8046eed667a1c80000001f3f7cd8ce33d9a9780000002fff7bb28016dd30f <|
  consChunk 288 0x800000001114b2a5de7b5f938000000095f279a5672bef4f80000000f4044270edbddbf2 <|
  consChunk 288 0x800000002058f91f6a3a77cb800000003da5d4000c78e4d480000000660272ed6c589a31 <|
  consChunk 288 0x800000000548fe929170d24b8000000012180f9b93cd2a42800000000a97c7e8113ba444 <|
  consChunk 288 0x800000000a311f633f7380318000000000d81dce77bcf8c7800000000dc324029113a6f3 <|
  consChunk 288 0x800000000456a0a2e7b218268000000005001b2683ed841580000000023dce148768f959 <|
  consChunk 288 0x80000000006307a2273942b18000000004b8ee00bb7ef69b8000000000970edc1d32efb0 <|
  consChunk 288 0x8000000000000000147c30fd800000000046a5c7a372f07a800000000281e9e800c873c0 <|
  0x800000000006389aaa8f295a80000000000637e9369a1ab1800000000000000001611ccf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3862` pass. -/
theorem node3862_first : firstCheck 3862 node3862 = true := by
  cega

/-- The fields `13` to `24` of the node `3862` pass. -/
theorem node3862_second : fieldsCheck 13 12 3862 node3862 = true := by
  cega

/-- The stored value of the node `3863`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3863 : ℕ :=
  consChunk 288 0x7ffffffffffffcda9e424b0a7ffffffffffffc74dfdaae9d800000000000038496a7d7bc <|
  consChunk 288 0x7ffffffffffffe5fb8b3611680000000000001fdc842769f8000000000000278fb47f307 <|
  consChunk 288 0x80000000000000fb5d3988c67fffffffffffff96faa4b908800000000000013b39d8d0e9 <|
  consChunk 288 0x7fffffffffffffb5d8ea817e80000000000000875549fb667fffffffffffff42d68dd656 <|
  consChunk 288 0x800000000000005c9e06a9b1800000000000004af6e69a3e7fffffffffffff9ba458b3a5 <|
  consChunk 288 0x800000000000001aff0fd6c77fffffffffffffa5fc7dd1067fffffffffffffe993463d57 <|
  consChunk 288 0x80000000000000146f2595a87fffffffffffffcaee31d4db8000000000000041c6040186 <|
  consChunk 288 0x8000000000000029a076e6f7800000000000000d83ed8d26800000000000003b12dcbbdc <|
  consChunk 288 0x80000003a52e59163fe4cbaa8000000386e6edfcfdb456f67ffffffffffffff6907ce874 <|
  consChunk 288 0x80000001567fb973d48a67a880000001f1bde35c07b930f380000002fc4583f162e1a35d <|
  consChunk 288 0x800000001107ded736323b618000000095781d77c1ee7f9b80000000f31d2cc9ccfddff1 <|
  consChunk 288 0x80000000205971681d029274800000003d916abe5f5f3cd38000000065c368b3255e3647 <|
  consChunk 288 0x80000000053fca5d3db905a38000000012233a16f5e0fa26800000000a9b9afbd955d24d <|
  consChunk 288 0x800000000a3289f2ffe541e88000000000d891527f26d0da800000000dce15ee4c2f92e0 <|
  consChunk 288 0x8000000004600b94cf5aa5bb8000000004fc4a2afb8c8d19800000000246c857567b1e4c <|
  consChunk 288 0x800000000062467708f540de8000000004be345b19af711b8000000000969aedd3c042b8 <|
  consChunk 288 0x80000000000000001450eb07800000000045d5686f6011238000000002844eb7cf9cfd07 <|
  0x8000000000062f52fe6969b78000000000062ea21be4ac108000000000000000015f0a35

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3863` pass. -/
theorem node3863_first : firstCheck 3863 node3863 = true := by
  cega

/-- The fields `13` to `24` of the node `3863` pass. -/
theorem node3863_second : fieldsCheck 13 12 3863 node3863 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
