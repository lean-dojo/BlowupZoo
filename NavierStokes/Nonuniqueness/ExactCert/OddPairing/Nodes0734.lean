/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0722
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5872` to `5879` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5872` to `5879`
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

* `node5872` to `node5879`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5872_first`, `_second` to `node5879_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5872`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5872 : ℕ :=
  consChunk 288 0x8000000000000000000466558000000000000000001644177fffffffffffffffffa10a12 <|
  consChunk 288 0x800000000000000000017a727ffffffffffffffffffb722a7ffffffffffffffffffb3731 <|
  consChunk 288 0x8000000000000000000049de80000000000000000002fbca7ffffffffffffffffffec5a0 <|
  consChunk 288 0x800000000000000000003ba6800000000000000000009999800000000000000000009deb <|
  consChunk 288 0x800000000000000000004fad7ffffffffffffffffffecadf7fffffffffffffffffffccec <|
  consChunk 288 0x80000000000000000000c55c800000000000000000008d1780000000000000000000b995 <|
  consChunk 288 0x7fffffffffffffffffff24dc7fffffffffffffffffffd60f7fffffffffffffffffff4db3 <|
  consChunk 288 0x7fffffffffffffffffffb34b7fffffffffffffffffff44287fffffffffffffffffffb34b <|
  consChunk 288 0x8000000000001977ea27ead3800000000004bc73d6b20ad98000000000000000000079b2 <|
  consChunk 288 0x8000000000000032a57ba4fc8000000000000078440d295d8000000000000183985f8035 <|
  consChunk 288 0x800000000000006bc9da7f5d800000000000000060018110800000000000000f0da5e574 <|
  consChunk 288 0x8000000000000001ff2bff028000000000000003554598ac8000000000000009dc53b126 <|
  consChunk 288 0x800000000000000001283f0d80000000000000004e53584b80000000000000003e96df80 <|
  consChunk 288 0x80000000000000001458a9ec80000000000000001554f5ce80000000000000002b2fc68b <|
  consChunk 288 0x800000000000000004e0946980000000000000004250a4b8800000000000000007bd1547 <|
  consChunk 288 0x8000000000000000139f2a46800000000000000009cfd5c8800000000000000053ce7c3f <|
  consChunk 288 0x80000000000000000003cbfe80000000000000000d0b68c380000000000000001650bd1c <|
  0x800000000000388ad964da2b8000000000000646c6f0b0a9800000000000000002807b95

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5872` pass. -/
theorem node5872_first : firstCheck 5872 node5872 = true := by
  cega

/-- The fields `13` to `24` of the node `5872` pass. -/
theorem node5872_second : fieldsCheck 13 12 5872 node5872 = true := by
  cega

/-- The stored value of the node `5873`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5873 : ℕ :=
  consChunk 288 0x80000000000000000005bf6f80000000000000000016e5fd7fffffffffffffffffa328c4 <|
  consChunk 288 0x800000000000000000029ec17ffffffffffffffffffa5aee7ffffffffffffffffffa0b86 <|
  consChunk 288 0x7fffffffffffffffffff47a1800000000000000000033e557ffffffffffffffffffdc0e6 <|
  consChunk 288 0x80000000000000000000abe77fffffffffffffffffffdd20800000000000000000017991 <|
  consChunk 288 0x7fffffffffffffffffffc7677ffffffffffffffffffedd0e800000000000000000006b17 <|
  consChunk 288 0x8000000000000000000058ee80000000000000000000d07f80000000000000000000751c <|
  consChunk 288 0x7fffffffffffffffffff635e8000000000000000000033017fffffffffffffffffff59b2 <|
  consChunk 288 0x7fffffffffffffffffff9ec17fffffffffffffffffff81fe7fffffffffffffffffff852f <|
  consChunk 288 0x800000000000191f1fff1cbd800000000004abc569be7d768000000000000000000048a5 <|
  consChunk 288 0x8000000000000031b92d8ee580000000000000768fc73763800000000000017dc3e6f783 <|
  consChunk 288 0x800000000000006a421c002b8000000000000000482e1bf2800000000000000ec367b9a7 <|
  consChunk 288 0x8000000000000001f0fcb5a3800000000000000336f630718000000000000009acc042b3 <|
  consChunk 288 0x80000000000000000101a037800000000000000045dbebd38000000000000000399b3c20 <|
  consChunk 288 0x800000000000000011fc9cdc8000000000000000146e01f88000000000000000261011ca <|
  consChunk 288 0x8000000000000000026ccb688000000000000000413502ac80000000000000000510fa96 <|
  consChunk 288 0x8000000000000000129f0aa28000000000000000088b30b280000000000000005259c1a3 <|
  consChunk 288 0x80000000000000000003a59780000000000000000c629a518000000000000000159e7575 <|
  0x8000000000003857a99e2b46800000000000063b5313651b80000000000000000278543c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5873` pass. -/
theorem node5873_first : firstCheck 5873 node5873 = true := by
  cega

/-- The fields `13` to `24` of the node `5873` pass. -/
theorem node5873_second : fieldsCheck 13 12 5873 node5873 = true := by
  cega

/-- The stored value of the node `5874`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5874 : ℕ :=
  consChunk 288 0x80000000000000000007aed78000000000000000001828097fffffffffffffffffa49b3c <|
  consChunk 288 0x8000000000000000000439717ffffffffffffffffff8c5ab7ffffffffffffffffff857cb <|
  consChunk 288 0x7ffffffffffffffffffde36d80000000000000000003a6ef7ffffffffffffffffffc5335 <|
  consChunk 288 0x8000000000000000000147ec7ffffffffffffffffffedb0d80000000000000000002ac18 <|
  consChunk 288 0x7fffffffffffffffffff0c437ffffffffffffffffffef11c80000000000000000001450b <|
  consChunk 288 0x7fffffffffffffffffffc63880000000000000000001300f8000000000000000000019a2 <|
  consChunk 288 0x7fffffffffffffffffffb62080000000000000000000b2d47fffffffffffffffffff6750 <|
  consChunk 288 0x7fffffffffffffffffff81077fffffffffffffffffffd4477fffffffffffffffffff440e <|
  consChunk 288 0x80000000000018c795bfb84d8000000000049b3d464978e38000000000000000000006c2 <|
  consChunk 288 0x8000000000000030da384a0e8000000000000074fdbc9b388000000000000178079d19d3 <|
  consChunk 288 0x8000000000000068bc85f0f680000000000000003a9041e1800000000000000e8a286903 <|
  consChunk 288 0x8000000000000001e6f1aebc80000000000000031d934f728000000000000009873c8c57 <|
  consChunk 288 0x800000000000000000f1bcd080000000000000003faf29bd800000000000000035d530f3 <|
  consChunk 288 0x800000000000000010727e70800000000000000013c51748800000000000000022ecc7aa <|
  consChunk 288 0x800000000000000000dbfef48000000000000000403a0c958000000000000000032b1865 <|
  consChunk 288 0x800000000000000011bbaaaa800000000000000007c852358000000000000000511f8ca3 <|
  consChunk 288 0x80000000000000000003807880000000000000000bcdb0268000000000000000153907b8 <|
  0x8000000000003825148c30d780000000000006300c02e3978000000000000000027029d0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5874` pass. -/
theorem node5874_first : firstCheck 5874 node5874 = true := by
  cega

/-- The fields `13` to `24` of the node `5874` pass. -/
theorem node5874_second : fieldsCheck 13 12 5874 node5874 = true := by
  cega

/-- The stored value of the node `5875`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5875 : ℕ :=
  consChunk 288 0x80000000000000000009b14a8000000000000000001984547fffffffffffffffffa5df58 <|
  consChunk 288 0x80000000000000000005e2aa7ffffffffffffffffff720147ffffffffffffffffff69237 <|
  consChunk 288 0x7ffffffffffffffffffc73b68000000000000000000415047ffffffffffffffffffad89d <|
  consChunk 288 0x80000000000000000001e9137ffffffffffffffffffdd0e580000000000000000003e937 <|
  consChunk 288 0x7ffffffffffffffffffe4b2a7fffffffffffffffffff050e80000000000000000002261e <|
  consChunk 288 0x7fffffffffffffffffff2f3080000000000000000001931f7fffffffffffffffffffbbbc <|
  consChunk 288 0x800000000000000000000afb8000000000000000000136c77fffffffffffffffffff74ea <|
  consChunk 288 0x7fffffffffffffffffff621a8000000000000000000028bc7fffffffffffffffffff008e <|
  consChunk 288 0x8000000000001871227ec7458000000000048ade8b5f35ce7fffffffffffffffffffc2fe <|
  consChunk 288 0x8000000000000030208673b880000000000000739a690e0c8000000000000172931154cd <|
  consChunk 288 0x80000000000000673d771c3d800000000000000042dc8a60800000000000000e6eb81265 <|
  consChunk 288 0x8000000000000001e57effe38000000000000003120d554880000000000000097431cca2 <|
  consChunk 288 0x800000000000000001023dec80000000000000003fa96ec9800000000000000035621673 <|
  consChunk 288 0x800000000000000010b0fa95800000000000000013cd3305800000000000000024579eb7 <|
  consChunk 288 0x8000000000000000017557ec80000000000000003f6d4cdc80000000000000000383b4b1 <|
  consChunk 288 0x80000000000000001162158080000000000000000803fbf28000000000000000506ce4ea <|
  consChunk 288 0x800000000000000000035c9680000000000000000b9518e980000000000000001544d149 <|
  0x80000000000037f24514beab8000000000000624c2b45ba2800000000000000002680ee5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5875` pass. -/
theorem node5875_first : firstCheck 5875 node5875 = true := by
  cega

/-- The fields `13` to `24` of the node `5875` pass. -/
theorem node5875_second : fieldsCheck 13 12 5875 node5875 = true := by
  cega

/-- The stored value of the node `5876`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5876 : ℕ :=
  consChunk 288 0x8000000000000000000b45458000000000000000001a76987fffffffffffffffffa7715d <|
  consChunk 288 0x8000000000000000000733f07ffffffffffffffffff5d66b7ffffffffffffffffff52f7e <|
  consChunk 288 0x7ffffffffffffffffffb4dc78000000000000000000468687ffffffffffffffffff9ac01 <|
  consChunk 288 0x8000000000000000000269457ffffffffffffffffffcfb5d80000000000000000004e5a1 <|
  consChunk 288 0x7ffffffffffffffffffdb06c7fffffffffffffffffff16ee80000000000000000002da50 <|
  consChunk 288 0x7ffffffffffffffffffeb55680000000000000000001e15a7fffffffffffffffffff6fb4 <|
  consChunk 288 0x80000000000000000000500880000000000000000001a07f7fffffffffffffffffff80e4 <|
  consChunk 288 0x7fffffffffffffffffff49de800000000000000000006d577ffffffffffffffffffecb1b <|
  consChunk 288 0x800000000000181b6201e1028000000000047aaa51342eff7fffffffffffffffffff8c1d <|
  consChunk 288 0x800000000000002f86d4baa380000000000000724e95b921800000000000016d65995689 <|
  consChunk 288 0x8000000000000065c6d90d4c80000000000000005aabd22e800000000000000e658d3ac2 <|
  consChunk 288 0x8000000000000001ea039fdf800000000000000312039a7380000000000000096cf1e7f4 <|
  consChunk 288 0x8000000000000000012208ec8000000000000000449577c8800000000000000037a3d4e3 <|
  consChunk 288 0x800000000000000012374f6c8000000000000000146753a78000000000000000291e9eb3 <|
  consChunk 288 0x800000000000000003b61b8580000000000000003eb7d8ad800000000000000005b88ae9 <|
  consChunk 288 0x8000000000000000118d8156800000000000000008e9550380000000000000005021a2dc <|
  consChunk 288 0x8000000000000000000339eb80000000000000000bb4eb268000000000000000158a0b9f <|
  0x80000000000037bef3a1382d800000000000061967c08fe180000000000000000260099c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5876` pass. -/
theorem node5876_first : firstCheck 5876 node5876 = true := by
  cega

/-- The fields `13` to `24` of the node `5876` pass. -/
theorem node5876_second : fieldsCheck 13 12 5876 node5876 = true := by
  cega

/-- The stored value of the node `5877`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5877 : ℕ :=
  consChunk 288 0x8000000000000000000c06df8000000000000000001a98a77fffffffffffffffffa9b15f <|
  consChunk 288 0x80000000000000000007de317ffffffffffffffffff53c3b7ffffffffffffffffff489ba <|
  consChunk 288 0x7ffffffffffffffffffab3668000000000000000000488407ffffffffffffffffff91384 <|
  consChunk 288 0x80000000000000000002ab267ffffffffffffffffffc894a800000000000000000056736 <|
  consChunk 288 0x7ffffffffffffffffffd5e397fffffffffffffffffff2535800000000000000000033980 <|
  consChunk 288 0x7ffffffffffffffffffe72868000000000000000000207fd7fffffffffffffffffff452b <|
  consChunk 288 0x80000000000000000000777e80000000000000000001d88d7fffffffffffffffffff89ff <|
  consChunk 288 0x7fffffffffffffffffff3e678000000000000000000094307ffffffffffffffffffeb064 <|
  consChunk 288 0x80000000000017c5d74a21b78000000000046a9f7434a5f67fffffffffffffffffff6d83 <|
  consChunk 288 0x800000000000002ef25b30358000000000000070eccc659680000000000001685a225cc8 <|
  consChunk 288 0x80000000000000645827e05280000000000000006e868efa800000000000000e52797124 <|
  consChunk 288 0x8000000000000001ec9553a9800000000000000312521a5d8000000000000009600b2e7c <|
  consChunk 288 0x8000000000000000013377f080000000000000004946f8d5800000000000000039d7cc40 <|
  consChunk 288 0x8000000000000000137daf28800000000000000014f5016380000000000000002d343b53 <|
  consChunk 288 0x800000000000000005bdf55f80000000000000003df1e07b800000000000000007e1684a <|
  consChunk 288 0x800000000000000011d109b48000000000000000099a995280000000000000004fbeaf39 <|
  consChunk 288 0x80000000000000000003186c80000000000000000be398928000000000000000159f3fa1 <|
  0x800000000000378b1931960f800000000000060df9f001a98000000000000000025819f8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5877` pass. -/
theorem node5877_first : firstCheck 5877 node5877 = true := by
  cega

/-- The fields `13` to `24` of the node `5877` pass. -/
theorem node5877_second : fieldsCheck 13 12 5877 node5877 = true := by
  cega

/-- The stored value of the node `5878`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5878 : ℕ :=
  consChunk 288 0x8000000000000000000bc42480000000000000000019b72b7fffffffffffffffffaccfdb <|
  consChunk 288 0x80000000000000000007b9df7ffffffffffffffffff57b537ffffffffffffffffff4ce10 <|
  consChunk 288 0x7ffffffffffffffffffac5738000000000000000000468147ffffffffffffffffff93241 <|
  consChunk 288 0x80000000000000000002a0147ffffffffffffffffffc92168000000000000000000550df <|
  consChunk 288 0x7ffffffffffffffffffd65ab7fffffffffffffffffff2f23800000000000000000032f94 <|
  consChunk 288 0x7ffffffffffffffffffe73ab80000000000000000001fda47fffffffffffffffffff43e9 <|
  consChunk 288 0x800000000000000000007a7b80000000000000000001d3387fffffffffffffffffff8f9c <|
  consChunk 288 0x7fffffffffffffffffff42c48000000000000000000096597ffffffffffffffffffeb6c2 <|
  consChunk 288 0x800000000000177028d4f8dc8000000000045abaefa30bc07fffffffffffffffffff6ce4 <|
  consChunk 288 0x800000000000002e4b5d0344800000000000006f526303af80000000000001634df7f72c <|
  consChunk 288 0x8000000000000062efffdc3e80000000000000006dc65146800000000000000e1e85d146 <|
  consChunk 288 0x8000000000000001e6406605800000000000000308b4f0cc80000000000000093ec556e2 <|
  consChunk 288 0x80000000000000000124e21e800000000000000048f468e48000000000000000396d6298 <|
  consChunk 288 0x8000000000000000133cfaaf800000000000000014d5bb3280000000000000002cf8194c <|
  consChunk 288 0x800000000000000005dbbcf580000000000000003d03f74e80000000000000000825e8f6 <|
  consChunk 288 0x800000000000000011b62b628000000000000000096a037680000000000000004ec53ab1 <|
  consChunk 288 0x80000000000000000002f81380000000000000000bd1703a8000000000000000153d4a6e <|
  0x8000000000003756c9edebd780000000000006027de24566800000000000000002503e8d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5878` pass. -/
theorem node5878_first : firstCheck 5878 node5878 = true := by
  cega

/-- The fields `13` to `24` of the node `5878` pass. -/
theorem node5878_second : fieldsCheck 13 12 5878 node5878 = true := by
  cega

/-- The stored value of the node `5879`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5879 : ℕ :=
  consChunk 288 0x8000000000000000000a85ce80000000000000000017da9e7fffffffffffffffffb0c55c <|
  consChunk 288 0x80000000000000000006cdd97ffffffffffffffffff68c7b7ffffffffffffffffff5f4cb <|
  consChunk 288 0x7ffffffffffffffffffb7e228000000000000000000409f87ffffffffffffffffffa0228 <|
  consChunk 288 0x800000000000000000024aaf7ffffffffffffffffffd11a880000000000000000004a7a0 <|
  consChunk 288 0x7ffffffffffffffffffdc3c77fffffffffffffffffff34d880000000000000000002c005 <|
  consChunk 288 0x7ffffffffffffffffffeb68180000000000000000001c3f37fffffffffffffffffff6a82 <|
  consChunk 288 0x800000000000000000005a3d8000000000000000000192877fffffffffffffffffff91d9 <|
  consChunk 288 0x7fffffffffffffffffff566f80000000000000000000750f7ffffffffffffffffffedd1c <|
  consChunk 288 0x800000000000171a4df7dc508000000000044af89aaec9457fffffffffffffffffff8940 <|
  consChunk 288 0x800000000000002d91d87bf8800000000000006d81d40cf4800000000000015e40cbe4ca <|
  consChunk 288 0x80000000000000618dab612f8000000000000000583e9c00800000000000000dca3c373e <|
  consChunk 288 0x8000000000000001d6a2d6c78000000000000002f4760ff8800000000000000908d8e8eb <|
  consChunk 288 0x800000000000000000ff3e3080000000000000004334aaaa8000000000000000362b2243 <|
  consChunk 288 0x8000000000000000117eaead800000000000000013e8d9798000000000000000282e2bb5 <|
  consChunk 288 0x800000000000000003f351fc80000000000000003bfa953780000000000000000644df7e <|
  consChunk 288 0x80000000000000001120ff578000000000000000086a1fad80000000000000004d1a59ab <|
  consChunk 288 0x80000000000000000002d8d780000000000000000b6be3c78000000000000000147863ef <|
  0x80000000000037223631d31580000000000005f6fe2ce2028000000000000000024872df

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5879` pass. -/
theorem node5879_first : firstCheck 5879 node5879 = true := by
  cega

/-- The fields `13` to `24` of the node `5879` pass. -/
theorem node5879_second : fieldsCheck 13 12 5879 node5879 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
