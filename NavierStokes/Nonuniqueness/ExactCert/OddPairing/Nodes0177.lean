/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0165
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1416` to `1423` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1416` to `1423`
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

* `node1416` to `node1423`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1416_first`, `_second` to `node1423_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1416`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1416 : ℕ :=
  consChunk 288 0x8000000000000000eda803028000000000000005222a8da47ffffffffffffffb6d918a2b <|
  consChunk 288 0x8000000000000000c19047ed7ffffffffffffffef74e30517ffffffffffffffe92ad805b <|
  consChunk 288 0x7fffffffffffffff9075ef43800000000000000068de18e97fffffffffffffff68324a04 <|
  consChunk 288 0x8000000000000000353143547fffffffffffffffc79b174980000000000000006ac799ad <|
  consChunk 288 0x7fffffffffffffffd4c7da727fffffffffffffffd64f1db98000000000000000347a3d9c <|
  consChunk 288 0x7ffffffffffffffff3680a21800000000000000030ca3d438000000000000000002156fa <|
  consChunk 288 0x7ffffffffffffffff98ac25480000000000000001d07769e7fffffffffffffffe69429da <|
  consChunk 288 0x7fffffffffffffffea46f23f7ffffffffffffffff92e09887fffffffffffffffe110241c <|
  consChunk 288 0x80000000000000005633be9080000000000000004bb60fb17fffffffffffffffff59ef64 <|
  consChunk 288 0x80000000000000003900943b80000000000000004231c6b68000000000000000521ddc81 <|
  consChunk 288 0x800000000000000004da2fca8000000000000000287c0498800000000000000032d9d8eb <|
  consChunk 288 0x800000000000000011986eda80000000000000001aac8ed58000000000000000220cf758 <|
  consChunk 288 0x8000000000000000000c0e2a80000000000000000cd1d40b800000000000000006c40831 <|
  consChunk 288 0x800000000000000002dc8a23800000000000000001dd085c800000000000000009578f73 <|
  consChunk 288 0x80000000000000000478fbde8000000000000000000d25538000000000000000052f322e <|
  consChunk 288 0x800000000000000001852c8d800000000000000001570a6e800000000000000001712565 <|
  consChunk 288 0x800000000000000088275e48800000000000000000fb9aa48000000000000000005e09ed <|
  0x800000000000015cb149ea0880000000000003834aa7480d8000000000000001a78ce7a8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1416` pass. -/
theorem node1416_first : firstCheck 1416 node1416 = true := by
  cega

/-- The fields `13` to `24` of the node `1416` pass. -/
theorem node1416_second : fieldsCheck 13 12 1416 node1416 = true := by
  cega

/-- The stored value of the node `1417`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1417 : ℕ :=
  consChunk 288 0x8000000000000000ea98956380000000000000050f27d87b7ffffffffffffffb7e791276 <|
  consChunk 288 0x8000000000000000bf0fbe3c7ffffffffffffffefad7584a7ffffffffffffffe97ad9284 <|
  consChunk 288 0x7fffffffffffffff91ce89fc8000000000000000676d640f7fffffffffffffff6a1edc18 <|
  consChunk 288 0x8000000000000000348ab4727fffffffffffffffc838cefa80000000000000006977663a <|
  consChunk 288 0x7fffffffffffffffd542e5c97fffffffffffffffd6ef655a800000000000000033e2cfe6 <|
  consChunk 288 0x7ffffffffffffffff378d94f8000000000000000302770ac8000000000000000000dbdd5 <|
  consChunk 288 0x7ffffffffffffffff9b423f780000000000000001cb531fe7fffffffffffffffe6f66f33 <|
  consChunk 288 0x7fffffffffffffffea92821e7ffffffffffffffff958c9e27fffffffffffffffe1767d58 <|
  consChunk 288 0x80000000000000002d7a5c248000000000000000280083527fffffffffffffffff4e9826 <|
  consChunk 288 0x80000000000000001e99c6dd800000000000000023166f3180000000000000002b5266cb <|
  consChunk 288 0x8000000000000000028848a28000000000000000164876f780000000000000001b64f780 <|
  consChunk 288 0x8000000000000000098d02e180000000000000000e3a8d46800000000000000011e2d2ef <|
  consChunk 288 0x80000000000000000006429e800000000000000006f2cfbb80000000000000000398816d <|
  consChunk 288 0x80000000000000000185db45800000000000000000fc9b4e8000000000000000050eee80 <|
  consChunk 288 0x80000000000000000278462280000000000000000006cd72800000000000000002c44b16 <|
  consChunk 288 0x800000000000000000d57c49800000000000000000b4c6d0800000000000000000c2f266 <|
  consChunk 288 0x80000000000000008622d50f80000000000000000083a78e8000000000000000003339ae <|
  0x800000000000014810dd6f59800000000000037ca4bb3cc18000000000000001a780bcc8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1417` pass. -/
theorem node1417_first : firstCheck 1417 node1417 = true := by
  cega

/-- The fields `13` to `24` of the node `1417` pass. -/
theorem node1417_second : fieldsCheck 13 12 1417 node1417 = true := by
  cega

/-- The stored value of the node `1418`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1418 : ℕ :=
  consChunk 288 0x8000000000000000e7db92418000000000000004fcb6cac57ffffffffffffffb8edca2e6 <|
  consChunk 288 0x8000000000000000bcd0d1587ffffffffffffffefe17b9d67ffffffffffffffe9c5a77f2 <|
  consChunk 288 0x7fffffffffffffff92f3700580000000000000006613e2ae7fffffffffffffff6bd24e14 <|
  consChunk 288 0x800000000000000033fb44857fffffffffffffffc8b2f1508000000000000000685570ea <|
  consChunk 288 0x7fffffffffffffffd5a3d9627fffffffffffffffd78e61898000000000000000336a214c <|
  consChunk 288 0x7ffffffffffffffff3771f3180000000000000002f9462c97fffffffffffffffffef7614 <|
  consChunk 288 0x7ffffffffffffffff9e69bcc80000000000000001c74cab27fffffffffffffffe75829a1 <|
  consChunk 288 0x7fffffffffffffffead8a75c7ffffffffffffffff98cb7bf7fffffffffffffffe1d2474b <|
  consChunk 288 0x8000000000000000307ec83480000000000000002ceb28227fffffffffffffffff3b5586 <|
  consChunk 288 0x800000000000000019ed984e80000000000000002026ed6580000000000000002b91f10b <|
  consChunk 288 0x800000000000000001ae17e280000000000000001035e9698000000000000000154218be <|
  consChunk 288 0x8000000000000000058cfb7b8000000000000000087e801380000000000000000b43954e <|
  consChunk 288 0x800000000000000000244a42800000000000000003d6187b800000000000000001ec4518 <|
  consChunk 288 0x80000000000000000149505680000000000000000040feb4800000000000000002e7cd8c <|
  consChunk 288 0x8000000000000000017e23c5800000000000000000322524800000000000000001263bc4 <|
  consChunk 288 0x8000000000000000004045e8800000000000000000c9267d8000000000000000002b0b78 <|
  consChunk 288 0x8000000000000000842606e88000000000000000001dc8108000000000000000006edf55 <|
  0x800000000000014d724860c88000000000000376075fc8e48000000000000001a776bb09

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1418` pass. -/
theorem node1418_first : firstCheck 1418 node1418 = true := by
  cega

/-- The fields `13` to `24` of the node `1418` pass. -/
theorem node1418_second : fieldsCheck 13 12 1418 node1418 = true := by
  cega

/-- The stored value of the node `1419`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1419 : ℕ :=
  consChunk 288 0x8000000000000000e545ff0d8000000000000004eaaac23b7ffffffffffffffb9ee60928 <|
  consChunk 288 0x8000000000000000bab170537fffffffffffffff013360957ffffffffffffffea0dafe11 <|
  consChunk 288 0x7fffffffffffffff94010bf2800000000000000064c6df807fffffffffffffff6d6ad949 <|
  consChunk 288 0x80000000000000003376454e7fffffffffffffffc91dc3eb80000000000000006748b6e7 <|
  consChunk 288 0x7fffffffffffffffd5f97b607fffffffffffffffd82b62e6800000000000000032feeda8 <|
  consChunk 288 0x7ffffffffffffffff36e01fd80000000000000002f08f9757fffffffffffffffffcd4b69 <|
  consChunk 288 0x7ffffffffffffffffa1c297a80000000000000001c3c2b3d7fffffffffffffffe7b8c065 <|
  consChunk 288 0x7fffffffffffffffeb1becfd7ffffffffffffffff9c3cd957fffffffffffffffe228fb60 <|
  consChunk 288 0x80000000000000005d34e9a2800000000000000056d1f15a7fffffffffffffffff251b80 <|
  consChunk 288 0x80000000000000002f284f8880000000000000003c216810800000000000000053112d2c <|
  consChunk 288 0x80000000000000000300eb1280000000000000001b86f483800000000000000025c63d8c <|
  consChunk 288 0x800000000000000008f90c9080000000000000000e4b5f9c800000000000000013baa8c2 <|
  consChunk 288 0x8000000000000000004d96378000000000000000061a7d0880000000000000000325a008 <|
  consChunk 288 0x8000000000000000025c74d4800000000000000000455154800000000000000004b2e71d <|
  consChunk 288 0x8000000000000000025f071d8000000000000000006bca3a800000000000000001adabb9 <|
  consChunk 288 0x800000000000000000418e7a800000000000000001853cef80000000000000000026d149 <|
  consChunk 288 0x80000000000000008230d4ae8000000000000000001ddc2e800000000000000000e10fa6 <|
  0x800000000000014fced1d0b8800000000000036f6a4252728000000000000001a772e1a2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1419` pass. -/
theorem node1419_first : firstCheck 1419 node1419 = true := by
  cega

/-- The fields `13` to `24` of the node `1419` pass. -/
theorem node1419_second : fieldsCheck 13 12 1419 node1419 = true := by
  cega

/-- The stored value of the node `1420`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1420 : ℕ :=
  consChunk 288 0x8000000000000000e2a7d39d8000000000000004d8d1c70c7ffffffffffffffbaec3d62c <|
  consChunk 288 0x8000000000000000b88b88d37fffffffffffffff045295277ffffffffffffffea55a952d <|
  consChunk 288 0x7fffffffffffffff951712738000000000000000637a5c9f7fffffffffffffff6f0a465c <|
  consChunk 288 0x800000000000000032ed98907fffffffffffffffc98fe4ba8000000000000000663541ec <|
  consChunk 288 0x7fffffffffffffffd65449c17fffffffffffffffd8c5a92c8000000000000000328de6ad <|
  consChunk 288 0x7ffffffffffffffff369f1f880000000000000002e7c27867fffffffffffffffffaec8b5 <|
  consChunk 288 0x7ffffffffffffffffa4e236480000000000000001c000d4e7fffffffffffffffe8178d63 <|
  consChunk 288 0x7fffffffffffffffeb5f30e77ffffffffffffffff9f757937fffffffffffffffe280b910 <|
  consChunk 288 0x80000000000000008f3f9904800000000000000083a14a407fffffffffffffffff116e74 <|
  consChunk 288 0x80000000000000004d1afa0a8000000000000000604dc652800000000000000081b51dbd <|
  consChunk 288 0x8000000000000000056bda0b80000000000000002f229df480000000000000003f97c971 <|
  consChunk 288 0x80000000000000001111e16580000000000000001af18af580000000000000002466b30e <|
  consChunk 288 0x80000000000000000060721e80000000000000000bee6bfa800000000000000006478ad6 <|
  consChunk 288 0x800000000000000003e033e1800000000000000001067d3e800000000000000008ff6502 <|
  consChunk 288 0x80000000000000000467161080000000000000000084b5f0800000000000000003ee20d7 <|
  consChunk 288 0x800000000000000000d92d2280000000000000000250145b800000000000000000b9f463 <|
  consChunk 288 0x800000000000000080431fc980000000000000000083c96b8000000000000000012cfd71 <|
  0x800000000000014f3beb27de8000000000000368c9ffe68a8000000000000001a776e97f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1420` pass. -/
theorem node1420_first : firstCheck 1420 node1420 = true := by
  cega

/-- The fields `13` to `24` of the node `1420` pass. -/
theorem node1420_second : fieldsCheck 13 12 1420 node1420 = true := by
  cega

/-- The stored value of the node `1421`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1421 : ℕ :=
  consChunk 288 0x8000000000000000dfd6607e8000000000000004c6ff2a6e7ffffffffffffffbbe9f7743 <|
  consChunk 288 0x8000000000000000b63d45167fffffffffffffff079927707ffffffffffffffea9ffefa0 <|
  consChunk 288 0x7fffffffffffffff9651a2fd80000000000000006223aa1f7fffffffffffffff70ce9be7 <|
  consChunk 288 0x80000000000000003254bf257fffffffffffffffca1d61e58000000000000000650237c5 <|
  consChunk 288 0x7fffffffffffffffd6c2e6797fffffffffffffffd95c8eee80000000000000003205e432 <|
  consChunk 288 0x7ffffffffffffffff375f5bf80000000000000002de5e2477fffffffffffffffff9a9464 <|
  consChunk 288 0x7ffffffffffffffffa76a9ac80000000000000001bb66c037fffffffffffffffe874026c <|
  consChunk 288 0x7fffffffffffffffeba5053a7ffffffffffffffffa2168f17fffffffffffffffe2def287 <|
  consChunk 288 0x80000000000000009d9f91b480000000000000008ea6e6967fffffffffffffffff053022 <|
  consChunk 288 0x80000000000000005b3e750e80000000000000006f07f70a800000000000000091477d02 <|
  consChunk 288 0x800000000000000006f23b9d80000000000000003afc714680000000000000004d90a633 <|
  consChunk 288 0x80000000000000001734d52f800000000000000024111d0d80000000000000002f9821fa <|
  consChunk 288 0x8000000000000000004d89ec8000000000000000108b05da800000000000000008c00d0b <|
  consChunk 288 0x80000000000000000496d5b2800000000000000001e5bf1980000000000000000c474791 <|
  consChunk 288 0x800000000000000005ec734780000000000000000068a2478000000000000000060e68e5 <|
  consChunk 288 0x8000000000000000018acf6580000000000000000283880c8000000000000000016b7981 <|
  consChunk 288 0x80000000000000007e5cca31800000000000000000fba1ea80000000000000000114aed0 <|
  0x80000000000001710b9ab3f0800000000000036228f8dc868000000000000001a781c7d8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1421` pass. -/
theorem node1421_first : firstCheck 1421 node1421 = true := by
  cega

/-- The fields `13` to `24` of the node `1421` pass. -/
theorem node1421_second : fieldsCheck 13 12 1421 node1421 = true := by
  cega

/-- The stored value of the node `1422`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1422 : ℕ :=
  consChunk 288 0x8000000000000000dcb56a398000000000000004b514dd8d7ffffffffffffffbce948c59 <|
  consChunk 288 0x8000000000000000b3b043a37fffffffffffffff0b1ecdc37ffffffffffffffeaee4c701 <|
  consChunk 288 0x7fffffffffffffff97c34601800000000000000060bbabc67fffffffffffffff72cbb5ce <|
  consChunk 288 0x800000000000000031a3840e7fffffffffffffffcad370198000000000000000639f293d <|
  consChunk 288 0x7fffffffffffffffd74ef6987fffffffffffffffd9efaeef8000000000000000315b8f4d <|
  consChunk 288 0x7ffffffffffffffff3994de380000000000000002d40d87d7fffffffffffffffff9503be <|
  consChunk 288 0x7ffffffffffffffffa91e8a680000000000000001b58a8667fffffffffffffffe8cdc8cb <|
  consChunk 288 0x7fffffffffffffffebef241c7ffffffffffffffffa3e21487fffffffffffffffe3474335 <|
  consChunk 288 0x80000000000000007c4bec5980000000000000006ea24ba57fffffffffffffffff0393ed <|
  consChunk 288 0x80000000000000004dcfa84280000000000000005c0ce02b800000000000000074c83d4c <|
  consChunk 288 0x80000000000000000651494a8000000000000000353dd7ed800000000000000044167135 <|
  consChunk 288 0x8000000000000000164e2ad18000000000000000221e164880000000000000002c0d5b88 <|
  consChunk 288 0x8000000000000000002464be8000000000000000101ffeb880000000000000000884862d <|
  consChunk 288 0x800000000000000003e885d08000000000000000022b3a7c80000000000000000bd3cb4c <|
  consChunk 288 0x800000000000000005acb5248000000000000000002e8adf8000000000000000064d66f5 <|
  consChunk 288 0x800000000000000001c42adc800000000000000001f463a4800000000000000001a941b5 <|
  consChunk 288 0x80000000000000007c7db66480000000000000000122b5d9800000000000000000ab9fd6 <|
  0x80000000000001863d6356f7800000000000035b91bfce138000000000000001a78e6044

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1422` pass. -/
theorem node1422_first : firstCheck 1422 node1422 = true := by
  cega

/-- The fields `13` to `24` of the node `1422` pass. -/
theorem node1422_second : fieldsCheck 13 12 1422 node1422 = true := by
  cega

/-- The stored value of the node `1423`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1423 : ℕ :=
  consChunk 288 0x8000000000000000d93d062e8000000000000004a309808c7ffffffffffffffbdeab5650 <|
  consChunk 288 0x8000000000000000b0de3cde7fffffffffffffff0eea3b407ffffffffffffffeb4108ab7 <|
  consChunk 288 0x7fffffffffffffff9971120e80000000000000005f40512b7fffffffffffffff750724cb <|
  consChunk 288 0x800000000000000030d7b1317fffffffffffffffcbb5aa63800000000000000062077d52 <|
  consChunk 288 0x7fffffffffffffffd7fb20057fffffffffffffffda7efb0f8000000000000000308bbf33 <|
  consChunk 288 0x7ffffffffffffffff3d5f15280000000000000002c8b8cda7fffffffffffffffff9f333a <|
  consChunk 288 0x7ffffffffffffffffa9ee5c180000000000000001ae4eaa17fffffffffffffffe924d467 <|
  consChunk 288 0x7fffffffffffffffec3e14037ffffffffffffffffa4c7c3d7fffffffffffffffe3bab01b <|
  consChunk 288 0x80000000000000004628ebf680000000000000003d7017fe7fffffffffffffffff0d739e <|
  consChunk 288 0x80000000000000002f850f228000000000000000369b168a8000000000000000432dad8a <|
  consChunk 288 0x80000000000000000409ffb180000000000000002262f27380000000000000002aaca697 <|
  consChunk 288 0x80000000000000000f0782cd80000000000000001697aa4f80000000000000001c9287e9 <|
  consChunk 288 0x80000000000000000006a8ca80000000000000000af7923a800000000000000005bff79f <|
  consChunk 288 0x80000000000000000260a1b08000000000000000019d27e8800000000000000007f997a0 <|
  consChunk 288 0x800000000000000003d6804880000000000000000005d771800000000000000004739f8b <|
  consChunk 288 0x80000000000000000155461c80000000000000000116326d800000000000000001402ac1 <|
  consChunk 288 0x80000000000000007aa5c769800000000000000000d8b69480000000000000000046ebd2 <|
  0x8000000000000151fcfa08d8800000000000035521284f5d8000000000000001a78e5cba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1423` pass. -/
theorem node1423_first : firstCheck 1423 node1423 = true := by
  cega

/-- The fields `13` to `24` of the node `1423` pass. -/
theorem node1423_second : fieldsCheck 13 12 1423 node1423 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
