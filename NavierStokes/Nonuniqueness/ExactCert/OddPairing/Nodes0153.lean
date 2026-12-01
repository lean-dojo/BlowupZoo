/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0141
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1224` to `1231` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1224` to `1231`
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

* `node1224` to `node1231`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1224_first`, `_second` to `node1231_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1224`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1224 : ℕ :=
  consChunk 288 0x8000000000000014a92032cd80000000000000715d208ecf7fffffffffffff9af262f7ef <|
  consChunk 288 0x8000000000000010c91ff26b7fffffffffffffe90bace7f27fffffffffffffe0653fc44a <|
  consChunk 288 0x7ffffffffffffff64b2147eb80000000000000090e98323f7ffffffffffffff2cb344797 <|
  consChunk 288 0x8000000000000004a2b8166b7ffffffffffffffb1640ff9980000000000000094e6339f4 <|
  consChunk 288 0x7ffffffffffffffc3e06d54a7ffffffffffffffc6839c21c800000000000000498f86b71 <|
  consChunk 288 0x7ffffffffffffffeddedbb6880000000000000043ea9e0a47ffffffffffffffffb909420 <|
  consChunk 288 0x7fffffffffffffff791aceef800000000000000285c3bbda7ffffffffffffffdcf2847f1 <|
  consChunk 288 0x7ffffffffffffffe207375907fffffffffffffff6e4406167ffffffffffffffd4dc83e4e <|
  consChunk 288 0x80000000000000045b74b8ac8000000000000007025a65117fffffffffffffffee60fc61 <|
  consChunk 288 0x80000000000000010c6219d68000000000000001812c85878000000000000001a2ec2198 <|
  consChunk 288 0x80000000000000003a3ebf828000000000000000c75ff85c800000000000000110c475fa <|
  consChunk 288 0x800000000000000131f83e4d8000000000000000c4b222be8000000000000000cb06cb5b <|
  consChunk 288 0x800000000000000003f9b52280000000000000008a31874580000000000000002b96e2dc <|
  consChunk 288 0x800000000000000037a2f0d88000000000000000028737d88000000000000000e4f85ca0 <|
  consChunk 288 0x80000000000000008744ae9c800000000000000002cf3de180000000000000003e06808a <|
  consChunk 288 0x8000000000000000020a71c28000000000000000478313f5800000000000000010c3ed4a <|
  consChunk 288 0x800000000000000bbb4b372f800000000000000013b9af9c8000000000000000454f4f3e <|
  0x80000000000001fb0a78eb828000000000001162e85c8bcc8000000000000001a88fae46

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1224` pass. -/
theorem node1224_first : firstCheck 1224 node1224 = true := by
  cega

/-- The fields `13` to `24` of the node `1224` pass. -/
theorem node1224_second : fieldsCheck 13 12 1224 node1224 = true := by
  cega

/-- The stored value of the node `1225`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1225 : ℕ :=
  consChunk 288 0x800000000000001445529ec3800000000000006f498db95c7fffffffffffff9ccdcbd96f <|
  consChunk 288 0x800000000000001078ae59347fffffffffffffe97998eb807fffffffffffffe0fb25208c <|
  consChunk 288 0x7ffffffffffffff67a3cf2738000000000000008e3e634617ffffffffffffff30b443733 <|
  consChunk 288 0x80000000000000048c1ae92e7ffffffffffffffb2e4dba8f800000000000000920fcac24 <|
  consChunk 288 0x7ffffffffffffffc5047c1877ffffffffffffffc78fd2050800000000000000482153ae1 <|
  consChunk 288 0x7ffffffffffffffee41ef00b80000000000000042a1b09747ffffffffffffffffc2f18ec <|
  consChunk 288 0x7fffffffffffffff7b03f8c18000000000000002798797fc7ffffffffffffffdd960799d <|
  consChunk 288 0x7ffffffffffffffe293adb4b7fffffffffffffff708b056d7ffffffffffffffd5aeadab7 <|
  consChunk 288 0x8000000000000003af5cd5c080000000000000069d3b4b2e7fffffffffffffffeef53d6a <|
  consChunk 288 0x80000000000000011e3fd6cd800000000000000144c9a9a38000000000000001c3bf495b <|
  consChunk 288 0x8000000000000000321be2f88000000000000000d12c2ecd8000000000000000e015a557 <|
  consChunk 288 0x8000000000000000f9a2a5a78000000000000000c4f29e748000000000000000a3d5220d <|
  consChunk 288 0x800000000000000003963e02800000000000000085ec571d80000000000000002c474037 <|
  consChunk 288 0x80000000000000003585b5c1800000000000000002fee6668000000000000000bd4408cf <|
  consChunk 288 0x8000000000000000710669bf800000000000000002a94dfa80000000000000003aee9498 <|
  consChunk 288 0x8000000000000000019cbc5e8000000000000000421613c080000000000000000fda18ec <|
  consChunk 288 0x800000000000000b8487e8ae80000000000000001020be5e80000000000000003c397195 <|
  0x80000000000001e50952eb5f8000000000001137e3b817ba8000000000000001a8803dc1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1225` pass. -/
theorem node1225_first : firstCheck 1225 node1225 = true := by
  cega

/-- The fields `13` to `24` of the node `1225` pass. -/
theorem node1225_second : fieldsCheck 13 12 1225 node1225 = true := by
  cega

/-- The stored value of the node `1226`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1226 : ℕ :=
  consChunk 288 0x8000000000000013e3b6fa67800000000000006d40dca0f17fffffffffffff9e9f61a913 <|
  consChunk 288 0x800000000000001029fb26197fffffffffffffe9e52759a07fffffffffffffe18de328f7 <|
  consChunk 288 0x7ffffffffffffff6a8494fc08000000000000008ba164a427ffffffffffffff349e9e4ca <|
  consChunk 288 0x8000000000000004760061207ffffffffffffffb45cbca4a8000000000000008f4991648 <|
  consChunk 288 0x7ffffffffffffffc621f160c7ffffffffffffffc896a29f380000000000000046bba4584 <|
  consChunk 288 0x7ffffffffffffffeea23554d8000000000000004160018e27ffffffffffffffffcc255bd <|
  consChunk 288 0x7fffffffffffffff7ceb90ba80000000000000026d90aec17ffffffffffffffde363c890 <|
  consChunk 288 0x7ffffffffffffffe31d4ec557fffffffffffffff72cc44707ffffffffffffffd67c21c7c <|
  consChunk 288 0x80000000000000031a363eec80000000000000063520d52c7fffffffffffffffef82dbc6 <|
  consChunk 288 0x80000000000000013301583f800000000000000117de3b888000000000000001e00239b7 <|
  consChunk 288 0x80000000000000002c4e3cc18000000000000000dfebec178000000000000000bfe87c05 <|
  consChunk 288 0x8000000000000000cd5048ee8000000000000000ca7a980580000000000000008ac0f377 <|
  consChunk 288 0x80000000000000000317734b800000000000000084d0b10880000000000000002e6e66f8 <|
  consChunk 288 0x800000000000000033613cfe8000000000000000043e076180000000000000009d32aa05 <|
  consChunk 288 0x80000000000000005eb5d36d8000000000000000025d96d7800000000000000039c7da45 <|
  consChunk 288 0x800000000000000001f75f1180000000000000003cb5688d80000000000000000fa2290b <|
  consChunk 288 0x800000000000000b4ee0c84780000000000000000d7fb0a6800000000000000033be93bc <|
  0x80000000000001cee08e62b7800000000000110d634206958000000000000001a8710aaa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1226` pass. -/
theorem node1226_first : firstCheck 1226 node1226 = true := by
  cega

/-- The fields `13` to `24` of the node `1226` pass. -/
theorem node1226_second : fieldsCheck 13 12 1226 node1226 = true := by
  cega

/-- The stored value of the node `1227`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1227 : ℕ :=
  consChunk 288 0x800000000000001384d686fb800000000000006b43739b237fffffffffffffa066d33429 <|
  consChunk 288 0x800000000000000fdd7a1adf7fffffffffffffea4de7e8fa7fffffffffffffe21cfcfaa2 <|
  consChunk 288 0x7ffffffffffffff6d4e43cf18000000000000008915008ae7ffffffffffffff386c5de77 <|
  consChunk 288 0x80000000000000046092754e7ffffffffffffffb5c7143d68000000000000008c988fbc1 <|
  consChunk 288 0x7ffffffffffffffc7354896e7ffffffffffffffc9985f1358000000000000004561dd776 <|
  consChunk 288 0x7ffffffffffffffeefd7403780000000000000040270db487ffffffffffffffffd32cdfc <|
  consChunk 288 0x7fffffffffffffff7ee48107800000000000000262068c9e7ffffffffffffffded36bd27 <|
  consChunk 288 0x7ffffffffffffffe3a36d7157fffffffffffffff751dc3e57ffffffffffffffd743f1b6e <|
  consChunk 288 0x80000000000000028b94409e80000000000000059d2979dd7fffffffffffffffeff5eea6 <|
  consChunk 288 0x800000000000000133166a078000000000000000ec435e418000000000000001d5481ebe <|
  consChunk 288 0x80000000000000002754c80a8000000000000000e288c7138000000000000000a560e693 <|
  consChunk 288 0x8000000000000000aa2eef748000000000000000c8d05f298000000000000000788ea569 <|
  consChunk 288 0x8000000000000000027bb63d800000000000000080273ff480000000000000002f061baf <|
  consChunk 288 0x80000000000000002f709b1880000000000000000584f30c800000000000000082c80df5 <|
  consChunk 288 0x80000000000000004f22699b800000000000000001e3e9c4800000000000000037b2f439 <|
  consChunk 288 0x800000000000000002a716de8000000000000000360c196880000000000000000f48b2b4 <|
  consChunk 288 0x800000000000000b1a4f659c80000000000000000b85050980000000000000002b82a302 <|
  0x80000000000001b4693c8bea80000000000010e3647c0e7d8000000000000001a86221a3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1227` pass. -/
theorem node1227_first : firstCheck 1227 node1227 = true := by
  cega

/-- The fields `13` to `24` of the node `1227` pass. -/
theorem node1227_second : fieldsCheck 13 12 1227 node1227 = true := by
  cega

/-- The stored value of the node `1228`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1228 : ℕ :=
  consChunk 288 0x8000000000000013290e5b9d800000000000006951889ecd7fffffffffffffa223f66885 <|
  consChunk 288 0x800000000000000f937833e17fffffffffffffeab38f07067fffffffffffffe2a820c9d6 <|
  consChunk 288 0x7ffffffffffffff6ffcc19f5800000000000000869acad3c7ffffffffffffff3c1965726 <|
  consChunk 288 0x80000000000000044bed154e7ffffffffffffffb720cd3c08000000000000008a0042968 <|
  consChunk 288 0x7ffffffffffffffc83c30eeb7ffffffffffffffca9545f14800000000000000441668812 <|
  consChunk 288 0x7ffffffffffffffef52139818000000000000003ef7dd9ff7ffffffffffffffffd708da9 <|
  consChunk 288 0x7fffffffffffffff80fc552f80000000000000025703259a7ffffffffffffffdf6dc841b <|
  consChunk 288 0x7ffffffffffffffe425a019a7fffffffffffffff778eb1bb7ffffffffffffffd80570130 <|
  consChunk 288 0x800000000000000204057ebf8000000000000004cbbe9c797ffffffffffffffff0415328 <|
  consChunk 288 0x80000000000000011312b8c78000000000000000bc860b7e80000000000000019a3c8c20 <|
  consChunk 288 0x800000000000000021db71b18000000000000000ce053bc780000000000000008845675b <|
  consChunk 288 0x80000000000000008be552978000000000000000b681e6ff80000000000000006571b13a <|
  consChunk 288 0x800000000000000001e2b694800000000000000072d33a1e80000000000000002b773e61 <|
  consChunk 288 0x800000000000000028fbe360800000000000000005e02a2280000000000000006b866ccd <|
  consChunk 288 0x80000000000000004116a75b8000000000000000016459c38000000000000000322e06f2 <|
  consChunk 288 0x800000000000000002f6b82680000000000000002dcc2e1480000000000000000df4c07f <|
  consChunk 288 0x800000000000000ae6cd79cf800000000000000009b8479d800000000000000023aae6dd <|
  0x80000000000001957d34b9d280000000000010b9ebfe60958000000000000001a852dceb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1228` pass. -/
theorem node1228_first : firstCheck 1228 node1228 = true := by
  cega

/-- The fields `13` to `24` of the node `1228` pass. -/
theorem node1228_second : fieldsCheck 13 12 1228 node1228 = true := by
  cega

/-- The stored value of the node `1229`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1229 : ℕ :=
  consChunk 288 0x8000000000000012d078a68680000000000000676b0aa7527fffffffffffffa3d6de41dc <|
  consChunk 288 0x800000000000000f4c0a72507fffffffffffffeb1609037e7fffffffffffffe32f3bbc1b <|
  consChunk 288 0x7ffffffffffffff728ee142480000000000000084331fd287ffffffffffffff3fa47743a <|
  consChunk 288 0x80000000000000043817df7a7ffffffffffffffb868fc74c8000000000000008781c40e0 <|
  consChunk 288 0x7ffffffffffffffc935fd7eb7ffffffffffffffcb8d7e17180000000000000042da198ba <|
  consChunk 288 0x7ffffffffffffffef9f830028000000000000003dd2bd94a7ffffffffffffffffd7686ca <|
  consChunk 288 0x7fffffffffffffff8337efb980000000000000024c8e2d6f7ffffffffffffffe0056bc04 <|
  consChunk 288 0x7ffffffffffffffe4a3cfb127fffffffffffffff7a2459c37ffffffffffffffd8c0657df <|
  consChunk 288 0x8000000000000001967cef208000000000000003db6913317ffffffffffffffff060ea5e <|
  consChunk 288 0x8000000000000000db28e444800000000000000091b878ad800000000000000143793475 <|
  consChunk 288 0x80000000000000001bb784048000000000000000a50244f280000000000000006abc5024 <|
  consChunk 288 0x8000000000000000709e8dad800000000000000093984ce78000000000000000504035ab <|
  consChunk 288 0x80000000000000000173d31480000000000000005c9be8ad80000000000000002376fb22 <|
  consChunk 288 0x800000000000000020abbff7800000000000000004e390e980000000000000005670d500 <|
  consChunk 288 0x8000000000000000343126e98000000000000000011319fb800000000000000028b3535a <|
  consChunk 288 0x8000000000000000028338d98000000000000000249dc9d480000000000000000b593b55 <|
  consChunk 288 0x800000000000000ab454e659800000000000000007d2a1d980000000000000001c9a3b42 <|
  0x800000000000017499e15dbf80000000000010910f0e444a8000000000000001a840e643

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1229` pass. -/
theorem node1229_first : firstCheck 1229 node1229 = true := by
  cega

/-- The fields `13` to `24` of the node `1229` pass. -/
theorem node1229_second : fieldsCheck 13 12 1229 node1229 = true := by
  cega

/-- The stored value of the node `1230`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1230 : ℕ :=
  consChunk 288 0x80000000000000127ae505ad80000000000000658f9a5e777fffffffffffffa57fe24dde <|
  consChunk 288 0x800000000000000f0708a2577fffffffffffffeb75809f047fffffffffffffe3b28039a3 <|
  consChunk 288 0x7ffffffffffffff7506a624980000000000000081dd0fb1d7ffffffffffffff430f9191b <|
  consChunk 288 0x800000000000000425044a497ffffffffffffffb9a10d45e800000000000000851b7efce <|
  consChunk 288 0x7ffffffffffffffca23c08767ffffffffffffffcc8115f7380000000000000041abf4771 <|
  consChunk 288 0x7ffffffffffffffefe65cceb8000000000000003cb7226c97ffffffffffffffffd4b8782 <|
  consChunk 288 0x7fffffffffffffff859256ea8000000000000002429c090f7ffffffffffffffe09a583c8 <|
  consChunk 288 0x7ffffffffffffffe51e38a0b7fffffffffffffff7cd939c97ffffffffffffffd97527164 <|
  consChunk 288 0x8000000000000001574bed5d8000000000000002f6174cda7ffffffffffffffff05a0f60 <|
  consChunk 288 0x8000000000000000a10cc20780000000000000007b60442f8000000000000000f382f1de <|
  consChunk 288 0x800000000000000015ed75858000000000000000762548008000000000000000570decf3 <|
  consChunk 288 0x80000000000000005a2c2a5f800000000000000069f19ad480000000000000003f20a2c5 <|
  consChunk 288 0x8000000000000000013e379e8000000000000000429247108000000000000000195e85c9 <|
  consChunk 288 0x8000000000000000181a9f36800000000000000003071386800000000000000044922e9f <|
  consChunk 288 0x8000000000000000290f8b8e80000000000000000103da4180000000000000001d33e2c1 <|
  consChunk 288 0x8000000000000000018c32cd80000000000000001ba3ee89800000000000000007f8ac22 <|
  consChunk 288 0x800000000000000a82dfb3f6800000000000000005f0d3038000000000000000169886f5 <|
  0x8000000000000150a2b14bc98000000000001068bddea95f8000000000000001a82d901f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1230` pass. -/
theorem node1230_first : firstCheck 1230 node1230 = true := by
  cega

/-- The fields `13` to `24` of the node `1230` pass. -/
theorem node1230_second : fieldsCheck 13 12 1230 node1230 = true := by
  cega

/-- The stored value of the node `1231`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1231 : ℕ :=
  consChunk 288 0x800000000000001227e1598e8000000000000063be93870a7fffffffffffffa71f967b48 <|
  consChunk 288 0x800000000000000ec41522f47fffffffffffffebd257cb287fffffffffffffe4325d77f6 <|
  consChunk 288 0x7ffffffffffffff7768da12a8000000000000007f968bfba7ffffffffffffff465f924d2 <|
  consChunk 288 0x8000000000000004129097f27ffffffffffffffbacc7111180000000000000082c97b23d <|
  consChunk 288 0x7ffffffffffffffcb080bf657ffffffffffffffcd700775e80000000000000040895bc32 <|
  consChunk 288 0x7fffffffffffffff028482158000000000000003ba3c03317ffffffffffffffffd009c50 <|
  consChunk 288 0x7fffffffffffffff87fdcbe18000000000000002391098e77ffffffffffffffe12c7c972 <|
  consChunk 288 0x7ffffffffffffffe5955cc9e7fffffffffffffff7f9e657a7ffffffffffffffda248ac5b <|
  consChunk 288 0x8000000000000001470432bc800000000000000239df5ae87ffffffffffffffff03a29db <|
  consChunk 288 0x8000000000000000789fdc748000000000000000805eab478000000000000000c21c7e99 <|
  consChunk 288 0x800000000000000011b9d0438000000000000000521e135c80000000000000005571d5a1 <|
  consChunk 288 0x80000000000000004b692d0e800000000000000046ce49188000000000000000394976d2 <|
  consChunk 288 0x8000000000000000012c605680000000000000002beb639a800000000000000010a3ccfd <|
  consChunk 288 0x800000000000000010e09ac28000000000000000015597a08000000000000000378a7710 <|
  consChunk 288 0x80000000000000002090db1f800000000000000001189552800000000000000012e55dfd <|
  consChunk 288 0x800000000000000000bf2802800000000000000013dae6e6800000000000000004d8885b <|
  consChunk 288 0x800000000000000a52681192800000000000000004706c6f8000000000000000119d9154 <|
  0x80000000000001291891fa898000000000001040e50336428000000000000001a81a99a8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1231` pass. -/
theorem node1231_first : firstCheck 1231 node1231 = true := by
  cega

/-- The fields `13` to `24` of the node `1231` pass. -/
theorem node1231_second : fieldsCheck 13 12 1231 node1231 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
