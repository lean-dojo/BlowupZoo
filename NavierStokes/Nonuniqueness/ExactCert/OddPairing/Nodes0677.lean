/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0665
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5416` to `5423` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5416` to `5423`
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

* `node5416` to `node5423`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5416_first`, `_second` to `node5423_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5416`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5416 : ℕ :=
  consChunk 288 0x80000000000000016e47b5d180000000000000055085e3f87ffffffffffffff233bef055 <|
  consChunk 288 0x8000000000000000e3fd65337ffffffffffffffe999f6e7a7ffffffffffffffe5e136751 <|
  consChunk 288 0x7fffffffffffffff7fdd96cb8000000000000000aa485cf07fffffffffffffff43043442 <|
  consChunk 288 0x800000000000000044f5cda17fffffffffffffffbeb48bda80000000000000008d0b5259 <|
  consChunk 288 0x7fffffffffffffffcb3a1f8b7fffffffffffffffcc082af8800000000000000043e71ff3 <|
  consChunk 288 0x7fffffffffffffffefb0acbc80000000000000003e554ba1800000000000000000e59249 <|
  consChunk 288 0x7ffffffffffffffff5fb97ba800000000000000024a5562b7fffffffffffffffe2281ae9 <|
  consChunk 288 0x7fffffffffffffffe5e21c3c7ffffffffffffffff883c55c7fffffffffffffffd87db25c <|
  consChunk 288 0x800000000003c8793084c2ec80000000009fce113691e7837ffffffffffffffffe3f1f5e <|
  consChunk 288 0x80000000000004416aa7d89d80000000000017a313429e30800000000000262cf7bc8709 <|
  consChunk 288 0x8000000000000d0fb16341068000000000000057f556192780000000000003f9349b81b8 <|
  consChunk 288 0x8000000000000085ff2416f58000000000000039b0e5f05e8000000000000235decfa9b5 <|
  consChunk 288 0x8000000000000004eccd1a878000000000000003ba80ccf980000000000000035371dfdd <|
  consChunk 288 0x8000000000000001aa52f1698000000000000001e072abe880000000000000151bd07aea <|
  consChunk 288 0x8000000000000001e7ac52c080000000000000115f56699c80000000000000004bda14ae <|
  consChunk 288 0x8000000000000002ebad61138000000000000000e0e344e8800000000000000931d27ff9 <|
  consChunk 288 0x8000000000000000acf721ec8000000000000001b4c25f8a80000000000000075583fb1c <|
  0x800000000000948d835364378000000000002e9cbcb782f78000000000000000242f9f02

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5416` pass. -/
theorem node5416_first : firstCheck 5416 node5416 = true := by
  cega

/-- The fields `13` to `24` of the node `5416` pass. -/
theorem node5416_second : fieldsCheck 13 12 5416 node5416 = true := by
  cega

/-- The stored value of the node `5417`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5417 : ℕ :=
  consChunk 288 0x80000000000000016870a38380000000000000053b0d01ba7ffffffffffffff26421e44d <|
  consChunk 288 0x8000000000000000e01b7e827ffffffffffffffe9f60cbab7ffffffffffffffe64e64bc0 <|
  consChunk 288 0x7fffffffffffffff822f81748000000000000000a7b132c57fffffffffffffff463ee885 <|
  consChunk 288 0x800000000000000043c371307fffffffffffffffbff7627e80000000000000008a9d45f7 <|
  consChunk 288 0x7fffffffffffffffcc38068a7fffffffffffffffccca86d5800000000000000042a7f038 <|
  consChunk 288 0x7ffffffffffffffff016a1f180000000000000003d4c20d0800000000000000000fb53b2 <|
  consChunk 288 0x7ffffffffffffffff60abc8b800000000000000023f5f13a7fffffffffffffffe297dc33 <|
  consChunk 288 0x7fffffffffffffffe64ef94f7ffffffffffffffff88afc0c7fffffffffffffffd926f99d <|
  consChunk 288 0x800000000003c1b2d108cb9080000000009ed14867aa8cf87ffffffffffffffffe575dd1 <|
  consChunk 288 0x800000000000043db902c620800000000000176f622ec8058000000000002603eb5084cf <|
  consChunk 288 0x8000000000000cfcb93d3d6e8000000000000056e5fb071b80000000000003ef6158699e <|
  consChunk 288 0x8000000000000084d6b085b180000000000000398e13a8ac80000000000002310fb8bbea <|
  consChunk 288 0x8000000000000004d2f9d4818000000000000003bd8af189800000000000000353f8f2de <|
  consChunk 288 0x8000000000000001a5e1d81a8000000000000001e14676db8000000000000014e859de74 <|
  consChunk 288 0x8000000000000001e43173cc80000000000000112d0079d780000000000000004ed7e2e3 <|
  consChunk 288 0x8000000000000002e3bfd8588000000000000000de17a54480000000000000092b381569 <|
  consChunk 288 0x8000000000000000aa6489518000000000000001b09575f7800000000000000740579cf9 <|
  0x80000000000094495d648e998000000000002e6e6b6b1d948000000000000000240d608b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5417` pass. -/
theorem node5417_first : firstCheck 5417 node5417 = true := by
  cega

/-- The fields `13` to `24` of the node `5417` pass. -/
theorem node5417_second : fieldsCheck 13 12 5417 node5417 = true := by
  cega

/-- The stored value of the node `5418`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5418 : ℕ :=
  consChunk 288 0x80000000000000016316597180000000000000052653567a7ffffffffffffff2937d6d3b <|
  consChunk 288 0x8000000000000000dc9a79aa7ffffffffffffffea4b5d52e7ffffffffffffffe6b419685 <|
  consChunk 288 0x7fffffffffffffff843404488000000000000000a53d33d67fffffffffffffff492487a8 <|
  consChunk 288 0x800000000000000042b422147fffffffffffffffc1047982800000000000000088749ef9 <|
  consChunk 288 0x7fffffffffffffffcd0e84ca7fffffffffffffffcd8bb4778000000000000000419712a6 <|
  consChunk 288 0x7ffffffffffffffff06032b880000000000000003c5a66548000000000000000010059e2 <|
  consChunk 288 0x7ffffffffffffffff6282b4d8000000000000000236173227fffffffffffffffe3076beb <|
  consChunk 288 0x7fffffffffffffffe6b420667ffffffffffffffff8a09bd07fffffffffffffffd9c08cd1 <|
  consChunk 288 0x800000000003baf05f5c9ce580000000009dd65328cb83b37ffffffffffffffffe63496b <|
  consChunk 288 0x800000000000043a4d7f251b800000000000173abbfffe1380000000000025dc474c986a <|
  consChunk 288 0x8000000000000cea0ff56a498000000000000055a613963e80000000000003e514e4c086 <|
  consChunk 288 0x80000000000000838e5662c580000000000000396c539b4e800000000000022bf11e02be <|
  consChunk 288 0x8000000000000004b9bb4f638000000000000003bb43f84c800000000000000352d6da89 <|
  consChunk 288 0x80000000000000019f6e8e868000000000000001e0d607fa8000000000000014a96668f9 <|
  consChunk 288 0x8000000000000001dd5c7b918000000000000010fb56cf4a80000000000000004f8431ba <|
  consChunk 288 0x8000000000000002dc7030c28000000000000000da33d417800000000000000922a1be9c <|
  consChunk 288 0x8000000000000000a7dbee128000000000000001accf833c80000000000000072a56fbdc <|
  0x80000000000094055914bb688000000000002e404df944d4800000000000000023eb4631

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5418` pass. -/
theorem node5418_first : firstCheck 5418 node5418 = true := by
  cega

/-- The fields `13` to `24` of the node `5418` pass. -/
theorem node5418_second : fieldsCheck 13 12 5418 node5418 = true := by
  cega

/-- The stored value of the node `5419`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5419 : ℕ :=
  consChunk 288 0x80000000000000015e414f0380000000000000051260eb2d7ffffffffffffff2c1cb5744 <|
  consChunk 288 0x8000000000000000d981129e7ffffffffffffffea99780197ffffffffffffffe711d8fca <|
  consChunk 288 0x7fffffffffffffff85e595fc8000000000000000a2ee7e987fffffffffffffff4baf10cc <|
  consChunk 288 0x800000000000000041ca420c7fffffffffffffffc1d7d856800000000000000086965cdb <|
  consChunk 288 0x7fffffffffffffffcdbab0567fffffffffffffffce4bd986800000000000000040b8026d <|
  consChunk 288 0x7ffffffffffffffff08b2c3480000000000000003b81b26d800000000000000000f3656d <|
  consChunk 288 0x7ffffffffffffffff655010c800000000000000022e9e4f67fffffffffffffffe376e4a8 <|
  consChunk 288 0x7fffffffffffffffe71102e07ffffffffffffffff8c5ce477fffffffffffffffda495467 <|
  consChunk 288 0x800000000003b42f57b2235880000000009cdd41b07b8fb37ffffffffffffffffe61ec31 <|
  consChunk 288 0x80000000000004374201cb158000000000001704bdd99bf180000000000025b671df90f8 <|
  consChunk 288 0x8000000000000cd7c7a50244800000000000005429db92e280000000000003da2764015c <|
  consChunk 288 0x80000000000000821c5b31fc80000000000000394dd0b9b5800000000000022669dbb37b <|
  consChunk 288 0x8000000000000004a14f9bf78000000000000003b2a6255780000000000000034ff6f8f5 <|
  consChunk 288 0x800000000000000196daf1178000000000000001deb371c280000000000000145bb13f9d <|
  consChunk 288 0x8000000000000001d263a1288000000000000010cab9f27f80000000000000004d41d378 <|
  consChunk 288 0x8000000000000002d5ee7d608000000000000000d556a3df8000000000000009175fefee <|
  consChunk 288 0x8000000000000000a55d27108000000000000001a9848e188000000000000007138b82ca <|
  0x80000000000093c1ac1782698000000000002e1282bfb18d800000000000000023c937da

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5419` pass. -/
theorem node5419_first : firstCheck 5419 node5419 = true := by
  cega

/-- The fields `13` to `24` of the node `5419` pass. -/
theorem node5419_second : fieldsCheck 13 12 5419 node5419 = true := by
  cega

/-- The stored value of the node `5420`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5420 : ℕ :=
  consChunk 288 0x800000000000000159e132758000000000000004ff2474c87ffffffffffffff2ef1d03a0 <|
  consChunk 288 0x8000000000000000d6c25ea57ffffffffffffffeae13852f7ffffffffffffffe7688ddbd <|
  consChunk 288 0x7fffffffffffffff874f10598000000000000000a0c1077d7fffffffffffffff4de9f60a <|
  consChunk 288 0x80000000000000004100eb4e7fffffffffffffffc2793bb9800000000000000084f90d92 <|
  consChunk 288 0x7fffffffffffffffce4227f37fffffffffffffffcf0ab305800000000000000040043ee1 <|
  consChunk 288 0x7ffffffffffffffff09bcbab80000000000000003abeef8a800000000000000000d71dc6 <|
  consChunk 288 0x7ffffffffffffffff68ee7468000000000000000228b7aad7fffffffffffffffe3e60791 <|
  consChunk 288 0x7fffffffffffffffe7668b377ffffffffffffffff8f8442f7fffffffffffffffdac362df <|
  consChunk 288 0x800000000003ad700900a65c80000000009be614155d47ff7ffffffffffffffffe552cc5 <|
  consChunk 288 0x8000000000000434a478127780000000000016cd7c729e31800000000000259278f81c3a <|
  consChunk 288 0x8000000000000cc5e33c4d6e80000000000000527bcfc9e780000000000003cea59841d1 <|
  consChunk 288 0x800000000000008084f5a10180000000000000393991a74380000000000002208278966f <|
  consChunk 288 0x800000000000000489d8d0138000000000000003a6e30b4780000000000000034d229f3a <|
  consChunk 288 0x80000000000000018d06fd458000000000000001db4dd40580000000000000140177cd51 <|
  consChunk 288 0x8000000000000001c45f189f80000000000000109b6610ed80000000000000004957b59e <|
  consChunk 288 0x8000000000000002d0a514798000000000000000d0054252800000000000000909be6ac3 <|
  consChunk 288 0x8000000000000000a2e80be58000000000000001a6f36bef8000000000000006fc35e2d9 <|
  0x800000000000937e3d4e6ffb8000000000002de4faa5cb55800000000000000023a740b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5420` pass. -/
theorem node5420_first : firstCheck 5420 node5420 = true := by
  cega

/-- The fields `13` to `24` of the node `5420` pass. -/
theorem node5420_second : fieldsCheck 13 12 5420 node5420 = true := by
  cega

/-- The stored value of the node `5421`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5421 : ℕ :=
  consChunk 288 0x800000000000000155d0b39d8000000000000004ec771b177ffffffffffffff31b97d158 <|
  consChunk 288 0x8000000000000000d440cdd67ffffffffffffffeb24934797ffffffffffffffe7ba52424 <|
  consChunk 288 0x7fffffffffffffff8889271180000000000000009eab862e7fffffffffffffff4fef7192 <|
  consChunk 288 0x8000000000000000404d14917fffffffffffffffc2fa4549800000000000000083870217 <|
  consChunk 288 0x7fffffffffffffffceb1c1e37fffffffffffffffcfc7a7ca80000000000000003f6cd1a9 <|
  consChunk 288 0x7ffffffffffffffff09bbf1180000000000000003a0b13ab800000000000000000b1713d <|
  consChunk 288 0x7ffffffffffffffff6d0a15a8000000000000000223d77217fffffffffffffffe4544cb3 <|
  consChunk 288 0x7fffffffffffffffe7b6e6ba7ffffffffffffffff932c14a7fffffffffffffffdb337956 <|
  consChunk 288 0x800000000003a6b556a9306380000000009af0b9cb2beec17ffffffffffffffffe415b9c <|
  consChunk 288 0x800000000000043265f9683a80000000000016956bb1d4aa800000000000256ff97dea55 <|
  consChunk 288 0x8000000000000cb45508fb958000000000000050b158db5a80000000000003c2c15632a3 <|
  consChunk 288 0x800000000000007ed5c666178000000000000039348b6caa800000000000021a5b7834dc <|
  consChunk 288 0x80000000000000047348598580000000000000039c41474b80000000000000034c4fc832 <|
  consChunk 288 0x800000000000000182e6d3d18000000000000001d794a0d88000000000000013a01d3e9b <|
  consChunk 288 0x8000000000000001b52cf98380000000000000106d53d632800000000000000045c7f089 <|
  consChunk 288 0x8000000000000002ccee42148000000000000000caa605488000000000000008fabf65f0 <|
  consChunk 288 0x8000000000000000a07c74dd8000000000000001a554f15a8000000000000006e49125f4 <|
  0x800000000000933ada1454538000000000002db7980d291e80000000000000002385772d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5421` pass. -/
theorem node5421_first : firstCheck 5421 node5421 = true := by
  cega

/-- The fields `13` to `24` of the node `5421` pass. -/
theorem node5421_second : fieldsCheck 13 12 5421 node5421 = true := by
  cega

/-- The stored value of the node `5422`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5422 : ℕ :=
  consChunk 288 0x800000000000000151ddcb258000000000000004da24dc267ffffffffffffff3476d3eca <|
  consChunk 288 0x8000000000000000d1d4bb277ffffffffffffffeb66286837ffffffffffffffe809f949d <|
  consChunk 288 0x7fffffffffffffff89b4e92380000000000000009ca1816b7fffffffffffffff51e2b229 <|
  consChunk 288 0x80000000000000003fa004d17fffffffffffffffc3728e1180000000000000008223207d <|
  consChunk 288 0x7fffffffffffffffcf1ab0087fffffffffffffffd081ed3e80000000000000003edda3b8 <|
  consChunk 288 0x7ffffffffffffffff097fc0a8000000000000000395cb01b8000000000000000008a41f6 <|
  consChunk 288 0x7ffffffffffffffff713385e800000000000000021f41e657fffffffffffffffe4c102d8 <|
  consChunk 288 0x7fffffffffffffffe8050a2c7ffffffffffffffff96e48337fffffffffffffffdb9ff956 <|
  consChunk 288 0x800000000003a003f8e042f4800000000099fd14bd2341977ffffffffffffffffe2c3c44 <|
  consChunk 288 0x8000000000000430540554f4800000000000165d38086b45800000000000254e288e3cd8 <|
  consChunk 288 0x8000000000000ca300e9421e800000000000004ede36f5a680000000000003b6bc6bbe80 <|
  consChunk 288 0x800000000000007d1f0db14a80000000000000393b0abba480000000000002141ee22ce8 <|
  consChunk 288 0x80000000000000045d670d6a800000000000000394761f0980000000000000034dc21606 <|
  consChunk 288 0x800000000000000178c7e9828000000000000001d44eddbd80000000000000133cfcc3d7 <|
  consChunk 288 0x8000000000000001a61d390680000000000000104041ae5e800000000000000043b1b441 <|
  consChunk 288 0x8000000000000002caa5bc1c8000000000000000c535bc708000000000000008eb867081 <|
  consChunk 288 0x80000000000000009e1a3afd8000000000000001a491909f8000000000000006ccc2e934 <|
  0x80000000000092f7792a55898000000000002d8a5543447580000000000000002363df3b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5422` pass. -/
theorem node5422_first : firstCheck 5422 node5422 = true := by
  cega

/-- The fields `13` to `24` of the node `5422` pass. -/
theorem node5422_second : fieldsCheck 13 12 5422 node5422 = true := by
  cega

/-- The stored value of the node `5423`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5423 : ℕ :=
  consChunk 288 0x80000000000000014dd4a5268000000000000004c7f7ac9f7ffffffffffffff372d085b6 <|
  consChunk 288 0x8000000000000000cf5514097ffffffffffffffeba8af7647ffffffffffffffe85a718b6 <|
  consChunk 288 0x7fffffffffffffff8af486a680000000000000009a96049f7fffffffffffffff53e82c00 <|
  consChunk 288 0x80000000000000003eea8aa47fffffffffffffffc3fa7c75800000000000000080af400a <|
  consChunk 288 0x7fffffffffffffffcf8ebcb07fffffffffffffffd138b64580000000000000003e41e2a7 <|
  consChunk 288 0x7ffffffffffffffff09de8df800000000000000038aa004780000000000000000069ab5f <|
  consChunk 288 0x7ffffffffffffffff74f827d800000000000000021a3472a7fffffffffffffffe52b77d4 <|
  consChunk 288 0x7fffffffffffffffe8540ce57ffffffffffffffff9a3a3377fffffffffffffffdc0f8042 <|
  consChunk 288 0x800000000003996172576bd48000000000990aff5770a9257ffffffffffffffffe1bc1c7 <|
  consChunk 288 0x800000000000042e258b5afc8000000000001625a37cd04e800000000000252c073ec501 <|
  consChunk 288 0x8000000000000c91c26ef900800000000000004d0fb60c4080000000000003aada654958 <|
  consChunk 288 0x800000000000007b6f1d5422800000000000003940625599800000000000020df5e61e99 <|
  consChunk 288 0x800000000000000447f412eb80000000000000038d7c470e80000000000000034f943daf <|
  consChunk 288 0x80000000000000016e590a7e8000000000000001d1aaebcd8000000000000012dbb657a4 <|
  consChunk 288 0x8000000000000001976e4a28800000000000001013dd09978000000000000000428f2784 <|
  consChunk 288 0x8000000000000002c8f9735d8000000000000000bf71680f8000000000000008dcdf3e83 <|
  consChunk 288 0x80000000000000009bc137ff8000000000000001a42104dc8000000000000006b4fd7374 <|
  0x80000000000092b416c312848000000000002d5d2ff427b3800000000000000023427a1c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5423` pass. -/
theorem node5423_first : firstCheck 5423 node5423 = true := by
  cega

/-- The fields `13` to `24` of the node `5423` pass. -/
theorem node5423_second : fieldsCheck 13 12 5423 node5423 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
