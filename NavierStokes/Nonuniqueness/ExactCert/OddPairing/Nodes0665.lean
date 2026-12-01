/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0653
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5320` to `5327` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5320` to `5327`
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

* `node5320` to `node5327`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5320_first`, `_second` to `node5327_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5320`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5320 : ℕ :=
  consChunk 288 0x8000000000000005e4c1c3de8000000000000018a271d6857fffffffffffffcca5332527 <|
  consChunk 288 0x8000000000000003f4c684e77ffffffffffffff9fcbcf9817ffffffffffffff8ae47ca1d <|
  consChunk 288 0x7ffffffffffffffdc186521f8000000000000002becfce7c7ffffffffffffffcc1385631 <|
  consChunk 288 0x80000000000000012dfae68b7ffffffffffffffedc16ce8a8000000000000002645a40bf <|
  consChunk 288 0x7fffffffffffffff16df01197fffffffffffffff1d4fda5b800000000000000128beb1e5 <|
  consChunk 288 0x7fffffffffffffffb7ba2fa48000000000000001106cc6178000000000000000011c83fb <|
  consChunk 288 0x7fffffffffffffffd7dcc0e58000000000000000a0ead57f7fffffffffffffff7c3b8502 <|
  consChunk 288 0x7fffffffffffffff8cbba88d7fffffffffffffffdf1a4e707fffffffffffffff5387ddec <|
  consChunk 288 0x800000000007d8017c98dfdb80000000012481f94e02ac4d7ffffffffffffffff849e62b <|
  consChunk 288 0x80000000000005743bb44d428000000000003fa702d4a7b58000000000003409d0bae9d9 <|
  consChunk 288 0x80000000000015d47a4a01348000000000000210e36a49958000000000000d5abaa772ca <|
  consChunk 288 0x80000000000001c4c74b47798000000000000057fa579ac380000000000006a28033c137 <|
  consChunk 288 0x800000000000002253c50e028000000000000017334b7877800000000000000898169411 <|
  consChunk 288 0x80000000000000123d5084358000000000000002704858358000000000000066f666cd90 <|
  consChunk 288 0x80000000000000118644d42e8000000000000039e48058748000000000000002fd583902 <|
  consChunk 288 0x80000000000000068f2b9f898000000000000009cd6b06a2800000000000000dd255622b <|
  consChunk 288 0x8000000000000002f9767d8c8000000000000003605e5b40800000000000001c3f02db47 <|
  0x800000000000b0bc8868463e800000000000448201d956168000000000000000349bf745

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5320` pass. -/
theorem node5320_first : firstCheck 5320 node5320 = true := by
  cega

/-- The fields `13` to `24` of the node `5320` pass. -/
theorem node5320_second : fieldsCheck 13 12 5320 node5320 = true := by
  cega

/-- The stored value of the node `5321`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5321 : ℕ :=
  consChunk 288 0x8000000000000005cc27754b8000000000000018382c25ef7fffffffffffffcd5d1cfa4e <|
  consChunk 288 0x8000000000000003e326dc957ffffffffffffffa164ea0347ffffffffffffff8ce2567a9 <|
  consChunk 288 0x7ffffffffffffffdcbef04f78000000000000002b3b440567ffffffffffffffccfa9957a <|
  consChunk 288 0x800000000000000128aec5d17ffffffffffffffee198f03f800000000000000259b22c7c <|
  consChunk 288 0x7fffffffffffffff1b2e78bd7fffffffffffffff20e33ee58000000000000001235c18e6 <|
  consChunk 288 0x7fffffffffffffffb951304080000000000000010bc6fdd6800000000000000001631c91 <|
  consChunk 288 0x7fffffffffffffffd83a54ea80000000000000009df592b27fffffffffffffff7e525e86 <|
  consChunk 288 0x7fffffffffffffff8ead51a57fffffffffffffffdf65a9a67fffffffffffffff567c34bc <|
  consChunk 288 0x800000000007c7d90fc1d2f58000000001229f628d6157b37ffffffffffffffff89a5319 <|
  consChunk 288 0x800000000000056f00cd68e58000000000003ef52190234880000000000033e2313146b5 <|
  consChunk 288 0x80000000000015b6b5e5b2ea80000000000002085e815f008000000000000d2efc77a03a <|
  consChunk 288 0x80000000000001bf52f6717480000000000000573b9c419d800000000000068f2b096ff8 <|
  consChunk 288 0x8000000000000021a0449fa28000000000000016cdf59d2980000000000000087a286c63 <|
  consChunk 288 0x8000000000000011de794b8080000000000000026f8c756180000000000000657e420092 <|
  consChunk 288 0x80000000000000113bc422d48000000000000039151292d98000000000000002f55152b3 <|
  consChunk 288 0x800000000000000678ea0aed80000000000000099a91e268800000000000000dcb11d92c <|
  consChunk 288 0x8000000000000002ed48ab2a800000000000000355d068d3800000000000001bd791423d <|
  0x800000000000b069ca43b1778000000000004438d9dd449080000000000000003463afbc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5321` pass. -/
theorem node5321_first : firstCheck 5321 node5321 = true := by
  cega

/-- The fields `13` to `24` of the node `5321` pass. -/
theorem node5321_second : fieldsCheck 13 12 5321 node5321 = true := by
  cega

/-- The stored value of the node `5322`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5322 : ℕ :=
  consChunk 288 0x8000000000000005b3eb733b8000000000000017cfbddea77fffffffffffffce125dbf45 <|
  consChunk 288 0x8000000000000003d1cdf8e57ffffffffffffffa2f7975ca7ffffffffffffff8ed7e9c56 <|
  consChunk 288 0x7ffffffffffffffdd62ea2f38000000000000002a8c46e627ffffffffffffffcdde20b6f <|
  consChunk 288 0x80000000000000012377ed537ffffffffffffffee7064f6e80000000000000024f32cfb1 <|
  consChunk 288 0x7fffffffffffffff1f6dc80e7fffffffffffffff246707e980000000000000011e0d0c84 <|
  consChunk 288 0x7fffffffffffffffbae3542280000000000000010733d8ed800000000000000001a91606 <|
  consChunk 288 0x7fffffffffffffffd895cb3680000000000000009b0b0cbc7fffffffffffffff80600f69 <|
  consChunk 288 0x7fffffffffffffff9097445f7fffffffffffffffdfaecc717fffffffffffffff5964d876 <|
  consChunk 288 0x800000000007b7e085dc03d8800000000120c00ce6a51ffb7ffffffffffffffff8ea3233 <|
  consChunk 288 0x800000000000056a346774a08000000000003e4769e02c3b80000000000033bae7ac6054 <|
  consChunk 288 0x8000000000001598f29e3856800000000000020069f4fdea8000000000000d04cc76d497 <|
  consChunk 288 0x80000000000001ba28173e468000000000000056a50df6e4800000000000067c9bca53f2 <|
  consChunk 288 0x8000000000000020ef875df880000000000000167db401058000000000000008650f3952 <|
  consChunk 288 0x800000000000001187fdb97980000000000000026faa22778000000000000064230ab07e <|
  consChunk 288 0x8000000000000010fad1bf7f800000000000003847cf7f678000000000000002f2cab6bb <|
  consChunk 288 0x8000000000000006624e7d0380000000000000096bab6f93800000000000000dc5318475 <|
  consChunk 288 0x8000000000000002e150712f80000000000000034b4130e3800000000000001b733b2a57 <|
  0x800000000000b0172882cabe80000000000043f00a5f0bb08000000000000000342bc8c6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5322` pass. -/
theorem node5322_first : firstCheck 5322 node5322 = true := by
  cega

/-- The fields `13` to `24` of the node `5322` pass. -/
theorem node5322_second : fieldsCheck 13 12 5322 node5322 = true := by
  cega

/-- The stored value of the node `5323`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5323 : ℕ :=
  consChunk 288 0x80000000000000059c6d76b480000000000000176981a8647fffffffffffffcec4a39c52 <|
  consChunk 288 0x8000000000000003c107b54e7ffffffffffffffa47edb58e7ffffffffffffff90bfdfc8a <|
  consChunk 288 0x7ffffffffffffffde0058e7b80000000000000029e17cf357ffffffffffffffceb9e3380 <|
  consChunk 288 0x80000000000000011e7272ee7ffffffffffffffeec3134df80000000000000024514191b <|
  consChunk 288 0x7fffffffffffffff237ba8947fffffffffffffff27dd20aa800000000000000118f85e84 <|
  consChunk 288 0x7fffffffffffffffbc5776e8800000000000000102c56167800000000000000001df2aac <|
  consChunk 288 0x7fffffffffffffffd8fcb42e80000000000000009841fc247fffffffffffffff82662faa <|
  consChunk 288 0x7fffffffffffffff9273eb777fffffffffffffffe0035cb27fffffffffffffff5c358193 <|
  consChunk 288 0x800000000007a8090d7439af80000000011ee438e858f9097ffffffffffffffff92e44ed <|
  consChunk 288 0x8000000000000565c24edbf58000000000003d9b2432fdd18000000000003394b2a19948 <|
  consChunk 288 0x800000000000157b71e804b580000000000001f889cc3ac48000000000000cdaf7c8ea03 <|
  consChunk 288 0x80000000000001b5021e020680000000000000561ef612cb800000000000066a243b55ec <|
  consChunk 288 0x8000000000000020421169c1800000000000001631dd8301800000000000000852b14a7c <|
  consChunk 288 0x80000000000000113319892c8000000000000002700357908000000000000062ca4a03b5 <|
  consChunk 288 0x8000000000000010bb09fd4680000000000000377d27532b8000000000000002f1485ba5 <|
  consChunk 288 0x80000000000000064ccd9ac080000000000000093d3e1955800000000000000dbeeae6a7 <|
  consChunk 288 0x8000000000000002d58ccce18000000000000003417a7358800000000000001b0fafd87c <|
  0x800000000000afc4a06f13a680000000000043a7923acbbe800000000000000033f441d6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5323` pass. -/
theorem node5323_first : firstCheck 5323 node5323 = true := by
  cega

/-- The fields `13` to `24` of the node `5323` pass. -/
theorem node5323_second : fieldsCheck 13 12 5323 node5323 = true := by
  cega

/-- The stored value of the node `5324`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5324 : ℕ :=
  consChunk 288 0x800000000000000585f73db9800000000000001705bc7e8d7fffffffffffffcf73b179c9 <|
  consChunk 288 0x8000000000000003b10e8b3c7ffffffffffffffa5f6df5717ffffffffffffff929619bfb <|
  consChunk 288 0x7ffffffffffffffde942dab1800000000000000293c082447ffffffffffffffcf8a9ee78 <|
  consChunk 288 0x800000000000000119b3d84b7ffffffffffffffef0f672c780000000000000023b8146f7 <|
  consChunk 288 0x7fffffffffffffff273e77d27fffffffffffffff2b4709178000000000000001143c1dbe <|
  consChunk 288 0x7fffffffffffffffbd9a32498000000000000000fe897c04800000000000000001f9b038 <|
  consChunk 288 0x7fffffffffffffffd97971e2800000000000000095abf35b7fffffffffffffff8465f80b <|
  consChunk 288 0x7fffffffffffffff943ee9597fffffffffffffffe06dd9917fffffffffffffff5ee4b6a0 <|
  consChunk 288 0x8000000000079845f17a051c80000000011d0c1ed55c2d317ffffffffffffffff95de4b3 <|
  consChunk 288 0x80000000000005618f18f63e8000000000003ceded9ef23b80000000000033702406fbab <|
  consChunk 288 0x800000000000155e6cc6152c80000000000001f04bad78338000000000000cb06ada986e <|
  consChunk 288 0x80000000000001afa1b37ac680000000000000558f826f9a8000000000000657261dfab7 <|
  consChunk 288 0x800000000000001f9889a7c88000000000000015d94a782e80000000000000083c66c605 <|
  consChunk 288 0x8000000000000010d9a434c480000000000000026f97aa4180000000000000615afc2d79 <|
  consChunk 288 0x8000000000000010743e310a8000000000000036b5ce18e78000000000000002ebb39d84 <|
  consChunk 288 0x8000000000000006395ce23880000000000000090c58a3b7800000000000000db64745a7 <|
  consChunk 288 0x8000000000000002c9fcc0dc800000000000000338ebec65800000000000001aab22737b <|
  0x800000000000af7240d1024d800000000000435f789f6f4d800000000000000033bd13f0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5324` pass. -/
theorem node5324_first : firstCheck 5324 node5324 = true := by
  cega

/-- The fields `13` to `24` of the node `5324` pass. -/
theorem node5324_second : fieldsCheck 13 12 5324 node5324 = true := by
  cega

/-- The stored value of the node `5325`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5325 : ℕ :=
  consChunk 288 0x800000000000000570ac935e8000000000000016a48d26af7fffffffffffffd01f6e3a12 <|
  consChunk 288 0x8000000000000003a1fee8687ffffffffffffffa75dc8d8e7ffffffffffffff945898d61 <|
  consChunk 288 0x7ffffffffffffffdf1cecf5c800000000000000289c74e137ffffffffffffffd04ebc60a <|
  consChunk 288 0x8000000000000001154669537ffffffffffffffef544eb0d8000000000000002328f94ba <|
  consChunk 288 0x7fffffffffffffff2aa9b44a7fffffffffffffff2ea5949f80000000000000010fe723c7 <|
  consChunk 288 0x7fffffffffffffffbea1fe6c8000000000000000fa86e479800000000000000001f30f2d <|
  consChunk 288 0x7fffffffffffffffda11086c800000000000000093519b2b7fffffffffffffff866009a9 <|
  consChunk 288 0x7fffffffffffffff95f60d6e7fffffffffffffffe0f365797fffffffffffffff616dd997 <|
  consChunk 288 0x800000000007888f37f1681d80000000011b37e1342c5a157ffffffffffffffff974d7d5 <|
  consChunk 288 0x800000000000055d86252e748000000000003c3e401398d2800000000000334d8b7c5041 <|
  consChunk 288 0x80000000000015420880384980000000000001e765dfc0c58000000000000c847353eb5a <|
  consChunk 288 0x80000000000001a9dd9b41508000000000000054e5718dd380000000000006433af4ad45 <|
  consChunk 288 0x800000000000001ef3892fbb80000000000000156897014880000000000000081dc989e7 <|
  consChunk 288 0x800000000000001077ca46d280000000000000026db8152c800000000000005fc4ba8102 <|
  consChunk 288 0x8000000000000010210fafeb8000000000000035f284240a8000000000000002dea2d449 <|
  consChunk 288 0x800000000000000628a1204b8000000000000008d753078f800000000000000da9f1651d <|
  consChunk 288 0x8000000000000002be9f54ee800000000000000331d78d8f800000000000001a449fd292 <|
  0x800000000000af2026b0b0ee8000000000004317d04c9ea5800000000000000033862f46

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5325` pass. -/
theorem node5325_first : firstCheck 5325 node5325 = true := by
  cega

/-- The fields `13` to `24` of the node `5325` pass. -/
theorem node5325_second : fieldsCheck 13 12 5325 node5325 = true := by
  cega

/-- The stored value of the node `5326`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5326 : ℕ :=
  consChunk 288 0x80000000000000055c83bafe800000000000001645e423a37fffffffffffffd0c7ebf6e0 <|
  consChunk 288 0x800000000000000393d129527ffffffffffffffa8b41f9ef7ffffffffffffff9607edc95 <|
  consChunk 288 0x7ffffffffffffffdf9afdb7880000000000000028029b0007ffffffffffffffd106a4bba <|
  consChunk 288 0x8000000000000001112714507ffffffffffffffef921185d80000000000000022a39c63c <|
  consChunk 288 0x7fffffffffffffff2dc094157fffffffffffffff31f8ceb080000000000000010bf5ff10 <|
  consChunk 288 0x7fffffffffffffffbf7124558000000000000000f6bbbee1800000000000000001cce346 <|
  consChunk 288 0x7fffffffffffffffdac21d6980000000000000009130e7487fffffffffffffff885456cc <|
  consChunk 288 0x7fffffffffffffff9799ce167fffffffffffffffe192bef87fffffffffffffff63d2224b <|
  consChunk 288 0x80000000000778e31ed4e02e800000000119678427bf1e6d7ffffffffffffffff9742c5c <|
  consChunk 288 0x80000000000005599bb7c0068000000000003b8bbc12fa13800000000000332cdd2c31a5 <|
  consChunk 288 0x80000000000015264f00dc2380000000000001ddc7242f3f8000000000000c56e3d03cfb <|
  consChunk 288 0x80000000000001a3ac68172780000000000000541d43dcb8800000000000062e4a596a3e <|
  consChunk 288 0x800000000000001e53622a818000000000000014dd924fc28000000000000007f6305dec <|
  consChunk 288 0x80000000000000100cbcd52580000000000000026a87936d800000000000005e03cb54f3 <|
  consChunk 288 0x800000000000000fc05be55e800000000000003533cb62498000000000000002c9bed898 <|
  consChunk 288 0x80000000000000061b161db680000000000000089df66bbb800000000000000d99c89b79 <|
  consChunk 288 0x8000000000000002b373960180000000000000032c76305d8000000000000019dc0c926d <|
  0x800000000000aece62f6b21380000000000042d0a881c1bc8000000000000000334f86b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5326` pass. -/
theorem node5326_first : firstCheck 5326 node5326 = true := by
  cega

/-- The fields `13` to `24` of the node `5326` pass. -/
theorem node5326_second : fieldsCheck 13 12 5326 node5326 = true := by
  cega

/-- The stored value of the node `5327`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5327 : ℕ :=
  consChunk 288 0x80000000000000054947c5398000000000000015e985c5b57fffffffffffffd16d65ccb4 <|
  consChunk 288 0x8000000000000003865b6e297ffffffffffffffa9fcaed8f7ffffffffffffff97a719ac9 <|
  consChunk 288 0x7ffffffffffffffe0108f7c5800000000000000276da61df7ffffffffffffffd1b4a7e15 <|
  consChunk 288 0x80000000000000010d462a967ffffffffffffffefca3e42e800000000000000222617671 <|
  consChunk 288 0x7fffffffffffffff30952fe77fffffffffffffff35400a5a80000000000000010853d8c9 <|
  consChunk 288 0x7fffffffffffffffc0151e158000000000000000f31e08438000000000000000018f8b3b <|
  consChunk 288 0x7fffffffffffffffdb8559e580000000000000008f3d9f947fffffffffffffff8a423181 <|
  consChunk 288 0x7fffffffffffffff992d2eab7fffffffffffffffe2449d507fffffffffffffff6618537b <|
  consChunk 288 0x8000000000076946313f4f858000000001179aeb644582da7ffffffffffffffff961ecdf <|
  consChunk 288 0x8000000000000555c3e0e1f68000000000003ad727ac55f9800000000000330da07f9de2 <|
  consChunk 288 0x800000000000150b2c4d355580000000000001d3933875568000000000000c2811db1c03 <|
  consChunk 288 0x800000000000019d23d91ad980000000000000533e62eaea800000000000061888dce977 <|
  consChunk 288 0x800000000000001db7fbb62380000000000000143e32ca1d8000000000000007c8089dd5 <|
  consChunk 288 0x800000000000000f9a41bf96800000000000000266e2f95d800000000000005c209fd111 <|
  consChunk 288 0x800000000000000f54e5f6b7800000000000003479b2982d8000000000000002af689387 <|
  consChunk 288 0x800000000000000610eac4168000000000000008612722bf800000000000000d86dbfd4d <|
  consChunk 288 0x8000000000000002a8789605800000000000000328e3ea24800000000000001971f3cae9 <|
  0x800000000000ae7cc91e11558000000000004289ec21b0f8800000000000000033192918

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5327` pass. -/
theorem node5327_first : firstCheck 5327 node5327 = true := by
  cega

/-- The fields `13` to `24` of the node `5327` pass. -/
theorem node5327_second : fieldsCheck 13 12 5327 node5327 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
