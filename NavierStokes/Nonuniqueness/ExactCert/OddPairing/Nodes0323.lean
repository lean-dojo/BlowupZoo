/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0311
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2584` to `2591` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2584` to `2591`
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

* `node2584` to `node2591`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2584_first`, `_second` to `node2591_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2584`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2584 : ℕ :=
  consChunk 288 0x7fffffffffffffecca8f3e707fffffffffffffdcc12ee6ec800000000000000b9448377c <|
  consChunk 288 0x7ffffffffffffff59d0a60b5800000000000000b0b626d9d80000000000000101b381206 <|
  consChunk 288 0x80000000000000063b4b2e087ffffffffffffffc80559d8380000000000000066d949e7c <|
  consChunk 288 0x7ffffffffffffffe67160c8e8000000000000003c2880f467ffffffffffffffbe35cb054 <|
  consChunk 288 0x8000000000000002904c4adb8000000000000001c9c2d3ef7ffffffffffffffdc403a4fb <|
  consChunk 288 0x8000000000000000aefacde27ffffffffffffffe298bd0017fffffffffffffffb47330ff <|
  consChunk 288 0x8000000000000000614f15337ffffffffffffffe7d6f92e980000000000000014d03fbec <|
  consChunk 288 0x80000000000000011c2557f280000000000000002f6fe2fd80000000000000014bd92399 <|
  consChunk 288 0x80000000004030224ae71b0580000000008d81a12c54f6b47ffffffffffffffffa0f76c2 <|
  consChunk 288 0x80000000000619396de4322480000000000c46342f425fed800000000011980d0c6031cb <|
  consChunk 288 0x800000000000a3be58fc0d6e80000000000212cf000c968c800000000004fdb4d3952e40 <|
  consChunk 288 0x800000000000a4c653b44888800000000000da4e5f1f0a0b800000000001cc9a02169e83 <|
  consChunk 288 0x800000000000278642aaebd1800000000000428ee04416a48000000000001fc0cea9ed2f <|
  consChunk 288 0x8000000000002b3cadd807a4800000000000011f847f9f5f8000000000004b9faf8800ef <|
  consChunk 288 0x8000000000001a41128c0b7880000000000014eb7773fc2980000000000006aca6f20682 <|
  consChunk 288 0x800000000000007637226a7180000000000015c7259a935280000000000001a89e83a61f <|
  consChunk 288 0x80000000000000006b3e11388000000000000008e3e139d78000000000000e71098d99cd <|
  0x8000000000009a385bab647c8000000000002c01a072e60780000000000000001dfa6f04

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2584` pass. -/
theorem node2584_first : firstCheck 2584 node2584 = true := by
  cega

/-- The fields `13` to `24` of the node `2584` pass. -/
theorem node2584_second : fieldsCheck 13 12 2584 node2584 = true := by
  cega

/-- The stored value of the node `2585`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2585 : ℕ :=
  consChunk 288 0x7fffffffffffffec87432d637fffffffffffffdc44a64df2800000000000000bbea53ceb <|
  consChunk 288 0x7ffffffffffffff577f315f6800000000000000b3240250380000000000000105465630b <|
  consChunk 288 0x800000000000000651a165587ffffffffffffffc737cba1c80000000000000068431ee1e <|
  consChunk 288 0x7ffffffffffffffe612200068000000000000003d01523ba7ffffffffffffffbd4b39d48 <|
  consChunk 288 0x800000000000000299aa6c488000000000000001cffc766a7ffffffffffffffdbc21dc63 <|
  consChunk 288 0x8000000000000000b16b87b67ffffffffffffffe2309202b7fffffffffffffffb3983da9 <|
  consChunk 288 0x800000000000000062954c6e7ffffffffffffffe77d9a95b8000000000000001517f82cd <|
  consChunk 288 0x8000000000000001201f5b1780000000000000002ff91918800000000000000150631f53 <|
  consChunk 288 0x8000000000410a1743e6502b80000000008e78aa16db1f997ffffffffffffffffa1be5f0 <|
  consChunk 288 0x8000000000062ebb8ce425fa80000000000c714054be0bb7800000000011d54e27e7f0fe <|
  consChunk 288 0x800000000000a5f873e543328000000000021a38794842ce8000000000050f69488de8d6 <|
  consChunk 288 0x800000000000a71b2f988a90800000000000dd660c5091ac800000000001d30ddf4d1c93 <|
  consChunk 288 0x800000000000280d061a8cf48000000000004383b2aa1b44800000000000203832431968 <|
  consChunk 288 0x8000000000002bd71be062a98000000000000122891a02cc8000000000004cb49b5989b8 <|
  consChunk 288 0x8000000000001aa2a3efed5480000000000015326f4e087980000000000006c74bf1b24d <|
  consChunk 288 0x800000000000007747a8135e8000000000001614a7ea9a2280000000000001ad81e13b27 <|
  consChunk 288 0x80000000000000006cda81468000000000000008ffa08a0e8000000000000ea403fe9167 <|
  0x8000000000009a8d063dda1a8000000000002c307d50156980000000000000001e143c09

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2585` pass. -/
theorem node2585_first : firstCheck 2585 node2585 = true := by
  cega

/-- The fields `13` to `24` of the node `2585` pass. -/
theorem node2585_second : fieldsCheck 13 12 2585 node2585 = true := by
  cega

/-- The stored value of the node `2586`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2586 : ℕ :=
  consChunk 288 0x7fffffffffffffec434587927fffffffffffffdbc6a77608800000000000000be96860d9 <|
  consChunk 288 0x7ffffffffffffff55280d133800000000000000b5979ab2080000000000000108e2be2c6 <|
  consChunk 288 0x8000000000000006682677f97ffffffffffffffc66811fd580000000000000069afacf70 <|
  consChunk 288 0x7ffffffffffffffe5b259c2a8000000000000003ddbbe25d7ffffffffffffffbc5f2f7ef <|
  consChunk 288 0x8000000000000002a31a2dfd8000000000000001d64b43d27ffffffffffffffdb437f728 <|
  consChunk 288 0x8000000000000000b3d8bda47ffffffffffffffe1c78fbcd7fffffffffffffffb2b44fda <|
  consChunk 288 0x800000000000000063e5b8077ffffffffffffffe723a437e8000000000000001560a0f7b <|
  consChunk 288 0x800000000000000124243f7480000000000000003089e054800000000000000154f65ea9 <|
  consChunk 288 0x800000000041e63c79166e4880000000008f716611783d697ffffffffffffffffa240d33 <|
  consChunk 288 0x8000000000064460061fc95380000000000c9ca17599e0b6800000000012130cc859b1bd <|
  consChunk 288 0x800000000000a836cb232a8c80000000000221a8a4b88e0c8000000000052138dd1779a7 <|
  consChunk 288 0x800000000000a971350dc6a0800000000000e07ea94525b8800000000001d98789a71e5d <|
  consChunk 288 0x80000000000028959259015380000000000044782aa93aa080000000000020af67395583 <|
  consChunk 288 0x8000000000002c722dc035378000000000000125c41d77918000000000004dc9ec9a4a80 <|
  consChunk 288 0x8000000000001b0434b0c356800000000000157a587d192c80000000000006e198477c8d <|
  consChunk 288 0x800000000000007875ba1adb80000000000016628464a43e80000000000001b2a42af3e3 <|
  consChunk 288 0x80000000000000006e7d25a68000000000000009201324a38000000000000ed764bf26f1 <|
  0x8000000000009ae1e05d5cc68000000000002c5f8d668a8880000000000000001e2e2094

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2586` pass. -/
theorem node2586_first : firstCheck 2586 node2586 = true := by
  cega

/-- The fields `13` to `24` of the node `2586` pass. -/
theorem node2586_second : fieldsCheck 13 12 2586 node2586 = true := by
  cega

/-- The stored value of the node `2587`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2587 : ℕ :=
  consChunk 288 0x7fffffffffffffebfeb6bf097fffffffffffffdb47511924800000000000000c147214f8 <|
  consChunk 288 0x7ffffffffffffff52ccdf966800000000000000b80f310a18000000000000010c86e288c <|
  consChunk 288 0x80000000000000067ec3fbd17ffffffffffffffc596aebd28000000000000006b1d74b37 <|
  consChunk 288 0x7ffffffffffffffe552af5d78000000000000003eb6c2b347ffffffffffffffbb72ebe86 <|
  consChunk 288 0x8000000000000002ac8fcff98000000000000001dcb01b5d7ffffffffffffffdac53ebfa <|
  consChunk 288 0x8000000000000000b6394ccc7ffffffffffffffe15e1c02e7fffffffffffffffb1c1ce89 <|
  consChunk 288 0x8000000000000000654559857ffffffffffffffe6c99707680000000000000015aa453a8 <|
  consChunk 288 0x800000000000000128321b508000000000000000312738fb8000000000000001598e92b8 <|
  consChunk 288 0x800000000042c41e9f0ba35a8000000000906b9a483242e47ffffffffffffffffa23d405 <|
  consChunk 288 0x8000000000065a074c2a035780000000000cc82828ec1508800000000012510995f49668 <|
  consChunk 288 0x800000000000aa768940b837800000000002290fdba7d4ad8000000000053308ba7322bd <|
  consChunk 288 0x800000000000abc2997cc66a800000000000e38fe249be5d800000000001dff977de19ab <|
  consChunk 288 0x800000000000292004c22ce8800000000000456912567b148000000000002124dc5bf96e <|
  consChunk 288 0x8000000000002d0cb364b43080000000000001295e8d21378000000000004edccbb441c6 <|
  consChunk 288 0x8000000000001b64a0ac524080000000000015c3440ecea980000000000006fae1f842c2 <|
  consChunk 288 0x8000000000000079d83ce25f80000000000016b028a83b5780000000000001b82f637324 <|
  consChunk 288 0x800000000000000070261757800000000000000948443e688000000000000f0af4d92fce <|
  0x8000000000009b36f984e64f8000000000002c8ed9fa1a6080000000000000001e4816b3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2587` pass. -/
theorem node2587_first : firstCheck 2587 node2587 = true := by
  cega

/-- The fields `13` to `24` of the node `2587` pass. -/
theorem node2587_second : fieldsCheck 13 12 2587 node2587 = true := by
  cega

/-- The stored value of the node `2588`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2588 : ℕ :=
  consChunk 288 0x7fffffffffffffebb9a76c957fffffffffffffdac6b1bbb8800000000000000c3fb1e999 <|
  consChunk 288 0x7ffffffffffffff506e86549800000000000000ba89d9ea38000000000000011031d18eb <|
  consChunk 288 0x8000000000000006956dfc1e7ffffffffffffffc4c3e52778000000000000006c8ba8291 <|
  consChunk 288 0x7ffffffffffffffe4f377a348000000000000003f91d50097ffffffffffffffba871c0ae <|
  consChunk 288 0x8000000000000002b605012e8000000000000001e32b9f027ffffffffffffffda47d5a87 <|
  consChunk 288 0x8000000000000000b88829a97ffffffffffffffe0f46d3387fffffffffffffffb0bd9aeb <|
  consChunk 288 0x800000000000000066b703c67ffffffffffffffe66fb872b80000000000000015f4ecf26 <|
  consChunk 288 0x80000000000000012c47fdb7800000000000000031d3ee0e80000000000000015e296cf3 <|
  consChunk 288 0x800000000043a37fac99e988800000000091671f5b28b7367ffffffffffffffffa18f099 <|
  consChunk 288 0x8000000000066f9f702ce78a80000000000cf3b9ec9c92868000000000128f20ce5706d4 <|
  consChunk 288 0x800000000000acb6132389d880000000000230652d527e4f80000000000544c9c05bdbcf <|
  consChunk 288 0x800000000000ae0c114a151b800000000000e694f1432973800000000001e65bfd8ab641 <|
  consChunk 288 0x80000000000029ac705f1e6980000000000046549013fc8b8000000000002197adcdcde8 <|
  consChunk 288 0x8000000000002da5ff49672c800000000000012d70197d708000000000004feb9b49c9ac <|
  consChunk 288 0x8000000000001bc341e04637800000000000160d3cc3fa818000000000000712c6033a33 <|
  consChunk 288 0x800000000000007b7c1d98f880000000000016fd40bac04c80000000000001be3b88467d <|
  consChunk 288 0x800000000000000071d56fc9800000000000000979e78ad58000000000000f3e95a3cc5d <|
  0x8000000000009b8c6a7104b28000000000002cbe731a7cc980000000000000001e6213e9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2588` pass. -/
theorem node2588_first : firstCheck 2588 node2588 = true := by
  cega

/-- The fields `13` to `24` of the node `2588` pass. -/
theorem node2588_second : fieldsCheck 13 12 2588 node2588 = true := by
  cega

/-- The stored value of the node `2589`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2589 : ℕ :=
  consChunk 288 0x7fffffffffffffeb7413de8b7fffffffffffffda44c316db800000000000000c6b2abf6e <|
  consChunk 288 0x7ffffffffffffff4e0cdce1d800000000000000bd07b94a380000000000000113e3bf03f <|
  consChunk 288 0x8000000000000006ac25f14e7ffffffffffffffc3efa83348000000000000006dfa5d7ad <|
  consChunk 288 0x7ffffffffffffffe494a9ead800000000000000406d035487ffffffffffffffb99bb0111 <|
  consChunk 288 0x8000000000000002bf7a6c2d8000000000000001e9be1df07ffffffffffffffd9cb3ba8a <|
  consChunk 288 0x8000000000000000bac58cdd7ffffffffffffffe08a7cc0f7fffffffffffffffafa7c67b <|
  consChunk 288 0x8000000000000000683ab8d97ffffffffffffffe6160177e80000000000000016409bd64 <|
  consChunk 288 0x8000000000000001306630aa8000000000000000328ff288800000000000000162c730fb <|
  consChunk 288 0x80000000004484671f5f8f7b80000000009263eb4282a8947ffffffffffffffffa036f0a <|
  consChunk 288 0x80000000000685287b4c578780000000000d1f57ab845d5a800000000012cd5312340914 <|
  consChunk 288 0x800000000000aef56cb299d480000000000237a884d4f1a1800000000005567c30d889f1 <|
  consChunk 288 0x800000000000b04d9a3cf741800000000000e98dc27192a4800000000001ecaf23cbb3be <|
  consChunk 288 0x8000000000002a3adac4e384800000000000473a97ed19ce8000000000002207dbe0d916 <|
  consChunk 288 0x8000000000002e3e104742df8000000000000131fa1b333580000000000050f65b7ecf48 <|
  consChunk 288 0x8000000000001c20185754c880000000000016584544f10f8000000000000729405fd414 <|
  consChunk 288 0x800000000000007d61a765a98000000000001749cb4fdd3480000000000001c4c9679baf <|
  consChunk 288 0x8000000000000000738b48d98000000000000009b52852cd8000000000000f7248677a01 <|
  0x8000000000009be2231169038000000000002cee4d76267a80000000000000001e7c205b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2589` pass. -/
theorem node2589_first : firstCheck 2589 node2589 = true := by
  cega

/-- The fields `13` to `24` of the node `2589` pass. -/
theorem node2589_second : fieldsCheck 13 12 2589 node2589 = true := by
  cega

/-- The stored value of the node `2590`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2590 : ℕ :=
  consChunk 288 0x7fffffffffffffeb2de408517fffffffffffffd9c169fcbc800000000000000c96f2cdb2 <|
  consChunk 288 0x7ffffffffffffff4ba6bbca7800000000000000bf8a03d25800000000000001179e0586c <|
  consChunk 288 0x8000000000000006c2fad2d37ffffffffffffffc3199a1778000000000000006f6a902a4 <|
  consChunk 288 0x7ffffffffffffffe435ddae08000000000000004148f61e07ffffffffffffffb8afda34b <|
  consChunk 288 0x8000000000000002c8f7c1ec8000000000000001f06791077ffffffffffffffd94ee4dd1 <|
  consChunk 288 0x8000000000000000bcf6fcb77ffffffffffffffe02006e0d7fffffffffffffffae8398b0 <|
  consChunk 288 0x800000000000000069cda39c7ffffffffffffffe5bc1e389800000000000000168d511b0 <|
  consChunk 288 0x8000000000000001348e375f800000000000000033585be18000000000000001676ab86d <|
  consChunk 288 0x8000000000456723414813708000000000936214de6610577ffffffffffffffff9e5b75e <|
  consChunk 288 0x8000000000069ab4e316a14b80000000000d4b1e54bddc8c8000000000130bc656027cc9 <|
  consChunk 288 0x800000000000b136436670758000000000023ee2e17ca1d480000000000568300580d92a <|
  consChunk 288 0x800000000000b28a8df52fb5800000000000ec7f1241ade5800000000001f2fad3e2a04c <|
  consChunk 288 0x8000000000002acb3be82512800000000000481cf785a2db80000000000022764fb6d22e <|
  consChunk 288 0x8000000000002ed595f71bce8000000000000136e7015f1480000000000051feb2bda624 <|
  consChunk 288 0x8000000000001c7bcda78ace80000000000016a45825eb38800000000000073eae9fab90 <|
  consChunk 288 0x800000000000007f7c47106880000000000017961c31837780000000000001cbc22bee5c <|
  consChunk 288 0x80000000000000007547bcd38000000000000009f89a3a7d8000000000000fa62f2e664f <|
  0x8000000000009c3806e508258000000000002d1e56d91fb080000000000000001e9648c8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2590` pass. -/
theorem node2590_first : firstCheck 2590 node2590 = true := by
  cega

/-- The fields `13` to `24` of the node `2590` pass. -/
theorem node2590_second : fieldsCheck 13 12 2590 node2590 = true := by
  cega

/-- The stored value of the node `2591`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2591 : ℕ :=
  consChunk 288 0x7fffffffffffffeae6efe5827fffffffffffffd93c7accfc800000000000000cc32f6cfb <|
  consChunk 288 0x7ffffffffffffff493a300ca800000000000000c212c47e78000000000000011b62e7722 <|
  consChunk 288 0x8000000000000006da0635047ffffffffffffffc2411d80d80000000000000070ddf0332 <|
  consChunk 288 0x7ffffffffffffffe3d65f2388000000000000004226cf3697ffffffffffffffb7c237303 <|
  consChunk 288 0x8000000000000002d28a3b0b8000000000000001f727aa507ffffffffffffffd8d1dde57 <|
  consChunk 288 0x8000000000000000bf262d7e7ffffffffffffffdfb497a2c7fffffffffffffffad56e0ac <|
  consChunk 288 0x80000000000000006b6ab0957ffffffffffffffe5617e60280000000000000016db0835e <|
  consChunk 288 0x800000000000000138c287eb80000000000000003427fd3280000000000000016c18e5ce <|
  consChunk 288 0x8000000000464c3ae17d9c6980000000009461d045ce72257ffffffffffffffff9c40f5f <|
  consChunk 288 0x800000000006b065e9b0c8bc80000000000d7741434f66b98000000000134abe95f80719 <|
  consChunk 288 0x800000000000b37b9ab9192e80000000000246248a1cdb3e8000000000057a01c9829100 <|
  consChunk 288 0x800000000000b4c8f49d33e0800000000000ef7177e00fc8800000000001f94d4155c7b0 <|
  consChunk 288 0x8000000000002b5d80e9277380000000000048fef7c742ba80000000000022e4ab8116a2 <|
  consChunk 288 0x8000000000002f6dcdc44c0e800000000000013c0e644c22800000000000530798263533 <|
  consChunk 288 0x8000000000001cd7926c3bd580000000000016f169a9b26d8000000000000753bc27a00f <|
  consChunk 288 0x8000000000000081b4d53c1480000000000017e2cbb8032980000000000001d2fbcb77b2 <|
  consChunk 288 0x8000000000000000770ae66a800000000000000a415118358000000000000fda864e03ac <|
  0x8000000000009c8e0b1996478000000000002d4e8a3c446280000000000000001eb09103

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2591` pass. -/
theorem node2591_first : firstCheck 2591 node2591 = true := by
  cega

/-- The fields `13` to `24` of the node `2591` pass. -/
theorem node2591_second : fieldsCheck 13 12 2591 node2591 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
