/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0405
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3336` to `3343` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3336` to `3343`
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

* `node3336` to `node3343`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3336_first`, `_second` to `node3343_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3336`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3336 : ℕ :=
  consChunk 288 0x80000000000006ffbe04166980000000000015cb263e41167fffffffffffec395d7781c2 <|
  consChunk 288 0x80000000000004a2c0fe3e3f7ffffffffffffa14130052c97ffffffffffffe07b9cca644 <|
  consChunk 288 0x7ffffffffffffda3e650560e800000000000010ae91b4be57fffffffffffff5a6d647442 <|
  consChunk 288 0x7fffffffffffffd696c1ab477fffffffffffff5b5802997f800000000000029c56d43152 <|
  consChunk 288 0x7ffffffffffffe7fbc12d30b7fffffffffffff8a8d3426ba80000000000000b4ba61ae24 <|
  consChunk 288 0x7ffffffffffffff7dc7cb7c08000000000000103f96ef5657ffffffffffffff89e9294cd <|
  consChunk 288 0x7ffffffffffffff13e627c0c7fffffffffffffde6b524a297fffffffffffffc5d0b3fb8e <|
  consChunk 288 0x7fffffffffffff755c4e9c09800000000000001ec9f375c57fffffffffffff1793d43637 <|
  consChunk 288 0x80000002c22f72d508fefa3e800000033d42d6c126494d178000000000000008d2e53515 <|
  consChunk 288 0x800000004bd2fb621985cbb8800000006b1519eb203f708d800000010910790f984fe80f <|
  consChunk 288 0x8000000002d5d9aae56382e2800000001c6da9984d983622800000003b1a813c7757beba <|
  consChunk 288 0x80000000065f3029d2736003800000000d4fca41ddf2468180000000110a9cdae8325f34 <|
  consChunk 288 0x80000000021b7e9ce67cc3c480000000032bd4fbaa3f884c80000000017f7bfe46702a2f <|
  consChunk 288 0x8000000002736c954107a7d5800000000027fd57e074974e8000000002b33a5d5f0cb035 <|
  consChunk 288 0x8000000000d9f79b978d72638000000001976332d52cf66c8000000000898afee0c0b16e <|
  consChunk 288 0x800000000016b0649a834f958000000000e84c2157a335b18000000000187c4a21418e55 <|
  consChunk 288 0x8000000000000034ba75b412800000000008491f4239d1d58000000000cdf894ebc67a3c <|
  0x80000000000a7b60f960b7e480000000000a95fcf5a1d5d780000000000000003af9d145

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3336` pass. -/
theorem node3336_first : firstCheck 3336 node3336 = true := by
  cega

/-- The fields `13` to `24` of the node `3336` pass. -/
theorem node3336_second : fieldsCheck 13 12 3336 node3336 = true := by
  cega

/-- The stored value of the node `3337`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3337 : ℕ :=
  consChunk 288 0x8000000000000707b66cf30e80000000000015ad723bd2947fffffffffffec49ac9af0c6 <|
  consChunk 288 0x80000000000004a70404e2927ffffffffffffa1ff042bc957ffffffffffffe0371fff342 <|
  consChunk 288 0x7ffffffffffffdad7b11107f80000000000001089594829a7fffffffffffff53ecc87017 <|
  consChunk 288 0x7fffffffffffffd7053626457fffffffffffff54d88b0330800000000000029e4734a0d4 <|
  consChunk 288 0x7ffffffffffffe83fd1a35807fffffffffffff89d32f62f680000000000000aee6b76e92 <|
  consChunk 288 0x7ffffffffffffff253bb24b38000000000000107ecaf194c7ffffffffffffff6a64d402b <|
  consChunk 288 0x7fffffffffffffeec6b7b3b27fffffffffffffdd11b236de7fffffffffffffc4e1a2c2cd <|
  consChunk 288 0x7fffffffffffff70406945f6800000000000001e4332c04d7fffffffffffff1d1ad3b0c4 <|
  consChunk 288 0x80000002c4a1f8d5a3d40a4380000003414c2e8f9cc308528000000000000005c118715f <|
  consChunk 288 0x800000004c2ab75fa52abfd9800000006be3545d91626097800000010b393c52473e4948 <|
  consChunk 288 0x8000000002d9b6781d9d7116800000001cac6aeb8a350284800000003b8bacd24dbf0824 <|
  consChunk 288 0x800000000670124eb2f553c1800000000d643fb19716ea8280000000111cfcecaeb8a637 <|
  consChunk 288 0x80000000022015957aaa8bd380000000032df14f615bc768800000000183aabc722be2a5 <|
  consChunk 288 0x8000000002781600e195b3fa8000000000281f1943e4e4f98000000002b4a06b276e51ea <|
  consChunk 288 0x8000000000dd4be316b6215b80000000019934785c799add80000000008a10eb358f313b <|
  consChunk 288 0x8000000000166dda097874ad8000000000e8072e54b5b9af800000000018e73b3f2996cb <|
  consChunk 288 0x80000000000000338af70f7b800000000007f054de96fb4d8000000000cf64e08595366f <|
  0x80000000000a80bd4bb66a2f80000000000a9b1e4895a5d780000000000000003a6a06c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3337` pass. -/
theorem node3337_first : firstCheck 3337 node3337 = true := by
  cega

/-- The fields `13` to `24` of the node `3337` pass. -/
theorem node3337_second : fieldsCheck 13 12 3337 node3337 = true := by
  cega

/-- The stored value of the node `3338`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3338 : ℕ :=
  consChunk 288 0x800000000000070f83973b37800000000000158f98fa2efa7fffffffffffec5a16c9d621 <|
  consChunk 288 0x80000000000004ab0a8866687ffffffffffffa2bc85b5c807ffffffffffffdff190d1b6a <|
  consChunk 288 0x7ffffffffffffdb6f594bebf8000000000000106526236827fffffffffffff4d50cdbd76 <|
  consChunk 288 0x7fffffffffffffd7a0707ca27fffffffffffff4e4e23b012800000000000029feece3e6d <|
  consChunk 288 0x7ffffffffffffe886b8932d07fffffffffffff8917293d1d80000000000000a93b2c71d5 <|
  consChunk 288 0x7fffffffffffffecca7bd85b800000000000010bb803d60d7ffffffffffffff4d068b3ac <|
  consChunk 288 0x7fffffffffffffec57eb5d5c7fffffffffffffdc046c989a7fffffffffffffc3f0113d64 <|
  consChunk 288 0x7fffffffffffff6b54d924e3800000000000001d93b6dd007fffffffffffff22ba74b747 <|
  consChunk 288 0x80000002c72290d8fd00e54780000003455d60eb5610dd868000000000000002bd836e19 <|
  consChunk 288 0x800000004c843f79c156db9c800000006cb4ab23f91d8e60800000010d69ca554655ebe2 <|
  consChunk 288 0x8000000002ddbe0c8750dfc0800000001cec1458b53fd360800000003bfe06933dfd54e2 <|
  consChunk 288 0x800000000681318fca182bb7800000000d78aef35f1706f28000000011300fa81b8aa101 <|
  consChunk 288 0x800000000224bb0ee009ee8a80000000033059c9ffd32cd7800000000187de97269239a7 <|
  consChunk 288 0x80000000027cbd237b60d95b8000000000283df1c13b90de8000000002b5f498c6ca198e <|
  consChunk 288 0x8000000000e0b2aaf2d882bf80000000019b07dfd4abb24d80000000008aa6aa20058f07 <|
  consChunk 288 0x8000000000162540251e5f2e8000000000e7cd763b98972d8000000000195c1e774b66d8 <|
  consChunk 288 0x800000000000003263205888800000000007a3a22e7d8b7b8000000000d0ca3e1d3847dc <|
  0x80000000000a86168a02fef480000000000aa03cceb36b1f800000000000000039da90d2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3338` pass. -/
theorem node3338_first : firstCheck 3338 node3338 = true := by
  cega

/-- The fields `13` to `24` of the node `3338` pass. -/
theorem node3338_second : fieldsCheck 13 12 3338 node3338 = true := by
  cega

/-- The stored value of the node `3339`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3339 : ℕ :=
  consChunk 288 0x800000000000071727c024408000000000001571a2e775bc7fffffffffffec6a984e0b8a <|
  consChunk 288 0x80000000000004aed5e4c9ca7ffffffffffffa379873ceda7ffffffffffffdfaae660827 <|
  consChunk 288 0x7ffffffffffffdc053bb87d180000000000001041ff688ad7fffffffffffff469a9c2112 <|
  consChunk 288 0x7fffffffffffffd8677503077fffffffffffff47bae8b3a080000000000002a14ed8c7ca <|
  consChunk 288 0x7ffffffffffffe8d04fe9b5c7fffffffffffff88593a16c980000000000000a3b98411e4 <|
  consChunk 288 0x7fffffffffffffe743a394ad800000000000010f5ac73a857ffffffffffffff31cf42444 <|
  consChunk 288 0x7fffffffffffffe9f3a0708f7fffffffffffffdb42e38a5e7fffffffffffffc2fc20b4e0 <|
  consChunk 288 0x7fffffffffffff669b99f8f6800000000000001cbc7650a37fffffffffffff286f3b2625 <|
  consChunk 288 0x80000002c9b11d5b7122e29380000003497648e3a242dba87fffffffffffffffca6384e6 <|
  consChunk 288 0x800000004cdf91df08b062ac800000006d891dd24780d465800000010fa217bf2b8d7259 <|
  consChunk 288 0x8000000002e1f0308bd05296800000001d2ca733ff08d5d0800000003c71881ce5f417e8 <|
  consChunk 288 0x8000000006928e3dc2fd03f1800000000d8d14e505126084800000001143d5fbfe9259af <|
  consChunk 288 0x8000000002296ee7d2e707058000000003330e4632765a4f80000000018c17c030c9f151 <|
  consChunk 288 0x80000000028160aeeffdb9b8800000000028595a27501b198000000002b7383ff0ea135c <|
  consChunk 288 0x8000000000e42ae09c5aca7180000000019cdd3ccf24ae0080000000008b4d0ed8db107d <|
  consChunk 288 0x800000000015d6813a63c8e38000000000e7a0e9ff65fc08800000000019dadd95158d91 <|
  consChunk 288 0x800000000000003142ba41608000000000076303b60b40638000000000d2274bf6dc5915 <|
  0x80000000000a8b6cbdf6d29380000000000aa55893f949448000000000000000394b7916

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3339` pass. -/
theorem node3339_first : firstCheck 3339 node3339 = true := by
  cega

/-- The fields `13` to `24` of the node `3339` pass. -/
theorem node3339_second : fieldsCheck 13 12 3339 node3339 = true := by
  cega

/-- The stored value of the node `3340`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3340 : ℕ :=
  consChunk 288 0x800000000000071ea46911f2800000000000155397585e6b7fffffffffffec7b2e3e0b14 <|
  consChunk 288 0x80000000000004b266f576b37ffffffffffffa435e6247837ffffffffffffdf6321f6635 <|
  consChunk 288 0x7ffffffffffffdc993e91b658000000000000101fe8e1cae7fffffffffffff3fcbcecde1 <|
  consChunk 288 0x7fffffffffffffd9590d5da27fffffffffffff412137cead80000000000002a2683cadca <|
  consChunk 288 0x7ffffffffffffe91c74690eb7fffffffffffff87997b81be800000000000009e632239d1 <|
  consChunk 288 0x7fffffffffffffe1c22d5dde8000000000000112d4470b267ffffffffffffff18c02a420 <|
  consChunk 288 0x7fffffffffffffe79b54de937fffffffffffffdacc29e6de7fffffffffffffc205f09507 <|
  consChunk 288 0x7fffffffffffff6216892ac9800000000000001bbe7150837fffffffffffff2e35c4822c <|
  consChunk 288 0x80000002cc4d74dc0aebcb2c800000034d96b71be169d9a47ffffffffffffffce9ef738f <|
  consChunk 288 0x800000004d3caa2f0ad25709800000006e60a9ec664139cd8000000111e2145ef5eeb926 <|
  consChunk 288 0x8000000002e64c843c3d262c800000001d6e23ee64fe8f87800000003ce628f40e99675b <|
  consChunk 288 0x8000000006a428362997aed4800000000da16dc31846c5f48000000011584fed5e0f67a1 <|
  consChunk 288 0x80000000022e31001d2a94e28000000003360e50e798d5ea800000000190566cba4a0269 <|
  consChunk 288 0x800000000285ff35eee84e0880000000002870cd227a933a8000000002b86ca75171c448 <|
  consChunk 288 0x8000000000e7b381567b343180000000019eb4647ee61e8f80000000008c04c24e571994 <|
  consChunk 288 0x800000000015819a53c17d998000000000e7836b75397ae280000000001a635618569168 <|
  consChunk 288 0x8000000000000030298f30bf8000000000072e61cefb44ef8000000000d37a9b357dfabf <|
  0x80000000000a90bfd7b5ddb880000000000aaa718ab732a4800000000000000038bcc8b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3340` pass. -/
theorem node3340_first : firstCheck 3340 node3340 = true := by
  cega

/-- The fields `13` to `24` of the node `3340` pass. -/
theorem node3340_second : fieldsCheck 13 12 3340 node3340 = true := by
  cega

/-- The stored value of the node `3341`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3341 : ℕ :=
  consChunk 288 0x8000000000000725fa95e40780000000000015357cc9dc1d7fffffffffffec8bd63db3d7 <|
  consChunk 288 0x80000000000004b5be457bdb7ffffffffffffa4f187521ec7ffffffffffffdf1a4b8cf37 <|
  consChunk 288 0x7ffffffffffffdd2b4dbc5a180000000000000ffee3fc4a57fffffffffffff38e648c3a8 <|
  consChunk 288 0x7fffffffffffffda73dbcbe57fffffffffffff3a8393268d80000000000002a33bb5c172 <|
  consChunk 288 0x7ffffffffffffe96b04756647fffffffffffff86d808c459800000000000009939244e4d <|
  consChunk 288 0x7fffffffffffffdc491949c2800000000000011623d0743d7ffffffffffffff01da23ac4 <|
  consChunk 288 0x7fffffffffffffe5506924967fffffffffffffda9f130fa87fffffffffffffc10d9f16cb <|
  consChunk 288 0x7fffffffffffff5dc761800a800000000000001a9ab875527fffffffffffff340ac2491f <|
  consChunk 288 0x80000002cef7656dfa01f4888000000351be75ae417e7c4f7ffffffffffffffa1e4f2d77 <|
  consChunk 288 0x800000004d9b82161a373c17800000006f3b4b3e56fc2a18800000011429ac6844a948c9 <|
  consChunk 288 0x8000000002ead28970f80922800000001db08a3eb5954e6b800000003d5bdf0eefaa7993 <|
  consChunk 288 0x8000000006b5fef94bf5463d800000000db5b55942b10d4a80000000116d7ccb0409aa44 <|
  consChunk 288 0x8000000002330138133a613b8000000003395937913e80cd8000000001949ad31c44b90e <|
  consChunk 288 0x80000000028a9734deb9af4b80000000002883ca112040df8000000002b9930c9a9ed645 <|
  consChunk 288 0x8000000000eb4b9c976b433d8000000001a08d2d2a67cdc880000000008cce4376d6b089 <|
  consChunk 288 0x800000000015269c349b1f3f8000000000e776cd13aff68880000000001af5597b9a799c <|
  consChunk 288 0x800000000000002f176b33dd80000000000705907e4bce758000000000d4c2b3d610fd80 <|
  0x80000000000a960fb67ab8a780000000000aaf8794332a4c8000000000000000382e887d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3341` pass. -/
theorem node3341_first : firstCheck 3341 node3341 = true := by
  cega

/-- The fields `13` to `24` of the node `3341` pass. -/
theorem node3341_second : fieldsCheck 13 12 3341 node3341 = true := by
  cega

/-- The stored value of the node `3342`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3342 : ℕ :=
  consChunk 288 0x800000000000072d2b1bd4e3800000000000151759344f957fffffffffffec9c8e2ff8fc <|
  consChunk 288 0x80000000000004b8dc4ce2887ffffffffffffa5ac53091697ffffffffffffded06d5b225 <|
  consChunk 288 0x7ffffffffffffddbb578e46b80000000000000fdef1086e67fffffffffffff31ebfd7d5d <|
  consChunk 288 0x7fffffffffffffdbb67342b37fffffffffffff33e47c9b9a80000000000002a3c9ffbcc4 <|
  consChunk 288 0x7ffffffffffffe9bbde87e8d7fffffffffffff8614ff7fad80000000000000943c80da5f <|
  consChunk 288 0x7fffffffffffffd6db574753800000000000011948bebdb67fffffffffffffeed1d08ef8 <|
  consChunk 288 0x7fffffffffffffe3142a181f7fffffffffffffdaba46c0f77fffffffffffffc0134a0548 <|
  consChunk 288 0x7fffffffffffff59afb5c1798000000000000019527586407fffffffffffff39eaf23485 <|
  consChunk 288 0x80000002d1aeba057ffb7d348000000355ed4d99e70e65617ffffffffffffff76991fea2 <|
  consChunk 288 0x800000004dfc1254fc2d0c34800000007018fca1b6c72a1b800000011678ca936406ac13 <|
  consChunk 288 0x8000000002ef81b44beb7029800000001df3d977b9cea381800000003dd29fbf683a5bd5 <|
  consChunk 288 0x8000000006c811d1aa9c4e28800000000dc9e7553d317eb08000000011835b8455102a9f <|
  consChunk 288 0x800000000237df6fdf5a858780000000033cee1f41491d50800000000198e52b7c52a25a <|
  consChunk 288 0x80000000028f271f866f222e80000000002891d872be6e5a8000000002baacb62374baca <|
  consChunk 288 0x8000000000eef25849b293f48000000001a2676daf86843980000000008da9eac068de42 <|
  consChunk 288 0x800000000014c5ac3ad05d328000000000e77cd2ee2f857680000000001b90acf12984f9 <|
  consChunk 288 0x800000000000002e0c1bf0c5800000000006e84f9d4d66198000000000d5fe19e4bf9a34 <|
  0x80000000000a9b5c346e458980000000000ab49a8c822382800000000000000037a0c0c2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3342` pass. -/
theorem node3342_first : firstCheck 3342 node3342 = true := by
  cega

/-- The fields `13` to `24` of the node `3342` pass. -/
theorem node3342_second : fieldsCheck 13 12 3342 node3342 = true := by
  cega

/-- The stored value of the node `3343`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3343 : ℕ :=
  consChunk 288 0x800000000000073436f06d8b80000000000014f9325f91597fffffffffffecad53e98799 <|
  consChunk 288 0x80000000000004bbc1ae17427ffffffffffffa66630c30d07ffffffffffffde858f5d749 <|
  consChunk 288 0x7ffffffffffffde494998a1280000000000000fc0107d98d7fffffffffffff2adeb9817b <|
  consChunk 288 0x7fffffffffffffdd1f6f66a97fffffffffffff2d4651581d80000000000002a414030267 <|
  consChunk 288 0x7ffffffffffffea0edfa096c7fffffffffffff85508043d2800000000000008f6e2757c7 <|
  consChunk 288 0x7fffffffffffffd17bb2251d800000000000011c4289e7f67fffffffffffffeda86fb5bc <|
  consChunk 288 0x7fffffffffffffe0e7daac657fffffffffffffdb1c5517297fffffffffffffbf170f7101 <|
  consChunk 288 0x7fffffffffffff55d0eb5d228000000000000017e6f4158c7fffffffffffff3fd316790d <|
  consChunk 288 0x80000002d47340584c26a664800000035a230c8b9129d2077ffffffffffffff4cda4d66d <|
  consChunk 288 0x800000004e5e53fadc85cdd48000000070f9b9058b1a82868000000118cf5aa9b63fe189 <|
  consChunk 288 0x8000000002f4597e8d6cb588800000001e3810f8c7bbb64f800000003e4a60c9d200cbf1 <|
  consChunk 288 0x8000000006da60043788b85e800000000dddffaa2b9de492800000001199eb107f81b7e2 <|
  consChunk 288 0x80000000023ccb86c020d6f6800000000340cc1fe641d69c80000000019d35b312a4c156 <|
  consChunk 288 0x800000000293ad70b095f4548000000000289a8b46ebbe7a8000000002bbbb07b65857a5 <|
  consChunk 288 0x8000000000f2a6f6542eabee8000000001a442fd327e649f80000000008e97efbd8a1980 <|
  consChunk 288 0x8000000000145f04d0f5a40f8000000000e797343284ff6980000000001c3508b0ea1947 <|
  consChunk 288 0x800000000000002d07709918800000000006d64b6ea886da8000000000d72b53510027b0 <|
  0x80000000000aa0a5331e6caf80000000000ab9aa56ffe91d800000000000000037137984

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3343` pass. -/
theorem node3343_first : firstCheck 3343 node3343 = true := by
  cega

/-- The fields `13` to `24` of the node `3343` pass. -/
theorem node3343_second : fieldsCheck 13 12 3343 node3343 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
