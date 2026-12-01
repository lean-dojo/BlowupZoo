/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0475
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3896` to `3903` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3896` to `3903`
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

* `node3896` to `node3903`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3896_first`, `_second` to `node3903_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3896`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3896 : ℕ :=
  consChunk 288 0x7ffffffffffffd50e8e8a8557ffffffffffffd06f6b1aa5a80000000000002ed3ba459dc <|
  consChunk 288 0x7ffffffffffffe85dadc698a80000000000001c5ae039df5800000000000022762eef513 <|
  consChunk 288 0x80000000000000ed675bde277fffffffffffff9de6e9b4f080000000000001245951a803 <|
  consChunk 288 0x7fffffffffffffb6864d79c88000000000000082c9853a897fffffffffffff4a55c7de92 <|
  consChunk 288 0x80000000000000588f491e5f8000000000000039c20ce2d77fffffffffffff9e30ec4c9c <|
  consChunk 288 0x800000000000001ea4dd8b837fffffffffffffae2fac96c67ffffffffffffff2e7b3ee03 <|
  consChunk 288 0x8000000000000010b16629517fffffffffffffcac810b44e800000000000003a8871f225 <|
  consChunk 288 0x800000000000002cc7b13e8f800000000000000b447cd286800000000000003b653dc74a <|
  consChunk 288 0x80000002f1c7f1127f1b5a2580000002d46e50a2ca167c5c7ffffffffffffff74ecb4aa2 <|
  consChunk 288 0x800000011ff7c790f4f070c7800000019cd3d5cc2d348a7e8000000270f81b3e54924c89 <|
  consChunk 288 0x800000000ecfc6dd873d644e80000000812d5f9d46c288f080000000cf1b6fafa6eb6a23 <|
  consChunk 288 0x800000001e18f3b2a5f0d22e80000000378fb2fe88235ddc800000005990c4a89412aaf4 <|
  consChunk 288 0x8000000003e34d7c94d2f8a58000000011e3796345c4dfee800000000a309895b61a1e5b <|
  consChunk 288 0x8000000009af81f7c633e3398000000000cb35935267f1ed800000000df3cebed7696bd7 <|
  consChunk 288 0x800000000552e9932fafd48f8000000004478c166bbcf5f780000000032694f686586045 <|
  consChunk 288 0x80000000006c0c54f04806f780000000054baf05c2388ee780000000009d44f4d7f39544 <|
  consChunk 288 0x80000000000000000e7a7ee8800000000040beb544e23d558000000002fceeab47c30bf2 <|
  0x800000000004f2c870af1813800000000004f230506903ce80000000000000000117c817

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3896` pass. -/
theorem node3896_first : firstCheck 3896 node3896 = true := by
  cega

/-- The fields `13` to `24` of the node `3896` pass. -/
theorem node3896_second : fieldsCheck 13 12 3896 node3896 = true := by
  cega

/-- The stored value of the node `3897`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3897 : ℕ :=
  consChunk 288 0x7ffffffffffffd561b63ddd57ffffffffffffd0d10a2dd8f80000000000002e70ead8a94 <|
  consChunk 288 0x7ffffffffffffe8809fd657180000000000001c2c8a75bfb8000000000000223884444d9 <|
  consChunk 288 0x80000000000000ec541d8a647fffffffffffff9e61feaf4b8000000000000122d8dfcec6 <|
  consChunk 288 0x7fffffffffffffb6bdcf01d180000000000000824ef42f667fffffffffffff4b0d77c8e0 <|
  consChunk 288 0x800000000000005835b162e880000000000000391e97897e7fffffffffffff9e83efee1e <|
  consChunk 288 0x800000000000001eaedd4b387fffffffffffffaeaad1a17e7ffffffffffffff33b3099e7 <|
  consChunk 288 0x80000000000000107c6cbfae7fffffffffffffcaefeb174e800000000000003a19dcc2c9 <|
  consChunk 288 0x800000000000002cb2b77788800000000000000b1e9dae22800000000000003b2ec77d59 <|
  consChunk 288 0x80000002eba392b1cd115beb80000002ce5d3432d47d470e7ffffffffffffff767d39c61 <|
  consChunk 288 0x800000011e073aa160f2cae28000000199d8c3844ef0a3a2800000026c24b0905fee0b2e <|
  consChunk 288 0x800000000eba2050be2aa27b80000000806b53ef7021e55a80000000cdcdce8a45b05750 <|
  consChunk 288 0x800000001df63ebd16111638800000003748a0911334bfd3800000005913ab99e1a21e50 <|
  consChunk 288 0x8000000003d77c86ed781f358000000011d39bd07be81bee800000000a2654c366e19a97 <|
  consChunk 288 0x8000000009a4d98c73c2a54e8000000000c961e662642fae800000000de95193e7bc55ca <|
  consChunk 288 0x8000000005554448673efbb280000000043fc7d4d2ff1ff9800000000329050b2b4e30fb <|
  consChunk 288 0x80000000006d22560c31f90780000000054c1903f390c6a980000000009d7394dd8b9c09 <|
  consChunk 288 0x80000000000000000e4c38d68000000000418a843b2837af8000000002ff5e34b6dfd67e <|
  0x800000000004e8e997cbb790800000000004e852622bc5a3800000000000000001158d77

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3897` pass. -/
theorem node3897_first : firstCheck 3897 node3897 = true := by
  cega

/-- The fields `13` to `24` of the node `3897` pass. -/
theorem node3897_second : fieldsCheck 13 12 3897 node3897 = true := by
  cega

/-- The stored value of the node `3898`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3898 : ℕ :=
  consChunk 288 0x7ffffffffffffd5b63dc052e7ffffffffffffd1340fecc3b80000000000002e0cca3f81d <|
  consChunk 288 0x7ffffffffffffe8a4828405d80000000000001bfd23a0cac800000000000021f9a569632 <|
  consChunk 288 0x80000000000000eb36d454a87fffffffffffff9ee12f830c80000000000001214c4cadb8 <|
  consChunk 288 0x7fffffffffffffb6f87ff5f48000000000000081cef11b0b7fffffffffffff4bcce2e665 <|
  consChunk 288 0x8000000000000057d89137d4800000000000003879de9ec47fffffffffffff9edaef7cce <|
  consChunk 288 0x800000000000001eb773080b7fffffffffffffaf294433447ffffffffffffff38ee116c4 <|
  consChunk 288 0x80000000000000104666b23a7fffffffffffffcb1a64a1ed8000000000000039a872031c <|
  consChunk 288 0x800000000000002c9a7e09cc800000000000000af7ec92f2800000000000003af4bbe8c8 <|
  consChunk 288 0x80000002e573a8741b01ffa380000002c8417a3436919fc87ffffffffffffff7819d157c <|
  consChunk 288 0x800000011c11a2a643546e588000000196d6a1fdb7924488800000026747162f83929d8a <|
  consChunk 288 0x800000000ea4333559ba304d800000007fa6eec98f9974eb80000000cc7c81992dd1d731 <|
  consChunk 288 0x800000001dd29d32ecbd8a9980000000370039089439e310800000005894c97d3a0a51a5 <|
  consChunk 288 0x8000000003cb9c57481a2f308000000011c2f40a5755edbb800000000a1bafd08ac4af0b <|
  consChunk 288 0x800000000999c2d618df9c878000000000c77514ed9ac41f800000000dde1d4171ff5d03 <|
  consChunk 288 0x8000000005572eab6b4a4a1c800000000437da863dae72a280000000032b1cc6c984fe32 <|
  consChunk 288 0x80000000006e363c7c88683a80000000054c23e8f5322ff680000000009d937e2c3936a5 <|
  consChunk 288 0x80000000000000000e1df4698000000000425eda9d2b948680000000030196e6cfe14bf0 <|
  0x800000000004df0685d162f7800000000004de703d1c8c46800000000000000001135204

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3898` pass. -/
theorem node3898_first : firstCheck 3898 node3898 = true := by
  cega

/-- The fields `13` to `24` of the node `3898` pass. -/
theorem node3898_second : fieldsCheck 13 12 3898 node3898 = true := by
  cega

/-- The stored value of the node `3899`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3899 : ℕ :=
  consChunk 288 0x7ffffffffffffd60c252c2e57ffffffffffffd1987bec7b180000000000002da75916477 <|
  consChunk 288 0x7ffffffffffffe8c95785faf80000000000001bccaa816b8800000000000021b991afc2f <|
  consChunk 288 0x80000000000000ea0f5c77a87fffffffffffff9f64886be3800000000000011fb3788575 <|
  consChunk 288 0x7fffffffffffffb7367380bb8000000000000081495eaa2f7fffffffffffff4c942c7dbb <|
  consChunk 288 0x800000000000005777d5d2228000000000000037d3ec01547fffffffffffff9f36042b22 <|
  consChunk 288 0x800000000000001ebe8c86ff7fffffffffffffafab08dd7d7ffffffffffffff3e2b50e9b <|
  consChunk 288 0x80000000000000100f610ac87fffffffffffffcb478a8fd78000000000000039343a4ea8 <|
  consChunk 288 0x800000000000002c7ef9a619800000000000000ad0767e92800000000000003ab713b3df <|
  consChunk 288 0x80000002df37ba81e04baacf80000002c21ab8895973e34b7ffffffffffffff79c1bb296 <|
  consChunk 288 0x800000011a16b3e61f02a2bb8000000193cd13ff2e1ce35280000002625ed5fa5905ccf6 <|
  consChunk 288 0x800000000e8dfada7eefed42800000007ee007aa0f43928380000000cb274c142e5e82dd <|
  consChunk 288 0x800000001dae0788d37b4c418000000036b66c613fa45a14800000005814026c90be60de <|
  consChunk 288 0x8000000003bfad82b9be8e9a8000000011b17e1d16f15952800000000a10a75c5d992043 <|
  consChunk 288 0x80000000098e3bd9c45117238000000000c56f97f61d2e1b800000000dd22e74d68a9dad <|
  consChunk 288 0x800000000558a564b8c56a9180000000042fc40ca44cf17c80000000032cda8896525333 <|
  consChunk 288 0x80000000006f46e4e7639cba80000000054bcc983b25b1c180000000009da4086a8224a7 <|
  consChunk 288 0x80000000000000000defb3258000000000433ae3f786e4df80000000030395c2a56a40b3 <|
  0x800000000004d51df8490cc3800000000004d4889ebed9eb8000000000000000011115c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3899` pass. -/
theorem node3899_first : firstCheck 3899 node3899 = true := by
  cega

/-- The fields `13` to `24` of the node `3899` pass. -/
theorem node3899_second : fieldsCheck 13 12 3899 node3899 = true := by
  cega

/-- The stored value of the node `3900`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3900 : ℕ :=
  consChunk 288 0x7ffffffffffffd6636af99957ffffffffffffd1fe4c07aa080000000000002d4099a4b2d <|
  consChunk 288 0x7ffffffffffffe8ef1f7f8c380000000000001b9b1f142638000000000000217849cb54c <|
  consChunk 288 0x80000000000000e8dd9e903d7fffffffffffff9fec10bfd3800000000000011e0e51cd18 <|
  consChunk 288 0x7fffffffffffffb777b824858000000000000080be2745e47fffffffffffff4d636da93c <|
  consChunk 288 0x80000000000000571371fa8b80000000000000372ccb20e47fffffffffffff9f9540e719 <|
  consChunk 288 0x800000000000001ec41ac6fc7fffffffffffffb0301fdf4d7ffffffffffffff4369d163b <|
  consChunk 288 0x800000000000000fd76853367fffffffffffffcb7765effb8000000000000038bd405bb1 <|
  consChunk 288 0x800000000000002c60227f36800000000000000aa8478eed800000000000003a75cb9e08 <|
  consChunk 288 0x80000002d8ef66f6d8c0d39180000002bbe899583eacc1af7ffffffffffffff7b7443bbe <|
  consChunk 288 0x8000000118162e5ee06dabc08000000190bbcb71b0001cfe800000025d6b8e3c152fa974 <|
  consChunk 288 0x800000000e777341ca5e96bd800000007e167c115d4e7ae780000000c9cdfa4e469cd5e3 <|
  consChunk 288 0x800000001d887788d6ebf6d380000000366b2d30742e8b2f8000000057913ec28fcfe59a <|
  consChunk 288 0x8000000003b3b09eafb0d4f380000000119f36c976840239800000000a053978b0892fd1 <|
  consChunk 288 0x80000000098242fcababf8d58000000000c351c48a728464800000000dc58263d4233a6d <|
  consChunk 288 0x800000000559a53eb4abe7b0800000000427844e3980818780000000032e3ca5415252e8 <|
  consChunk 288 0x80000000007052dc9122b68f80000000054b1032b914ce4080000000009da44d953ecf21 <|
  consChunk 288 0x80000000000000000dc1768d8000000000441d841304513280000000030557eab9cd9d07 <|
  0x800000000004cb2ef1e9813c800000000004ca9a89c426c18000000000000000010ed8ba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3900` pass. -/
theorem node3900_first : firstCheck 3900 node3900 = true := by
  cega

/-- The fields `13` to `24` of the node `3900` pass. -/
theorem node3900_second : fieldsCheck 13 12 3900 node3900 = true := by
  cega

/-- The stored value of the node `3901`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3901 : ℕ :=
  consChunk 288 0x7ffffffffffffd6bc0b5ea2e7ffffffffffffd2657bb8d5f80000000000002cd8907cdf4 <|
  consChunk 288 0x7ffffffffffffe915d98d01a80000000000001b688309bc880000000000002135d05e559 <|
  consChunk 288 0x80000000000000e7a19553917fffffffffffffa077c8bc42800000000000011c5cdb7315 <|
  consChunk 288 0x7fffffffffffffb7bc55519180000000000000802d40f6c87fffffffffffff4e3ab069e4 <|
  consChunk 288 0x8000000000000056ab60df66800000000000003684893ed37fffffffffffff9ff8af13a8 <|
  consChunk 288 0x800000000000001ec813ec4e7fffffffffffffb0b8835fec7ffffffffffffff48a8ba997 <|
  consChunk 288 0x800000000000000f9e87cb017fffffffffffffcba9f9b71480000000000000384391484f <|
  consChunk 288 0x800000000000002c3df51a66800000000000000a7f6a2a5e800000000000003a30e5c669 <|
  consChunk 288 0x80000002d29a7508c3cee33380000002b5aaec9eae33e21f7ffffffffffffff7d30cf458 <|
  consChunk 288 0x80000001160fe86fca5f9aa2800000018da296ba75834d6a80000002586d0369b65d85cf <|
  consChunk 288 0x800000000e6099df158c9d5e800000007d4a35b74fe3097080000000c8706a7390b75b57 <|
  consChunk 288 0x800000001d61ea3ccad9550180000000361e73fc356ef8c680000000570c6ff66bf69bf8 <|
  consChunk 288 0x8000000003a7a63edfeb59ea80000000118c1cb5e6b13f698000000009f9655bbac64ff1 <|
  consChunk 288 0x800000000975d767a7392f798000000000c11bc8718c9dce800000000db817a6552a4c39 <|
  consChunk 288 0x80000000055a2b7198af90e180000000041f1b31d0c5de9f80000000032f41a07266e91e <|
  consChunk 288 0x800000000071584b58756c13800000000549ec4699477d9480000000009d93155a0e1308 <|
  consChunk 288 0x80000000000000000d93402580000000004505446e0625de800000000306dab5b0a9bd33 <|
  0x800000000004c138f74b152d800000000004c0a582bf9ed58000000000000000010c9aeb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3901` pass. -/
theorem node3901_first : firstCheck 3901 node3901 = true := by
  cega

/-- The fields `13` to `24` of the node `3901` pass. -/
theorem node3901_second : fieldsCheck 13 12 3901 node3901 = true := by
  cega

/-- The stored value of the node `3902`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3902 : ℕ :=
  consChunk 288 0x7ffffffffffffd7160028f7b7ffffffffffffd2ce03f4ef480000000000002c6f449e30f <|
  consChunk 288 0x7ffffffffffffe93d8321b9880000000000001b34d9e9ba3800000000000020f22a1d187 <|
  consChunk 288 0x80000000000000e65b4f6dde7fffffffffffffa107a8d2ec800000000000011a9f2ecd2a <|
  consChunk 288 0x7fffffffffffffb8044a8559800000000000007f96aec4dc7fffffffffffff4f19edf647 <|
  consChunk 288 0x80000000000000563fa712818000000000000035db354f097fffffffffffffa0604d5784 <|
  consChunk 288 0x800000000000001eca740b5a7fffffffffffffb14426f3667ffffffffffffff4de75b5c8 <|
  consChunk 288 0x800000000000000f64c8ecd17fffffffffffffcbdf4218468000000000000037c73c7412 <|
  consChunk 288 0x800000000000002c18726056800000000000000a55e6882e8000000000000039e869efc0 <|
  consChunk 288 0x80000002cc38df315a87292480000002af61b183b9ea8e427ffffffffffffff7ef6dfbf4 <|
  consChunk 288 0x800000011403d4832c30a6f1800000018a8167c67df3602a800000025363297c4b52f633 <|
  consChunk 288 0x800000000e496e0380eea1ce800000007c7b2df736b55ec480000000c70e913f9f3ad917 <|
  consChunk 288 0x800000001d3a611e59f9b6658000000035d04136bc7d856380000000568593602f41c4b9 <|
  consChunk 288 0x80000000039b8ef5032eb1e0800000001178313a251a9a198000000009ed2bd20a45257f <|
  consChunk 288 0x800000000968f944733ef67d8000000000becdb413b0200f800000000da9eecad425c3f4 <|
  consChunk 288 0x80000000055a35e23e43e38e800000000416889df4b9a00d80000000032fe8665f4912c3 <|
  consChunk 288 0x80000000007254f4cd5f51818000000005485eef6a0ba3c480000000009d6ed5ffffad3d <|
  consChunk 288 0x80000000000000000d65116d800000000045f05340c77dcc8000000003081bbb673a71da <|
  0x800000000004b73c2cea858f800000000004b6a9ae2908bb8000000000000000010a5c5c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3902` pass. -/
theorem node3902_first : firstCheck 3902 node3902 = true := by
  cega

/-- The fields `13` to `24` of the node `3902` pass. -/
theorem node3902_second : fieldsCheck 13 12 3902 node3902 = true := by
  cega

/-- The stored value of the node `3903`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3903 : ℕ :=
  consChunk 288 0x7ffffffffffffd7714117de37ffffffffffffd337db8c75180000000000002c04bf168db <|
  consChunk 288 0x7ffffffffffffe966183ea5580000000000001b0028d33c5800000000000020ad5d83a5a <|
  consChunk 288 0x80000000000000e50aed30147fffffffffffffa19ba298038000000000000118d578dbd9 <|
  consChunk 288 0x7fffffffffffffb84f901e66800000000000007efa7f50ef7fffffffffffff5001109781 <|
  consChunk 288 0x8000000000000055d05181f7800000000000003530df814e7fffffffffffffa0cc10bc21 <|
  consChunk 288 0x800000000000001ecb3ca9dc7fffffffffffffb1d2f880507ffffffffffffff53252941f <|
  consChunk 288 0x800000000000000f2a335df37fffffffffffffcc1735445880000000000000374852f044 <|
  consChunk 288 0x800000000000002bef9eede2800000000000000a2bc2b26780000000000000399c64b20c <|
  consChunk 288 0x80000002c5cad2447078cf4780000002a90d157ccf319af97ffffffffffffff80c614c0a <|
  consChunk 288 0x8000000111f20088c658f03780000001875853519cdb3125800000024e4e22faa37ae370 <|
  consChunk 288 0x800000000e31f0dcb21adaff800000007ba96db7010946e280000000c5a879ad5c0e7946 <|
  consChunk 288 0x800000001d11e2485ade36718000000035809d6db39e64dd8000000055fcb24b532df9ec <|
  consChunk 288 0x80000000038f6b52539167c68000000011637896866358598000000009e08f56a20b717c <|
  consChunk 288 0x80000000095ba9c72ee055778000000000bc678ea066caee800000000d9b0a8360930a2e <|
  consChunk 288 0x800000000559c34571c4f07680000000040dcc7ade88b0a880000000033030779c4b24dd <|
  consChunk 288 0x800000000073465038e720a480000000054666dfbafb5d9180000000009d35ca75fa313e <|
  consChunk 288 0x80000000000000000d36ebe7800000000046dc948316005580000000030918d9cc741f40 <|
  0x800000000004ad395a666c9a800000000004aca7d39a35d5800000000000000001081d0f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3903` pass. -/
theorem node3903_first : firstCheck 3903 node3903 = true := by
  cega

/-- The fields `13` to `24` of the node `3903` pass. -/
theorem node3903_second : fieldsCheck 13 12 3903 node3903 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
