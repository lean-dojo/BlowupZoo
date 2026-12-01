/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0144
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1248` to `1255` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1248` to `1255`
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

* `node1248` to `node1255`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1248_first`, `_second` to `node1255_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1248`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1248 : ℕ :=
  consChunk 288 0x800000000000000d6b92322e8000000000000049aa3a43a27fffffffffffffbe630591f7 <|
  consChunk 288 0x800000000000000aecbb08017ffffffffffffff116c44f0f7fffffffffffffeb72c0eb79 <|
  consChunk 288 0x7ffffffffffffff9adb18fe68000000000000005e62eebd57ffffffffffffff76ca6613f <|
  consChunk 288 0x800000000000000302ec10817ffffffffffffffcca23577980000000000000060b50cf1a <|
  consChunk 288 0x7ffffffffffffffd8aa19aef7ffffffffffffffdab2972238000000000000002fbb7ebe7 <|
  consChunk 288 0x7fffffffffffffff43cd09208000000000000002c0b39b4d7ffffffffffffffffd24877b <|
  consChunk 288 0x7fffffffffffffffa7a8419e8000000000000001a6bb370e7ffffffffffffffe94341011 <|
  consChunk 288 0x7ffffffffffffffec6fcec847fffffffffffffffa2586cd17ffffffffffffffe40d69a21 <|
  consChunk 288 0x80000000000000008543430b8000000000000000736391447ffffffffffffffff32c8a85 <|
  consChunk 288 0x8000000000000000539f0f2e80000000000000006391e2c980000000000000007b23e1ad <|
  consChunk 288 0x8000000000000000070ec87b80000000000000003a3bc47f80000000000000004adaef74 <|
  consChunk 288 0x8000000000000000196e1c54800000000000000025a066f5800000000000000031280a4b <|
  consChunk 288 0x8000000000000000001e6936800000000000000011f6eb858000000000000000096f90d7 <|
  consChunk 288 0x800000000000000004315b4d800000000000000002805cd580000000000000000d923f91 <|
  consChunk 288 0x80000000000000000687a9ef80000000000000000025dacc800000000000000007222346 <|
  consChunk 288 0x8000000000000000020d96fb8000000000000000020d4531800000000000000001efcb45 <|
  consChunk 288 0x80000000000000079e8350148000000000000000015dfc81800000000000000000b1ed6b <|
  0x80000000000000030ed64aa88000000000000dd80c49689e800000000000000016e967ab

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1248` pass. -/
theorem node1248_first : firstCheck 1248 node1248 = true := by
  cega

/-- The fields `13` to `24` of the node `1248` pass. -/
theorem node1248_second : fieldsCheck 13 12 1248 node1248 = true := by
  cega

/-- The stored value of the node `1249`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1249 : ℕ :=
  consChunk 288 0x800000000000000d2f6e8b8d800000000000004861b678027fffffffffffffbf87b1bc93 <|
  consChunk 288 0x800000000000000abbc7b4377ffffffffffffff1597b80d57fffffffffffffebce9d15b8 <|
  consChunk 288 0x7ffffffffffffff9ca1a9f4c8000000000000005cbd1943e7ffffffffffffff793160ffe <|
  consChunk 288 0x8000000000000002f5649b827ffffffffffffffcd89e6e198000000000000005f0331fa8 <|
  consChunk 288 0x7ffffffffffffffd95b69b5a7ffffffffffffffdb58a5fc88000000000000002ee4d3816 <|
  consChunk 288 0x7fffffffffffffff472a2c518000000000000002b45feb2c7ffffffffffffffffd41c89e <|
  consChunk 288 0x7fffffffffffffffa9241adb80000000000000019f4a8ae27ffffffffffffffe9a86d547 <|
  consChunk 288 0x7ffffffffffffffecc744cb77fffffffffffffffa3ec01cf7ffffffffffffffe48a94093 <|
  consChunk 288 0x80000000000000005d92f76580000000000000004f0dd8aa7ffffffffffffffff371339e <|
  consChunk 288 0x80000000000000003df18d5c80000000000000004894db768000000000000000571931b0 <|
  consChunk 288 0x80000000000000000574e20c80000000000000002cf6808e800000000000000038d708e8 <|
  consChunk 288 0x800000000000000014627b1580000000000000001db32d1e800000000000000026621ba6 <|
  consChunk 288 0x80000000000000000006ba5d80000000000000000e7324f98000000000000000078f5405 <|
  consChunk 288 0x800000000000000003190bff80000000000000000226e1aa80000000000000000ae93562 <|
  consChunk 288 0x800000000000000005436c0c80000000000000000004eacb800000000000000005e7bdb9 <|
  consChunk 288 0x800000000000000001c84f8b8000000000000000016956c7800000000000000001ae0482 <|
  consChunk 288 0x80000000000000077c9116078000000000000000012d7857800000000000000000652345 <|
  0x8000000000000002c79d6d198000000000000db736635d32800000000000000016b31c6b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1249` pass. -/
theorem node1249_first : firstCheck 1249 node1249 = true := by
  cega

/-- The fields `13` to `24` of the node `1249` pass. -/
theorem node1249_second : fieldsCheck 13 12 1249 node1249 = true := by
  cega

/-- The stored value of the node `1250`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1250 : ℕ :=
  consChunk 288 0x800000000000000cf354c8cc80000000000000471e5e50647fffffffffffffc0a7d3094c <|
  consChunk 288 0x800000000000000a8ae4df0d7ffffffffffffff19bda4e487fffffffffffffec29b5718f <|
  consChunk 288 0x7ffffffffffffff9e6b2ebc78000000000000005b1af5d037ffffffffffffff7b991cdd9 <|
  consChunk 288 0x8000000000000002e7cc3fb87ffffffffffffffce757ae178000000000000005d4f4b8e7 <|
  consChunk 288 0x7ffffffffffffffda0f622e47ffffffffffffffdbfb3c6428000000000000002e0b1ce3f <|
  consChunk 288 0x7fffffffffffffff4ac045088000000000000002a81288137ffffffffffffffffd8b2d99 <|
  consChunk 288 0x7fffffffffffffffaa7118e5800000000000000197bc21fa7ffffffffffffffea0b66126 <|
  consChunk 288 0x7ffffffffffffffed1e12d087fffffffffffffffa55076867ffffffffffffffe507a6ca3 <|
  consChunk 288 0x800000000000000048969b7a80000000000000003f31f96f7ffffffffffffffff3d50c4c <|
  consChunk 288 0x80000000000000002bd8f99d800000000000000034d7b3eb8000000000000000422ff5bb <|
  consChunk 288 0x80000000000000000395c42280000000000000001e33ce42800000000000000026e1612d <|
  consChunk 288 0x80000000000000000cba34c5800000000000000012bceca08000000000000000188e19e9 <|
  consChunk 288 0x80000000000000000019e845800000000000000008efff19800000000000000004a19a92 <|
  consChunk 288 0x80000000000000000233ab44800000000000000001252ced800000000000000006d12010 <|
  consChunk 288 0x80000000000000000359a51d8000000000000000002144ea800000000000000003697ef0 <|
  consChunk 288 0x800000000000000000f93af4800000000000000001221dce800000000000000000e23bd6 <|
  consChunk 288 0x80000000000000075b4576878000000000000000009ebad580000000000000000075d787 <|
  0x80000000000000028c25b9608000000000000d96d18f17288000000000000000167d70a2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1250` pass. -/
theorem node1250_first : firstCheck 1250 node1250 = true := by
  cega

/-- The fields `13` to `24` of the node `1250` pass. -/
theorem node1250_second : fieldsCheck 13 12 1250 node1250 = true := by
  cega

/-- The stored value of the node `1251`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1251 : ℕ :=
  consChunk 288 0x800000000000000cb797cd208000000000000045e066c1697fffffffffffffc1c331beda <|
  consChunk 288 0x800000000000000a5a5355177ffffffffffffff1dd9d6d257fffffffffffffec83c5283e <|
  consChunk 288 0x7ffffffffffffffa03425652800000000000000597dafd157ffffffffffffff7dfdf87f6 <|
  consChunk 288 0x8000000000000002da3c3f6c7ffffffffffffffcf62658f58000000000000005b9c5d670 <|
  consChunk 288 0x7ffffffffffffffdac42ae9c7ffffffffffffffdc9a850618000000000000002d30768d4 <|
  consChunk 288 0x7fffffffffffffff4e78be8980000000000000029bdafe517ffffffffffffffffdf2274a <|
  consChunk 288 0x7fffffffffffffffab9c207d80000000000000019023ebbf7ffffffffffffffea6c4d56a <|
  consChunk 288 0x7ffffffffffffffed73f2c6e7fffffffffffffffa6928bb77ffffffffffffffe583f934b <|
  consChunk 288 0x8000000000000000570b734f8000000000000000505d6c9e7ffffffffffffffff44db81a <|
  consChunk 288 0x80000000000000002bcb472c8000000000000000382dfa8280000000000000004d18c5e9 <|
  consChunk 288 0x800000000000000002f6e6b1800000000000000019bf72f880000000000000002363445e <|
  consChunk 288 0x800000000000000008a355aa80000000000000000d9801ec800000000000000012e3a732 <|
  consChunk 288 0x800000000000000000484169800000000000000005df0091800000000000000003055682 <|
  consChunk 288 0x80000000000000000238935b8000000000000000004d420d8000000000000000049801f6 <|
  consChunk 288 0x80000000000000000254213580000000000000000063854e800000000000000001ace0b0 <|
  consChunk 288 0x80000000000000000048a9b68000000000000000016f858c800000000000000000328864 <|
  consChunk 288 0x80000000000000073a9ce4338000000000000000002660b4800000000000000000d521d3 <|
  0x800000000000000289dc857c8000000000000d76d0da977e800000000000000016486206

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1251` pass. -/
theorem node1251_first : firstCheck 1251 node1251 = true := by
  cega

/-- The fields `13` to `24` of the node `1251` pass. -/
theorem node1251_second : fieldsCheck 13 12 1251 node1251 = true := by
  cega

/-- The stored value of the node `1252`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1252 : ℕ :=
  consChunk 288 0x800000000000000c7cb3152f8000000000000044a82f814f7fffffffffffffc2d96efc76 <|
  consChunk 288 0x800000000000000a2a73e1217ffffffffffffff21e5f610a7fffffffffffffecdc6281b4 <|
  consChunk 288 0x7ffffffffffffffa1f764bfd80000000000000057e716c867ffffffffffffff805a872e7 <|
  consChunk 288 0x8000000000000002ccd989207ffffffffffffffd04cecdb980000000000000059eee7d9d <|
  consChunk 288 0x7ffffffffffffffdb770f6bb7ffffffffffffffdd36b43268000000000000002c5803898 <|
  consChunk 288 0x7fffffffffffffff52328faf80000000000000028fd092107ffffffffffffffffe61f939 <|
  consChunk 288 0x7fffffffffffffffacb797798000000000000001889f50f27ffffffffffffffeacb4dead <|
  consChunk 288 0x7ffffffffffffffedc8784e57fffffffffffffffa7c48c407ffffffffffffffe5fe8e0fa <|
  consChunk 288 0x80000000000000007cba9b0b8000000000000000744e73e67ffffffffffffffff4cc4747 <|
  consChunk 288 0x80000000000000003d94a2a580000000000000004f9351aa80000000000000006ea66759 <|
  consChunk 288 0x80000000000000000417c7c980000000000000002305f8df800000000000000030f4866c <|
  consChunk 288 0x80000000000000000b5cea7480000000000000001263f139800000000000000019e9acf4 <|
  consChunk 288 0x8000000000000000006bf525800000000000000007b51b2d80000000000000000406fa1e <|
  consChunk 288 0x8000000000000000032133148000000000000000004ed12380000000000000000601952f <|
  consChunk 288 0x80000000000000000300f4ec80000000000000000095757f80000000000000000219c18d <|
  consChunk 288 0x80000000000000000045ae608000000000000000021129d58000000000000000002dff75 <|
  consChunk 288 0x80000000000000071a93e72b800000000000000000262f1880000000000000000133f1cd <|
  0x800000000000000287dcd14b8000000000000d572b635ce980000000000000001613ef52

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1252` pass. -/
theorem node1252_first : firstCheck 1252 node1252 = true := by
  cega

/-- The fields `13` to `24` of the node `1252` pass. -/
theorem node1252_second : fieldsCheck 13 12 1252 node1252 = true := by
  cega

/-- The stored value of the node `1253`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1253 : ℕ :=
  consChunk 288 0x800000000000000c432e599d80000000000000437626b1bb7fffffffffffffc3ea200891 <|
  consChunk 288 0x8000000000000009fbb1064c7ffffffffffffff25db030677fffffffffffffed3318180c <|
  consChunk 288 0x7ffffffffffffffa3af477ba80000000000000056592f4867ffffffffffffff82a8ce6f3 <|
  consChunk 288 0x8000000000000002bfcc57857ffffffffffffffd130fe67e800000000000000584be1d3e <|
  consChunk 288 0x7ffffffffffffffdc251a54b7ffffffffffffffddd0002418000000000000002b85399d0 <|
  consChunk 288 0x7fffffffffffffff55c989568000000000000002840ce1027ffffffffffffffffec4420f <|
  consChunk 288 0x7fffffffffffffffadd7676d8000000000000001814e9a177ffffffffffffffeb2894302 <|
  consChunk 288 0x7ffffffffffffffee1b2a5d77fffffffffffffffa8fa560f7ffffffffffffffe6764dde6 <|
  consChunk 288 0x80000000000000009a71320e80000000000000008d85812d7ffffffffffffffff5407c48 <|
  consChunk 288 0x8000000000000000527b1d458000000000000000679f635f80000000000000008b3bc0ee <|
  consChunk 288 0x80000000000000000608ea4680000000000000003246f0958000000000000000443e1289 <|
  consChunk 288 0x80000000000000001291fa9480000000000000001d229180800000000000000027c0e684 <|
  consChunk 288 0x80000000000000000067e85b80000000000000000ce7309b800000000000000006cf9dae <|
  consChunk 288 0x8000000000000000042daf42800000000000000001275c08800000000000000009d7454b <|
  consChunk 288 0x800000000000000004cacb3c8000000000000000008e4c8e80000000000000000453821f <|
  consChunk 288 0x800000000000000000f12910800000000000000002826780800000000000000000d779a9 <|
  consChunk 288 0x8000000000000006fb271c7d8000000000000000009d2b6f80000000000000000143b30b <|
  0x800000000000000283c0231f8000000000000d37d860276c800000000000000015e015a5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1253` pass. -/
theorem node1253_first : firstCheck 1253 node1253 = true := by
  cega

/-- The fields `13` to `24` of the node `1253` pass. -/
theorem node1253_second : fieldsCheck 13 12 1253 node1253 = true := by
  cega

/-- The stored value of the node `1254`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1254 : ℕ :=
  consChunk 288 0x800000000000000c0b7ef88380000000000000424aa9ee417fffffffffffffc4f4eba0f7 <|
  consChunk 288 0x8000000000000009ce66ee667ffffffffffffff29b2f02447fffffffffffffed87803475 <|
  consChunk 288 0x7ffffffffffffffa556ee0c080000000000000054d5b9f607ffffffffffffff84e39dbba <|
  consChunk 288 0x8000000000000002b3373aab7ffffffffffffffd20b15bb380000000000000056b79cfb1 <|
  consChunk 288 0x7ffffffffffffffdccbbce057ffffffffffffffde6698d9e8000000000000002abb1d45a <|
  consChunk 288 0x7fffffffffffffff591e39ba800000000000000278a617bc7fffffffffffffffff05ce94 <|
  consChunk 288 0x7fffffffffffffffaf0cbae080000000000000017a4dcc0f7ffffffffffffffeb8446ba3 <|
  consChunk 288 0x7ffffffffffffffee6b9f5597fffffffffffffffaa4518677ffffffffffffffe6ea45e6a <|
  consChunk 288 0x8000000000000000979059778000000000000000874e75887ffffffffffffffff59c4ef9 <|
  consChunk 288 0x800000000000000059481dfc80000000000000006c6e982280000000000000008b5455c0 <|
  consChunk 288 0x800000000000000007301f7680000000000000003aeea56980000000000000004d4c14a2 <|
  consChunk 288 0x80000000000000001849b0a1800000000000000024fc3e4d800000000000000030f93350 <|
  consChunk 288 0x8000000000000000003f685a8000000000000000112dd54080000000000000000914dd73 <|
  consChunk 288 0x800000000000000004813e36800000000000000002248e6c80000000000000000ceaab10 <|
  consChunk 288 0x80000000000000000635508880000000000000000053e57a800000000000000006852180 <|
  consChunk 288 0x800000000000000001bd8a87800000000000000002663b8a800000000000000001a36525 <|
  consChunk 288 0x8000000000000006dc53358f80000000000000000128e269800000000000000000f6a7d3 <|
  0x8000000000000002ddd41f628000000000000d18d2af7bd2800000000000000015acd272

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1254` pass. -/
theorem node1254_first : firstCheck 1254 node1254 = true := by
  cega

/-- The fields `13` to `24` of the node `1254` pass. -/
theorem node1254_second : fieldsCheck 13 12 1254 node1254 = true := by
  cega

/-- The stored value of the node `1255`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1255 : ℕ :=
  consChunk 288 0x800000000000000bd5edbd97800000000000004125eb71d57fffffffffffffc5f9a2ff7e <|
  consChunk 288 0x8000000000000009a2cebfd67ffffffffffffff2d6a01ea77fffffffffffffedd95c6b57 <|
  consChunk 288 0x7ffffffffffffffa6eb51d70800000000000000535dcac567ffffffffffffff8707b6169 <|
  consChunk 288 0x8000000000000002a72f78847ffffffffffffffd2d9010ce8000000000000005534d131b <|
  consChunk 288 0x7ffffffffffffffdd695e3b67ffffffffffffffdefaa148280000000000000029fb98b54 <|
  consChunk 288 0x7fffffffffffffff5c1cb10e80000000000000026da9f9e47fffffffffffffffff1aad88 <|
  consChunk 288 0x7fffffffffffffffb0625fcf800000000000000173ae86407ffffffffffffffebde8035a <|
  consChunk 288 0x7ffffffffffffffeeb9956d17fffffffffffffffabafb2e97ffffffffffffffe759de66c <|
  consChunk 288 0x8000000000000000764b3e8a800000000000000066b1e6d27ffffffffffffffff5d6eb50 <|
  consChunk 288 0x80000000000000004c67387a800000000000000059fb3cf780000000000000006ecb1907 <|
  consChunk 288 0x8000000000000000069960b3800000000000000035e8e90a800000000000000044ac058e <|
  consChunk 288 0x800000000000000017d2213180000000000000002381595980000000000000002df98a9c <|
  consChunk 288 0x800000000000000000136ddd800000000000000011085a6a800000000000000008fa1436 <|
  consChunk 288 0x800000000000000003d7120a80000000000000000276bb4880000000000000000cb4555f <|
  consChunk 288 0x8000000000000000061692dc80000000000000000015e17a800000000000000006e23586 <|
  consChunk 288 0x800000000000000002033db3800000000000000001d34d3f800000000000000001ea5fbe <|
  consChunk 288 0x8000000000000006be14f79b8000000000000000015674688000000000000000008b52ef <|
  0x8000000000000002fd4b04b28000000000000cfa2b7eeccc8000000000000000157a2398

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1255` pass. -/
theorem node1255_first : firstCheck 1255 node1255 = true := by
  cega

/-- The fields `13` to `24` of the node `1255` pass. -/
theorem node1255_second : fieldsCheck 13 12 1255 node1255 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
