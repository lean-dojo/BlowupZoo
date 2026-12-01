/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0227
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1912` to `1919` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1912` to `1919`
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

* `node1912` to `node1919`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1912_first`, `_second` to `node1919_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1912`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1912 : ℕ :=
  consChunk 288 0x80000000000000000000b51b80000000000000000002877b7ffffffffffffffffffdba36 <|
  consChunk 288 0x800000000000000000009b347fffffffffffffffffff435b7fffffffffffffffffff1946 <|
  consChunk 288 0x7fffffffffffffffffff9c8d800000000000000000003e317fffffffffffffffffff7874 <|
  consChunk 288 0x8000000000000000000030837fffffffffffffffffffbaec8000000000000000000060a0 <|
  consChunk 288 0x7fffffffffffffffffffcd297ffffffffffffffffffff00e800000000000000000003c96 <|
  consChunk 288 0x7fffffffffffffffffffe37f8000000000000000000024fc7ffffffffffffffffffff207 <|
  consChunk 288 0x80000000000000000000097e8000000000000000000024377ffffffffffffffffffff671 <|
  consChunk 288 0x7ffffffffffffffffffff167800000000000000000000b777fffffffffffffffffffe8e2 <|
  consChunk 288 0x80000000000000000de2ffa080000000000000000fa835887ffffffffffffffffffff6ad <|
  consChunk 288 0x800000000000000007e1b7c1800000000000000009658c4280000000000000000caeb036 <|
  consChunk 288 0x8000000000000000007993b680000000000000000540bd4c80000000000000000687c49a <|
  consChunk 288 0x800000000000000001ce67118000000000000000029ea8b980000000000000000349f734 <|
  consChunk 288 0x8000000000000000000a63388000000000000000014022e38000000000000000009962e3 <|
  consChunk 288 0x8000000000000000006264f980000000000000000016e280800000000000000000effc7c <|
  consChunk 288 0x8000000000000000007fcf028000000000000000000e27ef8000000000000000005f9022 <|
  consChunk 288 0x8000000000000000001980db8000000000000000003a2c978000000000000000000f5c37 <|
  consChunk 288 0x800000000000000000003b26800000000000000000098958800000000000000000202b32 <|
  0x80000000000001c4edd51728800000000000000387b580de80000000000000011e625c82

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1912` pass. -/
theorem node1912_first : firstCheck 1912 node1912 = true := by
  cega

/-- The fields `13` to `24` of the node `1912` pass. -/
theorem node1912_second : fieldsCheck 13 12 1912 node1912 = true := by
  cega

/-- The stored value of the node `1913`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1913 : ℕ :=
  consChunk 288 0x8000000000000000000134eb80000000000000000002ed3b7ffffffffffffffffffd59cc <|
  consChunk 288 0x80000000000000000000ffe67ffffffffffffffffffeda957ffffffffffffffffffeaa32 <|
  consChunk 288 0x7fffffffffffffffffff4723800000000000000000005ccc7fffffffffffffffffff1ed8 <|
  consChunk 288 0x8000000000000000000056787fffffffffffffffffff7dca80000000000000000000aba6 <|
  consChunk 288 0x7fffffffffffffffffffa0927ffffffffffffffffffff3308000000000000000000070dc <|
  consChunk 288 0x7fffffffffffffffffffc132800000000000000000003cd97fffffffffffffffffffdd0f <|
  consChunk 288 0x800000000000000000001c2b8000000000000000000042b97ffffffffffffffffffff8c8 <|
  consChunk 288 0x7fffffffffffffffffffe9d3800000000000000000001e377fffffffffffffffffffd8ae <|
  consChunk 288 0x80000000000000004849582580000000000000004454001e7fffffffffffffffffffe765 <|
  consChunk 288 0x8000000000000000282eaedf80000000000000003194ffc5800000000000000042175669 <|
  consChunk 288 0x800000000000000002e77801800000000000000019270b8d80000000000000002189b5f8 <|
  consChunk 288 0x8000000000000000096a3db380000000000000000ec40ac4800000000000000013ae1f15 <|
  consChunk 288 0x8000000000000000002bf6fb800000000000000006a5d8b2800000000000000003806e01 <|
  consChunk 288 0x800000000000000002047c6c800000000000000000a72b63800000000000000004f88b01 <|
  consChunk 288 0x8000000000000000026bf6c58000000000000000003c18a18000000000000000024aaad2 <|
  consChunk 288 0x80000000000000000089d53280000000000000000129adf5800000000000000000798c70 <|
  consChunk 288 0x80000000000000000000377e800000000000000000547b858000000000000000008f2bef <|
  0x80000000000001c2ea0b198580000000000000037d512ba4800000000000000118d8b633

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1913` pass. -/
theorem node1913_first : firstCheck 1913 node1913 = true := by
  cega

/-- The fields `13` to `24` of the node `1913` pass. -/
theorem node1913_second : fieldsCheck 13 12 1913 node1913 = true := by
  cega

/-- The stored value of the node `1914`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1914 : ℕ :=
  consChunk 288 0x800000000000000000018053800000000000000000031f2b7ffffffffffffffffffd2a0e <|
  consChunk 288 0x800000000000000000013b2a7ffffffffffffffffffe9d7a7ffffffffffffffffffe6a0c <|
  consChunk 288 0x7fffffffffffffffffff144e800000000000000000006e7c7ffffffffffffffffffee9fa <|
  consChunk 288 0x800000000000000000006cf67fffffffffffffffffff594880000000000000000000d832 <|
  consChunk 288 0x7fffffffffffffffffff85f37ffffffffffffffffffff578800000000000000000009011 <|
  consChunk 288 0x7fffffffffffffffffffac83800000000000000000004adf7fffffffffffffffffffd05f <|
  consChunk 288 0x8000000000000000000027898000000000000000000054ee7ffffffffffffffffffffa6f <|
  consChunk 288 0x7fffffffffffffffffffe56c80000000000000000000299c7fffffffffffffffffffcf1e <|
  consChunk 288 0x80000000000000008913d0f880000000000000007d5f2bce7fffffffffffffffffffde1d <|
  consChunk 288 0x80000000000000004d5b666a80000000000000005f3b289080000000000000007dcb176a <|
  consChunk 288 0x800000000000000005d0f54e800000000000000030c0fdc4800000000000000041210eae <|
  consChunk 288 0x800000000000000012d2852780000000000000001da73a8b8000000000000000278ae6cb <|
  consChunk 288 0x8000000000000000004abb9580000000000000000d62757b800000000000000007211f5a <|
  consChunk 288 0x800000000000000003e60717800000000000000001733dd5800000000000000009f76fc4 <|
  consChunk 288 0x800000000000000004ca10d880000000000000000065acb2800000000000000004ce041b <|
  consChunk 288 0x80000000000000000128f376800000000000000002311ec480000000000000000112f7e8 <|
  consChunk 288 0x800000000000000000003406800000000000000000bf69be800000000000000000fdaeca <|
  0x80000000000001ee8e3ffc1a80000000000000035b66fdbf80000000000000011ae79e0b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1914` pass. -/
theorem node1914_first : firstCheck 1914 node1914 = true := by
  cega

/-- The fields `13` to `24` of the node `1914` pass. -/
theorem node1914_second : fieldsCheck 13 12 1914 node1914 = true := by
  cega

/-- The stored value of the node `1915`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1915 : ℕ :=
  consChunk 288 0x800000000000000000018926800000000000000000030eb37ffffffffffffffffffd3886 <|
  consChunk 288 0x8000000000000000000141c27ffffffffffffffffffe97e97ffffffffffffffffffe65a8 <|
  consChunk 288 0x7fffffffffffffffffff0d67800000000000000000006fb87ffffffffffffffffffee3d4 <|
  consChunk 288 0x800000000000000000006fd57fffffffffffffffffff540e80000000000000000000ddff <|
  consChunk 288 0x7fffffffffffffffffff822a7ffffffffffffffffffff6ae80000000000000000000947f <|
  consChunk 288 0x7fffffffffffffffffffa920800000000000000000004c667fffffffffffffffffffce2e <|
  consChunk 288 0x8000000000000000000029a480000000000000000000577f7ffffffffffffffffffffb37 <|
  consChunk 288 0x7fffffffffffffffffffe511800000000000000000002bad7fffffffffffffffffffcdfe <|
  consChunk 288 0x80000000000000009b0b9d7880000000000000008bf1b2597fffffffffffffffffffdc75 <|
  consChunk 288 0x800000000000000058d9b91a80000000000000006cd5e10f80000000000000008ebdf54d <|
  consChunk 288 0x800000000000000006d13555800000000000000038a51bfb80000000000000004b550f16 <|
  consChunk 288 0x800000000000000016496888800000000000000023092b5680000000000000002e8b74f9 <|
  consChunk 288 0x8000000000000000004d67ec80000000000000000fea8c7b8000000000000000087f5f02 <|
  consChunk 288 0x8000000000000000047b41b8800000000000000001d2d54e80000000000000000bd040e2 <|
  consChunk 288 0x800000000000000005a73e1180000000000000000068bf95800000000000000005d7d389 <|
  consChunk 288 0x80000000000000000173806c800000000000000002781bfe8000000000000000015d0f06 <|
  consChunk 288 0x8000000000000000000030bc800000000000000000f22f2a800000000000000001110565 <|
  0x800000000000020c0813839c800000000000000346bf1d47800000000000000118d29726

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1915` pass. -/
theorem node1915_first : firstCheck 1915 node1915 = true := by
  cega

/-- The fields `13` to `24` of the node `1915` pass. -/
theorem node1915_second : fieldsCheck 13 12 1915 node1915 = true := by
  cega

/-- The stored value of the node `1916`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1916 : ℕ :=
  consChunk 288 0x80000000000000000001507480000000000000000002bccb7ffffffffffffffffffd8433 <|
  consChunk 288 0x8000000000000000000114837ffffffffffffffffffec9027ffffffffffffffffffe9c18 <|
  consChunk 288 0x7fffffffffffffffffff31b88000000000000000000060bd7fffffffffffffffffff0bac <|
  consChunk 288 0x800000000000000000005f677fffffffffffffffffff6d9e80000000000000000000bda8 <|
  consChunk 288 0x7fffffffffffffffffff94d97ffffffffffffffffffff6d5800000000000000000007e8f <|
  consChunk 288 0x7fffffffffffffffffffb6c380000000000000000000419f7fffffffffffffffffffd650 <|
  consChunk 288 0x8000000000000000000022a1800000000000000000004aac7ffffffffffffffffffffb24 <|
  consChunk 288 0x7fffffffffffffffffffe8b18000000000000000000024917fffffffffffffffffffd52d <|
  consChunk 288 0x80000000000000006f6217238000000000000000641229687fffffffffffffffffffe250 <|
  consChunk 288 0x80000000000000004120cf7180000000000000004f27cdf2800000000000000066f3a730 <|
  consChunk 288 0x80000000000000000515bf5d80000000000000002a3dc09e800000000000000037ad0b2e <|
  consChunk 288 0x800000000000000010ec600e80000000000000001a736e84800000000000000022e8d5f7 <|
  consChunk 288 0x80000000000000000031c84380000000000000000c22902e80000000000000000678ed86 <|
  consChunk 288 0x80000000000000000348a57b8000000000000000017694d4800000000000000008f98874 <|
  consChunk 288 0x8000000000000000044ab7b980000000000000000042cb938000000000000000048b6620 <|
  consChunk 288 0x8000000000000000012b17b7800000000000000001c419838000000000000000011a51b9 <|
  consChunk 288 0x800000000000000000002d9f800000000000000000c2d670800000000000000000b92fb5 <|
  0x80000000000001fa6347ddf080000000000000031e61e81780000000000000011db80d8c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1916` pass. -/
theorem node1916_first : firstCheck 1916 node1916 = true := by
  cega

/-- The fields `13` to `24` of the node `1916` pass. -/
theorem node1916_second : fieldsCheck 13 12 1916 node1916 = true := by
  cega

/-- The stored value of the node `1917`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1917 : ℕ :=
  consChunk 288 0x80000000000000000000e55d8000000000000000000238bd7ffffffffffffffffffdfeb2 <|
  consChunk 288 0x80000000000000000000bf607fffffffffffffffffff242b7ffffffffffffffffffeffcb <|
  consChunk 288 0x7fffffffffffffffffff774d80000000000000000000454a7fffffffffffffffffff56eb <|
  consChunk 288 0x8000000000000000000040217fffffffffffffffffff9ee3800000000000000000007ff3 <|
  consChunk 288 0x7fffffffffffffffffffb8d67ffffffffffffffffffff627800000000000000000005450 <|
  consChunk 288 0x7fffffffffffffffffffd183800000000000000000002d617fffffffffffffffffffe663 <|
  consChunk 288 0x8000000000000000000014998000000000000000000031fd7ffffffffffffffffffffa65 <|
  consChunk 288 0x7fffffffffffffffffffef608000000000000000000016637fffffffffffffffffffe2c2 <|
  consChunk 288 0x800000000000000029dfe9d18000000000000000267a7d0e7fffffffffffffffffffedf3 <|
  consChunk 288 0x800000000000000019894c8280000000000000001e79d7d480000000000000002702dce2 <|
  consChunk 288 0x8000000000000000020b8d0380000000000000001138d3ca8000000000000000162ca8f2 <|
  consChunk 288 0x80000000000000000715ad6280000000000000000ae5f8ed80000000000000000e2b9994 <|
  consChunk 288 0x8000000000000000000e8d118000000000000000051c150c800000000000000002b4a15c <|
  consChunk 288 0x80000000000000000148ae8d800000000000000000a97b5a800000000000000003c16ca6 <|
  consChunk 288 0x800000000000000001ce6c5c80000000000000000012fb34800000000000000001f7225f <|
  consChunk 288 0x80000000000000000089dbaa800000000000000000a892058000000000000000008107ef <|
  consChunk 288 0x800000000000000000002aae800000000000000000582ab88000000000000000003e0882 <|
  0x80000000000001ae57195a6c8000000000000002a39e4a00800000000000000146e25f7f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1917` pass. -/
theorem node1917_first : firstCheck 1917 node1917 = true := by
  cega

/-- The fields `13` to `24` of the node `1917` pass. -/
theorem node1917_second : fieldsCheck 13 12 1917 node1917 = true := by
  cega

/-- The stored value of the node `1918`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1918 : ℕ :=
  consChunk 288 0x8000000000000000000060dc800000000000000000019be87ffffffffffffffffffe903e <|
  consChunk 288 0x80000000000000000000561c7fffffffffffffffffff94837fffffffffffffffffff7a46 <|
  consChunk 288 0x7fffffffffffffffffffcdae80000000000000000000238f7fffffffffffffffffffb40c <|
  consChunk 288 0x8000000000000000000019617fffffffffffffffffffdc25800000000000000000003363 <|
  consChunk 288 0x7fffffffffffffffffffe5937ffffffffffffffffffff508800000000000000000001fc9 <|
  consChunk 288 0x7ffffffffffffffffffff2e880000000000000000000145e7ffffffffffffffffffffa7b <|
  consChunk 288 0x80000000000000000000030280000000000000000000134e7ffffffffffffffffffff94d <|
  consChunk 288 0x7ffffffffffffffffffff79980000000000000000000049f7ffffffffffffffffffff391 <|
  consChunk 288 0x8000000000000000037586ba800000000000000005a4deb77ffffffffffffffffffffc87 <|
  consChunk 288 0x80000000000000000267992e800000000000000002a299ae800000000000000003473e07 <|
  consChunk 288 0x8000000000000000003253ca800000000000000001f22f5c8000000000000000022bae71 <|
  consChunk 288 0x800000000000000000c984ab80000000000000000116270680000000000000000153428e <|
  consChunk 288 0x80000000000000000000a21780000000000000000090c94d80000000000000000046c153 <|
  consChunk 288 0x8000000000000000001def7480000000000000000013386180000000000000000069109d <|
  consChunk 288 0x80000000000000000037b9a880000000000000000000886c800000000000000000364c28 <|
  consChunk 288 0x80000000000000000012cf8b8000000000000000000db9768000000000000000000e9b51 <|
  consChunk 288 0x8000000000000000000027e580000000000000000009bfbb8000000000000000000438ad <|
  0x800000000000018d5acda409800000000000000293c0b60a800000000000000143fa37ed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1918` pass. -/
theorem node1918_first : firstCheck 1918 node1918 = true := by
  cega

/-- The fields `13` to `24` of the node `1918` pass. -/
theorem node1918_second : fieldsCheck 13 12 1918 node1918 = true := by
  cega

/-- The stored value of the node `1919`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1919 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffdfc98000000000000000000103a47fffffffffffffffffff1d66 <|
  consChunk 288 0x7fffffffffffffffffffef8d8000000000000000000001f07ffffffffffffffffffff18f <|
  consChunk 288 0x8000000000000000000021d78000000000000000000002b3800000000000000000000ecf <|
  consChunk 288 0x7ffffffffffffffffffff3a58000000000000000000017db7fffffffffffffffffffe8c4 <|
  consChunk 288 0x8000000000000000000011317ffffffffffffffffffff3e77fffffffffffffffffffec92 <|
  consChunk 288 0x8000000000000000000013797ffffffffffffffffffffc01800000000000000000000e0e <|
  consChunk 288 0x7ffffffffffffffffffff1dd7ffffffffffffffffffff5647ffffffffffffffffffff837 <|
  consChunk 288 0x7fffffffffffffffffffff9d7ffffffffffffffffffff34d8000000000000000000003f3 <|
  consChunk 288 0x80000000000000001b69f4ac80000000000000001c486f11800000000000000000000ac0 <|
  consChunk 288 0x80000000000000000e7b666080000000000000001246060f800000000000000018d4ea37 <|
  consChunk 288 0x8000000000000000010ddeb3800000000000000008bcba1480000000000000000bdef92f <|
  consChunk 288 0x80000000000000000320645d800000000000000004fc820a800000000000000006daa62f <|
  consChunk 288 0x80000000000000000013676b8000000000000000022e756780000000000000000128f3b0 <|
  consChunk 288 0x800000000000000000bb06a98000000000000000002e40e1800000000000000001a5dd02 <|
  consChunk 288 0x800000000000000000ceb4248000000000000000001a7e5a800000000000000000b5b598 <|
  consChunk 288 0x8000000000000000002642a0800000000000000000719352800000000000000000206a94 <|
  consChunk 288 0x80000000000000000000254580000000000000000017d48b8000000000000000003a8700 <|
  0x80000000000001920a5b8f848000000000000002a06544438000000000000001338e397b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1919` pass. -/
theorem node1919_first : firstCheck 1919 node1919 = true := by
  cega

/-- The fields `13` to `24` of the node `1919` pass. -/
theorem node1919_second : fieldsCheck 13 12 1919 node1919 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
