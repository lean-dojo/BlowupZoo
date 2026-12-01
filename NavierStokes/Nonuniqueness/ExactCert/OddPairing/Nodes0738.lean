/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0726
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5904` to `5911` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5904` to `5911`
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

* `node5904` to `node5911`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5904_first`, `_second` to `node5911_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5904`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5904 : ℕ :=
  consChunk 288 0x80000000000000000004d6498000000000000000000895417fffffffffffffffffe2fa1f <|
  consChunk 288 0x80000000000000000003494f7ffffffffffffffffffbc4097ffffffffffffffffffb986a <|
  consChunk 288 0x7ffffffffffffffffffda82680000000000000000001ab047ffffffffffffffffffd1015 <|
  consChunk 288 0x8000000000000000000127067ffffffffffffffffffe633d800000000000000000025234 <|
  consChunk 288 0x7ffffffffffffffffffeca987fffffffffffffffffffc654800000000000000000017699 <|
  consChunk 288 0x7fffffffffffffffffff372f80000000000000000000d4587fffffffffffffffffff9680 <|
  consChunk 288 0x800000000000000000004f7480000000000000000000d9107fffffffffffffffffffe2d5 <|
  consChunk 288 0x7fffffffffffffffffffb44f800000000000000000005b137fffffffffffffffffff75fd <|
  consChunk 288 0x8000000000000fa01747739e800000000002e70117e20f487fffffffffffffffffffb0a1 <|
  consChunk 288 0x800000000000001eed257d94800000000000004a72c8919580000000000000ecdf11c679 <|
  consChunk 288 0x8000000000000041ee78ef6880000000000000005e966fb180000000000000098cbe181f <|
  consChunk 288 0x80000000000000014db6e82380000000000000020f24f14680000000000000063f85b4f1 <|
  consChunk 288 0x800000000000000000e3bc7b80000000000000003593fc35800000000000000028d3cd5e <|
  consChunk 288 0x80000000000000000e5a015980000000000000000e9aa57b800000000000000022775650 <|
  consChunk 288 0x800000000000000005dbcdf0800000000000000028d246498000000000000000075013bb <|
  consChunk 288 0x80000000000000000c2582958000000000000000072a61078000000000000000352a47e0 <|
  consChunk 288 0x80000000000000000000e6108000000000000000081c677e80000000000000000ea68b7f <|
  0x80000000000031e8504e31f780000000000004e155e9da53800000000000000001945f5f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5904` pass. -/
theorem node5904_first : firstCheck 5904 node5904 = true := by
  cega

/-- The fields `13` to `24` of the node `5904` pass. -/
theorem node5904_second : fieldsCheck 13 12 5904 node5904 = true := by
  cega

/-- The stored value of the node `5905`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5905 : ℕ :=
  consChunk 288 0x8000000000000000000485f5800000000000000000080d5c7fffffffffffffffffe451bd <|
  consChunk 288 0x800000000000000000030fa07ffffffffffffffffffc09cc7ffffffffffffffffffbe33b <|
  consChunk 288 0x7ffffffffffffffffffdd3b08000000000000000000191997ffffffffffffffffffd42e3 <|
  consChunk 288 0x8000000000000000000112647ffffffffffffffffffe80ff80000000000000000002295e <|
  consChunk 288 0x7ffffffffffffffffffee0ab7fffffffffffffffffffc8f6800000000000000000015c49 <|
  consChunk 288 0x7fffffffffffffffffff464580000000000000000000c60c7fffffffffffffffffff9efb <|
  consChunk 288 0x8000000000000000000048a880000000000000000000c9d27fffffffffffffffffffe417 <|
  consChunk 288 0x7fffffffffffffffffffb94a8000000000000000000053df7fffffffffffffffffff7f62 <|
  consChunk 288 0x8000000000000f5bf6509ef8800000000002da68479280077fffffffffffffffffffb6d8 <|
  consChunk 288 0x800000000000001e5f1ffce380000000000000491a4281e980000000000000e8d32f5749 <|
  consChunk 288 0x8000000000000040d149bf538000000000000000562e9ae6800000000000000957ecfa90 <|
  consChunk 288 0x8000000000000001456e631d8000000000000002034520a580000000000000061de89e94 <|
  consChunk 288 0x800000000000000000cce854800000000000000033490b4b8000000000000000276c7805 <|
  consChunk 288 0x80000000000000000d8e142480000000000000000e3f3661800000000000000020a38a57 <|
  consChunk 288 0x80000000000000000533543f80000000000000002806fc9c800000000000000006c34d1b <|
  consChunk 288 0x80000000000000000be57699800000000000000006adc9eb8000000000000000342d1c3d <|
  consChunk 288 0x80000000000000000000daa1800000000000000007f11b7e80000000000000000e2f166e <|
  0x80000000000031afc222af2580000000000004d63b2fbc878000000000000000018de7cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5905` pass. -/
theorem node5905_first : firstCheck 5905 node5905 = true := by
  cega

/-- The fields `13` to `24` of the node `5905` pass. -/
theorem node5905_second : fieldsCheck 13 12 5905 node5905 = true := by
  cega

/-- The stored value of the node `5906`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5906 : ℕ :=
  consChunk 288 0x80000000000000000003b8378000000000000000000707e67fffffffffffffffffe6165a <|
  consChunk 288 0x8000000000000000000272717ffffffffffffffffffcb84a7ffffffffffffffffffc9ef2 <|
  consChunk 288 0x7ffffffffffffffffffe52388000000000000000000159427ffffffffffffffffffdcdf8 <|
  consChunk 288 0x80000000000000000000d8bd7ffffffffffffffffffed9e680000000000000000001b757 <|
  consChunk 288 0x7fffffffffffffffffff21e77fffffffffffffffffffc984800000000000000000010f58 <|
  consChunk 288 0x7fffffffffffffffffff761080000000000000000000a0297fffffffffffffffffffbb4a <|
  consChunk 288 0x800000000000000000003055800000000000000000009d047fffffffffffffffffffe3af <|
  consChunk 288 0x7fffffffffffffffffffc5e8800000000000000000003b077fffffffffffffffffff98b9 <|
  consChunk 288 0x8000000000000f17bd1e6b1b800000000002cded39c8d2137fffffffffffffffffffcb7d <|
  consChunk 288 0x800000000000001dc2db8ff5800000000000004797083e1580000000000000e4c8c9280e <|
  consChunk 288 0x800000000000003fb8fedc8b80000000000000003d25cbe08000000000000009095ad66a <|
  consChunk 288 0x8000000000000001359aafb58000000000000001eeca0b208000000000000005ebaa4038 <|
  consChunk 288 0x800000000000000000a6511580000000000000002c8ff01a800000000000000023b2a910 <|
  consChunk 288 0x80000000000000000b95b3e280000000000000000d3605d980000000000000001b1b923b <|
  consChunk 288 0x800000000000000002e5e7c680000000000000002729a55d8000000000000000046e3953 <|
  consChunk 288 0x80000000000000000b3c6b0c80000000000000000591d4118000000000000000329a029d <|
  consChunk 288 0x80000000000000000000cfad8000000000000000077e759780000000000000000d6e7514 <|
  0x8000000000003176ee5e5fc780000000000004cb2090fb0e800000000000000001877e7a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5906` pass. -/
theorem node5906_first : firstCheck 5906 node5906 = true := by
  cega

/-- The fields `13` to `24` of the node `5906` pass. -/
theorem node5906_second : fieldsCheck 13 12 5906 node5906 = true := by
  cega

/-- The stored value of the node `5907`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5907 : ℕ :=
  consChunk 288 0x8000000000000000000299e380000000000000000005b2687fffffffffffffffffe81db6 <|
  consChunk 288 0x8000000000000000000195387ffffffffffffffffffdaa127ffffffffffffffffffda33a <|
  consChunk 288 0x7fffffffffffffffffff0630800000000000000000010d167ffffffffffffffffffe91e3 <|
  consChunk 288 0x80000000000000000000874b7fffffffffffffffffff58eb80000000000000000001162b <|
  consChunk 288 0x7fffffffffffffffffff7ef47fffffffffffffffffffc8ad80000000000000000000a1c2 <|
  consChunk 288 0x7fffffffffffffffffffbaf3800000000000000000006b1a7fffffffffffffffffffe45e <|
  consChunk 288 0x800000000000000000000cb4800000000000000000005d277fffffffffffffffffffe22d <|
  consChunk 288 0x7fffffffffffffffffffd76e8000000000000000000016ce7fffffffffffffffffffbc53 <|
  consChunk 288 0x8000000000000ed3bc73e171800000000002c18bf2db754c7fffffffffffffffffffe973 <|
  consChunk 288 0x800000000000001d33fd8abf800000000000004614605d7580000000000000e0e6c020ab <|
  consChunk 288 0x800000000000003ea627f5f0800000000000000026f7f8f58000000000000008bcb62bf0 <|
  consChunk 288 0x800000000000000126132eb68000000000000001dd0f835e8000000000000005b9ea9373 <|
  consChunk 288 0x8000000000000000008db2ec800000000000000026a4f59c800000000000000020724ebb <|
  consChunk 288 0x800000000000000009fb436280000000000000000c1c4046800000000000000015ec1d3b <|
  consChunk 288 0x800000000000000000d6e3ca8000000000000000266220928000000000000000023d7dc1 <|
  consChunk 288 0x80000000000000000a9ab982800000000000000004b5838d800000000000000030eb83aa <|
  consChunk 288 0x80000000000000000000c5308000000000000000071032c880000000000000000ccc388d <|
  0x800000000000313eb71b4dc380000000000004c030bbeb9c80000000000000000181160b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5907` pass. -/
theorem node5907_first : firstCheck 5907 node5907 = true := by
  cega

/-- The fields `13` to `24` of the node `5907` pass. -/
theorem node5907_second : fieldsCheck 13 12 5907 node5907 = true := by
  cega

/-- The stored value of the node `5908`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5908 : ℕ :=
  consChunk 288 0x800000000000000000016710800000000000000000044a057fffffffffffffffffea2ef0 <|
  consChunk 288 0x80000000000000000000a7857ffffffffffffffffffeacef7ffffffffffffffffffeb9f9 <|
  consChunk 288 0x7fffffffffffffffffffc7fc80000000000000000000bbfc7fffffffffffffffffff6478 <|
  consChunk 288 0x800000000000000000002fc27fffffffffffffffffffe1dd8000000000000000000068cb <|
  consChunk 288 0x7fffffffffffffffffffe33e7fffffffffffffffffffc75d800000000000000000002baa <|
  consChunk 288 0x80000000000000000000056080000000000000000000322a8000000000000000000010c8 <|
  consChunk 288 0x7fffffffffffffffffffe6198000000000000000000018507fffffffffffffffffffe053 <|
  consChunk 288 0x7fffffffffffffffffffea347fffffffffffffffffffef957fffffffffffffffffffe291 <|
  consChunk 288 0x8000000000000e9052e63d08800000000002b541612188528000000000000000000009df <|
  consChunk 288 0x800000000000001cc7be0a2e8000000000000044b8dccf9680000000000000dd461b1a95 <|
  consChunk 288 0x800000000000003d988423a78000000000000000248a920780000000000000088a5eb9ff <|
  consChunk 288 0x80000000000000011e1138c68000000000000001d7e582f38000000000000005984010ee <|
  consChunk 288 0x800000000000000000958e758000000000000000263ba16c8000000000000000202b1126 <|
  consChunk 288 0x80000000000000000a03220d80000000000000000b9527d1800000000000000014c3cd04 <|
  consChunk 288 0x800000000000000000b75e4a800000000000000025c87616800000000000000002041f34 <|
  consChunk 288 0x80000000000000000a71cbff800000000000000004c6eaae80000000000000002fa5d05c <|
  consChunk 288 0x80000000000000000000bb26800000000000000006f2d6a680000000000000000c932d06 <|
  0x800000000000310719583a8480000000000004b56b153e4a8000000000000000017aaef9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5908` pass. -/
theorem node5908_first : firstCheck 5908 node5908 = true := by
  cega

/-- The fields `13` to `24` of the node `5908` pass. -/
theorem node5908_second : fieldsCheck 13 12 5908 node5908 = true := by
  cega

/-- The stored value of the node `5909`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5909 : ℕ :=
  consChunk 288 0x800000000000000000005d6d800000000000000000030d8d7fffffffffffffffffec0f8e <|
  consChunk 288 0x7fffffffffffffffffffda2c7fffffffffffffffffff8d527fffffffffffffffffffab9e <|
  consChunk 288 0x800000000000000000006ef7800000000000000000007542800000000000000000001a6c <|
  consChunk 288 0x7fffffffffffffffffffe4498000000000000000000057cd7fffffffffffffffffffd319 <|
  consChunk 288 0x8000000000000000000039a77fffffffffffffffffffc6867fffffffffffffffffffc5d7 <|
  consChunk 288 0x80000000000000000000455a8000000000000000000000ee8000000000000000000036d9 <|
  consChunk 288 0x7fffffffffffffffffffc50e7fffffffffffffffffffdcfa7fffffffffffffffffffdee7 <|
  consChunk 288 0x7ffffffffffffffffffffa7a7fffffffffffffffffffcdf58000000000000000000003a1 <|
  consChunk 288 0x8000000000000e4dbd7c49fe800000000002a90bed7cb9588000000000000000000025b6 <|
  consChunk 288 0x800000000000001c78b8458180000000000000438af6d9c180000000000000d9d3fccd35 <|
  consChunk 288 0x800000000000003c8dd322b4800000000000000036720791800000000000000874be0433 <|
  consChunk 288 0x80000000000000011e8847248000000000000001df00b134800000000000000588ce0dea <|
  consChunk 288 0x800000000000000000b5ddd580000000000000002b895064800000000000000022f0cea8 <|
  consChunk 288 0x80000000000000000b9b5d6f80000000000000000bc9014c800000000000000017fab07b <|
  consChunk 288 0x800000000000000002a1190b8000000000000000255086a6800000000000000003f7df57 <|
  consChunk 288 0x80000000000000000ad240ca800000000000000005b1965f80000000000000002ef315d5 <|
  consChunk 288 0x80000000000000000000b18b80000000000000000731f03b80000000000000000cb65dee <|
  0x80000000000030cf420ec0dc80000000000004aaa6fbbaf8800000000000000001745602

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5909` pass. -/
theorem node5909_first : firstCheck 5909 node5909 = true := by
  cega

/-- The fields `13` to `24` of the node `5909` pass. -/
theorem node5909_second : fieldsCheck 13 12 5909 node5909 = true := by
  cega

/-- The stored value of the node `5910`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5910 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffaee7800000000000000000022fdd7fffffffffffffffffed9038 <|
  consChunk 288 0x7fffffffffffffffffff54b3800000000000000000002182800000000000000000004b2a <|
  consChunk 288 0x80000000000000000000da3b80000000000000000000454d8000000000000000000090b0 <|
  consChunk 288 0x7fffffffffffffffffffb38e80000000000000000000a34f7fffffffffffffffffff7223 <|
  consChunk 288 0x8000000000000000000071167fffffffffffffffffffc6ed7fffffffffffffffffff845b <|
  consChunk 288 0x800000000000000000006df47fffffffffffffffffffe0c9800000000000000000004ebd <|
  consChunk 288 0x7fffffffffffffffffffb07b7fffffffffffffffffffb6d97fffffffffffffffffffde8a <|
  consChunk 288 0x8000000000000000000005347fffffffffffffffffffb8e480000000000000000000192c <|
  consChunk 288 0x8000000000000e0c0c896d178000000000029cebd1b2f866800000000000000000003745 <|
  consChunk 288 0x800000000000001c2881a4fe8000000000000042708c565a80000000000000d6576f43a3 <|
  consChunk 288 0x800000000000003b824bd06280000000000000004cabfa44800000000000000867d4fe2e <|
  consChunk 288 0x800000000000000121af543e8000000000000001e7b7935c80000000000000057f83d121 <|
  consChunk 288 0x800000000000000000d292cb80000000000000003202429c80000000000000002649fcd3 <|
  consChunk 288 0x80000000000000000d651d0780000000000000000c49f4cf80000000000000001c5b4800 <|
  consChunk 288 0x800000000000000005011033800000000000000024d3700f8000000000000000068228d6 <|
  consChunk 288 0x80000000000000000b597d23800000000000000006ad008680000000000000002e8b2005 <|
  consChunk 288 0x80000000000000000000a85b8000000000000000078bb12280000000000000000cdea571 <|
  0x80000000000030970ecb1d2d800000000000049fde099a778000000000000000016e0d50

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5910` pass. -/
theorem node5910_first : firstCheck 5910 node5910 = true := by
  cega

/-- The fields `13` to `24` of the node `5910` pass. -/
theorem node5910_second : fieldsCheck 13 12 5910 node5910 = true := by
  cega

/-- The stored value of the node `5911`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5911 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff778580000000000000000001cd8d7fffffffffffffffffee9662 <|
  consChunk 288 0x7fffffffffffffffffff2d4d80000000000000000000520b800000000000000000007f50 <|
  consChunk 288 0x80000000000000000000f74f80000000000000000000331880000000000000000000b390 <|
  consChunk 288 0x7fffffffffffffffffffa5ce80000000000000000000b73b7fffffffffffffffffff563e <|
  consChunk 288 0x800000000000000000007fee7fffffffffffffffffffc9027fffffffffffffffffff727d <|
  consChunk 288 0x8000000000000000000077ea7fffffffffffffffffffd6ff800000000000000000005413 <|
  consChunk 288 0x7fffffffffffffffffffac3f7fffffffffffffffffffac867fffffffffffffffffffdf97 <|
  consChunk 288 0x8000000000000000000008ae7fffffffffffffffffffb44a800000000000000000001fa3 <|
  consChunk 288 0x8000000000000dcb3d65df7880000000000290e31fca2f89800000000000000000003b58 <|
  consChunk 288 0x800000000000001bb65632d98000000000000041489e441f80000000000000d2985a25d9 <|
  consChunk 288 0x800000000000003a72a32818800000000000000053fc13ce80000000000000084b077ef9 <|
  consChunk 288 0x8000000000000001200b54aa8000000000000001e55f35dc80000000000000056ceb4b23 <|
  consChunk 288 0x800000000000000000d28bd78000000000000000340525bb8000000000000000272b529c <|
  consChunk 288 0x80000000000000000dd12d9980000000000000000c73e52e80000000000000001dd68365 <|
  consChunk 288 0x800000000000000005e356ba8000000000000000242f0a0e8000000000000000078ce337 <|
  consChunk 288 0x80000000000000000b7ee012800000000000000006dfa80e80000000000000002df81878 <|
  consChunk 288 0x800000000000000000009f93800000000000000007a4ae0b80000000000000000cb4fc81 <|
  0x800000000000305e68dd726980000000000004950bd26f1880000000000000000167d62f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5911` pass. -/
theorem node5911_first : firstCheck 5911 node5911 = true := by
  cega

/-- The fields `13` to `24` of the node `5911` pass. -/
theorem node5911_second : fieldsCheck 13 12 5911 node5911 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
