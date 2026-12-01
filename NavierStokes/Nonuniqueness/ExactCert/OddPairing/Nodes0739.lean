/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0727
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5912` to `5919` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5912` to `5919`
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

* `node5912` to `node5919`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5912_first`, `_second` to `node5919_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5912`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5912 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffb88380000000000000000001e7e27fffffffffffffffffef2109 <|
  consChunk 288 0x7fffffffffffffffffff64f8800000000000000000001de28000000000000000000046e9 <|
  consChunk 288 0x80000000000000000000c569800000000000000000003ef5800000000000000000008227 <|
  consChunk 288 0x7fffffffffffffffffffbb5d8000000000000000000092fc7fffffffffffffffffff8026 <|
  consChunk 288 0x8000000000000000000065c37fffffffffffffffffffccca7fffffffffffffffffff90c2 <|
  consChunk 288 0x8000000000000000000062ea7fffffffffffffffffffe3cb8000000000000000000046af <|
  consChunk 288 0x7fffffffffffffffffffb8837fffffffffffffffffffbe4b7fffffffffffffffffffe210 <|
  consChunk 288 0x8000000000000000000004d17fffffffffffffffffffc0508000000000000000000016da <|
  consChunk 288 0x8000000000000d8b5b5e13da80000000000284f5638ceb098000000000000000000031ca <|
  consChunk 288 0x800000000000001b18ad62b480000000000000400933ef6380000000000000ce893b8898 <|
  consChunk 288 0x80000000000000395e33287b800000000000000045dea0ff80000000000000081633311b <|
  consChunk 288 0x800000000000000116c3e4d28000000000000001d379acd380000000000000054b6f8b0c <|
  consChunk 288 0x800000000000000000b4249980000000000000002f7297ff800000000000000024713a5b <|
  consChunk 288 0x80000000000000000c66294380000000000000000bf702e680000000000000001ae4fd22 <|
  consChunk 288 0x8000000000000000048eb34080000000000000002361b02d8000000000000000063924d8 <|
  consChunk 288 0x80000000000000000b01bd1e80000000000000000610e75f80000000000000002cfda871 <|
  consChunk 288 0x80000000000000000000972d800000000000000007519a7480000000000000000c2bd2c3 <|
  0x80000000000030254908cb6e800000000000048a3001210d80000000000000000161b02e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5912` pass. -/
theorem node5912_first : firstCheck 5912 node5912 = true := by
  cega

/-- The fields `13` to `24` of the node `5912` pass. -/
theorem node5912_second : fieldsCheck 13 12 5912 node5912 = true := by
  cega

/-- The stored value of the node `5913`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5913 : ℕ :=
  consChunk 288 0x80000000000000000000595d8000000000000000000265e47fffffffffffffffffef47b3 <|
  consChunk 288 0x7fffffffffffffffffffe8537fffffffffffffffffff997f7fffffffffffffffffffb7fc <|
  consChunk 288 0x8000000000000000000054ae8000000000000000000062d2800000000000000000000da1 <|
  consChunk 288 0x7fffffffffffffffffffed0080000000000000000000420c7fffffffffffffffffffe1a2 <|
  consChunk 288 0x800000000000000000002af57fffffffffffffffffffd1e87fffffffffffffffffffd55a <|
  consChunk 288 0x800000000000000000003549800000000000000000000293800000000000000000002a6c <|
  consChunk 288 0x7fffffffffffffffffffd1e07fffffffffffffffffffe66e7fffffffffffffffffffe5a8 <|
  consChunk 288 0x7ffffffffffffffffffffb1c7fffffffffffffffffffd98b8000000000000000000001ee <|
  consChunk 288 0x8000000000000d4c8629c7a18000000000027926dc15be0f800000000000000000001d66 <|
  consChunk 288 0x800000000000001a64ed4d5a800000000000003ec832d01780000000000000ca522e41c1 <|
  consChunk 288 0x80000000000000384798688080000000000000002de7024d8000000000000007d885c620 <|
  consChunk 288 0x80000000000000010a015b468000000000000001b95f6ca38000000000000005240d7867 <|
  consChunk 288 0x8000000000000000008e7d358000000000000000276a144980000000000000001fcea408 <|
  consChunk 288 0x80000000000000000a240bc980000000000000000b1a1c78800000000000000015ca54cb <|
  consChunk 288 0x8000000000000000021cc0a28000000000000000228b8dd58000000000000000039652ad <|
  consChunk 288 0x80000000000000000a1df18d800000000000000004d7515280000000000000002bcc29a8 <|
  consChunk 288 0x800000000000000000008f26800000000000000006ba82f080000000000000000b8ab400 <|
  0x8000000000002febdcf9ee97800000000000047f5351af048000000000000000015b9938

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5913` pass. -/
theorem node5913_first : firstCheck 5913 node5913 = true := by
  cega

/-- The fields `13` to `24` of the node `5913` pass. -/
theorem node5913_second : fieldsCheck 13 12 5913 node5913 = true := by
  cega

/-- The stored value of the node `5914`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5914 : ℕ :=
  consChunk 288 0x800000000000000000012e6e800000000000000000031b107fffffffffffffffffef3431 <|
  consChunk 288 0x8000000000000000000094d77ffffffffffffffffffee9597ffffffffffffffffffef9d4 <|
  consChunk 288 0x7fffffffffffffffffffc1de8000000000000000000093de7fffffffffffffffffff7498 <|
  consChunk 288 0x800000000000000000002dda7fffffffffffffffffffd8e1800000000000000000006156 <|
  consChunk 288 0x7fffffffffffffffffffde727fffffffffffffffffffd7b4800000000000000000002ec1 <|
  consChunk 288 0x7ffffffffffffffffffffa52800000000000000000002b24800000000000000000000625 <|
  consChunk 288 0x7ffffffffffffffffffff24e800000000000000000001ab67fffffffffffffffffffe9d4 <|
  consChunk 288 0x7fffffffffffffffffffee367ffffffffffffffffffff9e87fffffffffffffffffffe664 <|
  consChunk 288 0x8000000000000d0ed5522c978000000000026d7b739a05f2800000000000000000000324 <|
  consChunk 288 0x8000000000000019bee7d8ea800000000000003da7c67f9b80000000000000c6341cc8d9 <|
  consChunk 288 0x8000000000000037333d3a368000000000000000201d9f728000000000000007ab6b4abc <|
  consChunk 288 0x8000000000000001016007a28000000000000001a46060aa8000000000000005068df3ea <|
  consChunk 288 0x8000000000000000007e6fec800000000000000021be119a80000000000000001c6c9a1a <|
  consChunk 288 0x800000000000000008b3365f80000000000000000a7defb3800000000000000012b01d0a <|
  consChunk 288 0x800000000000000000914ed2800000000000000021d45e1b800000000000000001c2db59 <|
  consChunk 288 0x8000000000000000095bdc068000000000000000041d6ffc80000000000000002ad573a3 <|
  consChunk 288 0x80000000000000000000877b8000000000000000063a911580000000000000000b328edc <|
  0x8000000000002fb30bf254f28000000000000474a094feaf8000000000000000015583c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5914` pass. -/
theorem node5914_first : firstCheck 5914 node5914 = true := by
  cega

/-- The fields `13` to `24` of the node `5914` pass. -/
theorem node5914_second : fieldsCheck 13 12 5914 node5914 = true := by
  cega

/-- The stored value of the node `5915`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5915 : ℕ :=
  consChunk 288 0x80000000000000000002034d80000000000000000003d1ec7fffffffffffffffffef18bd <|
  consChunk 288 0x80000000000000000001410f7ffffffffffffffffffe393c7ffffffffffffffffffe3ba3 <|
  consChunk 288 0x7fffffffffffffffffff2f7b80000000000000000000c5177ffffffffffffffffffedbce <|
  consChunk 288 0x800000000000000000006e817fffffffffffffffffff700880000000000000000000e0cf <|
  consChunk 288 0x7fffffffffffffffffff92267fffffffffffffffffffdd638000000000000000000087f3 <|
  consChunk 288 0x7fffffffffffffffffffbf938000000000000000000053a67fffffffffffffffffffe210 <|
  consChunk 288 0x80000000000000000000128e800000000000000000004edc7fffffffffffffffffffeded <|
  consChunk 288 0x7fffffffffffffffffffe150800000000000000000001a1c7fffffffffffffffffffcae4 <|
  consChunk 288 0x8000000000000cd230c4dacb80000000000261f5c0494d837fffffffffffffffffffe8fc <|
  consChunk 288 0x80000000000000193d79ef58800000000000003cb6dafaa780000000000000c25adec353 <|
  consChunk 288 0x800000000000003624dc674580000000000000002853816c80000000000000079c7b7026 <|
  consChunk 288 0x8000000000000001016d3ebb80000000000000019d28d6768000000000000004fbc799fa <|
  consChunk 288 0x8000000000000000008edf9c8000000000000000223730eb80000000000000001c5bc641 <|
  consChunk 288 0x8000000000000000090aa4c080000000000000000a9420058000000000000000142a0617 <|
  consChunk 288 0x80000000000000000130ecfe8000000000000000214b2a698000000000000000022ea02a <|
  consChunk 288 0x800000000000000009230e11800000000000000004623d7a80000000000000002a67bc6d <|
  consChunk 288 0x80000000000000000000802880000000000000000616c69e80000000000000000b4bf87c <|
  0x8000000000002f7a06c9ba0d8000000000000469f1326f928000000000000000014f7c3e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5915` pass. -/
theorem node5915_first : firstCheck 5915 node5915 = true := by
  cega

/-- The fields `13` to `24` of the node `5915` pass. -/
theorem node5915_second : fieldsCheck 13 12 5915 node5915 = true := by
  cega

/-- The stored value of the node `5916`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5916 : ℕ :=
  consChunk 288 0x80000000000000000002a69680000000000000000004580a7fffffffffffffffffef24c4 <|
  consChunk 288 0x80000000000000000001c5e67ffffffffffffffffffdb26f7ffffffffffffffffffda9ec <|
  consChunk 288 0x7ffffffffffffffffffebe0a80000000000000000000ea377ffffffffffffffffffe65ea <|
  consChunk 288 0x80000000000000000000a06e7fffffffffffffffffff1ea7800000000000000000014356 <|
  consChunk 288 0x7fffffffffffffffffff56f77fffffffffffffffffffe23880000000000000000000cd1a <|
  consChunk 288 0x7fffffffffffffffffff91d18000000000000000000072d27fffffffffffffffffffc5ea <|
  consChunk 288 0x800000000000000000002bcd80000000000000000000774c7ffffffffffffffffffff158 <|
  consChunk 288 0x7fffffffffffffffffffd76c8000000000000000000033477fffffffffffffffffffb5af <|
  consChunk 288 0x8000000000000c96437c558080000000000256965f9c77c37fffffffffffffffffffd48e <|
  consChunk 288 0x8000000000000018da61db8e800000000000003be061f45b80000000000000bec25c0049 <|
  consChunk 288 0x80000000000000351dc6e90c80000000000000004032c5418000000000000007a0d682c2 <|
  consChunk 288 0x80000000000000010799fd0b8000000000000001a11366498000000000000004fd65e6ad <|
  consChunk 288 0x800000000000000000afd9f48000000000000000278ad4c680000000000000001ef0b1e4 <|
  consChunk 288 0x80000000000000000aa9633980000000000000000b3be12a800000000000000019057db6 <|
  consChunk 288 0x80000000000000000375693a800000000000000020da76f18000000000000000046e2498 <|
  consChunk 288 0x80000000000000000969315b80000000000000000552bad480000000000000002a639b43 <|
  consChunk 288 0x80000000000000000000792980000000000000000647b5ba80000000000000000ba323f7 <|
  0x8000000000002f4046955239800000000000045f2c652d458000000000000000014989eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5916` pass. -/
theorem node5916_first : firstCheck 5916 node5916 = true := by
  cega

/-- The fields `13` to `24` of the node `5916` pass. -/
theorem node5916_second : fieldsCheck 13 12 5916 node5916 = true := by
  cega

/-- The stored value of the node `5917`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5917 : ℕ :=
  consChunk 288 0x80000000000000000002f4638000000000000000000488b57fffffffffffffffffef7adf <|
  consChunk 288 0x8000000000000000000206f57ffffffffffffffffffd72f77ffffffffffffffffffd650c <|
  consChunk 288 0x7ffffffffffffffffffe852d80000000000000000000fa517ffffffffffffffffffe2c1f <|
  consChunk 288 0x80000000000000000000b9177ffffffffffffffffffef58f800000000000000000017409 <|
  consChunk 288 0x7fffffffffffffffffff392d7fffffffffffffffffffe5a580000000000000000000efce <|
  consChunk 288 0x7fffffffffffffffffff7a568000000000000000000081ea7fffffffffffffffffffb74e <|
  consChunk 288 0x800000000000000000003917800000000000000000008b9c7ffffffffffffffffffff3a1 <|
  consChunk 288 0x7fffffffffffffffffffd2bb80000000000000000000406c7fffffffffffffffffffab55 <|
  consChunk 288 0x8000000000000c5a9a6c96df8000000000024b5bdd4386647fffffffffffffffffffc9f3 <|
  consChunk 288 0x80000000000000187a07d54f800000000000003af8238c3180000000000000bb42ce6825 <|
  consChunk 288 0x80000000000000341d0d580e80000000000000005446fcf080000000000000079cac09f4 <|
  consChunk 288 0x80000000000000010c0aea1e8000000000000001a4cefd6a8000000000000004fa30d5b4 <|
  consChunk 288 0x800000000000000000c3d2c880000000000000002c814d4d8000000000000000216137e8 <|
  consChunk 288 0x80000000000000000c05c34f80000000000000000bd77a0e80000000000000001d364463 <|
  consChunk 288 0x8000000000000000057cbdf88000000000000000205a778580000000000000000695f591 <|
  consChunk 288 0x800000000000000009bf104c8000000000000000061084e380000000000000002a4c4566 <|
  consChunk 288 0x80000000000000000000727d80000000000000000682658b80000000000000000bcfc9e3 <|
  0x8000000000002f05c0b30b9a800000000000045450b6fffd80000000000000000143acd0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5917` pass. -/
theorem node5917_first : firstCheck 5917 node5917 = true := by
  cega

/-- The fields `13` to `24` of the node `5917` pass. -/
theorem node5917_second : fieldsCheck 13 12 5917 node5917 = true := by
  cega

/-- The stored value of the node `5918`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5918 : ℕ :=
  consChunk 288 0x80000000000000000002dd5280000000000000000004541d7ffffffffffffffffff02a28 <|
  consChunk 288 0x80000000000000000001f80c7ffffffffffffffffffd87b67ffffffffffffffffffd7aed <|
  consChunk 288 0x7ffffffffffffffffffe8f0280000000000000000000f18c7ffffffffffffffffffe393f <|
  consChunk 288 0x80000000000000000000b3f97ffffffffffffffffffefbf98000000000000000000169f0 <|
  consChunk 288 0x7fffffffffffffffffff3e0e7fffffffffffffffffffe77080000000000000000000e9da <|
  consChunk 288 0x7fffffffffffffffffff7d1e800000000000000000007e0a7fffffffffffffffffffb8a2 <|
  consChunk 288 0x80000000000000000000384e8000000000000000000088307ffffffffffffffffffff498 <|
  consChunk 288 0x7fffffffffffffffffffd42d800000000000000000003f677fffffffffffffffffffadca <|
  consChunk 288 0x8000000000000c1ede9a29e88000000000024043211e77767fffffffffffffffffffcaec <|
  consChunk 288 0x8000000000000018043d86a48000000000000039db84f89580000000000000b7b81e774d <|
  consChunk 288 0x80000000000000332125d254800000000000000053e1c85c800000000000000779062ee0 <|
  consChunk 288 0x800000000000000107d75df180000000000000019e1008648000000000000004e381453e <|
  consChunk 288 0x800000000000000000b80f3780000000000000002c5441468000000000000000211dcbf0 <|
  consChunk 288 0x80000000000000000bd5988180000000000000000bca05d180000000000000001d204ce0 <|
  consChunk 288 0x80000000000000000596de3680000000000000001fb23489800000000000000006d23739 <|
  consChunk 288 0x800000000000000009affdc0800000000000000005eac86f800000000000000029a6ab6b <|
  consChunk 288 0x800000000000000000006c1f800000000000000006786ca180000000000000000b88bead <|
  0x8000000000002eca8cad0810800000000000044962c693bc8000000000000000013de39d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5918` pass. -/
theorem node5918_first : firstCheck 5918 node5918 = true := by
  cega

/-- The fields `13` to `24` of the node `5918` pass. -/
theorem node5918_second : fieldsCheck 13 12 5918 node5918 = true := by
  cega

/-- The stored value of the node `5919`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5919 : ℕ :=
  consChunk 288 0x8000000000000000000268aa80000000000000000003c18f7ffffffffffffffffff12c1a <|
  consChunk 288 0x800000000000000000019eeb7ffffffffffffffffffdea9d7ffffffffffffffffffde50d <|
  consChunk 288 0x7ffffffffffffffffffed6bb80000000000000000000d1ad7ffffffffffffffffffe8834 <|
  consChunk 288 0x80000000000000000000933f7fffffffffffffffffff2e7a800000000000000000012942 <|
  consChunk 288 0x7fffffffffffffffffff631b7fffffffffffffffffffe7b280000000000000000000be28 <|
  consChunk 288 0x7fffffffffffffffffff98478000000000000000000068917fffffffffffffffffffc8be <|
  consChunk 288 0x800000000000000000002a76800000000000000000006eb87ffffffffffffffffffff454 <|
  consChunk 288 0x7fffffffffffffffffffdb5280000000000000000000313e7fffffffffffffffffffbc23 <|
  consChunk 288 0x8000000000000be302425ce380000000000235483307bbae7fffffffffffffffffffd6a4 <|
  consChunk 288 0x800000000000001779237b1b80000000000000388c09fa3380000000000000b422889cdc <|
  consChunk 288 0x8000000000000032298327e580000000000000003eca20fd800000000000000736210d01 <|
  consChunk 288 0x8000000000000000fa9da7de80000000000000018c3bc63a8000000000000004b8f2ece8 <|
  consChunk 288 0x80000000000000000094243f800000000000000026a79cfe80000000000000001df438ec <|
  consChunk 288 0x80000000000000000a20388080000000000000000af69acc8000000000000000188b7925 <|
  consChunk 288 0x800000000000000003aa596a80000000000000001eec46a1800000000000000004e9bf02 <|
  consChunk 288 0x800000000000000009241b53800000000000000004f0dd878000000000000000285aa1e4 <|
  consChunk 288 0x80000000000000000000660e80000000000000000619e0c080000000000000000adee502 <|
  0x8000000000002e8ee63e7721800000000000043e6e49abec800000000000000001382aca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5919` pass. -/
theorem node5919_first : firstCheck 5919 node5919 = true := by
  cega

/-- The fields `13` to `24` of the node `5919` pass. -/
theorem node5919_second : fieldsCheck 13 12 5919 node5919 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
