/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0935
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7576` to `7583` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7576` to `7583`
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

* `node7576` to `node7583`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7576_first`, `_second` to `node7583_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7576`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7576 : ℕ :=
  consChunk 288 0x7ffffffffffffeba7c7f7e9b7ffffffffffffed297b6aa0480000000000000b890f70fbf <|
  consChunk 288 0x7fffffffffffff98a8b544d880000000000000a2d660c2a08000000000000101e81c6e75 <|
  consChunk 288 0x8000000000000067b71554687fffffffffffffda36580014800000000000005c93a39185 <|
  consChunk 288 0x7ffffffffffffff006458fad80000000000000287e13b0dd7fffffffffffffae91f327ca <|
  consChunk 288 0x800000000000001d9017d58a800000000000001e843c1fdd7fffffffffffffededa4e49d <|
  consChunk 288 0x800000000000001a9b6b90867fffffffffffffde746bdda77ffffffffffffff87fe8b127 <|
  consChunk 288 0x7ffffffffffffffe456a170c7fffffffffffffe51239d000800000000000000f591662f6 <|
  consChunk 288 0x800000000000000a54e3c561800000000000000d0ababafd800000000000000f2608e50e <|
  consChunk 288 0x80000005a6d87b9a3f608db28000000648c49e4a63c8a7d67ffffffffffffff37853af0e <|
  consChunk 288 0x80000000ff4a6161794ae9ef80000001e51b7855ac2163f680000003d4a86398d32c8e5d <|
  consChunk 288 0x800000000b43a1a1488b17da8000000062a4de0985cfb4fe800000009dd7b527d7a68ff2 <|
  consChunk 288 0x8000000013ea1158d0a887da8000000029c0216742b3bd808000000048e3a5f68e85b2a4 <|
  consChunk 288 0x800000000797ec6bd6705867800000000a7d157d4aca81ee800000000593ac3de18e72e3 <|
  consChunk 288 0x8000000007c583e548f10ded80000000005f0972f25bdcce8000000009f7a1444d0a5f3b <|
  consChunk 288 0x8000000003815050bf19faaa800000000240321e2cc6635b8000000001ec6fd208747fa5 <|
  consChunk 288 0x800000000043ee7ff119335380000000038db7929d474bfc80000000002b34e318e342fa <|
  consChunk 288 0x8000000000000000b3bf8eb9800000000038b025b261637a80000000026e954368aa38e2 <|
  0x800000000009c90f776f24cb800000000009c7fbfaeaa52280000000000000000559cdef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7576` pass. -/
theorem node7576_first : firstCheck 7576 node7576 = true := by
  cega

/-- The fields `13` to `24` of the node `7576` pass. -/
theorem node7576_second : fieldsCheck 13 12 7576 node7576 = true := by
  cega

/-- The stored value of the node `7577`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7577 : ℕ :=
  consChunk 288 0x7ffffffffffffec75516a51e7ffffffffffffee12132aa0680000000000000ab5e28cf41 <|
  consChunk 288 0x7fffffffffffff9d639c5183800000000000009cdab2820080000000000000f8edf31458 <|
  consChunk 288 0x8000000000000063d6cfa55c7fffffffffffffdbce1d1cfc800000000000005844ce1b2e <|
  consChunk 288 0x7ffffffffffffff0ab088e2f80000000000000272f91c8f57fffffffffffffb100f3f4cd <|
  consChunk 288 0x800000000000001be9ba3d5b800000000000001d6cc8d7b87fffffffffffffef29c8bede <|
  consChunk 288 0x8000000000000019b7b7af027fffffffffffffdfc2c90b817ffffffffffffff8635e4b79 <|
  consChunk 288 0x7ffffffffffffffdd242573d7fffffffffffffe5984f0083800000000000000ec2c68a00 <|
  consChunk 288 0x8000000000000009ac86b5c4800000000000000c75a726a7800000000000000eb200bb1a <|
  consChunk 288 0x80000005a9da9494d7053cab800000064aaa48d7a80c12747ffffffffffffff38f270720 <|
  consChunk 288 0x8000000100b4bb01c13125a480000001e776ffb62f72d67980000003d7e9a33552bd5870 <|
  consChunk 288 0x800000000b49b21eb574b2be8000000062dc936af9d30e8c800000009e803bcd4321cebf <|
  consChunk 288 0x80000000140c0579d65893758000000029faef09b0a20d15800000004915612d21542e5a <|
  consChunk 288 0x80000000079f3c056df62f7e800000000a86da9da7e3543a80000000059d164acc9c8fe6 <|
  consChunk 288 0x8000000007ce84ed3c4c8107800000000060c8aebe8bfb738000000009fa5e045b48db5e <|
  consChunk 288 0x80000000038865cc6a1417d080000000024304e4bc696f618000000001eb967fc0db0abd <|
  consChunk 288 0x80000000004278c9d9e7526f80000000039157d88bde869f80000000002a19f1de3ace19 <|
  consChunk 288 0x8000000000000000b09643ea8000000000397895e5cec17680000000026f6c0a491044b3 <|
  0x800000000009ce0625afcb4b800000000009ccf66c983ea18000000000000000054aa9f3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7577` pass. -/
theorem node7577_first : firstCheck 7577 node7577 = true := by
  cega

/-- The fields `13` to `24` of the node `7577` pass. -/
theorem node7577_second : fieldsCheck 13 12 7577 node7577 = true := by
  cega

/-- The stored value of the node `7578`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7578 : ℕ :=
  consChunk 288 0x7ffffffffffffed406d097bc7ffffffffffffeef760a1a0c800000000000009e61da1b38 <|
  consChunk 288 0x7fffffffffffffa20f12f4f98000000000000096ece1290980000000000000f00935cbe8 <|
  consChunk 288 0x800000000000006000c4aac27fffffffffffffdd607b51bc800000000000005405cc6d9f <|
  consChunk 288 0x7ffffffffffffff14d05a0df8000000000000025e396d9e67fffffffffffffb36d3c2770 <|
  consChunk 288 0x800000000000001a4b4e4c5c800000000000001c57eb16907ffffffffffffff05e4dc399 <|
  consChunk 288 0x8000000000000018d3d91a007fffffffffffffe10e9fea197ffffffffffffff848709f57 <|
  consChunk 288 0x7ffffffffffffffd630f5e067fffffffffffffe621d0f5d0800000000000000e2ec272aa <|
  consChunk 288 0x800000000000000909ddf750800000000000000be060c18b800000000000000e400cee21 <|
  consChunk 288 0x80000005acd1fa1ec6ed8145800000064c830e558b739ac57ffffffffffffff3aadadf4a <|
  consChunk 288 0x80000001021f5c5ef59acb7880000001e9d0f3bf0d0f148480000003db24ee31cf84d445 <|
  consChunk 288 0x800000000b4fb202aa02225b80000000631425db868ff426800000009f294329a2dff540 <|
  consChunk 288 0x80000000142e12de252a45f3800000002a353007302466808000000049461417b74e1d46 <|
  consChunk 288 0x8000000007a675e26ded94ba800000000a90db76607c96b18000000005a69841e1b8ce3c <|
  consChunk 288 0x8000000007d774aba52f830f8000000000628ff633d2c9e68000000009fd34cc3a8a304a <|
  consChunk 288 0x80000000038f548ceebee884800000000245ea800ce2a4478000000001ea8fcad383600d <|
  consChunk 288 0x800000000040f6505ac45952800000000395045f8bf01ba88000000000290b382bafd78a <|
  consChunk 288 0x8000000000000000ad7c9d6480000000003a327ecc14ce6c80000000027049fa7ba2dacf <|
  0x800000000009d2e3f6d4b4ca800000000009d1d7f0af73cf8000000000000000053ba1a8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7578` pass. -/
theorem node7578_first : firstCheck 7578 node7578 = true := by
  cega

/-- The fields `13` to `24` of the node `7578` pass. -/
theorem node7578_second : fieldsCheck 13 12 7578 node7578 = true := by
  cega

/-- The stored value of the node `7579`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7579 : ℕ :=
  consChunk 288 0x7ffffffffffffee091c9ebfb7ffffffffffffefd968f701e80000000000000919b95d61e <|
  consChunk 288 0x7fffffffffffffa6ab46b64680000000000000910cd9bb1780000000000000e739e323f4 <|
  consChunk 288 0x800000000000005c35042b7c7fffffffffffffdeed777c67800000000000004fd6820e58 <|
  consChunk 288 0x7ffffffffffffff1ec58ce1080000000000000249a09470f7fffffffffffffb5d6bbebb8 <|
  consChunk 288 0x8000000000000018b4d345a2800000000000001b459fe4de7ffffffffffffff18b5ef78e <|
  consChunk 288 0x8000000000000017f0005ff37fffffffffffffe257d785f27ffffffffffffff82f2e2fc3 <|
  consChunk 288 0x7ffffffffffffffcf7d9af777fffffffffffffe6aeb08c46800000000000000d9cfc06cf <|
  consChunk 288 0x80000000000000086cc93bf8800000000000000b4b1d2592800000000000000dcff8c188 <|
  consChunk 288 0x80000005afbed5a5bf08f07f800000064e4f1e9fc84842b67ffffffffffffff3cb4dd827 <|
  consChunk 288 0x80000001038a55adf51717d880000001ec296923cb8698cd80000003de5a6496ef702988 <|
  consChunk 288 0x800000000b55a30c3c259af880000000634ba33a069d36f2800000009fd2da60b35c7eb5 <|
  consChunk 288 0x8000000014503a32dffdcd8c800000002a6ee5e86927c764800000004975c9056565c3e4 <|
  consChunk 288 0x8000000007ad999fb340101f800000000a9b1971483e0bdd8000000005b032a130096631 <|
  consChunk 288 0x8000000007e0553446de6c2a8000000000645f3a7c1bfe99800000000a0029019198e2bc <|
  consChunk 288 0x8000000003961b15c4685fae800000000248e34c8f5434db8000000001e95d4624f95201 <|
  consChunk 288 0x80000000003f683292685e60800000000398bc77aa69c32e80000000002808e2ec039632 <|
  consChunk 288 0x8000000000000000aa7254a680000000003adcd8b868e53d8000000002712f77a8861a1d <|
  0x800000000009d7a901333266800000000009d6a09dbaa3448000000000000000052cb4e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7579` pass. -/
theorem node7579_first : firstCheck 7579 node7579 = true := by
  cega

/-- The fields `13` to `24` of the node `7579` pass. -/
theorem node7579_second : fieldsCheck 13 12 7579 node7579 = true := by
  cega

/-- The stored value of the node `7580`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7580 : ℕ :=
  consChunk 288 0x7ffffffffffffeecf643a7727fffffffffffff0b833b335480000000000000850ac385f9 <|
  consChunk 288 0x7fffffffffffffab387db432800000000000008b3a6e2ff980000000000000de7fdaa08e <|
  consChunk 288 0x8000000000000058738a2a217fffffffffffffe0751e1d08800000000000004bb6bcd3e8 <|
  consChunk 288 0x7ffffffffffffff289256047800000000000002352c3da267fffffffffffffb83d730ea7 <|
  consChunk 288 0x8000000000000017263d7477800000000000001a35e31e787ffffffffffffff2b1325827 <|
  consChunk 288 0x80000000000000170c5799a47fffffffffffffe39e5dc98f7ffffffffffffff817a1d0ed <|
  consChunk 288 0x7ffffffffffffffc90aa3ce77fffffffffffffe73ee2ee7b800000000000000d0d63bd59 <|
  consChunk 288 0x8000000000000007d5234dad800000000000000ab6137396800000000000000d618c728f <|
  consChunk 288 0x80000005b2a158e9af3e0cba80000006500eb1a1269875ae7ffffffffffffff3f05aa700 <|
  consChunk 288 0x8000000104f5b8ab143bc51b80000001ee80783e250fd64d80000003e18a2d899946a452 <|
  consChunk 288 0x800000000b5b8721af75b9f58000000063831a6cdffb74ba80000000a07d117ab3503da7 <|
  consChunk 288 0x8000000014727c435cf869da800000002aa812fdfd9029af8000000049a48b9ea5be12d1 <|
  consChunk 288 0x8000000007b4a6e462a5a5e5800000000aa595e991fb9b5c8000000005b9e5e327c0b7dd <|
  consChunk 288 0x8000000007e928b774fb647e800000000066366ca2d0ecfe800000000a033e010fb9ab2c <|
  consChunk 288 0x80000000039cb81e587cb8b480000000024befad86355eb88000000001e800b837f415b5 <|
  consChunk 288 0x80000000003dcf8cc809fef180000000039c7f7adf0ccc39800000000027130aa722da9d <|
  consChunk 288 0x8000000000000000a777246f80000000003b76a3ce195c128000000002721ce87a147639 <|
  0x800000000009dc5561951305800000000009db5090b80be58000000000000000051de375

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7580` pass. -/
theorem node7580_first : firstCheck 7580 node7580 = true := by
  cega

/-- The fields `13` to `24` of the node `7580` pass. -/
theorem node7580_second : fieldsCheck 13 12 7580 node7580 = true := by
  cega

/-- The stored value of the node `7581`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7581 : ℕ :=
  consChunk 288 0x7ffffffffffffef9348f74837fffffffffffff193c9686fa8000000000000078aebbd5cb <|
  consChunk 288 0x7fffffffffffffafb70a780b800000000000008575637ccb80000000000000d5daed3439 <|
  consChunk 288 0x8000000000000054bc4740a87fffffffffffffe1f77ff5318000000000000047a63ebee6 <|
  consChunk 288 0x7ffffffffffffff32392eabc80000000000000220d9ad9ba7fffffffffffffbaa16a421b <|
  consChunk 288 0x80000000000000159f79e0c3800000000000001928b11e047ffffffffffffff3d004bbf7 <|
  consChunk 288 0x80000000000000162904108b7fffffffffffffe4e2245be97ffffffffffffff801d2ba2b <|
  consChunk 288 0x7ffffffffffffffc2d8aabb17fffffffffffffe7d25f12c2800000000000000c7fea8bce <|
  consChunk 288 0x800000000000000742c47c72800000000000000a217c4112800000000000000cf4900300 <|
  consChunk 288 0x80000005b579ad174e22f7af8000000651c1f7d1c32650ca7ffffffffffffff419d8329a <|
  consChunk 288 0x80000001066192ecfbefeef380000001f0d63401088ef75380000003e4b468d52a9e4d55 <|
  consChunk 288 0x800000000b615ff7357e22218000000063ba987d028c3f5580000000a127f560853e34cb <|
  consChunk 288 0x800000001494d9445fb2a062800000002ae0b8e5ac00d9b58000000049d26685e922ea98 <|
  consChunk 288 0x8000000007bb9d58a54f9af3800000000ab051c373264e5c8000000005c3b24777c1b1cf <|
  consChunk 288 0x8000000007f1f1449c28e74c800000000068157e0b6ee173800000000a0676ba46755bcf <|
  consChunk 288 0x8000000003a32a63185fc15880000000024f1004df85bc8e8000000001e67bf34e3ec18d <|
  consChunk 288 0x80000000003c2d80a327fa228000000003a04cad75c254f780000000002629ba8abcb835 <|
  consChunk 288 0x8000000000000000a48ac8ac80000000003bfeedc297d70a80000000027312a872d9e070 <|
  0x800000000009e0e91ce03f47800000000009dfe7cec171478000000000000000050f2d34

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7581` pass. -/
theorem node7581_first : firstCheck 7581 node7581 = true := by
  cega

/-- The fields `13` to `24` of the node `7581` pass. -/
theorem node7581_second : fieldsCheck 13 12 7581 node7581 = true := by
  cega

/-- The stored value of the node `7582`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7582 : ℕ :=
  consChunk 288 0x7fffffffffffff054cf85f417fffffffffffff26c3223a6f800000000000006c86e052b8 <|
  consChunk 288 0x7fffffffffffffb4273cf2f8800000000000007fbd8292f380000000000000cd4af0de84 <|
  consChunk 288 0x80000000000000510f2b67477fffffffffffffe374adc1c18000000000000043a4ca5ca5 <|
  consChunk 288 0x7ffffffffffffff3bbc9340e8000000000000020ca62df107fffffffffffffbd02aa3d2b <|
  consChunk 288 0x800000000000001420734a5080000000000000181e084ae57ffffffffffffff4e8143489 <|
  consChunk 288 0x80000000000000154628e5477fffffffffffffe6231cd3e37ffffffffffffff7edc53af0 <|
  consChunk 288 0x7ffffffffffffffbce850a647fffffffffffffe8691a5aa8800000000000000bf483bb7b <|
  consChunk 288 0x8000000000000006b5853a4d80000000000000098d90f4ec800000000000000c88ce72f2 <|
  consChunk 288 0x80000005b847e3bda29c9d9e8000000653690c51676ae5b27ffffffffffffff4479a2766 <|
  consChunk 288 0x8000000107cde91017fe60b080000001f32aa2061cb7d57280000003e7d922012959cf9b <|
  consChunk 288 0x800000000b672ec09ce835d28000000063f2261731aa234d80000000a1d38c7fd9da2c53 <|
  consChunk 288 0x8000000014b7503b2118dcc0800000002b18d7359e626c5e8000000049ff61355f0beb74 <|
  consChunk 288 0x8000000007c27c9c64562552800000000abb4d1c6e5d22af8000000005cd97a7a272163f <|
  consChunk 288 0x8000000007fab0951ad26e0b800000000069fc5fe283293e800000000a09d55f5ad919e0 <|
  consChunk 288 0x8000000003a97078b4ebaa6b80000000025244ab0b5b9da08000000001e4d0aff5c052e9 <|
  consChunk 288 0x80000000003a833e205785f78000000003a423203ed5145d8000000000254cf6e235ef45 <|
  consChunk 288 0x8000000000000000a1acfe7680000000003c74d89e25a06680000000027410fb43808db5 <|
  0x800000000009e564311faf07800000000009e46656150b638000000000000000050091f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7582` pass. -/
theorem node7582_first : firstCheck 7582 node7582 = true := by
  cega

/-- The fields `13` to `24` of the node `7582` pass. -/
theorem node7582_second : fieldsCheck 13 12 7582 node7582 = true := by
  cega

/-- The stored value of the node `7583`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7583 : ℕ :=
  consChunk 288 0x7fffffffffffff113fad40147fffffffffffff34173fe087800000000000006092b125e1 <|
  consChunk 288 0x7fffffffffffffb88953fa75800000000000007a12a8902c80000000000000c4cfd3174a <|
  consChunk 288 0x800000000000004d6c30bf887fffffffffffffe4ecb401fc800000000000003fb22ef39f <|
  consChunk 288 0x7ffffffffffffff451ebefbe800000000000001f88f7e4c37fffffffffffffbf6132b514 <|
  consChunk 288 0x8000000000000012a9174fe1800000000000001715ea32d37ffffffffffffff5f99a2fa6 <|
  consChunk 288 0x800000000000001463ea194e7fffffffffffffe761351a177ffffffffffffff7db7be7ff <|
  consChunk 288 0x7ffffffffffffffb73a307dc7fffffffffffffe9030519f8800000000000000b6b263c48 <|
  consChunk 288 0x80000000000000062d4058eb8000000000000008fa8ab475800000000000000c1e18b5de <|
  consChunk 288 0x80000005bb0bece8db413d06800000065503eba8adc1babd7ffffffffffffff47971e719 <|
  consChunk 288 0x80000001093ab3ca0d817d4e80000001f57db573e2bde2a880000003eaf847c68a1e97a1 <|
  consChunk 288 0x800000000b6cf3ff1fe410c4800000006429c5ffeb7ba63380000000a27fd4d445f18411 <|
  consChunk 288 0x8000000014d9dea18680a145800000002b506a98d0c2575b800000004a2b7e91e2c86406 <|
  consChunk 288 0x8000000007c944400b45a533800000000ac68725b8f7e04a8000000005d79560b99c33b8 <|
  consChunk 288 0x80000000080367eaff310aa680000000006beb01a1ea5143800000000a0d5b3a3d8933b9 <|
  consChunk 288 0x8000000003af88abf74e49bf8000000002558de894247a5a8000000001e300722bf53157 <|
  consChunk 288 0x800000000038d20ae065b03a8000000003a8019b0ef25e168000000000247cc19206ef31 <|
  consChunk 288 0x80000000000000009edd840680000000003cd7a142628f9c800000000275180462dff44f <|
  0x800000000009e9c69ede8dab800000000009e8cc2770b238800000000000000004f2118a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7583` pass. -/
theorem node7583_first : firstCheck 7583 node7583 = true := by
  cega

/-- The fields `13` to `24` of the node `7583` pass. -/
theorem node7583_second : fieldsCheck 13 12 7583 node7583 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
