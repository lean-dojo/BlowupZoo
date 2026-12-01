/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0718
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5840` to `5847` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5840` to `5847`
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

* `node5840` to `node5847`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5840_first`, `_second` to `node5847_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5840`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5840 : ℕ :=
  consChunk 288 0x800000000000000000213a5c8000000000000000005d77887ffffffffffffffffec75524 <|
  consChunk 288 0x8000000000000000001407d67fffffffffffffffffe167457fffffffffffffffffded593 <|
  consChunk 288 0x7ffffffffffffffffff407248000000000000000000e4bf47fffffffffffffffffeeb9b8 <|
  consChunk 288 0x80000000000000000006682f7ffffffffffffffffff8f7e08000000000000000000d2836 <|
  consChunk 288 0x7ffffffffffffffffffa75ed7ffffffffffffffffffc61478000000000000000000702a3 <|
  consChunk 288 0x7ffffffffffffffffffd842b8000000000000000000566b27fffffffffffffffffff52ed <|
  consChunk 288 0x7fffffffffffffffffffe88380000000000000000003e8687ffffffffffffffffffdf9cb <|
  consChunk 288 0x7ffffffffffffffffffdda418000000000000000000041047ffffffffffffffffffc8ff6 <|
  consChunk 288 0x80000000000026245204186e80000000000716631c68f4657fffffffffffffffffff51b3 <|
  consChunk 288 0x800000000000004b193fa7de80000000000000b44bc2d3a6800000000000024212bb73d0 <|
  consChunk 288 0x80000000000000a118b8a49e80000000000000006193c4038000000000000016753ef15c <|
  consChunk 288 0x8000000000000002f1adcda48000000000000004cd09a60e800000000000000eb60b04cd <|
  consChunk 288 0x8000000000000000017ccce3800000000000000063a91d4d800000000000000053b91f28 <|
  consChunk 288 0x800000000000000019af306580000000000000001ec2573e8000000000000000379a401c <|
  consChunk 288 0x800000000000000001fe7e2b80000000000000006304ed25800000000000000005b3ad7d <|
  consChunk 288 0x80000000000000001b75fefc80000000000000000c225f4980000000000000007d2ca25e <|
  consChunk 288 0x8000000000000000000c3d8e8000000000000000124675c3800000000000000020e46a6d <|
  0x8000000000003eb9a8eca8d880000000000007be2e17538e8000000000000000039f9e39

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5840` pass. -/
theorem node5840_first : firstCheck 5840 node5840 = true := by
  cega

/-- The fields `13` to `24` of the node `5840` pass. -/
theorem node5840_second : fieldsCheck 13 12 5840 node5840 = true := by
  cega

/-- The stored value of the node `5841`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5841 : ℕ :=
  consChunk 288 0x8000000000000000001bf7d7800000000000000000561ada7ffffffffffffffffed566c2 <|
  consChunk 288 0x80000000000000000010127e7fffffffffffffffffe5e42f7fffffffffffffffffe3afef <|
  consChunk 288 0x7ffffffffffffffffff72c5e8000000000000000000ccb0c7ffffffffffffffffff23701 <|
  consChunk 288 0x80000000000000000004f7f47ffffffffffffffffffb27448000000000000000000a4d02 <|
  consChunk 288 0x7ffffffffffffffffffc11a27ffffffffffffffffffc6f9f800000000000000000051b8e <|
  consChunk 288 0x7ffffffffffffffffffead4c8000000000000000000470a280000000000000000000002b <|
  consChunk 288 0x7fffffffffffffffffff557a80000000000000000002cdc17ffffffffffffffffffdfd87 <|
  consChunk 288 0x7ffffffffffffffffffe2d417fffffffffffffffffffaa727ffffffffffffffffffd346a <|
  consChunk 288 0x80000000000025b1dce9379c800000000007017d01d7c4a87fffffffffffffffffffd149 <|
  consChunk 288 0x800000000000004a4f5570cb80000000000000b1f67c9772800000000000023bc298249a <|
  consChunk 288 0x800000000000009f4b0325578000000000000000568977ba8000000000000016188e2132 <|
  consChunk 288 0x8000000000000002e20b42798000000000000004bec971fb800000000000000e78de807c <|
  consChunk 288 0x8000000000000000017a7edd800000000000000060d990fe800000000000000052129b8f <|
  consChunk 288 0x80000000000000001911cb9f80000000000000001dbd706580000000000000003457928d <|
  consChunk 288 0x80000000000000000118ab4d800000000000000061e757db800000000000000004a432a3 <|
  consChunk 288 0x80000000000000001b026d7080000000000000000bdb9c1f80000000000000007afbe459 <|
  consChunk 288 0x8000000000000000000bd64c800000000000000011f523858000000000000000205a815b <|
  0x8000000000003e89d4376f3880000000000007b23ab2376180000000000000000395dbd1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5841` pass. -/
theorem node5841_first : firstCheck 5841 node5841 = true := by
  cega

/-- The fields `13` to `24` of the node `5841` pass. -/
theorem node5841_second : fieldsCheck 13 12 5841 node5841 = true := by
  cega

/-- The stored value of the node `5842`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5842 : ℕ :=
  consChunk 288 0x80000000000000000016da278000000000000000004ef0e77ffffffffffffffffee31534 <|
  consChunk 288 0x8000000000000000000c38a47fffffffffffffffffea41e87fffffffffffffffffe868ec <|
  consChunk 288 0x7ffffffffffffffffffa3b828000000000000000000b54717ffffffffffffffffff59c34 <|
  consChunk 288 0x8000000000000000000392087ffffffffffffffffffd4772800000000000000000078582 <|
  consChunk 288 0x7ffffffffffffffffffda22e7ffffffffffffffffffc7d8580000000000000000003418a <|
  consChunk 288 0x7fffffffffffffffffffce5980000000000000000003814980000000000000000000a87b <|
  consChunk 288 0x7ffffffffffffffffffec69180000000000000000001bab27ffffffffffffffffffe0127 <|
  consChunk 288 0x7ffffffffffffffffffe7e097fffffffffffffffffff18087ffffffffffffffffffdd471 <|
  consChunk 288 0x80000000000025406d933894800000000006ecb240ba3d60800000000000000000004d6c <|
  consChunk 288 0x8000000000000049a594396980000000000000afd4b32a8c8000000000000235a6ddd567 <|
  consChunk 288 0x800000000000009d80d8ac16800000000000000061bdb9fb8000000000000015dba4647e <|
  consChunk 288 0x8000000000000002dba28fa48000000000000004bdcfd7bb800000000000000e4fbc92b8 <|
  consChunk 288 0x800000000000000001955be7800000000000000064323793800000000000000053b66a18 <|
  consChunk 288 0x80000000000000001a2dc75480000000000000001d7d2650800000000000000035d1ad2d <|
  consChunk 288 0x80000000000000000266a615800000000000000060f222d4800000000000000005e70e52 <|
  consChunk 288 0x80000000000000001b1e804d80000000000000000c881249800000000000000079652d9b <|
  consChunk 288 0x8000000000000000000b71ef80000000000000001204c2018000000000000000203a7499 <|
  0x8000000000003e59de07ad2680000000000007a648cf0d7a8000000000000000038c2795

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5842` pass. -/
theorem node5842_first : firstCheck 5842 node5842 = true := by
  cega

/-- The fields `13` to `24` of the node `5842` pass. -/
theorem node5842_second : fieldsCheck 13 12 5842 node5842 = true := by
  cega

/-- The stored value of the node `5843`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5843 : ℕ :=
  consChunk 288 0x80000000000000000012c81d80000000000000000048e4d97ffffffffffffffffeef85e9 <|
  consChunk 288 0x8000000000000000000931087fffffffffffffffffedbf7f7fffffffffffffffffec3088 <|
  consChunk 288 0x7ffffffffffffffffffc9c6f8000000000000000000a216e7ffffffffffffffffff8473c <|
  consChunk 288 0x800000000000000000027a567ffffffffffffffffffeec16800000000000000000055805 <|
  consChunk 288 0x7ffffffffffffffffffed87f7ffffffffffffffffffc8e8780000000000000000001d15a <|
  consChunk 288 0x80000000000000000000ab8780000000000000000002c4078000000000000000000127a9 <|
  consChunk 288 0x7ffffffffffffffffffe5bbf80000000000000000000e5647ffffffffffffffffffe0798 <|
  consChunk 288 0x7ffffffffffffffffffebe907ffffffffffffffffffea9f57ffffffffffffffffffe52be <|
  consChunk 288 0x80000000000024d0318d290a800000000006d801c29d2ada80000000000000000000abc0 <|
  consChunk 288 0x800000000000004902d7cc5f80000000000000add75f669f800000000000022f8b15f9b1 <|
  consChunk 288 0x800000000000009bb60c75c180000000000000007803c0bb8000000000000015b18d7c8e <|
  consChunk 288 0x8000000000000002dadafc298000000000000004c242e41f800000000000000e333e2787 <|
  consChunk 288 0x800000000000000001b4414c80000000000000006a8e33d4800000000000000056e84895 <|
  consChunk 288 0x80000000000000001bfbd2ce80000000000000001dcb2d86800000000000000039ee9816 <|
  consChunk 288 0x800000000000000004d6049580000000000000006001ca978000000000000000087872ed <|
  consChunk 288 0x80000000000000001b8d2d0a80000000000000000d8b15fe8000000000000000784e930d <|
  consChunk 288 0x8000000000000000000b10678000000000000000124d27298000000000000000203dd12c <|
  0x8000000000003e29ae94a3a0800000000000079a52b95f278000000000000000038283c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5843` pass. -/
theorem node5843_first : firstCheck 5843 node5843 = true := by
  cega

/-- The fields `13` to `24` of the node `5843` pass. -/
theorem node5843_second : fieldsCheck 13 12 5843 node5843 = true := by
  cega

/-- The stored value of the node `5844`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5844 : ℕ :=
  consChunk 288 0x80000000000000000010688e80000000000000000044a0d97ffffffffffffffffefa1b33 <|
  consChunk 288 0x800000000000000000077fca7fffffffffffffffffefd1717fffffffffffffffffee7047 <|
  consChunk 288 0x7ffffffffffffffffffde133800000000000000000095b7d7ffffffffffffffffff9c2e2 <|
  consChunk 288 0x80000000000000000001e1e67fffffffffffffffffffc6e48000000000000000000425b0 <|
  consChunk 288 0x7fffffffffffffffffff7b6c7ffffffffffffffffffca53c800000000000000000010e1b <|
  consChunk 288 0x800000000000000000011998800000000000000000025836800000000000000000016393 <|
  consChunk 288 0x7ffffffffffffffffffe2c158000000000000000000075047ffffffffffffffffffe12f4 <|
  consChunk 288 0x7ffffffffffffffffffee4ab7ffffffffffffffffffe777b7ffffffffffffffffffe9a21 <|
  consChunk 288 0x8000000000002461303d3157800000000006c36ca4714bbb80000000000000000000d935 <|
  consChunk 288 0x8000000000000048439b1d5f80000000000000abdd80485280000000000002292fca7e94 <|
  consChunk 288 0x8000000000000099e68215f980000000000000008575a819800000000000001581335a41 <|
  consChunk 288 0x8000000000000002d82562ef8000000000000004bedf59d7800000000000000e13ca3d65 <|
  consChunk 288 0x800000000000000001bab06980000000000000006e1faf1680000000000000005881df55 <|
  consChunk 288 0x80000000000000001cd71dda80000000000000001e07b46c80000000000000003c8adbf7 <|
  consChunk 288 0x80000000000000000665147480000000000000005eef3be780000000000000000a3af987 <|
  consChunk 288 0x80000000000000001bc4c45a80000000000000000dfc4c9d8000000000000000774904d7 <|
  consChunk 288 0x8000000000000000000ab1a1800000000000000012726e438000000000000000200655a3 <|
  0x8000000000003df939205f4a800000000000078e55a963b780000000000000000378f1c7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5844` pass. -/
theorem node5844_first : firstCheck 5844 node5844 = true := by
  cega

/-- The fields `13` to `24` of the node `5844` pass. -/
theorem node5844_second : fieldsCheck 13 12 5844 node5844 = true := by
  cega

/-- The stored value of the node `5845`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5845 : ℕ :=
  consChunk 288 0x800000000000000000100063800000000000000000426b5d7fffffffffffffffff0294ab <|
  consChunk 288 0x800000000000000000075b917ffffffffffffffffff03e0e7fffffffffffffffffeee9d2 <|
  consChunk 288 0x7ffffffffffffffffffddc658000000000000000000913cb7ffffffffffffffffff9de9f <|
  consChunk 288 0x80000000000000000001dce97fffffffffffffffffffb77b8000000000000000000416bc <|
  consChunk 288 0x7fffffffffffffffffff734e7ffffffffffffffffffcc2b980000000000000000001139b <|
  consChunk 288 0x8000000000000000000106ab800000000000000000024aca80000000000000000001517b <|
  consChunk 288 0x7ffffffffffffffffffe41168000000000000000000079cc7ffffffffffffffffffe241c <|
  consChunk 288 0x7ffffffffffffffffffeec227ffffffffffffffffffe8a327ffffffffffffffffffea1d4 <|
  consChunk 288 0x80000000000023f36b75374f800000000006aef60d36006680000000000000000000cde6 <|
  consChunk 288 0x800000000000004755128cb280000000000000a9d334a577800000000000022277a009ce <|
  consChunk 288 0x80000000000000981090b83280000000000000007e03332a80000000000000153b4195c3 <|
  consChunk 288 0x8000000000000002ce76c92c8000000000000004ab836a7d800000000000000de73c23ae <|
  consChunk 288 0x800000000000000001a0131c80000000000000006b26cffa8000000000000000567e0490 <|
  consChunk 288 0x80000000000000001bd41aab80000000000000001db25b2780000000000000003af0c29f <|
  consChunk 288 0x800000000000000005ca17ce80000000000000005daf70c3800000000000000009b3f8f6 <|
  consChunk 288 0x80000000000000001b5c7f1380000000000000000d652d00800000000000000075f51009 <|
  consChunk 288 0x8000000000000000000a558d8000000000000000122e621480000000000000001f6e2bf3 <|
  0x8000000000003dc88563c792800000000000078252a14c858000000000000000036f711a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5845` pass. -/
theorem node5845_first : firstCheck 5845 node5845 = true := by
  cega

/-- The fields `13` to `24` of the node `5845` pass. -/
theorem node5845_second : fieldsCheck 13 12 5845 node5845 = true := by
  cega

/-- The stored value of the node `5846`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5846 : ℕ :=
  consChunk 288 0x8000000000000000001166f2800000000000000000421b2a7fffffffffffffffff091a52 <|
  consChunk 288 0x80000000000000000008a4497fffffffffffffffffef273d7fffffffffffffffffedc186 <|
  consChunk 288 0x7ffffffffffffffffffca8cf8000000000000000000940577ffffffffffffffffff8b6d5 <|
  consChunk 288 0x800000000000000000025f4c7ffffffffffffffffffed0de8000000000000000000513a9 <|
  consChunk 288 0x7ffffffffffffffffffece027ffffffffffffffffffce66980000000000000000001d1a4 <|
  consChunk 288 0x800000000000000000007d3e80000000000000000002942380000000000000000000f7d5 <|
  consChunk 288 0x7ffffffffffffffffffe951680000000000000000000ea447ffffffffffffffffffe3a8d <|
  consChunk 288 0x7ffffffffffffffffffed76a7ffffffffffffffffffedc6c7ffffffffffffffffffe6ef8 <|
  consChunk 288 0x8000000000002386f0e5de238000000000069aa28403d940800000000000000000008e71 <|
  consChunk 288 0x80000000000000464439e3ac80000000000000a7c33861e9800000000000021b7e588889 <|
  consChunk 288 0x800000000000009636460c2f8000000000000000676d22748000000000000014e7154cf2 <|
  consChunk 288 0x8000000000000002bf7f52b880000000000000048bccf914800000000000000db1716416 <|
  consChunk 288 0x80000000000000000176ae848000000000000000630505d9800000000000000051a02976 <|
  consChunk 288 0x80000000000000001981ea2480000000000000001cd595ea80000000000000003617b3c3 <|
  consChunk 288 0x80000000000000000383106780000000000000005c5c5f3680000000000000000743508e <|
  consChunk 288 0x80000000000000001a61aeb480000000000000000c222c4b80000000000000007454af7c <|
  consChunk 288 0x80000000000000000009fc1980000000000000001189a1dd80000000000000001ea817f7 <|
  0x8000000000003d97befe6e29800000000000077653b76c3680000000000000000365fcfc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5846` pass. -/
theorem node5846_first : firstCheck 5846 node5846 = true := by
  cega

/-- The fields `13` to `24` of the node `5846` pass. -/
theorem node5846_second : fieldsCheck 13 12 5846 node5846 = true := by
  cega

/-- The stored value of the node `5847`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5847 : ℕ :=
  consChunk 288 0x8000000000000000001412678000000000000000004323da7fffffffffffffffff0e30c8 <|
  consChunk 288 0x8000000000000000000aecf77fffffffffffffffffed001f7fffffffffffffffffeb7357 <|
  consChunk 288 0x7ffffffffffffffffffaa13d80000000000000000009befb7ffffffffffffffffff6ac1f <|
  consChunk 288 0x80000000000000000003406d7ffffffffffffffffffd53a580000000000000000006cc6f <|
  consChunk 288 0x7ffffffffffffffffffdbaac7ffffffffffffffffffd0e378000000000000000000310f9 <|
  consChunk 288 0x7fffffffffffffffffffa0f8800000000000000000031a5d800000000000000000006c4e <|
  consChunk 288 0x7fffffffffffffffffff14fc80000000000000000001a62b7ffffffffffffffffffe548f <|
  consChunk 288 0x7ffffffffffffffffffeaedd7fffffffffffffffffff5af37ffffffffffffffffffe1301 <|
  consChunk 288 0x800000000000231bc9f037b78000000000068676de35068a800000000000000000002a8a <|
  consChunk 288 0x80000000000000453480b5ed80000000000000a5cc1f8a7c800000000000021486fb2f96 <|
  consChunk 288 0x80000000000000945c823a368000000000000000546f478b80000000000000149bfe64e1 <|
  consChunk 288 0x8000000000000002b22071b080000000000000046c59bea3800000000000000d80a6ee41 <|
  consChunk 288 0x8000000000000000015c942d80000000000000005b23cc8480000000000000004cdb1d53 <|
  consChunk 288 0x800000000000000017770fa980000000000000001bfb8489800000000000000031d04189 <|
  consChunk 288 0x8000000000000000016dd93180000000000000005b1fe8d1800000000000000004d565d3 <|
  consChunk 288 0x8000000000000000194e7a9080000000000000000b179439800000000000000072c5fd5d <|
  consChunk 288 0x80000000000000000009a534800000000000000010d57aa280000000000000001e14e43a <|
  0x8000000000003d6779ea5403800000000000076a7e284b348000000000000000035c84b7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5847` pass. -/
theorem node5847_first : firstCheck 5847 node5847 = true := by
  cega

/-- The fields `13` to `24` of the node `5847` pass. -/
theorem node5847_second : fieldsCheck 13 12 5847 node5847 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
