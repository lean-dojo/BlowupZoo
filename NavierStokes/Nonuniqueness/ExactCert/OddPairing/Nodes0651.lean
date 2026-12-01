/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0639
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5208` to `5215` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5208` to `5215`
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

* `node5208` to `node5215`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5208_first`, `_second` to `node5215_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5208`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5208 : ℕ :=
  consChunk 288 0x8000000000000028554c1c4a80000000000000bd9234058e7ffffffffffffee7368988c8 <|
  consChunk 288 0x800000000000001be6a2c2c57fffffffffffffd4ac7cc99d7fffffffffffffcab793911b <|
  consChunk 288 0x7ffffffffffffff026cff23f800000000000001088443a497fffffffffffffe70e5602d4 <|
  consChunk 288 0x80000000000000088607de1e7ffffffffffffff8daebd6f880000000000000120076f522 <|
  consChunk 288 0x7ffffffffffffffafc8d5a777ffffffffffffff973be075080000000000000099994c0df <|
  consChunk 288 0x7ffffffffffffffd1640fdb680000000000000086fa07e0d7fffffffffffffffdb7da03b <|
  consChunk 288 0x7fffffffffffffffa6e4e38d800000000000000325a003c07ffffffffffffffbf193286d <|
  consChunk 288 0x7ffffffffffffffd88f62efb7ffffffffffffffee8db42287ffffffffffffffa3b07d697 <|
  consChunk 288 0x800000000015d4715f2a504580000000026bf9a01b4682f2800000000000000063fdaf80 <|
  consChunk 288 0x8000000000001a443b8729e880000000000115b99124486480000000000060b2ca7b3e65 <|
  consChunk 288 0x80000000000028b6f313e46380000000000019e36c9cd7818000000000004be316fd246e <|
  consChunk 288 0x8000000000000a01495ea085800000000000061d68b88738800000000000209d02869e70 <|
  consChunk 288 0x80000000000001856249a30180000000000004af1f5d88ae80000000000000b9a2bf7db9 <|
  consChunk 288 0x8000000000000249b62cb2018000000000000007b325630680000000000004d99800a199 <|
  consChunk 288 0x800000000000028bbe094a798000000000000185a6383cbf800000000000018be163db5f <|
  consChunk 288 0x8000000000000018682fb74c800000000000021d9044f27b8000000000000099bf3d303e <|
  consChunk 288 0x80000000000000159dc6a92b800000000000008f1ea0b0198000000000000148c6095ac1 <|
  0x800000000000dae5618d27a78000000000007348b64ec7a5800000000000000059a080f5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5208` pass. -/
theorem node5208_first : firstCheck 5208 node5208 = true := by
  cega

/-- The fields `13` to `24` of the node `5208` pass. -/
theorem node5208_second : fieldsCheck 13 12 5208 node5208 = true := by
  cega

/-- The stored value of the node `5209`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5209 : ℕ :=
  consChunk 288 0x80000000000000277bbe92a580000000000000b9e7becfa57ffffffffffffeec17133936 <|
  consChunk 288 0x800000000000001b6f3562d77fffffffffffffd594cbad027fffffffffffffcbae7278eb <|
  consChunk 288 0x7ffffffffffffff067f482a9800000000000001050a58c5e7fffffffffffffe7a19fa5db <|
  consChunk 288 0x80000000000000085969a3877ffffffffffffff8e8c5ff64800000000000001196cf9b38 <|
  consChunk 288 0x7ffffffffffffffafbe2e7ed7ffffffffffffff9974ceeeb800000000000000955ffb159 <|
  consChunk 288 0x7ffffffffffffffd31b990828000000000000008391b60647fffffffffffffffde3bbca8 <|
  consChunk 288 0x7fffffffffffffff9e6cc05480000000000000032b4dc7d17ffffffffffffffc0a04d35f <|
  consChunk 288 0x7ffffffffffffffd88aea5c77ffffffffffffffef0cd286a7ffffffffffffffa65fbd553 <|
  consChunk 288 0x8000000000159e6c0789d59c800000000267c0591899bcdf800000000000000059b14476 <|
  consChunk 288 0x800000000000194e72b5830d80000000000111e75e3b11ae8000000000005ef5d9ee8936 <|
  consChunk 288 0x800000000000282bb77d681380000000000018dbb38702538000000000004ab1960f39c7 <|
  consChunk 288 0x80000000000009cb1c6f5e8980000000000005c199f52641800000000000202315461493 <|
  consChunk 288 0x800000000000017ae00d77bb8000000000000452bb76ff4f80000000000000b106e39a60 <|
  consChunk 288 0x80000000000002240e248e7e8000000000000007241412d38000000000000495564e7c9c <|
  consChunk 288 0x8000000000000255b0380384800000000000017afd47c950800000000000016719c22593 <|
  consChunk 288 0x800000000000001796b5224780000000000001f2f222346c800000000000008b80907a0d <|
  consChunk 288 0x8000000000000015313ab93d8000000000000081eddc887180000000000001347048d2ff <|
  0x800000000000da6c43a288ab80000000000072a6ecf8723980000000000000005927c3a2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5209` pass. -/
theorem node5209_first : firstCheck 5209 node5209 = true := by
  cega

/-- The fields `13` to `24` of the node `5209` pass. -/
theorem node5209_second : fieldsCheck 13 12 5209 node5209 = true := by
  cega

/-- The stored value of the node `5210`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5210 : ℕ :=
  consChunk 288 0x8000000000000026a6f2562b80000000000000b64f3e12527ffffffffffffef0ddca329a <|
  consChunk 288 0x800000000000001af8940d547fffffffffffffd6780f63747fffffffffffffcca1eb6dd6 <|
  consChunk 288 0x7ffffffffffffff0a91c0b218000000000000010191febe27fffffffffffffe831734b6e <|
  consChunk 288 0x80000000000000082dbd123e7ffffffffffffff8f7e64ab880000000000000112f9e07d2 <|
  consChunk 288 0x7ffffffffffffffafca5d8707ffffffffffffff9b9eabe2f80000000000000091436cc72 <|
  consChunk 288 0x7ffffffffffffffd4c73f3858000000000000008041a8a277fffffffffffffffe0f1235b <|
  consChunk 288 0x7fffffffffffffff9657914280000000000000032fd7f6d67ffffffffffffffc21ca7822 <|
  consChunk 288 0x7ffffffffffffffd88e980157ffffffffffffffef84a01257ffffffffffffffa8fa1bf94 <|
  consChunk 288 0x80000000001568f46f101f9c8000000002638cc795aa6ca680000000000000004ff42c20 <|
  consChunk 288 0x8000000000001867d57eed3e8000000000010e2678d8944c8000000000005d5220d43bdd <|
  consChunk 288 0x80000000000027a69f8c998a80000000000017e470433dbe8000000000004986c7bbe903 <|
  consChunk 288 0x80000000000009976b7e8118800000000000056cc5b5df3a8000000000001fac0d5b51ed <|
  consChunk 288 0x8000000000000170c2783dba80000000000003fd469d61fa80000000000000a93b15deca <|
  consChunk 288 0x80000000000002011ef6956f8000000000000006ab792c428000000000000455aa2e7fa4 <|
  consChunk 288 0x80000000000002235dcbcde98000000000000170bcd97f6780000000000001451c106fe5 <|
  consChunk 288 0x8000000000000016d3e0e0e880000000000001cb54b50c52800000000000007e5720b6fc <|
  consChunk 288 0x8000000000000014c713691a800000000000007591a56288800000000000012179ce1cf0 <|
  0x800000000000d9f329d98290800000000000720617348ed5800000000000000058b0576c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5210` pass. -/
theorem node5210_first : firstCheck 5210 node5210 = true := by
  cega

/-- The fields `13` to `24` of the node `5210` pass. -/
theorem node5210_second : fieldsCheck 13 12 5210 node5210 = true := by
  cega

/-- The stored value of the node `5211`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5211 : ℕ :=
  consChunk 288 0x8000000000000025d65c46c180000000000000b2c7d3209a7ffffffffffffef58bb5623f <|
  consChunk 288 0x800000000000001a826651617fffffffffffffd756c377707fffffffffffffcd9273f811 <|
  consChunk 288 0x7ffffffffffffff0ea8a4ca0800000000000000fe19043047fffffffffffffe8be31a5a6 <|
  consChunk 288 0x800000000000000802d8f5c87ffffffffffffff90874ee548000000000000010ca92f606 <|
  consChunk 288 0x7ffffffffffffffafef509b57ffffffffffffff9db9c08908000000000000008d40741ed <|
  consChunk 288 0x7ffffffffffffffd668bf0b38000000000000007d08115eb7fffffffffffffffe3af61cb <|
  consChunk 288 0x7fffffffffffffff8e97ce36800000000000000333274bc17ffffffffffffffc38e4cc4e <|
  consChunk 288 0x7ffffffffffffffd89ad1b187ffffffffffffffeff4608e77ffffffffffffffab80c4032 <|
  consChunk 288 0x8000000000153424c0fb147b80000000025f5e959100089d800000000000000046d2d3fd <|
  consChunk 288 0x8000000000001791ad47c53b8000000000010a7d26e6dd918000000000005bc97a48fe16 <|
  consChunk 288 0x800000000000272741d896fc80000000000016fe924423948000000000004865ba76ffa0 <|
  consChunk 288 0x8000000000000966b5690b12800000000000051f3a30adb48000000000001f39835582e3 <|
  consChunk 288 0x800000000000016701fbda3f80000000000003aec87de75280000000000000a24c7d630d <|
  consChunk 288 0x80000000000001e0e668ddce8000000000000006442f561c800000000000041a9e9b33c7 <|
  consChunk 288 0x80000000000001f4b5a3a4088000000000000166e03a6ad48000000000000125e275f7d7 <|
  consChunk 288 0x800000000000001619c87f7b80000000000001a6aae7a9cf80000000000000723b4bb718 <|
  consChunk 288 0x80000000000000145f41894a8000000000000069fee050d2800000000000010fda99f34d <|
  0x800000000000d97af986f4e5800000000000716647bf8b938000000000000000583a2786

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5211` pass. -/
theorem node5211_first : firstCheck 5211 node5211 = true := by
  cega

/-- The fields `13` to `24` of the node `5211` pass. -/
theorem node5211_second : fieldsCheck 13 12 5211 node5211 = true := by
  cega

/-- The stored value of the node `5212`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5212 : ℕ :=
  consChunk 288 0x800000000000002509cf2c3780000000000000af5101467f7ffffffffffffefa217f2a13 <|
  consChunk 288 0x800000000000001a0c9dffbb7fffffffffffffd83114c95a7fffffffffffffce802d4f92 <|
  consChunk 288 0x7ffffffffffffff12c44c94b800000000000000fa9eb5ed67fffffffffffffe947fa2b60 <|
  consChunk 288 0x8000000000000007d8af6e357ffffffffffffff91a6d22f380000000000000106794bb29 <|
  consChunk 288 0x7ffffffffffffffb02cea3497ffffffffffffff9fc66f994800000000000000895630f82 <|
  consChunk 288 0x7ffffffffffffffd8005641380000000000000079e43b1517fffffffffffffffe679651d <|
  consChunk 288 0x7fffffffffffffff872ca8af8000000000000003353a87de7ffffffffffffffc4f560ff1 <|
  consChunk 288 0x7ffffffffffffffd8afa8c5a7fffffffffffffff05c2cc6d7ffffffffffffffadf41ea2a <|
  consChunk 288 0x8000000000150007ed37fb5280000000025b35aef83a24fa80000000000000003e4f044e <|
  consChunk 288 0x80000000000016cc326b803180000000000106ee52985eb68000000000005a5c5277a7ff <|
  consChunk 288 0x80000000000026ad6e803fd3800000000000162a052a8c74800000000000474ff5987d61 <|
  consChunk 288 0x8000000000000939410570b580000000000004d8dd91a8718000000000001ecc4607076e <|
  consChunk 288 0x800000000000015d9867655080000000000003670d7df122800000000000009c38302ede <|
  consChunk 288 0x80000000000001c34da34b0a8000000000000005e9eadbd080000000000003e436709fae <|
  consChunk 288 0x80000000000001c9abbbc60b800000000000015d639701dc80000000000001095524e0eb <|
  consChunk 288 0x8000000000000015656616e28000000000000184db306478800000000000006721e09845 <|
  consChunk 288 0x8000000000000013f9b6560d800000000000005f2fe5287780000000000000ff8af1b248 <|
  0x800000000000d9039b347b0780000000000070c7e132e6fd800000000000000057c4e10d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5212` pass. -/
theorem node5212_first : firstCheck 5212 node5212 = true := by
  cega

/-- The fields `13` to `24` of the node `5212` pass. -/
theorem node5212_second : fieldsCheck 13 12 5212 node5212 = true := by
  cega

/-- The stored value of the node `5213`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5213 : ℕ :=
  consChunk 288 0x8000000000000024417b64a280000000000000abeaaee0657ffffffffffffefe9f75e7bb <|
  consChunk 288 0x800000000000001997771fa37fffffffffffffd906e18af97fffffffffffffcf6ae3dbfc <|
  consChunk 288 0x7ffffffffffffff16e132c5f800000000000000f723e648b7fffffffffffffe9ceaaf418 <|
  consChunk 288 0x8000000000000007af4dd1497ffffffffffffff92d9d7476800000000000001006bf993d <|
  consChunk 288 0x7ffffffffffffffb0810142d7ffffffffffffffa1c5349d0800000000000000858611d13 <|
  consChunk 288 0x7ffffffffffffffd98cc6fdb80000000000000076d6892417fffffffffffffffe943a32c <|
  consChunk 288 0x7fffffffffffffff8021d39380000000000000033626b3807ffffffffffffffc65221511 <|
  consChunk 288 0x7ffffffffffffffd8ccd66c77fffffffffffffff0bceff417ffffffffffffffb053d5cb8 <|
  consChunk 288 0x800000000014cc97e6d07b5380000000025712477cbca09d8000000000000000365fbd9f <|
  consChunk 288 0x80000000000016166bd0584e8000000000010378f97cc89880000000000059096515f0f4 <|
  consChunk 288 0x80000000000026392b6510d98000000000001565a077562c800000000000464528e25805 <|
  consChunk 288 0x800000000000090f05ec0fe580000000000004992aa7d4078000000000001e6430831bcb <|
  consChunk 288 0x8000000000000154812193ed8000000000000325a870a3d28000000000000096e988646f <|
  consChunk 288 0x80000000000001a8290d8ca7800000000000000599e7825680000000000003b25d3b6ba5 <|
  consChunk 288 0x80000000000001a231180f3d800000000000015444222a5b80000000000000ef4be43559 <|
  consChunk 288 0x8000000000000014b6e0053f8000000000000165bfc10d63800000000000005cfd30483a <|
  consChunk 288 0x80000000000000139663740d8000000000000055238367e880000000000000f0816ef79b <|
  0x800000000000d88bd9397ffc800000000000702ac4d704f18000000000000000575095c6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5213` pass. -/
theorem node5213_first : firstCheck 5213 node5213 = true := by
  cega

/-- The fields `13` to `24` of the node `5213` pass. -/
theorem node5213_second : fieldsCheck 13 12 5213 node5213 = true := by
  cega

/-- The stored value of the node `5214`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5214 : ℕ :=
  consChunk 288 0x80000000000000237dda8ec880000000000000a8951227a17fffffffffffff03059fa343 <|
  consChunk 288 0x800000000000001923682ff97fffffffffffffd9d7ca06fb7fffffffffffffd052209666 <|
  consChunk 288 0x7ffffffffffffff1af8cd263800000000000000f3aaa4a9d7fffffffffffffea51eea535 <|
  consChunk 288 0x800000000000000786d6c14b7ffffffffffffff941b1808f800000000000000fa85a77f6 <|
  consChunk 288 0x7ffffffffffffffb0e7ce5d07ffffffffffffffa3b69dcaa80000000000000081d355262 <|
  consChunk 288 0x7ffffffffffffffdb0badafe80000000000000073e039cde7fffffffffffffffebf762d9 <|
  consChunk 288 0x7fffffffffffffff798c828880000000000000033612be837ffffffffffffffc7a4df6e5 <|
  consChunk 288 0x7ffffffffffffffd8f1c97787fffffffffffffff11838b947ffffffffffffffb29f0098d <|
  consChunk 288 0x80000000001499bf972415b8800000000252f4d0e0e4713c80000000000000002ef35bd6 <|
  consChunk 288 0x800000000000156e4c5bde1b80000000000100187683b20e80000000000057cdd947939f <|
  consChunk 288 0x80000000000025caa47d21b980000000000014af4d2055c08000000000004543408bb395 <|
  consChunk 288 0x80000000000008e7a576665e800000000000045f400bcc148000000000001e0031e74088 <|
  consChunk 288 0x800000000000014bb92553a380000000000002e9fdbc995080000000000000923b4de76f <|
  consChunk 288 0x800000000000018f3c45c765800000000000000552bf955e8000000000000384dcf0958f <|
  consChunk 288 0x800000000000017e2c504897800000000000014b8016b45080000000000000d791bdf5d4 <|
  consChunk 288 0x800000000000001410c91bd980000000000001492928ec8d8000000000000053be0eee0d <|
  consChunk 288 0x8000000000000013353aed18800000000000004bdae5e3d880000000000000e2b1b4cfbf <|
  0x800000000000d8153b9d7f088000000000006f8f447b4233800000000000000056dcffff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5214` pass. -/
theorem node5214_first : firstCheck 5214 node5214 = true := by
  cega

/-- The fields `13` to `24` of the node `5214` pass. -/
theorem node5214_second : fieldsCheck 13 12 5214 node5214 = true := by
  cega

/-- The stored value of the node `5215`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5215 : ℕ :=
  consChunk 288 0x8000000000000022bf8bd75e80000000000000a5508dfe857fffffffffffff0753dc5ccd <|
  consChunk 288 0x8000000000000018b10641157fffffffffffffdaa34e5df97fffffffffffffd1354861a1 <|
  consChunk 288 0x7ffffffffffffff1f030650d800000000000000f035b5bf17fffffffffffffead155400a <|
  consChunk 288 0x80000000000000075f77d63e7ffffffffffffff95642f650800000000000000f4cc29b09 <|
  consChunk 288 0x7ffffffffffffffb15cadcd87ffffffffffffffa59b41bd28000000000000007e42275de <|
  consChunk 288 0x7ffffffffffffffdc7a162478000000000000007102f9e227fffffffffffffffee7861e4 <|
  consChunk 288 0x7fffffffffffffff738651468000000000000003352f7cf97ffffffffffffffc8edf9184 <|
  consChunk 288 0x7ffffffffffffffd91dc28b67fffffffffffffff16fe83cb7ffffffffffffffb4d46fa51 <|
  consChunk 288 0x80000000001467601111613b80000000024edde3f5dfd0f3800000000000000027f38103 <|
  consChunk 288 0x80000000000014d10bb859a9800000000000fcc59a14176680000000000056a5b8627a06 <|
  consChunk 288 0x80000000000025621491e43180000000000014045bcb51868000000000004446ddb0c301 <|
  consChunk 288 0x80000000000008c277c26522800000000000042a00e2ac718000000000001d9e88d7cd85 <|
  consChunk 288 0x80000000000001433ec3e4e480000000000002b356860036800000000000008dfc40a900 <|
  consChunk 288 0x800000000000017841791e1d800000000000000513bfa92e800000000000035b5c44b4d3 <|
  consChunk 288 0x800000000000015d7526dcc180000000000001431693526480000000000000c1ea78285a <|
  consChunk 288 0x800000000000001376c247ae800000000000012ee2d8c28a800000000000004b54b759a7 <|
  consChunk 288 0x8000000000000012d62f2d008000000000000043570626d280000000000000d60c1b1254 <|
  0x800000000000d79ec9584fb78000000000006ef486bc35ba8000000000000000566ac307

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5215` pass. -/
theorem node5215_first : firstCheck 5215 node5215 = true := by
  cega

/-- The fields `13` to `24` of the node `5215` pass. -/
theorem node5215_second : fieldsCheck 13 12 5215 node5215 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
