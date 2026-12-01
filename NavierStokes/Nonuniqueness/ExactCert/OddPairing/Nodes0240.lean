/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0228
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1920` to `1927` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1920` to `1927`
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

* `node1920` to `node1927`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1920_first`, `_second` to `node1927_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1920`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1920 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff7c70800000000000000000008ab77fffffffffffffffffff8d2c <|
  consChunk 288 0x7fffffffffffffffffffa085800000000000000000005676800000000000000000004df6 <|
  consChunk 288 0x8000000000000000000062747fffffffffffffffffffe9408000000000000000000054be <|
  consChunk 288 0x7fffffffffffffffffffd6ac8000000000000000000045af7fffffffffffffffffffaf61 <|
  consChunk 288 0x8000000000000000000032ac7ffffffffffffffffffff32e7fffffffffffffffffffc53b <|
  consChunk 288 0x800000000000000000002c647fffffffffffffffffffe93a800000000000000000001cfb <|
  consChunk 288 0x7fffffffffffffffffffe4ce7fffffffffffffffffffde697ffffffffffffffffffff77a <|
  consChunk 288 0x8000000000000000000005d07fffffffffffffffffffe617800000000000000000001091 <|
  consChunk 288 0x80000000000000005db0553c800000000000000057730c7480000000000000000000159c <|
  consChunk 288 0x8000000000000000339172118000000000000000404274558000000000000000559c5e8a <|
  consChunk 288 0x800000000000000003e736d380000000000000001fcb80b580000000000000002b100f80 <|
  consChunk 288 0x80000000000000000c1a2e348000000000000000134af6e980000000000000001a1ccaff <|
  consChunk 288 0x800000000000000000375ab5800000000000000008932a628000000000000000049b5e54 <|
  consChunk 288 0x8000000000000000029ba4d0800000000000000000e34325800000000000000006693704 <|
  consChunk 288 0x800000000000000003118b9b8000000000000000004b61a7800000000000000003086db2 <|
  consChunk 288 0x800000000000000000b2e378800000000000000001808d7f800000000000000000a7184f <|
  consChunk 288 0x8000000000000000000022ca800000000000000000767f39800000000000000000b38844 <|
  0x80000000000001cc08d3a3a58000000000000002af49ee9b80000000000000012302f707

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1920` pass. -/
theorem node1920_first : firstCheck 1920 node1920 = true := by
  cega

/-- The fields `13` to `24` of the node `1920` pass. -/
theorem node1920_second : fieldsCheck 13 12 1920 node1920 = true := by
  cega

/-- The stored value of the node `1921`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1921 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff491c8000000000000000000043c27fffffffffffffffffffce32 <|
  consChunk 288 0x7fffffffffffffffffff777f8000000000000000000082cb800000000000000000007efd <|
  consChunk 288 0x8000000000000000000083777fffffffffffffffffffdbc08000000000000000000078ff <|
  consChunk 288 0x7fffffffffffffffffffc7d5800000000000000000005d0c7fffffffffffffffffff91e1 <|
  consChunk 288 0x8000000000000000000043c07ffffffffffffffffffff3257fffffffffffffffffffb121 <|
  consChunk 288 0x8000000000000000000038eb7fffffffffffffffffffdf7a800000000000000000002466 <|
  consChunk 288 0x7fffffffffffffffffffde5c7fffffffffffffffffffd2a97ffffffffffffffffffff750 <|
  consChunk 288 0x8000000000000000000009167fffffffffffffffffffdf8a80000000000000000000171a <|
  consChunk 288 0x8000000000000000937e87588000000000000000863db50d800000000000000000001b05 <|
  consChunk 288 0x800000000000000052f9c56880000000000000006690c8e88000000000000000875d2dee <|
  consChunk 288 0x80000000000000000663f50380000000000000003405883d800000000000000045eeacf4 <|
  consChunk 288 0x80000000000000001448ba2a8000000000000000202bdd0b80000000000000002b2e6f79 <|
  consChunk 288 0x8000000000000000004edd9680000000000000000e7426cc800000000000000007c426ed <|
  consChunk 288 0x800000000000000004323bcb8000000000000000019cb0a280000000000000000ac1d8e3 <|
  consChunk 288 0x80000000000000000520d07f8000000000000000006ae3e880000000000000000542973d <|
  consChunk 288 0x8000000000000000014460518000000000000000025aa347800000000000000001336e60 <|
  consChunk 288 0x800000000000000000002073800000000000000000d79c138000000000000000010b2a48 <|
  0x80000000000001f39806228f8000000000000002b9f423db8000000000000001150e3e4d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1921` pass. -/
theorem node1921_first : firstCheck 1921 node1921 = true := by
  cega

/-- The fields `13` to `24` of the node `1921` pass. -/
theorem node1921_second : fieldsCheck 13 12 1921 node1921 = true := by
  cega

/-- The stored value of the node `1922`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1922 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff4cae8000000000000000000035cc7fffffffffffffffffffd9fa <|
  consChunk 288 0x7fffffffffffffffffff79ee80000000000000000000812c800000000000000000007e6a <|
  consChunk 288 0x8000000000000000000080597fffffffffffffffffffdbeb8000000000000000000076ba <|
  consChunk 288 0x7fffffffffffffffffffc925800000000000000000005ab57fffffffffffffffffff9447 <|
  consChunk 288 0x8000000000000000000042137ffffffffffffffffffff3e77fffffffffffffffffffb30a <|
  consChunk 288 0x8000000000000000000037487fffffffffffffffffffe00b80000000000000000000233c <|
  consChunk 288 0x7fffffffffffffffffffdf7b7fffffffffffffffffffd3c37ffffffffffffffffffff7cf <|
  consChunk 288 0x8000000000000000000009027fffffffffffffffffffe09a8000000000000000000016ad <|
  consChunk 288 0x8000000000000000907531d68000000000000000821f5cb6800000000000000000001a31 <|
  consChunk 288 0x800000000000000052d515ff8000000000000000659d6aff800000000000000085119df1 <|
  consChunk 288 0x80000000000000000676ca46800000000000000034c6436180000000000000004659de36 <|
  consChunk 288 0x800000000000000014f0c7c280000000000000002104587f80000000000000002bfdd46c <|
  consChunk 288 0x80000000000000000046955d80000000000000000efb485e8000000000000000080956bd <|
  consChunk 288 0x8000000000000000042fc186800000000000000001c219e280000000000000000b1c44c7 <|
  consChunk 288 0x8000000000000000054af3798000000000000000005f101e8000000000000000058f1968 <|
  consChunk 288 0x800000000000000001635fcd8000000000000000024bfefd800000000000000001521707 <|
  consChunk 288 0x800000000000000000001e3e800000000000000000eb3d9c800000000000000000f92879 <|
  0x8000000000000208ec2c20a58000000000000002bb49ae4e80000000000000010b40da7a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1922` pass. -/
theorem node1922_first : firstCheck 1922 node1922 = true := by
  cega

/-- The fields `13` to `24` of the node `1922` pass. -/
theorem node1922_second : fieldsCheck 13 12 1922 node1922 = true := by
  cega

/-- The stored value of the node `1923`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1923 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff81e5800000000000000000005b7b7fffffffffffffffffffb597 <|
  consChunk 288 0x7fffffffffffffffffffa3ab8000000000000000000055fe8000000000000000000050f7 <|
  consChunk 288 0x800000000000000000005c937fffffffffffffffffffe87480000000000000000000519f <|
  consChunk 288 0x7fffffffffffffffffffd90c8000000000000000000041247fffffffffffffffffffb385 <|
  consChunk 288 0x800000000000000000002f6f7ffffffffffffffffffff5607fffffffffffffffffffc8d9 <|
  consChunk 288 0x8000000000000000000028d77fffffffffffffffffffe9f1800000000000000000001a53 <|
  consChunk 288 0x7fffffffffffffffffffe76d7fffffffffffffffffffe07b7ffffffffffffffffffff8e7 <|
  consChunk 288 0x8000000000000000000005e77fffffffffffffffffffe88b800000000000000000000ff3 <|
  consChunk 288 0x8000000000000000572880b980000000000000004ea383318000000000000000000013ba <|
  consChunk 288 0x80000000000000003361084580000000000000003e47accc800000000000000050b54e49 <|
  consChunk 288 0x8000000000000000041027d08000000000000000218fe5ba80000000000000002c172da8 <|
  consChunk 288 0x80000000000000000d9445d98000000000000000152f471c80000000000000001be8798d <|
  consChunk 288 0x8000000000000000002556ac800000000000000009c212608000000000000000053518f7 <|
  consChunk 288 0x80000000000000000297839380000000000000000135a474800000000000000007344415 <|
  consChunk 288 0x800000000000000003710ac980000000000000000031a5a0800000000000000003b1bf98 <|
  consChunk 288 0x800000000000000000f7ad17800000000000000001610aec800000000000000000ea88c8 <|
  consChunk 288 0x800000000000000000001c29800000000000000000a17b668000000000000000008c88cf <|
  0x80000000000001e5e3367ca88000000000000002af9d631b800000000000000106936734

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1923` pass. -/
theorem node1923_first : firstCheck 1923 node1923 = true := by
  cega

/-- The fields `13` to `24` of the node `1923` pass. -/
theorem node1923_second : fieldsCheck 13 12 1923 node1923 = true := by
  cega

/-- The stored value of the node `1924`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1924 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffd93d80000000000000000000a4fc7fffffffffffffffffff6fe2 <|
  consChunk 288 0x7fffffffffffffffffffe86f800000000000000000000e36800000000000000000000498 <|
  consChunk 288 0x80000000000000000000225e7ffffffffffffffffffffd8380000000000000000000148d <|
  consChunk 288 0x7ffffffffffffffffffff2f580000000000000000000179e7fffffffffffffffffffe699 <|
  consChunk 288 0x8000000000000000000011257ffffffffffffffffffff7537fffffffffffffffffffec56 <|
  consChunk 288 0x80000000000000000000119b7ffffffffffffffffffffa42800000000000000000000c1d <|
  consChunk 288 0x7ffffffffffffffffffff40d7ffffffffffffffffffff5307ffffffffffffffffffffa64 <|
  consChunk 288 0x8000000000000000000000b47ffffffffffffffffffff5348000000000000000000004e3 <|
  consChunk 288 0x800000000000000016f7f1be8000000000000000166cd2bb800000000000000000000965 <|
  consChunk 288 0x80000000000000000ebb9aa0800000000000000011219a3e80000000000000001599f60c <|
  consChunk 288 0x8000000000000000012ad32780000000000000000a69955780000000000000000cf99776 <|
  consChunk 288 0x80000000000000000456798980000000000000000680f0a18000000000000000083d5724 <|
  consChunk 288 0x8000000000000000000684e98000000000000000032372e0800000000000000001a10055 <|
  consChunk 288 0x800000000000000000bc029c8000000000000000006c4f8b8000000000000000024b329b <|
  consChunk 288 0x8000000000000000011f335d80000000000000000008110980000000000000000137e72a <|
  consChunk 288 0x8000000000000000005bc62f8000000000000000005c13c180000000000000000052fe34 <|
  consChunk 288 0x800000000000000000001a33800000000000000000376f818000000000000000001f2e61 <|
  0x80000000000001bb14d52c7f80000000000000029fadce6e80000000000000010397c056

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1924` pass. -/
theorem node1924_first : firstCheck 1924 node1924 = true := by
  cega

/-- The fields `13` to `24` of the node `1924` pass. -/
theorem node1924_second : fieldsCheck 13 12 1924 node1924 = true := by
  cega

/-- The stored value of the node `1925`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1925 : ℕ :=
  consChunk 288 0x800000000000000000003cf280000000000000000000fc1c7fffffffffffffffffff1da3 <|
  consChunk 288 0x8000000000000000000037047fffffffffffffffffffbc037ffffffffffffffffffface7 <|
  consChunk 288 0x7fffffffffffffffffffe0108000000000000000000015b27fffffffffffffffffffcec7 <|
  consChunk 288 0x80000000000000000000107a7fffffffffffffffffffe8558000000000000000000020dd <|
  consChunk 288 0x7fffffffffffffffffffeea57ffffffffffffffffffff96e8000000000000000000014c7 <|
  consChunk 288 0x7ffffffffffffffffffff735800000000000000000000ce77ffffffffffffffffffffc02 <|
  consChunk 288 0x800000000000000000000257800000000000000000000cc97ffffffffffffffffffffc01 <|
  consChunk 288 0x7ffffffffffffffffffffabe80000000000000000000038b7ffffffffffffffffffff840 <|
  consChunk 288 0x80000000000000000501697080000000000000000806e3d57ffffffffffffffffffffdac <|
  consChunk 288 0x800000000000000003543b42800000000000000003931500800000000000000004af8867 <|
  consChunk 288 0x8000000000000000002a50058000000000000000029fbf46800000000000000002dc7207 <|
  consChunk 288 0x800000000000000000e9284e80000000000000000129360880000000000000000142b747 <|
  consChunk 288 0x8000000000000000000387b5800000000000000000a21c33800000000000000000454008 <|
  consChunk 288 0x80000000000000000027a3ea8000000000000000000d357b800000000000000000773824 <|
  consChunk 288 0x80000000000000000044ea87800000000000000000049f0e800000000000000000301842 <|
  consChunk 288 0x80000000000000000011da32800000000000000000151b68800000000000000000092894 <|
  consChunk 288 0x80000000000000000000185a80000000000000000004c2de8000000000000000000bc2fd <|
  0x80000000000001c0ba0b7f3a8000000000000002aff8defe8000000000000000f4a93b9a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1925` pass. -/
theorem node1925_first : firstCheck 1925 node1925 = true := by
  cega

/-- The fields `13` to `24` of the node `1925` pass. -/
theorem node1925_second : fieldsCheck 13 12 1925 node1925 = true := by
  cega

/-- The stored value of the node `1926`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1926 : ℕ :=
  consChunk 288 0x8000000000000000000096208000000000000000000149757ffffffffffffffffffed4b7 <|
  consChunk 288 0x800000000000000000007d4b7fffffffffffffffffff72877fffffffffffffffffff5e86 <|
  consChunk 288 0x7fffffffffffffffffffa4bb800000000000000000002b527fffffffffffffffffff905e <|
  consChunk 288 0x800000000000000000002add7fffffffffffffffffffbe03800000000000000000005502 <|
  consChunk 288 0x7fffffffffffffffffffcfc47ffffffffffffffffffffb588000000000000000000038fc <|
  consChunk 288 0x7fffffffffffffffffffdf91800000000000000000001d937fffffffffffffffffffed98 <|
  consChunk 288 0x800000000000000000000f248000000000000000000021e77ffffffffffffffffffffd78 <|
  consChunk 288 0x7ffffffffffffffffffff5698000000000000000000010637fffffffffffffffffffecf2 <|
  consChunk 288 0x8000000000000000305a0e7f80000000000000002f892a0b7ffffffffffffffffffff32b <|
  consChunk 288 0x80000000000000001acf0df18000000000000000210246e580000000000000002c2ca9cd <|
  consChunk 288 0x800000000000000001e33168800000000000000010d34d968000000000000000164ccebb <|
  consChunk 288 0x80000000000000000631fd92800000000000000009a55f1680000000000000000ccbc19b <|
  consChunk 288 0x8000000000000000001ee2348000000000000000045b9fa3800000000000000002457950 <|
  consChunk 288 0x8000000000000000015764d780000000000000000067a422800000000000000003437e3e <|
  consChunk 288 0x8000000000000000019ba6918000000000000000002a40a0800000000000000001777306 <|
  consChunk 288 0x800000000000000000582b00800000000000000000c7ccdd8000000000000000004a7909 <|
  consChunk 288 0x80000000000000000000169d80000000000000000033695980000000000000000062f798 <|
  0x80000000000001c09ed6da508000000000000002b239d98a8000000000000000eb518ecc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1926` pass. -/
theorem node1926_first : firstCheck 1926 node1926 = true := by
  cega

/-- The fields `13` to `24` of the node `1926` pass. -/
theorem node1926_second : fieldsCheck 13 12 1926 node1926 = true := by
  cega

/-- The stored value of the node `1927`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1927 : ℕ :=
  consChunk 288 0x80000000000000000000d1c78000000000000000000179997ffffffffffffffffffea73e <|
  consChunk 288 0x80000000000000000000ac3b7fffffffffffffffffff41a57fffffffffffffffffff2a94 <|
  consChunk 288 0x7fffffffffffffffffff7ce28000000000000000000039aa7fffffffffffffffffff66a6 <|
  consChunk 288 0x800000000000000000003c8b7fffffffffffffffffffa1908000000000000000000077fe <|
  consChunk 288 0x7fffffffffffffffffffbb037ffffffffffffffffffffcc8800000000000000000005154 <|
  consChunk 288 0x7fffffffffffffffffffcf998000000000000000000028b47fffffffffffffffffffe3d9 <|
  consChunk 288 0x8000000000000000000017d38000000000000000000030187ffffffffffffffffffffe8c <|
  consChunk 288 0x7ffffffffffffffffffff1e08000000000000000000019177fffffffffffffffffffe560 <|
  consChunk 288 0x80000000000000007597b8bf80000000000000006ca17aa47fffffffffffffffffffec0b <|
  consChunk 288 0x800000000000000042095cd1800000000000000051670fec80000000000000006bcf1e7b <|
  consChunk 288 0x800000000000000004ec065c8000000000000000297a0b2380000000000000003774ea66 <|
  consChunk 288 0x80000000000000000fe4658a8000000000000000190a00808000000000000000216a0d08 <|
  consChunk 288 0x800000000000000000421f9380000000000000000b481aea800000000000000005ffc619 <|
  consChunk 288 0x80000000000000000353777980000000000000000131ae3f8000000000000000086912f9 <|
  consChunk 288 0x8000000000000000040d0e6c8000000000000000005a1a6d80000000000000000402fe19 <|
  consChunk 288 0x800000000000000000f58a75800000000000000001e228b2800000000000000000e175c9 <|
  consChunk 288 0x8000000000000000000014fa8000000000000000009d1589800000000000000000dda42a <|
  0x80000000000001e162694cf780000000000000029b55aad38000000000000000eac4ad80

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1927` pass. -/
theorem node1927_first : firstCheck 1927 node1927 = true := by
  cega

/-- The fields `13` to `24` of the node `1927` pass. -/
theorem node1927_second : fieldsCheck 13 12 1927 node1927 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
