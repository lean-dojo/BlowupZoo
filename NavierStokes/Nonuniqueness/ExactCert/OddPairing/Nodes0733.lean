/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0721
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5864` to `5871` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5864` to `5871`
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

* `node5864` to `node5871`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5864_first`, `_second` to `node5871_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5864`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5864 : ℕ :=
  consChunk 288 0x800000000000000000127e6e8000000000000000002b87067fffffffffffffffff73f3df <|
  consChunk 288 0x8000000000000000000bed6e7fffffffffffffffffef572a7fffffffffffffffffee2089 <|
  consChunk 288 0x7ffffffffffffffffff81f5f800000000000000000072b737ffffffffffffffffff59158 <|
  consChunk 288 0x80000000000000000003ffa77ffffffffffffffffffaf67e800000000000000000081d24 <|
  consChunk 288 0x7ffffffffffffffffffc267f7ffffffffffffffffffe892680000000000000000004bd47 <|
  consChunk 288 0x7ffffffffffffffffffdd194800000000000000000031ae87fffffffffffffffffff07d2 <|
  consChunk 288 0x800000000000000000008f7880000000000000000002b2ab7fffffffffffffffffff336e <|
  consChunk 288 0x7ffffffffffffffffffed3d280000000000000000000baef7ffffffffffffffffffdffd6 <|
  consChunk 288 0x8000000000001c62285ed57980000000000545e2cb5b0fd47fffffffffffffffffff38a4 <|
  consChunk 288 0x800000000000003805b3247f8000000000000086bdd872c680000000000001ae2d825753 <|
  consChunk 288 0x8000000000000077cee04f0480000000000000007bcb683f80000000000000110c2371e6 <|
  consChunk 288 0x8000000000000002487169a78000000000000003a7aa80d2800000000000000b291d3dc4 <|
  consChunk 288 0x80000000000000000161c66c800000000000000055c7d930800000000000000044346509 <|
  consChunk 288 0x800000000000000016afeb4c800000000000000018c177ff8000000000000000344d2137 <|
  consChunk 288 0x80000000000000000624a23d800000000000000049ebc92c800000000000000008c74aad <|
  consChunk 288 0x80000000000000001531c65180000000000000000b1c444980000000000000005eeffa73 <|
  consChunk 288 0x8000000000000000000531f380000000000000000e238d718000000000000000199c4b90 <|
  0x8000000000003a1fe014b21880000000000006a2e83d2191800000000000000002c38b54

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5864` pass. -/
theorem node5864_first : firstCheck 5864 node5864 = true := by
  cega

/-- The fields `13` to `24` of the node `5864` pass. -/
theorem node5864_second : fieldsCheck 13 12 5864 node5864 = true := by
  cega

/-- The stored value of the node `5865`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5865 : ℕ :=
  consChunk 288 0x80000000000000000011accf80000000000000000029bc0a7fffffffffffffffff792600 <|
  consChunk 288 0x8000000000000000000b610a7ffffffffffffffffff0119f7fffffffffffffffffeeea8c <|
  consChunk 288 0x7ffffffffffffffffff8819580000000000000000006df317ffffffffffffffffff60b5d <|
  consChunk 288 0x80000000000000000003cf467ffffffffffffffffffb35e780000000000000000007bcac <|
  consChunk 288 0x7ffffffffffffffffffc56617ffffffffffffffffffe96e6800000000000000000048342 <|
  consChunk 288 0x7ffffffffffffffffffdeee080000000000000000002f6e67fffffffffffffffffff1683 <|
  consChunk 288 0x80000000000000000000856680000000000000000002918e7fffffffffffffffffff3acc <|
  consChunk 288 0x7ffffffffffffffffffee10f80000000000000000000af8b7ffffffffffffffffffe173b <|
  consChunk 288 0x8000000000001c030922c93e8000000000053451044657827fffffffffffffffffff43d8 <|
  consChunk 288 0x8000000000000037461ee1fe8000000000000084e0db96ec80000000000001a896c9d706 <|
  consChunk 288 0x8000000000000076420dd3068000000000000000730f1d558000000000000010c5e5a74e <|
  consChunk 288 0x80000000000000023ddc9c588000000000000003991a4d02800000000000000afc3087de <|
  consChunk 288 0x800000000000000001483c84800000000000000053681292800000000000000042b02fc5 <|
  consChunk 288 0x800000000000000015d7c3458000000000000000185219af80000000000000003250c221 <|
  consChunk 288 0x8000000000000000058323fc800000000000000048d87c49800000000000000008472b58 <|
  consChunk 288 0x800000000000000014e7ff5880000000000000000a96fd7580000000000000005d988235 <|
  consChunk 288 0x80000000000000000004ffe680000000000000000df1532e80000000000000001908603e <|
  0x80000000000039ecf3b0be1d80000000000006972dcb9960800000000000000002bb0ce5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5865` pass. -/
theorem node5865_first : firstCheck 5865 node5865 = true := by
  cega

/-- The fields `13` to `24` of the node `5865` pass. -/
theorem node5865_second : fieldsCheck 13 12 5865 node5865 = true := by
  cega

/-- The stored value of the node `5866`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5866 : ℕ :=
  consChunk 288 0x8000000000000000000fa4a080000000000000000026bc1f7fffffffffffffffff7f5cb9 <|
  consChunk 288 0x80000000000000000009de057ffffffffffffffffff1cf587ffffffffffffffffff0cc01 <|
  consChunk 288 0x7ffffffffffffffffff9b1a58000000000000000000646917ffffffffffffffffff76036 <|
  consChunk 288 0x8000000000000000000343207ffffffffffffffffffc081580000000000000000006a6bc <|
  consChunk 288 0x7ffffffffffffffffffcf1597ffffffffffffffffffe9f5c80000000000000000003cba3 <|
  consChunk 288 0x7ffffffffffffffffffe5d608000000000000000000298707fffffffffffffffffff5675 <|
  consChunk 288 0x800000000000000000004fc48000000000000000000227167fffffffffffffffffff3df3 <|
  consChunk 288 0x7fffffffffffffffffff012f8000000000000000000078517ffffffffffffffffffe5622 <|
  consChunk 288 0x8000000000001ba3cf852d0880000000000522e1909c5d5c7fffffffffffffffffff72e4 <|
  consChunk 288 0x80000000000000367a9223c98000000000000082d6dffa4580000000000001a309da6dea <|
  consChunk 288 0x8000000000000074bb789c178000000000000000599e92f3800000000000001065170bb6 <|
  consChunk 288 0x80000000000000022b8307fc80000000000000038241d001800000000000000abe037f9a <|
  consChunk 288 0x8000000000000000012065e380000000000000004ca292d680000000000000003ee1ddc4 <|
  consChunk 288 0x800000000000000013d9ddb98000000000000000172cc69a80000000000000002c90bf90 <|
  consChunk 288 0x8000000000000000033b5446800000000000000047b5ca4b800000000000000005fa2a97 <|
  consChunk 288 0x80000000000000001435a5378000000000000000097766dd80000000000000005ba08f7b <|
  consChunk 288 0x80000000000000000004cf7180000000000000000d778ec48000000000000000182c5d3f <|
  0x80000000000039b9f1acc716800000000000068b790274ca800000000000000002b29a73

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5866` pass. -/
theorem node5866_first : firstCheck 5866 node5866 = true := by
  cega

/-- The fields `13` to `24` of the node `5866` pass. -/
theorem node5866_second : fieldsCheck 13 12 5866 node5866 = true := by
  cega

/-- The stored value of the node `5867`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5867 : ℕ :=
  consChunk 288 0x8000000000000000000cc94b80000000000000000022ec217fffffffffffffffff863a51 <|
  consChunk 288 0x80000000000000000007b3067ffffffffffffffffff43d4f7ffffffffffffffffff36b84 <|
  consChunk 288 0x7ffffffffffffffffffb6e04800000000000000000057a2c7ffffffffffffffffff94a2b <|
  consChunk 288 0x8000000000000000000278867ffffffffffffffffffd3e65800000000000000000051518 <|
  consChunk 288 0x7ffffffffffffffffffdd5607ffffffffffffffffffea40d80000000000000000002be4e <|
  consChunk 288 0x7fffffffffffffffffff03548000000000000000000212337fffffffffffffffffffb802 <|
  consChunk 288 0x7ffffffffffffffffffffc61800000000000000000018a8f7fffffffffffffffffff3e24 <|
  consChunk 288 0x7fffffffffffffffffff2e298000000000000000000023237ffffffffffffffffffeaff1 <|
  consChunk 288 0x8000000000001b44d8b33928800000000005118ff8e0fcba7fffffffffffffffffffba6f <|
  consChunk 288 0x8000000000000035bd9575e48000000000000080ccb8e830800000000000019daa0e5063 <|
  consChunk 288 0x80000000000000733b2ce7b8800000000000000042eed655800000000000001005d4742e <|
  consChunk 288 0x8000000000000002194cade780000000000000036e3d0053800000000000000a7ffcb79f <|
  consChunk 288 0x800000000000000001081ca2800000000000000046a1fe7080000000000000003b8a623a <|
  consChunk 288 0x8000000000000000123d4c3a800000000000000015ef0f47800000000000000027195107 <|
  consChunk 288 0x8000000000000000012d3e07800000000000000046ab8775800000000000000003c7bca8 <|
  consChunk 288 0x8000000000000000138806da8000000000000000089b5ca580000000000000005984bb58 <|
  consChunk 288 0x80000000000000000004a08a80000000000000000d002bde80000000000000001770d370 <|
  0x8000000000003987954c8a20800000000000067ff46ee031800000000000000002aa22be

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5867` pass. -/
theorem node5867_first : firstCheck 5867 node5867 = true := by
  cega

/-- The fields `13` to `24` of the node `5867` pass. -/
theorem node5867_second : fieldsCheck 13 12 5867 node5867 = true := by
  cega

/-- The stored value of the node `5868`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5868 : ℕ :=
  consChunk 288 0x80000000000000000009a8b48000000000000000001edc607fffffffffffffffff8d387d <|
  consChunk 288 0x8000000000000000000550577ffffffffffffffffff6e4f87ffffffffffffffffff6495a <|
  consChunk 288 0x7ffffffffffffffffffd5927800000000000000000049d2b7ffffffffffffffffffb65ac <|
  consChunk 288 0x8000000000000000000199487ffffffffffffffffffe9646800000000000000000035a42 <|
  consChunk 288 0x7ffffffffffffffffffed1df7ffffffffffffffffffea72680000000000000000001943e <|
  consChunk 288 0x7fffffffffffffffffffbbfb800000000000000000017ed78000000000000000000024dc <|
  consChunk 288 0x7fffffffffffffffffff9ee780000000000000000000dd3e7fffffffffffffffffff3d2b <|
  consChunk 288 0x7fffffffffffffffffff5f5d7fffffffffffffffffffc3cd7fffffffffffffffffff12aa <|
  consChunk 288 0x8000000000001ae6918ce447800000000005005897c81ec7800000000000000000000a47 <|
  consChunk 288 0x800000000000003522f62b1b800000000000007eea9d71d980000000000001988bc32216 <|
  consChunk 288 0x8000000000000071c04a871180000000000000003febb868800000000000000fc101ce84 <|
  consChunk 288 0x80000000000000020e997e12800000000000000366a7fe80800000000000000a521d3cc5 <|
  consChunk 288 0x80000000000000000110c4f380000000000000004614b88280000000000000003b2488de <|
  consChunk 288 0x800000000000000012415f4080000000000000001541c606800000000000000025a2f2a4 <|
  consChunk 288 0x8000000000000000010aabf4800000000000000045cfe9ba800000000000000003868112 <|
  consChunk 288 0x80000000000000001350e28b800000000000000008ad1884800000000000000057d009ee <|
  consChunk 288 0x80000000000000000004732880000000000000000cd8332c8000000000000000171f24bc <|
  0x80000000000039558c3c58e880000000000006748d0b2099800000000000000002a1ad89

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5868` pass. -/
theorem node5868_first : firstCheck 5868 node5868 = true := by
  cega

/-- The fields `13` to `24` of the node `5868` pass. -/
theorem node5868_second : fieldsCheck 13 12 5868 node5868 = true := by
  cega

/-- The stored value of the node `5869`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5869 : ℕ :=
  consChunk 288 0x80000000000000000006db018000000000000000001b27c77fffffffffffffffff93c718 <|
  consChunk 288 0x800000000000000000032e697ffffffffffffffffff947287ffffffffffffffffff8dc76 <|
  consChunk 288 0x7fffffffffffffffffff0eca80000000000000000003d54f7ffffffffffffffffffd47ec <|
  consChunk 288 0x80000000000000000000d22e7fffffffffffffffffffc85580000000000000000001cebb <|
  consChunk 288 0x7fffffffffffffffffffb2bd7ffffffffffffffffffeaaff800000000000000000008a92 <|
  consChunk 288 0x800000000000000000005fec80000000000000000000faf3800000000000000000008522 <|
  consChunk 288 0x7fffffffffffffffffff4c688000000000000000000042d27fffffffffffffffffff3cf1 <|
  consChunk 288 0x7fffffffffffffffffff8b897fffffffffffffffffff6f857fffffffffffffffffff6b01 <|
  consChunk 288 0x8000000000001a89449c0c2d800000000004ef39486d121b80000000000000000000510f <|
  consChunk 288 0x8000000000000034a3ff8257800000000000007d389b1cd080000000000001939799b88e <|
  consChunk 288 0x800000000000007047f802fb80000000000000005140c4fc800000000000000f9995fe80 <|
  consChunk 288 0x80000000000000020c8cbc0280000000000000036b16027a800000000000000a36fee90d <|
  consChunk 288 0x80000000000000000130e50880000000000000004b344ad580000000000000003dc43322 <|
  consChunk 288 0x800000000000000013cfda8080000000000000001554b964800000000000000028953ecf <|
  consChunk 288 0x800000000000000002f0e96280000000000000004514882c8000000000000000057463ef <|
  consChunk 288 0x800000000000000013a2d714800000000000000009941919800000000000000056b51ce5 <|
  consChunk 288 0x80000000000000000004474080000000000000000d0cd75a800000000000000017285e4d <|
  0x8000000000003923542a841b8000000000000669258cb6aa800000000000000002994734

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5869` pass. -/
theorem node5869_first : firstCheck 5869 node5869 = true := by
  cega

/-- The fields `13` to `24` of the node `5869` pass. -/
theorem node5869_second : fieldsCheck 13 12 5869 node5869 = true := by
  cega

/-- The stored value of the node `5870`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5870 : ℕ :=
  consChunk 288 0x80000000000000000004e1658000000000000000001852027fffffffffffffffff996bc3 <|
  consChunk 288 0x80000000000000000001b3857ffffffffffffffffffaf7df7ffffffffffffffffffab061 <|
  consChunk 288 0x8000000000000000000039c88000000000000000000342ae7ffffffffffffffffffe962e <|
  consChunk 288 0x8000000000000000000049388000000000000000000097f380000000000000000000bdb3 <|
  consChunk 288 0x800000000000000000004bb87ffffffffffffffffffeb1947fffffffffffffffffffd538 <|
  consChunk 288 0x80000000000000000000cdae800000000000000000009ece80000000000000000000c492 <|
  consChunk 288 0x7fffffffffffffffffff16c57fffffffffffffffffffd99d7fffffffffffffffffff3f17 <|
  consChunk 288 0x7fffffffffffffffffffaad07fffffffffffffffffff384f7fffffffffffffffffffa88f <|
  consChunk 288 0x8000000000001a2d0c706c86800000000004de31d98e870d800000000000000000008006 <|
  consChunk 288 0x8000000000000034216efe12800000000000007b9de8eee6800000000000018e9187e4bb <|
  consChunk 288 0x800000000000006ecdf89f7780000000000000006709db30800000000000000f7c10765f <|
  consChunk 288 0x80000000000000020d815917800000000000000370c81f21800000000000000a22eea9b2 <|
  consChunk 288 0x8000000000000000014bcb2f80000000000000005178505e800000000000000040efd98c <|
  consChunk 288 0x8000000000000000158869b7800000000000000015becd1a80000000000000002cc6bb5d <|
  consChunk 288 0x8000000000000000054ff866800000000000000044516faa800000000000000007ffc397 <|
  consChunk 288 0x8000000000000000141bf7b180000000000000000a86464e800000000000000055f1695e <|
  consChunk 288 0x800000000000000000041cc880000000000000000d5cf3da800000000000000017351e92 <|
  0x80000000000038f0d469ce06800000000000065db890bf1e80000000000000000290f19a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5870` pass. -/
theorem node5870_first : firstCheck 5870 node5870 = true := by
  cega

/-- The fields `13` to `24` of the node `5870` pass. -/
theorem node5870_second : fieldsCheck 13 12 5870 node5870 = true := by
  cega

/-- The stored value of the node `5871`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5871 : ℕ :=
  consChunk 288 0x800000000000000000040b2180000000000000000016abf17fffffffffffffffff9ddbae <|
  consChunk 288 0x800000000000000000011e747ffffffffffffffffffbb4d47ffffffffffffffffffb7d94 <|
  consChunk 288 0x80000000000000000000a5e980000000000000000002f8fc7fffffffffffffffffff18c0 <|
  consChunk 288 0x8000000000000000000015ad80000000000000000000dfec800000000000000000005554 <|
  consChunk 288 0x8000000000000000000081a77ffffffffffffffffffebc207fffffffffffffffffff9417 <|
  consChunk 288 0x80000000000000000000f0b880000000000000000000794d80000000000000000000d6c7 <|
  consChunk 288 0x7fffffffffffffffffff08f27fffffffffffffffffffb43e7fffffffffffffffffff449e <|
  consChunk 288 0x7fffffffffffffffffffb85b7fffffffffffffffffff29337fffffffffffffffffffc142 <|
  consChunk 288 0x80000000000019d1eb32b9e5800000000004cd442a966ba6800000000000000000008e1c <|
  consChunk 288 0x80000000000000337a4e28d38000000000000079fa60f75e8000000000000189408bc180 <|
  consChunk 288 0x800000000000006d4ecacd1480000000000000006e203016800000000000000f50226a84 <|
  consChunk 288 0x80000000000000020a04f0d680000000000000036b03d1e1800000000000000a069bbf23 <|
  consChunk 288 0x80000000000000000148ff1a8000000000000000533b000d80000000000000004198eaf6 <|
  consChunk 288 0x800000000000000015dd70a9800000000000000015db20d680000000000000002e2a12f0 <|
  consChunk 288 0x80000000000000000633dfb28000000000000000436558df8000000000000000090fb214 <|
  consChunk 288 0x800000000000000014317d8b80000000000000000aabe53a8000000000000000550f60ef <|
  consChunk 288 0x80000000000000000003f3b580000000000000000d6bbc73800000000000000016f0ab6d <|
  0x80000000000038bdff8c037980000000000006524348c8f580000000000000000288adf7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5871` pass. -/
theorem node5871_first : firstCheck 5871 node5871 = true := by
  cega

/-- The fields `13` to `24` of the node `5871` pass. -/
theorem node5871_second : fieldsCheck 13 12 5871 node5871 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
