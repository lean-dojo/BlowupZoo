/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0179
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1528` to `1535` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1528` to `1535`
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

* `node1528` to `node1535`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1528_first`, `_second` to `node1535_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1528`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1528 : ℕ :=
  consChunk 288 0x80000000000000002cfccec28000000000000000f3a89dee7fffffffffffffff26f0be2a <|
  consChunk 288 0x800000000000000024a255b87fffffffffffffffce30e3d07fffffffffffffffbb8fa562 <|
  consChunk 288 0x7fffffffffffffffeaab6c59800000000000000013a0e3de7fffffffffffffffe3299cbd <|
  consChunk 288 0x80000000000000000a2761157ffffffffffffffff50b66d68000000000000000145fbb1d <|
  consChunk 288 0x7ffffffffffffffff7a007057ffffffffffffffff853b7de80000000000000000a26fe5f <|
  consChunk 288 0x7ffffffffffffffffd6052e080000000000000000937fd5d7fffffffffffffffffd79092 <|
  consChunk 288 0x7ffffffffffffffffef81326800000000000000005a21a107ffffffffffffffffb5358f4 <|
  consChunk 288 0x7ffffffffffffffffbec42ba7ffffffffffffffffee82f0f7ffffffffffffffffa25ba91 <|
  consChunk 288 0x80000000000000009c93797280000000000000008d96d3a27fffffffffffffffffbfda00 <|
  consChunk 288 0x80000000000000005ad1d7c080000000000000006e7c730880000000000000009077653b <|
  consChunk 288 0x800000000000000006f0499580000000000000003ab8c48780000000000000004d43615e <|
  consChunk 288 0x80000000000000001728de2a8000000000000000240f0f7b80000000000000002f925019 <|
  consChunk 288 0x8000000000000000004c06c480000000000000001089242c800000000000000008c3118e <|
  consChunk 288 0x80000000000000000491b2e1800000000000000001e9a59280000000000000000c427ea0 <|
  consChunk 288 0x800000000000000005e7d11680000000000000000066779d800000000000000006139972 <|
  consChunk 288 0x8000000000000000018ca8b08000000000000000027e9e448000000000000000016eb922 <|
  consChunk 288 0x8000000000000000191ffc67800000000000000000fd276e80000000000000000110a412 <|
  0x800000000000022c0d964e988000000000000181bd5e23c28000000000000001a70625d6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1528` pass. -/
theorem node1528_first : firstCheck 1528 node1528 = true := by
  cega

/-- The fields `13` to `24` of the node `1528` pass. -/
theorem node1528_second : fieldsCheck 13 12 1528 node1528 = true := by
  cega

/-- The stored value of the node `1529`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1529 : ℕ :=
  consChunk 288 0x80000000000000002c54dd328000000000000000eff0b8ab7fffffffffffffff2a40e9ab <|
  consChunk 288 0x800000000000000024196f2f7fffffffffffffffceed62287fffffffffffffffbc94e9bf <|
  consChunk 288 0x7fffffffffffffffeaf95fc380000000000000001355d83d7fffffffffffffffe3948ba2 <|
  consChunk 288 0x80000000000000000a0201ff7ffffffffffffffff53220bf80000000000000001414fb6f <|
  consChunk 288 0x7ffffffffffffffff7bdc59e7ffffffffffffffff872248c80000000000000000a02deb6 <|
  consChunk 288 0x7ffffffffffffffffd6834cb8000000000000000091569837fffffffffffffffffd6ca84 <|
  consChunk 288 0x7ffffffffffffffffefd62dd8000000000000000058e2f737ffffffffffffffffb65e4cc <|
  consChunk 288 0x7ffffffffffffffffbfbb7137ffffffffffffffffeedceab7ffffffffffffffffa3b96ab <|
  consChunk 288 0x8000000000000000762f67b380000000000000006967568a7fffffffffffffffffbfc4a2 <|
  consChunk 288 0x800000000000000049377b40800000000000000056f0a0dc80000000000000006ecf91a1 <|
  consChunk 288 0x800000000000000005e56246800000000000000031b502c580000000000000003fcfee4a <|
  consChunk 288 0x800000000000000014a7d4b280000000000000001fb2602580000000000000002906e851 <|
  consChunk 288 0x80000000000000000025fb6c80000000000000000eebd185800000000000000007e3aba6 <|
  consChunk 288 0x800000000000000003adab16800000000000000001f9357a80000000000000000af395fb <|
  consChunk 288 0x800000000000000005419998800000000000000000311a32800000000000000005ca5af9 <|
  consChunk 288 0x8000000000000000019b084d800000000000000001dca27880000000000000000181f479 <|
  consChunk 288 0x800000000000000018bcbf02800000000000000001077f6f800000000000000000a9467a <|
  0x800000000000022e3c95da3f800000000000017ea7c530a68000000000000001a72216ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1529` pass. -/
theorem node1529_first : firstCheck 1529 node1529 = true := by
  cega

/-- The fields `13` to `24` of the node `1529` pass. -/
theorem node1529_second : fieldsCheck 13 12 1529 node1529 = true := by
  cega

/-- The stored value of the node `1530`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1530 : ℕ :=
  consChunk 288 0x80000000000000002b8165f48000000000000000ec17bd0d7fffffffffffffff2db07dc9 <|
  consChunk 288 0x8000000000000000236e18f47fffffffffffffffcfcd9c427fffffffffffffffbdbfd6e9 <|
  consChunk 288 0x7fffffffffffffffeb648a5f8000000000000000130074477fffffffffffffffe41e40ea <|
  consChunk 288 0x800000000000000009cfa6ce7ffffffffffffffff56deee2800000000000000013b0880f <|
  consChunk 288 0x7ffffffffffffffff7eadfbc7ffffffffffffffff88f62f3800000000000000009ccc2ae <|
  consChunk 288 0x7ffffffffffffffffd7be970800000000000000008eab0127fffffffffffffffffdd435b <|
  consChunk 288 0x7ffffffffffffffffefc3a598000000000000000056fc0107ffffffffffffffffb778cfe <|
  consChunk 288 0x7ffffffffffffffffc0db5cc7ffffffffffffffffeece9c97ffffffffffffffffa56f9d9 <|
  consChunk 288 0x80000000000000003a355e3180000000000000003325d0277fffffffffffffffffc4f85a <|
  consChunk 288 0x8000000000000000272b960980000000000000002d0e28a4800000000000000037aa5a6d <|
  consChunk 288 0x8000000000000000034bc30980000000000000001c4449ad80000000000000002310e7b4 <|
  consChunk 288 0x80000000000000000c426c608000000000000000126d1f848000000000000000174c2673 <|
  consChunk 288 0x800000000000000000072cdd800000000000000008f09220800000000000000004adf1ae <|
  consChunk 288 0x800000000000000001f551008000000000000000014cad498000000000000000068031bc <|
  consChunk 288 0x8000000000000000032302818000000000000000000722a88000000000000000039b064d <|
  consChunk 288 0x80000000000000000113ed88800000000000000000e77240800000000000000001015bfa <|
  consChunk 288 0x8000000000000000185af39b800000000000000000adb1c18000000000000000003dd290 <|
  0x800000000000020236c75a79800000000000017bb442ca298000000000000001a71e6016

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1530` pass. -/
theorem node1530_first : firstCheck 1530 node1530 = true := by
  cega

/-- The fields `13` to `24` of the node `1530` pass. -/
theorem node1530_second : fieldsCheck 13 12 1530 node1530 = true := by
  cega

/-- The stored value of the node `1531`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1531 : ℕ :=
  consChunk 288 0x80000000000000002a8b9cb28000000000000000e826c8467fffffffffffffff3136d745 <|
  consChunk 288 0x800000000000000022a79d387fffffffffffffffd0c9e22b7fffffffffffffffbf08335f <|
  consChunk 288 0x7fffffffffffffffebe6cf87800000000000000012a2fc507fffffffffffffffe4c043d7 <|
  consChunk 288 0x800000000000000009930db87ffffffffffffffff5ba748280000000000000001337bea2 <|
  consChunk 288 0x7ffffffffffffffff82427dd7ffffffffffffffff8ab9d37800000000000000009886046 <|
  consChunk 288 0x7ffffffffffffffffd99073c800000000000000008b98c9e7fffffffffffffffffe97eb7 <|
  consChunk 288 0x7ffffffffffffffffef5e9b680000000000000000548f6867ffffffffffffffffb88754e <|
  consChunk 288 0x7ffffffffffffffffc21b4d97ffffffffffffffffee6d04d7ffffffffffffffffa76b985 <|
  consChunk 288 0x8000000000000000197a8451800000000000000016fcee817fffffffffffffffffce6291 <|
  consChunk 288 0x800000000000000010521571800000000000000012e97c3b800000000000000017eba49b <|
  consChunk 288 0x800000000000000001443f4b80000000000000000bc0682a80000000000000000e5b4fe5 <|
  consChunk 288 0x800000000000000004c858d78000000000000000070b1b26800000000000000008d9b3c2 <|
  consChunk 288 0x80000000000000000008cb31800000000000000003722db4800000000000000001bf0649 <|
  consChunk 288 0x800000000000000000cea457800000000000000000710dd4800000000000000002851f89 <|
  consChunk 288 0x80000000000000000143316c8000000000000000000ac76f8000000000000000014d2a16 <|
  consChunk 288 0x800000000000000000652af6800000000000000000669d17800000000000000000563283 <|
  consChunk 288 0x800000000000000017fa94f5800000000000000000396c9a800000000000000000256417 <|
  0x800000000000020332419fa48000000000000178d6dded168000000000000001a707a60d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1531` pass. -/
theorem node1531_first : firstCheck 1531 node1531 = true := by
  cega

/-- The fields `13` to `24` of the node `1531` pass. -/
theorem node1531_second : fieldsCheck 13 12 1531 node1531 = true := by
  cega

/-- The stored value of the node `1532`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1532 : ℕ :=
  consChunk 288 0x800000000000000029848a7b8000000000000000e42f00417fffffffffffffff34c3de89 <|
  consChunk 288 0x800000000000000021d37b8f7fffffffffffffffd1d3f4f57fffffffffffffffc05eb13b <|
  consChunk 288 0x7fffffffffffffffec74e87b80000000000000001241a8b57fffffffffffffffe56e990a <|
  consChunk 288 0x8000000000000000095141157ffffffffffffffff60fa62e800000000000000012b48da3 <|
  consChunk 288 0x7ffffffffffffffff863c0657ffffffffffffffff8c71cf28000000000000000093c9518 <|
  consChunk 288 0x7ffffffffffffffffdbb1cdb8000000000000000088533ff7ffffffffffffffffff8c6b5 <|
  consChunk 288 0x7ffffffffffffffffeecd61c8000000000000000051dd5077ffffffffffffffffb98dbbb <|
  consChunk 288 0x7ffffffffffffffffc36b0a37ffffffffffffffffedde9ae7ffffffffffffffffa98abd2 <|
  consChunk 288 0x80000000000000002e7be0d980000000000000002baf73cd7fffffffffffffffffda0ae4 <|
  consChunk 288 0x8000000000000000171dace580000000000000001dad50d280000000000000002945fa18 <|
  consChunk 288 0x80000000000000000178136680000000000000000d758c7c8000000000000000126a413e <|
  consChunk 288 0x80000000000000000446fdd7800000000000000006cad4c0800000000000000009761a63 <|
  consChunk 288 0x800000000000000000296aac800000000000000002e41ebc80000000000000000179bb59 <|
  consChunk 288 0x80000000000000000128184280000000000000000019e12a8000000000000000023bdb24 <|
  consChunk 288 0x80000000000000000125639680000000000000000038d665800000000000000000c11fad <|
  consChunk 288 0x8000000000000000001ce9eb800000000000000000c245ae8000000000000000000c9450 <|
  consChunk 288 0x8000000000000000179b9de38000000000000000000a153080000000000000000072ff10 <|
  0x8000000000000204051515618000000000000175f9e0dd1b8000000000000001a6f5fec7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1532` pass. -/
theorem node1532_first : firstCheck 1532 node1532 = true := by
  cega

/-- The fields `13` to `24` of the node `1532` pass. -/
theorem node1532_second : fieldsCheck 13 12 1532 node1532 = true := by
  cega

/-- The stored value of the node `1533`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1533 : ℕ :=
  consChunk 288 0x800000000000000028813dd68000000000000000e045b3aa7fffffffffffffff3843a992 <|
  consChunk 288 0x80000000000000002102638d7fffffffffffffffd2da376d7fffffffffffffffc1b05c6f <|
  consChunk 288 0x7fffffffffffffffed00e9e8800000000000000011e1b3a77fffffffffffffffe61a70d8 <|
  consChunk 288 0x8000000000000000091076d77ffffffffffffffff6639620800000000000000012333baa <|
  consChunk 288 0x7ffffffffffffffff8a26b517ffffffffffffffff8e23b2d800000000000000008f1dd68 <|
  consChunk 288 0x7ffffffffffffffffddcaf44800000000000000008519c9680000000000000000007c6d2 <|
  consChunk 288 0x7ffffffffffffffffee3f0f6800000000000000004f34fe97ffffffffffffffffba90ae1 <|
  consChunk 288 0x7ffffffffffffffffc4b66397ffffffffffffffffed52b9d7ffffffffffffffffaba2397 <|
  consChunk 288 0x800000000000000067a70f1880000000000000005ff104807fffffffffffffffffe583c8 <|
  consChunk 288 0x800000000000000035b22e9e8000000000000000443f6b4f80000000000000005d28d0f2 <|
  consChunk 288 0x800000000000000003bb2b9380000000000000001fbed90680000000000000002ba8bec2 <|
  consChunk 288 0x80000000000000000b12e514800000000000000011c73e2f8000000000000000188a4a15 <|
  consChunk 288 0x8000000000000000004e359d800000000000000007abed8b80000000000000000411075a <|
  consChunk 288 0x800000000000000002b5143a8000000000000000008d9ab8800000000000000005d58259 <|
  consChunk 288 0x800000000000000002dba20e8000000000000000006b6387800000000000000002657f30 <|
  consChunk 288 0x80000000000000000074eccd800000000000000001adca8280000000000000000060380b <|
  consChunk 288 0x8000000000000000173e094a80000000000000000046446c800000000000000000e625f0 <|
  0x800000000000020462a7ac74800000000000017318a48aad8000000000000001a6eecab7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1533` pass. -/
theorem node1533_first : firstCheck 1533 node1533 = true := by
  cega

/-- The fields `13` to `24` of the node `1533` pass. -/
theorem node1533_second : fieldsCheck 13 12 1533 node1533 = true := by
  cega

/-- The stored value of the node `1534`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1534 : ℕ :=
  consChunk 288 0x800000000000000027962a7c8000000000000000dc7fa2687fffffffffffffff3ba2e3b3 <|
  consChunk 288 0x800000000000000020448a4e7fffffffffffffffd3cb8d507fffffffffffffffc2eac61c <|
  consChunk 288 0x7fffffffffffffffed7d524c8000000000000000118832bc7fffffffffffffffe6b56828 <|
  consChunk 288 0x800000000000000008d6b37c7ffffffffffffffff6aca21c800000000000000011bfb54b <|
  consChunk 288 0x7ffffffffffffffff8d9212b7ffffffffffffffff8fd4d31800000000000000008b07741 <|
  consChunk 288 0x7ffffffffffffffffdf86d7f800000000000000008229f688000000000000000001346c9 <|
  consChunk 288 0x7ffffffffffffffffede12d5800000000000000004ce373f7ffffffffffffffffbb949db <|
  consChunk 288 0x7ffffffffffffffffc5e9a5a7ffffffffffffffffecf73f07ffffffffffffffffad886eb <|
  consChunk 288 0x800000000000000095cbb5ce8000000000000000889e650b7fffffffffffffffffee72cf <|
  consChunk 288 0x800000000000000052bc61d1800000000000000066bf15ce800000000000000088bad00a <|
  consChunk 288 0x800000000000000006301eca80000000000000003368de3c8000000000000000452a49f3 <|
  consChunk 288 0x8000000000000000138563a880000000000000001ee48c8f8000000000000000299eee61 <|
  consChunk 288 0x80000000000000000058ee4080000000000000000dcff0618000000000000000075ed80f <|
  consChunk 288 0x8000000000000000042d26088000000000000000016be37680000000000000000a5406d0 <|
  consChunk 288 0x800000000000000004f8ec0a80000000000000000078e4d4800000000000000004dce193 <|
  consChunk 288 0x8000000000000000012364a580000000000000000266c3df8000000000000000010b7d88 <|
  consChunk 288 0x800000000000000016e1d21c800000000000000000bc18358000000000000000011fdabe <|
  0x8000000000000208483347a98000000000000170329aaf7e8000000000000001a6f2df4f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1534` pass. -/
theorem node1534_first : firstCheck 1534 node1534 = true := by
  cega

/-- The fields `13` to `24` of the node `1534` pass. -/
theorem node1534_second : fieldsCheck 13 12 1534 node1534 = true := by
  cega

/-- The stored value of the node `1535`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1535 : ℕ :=
  consChunk 288 0x800000000000000026d2bc4f8000000000000000d8ec772a7fffffffffffffff3ed30409 <|
  consChunk 288 0x80000000000000001fa628897fffffffffffffffd49b0fb67fffffffffffffffc400031b <|
  consChunk 288 0x7fffffffffffffffeddff5b680000000000000001138fce47fffffffffffffffe734a55e <|
  consChunk 288 0x800000000000000008a87ce57ffffffffffffffff6e388a080000000000000001162f8bd <|
  consChunk 288 0x7ffffffffffffffff90296167ffffffffffffffff91892808000000000000000087e9a2f <|
  consChunk 288 0x7ffffffffffffffffe0a56be800000000000000007fb22f580000000000000000018dc96 <|
  consChunk 288 0x7ffffffffffffffffedd5e26800000000000000004b22c6b7ffffffffffffffffbc9cd26 <|
  consChunk 288 0x7ffffffffffffffffc6f5dcd7ffffffffffffffffeceea377ffffffffffffffffaf1df3f <|
  consChunk 288 0x800000000000000092e2a8b480000000000000008430030e7ffffffffffffffffff312ca <|
  consChunk 288 0x80000000000000005648a32b800000000000000068bb5c698000000000000000881213db <|
  consChunk 288 0x800000000000000006d0baf480000000000000003837f6ba800000000000000049e438f3 <|
  consChunk 288 0x800000000000000016a5504380000000000000002350fc3d80000000000000002e9ecad7 <|
  consChunk 288 0x80000000000000000040b6f58000000000000000103e7161800000000000000008a9544c <|
  consChunk 288 0x8000000000000000045a3206800000000000000001fd3a8780000000000000000c01b68a <|
  consChunk 288 0x800000000000000005be42e2800000000000000000563b468000000000000000061e28d9 <|
  consChunk 288 0x8000000000000000019811ab80000000000000000254c23480000000000000000180ffc3 <|
  consChunk 288 0x80000000000000001686f3598000000000000000010a6403800000000000000000f0976b <|
  0x800000000000023230e871e2800000000000016d4995e3a38000000000000001a7005b57

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1535` pass. -/
theorem node1535_first : firstCheck 1535 node1535 = true := by
  cega

/-- The fields `13` to `24` of the node `1535` pass. -/
theorem node1535_second : fieldsCheck 13 12 1535 node1535 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
