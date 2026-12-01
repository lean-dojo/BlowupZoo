/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0689
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5608` to `5615` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5608` to `5615`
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

* `node5608` to `node5615`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5608_first`, `_second` to `node5615_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5608`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5608 : ℕ :=
  consChunk 288 0x8000000000000000147e8bcc800000000000000042d3376d7fffffffffffffff2a94ae8e <|
  consChunk 288 0x80000000000000000bdf0a2e7fffffffffffffffecc35b287fffffffffffffffea91efd9 <|
  consChunk 288 0x7ffffffffffffffff95d498e800000000000000009758e287ffffffffffffffff6095206 <|
  consChunk 288 0x800000000000000003a6b58e7ffffffffffffffffc930eda8000000000000000078833ef <|
  consChunk 288 0x7ffffffffffffffffd3488537ffffffffffffffffd478885800000000000000003a0c78c <|
  consChunk 288 0x7fffffffffffffffff1c9de18000000000000000034b29ed8000000000000000000dc2b1 <|
  consChunk 288 0x7fffffffffffffffff74b4bf800000000000000001f413777ffffffffffffffffe75307b <|
  consChunk 288 0x7ffffffffffffffffea32b6c7fffffffffffffffffa37af77ffffffffffffffffde8d0a7 <|
  consChunk 288 0x8000000000010838a39e3e8980000000003015b505a507dd7fffffffffffffffffe3beb1 <|
  consChunk 288 0x80000000000001d8161ea0da8000000000000520e42fb2d28000000000000e95d5692935 <|
  consChunk 288 0x8000000000000435873e246c800000000000000453cce38f80000000000000ad0eb4d4c4 <|
  consChunk 288 0x80000000000000169fd63dd5800000000000001d0987932c800000000000006db9a34c3b <|
  consChunk 288 0x800000000000000020f7049c80000000000000020f2df9ae8000000000000001e086c5b9 <|
  consChunk 288 0x800000000000000078c6157f8000000000000000c0b47c1d8000000000000001f0f969f8 <|
  consChunk 288 0x8000000000000000040d11ef8000000000000002fbadb9c08000000000000000165b675d <|
  consChunk 288 0x8000000000000000bf538dc98000000000000000384a17598000000000000003339794c9 <|
  consChunk 288 0x800000000000000008f89fd380000000000000007c557aab800000000000000109cfee87 <|
  0x800000000000692915c91f9480000000000016651454b59a8000000000000000110e7b42

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5608` pass. -/
theorem node5608_first : firstCheck 5608 node5608 = true := by
  cega

/-- The fields `13` to `24` of the node `5608` pass. -/
theorem node5608_second : fieldsCheck 13 12 5608 node5608 = true := by
  cega

/-- The stored value of the node `5609`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5609 : ℕ :=
  consChunk 288 0x80000000000000001462f70d800000000000000041f033517fffffffffffffff2dd5d10b <|
  consChunk 288 0x80000000000000000bdb12cd7fffffffffffffffece3af6b7fffffffffffffffeab86104 <|
  consChunk 288 0x7ffffffffffffffff952ccfe8000000000000000095c473b7ffffffffffffffff60a4f9a <|
  consChunk 288 0x800000000000000003a87e087ffffffffffffffffc85f8ad8000000000000000078a7e85 <|
  consChunk 288 0x7ffffffffffffffffd2c39267ffffffffffffffffd540913800000000000000003a90e0c <|
  consChunk 288 0x7fffffffffffffffff111ff1800000000000000003483a18800000000000000000044d4d <|
  consChunk 288 0x7fffffffffffffffff7f2a29800000000000000001f99b917ffffffffffffffffe7c8a07 <|
  consChunk 288 0x7ffffffffffffffffea56c5d7fffffffffffffffffad419b7ffffffffffffffffdea3a50 <|
  consChunk 288 0x800000000001066b662f442880000000002fc524fbe08f947fffffffffffffffffdd764b <|
  consChunk 288 0x80000000000001d5b336baae80000000000005170d7884648000000000000e80381aff31 <|
  consChunk 288 0x800000000000042eb702cb0d8000000000000004538d14ae80000000000000aba962c10e <|
  consChunk 288 0x8000000000000016717ba6ea800000000000001cf4cf4e9e800000000000006cde97149d <|
  consChunk 288 0x800000000000000020925b6d8000000000000002132e21768000000000000001e1aa8e55 <|
  consChunk 288 0x80000000000000007a4ffe178000000000000000bfb4204f8000000000000001ee27a91e <|
  consChunk 288 0x800000000000000005b0fe438000000000000002f5dfb3b6800000000000000018102804 <|
  consChunk 288 0x8000000000000000be99e2c580000000000000003938c03180000000000000032e3e1f8b <|
  consChunk 288 0x800000000000000008d26ca980000000000000007bf2ef5b800000000000000107e67fd0 <|
  0x80000000000068f734483467800000000000164ee7f605a0800000000000000010fada72

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5609` pass. -/
theorem node5609_first : firstCheck 5609 node5609 = true := by
  cega

/-- The fields `13` to `24` of the node `5609` pass. -/
theorem node5609_second : fieldsCheck 13 12 5609 node5609 = true := by
  cega

/-- The stored value of the node `5610`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5610 : ℕ :=
  consChunk 288 0x8000000000000000143aec4180000000000000004103aec67fffffffffffffff3117079d <|
  consChunk 288 0x80000000000000000bccfbf97fffffffffffffffed0e48dd7fffffffffffffffeae9c5f5 <|
  consChunk 288 0x7ffffffffffffffff950fc4d8000000000000000094032607ffffffffffffffff614527a <|
  consChunk 288 0x800000000000000003a66e6d7ffffffffffffffffc7f2696800000000000000007854353 <|
  consChunk 288 0x7ffffffffffffffffd28767c7ffffffffffffffffd6022e7800000000000000003ac0854 <|
  consChunk 288 0x7fffffffffffffffff09285a80000000000000000342e9e27ffffffffffffffffffd0a34 <|
  consChunk 288 0x7fffffffffffffffff87a72d800000000000000001fc094d7ffffffffffffffffe8398dc <|
  consChunk 288 0x7ffffffffffffffffea867e27fffffffffffffffffb511c67ffffffffffffffffded3fea <|
  consChunk 288 0x80000000000104a0667a281a80000000002f75142e4b5aa27fffffffffffffffffd8c274 <|
  consChunk 288 0x80000000000001d35fd74dbb800000000000050d2ddfd4fd8000000000000e6adbfac905 <|
  consChunk 288 0x8000000000000427f904e361800000000000000453e6c8e180000000000000aa3f3c679b <|
  consChunk 288 0x80000000000000164370a92f800000000000001ce5295dd6800000000000006c01dfae41 <|
  consChunk 288 0x8000000000000000201ee1b78000000000000002190a794d8000000000000001e3ef1f9f <|
  consChunk 288 0x80000000000000007be9b77f8000000000000000befda8858000000000000001ebe67855 <|
  consChunk 288 0x800000000000000007be7bd48000000000000002f00ede0a80000000000000001aa7eef0 <|
  consChunk 288 0x8000000000000000be571a6980000000000000003a09e2cb80000000000000032909b603 <|
  consChunk 288 0x800000000000000008accdd180000000000000007bd9bd78800000000000000105c73b38 <|
  0x80000000000068c53351fff08000000000001638baf0d397800000000000000010e75395

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5610` pass. -/
theorem node5610_first : firstCheck 5610 node5610 = true := by
  cega

/-- The fields `13` to `24` of the node `5610` pass. -/
theorem node5610_second : fieldsCheck 13 12 5610 node5610 = true := by
  cega

/-- The stored value of the node `5611`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5611 : ℕ :=
  consChunk 288 0x800000000000000013fce26780000000000000004003d8f57fffffffffffffff346192ab <|
  consChunk 288 0x80000000000000000bad380b7fffffffffffffffed4b235a7fffffffffffffffeb2ebd36 <|
  consChunk 288 0x7ffffffffffffffff95e1f488000000000000000091eee567ffffffffffffffff62e0e82 <|
  consChunk 288 0x8000000000000000039dbb277ffffffffffffffffc83126980000000000000000772f4bc <|
  consChunk 288 0x7ffffffffffffffffd2c84ce7ffffffffffffffffd6bb08c800000000000000003a5e07f <|
  consChunk 288 0x7fffffffffffffffff072ec7800000000000000003396e507ffffffffffffffffff9764c <|
  consChunk 288 0x7fffffffffffffffff8cdb50800000000000000001f91f6a7ffffffffffffffffe8a3dbf <|
  consChunk 288 0x7ffffffffffffffffeacb2227fffffffffffffffffb998017ffffffffffffffffdf317e2 <|
  consChunk 288 0x80000000000102d83d53a2b480000000002f25793c694f3a7fffffffffffffffffd6ba46 <|
  consChunk 288 0x80000000000001d0f498d61f8000000000000503412c893c8000000000000e556afb943a <|
  consChunk 288 0x8000000000000421451a80a3800000000000000445352c1280000000000000a8c2ad5199 <|
  consChunk 288 0x800000000000001610827679800000000000001ccd2c6e30800000000000006b1aa3fabe <|
  consChunk 288 0x80000000000000001f8d379980000000000000021b3581858000000000000001e447aa30 <|
  consChunk 288 0x80000000000000007c3146168000000000000000bdf6e6c58000000000000001e6d89ee3 <|
  consChunk 288 0x8000000000000000086e68368000000000000002ea239a3d80000000000000001c101f54 <|
  consChunk 288 0x8000000000000000bde9e25d80000000000000003a09cbef8000000000000003239d2960 <|
  consChunk 288 0x80000000000000000887c13280000000000000007b9c66578000000000000001033fcf80 <|
  0x80000000000068931f07dc4680000000000016229272e849800000000000000010d3e2b5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5611` pass. -/
theorem node5611_first : firstCheck 5611 node5611 = true := by
  cega

/-- The fields `13` to `24` of the node `5611` pass. -/
theorem node5611_second : fieldsCheck 13 12 5611 node5611 = true := by
  cega

/-- The stored value of the node `5612`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5612 : ℕ :=
  consChunk 288 0x800000000000000013a4827c80000000000000003eec2ae77fffffffffffffff37b9c05d <|
  consChunk 288 0x80000000000000000b7857157fffffffffffffffed9de2027fffffffffffffffeb8b37c7 <|
  consChunk 288 0x7ffffffffffffffff97d0ecb800000000000000008f763de7ffffffffffffffff65a909a <|
  consChunk 288 0x8000000000000000038d21467ffffffffffffffffc93c381800000000000000007510bd3 <|
  consChunk 288 0x7ffffffffffffffffd39dfa87ffffffffffffffffd76a1f780000000000000000394d7e0 <|
  consChunk 288 0x7fffffffffffffffff0c512d8000000000000000032af6aa7ffffffffffffffffffa3c23 <|
  consChunk 288 0x7fffffffffffffffff8e2fd8800000000000000001efd91e7ffffffffffffffffe906b78 <|
  consChunk 288 0x7ffffffffffffffffeb28f897fffffffffffffffffba3b6f7ffffffffffffffffdfc4fc3 <|
  consChunk 288 0x800000000001011398acbc6880000000002ed64a3ef6652c7fffffffffffffffffd7dbd3 <|
  consChunk 288 0x80000000000001ce5f2b8f3580000000000004f95c85c34d8000000000000e3fb40860b5 <|
  consChunk 288 0x800000000000041a9418fe95800000000000000423ea8c0f80000000000000a736e15df1 <|
  consChunk 288 0x8000000000000015d7bbaf97800000000000001ca66c8812800000000000006a29a76c02 <|
  consChunk 288 0x80000000000000001eea23478000000000000002171f58c78000000000000001e141dcd4 <|
  consChunk 288 0x80000000000000007ad267738000000000000000bc42b6d38000000000000001dde59453 <|
  consChunk 288 0x80000000000000000710bff38000000000000002e42bf67380000000000000001b2cbf08 <|
  consChunk 288 0x8000000000000000bcdc52b58000000000000000392ae87780000000000000031dc63bc7 <|
  consChunk 288 0x8000000000000000086344bf80000000000000007aec3f9f80000000000000010074623e <|
  0x80000000000068611c611c53800000000000160c7dcd3f09800000000000000010c07bf2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5612` pass. -/
theorem node5612_first : firstCheck 5612 node5612 = true := by
  cega

/-- The fields `13` to `24` of the node `5612` pass. -/
theorem node5612_second : fieldsCheck 13 12 5612 node5612 = true := by
  cega

/-- The stored value of the node `5613`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5613 : ℕ :=
  consChunk 288 0x80000000000000001333815480000000000000003dbe48cd7fffffffffffffff3b1e1c12 <|
  consChunk 288 0x80000000000000000b2fb3957fffffffffffffffee0518c47fffffffffffffffebfdb34f <|
  consChunk 288 0x7ffffffffffffffff9aca5b3800000000000000008c9fc507ffffffffffffffff698a56e <|
  consChunk 288 0x8000000000000000037525d27ffffffffffffffffcb068c180000000000000000720875b <|
  consChunk 288 0x7ffffffffffffffffd4fef1b7ffffffffffffffffd80ffc2800000000000000003799ec5 <|
  consChunk 288 0x7fffffffffffffffff181b9b80000000000000000317d5707fffffffffffffffffff1272 <|
  consChunk 288 0x7fffffffffffffffff8be56b800000000000000001e09d517ffffffffffffffffe962971 <|
  consChunk 288 0x7ffffffffffffffffeb9e7527fffffffffffffffffb73bdc7ffffffffffffffffe08b06b <|
  consChunk 288 0x800000000000ff53187b0cb380000000002e877ebec8e0c57fffffffffffffffffdbf35f <|
  consChunk 288 0x80000000000001cba971d37580000000000004efad0cf4fe8000000000000e29b7cb5b2c <|
  consChunk 288 0x8000000000000413e1bc42bf8000000000000003fc7b317780000000000000a5b2a1735e <|
  consChunk 288 0x80000000000000159e62a2a4800000000000001c757010ee80000000000000693c3de696 <|
  consChunk 288 0x80000000000000001e5304e080000000000000020f1ca5db8000000000000001dc0de778 <|
  consChunk 288 0x800000000000000078c27c3d8000000000000000ba1d009c8000000000000001d369fa6e <|
  consChunk 288 0x800000000000000004a2c8be8000000000000002de4be011800000000000000018bd1ff7 <|
  consChunk 288 0x8000000000000000bb3682e58000000000000000380d763c800000000000000317c24e45 <|
  consChunk 288 0x8000000000000000083f5674800000000000000079d0ee9e8000000000000000fdc8cca2 <|
  0x800000000000682f8720c3d780000000000015f6a2901ab5800000000000000010ad02bd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5613` pass. -/
theorem node5613_first : firstCheck 5613 node5613 = true := by
  cega

/-- The fields `13` to `24` of the node `5613` pass. -/
theorem node5613_second : fieldsCheck 13 12 5613 node5613 = true := by
  cega

/-- The stored value of the node `5614`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5614 : ℕ :=
  consChunk 288 0x800000000000000012b1268b80000000000000003c8189857fffffffffffffff3e87e0b3 <|
  consChunk 288 0x80000000000000000ad9129e7fffffffffffffffee7ab17b7fffffffffffffffec7fa5dc <|
  consChunk 288 0x7ffffffffffffffff9e8118180000000000000000898840c7ffffffffffffffff6e32e6d <|
  consChunk 288 0x80000000000000000357f1507ffffffffffffffffcd59208800000000000000006e5a563 <|
  consChunk 288 0x7ffffffffffffffffd6c318c7ffffffffffffffffd8ae90a8000000000000000035723d5 <|
  consChunk 288 0x7fffffffffffffffff28a7fb80000000000000000301697f80000000000000000006d003 <|
  consChunk 288 0x7fffffffffffffffff870282800000000000000001cd22427ffffffffffffffffe9b91d7 <|
  consChunk 288 0x7ffffffffffffffffec24a7b7fffffffffffffffffb1a0607ffffffffffffffffe174d54 <|
  consChunk 288 0x800000000000fd9715bac6d180000000002e3911419bd7ba7fffffffffffffffffe22987 <|
  consChunk 288 0x80000000000001c8eb52081580000000000004e65efe23d68000000000000e1392d98d3f <|
  consChunk 288 0x800000000000040d2cb0c3d78000000000000003e1f6ec5980000000000000a451f0ee8f <|
  consChunk 288 0x80000000000000156c92cecc800000000000001c44eb6768800000000000006864277aee <|
  consChunk 288 0x80000000000000001ddcab5f8000000000000002085411768000000000000001d763072a <|
  consChunk 288 0x80000000000000007770ddc68000000000000000b83652708000000000000001cb82276c <|
  consChunk 288 0x800000000000000003043c198000000000000002d89b401b800000000000000016baa98f <|
  consChunk 288 0x8000000000000000b96b283c8000000000000000377a30b4800000000000000312228196 <|
  consChunk 288 0x8000000000000000081bf4518000000000000000789adf878000000000000000fb94a766 <|
  0x80000000000067fe1ce781f080000000000015e0e5b138ad800000000000000010998b93

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5614` pass. -/
theorem node5614_first : firstCheck 5614 node5614 = true := by
  cega

/-- The fields `13` to `24` of the node `5614` pass. -/
theorem node5614_second : fieldsCheck 13 12 5614 node5614 = true := by
  cega

/-- The stored value of the node `5615`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5615 : ℕ :=
  consChunk 288 0x80000000000000001228a06280000000000000003b4144187fffffffffffffff41ec8fba <|
  consChunk 288 0x80000000000000000a7d50a97fffffffffffffffeef552127fffffffffffffffed06feca <|
  consChunk 288 0x7ffffffffffffffffa27eda680000000000000000865c06f7ffffffffffffffff7324eb0 <|
  consChunk 288 0x80000000000000000338d0f87ffffffffffffffffcfdfa19800000000000000006a6e9f3 <|
  consChunk 288 0x7ffffffffffffffffd8acee97ffffffffffffffffd948c7480000000000000000331e7d3 <|
  consChunk 288 0x7fffffffffffffffff3b0d88800000000000000002e9cd7f8000000000000000000fafbf <|
  consChunk 288 0x7fffffffffffffffff811759800000000000000001b808f57ffffffffffffffffea0cbaf <|
  consChunk 288 0x7ffffffffffffffffecb0d4e7fffffffffffffffffaafb1a7ffffffffffffffffe26baea <|
  consChunk 288 0x800000000000fbdf72d1e8d580000000002deb002ba631c17fffffffffffffffffe9349d <|
  consChunk 288 0x80000000000001c6341fdd9980000000000004dd7f47604c8000000000000dfd5b7ce945 <|
  consChunk 288 0x8000000000000406756c79ea8000000000000003dedf1f2080000000000000a3215abe1f <|
  consChunk 288 0x8000000000000015470cacb0800000000000001c1c64ed728000000000000067aa7246ac <|
  consChunk 288 0x80000000000000001d8165aa8000000000000002066eb4308000000000000001d5307feb <|
  consChunk 288 0x800000000000000077976b6b8000000000000000b72a77538000000000000001c8ca4cc2 <|
  consChunk 288 0x8000000000000000037119a98000000000000002d30eb64d800000000000000016b73d3b <|
  consChunk 288 0x8000000000000000b7f0dcab800000000000000037bdc58380000000000000030d61aeb4 <|
  consChunk 288 0x800000000000000007f91c5b8000000000000000779d5e568000000000000000f9df3f3a <|
  0x80000000000067ccaf46331980000000000015cb3454e8608000000000000000108624ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5615` pass. -/
theorem node5615_first : firstCheck 5615 node5615 = true := by
  cega

/-- The fields `13` to `24` of the node `5615` pass. -/
theorem node5615_second : fieldsCheck 13 12 5615 node5615 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
