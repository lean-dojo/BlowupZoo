/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0519
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4248` to `4255` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4248` to `4255`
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

* `node4248` to `node4255`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4248_first`, `_second` to `node4255_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4248`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4248 : ℕ :=
  consChunk 288 0x7ffffffffffffe0cf6b0ed147ffffffffffffd973663e7c38000000000000284aaf88351 <|
  consChunk 288 0x7fffffffffffff58e100a3e480000000000000ed8efa9b82800000000000015753ac784a <|
  consChunk 288 0x8000000000000055acf5c0417fffffffffffffdbfeebe1b0800000000000006f14ca3173 <|
  consChunk 288 0x7fffffffffffffe22bf48809800000000000003896be743d7fffffffffffffbc37272159 <|
  consChunk 288 0x80000000000000301af7e8228000000000000032ae8d87467fffffffffffffce5145cde2 <|
  consChunk 288 0x80000000000000111852d8687fffffffffffffd5221594887ffffffffffffff7e6e55cbb <|
  consChunk 288 0x8000000000000001fb7d9ee87fffffffffffffe7bb44c76e800000000000001406a15f20 <|
  consChunk 288 0x800000000000000b00299ca38000000000000000c81950a180000000000000124d547532 <|
  consChunk 288 0x800000075bba522529f0a366800000076b0283c7a7ff45d27ffffffffffffffed3c10f52 <|
  consChunk 288 0x8000000201a302552437646a80000003492fe36d5afb06c0800000059a581efd3331131c <|
  consChunk 288 0x8000000012ec5f16d23177d180000000adccb600f0b9b17380000001417e94229a71b73b <|
  consChunk 288 0x80000000207d87afdd26bdfa800000003c96983b12263a58800000006ad0f53dc3e6ae4d <|
  consChunk 288 0x800000000bd753fbc27fc020800000001369081dfacd82518000000009e6328237ac6d03 <|
  consChunk 288 0x800000000fb7172564d6a7fd8000000001037fd4e4eeac7f80000000113562675c02b16b <|
  consChunk 288 0x800000000645a60fe7f2e6238000000007130b931b6dc1e28000000002126c79478a906d <|
  consChunk 288 0x80000000002df58ca2d04f6780000000066c6fcac288510680000000005bd1ac600a9cfe <|
  consChunk 288 0x80000000000000001ea5b8dc800000000025ad77a4165cba80000000030c456276b292d9 <|
  0x8000000000077bdf428870b08000000000077b822360e1398000000000000000024d6e59

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4248` pass. -/
theorem node4248_first : firstCheck 4248 node4248 = true := by
  cega

/-- The fields `13` to `24` of the node `4248` pass. -/
theorem node4248_second : fieldsCheck 13 12 4248 node4248 = true := by
  cega

/-- The stored value of the node `4249`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4249 : ℕ :=
  consChunk 288 0x7ffffffffffffe175a9c81767ffffffffffffda23c46da71800000000000027a228a3942 <|
  consChunk 288 0x7fffffffffffff5ea79f3c2980000000000000e66b097b7f800000000000014eb4353133 <|
  consChunk 288 0x8000000000000052a26a290b7fffffffffffffdd58ef3d5f800000000000006ae70de925 <|
  consChunk 288 0x7fffffffffffffe2f4cb2cd880000000000000372ea245937fffffffffffffbe4bfee10d <|
  consChunk 288 0x800000000000002eeea37ea18000000000000031be759e8f7fffffffffffffcf6868845c <|
  consChunk 288 0x8000000000000010a511ef317fffffffffffffd66eff079c7ffffffffffffff83ee78ad0 <|
  consChunk 288 0x8000000000000001d3274da17fffffffffffffe8a59432a780000000000000131373f555 <|
  consChunk 288 0x800000000000000a79f71ca08000000000000000c11b5889800000000000001164261f88 <|
  consChunk 288 0x800000075e20f122bcb5463a800000076e9333d8a53aada47ffffffffffffffed63a4e87 <|
  consChunk 288 0x80000002006b8f12c375fb5e80000003483e0d4a7807b81f800000059aa3c3b10e70ada5 <|
  consChunk 288 0x8000000012da5abd2315ccf080000000ad27f08a7f7143c5800000014070958283a57c1e <|
  consChunk 288 0x80000000207792ee6ab1bd7f800000003c761c750928b1e5800000006a79ce611cc2ce8b <|
  consChunk 288 0x800000000bd8e8ad33f025ec80000000136a73e83c5da1468000000009e435739e0d5aa4 <|
  consChunk 288 0x800000000fb18f37a552ebcd800000000100623fa52bccf3800000001136ef398e099180 <|
  consChunk 288 0x8000000006428b21bb0741768000000007074e431c6af1e18000000002131db1bdfe5a38 <|
  consChunk 288 0x80000000002df8096c9d19ac8000000006613a42a75476d380000000005a94b7354150fe <|
  consChunk 288 0x80000000000000001ebbb5ab80000000002575c0626cd91b80000000030616b0aa5f8a47 <|
  0x8000000000077f46439017da8000000000077ee9f6c5356a8000000000000000024f572f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4249` pass. -/
theorem node4249_first : firstCheck 4249 node4249 = true := by
  cega

/-- The fields `13` to `24` of the node `4249` pass. -/
theorem node4249_second : fieldsCheck 13 12 4249 node4249 = true := by
  cega

/-- The stored value of the node `4250`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4250 : ℕ :=
  consChunk 288 0x7ffffffffffffe21d84072ba7ffffffffffffdad621602a1800000000000026f7904e969 <|
  consChunk 288 0x7fffffffffffff6473d2fa9580000000000000df3cc41b00800000000000014603d05c42 <|
  consChunk 288 0x800000000000004f9668f8e87fffffffffffffdeb3915a3b8000000000000066b6f3e830 <|
  consChunk 288 0x7fffffffffffffe3bf9f3ca78000000000000035c3a82fd67fffffffffffffc062c071f3 <|
  consChunk 288 0x800000000000002dbe1beeed8000000000000030cb83461a7fffffffffffffd083720c4c <|
  consChunk 288 0x80000000000000102fb581637fffffffffffffd7bee3f44d7ffffffffffffff8968970bb <|
  consChunk 288 0x8000000000000001ab7082167fffffffffffffe991288cff80000000000000122029003c <|
  consChunk 288 0x8000000000000009f59769148000000000000000ba1b82e480000000000000107bfdcc4a <|
  consChunk 288 0x800000076072d712a4ae446a800000077211212c9f0265aa7ffffffffffffffed926e384 <|
  consChunk 288 0x80000001ff2eb50ffa4741a5800000034741c5df040694ce800000059addcc431b8d24bc <|
  consChunk 288 0x8000000012c85fe9bfa157d580000000ac831788d663e0b7800000013f608a83c7116d48 <|
  consChunk 288 0x800000002071c5a181f46a0c800000003c561a289e6ffa48800000006a233d7877ee2d34 <|
  consChunk 288 0x800000000bda404fc4b1f7e480000000136bd137caefdaec8000000009e23f7cc6e5f766 <|
  consChunk 288 0x800000000fabb07b2edfe3bc8000000000fd460c3877b6a98000000011384ee3a7b2639c <|
  consChunk 288 0x80000000063f415cf7b4ffe98000000006fb791cc18606da800000000213d6b442d38ada <|
  consChunk 288 0x80000000002df7ade67d792e800000000655efc8bb9e3824800000000059664c6a552642 <|
  consChunk 288 0x80000000000000001ed16db2800000000025349c01e8d9c380000000030006d78298f81f <|
  0x80000000000782a21df77dfc8000000000078246a5f7ad20800000000000000002513bb7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4250` pass. -/
theorem node4250_first : firstCheck 4250 node4250 = true := by
  cega

/-- The fields `13` to `24` of the node `4250` pass. -/
theorem node4250_second : fieldsCheck 13 12 4250 node4250 = true := by
  cega

/-- The stored value of the node `4251`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4251 : ℕ :=
  consChunk 288 0x7ffffffffffffe2c6fb510c87ffffffffffffdb8a7f6eb828000000000000264ae3bd101 <|
  consChunk 288 0x7fffffffffffff6a45b3a2a880000000000000d8041c38ca800000000000013d426fd9ca <|
  consChunk 288 0x800000000000004c88bbf3f37fffffffffffffe00ee1e4f28000000000000062845735c5 <|
  consChunk 288 0x7fffffffffffffe48c914c638000000000000034559af2cd7fffffffffffffc27ba94019 <|
  consChunk 288 0x800000000000002c894c4e6b800000000000002fd5bdbe077fffffffffffffd1a289f51e <|
  consChunk 288 0x800000000000000fb837abf97fffffffffffffd911c1d4837ffffffffffffff8edbbeb20 <|
  consChunk 288 0x80000000000000018458ac577fffffffffffffea7df9ea9f80000000000000112cca8b9e <|
  consChunk 288 0x800000000000000972fea7658000000000000000b3174a2b800000000000000f94e0e861 <|
  consChunk 288 0x8000000762b0e0dfb11c133e80000007757d12820ab021a07ffffffffffffffedc85d8b0 <|
  consChunk 288 0x80000001fdece9fc531ff6ef80000003463ba80a748b96e2800000059b0706ea6f83bda7 <|
  consChunk 288 0x8000000012b6740fc8ea6e6380000000abde5cfe2827ca27800000013e4ec91c3d1e17ab <|
  consChunk 288 0x80000000206c2502840ed101800000003c369e4d289e25a78000000069cd5f0e7d29260c <|
  consChunk 288 0x800000000bdb5bf04926cd0c80000000136d230401a1835e8000000009e0523741efb310 <|
  consChunk 288 0x800000000fa57e42c1e7e6988000000000fa2b2e7bc32334800000001139849922f1354b <|
  consChunk 288 0x80000000063bcaade56087918000000006ef8e13bbb0f65880000000021497b0aa7ad533 <|
  consChunk 288 0x80000000002df3fb7b183e5b80000000064a948b61321ac180000000005845ad8dc24824 <|
  consChunk 288 0x80000000000000001ee6e1d2800000000024ea7384f4c4c88000000002fa1879224ff9d0 <|
  0x80000000000785f34d1e560f8000000000078598ac562459800000000000000002531be0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4251` pass. -/
theorem node4251_first : firstCheck 4251 node4251 = true := by
  cega

/-- The fields `13` to `24` of the node `4251` pass. -/
theorem node4251_second : fieldsCheck 13 12 4251 node4251 = true := by
  cega

/-- The stored value of the node `4252`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4252 : ℕ :=
  consChunk 288 0x7ffffffffffffe3720fe34157ffffffffffffdc40df94bc88000000000000259c2175b9e <|
  consChunk 288 0x7fffffffffffff701d4c76df80000000000000d0c1121a79800000000000013470169682 <|
  consChunk 288 0x80000000000000497935c69d7fffffffffffffe16aed09b5800000000000005e4f1cf939 <|
  consChunk 288 0x7fffffffffffffe55bbddacf8000000000000032e44bba937fffffffffffffc496eef73d <|
  consChunk 288 0x800000000000002b5025127b800000000000002edd2d84657fffffffffffffd2c5d1efe1 <|
  consChunk 288 0x800000000000000f3e95bc777fffffffffffffda679264e17ffffffffffffff94471249d <|
  consChunk 288 0x80000000000000015ddea27b7fffffffffffffeb6bfd4c8280000000000000103963b85a <|
  consChunk 288 0x8000000000000008f221a55c8000000000000000ac0bd0d4800000000000000eaed686b2 <|
  consChunk 288 0x8000000764db9fd550cd70e48000000778d7881ab58ef9ae7ffffffffffffffee05639e7 <|
  consChunk 288 0x80000001fca6820e5f66655380000003452c20b60696afd6800000059b1ffff55f71f581 <|
  consChunk 288 0x8000000012a49ae3e2671ab580000000ab39e38fa73c05bc800000013d3b8e973b180423 <|
  consChunk 288 0x800000002066b33f11246909800000003c17afe8a0be661e800000006978456b9f09107f <|
  consChunk 288 0x800000000bdc3c980db8804080000000136e6a792b5f27bc8000000009de6e4578f4f036 <|
  consChunk 288 0x800000000f9efaadc6a5c75e8000000000f711fb0caab13d80000000113a91d8d34e232c <|
  consChunk 288 0x8000000006382823fd81b9058000000006e38f0de03b6a8d800000000215607e26a43f78 <|
  consChunk 288 0x80000000002dec7ab4c075d980000000063f2c237467ce7380000000005732339457cf57 <|
  consChunk 288 0x80000000000000001efc12f480000000002497aa8178ffdb8000000002f44de8a79ac997 <|
  0x8000000000078939fd0d9c3580000000000788e035e7a90080000000000000000254f79d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4252` pass. -/
theorem node4252_first : firstCheck 4252 node4252 = true := by
  cega

/-- The fields `13` to `24` of the node `4252` pass. -/
theorem node4252_second : fieldsCheck 13 12 4252 node4252 = true := by
  cega

/-- The stored value of the node `4253`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4253 : ℕ :=
  consChunk 288 0x7ffffffffffffe41ebf152ea7ffffffffffffdcf93fbcb65800000000000024eb4af4d4c <|
  consChunk 288 0x7fffffffffffff75fa8a64c180000000000000c973c84874800000000000012b8ceecb67 <|
  consChunk 288 0x800000000000004667bf905b7fffffffffffffe2c7b632a4800000000000005a17439131 <|
  consChunk 288 0x7fffffffffffffe62d37cd6c80000000000000316f9b19dd7fffffffffffffc6b4b4051f <|
  consChunk 288 0x800000000000002a12a29220800000000000002de1dd69077fffffffffffffd3ed5e56ca <|
  consChunk 288 0x800000000000000ec2d451497fffffffffffffdbc0473a107ffffffffffffff99a9e6299 <|
  consChunk 288 0x800000000000000137ff4e7d7fffffffffffffec5b202841800000000000000f46020cd6 <|
  consChunk 288 0x800000000000000872f846838000000000000000a4f45d87800000000000000dc9eacbc4 <|
  consChunk 288 0x8000000766f33dbb5439c1bc800000077c20a1ed411b96507ffffffffffffffee498559e <|
  consChunk 288 0x80000001fb5ba395b51843a28000000344135da62d0dd40c800000059b28e9396a431832 <|
  consChunk 288 0x800000001292d5c25b30bab880000000aa95b924afc4e563800000013c26f6a0f6804f9c <|
  consChunk 288 0x8000000020616e7f2a2b8171800000003bf94e2ad0d55069800000006923f52d0afe8673 <|
  consChunk 288 0x800000000bdce338abacb39480000000136fa6557a408cb38000000009dc9301079bedb6 <|
  consChunk 288 0x800000000f9826298f77d82d8000000000f3fb3cd9c7cfec80000000113b75c64e1f3a74 <|
  consChunk 288 0x800000000634598fda2c2b878000000006d77dcd495d4fb3800000000216306cf9314d76 <|
  consChunk 288 0x80000000002de0adbdd58a19800000000633b9504ce4f7c78000000000562b486984e711 <|
  consChunk 288 0x80000000000000001f1102068000000000243c93ee576f278000000002eea90bae2e4983 <|
  0x8000000000078c75ff7d28b68000000000078c1d1462087380000000000000000256cedd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4253` pass. -/
theorem node4253_first : firstCheck 4253 node4253 = true := by
  cega

/-- The fields `13` to `24` of the node `4253` pass. -/
theorem node4253_second : fieldsCheck 13 12 4253 node4253 = true := by
  cega

/-- The stored value of the node `4254`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4254 : ℕ :=
  consChunk 288 0x7ffffffffffffe4cd02575ca7ffffffffffffddb399b2f618000000000000243865ae5a0 <|
  consChunk 288 0x7fffffffffffff7bdd30e07580000000000000c21c8fd81780000000000001229957ce9c <|
  consChunk 288 0x800000000000004354616cdc7fffffffffffffe42534bb448000000000000055dcec0bc3 <|
  consChunk 288 0x7fffffffffffffe70104ee7f800000000000002ff77ebd217fffffffffffffc8d50053e3 <|
  consChunk 288 0x8000000000000028d0d1254e800000000000002ce3db25f67fffffffffffffd519316d1f <|
  consChunk 288 0x800000000000000e450200f97fffffffffffffdd1bc702f27ffffffffffffff9f03d3ae2 <|
  consChunk 288 0x800000000000000112b4c62a7fffffffffffffed4b4596ff800000000000000e52b63314 <|
  consChunk 288 0x8000000000000007f57f001680000000000000009dc955be800000000000000ce6310932 <|
  consChunk 288 0x8000000768f777ba18f34cd6800000077f581b06f95acc147ffffffffffffffee94e9729 <|
  consChunk 288 0x80000001fa0c449d7ecd7de08000000342f14a2dcc41c221800000059b21956c9ea770bc <|
  consChunk 288 0x8000000012812397e83019b480000000a9f1d60a0b084026800000013b10f9aa714a01c1 <|
  consChunk 288 0x80000000205c50cb6406f5c6800000003bdb703c33b7f8938000000068d064d39306af3c <|
  consChunk 288 0x800000000bdd509d9257eeda800000001370d2cd34fef4a68000000009dabe70b7e82fc9 <|
  consChunk 288 0x800000000f90ff5401a5d1f68000000000f0e82e6d67b3c680000000113c2d064604ad17 <|
  consChunk 288 0x8000000006305d6ad8673c7b8000000006cb5be1b83901d380000000021706325fb33530 <|
  consChunk 288 0x80000000002dd007defcd0ca8000000006283de72e1b5682800000000055305c208345f1 <|
  consChunk 288 0x80000000000000001f25affb800000000023d96e352c61bd8000000002e92b5078711909 <|
  0x8000000000078fa6e5a0abc58000000000078f4ed8f6cb4380000000000000000258a191

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4254` pass. -/
theorem node4254_first : firstCheck 4254 node4254 = true := by
  cega

/-- The fields `13` to `24` of the node `4254` pass. -/
theorem node4254_second : fieldsCheck 13 12 4254 node4254 = true := by
  cega

/-- The stored value of the node `4255`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4255 : ℕ :=
  consChunk 288 0x7ffffffffffffe57ccf09b6b7ffffffffffffde6fe2fa8bf800000000000023837b36652 <|
  consChunk 288 0x7fffffffffffff81c4d7e95680000000000000babbea88f6800000000000011995e86353 <|
  consChunk 288 0x80000000000000403f4418007fffffffffffffe5835354558000000000000051a05be5b6 <|
  consChunk 288 0x7fffffffffffffe7d71d328b800000000000002e7c0294587fffffffffffffcaf7bfd81b <|
  consChunk 288 0x80000000000000278acdf755800000000000002be3375a457fffffffffffffd6493a64b5 <|
  consChunk 288 0x800000000000000dc537efbb7fffffffffffffde79ed14c57ffffffffffffffa454bed2b <|
  consChunk 288 0x8000000000000000edf601f07fffffffffffffee3c45ce77800000000000000d5f93f9e3 <|
  consChunk 288 0x800000000000000779b70ff18000000000000000967ff205800000000000000c03c40f49 <|
  consChunk 288 0x800000076ae7b11899ece9d280000007827d5b16c6a032327ffffffffffffffeee7dc985 <|
  consChunk 288 0x80000001f8b83314b958f3398000000341c59a6d0060f421800000059b09885dfc492eb5 <|
  consChunk 288 0x80000000126f81509b0c591880000000a94e20bdf15edd438000000139f972f111cee11a <|
  consChunk 288 0x80000000205750d809bd5381800000003bbe06c7091a933280000000687d7f5ac4f8b45f <|
  consChunk 288 0x800000000bdd8566561bd052800000001371e9fd834db13a8000000009d8ed8879e67040 <|
  consChunk 288 0x800000000f8983464f0048138000000000edda5916e587c880000000113cb2275936646f <|
  consChunk 288 0x80000000062c310eacbb79418000000006bf2aa44e100dec800000000217dff4f24d7f9e <|
  consChunk 288 0x80000000002db9ec53200e1580000000061cbaf8f0317ae980000000005440d90f9cee97 <|
  consChunk 288 0x80000000000000001f3a1dcb8000000000236e672ec64d538000000002e3d5ba17c17ea4 <|
  0x80000000000792cc125e3dd48000000000079274e689cad48000000000000000025a6fab

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4255` pass. -/
theorem node4255_first : firstCheck 4255 node4255 = true := by
  cega

/-- The fields `13` to `24` of the node `4255` pass. -/
theorem node4255_second : fieldsCheck 13 12 4255 node4255 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
