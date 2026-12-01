/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0662
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5392` to `5399` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5392` to `5399`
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

* `node5392` to `node5399`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5392_first`, `_second` to `node5399_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5392`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5392 : ℕ :=
  consChunk 288 0x8000000000000002051b41a18000000000000007b6673e9d7fffffffffffffece0c476dd <|
  consChunk 288 0x80000000000000014707e0677ffffffffffffffe014fc2837ffffffffffffffda6b7a9fa <|
  consChunk 288 0x7fffffffffffffff4807686c8000000000000000f0c177bb7ffffffffffffffef19807b4 <|
  consChunk 288 0x80000000000000006291408f7fffffffffffffffa27456ae8000000000000000c93588f3 <|
  consChunk 288 0x7fffffffffffffffb48e4cf37fffffffffffffffb58eb80f800000000000000060e151a5 <|
  consChunk 288 0x7fffffffffffffffe8d1c4928000000000000000591f762c8000000000000000013b1293 <|
  consChunk 288 0x7ffffffffffffffff1c6d195800000000000000034523cbe7fffffffffffffffd52254a3 <|
  consChunk 288 0x7fffffffffffffffda8ff2ec7ffffffffffffffff51fabca7fffffffffffffffc789112e <|
  consChunk 288 0x8000000000047fc4d36fe1b08000000000b9758dcd449aca7ffffffffffffffffd98af1f <|
  consChunk 288 0x8000000000000487b0ebd7008000000000001db180df36e480000000000029b944fb0259 <|
  consChunk 288 0x8000000000000ee46d1831c38000000000000089afc851fd800000000000054219f011ef <|
  consChunk 288 0x80000000000000b1f266852c800000000000003ca3c8ff3d80000000000002d9ae4fb3ab <|
  consChunk 288 0x8000000000000007f6ce835f80000000000000052559b7e28000000000000003abb11cd4 <|
  consChunk 288 0x800000000000000302a251e080000000000000020b186529800000000000001f01ad47af <|
  consChunk 288 0x8000000000000003780297f38000000000000016db9c6eb480000000000000008d7863ef <|
  consChunk 288 0x80000000000000037f6eed1e80000000000000019c2927cf800000000000000a5138d171 <|
  consChunk 288 0x8000000000000000f841d3408000000000000001fe32a70c800000000000000a07032dcc <|
  0x8000000000009b17444a35d880000000000033328b372f4c80000000000000002794bde0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5392` pass. -/
theorem node5392_first : firstCheck 5392 node5392 = true := by
  cega

/-- The fields `13` to `24` of the node `5392` pass. -/
theorem node5392_second : fieldsCheck 13 12 5392 node5392 = true := by
  cega

/-- The stored value of the node `5393`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5393 : ℕ :=
  consChunk 288 0x8000000000000001fe4df8e280000000000000079869dd457fffffffffffffed22414fbe <|
  consChunk 288 0x800000000000000142999dfa7ffffffffffffffe085346437ffffffffffffffdaf472d87 <|
  consChunk 288 0x7fffffffffffffff4a659b3f8000000000000000ed71308d7ffffffffffffffef533285c <|
  consChunk 288 0x8000000000000000614866547fffffffffffffffa39148898000000000000000c6963393 <|
  consChunk 288 0x7fffffffffffffffb57822e07fffffffffffffffb6ae347780000000000000005fb095e6 <|
  consChunk 288 0x7fffffffffffffffe9004f33800000000000000057e95ca18000000000000000011e10fe <|
  consChunk 288 0x7ffffffffffffffff211d3a5800000000000000033affd207fffffffffffffffd5c9fe7f <|
  consChunk 288 0x7fffffffffffffffdb16b46d7ffffffffffffffff560d1817fffffffffffffffc84c1190 <|
  consChunk 288 0x800000000004775319904b4a8000000000b84f136ecd9a637ffffffffffffffffd8eb635 <|
  consChunk 288 0x8000000000000485490bcca88000000000001d6677b1b7ba8000000000002995437f542c <|
  consChunk 288 0x8000000000000ecff75d8f218000000000000086ffd8db4d80000000000005319be563d7 <|
  consChunk 288 0x80000000000000afb107633c800000000000003c88ce079980000000000002d17fdbab9e <|
  consChunk 288 0x8000000000000007ce15f6cd80000000000000050deb6a5f8000000000000003a63fc201 <|
  consChunk 288 0x8000000000000002eeaa2862800000000000000207de9931800000000000001e78d09c87 <|
  consChunk 288 0x8000000000000003609a9893800000000000001696a5d263800000000000000087dcf495 <|
  consChunk 288 0x8000000000000003787708078000000000000001914e114a800000000000000a42e698a2 <|
  consChunk 288 0x8000000000000000f487160f8000000000000001faf3c2808000000000000009e42824ef <|
  0x8000000000009ad02098b2c280000000000032ff34b13c278000000000000000276e8109

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5393` pass. -/
theorem node5393_first : firstCheck 5393 node5393 = true := by
  cega

/-- The fields `13` to `24` of the node `5393` pass. -/
theorem node5393_second : fieldsCheck 13 12 5393 node5393 = true := by
  cega

/-- The stored value of the node `5394`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5394 : ℕ :=
  consChunk 288 0x8000000000000001f7f4dfb680000000000000077b45e9b17fffffffffffffed6285a2ee <|
  consChunk 288 0x80000000000000013e84f6827ffffffffffffffe0eef78307ffffffffffffffdb761f5fa <|
  consChunk 288 0x7fffffffffffffff4c7e92608000000000000000ea441cc37ffffffffffffffef88021ab <|
  consChunk 288 0x8000000000000000601efc9c7fffffffffffffffa47f1ae08000000000000000c4360461 <|
  consChunk 288 0x7fffffffffffffffb63f37397fffffffffffffffb7caabc480000000000000005ea9159c <|
  consChunk 288 0x7fffffffffffffffe916b479800000000000000056c91fa9800000000000000000f374d7 <|
  consChunk 288 0x7ffffffffffffffff26820e18000000000000000332598847fffffffffffffffd6703fa3 <|
  consChunk 288 0x7fffffffffffffffdb95e0e97ffffffffffffffff5ad82d07fffffffffffffffc9007660 <|
  consChunk 288 0x8000000000046ee6c16133c98000000000b72ad8423180577ffffffffffffffffd7a84b4 <|
  consChunk 288 0x80000000000004833faf77b88000000000001d1a38e297298000000000002972ee414f81 <|
  consChunk 288 0x8000000000000ebbebecb7a38000000000000084197b97e18000000000000520834a5e43 <|
  consChunk 288 0x80000000000000ad48ff4344800000000000003c77947f8680000000000002c8ee393c8c <|
  consChunk 288 0x8000000000000007a6cda4e98000000000000004f3850eab8000000000000003a140b873 <|
  consChunk 288 0x8000000000000002d90c3364800000000000000204034441800000000000001de2e15561 <|
  consChunk 288 0x8000000000000003460ee2128000000000000016537a002d8000000000000000814d6133 <|
  consChunk 288 0x800000000000000373600438800000000000000185c4260c800000000000000a329cd8fa <|
  consChunk 288 0x8000000000000000f0db2e368000000000000001f8ce04fc8000000000000009c0b30453 <|
  0x8000000000009a891342aa7c80000000000032cc108b6810800000000000000027487872

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5394` pass. -/
theorem node5394_first : firstCheck 5394 node5394 = true := by
  cega

/-- The fields `13` to `24` of the node `5394` pass. -/
theorem node5394_second : fieldsCheck 13 12 5394 node5394 = true := by
  cega

/-- The stored value of the node `5395`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5395 : ℕ :=
  consChunk 288 0x8000000000000001f1d74ca780000000000000075ec00cde7fffffffffffffeda1ca2cee <|
  consChunk 288 0x80000000000000013a9d05067ffffffffffffffe1553ea8d7ffffffffffffffdbf3b3764 <|
  consChunk 288 0x7fffffffffffffff4e77c1778000000000000000e72c1a497ffffffffffffffefba6c8a0 <|
  consChunk 288 0x80000000000000005f0454627fffffffffffffffa5588a9c8000000000000000c1f40f4b <|
  consChunk 288 0x7fffffffffffffffb6f7032f7fffffffffffffffb8e33ae080000000000000005db41991 <|
  consChunk 288 0x7fffffffffffffffe9239d09800000000000000055b40eb6800000000000000000c42dfe <|
  consChunk 288 0x7ffffffffffffffff2c1d4e6800000000000000032a5c9627fffffffffffffffd7144e81 <|
  consChunk 288 0x7fffffffffffffffdc10cc057ffffffffffffffff5fdd6d87fffffffffffffffc9ad7b41 <|
  consChunk 288 0x800000000004668559c249408000000000b608ba14b0126d7ffffffffffffffffd62a1f3 <|
  consChunk 288 0x8000000000000481689cdfa58000000000001ccd9d24c2868000000000002951775b2f1e <|
  consChunk 288 0x8000000000000ea82bca5ac880000000000000811aaae710800000000000050f271be2ad <|
  consChunk 288 0x80000000000000aacfca1800800000000000003c7001ca7d80000000000002c02fdbf693 <|
  consChunk 288 0x800000000000000780b88e3d8000000000000004d9d3a2d780000000000000039dd83da0 <|
  consChunk 288 0x8000000000000002c2b6d6ee800000000000000200760b08800000000000001d4774e716 <|
  consChunk 288 0x80000000000000032a7ff95c800000000000001611d8a70980000000000000007b9178f9 <|
  consChunk 288 0x800000000000000370106312800000000000000179dac19a800000000000000a21aebd7f <|
  consChunk 288 0x8000000000000000ed3ddc868000000000000001f7b3098d80000000000000099cf40692 <|
  0x8000000000009a420d0018f780000000000032991521033780000000000000002722aadd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5395` pass. -/
theorem node5395_first : firstCheck 5395 node5395 = true := by
  cega

/-- The fields `13` to `24` of the node `5395` pass. -/
theorem node5395_second : fieldsCheck 13 12 5395 node5395 = true := by
  cega

/-- The stored value of the node `5396`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5396 : ℕ :=
  consChunk 288 0x8000000000000001ebb672258000000000000007429667367fffffffffffffede04d8529 <|
  consChunk 288 0x800000000000000136b005027ffffffffffffffe1bb557c87ffffffffffffffdc70bd0c3 <|
  consChunk 288 0x7fffffffffffffff507a983e8000000000000000e41974127ffffffffffffffefed347f3 <|
  consChunk 288 0x80000000000000005de603f37fffffffffffffffa63b2c3a8000000000000000bfabcf6a <|
  consChunk 288 0x7fffffffffffffffb7b515d27fffffffffffffffb9f6eae580000000000000005cb86d97 <|
  consChunk 288 0x7fffffffffffffffe93741928000000000000000549e51d18000000000000000009a1093 <|
  consChunk 288 0x7ffffffffffffffff31640f680000000000000003221d6727fffffffffffffffd7b551f3 <|
  consChunk 288 0x7fffffffffffffffdc8b2fd57ffffffffffffffff64912b27fffffffffffffffca5b260f <|
  consChunk 288 0x8000000000045e35d03bbe538000000000b4e88c19de54c77ffffffffffffffffd4e43e1 <|
  consChunk 288 0x800000000000047f7e62bf748000000000001c81ab8225c6800000000000292fcd4bee07 <|
  consChunk 288 0x8000000000000e948c7e5644800000000000007e1eb0e5e780000000000004fdea9f31df <|
  consChunk 288 0x80000000000000a85b773fa7800000000000003c694e3c2280000000000002b780b24a1f <|
  consChunk 288 0x80000000000000075b8251a18000000000000004c146aabf80000000000000039b27c64d <|
  consChunk 288 0x8000000000000002ac1b5ec28000000000000001fd9ee764800000000000001cad50b735 <|
  consChunk 288 0x80000000000000030f4036428000000000000015d15f1c43800000000000000076fa8d85 <|
  consChunk 288 0x80000000000000036db6555a80000000000000016da99fec800000000000000a1135e601 <|
  consChunk 288 0x8000000000000000e9aee3028000000000000001f71ea6b58000000000000009794dfa94 <|
  0x80000000000099fb092a0ac780000000000032663f568bc2800000000000000026fd1a85

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5396` pass. -/
theorem node5396_first : firstCheck 5396 node5396 = true := by
  cega

/-- The fields `13` to `24` of the node `5396` pass. -/
theorem node5396_second : fieldsCheck 13 12 5396 node5396 = true := by
  cega

/-- The stored value of the node `5397`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5397 : ℕ :=
  consChunk 288 0x8000000000000001e55aea1a8000000000000007268e69e77fffffffffffffee1e473732 <|
  consChunk 288 0x800000000000000132920f7d7ffffffffffffffe224248f37ffffffffffffffdcf061319 <|
  consChunk 288 0x7fffffffffffffff52ab8d698000000000000000e0fe40627fffffffffffffff022c96e1 <|
  consChunk 288 0x80000000000000005cb3e10a7fffffffffffffffa74104b78000000000000000bd3d0b1e <|
  consChunk 288 0x7fffffffffffffffb88c69aa7fffffffffffffffbb04ea9980000000000000005b9fd4e1 <|
  consChunk 288 0x7fffffffffffffffe95fe63f8000000000000000537d77568000000000000000007db2e9 <|
  consChunk 288 0x7ffffffffffffffff35dcf048000000000000000318cc2957fffffffffffffffd8529298 <|
  consChunk 288 0x7fffffffffffffffdd085f7b7ffffffffffffffff6878f3b7fffffffffffffffcb108bc5 <|
  consChunk 288 0x80000000000455fef8bdc9818000000000b3ca1ff397b3d27ffffffffffffffffd43be5b <|
  consChunk 288 0x800000000000047d3b5997828000000000001c376c5d6660800000000000290ce8f6eb82 <|
  consChunk 288 0x8000000000000e80e1f1f912800000000000007b3d69ceab80000000000004ed2f34f354 <|
  consChunk 288 0x80000000000000a5ff6ba80d800000000000003c56a84ba380000000000002af18fc718b <|
  consChunk 288 0x800000000000000736e49ac28000000000000004a806e02e8000000000000003971374a5 <|
  consChunk 288 0x80000000000000029596139f8000000000000001fb4b2703800000000000001c19c43740 <|
  consChunk 288 0x8000000000000002f4f1c130800000000000001591b8cccb80000000000000007292f114 <|
  consChunk 288 0x80000000000000036af6bf5e80000000000000016164478a800000000000000a01d4520a <|
  consChunk 288 0x8000000000000000e62e04d68000000000000001f634c0cd80000000000000095655d5cb <|
  0x80000000000099b40f769093800000000000323393c740ed800000000000000026d7cb21

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5397` pass. -/
theorem node5397_first : firstCheck 5397 node5397 = true := by
  cega

/-- The fields `13` to `24` of the node `5397` pass. -/
theorem node5397_second : fieldsCheck 13 12 5397 node5397 = true := by
  cega

/-- The stored value of the node `5398`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5398 : ℕ :=
  consChunk 288 0x8000000000000001dea07b4580000000000000070a80ef947fffffffffffffee5bdc89fc <|
  consChunk 288 0x80000000000000012e2670457ffffffffffffffe291938237ffffffffffffffdd74b1b1e <|
  consChunk 288 0x7fffffffffffffff55225a358000000000000000ddd150d97fffffffffffffff05cc2f1e <|
  consChunk 288 0x80000000000000005b6371857fffffffffffffffa87afcaf8000000000000000ba92b09f <|
  consChunk 288 0x7fffffffffffffffb98958867fffffffffffffffbc0cbef080000000000000005a5bc841 <|
  consChunk 288 0x7fffffffffffffffe9a6ce058000000000000000524aabda800000000000000000749735 <|
  consChunk 288 0x7ffffffffffffffff393a1d9800000000000000030de122c7fffffffffffffffd8eba43c <|
  consChunk 288 0x7fffffffffffffffdd8a92a67ffffffffffffffff6b45cfb7fffffffffffffffcbd24f35 <|
  consChunk 288 0x8000000000044de62210f2078000000000b2ad4eefd1e1f17ffffffffffffffffd47289a <|
  consChunk 288 0x800000000000047a75d4f8c58000000000001befbfe90fac80000000000028e81a2b7a19 <|
  consChunk 288 0x8000000000000e6d08fd47dd80000000000000788f05d94180000000000004dd4ade77a2 <|
  consChunk 288 0x80000000000000a3cc0389f4800000000000003c2fd84e9d80000000000002a728de7da3 <|
  consChunk 288 0x800000000000000712bb3a2d80000000000000048d1b26c88000000000000003902faa79 <|
  consChunk 288 0x80000000000000028005cce48000000000000001f91a4695800000000000001b9189bebe <|
  consChunk 288 0x8000000000000002dc56a759800000000000001552b8304e80000000000000006d6b74a8 <|
  consChunk 288 0x8000000000000003668494ee800000000000000155a4d1c78000000000000009f3dd09ac <|
  consChunk 288 0x8000000000000000e2bb064e8000000000000001f4250403800000000000000934ce15bc <|
  0x800000000000996d3734efba800000000000320120642cf2800000000000000026b2a880

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5398` pass. -/
theorem node5398_first : firstCheck 5398 node5398 = true := by
  cega

/-- The fields `13` to `24` of the node `5398` pass. -/
theorem node5398_second : fieldsCheck 13 12 5398 node5398 = true := by
  cega

/-- The stored value of the node `5399`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5399 : ℕ :=
  consChunk 288 0x8000000000000001d77d93b68000000000000006ee61fd7f7fffffffffffffee99195ba0 <|
  consChunk 288 0x80000000000000012965942f7ffffffffffffffe30424b117ffffffffffffffddfe4050a <|
  consChunk 288 0x7fffffffffffffff57e50ffb8000000000000000da9013387fffffffffffffff09b8c7fb <|
  consChunk 288 0x800000000000000059f216567fffffffffffffffa9ed5d9c8000000000000000b7a7331a <|
  consChunk 288 0x7fffffffffffffffbaaf0b1b7fffffffffffffffbd0e6032800000000000000058e87a71 <|
  consChunk 288 0x7fffffffffffffffea0e4cb38000000000000000510422b4800000000000000000800580 <|
  consChunk 288 0x7ffffffffffffffff3b69959800000000000000030138e2e7fffffffffffffffd9807e58 <|
  consChunk 288 0x7fffffffffffffffde1270877ffffffffffffffff6ce4c5a7fffffffffffffffcca1abf1 <|
  consChunk 288 0x80000000000445edf32d57988000000000b1920171981bd67ffffffffffffffffd5982c1 <|
  consChunk 288 0x80000000000004772e90e2498000000000001bab33f4387180000000000028c131d22eec <|
  consChunk 288 0x8000000000000e58ef77489480000000000000762c24774d80000000000004ce7bf01ed9 <|
  consChunk 288 0x80000000000000a1ce0348d9800000000000003bf730d763800000000000029fd3455183 <|
  consChunk 288 0x8000000000000006eefdebfd800000000000000472cb32ad80000000000000038735c83f <|
  consChunk 288 0x80000000000000026ce514d88000000000000001f702a56c800000000000001b195303d2 <|
  consChunk 288 0x8000000000000002c6de11a88000000000000015144ce820800000000000000067d83679 <|
  consChunk 288 0x80000000000000035fc0e10d80000000000000014b574f268000000000000009e79ca3d2 <|
  consChunk 288 0x8000000000000000df55acd28000000000000001f093f173800000000000000915682d4c <|
  0x8000000000009926b9e076f480000000000031cf079ac6708000000000000000268d975c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5399` pass. -/
theorem node5399_first : firstCheck 5399 node5399 = true := by
  cega

/-- The fields `13` to `24` of the node `5399` pass. -/
theorem node5399_second : fieldsCheck 13 12 5399 node5399 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
