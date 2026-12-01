/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0114
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1008` to `1015` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1008` to `1015`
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

* `node1008` to `node1015`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1008_first`, `_second` to `node1015_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1008`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1008 : ℕ :=
  consChunk 288 0x80000000000025a46761e9ee80000000000090dfccb0e5587fffffffffff63f8b047372d <|
  consChunk 288 0x80000000000011d2058c990e7fffffffffffd9870f4259637fffffffffffdb9d38876980 <|
  consChunk 288 0x7ffffffffffff5432e71a1dc8000000000000890c5a7cfcb7fffffffffffe813baa1541c <|
  consChunk 288 0x8000000000000317944753857ffffffffffff9fff8b99ca18000000000000f6a1640cbbb <|
  consChunk 288 0x7ffffffffffffba7d9942ceb7ffffffffffffb832f2af72e8000000000000967d47c756c <|
  consChunk 288 0x7ffffffffffffcefc5137d83800000000000053c067a4f8380000000000001d0bdae8d05 <|
  consChunk 288 0x7ffffffffffffe1662b9ae8a80000000000003ae812f6a497ffffffffffffd043a187c0f <|
  consChunk 288 0x7ffffffffffffc908fdc95ca800000000000002f967f2e067ffffffffffffce501e3bb41 <|
  consChunk 288 0x80000000006ebd0ba3ba2a958000000000a1b6f685f620487fffffffffffffdcee37a656 <|
  consChunk 288 0x80000000001dde326aeb84028000000000274b703b2d12ed8000000000355a9d484b8d41 <|
  consChunk 288 0x800000000010d372d7f417da800000000016dd2823a8bbaf800000000015b3947d2398b5 <|
  consChunk 288 0x80000000000226c3dc51a0a2800000000004779580b5185d80000000000594a3a6aed27c <|
  consChunk 288 0x80000000000102841a0187ae80000000000b8d283cb38f0e800000000017be0e13f5ae17 <|
  consChunk 288 0x800000000000c2c6aa722ec6800000000008f8cde97bb87f800000000000cf3f51cf8bb9 <|
  consChunk 288 0x80000000000037482bdb7058800000000000a7b4abacc1d680000000000535f6496d08bd <|
  consChunk 288 0x80000000000ad98b7bb97fbf80000000000050040eec2f948000000000080b4cdb7d1912 <|
  consChunk 288 0x8000000000001052b6a8d205800000000008ad9247900a6380000000000070b4211c6346 <|
  0x80000000000057934520eaf580000000000213c490463d94800000000000000341b6edfb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1008` pass. -/
theorem node1008_first : firstCheck 1008 node1008 = true := by
  cega

/-- The fields `13` to `24` of the node `1008` pass. -/
theorem node1008_second : fieldsCheck 13 12 1008 node1008 = true := by
  cega

/-- The stored value of the node `1009`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1009 : ℕ :=
  consChunk 288 0x80000000000024123e22b40f8000000000008afe40a4e6987fffffffffff6a5d0093f3c2 <|
  consChunk 288 0x80000000000011196d92cf8e7fffffffffffdb1ea6ab87527fffffffffffdd117999763e <|
  consChunk 288 0x7ffffffffffff5b8edb632db8000000000000834babc56867fffffffffffe90b2b4fd61b <|
  consChunk 288 0x80000000000003060fa8938f7ffffffffffffa5385efd3408000000000000ed4526c977e <|
  consChunk 288 0x7ffffffffffffbeb32941af07ffffffffffffbae4c6d892d8000000000000912455e0d4a <|
  consChunk 288 0x7ffffffffffffd0166ac21b08000000000000510d7d64f5580000000000001ba2acb8395 <|
  consChunk 288 0x7ffffffffffffe31fdb985e28000000000000372bd1028297ffffffffffffd1f535876ca <|
  consChunk 288 0x7ffffffffffffcc2a21e02c1800000000000002fc94f59ea7ffffffffffffcf64f7b37cc <|
  consChunk 288 0x800000000069fde82bc176b980000000009b34283b1422c07fffffffffffffe617d6daf7 <|
  consChunk 288 0x80000000001c8e48659bc07c8000000000257e4aa4ed186c800000000032f23e3111ea33 <|
  consChunk 288 0x800000000010399b134783a9800000000016147f2a1c065d800000000014d4d9224f42a1 <|
  consChunk 288 0x8000000000021dc2d2131f38800000000004741e92c1aa4480000000000573bc8a69ab54 <|
  consChunk 288 0x800000000000f22b130dc7fb80000000000b61974620187a8000000000166b09514d869e <|
  consChunk 288 0x800000000000ac2dd3ba693680000000000885e991c936a3800000000000e9b9b43ed7fc <|
  consChunk 288 0x800000000000361d81a773ce8000000000009b0e88a2777780000000000535057fbf99f9 <|
  consChunk 288 0x80000000000a5da5f0cbdf56800000000000403d460f02618000000000078513ea7b1e87 <|
  consChunk 288 0x8000000000000fa81e98e4bc800000000008697e3033c4678000000000005cf6e3b79684 <|
  0x800000000000559624d2d2a0800000000002061f3e0294ce80000000000000032c002faa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1009` pass. -/
theorem node1009_first : firstCheck 1009 node1009 = true := by
  cega

/-- The fields `13` to `24` of the node `1009` pass. -/
theorem node1009_second : fieldsCheck 13 12 1009 node1009 = true := by
  cega

/-- The stored value of the node `1010`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1010 : ℕ :=
  consChunk 288 0x8000000000002290b49d175a8000000000008554c69044b97fffffffffff7080f4df8f6c <|
  consChunk 288 0x80000000000010676d021bb87fffffffffffdca5d63962747fffffffffffde7885bcbd34 <|
  consChunk 288 0x7ffffffffffff629f0a06e8a80000000000007dbe97c25d97fffffffffffe9f8e548434a <|
  consChunk 288 0x80000000000002f437ba8ffc7ffffffffffffaa2a2e542948000000000000e43b1e66287 <|
  consChunk 288 0x7ffffffffffffc2ab915e5617ffffffffffffbd7fddccfef80000000000008bf4d4e5731 <|
  consChunk 288 0x7ffffffffffffd13434371c480000000000004e6b9acb99580000000000001a49daabcce <|
  consChunk 288 0x7ffffffffffffe4c447a62cd800000000000033a6fc717f97ffffffffffffd39a063dac2 <|
  consChunk 288 0x7ffffffffffffcf219d8656c800000000000002facd875387ffffffffffffd07b86e66cb <|
  consChunk 288 0x800000000065743351f03033800000000094f86e7d60aa577fffffffffffffee7210d18e <|
  consChunk 288 0x80000000001b4cd3bb157c32800000000023c5f0dba9f04a800000000030a68b551ada2a <|
  consChunk 288 0x80000000000fa632347a3895800000000015517a72137e26800000000013fe02fb18f747 <|
  consChunk 288 0x80000000000216e93a2e1a2a8000000000046edb19759d1880000000000552670a5b6729 <|
  consChunk 288 0x800000000000e2d2849eaa9880000000000b33739e9c4fbd8000000000152a953808615a <|
  consChunk 288 0x80000000000097e9ea37729d80000000000817db2040e58380000000000104235841b418 <|
  consChunk 288 0x800000000000382a747c08128000000000008f65ef710d4e80000000000531e922c79e7f <|
  consChunk 288 0x800000000009e550012d0b7f80000000000033410c70270b800000000007063e6b4689e6 <|
  consChunk 288 0x8000000000000f040f12370680000000000825ee15413af88000000000004c0ac04e6761 <|
  0x80000000000054d2dd3c04ba800000000001f8dc76f8f93a800000000000000316ebe7c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1010` pass. -/
theorem node1010_first : firstCheck 1010 node1010 = true := by
  cega

/-- The fields `13` to `24` of the node `1010` pass. -/
theorem node1010_second : fieldsCheck 13 12 1010 node1010 = true := by
  cega

/-- The stored value of the node `1011`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1011 : ℕ :=
  consChunk 288 0x800000000000211f5b2c6dc58000000000007fe2acbc81cb7fffffffffff7665de839c6c <|
  consChunk 288 0x8000000000000fbbfcb7fdc07fffffffffffde1cfe1797e97fffffffffffdfd26e0830ca <|
  consChunk 288 0x7ffffffffffff6964df0d34c8000000000000786557b11407fffffffffffeadd1d36548f <|
  consChunk 288 0x80000000000002e22c4ae42e7ffffffffffffaed823fcea08000000000000db82ed61398 <|
  consChunk 288 0x7ffffffffffffc669c37fd727ffffffffffffc00433230c7800000000000086ef2695713 <|
  consChunk 288 0x7ffffffffffffd25424a8a5480000000000004bdb6ddeb9a80000000000001900cdbaebb <|
  consChunk 288 0x7ffffffffffffe65428503e680000000000003056e5f39867ffffffffffffd531eb33f89 <|
  consChunk 288 0x7ffffffffffffd1f112aa1e7800000000000002f4bb5dc717ffffffffffffd1929e9147f <|
  consChunk 288 0x8000000000611e9fc4ec3e0280000000008f0143ac50066f7ffffffffffffff60b4dd7b5 <|
  consChunk 288 0x80000000001a1958771f768580000000002221f5fa3d4d2380000000002e764e00cae5b0 <|
  consChunk 288 0x80000000000f18f13f2649e2800000000014941da6c181cc8000000000132f29ad62b4db <|
  consChunk 288 0x80000000000211decb63e47a80000000000467eba2c590b280000000000530dd31ff4a03 <|
  consChunk 288 0x800000000000d46dbf91a26d80000000000b03164f57260c800000000013fbe870e9fd5a <|
  consChunk 288 0x80000000000085ce6c20e269800000000007ae938d03bbc68000000000011e3aee9a01c0 <|
  consChunk 288 0x8000000000003cf37b9ce7c780000000000084aa8efc55a08000000000052cbd153ff4b1 <|
  consChunk 288 0x80000000000970ad13d527ff80000000000028cb188db3388000000000068e992eb4059a <|
  consChunk 288 0x8000000000000e666c2f37ad800000000007e30c76a3b7cf8000000000003db4670dec18 <|
  0x8000000000005510c35f43ec800000000001ebfab87ebca1800000000000000302771397

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1011` pass. -/
theorem node1011_first : firstCheck 1011 node1011 = true := by
  cega

/-- The fields `13` to `24` of the node `1011` pass. -/
theorem node1011_second : fieldsCheck 13 12 1011 node1011 = true := by
  cega

/-- The stored value of the node `1012`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1012 : ℕ :=
  consChunk 288 0x8000000000001fbdbb46166f8000000000007aa71091eb657fffffffffff7c0d352abd16 <|
  consChunk 288 0x8000000000000f170dbab1607fffffffffffdf84870b1a8a7fffffffffffe11f5298ffa4 <|
  consChunk 288 0x7ffffffffffff6fe1faa9bfe8000000000000733fd4e19b37fffffffffffebb80d6531a9 <|
  consChunk 288 0x80000000000002d0093f7d6f7ffffffffffffb3455be0ad88000000000000d31bd547e1a <|
  consChunk 288 0x7ffffffffffffc9f09e06b737ffffffffffffc271dfefb9b8000000000000821367943fd <|
  consChunk 288 0x7ffffffffffffd374e3db2eb8000000000000495d775b4e2800000000000017c6ed99e19 <|
  consChunk 288 0x7ffffffffffffe7d03ad757880000000000002d38ee98b427ffffffffffffd6bcd0ea36c <|
  consChunk 288 0x7ffffffffffffd49a255ba9a800000000000002eaf599cee7ffffffffffffd2a93544802 <|
  consChunk 288 0x80000000005cfbc97f3302e98000000000894c090429ba3c7ffffffffffffffcf1255659 <|
  consChunk 288 0x800000000018f3528add5f1580000000002091e0f5d131a680000000002c604a480f22b9 <|
  consChunk 288 0x80000000000e919415225dde800000000013dc616ee0eb628000000000126858a68f5821 <|
  consChunk 288 0x8000000000020e57a3d430b18000000000045f6eb88b9d648000000000050f540f7332c2 <|
  consChunk 288 0x800000000000c6f02e0b2d5080000000000ad0d280534616800000000012de37445cda79 <|
  consChunk 288 0x80000000000075b060e7b64180000000000749fe49f6a56480000000000137caf0136ad2 <|
  consChunk 288 0x8000000000004408430c4caf8000000000007acc8f8bc61f800000000005259f972ef5ad <|
  consChunk 288 0x800000000008ffd7ff4d10f0800000000000209a368bb6878000000000061deaa51ca60a <|
  consChunk 288 0x8000000000000dcf15574b56800000000007a0ffaae0a4ea80000000000031ba015ac771 <|
  0x800000000000554d0b88b748800000000001df78569187d28000000000000002ee9e756b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1012` pass. -/
theorem node1012_first : firstCheck 1012 node1012 = true := by
  cega

/-- The fields `13` to `24` of the node `1012` pass. -/
theorem node1012_second : fieldsCheck 13 12 1012 node1012 = true := by
  cega

/-- The stored value of the node `1013`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1013 : ℕ :=
  consChunk 288 0x8000000000001e6b5823a89580000000000075a0e4bd74ab7fffffffffff817891a5bc40 <|
  consChunk 288 0x8000000000000e7889b940497fffffffffffe0dce172be7a7fffffffffffe25f6121b69a <|
  consChunk 288 0x7ffffffffffff76183054e6880000000000006e4daf20f407fffffffffffec89f51d9576 <|
  consChunk 288 0x80000000000002bde6a2946d7ffffffffffffb774e623c1e8000000000000cb04bf71fd6 <|
  consChunk 288 0x7ffffffffffffcd42ed90a987ffffffffffffc4c917ad76280000000000007d6175b27f5 <|
  consChunk 288 0x7ffffffffffffd49547df385800000000000046f20cd473e8000000000000169ba448816 <|
  consChunk 288 0x7ffffffffffffe9393d4ecb880000000000002a4a884dea47ffffffffffffd83ab6dbb58 <|
  consChunk 288 0x7ffffffffffffd71e78d6fe3800000000000002de01955e07ffffffffffffd3be64d8e32 <|
  consChunk 288 0x8000000000590a2258946aea800000000083d6206d34551a80000000000000033067c59e <|
  consChunk 288 0x800000000017da3fcbf40b6080000000001f15238f081f7680000000002a634e5b08919c <|
  consChunk 288 0x80000000000e0fd8340ba2038000000000132a3adb9163ae800000000011a989e3224c4a <|
  consChunk 288 0x8000000000020c1180f5a39280000000000455836f8d904f800000000004edf8e1321fdb <|
  consChunk 288 0x800000000000ba4d6bb87cf680000000000a9cf6cefdac82800000000011d0b53f4aa857 <|
  consChunk 288 0x80000000000067668b02d03f800000000006ea020aa0330780000000000150a7a1b583e2 <|
  consChunk 288 0x8000000000004d0344f3d56180000000000071bca4400c6b8000000000051cb0d11866bd <|
  consChunk 288 0x80000000000892e3b3ef2e4c8000000000001a70844b04d6800000000005b3f42cb3096c <|
  consChunk 288 0x8000000000000d3de5e91bda8000000000075fea3cf3913a80000000000027e3c6d0e01c <|
  0x8000000000005587cd525bee800000000001d3538078cb2a8000000000000002db5e9efa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1013` pass. -/
theorem node1013_first : firstCheck 1013 node1013 = true := by
  cega

/-- The fields `13` to `24` of the node `1013` pass. -/
theorem node1013_second : fieldsCheck 13 12 1013 node1013 = true := by
  cega

/-- The stored value of the node `1014`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1014 : ℕ :=
  consChunk 288 0x8000000000001d27afb953ae80000000000070cef736922d7fffffffffff86a9a880adc3 <|
  consChunk 288 0x8000000000000de053bc98c67fffffffffffe226841e65ad7fffffffffffe392d35edd75 <|
  consChunk 288 0x7ffffffffffff7c0982a06198000000000000698e44210a27fffffffffffed5317f053e0 <|
  consChunk 288 0x80000000000002abd8cf26f37ffffffffffffbb69c7a403b8000000000000c33c4690a24 <|
  consChunk 288 0x7ffffffffffffd0636d9399b7ffffffffffffc70a2515977800000000000078d8f69b233 <|
  consChunk 288 0x7ffffffffffffd5b451d3d77800000000000044995be6a278000000000000157e6052fd1 <|
  consChunk 288 0x7ffffffffffffea8febcf6ad80000000000002789366e4777ffffffffffffd9abad745d3 <|
  consChunk 288 0x7ffffffffffffd97fad08436800000000000002ce5447f177ffffffffffffd4d168d0ad0 <|
  consChunk 288 0x80000000005547e64f58f7d680000000007e9d0121f60a398000000000000008d52b7f28 <|
  consChunk 288 0x800000000016cda73161700a80000000001dab14c6b8af7f8000000000287e3dbfb3cdf3 <|
  consChunk 288 0x80000000000d937bbdabf69a8000000000127da0ffbae43c800000000010f2a2a049641b <|
  consChunk 288 0x8000000000020ad13c08236e8000000000044a4b6a4415ef800000000004ccef1be19027 <|
  consChunk 288 0x800000000000ae7959c7c4f980000000000a67ce77d35b81800000000010d296d2a75e25 <|
  consChunk 288 0x8000000000005ac99cfdcc1e8000000000068e818d2a318b80000000000168ad2afc6e32 <|
  consChunk 288 0x8000000000005789278e5aea800000000000696c18dc51038000000000051212795ae090 <|
  consChunk 288 0x80000000000829dbe6fd8adb8000000000001613a6048b0880000000000550734f637858 <|
  consChunk 288 0x8000000000000cb2b5df98f08000000000071feb2c36e2348000000000001ffc6988d88d <|
  0x80000000000055c1206e4297800000000001c78a4573143d8000000000000002c8b3fba4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1014` pass. -/
theorem node1014_first : firstCheck 1014 node1014 = true := by
  cega

/-- The fields `13` to `24` of the node `1014` pass. -/
theorem node1014_second : fieldsCheck 13 12 1014 node1014 = true := by
  cega

/-- The stored value of the node `1015`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1015 : ℕ :=
  consChunk 288 0x8000000000001bf23bfefd948000000000006c2ff7172c697fffffffffff8ba244623668 <|
  consChunk 288 0x8000000000000d4e490a7fc17fffffffffffe361eaf68d897fffffffffffe4b9ed711c0c <|
  consChunk 288 0x7ffffffffffff81b81ba989480000000000006500b7df1777fffffffffffee13bce60a96 <|
  consChunk 288 0x8000000000000299f0bdba497ffffffffffffbf26f80b8358000000000000bbc0c1633d6 <|
  consChunk 288 0x7ffffffffffffd354c78ed977ffffffffffffc93566fff46800000000000074795f14107 <|
  consChunk 288 0x7ffffffffffffd6d129caffe800000000000042536e7e76a8000000000000146e95af12f <|
  consChunk 288 0x7ffffffffffffebd4fededd1800000000000024f28ea34247ffffffffffffdb0fd402de9 <|
  consChunk 288 0x7ffffffffffffdbbf5c78541800000000000002bc543db6e7ffffffffffffd5e19bade0f <|
  consChunk 288 0x800000000051b31a92ae7e1a8000000000799e4460b586ed800000000000000deada3521 <|
  consChunk 288 0x800000000015cd1c5191a58480000000001c52f0479f1d8c800000000026b016d27757e3 <|
  consChunk 288 0x80000000000d1c3d02611297800000000011d68fd628dabc8000000000104372e208dd3b <|
  consChunk 288 0x8000000000020a60e3198b0c8000000000043debd2f7b1a5800000000004ac4fb7c455fb <|
  consChunk 288 0x800000000000a3682ef8910780000000000a31a200746a1780000000000fe312eda6568d <|
  consChunk 288 0x8000000000004fb46c0e599d800000000006375c610d3ea98000000000017fbdf645e9f2 <|
  consChunk 288 0x8000000000006347faac22e980000000000061ccdcd6659a80000000000505e77a1d472e <|
  consChunk 288 0x800000000007c4c5bbd07291800000000000134cf3dd53b9800000000004f322ea5b91c9 <|
  consChunk 288 0x8000000000000c2d5a6f5c64800000000006e11e0c72d9fe80000000000019d15d08c4dc <|
  0x80000000000055f91b02db6d800000000001bc1a98cb61648000000000000002b69ad781

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1015` pass. -/
theorem node1015_first : firstCheck 1015 node1015 = true := by
  cega

/-- The fields `13` to `24` of the node `1015` pass. -/
theorem node1015_second : fieldsCheck 13 12 1015 node1015 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
