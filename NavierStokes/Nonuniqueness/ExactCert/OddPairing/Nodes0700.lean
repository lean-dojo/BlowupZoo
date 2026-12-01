/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0688
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5600` to `5607` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5600` to `5607`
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

* `node5600` to `node5607`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5600_first`, `_second` to `node5607_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5600`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5600 : ℕ :=
  consChunk 288 0x800000000000000017b32da180000000000000004cc6d35a7fffffffffffffff0c950551 <|
  consChunk 288 0x80000000000000000dd0c5d47fffffffffffffffe9c4d33e7fffffffffffffffe737cd9a <|
  consChunk 288 0x7ffffffffffffffff8352afc80000000000000000adf87757ffffffffffffffff46562f2 <|
  consChunk 288 0x8000000000000000044344e97ffffffffffffffffbf017f9800000000000000008c96d05 <|
  consChunk 288 0x7ffffffffffffffffcb2f9317ffffffffffffffffce595cb800000000000000004456210 <|
  consChunk 288 0x7ffffffffffffffffee764c2800000000000000003d26059800000000000000000032067 <|
  consChunk 288 0x7fffffffffffffffff6c1a028000000000000000024e2f2f7ffffffffffffffffe3dd8cd <|
  consChunk 288 0x7ffffffffffffffffe6c71e37fffffffffffffffffa155027ffffffffffffffffd924e76 <|
  consChunk 288 0x80000000000116e3429d6b0d800000000032ac4f03f71cd87fffffffffffffffffd68393 <|
  consChunk 288 0x80000000000001ef1eec2a67800000000000056e1c6332e58000000000000f50d1d22e50 <|
  consChunk 288 0x800000000000046e8d102c1f8000000000000004ab54db2680000000000000b7bca511bb <|
  consChunk 288 0x8000000000000017f7919b34800000000000001e7baf807e800000000000007428a9bf9d <|
  consChunk 288 0x800000000000000025cc218c80000000000000022993dcb58000000000000001fa185ecb <|
  consChunk 288 0x80000000000000007ca3fe7d8000000000000000c87ae2578000000000000002119c162d <|
  consChunk 288 0x80000000000000000472fea980000000000000032e5779e9800000000000000018cc55dc <|
  consChunk 288 0x8000000000000000ccbafcbf800000000000000039b2342280000000000000035a0abd2f <|
  consChunk 288 0x80000000000000000a401c74800000000000000084c01d1080000000000000011b5397a7 <|
  0x8000000000006ab9ec5d89f48000000000001718f988bfbb800000000000000011ad3b75

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5600` pass. -/
theorem node5600_first : firstCheck 5600 node5600 = true := by
  cega

/-- The fields `13` to `24` of the node `5600` pass. -/
theorem node5600_second : fieldsCheck 13 12 5600 node5600 = true := by
  cega

/-- The stored value of the node `5601`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5601 : ℕ :=
  consChunk 288 0x8000000000000000171598fe80000000000000004b44964c7fffffffffffffff10b5dc02 <|
  consChunk 288 0x80000000000000000d67ee417fffffffffffffffea533be67fffffffffffffffe7d57483 <|
  consChunk 288 0x7ffffffffffffffff87cf83880000000000000000aa39a5d7ffffffffffffffff4bf8ae3 <|
  consChunk 288 0x8000000000000000041ffafb7ffffffffffffffffc1cee7080000000000000000882406f <|
  consChunk 288 0x7ffffffffffffffffcd514317ffffffffffffffffcf1ae318000000000000000041bc26f <|
  consChunk 288 0x7ffffffffffffffffefb4d4e800000000000000003b73ca68000000000000000000c669a <|
  consChunk 288 0x7fffffffffffffffff66484780000000000000000236ac5d7ffffffffffffffffe4474bf <|
  consChunk 288 0x7ffffffffffffffffe769cbb7fffffffffffffffff9aa4fc7ffffffffffffffffda3fdf8 <|
  consChunk 288 0x800000000001150382b4ea3080000000003257ed02c60f2e7fffffffffffffffffddf83d <|
  consChunk 288 0x80000000000001ec3adcb15480000000000005641273fa488000000000000f3943fcf821 <|
  consChunk 288 0x80000000000004675807d0458000000000000004966d2b2780000000000000b648d307be <|
  consChunk 288 0x8000000000000017c586c293800000000000001e4aec2de380000000000000734763ac7a <|
  consChunk 288 0x8000000000000000253d3b4d8000000000000002241195e88000000000000001f5f54c99 <|
  consChunk 288 0x80000000000000007bcef49a8000000000000000c6d04e7d80000000000000020ad02f33 <|
  consChunk 288 0x80000000000000000370510a8000000000000003280490a5800000000000000017543e26 <|
  consChunk 288 0x8000000000000000cad4d0df8000000000000000396ba38c80000000000000035473df77 <|
  consChunk 288 0x80000000000000000a14f6d88000000000000000837a84fe8000000000000001190f2321 <|
  0x8000000000006a87ba63585d80000000000017024554e28c80000000000000001199323e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5601` pass. -/
theorem node5601_first : firstCheck 5601 node5601 = true := by
  cega

/-- The fields `13` to `24` of the node `5601` pass. -/
theorem node5601_second : fieldsCheck 13 12 5601 node5601 = true := by
  cega

/-- The stored value of the node `5602`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5602 : ℕ :=
  consChunk 288 0x80000000000000001675c244800000000000000049c369c67fffffffffffffff14cbd243 <|
  consChunk 288 0x80000000000000000cfd046b7fffffffffffffffeae35e967fffffffffffffffe874eff4 <|
  consChunk 288 0x7ffffffffffffffff8c6b21f80000000000000000a6766f67ffffffffffffffff51b95b6 <|
  consChunk 288 0x800000000000000003fbe74d7ffffffffffffffffc4b3d2280000000000000000839759d <|
  consChunk 288 0x7ffffffffffffffffcf83dd67ffffffffffffffffcfd87b4800000000000000003f0e790 <|
  consChunk 288 0x7fffffffffffffffff10173d8000000000000000039ba432800000000000000000163951 <|
  consChunk 288 0x7fffffffffffffffff5ff0ed8000000000000000021e6e5a7ffffffffffffffffe4aea5a <|
  consChunk 288 0x7ffffffffffffffffe80eaf17fffffffffffffffff936e887ffffffffffffffffdb60050 <|
  consChunk 288 0x800000000001132866c3e0ee80000000003203effde8392c7fffffffffffffffffe5d4eb <|
  consChunk 288 0x80000000000001e95be15697800000000000055a78b154af8000000000000f219eb1678a <|
  consChunk 288 0x80000000000004602089936880000000000000049911373e80000000000000b505c3fb88 <|
  consChunk 288 0x8000000000000017a03e5541800000000000001e2240f4ec800000000000007285599d3f <|
  consChunk 288 0x800000000000000024c08d71800000000000000223a94b838000000000000001f461888f <|
  consChunk 288 0x80000000000000007c61f9158000000000000000c61c467780000000000000020968c841 <|
  consChunk 288 0x8000000000000000048abf35800000000000000321c8cba8800000000000000018073663 <|
  consChunk 288 0x8000000000000000c950127e800000000000000039e7e9c780000000000000034fd69d08 <|
  consChunk 288 0x800000000000000009ea779d80000000000000008279feb380000000000000011738646a <|
  0x8000000000006a55817bb6be80000000000016eb9bb09af7800000000000000011853b5b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5602` pass. -/
theorem node5602_first : firstCheck 5602 node5602 = true := by
  cega

/-- The fields `13` to `24` of the node `5602` pass. -/
theorem node5602_second : fieldsCheck 13 12 5602 node5602 = true := by
  cega

/-- The stored value of the node `5603`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5603 : ℕ :=
  consChunk 288 0x800000000000000015e1900d8000000000000000485172287fffffffffffffff18c9d586 <|
  consChunk 288 0x80000000000000000c9b0d147fffffffffffffffeb6999e57fffffffffffffffe909b77a <|
  consChunk 288 0x7ffffffffffffffff90929f780000000000000000a2e60f17ffffffffffffffff56fbc2b <|
  consChunk 288 0x800000000000000003db21ce7ffffffffffffffffc7477f1800000000000000007f726ee <|
  consChunk 288 0x7ffffffffffffffffd17af437ffffffffffffffffd095bb5800000000000000003ca6b18 <|
  consChunk 288 0x7fffffffffffffffff2225b18000000000000000038234978000000000000000001e67f5 <|
  consChunk 288 0x7fffffffffffffffff5b035380000000000000000208ba337ffffffffffffffffe516968 <|
  consChunk 288 0x7ffffffffffffffffe8a86177fffffffffffffffff8da4397ffffffffffffffffdc69110 <|
  consChunk 288 0x80000000000111510e1bfb89800000000031b05c760ba2a07fffffffffffffffffec8065 <|
  consChunk 288 0x80000000000001e6793e79ca80000000000005511f741bca8000000000000f09e3b64531 <|
  consChunk 288 0x8000000000000458e92f63938000000000000004a712dd7380000000000000b3dcbc781b <|
  consChunk 288 0x800000000000001782633084800000000000001dfd303cd28000000000000071d5280040 <|
  consChunk 288 0x8000000000000000243734cb80000000000000022613f3658000000000000001f429ba48 <|
  consChunk 288 0x80000000000000007d6e931c8000000000000000c62857f280000000000000020b137b93 <|
  consChunk 288 0x800000000000000006cc6ad580000000000000031b7a010480000000000000001a299486 <|
  consChunk 288 0x8000000000000000c81f7b6e80000000000000003a8bb4a680000000000000034bfbde94 <|
  consChunk 288 0x800000000000000009c09c68800000000000000081b83a648000000000000001156d2b2c <|
  0x8000000000006a23391d83a080000000000016d4f90d199a800000000000000011715967

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5603` pass. -/
theorem node5603_first : firstCheck 5603 node5603 = true := by
  cega

/-- The fields `13` to `24` of the node `5603` pass. -/
theorem node5603_second : fieldsCheck 13 12 5603 node5603 = true := by
  cega

/-- The stored value of the node `5604`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5604 : ℕ :=
  consChunk 288 0x800000000000000015647842800000000000000046fa5d557fffffffffffffff1ca52379 <|
  consChunk 288 0x80000000000000000c4b1e247fffffffffffffffebdc56cd7fffffffffffffffe98972bb <|
  consChunk 288 0x7ffffffffffffffff93ccf37800000000000000009fb61d97ffffffffffffffff5b3edff <|
  consChunk 288 0x800000000000000003c1088d7ffffffffffffffffc9339f9800000000000000007c20305 <|
  consChunk 288 0x7ffffffffffffffffd2f78b37ffffffffffffffffd155917800000000000000003aceb61 <|
  consChunk 288 0x7fffffffffffffffff2e7ed48000000000000000036d15c380000000000000000023262e <|
  consChunk 288 0x7fffffffffffffffff59165b800000000000000001f842457ffffffffffffffffe5818c0 <|
  consChunk 288 0x7ffffffffffffffffe92bc997fffffffffffffffff8ae0347ffffffffffffffffdd43af6 <|
  consChunk 288 0x8000000000010f7c69a6110a8000000000315d39eb1229467ffffffffffffffffff0a9c6 <|
  consChunk 288 0x80000000000001e384eaa7af8000000000000547c7653a098000000000000ef216798f81 <|
  consChunk 288 0x8000000000000451b5cad9f58000000000000004acc6737a80000000000000b2ac397db0 <|
  consChunk 288 0x8000000000000017628f2b2b800000000000001dd288aa1f800000000000007121523993 <|
  consChunk 288 0x8000000000000000238cca9280000000000000022677b18d8000000000000001f2c2526c <|
  consChunk 288 0x80000000000000007d9aa7488000000000000000c63912c080000000000000020b764343 <|
  consChunk 288 0x8000000000000000085a71ae800000000000000314ffb51280000000000000001bcc36e2 <|
  consChunk 288 0x8000000000000000c6da0cac80000000000000003a9a1a948000000000000003483bc66e <|
  consChunk 288 0x8000000000000000099762e2800000000000000080efb252800000000000000113526852 <|
  0x80000000000069f0e2fa5a3d80000000000016be5dfe4d7f8000000000000000115d8bdd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5604` pass. -/
theorem node5604_first : firstCheck 5604 node5604 = true := by
  cega

/-- The fields `13` to `24` of the node `5604` pass. -/
theorem node5604_second : fieldsCheck 13 12 5604 node5604 = true := by
  cega

/-- The stored value of the node `5605`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5605 : ℕ :=
  consChunk 288 0x800000000000000015050da5800000000000000045c4e1557fffffffffffffff20579f76 <|
  consChunk 288 0x80000000000000000c126e347fffffffffffffffec3614fe7fffffffffffffffe9ee2f40 <|
  consChunk 288 0x7ffffffffffffffff95d4c9c800000000000000009d00d057ffffffffffffffff5e38a81 <|
  consChunk 288 0x800000000000000003af87c87ffffffffffffffffca46c0c8000000000000000079ddfc2 <|
  consChunk 288 0x7ffffffffffffffffd3d586a7ffffffffffffffffd219a768000000000000000039b0f45 <|
  consChunk 288 0x7fffffffffffffffff336e448000000000000000035d842d800000000000000000236df9 <|
  consChunk 288 0x7fffffffffffffffff5b11c4800000000000000001ee92ff7ffffffffffffffffe5f0e19 <|
  consChunk 288 0x7ffffffffffffffffe9927b57fffffffffffffffff8c0cd17ffffffffffffffffdde279c <|
  consChunk 288 0x8000000000010da9926081f68000000000310a913050553e7ffffffffffffffffff1904c <|
  consChunk 288 0x80000000000001e07fc03f44800000000000053e4409a9e88000000000000eda56a58b6a <|
  consChunk 288 0x800000000000044a8bebc84d80000000000000049e3ffe8c80000000000000b15dcc2184 <|
  consChunk 288 0x800000000000001739c2964b800000000000001d9d5f295080000000000000705a2f8b9d <|
  consChunk 288 0x800000000000000022c8d60b800000000000000221a2b6bf8000000000000001ee8aa7e2 <|
  consChunk 288 0x80000000000000007c4952c98000000000000000c59a27cb8000000000000002077b38bc <|
  consChunk 288 0x800000000000000007f8d2b780000000000000030e69dc2980000000000000001b6b3a90 <|
  consChunk 288 0x8000000000000000c51f86cc800000000000000039d52f51800000000000000343ed3d34 <|
  consChunk 288 0x8000000000000000096ec8bb80000000000000007fdf238d800000000000000110d82bb3 <|
  0x80000000000069be94f8fa8880000000000016a7d35711f880000000000000001149cbca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5605` pass. -/
theorem node5605_first : firstCheck 5605 node5605 = true := by
  cega

/-- The fields `13` to `24` of the node `5605` pass. -/
theorem node5605_second : fieldsCheck 13 12 5605 node5605 = true := by
  cega

/-- The stored value of the node `5606`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5606 : ℕ :=
  consChunk 288 0x800000000000000014c3a68d800000000000000044b158ec7fffffffffffffff23e11c75 <|
  consChunk 288 0x80000000000000000bf142ed7fffffffffffffffec768bfa7fffffffffffffffea37992f <|
  consChunk 288 0x7ffffffffffffffff96a6b64800000000000000009ac79567ffffffffffffffff5fe536e <|
  consChunk 288 0x800000000000000003a6b5237ffffffffffffffffca7e6aa8000000000000000078af100 <|
  consChunk 288 0x7ffffffffffffffffd4131067ffffffffffffffffd2e20da80000000000000000394fb09 <|
  consChunk 288 0x7fffffffffffffffff30de55800000000000000003538fe98000000000000000001f3527 <|
  consChunk 288 0x7fffffffffffffffff60fedd800000000000000001ebc1a77ffffffffffffffffe6649b7 <|
  consChunk 288 0x7ffffffffffffffffe9dc0987fffffffffffffffff9134b97ffffffffffffffffde44b72 <|
  consChunk 288 0x8000000000010bd8036f6f5d800000000030b86a6d3e6ba47fffffffffffffffffef2abe <|
  consChunk 288 0x80000000000001dd819ca7e080000000000005348e57d6768000000000000ec2e460b7b7 <|
  consChunk 288 0x8000000000000443727b0cf78000000000000004801304a980000000000000aff283edee <|
  consChunk 288 0x800000000000001707d359d9800000000000001d62940ecd800000000000006f7edb5806 <|
  consChunk 288 0x80000000000000002209a7fc800000000000000218e8fe4a8000000000000001e85172db <|
  consChunk 288 0x80000000000000007a27261a8000000000000000c422c8e28000000000000001ff8b3cd2 <|
  consChunk 288 0x80000000000000000609bc20800000000000000307e7d39480000000000000001933ea22 <|
  consChunk 288 0x8000000000000000c2f77dd2800000000000000038b555b680000000000000033ed3c6db <|
  consChunk 288 0x80000000000000000946cbaa80000000000000007e89bfd780000000000000010e3f248f <|
  0x800000000000698c97742c29800000000000169176ac72b4800000000000000011360298

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5606` pass. -/
theorem node5606_first : firstCheck 5606 node5606 = true := by
  cega

/-- The fields `13` to `24` of the node `5606` pass. -/
theorem node5606_second : fieldsCheck 13 12 5606 node5606 = true := by
  cega

/-- The stored value of the node `5607`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5607 : ℕ :=
  consChunk 288 0x8000000000000000149a6319800000000000000043b9c6977fffffffffffffff27475846 <|
  consChunk 288 0x80000000000000000be2f5da7fffffffffffffffeca2a6137fffffffffffffffea6af739 <|
  consChunk 288 0x7ffffffffffffffff9680e568000000000000000098f322e7ffffffffffffffff60868b4 <|
  consChunk 288 0x800000000000000003a4d2657ffffffffffffffffca06e7d80000000000000000785cc12 <|
  consChunk 288 0x7ffffffffffffffffd3d070d7ffffffffffffffffd3ad4128000000000000000039852cc <|
  consChunk 288 0x7fffffffffffffffff2856148000000000000000034e1de6800000000000000000176b7d <|
  consChunk 288 0x7fffffffffffffffff6a0a26800000000000000001ee6dc57ffffffffffffffffe6db6d0 <|
  consChunk 288 0x7ffffffffffffffffea0e0677fffffffffffffffff9984457ffffffffffffffffde7650a <|
  consChunk 288 0x8000000000010a07a29af06080000000003066cb2fdf76717fffffffffffffffffea266d <|
  consChunk 288 0x80000000000001daace0741e800000000000052abbc87fc88000000000000eac0456105b <|
  consChunk 288 0x800000000000043c6fd8b0f480000000000000046298420480000000000000ae7cf14ff9 <|
  consChunk 288 0x8000000000000016d2739647800000000000001d2e074e04800000000000006e9a9f4282 <|
  consChunk 288 0x8000000000000000216c9db88000000000000002113b71b58000000000000001e2d0e3bf <|
  consChunk 288 0x800000000000000078a3d69f8000000000000000c24892bb8000000000000001f6f1f6be <|
  consChunk 288 0x80000000000000000436dc7e800000000000000301a612f4800000000000000016e3df32 <|
  consChunk 288 0x8000000000000000c0d9511780000000000000003808cb8f8000000000000003393749fd <|
  consChunk 288 0x8000000000000000091f696f80000000000000007d3cfb7980000000000000010bdcacaf <|
  0x800000000000695adc04debd800000000000167b41a09b3d800000000000000011223502

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5607` pass. -/
theorem node5607_first : firstCheck 5607 node5607 = true := by
  cega

/-- The fields `13` to `24` of the node `5607` pass. -/
theorem node5607_second : fieldsCheck 13 12 5607 node5607 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
