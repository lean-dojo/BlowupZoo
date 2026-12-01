/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0703
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5720` to `5727` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5720` to `5727`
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

* `node5720` to `node5727`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5720_first`, `_second` to `node5727_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5720`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5720 : ℕ :=
  consChunk 288 0x800000000000000002aab7ef8000000000000000084659bb7fffffffffffffffe4ccb790 <|
  consChunk 288 0x8000000000000000018cc8367ffffffffffffffffd855aa57ffffffffffffffffd4450fd <|
  consChunk 288 0x7fffffffffffffffff1dab6a8000000000000000013538177ffffffffffffffffeb08ec8 <|
  consChunk 288 0x8000000000000000007b8d5f7fffffffffffffffff86d5aa800000000000000000fec805 <|
  consChunk 288 0x7fffffffffffffffff9e19ae7fffffffffffffffffaa33788000000000000000007e3199 <|
  consChunk 288 0x7fffffffffffffffffdce5b48000000000000000006d6dec7ffffffffffffffffffdb60c <|
  consChunk 288 0x7ffffffffffffffffff22fd6800000000000000000448f1b7fffffffffffffffffcf928b <|
  consChunk 288 0x7fffffffffffffffffd33ee27ffffffffffffffffff8883c7fffffffffffffffffba6b1b <|
  consChunk 288 0x800000000000758124bcb428800000000015bb54a0649ca17ffffffffffffffffff98800 <|
  consChunk 288 0x80000000000000e28c800c8780000000000002314ee40fe880000000000006d969e862ad <|
  consChunk 288 0x80000000000001ec778c07d180000000000000013b18e71e8000000000000046a7fc2ac5 <|
  consChunk 288 0x80000000000000093898bc7e800000000000000e601c669c800000000000002dedaac149 <|
  consChunk 288 0x8000000000000000064be74d80000000000000012064e35b8000000000000000f76befcd <|
  consChunk 288 0x80000000000000004832860c80000000000000005b3692928000000000000000b00ec5d8 <|
  consChunk 288 0x80000000000000000351619180000000000000013907a7f780000000000000000e9838a8 <|
  consChunk 288 0x800000000000000055135f73800000000000000021f3068c80000000000000017ab088e0 <|
  consChunk 288 0x8000000000000000011c06c880000000000000003846681e800000000000000068816ec6 <|
  0x80000000000054647fe2739b8000000000000e3086797b988000000000000000097b6bb2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5720` pass. -/
theorem node5720_first : firstCheck 5720 node5720 = true := by
  cega

/-- The fields `13` to `24` of the node `5720` pass. -/
theorem node5720_second : fieldsCheck 13 12 5720 node5720 = true := by
  cega

/-- The stored value of the node `5721`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5721 : ℕ :=
  consChunk 288 0x800000000000000002889b5c80000000000000000805902f7fffffffffffffffe570b05c <|
  consChunk 288 0x80000000000000000174c4b37ffffffffffffffffda338327ffffffffffffffffd64ddff <|
  consChunk 288 0x7fffffffffffffffff2f817980000000000000000129d3497ffffffffffffffffec57ed8 <|
  consChunk 288 0x800000000000000000731eab7fffffffffffffffff92ae76800000000000000000ede879 <|
  consChunk 288 0x7fffffffffffffffffa6f1977fffffffffffffffffabb152800000000000000000739685 <|
  consChunk 288 0x7fffffffffffffffffe2c58e80000000000000000067687c80000000000000000000e127 <|
  consChunk 288 0x7fffffffffffffffffefb8e78000000000000000003e7a0a7fffffffffffffffffd0551d <|
  consChunk 288 0x7fffffffffffffffffd5621e7ffffffffffffffffff5ec657fffffffffffffffffbe64e8 <|
  consChunk 288 0x8000000000007493489e64c78000000000159011e792e4517ffffffffffffffffffbefde <|
  consChunk 288 0x80000000000000e0eaf922bf800000000000022c9151004e80000000000006cc687a5714 <|
  consChunk 288 0x80000000000001e8b79c518380000000000000012deae3b68000000000000045f97b6d4c <|
  consChunk 288 0x80000000000000091e2503c3800000000000000e44537f66800000000000002d7cb032dc <|
  consChunk 288 0x800000000000000006421b9780000000000000011c6c24f88000000000000000f4d3e66f <|
  consChunk 288 0x8000000000000000476ac51e800000000000000059c416478000000000000000abbaa1c4 <|
  consChunk 288 0x8000000000000000025957c980000000000000013689011580000000000000000d55fa1b <|
  consChunk 288 0x80000000000000005437104d800000000000000021a1bc74800000000000000176f55890 <|
  consChunk 288 0x80000000000000000116111e800000000000000037ac327480000000000000006785b415 <|
  0x8000000000005436f99d54c88000000000000e20c6f37f168000000000000000096c5103

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5721` pass. -/
theorem node5721_first : firstCheck 5721 node5721 = true := by
  cega

/-- The fields `13` to `24` of the node `5721` pass. -/
theorem node5721_second : fieldsCheck 13 12 5721 node5721 = true := by
  cega

/-- The stored value of the node `5722`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5722 : ℕ :=
  consChunk 288 0x800000000000000002662b18800000000000000007c4f7167fffffffffffffffe6129a36 <|
  consChunk 288 0x8000000000000000015c70567ffffffffffffffffdc156647ffffffffffffffffd85b187 <|
  consChunk 288 0x7fffffffffffffffff41a32b8000000000000000011e65d77ffffffffffffffffedab8d8 <|
  consChunk 288 0x8000000000000000006a91ba7fffffffffffffffff9ec18b800000000000000000dcc94f <|
  consChunk 288 0x7fffffffffffffffffaff3687fffffffffffffffffad248f80000000000000000068ca72 <|
  consChunk 288 0x7fffffffffffffffffe8c89880000000000000000061518e8000000000000000000421ee <|
  consChunk 288 0x7fffffffffffffffffed2d0f8000000000000000003847e37fffffffffffffffffd1114f <|
  consChunk 288 0x7fffffffffffffffffd78aa67ffffffffffffffffff33b877fffffffffffffffffc26b48 <|
  consChunk 288 0x80000000000073a77a1d7db880000000001565008b5c65b07ffffffffffffffffffe681e <|
  consChunk 288 0x80000000000000df608be4db80000000000002281770a42280000000000006bf8375751f <|
  consChunk 288 0x80000000000001e4f9680de2800000000000000136d6eb2e80000000000000456ee23e9e <|
  consChunk 288 0x80000000000000090dc69fb0800000000000000e33f98949800000000000002d22a4db4d <|
  consChunk 288 0x8000000000000000065225ae80000000000000011e2cc0c98000000000000000f53fbca9 <|
  consChunk 288 0x800000000000000048398f8d8000000000000000592594378000000000000000ac3bc967 <|
  consChunk 288 0x80000000000000000383884f8000000000000001342d429d80000000000000000e530614 <|
  consChunk 288 0x800000000000000053dc7f458000000000000000223011df800000000000000173f0eb18 <|
  consChunk 288 0x8000000000000000011037648000000000000000376a79b9800000000000000066f25e56 <|
  0x80000000000054095ffac2bb8000000000000e110b2e52a18000000000000000095d458d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5722` pass. -/
theorem node5722_first : firstCheck 5722 node5722 = true := by
  cega

/-- The fields `13` to `24` of the node `5722` pass. -/
theorem node5722_second : fieldsCheck 13 12 5722 node5722 = true := by
  cega

/-- The stored value of the node `5723`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5723 : ℕ :=
  consChunk 288 0x80000000000000000247f17d800000000000000007892e5b7fffffffffffffffe6ae2ae0 <|
  consChunk 288 0x8000000000000000014763d97ffffffffffffffffddbe9317ffffffffffffffffda2b3dc <|
  consChunk 288 0x7fffffffffffffffff5111ae8000000000000000011410647ffffffffffffffffeed0bfb <|
  consChunk 288 0x800000000000000000633cbf7fffffffffffffffffa8eca6800000000000000000ce0f71 <|
  consChunk 288 0x7fffffffffffffffffb790757fffffffffffffffffae9f6c8000000000000000005fa107 <|
  consChunk 288 0x7fffffffffffffffffedc1458000000000000000005c03ac80000000000000000006c1af <|
  consChunk 288 0x7fffffffffffffffffeb2d9f8000000000000000003309ab7fffffffffffffffffd1d633 <|
  consChunk 288 0x7fffffffffffffffffd972077ffffffffffffffffff1180d7fffffffffffffffffc5eaa2 <|
  consChunk 288 0x80000000000072bdbd923cdd8000000000153a200586b89b800000000000000000006b9f <|
  consChunk 288 0x80000000000000ddd6dc7a938000000000000223ce0af89380000000000006b28dfdcfdc <|
  consChunk 288 0x80000000000001e13988ab9380000000000000014b1d7a638000000000000044fa8320af <|
  consChunk 288 0x800000000000000903fb4c26800000000000000e2820a10a800000000000002cd7de615b <|
  consChunk 288 0x8000000000000000065f824b800000000000000122e1b07f8000000000000000f726b3a4 <|
  consChunk 288 0x800000000000000049a1586680000000000000005933afa88000000000000000af9f2f10 <|
  consChunk 288 0x800000000000000005d6aae0800000000000000131cc2bb6800000000000000010b610a0 <|
  consChunk 288 0x800000000000000053d7cdc380000000000000002300deca800000000000000171920eb2 <|
  consChunk 288 0x8000000000000000010a7928800000000000000037657bdc80000000000000006679638f <|
  0x80000000000053dba6867b6d8000000000000e014f11517a8000000000000000094e4bff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5723` pass. -/
theorem node5723_first : firstCheck 5723 node5723 = true := by
  cega

/-- The fields `13` to `24` of the node `5723` pass. -/
theorem node5723_second : fieldsCheck 13 12 5723 node5723 = true := by
  cega

/-- The stored value of the node `5724`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5724 : ℕ :=
  consChunk 288 0x80000000000000000231848880000000000000000755de457fffffffffffffffe7400066 <|
  consChunk 288 0x8000000000000000013876987ffffffffffffffffdeff0b97ffffffffffffffffdb8a8b6 <|
  consChunk 288 0x7fffffffffffffffff5b6f968000000000000000010bb72a7ffffffffffffffffef9f2e4 <|
  consChunk 288 0x8000000000000000005e2d997fffffffffffffffffaf8069800000000000000000c3d1bb <|
  consChunk 288 0x7fffffffffffffffffbc8ddc7fffffffffffffffffb03052800000000000000000598bd1 <|
  consChunk 288 0x7ffffffffffffffffff0c175800000000000000000582b6c800000000000000000083078 <|
  consChunk 288 0x7fffffffffffffffffea39bd8000000000000000002f97227fffffffffffffffffd2afa0 <|
  consChunk 288 0x7fffffffffffffffffdae07e7ffffffffffffffffff002197fffffffffffffffffc86e52 <|
  consChunk 288 0x80000000000071d5e5fc35838000000000150f728bc35c19800000000000000000019141 <|
  consChunk 288 0x80000000000000dc2f4e1d4b800000000000021f8f843eea80000000000006a55694ef7d <|
  consChunk 288 0x80000000000001dd754a404a80000000000000015768a9e9800000000000004482736c7d <|
  consChunk 288 0x8000000000000008f90b37f6800000000000000e14930bf2800000000000002c8c141f5f <|
  consChunk 288 0x8000000000000000064fa57f8000000000000001250c2a7d8000000000000000f78fae0a <|
  consChunk 288 0x80000000000000004a1616658000000000000000594c76fd8000000000000000b1d17229 <|
  consChunk 288 0x800000000000000007647fb180000000000000012f420863800000000000000012754466 <|
  consChunk 288 0x800000000000000053a6e3d780000000000000002339e8f280000000000000016f61f13d <|
  consChunk 288 0x80000000000000000104d5f880000000000000003746d0e7800000000000000065c04d8b <|
  0x80000000000053adcbf03f658000000000000df19218f42c8000000000000000093f6490

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5724` pass. -/
theorem node5724_first : firstCheck 5724 node5724 = true := by
  cega

/-- The fields `13` to `24` of the node `5724` pass. -/
theorem node5724_second : fieldsCheck 13 12 5724 node5724 = true := by
  cega

/-- The stored value of the node `5725`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5725 : ℕ :=
  consChunk 288 0x80000000000000000224c3fe8000000000000000072cf13b7fffffffffffffffe7c659fe <|
  consChunk 288 0x8000000000000000013125047ffffffffffffffffdfbdb727ffffffffffffffffdc5de37 <|
  consChunk 288 0x7fffffffffffffffff5f80a580000000000000000105d1be7fffffffffffffffff001be5 <|
  consChunk 288 0x8000000000000000005bf0de7fffffffffffffffffb19b60800000000000000000bf2815 <|
  consChunk 288 0x7fffffffffffffffffbe46fa7fffffffffffffffffb1decc800000000000000000574c4b <|
  consChunk 288 0x7ffffffffffffffffff14cb480000000000000000056230480000000000000000008236f <|
  consChunk 288 0x7fffffffffffffffffea939a8000000000000000002e613b7fffffffffffffffffd3a3b9 <|
  consChunk 288 0x7fffffffffffffffffdbb8bc7ffffffffffffffffff03c857fffffffffffffffffc9b949 <|
  consChunk 288 0x80000000000070efbedbc5c2800000000014e4fc9fa85b2780000000000000000001a216 <|
  consChunk 288 0x80000000000000da5c3c9265800000000000021b42de956b8000000000000697cfc6ad34 <|
  consChunk 288 0x80000000000001d9acb2389080000000000000014fc07d378000000000000043f5ee4142 <|
  consChunk 288 0x8000000000000008e7611118800000000000000df1dcc994800000000000002c33c7c5cf <|
  consChunk 288 0x8000000000000000061fa1c4800000000000000120fb426d8000000000000000f4825cd3 <|
  consChunk 288 0x800000000000000048c3f786800000000000000058da8f698000000000000000affbb435 <|
  consChunk 288 0x800000000000000006e1c23880000000000000012c8cea6180000000000000001204b903 <|
  consChunk 288 0x800000000000000052db9e3380000000000000002277bafd80000000000000016ce900c7 <|
  consChunk 288 0x800000000000000000ff4d64800000000000000036c48fea800000000000000064ac0cf0 <|
  0x800000000000537fddee80248000000000000de1d897da96800000000000000009308c42

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5725` pass. -/
theorem node5725_first : firstCheck 5725 node5725 = true := by
  cega

/-- The fields `13` to `24` of the node `5725` pass. -/
theorem node5725_second : fieldsCheck 13 12 5725 node5725 = true := by
  cega

/-- The stored value of the node `5726`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5726 : ℕ :=
  consChunk 288 0x800000000000000002217a948000000000000000070e324a7fffffffffffffffe841729b <|
  consChunk 288 0x8000000000000000013145737ffffffffffffffffdffd5927ffffffffffffffffdca82c5 <|
  consChunk 288 0x7fffffffffffffffff5d68348000000000000000010253577ffffffffffffffffeffabb5 <|
  consChunk 288 0x8000000000000000005c76227fffffffffffffffffaf5680800000000000000000bff42b <|
  consChunk 288 0x7fffffffffffffffffbccde67fffffffffffffffffb3aa1880000000000000000058cda1 <|
  consChunk 288 0x7fffffffffffffffffef70c680000000000000000055e07180000000000000000006a394 <|
  consChunk 288 0x7fffffffffffffffffec33668000000000000000002f5bcd7fffffffffffffffffd4b1be <|
  consChunk 288 0x7fffffffffffffffffdbfdba7ffffffffffffffffff1bfb17fffffffffffffffffc9d21e <|
  consChunk 288 0x800000000000700b265ca374800000000014bac41190a2ee80000000000000000000a430 <|
  consChunk 288 0x80000000000000d86e348bca8000000000000216ed15f448800000000000068a22026ed6 <|
  consChunk 288 0x80000000000001d5e36298e1800000000000000139460e1280000000000000435a15adcd <|
  consChunk 288 0x8000000000000008cfe6281d800000000000000dc3c58feb800000000000002bd1041724 <|
  consChunk 288 0x800000000000000005e689c5800000000000000117e708518000000000000000eeb17c7a <|
  consChunk 288 0x80000000000000004641e2cd800000000000000057cd97078000000000000000aacec505 <|
  consChunk 288 0x800000000000000004b7d162800000000000000129cee64e80000000000000000f9f0cf9 <|
  consChunk 288 0x80000000000000005179270c80000000000000002121184980000000000000016a0d1622 <|
  consChunk 288 0x800000000000000000f9defa800000000000000035e00b3180000000000000006376b50a <|
  0x800000000000535219811fc28000000000000dd23636ff4780000000000000000921b5fa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5726` pass. -/
theorem node5726_first : firstCheck 5726 node5726 = true := by
  cega

/-- The fields `13` to `24` of the node `5726` pass. -/
theorem node5726_second : fieldsCheck 13 12 5726 node5726 = true := by
  cega

/-- The stored value of the node `5727`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5727 : ℕ :=
  consChunk 288 0x800000000000000002257488800000000000000006f7636b7fffffffffffffffe8b36b93 <|
  consChunk 288 0x8000000000000000013719f97ffffffffffffffffdfdb63f7ffffffffffffffffdc89108 <|
  consChunk 288 0x7fffffffffffffffff569a2e80000000000000000100b0507ffffffffffffffffefa2dad <|
  consChunk 288 0x8000000000000000005f16c87fffffffffffffffffa9ba7c800000000000000000c4ee74 <|
  consChunk 288 0x7fffffffffffffffffb8e3b47fffffffffffffffffb589868000000000000000005d2dba <|
  consChunk 288 0x7fffffffffffffffffebbfc480000000000000000056f9bd800000000000000000040a02 <|
  consChunk 288 0x7fffffffffffffffffeeca948000000000000000003202d67fffffffffffffffffd5d25b <|
  consChunk 288 0x7fffffffffffffffffdbd1647ffffffffffffffffff43cc27fffffffffffffffffc9003c <|
  consChunk 288 0x8000000000006f280563263a80000000001490cea1f30c497ffffffffffffffffffed80c <|
  consChunk 288 0x80000000000000d689d8f0578000000000000212a732038c800000000000067c9679a1cd <|
  consChunk 288 0x80000000000001d21f6bca4e800000000000000125b602a98000000000000042c3c66c68 <|
  consChunk 288 0x8000000000000008b8d6f0c6800000000000000d96d161e7800000000000002b70623aac <|
  consChunk 288 0x800000000000000005c29a0e80000000000000010f0bb9b78000000000000000e8fc3e5d <|
  consChunk 288 0x8000000000000000441bbdd0800000000000000056a0f6f98000000000000000a5dac453 <|
  consChunk 288 0x800000000000000002ae29b980000000000000012733598b80000000000000000d18843e <|
  consChunk 288 0x80000000000000004ff6e3d780000000000000002014f1428000000000000001671c1d9a <|
  consChunk 288 0x800000000000000000f48a4c800000000000000034e7fbe38000000000000000627d5708 <|
  0x8000000000005324c3e5831c8000000000000dc2c128db7c80000000000000000912d341

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5727` pass. -/
theorem node5727_first : firstCheck 5727 node5727 = true := by
  cega

/-- The fields `13` to `24` of the node `5727` pass. -/
theorem node5727_second : fieldsCheck 13 12 5727 node5727 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
