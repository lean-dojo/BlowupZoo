/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0496
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4064` to `4071` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4064` to `4071`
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

* `node4064` to `node4071`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4064_first`, `_second` to `node4071_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4064`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4064 : ℕ :=
  consChunk 288 0x7fffffffffffff38459959f97fffffffffffff2923a947e480000000000000d08b80d3c6 <|
  consChunk 288 0x7fffffffffffff83873448ed800000000000008ed914135780000000000000a67e54703b <|
  consChunk 288 0x80000000000000567221f4e57fffffffffffffdd68a6534b80000000000000651348e17a <|
  consChunk 288 0x7fffffffffffffe13a33574880000000000000340aecafa47fffffffffffffba48afbc87 <|
  consChunk 288 0x8000000000000023586b92bc800000000000000b8c17e7717fffffffffffffd750d60e05 <|
  consChunk 288 0x8000000000000011bd4236e57fffffffffffffe50bd490ea8000000000000003d031abaa <|
  consChunk 288 0x7fffffffffffffffc87633467fffffffffffffea166d379d800000000000000e3645c878 <|
  consChunk 288 0x800000000000000ef9a444b27fffffffffffffff0ace1535800000000000001424a70185 <|
  consChunk 288 0x80000000f74fbf0dd56564fb80000000e8e8a7819af236018000000000000000589d0481 <|
  consChunk 288 0x800000006d7a94f70ae164f080000000949688d825d0ec7a80000000d5a26cc7eb60c7be <|
  consChunk 288 0x800000000671dbd013ca5c6f8000000036f7e83f6c8e718f8000000053390b23327ef030 <|
  consChunk 288 0x800000000eb37f04b53956b1800000001a4af7bd2b87092e80000000284ce10a2b62a912 <|
  consChunk 288 0x8000000000b651f1fb0956d180000000090a754dbc79f79b8000000005288fe8d006ca0f <|
  consChunk 288 0x8000000003f43056ad1a152980000000001a9dbd230351388000000006d79f76e705806a <|
  consChunk 288 0x8000000002b12d6b16135874800000000114783c1475607a8000000001c98e7650c25e95 <|
  consChunk 288 0x80000000000afa984328c30980000000023f0117425b9bce8000000000070754361095e3 <|
  consChunk 288 0x800000000000000002fc56108000000000087bef87d2a149800000000140b4128c2173ae <|
  0x8000000000021179aa59478a80000000000211396be6d4f180000000000000000076555f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4064` pass. -/
theorem node4064_first : firstCheck 4064 node4064 = true := by
  cega

/-- The fields `13` to `24` of the node `4064` pass. -/
theorem node4064_second : fieldsCheck 13 12 4064 node4064 = true := by
  cega

/-- The stored value of the node `4065`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4065 : ℕ :=
  consChunk 288 0x7fffffffffffff30af3245307fffffffffffff20f26911aa80000000000000d8830282d6 <|
  consChunk 288 0x7fffffffffffff7ee3b690a380000000000000943656178c80000000000000acc9153630 <|
  consChunk 288 0x8000000000000059997555b67fffffffffffffdc230fb2008000000000000068ce6fedfb <|
  consChunk 288 0x7fffffffffffffe025f37a5b8000000000000035e4515e2f7fffffffffffffb7c66d7426 <|
  consChunk 288 0x8000000000000024932edfcc800000000000000c05e561e87fffffffffffffd5e59889ec <|
  consChunk 288 0x80000000000000124e39a9cf7fffffffffffffe4137417608000000000000003e1edb237 <|
  consChunk 288 0x7fffffffffffffffd76583f87fffffffffffffe959634e6f800000000000000ec5fc7f48 <|
  consChunk 288 0x800000000000000f831a41ad7fffffffffffffff11b6709c8000000000000014db5f93b3 <|
  consChunk 288 0x8000000100dc2cd43c3d6beb80000000f1ee5d499d59ae2c80000000000000004fd74481 <|
  consChunk 288 0x800000007198df1e43f541ff800000009a3cfb18d7047c8d80000000ddd4c3e844c61e91 <|
  consChunk 288 0x8000000006adc47a11dc01e18000000038fa361eac6638aa80000000565033c797d7bb99 <|
  consChunk 288 0x800000000f34f5efc370142a800000001b370a6f7ed6ee908000000029beb5663c67b562 <|
  consChunk 288 0x8000000000be7358406629c480000000095802fcaa62de0d800000000555157bd037df76 <|
  consChunk 288 0x8000000004180edad9821aa780000000001b3c00025260508000000007124a33ff001bd0 <|
  consChunk 288 0x8000000002c7c63ec2df21cc80000000011fe519337318ed8000000001d76bb6eafeb315 <|
  consChunk 288 0x80000000000bb953a6736d61800000000253537cd67c42348000000000079e75feef82f4 <|
  consChunk 288 0x8000000000000000031a57e18000000000092ba21cc449d780000000014c7697149da997 <|
  0x8000000000021c7477877c858000000000021c331370702280000000000000000078e9f5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4065` pass. -/
theorem node4065_first : firstCheck 4065 node4065 = true := by
  cega

/-- The fields `13` to `24` of the node `4065` pass. -/
theorem node4065_second : fieldsCheck 13 12 4065 node4065 = true := by
  cega

/-- The stored value of the node `4066`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4066 : ℕ :=
  consChunk 288 0x7fffffffffffff2901d628037fffffffffffff18a7aa770f80000000000000e093a9ba56 <|
  consChunk 288 0x7fffffffffffff7a344990188000000000000099a25d0fa980000000000000b32619aea4 <|
  consChunk 288 0x800000000000005cc74ecf9d7fffffffffffffdada9b6c2d800000000000006c9259af82 <|
  consChunk 288 0x7fffffffffffffdf107c84608000000000000037c060ca207fffffffffffffb53fcad5d6 <|
  consChunk 288 0x8000000000000025cf1b6276800000000000000c81f656e27fffffffffffffd478f17b47 <|
  consChunk 288 0x8000000000000012de7db5067fffffffffffffe3195a641f8000000000000003f22b7ca0 <|
  consChunk 288 0x7fffffffffffffffe7ff64e97fffffffffffffe89c384e72800000000000000f57e2689b <|
  consChunk 288 0x80000000000000100d7770567fffffffffffffff1a2159d08000000000000015931b0112 <|
  consChunk 288 0x800000010a8a1f8de6f3686280000000fb146523df0b7227800000000000000045e0d630 <|
  consChunk 288 0x8000000075c3435d8f9890a4800000009ff55f8b71efd32d80000000e622c02a971a9e5e <|
  consChunk 288 0x8000000006ea2e90af0139c7800000003b0124effa85603880000000596f90658aeff716 <|
  consChunk 288 0x800000000fb6eaffe91d8456800000001c24674377e7b323800000002b33405de3cfb83f <|
  consChunk 288 0x8000000000c6c99541e5707c8000000009a5af8151228d4f800000000581b2cd1fdf6bbb <|
  consChunk 288 0x80000000043c28df0b9173e180000000001bd792df38894b80000000074d0c622a5842ee <|
  consChunk 288 0x8000000002de5d1547303aa580000000012b8af6f722ea098000000001e52f9d93cf3225 <|
  consChunk 288 0x80000000000c820b2418df81800000000267c5fcaab390648000000000084057ee8587b8 <|
  consChunk 288 0x80000000000000000338d0ab800000000009e48bd3f5b3b7800000000158542c0849b64f <|
  0x800000000002277185d71557800000000002272efea969a18000000000000000007b7fc9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4066` pass. -/
theorem node4066_first : firstCheck 4066 node4066 = true := by
  cega

/-- The fields `13` to `24` of the node `4066` pass. -/
theorem node4066_second : fieldsCheck 13 12 4066 node4066 = true := by
  cega

/-- The stored value of the node `4067`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4067 : ℕ :=
  consChunk 288 0x7fffffffffffff213e840f577fffffffffffff104475e48180000000000000e8bc7ac8ad <|
  consChunk 288 0x7fffffffffffff7579a8caa2800000000000009f1c5e72c680000000000000b99482800a <|
  consChunk 288 0x800000000000005ffb184fb67fffffffffffffd98f82c80b80000000000000705e6332a3 <|
  consChunk 288 0x7fffffffffffffddfa0f374680000000000000399eb397417fffffffffffffb2b54a4fd2 <|
  consChunk 288 0x80000000000000270be5977c800000000000000d004626997fffffffffffffd30b380edc <|
  consChunk 288 0x80000000000000136ddbe5117fffffffffffffe21db79856800000000000000400d1cff1 <|
  consChunk 288 0x7ffffffffffffffffa54cb917fffffffffffffe7df1f7dff800000000000000febeb77e0 <|
  consChunk 288 0x800000000000001098a1a2507fffffffffffffff241fad2780000000000000164bb3bba1 <|
  consChunk 288 0x800000011458af78c8f70f69800000010459ed5340d9a3ef80000000000000003aad7413 <|
  consChunk 288 0x8000000079f93ca0811342fb80000000a5bf12277340263380000000ee8b8a62981969ea <|
  consChunk 288 0x8000000007271026b5488711800000003d0c631b2e25a6f1800000005c96b161df87f0a9 <|
  consChunk 288 0x80000000103941e9cf7bcfc5800000001d12dedc93ac47b9800000002caa3fc25a8b3676 <|
  consChunk 288 0x8000000000cf554796cbc8f28000000009f36818d5802a928000000005ae5d538be62a6e <|
  consChunk 288 0x80000000046077dcf182ff5e80000000001c70791c861b8e800000000787d7eb37b7fafb <|
  consChunk 288 0x8000000002f4ebe95159f75f80000000013769bb1013f2198000000001f2d598ea684857 <|
  consChunk 288 0x80000000000d54debfcedf4f80000000027c54b7cf9fe99b800000000008ed64004cf6d5 <|
  consChunk 288 0x80000000000000000357bea680000000000aa6a7de1cde708000000001644ad48f761a02 <|
  0x800000000002326fe9dacb63800000000002322c4228668f8000000000000000007e16d8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4067` pass. -/
theorem node4067_first : firstCheck 4067 node4067 = true := by
  cega

/-- The fields `13` to `24` of the node `4067` pass. -/
theorem node4067_second : fieldsCheck 13 12 4067 node4067 = true := by
  cega

/-- The stored value of the node `4068`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4068 : ℕ :=
  consChunk 288 0x7fffffffffffff19662ee7427fffffffffffff07c9c7066580000000000000f0fc86543c <|
  consChunk 288 0x7fffffffffffff70b48767be80000000000000a4a398efed80000000000000c0137ab2e8 <|
  consChunk 288 0x8000000000000063344248d17fffffffffffffd841fc8b38800000000000007431f0a7ed <|
  consChunk 288 0x7fffffffffffffdce2e96eef800000000000003b7ee700117fffffffffffffb02768a127 <|
  consChunk 288 0x80000000000000284945a3fa800000000000000d80d0980d7fffffffffffffd19cbf66fb <|
  consChunk 288 0x8000000000000013fc2471e27fffffffffffffe120b9607580000000000000040dc8b296 <|
  consChunk 288 0x80000000000000000e7572097fffffffffffffe722493e698000000000000010820c1978 <|
  consChunk 288 0x800000000000001124802f2e7fffffffffffffff2fc0db1a80000000000000170506586c <|
  consChunk 288 0x800000011e46cea7d6cd78e7800000010dbe0148a011222080000000000000002e321184 <|
  consChunk 288 0x800000007e3a315f239cadc680000000ab99551c0447817d80000000f70e28bb80db9038 <|
  consChunk 288 0x8000000007645dd11b2038a6800000003f1b92d0944a3fbb800000005fc5164209c47f7c <|
  consChunk 288 0x8000000010bbd9e6eebe98a8800000001e023a9d65d0f538800000002e236772c16e6225 <|
  consChunk 288 0x8000000000d816fb126a4d3f800000000a4116d316d8b5ff8000000005db08d03c5db969 <|
  consChunk 288 0x800000000484f430f8ca02a680000000001d0678caf2ed578000000007c29c46c4494048 <|
  consChunk 288 0x80000000030b6b7159870e2b800000000143812f30694d278000000002005800431c371e <|
  consChunk 288 0x80000000000e31b85c4e5468800000000290fb10ea42b5e8800000000009a5d8777baeb2 <|
  consChunk 288 0x80000000000000000377200980000000000b71cb21a0e4a6800000000170582dddfda195 <|
  0x8000000000023d6d766652e58000000000023d28b0c4676480000000000000000080af1d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4068` pass. -/
theorem node4068_first : firstCheck 4068 node4068 = true := by
  cega

/-- The fields `13` to `24` of the node `4068` pass. -/
theorem node4068_second : fieldsCheck 13 12 4068 node4068 = true := by
  cega

/-- The stored value of the node `4069`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4069 : ℕ :=
  consChunk 288 0x7fffffffffffff1179bac2047ffffffffffffeff388a030980000000000000f952ebf801 <|
  consChunk 288 0x7fffffffffffff6be58e0f0680000000000000aa3756b14480000000000000c6a23a2277 <|
  consChunk 288 0x800000000000006672457eaf7fffffffffffffd6f23c4e2f80000000000000780c6f4af7 <|
  consChunk 288 0x7fffffffffffffdbcb454cfe800000000000003d609e21327fffffffffffffad969b40b3 <|
  consChunk 288 0x800000000000002986f84e5b800000000000000e0391c4617fffffffffffffd02dd57adc <|
  consChunk 288 0x8000000000000014892b03b27fffffffffffffe0228a6c88800000000000000418f9e3d3 <|
  consChunk 288 0x8000000000000000246f68117fffffffffffffe665e2584280000000000000111a3926e8 <|
  consChunk 288 0x8000000000000011b0fc2d217fffffffffffffff3d12770d8000000000000017bef1f4d5 <|
  consChunk 288 0x8000000128534ea2783bfefb80000001173f8ec0635be447800000000000000020653953 <|
  consChunk 288 0x80000000828576c4335a853a80000000b18354b882f1a27780000000ffa983e3eb1dbc32 <|
  consChunk 288 0x8000000007a20ae39ba7dcad80000000412e4bf8b3e45cef8000000062fa304eec0e6e46 <|
  consChunk 288 0x80000000113e8e71494bb341800000001ef23dd56d63c510800000002f9e62f5063cdd78 <|
  consChunk 288 0x8000000000e10f2552e2726e800000000a8ea318a283ecd9800000000607a797927e25ec <|
  consChunk 288 0x8000000004a99542c6dff9e180000000001d992378911fb08000000007fd46e0c78af477 <|
  consChunk 288 0x800000000321d3545c4e5c8e80000000014fd0fe138bff2f80000000020db043dba072cd <|
  consChunk 288 0x80000000000f1853eadcbc648000000002a5b3c57f2d327d80000000000a69cd6a15e6a3 <|
  consChunk 288 0x80000000000000000396f30980000000000c45aa7f7feab780000000017c7979edeea0ab <|
  0x80000000000248672f4ac62f80000000000248214e515341800000000000000000834895

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4069` pass. -/
theorem node4069_first : firstCheck 4069 node4069 = true := by
  cega

/-- The fields `13` to `24` of the node `4069` pass. -/
theorem node4069_second : fieldsCheck 13 12 4069 node4069 = true := by
  cega

/-- The stored value of the node `4070`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4070 : ℕ :=
  consChunk 288 0x7fffffffffffff0979fda87b7ffffffffffffef6919c680a8000000000000101bed94f96 <|
  consChunk 288 0x7fffffffffffff670d5b3a8580000000000000afd6ece83780000000000000cd4004e150 <|
  consChunk 288 0x8000000000000069b4a2ee7b7fffffffffffffd5a0728acc800000000000007bed55317b <|
  consChunk 288 0x7fffffffffffffdab3592bdc800000000000003f438202997fffffffffffffab03505f89 <|
  consChunk 288 0x800000000000002ac4bf0c15800000000000000e8885e2817fffffffffffffcebec303e0 <|
  consChunk 288 0x800000000000001514c6dd387fffffffffffffdf235284fa800000000000000422510c28 <|
  consChunk 288 0x80000000000000003c4edb967fffffffffffffe5aa13ebbc8000000000000011b467b237 <|
  consChunk 288 0x80000000000000123e0055c37fffffffffffffff4c2003e980000000000000187958224d <|
  consChunk 288 0x80000001327cedc80219a9438000000120dd71f840f2ec1e8000000000000000113f398c <|
  consChunk 288 0x8000000086da57f7ee1a6b5e80000000b77c308dba9d2c9080000001085c73421471fd26 <|
  consChunk 288 0x8000000007e009fbc63061f580000000434420a450457bbf80000000663568a5a5097377 <|
  consChunk 288 0x8000000011c138f349392c90800000001fe2a874eabe047b80000000311ad91e0fc69093 <|
  consChunk 288 0x8000000000ea3e26ff2237ed800000000adbf2e046313dfc8000000006342b381f669b72 <|
  consChunk 288 0x8000000004ce51eb2c4cf8d280000000001e27ed40ac06f4800000000837c407cc06a5d1 <|
  consChunk 288 0x8000000003381aa3ee98c39680000000015c58b6a0c07a8080000000021ad759fe7e1caa <|
  consChunk 288 0x80000000001008513d64c1718000000002ba792f92c44b5e80000000000b3942e1912bb4 <|
  consChunk 288 0x800000000000000003b735dc80000000000d21e70233a94a800000000188abbedcf69a31 <|
  0x8000000000025359ef4140d98000000000025312f58ac1a680000000000000000085e33c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4070` pass. -/
theorem node4070_first : firstCheck 4070 node4070 = true := by
  cega

/-- The fields `13` to `24` of the node `4070` pass. -/
theorem node4070_second : fieldsCheck 13 12 4070 node4070 = true := by
  cega

/-- The stored value of the node `4071`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4071 : ℕ :=
  consChunk 288 0x7fffffffffffff0167c3e7457ffffffffffffeedd5d1b9d3800000000000010a3f858689 <|
  consChunk 288 0x7fffffffffffff622c8602f080000000000000b581b8a39b80000000000000d3ec27983e <|
  consChunk 288 0x800000000000006cfae1ca927fffffffffffffd44ccd68c4800000000000007fd41efbae <|
  consChunk 288 0x7fffffffffffffd99b5860c88000000000000041274053ba7fffffffffffffa86df09220 <|
  consChunk 288 0x800000000000002c025f1bd7800000000000000f0fa8fc807fffffffffffffcd4fcc8339 <|
  consChunk 288 0x80000000000000159ed25ff57fffffffffffffde23373b38800000000000000429bb9bab <|
  consChunk 288 0x8000000000000000561e24547fffffffffffffe4ef040b3b8000000000000012508cb1cf <|
  consChunk 288 0x8000000000000012cb789b427fffffffffffffff5cf3095c8000000000000019341c5a88 <|
  consChunk 288 0x800000013cc26a1863c62b00800000012a9686d43fc89dcd800000000000000000ba133e <|
  consChunk 288 0x800000008b382044ea3fe65d80000000bd830829e60f32c4800000011125ce076a0b228d <|
  consChunk 288 0x80000000081e4dc1e42949e780000000455ca3337493551b80000000697628a3654d5e4a <|
  consChunk 288 0x800000001243b31ea96c43ef8000000020d33acbbc11d4f38000000032987123354c85c5 <|
  consChunk 288 0x8000000000f3a451aeee9bb2800000000b28ec5c7fc908b68000000006608561c6723110 <|
  consChunk 288 0x8000000004f321052f976c6780000000001eb24dd4acf8dd800000000872003798bf9074 <|
  consChunk 288 0x80000000034e3884c25c8a2480000000016917d4d2eb334f800000000227c654ad50520c <|
  consChunk 288 0x800000000011014bbaf7b82f8000000002cf45a37379376180000000000c1434ac7b7963 <|
  consChunk 288 0x800000000000000003d7e6b880000000000e061d4eb5bfd7800000000194ebf51e91d9cd <|
  0x8000000000025e42f97e58cf8000000000025dfae9a7a645800000000000000000887f0e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4071` pass. -/
theorem node4071_first : firstCheck 4071 node4071 = true := by
  cega

/-- The fields `13` to `24` of the node `4071` pass. -/
theorem node4071_second : fieldsCheck 13 12 4071 node4071 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
