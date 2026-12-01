/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0092
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `832` to `839` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `832` to `839`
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

* `node0832` to `node0839`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0832_first`, `_second` to `node0839_first`, `_second`: the two tests of a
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

/-- The stored value of the node `832`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0832 : ℕ :=
  consChunk 288 0x80000000000016b43663283a8000000000005ec61baa3a607fffffffffff9f47a0881c41 <|
  consChunk 288 0x800000000000135cbd399eaa7fffffffffffed75a6e201bd7fffffffffffe56bb8ca4dc4 <|
  consChunk 288 0x7ffffffffffff4c8e3aa98dd800000000000094df3093aee7ffffffffffff92f193d9e19 <|
  consChunk 288 0x80000000000002c00c5867e87ffffffffffffd1bb7e06ac28000000000000806c3fccc4b <|
  consChunk 288 0x7ffffffffffffee7e49ed3017ffffffffffffd66a704f80c80000000000007d245930a8d <|
  consChunk 288 0x7fffffffffffff08c0ac0106800000000000049e717fed7b800000000000017f4d93ce3e <|
  consChunk 288 0x7ffffffffffffef906bb5a9980000000000003c02e2245317fffffffffffff8df5c6d7b6 <|
  consChunk 288 0x7ffffffffffffd92f67291377ffffffffffffd9bafcca4f17ffffffffffffe70b92f0f65 <|
  consChunk 288 0x800000000322572c0f6997b280000000053d6ab5516a4e577ffffffffffffde057a83374 <|
  consChunk 288 0x8000000000bb68c3dec5763680000000001e5bd5f432654c80000000008438110e2bfc28 <|
  consChunk 288 0x800000000024e9e2b31705eb80000000007a2ab51339c7158000000000ec346b29913941 <|
  consChunk 288 0x80000000002e250476e62999800000000011951b6620979680000000001d19e709453d9a <|
  consChunk 288 0x800000000001668e6959837e80000000003fdce45e9c192380000000000821e358391262 <|
  consChunk 288 0x8000000000113a1dcb15014980000000000f61202d6d936e80000000001138becd33b260 <|
  consChunk 288 0x80000000001aaa2b27e6a50780000000000e5e4e9ae17483800000000004cef4e49d03c2 <|
  consChunk 288 0x80000000000ec512c0903bd680000000000d476f3dfedca180000000000a0bb27209df65 <|
  consChunk 288 0x8000000000000a76a088616980000000001cfcbce4e61fff8000000000049e355abc1210 <|
  0x800000000000fc9bce8c9c1f800000000001de4396294d5e8000000000000002a236e5c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `832` pass. -/
theorem node0832_first : firstCheck 832 node0832 = true := by
  cega

/-- The fields `13` to `24` of the node `832` pass. -/
theorem node0832_second : fieldsCheck 13 12 832 node0832 = true := by
  cega

/-- The stored value of the node `833`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0833 : ℕ :=
  consChunk 288 0x800000000000177ac6e9c77b8000000000006086dac522977fffffffffff9c38c1d066c9 <|
  consChunk 288 0x80000000000014111c1f5c177fffffffffffed3075b8cb087fffffffffffe4c2fbe645fa <|
  consChunk 288 0x7ffffffffffff45c069aa22b8000000000000974dfca20007ffffffffffff9373c8d45d0 <|
  consChunk 288 0x80000000000002e387a268da7ffffffffffffd19d91c0e5a8000000000000829e0d59386 <|
  consChunk 288 0x7ffffffffffffefa3781f2a37ffffffffffffd549d49eb408000000000000818038ca62c <|
  consChunk 288 0x7ffffffffffffee6885ebe4a80000000000004b689da47578000000000000198568cc7e2 <|
  consChunk 288 0x7ffffffffffffedc5cb52a4380000000000003d9fc0b439a7fffffffffffff8a022c49a5 <|
  consChunk 288 0x7ffffffffffffd7400d7ab6c7ffffffffffffd9835ba4d3c7ffffffffffffe76b720c11e <|
  consChunk 288 0x80000000032613a9eeb5b5f780000000053d516e6d7a21c17ffffffffffffdc45979bde3 <|
  consChunk 288 0x8000000000b707da95eca92880000000001cf7e209ec3236800000000087c68ca48528ff <|
  consChunk 288 0x80000000002595dcc7d1b74680000000007d9371dbdd8f008000000000ec112cde3c4160 <|
  consChunk 288 0x80000000002d6a9a5528720a800000000010478eab15fc9180000000001fb8141cf539e0 <|
  consChunk 288 0x80000000000157d3e28494e880000000003fe2f0b37e982380000000000771d5f2d4f065 <|
  consChunk 288 0x80000000001130eb25c0a6dd80000000000f7d07ecc6606b80000000001246ddc6374837 <|
  consChunk 288 0x800000000019c019caa7e2e580000000000e49e2132e8110800000000004b0e8211aaae6 <|
  consChunk 288 0x80000000000dbc6df883f72980000000000e1e6b6def295b80000000000a63de3125dea3 <|
  consChunk 288 0x8000000000000ab78c7b2a7a80000000001d0349dc8c84f280000000000550f22f9f2d9b <|
  0x800000000000fadbdb0d6571800000000001e1b60eb4414c8000000000000002a83b2927

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `833` pass. -/
theorem node0833_first : firstCheck 833 node0833 = true := by
  cega

/-- The fields `13` to `24` of the node `833` pass. -/
theorem node0833_second : fieldsCheck 13 12 833 node0833 = true := by
  cega

/-- The stored value of the node `834`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0834 : ℕ :=
  consChunk 288 0x8000000000001848234eddaa8000000000006250e85caf0a7fffffffffff9914a12909f1 <|
  consChunk 288 0x80000000000014c9d90e52ee7fffffffffffece828b7736f7fffffffffffe41822173fb2 <|
  consChunk 288 0x7ffffffffffff3e9c52253fa800000000000099c2b17f08e7ffffffffffff940f720fbe2 <|
  consChunk 288 0x800000000000030a14f022467ffffffffffffd1696a4bad5800000000000084ad26ecdc2 <|
  consChunk 288 0x7fffffffffffff0ed502d2977ffffffffffffd41a4a71a23800000000000085e861a1f2d <|
  consChunk 288 0x7ffffffffffffec0fb7fb9f580000000000004d03c7ea50b80000000000001b1a1b1c6de <|
  consChunk 288 0x7ffffffffffffebdf83a995b80000000000003f230ec6e607fffffffffffff8559567821 <|
  consChunk 288 0x7ffffffffffffd533ec4e9f27ffffffffffffd96f28bdea57ffffffffffffe7cb89631ad <|
  consChunk 288 0x80000000032995ea0b8f922580000000053cea7e7269b6347ffffffffffffda86df46106 <|
  consChunk 288 0x8000000000b295a5d62b4cb980000000001babec7f74d19d80000000008b5632823ad52a <|
  consChunk 288 0x8000000000263f6f9796561e800000000080e4e31df5d2de8000000000ebb671638789c0 <|
  consChunk 288 0x80000000002c936bb5c6548d80000000000f1d86bda6926e8000000000227a1540fa55d1 <|
  consChunk 288 0x8000000000014994ff5b362780000000003fbd916f3c5493800000000006d87636b385ae <|
  consChunk 288 0x800000000011221f2e4b1f0180000000000f8d1e98e4490780000000001368cf827b6927 <|
  consChunk 288 0x800000000018c00961e9bba880000000000e346879782270800000000004b4ec92cd71ca <|
  consChunk 288 0x80000000000cb5990db3227880000000000ee9811fc5067b80000000000ac14af9e9ad08 <|
  consChunk 288 0x8000000000000afa18dd3fdf80000000001cf48ca721422580000000000611127c3fbc9b <|
  0x800000000000f92c78419a0b800000000001e509c0bf2baa8000000000000002ae1a5a02

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `834` pass. -/
theorem node0834_first : firstCheck 834 node0834 = true := by
  cega

/-- The fields `13` to `24` of the node `834` pass. -/
theorem node0834_second : fieldsCheck 13 12 834 node0834 = true := by
  cega

/-- The stored value of the node `835`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0835 : ℕ :=
  consChunk 288 0x800000000000191c7f058ff88000000000006424d96f1fa87fffffffffff95da9ed3ed74 <|
  consChunk 288 0x8000000000001586f420dfc77fffffffffffec9c7c33b4327fffffffffffe36b1bf78025 <|
  consChunk 288 0x7ffffffffffff371fa5e7d7580000000000009c3df9beb247ffffffffffff94c3041de71 <|
  consChunk 288 0x8000000000000333d1c528c37ffffffffffffd11b644bc50800000000000086976ebbd0e <|
  consChunk 288 0x7fffffffffffff25b953b92f7ffffffffffffd2db0d995be80000000000008a5a067136d <|
  consChunk 288 0x7ffffffffffffe980703974a80000000000004ebaf47977b80000000000001cb1176b5c3 <|
  consChunk 288 0x7ffffffffffffe9de188fcaf80000000000004088fa145627fffffffffffff7ff0667b6b <|
  consChunk 288 0x7ffffffffffffd30c3ac6ca57ffffffffffffd9810078f797ffffffffffffe828c768714 <|
  consChunk 288 0x80000000032cdc7984eb7a9b80000000053c327e92cb86be7ffffffffffffd8cc3d352ee <|
  consChunk 288 0x8000000000ae1423dc1c89e880000000001a783885c76fd080000000008ee5802690814a <|
  consChunk 288 0x800000000026e67b76eb54ca8000000000841c5bc3b00b328000000000eb239a07f79729 <|
  consChunk 288 0x80000000002ba0f900a1bf0080000000000e18fe1f2daa038000000000255da48d4fb1eb <|
  consChunk 288 0x8000000000013be1339b900e80000000003f6c6c80d945cf800000000006561e2827ed91 <|
  consChunk 288 0x8000000000110e77dcd6daf380000000000f910dba1968418000000000149c97ed09f43c <|
  consChunk 288 0x800000000017ace3b7fa575480000000000e1de69bd32b16800000000004dac9f28798d1 <|
  consChunk 288 0x80000000000bb2f2a96a76c380000000000fa6e694e6219980000000000b22e0deb28c87 <|
  consChunk 288 0x8000000000000b3e56aeabeb80000000001ccfd424baf7a6800000000006dc5b4848a7d0 <|
  0x800000000000f78db2f89cac800000000001e83d090421358000000000000002b3d299ce

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `835` pass. -/
theorem node0835_first : firstCheck 835 node0835 = true := by
  cega

/-- The fields `13` to `24` of the node `835` pass. -/
theorem node0835_second : fieldsCheck 13 12 835 node0835 = true := by
  cega

/-- The stored value of the node `836`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0836 : ℕ :=
  consChunk 288 0x80000000000019f812c2223680000000000066035379d0507fffffffffff928a1051171e <|
  consChunk 288 0x80000000000016486fbd74eb7fffffffffffec4d253ed0dd7fffffffffffe2bbd3b7df74 <|
  consChunk 288 0x7ffffffffffff2f47fffc3f880000000000009ec0a13c8077ffffffffffff958c8223659 <|
  consChunk 288 0x8000000000000360dbc33c167ffffffffffffd0af93bad9f8000000000000885b076277f <|
  consChunk 288 0x7fffffffffffff3edb1246987ffffffffffffd18b57c89da80000000000008ed248714d3 <|
  consChunk 288 0x7ffffffffffffe6b9a544f718000000000000509095fd7c780000000000001e48598f153 <|
  consChunk 288 0x7ffffffffffffe7c24ac37a7800000000000041cdb7e42797fffffffffffff79bc579e9f <|
  consChunk 288 0x7ffffffffffffd0ca6fe284a7ffffffffffffd9bb733fad97ffffffffffffe87fd844abe <|
  consChunk 288 0x80000000032fe6414a88a68080000000053b257d8aaa8ff77ffffffffffffd718c4dd852 <|
  consChunk 288 0x8000000000a9858602b1e1028000000000195cfae33d655080000000009272b5a4a3bdb3 <|
  consChunk 288 0x8000000000278ae8999ab4358000000000873752a9a0c5248000000000ea58028ffa666f <|
  consChunk 288 0x80000000002a950041ba4b8680000000000d3bbe02407517800000000028603abc7b3214 <|
  consChunk 288 0x8000000000012ec7117d26ea80000000003eef6d5d7b22b6800000000005eaff19f7982f <|
  consChunk 288 0x800000000010f6bf31b678f580000000000f8899b122064f800000000015e00a75263ddd <|
  consChunk 288 0x80000000001689cc2361286d80000000000e066163ba295680000000000521f08e50ca60 <|
  consChunk 288 0x80000000000ab6cedf7483ba800000000010550b25a2654f80000000000b87739d766e32 <|
  consChunk 288 0x8000000000000b8457fb473080000000001c94a716231107800000000007b0772ac27425 <|
  0x800000000000f5ff8ef09e21800000000001eb4e5d4b0e3e8000000000000002b9634de5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `836` pass. -/
theorem node0836_first : firstCheck 836 node0836 = true := by
  cega

/-- The fields `13` to `24` of the node `836` pass. -/
theorem node0836_second : fieldsCheck 13 12 836 node0836 = true := by
  cega

/-- The stored value of the node `837`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0837 : ℕ :=
  consChunk 288 0x8000000000001adb1b0c93da80000000000067ed0c69d69d7fffffffffff8f2241c465e3 <|
  consChunk 288 0x800000000000170e4fc1102d7fffffffffffebf9d29c2a5e7fffffffffffe20a2dafd95c <|
  consChunk 288 0x7ffffffffffff2712f3c47688000000000000a14b8e9879e7ffffffffffff966985740ae <|
  consChunk 288 0x8000000000000391501661a37ffffffffffffd021ce9d336800000000000089f64fb3fe3 <|
  consChunk 288 0x7fffffffffffff5a2b6865ea7ffffffffffffd02a61004ba8000000000000934e336dc32 <|
  consChunk 288 0x7ffffffffffffe3ba7e3ad5a800000000000052872d275a080000000000001fddb653882 <|
  consChunk 288 0x7ffffffffffffe58d1773bc2800000000000042ed883775f7fffffffffffff72b1ff3e74 <|
  consChunk 288 0x7ffffffffffffce7043bdf7e7ffffffffffffda20fc60df47ffffffffffffe8cd2b16a6f <|
  consChunk 288 0x800000000332b24122665250800000000539bf539a2cb9437ffffffffffffd56faef30af <|
  consChunk 288 0x8000000000a4ec1433c9ba458000000000185a600da46707800000000095fbee8bced3cf <|
  consChunk 288 0x8000000000282ca398ef69e280000000008a3354dfb5ae038000000000e95320a2e23309 <|
  consChunk 288 0x8000000000297172877578db80000000000c875e8bcd00fe80000000002b7f17b29b6902 <|
  consChunk 288 0x80000000000122543ec595a680000000003e46cde6c354cf80000000000597207521b998 <|
  consChunk 288 0x800000000010dbc75b8640c280000000000f73a18c85d59780000000001730cd2159e97f <|
  consChunk 288 0x8000000000155a193f4a9be580000000000dedddd52897a180000000000589797e2461d3 <|
  consChunk 288 0x800000000009c36ea3606ccb800000000010f29b199221ed80000000000bedc5b230a52f <|
  consChunk 288 0x8000000000000bcc2fe5fd6c80000000001c42c8b278c00e8000000000088afeebfebe7b <|
  0x800000000000f4820443d93e800000000001ee3c53fd89178000000000000002bec99171

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `837` pass. -/
theorem node0837_first : firstCheck 837 node0837 = true := by
  cega

/-- The fields `13` to `24` of the node `837` pass. -/
theorem node0837_second : fieldsCheck 13 12 837 node0837 = true := by
  cega

/-- The stored value of the node `838`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0838 : ℕ :=
  consChunk 288 0x8000000000001bc5d61f1e0280000000000069e2c9e5062b7fffffffffff8ba27812817a <|
  consChunk 288 0x80000000000017d8982679c47fffffffffffeba22e4e869d7fffffffffffe1560982fbfc <|
  consChunk 288 0x7ffffffffffff1e7e231d99c8000000000000a3dfba112c67ffffffffffff97574d02aed <|
  consChunk 288 0x80000000000003c54aab4ea17ffffffffffffcf6dbd126d880000000000008b67d869dfe <|
  consChunk 288 0x7fffffffffffff77966d836e7ffffffffffffceb75fe90d5800000000000097cab61efea <|
  consChunk 288 0x7ffffffffffffe0825e55a86800000000000054a13f85b8b8000000000000216ee1fa8c4 <|
  consChunk 288 0x7ffffffffffffe33fb5d95b4800000000000043e4b6ca4ad7fffffffffffff6ac60c9732 <|
  consChunk 288 0x7ffffffffffffcbffb0f84ff7ffffffffffffdab3f762a5d7ffffffffffffe90cf9137e4 <|
  consChunk 288 0x8000000003353f467bd61727800000000537fc04416156f97ffffffffffffd3d45786db0 <|
  consChunk 288 0x8000000000a04a0ec1d1f2ca800000000017708fd3a9fdcc8000000000997f415ca56574 <|
  consChunk 288 0x800000000028cb9944bcf11880000000008d0df54dbe22f38000000000e814a5cd170945 <|
  consChunk 288 0x80000000002838685d3922e280000000000bfd455d1fd47b80000000002eb74ece104db6 <|
  consChunk 288 0x80000000000116956627070980000000003d731edffba7d18000000000055a5fac58b38c <|
  consChunk 288 0x800000000010be66af4fa0f380000000000f521e9d1b24738000000000188c5b09e82d22 <|
  consChunk 288 0x800000000014214d89102d3580000000000dd46118ba95bf8000000000061028bd2ae672 <|
  consChunk 288 0x800000000008daf7b2e829748000000000117e823beaeac380000000000c548b87ba8d49 <|
  consChunk 288 0x8000000000000c15f2b3cb5080000000001bda3c3b7574c180000000000969829e2c8414 <|
  0x800000000000f359ad71645d800000000001f105a5550feb8000000000000002c41489d3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `838` pass. -/
theorem node0838_first : firstCheck 838 node0838 = true := by
  cega

/-- The fields `13` to `24` of the node `838` pass. -/
theorem node0838_second : fieldsCheck 13 12 838 node0838 = true := by
  cega

/-- The stored value of the node `839`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0839 : ℕ :=
  consChunk 288 0x8000000000001cb88187808a8000000000006be56034d4f07fffffffffff8809f33232a7 <|
  consChunk 288 0x80000000000018a74b79b3ae7fffffffffffeb45df61ee747fffffffffffe09f438d944e <|
  consChunk 288 0x7ffffffffffff1587572b7ce8000000000000a67e23d90c17ffffffffffff9852d09c88d <|
  consChunk 288 0x80000000000003fce552fa867ffffffffffffce8eeba600f80000000000008cae5705638 <|
  consChunk 288 0x7fffffffffffff9703a6aa7d7ffffffffffffcd318a2287380000000000009c4499090dc <|
  consChunk 288 0x7ffffffffffffdd10f16343e800000000000056e14d9143d800000000000022f977b5270 <|
  consChunk 288 0x7ffffffffffffe0db93bd4ec800000000000044af9b2bb637fffffffffffff61ed09edb2 <|
  consChunk 288 0x7ffffffffffffc97af5f7e037ffffffffffffdb7694dcb937ffffffffffffe93b4d8efb7 <|
  consChunk 288 0x8000000003378bafb179e07f800000000535d818c87aa6e67ffffffffffffd24a3c6e9cf <|
  consChunk 288 0x80000000009ba1951437c5608000000000169fada682da7e80000000009cfadeb2192a50 <|
  consChunk 288 0x80000000002967b2b055dbc380000000008fc4be3e84bb528000000000e69c9ca5d8e9c2 <|
  consChunk 288 0x800000000026ec17647c3c9480000000000b9ea1fe56fd7f80000000003205d4d01a27af <|
  consChunk 288 0x8000000000010b9621cf2a9380000000003c754e08ef6a8680000000000534714cb0aa9c <|
  consChunk 288 0x8000000000109f73c47cb5f280000000000f24240bb80b78800000000019f006d8f9b0c3 <|
  consChunk 288 0x800000000012e30e4e57620c80000000000db9f08c04df89800000000006b4710b5cfe96 <|
  consChunk 288 0x800000000007ff6d3cef6ea1800000000011f7ed7028b03580000000000cba6ee3b5e0dc <|
  consChunk 288 0x8000000000000c61b5d65d3080000000001b5b473353079080000000000a4992e2d2d3d8 <|
  0x800000000000f017acfdf8f7800000000001f84680ae69328000000000000002c93963b6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `839` pass. -/
theorem node0839_first : firstCheck 839 node0839 = true := by
  cega

/-- The fields `13` to `24` of the node `839` pass. -/
theorem node0839_second : fieldsCheck 13 12 839 node0839 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
