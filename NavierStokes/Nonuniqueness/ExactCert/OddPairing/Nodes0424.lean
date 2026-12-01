/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0412
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3392` to `3399` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3392` to `3399`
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

* `node3392` to `node3399`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3392_first`, `_second` to `node3399_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3392`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3392 : ℕ :=
  consChunk 288 0x800000000000083971d7a1cc8000000000001033e70bf0187fffffffffffef9c05648341 <|
  consChunk 288 0x80000000000004a0463f54457ffffffffffffbf77efe12377ffffffffffffcb5cdb67e1a <|
  consChunk 288 0x7ffffffffffffeb5216245e880000000000000eaf78e0e617ffffffffffffdc1a2a106a3 <|
  consChunk 288 0x80000000000000790bd44d787ffffffffffffe51c68f965680000000000001f7c7a01eb0 <|
  consChunk 288 0x7fffffffffffff8fa019426d7fffffffffffff6497f6fa98800000000000008d4cade5b2 <|
  consChunk 288 0x7fffffffffffff73f2514e2b80000000000001009b30b17e800000000000001951484043 <|
  consChunk 288 0x7fffffffffffffe57a9fb0a38000000000000095337c0ba47fffffffffffff8e41ff6cbc <|
  consChunk 288 0x7fffffffffffff83e4b697787fffffffffffffba6a9bad277fffffffffffffd5da0201cb <|
  consChunk 288 0x80000003912c89825e942331800000044142bf256ed90217800000000000000846e28f3f <|
  consChunk 288 0x8000000068aab49ff1eb07be80000000aaac45a3c360a69680000001ac3c262a34f44a53 <|
  consChunk 288 0x80000000049494c18ef7f06f800000002fe4197d2525329980000000586c5f18969d93ad <|
  consChunk 288 0x800000000b1546541a4bcda48000000011142e057e3b5e2b800000001942b60048c5d25c <|
  consChunk 288 0x800000000362c0a7c4f766ab80000000052820b0a06313048000000002ba215ae324d05a <|
  consChunk 288 0x8000000003081077568696d480000000001491370028b88a800000000352b9c6ddbffb1c <|
  consChunk 288 0x8000000001fb01f2586f7e988000000001fcf58012dee1b98000000000cf73bcb596483e <|
  consChunk 288 0x80000000000cd256b0c71bf680000000018931abc0498c0680000000003b95f3d5380757 <|
  consChunk 288 0x80000000000000100f04ed9980000000000c91cec9c197a38000000000ae93468ef55f03 <|
  0x80000000000b93f3236acd5580000000000ba3c7c751696080000000000000001fd31f6e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3392` pass. -/
theorem node3392_first : firstCheck 3392 node3392 = true := by
  cega

/-- The fields `13` to `24` of the node `3392` pass. -/
theorem node3392_second : fieldsCheck 13 12 3392 node3392 = true := by
  cega

/-- The stored value of the node `3393`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3393 : ℕ :=
  consChunk 288 0x800000000000083d9c401fd88000000000001021b595fa187fffffffffffefa901e3437c <|
  consChunk 288 0x800000000000049da8df2c707ffffffffffffbfbe43eb3ac7ffffffffffffcaeac671a77 <|
  consChunk 288 0x7ffffffffffffeb4e47dd97a80000000000000ebb3d851497ffffffffffffdbb5c49d633 <|
  consChunk 288 0x800000000000007c22c344d87ffffffffffffe508926ac9d80000000000001f2f8c878e6 <|
  consChunk 288 0x7fffffffffffff91b75f979b7fffffffffffff6430a4b59b8000000000000090b6b5baad <|
  consChunk 288 0x7fffffffffffff75b9a0310480000000000000fded1326cb800000000000001aba984f55 <|
  consChunk 288 0x7fffffffffffffe72cc0a5748000000000000098a4ce02937fffffffffffff8d64c718ad <|
  consChunk 288 0x7fffffffffffff87126e740b7fffffffffffffba5369f9107fffffffffffffd4c9be5f97 <|
  consChunk 288 0x8000000395dd71a0cc4d58be80000004464b65715a04376e800000000000000a6e4c5dfd <|
  consChunk 288 0x8000000069573ec73955736080000000ac26484dd4b16ae080000001afd7c47d4ebc6ed0 <|
  consChunk 288 0x8000000004a06cae2da4733d800000003057db8cabdd20d18000000058fd58028ed0f71e <|
  consChunk 288 0x800000000b2b34fb4b986db08000000011232b267de541e280000000197bd86d1665149f <|
  consChunk 288 0x800000000369840125785d8f80000000053799e8ba2e299a8000000002c20092bc7f4b1d <|
  consChunk 288 0x80000000030877f0334b0b7680000000001435e8f9b532f3800000000359f6fa2cc66489 <|
  consChunk 288 0x800000000201ed0e32fde9258000000001fe9e21d5d45eac8000000000cf4eb235430874 <|
  consChunk 288 0x80000000000d1fbf12b5180380000000018fbc6e8096a40c80000000003baf9953c69b4f <|
  consChunk 288 0x800000000000000fbdd77a1680000000000c86d6786d1f0c8000000000ad2a98009c49d3 <|
  0x80000000000b9885e78ae32980000000000ba833cfb832d480000000000000001f708172

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3393` pass. -/
theorem node3393_first : firstCheck 3393 node3393 = true := by
  cega

/-- The fields `13` to `24` of the node `3393` pass. -/
theorem node3393_second : fieldsCheck 13 12 3393 node3393 = true := by
  cega

/-- The stored value of the node `3394`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3394 : ℕ :=
  consChunk 288 0x8000000000000841bb4cf2d9800000000000100fc3aa90ab7fffffffffffefb5e67809ab <|
  consChunk 288 0x800000000000049b019b657e7ffffffffffffc00268006c27ffffffffffffca78a40fe63 <|
  consChunk 288 0x7ffffffffffffeb482c4fa0580000000000000ec7512054c7ffffffffffffdb52b02b391 <|
  consChunk 288 0x800000000000007f2aae32847ffffffffffffe4f6db8635c80000000000001ee324a6c84 <|
  consChunk 288 0x7fffffffffffff93a680c6e27fffffffffffff63cc8e8db080000000000000942f062110 <|
  consChunk 288 0x7fffffffffffff77993e394380000000000000fb3bbda474800000000000001c1b2d91a1 <|
  consChunk 288 0x7fffffffffffffe8e02f27ee800000000000009bf4c2c7667fffffffffffff8c8a22caaf <|
  consChunk 288 0x7fffffffffffff8a367511677fffffffffffffba59296f5f7fffffffffffffd3977bf440 <|
  consChunk 288 0x800000039a942d697b27e0f3800000044b551ad6a1eb1ce0800000000000000c90bb3bd5 <|
  consChunk 288 0x800000006a05064b9f27637080000000ada34b2b1559013680000001b3789850f185114f <|
  consChunk 288 0x8000000004ac63cf40897b778000000030cc6b63c027735480000000598e5511dd9cb304 <|
  consChunk 288 0x800000000b40ef2834de9c168000000011323758da8e4b708000000019b5a807e1780565 <|
  consChunk 288 0x8000000003704be9b4774f208000000005474cd8a922510a8000000002c9f15d00268fb4 <|
  consChunk 288 0x800000000308dbaf7e5e10ba800000000013e0289439d77880000000036166b816e9da4e <|
  consChunk 288 0x800000000208d035e22f980e80000000020044a45a0090f68000000000cf12b42853503c <|
  consChunk 288 0x80000000000d6b4d7fe7517780000000019667a92d4398ee80000000003bc54ecba0472a <|
  consChunk 288 0x800000000000000f6e6837d280000000000c7dfa1690c0ef8000000000abd593a2dc94b8 <|
  0x80000000000b9d137a17133580000000000bac9aff17e12180000000000000001f0ecffd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3394` pass. -/
theorem node3394_first : firstCheck 3394 node3394 = true := by
  cega

/-- The fields `13` to `24` of the node `3394` pass. -/
theorem node3394_second : fieldsCheck 13 12 3394 node3394 = true := by
  cega

/-- The stored value of the node `3395`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3395 : ℕ :=
  consChunk 288 0x8000000000000845cdfb68bd8000000000000ffe0f728fad7fffffffffffefc2b44d9860 <|
  consChunk 288 0x8000000000000498503e2f827ffffffffffffc0446f2bb8d7ffffffffffffca068860bce <|
  consChunk 288 0x7ffffffffffffeb3fd96f2d080000000000000ed3aaaf92c7ffffffffffffdaf0fba03d8 <|
  consChunk 288 0x800000000000008222deaa8a7ffffffffffffe4e74399a0680000000000001e9748f9e48 <|
  consChunk 288 0x7fffffffffffff956de45d6e7fffffffffffff636bab13478000000000000097b3ea9860 <|
  consChunk 288 0x7fffffffffffff79900787ba80000000000000f8881200b8800000000000001d729beaff <|
  consChunk 288 0x7fffffffffffffea93c976fa800000000000009f2251b0587fffffffffffff8bb221a827 <|
  consChunk 288 0x7fffffffffffff8d4f415da07fffffffffffffba7b6cedfb7fffffffffffffd244bd73a0 <|
  consChunk 288 0x800000039f506ceac3e00b0a80000004505f9767f3b8360a800000000000000eace96ce4 <|
  consChunk 288 0x800000006ab401234bb4684180000000af234325ec52685880000001b71e7c7bf2e494d4 <|
  consChunk 288 0x8000000004b87963c02f8380800000003141c0e1ef2d0ae2800000005a1f4a3ae4992eec <|
  consChunk 288 0x800000000b567067256644e280000000114152e40e3024838000000019f0225fc2ae4891 <|
  consChunk 288 0x800000000377183bbe39141980000000055738cd120fcd6e8000000002d1f269502e9b06 <|
  consChunk 288 0x8000000003093cf4b6cfa5308000000000139003f5862d0680000000036908757c6156eb <|
  consChunk 288 0x80000000020fa823c15413f2800000000201e906350fc51f8000000000cec04b551dd254 <|
  consChunk 288 0x80000000000db48022ee53c980000000019d3389ba727e4f80000000003bd7895b4e16f2 <|
  consChunk 288 0x800000000000000f20ac740a80000000000c778222a51f298000000000aa955cd7973202 <|
  0x80000000000ba19b8aae18cc80000000000bb0fd0471b13180000000000000001eae0a23

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3395` pass. -/
theorem node3395_first : firstCheck 3395 node3395 = true := by
  cega

/-- The fields `13` to `24` of the node `3395` pass. -/
theorem node3395_second : fieldsCheck 13 12 3395 node3395 = true := by
  cega

/-- The stored value of the node `3396`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3396 : ℕ :=
  consChunk 288 0x8000000000000849d32943308000000000000fec96f18d4f7fffffffffffefcf6cadf57d <|
  consChunk 288 0x8000000000000495947999577ffffffffffffc0846e0d5a17ffffffffffffc9948919336 <|
  consChunk 288 0x7ffffffffffffeb356651c9280000000000000ee040d83eb7ffffffffffffda90b6bfac2 <|
  consChunk 288 0x80000000000000850a9f4f3f7ffffffffffffe4d9ca36b9380000000000001e4bfebd9ff <|
  consChunk 288 0x7fffffffffffff970e076f1c7fffffffffffff630df10b1a800000000000009b43a8b7f7 <|
  consChunk 288 0x7fffffffffffff7b9cd9b95980000000000000f5d2e7c1e9800000000000001ec080e056 <|
  consChunk 288 0x7fffffffffffffec46701b1580000000000000a22c818e067fffffffffffff8adcd3fed0 <|
  consChunk 288 0x7fffffffffffff905b5dc0347fffffffffffffbab9b567f77fffffffffffffd0d3122c5c <|
  consChunk 288 0x80000003a411e56e4a7f668b80000004556a994471d367798000000000000010c19cd173 <|
  consChunk 288 0x800000006b6425f3783902ca80000000b0a625961748c53f80000001bac94dcdf3efc84d <|
  consChunk 288 0x8000000004c4acb6cc2a18f08000000031b7d4239c89fc9d800000005ab02c4b3c966b77 <|
  consChunk 288 0x800000000b6bb489e18731148000000011507e4900b324ef800000001a2b453f5fbf1c77 <|
  consChunk 288 0x80000000037de8d16fc97b0b8000000005675d16a57f3abd8000000002da025ea5f737f7 <|
  consChunk 288 0x8000000003099d0c72699ef98000000000134584fccb5387800000000370dbaa41e78d40 <|
  consChunk 288 0x800000000216718b550019ce8000000002038b44cdeb26f08000000000ce581f7f3d4d39 <|
  consChunk 288 0x80000000000dfaddcf52f0a88000000001a42040babfb38180000000003be6bd31c5975d <|
  consChunk 288 0x800000000000000ed499c52c80000000000c73acb267e3c38000000000a96b0246362926 <|
  0x80000000000ba61dd43e50ba80000000000bb5599a14916a80000000000000001e4e2ee9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3396` pass. -/
theorem node3396_first : firstCheck 3396 node3396 = true := by
  cega

/-- The fields `13` to `24` of the node `3396` pass. -/
theorem node3396_second : fieldsCheck 13 12 3396 node3396 = true := by
  cega

/-- The stored value of the node `3397`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3397 : ℕ :=
  consChunk 288 0x800000000000084dc9c76afd8000000000000fdb583ab3f57fffffffffffefdc10d1b47c <|
  consChunk 288 0x8000000000000492ce0e87767ffffffffffffc0c2783f3d37ffffffffffffc922baae3d5 <|
  consChunk 288 0x7ffffffffffffeb28e930c6a80000000000000eed0aad9207ffffffffffffda31f004960 <|
  consChunk 288 0x8000000000000087e149d8897ffffffffffffe4ce6dd6fbb80000000000001e014b95170 <|
  consChunk 288 0x7fffffffffffff98876bf52a7fffffffffffff62b3577b58800000000000009edc93c5a4 <|
  consChunk 288 0x7fffffffffffff7dbe88aaee80000000000000f31d151f468000000000000020047cbebe <|
  consChunk 288 0x7fffffffffffffedf70c55da80000000000000a51273e0367fffffffffffff8a0a4b244f <|
  consChunk 288 0x7fffffffffffff93596508a67fffffffffffffbb13787b577fffffffffffffcf440ebb1b <|
  consChunk 288 0x80000003a8d858203544f35f800000045a75eb32e097041d8000000000000012cda297cd <|
  consChunk 288 0x800000006c156d8b7193827c80000000b22bea0fcb295a5480000001be78eeebf23e7b97 <|
  consChunk 288 0x8000000004d0fd39fe0b3aa680000000322e9e60b0212cb7800000005b40f260cade4f17 <|
  consChunk 288 0x800000000b80b7f9f6b8d1d180000000115fbaafef88d85f800000001a670f30128c2057 <|
  consChunk 288 0x800000000384bd83d07aa17e800000000577b932b359fb128000000002e21ff0f82898a2 <|
  consChunk 288 0x800000000309fd5dfdff4de780000000001300b13ce8a87e800000000378dfe71400d568 <|
  consChunk 288 0x80000000021d292ebfc10af08000000002052b5bd87677cf8000000000cddb011aef11db <|
  consChunk 288 0x80000000000e3df53f5692328000000001ab2e0524cc5d4380000000003bf35b2b5c9659 <|
  consChunk 288 0x800000000000000e8a2608ad80000000000c72ac0d7b10688000000000a8577fa5d7b0ba <|
  0x80000000000baa9a24b8390980000000000bb9b08d4fcf2f80000000000000001def3d4a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3397` pass. -/
theorem node3397_first : firstCheck 3397 node3397 = true := by
  cega

/-- The fields `13` to `24` of the node `3397` pass. -/
theorem node3397_second : fieldsCheck 13 12 3397 node3397 = true := by
  cega

/-- The stored value of the node `3398`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3398 : ℕ :=
  consChunk 288 0x8000000000000851b108213d8000000000000fca51a147497fffffffffffefe8a1b3caf9 <|
  consChunk 288 0x800000000000048ffcefb06a7ffffffffffffc0fe9dfa0207ffffffffffffc8b12dc0deb <|
  consChunk 288 0x7ffffffffffffeb1a75a492a80000000000000efa0061b897ffffffffffffd9d4b2b6f2d <|
  consChunk 288 0x800000000000008aa6535e667ffffffffffffe4c52aa875f80000000000001db7371ab41 <|
  consChunk 288 0x7fffffffffffff99da8a05ba7fffffffffffff625bd573d080000000000000a27d1e00d5 <|
  consChunk 288 0x7fffffffffffff7ff3d4d33380000000000000f067771adf80000000000000213e2cd05b <|
  consChunk 288 0x7fffffffffffffefa495945180000000000000a7d36ebfb77fffffffffffff893a990a37 <|
  consChunk 288 0x7fffffffffffff9647ff74997fffffffffffffbb882615857fffffffffffffcd9946476b <|
  consChunk 288 0x80000003ada3961bddfe6638800000045f8168764593d03d8000000000000014cfcba523 <|
  consChunk 288 0x800000006cc7d3e8bd4d37dc80000000b3b48bb51b44ba5780000001c22d4ae05080c984 <|
  consChunk 288 0x8000000004dd6a971c171e238000000032a61a889f2eee00800000005bd196e37e7756af <|
  consChunk 288 0x800000000b9577eec541ada380000000116f0a31c33a9794800000001aa37fd5eb746135 <|
  consChunk 288 0x80000000038b962a33b50cec8000000005884ce7ca5f21d48000000002ea49f1acf20d08 <|
  consChunk 288 0x80000000030a5f735f66b54e800000000012c1896013fd6d80000000038114e5c0bd7385 <|
  consChunk 288 0x800000000223cbeecf453757800000000206c9453184d6ae8000000000cd49eeb06231bd <|
  consChunk 288 0x80000000000e7d5ce5445fa28000000001b25d16ebfbc56080000000003bfdcf112f18d6 <|
  consChunk 288 0x800000000000000e414760fd80000000000c74a57be1c3328000000000a75bbef4e3e3d8 <|
  0x80000000000baf10668d8f2f80000000000bbe01c7f25ec880000000000000001d913436

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3398` pass. -/
theorem node3398_first : firstCheck 3398 node3398 = true := by
  cega

/-- The fields `13` to `24` of the node `3398` pass. -/
theorem node3398_second : fieldsCheck 13 12 3398 node3398 = true := by
  cega

/-- The stored value of the node `3399`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3399 : ℕ :=
  consChunk 288 0x8000000000000855887f0a1b8000000000000fb981dac2657fffffffffffeff51ff31fb7 <|
  consChunk 288 0x800000000000048d215952557ffffffffffffc138ea780147ffffffffffffc83fed57576 <|
  consChunk 288 0x7ffffffffffffeb0a1b7633680000000000000f071bbdfb67ffffffffffffd97905a1ac9 <|
  consChunk 288 0x800000000000008d595452517ffffffffffffe4bdf9c45ab80000000000001d6dcbea712 <|
  consChunk 288 0x7fffffffffffff9b07c5e6a07fffffffffffff620761a05280000000000000a623e41a5e <|
  consChunk 288 0x7fffffffffffff823b655a0680000000000000edb2f6f46d80000000000000226d27d4f0 <|
  consChunk 288 0x7ffffffffffffff14e14db7280000000000000aa6ee363e07fffffffffffff886dcf9dc1 <|
  consChunk 288 0x7fffffffffffff9925e086f37fffffffffffffbc172c180b7fffffffffffffcbd44581d3 <|
  consChunk 288 0x80000003b27380f09852e56f80000004648cfcfab610689c8000000000000016c6ea9649 <|
  consChunk 288 0x800000006d7b58893d7c661880000000b54009bb44931cfa80000001c5e655c5eba2a943 <|
  consChunk 288 0x8000000004e9f4b509115a6480000000331e45774fc3b6b2800000005c6217c8a33e85b0 <|
  consChunk 288 0x800000000ba9f27b12f0882e80000000117e6fec45b88487800000001ae0980f4214bdda <|
  consChunk 288 0x800000000392729a48076304800000000599184f3c895d238000000002f27f5705a5084f <|
  consChunk 288 0x80000000030ac4f9c33440a780000000001288082cb123158000000003897a90b5b04f84 <|
  consChunk 288 0x80000000022a56d2911f926480000000020864f923eca8518000000000cca6147e13e5e4 <|
  consChunk 288 0x80000000000eb8b395bb55d48000000001b9adbf5a6ebabb80000000003c067eb067d336 <|
  consChunk 288 0x800000000000000df9f4337e80000000000c79b079786df78000000000a67898e0e42e16 <|
  0x80000000000bb3809e8e4d4f80000000000bc24d4e27fdf480000000000000001d341290

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3399` pass. -/
theorem node3399_first : firstCheck 3399 node3399 = true := by
  cega

/-- The fields `13` to `24` of the node `3399` pass. -/
theorem node3399_second : fieldsCheck 13 12 3399 node3399 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
