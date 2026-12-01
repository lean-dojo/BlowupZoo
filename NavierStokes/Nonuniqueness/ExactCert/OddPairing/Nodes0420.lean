/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0408
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3360` to `3367` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3360` to `3367`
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

* `node3360` to `node3367`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3360_first`, `_second` to `node3367_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3360`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3360 : ℕ :=
  consChunk 288 0x800000000000079d252cd574800000000000130b3a5062347fffffffffffedc8658e2b90 <|
  consChunk 288 0x80000000000004d13cb3469a7ffffffffffffb1b2f560cbd7ffffffffffffd8d7206648c <|
  consChunk 288 0x7ffffffffffffe618055030e80000000000000e6267c139a7ffffffffffffeaad6db46e6 <|
  consChunk 288 0x8000000000000007d6654ce37ffffffffffffec319a9282c80000000000002872b042d05 <|
  consChunk 288 0x7fffffffffffff03cd2d94557fffffffffffff7800ceaa24800000000000005ce2f0c82d <|
  consChunk 288 0x7fffffffffffff860b7d02f6800000000000013542d016d67fffffffffffffec31abd5b5 <|
  consChunk 288 0x7fffffffffffffc976dfa7a48000000000000005922d6a1e7fffffffffffffada80f6866 <|
  consChunk 288 0x7fffffffffffff37ea4a4a0f7ffffffffffffff18a8167127fffffffffffff9d7710f843 <|
  consChunk 288 0x800000030b022a8c4b8e087880000003a5805585bdd12f997fffffffffffffdbc3659eef <|
  consChunk 288 0x8000000055e2d6419690eb268000000081b9d362f0aa38498000000144e69f20588d1a6d <|
  consChunk 288 0x80000000035e4a8e396c368780000000235059ae1f544efd8000000046c591346572eaa0 <|
  consChunk 288 0x800000000833f0d43faf8deb800000000f1eeb06a6cfec838000000013852a14771ab81b <|
  consChunk 288 0x800000000298310d91a502688000000003abb1de20fdacd38000000001ec2b1d7f8c6044 <|
  consChunk 288 0x8000000002d6819c0787285980000000002543c9061c90908000000002cebd2e67376a26 <|
  consChunk 288 0x8000000001399ccc976423348000000001c4190ebb0a4d708000000000a85307238cc946 <|
  consChunk 288 0x80000000000c1c1e68c0584b8000000000fab73c8144e26380000000002a957cb7b29296 <|
  consChunk 288 0x800000000000001f10df20ee80000000000a1cd5ca443d7b8000000000de375a06f4b345 <|
  0x80000000000af8ad8d959f4380000000000b0e1bd1f71cba80000000000000002e166168

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3360` pass. -/
theorem node3360_first : firstCheck 3360 node3360 = true := by
  cega

/-- The fields `13` to `24` of the node `3360` pass. -/
theorem node3360_second : fieldsCheck 13 12 3360 node3360 = true := by
  cega

/-- The stored value of the node `3361`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3361 : ℕ :=
  consChunk 288 0x80000000000007a2afdbe43480000000000012f00f8c06687fffffffffffedd88bf6e53d <|
  consChunk 288 0x80000000000004d122f02eaf7ffffffffffffb2491372b627ffffffffffffd87729394fa <|
  consChunk 288 0x7ffffffffffffe672201eb2080000000000000e57ed824227ffffffffffffea3119871eb <|
  consChunk 288 0x800000000000000b2a5c6ea47ffffffffffffebd8d5ae4a78000000000000283db4ae591 <|
  consChunk 288 0x7fffffffffffff09b7bbd2487fffffffffffff773dad7b05800000000000005bcdd60060 <|
  consChunk 288 0x7fffffffffffff82e4d3455580000000000001354a2065977fffffffffffffed033caf78 <|
  consChunk 288 0x7fffffffffffffc9031359528000000000000009b173371a7fffffffffffffac9d553729 <|
  consChunk 288 0x7fffffffffffff3837ac137c7fffffffffffffeee0c91ce77fffffffffffffa202bb4a04 <|
  consChunk 288 0x800000030ea14f240394b26e80000003aa2211633799e2ba7fffffffffffffdb909e4397 <|
  consChunk 288 0x80000000566275421c47f8c38000000082d19aa59b3e1e618000000147bde3cfc9fb0667 <|
  consChunk 288 0x800000000365dc1597156f078000000023a5cd0bfd1a535e80000000474c05dfc4d8d88a <|
  consChunk 288 0x80000000084a0ff1c783faeb800000000f305bed1ca0a0a28000000013a8639d7e55de90 <|
  consChunk 288 0x80000000029dfc84ea717e168000000003b4376889485b1d8000000001f1483b4338f29c <|
  consChunk 288 0x8000000002d99e5694b2a0e5800000000024d5d0f5d091fb8000000002d062d04f195ef6 <|
  consChunk 288 0x80000000013e5611405c35b68000000001c5f5ef9ceefabd8000000000aa3aefe7c15913 <|
  consChunk 288 0x80000000000bafe498e0de628000000000fd0f9e07c5d1f380000000002b7dc08ce9318f <|
  consChunk 288 0x800000000000001e68f46c8480000000000a680bd829fa158000000000ddb240ba6ac58c <|
  0x80000000000afdbf935bfdd880000000000b12fb2325b69280000000000000002d9604e3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3361` pass. -/
theorem node3361_first : firstCheck 3361 node3361 = true := by
  cega

/-- The fields `13` to `24` of the node `3361` pass. -/
theorem node3361_second : fieldsCheck 13 12 3361 node3361 = true := by
  cega

/-- The stored value of the node `3362`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3362 : ℕ :=
  consChunk 288 0x80000000000007a82e18bfe480000000000012d52a13abe97fffffffffffede89be79611 <|
  consChunk 288 0x80000000000004d0e9d9283d7ffffffffffffb2dc9f582de7ffffffffffffd81619231d8 <|
  consChunk 288 0x7ffffffffffffe6c8f533d5480000000000000e4e8233a377ffffffffffffe9b4b887e9e <|
  consChunk 288 0x800000000000000e8d765b957ffffffffffffeb81c28e8dd800000000000028069149f79 <|
  consChunk 288 0x7fffffffffffff0f971714d77fffffffffffff767c24d4f6800000000000005aed8c18b5 <|
  consChunk 288 0x7fffffffffffff7fe9493fd880000000000001352c12748a7fffffffffffffede88fb0cc <|
  consChunk 288 0x7fffffffffffffc8aafc5442800000000000000def6081717fffffffffffffab92c88833 <|
  consChunk 288 0x7fffffffffffff38b9f975147fffffffffffffec381555887fffffffffffffa666446959 <|
  consChunk 288 0x80000003124b7596de9271e380000003aec8ed8891480deb7fffffffffffffdb823a6384 <|
  consChunk 288 0x8000000056e3a51a0b21323b8000000083ec7880b1fd3c6f800000014a9c06c6221d0168 <|
  consChunk 288 0x80000000036d92afcccc75c88000000023fc403d5726ab328000000047d31f3b1fe9dba7 <|
  consChunk 288 0x800000000860598b4bcca480800000000f41a46fd7633f638000000013cc51bc9a684914 <|
  consChunk 288 0x8000000002a3d2c56936cfff8000000003bcf7dc332886da8000000001f67717cc5449b0 <|
  consChunk 288 0x8000000002dc9f79d46e3e47800000000024625abb4090118000000002d224af315fe213 <|
  consChunk 288 0x8000000001432367ee07ee798000000001c7d1ebe3b134258000000000ac25f4a8b01161 <|
  consChunk 288 0x80000000000b49bf1a7103b88000000000ff8d53d77bd33580000000002c636b102726f4 <|
  consChunk 288 0x800000000000001dc4fa020f80000000000ab191aa065eae8000000000dd11514690ccd9 <|
  0x80000000000b02ceb1267c4280000000000b17d7eeb83d0c80000000000000002d168609

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3362` pass. -/
theorem node3362_first : firstCheck 3362 node3362 = true := by
  cega

/-- The fields `13` to `24` of the node `3362` pass. -/
theorem node3362_second : fieldsCheck 13 12 3362 node3362 = true := by
  cega

/-- The stored value of the node `3363`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3363 : ℕ :=
  consChunk 288 0x80000000000007ada15d0fac80000000000012ba8c4926f27fffffffffffedf893ac2b53 <|
  consChunk 288 0x80000000000004d0932f34217ffffffffffffb36d85559307ffffffffffffd7b3e7cb360 <|
  consChunk 288 0x7ffffffffffffe71c782cd5b80000000000000e4625503337ffffffffffffe9384f03c59 <|
  consChunk 288 0x8000000000000011feb3db057ffffffffffffeb2c690f6e2800000000000027cd6a65698 <|
  consChunk 288 0x7fffffffffffff1568fd80be7fffffffffffff75bc59a709800000000000005a41ddebab <|
  consChunk 288 0x7fffffffffffff7d192f097f8000000000000134e99fbbf47fffffffffffffeee07a1ddd <|
  consChunk 288 0x7fffffffffffffc86e8cb0c28000000000000012499096017fffffffffffffaa88819ce3 <|
  consChunk 288 0x7fffffffffffff396fa9d9827fffffffffffffe99267208d7fffffffffffffaaa021d06b <|
  consChunk 288 0x800000031600913a63d0606380000003b374e52b689ecc997fffffffffffffdb979d1049 <|
  consChunk 288 0x80000000576668b8fbc8828f80000000850a72ee78a700a9800000014d810abe95334f62 <|
  consChunk 288 0x8000000003756e80341425e6800000002453b62508b209dd80000000485add332d3c09dc <|
  consChunk 288 0x800000000876cc85ed8f2c8f800000000f52c6b5e40670028000000013f0f5dd4bc78974 <|
  consChunk 288 0x8000000002a9b39c6f1a8a9f8000000003c5f3029afab66e8000000001fbb888b148c92d <|
  consChunk 288 0x8000000002df84dffa2eda43800000000023e9c05f2604d78000000002d404f43cc12618 <|
  consChunk 288 0x80000000014805bf50065dda8000000001c9acefeecd34f58000000000ae12a6ce46fabb <|
  consChunk 288 0x80000000000aea388d0e5c728000000001023063efb4178c80000000002d45d116a60598 <|
  consChunk 288 0x800000000000001d24d5577580000000000af8d3520fcf288000000000dc5509f9741727 <|
  0x80000000000b07db0aba408f80000000000b1cb258a784a280000000000000002c97e757

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3363` pass. -/
theorem node3363_first : firstCheck 3363 node3363 = true := by
  cega

/-- The fields `13` to `24` of the node `3363` pass. -/
theorem node3363_second : fieldsCheck 13 12 3363 node3363 = true := by
  cega

/-- The stored value of the node `3364`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3364 : ℕ :=
  consChunk 288 0x80000000000007b30ac42a7a80000000000012a038123b047fffffffffffee0871f40e4f <|
  consChunk 288 0x80000000000004d0206bbdb57ffffffffffffb3fbb6f96df7ffffffffffffd75091cf2b5 <|
  consChunk 288 0x7ffffffffffffe76ca106f6980000000000000e3ed4cff2a7ffffffffffffe8bbe4ac167 <|
  consChunk 288 0x80000000000000157cffabe97ffffffffffffead8d29eb9180000000000002792610ed1b <|
  consChunk 288 0x7fffffffffffff1b2b58b74c7fffffffffffff74fe6e60558000000000000059ca63423a <|
  consChunk 288 0x7fffffffffffff7a74d1f6ca800000000000013483bbf3e47fffffffffffffefe9dc438a <|
  consChunk 288 0x7fffffffffffffc84d996aff8000000000000016bd8ad4b67fffffffffffffa97e973e4b <|
  consChunk 288 0x7fffffffffffff3a572282537fffffffffffffe6f1a968c37fffffffffffffaeaef21799 <|
  consChunk 288 0x8000000319c08ab6fdc2fbfc80000003b825e844ae455b407fffffffffffffdbd01a6dfe <|
  consChunk 288 0x8000000057eac12b46054fe080000000862b8e44d4888cd680000001506cedbb74f7b0a3 <|
  consChunk 288 0x80000000037d6f8b9ded240b8000000024ac30bf6f04de518000000048e33dda592d5f6d <|
  consChunk 288 0x80000000088d674c43386b93800000000f63c4694c90a2ae80000000141650cffa35f7d7 <|
  consChunk 288 0x8000000002af9ed8644535598000000003cf288ab9f14e058000000002010d566a24d75a <|
  consChunk 288 0x8000000002e24e5e3590e9488000000000236c5cbd6a96488000000002d6059b1aff06de <|
  consChunk 288 0x80000000014cfdf3fe73a6bf8000000001cb86ea5ce5935e8000000000afff82b36790ab <|
  consChunk 288 0x80000000000a91cea04533fc800000000104f8bf13032de880000000002e2450e8873cc6 <|
  consChunk 288 0x800000000000001c886ca92980000000000b3d48d571a89c8000000000db7e067d9f9591 <|
  0x80000000000b0ce4adb2440980000000000b218a6eb54e2d80000000000000002c1a2b18

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3364` pass. -/
theorem node3364_first : firstCheck 3364 node3364 = true := by
  cega

/-- The fields `13` to `24` of the node `3364` pass. -/
theorem node3364_second : fieldsCheck 13 12 3364 node3364 = true := by
  cega

/-- The stored value of the node `3365`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3365 : ℕ :=
  consChunk 288 0x80000000000007b86ae5fec980000000000012862eb2f1f37fffffffffffee1835f46d7f <|
  consChunk 288 0x80000000000004cf92a39de77ffffffffffffb4872d023ac7ffffffffffffd6ec1adf2f3 <|
  consChunk 288 0x7ffffffffffffe7b96d8d1fd80000000000000e388c9599b7ffffffffffffe83f8631d14 <|
  consChunk 288 0x8000000000000019072476747ffffffffffffea870b429a38000000000000275591b7e68 <|
  consChunk 288 0x7fffffffffffff20dc4a6f017fffffffffffff744282e24d800000000000005986732bb9 <|
  consChunk 288 0x7fffffffffffff77fc85d16b8000000000000133fb4da81e7ffffffffffffff103a72220 <|
  consChunk 288 0x7fffffffffffffc847d69024800000000000001b48bb85937fffffffffffffa8751eda33 <|
  consChunk 288 0x7fffffffffffff3b6ebae1dc7fffffffffffffe457ab74ee7fffffffffffffb291818fe9 <|
  consChunk 288 0x800000031d8b3ce16a12fed280000003bcdbd8bb1a0323547fffffffffffffdc2afc783b <|
  consChunk 288 0x800000005870accab3c14f1680000000874fcc4296131d0f80000001535fa72a3aeb7791 <|
  consChunk 288 0x80000000038595ab9e59e1c4800000002505b0b873dfecb580000000496c3ca7bea1cb44 <|
  consChunk 288 0x8000000008a427a8581eea77800000000f749e7527c580f080000000143c62867f8db019 <|
  consChunk 288 0x8000000002b59449222235f48000000003d897f74ab67fbe80000000020676322b173d63 <|
  consChunk 288 0x8000000002e4fbbcb0a8b7a9800000000022ea8a9c124bd08000000002d828645f8e36db <|
  consChunk 288 0x8000000001520cc613dccb7b8000000001cd5fcbe384d00a8000000000b1eaeb02f826ab <|
  consChunk 288 0x80000000000a40f1ddec3ff8800000000107e640523b9caa80000000002efe5492d24c0a <|
  consChunk 288 0x800000000000001befa6f3d380000000000b7e76c274bcc98000000000da8cfd77bba182 <|
  0x80000000000b11eb8c1bc45780000000000b2660230948ac80000000000000002b9d536f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3365` pass. -/
theorem node3365_first : firstCheck 3365 node3365 = true := by
  cega

/-- The fields `13` to `24` of the node `3365` pass. -/
theorem node3365_second : fieldsCheck 13 12 3365 node3365 = true := by
  cega

/-- The stored value of the node `3366`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3366 : ℕ :=
  consChunk 288 0x80000000000007bdc1cb6b46800000000000126c70c1dba27fffffffffffee27df71e417 <|
  consChunk 288 0x80000000000004ceea7e41537ffffffffffffb50fe7f092f7ffffffffffffd6868e6ac03 <|
  consChunk 288 0x7ffffffffffffe802e1bb5ac80000000000000e33464206e7ffffffffffffe7c345c27c0 <|
  consChunk 288 0x800000000000001c9bca4ddb7ffffffffffffea3721e53a98000000000000271713ca2ba <|
  consChunk 288 0x7fffffffffffff267a3068477fffffffffffff7388b4bfba800000000000005975209af8 <|
  consChunk 288 0x7fffffffffffff75b0a7850e8000000000000133512b91817ffffffffffffff22cde1ff6 <|
  consChunk 288 0x7fffffffffffffc85cd6e69a800000000000001fe872956a7fffffffffffffa76c2cdfac <|
  consChunk 288 0x7fffffffffffff3cb4bf57787fffffffffffffe1c61ef8747fffffffffffffb646cba3b3 <|
  consChunk 288 0x800000032160748ea6cdace980000003c1968a9bfd5db3e77fffffffffffffdca784faa6 <|
  consChunk 288 0x8000000058f8270662d2b2e58000000088772bab425d0c93800000015659276f9f32fce5 <|
  consChunk 288 0x80000000038de08b82a4ca08800000002560354509a1d2d58000000049f5d24925534770 <|
  consChunk 288 0x8000000008bb0abb451d821b800000000f8554f4770699378000000014632a00dcb5c07c <|
  consChunk 288 0x8000000002bb93bfeea2454e8000000003e240992214888580000000020bf3af75f2e3c0 <|
  consChunk 288 0x8000000002e78cb5eec5292b80000000002264a505e6f8a08000000002da6ed145e3eb16 <|
  consChunk 288 0x80000000015732d2b29b07088000000001cf3786e045c7dc8000000000b3d328e98bff85 <|
  consChunk 288 0x800000000009f80586644ded80000000010af8aded61bb9680000000002fd353379eedfa <|
  consChunk 288 0x800000000000001b5a6bee3880000000000bbbeee043376b8000000000d982bf6c9aad47 <|
  0x80000000000b16ef7cebe53980000000000b2b334ca7414980000000000000002b21624d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3366` pass. -/
theorem node3366_first : firstCheck 3366 node3366 = true := by
  cega

/-- The fields `13` to `24` of the node `3366` pass. -/
theorem node3366_second : fieldsCheck 13 12 3366 node3366 = true := by
  cega

/-- The stored value of the node `3367`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3367 : ℕ :=
  consChunk 288 0x80000000000007c30efe21868000000000001252fe38a5d07fffffffffffee376eafc2aa <|
  consChunk 288 0x80000000000004ce28426f377ffffffffffffb595ef2af7b7ffffffffffffd61ffebebf3 <|
  consChunk 288 0x7ffffffffffffe8490706a0580000000000000e2ef975e287ffffffffffffe7473a51e29 <|
  consChunk 288 0x8000000000000020397c35307ffffffffffffe9e927d95c0800000000000026d6fa3b03a <|
  consChunk 288 0x7fffffffffffff2c039f28347fffffffffffff72d11fb4ed80000000000000599541f486 <|
  consChunk 288 0x7fffffffffffff739198eb198000000000000132861f0fb67ffffffffffffff364949ca9 <|
  consChunk 288 0x7fffffffffffffc88c0f3067800000000000002499e8abd27fffffffffffffa663d5452e <|
  consChunk 288 0x7fffffffffffff3e277214887fffffffffffffdf3e99d1447fffffffffffffb9cdf8bd5b <|
  consChunk 288 0x80000003253ff374a672562f80000003c655c75e2ef711ed7fffffffffffffdd44ec99b6 <|
  consChunk 288 0x80000000598128cfe8eeb8e48000000089a1a88ac5d9149780000001595958fc19a03108 <|
  consChunk 288 0x8000000003964fafc6b546388000000025bbbc4a80f2cb36800000004a7ff51482e0e352 <|
  consChunk 288 0x8000000008d20d1534ea37de800000000f95e755da7b40bd80000000148aa56f177159f4 <|
  consChunk 288 0x8000000002c19d0f0860d05f8000000003ec2197437c6b368000000002118642f08f8fcb <|
  consChunk 288 0x8000000002ea00fdcd92e077800000000021db08ab96b5148000000002dcda296cd4efcb <|
  consChunk 288 0x80000000015c70928832c5a48000000001d10e0eb80bd9d08000000000b5b671ba7c98a3 <|
  consChunk 288 0x800000000009b75f406efec480000000010e2fbbb5ace33b800000000030a2d138d66715 <|
  consChunk 288 0x800000000000001ac8a4035480000000000bf550fc0b1c648000000000d86036fb6f9a40 <|
  0x80000000000b1bf042598acd80000000000b3003adc988ed80000000000000002aa6597d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3367` pass. -/
theorem node3367_first : firstCheck 3367 node3367 = true := by
  cega

/-- The fields `13` to `24` of the node `3367` pass. -/
theorem node3367_second : fieldsCheck 13 12 3367 node3367 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
