/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0070
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `656` to `663` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `656` to `663`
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

* `node0656` to `node0663`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0656_first`, `_second` to `node0663_first`, `_second`: the two tests of a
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

/-- The stored value of the node `656`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0656 : ℕ :=
  consChunk 288 0x80000000000001e01b5818d380000000000002608dd128a280000000000002da5da8bf7d <|
  consChunk 288 0x8000000000000179562a52e87ffffffffffffffb93b6a0b5800000000000016f796ee6f1 <|
  consChunk 288 0x80000000000000ba445296097fffffffffffffb5dd86ed22800000000000002850913741 <|
  consChunk 288 0x800000000000000bd693e4267fffffffffffffa7f92d72c580000000000000e087a47507 <|
  consChunk 288 0x7fffffffffffffe63cb667677fffffffffffffe9934c83547fffffffffffff3e908baa6e <|
  consChunk 288 0x7fffffffffffff6363e9012c8000000000000040cd8454db7fffffffffffffeccd0c9bd3 <|
  consChunk 288 0x7fffffffffffff90772cd7d67fffffffffffffc886d4b9108000000000000000fcec7d30 <|
  consChunk 288 0x7fffffffffffffc84b98636d7ffffffffffffff9f7ebe9fe80000000000000359a384b2d <|
  consChunk 288 0x80000000005fdecef6827eb18000000003b6c3a52bd33cbe7fffffffffffff95c36695df <|
  consChunk 288 0x800000000008b03581af7aa38000000000cd2d9bc2e65b8b8000000000b686850feab5c0 <|
  consChunk 288 0x80000000000d397d47ff182a80000000000969db742d61be80000000007170c3ec6fc40f <|
  consChunk 288 0x800000000009b1f9b6d36e2a80000000002d2f27d93a0ff2800000000030020fbf13b580 <|
  consChunk 288 0x80000000000167d96b24481180000000003100b74dd787a2800000000000dfa1a9f8f8b7 <|
  consChunk 288 0x80000000000b2fb8d18e238f800000000003e26eaa5a8b0080000000000afa627dea597d <|
  consChunk 288 0x80000000000a4b7cb22a193b8000000000060cc96c820f2180000000001b65922e63bb63 <|
  consChunk 288 0x800000000002b8d9945ea366800000000007c30943904de880000000000da86fe24ce3f0 <|
  consChunk 288 0x800000000000001f10df20ee80000000000e09de180f88638000000000047943d7dd49a5 <|
  0x8000000000011d1f848e9f4e8000000000008f23d4fb22f88000000000000000526cec34

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `656` pass. -/
theorem node0656_first : firstCheck 656 node0656 = true := by
  cega

/-- The fields `13` to `24` of the node `656` pass. -/
theorem node0656_second : fieldsCheck 13 12 656 node0656 = true := by
  cega

/-- The stored value of the node `657`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0657 : ℕ :=
  consChunk 288 0x80000000000001e27af9ca27800000000000026ce189fcec80000000000002ddd320595e <|
  consChunk 288 0x800000000000017d193db46b7ffffffffffffff59d8dadac800000000000017413832eb2 <|
  consChunk 288 0x80000000000000b7f1abe12b7fffffffffffffb4122703bb800000000000002d82da7722 <|
  consChunk 288 0x8000000000000008b18d94af7fffffffffffffabd259620280000000000000e6978a3fae <|
  consChunk 288 0x7fffffffffffffe06846c8d37fffffffffffffe985cc75327fffffffffffff3cb0427548 <|
  consChunk 288 0x7fffffffffffff64487635e88000000000000041e3f9e74d7fffffffffffffe9f1a30f7f <|
  consChunk 288 0x7fffffffffffff8f468e526d7fffffffffffffc2f2a4ccaf800000000000000036446f47 <|
  consChunk 288 0x7fffffffffffffc5d2a171957ffffffffffffffe99696792800000000000003344e0aeeb <|
  consChunk 288 0x8000000000618fd33a74ba9b8000000003b5fe653dc6e1b37fffffffffffff944e80bff9 <|
  consChunk 288 0x8000000000082db349bc08348000000000cf067fa0479a438000000000b430371a303fdd <|
  consChunk 288 0x80000000000d7dea8b55793780000000000a3be49a12be5f80000000007132225ea128a7 <|
  consChunk 288 0x800000000009283cc3faf8e680000000002e93297c36d81d80000000002e7f8d94f8b04b <|
  consChunk 288 0x800000000001650de092cd51800000000030ebb5fbfe9b2e800000000000e079186cc38d <|
  consChunk 288 0x80000000000b6866c2b74365800000000003e3f8bb16efcd80000000000b647b979e22a8 <|
  consChunk 288 0x80000000000af9d92b82a7238000000000061059d1ce0eaa80000000001a795eed101825 <|
  consChunk 288 0x800000000002a2010155725d8000000000079f38c51a9fb280000000000da7c20ac153c8 <|
  consChunk 288 0x800000000000001fbcd5767a80000000000e14613353a902800000000004b2bc7e3e7459 <|
  0x8000000000011d332d2454878000000000008f202ad971988000000000000000535627b9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `657` pass. -/
theorem node0657_first : firstCheck 657 node0657 = true := by
  cega

/-- The fields `13` to `24` of the node `657` pass. -/
theorem node0657_second : fieldsCheck 13 12 657 node0657 = true := by
  cega

/-- The stored value of the node `658`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0658 : ℕ :=
  consChunk 288 0x80000000000001e4d7b5bb1080000000000002796fc8cccb80000000000002e13e95462c <|
  consChunk 288 0x8000000000000180cf95b6177fffffffffffffef852dc43f8000000000000178ae9ae61e <|
  consChunk 288 0x80000000000000b5746b36e67fffffffffffffb249839fd18000000000000032c4df40d4 <|
  consChunk 288 0x8000000000000005880a9a7d7fffffffffffffafd461171280000000000000ec9f995bcb <|
  consChunk 288 0x7fffffffffffffda753fbd757fffffffffffffe97b4f33577fffffffffffff3afa9248b9 <|
  consChunk 288 0x7fffffffffffff65634cb54f8000000000000042de6ef7e77fffffffffffffe7198e9d61 <|
  consChunk 288 0x7fffffffffffff8e38a6d2507fffffffffffffbd6014dbc47fffffffffffffff6a9809f9 <|
  consChunk 288 0x7fffffffffffffc37bc38e048000000000000003542ca9188000000000000030bddefa7c <|
  consChunk 288 0x80000000006343e11458c72c8000000003b53ecb7d705cd37fffffffffffff9306690b67 <|
  consChunk 288 0x800000000007b8294b00e0c28000000000d0d9fa5059e9868000000000b1d98f902b577f <|
  consChunk 288 0x80000000000dc1731e92491080000000000b1a313e5d8d1b800000000070e4d26163a631 <|
  consChunk 288 0x800000000008a80959e6d8dc80000000002ff00a4808ca5d80000000002cfa92171a0c0e <|
  consChunk 288 0x8000000000016251129df290800000000030c3cd5b07b148800000000000e7790db43379 <|
  consChunk 288 0x80000000000b9e77a2ed7052800000000003e8f416cace6780000000000bdc167d213c9a <|
  consChunk 288 0x80000000000baf06bc9000668000000000061425d1b244228000000000198414056233dc <|
  consChunk 288 0x80000000000297025a7706458000000000077c3c2b47b5e280000000000d9ed7319b2ae1 <|
  consChunk 288 0x80000000000000206cf3983b80000000000e14322b29f753800000000004ea1cb13987b6 <|
  0x8000000000011d48a9836cc38000000000008f1d27923f2d800000000000000054408f8a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `658` pass. -/
theorem node0658_first : firstCheck 658 node0658 = true := by
  cega

/-- The fields `13` to `24` of the node `658` pass. -/
theorem node0658_second : fieldsCheck 13 12 658 node0658 = true := by
  cega

/-- The stored value of the node `659`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0659 : ℕ :=
  consChunk 288 0x80000000000001e730d9ec8f8000000000000286393a774980000000000002e4a002c4b3 <|
  consChunk 288 0x8000000000000184783561c87fffffffffffffe94ab34ac3800000000000017d4ae95eaf <|
  consChunk 288 0x80000000000000b2cc6c14b07fffffffffffffb083d274d48000000000000038169da356 <|
  consChunk 288 0x80000000000000025ac17b4a7fffffffffffffb3ff6b186580000000000000f29e401975 <|
  consChunk 288 0x7fffffffffffffd465118a347fffffffffffffe973c3d72d7fffffffffffff3970993909 <|
  consChunk 288 0x7fffffffffffff66b518da5a8000000000000043bbbe2c8d7fffffffffffffe445f506fc <|
  consChunk 288 0x7fffffffffffff8d4e6ad2397fffffffffffffb7d19cb5287ffffffffffffffe99dcf1dd <|
  consChunk 288 0x7fffffffffffffc1492bb8fc8000000000000008265b808b800000000000002e059799ee <|
  consChunk 288 0x800000000064fa5aefc296338000000003b486c6fd2958ad7fffffffffffff91ecd727d3 <|
  consChunk 288 0x8000000000074fc74d23b8e68000000000d2a8bad06e8f7f8000000000af81da0c83d8c1 <|
  consChunk 288 0x80000000000e0409bd216c2d80000000000c04956edd743d800000000070886277f18ea9 <|
  consChunk 288 0x80000000000831ee2c43c58180000000003144b7021b0ca280000000002b741ebed0fe82 <|
  consChunk 288 0x8000000000015fa527b98ff88000000000308934bf5fc880800000000000f46f45dbb9ab <|
  consChunk 288 0x80000000000bd1d666a3a3d2800000000003f115c6fdc16180000000000c611064b69a9f <|
  consChunk 288 0x80000000000c69edc5ec7163800000000006182f748d0eb780000000001886a8e834112e <|
  consChunk 288 0x80000000000297ccd041f64c8000000000075ac4adb5e21680000000000d8dc2bb49de24 <|
  consChunk 288 0x800000000000002121568c2680000000000e0942c04de1f48000000000051ef150f78411 <|
  0x8000000000011d5ec98d36bb8000000000008f1aecc611758000000000000000552c06f7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `659` pass. -/
theorem node0659_first : firstCheck 659 node0659 = true := by
  cega

/-- The fields `13` to `24` of the node `659` pass. -/
theorem node0659_second : fieldsCheck 13 12 659 node0659 = true := by
  cega

/-- The stored value of the node `660`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0660 : ℕ :=
  consChunk 288 0x80000000000001e9863a41da80000000000002933f1e193e80000000000002e7f6dd0035 <|
  consChunk 288 0x80000000000001881287c6297fffffffffffffe2edcb87298000000000000181e825a58d <|
  consChunk 288 0x80000000000000aff93776757fffffffffffffaec16be190800000000000003d77b1ffd9 <|
  consChunk 288 0x7fffffffffffffff2a95f8cf7fffffffffffffb85357099880000000000000f89235260e <|
  consChunk 288 0x7fffffffffffffce391086da7fffffffffffffe96f1854237fffffffffffff3813a48bf0 <|
  consChunk 288 0x7fffffffffffff683e52a73380000000000000447ae0e55a7fffffffffffffe177eba295 <|
  consChunk 288 0x7fffffffffffff8c88d4b17e7fffffffffffffb249dee1db7ffffffffffffffdc4097ddd <|
  consChunk 288 0x7fffffffffffffbf3cf2d6f2800000000000000d0e182e0c800000000000002b1c79ee43 <|
  consChunk 288 0x800000000066b2e72a71be8c8000000003b3d75dece18b337fffffffffffff9103641460 <|
  consChunk 288 0x800000000006f4ab673198198000000000d4731346c8d3248000000000ad28cb42691d65 <|
  consChunk 288 0x80000000000e459d15447e8280000000000cfad792c61cc08000000000701ca2ad6580c1 <|
  consChunk 288 0x800000000007c67d9b3c9a6e8000000000329039ff25b60c800000000029ed12f3039b78 <|
  consChunk 288 0x8000000000015d0c73aaf98a8000000000303c213f1afc53800000000001072599a20f0d <|
  consChunk 288 0x80000000000c0275fe6a3ed9800000000003fc11bff7bb9c80000000000cf3353996c069 <|
  consChunk 288 0x80000000000d296927fd30e68000000000061c79457dd46d800000000017822822fdbc64 <|
  consChunk 288 0x800000000002a43b0fa62def8000000000073b7f4a83c60e80000000000d74a001ba9fcd <|
  consChunk 288 0x8000000000000021da1c3a6180000000000df39b1042aeab80000000000550d34356c504 <|
  0x8000000000011d759b726db18000000000008f1973d79991800000000000000056188847

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `660` pass. -/
theorem node0660_first : firstCheck 660 node0660 = true := by
  cega

/-- The fields `13` to `24` of the node `660` pass. -/
theorem node0660_second : fieldsCheck 13 12 660 node0660 = true := by
  cega

/-- The stored value of the node `661`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0661 : ℕ :=
  consChunk 288 0x80000000000001ebd83ccca780000000000002a0834ee82380000000000002eb42031868 <|
  consChunk 288 0x800000000000018b9e6976997fffffffffffffdc6daa607d80000000000001868580c183 <|
  consChunk 288 0x80000000000000acf9fb84957fffffffffffffad02ce47bd8000000000000042e74e8d1a <|
  consChunk 288 0x7ffffffffffffffbf89d26087fffffffffffffbccfb73bbb80000000000000fe7a7ec585 <|
  consChunk 288 0x7fffffffffffffc7f270aa137fffffffffffffe96d39e2967fffffffffffff36e53513dd <|
  consChunk 288 0x7fffffffffffff69ff39b57e80000000000000451af230d07fffffffffffffdeb0747bf8 <|
  consChunk 288 0x7fffffffffffff8be8e63a207fffffffffffffaccbaa7ddd7ffffffffffffffce915392f <|
  consChunk 288 0x7fffffffffffffbd591bd22080000000000000120983fc6d800000000000002802ff1ae8 <|
  consChunk 288 0x8000000000686d85316267dc8000000003b3307ae63ca9107fffffffffffff904b875079 <|
  consChunk 288 0x800000000006a6e4ae535dc08000000000d638df28297ce98000000000aace9493093166 <|
  consChunk 288 0x80000000000e86169ca86e5e80000000000dfca8a158441f80000000006fa1b36606af78 <|
  consChunk 288 0x800000000007664cee8d1a4d800000000033d1c4306fbe80800000000028662685db68fb <|
  consChunk 288 0x8000000000015a8954660fc580000000002fdcc1dd38335c8000000000011f605f43dcec <|
  consChunk 288 0x80000000000c3052ccb25bd0800000000004099c25e03c2380000000000d9241830b0c88 <|
  consChunk 288 0x80000000000dec46298722878000000000062106011ccba080000000001677aec5a05490 <|
  consChunk 288 0x800000000002bc146ad1df448000000000071f130d4369c480000000000d539199bae9a8 <|
  consChunk 288 0x8000000000000022976374c380000000000dd35a2299b65d8000000000057f68d26ad586 <|
  0x8000000000011d8d0c9bc40b8000000000008f18a6c066d38000000000000000570616d6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `661` pass. -/
theorem node0661_first : firstCheck 661 node0661 = true := by
  cega

/-- The fields `13` to `24` of the node `661` pass. -/
theorem node0661_second : fieldsCheck 13 12 661 node0661 = true := by
  cega

/-- The stored value of the node `662`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0662 : ℕ :=
  consChunk 288 0x80000000000001ee27c7ab5f80000000000002ae082f4e8880000000000002ee7fcea56f <|
  consChunk 288 0x800000000000018f1c1a26417fffffffffffffd5c9195206800000000000018b21b73c1c <|
  consChunk 288 0x80000000000000a9cd96fd3d7fffffffffffffab4899f36180000000000000486447fb22 <|
  consChunk 288 0x7ffffffffffffff8c61875de7fffffffffffffc173d80cab800000000000010456687ffc <|
  consChunk 288 0x7fffffffffffffc1924b34eb7fffffffffffffe96e15214c7fffffffffffff35e6f77ae2 <|
  consChunk 288 0x7fffffffffffff6bf7d8e6c380000000000000459b2c1a827fffffffffffffdbf0801bcf <|
  consChunk 288 0x7fffffffffffff8b6fa617db7fffffffffffffa759f6000e7ffffffffffffffc08f933ae <|
  consChunk 288 0x7fffffffffffffbb9f93c0b1800000000000001716bdd0588000000000000024b9ac870d <|
  consChunk 288 0x80000000006a2a8f4ae69c638000000003b290f91d1f8aeb7fffffffffffff8fc6975cd3 <|
  consChunk 288 0x80000000000666792d143c748000000000d7f983e25754ae8000000000a873dc16bb0647 <|
  consChunk 288 0x80000000000ec55aa26aaee480000000000f09a029aeb99b80000000006f180327d11f13 <|
  consChunk 288 0x80000000000711f11c6f369880000000003508aeb2a84012800000000026dfed6ee7cfd4 <|
  consChunk 288 0x800000000001581e0c731a6980000000002f6b40d74cd8dd8000000000013cdd2edba280 <|
  consChunk 288 0x80000000000c5b735eea0cf1800000000004196a4a6074bd80000000000e3de42d53c304 <|
  consChunk 288 0x80000000000eb1458434696f80000000000625d831e52662800000000015686938234542 <|
  consChunk 288 0x800000000002df0e18f0404d800000000007061ff9e629c680000000000d2ac17c0dda75 <|
  consChunk 288 0x8000000000000023594bfe9e80000000000da8b57ed07719800000000005aa66ad3f573d <|
  0x8000000000011da4f191d3868000000000008f1852af6eb2800000000000000057f4c7d5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `662` pass. -/
theorem node0662_first : firstCheck 662 node0662 = true := by
  cega

/-- The fields `13` to `24` of the node `662` pass. -/
theorem node0662_second : fieldsCheck 13 12 662 node0662 = true := by
  cega

/-- The stored value of the node `663`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0663 : ℕ :=
  consChunk 288 0x80000000000001f07613a41480000000000002bbd0791e9480000000000002f1ae3e0c3a <|
  consChunk 288 0x80000000000001928c18e54e7fffffffffffffcefe9cf5bf800000000000018fbb3ad0b4 <|
  consChunk 288 0x80000000000000a672b66a5a7fffffffffffffa99386459a800000000000004ded34fd6f <|
  consChunk 288 0x7ffffffffffffff5946893a77fffffffffffffc63ed3caaf800000000000010a25691822 <|
  consChunk 288 0x7fffffffffffffbb19ad7fa27fffffffffffffe97195e1807fffffffffffff351ab1bd84 <|
  consChunk 288 0x7fffffffffffff6e28111db98000000000000045fadfe2c87fffffffffffffd938f3a01c <|
  consChunk 288 0x7fffffffffffff8b1e198b3f7fffffffffffffa1f7d3b0fb7ffffffffffffffb23b00d00 <|
  consChunk 288 0x7fffffffffffffba1233bf07800000000000001c33dcfc3680000000000000214119b3ff <|
  consChunk 288 0x80000000006beaa873a0aeae8000000003b1f6ec529a06ac7fffffffffffff8f75cd4162 <|
  consChunk 288 0x800000000006336d38154fb48000000000d9b40beb4558f88000000000a6199b61b6b2d1 <|
  consChunk 288 0x80000000000f0349a094b18e800000000010213d795651a380000000006e803bf8523f52 <|
  consChunk 288 0x800000000006c9f9fef9fa2180000000003634746b22f08a8000000000255ae37001f2a3 <|
  consChunk 288 0x80000000000155cca27f681f80000000002ee7c9b0611da48000000000015f527df9945c <|
  consChunk 288 0x80000000000c83e84307e77b8000000000042b33345751f480000000000ef5bf9a2ed6d0 <|
  consChunk 288 0x80000000000f771de9b6b2668000000000062af1d06dada9800000000014558dfeb9a64a <|
  consChunk 288 0x8000000000030ccc45dde826800000000006f13e7c2957b280000000000cfa61f6407ecf <|
  consChunk 288 0x80000000000000241ff694c280000000000d73f7daa2e5dd800000000005d1907e39053b <|
  0x8000000000011dbd109111258000000000008f184c967357800000000000000058e4ac83

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `663` pass. -/
theorem node0663_first : firstCheck 663 node0663 = true := by
  cega

/-- The fields `13` to `24` of the node `663` pass. -/
theorem node0663_second : fieldsCheck 13 12 663 node0663 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
