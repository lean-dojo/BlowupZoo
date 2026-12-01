/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0896
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7264` to `7271` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7264` to `7271`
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

* `node7264` to `node7271`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7264_first`, `_second` to `node7271_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7264`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7264 : ℕ :=
  consChunk 288 0x7fffffffffff8f95431c89e27ffffffffffed2780e48366a800000000000e788711f8005 <|
  consChunk 288 0x7fffffffffffcc201acf5ff480000000000061b495007e128000000000004a4a4f81f3e7 <|
  consChunk 288 0x8000000000002f4c9ffedd027fffffffffffe6c84a24fd8e80000000000024c0143c3793 <|
  consChunk 288 0x7ffffffffffff42472ba1d0c800000000000149df5d3c22f7fffffffffffebf49bd1b15b <|
  consChunk 288 0x800000000000080c173478d18000000000000a4cfa545be57fffffffffffe9c78286cee0 <|
  consChunk 288 0x800000000000052dea75e19e7ffffffffffff14f3095e9a47ffffffffffffaf5b921f5fe <|
  consChunk 288 0x80000000000002894201bd0e7ffffffffffff3f89eb6262c80000000000004c3f881f7b2 <|
  consChunk 288 0x800000000000089859aeede180000000000005e6bb24dbe6800000000000069a802e931a <|
  consChunk 288 0x8000000679f9814ce421f5ab8000000402c465587a02548e80000000000001dbc90b7dfb <|
  consChunk 288 0x80000000c58723c534e1775480000000c5d24306b5548c5f80000001bfcc09756a510d21 <|
  consChunk 288 0x800000000a7cc5ac42ae5da9800000003582e8ed58ad0dfb800000005697aa0b86f8c122 <|
  consChunk 288 0x800000000d2cd4b8bc83b51380000000115ceef3ba802035800000002d06f20cfc58e04d <|
  consChunk 288 0x800000000381c82191543fa780000000087794c60727a6558000000004057549a726c53c <|
  consChunk 288 0x8000000004ef67bb169b0ffb80000000004efce2864cd6638000000003f3f13fc5e48a7a <|
  consChunk 288 0x800000000266ca21928a3210800000000190fb8ed7a829c08000000001281a93407aeece <|
  consChunk 288 0x8000000000526bd1ee9b82a78000000001eeaeeef19b8fd780000000007bed0b7ecd91f0 <|
  consChunk 288 0x80000000000001fccbae746780000000002cae92e5dd2a67800000000165391b117998b1 <|
  0x800000000011e368659a92a2800000000011dbad2883aa3380000000000000010df719ca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7264` pass. -/
theorem node7264_first : firstCheck 7264 node7264 = true := by
  cega

/-- The fields `13` to `24` of the node `7264` pass. -/
theorem node7264_second : fieldsCheck 13 12 7264 node7264 = true := by
  cega

/-- The stored value of the node `7265`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7265 : ℕ :=
  consChunk 288 0x7fffffffffff926b0494b7827ffffffffffeda602408b9da800000000000e1a5218de40b <|
  consChunk 288 0x7fffffffffffcd2e7d7f76338000000000005f0c01e69a99800000000000481e9bf88f30 <|
  consChunk 288 0x8000000000002e2642b499d77fffffffffffe77c035407fd800000000000236c3a856748 <|
  consChunk 288 0x7ffffffffffff48f1e887ec580000000000013be3011cb887fffffffffffec48ac94b7e8 <|
  consChunk 288 0x80000000000007ebaeeb7c6f8000000000000a0204790d957fffffffffffea22205a5ef3 <|
  consChunk 288 0x80000000000004cf303c565b7ffffffffffff1d32978004b7ffffffffffffb14db9f15f1 <|
  consChunk 288 0x8000000000000241e077c6fe7ffffffffffff420338a5c0180000000000004af2a834d30 <|
  consChunk 288 0x8000000000000852a137ee1280000000000005e2c2fa502a80000000000006689b6f157b <|
  consChunk 288 0x80000006777852b6154c0a6f800000040105e3ace9fe0e5080000000000001a5cb395858 <|
  consChunk 288 0x80000000c5ba6d32515dc79c80000000c6588a3b37f7860380000001c1a6161bd8854be8 <|
  consChunk 288 0x800000000a728358076d46bc800000003581e6ef59eefd438000000056fef1dfd97a654b <|
  consChunk 288 0x800000000d1978548f90ab2c80000000116f747df0d5571d800000002d377c5771db8acd <|
  consChunk 288 0x800000000383914dbde4a23380000000088bcba41d2bb02d800000000407860a78929603 <|
  consChunk 288 0x8000000004e9e82fb026fb2080000000004fc383e10908ab8000000003f759990777212c <|
  consChunk 288 0x80000000026fe8a3024741358000000001914f9e52a616328000000001250e1e63c3740f <|
  consChunk 288 0x800000000053a7954bfb9da08000000001ef0a5912d138f980000000007a7696df96c97f <|
  consChunk 288 0x80000000000001eed6425a8680000000002c2d185d2ece1e8000000001629b057464cd05 <|
  0x800000000011ec4eb8376080800000000011e61d789aee9d800000000000000108c5d9d8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7265` pass. -/
theorem node7265_first : firstCheck 7265 node7265 = true := by
  cega

/-- The fields `13` to `24` of the node `7265` pass. -/
theorem node7265_second : fieldsCheck 13 12 7265 node7265 = true := by
  cega

/-- The stored value of the node `7266`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7266 : ℕ :=
  consChunk 288 0x7fffffffffff95422e1614e97ffffffffffee236096c57f6800000000000dbd87f8d7ded <|
  consChunk 288 0x7fffffffffffce3fca9f68448000000000005c682611cc9580000000000045f5ee55d96d <|
  consChunk 288 0x8000000000002cfee5edc2407fffffffffffe82f1aff847a800000000000221e10b7ab61 <|
  consChunk 288 0x7ffffffffffff4fa11a80a9780000000000012e3c9c5212b7fffffffffffec9da1bcbc8f <|
  consChunk 288 0x80000000000007cc43aee8e280000000000009b7575598577fffffffffffea805ee9d675 <|
  consChunk 288 0x800000000000047262428d4b7ffffffffffff2548595e22b7ffffffffffffb351db14ee3 <|
  consChunk 288 0x80000000000001fc54bf81757ffffffffffff44b7f97a3c68000000000000499fc0a1f3d <|
  consChunk 288 0x800000000000080c7968dfca80000000000005db7a44052080000000000006393f417d17 <|
  consChunk 288 0x8000000674a87bdcf665a2b880000003ff2833d6ccc1e3b1800000000000016ff0f5aa47 <|
  consChunk 288 0x80000000c5e3da759e9bf3fc80000000c6d9be0cb566856b80000001c37e2f00ae0e3e78 <|
  consChunk 288 0x800000000a67e58df14e3ed480000000357f060aaecc41648000000057672f31c00446e6 <|
  consChunk 288 0x800000000d05a838a20c64fe800000001182b2e101507018800000002d659804a6eff267 <|
  consChunk 288 0x8000000003853f98ddeefc8f80000000089fa6435ccc9bad800000000409434d1d479943 <|
  consChunk 288 0x8000000004e44afa06579a84800000000050769cf875d3308000000003fb0646834346ac <|
  consChunk 288 0x800000000278de4a0ee30a95800000000191ad101b36c9d5800000000121e15d6de9d211 <|
  consChunk 288 0x800000000054d35b154488b78000000001ef8b3077993615800000000078f807f1e05d03 <|
  consChunk 288 0x80000000000001e142426daa80000000002bab11e1c122df80000000015fcf93f0ae43b6 <|
  0x800000000011f3c1dc74add8800000000011ef0c939c300c800000000000000103a31cae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7266` pass. -/
theorem node7266_first : firstCheck 7266 node7266 = true := by
  cega

/-- The fields `13` to `24` of the node `7266` pass. -/
theorem node7266_second : fieldsCheck 13 12 7266 node7266 = true := by
  cega

/-- The stored value of the node `7267`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7267 : ℕ :=
  consChunk 288 0x7fffffffffff9818e3d4c0667ffffffffffee9f6f7ff49ef800000000000d623ce73912c <|
  consChunk 288 0x7fffffffffffcf532c97d5f880000000000059ca161b497280000000000043d15cdaa800 <|
  consChunk 288 0x8000000000002bd732473eb77fffffffffffe8e13af112d080000000000020d5ff9cb115 <|
  consChunk 288 0x7ffffffffffff564ff781c95800000000000120ef166cbea7fffffffffffecf33da58b8f <|
  consChunk 288 0x80000000000007adcb61e63d800000000000096d1e99b5567fffffffffffeae1e313d2b4 <|
  consChunk 288 0x8000000000000417af0ab6e07ffffffffffff2d31a4dee157ffffffffffffb5662ea360d <|
  consChunk 288 0x80000000000001b8bc702f047ffffffffffff47a45ea73e3800000000000048485e7c246 <|
  consChunk 288 0x80000000000007c62a28816c80000000000005d10508f9f8800000000000060c54f2f693 <|
  consChunk 288 0x80000006718b6af47563ba9680000003fd2c984551288003800000000000013a679a3a2c <|
  consChunk 288 0x80000000c6035c86b02c0a5980000000c755947a7cc19e9180000001c552c5ff43a0f641 <|
  consChunk 288 0x800000000a5cec57687c749780000000357a49e16881bb6e8000000057d004bbda5a4e42 <|
  consChunk 288 0x800000000cf16d5a7be72dab8000000011969b2ea5483f34800000002d91282da9d0960b <|
  consChunk 288 0x800000000386d191ab2b92378000000008b314103aac407980000000040aaab5051b354f <|
  consChunk 288 0x8000000004de9360ff8fb66b800000000051160411c1ae798000000003fef6c37cacab8b <|
  consChunk 288 0x800000000281a1d8e1d102ea800000000192127300245ae880000000011e9768c0fdf152 <|
  consChunk 288 0x800000000055ed23c7c5e7338000000001f031deafaea71b80000000007772e82e97393a <|
  consChunk 288 0x80000000000001d40d66817b80000000002b29f3c3608e0080000000015cd8f9e8e411f5 <|
  0x800000000011f9ceb771adc7800000000011f687b9cb006b8000000000000000fe8f29c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7267` pass. -/
theorem node7267_first : firstCheck 7267 node7267 = true := by
  cega

/-- The fields `13` to `24` of the node `7267` pass. -/
theorem node7267_second : fieldsCheck 13 12 7267 node7267 = true := by
  cega

/-- The stored value of the node `7268`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7268 : ℕ :=
  consChunk 288 0x7fffffffffff9aed7198fb357ffffffffffef1a06c3f36ec800000000000d088290fb7f3 <|
  consChunk 288 0x7fffffffffffd067defafbbd8000000000005732ccd3355c80000000000041b1e3ca6d74 <|
  consChunk 288 0x8000000000002aafc33ff19e7fffffffffffe992144b37f18000000000001f946227af47 <|
  consChunk 288 0x7ffffffffffff5cfa15851c7800000000000113fccdc9ddf7fffffffffffed49491535b6 <|
  consChunk 288 0x80000000000007903a20cf568000000000000923824ddfb67fffffffffffeb4655f688e7 <|
  consChunk 288 0x80000000000003bf3fe92c197ffffffffffff34ec31e8ce57ffffffffffffb788ed88b4f <|
  consChunk 288 0x800000000000017732627be17ffffffffffff4ac4a24278f800000000000046edef2e08b <|
  consChunk 288 0x800000000000077ff6b8400080000000000005c38908960680000000000005e1c3b26d46 <|
  consChunk 288 0x800000066e22b0c5d2fa911f80000003fb14534db68c0c6080000000000001055a4569a9 <|
  consChunk 288 0x80000000c618ebfb6275d4f580000000c7cbcdbc326c195780000001c72270081358f4b8 <|
  consChunk 288 0x800000000a51982b6b05828c800000003573b778c2401cef8000000058391c1ad2c933b8 <|
  consChunk 288 0x800000000cdcd09c422b37338000000011ab1f393223a1b8800000002dba1316e0aa02b5 <|
  consChunk 288 0x8000000003884606f312ed5f8000000008c6054b39b0094280000000040bba633f106dea <|
  consChunk 288 0x8000000004d8c4b13c31481f800000000051a1abbf9ab1238000000004032a7d657e407f <|
  consChunk 288 0x80000000028a2a6eb6f6693a8000000001927e78a300c50080000000011b3353648a0d12 <|
  consChunk 288 0x800000000056f31f3f007f8e8000000001f0fec16f53f702800000000075e8a36c70938b <|
  consChunk 288 0x80000000000001c7356d855b80000000002aab27306d46bd800000000159b9b417a4535b <|
  0x800000000011fe81f1342633800000000011fc9becc2fa3d8000000000000000f9aa6c45

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7268` pass. -/
theorem node7268_first : firstCheck 7268 node7268 = true := by
  cega

/-- The fields `13` to `24` of the node `7268` pass. -/
theorem node7268_second : fieldsCheck 13 12 7268 node7268 = true := by
  cega

/-- The stored value of the node `7269`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7269 : ℕ :=
  consChunk 288 0x7fffffffffff9dbe46ffe0c07ffffffffffef930205ed44b800000000000cb0685cc34ae <|
  consChunk 288 0x7fffffffffffd17d2c402a9d80000000000054a32e143ab78000000000003f9868637369 <|
  consChunk 288 0x800000000000298928fca8eb7fffffffffffea415ebfb7be8000000000001e59878f9e34 <|
  consChunk 288 0x7ffffffffffff639b5e5285180000000000010767ad968b57fffffffffffed9f91c35ee3 <|
  consChunk 288 0x800000000000077383259f7980000000000008daa6f846527fffffffffffebad64204f67 <|
  consChunk 288 0x800000000000036939a8bfac7ffffffffffff3c760f4f9207ffffffffffffb9b856ed464 <|
  consChunk 288 0x8000000000000137ce77d5097ffffffffffff4e1502fdb4a80000000000004591c1d1335 <|
  consChunk 288 0x800000000000073a1dd6a98080000000000005b32d3ee29280000000000005b971255bf2 <|
  consChunk 288 0x800000066a7006fbed2c61dc80000003f8e0ae488666c1d880000000000000d0f1f51df3 <|
  consChunk 288 0x80000000c6248b4fc3fde8f780000000c83c360ad6d3c44980000001c8ebe72b111e38f9 <|
  consChunk 288 0x800000000a45ea1cca8eaf7980000000356b5604882bfd128000000058a226f304443241 <|
  consChunk 288 0x800000000cc7db1a6f008bb98000000011c031f5e33a83f0800000002de0431a0a8a970a <|
  consChunk 288 0x8000000003899c02de1cba438000000008d86b59f782394e80000000040c710c636b259b <|
  consChunk 288 0x8000000004d2e250a1aa7c04800000000052199a424b3dd3800000000407a0eb7304a0de <|
  consChunk 288 0x8000000002926fa812db783a800000000192eff4f4c24a88800000000117b8319c6e9b22 <|
  consChunk 288 0x800000000057e3a6e08b39698000000001f1f232cb01aacc8000000000745a84144e4a9a <|
  consChunk 288 0x80000000000001bab81dc57a80000000002a3008dc1d91cd8000000001567484a1629238 <|
  0x80000000001201e7f289f8658000000000120155ed58b4978000000000000000f4f0a915

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7269` pass. -/
theorem node7269_first : firstCheck 7269 node7269 = true := by
  cega

/-- The fields `13` to `24` of the node `7269` pass. -/
theorem node7269_second : fieldsCheck 13 12 7269 node7269 = true := by
  cega

/-- The stored value of the node `7270`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7270 : ℕ :=
  consChunk 288 0x7fffffffffffa089f3dd18fb7fffffffffff00a4073c0a21800000000000c59fbaa91bbb <|
  consChunk 288 0x7fffffffffffd2926b97264b800000000000521c097aeeab8000000000003d85bbb72322 <|
  consChunk 288 0x8000000000002863e9f9ddad7fffffffffffeaeed7cb80428000000000001d25b550a394 <|
  consChunk 288 0x7ffffffffffff6a3003a1a548000000000000fb3142d6bdc7fffffffffffedf5e8f32316 <|
  consChunk 288 0x8000000000000757999e7e8c8000000000000892adc1c8097fffffffffffec16bcc9acb7 <|
  consChunk 288 0x8000000000000315bd2aef787ffffffffffff43cd982187d7ffffffffffffbbf2b649c99 <|
  consChunk 288 0x80000000000000faa56807c77ffffffffffff5191bfc38b58000000000000443508846b9 <|
  consChunk 288 0x80000000000006f4d9e5395880000000000005a0196ca81d800000000000059341f3cbaa <|
  consChunk 288 0x8000000666755431f8c6c6a280000003f692fe740bcc8b05800000000000009d55a1d491 <|
  consChunk 288 0x80000000c62648929562493c80000000c8a6a6b2ed747efb80000001caae0b806c3bb860 <|
  consChunk 288 0x800000000a39e3feea849b418000000035612f675434dd5d80000000590adfb9aec4e229 <|
  consChunk 288 0x800000000cb2965cfb1a53888000000011d5c7c8567f138a800000002e03a75a9d9f7480 <|
  consChunk 288 0x80000000038ad2c5c47203608000000008ea390d0e2157af80000000040cce081d8fc4dc <|
  consChunk 288 0x8000000004ccefcb84d6697c8000000000527de13f7dc71880000000040c599ff083a476 <|
  consChunk 288 0x80000000029a69bb1677eca480000000019365dcc8440936800000000114291a9029b18c <|
  consChunk 288 0x800000000058bd36fb058a0b8000000001f30c8ea9c39208800000000072c9b1c4267d7e <|
  consChunk 288 0x80000000000001ae93452825800000000029b9e69cd9279d8000000001530c6dae06b089 <|
  0x800000000012040ce21350bb80000000001204c238a3c6a28000000000000000f043b329

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7270` pass. -/
theorem node7270_first : firstCheck 7270 node7270 = true := by
  cega

/-- The fields `13` to `24` of the node `7270` pass. -/
theorem node7270_second : fieldsCheck 13 12 7270 node7270 = true := by
  cega

/-- The stored value of the node `7271`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7271 : ℕ :=
  consChunk 288 0x7fffffffffffa34f2528e9fa7fffffffffff07fa47f23542800000000000c05480a8e852 <|
  consChunk 288 0x7fffffffffffd3a6ff26981f8000000000004f9e1ca887c58000000000003b7a9d042b1d <|
  consChunk 288 0x8000000000002740846636a97fffffffffffeb9a4212d8498000000000001bf928cb3639 <|
  consChunk 288 0x7ffffffffffff70b475932688000000000000ef5acd687a07fffffffffffee4c225c970a <|
  consChunk 288 0x800000000000073c7153193a800000000000084bb49c046e7fffffffffffec821142b496 <|
  consChunk 288 0x80000000000002c4e7e8b3e87ffffffffffff4af16a95b0d7ffffffffffffbe366819deb <|
  consChunk 288 0x80000000000000bfc8a37cb27ffffffffffff55371526464800000000000042d8d9ca313 <|
  consChunk 288 0x80000000000006b0610a5995800000000000058a75b236c7800000000000056f1a3e5b55 <|
  consChunk 288 0x800000066234ab9d38ae3e3d80000003f42ca64d59a4dbc1800000000000006aaa4e7e24 <|
  consChunk 288 0x80000000c61e3de2ac7db0d780000000c90b05f978e3001c80000001cc67e221c296b4d1 <|
  consChunk 288 0x800000000a2d88749b865e8380000000355550400a53d67280000000597309d634814e4d <|
  consChunk 288 0x800000000c9d0c5f0fe3e7998000000011ebd6a15b34246a800000002e24340c883d29ea <|
  consChunk 288 0x80000000038be9c08938bbe58000000008fb62c8e4a692a480000000040cd1542ac4cbe1 <|
  consChunk 288 0x8000000004c6f0d703bd5b02800000000052ce979baaeb9a800000000411544e8c902ce6 <|
  consChunk 288 0x8000000002a2118a16157ae9800000000193df43513f812f8000000001108923b4c5f247 <|
  consChunk 288 0x8000000000597e697e852c018000000001f44e33e404995980000000007137326dc1aba0 <|
  consChunk 288 0x80000000000001a2c4b9674480000000002949fbdb19178580000000014f84a98947b691 <|
  0x80000000001204fca109d43780000000001206ed04c62c098000000000000000eba3cfda

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7271` pass. -/
theorem node7271_first : firstCheck 7271 node7271 = true := by
  cega

/-- The fields `13` to `24` of the node `7271` pass. -/
theorem node7271_second : fieldsCheck 13 12 7271 node7271 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
