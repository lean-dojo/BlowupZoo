/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0096
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `864` to `871` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `864` to `871`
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

* `node0864` to `node0871`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0864_first`, `_second` to `node0871_first`, `_second`: the two tests of a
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

/-- The stored value of the node `864`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0864 : ℕ :=
  consChunk 288 0x80000000000040b95b3a4296800000000000bcc4649fb2997fffffffffff049f452e55fe <|
  consChunk 288 0x800000000000321590671c167fffffffffffd7c125c120dd7fffffffffffc8c19b64fe80 <|
  consChunk 288 0x7fffffffffffdb220f124ce380000000000010304b8dd6ec7ffffffffffff8b2612c5a43 <|
  consChunk 288 0x8000000000000e2e9727d81f7ffffffffffff4fe66657c53800000000000078091b235a7 <|
  consChunk 288 0x80000000000002a98f7482a07ffffffffffff86da4e92d1e8000000000000de91b6d3f91 <|
  consChunk 288 0x7ffffffffffff565f68f022f8000000000000d34cced058e800000000000023b5de5324c <|
  consChunk 288 0x7ffffffffffffa7729348d528000000000000072ad39096d7ffffffffffffcd992e3b3d8 <|
  consChunk 288 0x7ffffffffffff9a0ef4f36d780000000000002c5e6a356f27ffffffffffffa6c4eb0b382 <|
  consChunk 288 0x800000000307c0cc26b667aa80000000047858ad7d710d1a7ffffffffffffea1fd3ee23b <|
  consChunk 288 0x800000000032ba43c96dae0480000000001e3e015476fbe48000000000da8fa933b1be10 <|
  consChunk 288 0x800000000033aa73a68f0ccb800000000092f09123ebbb1380000000008a8b610da4ab29 <|
  consChunk 288 0x80000000000a6eb3cf3bfef1800000000032731af5822c7a80000000007b95692e9c2403 <|
  consChunk 288 0x800000000000f877695a3faf80000000000bdfebc42b6d29800000000011c8ed0bda13e3 <|
  consChunk 288 0x8000000000111af31de6abed800000000002878e7ec7d486800000000028c4d8b36804b6 <|
  consChunk 288 0x80000000000c6d42502731dc80000000000a369e7bf8a2b380000000001d6274b0b7b8da <|
  consChunk 288 0x80000000000898f4539b990880000000000e6310a9b7a2ac80000000000a8677d61d6802 <|
  consChunk 288 0x80000000000017b00d24561180000000000464244d112cf180000000001205d2a0d5c666 <|
  0x800000000000e2dc7c1d43108000000000030253e3720aa1800000000000000461b322d3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `864` pass. -/
theorem node0864_first : firstCheck 864 node0864 = true := by
  cega

/-- The fields `13` to `24` of the node `864` pass. -/
theorem node0864_second : fieldsCheck 13 12 864 node0864 = true := by
  cega

/-- The stored value of the node `865`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0865 : ℕ :=
  consChunk 288 0x80000000000042bc1fd4764e800000000000c202da9b370d7ffffffffffefd3ae7f6295b <|
  consChunk 288 0x800000000000334d04ce04db7fffffffffffd657fe7f3a8f7fffffffffffc762cc26379b <|
  consChunk 288 0x7fffffffffffd9f047df5a5a80000000000010882c8cb23d7ffffffffffff85f41aadbbd <|
  consChunk 288 0x8000000000000ebf0e9476897ffffffffffff44dc7ad20828000000000000764a859cdc1 <|
  consChunk 288 0x80000000000002a07788676a7ffffffffffff827c75fb72f8000000000000de08f36b58c <|
  consChunk 288 0x7ffffffffffff51035a6d1ba8000000000000db4320df9298000000000000213373f1ef5 <|
  consChunk 288 0x7ffffffffffffa6e8a31a031800000000000001b51ae6d077ffffffffffffcaa5de2dfe9 <|
  consChunk 288 0x7ffffffffffff9a910cb8236800000000000030f9e7924e67ffffffffffff9fb024c8ad9 <|
  consChunk 288 0x8000000003013f26c959ce3680000000046b3b7ba8b697607ffffffffffffeea35e4ad33 <|
  consChunk 288 0x80000000002fb0a7df48434f80000000001f4f99f8d4df7e8000000000db6641c97337ae <|
  consChunk 288 0x800000000033d858a3fbe2cf8000000000906368c5a38f11800000000085b11dc6adf3c4 <|
  consChunk 288 0x80000000000a68619201667c800000000034f0e00d0c9c3a80000000007cd1634264a920 <|
  consChunk 288 0x800000000000fe055fd4412d80000000000a6bd3c207bd9780000000001240d182d4ab61 <|
  consChunk 288 0x8000000000113d1552f5f4b280000000000223fe32d90d8a800000000027de059ac20962 <|
  consChunk 288 0x80000000000d765061370da880000000000a0be49ab0a65680000000001d5f778fa0eefc <|
  consChunk 288 0x8000000000090df6df2af01c80000000000e48da3afae1f2800000000009e3b37a1db62e <|
  consChunk 288 0x800000000000185de26ed22c800000000003ee5b8a002383800000000011c2cf2f2a7dbb <|
  0x800000000000e1c7de2cb4e48000000000030e8d273133d580000000000000047777b432

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `865` pass. -/
theorem node0865_first : firstCheck 865 node0865 = true := by
  cega

/-- The fields `13` to `24` of the node `865` pass. -/
theorem node0865_second : fieldsCheck 13 12 865 node0865 = true := by
  cega

/-- The stored value of the node `866`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0866 : ℕ :=
  consChunk 288 0x80000000000044cb3e7a9296800000000000c77bd92bdefd7ffffffffffef5a2776f6faa <|
  consChunk 288 0x80000000000034887dcd6f3c7fffffffffffd4de3363ec537fffffffffffc5f6fe693e16 <|
  consChunk 288 0x7fffffffffffd8b9adaa67a680000000000010e336a5f4d57ffffffffffff801a060e27b <|
  consChunk 288 0x8000000000000f51243f22517ffffffffffff3946cf091ba800000000000074a925b35c8 <|
  consChunk 288 0x8000000000000290709f5ef27ffffffffffff7dfd15621258000000000000dd36b38d8ff <|
  consChunk 288 0x7ffffffffffff4bdce7ffa738000000000000e36b4808ada80000000000001e740ef6e5f <|
  consChunk 288 0x7ffffffffffffa6a293142f37fffffffffffffc290d507887ffffffffffffc795198fce7 <|
  consChunk 288 0x7ffffffffffff9b5c266370b800000000000035834c1bffb7ffffffffffff9837d87aedc <|
  consChunk 288 0x8000000002fa6999e25f686080000000045dba92997f11c27fffffffffffff36c61a5b00 <|
  consChunk 288 0x80000000002cc735006313e7800000000020667dde511c178000000000dc12e1a94fba2a <|
  consChunk 288 0x800000000034019a994751f280000000008dae2ed89d26a5800000000080d7a10ac4876e <|
  consChunk 288 0x80000000000a810cf39a171a800000000037663af5c760ac80000000007dda64d28b0f74 <|
  consChunk 288 0x800000000001038bc1e8078080000000000918c630eb88c8800000000012aba37c4777c1 <|
  consChunk 288 0x8000000000115c78317fdbfa800000000001ca4cf7ec1e41800000000026dbeb7472c1b7 <|
  consChunk 288 0x80000000000e89f59e53adb4800000000009e0d9f45bc30e80000000001d3e9102fff27f <|
  consChunk 288 0x8000000000097b422f1e1ebc80000000000e39d199c46f938000000000093d579c52a96f <|
  consChunk 288 0x8000000000001911ceb9fb3f8000000000038ce436b1d5288000000000117e5679ec76a1 <|
  0x800000000000e0a1d36daa608000000000031add6708784e80000000000000048d611f72

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `866` pass. -/
theorem node0866_first : firstCheck 866 node0866 = true := by
  cega

/-- The fields `13` to `24` of the node `866` pass. -/
theorem node0866_second : fieldsCheck 13 12 866 node0866 = true := by
  cega

/-- The stored value of the node `867`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0867 : ℕ :=
  consChunk 288 0x80000000000046e6c0a8b3cb800000000000cd31b84e6d2f7ffffffffffeedd4ec027031 <|
  consChunk 288 0x80000000000035c80d369fd57fffffffffffd3535a8799d77fffffffffffc47d8603e8ea <|
  consChunk 288 0x7fffffffffffd77e73fd6c4c800000000000114181feb34c7ffffffffffff798ea9ae714 <|
  consChunk 288 0x8000000000000fe49c28a0277ffffffffffff2d25346d3948000000000000732cd814817 <|
  consChunk 288 0x80000000000002790df8af457ffffffffffff795c2b64f018000000000000dc1ca324d2c <|
  consChunk 288 0x7ffffffffffff46f255e38058000000000000ebc292aebca80000000000001b78298f1bb <|
  consChunk 288 0x7ffffffffffffa6a30b6c8ae7fffffffffffff68e747299c7ffffffffffffc466cc0c696 <|
  consChunk 288 0x7ffffffffffff9c708ca5b33800000000000039f396486857ffffffffffff905dd9feff1 <|
  consChunk 288 0x8000000002f341d53de11c1080000000044fd90d4b22d9f37fffffffffffff877632eb04 <|
  consChunk 288 0x800000000029fe23dd972456800000000021815d443f4abc8000000000dc9527b4e55577 <|
  consChunk 288 0x8000000000342642abac51c080000000008ad37c6577761580000000007c01b64b92b429 <|
  consChunk 288 0x80000000000ab83adb524780800000000039d023ac43210380000000007eb0382f9d1509 <|
  consChunk 288 0x80000000000108fb48e2e6dd800000000007e7dfdfb757d280000000001308a88468fd8e <|
  consChunk 288 0x8000000000117856429f3e4e8000000000017ad2e3e871b3800000000025c08ffa04fe6c <|
  consChunk 288 0x80000000000fa4e9e830d16d800000000009b584d6c12bc180000000001d00745755e494 <|
  consChunk 288 0x800000000009df3e541f877380000000000e35fc3216489280000000000894d3324652ea <|
  consChunk 288 0x80000000000019cc023c84d08000000000033f8df9dbdf7680000000001139ca17c72dd0 <|
  0x800000000000df883f5b044b8000000000032743aaeef2118000000000000004a36d6efa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `867` pass. -/
theorem node0867_first : firstCheck 867 node0867 = true := by
  cega

/-- The fields `13` to `24` of the node `867` pass. -/
theorem node0867_second : fieldsCheck 13 12 867 node0867 = true := by
  cega

/-- The stored value of the node `868`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0868 : ℕ :=
  consChunk 288 0x800000000000490ea8cd970d800000000000d326cc6406ea7ffffffffffee5d14c5771e6 <|
  consChunk 288 0x800000000000370bc6421a077fffffffffffd1b71128eac77fffffffffffc2f5b53e971c <|
  consChunk 288 0x7fffffffffffd63ed0e79c7380000000000011a324a3be9b7ffffffffffff724908b5abf <|
  consChunk 288 0x8000000000001079385058a47ffffffffffff2077f55dc55800000000000071ddacf29e8 <|
  consChunk 288 0x8000000000000259e739841f7ffffffffffff7499c476a118000000000000dabce73337a <|
  consChunk 288 0x7ffffffffffff4249becc76f8000000000000f446139d7428000000000000184094192b5 <|
  consChunk 288 0x7ffffffffffffa6ec5d5557a7fffffffffffff0ed7ee07fb7ffffffffffffc11aee0b471 <|
  consChunk 288 0x7ffffffffffff9dce008436c80000000000003e43a8e0eaf7ffffffffffff88248d369ae <|
  consChunk 288 0x8000000002ebc952a8af56568000000004419af981d905117fffffffffffffdc05e03240 <|
  consChunk 288 0x800000000027557ab6ae0f438000000000229ed2e15dc04d8000000000dced1d84445f65 <|
  consChunk 288 0x8000000000344655a973edd6800000000087d5e5f68fa723800000000077323dd4f17c27 <|
  consChunk 288 0x80000000000b0d3d22f1702980000000003c2ba1be6baad180000000007f530fc866d619 <|
  consChunk 288 0x8000000000010e4567d5147a800000000006d9f3edf68036800000000013575087277c3c <|
  consChunk 288 0x8000000000118ff35bc7282c80000000000135ce20a7948d8000000000248e1d4153d931 <|
  consChunk 288 0x800000000010c3dc93437e0580000000000989ebe566304980000000001ca622c6e3d175 <|
  consChunk 288 0x80000000000a38836dbd342780000000000e3d2a58b8db32800000000007eb958fe1554e <|
  consChunk 288 0x8000000000001a8cac5bab2680000000000305eb7eba9050800000000010f672f941a810 <|
  0x800000000000deb845cb7f8080000000000333bee960eafe8000000000000004b99a926d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `868` pass. -/
theorem node0868_first : firstCheck 868 node0868 = true := by
  cega

/-- The fields `13` to `24` of the node `868` pass. -/
theorem node0868_second : fieldsCheck 13 12 868 node0868 = true := by
  cega

/-- The stored value of the node `869`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0869 : ℕ :=
  consChunk 288 0x8000000000004b42f28a6e94800000000000d95d61b474247ffffffffffedd96ae2410e3 <|
  consChunk 288 0x8000000000003853bd4e055a7fffffffffffd008fc4dd00d7fffffffffffc15ede69789d <|
  consChunk 288 0x7fffffffffffd4fafca1567280000000000012083292b0227ffffffffffff6a4068c76cc <|
  consChunk 288 0x800000000000110eb90b46727ffffffffffff133fd3f4b88800000000000070c3d5bdf15 <|
  consChunk 288 0x8000000000000232993b11977ffffffffffff6fb5faf67b28000000000000d91a182f655 <|
  consChunk 288 0x7ffffffffffff3de9095d0c68000000000000fcf2a7d36b5800000000000014ce7521110 <|
  consChunk 288 0x7ffffffffffffa7807bf937f7ffffffffffffeb4eb07a7467ffffffffffffbdb185f4085 <|
  consChunk 288 0x7ffffffffffff9f73b933c9e8000000000000426c58f6d407ffffffffffff7f8ee1f76bc <|
  consChunk 288 0x8000000002e40187c6b8d79d800000000433053fe27b020b80000000000000342ca9d1c8 <|
  consChunk 288 0x800000000024cd1639aa4274800000000023bd6b238a09878000000000dd1b2cdadf97ce <|
  consChunk 288 0x80000000003461d5fd96e921800000000084b803f6cfa18d8000000000726c1b09be0aef <|
  consChunk 288 0x80000000000b7f384c050b6280000000003e75d7cac1c36980000000007fc37c7409c81d <|
  consChunk 288 0x800000000001135c58d4d4d7800000000005ef899e7a00f080000000001397348f49d351 <|
  consChunk 288 0x800000000011a29f34975c1b800000000000fb63ac7165b780000000002346de105c5b40 <|
  consChunk 288 0x800000000011e38092c68d558000000000095e1613aa95fa80000000001c30e407f74baf <|
  consChunk 288 0x80000000000a85dd55f28c1880000000000e4efa896031e0800000000007430a8d5bea68 <|
  consChunk 288 0x8000000000001b53fb63f434800000000002df5568689840800000000010b57cb79982ad <|
  0x800000000000dde2659c9112800000000003404e061288228000000000000004d006d75c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `869` pass. -/
theorem node0869_first : firstCheck 869 node0869 = true := by
  cega

/-- The fields `13` to `24` of the node `869` pass. -/
theorem node0869_second : fieldsCheck 13 12 869 node0869 = true := by
  cega

/-- The stored value of the node `870`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0870 : ℕ :=
  consChunk 288 0x8000000000004d8393659bc5800000000000dfd7b7aabeef7ffffffffffed524367c63fd <|
  consChunk 288 0x80000000000039a007b8a6887fffffffffffce48c91884bd7fffffffffffbfb85576b1d9 <|
  consChunk 288 0x7fffffffffffd3b330ffc56f8000000000001270bde54b467ffffffffffff616c6428f0d <|
  consChunk 288 0x80000000000011a4dd732a617ffffffffffff057e053515d80000000000006fe7934b782 <|
  consChunk 288 0x8000000000000202c6b5dd037ffffffffffff6ab0f7528558000000000000d7373ba4a18 <|
  consChunk 288 0x7ffffffffffff39d5dd8611c800000000000105c4fdc68438000000000000112347885e2 <|
  consChunk 288 0x7ffffffffffffa860f704e887ffffffffffffe5bad2602f17ffffffffffffba2aa9a48b0 <|
  consChunk 288 0x7ffffffffffffa16065a6631800000000000046667ccaa847ffffffffffff76a04db8efb <|
  consChunk 288 0x8000000002dbec26d1d0b6fd8000000004241d6f5759414e800000000000008f9a80439b <|
  consChunk 288 0x80000000002264b4a15aa402800000000024dbb08b76bf818000000000dd2007ce7d979a <|
  consChunk 288 0x80000000003478c707167ec08000000000817c7fa579eef080000000006db21dd9f24df4 <|
  consChunk 288 0x80000000000c0d28dc6e55db800000000040ac1271a90a8d800000000080025cec2ccadf <|
  consChunk 288 0x800000000001183328b40a2480000000000528dbac8ff890800000000013c813cd38a66e <|
  consChunk 288 0x800000000011afb75cab7dd6800000000000cba02efca7ce800000000021ed3b391a412f <|
  consChunk 288 0x80000000001300991f00e1b4800000000009320a9d3eb10a80000000001ba23d2cd7d6af <|
  consChunk 288 0x80000000000ac64dc1ee504d80000000000e6add7db4e20e8000000000069c96de587340 <|
  consChunk 288 0x8000000000001c221c3d3402800000000002caee84a9b0de80000000001077f1c7590aef <|
  0x800000000000dd06bb23f64d8000000000034cefd19ee49a8000000000000004e7038b20

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `870` pass. -/
theorem node0870_first : firstCheck 870 node0870 = true := by
  cega

/-- The fields `13` to `24` of the node `870` pass. -/
theorem node0870_second : fieldsCheck 13 12 870 node0870 = true := by
  cega

/-- The stored value of the node `871`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0871 : ℕ :=
  consChunk 288 0x8000000000004fd07baa49df800000000000e697fc10223a7ffffffffffecc791a19ce88 <|
  consChunk 288 0x8000000000003af0bbca4b157fffffffffffcc762cefef877fffffffffffbe0171805de8 <|
  consChunk 288 0x7fffffffffffd267a8d4c1ce80000000000012dcd70773807ffffffffffff57c4f952d4a <|
  consChunk 288 0x800000000000123b63ded8fd7fffffffffffef7342a2b32d80000000000006f512568c8b <|
  consChunk 288 0x80000000000001ca18ce10397ffffffffffff658af041f0d8000000000000d517bdc541b <|
  consChunk 288 0x7ffffffffffff36159a20ab080000000000010eb99d3964880000000000000d40d775afc <|
  consChunk 288 0x7ffffffffffffa98ef69d22c7ffffffffffffe03ae32c67a7ffffffffffffb6867fe668b <|
  consChunk 288 0x7ffffffffffffa3922f2144380000000000004a2afae0f487ffffffffffff6d5cc401548 <|
  consChunk 288 0x8000000002d38b5f3454fd7d800000000414e97752efac3680000000000000edf85d0bd8 <|
  consChunk 288 0x8000000000201c00880ef929800000000025f83acc8203578000000000dcfc8914e85eab <|
  consChunk 288 0x8000000000348b3134a7c23a80000000007e262084886b5f80000000006906ec115636cb <|
  consChunk 288 0x80000000000cb5e7ddb62001800000000042cbd8521fc73a80000000008010c9d48cb352 <|
  consChunk 288 0x8000000000011cbdc431f1ab80000000000485d99dcf137b800000000013e9cf99eb398b <|
  consChunk 288 0x800000000011b6a8a3acb597800000000000a678bf15a51f80000000002083b90666939e <|
  consChunk 288 0x80000000001418063711c3b080000000000905d1031a229b80000000001afbe6c106c123 <|
  consChunk 288 0x80000000000af90d0410520f80000000000e901ad43e74cb800000000005f994771b7be1 <|
  consChunk 288 0x8000000000001cf73a19e0eb800000000002c7a925f291038000000000103eb8a4d37882 <|
  0x800000000000dc2561bdb74080000000000359a309d8c0388000000000000004fe1efa9e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `871` pass. -/
theorem node0871_first : firstCheck 871 node0871 = true := by
  cega

/-- The fields `13` to `24` of the node `871` pass. -/
theorem node0871_second : fieldsCheck 13 12 871 node0871 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
