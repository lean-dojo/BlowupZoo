/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0527
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4312` to `4319` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4312` to `4319`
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

* `node4312` to `node4319`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4312_first`, `_second` to `node4319_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4312`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4312 : ℕ :=
  consChunk 288 0x8000000000000122877e45fa80000000000001077fcabfa77fffffffffffff22c73c4304 <|
  consChunk 288 0x80000000000000cfaadd10e87fffffffffffff09eedd00c67ffffffffffffeedc4444ee8 <|
  consChunk 288 0x7fffffffffffff8e0f83a7d0800000000000003204be9e087fffffffffffff6583340267 <|
  consChunk 288 0x80000000000000222a47a4057fffffffffffffc8b0f641fd8000000000000050b0dc24ac <|
  consChunk 288 0x7fffffffffffffd2bc3ec8e87fffffffffffffe91db7a2b4800000000000002b8b2d03a4 <|
  consChunk 288 0x7fffffffffffffef147f9fa9800000000000002e1b93f3978000000000000009dbdf80d2 <|
  consChunk 288 0x7ffffffffffffff9cb987744800000000000001d5b78be647fffffffffffffde731aa11c <|
  consChunk 288 0x7fffffffffffffefc45df0947ffffffffffffffd17125a657fffffffffffffe4911772e4 <|
  consChunk 288 0x800000075c2d8bc3794eece280000007c0a08e13a637bc488000000000000001fa03d2e5 <|
  consChunk 288 0x800000019760475bd436ea7580000002cb8c0d4a032f716f8000000532e73e5b5d095684 <|
  consChunk 288 0x800000000ef3b6f7a8ba36558000000087523022b662759580000000f6fc3f1cb7cc9d02 <|
  consChunk 288 0x800000001ea6f347b0010bd8800000003643b70d65fa4d11800000005932891b3107f90b <|
  consChunk 288 0x800000000ad06e8a0510a79080000000125a8116d9b024a0800000000921a4da9f0fdc68 <|
  consChunk 288 0x800000000bfccbef3efe5748800000000081435dcaadca15800000000f74312688a70572 <|
  consChunk 288 0x800000000467fe0cded60537800000000432aba662e732a88000000001e9c04ba5bdd22c <|
  consChunk 288 0x80000000001646c3d330305b80000000045ff1f8542e79638000000000321188cf0240c3 <|
  consChunk 288 0x80000000000000002301fc7980000000000e1cf99424f2e98000000002b2483403433672 <|
  0x80000000000822c1d94c211980000000000822ad82a2de448000000000000000029aa520

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4312` pass. -/
theorem node4312_first : firstCheck 4312 node4312 = true := by
  cega

/-- The fields `13` to `24` of the node `4312` pass. -/
theorem node4312_second : fieldsCheck 13 12 4312 node4312 = true := by
  cega

/-- The stored value of the node `4313`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4313 : ℕ :=
  consChunk 288 0x800000000000012f6f0c846c80000000000001169a22e85c7fffffffffffff1381037bee <|
  consChunk 288 0x80000000000000d5045a85917fffffffffffff02d80b547c7ffffffffffffee43e267bc2 <|
  consChunk 288 0x7fffffffffffff8afb446e748000000000000033475d4b797fffffffffffff61af5183c9 <|
  consChunk 288 0x80000000000000234307066a7fffffffffffffc6bbdac0ad80000000000000532b269f99 <|
  consChunk 288 0x7fffffffffffffd14ca55d357fffffffffffffe7e6e28bb2800000000000002d20775f4b <|
  consChunk 288 0x7fffffffffffffeea0a57f1b800000000000002f510a94c0800000000000000a1563f755 <|
  consChunk 288 0x7ffffffffffffff9af4ebc31800000000000001dfe159dbe7fffffffffffffddd01baa16 <|
  consChunk 288 0x7fffffffffffffef4437bbd07ffffffffffffffd06904c7e7fffffffffffffe3fc4da635 <|
  consChunk 288 0x8000000759f267203038fa1880000007bfcfd7615575daaa8000000000000002061d2d2c <|
  consChunk 288 0x800000019579f663d35cd02280000002c8d48a453ea0d567800000052fa2ff6f19656261 <|
  consChunk 288 0x800000000ee650b4b2be10588000000086cb29f0d975564e80000000f5d43363778a27d9 <|
  consChunk 288 0x800000001e98de7f7f54d6b5800000003629b06eefc8647a8000000058f7fe123201bde7 <|
  consChunk 288 0x800000000ac83a3121bbae8380000000124d8b808b1cc79080000000091beda93277bbea <|
  consChunk 288 0x800000000be7d508cb7d6b1c800000000080341ec85d005e800000000f62f9928b8e4ec9 <|
  consChunk 288 0x8000000004609adf75a82a5c800000000429b676feca31cc8000000001e6c78b7e78d147 <|
  consChunk 288 0x8000000000162e2576abac2480000000045df3d93406617a800000000031ae87c2ed10e9 <|
  consChunk 288 0x800000000000000023153f2780000000000e0d74b72af5878000000002b372ea49904de4 <|
  0x8000000000082425a435e2c5800000000008241282e29dd78000000000000000029ae97f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4313` pass. -/
theorem node4313_first : firstCheck 4313 node4313 = true := by
  cega

/-- The fields `13` to `24` of the node `4313` pass. -/
theorem node4313_second : fieldsCheck 13 12 4313 node4313 = true := by
  cega

/-- The stored value of the node `4314`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4314 : ℕ :=
  consChunk 288 0x800000000000013c4dc7d2c58000000000000125b10e78b57fffffffffffff043a2af5de <|
  consChunk 288 0x80000000000000da551cc8947ffffffffffffefbcc64dfa57ffffffffffffedac3711aa7 <|
  consChunk 288 0x7fffffffffffff87e91748b6800000000000003488969dff7fffffffffffff5de07ec4f9 <|
  consChunk 288 0x80000000000000245ab7a5657fffffffffffffc4c79779348000000000000055a4a611af <|
  consChunk 288 0x7fffffffffffffcfdffbb5e77fffffffffffffe6b0d890d7800000000000002eb3d763ac <|
  consChunk 288 0x7fffffffffffffee2e300c538000000000000030834f798b800000000000000a4e8eeeed <|
  consChunk 288 0x7ffffffffffffff99347af97800000000000001e9f208d4f7fffffffffffffdd2f02dd86 <|
  consChunk 288 0x7fffffffffffffeec2b0fa407ffffffffffffffcf649d4787fffffffffffffe3677d93f1 <|
  consChunk 288 0x8000000757a69cf760f1f15680000007beee7cd2d13d4b7e80000000000000021217c40b <|
  consChunk 288 0x800000019392cc519fdca49480000002c618bd3f983055ba800000052c5385aa9b7ed574 <|
  consChunk 288 0x800000000ed8f56ebddeb5ee80000000864492811b831a0f80000000f4ac907ad50966b3 <|
  consChunk 288 0x800000001e8a6822941aebd280000000360f52e007f171cf8000000058bd7136d0ce9cce <|
  consChunk 288 0x800000000abff1250f957dc08000000012403a3176f6b1ce8000000009161405a47eeb89 <|
  consChunk 288 0x800000000bd2d501445d677380000000007f278b50bfba36800000000f51724829c17f22 <|
  consChunk 288 0x80000000045960169c07290f800000000420de3af795f62b8000000001e3c5532c28eb2b <|
  consChunk 288 0x80000000001618793c007e2a80000000045c192299be38498000000000314fcc2454efcd <|
  consChunk 288 0x80000000000000002328dc4380000000000dfd6f79ce72a78000000002b4958fe949094b <|
  0x800000000008257eedd63a33800000000008256d0371d3788000000000000000029b2472

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4314` pass. -/
theorem node4314_first : firstCheck 4314 node4314 = true := by
  cega

/-- The fields `13` to `24` of the node `4314` pass. -/
theorem node4314_second : fieldsCheck 13 12 4314 node4314 = true := by
  cega

/-- The stored value of the node `4315`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4315 : ℕ :=
  consChunk 288 0x8000000000000149236542c08000000000000134c43835417ffffffffffffef4f3025dd8 <|
  consChunk 288 0x80000000000000df9d2d7d397ffffffffffffef4cbf943397ffffffffffffed1545249e3 <|
  consChunk 288 0x7fffffffffffff84d8ed2e928000000000000035c8725ac27fffffffffffff5a16a75f20 <|
  consChunk 288 0x8000000000000025715134507fffffffffffffc2d437373b80000000000000581d5a6c39 <|
  consChunk 288 0x7fffffffffffffce7645dd5b7fffffffffffffe57ba4f6ab80000000000000304541b61c <|
  consChunk 288 0x7fffffffffffffedbd10fb428000000000000031b266d5fd800000000000000a87592545 <|
  consChunk 288 0x7ffffffffffffff97788fe90800000000000001f3eb24f967fffffffffffffdc8fcb19a3 <|
  consChunk 288 0x7fffffffffffffee3fc8d6ea7ffffffffffffffce642ec817fffffffffffffe2d2921656 <|
  consChunk 288 0x80000007554af3029575343e80000007bdfd31e97af1073c80000000000000021df52bf7 <|
  consChunk 288 0x8000000191ab183d25c804ba80000002c3591ecf6912f6718000000528f9823972372d7e <|
  consChunk 288 0x800000000ecba7d51537bc8d8000000085be832812e217c780000000f38587a6da0fdd25 <|
  consChunk 288 0x800000001e7b973e73338c1d8000000035f4a895becd6bba800000005882f1b98ca2bbec <|
  consChunk 288 0x800000000ab793e1bd6336b480000000123293261747c3558000000009101a9b834c1ebf <|
  consChunk 288 0x800000000bbdd0c9d14dc31b80000000007e1d10b000fee9800000000f3fa20b1f53f3e5 <|
  consChunk 288 0x800000000452506ecaef0eb980000000041823179796798b8000000001e0bc63960d1552 <|
  consChunk 288 0x800000000016056de6cf580880000000045a608f85f796b5800000000030f56fa92a4034 <|
  consChunk 288 0x8000000000000000233cd89c80000000000decc4c64b85aa8000000002b5affb0d699c6f <|
  0x80000000000826ce322f0a0080000000000826bd804fec608000000000000000029b55de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4315` pass. -/
theorem node4315_first : firstCheck 4315 node4315 = true := by
  cega

/-- The fields `13` to `24` of the node `4315` pass. -/
theorem node4315_second : fieldsCheck 13 12 4315 node4315 = true := by
  cega

/-- The stored value of the node `4316`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4316 : ℕ :=
  consChunk 288 0x8000000000000155efcd50928000000000000143d380bebb7ffffffffffffee5aba5c5df <|
  consChunk 288 0x80000000000000e4dcb97f167ffffffffffffeedd6b0c9db7ffffffffffffec7f0cbcf34 <|
  consChunk 288 0x7fffffffffffff81ca9da2a08000000000000037070256777fffffffffffff565199b976 <|
  consChunk 288 0x800000000000002686d5d3657fffffffffffffc0e1b40828800000000000005a9558de70 <|
  consChunk 288 0x7fffffffffffffcd0f7aac167fffffffffffffe4475089938000000000000031d4b98501 <|
  consChunk 288 0x7fffffffffffffed4d31c84b8000000000000032de5e3e9c800000000000000abfb7ffa1 <|
  consChunk 288 0x7ffffffffffffff95c1a4992800000000000001fdcec62197fffffffffffffdbf26c1390 <|
  consChunk 288 0x7fffffffffffffedbb7ac08d7ffffffffffffffcd681a4657fffffffffffffe23d6ff044 <|
  consChunk 288 0x8000000752e057352852969280000007bcfccf45eaf39d72800000000000000229b54636 <|
  consChunk 288 0x800000018fc339c707a038a580000002c0963f83e65d2f19800000052595c98b241b31ff <|
  consChunk 288 0x800000000ebe6b51f5603ccd8000000085391bc345e163e280000000f25f556d2dc54033 <|
  consChunk 288 0x800000001e6c74c7e0ca53b18000000035d9beb68de7fe34800000005848932ce92531ce <|
  consChunk 288 0x800000000aaf2303dd6425788000000012249dd33255aa4180000000090a04cd41a227b0 <|
  consChunk 288 0x800000000ba8cdfae1387ecb80000000007d141c3b2a2882800000000f2d90e40f27c6d8 <|
  consChunk 288 0x80000000044b6edc61cf92f480000000040f855034cf9b738000000001ddafcbae086013 <|
  consChunk 288 0x800000000015f4a91c6501c8800000000458c90f270d27d78000000000309f879ff73499 <|
  consChunk 288 0x80000000000000002351391a80000000000ddb4e318c7c428000000002b6c23b9c11b651 <|
  0x8000000000082813f1b4bd45800000000008280479eebb308000000000000000029b7da7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4316` pass. -/
theorem node4316_first : firstCheck 4316 node4316 = true := by
  cega

/-- The fields `13` to `24` of the node `4316` pass. -/
theorem node4316_second : fieldsCheck 13 12 4316 node4316 = true := by
  cega

/-- The stored value of the node `4317`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4317 : ℕ :=
  consChunk 288 0x8000000000000162b301c1bf8000000000000152dee30ab27ffffffffffffed664181dd3 <|
  consChunk 288 0x80000000000000ea13ff19677ffffffffffffee6ec602a747ffffffffffffebe98c9737d <|
  consChunk 288 0x7fffffffffffff7ebdf4103c8000000000000038445d3d657fffffffffffff52911605bc <|
  consChunk 288 0x80000000000000279b4cb5867fffffffffffffbeeffffcd0800000000000005d0cc08fe5 <|
  consChunk 288 0x7fffffffffffffcbab8a29327fffffffffffffe313e2d6898000000000000033624942e9 <|
  consChunk 288 0x7fffffffffffffecde77baa180000000000000340748337d800000000000000af79f2e34 <|
  consChunk 288 0x7ffffffffffffff94103f429800000000000002079f482db7fffffffffffffdb56dbce67 <|
  consChunk 288 0x7fffffffffffffed35c0e2877ffffffffffffffcc70cbf3e7fffffffffffffe1a7f95181 <|
  consChunk 288 0x800000075067b1fb7d53c98880000007bbee27902d50faba800000000000000235575be9 <|
  consChunk 288 0x800000018ddb8f5133cc77d180000002bdd0adf4f871caf88000000522292c693551d501 <|
  consChunk 288 0x800000000eb1433a5f40cf1d8000000084b47b7a3348193580000000f13a35565c5def7d <|
  consChunk 288 0x800000001e5d0983101d5c178000000035bea210db4addcb80000000580e68931052ab8a <|
  consChunk 288 0x800000000aa69f3e6e25c27a8000000012166193093e56d5800000000903d5ef0c0d87c5 <|
  consChunk 288 0x800000000b93d2175c9094b180000000007c0c30cf3dbe16800000000f1b46bef7efe58a <|
  consChunk 288 0x800000000444be127cff7f4b80000000040705381885b1c28000000001daa28484e7aaf7 <|
  consChunk 288 0x800000000015e5c7462c1d0e800000000457518ddba421e28000000000304e209ac71920 <|
  consChunk 288 0x8000000000000000236602c080000000000dc8e7800c8dba8000000002b7cc829735195e <|
  0x80000000000829509443f10d8000000000082942582831428000000000000000029e4e00

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4317` pass. -/
theorem node4317_first : firstCheck 4317 node4317 = true := by
  cega

/-- The fields `13` to `24` of the node `4317` pass. -/
theorem node4317_second : fieldsCheck 13 12 4317 node4317 = true := by
  cega

/-- The stored value of the node `4318`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4318 : ℕ :=
  consChunk 288 0x800000000000016f6cfdfced8000000000000161e65304b27ffffffffffffec71c63487f <|
  consChunk 288 0x80000000000000ef4338858e7ffffffffffffee00ce071747ffffffffffffeb54c3c15fc <|
  consChunk 288 0x7fffffffffffff7bb2bff0268000000000000039809847007fffffffffffff4ed4e05c13 <|
  consChunk 288 0x8000000000000028aebbab4b7fffffffffffffbcff0fbac6800000000000005f83ad0617 <|
  consChunk 288 0x7fffffffffffffca4a653c327fffffffffffffe1e163a9f48000000000000034edf9e1ec <|
  consChunk 288 0x7fffffffffffffec70c8b57a80000000000000352d36bc3e800000000000000b2f029fcd <|
  consChunk 288 0x7ffffffffffffff9264dbdab800000000000002115ef4b4d7fffffffffffffdabd1067ff <|
  consChunk 288 0x7fffffffffffffecae9728c47ffffffffffffffcb7ea0e907fffffffffffffe112121933 <|
  consChunk 288 0x800000074de1b9ecbac0371880000007bad1dde26380be98800000000000000240db7007 <|
  consChunk 288 0x800000018bf46499cd8487f580000002bb08dd68b1a938ed800000051eb452127f2a4ea2 <|
  consChunk 288 0x800000000ea432043ebd3b29800000008430b9b5f74ca94a80000000f01655fd02701c9d <|
  consChunk 288 0x800000001e4d5bf71c6ccd938000000035a35be819acf11b8000000057d47f93e7d04b73 <|
  consChunk 288 0x800000000a9e094b27bdb3e1800000001207e41ae96ad3548000000008fd9084c8549d01 <|
  consChunk 288 0x800000000b7ee1d5c33b7d6680000000007b04f7f8ec87ce800000000f08ca157fdf2560 <|
  consChunk 288 0x80000000043e40142816bd138000000003fea31ff86923578000000001d79714165af2c3 <|
  consChunk 288 0x800000000015d85e0d6b9e99800000000455f8bf2a52c04a800000000030013b6daf5f31 <|
  consChunk 288 0x8000000000000000237b3aa880000000000db573b544f1078000000002b8cf072c113b74 <|
  0x8000000000082a8459b849868000000000082a775ad549de800000000000000002a14887

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4318` pass. -/
theorem node4318_first : firstCheck 4318 node4318 = true := by
  cega

/-- The fields `13` to `24` of the node `4318` pass. -/
theorem node4318_second : fieldsCheck 13 12 4318 node4318 = true := by
  cega

/-- The stored value of the node `4319`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4319 : ℕ :=
  consChunk 288 0x800000000000017c1d98ced48000000000000170e99dabd97ffffffffffffeb7d4b6c1a3 <|
  consChunk 288 0x80000000000000f46a876a507ffffffffffffed93825cfa67ffffffffffffeac0b33843d <|
  consChunk 288 0x7fffffffffffff78a8e426f9800000000000003abbc137597fffffffffffff4b1cd1fbbd <|
  consChunk 288 0x8000000000000029c121007b7fffffffffffffbb0ee4883f8000000000000061fa293439 <|
  consChunk 288 0x7fffffffffffffc8ec04fde87fffffffffffffe0afdc814f800000000000003677ca7f2e <|
  consChunk 288 0x7fffffffffffffec040fc97f80000000000000365036435a800000000000000b65d85710 <|
  consChunk 288 0x7ffffffffffffff90bfd72018000000000000021b0fb0dd17fffffffffffffda2501d761 <|
  consChunk 288 0x7fffffffffffffec25fe24bd7ffffffffffffffca91ce8047fffffffffffffe07ba3e92d <|
  consChunk 288 0x800000074b4ed29d03161c2c80000007b9a846cd197cf31280000000000000024c437c0f <|
  consChunk 288 0x800000018a0de581784091e980000002b83f1294a243fc81800000051b379ba0a02be26c <|
  consChunk 288 0x800000000e9738aec9d2dbcc8000000083ade0d6fa1f56fc80000000eef3d00385683bbf <|
  consChunk 288 0x800000001e3d6edfded3d113800000003587ef8b8360549080000000579adce6a0783c9a <|
  consChunk 288 0x800000000a9561d9399823488000000011f9284fed095ba08000000008f735ade59ffe19 <|
  consChunk 288 0x800000000b6a0096dcb7345e800000000079fe4b37f2c500800000000ef61eeff3bdce32 <|
  consChunk 288 0x800000000437f5e7ba740d4f8000000003f65f431bda50e08000000001d48f4b0a6cd1ff <|
  consChunk 288 0x800000000015cc00e96f2fff800000000454bcf49e58a12180000000002fb8cc2ee710ba <|
  consChunk 288 0x80000000000000002390e60280000000000da0e26ff86be48000000002b9c9ef2da6471b <|
  0x8000000000082baf4090b1258000000000082ba380722ba9800000000000000002a43ea3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4319` pass. -/
theorem node4319_first : firstCheck 4319 node4319 = true := by
  cega

/-- The fields `13` to `24` of the node `4319` pass. -/
theorem node4319_second : fieldsCheck 13 12 4319 node4319 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
