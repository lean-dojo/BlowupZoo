/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0590
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4816` to `4823` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4816` to `4823`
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

* `node4816` to `node4823`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4816_first`, `_second` to `node4823_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4816`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4816 : ℕ :=
  consChunk 288 0x7fffffffffff05fb9673dcd97ffffffffffdd306ae19fafd80000000000193e1df044786 <|
  consChunk 288 0x7fffffffffff9767173c938a800000000000bed0a8504c99800000000000a835664e5088 <|
  consChunk 288 0x800000000000561c3730222c7fffffffffffd359d8693de38000000000005e9c127a0f78 <|
  consChunk 288 0x7fffffffffffe67067afe7b58000000000003614f9f188e47fffffffffffd4c24dd9bbe1 <|
  consChunk 288 0x80000000000015dc001ed9f18000000000001741045be1707fffffffffffe0e400521bc3 <|
  consChunk 288 0x8000000000001019adf541fd7fffffffffffdf0250b8e8e87ffffffffffffb41be509148 <|
  consChunk 288 0x8000000000000936c4eb7f827ffffffffffff219ccf724278000000000000cb7a97b3643 <|
  consChunk 288 0x8000000000000fbe1793f93d80000000000000fd0eaac1c780000000000013065322f878 <|
  consChunk 288 0x8000000dcb0d61e61766dac28000000747d546e531fc949c80000000000001f25c49eb93 <|
  consChunk 288 0x80000001c3aaa8898df98e4280000001e5bce4749da5be148000000489b749d625addd22 <|
  consChunk 288 0x8000000017579b52aaa2e7ec800000008199ff31d153723a80000000e14afcb724bca64e <|
  consChunk 288 0x800000001f7f8f58ad43422a800000002e26f0dc47f6659080000000667af6d92ceccdd3 <|
  consChunk 288 0x8000000008f6cd94a08528cc800000001289c06ae24ef3bf80000000091aec1bf3f36522 <|
  consChunk 288 0x800000000cd7b9f5e01bbf7280000000003b52cfb05d938f8000000009a2d4c7b8d2b2ba <|
  consChunk 288 0x80000000048370648c9e42e8800000000495707982c18a7780000000026aa2f9b729343f <|
  consChunk 288 0x8000000000331a881a524a1c80000000049b0547d245242080000000008b43a9c033d954 <|
  consChunk 288 0x80000000000004bdd307c65a800000000027e3d9bfc6b0288000000003d004f22133c8a0 <|
  0x80000000001f7c42055df3d880000000001f4da6e25cdee78000000000000001da76a97a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4816` pass. -/
theorem node4816_first : firstCheck 4816 node4816 = true := by
  cega

/-- The fields `13` to `24` of the node `4816` pass. -/
theorem node4816_second : fieldsCheck 13 12 4816 node4816 = true := by
  cega

/-- The stored value of the node `4817`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4817 : ℕ :=
  consChunk 288 0x7fffffffffff012cb6d787ba7ffffffffffdc938b0f1a28c8000000000019bb764b16aa2 <|
  consChunk 288 0x7fffffffffff959be65cc963800000000000c24da290beb5800000000000aba2577a4812 <|
  consChunk 288 0x80000000000057626cd2d66b7fffffffffffd2b59c12255f80000000000060e3eb37900e <|
  consChunk 288 0x7fffffffffffe623c3dcf47880000000000037690b7e8b7c7fffffffffffd3d345662c8a <|
  consChunk 288 0x800000000000168f68dd2ef380000000000017b27872dc987fffffffffffe0ad09874761 <|
  consChunk 288 0x80000000000010582f4240fb7fffffffffffde5479357f417ffffffffffffb564476dbb5 <|
  consChunk 288 0x800000000000095ad9a4fa407ffffffffffff21bece645f68000000000000cfef66e2df0 <|
  consChunk 288 0x8000000000000fd1942a079780000000000000c367c6679480000000000013a722662e81 <|
  consChunk 288 0x8000000de2376815c2764910800000075653e459db3d9b5880000000000001cb7711c877 <|
  consChunk 288 0x80000001c65608347cda4fce80000001e8600ad1f4ec64eb800000048e5feb89942a0515 <|
  consChunk 288 0x80000000177903128068d8348000000082b20a54d28d4eea80000000e1f0af6b1958d46f <|
  consChunk 288 0x800000001fe5e47aa6a29039800000002e5671c8bcbb68cb8000000066c072fcc7b2b144 <|
  consChunk 288 0x800000000901bc992b11d181800000001280b3e007bd473480000000091e8c481a0cd9f9 <|
  consChunk 288 0x800000000cf82ce4dd55d916800000000039de648361cf148000000009b63581448de33c <|
  consChunk 288 0x80000000047b9a49e4fb51dd8000000004995d413ba47b4080000000026e2f30853e9a85 <|
  consChunk 288 0x800000000031e859fe65957a8000000004afb92eb1c748e080000000008cfdf4555c1220 <|
  consChunk 288 0x80000000000004ddd16f15f5800000000027a23f623e55c68000000003cf06afa1d2001b <|
  0x80000000001fb704c493dfca80000000001f84f5e05876588000000000000001e1e1df70

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4817` pass. -/
theorem node4817_first : firstCheck 4817 node4817 = true := by
  cega

/-- The fields `13` to `24` of the node `4817` pass. -/
theorem node4817_second : fieldsCheck 13 12 4817 node4817 = true := by
  cega

/-- The stored value of the node `4818`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4818 : ℕ :=
  consChunk 288 0x7ffffffffffefc6b20fb68ef7ffffffffffdbf8689914a71800000000001a38359da787d <|
  consChunk 288 0x7fffffffffff93d742b30827800000000000c5c0a6a7fea7800000000000af075ae9df8d <|
  consChunk 288 0x80000000000058a0daed60bc7fffffffffffd2168c93c157800000000000632a8ab72352 <|
  consChunk 288 0x7fffffffffffe5dc9973ea3a80000000000038bb21d651077fffffffffffd2e36d6f7edc <|
  consChunk 288 0x800000000000174657478848800000000000182244427f3e7fffffffffffe0792c17e4b4 <|
  consChunk 288 0x8000000000001091f94d070f7fffffffffffdda99a53252b7ffffffffffffb6c1cf210d9 <|
  consChunk 288 0x800000000000097bc32752ce7ffffffffffff21e988091d98000000000000d46034a1d55 <|
  consChunk 288 0x8000000000000fe0b374df958000000000000089ea6b2960800000000000144961d39b44 <|
  consChunk 288 0x8000000df8216cb3a9517ae680000007644b3fd3f4ff7f3680000000000001a113231871 <|
  consChunk 288 0x80000001c8ddd8636000484780000001eaef38e85dcc5faf8000000492e4215a21276480 <|
  consChunk 288 0x80000000179778265a9515998000000083c4a3d6a769b2f180000000e2911121590d99c0 <|
  consChunk 288 0x800000002049703acef2ab27800000002e86998809f4fb968000000066fdbe4a705f671c <|
  consChunk 288 0x80000000090c330ce5983973800000001277426da40017a98000000009210ed563c12157 <|
  consChunk 288 0x800000000d171c995a6fbd0480000000003868e80c7f484b8000000009ca3e0778119dd7 <|
  consChunk 288 0x800000000473fd78a45545a780000000049d4b65f7f654a6800000000270ed21c2b46b33 <|
  consChunk 288 0x800000000030dbb4165c3fc28000000004c4a96de25cc59580000000008e6c6425bf170e <|
  consChunk 288 0x80000000000004fe895f9f198000000000275a7ef67322c08000000003cd8426a9a81fb6 <|
  0x80000000001ff1bd2168d04380000000001fbc1f119cebab8000000000000001e94fc86d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4818` pass. -/
theorem node4818_first : firstCheck 4818 node4818 = true := by
  cega

/-- The fields `13` to `24` of the node `4818` pass. -/
theorem node4818_second : fieldsCheck 13 12 4818 node4818 = true := by
  cega

/-- The stored value of the node `4819`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4819 : ℕ :=
  consChunk 288 0x7ffffffffffef7b82cef60bf7ffffffffffdb5f3551b5d38800000000001ab435e1674c8 <|
  consChunk 288 0x7fffffffffff9219ab949cf3800000000000c928a47eb364800000000000b26377775120 <|
  consChunk 288 0x80000000000059d71492c6097fffffffffffd17cf3c79f13800000000000656f5152e149 <|
  consChunk 288 0x7fffffffffffe59b1e1ef7e08000000000003a0abfcd99b77fffffffffffd1f2ec8da395 <|
  consChunk 288 0x8000000000001800aa91e280800000000000189040f89c797fffffffffffe04858127056 <|
  consChunk 288 0x80000000000010c6d7f2463a7fffffffffffdd0207d4cafb7ffffffffffffb83326b7b26 <|
  consChunk 288 0x8000000000000999642ebbdb7ffffffffffff22196f791ff8000000000000d8cbd431e25 <|
  consChunk 288 0x8000000000000feb706777738000000000000050d503b46c80000000000014ecc6c6157a <|
  consChunk 288 0x8000000e0cc2964f2cb691e88000000771b2fc037355ddfa800000000000017341e5af97 <|
  consChunk 288 0x80000001cb417ca50fa17d5180000001ed6a7ce9e043c4c2800000049745b946759135d4 <|
  consChunk 288 0x8000000017b2fa7225ff831c8000000084d1690fcf7e0ed880000000e32cbab1fe82afe9 <|
  consChunk 288 0x8000000020a9ef3806203e45800000002eb77dce70633bae80000000673307fa10a9b907 <|
  consChunk 288 0x80000000091632a36a34063380000000126d904defc803a080000000092282f14fe80ecc <|
  consChunk 288 0x800000000d3475e2d3563a5a800000000036f420b0ff8b3d8000000009dee94ecee4eb54 <|
  consChunk 288 0x80000000046ca638632e18298000000004a13dff2ed12c34800000000272dc2991c3d40c <|
  consChunk 288 0x80000000002ff3f0060115a68000000004d9c58f85391d4180000000008f8d6887f37ef3 <|
  consChunk 288 0x800000000000051ffde0c5908000000000270f2f435941228000000003cb8c050872b86c <|
  0x8000000000202c603df1eb7b80000000001ff3170c27ee548000000000000001f0bf5421

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4819` pass. -/
theorem node4819_first : firstCheck 4819 node4819 = true := by
  cega

/-- The fields `13` to `24` of the node `4819` pass. -/
theorem node4819_second : fieldsCheck 13 12 4819 node4819 = true := by
  cega

/-- The stored value of the node `4820`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4820 : ℕ :=
  consChunk 288 0x7ffffffffffef3151ad540e77ffffffffffdac82161150c5800000000001b2f519cb346b <|
  consChunk 288 0x7fffffffffff906392c1c5a3800000000000cc8499f81733800000000000b5b5c37850ea <|
  consChunk 288 0x8000000000005b04b7e308557fffffffffffd0e9166ec44580000000000067b1a5f41b0d <|
  consChunk 288 0x7fffffffffffe55f819094888000000000003b576b80de657fffffffffffd101e3f19560 <|
  consChunk 288 0x80000000000018be4131a34380000000000018fc49591d5f7fffffffffffe01a76156fb8 <|
  consChunk 288 0x80000000000010f69c7c487f7fffffffffffdc5e12a966687ffffffffffffb9b6e89c28c <|
  consChunk 288 0x80000000000009b3a17b91817ffffffffffff224ab2b02158000000000000dd31240340f <|
  consChunk 288 0x8000000000000ff1cc362f8d80000000000000186679bff78000000000001591041b2afb <|
  consChunk 288 0x8000000e2013c0beda646ff8800000077e8328a551d2756c800000000000014219f08b38 <|
  consChunk 288 0x80000001cd809ab216a53b8080000001efd22c4d1d6e9536800000049b873337e58bc1e1 <|
  consChunk 288 0x8000000017cb8fc0cbe4605f8000000085d805afd662088780000000e3c468bef947f523 <|
  consChunk 288 0x80000000210721ebce10d9b6800000002ee939318f88c16f80000000676092ebf7f7cbc3 <|
  consChunk 288 0x80000000091fbe934234bc63800000001263c442e25458f7800000000922fb74649593b8 <|
  consChunk 288 0x800000000d50286091fff4dc80000000003581b76141dac58000000009f4320a5f57e912 <|
  consChunk 288 0x800000000465a09dd6e060c88000000004a538b34a26b7f7800000000273fd7c068a096d <|
  consChunk 288 0x80000000002f300bdd48c0548000000004eefc6d90f440828000000000905fee72f24ed2 <|
  consChunk 288 0x8000000000000542320cd88c800000000026c2ecc84d2b688000000003c92e7292a43783 <|
  0x80000000002066e2bc4c380b80000000002029d1e56cc9b78000000000000001f82f6b38

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4820` pass. -/
theorem node4820_first : firstCheck 4820 node4820 = true := by
  cega

/-- The fields `13` to `24` of the node `4820` pass. -/
theorem node4820_second : fieldsCheck 13 12 4820 node4820 = true := by
  cega

/-- The stored value of the node `4821`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4821 : ℕ :=
  consChunk 288 0x7ffffffffffeee8310cb7d507ffffffffffda335af97ec18800000000001ba964056fb76 <|
  consChunk 288 0x7fffffffffff8eb55bedabbc800000000000cfd394067c32800000000000b8fd65e6036c <|
  consChunk 288 0x8000000000005c296e45d3107fffffffffffd05b33f28b4880000000000069f0f65adaae <|
  consChunk 288 0x7fffffffffffe529ed6d88598000000000003ca0ae768a127fffffffffffd0106f9b42b8 <|
  consChunk 288 0x800000000000197ef899dff080000000000019663a16e1db7fffffffffffdfef678c5ed9 <|
  consChunk 288 0x80000000000011211dba41eb7fffffffffffdbbe089843047ffffffffffffbb4b9c4ba67 <|
  consChunk 288 0x80000000000009ca623948e77ffffffffffff2279417f8c78000000000000e18f10f055e <|
  consChunk 288 0x8000000000000ff3ce8636dc7fffffffffffffe0de1f397a8000000000001635ca64a573 <|
  consChunk 288 0x8000000e320fa9f5d266e254800000078ab453eb4d036bc8800000000000010db6f36c89 <|
  consChunk 288 0x80000001cf9b1fcd3b09b24080000001f226e9f9174cacf1800000049fabcf4fa22acb8a <|
  consChunk 288 0x8000000017e144154ccd5a388000000086d8357309e7128e80000000e458fe13b4c15dba <|
  consChunk 288 0x800000002160cd336e9cd4cb800000002f1beb9b3bfdff8c800000006786b686c8c54ead <|
  consChunk 288 0x800000000928dbb98ab5674e80000000125a078375a2325c8000000009228efd8ff56043 <|
  consChunk 288 0x800000000d6a26cd85140c448000000000341338c6bb6009800000000a0a12be3dcf9bcb <|
  consChunk 288 0x80000000045ef880a529bb338000000004a93fc51a003a5e800000000274542b3be3c0d2 <|
  consChunk 288 0x80000000002e8eb4335b90558000000005043c533b5ac7cf800000000090e3677006bf98 <|
  consChunk 288 0x80000000000005652913b807800000000026784a693559cc8000000003c67cfd31725512 <|
  0x800000000020a138bcebe860800000000020604330bce6018000000000000001ff9eed63

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4821` pass. -/
theorem node4821_first : firstCheck 4821 node4821 = true := by
  cega

/-- The fields `13` to `24` of the node `4821` pass. -/
theorem node4821_second : fieldsCheck 13 12 4821 node4821 = true := by
  cega

/-- The stored value of the node `4822`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4822 : ℕ :=
  consChunk 288 0x7ffffffffffeea0319bc06967ffffffffffd9a10e1827880800000000001c224917583d7 <|
  consChunk 288 0x7fffffffffff8d0f5d10ffea800000000000d314aef6db5a800000000000bc3996a4c1da <|
  consChunk 288 0x8000000000005d44ebf9c0ea7fffffffffffcfd3865e66a08000000000006c2cb6b0b6b0 <|
  consChunk 288 0x7fffffffffffe4fa8587639f8000000000003de6154c1f9f7fffffffffffcf1ea72b87d6 <|
  consChunk 288 0x8000000000001a42aca085f080000000000019cdf234ce5a7fffffffffffdfc7075e3af1 <|
  consChunk 288 0x800000000000114637cedbb67fffffffffffdb22341957da7ffffffffffffbcefb0f9c6e <|
  consChunk 288 0x80000000000009dd908b76107ffffffffffff22a0d8eb5e38000000000000e5e499c63c9 <|
  consChunk 288 0x8000000000000ff185845d227fffffffffffffaa7bb9248980000000000016dac803cee4 <|
  consChunk 288 0x8000000e42b31c9d3213615280000007963f99ca0c21271080000000000000d63976e242 <|
  consChunk 288 0x80000001d191454fbcde725c80000001f469abaf92b7548b80000004a3b79b2e851d8c34 <|
  consChunk 288 0x8000000017f429ec5618079b8000000087d1c580db803d2f80000000e4eb85aa0a8db08d <|
  consChunk 288 0x8000000021b6bab1dbfd3478800000002f4fbaa6c63d3bf28000000067a5df47e940c335 <|
  consChunk 288 0x80000000093190bd78219cff800000001250859e0693b63c800000000921580289815e04 <|
  consChunk 288 0x800000000d826742996af0ea800000000032aa177682d8f4800000000a2085ca50208a5b <|
  consChunk 288 0x800000000458b97187c3d5df8000000004ad582083da1867800000000273e52330cb883e <|
  consChunk 288 0x80000000002e0e4e008b9634800000000519731e8549b35b80000000009117d1f1547b67 <|
  consChunk 288 0x8000000000000588e63dbee780000000002631c1fc78b6608000000003c38a80428a8ea0 <|
  0x800000000020db55dd21e931800000000020965dfde7bc138000000000000002070cb26b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4822` pass. -/
theorem node4822_first : firstCheck 4822 node4822 = true := by
  cega

/-- The fields `13` to `24` of the node `4822` pass. -/
theorem node4822_second : fieldsCheck 13 12 4822 node4822 = true := by
  cega

/-- The stored value of the node `4823`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4823 : ℕ :=
  consChunk 288 0x7ffffffffffee596248744aa7ffffffffffd911644a6b475800000000001c99dda6a4032 <|
  consChunk 288 0x7fffffffffff8b71df1fea6c800000000000d6471662a6e8800000000000bf699e5eb3cb <|
  consChunk 288 0x8000000000005e56ef4e17947fffffffffffcf52426f154c8000000000006e6460c20af9 <|
  consChunk 288 0x7fffffffffffe4d1683eff588000000000003f272f2aa9897fffffffffffce2c9f05d87c <|
  consChunk 288 0x8000000000001b0936b95ae78000000000001a33536db7967fffffffffffdfa12ada0d32 <|
  consChunk 288 0x8000000000001165cbd6de137fffffffffffda8adc4107fd7ffffffffffffbea176f3327 <|
  consChunk 288 0x80000000000009ed1a2e359b7ffffffffffff22bd11049578000000000000ea30d30a47b <|
  consChunk 288 0x8000000000000feb05eb4a577fffffffffffff757f99f95e800000000000177fa93f0613 <|
  consChunk 288 0x8000000e51fd1a414ab72e9480000007a11eb28d07f23e30800000000000009bc67f59b9 <|
  consChunk 288 0x80000001d36394d6bc50e60080000001f69bbf075c307b2680000004a7af7ea67eab56b4 <|
  consChunk 288 0x8000000018045a79896d958d8000000088c495997b9e720180000000e57d347d36a6125c <|
  consChunk 288 0x800000002208b91dbb801bb1800000002f84d1f1973bb8188000000067be8f300f6bdb4c <|
  consChunk 288 0x800000000939e63348ebafab8000000012476c58eaecc5f580000000091f74da540927e1 <|
  consChunk 288 0x800000000d98e37446d2d20780000000003147adefd4d931800000000a37857057d6742a <|
  consChunk 288 0x800000000452eeb2b5d092b58000000004b18766457e494d800000000272b71f464e1fee <|
  consChunk 288 0x80000000002dacffab303a4a80000000052e8e6383ce0517800000000090fdc1539dcad0 <|
  consChunk 288 0x80000000000005ad6ceef549800000000025f1a5df49422d8000000003c06b08122446cc <|
  0x800000000021152d35ba5fd9800000000020cc14d7f4ed3b80000000000000020e778b04

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4823` pass. -/
theorem node4823_first : firstCheck 4823 node4823 = true := by
  cega

/-- The fields `13` to `24` of the node `4823` pass. -/
theorem node4823_second : fieldsCheck 13 12 4823 node4823 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
