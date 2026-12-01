/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0388
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3200` to `3207` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3200` to `3207`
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

* `node3200` to `node3207`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3200_first`, `_second` to `node3207_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3200`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3200 : ℕ :=
  consChunk 288 0x800000000001a03676d9f4348000000000022aa3208ca7987ffffffffffec21058f44374 <|
  consChunk 288 0x800000000000bf3683eeeda17fffffffffff28aff64bcdce7fffffffffff048bf4e49de1 <|
  consChunk 288 0x7fffffffffff8b7284866e4580000000000039033d32c5ea7fffffffffff909077e7d644 <|
  consChunk 288 0x8000000000002a7391c50d247fffffffffffcf44bfa2d2bd80000000000051952b743a76 <|
  consChunk 288 0x7fffffffffffe0423a9686d97fffffffffffdc2ae00c0b6f80000000000034ac57b53df6 <|
  consChunk 288 0x7fffffffffffefb5da6776a980000000000024f431a0b954800000000000028133fcdd93 <|
  consChunk 288 0x7ffffffffffffd0df500e1948000000000001a7260eb56e17fffffffffffe4a097248887 <|
  consChunk 288 0x7fffffffffffe531a6027abe7ffffffffffff9874a74a9567fffffffffffecc2f6a50f80 <|
  consChunk 288 0x80000014da56c398e232f5ac80000008cba5a096fb60b51880000000000001b9c855af43 <|
  consChunk 288 0x80000002e6f280778ace893080000003a75ad66fa460ba7780000009d2f0b62468417974 <|
  consChunk 288 0x8000000030551a2ccaeff4a580000000cae74b9cab3d468a80000002068a9d416ebaee43 <|
  consChunk 288 0x800000002ab487e18e7065fc80000000645713cab8268d4880000000c5e50deb7dcf23e6 <|
  consChunk 288 0x8000000011f12cfe791beae68000000029ab2a40ee7a6bfc80000000150ed9853aead7e1 <|
  consChunk 288 0x8000000016800fe09ad53a7c80000000003a4ca3cd535eb3800000001098326a7fd8110e <|
  consChunk 288 0x800000000a3a098d1e2003e38000000009bae285f752bba380000000038b5233389dea44 <|
  consChunk 288 0x8000000000c0d9508ba0c10d80000000073fcd2c27db756580000000004e30a4bda82c14 <|
  consChunk 288 0x800000000000071c0e9e846a800000000012b3311fc93e6a8000000008b6ea15fef83adc <|
  0x800000000025c840bfbbfc688000000000260df05e2533488000000000000002350e41dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3200` pass. -/
theorem node3200_first : firstCheck 3200 node3200 = true := by
  cega

/-- The fields `13` to `24` of the node `3200` pass. -/
theorem node3200_second : fieldsCheck 13 12 3200 node3200 = true := by
  cega

/-- The stored value of the node `3201`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3201 : ℕ :=
  consChunk 288 0x80000000000186494fab3ff180000000000203cb422560b57ffffffffffed8b93e573ebe <|
  consChunk 288 0x800000000000b3ac5fbd8ef87fffffffffff37655286dd947fffffffffff14a0f00871fc <|
  consChunk 288 0x7fffffffffff92e849d0e883800000000000352e402904877fffffffffff98431b5c4e07 <|
  consChunk 288 0x80000000000027db08a2ee0f7fffffffffffd304128dfe0f8000000000004ca793dbe3a9 <|
  consChunk 288 0x7fffffffffffe25aa980cad67fffffffffffde6939b70eaa8000000000003198553d43ff <|
  consChunk 288 0x7ffffffffffff0dbed45b7098000000000002245fe5d08578000000000000256c69157df <|
  consChunk 288 0x7ffffffffffffd6f65d76bd4800000000000190c03883b8f7fffffffffffe6262c3f4f56 <|
  consChunk 288 0x7fffffffffffe6a598a526107ffffffffffff9c98be469cd7fffffffffffee5caeb2f84c <|
  consChunk 288 0x80000013c9f58d21ee9804ac8000000867392a142d0f7b4480000000000001b8c140384f <|
  consChunk 288 0x80000002c01c7049026efb35800000037a9df567c8dc1dd1800000095d94b722e13fbd7a <|
  consChunk 288 0x800000002dd151ee4a7a4a1580000000c03bf8cdebf7c42880000001efce5238673d6d6f <|
  consChunk 288 0x8000000028201df0565193bc80000000602f44c75bde93f580000000bc26bfd48a0dd99b <|
  consChunk 288 0x800000001114275e038d0fd2800000002803dd4aa4fc530f8000000013f698939b031b8f <|
  consChunk 288 0x800000001542f2976fe9ab518000000000383fc0175d2c3e800000000fce1e58b6d6a7f4 <|
  consChunk 288 0x8000000009e0f27d16faa16f800000000957913a872fabd4800000000350bc0bba209fd7 <|
  consChunk 288 0x8000000000bfb57313acabbc8000000006ca39ab93c4426b8000000000482284686eb215 <|
  consChunk 288 0x80000000000006efc00093728000000000139e84642adc8280000000085e2c3d6924c879 <|
  0x800000000024dd927b6ee70a8000000000251e662985ce1680000000000000022dd2bac4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3201` pass. -/
theorem node3201_first : firstCheck 3201 node3201 = true := by
  cega

/-- The fields `13` to `24` of the node `3201` pass. -/
theorem node3201_second : fieldsCheck 13 12 3201 node3201 = true := by
  cega

/-- The stored value of the node `3202`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3202 : ℕ :=
  consChunk 288 0x8000000000016dadf1c50c2a800000000001df1f320c847d7ffffffffffeee0d3ae4034b <|
  consChunk 288 0x800000000000a8b433e520cd7fffffffffff454cba75e92c7fffffffffff23df1a140e9b <|
  consChunk 288 0x7fffffffffff99fc28538072800000000000318d485d23097fffffffffff9f8740d4b11e <|
  consChunk 288 0x800000000000256244bbcf767fffffffffffd689d5dabd0e80000000000047f9d09d9a68 <|
  consChunk 288 0x7fffffffffffe45380bebdeb7fffffffffffe08a307be5a68000000000002ea89577c675 <|
  consChunk 288 0x7ffffffffffff1f34bcdba928000000000001fbdb64f460c800000000000022dbbb07c66 <|
  consChunk 288 0x7ffffffffffffdcb0cb94f6380000000000017b520049cdf7fffffffffffe7990a0be362 <|
  consChunk 288 0x7fffffffffffe80afafb601e7ffffffffffffa0ac08960b07fffffffffffefdc04bf586f <|
  consChunk 288 0x80000012c6fde0f812a5767880000008081f6eed1b542c2e80000000000001b91dbc0dfa <|
  consChunk 288 0x800000029b254ffd5a446f60800000034fe0a738d925b90680000008ed4286f0d3728a5a <|
  consChunk 288 0x800000002b6aa277cc787b4f80000000b61aea5b888d537a80000001d9fcf884bdb56216 <|
  consChunk 288 0x8000000025b14507797bf88b800000005c34374ee2714d6580000000b2d4040b2b0c39bf <|
  consChunk 288 0x800000001040c8b4ad2f65f780000000266a4a58cd9ef1138000000012e9637677270870 <|
  consChunk 288 0x800000001415912222874ec680000000003637008d1cfe28800000000f0f6c0cdb7d3755 <|
  consChunk 288 0x80000000098a194da2bf90148000000008f8378a2c6b5356800000000318d4687d7dc3d7 <|
  consChunk 288 0x8000000000be6590e840848680000000065c1af65f26a21980000000004293e255fdcf17 <|
  consChunk 288 0x80000000000006c460f71afd80000000001495fdf9d3997f800000000807a7f61615d3de <|
  0x800000000023f63ad310e819800000000024325583cd4e5a8000000000000002268ccd92

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3202` pass. -/
theorem node3202_first : firstCheck 3202 node3202 = true := by
  cega

/-- The fields `13` to `24` of the node `3202` pass. -/
theorem node3202_second : fieldsCheck 13 12 3202 node3202 = true := by
  cega

/-- The stored value of the node `3203`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3203 : ℕ :=
  consChunk 288 0x8000000000015657a67a193b800000000001bc8827efe5037fffffffffff021b6b5733b8 <|
  consChunk 288 0x8000000000009e48af4c56d37fffffffffff526e67e0f8ba7fffffffffff324ec3da1291 <|
  consChunk 288 0x7fffffffffffa0b1b1ae9ca48000000000002e1e670af5277fffffffffffa6618d476cfd <|
  consChunk 288 0x800000000000230854b4926c7fffffffffffd9d8869611e880000000000043895dbdfb4d <|
  consChunk 288 0x7fffffffffffe62e49c8a7247fffffffffffe28edbc302a28000000000002bdbe8ed110a <|
  consChunk 288 0x7ffffffffffff2fc52e1b8b38000000000001d59e805ca54800000000000020610e61cf6 <|
  consChunk 288 0x7ffffffffffffe210f180c22800000000000166d25a41e147fffffffffffe8f9df138353 <|
  consChunk 288 0x7fffffffffffe9621314e2e87ffffffffffffa4aedb74d667ffffffffffff14232f75dd5 <|
  consChunk 288 0x80000011d0f3fdb081c5b5ac80000007ae2118947848c22280000000000001baa987bded <|
  consChunk 288 0x8000000277fc6ec165fa1ada80000003271251872b0e5d1c8000000881d2677849948500 <|
  consChunk 288 0x80000000292034b9c0265f4380000000ac7ebab8cc66d14f80000001c50feb04690fede5 <|
  consChunk 288 0x800000002366656d3105236e8000000058645e74890823e580000000a9e9d515cf5bf20b <|
  consChunk 288 0x800000000f76c82ccbe6ff398000000024de304109efa1218000000011e71115e60382c6 <|
  consChunk 288 0x8000000012f768487919aa8780000000003433a22850ae57800000000e5b848ea49d6b17 <|
  consChunk 288 0x8000000009356dc1e1e0b6ea80000000089cb84d397ca4a28000000002e3963408b7c045 <|
  consChunk 288 0x8000000000bce8b393cab6358000000005f513074e44d17d80000000003d82d18daca3fe <|
  consChunk 288 0x8000000000000699ec604d5d80000000001599af03c9627a8000000007b36774abf3ec98 <|
  0x800000000023125064fe465d80000000002349d4a0f3d86c80000000000000021f3dd2db

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3203` pass. -/
theorem node3203_first : firstCheck 3203 node3203 = true := by
  cega

/-- The fields `13` to `24` of the node `3203` pass. -/
theorem node3203_second : fieldsCheck 13 12 3203 node3203 = true := by
  cega

/-- The stored value of the node `3204`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3204 : ℕ :=
  consChunk 288 0x8000000000014039e45e2b3f8000000000019befcbc1417f7fffffffffff14f28e19a0db <|
  consChunk 288 0x80000000000094649055ffee7fffffffffff5ed271a2b2b77fffffffffff3ff81e7b9a96 <|
  consChunk 288 0x7fffffffffffa70c6e59e7668000000000002adfb23c5bc67fffffffffffacd68f97ae56 <|
  consChunk 288 0x80000000000020cc4427d4347fffffffffffdcf296e25ddc8000000000003f53c1c79577 <|
  consChunk 288 0x7fffffffffffe7ec838fcf367fffffffffffe4784f4895208000000000002931228fd42f <|
  consChunk 288 0x7ffffffffffff3f76363000c8000000000001b192524676580000000000001dfc507dc5a <|
  consChunk 288 0x7ffffffffffffe7192c280528000000000001533881cbe427fffffffffffea49578a9f16 <|
  consChunk 288 0x7fffffffffffeaab29563d307ffffffffffffa8a1600661e7ffffffffffff2906e0d21f5 <|
  consChunk 288 0x80000010e75d3e4fd0838424800000075907c8836103bcc080000000000001bd32e613b6 <|
  consChunk 288 0x8000000256913a805ec4d2698000000300226964fc065ee6800000081b1ca5aafc00507e <|
  consChunk 288 0x8000000026f12f01d5b3133180000000a362193c5f42ffc280000001b1007df2e29a32b0 <|
  consChunk 288 0x80000000213ded4e68edff948000000054be32a8279c8d3b80000000a16527b7b76169cc <|
  consChunk 288 0x800000000eb5dc75fcfeae2380000000235f4d3baa30755f8000000010ef74079e0dd678 <|
  consChunk 288 0x8000000011e7f382e60014e780000000003236f0220bdc8b800000000db1d63e9b5cd8b4 <|
  consChunk 288 0x8000000008e2e11a8f515332800000000844f63e5760fda68000000002b0fa6e5ca9fb6b <|
  consChunk 288 0x8000000000bb3e2f4a028414800000000594c5a8536f3a42800000000038ecf7fbc7fd29 <|
  consChunk 288 0x80000000000006705d619238800000000016a9c32ff325368000000007617388402d9776 <|
  0x80000000002231e7db7bf9f780000000002264f76e6bdea3800000000000000217e71c09

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3204` pass. -/
theorem node3204_first : firstCheck 3204 node3204 = true := by
  cega

/-- The fields `13` to `24` of the node `3204` pass. -/
theorem node3204_second : fieldsCheck 13 12 3204 node3204 = true := by
  cega

/-- The stored value of the node `3205`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3205 : ℕ :=
  consChunk 288 0x8000000000012b485442a21c8000000000017d403cbe3d2c7fffffffffff26a100a6f86c <|
  consChunk 288 0x8000000000008b02a70fd5a17fffffffffff6a80c8f753617fffffffffff4ce3384b9dfb <|
  consChunk 288 0x7fffffffffffad0fdc38df2580000000000027cf45a171257fffffffffffb2eabf3eefeb <|
  consChunk 288 0x8000000000001ead1c5b7d977fffffffffffdfda6d3d16fc8000000000003b568e8ca683 <|
  consChunk 288 0x7fffffffffffe98fa240b50b7fffffffffffe6479a9d64eb80000000000026a7181a1b3f <|
  consChunk 288 0x7ffffffffffff4e4e1de313d80000000000018fa03187fa780000000000001bad81d8e0f <|
  consChunk 288 0x7ffffffffffffebcbdd0b7828000000000001407bf76a8a47fffffffffffeb881cfe369d <|
  consChunk 288 0x7fffffffffffebe688524cda7ffffffffffffac83954a7847ffffffffffff3c7e4abb342 <|
  consChunk 288 0x8000001009c06651e6a775c880000007089e2fb7b15ab7ca80000000000001c08abb8c1f <|
  consChunk 288 0x8000000236d34aadc8c05bec80000002db00800a2f0a862d80000007b8f9b7bd6cd601a0 <|
  consChunk 288 0x8000000024dcb5dd38fcbbe0800000009abfcd2903eddfd1800000019dc804fd4a245a1c <|
  consChunk 288 0x800000001f3651a82946c3b580000000514032d641ec9220800000009942eda13c643146 <|
  consChunk 288 0x800000000dfdbc0556ca3a9c8000000021ed5f24bdd8ff4e8000000010025afbc43ee203 <|
  consChunk 288 0x8000000010e6ad87375c48c28000000000304241a133bc6d800000000d11d4fa504482d8 <|
  consChunk 288 0x800000000892660e4be8c0a58000000007f0d4131ab6beff800000000280f8470a989ecf <|
  consChunk 288 0x8000000000b965a42b99fa7680000000053ad8b77caa180d800000000034cf92fac81810 <|
  consChunk 288 0x8000000000000647af613df2800000000017c679d0ba50d8800000000711d39733238615 <|
  0x8000000000215513c47411e080000000002183d0030aed7b80000000000000021089f38e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3205` pass. -/
theorem node3205_first : firstCheck 3205 node3205 = true := by
  cega

/-- The fields `13` to `24` of the node `3205` pass. -/
theorem node3205_second : fieldsCheck 13 12 3205 node3205 = true := by
  cega

/-- The stored value of the node `3206`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3206 : ℕ :=
  consChunk 288 0x8000000000011776d6ab5c5f800000000001606418597bec7fffffffffff3734bc678496 <|
  consChunk 288 0x800000000000821dd7e8e5957fffffffffff7581364d554c7fffffffffff5917f93e61de <|
  consChunk 288 0x7fffffffffffb2bf6cad7f4280000000000024eb43968a957fffffffffffb8a27a7c0db3 <|
  consChunk 288 0x8000000000001ca9e53b655a7fffffffffffe29263661d5a800000000000378f625af446 <|
  consChunk 288 0x7fffffffffffeb190ebfc6f77fffffffffffe7fdc8b7ac26800000000000243ca2be7f73 <|
  consChunk 288 0x7ffffffffffff5c535f8d70480000000000016fb1bedc26980000000000001974b1e9004 <|
  consChunk 288 0x7fffffffffffff02b6b41e7380000000000012e9481fd75a7fffffffffffecb6d60c2f26 <|
  consChunk 288 0x7fffffffffffed147c95bb257ffffffffffffb05554893257ffffffffffff4e9bed97011 <|
  consChunk 288 0x8000000f37a5e4c1e322236080000006bcb023af3399ca8680000000000001c48491034e <|
  consChunk 288 0x8000000218b269d3ea8e17eb80000002b79c4dd2257147ca800000075b4258536721312c <|
  consChunk 288 0x8000000022e1ece94f3e64c1800000009292b8323f55bb18800000018b5fd88e25fa28cd <|
  consChunk 288 0x800000001d4e0f148dc53af7800000004de8e5485336e15980000000918017d669242837 <|
  consChunk 288 0x800000000d4e1d515175aa3f80000000208823a8a6bed3a1800000000f1f91232de0b439 <|
  consChunk 288 0x800000000ff310cb43231bdd80000000002e56f787e699f9800000000c7afa30d002e674 <|
  consChunk 288 0x800000000843f0bba5ea7afd8000000007a03492c43b7b47800000000253853730809b66 <|
  consChunk 288 0x8000000000b75effc891a6108000000004e6f4628091f931800000000031277c91c6aff9 <|
  consChunk 288 0x800000000000061fde00ab3f800000000018f01ea128e21a8000000006c48d9c73805533 <|
  0x8000000000207be3ac4fa10d800000000020a66d4fc6d9be800000000000000209279b82

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3206` pass. -/
theorem node3206_first : firstCheck 3206 node3206 = true := by
  cega

/-- The fields `13` to `24` of the node `3206` pass. -/
theorem node3206_second : fieldsCheck 13 12 3206 node3206 = true := by
  cega

/-- The stored value of the node `3207`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3207 : ℕ :=
  consChunk 288 0x80000000000104b989912adf800000000001454680e6e5177fffffffffff46bb5326ff50 <|
  consChunk 288 0x80000000000079b11ecd85227fffffffffff7fdb55bd09707fffffffffff649e1f096e26 <|
  consChunk 288 0x7fffffffffffb81e82471ca98000000000002231d64d98327fffffffffffbe020428002f <|
  consChunk 288 0x8000000000001ac1a68a60f87fffffffffffe51cc4fed4bb80000000000033fbe9876f30 <|
  consChunk 288 0x7fffffffffffec8a25f115877fffffffffffe99bdf92a96480000000000021f0a01c116a <|
  consChunk 288 0x7ffffffffffff698c9ac0f75800000000000151b0f3b007380000000000001751f8cfee7 <|
  consChunk 288 0x7fffffffffffff43a46425d980000000000011d7a328a2967fffffffffffedd62625e781 <|
  consChunk 288 0x7fffffffffffee3554671bfd7ffffffffffffb41657d15807ffffffffffff5f71d4e8541 <|
  consChunk 288 0x8000000e70980f077e4171e080000006750ab1298132baab80000000000001c8f681618a <|
  consChunk 288 0x80000001fc1e9df25d72caf08000000295e5bb84680744d38000000701cf9e95b8579721 <|
  consChunk 288 0x8000000020fff79252c0b36e800000008ad5d87edc687e4a8000000179c15a4bd0ef7ab7 <|
  consChunk 288 0x800000001b83aa7dcf952045800000004ab6d83fefbf5849800000008a1998cede65802a <|
  consChunk 288 0x800000000ca6b709844622a3800000001f2f585bf9bf60df800000000e46de8e0aad3831 <|
  consChunk 288 0x800000000f0c97fdb8666c3280000000002c767a2e55e537800000000becc4e6b4429a7b <|
  consChunk 288 0x8000000007f776941a4e2945800000000752faab483700df800000000228951beb0f7696 <|
  consChunk 288 0x8000000000b52a7ebf002884800000000498c3593b63e1a180000000002df1310f79baa8 <|
  consChunk 288 0x80000000000005f8e516b50c80000000001a27029cd173a0800000000679a625192775b8 <|
  0x80000000001fa6663e175beb80000000001fccdd44c67ab5800000000000000201c1ad38

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3207` pass. -/
theorem node3207_first : firstCheck 3207 node3207 = true := by
  cega

/-- The fields `13` to `24` of the node `3207` pass. -/
theorem node3207_second : fieldsCheck 13 12 3207 node3207 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
