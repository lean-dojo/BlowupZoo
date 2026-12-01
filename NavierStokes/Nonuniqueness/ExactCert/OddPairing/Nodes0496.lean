/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0484
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3968` to `3975` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3968` to `3975`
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

* `node3968` to `node3975`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3968_first`, `_second` to `node3975_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3968`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3968 : ℕ :=
  consChunk 288 0x7fffffffffffff431ede2d167fffffffffffff341ca3658080000000000000c63324dcf7 <|
  consChunk 288 0x7fffffffffffff8bfe81d4b18000000000000085d3ba4a3f800000000000009cbfeb9496 <|
  consChunk 288 0x800000000000004fa287bc3a7fffffffffffffe0058e0b50800000000000005dab9780b4 <|
  consChunk 288 0x7fffffffffffffe4109bca70800000000000002f75667cfd7fffffffffffffc02720c7a6 <|
  consChunk 288 0x800000000000002042dcf7da800000000000000b9fd951a17fffffffffffffdb147d803f <|
  consChunk 288 0x800000000000000f96e18b3e7fffffffffffffe6b182f858800000000000000277cc8535 <|
  consChunk 288 0x8000000000000000c99d92627fffffffffffffebec1da89f800000000000000e429fff34 <|
  consChunk 288 0x800000000000000ead17e76b7ffffffffffffffff7ae99498000000000000013416da5c8 <|
  consChunk 288 0x80000000dbe840253946360080000000cfb7c70b8de8e7c97fffffffffffffffa9527ff7 <|
  consChunk 288 0x800000005ef8932c1fe838f580000000821f766707ff4d4e80000000bcb2237e844b1e46 <|
  consChunk 288 0x8000000005736d3e15907066800000002eb5691a7250e6b780000000477a9143020d7ce6 <|
  consChunk 288 0x800000000c20880e01058e258000000015db07e6723dd7af8000000021dcad3b17dc1107 <|
  consChunk 288 0x8000000000b5eb232cf989e6800000000765c96588bdcc4380000000043935e39ef48cf4 <|
  consChunk 288 0x80000000036e67f6e3e382eb800000000012a63c6abde54f8000000005a80c6c1e6b4141 <|
  consChunk 288 0x80000000023f9100ba4a97c5800000000111de3e99f180aa800000000167942c9870b40c <|
  consChunk 288 0x80000000000e3efa48e4ba2a800000000202e2d95bfb1dd280000000000c08f700bdc48f <|
  consChunk 288 0x800000000000000002fc561080000000000c011565dfad6080000000012bb17d3dc59229 <|
  0x800000000002087f7636bb97800000000002083b767cda9680000000000000000072070f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3968` pass. -/
theorem node3968_first : firstCheck 3968 node3968 = true := by
  cega

/-- The fields `13` to `24` of the node `3968` pass. -/
theorem node3968_second : fieldsCheck 13 12 3968 node3968 = true := by
  cega

/-- The stored value of the node `3969`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3969 : ℕ :=
  consChunk 288 0x7fffffffffffff49ead157387fffffffffffff3b7efe54a180000000000000beffcad298 <|
  consChunk 288 0x7fffffffffffff900b72519f800000000000008119da48738000000000000097287bebb7 <|
  consChunk 288 0x800000000000004ceeb751d37fffffffffffffe11e10a6f5800000000000005a7152dae3 <|
  consChunk 288 0x7fffffffffffffe4f87e8b43800000000000002de568a7f67fffffffffffffc248b072c2 <|
  consChunk 288 0x800000000000001f362eadc7800000000000000b27cb63737fffffffffffffdc4603daa8 <|
  consChunk 288 0x800000000000000f2288eaf67fffffffffffffe790a01e1f800000000000000277465ac8 <|
  consChunk 288 0x8000000000000000b0536d507fffffffffffffec911f47c1800000000000000db532b57e <|
  consChunk 288 0x800000000000000e26c0f5047fffffffffffffffe839741080000000000000129653856b <|
  consChunk 288 0x80000000d454e6363fac175880000000c885382375c0689c7fffffffffffffffb786ba1b <|
  consChunk 288 0x800000005bd96189a857aa8c800000007dc3e992bc4e462080000000b64606ed796541a0 <|
  consChunk 288 0x800000000547fd272cd31d9a800000002d3d7b7fd177ab9c80000000452d693c860209a4 <|
  consChunk 288 0x800000000bc5f007ce0345338000000015345f6ef08832348000000020d34ec0d17b2266 <|
  consChunk 288 0x8000000000ae394ac84c559480000000072fbe3196efad9a80000000041a573ada3d5905 <|
  consChunk 288 0x8000000003527cb3a1f24c67800000000011f6eed21bf84e80000000057e07b3ccdb8a3c <|
  consChunk 288 0x80000000022e68bf89e80e3380000000010723b5a61353bc80000000015df6ef3223ba7a <|
  consChunk 288 0x80000000000cf8eb21403c508000000001f1de016cb958c580000000000ad6f4c8b03dee <|
  consChunk 288 0x800000000000000002decd0280000000000ae9eeee9c523b80000000012126b817ab4e42 <|
  0x800000000001fedbc35edca7800000000001fd758a7bf6348000000000000000006fad1e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3969` pass. -/
theorem node3969_first : firstCheck 3969 node3969 = true := by
  cega

/-- The fields `13` to `24` of the node `3969` pass. -/
theorem node3969_second : fieldsCheck 13 12 3969 node3969 = true := by
  cega

/-- The stored value of the node `3970`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3970 : ℕ :=
  consChunk 288 0x7fffffffffffff50a47997e57fffffffffffff42cc80a51a80000000000000b7e13a12ba <|
  consChunk 288 0x7fffffffffffff940ff2407b800000000000007c6ae63c9680000000000000919f1b30e0 <|
  consChunk 288 0x800000000000004a3f00b6f87fffffffffffffe234b4118f80000000000000573ced4b99 <|
  consChunk 288 0x7fffffffffffffe5dfd05e0a800000000000002c56df07887fffffffffffffc467b57e35 <|
  consChunk 288 0x800000000000001e2a49db15800000000000000ab1f94d897fffffffffffffdd76d701bb <|
  consChunk 288 0x800000000000000ead7f5aca7fffffffffffffe86e172be58000000000000002752a460f <|
  consChunk 288 0x80000000000000009883129e7fffffffffffffed35c5a8c8800000000000000d29f216dc <|
  consChunk 288 0x800000000000000da1b5c0a27fffffffffffffffd9f465ff8000000000000011ec920d78 <|
  consChunk 288 0x80000000ccd04da5b04bbb5e80000000c1617db33e2d96f57fffffffffffffffc4e24900 <|
  consChunk 288 0x8000000058bd7bf999c9506c80000000796e7d1f80ebd5bc80000000afe4eda4a72a2199 <|
  consChunk 288 0x80000000051c8ffc89c910c8800000002bc5e93f65f5736f8000000042e1cdd8aa20615e <|
  consChunk 288 0x800000000b6b00e3296a570280000000148d4791395e4114800000001fc9b615c97004bb <|
  consChunk 288 0x8000000000a6b20a45f8896d8000000006f9722f9aef25ee8000000003fb50fb02beeba8 <|
  consChunk 288 0x800000000336a48e18157d3d80000000001152c0719daff2800000000553e12b2c9a86e2 <|
  consChunk 288 0x80000000021d432ec4f5c49a8000000000fc94023603ed3b8000000001544f8006e9e83d <|
  consChunk 288 0x80000000000bc8dff7c6b43b8000000001e0f1d980fadc73800000000009bb435427e3e7 <|
  consChunk 288 0x800000000000000002c1be7d800000000009e3f87e11569b800000000116b485ea85207d <|
  0x800000000001f96af0639bd4800000000001f2aa44f389588000000000000000006d52e3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3970` pass. -/
theorem node3970_first : firstCheck 3970 node3970 = true := by
  cega

/-- The fields `13` to `24` of the node `3970` pass. -/
theorem node3970_second : fieldsCheck 13 12 3970 node3970 = true := by
  cega

/-- The stored value of the node `3971`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3971 : ℕ :=
  consChunk 288 0x7fffffffffffff574adfa8b77fffffffffffff4a0429542180000000000000b0d867dcf9 <|
  consChunk 288 0x7fffffffffffff980b5338678000000000000077c79e5c06800000000000008c24a03666 <|
  consChunk 288 0x800000000000004793e6fb327fffffffffffffe349450d2f80000000000000540efa557f <|
  consChunk 288 0x7fffffffffffffe6c65eb53c800000000000002aca1cc7917fffffffffffffc683c293c4 <|
  consChunk 288 0x800000000000001d1f66547e800000000000000a3e6ac2ce7fffffffffffffdea6b4bd49 <|
  consChunk 288 0x800000000000000e37e4fe387fffffffffffffe949c29f94800000000000000271860aa1 <|
  consChunk 288 0x80000000000000008227e6c37fffffffffffffedd9ee4efb800000000000000ca0ed86ea <|
  consChunk 288 0x800000000000000d1e0d16707fffffffffffffffccdb5088800000000000001144466daa <|
  consChunk 288 0x80000000c55ba52313dfa75c80000000ba4dafb28fc606c97fffffffffffffffd1670160 <|
  consChunk 288 0x8000000055a577dd5909571e80000000751ff519e2e5cb4c80000000a98fe6d3f4c5c8bc <|
  consChunk 288 0x8000000004f12ee5bcfec9bc800000002a4f004d2e1c922880000000409833742aa08d75 <|
  consChunk 288 0x800000000b0fcdf890f855608000000013e5e490421d05b8800000001ec01c2dd3b62333 <|
  consChunk 288 0x80000000009f55a20174bdb08000000006c2f02b6c2f5c618000000003dc29a15740f7ab <|
  consChunk 288 0x80000000031ae45d093f715d800000000010b8d62d9384e6800000000529a09bfbfc24ef <|
  consChunk 288 0x80000000020c22b30c2c98f18000000000f2305d3746099b80000000014a9ea1bcee9f45 <|
  consChunk 288 0x80000000000aae4e0b3d3ef38000000001d0212d4f871ab7800000000008b53015df9d6a <|
  consChunk 288 0x800000000000000002a52c4a800000000008eef5fcc9322d80000000010c5cba1ef21210 <|
  0x800000000001f3e9ba25a852800000000001e7dc9949b1178000000000000000006af860

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3971` pass. -/
theorem node3971_first : firstCheck 3971 node3971 = true := by
  cega

/-- The fields `13` to `24` of the node `3971` pass. -/
theorem node3971_second : fieldsCheck 13 12 3971 node3971 = true := by
  cega

/-- The stored value of the node `3972`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3972 : ℕ :=
  consChunk 288 0x7fffffffffffff5ddd0dc0107fffffffffffff5124f9331d80000000000000a9e6478ad2 <|
  consChunk 288 0x7fffffffffffff9bfce6e827800000000000007330c25ac58000000000000086b9e0da3b <|
  consChunk 288 0x8000000000000044ededccc67fffffffffffffe45b9034c18000000000000050e80dc241 <|
  consChunk 288 0x7fffffffffffffe7abf65eb680000000000000293f75f4d97fffffffffffffc89c6983b7 <|
  consChunk 288 0x800000000000001c15bcb77d8000000000000009cd26f5a07fffffffffffffdfd559e3fc <|
  consChunk 288 0x800000000000000dc1dae44f7fffffffffffffea237cd86e80000000000000026c684245 <|
  consChunk 288 0x80000000000000006d3c77907fffffffffffffee7d763857800000000000000c1a33bd22 <|
  consChunk 288 0x800000000000000c9bdd34aa7fffffffffffffffc0e95abe80000000000000109d8da0a3 <|
  consChunk 288 0x80000000bdf82188865224fa80000000b34aeb9ec8b73c2a7fffffffffffffffdd1739f9 <|
  consChunk 288 0x800000005291ee47d93b04378000000070d919ff7700a0a880000000a34807666af830a7 <|
  consChunk 288 0x8000000004c5e358bc039a078000000028d9111218c42c7d800000003e5111a2b58dd694 <|
  consChunk 288 0x800000000ab46b9edc61bf5b80000000133e5c46076a908c800000001db6bc17b9e57920 <|
  consChunk 288 0x800000000098244bd67fca2180000000068c439fb07f15d38000000003bce80bbcce7b68 <|
  consChunk 288 0x8000000002ff41279ce323218000000000102856917311de8000000004ff4e4f14722d80 <|
  consChunk 288 0x8000000001fb09d65e5b73498000000000e7f9f5e6b5a4f3800000000140e53ee8c1686f <|
  consChunk 288 0x800000000009a89d4d8cc6468000000001bf6ecf46ce5ad3800000000007c3fe5440f53f <|
  consChunk 288 0x8000000000000000028918328000000000080a9de118db2a800000000102211b99d79757 <|
  0x800000000001ee5952169933800000000001dd0fe3eee4fe800000000000000000689d94

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3972` pass. -/
theorem node3972_first : firstCheck 3972 node3972 = true := by
  cega

/-- The fields `13` to `24` of the node `3972` pass. -/
theorem node3972_second : fieldsCheck 13 12 3972 node3972 = true := by
  cega

/-- The stored value of the node `3973`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3973 : ℕ :=
  consChunk 288 0x7fffffffffffff645a14b8777fffffffffffff582df841f580000000000000a30bc56a82 <|
  consChunk 288 0x7fffffffffffff9fe402c62d800000000000006ea70d645f80000000000000815fad8bb1 <|
  consChunk 288 0x80000000000000424d9698f77fffffffffffffe56b63180e800000000000004dc8b878ce <|
  consChunk 288 0x7fffffffffffffe89064b65e8000000000000027b73d8d0b7fffffffffffffcab13dbbcb <|
  consChunk 288 0x800000000000001b0d8503d880000000000000095e346d397fffffffffffffe10283faff <|
  consChunk 288 0x800000000000000d4b821ae77fffffffffffffeafb20fe58800000000000000265dfe893 <|
  consChunk 288 0x800000000000000059bad4627fffffffffffffef203ad029800000000000000b95d292d2 <|
  consChunk 288 0x800000000000000c1b3b608a7fffffffffffffffb6194f7a800000000000000ff883c397 <|
  consChunk 288 0x80000000b6a6f6777ae6421180000000ac5a4db4875f54f57fffffffffffffffe7f5812c <|
  consChunk 288 0x800000004f8377a56d760297800000006c9ab36dd5649e0a800000009d0e6311192383b1 <|
  consChunk 288 0x80000000049ab6c5dc0748268000000027646bbd95cfe545800000003c0cdf86d8ce2c05 <|
  consChunk 288 0x800000000a58ee3ac1950796800000001296d491d3958420800000001cadd0ce6aaee333 <|
  consChunk 288 0x8000000000911e3ae0751fb28000000006557815ed680ace80000000039d931e4f84c874 <|
  consChunk 288 0x8000000002e3bff6a3e4ade980000000000fa061719210da8000000004d4f299970f029b <|
  consChunk 288 0x8000000001e9fb19ce648f568000000000ddf1f25ad8e0eb800000000137243e799538c0 <|
  consChunk 288 0x800000000008b7294cc46b828000000001aedd80ff0001f2800000000006e6e7a5c31e73 <|
  consChunk 288 0x8000000000000000026d83ff800000000007369b161c22b18000000000f8035c2096bb50 <|
  0x800000000001e8babe86a141800000000001d24717488d8f80000000000000000066427f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3973` pass. -/
theorem node3973_first : firstCheck 3973 node3973 = true := by
  cega

/-- The fields `13` to `24` of the node `3973` pass. -/
theorem node3973_second : fieldsCheck 13 12 3973 node3973 = true := by
  cega

/-- The stored value of the node `3974`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3974 : ℕ :=
  consChunk 288 0x7fffffffffffff6ac10f39607fffffffffffff5f1e38ed6e800000000000009c49c3a588 <|
  consChunk 288 0x7fffffffffffffa3c0026db4800000000000006a2b3390d9800000000000007c16ce8280 <|
  consChunk 288 0x800000000000003fb35ea6ac7fffffffffffffe6788cf5b7800000000000004ab1866eaa <|
  consChunk 288 0x7fffffffffffffe973787574800000000000002631c430fd7fffffffffffffccc1d5ec77 <|
  consChunk 288 0x800000000000001a06f5ab9b8000000000000008f198f3e47fffffffffffffe22df24f88 <|
  consChunk 288 0x800000000000000cd4fb0a737fffffffffffffebd08b943f80000000000000025dfc01e0 <|
  consChunk 288 0x8000000000000000479cd3307fffffffffffffefc21a8df2800000000000000b13d6f134 <|
  consChunk 288 0x800000000000000b9c3bb0647fffffffffffffffac65e3bd800000000000000f5543b3e9 <|
  consChunk 288 0x80000000af6950fedd8af15980000000a57cec055aacf93c7ffffffffffffffff20466a8 <|
  consChunk 288 0x800000004c7aa8adcbc97f4d800000006865845c3dac51fe8000000096e40758cb598a54 <|
  consChunk 288 0x80000000046fb25dba36f2f08000000025f15e6a4bc5b63d8000000039cc114513d2a1f2 <|
  consChunk 288 0x8000000009fd6999d5e6a04c8000000011ef7244a7979dd9800000001ba593b826fb187e <|
  consChunk 288 0x80000000008a439b143a3f9880000000061e98b88ca2f7ce80000000037e3185bc2d6040 <|
  consChunk 288 0x8000000002c865b34cf9b2c580000000000f200ae2c9e6a28000000004aa958d3b88e04f <|
  consChunk 288 0x8000000001d8f8d543f65f368000000000d4196faff718b180000000012d5c65f283d3b1 <|
  consChunk 288 0x800000000007d940d5ae65cd80000000019e6fe355580c228000000000061d1bbb63b7fb <|
  consChunk 288 0x80000000000000000252717b800000000006728d446e70828000000000ee05132b49da73 <|
  0x800000000001e30e7dee6ed9800000000001c78410d8816f80000000000000000063e720

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3974` pass. -/
theorem node3974_first : firstCheck 3974 node3974 = true := by
  cega

/-- The fields `13` to `24` of the node `3974` pass. -/
theorem node3974_second : fieldsCheck 13 12 3974 node3974 = true := by
  cega

/-- The stored value of the node `3975`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3975 : ℕ :=
  consChunk 288 0x7fffffffffffff71112258867fffffffffffff65f4d8a5f18000000000000095a119b7f2 <|
  consChunk 288 0x7fffffffffffffa7904840348000000000000065bde145868000000000000076e00320a8 <|
  consChunk 288 0x800000000000003d1fbe80c67fffffffffffffe782def2ab8000000000000047a2fe102a <|
  consChunk 288 0x7fffffffffffffea5501f9828000000000000024af57b4917fffffffffffffcecdcc91eb <|
  consChunk 288 0x80000000000000190243447080000000000000088759a0177fffffffffffffe3576657bd <|
  consChunk 288 0x800000000000000c5e6538d87fffffffffffffeca39a9c1a800000000000000254cb6e78 <|
  consChunk 288 0x800000000000000036dc347c7ffffffffffffff062f523f2800000000000000a944ce121 <|
  consChunk 288 0x800000000000000b1ef113717fffffffffffffffa3c9d70a800000000000000eb3e7038d <|
  consChunk 288 0x80000000a84054f5a37ae876800000009eb3d40783196a3d7ffffffffffffffffb466472 <|
  consChunk 288 0x8000000049781102668b4a7d80000000643a4958e370c1268000000090c9f92e092db62d <|
  consChunk 288 0x800000000444def869c9cea88000000024803451e5c36d0e80000000378f16e430959fbe <|
  consChunk 288 0x8000000009a1f0ae330e971b80000000114858aedc9f53d2800000001a9e3c04698dcb5b <|
  consChunk 288 0x8000000000839490a626bd7d8000000005e7b0251f38d67780000000035ec99e52cf50ce <|
  consChunk 288 0x8000000002ad37179f5dbde080000000000ea65a1c3ca2858000000004803ed64189c88d <|
  consChunk 288 0x8000000001c80529ca44bc2e8000000000ca71818e1d6ca48000000001238e4d84addefa <|
  consChunk 288 0x8000000000070e2470d2d43980000000018e2870494e044f80000000000565bf7ec1725b <|
  consChunk 288 0x80000000000000000237e271800000000005be078cbbb9ae8000000000e427bcb9189ca8 <|
  0x800000000001dd54428d0e87800000000001bcc7285e3cc2800000000000000000618b77

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3975` pass. -/
theorem node3975_first : firstCheck 3975 node3975 = true := by
  cega

/-- The fields `13` to `24` of the node `3975` pass. -/
theorem node3975_second : fieldsCheck 13 12 3975 node3975 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
