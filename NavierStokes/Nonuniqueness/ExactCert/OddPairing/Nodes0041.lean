/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0029
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `328` to `335` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `328` to `335`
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

* `node0328` to `node0335`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0328_first`, `_second` to `node0335_first`, `_second`: the two tests of a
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

/-- The stored value of the node `328`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0328 : ℕ :=
  consChunk 288 0x8000000000000004128a49e9800000000000001b196e248f7fffffffffffffd94bad66f6 <|
  consChunk 288 0x7ffffffffffffff9af866fef800000000000000b4bbe47a88000000000000008b977a94c <|
  consChunk 288 0x7ffffffffffffffa22f818728000000000000001271671097fffffffffffffff39af2228 <|
  consChunk 288 0x7fffffffffffffffb82b3f0a7ffffffffffffffd962cea9980000000000000059a227a30 <|
  consChunk 288 0x8000000000000003b57273057ffffffffffffffe9ec2da697ffffffffffffffe631073a5 <|
  consChunk 288 0x800000000000000193286d5c7ffffffffffffffc0d3bb9fb7ffffffffffffffff20936b4 <|
  consChunk 288 0x80000000000000005ceb23a17fffffffffffffff4a7bef7080000000000000022833b14d <|
  consChunk 288 0x7ffffffffffffffc2f37a06e8000000000000000755644b67ffffffffffffffd7ff045d1 <|
  consChunk 288 0x8000000001dd506afae00bf4800000000441691c39d5f5117fffffffffffffffb8de68cf <|
  consChunk 288 0x800000000096d13573e05fe8800000000089e77c829fe9c180000000000e8b549a0c384e <|
  consChunk 288 0x80000000000314e58ca169ba800000000012c1767ad66cba80000000001ec1c8692d0e4b <|
  consChunk 288 0x800000000003e29d9f9e64d08000000000274816a42fae1b8000000000463b9edc65782f <|
  consChunk 288 0x800000000015a5eecc57c219800000000019d309eb85c1b28000000000024ed8f0932b0c <|
  consChunk 288 0x80000000000b35085c3c53a080000000001f3e3dc583aa52800000000011f8cb4a6b854a <|
  consChunk 288 0x800000000001646f88bf90bc80000000000be12c6a068a908000000000041256df7da279 <|
  consChunk 288 0x800000000011f1a02a0bd9d9800000000007244650c928b38000000000177adfbe26561a <|
  consChunk 288 0x8000000000000000268479648000000000054fba353b17c780000000000e7a183d7d623b <|
  0x8000000000006df4b78d29398000000000006dfe7cb1299d800000000000000002e7add3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `328` pass. -/
theorem node0328_first : firstCheck 328 node0328 = true := by
  cega

/-- The fields `13` to `24` of the node `328` pass. -/
theorem node0328_second : fieldsCheck 13 12 328 node0328 = true := by
  cega

/-- The stored value of the node `329`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0329 : ℕ :=
  consChunk 288 0x8000000000000003e154bae4800000000000001a8f4d67c37fffffffffffffd9fb0203ce <|
  consChunk 288 0x7ffffffffffffff9e736501b800000000000000b0fbb253a8000000000000008a0a7bff8 <|
  consChunk 288 0x7ffffffffffffffa3719f52180000000000000012b7129387fffffffffffffff241938db <|
  consChunk 288 0x7fffffffffffffffa72617c57ffffffffffffffdb8802e578000000000000005705468fb <|
  consChunk 288 0x8000000000000003ac7866ad7ffffffffffffffeb63c89a37ffffffffffffffe5b830b9a <|
  consChunk 288 0x80000000000000017b285ba77ffffffffffffffc21d74f9a7fffffffffffffffddf31426 <|
  consChunk 288 0x8000000000000000514711357fffffffffffffff6a5e9ed38000000000000002142337fb <|
  consChunk 288 0x7ffffffffffffffc43b9ef62800000000000000068ad46507ffffffffffffffd6fc585cd <|
  consChunk 288 0x8000000001da587ffcbec80d800000000442c636fc17739c7fffffffffffffffc4170ea6 <|
  consChunk 288 0x800000000095fb8fd83e15f880000000008c014409d3868180000000000e5f727b53f1e6 <|
  consChunk 288 0x8000000000033d7bb2f06c11800000000013dec157d51ea380000000001d46019d24cef5 <|
  consChunk 288 0x800000000003b74e59303293800000000025fc25e0adf198800000000046e5e1bcd8ce89 <|
  consChunk 288 0x800000000015918184df85ef80000000001acb29d1a5d61f800000000002803e15a6e4c0 <|
  consChunk 288 0x80000000000afc334f556b4880000000001ea0feb840380980000000001205a69489dd34 <|
  consChunk 288 0x80000000000181f051c8227f80000000000bdff39aaa4590800000000003a846abb36baa <|
  consChunk 288 0x800000000011aa049a26a8eb8000000000079cc1794631f1800000000018057da59e4e22 <|
  consChunk 288 0x800000000000000026ae51be800000000004efce5fbf3e8380000000000e37e2108c724c <|
  0x8000000000006e34e319f9108000000000006e3bf6f14801800000000000000002ea125e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `329` pass. -/
theorem node0329_first : firstCheck 329 node0329 = true := by
  cega

/-- The fields `13` to `24` of the node `329` pass. -/
theorem node0329_second : fieldsCheck 13 12 329 node0329 = true := by
  cega

/-- The stored value of the node `330`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0330 : ℕ :=
  consChunk 288 0x8000000000000003b2cef777800000000000001a05d568797fffffffffffffdaab3f8229 <|
  consChunk 288 0x7ffffffffffffffa1ed8ffcf800000000000000ad1f998a8800000000000000884ee225b <|
  consChunk 288 0x7ffffffffffffffa4c44348b80000000000000012f4e64c97fffffffffffffff0fb60158 <|
  consChunk 288 0x7fffffffffffffff978e2c997ffffffffffffffdd94be55c800000000000000546e2f5f5 <|
  consChunk 288 0x8000000000000003a1f20ca07ffffffffffffffecdd70e607ffffffffffffffe5606f5c3 <|
  consChunk 288 0x8000000000000001639f72077ffffffffffffffc372714b87fffffffffffffffc9e88ac9 <|
  consChunk 288 0x800000000000000044d9086d7fffffffffffffff88e0164c8000000000000001ff9488ab <|
  consChunk 288 0x7ffffffffffffffc5944f30780000000000000005b94f8327ffffffffffffffd615ee352 <|
  consChunk 288 0x8000000001d7641a7099d52e80000000044428e2ba3c116f7fffffffffffffffcef1e836 <|
  consChunk 288 0x8000000000951590535e2b8580000000008e134643cd0d6280000000000e3dd0cae68a4c <|
  consChunk 288 0x80000000000366c7a81ee891800000000015078f0067bbde80000000001bd1f015a58df3 <|
  consChunk 288 0x800000000003993b3ddd399a800000000024ad8b002228a0800000000047838ab90b8abc <|
  consChunk 288 0x8000000000157ca1e26435b480000000001bbd9f72f45469800000000002b793e70d02bd <|
  consChunk 288 0x80000000000ac063905aa1c980000000001dfeb7b88fb40c8000000000120789b7c4a0ad <|
  consChunk 288 0x800000000001ae7aae462b1880000000000bdfa6453f6e7280000000000348c5badf0fc7 <|
  consChunk 288 0x800000000011588b5f1ab61880000000000813b0ca2f60f880000000001889515536a17e <|
  consChunk 288 0x800000000000000026d953858000000000049414ffbf003980000000000dec5a99d84e36 <|
  0x8000000000006e75b97976a68000000000006e7a14ef3804800000000000000002ec7017

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `330` pass. -/
theorem node0330_first : firstCheck 330 node0330 = true := by
  cega

/-- The fields `13` to `24` of the node `330` pass. -/
theorem node0330_second : fieldsCheck 13 12 330 node0330 = true := by
  cega

/-- The stored value of the node `331`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0331 : ℕ :=
  consChunk 288 0x8000000000000003870f08b880000000000000197d1abf0a7fffffffffffffdb5c5712e1 <|
  consChunk 288 0x7ffffffffffffffa566afbd8800000000000000a9277e6e08000000000000008663df845 <|
  consChunk 288 0x7ffffffffffffffa62663dac800000000000000132b07cb17ffffffffffffffefc832485 <|
  consChunk 288 0x7fffffffffffffff896af7627ffffffffffffffdf87e060280000000000000051de6ede5 <|
  consChunk 288 0x800000000000000395ed77157ffffffffffffffee58dd3e47ffffffffffffffe529b721e <|
  consChunk 288 0x80000000000000014ca129f97ffffffffffffffc4d1e2f5d7fffffffffffffffb5f5f8a3 <|
  consChunk 288 0x800000000000000037a6cc5c7fffffffffffffffa5f53b1a8000000000000001ea8a53eb <|
  consChunk 288 0x7ffffffffffffffc6fbd655980000000000000004e1efc2b7ffffffffffffffd54b33b3d <|
  consChunk 288 0x8000000001d470d51ab754cf8000000004458d7c356f5b457fffffffffffffffd95bab88 <|
  consChunk 288 0x80000000009420bf28d476ca8000000000901eafe32c7f3b80000000000e269555f7472d <|
  consChunk 288 0x80000000000390a7901086408000000000163b18726ba77980000000001a66806308ea3d <|
  consChunk 288 0x800000000003886fa1303bd98000000000235c8734b6e3f680000000004813810a70c86a <|
  consChunk 288 0x800000000015674c3ec4323880000000001ca9d7269d2f5f800000000002f4a069aa8027 <|
  consChunk 288 0x80000000000a81f305d7911a80000000001d57f4fa373e43800000000011feb695bd1816 <|
  consChunk 288 0x800000000001e98d2502b44980000000000be03ea212b7c8800000000002f496f3d82883 <|
  consChunk 288 0x800000000010fd7c6b9b46f78000000000088841257b3b7680000000001905b8da2c7a02 <|
  consChunk 288 0x80000000000000002705874c8000000000043d4639b423d780000000000d980e5dcadb28 <|
  0x8000000000006eb6debb67bb8000000000006eb87ab1ac32800000000000000002eec6e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `331` pass. -/
theorem node0331_first : firstCheck 331 node0331 = true := by
  cega

/-- The fields `13` to `24` of the node `331` pass. -/
theorem node0331_second : fieldsCheck 13 12 331 node0331 = true := by
  cega

/-- The stored value of the node `332`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0332 : ℕ :=
  consChunk 288 0x80000000000000035de8fb3f8000000000000018f4ec56787fffffffffffffdc0e7cdf61 <|
  consChunk 288 0x7ffffffffffffffa8dbc5f74800000000000000a51660cc4800000000000000844c2d835 <|
  consChunk 288 0x7ffffffffffffffa79901bc38000000000000001358d00517ffffffffffffffeeaa336b0 <|
  consChunk 288 0x7fffffffffffffff7cb648717ffffffffffffffe161a97cb8000000000000004f55d5fac <|
  consChunk 288 0x800000000000000388890e767ffffffffffffffefd5f94737ffffffffffffffe512cfbe5 <|
  consChunk 288 0x8000000000000001364a22707ffffffffffffffc63a4942f7fffffffffffffffa22b8c45 <|
  consChunk 288 0x800000000000000029b46f6d7fffffffffffffffc18952708000000000000001d50b634b <|
  consChunk 288 0x7ffffffffffffffc870e19048000000000000000405a867b7ffffffffffffffd49c10152 <|
  consChunk 288 0x8000000001d17b839a69d3ca800000000446ef09963b10317fffffffffffffffe343c628 <|
  consChunk 288 0x8000000000931f36603666c0800000000092256c36ca04d880000000000e1a3dfadbdcc8 <|
  consChunk 288 0x800000000003baf177ba728e800000000017784bc3e6bc4f80000000001904b4cf2198a8 <|
  consChunk 288 0x80000000000384fad8e3923880000000002209348b5a5fab800000000048945787e96b7f <|
  consChunk 288 0x800000000015517d4c9bc5d280000000001d8f6c54731de5800000000003372ba5638375 <|
  consChunk 288 0x80000000000a414025ee62eb80000000001cad5337d2d6df800000000011eb8f7be16a65 <|
  consChunk 288 0x80000000000232888b1bc16f80000000000be1b6fefeb78c800000000002ac6fad3ab9b8 <|
  consChunk 288 0x800000000010992aaaab7eaa800000000008f9a03c58d39c8000000000197a100209fa30 <|
  consChunk 288 0x80000000000000002732f5c7800000000003ec141d81403780000000000d3b9451d77abb <|
  0x8000000000006ef7df396e558000000000006ef6b4891bd6800000000000000002f116ae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `332` pass. -/
theorem node0332_first : firstCheck 332 node0332 = true := by
  cega

/-- The fields `13` to `24` of the node `332` pass. -/
theorem node0332_second : fieldsCheck 13 12 332 node0332 = true := by
  cega

/-- The stored value of the node `333`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0333 : ℕ :=
  consChunk 288 0x800000000000000336f9b39180000000000000186cdecddb7fffffffffffffdcc21d1b0f <|
  consChunk 288 0x7ffffffffffffffac4785835800000000000000a0f1d7f47800000000000000820d77c57 <|
  consChunk 288 0x7ffffffffffffffa91ecda42800000000000000137cee9e07ffffffffffffffeda576911 <|
  consChunk 288 0x7fffffffffffffff715e8f0c7ffffffffffffffe3237fbfc8000000000000004cd2c60c4 <|
  consChunk 288 0x800000000000000379f0d1557fffffffffffffff154de5b77ffffffffffffffe51986729 <|
  consChunk 288 0x800000000000000120be57707ffffffffffffffc7a98ea117fffffffffffffff8e9c7f38 <|
  consChunk 288 0x80000000000000001b04e07b7fffffffffffffffdb7fedd38000000000000001bf220a81 <|
  consChunk 288 0x7ffffffffffffffc9f27092480000000000000003254f50b7ffffffffffffffd408cd433 <|
  consChunk 288 0x8000000001ce80ea073c5b8a8000000004484852f818ae7b7fffffffffffffffec9be8ba <|
  consChunk 288 0x8000000000921331c12453c580000000009429a96460bcae80000000000e1984a2749e5d <|
  consChunk 288 0x800000000003e578252e2cc1800000000018bdeeda280cdd800000000017ad7e7ca7b211 <|
  consChunk 288 0x8000000000038ef2a694e005800000000020b3af8fab492d800000000049048e3ab55025 <|
  consChunk 288 0x8000000000153b31dc63652380000000001e6e114455d06e8000000000037efe120efeda <|
  consChunk 288 0x800000000009fea953cdd0d980000000001bff74ac37fdea800000000011ce869754d6e7 <|
  consChunk 288 0x80000000000288b17c72443780000000000be409996c3a1280000000000270f0a61eb1e6 <|
  consChunk 288 0x8000000000102bf9619a4ff880000000000967016abfa66e800000000019e5b754df7476 <|
  consChunk 288 0x80000000000000002761a7c9800000000003a12bf1162e0580000000000cd78f45b86e78 <|
  0x8000000000006f384a4a0f8a8000000000006f3451c2d036800000000000000002f35f5a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `333` pass. -/
theorem node0333_first : firstCheck 333 node0333 = true := by
  cega

/-- The fields `13` to `24` of the node `333` pass. -/
theorem node0333_second : fieldsCheck 13 12 333 node0333 = true := by
  cega

/-- The stored value of the node `334`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0334 : ℕ :=
  consChunk 288 0x800000000000000311bdbee98000000000000017e46488d27fffffffffffffdd77c4e579 <|
  consChunk 288 0x7ffffffffffffffafa34a1c78000000000000009cc0ff2108000000000000007faf240de <|
  consChunk 288 0x7ffffffffffffffaabb6ea908000000000000001395b27ef7ffffffffffffffecbf281db <|
  consChunk 288 0x7fffffffffffffff674b7d227ffffffffffffffe4cf755f98000000000000004a52cd210 <|
  consChunk 288 0x80000000000000036a58c36f7fffffffffffffff2d5c21a67ffffffffffffffe53b1327e <|
  consChunk 288 0x80000000000000010c25a71b7ffffffffffffffc91d4737c7fffffffffffffff7b5dae70 <|
  consChunk 288 0x80000000000000000b9ae2637ffffffffffffffff3b8cbcc8000000000000001a8dad66f <|
  consChunk 288 0x7ffffffffffffffcb7fb38be8000000000000000241aebcb7ffffffffffffffd391e7501 <|
  consChunk 288 0x8000000001cb7e75e6502b508000000004499507f01f8ef67ffffffffffffffff55724cb <|
  consChunk 288 0x800000000090fe996e4e005f8000000000962d4d3770a27780000000000e25331e71abb6 <|
  consChunk 288 0x8000000000041010d3b0f98d80000000001a0acc6346a73f800000000016619ccaac8e44 <|
  consChunk 288 0x800000000003a6701b2c7b2e80000000001f5c3ec6234d6180000000004962d9b056dce0 <|
  consChunk 288 0x8000000000152466ae0b4cf380000000001f45723cc6900b800000000003cbdd379dd241 <|
  consChunk 288 0x800000000009ba88db4d8e2e80000000001b4ef5bbde8834800000000011a80d0c2b19fe <|
  consChunk 288 0x800000000002eb34d513009680000000000be7306a476b1180000000000242a1a4c5ef7b <|
  consChunk 288 0x80000000000fb6614aa6ce80800000000009cfa3a19a6c3980000000001a481bc9736fc9 <|
  consChunk 288 0x80000000000000002791a64f8000000000035d36c6b308b380000000000c6caf3ea4fe64 <|
  0x8000000000006f77cb6d1b978000000000006f70fdd5542d800000000000000002f5a0cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `334` pass. -/
theorem node0334_first : firstCheck 334 node0334 = true := by
  cega

/-- The fields `13` to `24` of the node `334` pass. -/
theorem node0334_second : fieldsCheck 13 12 334 node0334 = true := by
  cega

/-- The stored value of the node `335`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0335 : ℕ :=
  consChunk 288 0x8000000000000002edaf36af80000000000000175aed40007fffffffffffffde3003f86b <|
  consChunk 288 0x7ffffffffffffffb2e85b60b800000000000000988b0d8f88000000000000007d38b9e72 <|
  consChunk 288 0x7ffffffffffffffac729118080000000000000013a16829e7ffffffffffffffebfc7e704 <|
  consChunk 288 0x7fffffffffffffff5e64071b7ffffffffffffffe667ab53c80000000000000047d370b68 <|
  consChunk 288 0x800000000000000359f5bb7b7fffffffffffffff458de8ef7ffffffffffffffe5749b23f <|
  consChunk 288 0x8000000000000000f8a75ff47ffffffffffffffca93027de7fffffffffffffff6883db94 <|
  consChunk 288 0x7ffffffffffffffffb7a398d80000000000000000a14d99280000000000000019242c35f <|
  consChunk 288 0x7ffffffffffffffcd17ddc0d800000000000000015b9b7417ffffffffffffffd337ccbc9 <|
  consChunk 288 0x8000000001c872d11c5ad1bb80000000044ad2b2991305f57ffffffffffffffffd68d069 <|
  consChunk 288 0x80000000008fe2a1cae3f5db800000000098317a4a0ce5e480000000000e3df208be278c <|
  consChunk 288 0x8000000000043a989c73ff7080000000001b5de15652f927800000000015218a9f273f70 <|
  consChunk 288 0x800000000003cb87e996ca2680000000001e036f565d7af3800000000049ae60623bd62e <|
  consChunk 288 0x8000000000150d185a05e775800000000020151ad7a11e7d8000000000041d8775f4f512 <|
  consChunk 288 0x80000000000975326a31844080000000001a9c63c19a8fd68000000000117885a69d68f4 <|
  consChunk 288 0x800000000003592e538873f080000000000beb24f210892680000000000221f0898abf7d <|
  consChunk 288 0x80000000000f38f41575603080000000000a32d7390a92e480000000001aa0bd97cdc102 <|
  consChunk 288 0x800000000000000027c2fa7c80000000000320d8eead7ef880000000000bfbb221746523 <|
  0x8000000000006fb63e03eab28000000000006fac9418b816800000000000000002f7daf4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `335` pass. -/
theorem node0335_first : firstCheck 335 node0335 = true := by
  cega

/-- The fields `13` to `24` of the node `335` pass. -/
theorem node0335_second : fieldsCheck 13 12 335 node0335 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
