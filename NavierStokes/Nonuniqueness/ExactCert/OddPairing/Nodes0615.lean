/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0603
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4920` to `4927` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4920` to `4927`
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

* `node4920` to `node4927`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4920_first`, `_second` to `node4927_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4920`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4920 : ℕ :=
  consChunk 288 0x7ffffffffff569afa623586b7fffffffffed37282dbc95a380000000000d893b842f65d8 <|
  consChunk 288 0x7ffffffffffb97fd5151daab800000000006d42a195ca595800000000006dc5ddac6c4d3 <|
  consChunk 288 0x800000000002e423be1464197ffffffffffe9ae46de8fcfc800000000003f2532727c447 <|
  consChunk 288 0x7fffffffffff6fc8c96d0f4c800000000001e46572ba222d7ffffffffffdb980b9aa8925 <|
  consChunk 288 0x80000000000139ad226480c3800000000000dc174a6980e27ffffffffffeb0521d2c46de <|
  consChunk 288 0x800000000000521b4579b0fa7ffffffffffef6c4a59949a77fffffffffffcda917df663b <|
  consChunk 288 0x80000000000036d2eed228cc7fffffffffff3d7ef6400c1d8000000000008edf0a0dc485 <|
  consChunk 288 0x8000000000007df451b1ce398000000000001f82ebda20d7800000000000b9758845c864 <|
  consChunk 288 0x8000007ae6587aeedd9ecfa08000003960d5f57892b50fb07ffffffffffffc5d650b5aba <|
  consChunk 288 0x8000000ff7a15284515764948000001100c969badd87d99c8000002861c4a676b3ff2d60 <|
  consChunk 288 0x80000000d58acb6a3c9604b880000005087b831448a7a64b800000076855b0cbfe1796cc <|
  consChunk 288 0x800000013298d264fb506b1e80000001be129b54edb3e9b9800000032ab044bfebcc23eb <|
  consChunk 288 0x800000004b329d708459224b8000000086e1c1c7adb2e098800000003b7359f1d7bab11c <|
  consChunk 288 0x800000006adf250ad67e016480000000010d5e30ff662ff9800000007f649d933b6d067d <|
  consChunk 288 0x800000002adcab2c64dc1ca680000000211c7c64cae91b938000000009a1248bf4ab8f11 <|
  consChunk 288 0x80000000018f7717837142e8800000003550cad78136d6f78000000002211b7361a640c1 <|
  consChunk 288 0x80000000000047ebe045dde28000000000284241c6974d6380000000140e284b389d31dc <|
  0x80000000004bd893dd3f8397800000000048c9668ac6a82d8000000000000008414bd250

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4920` pass. -/
theorem node4920_first : firstCheck 4920 node4920 = true := by
  cega

/-- The fields `13` to `24` of the node `4920` pass. -/
theorem node4920_second : fieldsCheck 13 12 4920 node4920 = true := by
  cega

/-- The stored value of the node `4921`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4921 : ℕ :=
  consChunk 288 0x7ffffffffff5785a31f830737fffffffffed412b05bc22b680000000000d939a84c6978e <|
  consChunk 288 0x7ffffffffffba00bfff98114800000000006cf6e1b1f1b08800000000006d2ef34082f29 <|
  consChunk 288 0x800000000002df9a61c1baac7ffffffffffe9e539626559a800000000003f0b6d0e81821 <|
  consChunk 288 0x7fffffffffff7428ec78253b800000000001e39217075b787ffffffffffdbb87985d5908 <|
  consChunk 288 0x80000000000139399641ea94800000000000da45e5ddb2cf7ffffffffffeb0a968ec7d00 <|
  consChunk 288 0x80000000000051ae111e7ff77ffffffffffef8c7785d9e727fffffffffffcc2b338c371a <|
  consChunk 288 0x80000000000038015db87d607fffffffffff3d13fe6f88188000000000008d5b3a55a680 <|
  consChunk 288 0x8000000000007dbcd5490e378000000000001edd38198808800000000000b7f836c91519 <|
  consChunk 288 0x8000007a2f8f81d98546e7608000003977a1e13c9b9fd3107ffffffffffffc94ca1a77b2 <|
  consChunk 288 0x8000000fd91d5a67cceac4ec80000010cfd83b83cddae11c80000027e6e8fae4e6f2f178 <|
  consChunk 288 0x80000000d1fea580e3497d238000000501361480bad9b1aa800000074dd3f7e3af074c7c <|
  consChunk 288 0x8000000130f95a1a13c4bee380000001ba0cb705d477feee80000003209c07df2e0692ed <|
  consChunk 288 0x800000004a16bddc004107f08000000085cf60852f198347800000003977e360deb0cdba <|
  consChunk 288 0x80000000694486f6e4844c9980000000011cddb633fce419800000007f074100d26a454d <|
  consChunk 288 0x800000002af64587090eaf1f80000000208a226ef94bc76a80000000096ba4247aefe050 <|
  consChunk 288 0x80000000018ac602aa51077b8000000034869fb57fb97b89800000000230649204b68ad4 <|
  consChunk 288 0x800000000000497e0c6396ab80000000002628c35aafd0ac8000000013e3a31b46c9ffa4 <|
  0x80000000004b975ab4ff346b800000000048840ae92066dc80000000000000085762d8f5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4921` pass. -/
theorem node4921_first : firstCheck 4921 node4921 = true := by
  cega

/-- The fields `13` to `24` of the node `4921` pass. -/
theorem node4921_second : fieldsCheck 13 12 4921 node4921 = true := by
  cega

/-- The stored value of the node `4922`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4922 : ℕ :=
  consChunk 288 0x7ffffffffff58e540af97b9d7fffffffffed576a9d0d314e80000000000d9637eb59d129 <|
  consChunk 288 0x7ffffffffffbab45a619500d800000000006c63a153899fd800000000006c4c55c240c13 <|
  consChunk 288 0x800000000002d90411438c4d7ffffffffffea2dab0524db7800000000003ec9f04c692a1 <|
  consChunk 288 0x7fffffffffff792716443ef4800000000001e183df9a1cfd7ffffffffffdbf0a2a710615 <|
  consChunk 288 0x80000000000137f8fa2f014f800000000000d7d2ad8c1fab7ffffffffffeb1c968d2fdf9 <|
  consChunk 288 0x800000000000510e1263e6a17ffffffffffefb8adef741ee7fffffffffffcab2f41186df <|
  consChunk 288 0x800000000000392180ba28f67fffffffffff3d1baf9071a38000000000008b6b3e187951 <|
  consChunk 288 0x8000000000007d396e4c3ff68000000000001e1698565771800000000000b5f12d04af77 <|
  consChunk 288 0x8000007931b9b68c1e579860800000396eb7233f3bfd0ec07ffffffffffffccdd69946e8 <|
  consChunk 288 0x8000000fb18381fa4b40613880000010952ea52f94cf17a880000027557ea38586b65eb8 <|
  consChunk 288 0x80000000cdf52124bb58870a80000004f716bbe0e09fe19e800000072f28b46b54603ef8 <|
  consChunk 288 0x800000012ea720e5fbf809f780000001b50c7d1a9727eb928000000314be020b9b5f85e0 <|
  consChunk 288 0x8000000048d0591a117fb052800000008476d508dc698eff80000000375fa7b5586955d4 <|
  consChunk 288 0x80000000676d2fbd394812a180000000012cda1ae50df238800000007e5d6b139f61dc5e <|
  consChunk 288 0x800000002af84b5d92b29c53800000001fe585a2c2aacc72800000000932545090659fcf <|
  consChunk 288 0x800000000184c2571c1ce6e880000000339c5809f5e9e93680000000023f751e4f75a6f8 <|
  consChunk 288 0x8000000000004b0d4faaebb28000000000240e656955abb98000000013afd17c305efa0c <|
  0x80000000004b3fd214499df8800000000048292e2c2e3d1180000000000000086d101cf7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4922` pass. -/
theorem node4922_first : firstCheck 4922 node4922 = true := by
  cega

/-- The fields `13` to `24` of the node `4922` pass. -/
theorem node4922_second : fieldsCheck 13 12 4922 node4922 = true := by
  cega

/-- The stored value of the node `4923`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4923 : ℕ :=
  consChunk 288 0x7ffffffffff5abda86fc915f7fffffffffed7a60c76fcc8680000000000d90b24475544c <|
  consChunk 288 0x7ffffffffffbb9c2c5fe12b2800000000006b8632823e881800000000006b1b85bc1e4d5 <|
  consChunk 288 0x800000000002d0500b6562c27ffffffffffea881531c00a5800000000003e5f2a27d5fa6 <|
  consChunk 288 0x7fffffffffff7ec49ae9c912800000000001de2e20de52ab7ffffffffffdc415f321721a <|
  consChunk 288 0x80000000000135e28337b50c800000000000d4b8f70a72ec7ffffffffffeb3b9b1472ecc <|
  consChunk 288 0x800000000000503a3d5270eb7ffffffffffeff14485cdd197fffffffffffc9423a120eaf <|
  consChunk 288 0x8000000000003a31823768337fffffffffff3d9be62575a0800000000000890c460ccdc0 <|
  consChunk 288 0x8000000000007c670a4615198000000000001d2e0ae27ae4800000000000b35ca56d6c35 <|
  consChunk 288 0x80000077ec33eebbe33a60c08000003945288d80732bf6407ffffffffffffd08271f4ce3 <|
  consChunk 288 0x8000000f80c9841ca9a151408000001050d885058945f4c880000026adae361d5500fa10 <|
  consChunk 288 0x80000000c970cee8efe767e580000004ea16b8842fbf8ac3800000070c60ca1be9a3670e <|
  consChunk 288 0x800000012ba074b6004ec77580000001af11a1bafcffe32880000003071a039543fed65b <|
  consChunk 288 0x800000004760126279a440298000000082d7b7c2206e3f8f80000000352d192d10c946c0 <|
  consChunk 288 0x80000000655a27c2cbb615f580000000013d471dffda5fad800000007d65e057c951f298 <|
  consChunk 288 0x800000002ae1e5968aedb522800000001f2f0cc2b77095b88000000008f55d4abbf0e0cc <|
  consChunk 288 0x80000000017d6cc802a9669080000000329291c4e5ac0ffa80000000024e393d892391d9 <|
  consChunk 288 0x8000000000004c98b7bd186d800000000021f6b4723c38a6800000001372946f404e6f34 <|
  0x80000000004ad1b0941f3ec5800000000047b86eab26be82800000000000000882648e54

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4923` pass. -/
theorem node4923_first : firstCheck 4923 node4923 = true := by
  cega

/-- The fields `13` to `24` of the node `4923` pass. -/
theorem node4923_second : fieldsCheck 13 12 4923 node4923 = true := by
  cega

/-- The stored value of the node `4924`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4924 : ℕ :=
  consChunk 288 0x7ffffffffff5d123c08148e97fffffffffedaa7bdfe4bd1880000000000d82ae36018c9d <|
  consChunk 288 0x7ffffffffffbcb989e754e46800000000006a5c2a3572cbf80000000000699a4fb7f924b <|
  consChunk 288 0x800000000002c56f9efedfad7ffffffffffeaf4de42becc9800000000003dc9acb586aa9 <|
  consChunk 288 0x7fffffffffff8501fbdd3de0800000000001d9854db7f1ea7ffffffffffdcab70c43a287 <|
  consChunk 288 0x80000000000132ee1c0e4ea7800000000000d0f4c39e971c7ffffffffffeb68125bb7064 <|
  consChunk 288 0x8000000000004f31b90a3dcb7fffffffffff036854f898537fffffffffffc7dafbd80521 <|
  consChunk 288 0x8000000000003b2f80a14f087fffffffffff3e9a2cc21388800000000000863bf9933152 <|
  consChunk 288 0x8000000000007b42ce882cea8000000000001c22b8c06411800000000000b03776ab927a <|
  consChunk 288 0x800000765ec6025dfc8e376080000038fa310aac49cc36e07ffffffffffffd4351e0be87 <|
  consChunk 288 0x8000000f46f2e58f2a6f10408000001002f186d9bf4d3f2480000025efc4c5fc9c5fe390 <|
  consChunk 288 0x80000000c4751a536189551880000004da3382075845451980000006e59013ec2488a53c <|
  consChunk 288 0x8000000127e4ac23339ffc4b80000001a81d5caa431d5b1180000002f7b6c399e6a6931c <|
  consChunk 288 0x8000000045c6d5c7e8d075608000000080f2051892f40ec28000000032e2e8ffb01cc94e <|
  consChunk 288 0x80000000630cdd120a364fbb80000000014e169e7727eaf9800000007c1fd78a98090e44 <|
  consChunk 288 0x800000002ab25b4dded141cf800000001e673f36d24174128000000008b4ec4d7eb5ebf5 <|
  consChunk 288 0x800000000174c9aa91741fd080000000316a221816e311bf80000000025c9bf0b4882480 <|
  consChunk 288 0x8000000000004e1f4ad5746f80000000001fe509c0a24c7e80000000132bd93d93d20ec0 <|
  0x80000000004a4caef2e408b3800000000047318696a2f55c80000000000000089749cbbc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4924` pass. -/
theorem node4924_first : firstCheck 4924 node4924 = true := by
  cega

/-- The fields `13` to `24` of the node `4924` pass. -/
theorem node4924_second : fieldsCheck 13 12 4924 node4924 = true := by
  cega

/-- The stored value of the node `4925`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4925 : ℕ :=
  consChunk 288 0x7ffffffffff5fe5dda607e137fffffffffede81d6fe0cba580000000000d6bd76ae7e1f3 <|
  consChunk 288 0x7ffffffffffbe0d8dad602298000000000068e367e81b4d18000000000067c6d400557b9 <|
  consChunk 288 0x800000000002b8565fc2f6577ffffffffffeb7457e0f45c4800000000003d08326a21d40 <|
  consChunk 288 0x7fffffffffff8bdedd5fae81800000000001d37f1ae24e607ffffffffffdd2f7fff36bbd <|
  consChunk 288 0x8000000000012f147cc5551d800000000000cc82cfe45c977ffffffffffeba25e45c7541 <|
  consChunk 288 0x8000000000004df3e30227967fffffffffff088ac44b8dcc7fffffffffffc67f42902956 <|
  consChunk 288 0x8000000000003c1991323ed87fffffffffff401badfa204080000000000082f880aff6c3 <|
  consChunk 288 0x80000000000079ca1f91067a8000000000001af3fa51b272800000000000ac7f2113c8ab <|
  consChunk 288 0x8000007489a8c440c4a79100800000388d373e8c226c41e87ffffffffffffd7ee7e2d37c <|
  consChunk 288 0x8000000f0411a4b4f35d635c8000000faba5bc8e94224a50800000251c353c50b26a3fc0 <|
  consChunk 288 0x80000000bf064e5bef79d75380000004c76f02e940db7c9080000006bad199b5894a8080 <|
  consChunk 288 0x8000000123743595e53fd6cf80000001a032798a50f161f380000002e69df9ccad736bbf <|
  consChunk 288 0x800000004405da2a779e2ef7800000007ec6226cf8f4060580000000308404f89d5836be <|
  consChunk 288 0x80000000608725b04482cb9e80000000015f38a14f028b9c800000007a8b00e779e080b1 <|
  consChunk 288 0x800000002a6914ea7b0838a9800000001d8ec59e0bf4bb738000000008713383263f9184 <|
  consChunk 288 0x80000000016ae12243e20ef5800000003024166956d808ff80000000026a8731cbcd3e20 <|
  consChunk 288 0x8000000000004fa008a351b880000000001ddc86a6bd1ed18000000012db9a592bc6a4ec <|
  0x800000000049b08250bf5e37800000000046942e9ca735bc8000000000000008abb21eec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4925` pass. -/
theorem node4925_first : firstCheck 4925 node4925 = true := by
  cega

/-- The fields `13` to `24` of the node `4925` pass. -/
theorem node4925_second : fieldsCheck 13 12 4925 node4925 = true := by
  cega

/-- The stored value of the node `4926`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4926 : ℕ :=
  consChunk 288 0x7ffffffffff633ae45049d617fffffffffee3398d915fa6280000000000d4be18293f603 <|
  consChunk 288 0x7ffffffffffbf99143a10d2a80000000000671a1d2caa72080000000000659f8e4e7727c <|
  consChunk 288 0x800000000002a8fa5b099c9c7ffffffffffec06bd64ddab7800000000003c19a2675760d <|
  consChunk 288 0x7fffffffffff9359fc49034d800000000001cc12a2b66b917ffffffffffddce1a1e0ebdd <|
  consChunk 288 0x8000000000012a4f42f89b22800000000000c760a306030c7ffffffffffebead314920d6 <|
  consChunk 288 0x8000000000004c80528b99847fffffffffff0e7e62db212c7fffffffffffc531277b5ae0 <|
  consChunk 288 0x8000000000003cedc2bf52fd7fffffffffff422525b708f58000000000007f408db0ecd9 <|
  consChunk 288 0x80000000000077faa8beb4dc80000000000019a15b923f64800000000000a831dbbcdce0 <|
  consChunk 288 0x800000726d8b783d458556e080000037fdd125b6e38e11c07ffffffffffffdba7646f5d1 <|
  consChunk 288 0x8000000eb846df405d0470308000000f4b3223f0062b4be08000002433998af0bb6d4dc8 <|
  consChunk 288 0x80000000b929995b4ce48b6480000004b1cfd0c5a596a134800000068c47bef3221226ff <|
  consChunk 288 0x800000011e50a64fe7d92765800000019755678376b11ea480000002d3dc765f9ab682ae <|
  consChunk 288 0x80000000421ea2ad3e4ff3b8800000007c54e323fd590770800000002e1394db8a90b7df <|
  consChunk 288 0x800000005dcb4193ae3bec0b8000000001709b559242fac38000000078a78d797b7f3fff <|
  consChunk 288 0x800000002a059f529cb39cf4800000001ca66a208e95c58480000000082a6a0730f3bea1 <|
  consChunk 288 0x80000000015fbf3b272a6e4a800000002ec1b5051dc8fba5800000000277e40ef84a9c53 <|
  consChunk 288 0x8000000000005119eb3ac84a80000000001be010f2984236800000001281e03c9cb216de <|
  0x800000000048fce598961582800000000045e0272999821b8000000000000008bf967ac8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4926` pass. -/
theorem node4926_first : firstCheck 4926 node4926 = true := by
  cega

/-- The fields `13` to `24` of the node `4926` pass. -/
theorem node4926_second : fieldsCheck 13 12 4926 node4926 = true := by
  cega

/-- The stored value of the node `4927`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4927 : ℕ :=
  consChunk 288 0x7ffffffffff67131067ccd6d7fffffffffee8d32051fcffa80000000000d22890338dd3e <|
  consChunk 288 0x7ffffffffffc15cb705b37b78000000000064fed532db29a8000000000063235d52e20b1 <|
  consChunk 288 0x80000000000297544c28f7087ffffffffffecac323bbf2d7800000000003afd14c6a8df2 <|
  consChunk 288 0x7fffffffffff9b71240d0178800000000001c33888f6f1a27ffffffffffde87ae8733b6b <|
  consChunk 288 0x80000000000124990a2ec9e7800000000000c18c9d6f36207ffffffffffec41b61764efd <|
  consChunk 288 0x8000000000004ad6dc9fd2d97fffffffffff1544f88d0fb87fffffffffffc3f2d132ee4b <|
  consChunk 288 0x8000000000003daa2096d2327fffffffffff44bad209dbf68000000000007b1366754765 <|
  consChunk 288 0x80000000000075d264574580800000000000182a9fc16de1800000000000a34ea108df04 <|
  consChunk 288 0x800000700b98b1462f857240800000374bc7a92e9d47cd207ffffffffffffdf587916a0f <|
  consChunk 288 0x8000000e63c36a87d2f646a48000000ee1e516e995a1a3ec8000002336b3b1299f691258 <|
  consChunk 288 0x80000000b2e5102daf3bef0f80000004996161610d4e1676800000065a1c6902e73a234a <|
  consChunk 288 0x80000001187cc8fe3e55d2d7800000018d8c48157040fba680000002bf82373911049eb1 <|
  consChunk 288 0x800000004012ffa528790f7980000000799f8da76f546fa5800000002b94f78267d685bc <|
  consChunk 288 0x800000005adbdc1d517afdff8000000001822b142a74ca578000000076763652cbc691e0 <|
  consChunk 288 0x800000002987af3af016b208800000001baf1881393dbb668000000007e0cbf5c50e0d3a <|
  consChunk 288 0x80000000015373f26afc743f800000002d447d7f3769e7888000000002849ac2b6e089a3 <|
  consChunk 288 0x800000000000528be81c2407800000000019f250638ecb7b80000000121ec24b038e1b5f <|
  0x80000000004831a3bcac99ae800000000045153e8e9c560a8000000000000008d2efc04f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4927` pass. -/
theorem node4927_first : firstCheck 4927 node4927 = true := by
  cega

/-- The fields `13` to `24` of the node `4927` pass. -/
theorem node4927_second : fieldsCheck 13 12 4927 node4927 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
