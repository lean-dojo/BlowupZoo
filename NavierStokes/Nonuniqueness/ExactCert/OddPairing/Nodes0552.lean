/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0540
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4416` to `4423` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4416` to `4423`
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

* `node4416` to `node4423`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4416_first`, `_second` to `node4423_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4416`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4416 : ℕ :=
  consChunk 288 0x80000000000004527644f552800000000000054c14c8296a7ffffffffffffa6fb10900c2 <|
  consChunk 288 0x8000000000000208464f3a087ffffffffffffd87ca3dc4ad7ffffffffffffcd764bfd530 <|
  consChunk 288 0x7ffffffffffffec58a6c69018000000000000084166db6ea7ffffffffffffe73a7d9dcf2 <|
  consChunk 288 0x800000000000005bfccbbef27fffffffffffff54f2e9874680000000000000e8b2199a34 <|
  consChunk 288 0x7fffffffffffff8314a7d3cd7fffffffffffff9f1529c18e8000000000000087a527070d <|
  consChunk 288 0x7fffffffffffffd17dc2e67e800000000000006cb5b7f63f800000000000000b6e947a1c <|
  consChunk 288 0x7fffffffffffffec4cef95d18000000000000044e31171ea7fffffffffffffbb22b4602e <|
  consChunk 288 0x7fffffffffffffca270cc0f67ffffffffffffff2a889b8f37fffffffffffffb87d89501f <|
  consChunk 288 0x800000058deae5729e8fbd4c80000006699b9465e56959c280000000000000071f4030ef <|
  consChunk 288 0x80000000e7ff8fe8367452c480000001a70c504520254c94800000036e65b989a2e2ab45 <|
  consChunk 288 0x800000000a2e8784ed2f7d808000000059b95eb3adafef928000000094b55acaf69e82e8 <|
  consChunk 288 0x8000000013724cfaf95f949b80000000256d8af1f69cd787800000003f5558beff6d992d <|
  consChunk 288 0x8000000006c8c96975ad15ff800000000a627ca93354b5a780000000053a6cfd84acfa65 <|
  consChunk 288 0x80000000061f467476776dde80000000003dfe2b61d6b108800000000866f366d64880b1 <|
  consChunk 288 0x80000000031436cab7b9a68f80000000025c27709380093c80000000016a89aa05fff8cb <|
  consChunk 288 0x8000000000321405b9c5027a8000000003e55a220086f6b1800000000036bbb906ef8e14 <|
  consChunk 288 0x800000000000000048ab8e8a80000000002703e46380a3c680000000027fc0b4a47d6c61 <|
  0x80000000000942d38f0ebee180000000000943a9fff56b65800000000000000003373cac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4416` pass. -/
theorem node4416_first : firstCheck 4416 node4416 = true := by
  cega

/-- The fields `13` to `24` of the node `4416` pass. -/
theorem node4416_second : fieldsCheck 13 12 4416 node4416 = true := by
  cega

/-- The stored value of the node `4417`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4417 : ℕ :=
  consChunk 288 0x80000000000004520632fd9b800000000000054dd2f86dad7ffffffffffffa6c11340e67 <|
  consChunk 288 0x80000000000002083dbe805f7ffffffffffffd8860c0cfc27ffffffffffffcd875618520 <|
  consChunk 288 0x7ffffffffffffec5d9161a9980000000000000841064644c7ffffffffffffe73b1c4d933 <|
  consChunk 288 0x800000000000005bea8a12b67fffffffffffff551229eec780000000000000e84b91fe86 <|
  consChunk 288 0x7fffffffffffff8309a274947fffffffffffff9f2c7ebbaa8000000000000087ca1e9498 <|
  consChunk 288 0x7fffffffffffffd19b20b57a800000000000006c9c5abaa9800000000000000b3fb96afa <|
  consChunk 288 0x7fffffffffffffec1d242c688000000000000044ab5980eb7fffffffffffffbb1324ad3d <|
  consChunk 288 0x7fffffffffffffca272c13d57ffffffffffffff2a847ee7a7fffffffffffffb8956c9c04 <|
  consChunk 288 0x800000058826b2e092c65def80000006647349007f7ba73d8000000000000006ef6c98f9 <|
  consChunk 288 0x80000000e6b1b43f09c8c1b580000001a4a35f983c55cf458000000369de7dfc2d968928 <|
  consChunk 288 0x800000000a2356f365dd59b78000000059571d04a0efeb8f8000000093faa0efa7190f72 <|
  consChunk 288 0x8000000013522f603d6c9eaf80000000253a692b136eaa81800000003f0e75197e28903f <|
  consChunk 288 0x8000000006bf2466109396a9800000000a5394572827eec5800000000531015cfe8b3851 <|
  consChunk 288 0x800000000616e9625c76e36880000000003da8249f50f0a180000000085c874b7acfe85a <|
  consChunk 288 0x800000000311a95e31ff851980000000025a23ac4f881e1080000000016965ebb1a37fe3 <|
  consChunk 288 0x800000000032985d145bddc08000000003e33ac43d9c1abb8000000000374c6256512be5 <|
  consChunk 288 0x800000000000000049adf0a3800000000026f5c42b1991c180000000027b251b1dde436e <|
  0x80000000000949b8a059fdf68000000000094a8b6f4df861800000000000000003369f85

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4417` pass. -/
theorem node4417_first : firstCheck 4417 node4417 = true := by
  cega

/-- The fields `13` to `24` of the node `4417` pass. -/
theorem node4417_second : fieldsCheck 13 12 4417 node4417 = true := by
  cega

/-- The stored value of the node `4418`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4418 : ℕ :=
  consChunk 288 0x800000000000045161196bcf800000000000054f539190d47ffffffffffffa68ac7df6c6 <|
  consChunk 288 0x800000000000020822ad7f4e7ffffffffffffd890ed540bf7ffffffffffffcd9a9ccaefe <|
  consChunk 288 0x7ffffffffffffec637d5d7b380000000000000840454683c7ffffffffffffe73cca57bdf <|
  consChunk 288 0x800000000000005bd5dc3e077fffffffffffff55372dcf7580000000000000e7d9f86165 <|
  consChunk 288 0x7fffffffffffff8303e56b7d7fffffffffffff9f48a732bc8000000000000087eb508bd8 <|
  consChunk 288 0x7fffffffffffffd1bd076845800000000000006c7df37332800000000000000b116c5d4f <|
  consChunk 288 0x7fffffffffffffebee8f2bc980000000000000446f3420577fffffffffffffbb0570ad0c <|
  consChunk 288 0x7fffffffffffffca285f7e387ffffffffffffff2ab0ec4747fffffffffffffb8b012a2c5 <|
  consChunk 288 0x80000005825f982fa063051b800000065f4431ea033bbe008000000000000006bd17871e <|
  consChunk 288 0x80000000e565b53c6d38d74e80000001a23da3d7fc97a6f2800000036559b088cb54cfd5 <|
  consChunk 288 0x800000000a182444dd48203a8000000058f4eca27d3afcb9800000009340996315a14482 <|
  consChunk 288 0x8000000013322954bf8e1d748000000025073a42bd78f378800000003ec7771e464a7484 <|
  consChunk 288 0x8000000006b58707f6022945800000000a44d5b1aa64c866800000000527a868a2a2effc <|
  consChunk 288 0x80000000060e97d88fa4786080000000003d513e520477a580000000085228ad16aeee59 <|
  consChunk 288 0x80000000030f22286f5a86d380000000025824c3fe546c148000000001683fd20cac98b5 <|
  consChunk 288 0x80000000003317aee05aa0118000000003e10572d2de1863800000000037dd5f313df3d5 <|
  consChunk 288 0x80000000000000004ab628a8800000000026e71a19767b288000000002767a20f9e3da47 <|
  0x80000000000950877ab996af800000000009515698683ba980000000000000000335f3e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4418` pass. -/
theorem node4418_first : firstCheck 4418 node4418 = true := by
  cega

/-- The fields `13` to `24` of the node `4418` pass. -/
theorem node4418_second : fieldsCheck 13 12 4418 node4418 = true := by
  cega

/-- The stored value of the node `4419`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4419 : ℕ :=
  consChunk 288 0x8000000000000450867fc769800000000000055095ded6887ffffffffffffa6583adeab4 <|
  consChunk 288 0x8000000000000207f4d859cc7ffffffffffffd89d4ace4127ffffffffffffcdb02402d4d <|
  consChunk 288 0x7ffffffffffffec6a6dc28e18000000000000083f224f2bb7ffffffffffffe73f8c45638 <|
  consChunk 288 0x800000000000005bbebd2d157fffffffffffff5561f854a880000000000000e75d41dc97 <|
  consChunk 288 0x7fffffffffffff83039aa5f47fffffffffffff9f69a940a1800000000000008808a08203 <|
  consChunk 288 0x7fffffffffffffd1e38978c4800000000000006c5a69029e800000000000000ae3c1cb17 <|
  consChunk 288 0x7fffffffffffffebc14e193780000000000000442ea761817fffffffffffffbaf9a745a7 <|
  consChunk 288 0x7fffffffffffffca2aabfb377ffffffffffffff2b0f313ed7fffffffffffffb8cd72954b <|
  consChunk 288 0x800000057c9591b05533e6d5800000065a0e474214c0cfb88000000000000006884dabdb <|
  consChunk 288 0x80000000e41b837c5fba7d02800000019fdb0d70c26052e78000000360d7490b0117e9c1 <|
  consChunk 288 0x800000000a0ceef0313c8241800000005892c8b12ea7ebab80000000928739888cf86902 <|
  consChunk 288 0x8000000013123a6e995459148000000024d3fcc058d93442800000003e805c598207a44c <|
  consChunk 288 0x8000000006abf122b7a5207c800000000a363f09f317a24780000000051e61dbba5e8aca <|
  consChunk 288 0x8000000006065164c852c57980000000003cf98cd311e414800000000847d5fd4c440bbd <|
  consChunk 288 0x80000000030ca056d0bccf618000000002562a82be9ab5f480000000016717ddad3a805a <|
  consChunk 288 0x8000000000339216f16d487f8000000003deb965d312ffaf8000000000386e6927a87ea2 <|
  consChunk 288 0x80000000000000004bc4535a800000000026d8298f7753ac800000000271c10057caad7e <|
  0x800000000009573ffd6e245b800000000009580b5a5c3e72800000000000000003353a2c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4419` pass. -/
theorem node4419_first : firstCheck 4419 node4419 = true := by
  cega

/-- The fields `13` to `24` of the node `4419` pass. -/
theorem node4419_second : fieldsCheck 13 12 4419 node4419 = true := by
  cega

/-- The stored value of the node `4420`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4420 : ℕ :=
  consChunk 288 0x800000000000044f7628eb0c8000000000000551996a266e7ffffffffffffa62974f6c48 <|
  consChunk 288 0x8000000000000207b421c9aa7ffffffffffffd8ab24ded007ffffffffffffcdc7ec8767a <|
  consChunk 288 0x7ffffffffffffec7263bbf388000000000000083d9c8b2a87ffffffffffffe7436495676 <|
  consChunk 288 0x800000000000005ba5329e117fffffffffffff559279f45580000000000000e6d57ca2bd <|
  consChunk 288 0x7fffffffffffff8308ded6777fffffffffffff9f8f87369280000000000000882200a6fc <|
  consChunk 288 0x7fffffffffffffd20eaffba9800000000000006c31ac8f55800000000000000ab6cb06d5 <|
  consChunk 288 0x7fffffffffffffeb9580dee68000000000000043e9c45e207fffffffffffffbaefd400bc <|
  consChunk 288 0x7fffffffffffffca2e1217447ffffffffffffff2ba0b42de7fffffffffffffb8ed7bb95a <|
  consChunk 288 0x8000000576c8e4a4a6e573e88000000654d1c7e894e155328000000000000006511b59f3 <|
  consChunk 288 0x80000000e2d32614ec14f4cd800000019d7bb0324b066239800000035c57799b6fbc1695 <|
  consChunk 288 0x800000000a01b7b38fd5143c800000005830b6ec247966e68000000091ce866136405c0c <|
  consChunk 288 0x8000000012f265dcabd783048000000024a0b58a6064e960800000003e392b381fc64427 <|
  consChunk 288 0x8000000006a262a663656914800000000a27d0a245c3c5e38000000005152e8c4ee24391 <|
  consChunk 288 0x8000000005fe165819aeaec080000000003ca10b175066d280000000083d8f22aabd52c8 <|
  consChunk 288 0x80000000030a23b243c720c380000000025434c7cca5cfa9800000000165eef37dab4a7f <|
  consChunk 288 0x80000000003407aa5e69c8808000000003dc566c81ae94ea800000000038ff37dd4d9411 <|
  consChunk 288 0x80000000000000004cd88dfd800000000026c91e26f8886e80000000026cfb30f776a074 <|
  0x8000000000095de20c9334ea8000000000095ea9991c92cf80000000000000000334730a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4420` pass. -/
theorem node4420_first : firstCheck 4420 node4420 = true := by
  cega

/-- The fields `13` to `24` of the node `4420` pass. -/
theorem node4420_second : fieldsCheck 13 12 4420 node4420 = true := by
  cega

/-- The stored value of the node `4421`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4421 : ℕ :=
  consChunk 288 0x800000000000044e301596b080000000000005525dff0c397ffffffffffffa5fe7af4d3c <|
  consChunk 288 0x8000000000000207609415637ffffffffffffd8ba79198857ffffffffffffcde1f3db6f9 <|
  consChunk 288 0x7ffffffffffffec7b5e931d48000000000000083bb3dfdf57ffffffffffffe74853b36b7 <|
  consChunk 288 0x800000000000005b894cfbcf7fffffffffffff55c89092e980000000000000e642d0000c <|
  consChunk 288 0x7fffffffffffff8313c181027fffffffffffff9fba3f0f418000000000000088377197a1 <|
  consChunk 288 0x7fffffffffffffd23e7af947800000000000006c03b9d930800000000000000a8a96bb52 <|
  consChunk 288 0x7fffffffffffffeb6b492b8f8000000000000043a0a729b47fffffffffffffbae7fe6450 <|
  consChunk 288 0x7fffffffffffffca328d785e7ffffffffffffff2c66eb0637fffffffffffffb910151740 <|
  consChunk 288 0x8000000570fa16fa7e46f339800000064f8f30afcd45acbc8000000000000006178cf13f <|
  consChunk 288 0x80000000e18cb8d03c41f19f800000019b1fc05dfdf336d68000000357daa8f0a40b1893 <|
  consChunk 288 0x8000000009f6807502b72fa48000000057cec6a4e130137180000000911693322f9ac1d0 <|
  consChunk 288 0x8000000012d2b1f79d11055f80000000246d6f36d0d9e5cd800000003df1f220246fb12c <|
  consChunk 288 0x800000000698dba6d18330fd800000000a198c69aced718980000000050c10473dfb3b45 <|
  consChunk 288 0x8000000005f5e7bb50c11dfb80000000003c479e595eaa0c800000000833554b61abeea0 <|
  consChunk 288 0x800000000307ac93ed31beba800000000252438aa92edf68800000000164c64efb40256f <|
  consChunk 288 0x8000000000347879b203a36b8000000003d9dce4f643d6cf8000000000398f8293191941 <|
  consChunk 288 0x80000000000000004df2f65a800000000026ba0da91829388000000002682a6238cb3465 <|
  0x800000000009646d94c2a01180000000000965314119a9f5800000000000000003339fa5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4421` pass. -/
theorem node4421_first : firstCheck 4421 node4421 = true := by
  cega

/-- The fields `13` to `24` of the node `4421` pass. -/
theorem node4421_second : fieldsCheck 13 12 4421 node4421 = true := by
  cega

/-- The stored value of the node `4422`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4422 : ℕ :=
  consChunk 288 0x800000000000044cb479ce2c8000000000000552e39fa7ad7ffffffffffffa5d74e62737 <|
  consChunk 288 0x8000000000000206fa5950ed7ffffffffffffd8cb42c97737ffffffffffffcdfe34d1f60 <|
  consChunk 288 0x7ffffffffffffec855c11e9a8000000000000083968c77547ffffffffffffe74e5862a8c <|
  consChunk 288 0x800000000000005b6b24bf747fffffffffffff56040bc4e180000000000000e5a577072b <|
  consChunk 288 0x7fffffffffffff832448031d7fffffffffffff9fe9cab0a1800000000000008848fecd17 <|
  consChunk 288 0x7fffffffffffffd272e3846a800000000000006bd09559b9800000000000000a5f3200ac <|
  consChunk 288 0x7fffffffffffffeb42c978af80000000000000435374aced7fffffffffffffbae22a33dc <|
  consChunk 288 0x7fffffffffffffca3815be1c7ffffffffffffff2d634a7407fffffffffffffb9351ef076 <|
  consChunk 288 0x800000056b29d90b7eefd2f4800000064a47262c3cff82b68000000000000005dbafad6b <|
  consChunk 288 0x80000000e04865eced0ec45c8000000198c788acf4e06b51800000035361615aa0b564f4 <|
  consChunk 288 0x8000000009eb4be341e4219780000000576d0daf375f448080000000905f7d16d58e4d4f <|
  consChunk 288 0x8000000012b327224b0db04b80000000243a381ef1f5610a800000003daac4cd4bb45261 <|
  consChunk 288 0x80000000068f5c5d10d2d5e9800000000a0b755a1f71b5cd800000000503097599571010 <|
  consChunk 288 0x8000000005edc71d90eee90780000000003bed1ef39a34f58000000008292a7c92043629 <|
  consChunk 288 0x8000000003053bb6d93e3a7980000000025056da386d785c8000000001639f60a8a92ec7 <|
  consChunk 288 0x800000000034e495b2c6fa608000000003d74d97d2c5591e80000000003a1f025f085f2b <|
  consChunk 288 0x80000000000000004f13aabd800000000026aafd82fb2f7880000000026350684b39ca3e <|
  0x8000000000096ae288a2d6338000000000096ba244d021da80000000000000000332c22f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4422` pass. -/
theorem node4422_first : firstCheck 4422 node4422 = true := by
  cega

/-- The fields `13` to `24` of the node `4422` pass. -/
theorem node4422_second : fieldsCheck 13 12 4422 node4422 = true := by
  cega

/-- The stored value of the node `4423`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4423 : ℕ :=
  consChunk 288 0x800000000000044b03a76d6c80000000000005532a6e0e237ffffffffffffa5b3eedee4f <|
  consChunk 288 0x800000000000020681acac2b7ffffffffffffd8dd7bf574a7ffffffffffffce1ca8b4a71 <|
  consChunk 288 0x7ffffffffffffec90593489180000000000000836bc0bad17ffffffffffffe755708456b <|
  consChunk 288 0x800000000000005b4ad5f11b7fffffffffffff5644b437d580000000000000e4fdb71f75 <|
  consChunk 288 0x7fffffffffffff833a72e4827fffffffffffffa01e20f03e800000000000008856b878f2 <|
  consChunk 288 0x7fffffffffffffd2abdf127d800000000000006b98489d4e800000000000000a34a9c4ac <|
  consChunk 288 0x7fffffffffffffeb1c23ee6480000000000000430256e6737fffffffffffffbade588be6 <|
  consChunk 288 0x7fffffffffffffca3ea089217ffffffffffffff2e97310d97fffffffffffffb95c75ae8d <|
  consChunk 288 0x800000056558e65628cd91cb8000000644fa56110f08e31880000000000000059d92a929 <|
  consChunk 288 0x80000000df065ccd6b18c85a8000000196735b8ba1af0dfa800000034eec38266ee46946 <|
  consChunk 288 0x8000000009e01cebe673af6680000000570ba3ea2a3786ff800000008fa9647db422e382 <|
  consChunk 288 0x800000001293ce3ac326d2238000000024071fa480911437800000003d63b88773cc534a <|
  consChunk 288 0x800000000685e522a2f56a608000000009fd8e9e0b70c6788000000004fa1ca00716bea2 <|
  consChunk 288 0x8000000005e5b647ff31adce80000000003b91644a13f9d480000000081f10f793875413 <|
  consChunk 288 0x800000000302d1f0cd3e8c9680000000024e6ed713b65e6c8000000001627b9f8b3319d4 <|
  consChunk 288 0x8000000000354c15c930609f8000000003d4a9803479972c80000000003aad74be9c2d2b <|
  consChunk 288 0x8000000000000000503ac9fb8000000000269bea86ce1d1880000000025e6f208d21ff13 <|
  0x8000000000097140da17eefe80000000000971fc95f9d2cf80000000000000000331ddf5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4423` pass. -/
theorem node4423_first : firstCheck 4423 node4423 = true := by
  cega

/-- The fields `13` to `24` of the node `4423` pass. -/
theorem node4423_second : fieldsCheck 13 12 4423 node4423 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
