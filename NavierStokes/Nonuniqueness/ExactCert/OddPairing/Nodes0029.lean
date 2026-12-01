/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0017
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `232` to `239` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `232` to `239`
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

* `node0232` to `node0239`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0232_first`, `_second` to `node0239_first`, `_second`: the two tests of a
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

/-- The stored value of the node `232`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0232 : ℕ :=
  consChunk 288 0x800000000000002237bfbbe7800000000000003cba565f387fffffffffffffbafa2096e8 <|
  consChunk 288 0x7fffffffffffffef6110155c800000000000000784589ada7ffffffffffffff671304000 <|
  consChunk 288 0x800000000000000cb49d3f517ffffffffffffff97f5848178000000000000011428fd328 <|
  consChunk 288 0x80000000000000043f9919fc7ffffffffffffffdb6f3dd327ffffffffffffffb62b9ed25 <|
  consChunk 288 0x7ffffffffffffff5168dc5997ffffffffffffffc877fdb4480000000000000079798ab6b <|
  consChunk 288 0x7ffffffffffffff9f23a76538000000000000007f3562454800000000000000065405e40 <|
  consChunk 288 0x800000000000000291bda7f080000000000000034599905a7ffffffffffffffe1dcf396d <|
  consChunk 288 0x8000000000000007005cd15c800000000000000026e9d1e480000000000000035a2f3bbf <|
  consChunk 288 0x8000000002988d746fda1f9d80000000036ac93288d6ccd680000000000000015ec405dd <|
  consChunk 288 0x80000000002e0202744e6b07800000000018b4cbaf64ab378000000000ce63dfd78d990f <|
  consChunk 288 0x80000000000c52dffd9156be800000000051febf75f4a3c0800000000060f6a8545f598a <|
  consChunk 288 0x800000000008cd754c3bd323800000000007a3a1495a94dd80000000002676f5a9aa3dd7 <|
  consChunk 288 0x8000000000210b78517af93e800000000015f72bdac46fa980000000000f28699e71c538 <|
  consChunk 288 0x8000000000171b7f56679ac68000000000064671a9f74e8b800000000027d75fe799b632 <|
  consChunk 288 0x80000000000303f81001b10b80000000001571ca34bf31f780000000000dd78a2e518055 <|
  consChunk 288 0x80000000000a08346bb2fdd280000000000645d7efc0ec9b800000000008a775f8387844 <|
  consChunk 288 0x80000000000000001ea5b8dc8000000000082a8ecd98d1d2800000000011260d27f4e48f <|
  0x80000000000053c415ef0c048000000000005461259278b1800000000000000001e58145

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `232` pass. -/
theorem node0232_first : firstCheck 232 node0232 = true := by
  cega

/-- The fields `13` to `24` of the node `232` pass. -/
theorem node0232_second : fieldsCheck 13 12 232 node0232 = true := by
  cega

/-- The stored value of the node `233`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0233 : ℕ :=
  consChunk 288 0x8000000000000021ecc69d10800000000000003c9bad0f147fffffffffffffbaf955eeda <|
  consChunk 288 0x7fffffffffffffef342671628000000000000007d547f2fd7ffffffffffffff6cc8d1969 <|
  consChunk 288 0x800000000000000c7b380c0d7ffffffffffffff9894a0d0780000000000000113d0cea7c <|
  consChunk 288 0x800000000000000465d9ad447ffffffffffffffd6d4b733a7ffffffffffffffbb586feb0 <|
  consChunk 288 0x7ffffffffffffff51616dccd7ffffffffffffffc7add47198000000000000007c2faba01 <|
  consChunk 288 0x7ffffffffffffffa173f6b618000000000000007cfc3656080000000000000005fc1ff2f <|
  consChunk 288 0x8000000000000002774f41dd8000000000000002f77f13fb7ffffffffffffffe4097d7e6 <|
  consChunk 288 0x80000000000000072567a44b8000000000000000017a1ebc8000000000000003a839252f <|
  consChunk 288 0x8000000002980d16c1adf19580000000036de76ebb22ddc480000000000000017af2f1b7 <|
  consChunk 288 0x80000000002f90f76ddd496d800000000017f53990fe01d58000000000cb5ea6bae9b030 <|
  consChunk 288 0x80000000000c2ca2d1958545800000000051958f17c7a6f58000000000625ea21f8c2415 <|
  consChunk 288 0x8000000000096ef52ce8bb2a80000000000748cd9af6bfd38000000000250b0e37b27558 <|
  consChunk 288 0x800000000020efc40220e91d800000000016947e4cfaec5180000000000fb4bce1d7ce65 <|
  consChunk 288 0x8000000000168bcb13a9b5c680000000000668601d13129c800000000027b8191e92c135 <|
  consChunk 288 0x800000000002a6f3c4f3183980000000001567f4a8f310fb80000000000d40e31feac312 <|
  consChunk 288 0x80000000000a302c0fdbddd5800000000006d3e7b929b721800000000008964c5bb5024a <|
  consChunk 288 0x80000000000000001ebbb5ab8000000000083ca2917e2279800000000011ca373267f61a <|
  0x800000000000540e4228b56e80000000000054aab9b3f260800000000000000001e6a9ff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `233` pass. -/
theorem node0233_first : firstCheck 233 node0233 = true := by
  cega

/-- The fields `13` to `24` of the node `233` pass. -/
theorem node0233_second : fieldsCheck 13 12 233 node0233 = true := by
  cega

/-- The stored value of the node `234`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0234 : ℕ :=
  consChunk 288 0x8000000000000021a103c970800000000000003c7b9ee8b47fffffffffffffbafa0863f2 <|
  consChunk 288 0x7fffffffffffffef090da40c8000000000000008252d96887ffffffffffffff727ced9eb <|
  consChunk 288 0x800000000000000c40413ee27ffffffffffffff993f638c68000000000000011358903ed <|
  consChunk 288 0x80000000000000048b0be03a7ffffffffffffffd2483ccd67ffffffffffffffc08b71a4a <|
  consChunk 288 0x7ffffffffffffff5184ac62c7ffffffffffffffc6e9560db8000000000000007ec286271 <|
  consChunk 288 0x7ffffffffffffffa3e096b4b8000000000000007aa69b4d480000000000000005b26a528 <|
  consChunk 288 0x80000000000000025ca38b798000000000000002a897c4387ffffffffffffffe635543c8 <|
  consChunk 288 0x8000000000000007475027c27fffffffffffffffdcc704a98000000000000003f4bfeaaf <|
  consChunk 288 0x8000000002978818641cff1080000000037106c6d31b9322800000000000000195a738b4 <|
  consChunk 288 0x800000000031265402b3e7b080000000001741feb35a1b438000000000c85bc15ee6a0fe <|
  consChunk 288 0x80000000000c04630e8a65a18000000000511d2ab3c602c3800000000063bbbb8b11bcdc <|
  consChunk 288 0x80000000000a19e23c79645b800000000006fd84dffcc4118000000000239f2c4ad1d72f <|
  consChunk 288 0x800000000020d2b92537e2d68000000000172b118a87a72380000000001040730f2c1f85 <|
  consChunk 288 0x800000000015f6ca484d04518000000000068cb01193680f80000000002788e103e742f9 <|
  consChunk 288 0x8000000000025a6ac204dcee8000000000155d4f02f54c4e80000000000cab69c0e5df14 <|
  consChunk 288 0x80000000000a574117d3bffe8000000000076f17c0a6245880000000000885b98c0eedc7 <|
  consChunk 288 0x80000000000000001ed16db28000000000084bec9c016ce4800000000012662f2c26711f <|
  0x80000000000054590ec0ffcb80000000000054f4e9d6754b800000000000000001e7cdf7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `234` pass. -/
theorem node0234_first : firstCheck 234 node0234 = true := by
  cega

/-- The fields `13` to `24` of the node `234` pass. -/
theorem node0234_second : fieldsCheck 13 12 234 node0234 = true := by
  cega

/-- The stored value of the node `235`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0235 : ℕ :=
  consChunk 288 0x800000000000002154f0bdb3800000000000003c5aa7d4c37fffffffffffffbafbc2e2ea <|
  consChunk 288 0x7fffffffffffffeee0174ea2800000000000000873aaf1867ffffffffffffff7828ad39f <|
  consChunk 288 0x800000000000000c038b91d57ffffffffffffff99f711a9980000000000000112bc63475 <|
  consChunk 288 0x8000000000000004af3d17b57ffffffffffffffcdc881e5c7ffffffffffffffc5c6844f0 <|
  consChunk 288 0x7ffffffffffffff51d0af0b77ffffffffffffffc62a1f63080000000000000081337d848 <|
  consChunk 288 0x7ffffffffffffffa6675f5ac8000000000000007836987f18000000000000000576588be <|
  consChunk 288 0x800000000000000241cea5a980000000000000025917d9ce7ffffffffffffffe85fa3ae1 <|
  consChunk 288 0x800000000000000765fcf1017fffffffffffffffb8e95b2a80000000000000043f94c7bc <|
  consChunk 288 0x800000000297016b747476998000000003742aa9ca3ac03c8000000000000001aed0a9cd <|
  consChunk 288 0x800000000032c00ecee50a1e8000000000169a4e98bbe5b18000000000c55c3e0e5b48cb <|
  consChunk 288 0x80000000000bda051eebf7c0800000000050948ca601b8638000000000650bb77229c50e <|
  consChunk 288 0x80000000000ace22d3dd2fac800000000006c23a3fc217b6800000000022338f97ff5adc <|
  consChunk 288 0x800000000020b469d5b274a4800000000017babc479ca356800000000010cb8336f79f2b <|
  consChunk 288 0x8000000000155d2461d70467800000000006b37adf41db028000000000274a536c1b62d5 <|
  consChunk 288 0x8000000000021ed81a43ccee80000000001551d41e4058ac80000000000c18047e552c7f <|
  consChunk 288 0x80000000000a7cfd1346517b800000000008166179eac87d80000000000875a608a1055e <|
  consChunk 288 0x80000000000000001ee6e1d280000000000858292c989b6f800000000012f8d0f818ec68 <|
  0x80000000000054a4f428deb280000000000055402e725785800000000000000001e8ed20

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `235` pass. -/
theorem node0235_first : firstCheck 235 node0235 = true := by
  cega

/-- The fields `13` to `24` of the node `235` pass. -/
theorem node0235_second : fieldsCheck 13 12 235 node0235 = true := by
  cega

/-- The stored value of the node `236`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0236 : ℕ :=
  consChunk 288 0x800000000000002108e883cd800000000000003c392405157fffffffffffffbafe2ed4d2 <|
  consChunk 288 0x7fffffffffffffeeb97f2a728000000000000008c07943ef7ffffffffffffff7dc70c708 <|
  consChunk 288 0x800000000000000bc4fad8e67ffffffffffffff9abc8600e80000000000000111f996f45 <|
  consChunk 288 0x8000000000000004d274096e7ffffffffffffffc954ea6267ffffffffffffffcb0aa0f06 <|
  consChunk 288 0x7ffffffffffffff5244028457ffffffffffffffc56fdbe55800000000000000838368580 <|
  consChunk 288 0x7ffffffffffffffa90676ea780000000000000075ade8d59800000000000000054782c5f <|
  consChunk 288 0x800000000000000226e26f1c8000000000000002092e05ef7ffffffffffffffea87aaa36 <|
  consChunk 288 0x80000000000000078158e7ae7fffffffffffffff95f6ecab8000000000000004888dcf3b <|
  consChunk 288 0x8000000002967a094091d23b800000000377544fd8a354678000000000000001c6622314 <|
  consChunk 288 0x8000000000345cd8a348d064800000000015fd8584fe1b968000000000c2604f7b18a5ab <|
  consChunk 288 0x80000000000bad86cb03599c80000000004ffb65c92407158000000000664d487c9553da <|
  consChunk 288 0x80000000000b8b6accd745098000000000069755db21e40f800000000020c8d6f790a539 <|
  consChunk 288 0x80000000002094e7466cedf3800000000018431eda789f3c80000000001155bc5fc8af1e <|
  consChunk 288 0x800000000014bf69221f816e800000000006dcdb68f411f4800000000026fcd3cb20fa28 <|
  consChunk 288 0x800000000001f494ae17c5ce800000000015458074a039ba80000000000b877cfb7d0593 <|
  consChunk 288 0x80000000000aa0f73b5417ff800000000008c8aefb27cc3e80000000000865fbc1c6ab7b <|
  consChunk 288 0x80000000000000001efc12f48000000000086126aefff6e7800000000013810ee869bb18 <|
  0x80000000000054f21babcc26800000000000558cb0c788b9800000000000000001ea076b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `236` pass. -/
theorem node0236_first : firstCheck 236 node0236 = true := by
  cega

/-- The fields `13` to `24` of the node `236` pass. -/
theorem node0236_second : fieldsCheck 13 12 236 node0236 = true := by
  cega

/-- The stored value of the node `237`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0237 : ℕ :=
  consChunk 288 0x8000000000000020bd14da3e800000000000003c173bea1e7fffffffffffffbb01277dea <|
  consChunk 288 0x7fffffffffffffee955ec03480000000000000090b7780507ffffffffffffff8355acde1 <|
  consChunk 288 0x800000000000000b848cebb37ffffffffffffff9b8ff9172800000000000001110f4b267 <|
  consChunk 288 0x8000000000000004f4ad50877ffffffffffffffc4ede593c7ffffffffffffffd0576322f <|
  consChunk 288 0x7ffffffffffffff52ddeb85a7ffffffffffffffc4ba58b3a80000000000000085b24647f <|
  consChunk 288 0x7ffffffffffffffabbc77fec800000000000000730dc87928000000000000000525b133e <|
  consChunk 288 0x80000000000000020bee1b908000000000000001b90082107ffffffffffffffecacd15b2 <|
  consChunk 288 0x8000000000000007995545787fffffffffffffff7401dd858000000000000004cf888a1f <|
  consChunk 288 0x800000000295f0c41cc843d380000000037a8277f0e522808000000000000001dc520c85 <|
  consChunk 288 0x800000000035fc5a7f15809c8000000000156b592af248348000000000bf6757402fd094 <|
  consChunk 288 0x80000000000b7f027dd4c2cf80000000004f5236b92a96e28000000000678046f142fdbe <|
  consChunk 288 0x80000000000c5128fcbacf678000000000067d2074706fec80000000001f5ffea20a1a73 <|
  consChunk 288 0x8000000000207440ed40f0a0800000000018c39717a8fefc800000000011deb9fb5f4bca <|
  consChunk 288 0x8000000000141e0f651b993080000000000708ef3299e9b0800000000026a083f3c01eca <|
  consChunk 288 0x800000000001dbdddd51b7668000000000153852b4d883da80000000000afa8065770b2d <|
  consChunk 288 0x80000000000ac2da14e92b2780000000000984e0cd06394580000000000856a93174bf87 <|
  consChunk 288 0x80000000000000001f11020680000000000866c90db9b0f0800000000013fdf53ad8079f <|
  0x80000000000055405127af6180000000000055da3cae7496800000000000000001eb1cc9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `237` pass. -/
theorem node0237_first : firstCheck 237 node0237 = true := by
  cega

/-- The fields `13` to `24` of the node `237` pass. -/
theorem node0237_second : fieldsCheck 13 12 237 node0237 = true := by
  cega

/-- The stored value of the node `238`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0238 : ℕ :=
  consChunk 288 0x80000000000000207166078a800000000000003bf4db5c287fffffffffffffbb04c29315 <|
  consChunk 288 0x7fffffffffffffee73a8768f800000000000000954b009527ffffffffffffff88d541d45 <|
  consChunk 288 0x800000000000000b425cfde67ffffffffffffff9c70eb9518000000000000010ffeafd4d <|
  consChunk 288 0x800000000000000515da457f7ffffffffffffffc0950e0a67ffffffffffffffd5aade7d7 <|
  consChunk 288 0x7ffffffffffffff539e7e0ce7ffffffffffffffc4099072c80000000000000087bf26c04 <|
  consChunk 288 0x7ffffffffffffffae887c4ac8000000000000007056dfc0f8000000000000000510dbaf9 <|
  consChunk 288 0x8000000000000001f0fe57a3800000000000000168abfbca7ffffffffffffffeeceb731e <|
  consChunk 288 0x8000000000000007adea95277fffffffffffffff5318b4018000000000000005146b28f8 <|
  consChunk 288 0x800000000295629163c1455e80000000037db1af866bf5f18000000000000001f09a4ecb <|
  consChunk 288 0x8000000000379f3b5f12d2d3800000000014e3f441e342d98000000000bc701d4bc66956 <|
  consChunk 288 0x80000000000b4eac33ad9ff980000000004e9a3b1b780325800000000068a5a503d9f20f <|
  consChunk 288 0x80000000000d1e82afd6fec480000000000673b35e8c6a4d80000000001dfa4891a42c09 <|
  consChunk 288 0x8000000000205284240ffdc08000000000193b453eafe4b180000000001265e3fbc63c6e <|
  consChunk 288 0x800000000013797a4e46933580000000000737d7071d5d85800000000026354d0c7e90ad <|
  consChunk 288 0x800000000001d4dd2d6ec8098000000000152a4be3bece3a80000000000a71a58d3864d6 <|
  consChunk 288 0x80000000000ae264e26ec8fb80000000000a49d25a99ef6580000000000847a2c747e471 <|
  consChunk 288 0x80000000000000001f25affb8000000000086909ad6d67c88000000000146eaba32db67e <|
  0x800000000000558f24d02bb4800000000000562862552a07800000000000000001ec2d2b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `238` pass. -/
theorem node0238_first : firstCheck 238 node0238 = true := by
  cega

/-- The fields `13` to `24` of the node `238` pass. -/
theorem node0238_second : fieldsCheck 13 12 238 node0238 = true := by
  cega

/-- The stored value of the node `239`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0239 : ℕ :=
  consChunk 288 0x800000000000002025972b84800000000000003bd1b5efbb7fffffffffffffbb094c1d24 <|
  consChunk 288 0x7fffffffffffffee542b115e80000000000000099c55074f7ffffffffffffff8e4951e47 <|
  consChunk 288 0x800000000000000afea0a7027ffffffffffffff9d5e383e18000000000000010ecad2f3a <|
  consChunk 288 0x800000000000000535e25c2f7ffffffffffffffbc4d074f07ffffffffffffffdb01c9127 <|
  consChunk 288 0x7ffffffffffffff5486849bd7ffffffffffffffc35dad50380000000000000089a84677c <|
  consChunk 288 0x7ffffffffffffffb16a09c2c8000000000000006d895008380000000000000005091d9b8 <|
  consChunk 288 0x8000000000000001d61def388000000000000001184496d17fffffffffffffff0ed34804 <|
  consChunk 288 0x8000000000000007bf1879757fffffffffffffff3346fd8c8000000000000005572407a9 <|
  consChunk 288 0x800000000294cb39113e08f4800000000380dd134f48791c80000000000000020337c8f0 <|
  consChunk 288 0x80000000003946ead6cf755e80000000001467f46170523c8000000000b979250816a4e1 <|
  consChunk 288 0x80000000000b1cc8d758c0a480000000004dd52bea5e3713800000000069bf238c167c92 <|
  consChunk 288 0x80000000000df25ece5a8dd18000000000067af167502d3380000000001c99155e96d4fe <|
  consChunk 288 0x8000000000202fbc4df91f3e800000000019a920ddcc0e03800000000012ea7aaf732cc4 <|
  consChunk 288 0x800000000012d2034a5c6bff80000000000769b6c605ed37800000000025baf82d197687 <|
  consChunk 288 0x800000000001dfae49d85c998000000000151b6efefce246800000000009ed76810c280e <|
  consChunk 288 0x80000000000aff68a8cdfa7580000000000b165c062997e880000000000838e23cb57706 <|
  consChunk 288 0x80000000000000001f3a1dcb80000000000867f430ad3dd1800000000014d274d1212973 <|
  0x80000000000055de021d9f4380000000000056768d2e5e7d800000000000000001ed3883

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `239` pass. -/
theorem node0239_first : firstCheck 239 node0239 = true := by
  cega

/-- The fields `13` to `24` of the node `239` pass. -/
theorem node0239_second : fieldsCheck 13 12 239 node0239 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
