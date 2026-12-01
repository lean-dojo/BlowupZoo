/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0886
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7184` to `7191` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7184` to `7191`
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

* `node7184` to `node7191`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7184_first`, `_second` to `node7191_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7184`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7184 : ℕ :=
  consChunk 288 0x800000000006d527457053bb800000000009c6f084dc663b7ffffffffffae3b0b9e9e48a <|
  consChunk 288 0x80000000000300f51f8d63467ffffffffffc33809e18bed87ffffffffffbda5215bdb504 <|
  consChunk 288 0x7ffffffffffe12f7a7b44e5380000000000104d1d2c01ef17ffffffffffe03d74d5c2655 <|
  consChunk 288 0x800000000000b1348abdee697fffffffffff0613bc27c618800000000001473c54a2ded0 <|
  consChunk 288 0x7fffffffffff6df8dc36de9a7fffffffffff6a027806ab4a800000000000c2a98dbb0bb6 <|
  consChunk 288 0x7fffffffffffb7eb581dba1c800000000000b1400bd464c080000000000005faaf22d5a1 <|
  consChunk 288 0x7fffffffffffeb1805f1c15e80000000000058eaab747e857fffffffffff99267db6712c <|
  consChunk 288 0x7fffffffffffa8c2e5b33d2c7ffffffffffff0ac32db2dd87fffffffffff8f0a3302c8bb <|
  consChunk 288 0x8000002a348b360e3d95f0308000000eb2a6fa5d9f0c74ec80000000000005c691cf67fc <|
  consChunk 288 0x80000006368bd8d906532d76800000070b8a77bafb5eff18800000135eaca601ad7aca74 <|
  consChunk 288 0x800000006875efffb7a1b53e80000001b8927178c40080f080000003a9cf87ce4f36d20f <|
  consChunk 288 0x800000006ee04e40139905e380000000ae086580137803188000000188486c4e9f73586f <|
  consChunk 288 0x800000002377fcc0fc4e991f800000003e912b339458bc5e800000002d0379e795e0202a <|
  consChunk 288 0x80000000325773da1093772c8000000000353a7580a177bd8000000025b046950fc11be8 <|
  consChunk 288 0x800000000d937cd2707c5faa8000000010ddda5587dccb6d800000000849eb39f93e0467 <|
  consChunk 288 0x80000000006402db0c961f3e80000000159445866006bc278000000000f29041cf3100d8 <|
  consChunk 288 0x8000000000000f75e6ec726080000000001c908c1eb951c9800000000c4728f8e3b708e2 <|
  0x800000000034411d19a448a2800000000035e6aa190bc68980000000000000034ce79c99

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7184` pass. -/
theorem node7184_first : firstCheck 7184 node7184 = true := by
  cega

/-- The fields `13` to `24` of the node `7184` pass. -/
theorem node7184_second : fieldsCheck 13 12 7184 node7184 = true := by
  cega

/-- The stored value of the node `7185`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7185 : ℕ :=
  consChunk 288 0x80000000000688d6aa60f3d2800000000009425a43f241947ffffffffffb38189c697ace <|
  consChunk 288 0x800000000002e0a84d6f9dc47ffffffffffc63f4425f77727ffffffffffc0b67556ebef6 <|
  consChunk 288 0x7ffffffffffe28ce13da5cdb800000000000f8e1f0445b207ffffffffffe1e5c70150bd1 <|
  consChunk 288 0x800000000000aad8bcbeec557fffffffffff1422ed3c06a48000000000013875193ce1c3 <|
  consChunk 288 0x7fffffffffff764e2e901af57fffffffffff70927d2ef1a6800000000000baf0cf83f218 <|
  consChunk 288 0x7fffffffffffba86471b0b7d800000000000a8bf86f8570480000000000005b31a788de4 <|
  consChunk 288 0x7fffffffffffec311e8df577800000000000551a8e5654b67fffffffffff9d40dd203de0 <|
  consChunk 288 0x7fffffffffffab627bfa7a157ffffffffffff117c05c70e57fffffffffff957cbd144e23 <|
  consChunk 288 0x80000027de2819f75f79a9e08000000de08c0ec0ae5d5e1e800000000000052575417426 <|
  consChunk 288 0x80000005df5d6962c1536a5a80000006abb9c9b3fbf93d6480000012636a90ff6da84398 <|
  consChunk 288 0x80000000633b0c6228e8110c800000019f2770e7ab85d317800000037bc94cb67dd2dc94 <|
  consChunk 288 0x80000000684d9d7c26df019f80000000a4fc6e08edd799a680000001746bde89c7d88ecc <|
  consChunk 288 0x8000000021a8c31f9f5fbd0f800000003bbb0e15ea3ba484800000002b049f9ab6c7f838 <|
  consChunk 288 0x800000002fa62070d3a69a2780000000003395517c0e419c800000002359d1b1d68b654a <|
  consChunk 288 0x800000000cee2e04f17d005680000000100fd3ce8fb872688000000007ef73280750e2cd <|
  consChunk 288 0x8000000000621afe37c5e2ac8000000014422aa5ba2187aa8000000000e74718de6f275c <|
  consChunk 288 0x8000000000000f1388a58ed680000000001a3f034194f6f8800000000bd651128af2a102 <|
  0x8000000000326ecd41ea63a68000000000341056df41635a80000000000000033a99b5eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7185` pass. -/
theorem node7185_first : firstCheck 7185 node7185 = true := by
  cega

/-- The fields `13` to `24` of the node `7185` pass. -/
theorem node7185_second : fieldsCheck 13 12 7185 node7185 = true := by
  cega

/-- The stored value of the node `7186`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7186 : ℕ :=
  consChunk 288 0x8000000000063d8f9c607bcf800000000008c02709a8b9957ffffffffffb8a8b055e2f36 <|
  consChunk 288 0x800000000002c0c00fd00fce7ffffffffffc939a2564fd6a7ffffffffffc3bc08af8ef3f <|
  consChunk 288 0x7ffffffffffe3e617619235a800000000000ed14d2a62a767ffffffffffe385e9f93709c <|
  consChunk 288 0x800000000000a478774a8fc47fffffffffff21ecce76d4ef80000000000129ef6da5159a <|
  consChunk 288 0x7fffffffffff7e6aac14519b7fffffffffff770ed9a9f002800000000000b34f9295c36c <|
  consChunk 288 0x7fffffffffffbd28d5608045800000000000a056f80aebbe8000000000000570259a7fce <|
  consChunk 288 0x7fffffffffffed48cb84785b8000000000005164f38adeca7fffffffffffa150483806cb <|
  consChunk 288 0x7fffffffffffae0523365f7f7ffffffffffff17c1afa64da7fffffffffff9bd28ff042b9 <|
  consChunk 288 0x80000025a34da84acbe5feb88000000d19f749aa217d01a88000000000000489e2585e7b <|
  consChunk 288 0x800000058bf1e4c7c264101f800000064fdabe91076e04998000001171bc409998bae874 <|
  consChunk 288 0x800000005e3174025df775428000000186ed4730428d470f800000034f73c780eb8760f3 <|
  consChunk 288 0x80000000620ad1740993087f800000009c531909b8f7c36680000001614c777ff35d811b <|
  consChunk 288 0x800000001feafef2da425f4e8000000038fe940c346e246c8000000029122f41e965058a <|
  consChunk 288 0x800000002d0f2941159bc3348000000000320f69f2bb4ec5800000002123a1e972e2a008 <|
  consChunk 288 0x800000000c50e560301d3147800000000f494c2443487a2d80000000079675fd95ba9843 <|
  consChunk 288 0x8000000000606be32576c5e48000000012ffd8a1642256ea8000000000dc5a29408e855d <|
  consChunk 288 0x8000000000000eb4261e775b8000000000182c37997765d9800000000b67acf733504c7b <|
  0x800000000030a4438658347680000000003241bd11204ecd8000000000000003289e14c2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7186` pass. -/
theorem node7186_first : firstCheck 7186 node7186 = true := by
  cega

/-- The fields `13` to `24` of the node `7186` pass. -/
theorem node7186_second : fieldsCheck 13 12 7186 node7186 = true := by
  cega

/-- The stored value of the node `7187`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7187 : ℕ :=
  consChunk 288 0x800000000005f37166fadeb18000000000084086455d87f67ffffffffffbdaef98d02c4a <|
  consChunk 288 0x800000000002a14a392a5f3c7ffffffffffcc260334460317ffffffffffc6b49f3b1057e <|
  consChunk 288 0x7ffffffffffe53a897ad7f43800000000000e16fe56738be7ffffffffffe51d488126ea2 <|
  consChunk 288 0x8000000000009e17d47f9bb97fffffffffff2f6c4561dc138000000000011bb0c1300554 <|
  consChunk 288 0x7fffffffffff864bef1cee957fffffffffff7d749ccee65d800000000000abc88c9f40d9 <|
  consChunk 288 0x7fffffffffffbfd1561ce8df800000000000980a73ae2443800000000000053143315925 <|
  consChunk 288 0x7fffffffffffee5ee708a6838000000000004dca20f4d4be7fffffffffffa552d1081d02 <|
  consChunk 288 0x7fffffffffffb0a9f53da7527ffffffffffff1d990ee52427fffffffffffa2088429b486 <|
  consChunk 288 0x800000238389e38370927ce88000000c5e9a5e7bb27dbb8680000000000003f47703b66d <|
  consChunk 288 0x800000053c3d4776006d344580000005f7e31ab53001a305800000108991ddde0c795f20 <|
  consChunk 288 0x8000000059592bb47a838fe9800000016fde912fc11f100d8000000324cd035d79ebdcaf <|
  consChunk 288 0x800000005c16b6f5cff0cfac80000000940ad848c522db19800000014ee99b7365884611 <|
  consChunk 288 0x800000001e3ea0f5e9201cf280000000365b774dd308af9480000000272ca5734ed77215 <|
  consChunk 288 0x800000002a929c04d70eceb6800000000030a5885664da64800000001f0cd1007dbb0be1 <|
  consChunk 288 0x800000000bbb50648da4da03800000000e8a3bddb6dd06a680000000073f19cdc5fe4e83 <|
  consChunk 288 0x80000000005ef14339415fc18000000011cd334770f67c698000000000d1cad2fc33ed51 <|
  consChunk 288 0x8000000000000e579deae26c80000000001655fddf5f58e7800000000afb413e67bb1113 <|
  0x80000000002ee19fd102e6df8000000000307afd7e33f69680000000000000031766c524

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7187` pass. -/
theorem node7187_first : firstCheck 7187 node7187 = true := by
  cega

/-- The fields `13` to `24` of the node `7187` pass. -/
theorem node7187_second : fieldsCheck 13 12 7187 node7187 = true := by
  cega

/-- The stored value of the node `7188`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7188 : ℕ :=
  consChunk 288 0x800000000005aa988f1625e8800000000007c3a2940df1607ffffffffffc293108264a1a <|
  consChunk 288 0x80000000000282536dee64c87ffffffffffcf036152496527ffffffffffc99f19e656d73 <|
  consChunk 288 0x7ffffffffffe689b040d8701800000000000d5f8264e46307ffffffffffe6ab5d183413a <|
  consChunk 288 0x80000000000097bab7476aa37fffffffffff3c9cb9168f0b8000000000010dbdf2781aa7 <|
  consChunk 288 0x7fffffffffff8defec3bc16f7fffffffffff83c113ec7723800000000000a45e33e9b671 <|
  consChunk 288 0x7fffffffffffc27e25031e578000000000008fddc1e1ab5f80000000000004f5ea1392de <|
  consChunk 288 0x7fffffffffffef73478ef56a8000000000004a4a38cc32297fffffffffffa946b267eb6f <|
  consChunk 288 0x7fffffffffffb350131d849d7ffffffffffff2307dc0f2d27fffffffffffa81bb853c63d <|
  consChunk 288 0x800000217e5c28a149f638208000000bae22bd28b144b7808000000000000365c36b309f <|
  consChunk 288 0x80000004f03160413899cf8f80000005a3c63788eafe5e9b8000000faad54ea1b315426c <|
  consChunk 288 0x8000000054b2116c1d54e1f08000000159f54ebe2d8e20e880000002fbd1e83f3fdde690 <|
  consChunk 288 0x80000000566feab31adc4d6a800000008c21eaf8090026ae800000013d422d3e767550cc <|
  consChunk 288 0x800000001ca38d67db2beedb8000000033d167267848cfbf8000000025546fcd06f1707b <|
  consChunk 288 0x800000002830705217db460480000000002f54b3ae5583a7800000001d146b713a9f6765 <|
  consChunk 288 0x800000000b2d1cfab851e854800000000dd2962e47c0abf98000000006e982ffcff9cb55 <|
  consChunk 288 0x80000000005da6e95bf494958000000010aa0fbed2e9dc4d8000000000c79aa8b7514508 <|
  consChunk 288 0x8000000000000dfdd006d528800000000014b9c76e6f2d0d800000000a911305a8e1898f <|
  0x80000000002d27003016b34f80000000002ebc37137947b48000000000000003065dd0bd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7188` pass. -/
theorem node7188_first : firstCheck 7188 node7188 = true := by
  cega

/-- The fields `13` to `24` of the node `7188` pass. -/
theorem node7188_second : fieldsCheck 13 12 7188 node7188 = true := by
  cega

/-- The stored value of the node `7189`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7189 : ℕ :=
  consChunk 288 0x800000000005631ee621077d80000000000749a1e8b1bd947ffffffffffc753cf3a8aa6e <|
  consChunk 288 0x80000000000263e72b77c48e7ffffffffffd1d0d248688257ffffffffffcc7a75f16f612 <|
  consChunk 288 0x7ffffffffffe7d3104e399c8800000000000cab2276fb7c57ffffffffffe82fb186ef1aa <|
  consChunk 288 0x8000000000009164cabe89f77fffffffffff497a0f3afa23800000000001001b531f3ef5 <|
  consChunk 288 0x7fffffffffff9554ef5015c17fffffffffff89f1c8a4cfb18000000000009d12c11226c4 <|
  consChunk 288 0x7fffffffffffc52da78c519080000000000087d45eed38d580000000000004bd96553c73 <|
  consChunk 288 0x7ffffffffffff085bf73178580000000000046e53c1b57ff7fffffffffffad2a4ee8f706 <|
  consChunk 288 0x7fffffffffffb5f6a4907b6f7ffffffffffff281485921c07fffffffffffae0990483437 <|
  consChunk 288 0x8000001f93369007a3b099108000000b083a2ebef9c1b82280000000000002de49b88407 <|
  consChunk 288 0x80000004a7bdfce2edb1d4c1800000055375300532851a2d8000000ed56aa48f8bb82d48 <|
  consChunk 288 0x80000000503bde275c697fdc80000001452af0c4efa612fa80000002d47e4baa0277db9c <|
  consChunk 288 0x800000005114dd1e9b00f34c800000008496617942cb85d8800000012c549517c029cd19 <|
  consChunk 288 0x800000001b199ce7f5e3edb68000000031600863c4f76d8e800000002389ecc3b2209b4b <|
  consChunk 288 0x8000000025e888908017e14d80000000002e1a30020ac248800000001b3972507abcf7df <|
  consChunk 288 0x800000000aa5f9b0c3ce0f06800000000d2249594dd45718800000000695d400a56abff2 <|
  consChunk 288 0x80000000005c88b64a699790800000000f96358baff757d78000000000bdcb691a331ab3 <|
  consChunk 288 0x8000000000000da69dd4d81580000000001354b2f5d7b669800000000a2927d975592195 <|
  0x80000000002b74809d635cc380000000002d0586b2bb27db8000000000000002f583df64

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7189` pass. -/
theorem node7189_first : firstCheck 7189 node7189 = true := by
  cega

/-- The fields `13` to `24` of the node `7189` pass. -/
theorem node7189_second : fieldsCheck 13 12 7189 node7189 = true := by
  cega

/-- The stored value of the node `7190`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7190 : ℕ :=
  consChunk 288 0x8000000000051d1b9e080b9b800000000006d2a5b6609aa57ffffffffffcbf03cbf9d84d <|
  consChunk 288 0x800000000002460fcf56a0627ffffffffffd48d85e33e97b7ffffffffffcf45cc2088522 <|
  consChunk 288 0x7ffffffffffe91639df22655800000000000bfa21150cc2d7ffffffffffe9a9de6a4aa73 <|
  consChunk 288 0x8000000000008b1981a9aa977fffffffffff5600a8faa275800000000000f2ccabaadda5 <|
  consChunk 288 0x7fffffffffff9c79989676297fffffffffff90047f29b6ba80000000000095e830bc61cd <|
  consChunk 288 0x7fffffffffffc7de4e4a3fe58000000000007ff17c641aa28000000000000487ca59372f <|
  consChunk 288 0x7ffffffffffff1961ca1e22b800000000000439b0d2646387fffffffffffb0fc2fabca73 <|
  consChunk 288 0x7fffffffffffb89cd7881b537ffffffffffff2cc60f93b5d7fffffffffffb3cfb447a33c <|
  consChunk 288 0x8000001dc17f4fa3a42bd8708000000a6c876cecfbf7ec22800000000000025e7df6476d <|
  consChunk 288 0x8000000462d11757f49764328000000506df0f38b48274318000000e09308dd72e0b90f2 <|
  consChunk 288 0x800000004bf627fed3bdd2cc80000001317867e2cc6f40de80000002aecd02a15ed2083b <|
  consChunk 288 0x800000004c03d6760378f6e6800000007d66217aba13c7ab800000011c1ec7e96895f583 <|
  consChunk 288 0x8000000019a09d5172783bbc800000002f06f5e95ca7d43d8000000021cd6b95dd79b563 <|
  consChunk 288 0x8000000023bab3092a7518a580000000002cf37d79ac8a3e80000000197add36b27f4830 <|
  consChunk 288 0x800000000a2595f82fce8c6d800000000c793f1570a168ad8000000006442d02c70ce385 <|
  consChunk 288 0x80000000005b92a4cc036b6e800000000e915fa065a761858000000000b45ef58f1d2065 <|
  consChunk 288 0x8000000000000d51ea1a9c54800000000012239c9482e4948000000009c3859f05c1b033 <|
  0x800000000029ca346c908c5a80000000002b570082bad8678000000000000002f0a1beab

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7190` pass. -/
theorem node7190_first : firstCheck 7190 node7190 = true := by
  cega

/-- The fields `13` to `24` of the node `7190` pass. -/
theorem node7190_second : fieldsCheck 13 12 7190 node7190 = true := by
  cega

/-- The stored value of the node `7191`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7191 : ℕ :=
  consChunk 288 0x800000000004d8a35e6d921e8000000000065ecb1c7d81f17ffffffffffd0678b305f4dc <|
  consChunk 288 0x80000000000228d69f53705d7ffffffffffd738c545f64197ffffffffffd2004fdbb78db <|
  consChunk 288 0x7ffffffffffea52c8880e441800000000000b4cba5495ecc7ffffffffffeb198ab526d6f <|
  consChunk 288 0x80000000000084dc16281d897fffffffffff622d5fb61efa800000000000e5d53fcebdd2 <|
  consChunk 288 0x7fffffffffffa35cd97fb8e67fffffffffff95f7345e7a158000000000008ee04579a3ca <|
  consChunk 288 0x7fffffffffffca8e962054ff8000000000007838025c525280000000000004540fc65227 <|
  consChunk 288 0x7ffffffffffff2a4285fb1df800000000000406b71dec9627fffffffffffb4bb0320940d <|
  consChunk 288 0x7fffffffffffbb41dfbf96c47ffffffffffff3123f4463eb7fffffffffffb96c0fe32236 <|
  consChunk 288 0x8000001c08921d709858e37480000009daaeb4b78b3808c680000000000001e6c5f34753 <|
  consChunk 288 0x800000042157048477f8936380000004bdf101414607bb538000000d4600c8bb7b481cb2 <|
  consChunk 288 0x8000000047e06467e124350a800000011ed633ca1003702f800000028ab7f539eebdcd74 <|
  consChunk 288 0x80000000473afb00e4da17da80000000768eea98e6737c85800000010c9e4f7ae6e93af9 <|
  consChunk 288 0x8000000018385294bc2d23c4800000002cc5c1811d29b82680000000201f2c7643d4d69f <|
  consChunk 288 0x8000000021a6ab14d0c9710f80000000002bde571b112e518000000017d79c32f2680a36 <|
  consChunk 288 0x8000000009aba26bdc3a5682800000000bd75ceeb3f02f028000000005f4abd184edcc36 <|
  consChunk 288 0x80000000005ac0ccedcdc64f800000000d9b3d79fda783788000000000ab57461fc112d3 <|
  consChunk 288 0x8000000000000cff98fc3ac5800000000011232d5c7231fe8000000009603281833e1c2c <|
  0x800000000028282dc9dc5f04800000000029b0b77c26a79f8000000000000002ec73ce71

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7191` pass. -/
theorem node7191_first : firstCheck 7191 node7191 = true := by
  cega

/-- The fields `13` to `24` of the node `7191` pass. -/
theorem node7191_second : fieldsCheck 13 12 7191 node7191 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
