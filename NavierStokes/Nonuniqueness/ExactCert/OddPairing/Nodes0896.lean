/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0884
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7168` to `7175` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7168` to `7175`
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

* `node7168` to `node7175`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7168_first`, `_second` to `node7175_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7168`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7168 : ℕ :=
  consChunk 288 0x80000000000b95ecc21a3f7d8000000000126d2d1ff8e2cd7ffffffffff51553d73c3452 <|
  consChunk 288 0x800000000004fbda84d42e857ffffffffff915885c98e5267ffffffffff8c1fc42e211e6 <|
  consChunk 288 0x7ffffffffffcbbbccb4d682d800000000001be28c53383b27ffffffffffc44347bde4ccb <|
  consChunk 288 0x800000000001045cf02dc1a07ffffffffffe18fec896b2ec8000000000023baeaa792de3 <|
  consChunk 288 0x7ffffffffffed82a0f011e5d7fffffffffff03d2128e1a058000000000013dc24fb8189f <|
  consChunk 288 0x7fffffffffff97fa2dce3cc88000000000013456d1b027088000000000000eba24608c61 <|
  consChunk 288 0x7fffffffffffd90eb18b11af800000000000a04bf762814c7fffffffffff5a62418ae4bb <|
  consChunk 288 0x7fffffffffff83ecd874883d7fffffffffffe64868a2e53c7fffffffffff26d99417ad84 <|
  consChunk 288 0x8000005e748b8a17b4d0ec7080000022839c9cb1e1f5f3a88000000000001035a5937dbb <|
  consChunk 288 0x8000000da338b177a02d85d48000000f1202d653da142f5880000027e23b6fbbbccaeef8 <|
  consChunk 288 0x80000000d386b470076f4cf180000003f55d10ce4c705e1d8000000760be9ba5c353207a <|
  consChunk 288 0x800000010281ef0fe59015788000000173fb1ed78bcc571480000003230f1928db86717a <|
  consChunk 288 0x8000000048f811f212eb8cef8000000079901d3b8a721b0b80000000511f3bc0df4f7483 <|
  consChunk 288 0x8000000069c16027dc992afe80000000006e3cdaaae0fc1f800000005dc794992f124b8a <|
  consChunk 288 0x800000001d186d52b8f21f0980000000216bcc38669ede36800000000e36006c3e28bd22 <|
  consChunk 288 0x8000000000aed76deee44138800000003263aa461b3f31a78000000001d82ea2dc8ccc09 <|
  consChunk 288 0x80000000000017b00d24561180000000006108a887381c2b8000000014780e5136119fde <|
  0x800000000055c265c30258cd800000000057a3c61abe87b480000000000000048f166cf0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7168` pass. -/
theorem node7168_first : firstCheck 7168 node7168 = true := by
  cega

/-- The fields `13` to `24` of the node `7168` pass. -/
theorem node7168_second : fieldsCheck 13 12 7168 node7168 = true := by
  cega

/-- The stored value of the node `7169`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7169 : ℕ :=
  consChunk 288 0x80000000000b534bae12c520800000000011ecbc405aae657ffffffffff570ce54c75665 <|
  consChunk 288 0x800000000004e0b139fa2fcd7ffffffffff94316abb93f8d7ffffffffff8edfb84810170 <|
  consChunk 288 0x7ffffffffffcce3d53147823800000000001b45ee5ca8a587ffffffffffc5e6f02162ad9 <|
  consChunk 288 0x800000000001011bd2ebe8537ffffffffffe26e23533f7418000000000022db89b60a9cb <|
  consChunk 288 0x7ffffffffffee179b74aa0c17fffffffffff093b400ea5b780000000000136ee539378f2 <|
  consChunk 288 0x7fffffffffff9925b4d700088000000000012d7c6931191f8000000000000ddca7e07307 <|
  consChunk 288 0x7fffffffffffda3398d7b5068000000000009b99067603137fffffffffff5d9c027ceaeb <|
  consChunk 288 0x7fffffffffff85bbd97367dc7fffffffffffe710e99f502a7fffffffffff2c8be5ec32a2 <|
  consChunk 288 0x8000005a6cb1da6bc559d76080000020e764afe352786da08000000000000fad9e825f04 <|
  consChunk 288 0x8000000d132c9f64e6f7da6a8000000e78165e7eed0765e8800000265fdd0ef67e7f2ea8 <|
  consChunk 288 0x80000000cbd111604cb08e0580000003c8ecbbfa52ad3a38800000071b5785919e2f8f83 <|
  consChunk 288 0x80000000f7244474bc667dec8000000164df064d20c882b880000003051b253950c37401 <|
  consChunk 288 0x80000000463c265366753df180000000752d355c13f75570800000004eca16e44a8a4307 <|
  consChunk 288 0x8000000065c3ddc242cf05a68000000000681ccb3c25792c80000000593fb2152e0641ba <|
  consChunk 288 0x800000001bce4eaa63662fe2800000002037eff54e5eef75800000000dda1d6cfda492ef <|
  consChunk 288 0x8000000000a709c087dd295c800000003040455310748b6b8000000001c6df670611f6d6 <|
  consChunk 288 0x80000000000017081e14db2880000000005b8dc40fdf610a8000000013e55854c07cafbe <|
  0x8000000000537914631364f58000000000555a64882879ce8000000000000004795bcea7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7169` pass. -/
theorem node7169_first : firstCheck 7169 node7169 = true := by
  cega

/-- The fields `13` to `24` of the node `7169` pass. -/
theorem node7169_second : fieldsCheck 13 12 7169 node7169 = true := by
  cega

/-- The stored value of the node `7170`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7170 : ℕ :=
  consChunk 288 0x80000000000b0e21a47e3e4680000000001168d3adef12717ffffffffff5cdc7d9ccd803 <|
  consChunk 288 0x800000000004c460b71731607ffffffffff9720194b2fd727ffffffffff91b8b079a569c <|
  consChunk 288 0x7ffffffffffce17ee2073999800000000001aa23f0f9eaae7ffffffffffc79542bf39e80 <|
  consChunk 288 0x800000000000fd7a51a7b8747ffffffffffe351f466511f38000000000021f5573079766 <|
  consChunk 288 0x7ffffffffffeeaef933b01d97fffffffffff0ee2949b736f8000000000012fde1a333f29 <|
  consChunk 288 0x7fffffffffff9a7624c5bd31800000000001264f77d7d4de8000000000000d0c0c890cc2 <|
  consChunk 288 0x7fffffffffffdb583659b11c80000000000096dfb31110897fffffffffff6100736bebfb <|
  consChunk 288 0x7fffffffffff87a33616ea3d7fffffffffffe7d8b78d480e7fffffffffff3278437055f1 <|
  consChunk 288 0x800000567b63f64426b6a7108000001f572b8cbdb88150a08000000000000f1d3306a38f <|
  consChunk 288 0x8000000c85ea10d07e4f5d5e8000000de0e6f5874cf296a880000024e366890ac1a118b0 <|
  consChunk 288 0x80000000c43263b797501050800000039d7d9f9b9c38713f80000006d6ed4939b9253bb8 <|
  consChunk 288 0x80000000ec0386d18782c221800000015613570ade72c95280000002e7923e85a26da046 <|
  consChunk 288 0x800000004389d8d461460f788000000070df043af4e32307800000004c72176c64793ebe <|
  consChunk 288 0x8000000061d1e0e1222f435f80000000006272f659fff7528000000054d803be29b1a205 <|
  consChunk 288 0x800000001a8f99e5d57ade55800000001f0832e3d5b6d50d800000000d7d182a174319ea <|
  consChunk 288 0x80000000009fb8890a8588b8800000002e2476b04a87db098000000001b603a6f6018005 <|
  consChunk 288 0x8000000000001665e429810f8000000000562123d0b22ebc800000001354a2b7aed177d6 <|
  0x80000000005132f250beb80b80000000005313ff8a320f16800000000000000463c6731f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7170` pass. -/
theorem node7170_first : firstCheck 7170 node7170 = true := by
  cega

/-- The fields `13` to `24` of the node `7170` pass. -/
theorem node7170_second : fieldsCheck 13 12 7170 node7170 = true := by
  cega

/-- The stored value of the node `7171`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7171 : ℕ :=
  consChunk 288 0x80000000000ac6be1b54f706800000000010e1fa75be8ab67ffffffffff62bec06bf0962 <|
  consChunk 288 0x800000000004a70b08941eb17ffffffffff9a217c6a1aefb7ffffffffff94a7744ca2a7c <|
  consChunk 288 0x7ffffffffffcf56b30ea697c8000000000019f8442cd8e1c7ffffffffffc94c88ec8c4c1 <|
  consChunk 288 0x800000000000f97f35da5a7f7ffffffffffe43a7c2d00572800000000002109501f32ffc <|
  consChunk 288 0x7ffffffffffef4826ba6fa8c7fffffffffff14c124f67b0980000000000128993af4c2db <|
  consChunk 288 0x7fffffffffff9be9a7e42e8c8000000000011ed8af7648018000000000000c4808a9ded5 <|
  consChunk 288 0x7fffffffffffdc7c6fbd35428000000000009223fc3a58c47fffffffffff648b0edc441c <|
  consChunk 288 0x7fffffffffff89a110f1c9057fffffffffffe89ea094c28b7fffffffffff389788e4aa94 <|
  consChunk 288 0x80000052a1c9f4d009694de08000001dd341759aa8fd69408000000000000e85434c6890 <|
  consChunk 288 0x8000000bfb9e931e7fd797528000000d4ca744cab736a0a2800000236d60248d2451ef30 <|
  consChunk 288 0x80000000bcaddc9df9017b7880000003731c3b21a870a12e800000069398a96eba3a69cc <|
  consChunk 288 0x80000000e1237a16fedc89d280000001479c49775d8a6f5380000002ca7f51faca0e0e2a <|
  consChunk 288 0x8000000040e232fd2ce582af800000006ca6880449348774800000004a18844a21ff84c2 <|
  consChunk 288 0x800000005ded21bbad0b0d0f80000000005d37e8ed3b9ea5800000005091ae62ecf0697b <|
  consChunk 288 0x80000000195c51c3c869b980800000001ddd092246b8e671800000000d1f16498cd212ca <|
  consChunk 288 0x800000000098e10c01b404d6800000002c1154f7f9e8460f8000000001a5972faf5a5b91 <|
  consChunk 288 0x80000000000015c92e33470d800000000050ca48f951a7b08000000012c5f565e633d0aa <|
  0x80000000004ef0824f47f456800000000050d11b1e57816180000000000000044e581ce8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7171` pass. -/
theorem node7171_first : firstCheck 7171 node7171 = true := by
  cega

/-- The fields `13` to `24` of the node `7171` pass. -/
theorem node7171_second : fieldsCheck 13 12 7171 node7171 = true := by
  cega

/-- The stored value of the node `7172`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7172 : ℕ :=
  consChunk 288 0x80000000000a7d6debc99af680000000001058b28eaa59817ffffffffff68aea49ac5d9f <|
  consChunk 288 0x80000000000488d12a1eb6dc7ffffffffff9d329b737f8ea7ffffffffff97a8e70604510 <|
  consChunk 288 0x7ffffffffffd09eca9ead8e9800000000001948be10611007ffffffffffcb0b1cd503550 <|
  consChunk 288 0x800000000000f53139c807c37ffffffffffe526df6ad68f6800000000002018681a9525c <|
  consChunk 288 0x7ffffffffffefe29736f472c7fffffffffff1ad0399164b280000000000121270187421b <|
  consChunk 288 0x7fffffffffff9d7e631c58a480000000000117208b9c19678000000000000b90437103d2 <|
  consChunk 288 0x7fffffffffffdda030b319848000000000008d69991552d27fffffffffff68376ffab948 <|
  consChunk 288 0x7fffffffffff8bb3a2274e617fffffffffffe96190501ca27fffffffffff3ee2bd8ea2d1 <|
  consChunk 288 0x8000004ee0ebe1a855d157508000001c5be88ee6c22cd9288000000000000de6b60464e1 <|
  consChunk 288 0x8000000b747363b58829bc3a8000000cbb85900b6fcdde5280000021fe475ba964fe80d0 <|
  consChunk 288 0x80000000b5467bae7dabc28f8000000349d3a651678272278000000651709718c3715253 <|
  consChunk 288 0x80000000d687848c798a9d3c80000001397da3e2e48368d380000002adec87d336301a35 <|
  consChunk 288 0x800000003e462b4b9e403526800000006884a58efd07fc028000000047be9f3309efdf64 <|
  consChunk 288 0x800000005a17405668637da5800000000058646d39d97908800000004c6da8f8c5eed964 <|
  consChunk 288 0x8000000018346decde320cdb800000001cb6de48d1eb0e5a800000000cc03f3f6d6f3b60 <|
  consChunk 288 0x800000000092800a3eb7d07d800000002a07e50d83128a24800000000195960af0798415 <|
  consChunk 288 0x8000000000001531cb1f83ab80000000004b90409a58d63180000000123956ebb553ce68 <|
  0x80000000004cb240bad29d7a80000000004e9234dc16ee268000000000000004391277fe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7172` pass. -/
theorem node7172_first : firstCheck 7172 node7172 = true := by
  cega

/-- The fields `13` to `24` of the node `7172` pass. -/
theorem node7172_second : fieldsCheck 13 12 7172 node7172 = true := by
  cega

/-- The stored value of the node `7173`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7173 : ℕ :=
  consChunk 288 0x80000000000a327b2fbaafec80000000000fcd78a67316267ffffffffff6ea75f0d306b9 <|
  consChunk 288 0x80000000000469d2f6b0d6867ffffffffffa0509b57660607ffffffffff9aba0916b23a3 <|
  consChunk 288 0x7ffffffffffd1eee7250b65d800000000001894674a063a67ffffffffffcccf6a187e0c6 <|
  consChunk 288 0x800000000000f097032131117ffffffffffe6164b8990a97800000000001f2388e480036 <|
  consChunk 288 0x7fffffffffff07dc4a4e0cd87fffffffffff2109522262b9800000000001198e6b9380bf <|
  consChunk 288 0x7fffffffffff9f32770bf0348000000000010f2f4ce652ef8000000000000ae45655d530 <|
  consChunk 288 0x7fffffffffffdec369dea65780000000000088b3f93e56ed7fffffffffff6c01552b8092 <|
  consChunk 288 0x7fffffffffff8dd93701c89f7fffffffffffea209012647a7fffffffffff4553183c16f7 <|
  consChunk 288 0x8000004b39b1f084d10bfd708000001af15544e2d8e9df408000000000000d4276e7cbdd <|
  consChunk 288 0x8000000af08d71e26ad553648000000c2dabadb8f4e9814a80000020968ecc3d3fb77660 <|
  consChunk 288 0x80000000adff0d62dc9ef7358000000321ad9383ed249c1e80000006108a2a4637413625 <|
  consChunk 288 0x80000000cc32aea02ff7ab52800000012bbababfa5704a948000000291e3403d27b2a12f <|
  consChunk 288 0x800000003bb6a4ef11a4f75980000000647a287c49f919c3800000004565a33ade1feca2 <|
  consChunk 288 0x800000005651c364a4c312ef800000000053f18e9df0bb2f80000000486cbd82c11ce8c0 <|
  consChunk 288 0x800000001717dbb7b8c337a1800000001b96154d6363f934800000000c60bc14ce39a974 <|
  consChunk 288 0x80000000008c91d466e8238780000000280919362f10f9cf800000000185fc8a686cc2f1 <|
  consChunk 288 0x800000000000149f8a27d826800000000046799649a9a73e8000000011aecca92c92315a <|
  0x80000000004a78a47b6f79ef80000000004c57c4ebd8c893800000000000000423f71761

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7173` pass. -/
theorem node7173_first : firstCheck 7173 node7173 = true := by
  cega

/-- The fields `13` to `24` of the node `7173` pass. -/
theorem node7173_second : fieldsCheck 13 12 7173 node7173 = true := by
  cega

/-- The stored value of the node `7174`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7174 : ℕ :=
  consChunk 288 0x800000000009e62d23cd16bd80000000000f40c3f7c45e937ffffffffff74a46385a36ff <|
  consChunk 288 0x8000000000044a2f1a615b477ffffffffffa378bf9b83a9b7ffffffffff9dd7f95bd2ed6 <|
  consChunk 288 0x7ffffffffffd345c733ced788000000000017dbf43fe65247ffffffffffce97ee53e0e18 <|
  consChunk 288 0x800000000000ebb71dcfe7ed7ffffffffffe707f6de22e47800000000001e2b920c77aa4 <|
  consChunk 288 0x7fffffffffff1192ff4b96997fffffffffff276628b6eb4d80000000000111d626a33ebf <|
  consChunk 288 0x7fffffffffffa104013f1c3c800000000001070cf4b532738000000000000a43ceae71c4 <|
  consChunk 288 0x7fffffffffffdfe60fa70ebd80000000000084064550a85e7fffffffffff6fe4a24186f5 <|
  consChunk 288 0x7fffffffffff9010317476ca7fffffffffffeadac6d86f117fffffffffff4be2036fe1c3 <|
  consChunk 288 0x80000047ace4d2fa2d8d6b408000001993aeb9593b95c1048000000000000c99755236c2 <|
  consChunk 288 0x8000000a700d62e083a4c06c8000000ba33f019de2aece848000001f369e2facb534ca78 <|
  consChunk 288 0x80000000a6da2982e49de01480000002fab2520fb117777d80000005d0f89b51c3d179e4 <|
  consChunk 288 0x80000000c227a2c3cc5b16f8800000011e56707b4cb9a91580000002766c0fc4a101fbc1 <|
  consChunk 288 0x8000000039346fa5b463a9d5800000006087c311288e1e9f80000000430ec3367af869aa <|
  consChunk 288 0x80000000529e173263e782da80000000004fd89cbbcdbd7f80000000448f89f9a8891fe6 <|
  consChunk 288 0x8000000016067ed33e7dad1d800000001a7b08765613cd74800000000c00b7150f907260 <|
  consChunk 288 0x8000000000871260485f7443800000002615d04e9be8b935800000000176c754e72ae378 <|
  consChunk 288 0x80000000000014123afdbd658000000000418c49ac72477c8000000011265af8fda7e29f <|
  0x800000000048441b98514a1880000000004a223a93241dbd80000000000000040f07796e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7174` pass. -/
theorem node7174_first : firstCheck 7174 node7174 = true := by
  cega

/-- The fields `13` to `24` of the node `7174` pass. -/
theorem node7174_second : fieldsCheck 13 12 7174 node7174 = true := by
  cega

/-- The stored value of the node `7175`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7175 : ℕ :=
  consChunk 288 0x80000000000998c80dd7c3d280000000000eb30628fc3ad57ffffffffff7aa1653c1711d <|
  consChunk 288 0x8000000000042a0305e7d0437ffffffffffa6a86b342d7317ffffffffffa0fff62fc32f1 <|
  consChunk 288 0x7ffffffffffd4a2361873f7380000000000172012da05fe37ffffffffffd063399560369 <|
  consChunk 288 0x800000000000e697f6eb51297ffffffffffe7fb20e6add37800000000001d31589ebf3fc <|
  consChunk 288 0x7fffffffffff1b4612ddd3627fffffffffff2de0b44af9a38000000000010a048e4c8f4d <|
  consChunk 288 0x7fffffffffffa2f11d926cbc800000000000fec1413edb0380000000000009ae2f6f6fc6 <|
  consChunk 288 0x7fffffffffffe10818f0f23f8000000000007f635f999cb57fffffffffff73dd6260b6b8 <|
  consChunk 288 0x7fffffffffff9257078757827fffffffffffeb8f78e252297fffffffffff5289213faede <|
  consChunk 288 0x800000443b2e3581ea38b45080000018430f39b13ff596d88000000000000beca2e7ee06 <|
  consChunk 288 0x80000009f30f997d8060ff308000000b1c607c4ad33226a08000001dded25cad074e28b8 <|
  consChunk 288 0x800000009fda31b46177353380000002d4e8d1c58a05f16b8000000592cd3d63eb376d7c <|
  consChunk 288 0x80000000b868ad8b252e5f9b8000000111533580f4b72bb0800000025b8ebc1c46790665 <|
  consChunk 288 0x8000000036c047b81d7767e2800000005cae0dff1c153b038000000040bb2805789746ab <|
  consChunk 288 0x800000004efd8ca6385db1e180000000004c132df7d470168000000040d68150ff0506b4 <|
  consChunk 288 0x80000000150031e55efad621800000001966095b5fc645d6800000000ba05b6ca3a0d351 <|
  consChunk 288 0x800000000081fd5ee4fe942c80000000242ed5218b3288aa800000000167f373c8b9e48b <|
  consChunk 288 0x8000000000001389adf1ccc280000000003ccdc5bf5a11148000000010a005504b7cea86 <|
  0x800000000046150ed9a33a62800000000047f1ffdaaac3ae8000000000000003fa450738

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7175` pass. -/
theorem node7175_first : firstCheck 7175 node7175 = true := by
  cega

/-- The fields `13` to `24` of the node `7175` pass. -/
theorem node7175_second : fieldsCheck 13 12 7175 node7175 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
