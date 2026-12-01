/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0516
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4224` to `4231` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4224` to `4231`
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

* `node4224` to `node4231`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4224_first`, `_second` to `node4231_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4224`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4224 : ℕ :=
  consChunk 288 0x7ffffffffffffd35ddd454ff7ffffffffffffcb7e43b74e580000000000003575b998cd2 <|
  consChunk 288 0x7ffffffffffffed7a1e2b6ac800000000000018956721be5800000000000020e8ce86514 <|
  consChunk 288 0x800000000000009c24bff4657fffffffffffffbccffadcc480000000000000cec885b224 <|
  consChunk 288 0x7fffffffffffffd16fa8d1b980000000000000574e009a487fffffffffffff8c83632485 <|
  consChunk 288 0x800000000000004715d1ef0080000000000000455bc952967fffffffffffffb87c8b8a1e <|
  consChunk 288 0x800000000000001903239ea47fffffffffffffba478a93787fffffffffffffef8f4489d1 <|
  consChunk 288 0x8000000000000006ba7739fc7fffffffffffffd46b6fdd178000000000000029f49925b0 <|
  consChunk 288 0x800000000000001959288c958000000000000001e45ca27a80000000000000283cb63202 <|
  consChunk 288 0x80000007082a57ee980c620880000006fe262307c50c5a947ffffffffffffffec7327687 <|
  consChunk 288 0x8000000216f7c2021335ed7c8000000351d771da03b3b784800000057cb1414cbde6513a <|
  consChunk 288 0x8000000014968903e5a2387c80000000bc80a9fdce5a89b280000001573a788e3f9b4957 <|
  consChunk 288 0x8000000021454d33efc53e858000000040260a38bab40323800000007361e70a1a6370c3 <|
  consChunk 288 0x800000000b6421704317292e800000001341358ee90e06c0800000000a23270b23d48e2f <|
  consChunk 288 0x800000000fd5f7f7935e424e800000000147f311e957ee2f8000000010e378a109957d5d <|
  consChunk 288 0x80000000065fee575b2b05e380000000080134235b80378980000000020ee738b3875703 <|
  consChunk 288 0x800000000034788228db3f3c80000000074c60f7840922578000000000901fc843faf662 <|
  consChunk 288 0x80000000000000001c3f6b52800000000022a174f050a4da8000000003afa342edcdef18 <|
  0x8000000000071be0b726f8ba8000000000071b72cb9b94a78000000000000000021b1ced

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4224` pass. -/
theorem node4224_first : firstCheck 4224 node4224 = true := by
  cega

/-- The fields `13` to `24` of the node `4224` pass. -/
theorem node4224_second : fieldsCheck 13 12 4224 node4224 = true := by
  cega

/-- The stored value of the node `4225`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4225 : ℕ :=
  consChunk 288 0x7ffffffffffffd3d5d283e5a7ffffffffffffcbf79fb70bc8000000000000350508aa085 <|
  consChunk 288 0x7ffffffffffffedc8bc061ec800000000000018393bd098c8000000000000207f84cb142 <|
  consChunk 288 0x800000000000009958a1a2867fffffffffffffbe0a335c3680000000000000cb0c9365e1 <|
  consChunk 288 0x7fffffffffffffd20f786ed58000000000000056229201147fffffffffffff8e6770ae63 <|
  consChunk 288 0x800000000000004654995f458000000000000044be8117437fffffffffffffb93d596b3e <|
  consChunk 288 0x8000000000000018cd7021d67fffffffffffffbb344372757fffffffffffffefe5431297 <|
  consChunk 288 0x80000000000000067ced7e467fffffffffffffd51565e02c80000000000000291a71b6b0 <|
  consChunk 288 0x8000000000000018b5201bef8000000000000001cfab75b880000000000000275dc91e37 <|
  consChunk 288 0x800000070ca2cb535372b0e980000007039088c698640b2a7ffffffffffffffec9fa16a1 <|
  consChunk 288 0x80000002166890d83a4e3c4880000003520afaa3da91e420800000057ecdfb2e0407aad4 <|
  consChunk 288 0x8000000014855a8870c853a880000000bbee80335e92ba0080000001567bd4e7a183c37f <|
  consChunk 288 0x800000002139e3a54b502f5c800000003ffa79b8f04be9bb800000007303b8306c231d2b <|
  consChunk 288 0x800000000b6c0cfb5d6fcd408000000013424871b6e90c19800000000a1fbb28515785bb <|
  consChunk 288 0x800000000fd843118ccb3fb2800000000145bb5c5dca2f018000000010e7ee5bc5a093e0 <|
  consChunk 288 0x8000000006603a88db0d18238000000007f97e2b68a3ff5580000000020e769363e60274 <|
  consChunk 288 0x8000000000338d8156cb251080000000074531e32aa4b03580000000008d043c2267ec40 <|
  consChunk 288 0x80000000000000001c5c77e2800000000022d27c0d23bdfa8000000003a8f08503772110 <|
  0x800000000007206a178117028000000000071ffcc1d031188000000000000000021d5ced

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4225` pass. -/
theorem node4225_first : firstCheck 4225 node4225 = true := by
  cega

/-- The fields `13` to `24` of the node `4225` pass. -/
theorem node4225_second : fieldsCheck 13 12 4225 node4225 = true := by
  cega

/-- The stored value of the node `4226`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4226 : ℕ :=
  consChunk 288 0x7ffffffffffffd45006ade697ffffffffffffcc73918f00080000000000003491c255624 <|
  consChunk 288 0x7ffffffffffffee182ba8617800000000000017dbdccc7d28000000000000201490ccf57 <|
  consChunk 288 0x80000000000000968839afcc7fffffffffffffbf46a140fc80000000000000c7491239b7 <|
  consChunk 288 0x7fffffffffffffd2b0d505698000000000000054f4a8b9437fffffffffffff904e21f6f6 <|
  consChunk 288 0x80000000000000458ed1d54980000000000000441d3c2a077fffffffffffffba0178b61c <|
  consChunk 288 0x800000000000001894f5869c7fffffffffffffbc25d189627ffffffffffffff03bdd3b5f <|
  consChunk 288 0x800000000000000640649afd7fffffffffffffd5c33c236e80000000000000283e4c74fc <|
  consChunk 288 0x800000000000001811550e178000000000000001bc16a1f480000000000000267cdd4730 <|
  consChunk 288 0x800000071106cb97fe4a3f608000000708e8f3d1210574657ffffffffffffffecc2fefe9 <|
  consChunk 288 0x8000000215d21b7a5469ab75800000035232652cefa3a5b88000000580d83940cf39697c <|
  consChunk 288 0x8000000014741fe186dfcf3880000000bb5b67b265774fae8000000155b993123c3849db <|
  consChunk 288 0x80000000212ede20113ca07f800000003fcf887d62bebd678000000072a5dc616acf2611 <|
  consChunk 288 0x800000000b73b0f73d63894780000000134380fe10f791ed800000000a1c6ef3958e1a74 <|
  consChunk 288 0x800000000fda4bd3680def558000000001436b3897189dfa8000000010ec61aed62212bb <|
  consChunk 288 0x800000000660743ead9d2d018000000007f18c909c8fc99380000000020e12d24e97513a <|
  consChunk 288 0x800000000032b7c4598f952280000000073dd0dffbd7c0ac800000000089fae497bdb210 <|
  consChunk 288 0x80000000000000001c793644800000000023096b564aa8c68000000003a2302ef0febce7 <|
  0x80000000000724e911d61783800000000007247c5499556a8000000000000000021f99df

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4226` pass. -/
theorem node4226_first : firstCheck 4226 node4226 = true := by
  cega

/-- The fields `13` to `24` of the node `4226` pass. -/
theorem node4226_second : fieldsCheck 13 12 4226 node4226 = true := by
  cega

/-- The stored value of the node `4227`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4227 : ℕ :=
  consChunk 288 0x7ffffffffffffd4cc76fd9367ffffffffffffccf217406538000000000000341be7fb6be <|
  consChunk 288 0x7ffffffffffffee686a2f7e08000000000000177d4d51e6b80000000000001fa7f5b4e03 <|
  consChunk 288 0x8000000000000093b39305037fffffffffffffc0853b929c80000000000000c37e2118a1 <|
  consChunk 288 0x7fffffffffffffd353cf8e1c8000000000000053c42fb3cc7fffffffffffff92378053ac <|
  consChunk 288 0x8000000000000044c467bde08000000000000043780332bd7fffffffffffffbac90492a9 <|
  consChunk 288 0x800000000000001859a755357fffffffffffffbd1c322e057ffffffffffffff092fff4b1 <|
  consChunk 288 0x800000000000000604e1af2c7fffffffffffffd674e951868000000000000027603c879d <|
  consChunk 288 0x80000000000000176ddf024a8000000000000001a9987efa80000000000000259a0e2938 <|
  consChunk 288 0x8000000715563617aca6bbf1800000070e2f3e3b06e7e24e7ffffffffffffffecddda1fe <|
  consChunk 288 0x8000000215346a33c37d5ecc80000003524db127bef7a65e8000000582cfe97613da2c09 <|
  consChunk 288 0x800000001462d9a749a0e50880000000bac7667fb56397e38000000154f3bcf913da4f6a <|
  consChunk 288 0x800000002124391a24666819800000003fa533ce23b6edd080000000724854c7c1d97a47 <|
  consChunk 288 0x800000000b7b0dcb6b0c8521800000001344dbef896dd6c5800000000a1940e4f495f613 <|
  consChunk 288 0x800000000fdc10b375676e748000000001410401765c37188000000010f0cfece7be770f <|
  consChunk 288 0x8000000006609a2bacf220178000000007e960ec7f15dd8580000000020dbc445fed4955 <|
  consChunk 288 0x800000000031f6bac65798558000000007363e2df5d23304800000000087049898bdc741 <|
  consChunk 288 0x80000000000000001c95a67f80000000002345369852256980000000039b63b70ddd24ef <|
  0x800000000007295d4b81c6c380000000000728f129512b7c80000000000000000221d3b7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4227` pass. -/
theorem node4227_first : firstCheck 4227 node4227 = true := by
  cega

/-- The fields `13` to `24` of the node `4227` pass. -/
theorem node4227_second : fieldsCheck 13 12 4227 node4227 = true := by
  cega

/-- The stored value of the node `4228`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4228 : ℕ :=
  consChunk 288 0x7ffffffffffffd54b1cbe9877ffffffffffffcd732aa9242800000000000033a37ef8327 <|
  consChunk 288 0x7ffffffffffffeeb972164e18000000000000171d93915ad80000000000001f39ba0765f <|
  consChunk 288 0x8000000000000090dad79d287fffffffffffffc1c5ed2a9480000000000000bfac021189 <|
  consChunk 288 0x7fffffffffffffd3f86c3b758000000000000052912681217fffffffffffff94237ae5e8 <|
  consChunk 288 0x8000000000000043f5577eb08000000000000042cee1c78b7fffffffffffffbb94067984 <|
  consChunk 288 0x80000000000000181b83a9bf7fffffffffffffbe175773447ffffffffffffff0ea9c8a99 <|
  consChunk 288 0x8000000000000005ca6638d17fffffffffffffd72a58721d800000000000002680585b57 <|
  consChunk 288 0x8000000000000016cadab7288000000000000001982770228000000000000024b57faaf7 <|
  consChunk 288 0x800000071990828c4e2dd19b800000071362e411c9293af17ffffffffffffffecf0fbc32 <|
  consChunk 288 0x80000002148f5635a78e0b2d80000003525c9eadf05f75fd8000000584b49ff96348c8f4 <|
  consChunk 288 0x80000000145185e73a8c79c580000000ba326c5dbfa2b9b080000001542a3947c274c79d <|
  consChunk 288 0x800000002119eceac6cde086800000003f7b70735de6c1578000000071eb13a4ca648063 <|
  consChunk 288 0x800000000b8223b6370c5fc780000000134653e4f746442d800000000a162e376af008ea <|
  consChunk 288 0x800000000fdd8e899d9d29bf80000000013e87a43ac861de8000000010f5347c37756295 <|
  consChunk 288 0x800000000660a9ea573308148000000007e0fca62eee598380000000020d730f016550f3 <|
  consChunk 288 0x80000000003149c6e5b7bfcd80000000072e7922f50ce0f7800000000084224d021f2be9 <|
  consChunk 288 0x80000000000000001cb1c89e80000000002384bcd10396b28000000003948c2deaaf8a21 <|
  0x8000000000072dc6272633a78000000000072d5aa2980277800000000000000002240a6a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4228` pass. -/
theorem node4228_first : firstCheck 4228 node4228 = true := by
  cega

/-- The fields `13` to `24` of the node `4228` pass. -/
theorem node4228_second : fieldsCheck 13 12 4228 node4228 = true := by
  cega

/-- The stored value of the node `4229`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4229 : ℕ :=
  consChunk 288 0x7ffffffffffffd5cbeda349b7ffffffffffffcdf6c1dea2180000000000003328904aa0a <|
  consChunk 288 0x7ffffffffffffef0b3b6b805800000000000016bcb87189280000000000001ec9e75d480 <|
  consChunk 288 0x800000000000008dfe4e22437fffffffffffffc30895aa6d80000000000000bbd31790f5 <|
  consChunk 288 0x7fffffffffffffd49ea356b880000000000000515b9fdce07fffffffffffff9611e88ba5 <|
  consChunk 288 0x800000000000004321ac6b4e800000000000004221e602b07fffffffffffffbc62775e69 <|
  consChunk 288 0x8000000000000017da92a8827fffffffffffffbf172906367ffffffffffffff142a88d80 <|
  consChunk 288 0x800000000000000590f01af77fffffffffffffd7e369ae4980000000000000259eb92a04 <|
  consChunk 288 0x800000000000001628696be5800000000000000187b5ff128000000000000023cf5d5975 <|
  consChunk 288 0x800000071db4e2b36905fc7780000007188320b6befbbeda7ffffffffffffffecfd5a5bf <|
  consChunk 288 0x8000000213e2982fe58188b380000003525ec1f4c8db675d800000058685b30b7a1739ce <|
  consChunk 288 0x80000000144020f2fde88ffe80000000b99c59d38d4c382180000001535cd6670aecd74c <|
  consChunk 288 0x80000000210fef37f20df443800000003f522d8ec5e6e4f680000000718e01243ecf7ef8 <|
  consChunk 288 0x800000000b88f2ce0cccc99d800000001347e21ea2868b6d800000000a13335a191719d0 <|
  consChunk 288 0x800000000fdec10b943f36dc80000000013bf86a8a84f1f58000000010f989771bc617b7 <|
  consChunk 288 0x800000000660a045f6e732508000000007d860f59f7ee50880000000020d372d1e1287dd <|
  consChunk 288 0x800000000030b02ef34a1dc38000000007268070c6567b5380000000008154f54dcce5a6 <|
  consChunk 288 0x80000000000000001ccd9cb0800000000023c6c809ce7de180000000038daa5c8717ad7f <|
  0x8000000000073222e89948ae80000000000731b80441f0b0800000000000000002263dea

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4229` pass. -/
theorem node4229_first : firstCheck 4229 node4229 = true := by
  cega

/-- The fields `13` to `24` of the node `4229` pass. -/
theorem node4229_second : fieldsCheck 13 12 4229 node4229 = true := by
  cega

/-- The stored value of the node `4230`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4230 : ℕ :=
  consChunk 288 0x7ffffffffffffd64edcdf6247ffffffffffffce7cd057dbd800000000000032ab2774a47 <|
  consChunk 288 0x7ffffffffffffef5dbc901e58000000000000165ac6bab6980000000000001e588972455 <|
  consChunk 288 0x800000000000008b1e51125c7fffffffffffffc44d0cf4f580000000000000b7f3da64de <|
  consChunk 288 0x7fffffffffffffd54664bf66800000000000005023bbf0127fffffffffffff98028f4ce2 <|
  consChunk 288 0x8000000000000042497c9b428000000000000041711f97d67fffffffffffffbd34446de2 <|
  consChunk 288 0x800000000000001796e3f18d7fffffffffffffc01b8729687ffffffffffffff19b1cd9e7 <|
  consChunk 288 0x8000000000000005587a4d4d7fffffffffffffd89ff53fd18000000000000024bb79e4a5 <|
  consChunk 288 0x800000000000001586af1cdf80000000000000017833b6fb8000000000000022e7d7ff87 <|
  consChunk 288 0x8000000721c2715f5d7ab339800000071d8f1a7b89e63b687ffffffffffffffed040e88e <|
  consChunk 288 0x80000002132dddf9dd41ceca800000035253a09f1a99cd23800000058842647c712284d2 <|
  consChunk 288 0x80000000142ea68c147704fb80000000b9050a6a4c9e29a080000001528b5aad8ed9c011 <|
  consChunk 288 0x80000000210634f0f23a24d9800000003f29589c18dcb30b80000000713102464f095ce4 <|
  consChunk 288 0x800000000b8f7b0cccf124208000000013497f884190a40c800000000a104c8bdd776f24 <|
  consChunk 288 0x800000000fdfa38a8aeff6a180000000013958b18a1e29b08000000010fdc8973201f445 <|
  consChunk 288 0x80000000066079b263822d788000000007cf8ef1f0ab047980000000020d0878418aca1c <|
  consChunk 288 0x80000000003029135a69044080000000071e5292f297ce0a80000000007e9d624b959244 <|
  consChunk 288 0x80000000000000001ce922c78000000000240a1402aac0da800000000386bef521202ec8 <|
  0x8000000000073672dc40b63380000000000736089ab2ca02800000000000000002286e2c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4230` pass. -/
theorem node4230_first : firstCheck 4230 node4230 = true := by
  cega

/-- The fields `13` to `24` of the node `4230` pass. -/
theorem node4230_second : fieldsCheck 13 12 4230 node4230 = true := by
  cega

/-- The stored value of the node `4231`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4231 : ℕ :=
  consChunk 288 0x7ffffffffffffd6d3dccb1287ffffffffffffcf0548a64508000000000000322b50d26a8 <|
  consChunk 288 0x7ffffffffffffefb0eb55115800000000000015f7c9d977480000000000001de5acbe626 <|
  consChunk 288 0x80000000000000883b41588a7fffffffffffffc5932869d080000000000000b40ecab482 <|
  consChunk 288 0x7fffffffffffffd5ef9d499b800000000000004ee99f8a867fffffffffffff99f52fa813 <|
  consChunk 288 0x80000000000000416ce289ca8000000000000040bc9e9b097fffffffffffffbe095654b9 <|
  consChunk 288 0x8000000000000017508aa1b57fffffffffffffc1244f28d77ffffffffffffff1f3f3f630 <|
  consChunk 288 0x800000000000000520fe0f7b7fffffffffffffd95fcfe9c88000000000000023d6b5bb3f <|
  consChunk 288 0x8000000000000014e5cffa9f8000000000000001698e927b8000000000000021ff221b39 <|
  consChunk 288 0x8000000725b866a4cd140e0c80000007228612f2b450165e7ffffffffffffffed0640408 <|
  consChunk 288 0x800000021270e289153fb6ef80000003523ad23e38ea3e038000000589ea0fae25ef21cf <|
  consChunk 288 0x80000000141d132a7a3e6d2280000000b86c5fdfe1b919ab8000000151b59634f502d348 <|
  consChunk 288 0x8000000020fcb4679d8cb595800000003f00e1b747f9938b8000000070d40059da8d0e26 <|
  consChunk 288 0x800000000b95bc62a7d6204980000000134b25d5c8da96c8800000000a0d767fa726cbfd <|
  consChunk 288 0x800000000fe031c94207f39b800000000136aa9e524013b9800000001101ec390a1e99e2 <|
  consChunk 288 0x80000000066032d90accbdc98000000007c687a7a5aa75a880000000020ce6bae9eef303 <|
  consChunk 288 0x80000000002fb36cab13738d800000000715ee4c42d0c68b80000000007bfc26a557d5b2 <|
  consChunk 288 0x80000000000000001d045b008000000000244d5a8a72c5f280000000037fcacb9e850bf6 <|
  0x8000000000073ab585b8bf228000000000073a4be984f92c8000000000000000022a9b23

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4231` pass. -/
theorem node4231_first : firstCheck 4231 node4231 = true := by
  cega

/-- The fields `13` to `24` of the node `4231` pass. -/
theorem node4231_second : fieldsCheck 13 12 4231 node4231 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
