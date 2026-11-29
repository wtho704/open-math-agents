import research.Erdos1052FermatLevels

/-!
# Certified exclusions from the FermatSearch factor table

For each displayed level s, the factor q comes from
https://www.fermatsearch.org/factors/faclist.php. The discovery credit in
each comment is the table's attribution for the factor. Repeated modular
squaring and the least-prime-factor bound recheck the factor and its primality.
The deductions about unitary perfect numbers are due to @wtho704.
-/

namespace Erdos1052FermatLevels

set_option maxRecDepth 10000
set_option exponentiation.threshold 2000


/-- Fermat factor credited to P. Seelhoff. -/
theorem exclude_level_36 (S : Support 36) : False := by
  have hroot : 2748779069441 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to J. Cullen & A. Cunningham; A. E. Western. -/
theorem exclude_level_38 (S : Support 38) : False := by
  have hroot : 6597069766657 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to R. M. Robinson. -/
theorem exclude_level_39 (S : Support 39) : False := by
  have hroot : 46179488366593 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h263 : 263 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact (by decide : 263 ≠ 46179488366593)
    (S.unique (q:=11) h263 hroot (by norm_num) (by decide) (by decide) (by decide))

/-- Fermat factor credited to P. Samidoost. -/
theorem exclude_level_43 (S : Support 43) : False := by
  have hroot : 7482850493766970889994241 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h22511 : 22511 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h7 : 7 ∈ S.primes := S.step h22511 (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to C. Vonck. -/
theorem exclude_level_52 (S : Support 52) : False := by
  have hroot : 1475547810493913550438096961537 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  exact S.square (q:=7) hroot (by norm_num) (by decide) (by decide)

/-- Fermat factor credited to R. M. Robinson. -/
theorem exclude_level_55 (S : Support 55) : False := by
  have hroot : 4179340454199820289 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h11299 : 11299 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.square (q:=5) h11299 (by norm_num) (by decide) (by decide)

/-- Fermat factor credited to R. M. Robinson. -/
theorem exclude_level_58 (S : Support 58) : False := by
  have hroot : 219055085875300925441 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h1667 : 1667 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact (by decide : 1667 ≠ 219055085875300925441)
    (S.unique (q:=139) h1667 hroot (by norm_num) (by decide) (by decide) (by decide))

/-- Fermat factor credited to G. B. Gostin. -/
theorem exclude_level_61 (S : Support 61) : False := by
  have hroot : 4057181540151185357230047233 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h17 : 17 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h17 (by decide)

/-- Fermat factor credited to D. E. Shippee. -/
theorem exclude_level_62 (S : Support 62) : False := by
  have hroot : 12857380619375557476353 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h13 : 13 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h7 : 7 ∈ S.primes := S.step h13 (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to G. B. Gostin. -/
theorem exclude_level_64 (S : Support 64) : False := by
  have hroot : 2634732075339197803231444993 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to R. Maznichenko. -/
theorem exclude_level_65 (S : Support 65) : False := by
  have hroot : 357393347081793620781479724788482049 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  exact S.square (q:=5) hroot (by norm_num) (by decide) (by decide)

/-- Fermat factor credited to D. E. Shippee. -/
theorem exclude_level_66 (S : Support 66) : False := by
  have hroot : 4457323664018586376077313 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to J. C. Morehead. -/
theorem exclude_level_73 (S : Support 73) : False := by
  have hroot : 188894659314785808547841 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  exact S.square (q:=7) hroot (by norm_num) (by decide) (by decide)

/-- Fermat factor credited to G. B. Gostin. -/
theorem exclude_level_75 (S : Support 75) : False := by
  have hroot : 520961043404985083798310879233 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h17 : 17 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h17 (by decide)

/-- Fermat factor credited to R. M. Robinson & J. L. Selfridge. -/
theorem exclude_level_77 (S : Support 77) : False := by
  have hroot : 256896736668108699625062401 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  exact S.square (q:=11) hroot (by norm_num) (by decide) (by decide)

/-- Fermat factor credited to R. M. Robinson & J. L. Selfridge. -/
theorem exclude_level_81 (S : Support 81) : False := by
  have hroot : 5241902353849032101525979137 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to M. Dangler. -/
theorem exclude_level_86 (S : Support 86) : False := by
  have hroot : 6195449970597928748332522715641578258433 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to T. Nohara. -/
theorem exclude_level_88 (S : Support 88) : False := by
  have hroot : 148481934042154969241780501829489000449 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  exact S.square (q:=5) hroot (by norm_num) (by decide) (by decide)

/-- Fermat factor credited to P. Grobstich. -/
theorem exclude_level_90 (S : Support 90) : False := by
  have hroot : 985016348367230226078056532654006730753 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  exact S.square (q:=23) hroot (by norm_num) (by decide) (by decide)

/-- Fermat factor credited to R. Baillie. -/
theorem exclude_level_93 (S : Support 93) : False := by
  have hroot : 7316007754729683197725441917976577 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h41 : 41 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h7 : 7 ∈ S.primes := S.step h41 (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to G. B. Gostin & P. B. McLaughlin;  H. Suyama. -/
theorem exclude_level_99 (S : Support 99) : False := by
  have hroot : 329244355096077565991935730125897729 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h17 : 17 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h17 (by decide)

/-- Fermat factor credited to P. Strasser. -/
theorem exclude_level_103 (S : Support 103) : False := by
  have hroot : 308096120572890968848095925369777111595921440769 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to G. B. Gostin. -/
theorem exclude_level_107 (S : Support 107) : False := by
  have hroot : 3346902437331832346018436558958369334886401 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to T. Taura. -/
theorem exclude_level_116 (S : Support 116) : False := by
  have hroot : 4563438810603420826872624280490561141381005313 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  exact S.square (q:=29) hroot (by norm_num) (by decide) (by decide)

/-- Fermat factor credited to R. M. Robinson. -/
theorem exclude_level_125 (S : Support 125) : False := by
  have hroot : 850705917302346158658436518579420528641 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h101 : 101 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h17 : 17 ∈ S.primes := S.step h101 (by norm_num) (by decide) (by decide)
  exact S.reserved h17 (by decide)

/-- Fermat factor credited to P. Strasser. -/
theorem exclude_level_132 (S : Support 132) : False := by
  have hroot : 46842071212744845599962218807393559947324348854918184961 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to P. Samidoost. -/
theorem exclude_level_133 (S : Support 133) : False := by
  have hroot : 3836232386548105510567872577199319351015739156856833 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h4057 : 4057 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h2029 : 2029 ∈ S.primes := S.step h4057 (by norm_num) (by decide) (by decide)
  have h7 : 7 ∈ S.primes := S.step h2029 (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to R. M. Robinson. -/
theorem exclude_level_144 (S : Support 144) : False := by
  have hroot : 3032901347000164747248857685080177164813336577 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h167 : 167 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h7 : 7 ∈ S.primes := S.step h167 (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to G. B. Gostin & P. B. McLaughlin. -/
theorem exclude_level_147 (S : Support 147) : False := by
  have hroot : 2230074519853062314153571827264836150598041600001 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to R. M. Robinson. -/
theorem exclude_level_150 (S : Support 150) : False := by
  have hroot : 287733134849521512021350451441018219494761719398401 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h68749 : 68749 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.square (q:=5) h68749 (by norm_num) (by decide) (by decide)

/-- Fermat factor credited to G. B. Gostin. -/
theorem exclude_level_164 (S : Support 164) : False := by
  have hroot : 343390041044181900054983258125842173093877961821829176754177 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h17 : 17 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h17 (by decide)

/-- Fermat factor credited to R. Maznichenko. -/
theorem exclude_level_166 (S : Support 166) : False := by
  have hroot : 8005705634611551271269985633916919970948098093294822472135213057 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to L. N. Durman. -/
theorem exclude_level_172 (S : Support 172) : False := by
  have hroot : 492544145925433733451855533863925475950550777193174123310743553 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h13 : 13 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h7 : 7 ∈ S.primes := S.step h13 (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to G. B. Gostin. -/
theorem exclude_level_184 (S : Support 184) : False := by
  have hroot : 22953190542224652377639611826608942557783370967811443134226759681 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  exact S.square (q:=11) hroot (by norm_num) (by decide) (by decide)

/-- Fermat factor credited to S. Batalov. -/
theorem exclude_level_195 (S : Support 195) : False := by
  have hroot : 9761213910603494986281795830720869047027739722070601061612088452553113601 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h17 : 17 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h17 (by decide)

/-- Fermat factor credited to G. B. Gostin & P. B. McLaughlin. -/
theorem exclude_level_201 (S : Support 201) : False := by
  have hroot : 124569837190956926160012901398286924947521176078042100592562667521 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h35677 : 35677 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h17839 : 17839 ∈ S.primes := S.step h35677 (by norm_num) (by decide) (by decide)
  have h683 : 683 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h19 : 19 ∈ S.primes := S.step h683 (by norm_num) (by decide) (by decide)
  exact (by decide : 17839 ≠ 19)
    (S.unique (q:=5) h17839 h19 (by norm_num) (by decide) (by decide) (by decide))

/-- Fermat factor credited to R. M. Robinson. -/
theorem exclude_level_207 (S : Support 207) : False := by
  have hroot : 2468256835981809063232453773836025757474103798450369795022913537 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to R. M. Robinson. -/
theorem exclude_level_228 (S : Support 228) : False := by
  have hroot : 100075322028463174917803960003016869060541080096470605049856601245089793 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h13 : 13 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h7 : 7 ∈ S.primes := S.step h13 (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to G. B. Gostin. -/
theorem exclude_level_232 (S : Support 232) : False := by
  have hroot : 7829316209512367114436352285045953475968909194037786694784768894390715704934401 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h1871 : 1871 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h13 : 13 ∈ S.primes := S.step h1871 (by norm_num) (by decide) (by decide)
  have h7 : 7 ∈ S.primes := S.step h13 (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to G. B. Gostin. -/
theorem exclude_level_251 (S : Support 251) : False := by
  have hroot : 2483788281013398950069551842716895472418469388169137840250018522273911908790580543489 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h13 : 13 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h7 : 7 ∈ S.primes := S.step h13 (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to R. M. Robinson. -/
theorem exclude_level_268 (S : Support 268) : False := by
  have hroot : 2549752921046269405581793752705868564968158976255933121643003787782311874331836153857 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h379 : 379 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h19 : 19 ∈ S.primes := S.step h379 (by norm_num) (by decide) (by decide)
  exact (by decide : 19 ≠ 379)
    (S.unique (q:=5) h19 h379 (by norm_num) (by decide) (by decide) (by decide))

/-- Fermat factor credited to W. Keller. -/
theorem exclude_level_275 (S : Support 275) : False := by
  have hroot : 21706410867284183773918607615892588503368932816149080940707125960217647030740397154369537 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h1237 : 1237 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h619 : 619 ∈ S.primes := S.step h1237 (by norm_num) (by decide) (by decide)
  exact (by decide : 619 ≠ 21706410867284183773918607615892588503368932816149080940707125960217647030740397154369537)
    (S.unique (q:=31) h619 hroot (by norm_num) (by decide) (by decide) (by decide))

/-- Fermat factor credited to R. M. Robinson. -/
theorem exclude_level_284 (S : Support 284) : False := by
  have hroot : 13925050619474025980350702948110983522812772222325736088332991353008465916350934514925569 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h79 : 79 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact (by decide : 79 ≠ 13925050619474025980350702948110983522812772222325736088332991353008465916350934514925569)
    (S.unique (q:=5) h79 hroot (by norm_num) (by decide) (by decide) (by decide))

/-- Fermat factor credited to V. A. Danilov. -/
theorem exclude_level_286 (S : Support 286) : False := by
  have hroot : 39026241630054464719628466792715223313011205973266318488398292576561696100149763734405467204485121 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  exact S.square (q:=11) hroot (by norm_num) (by decide) (by decide)

/-- Fermat factor credited to H. Suyama. -/
theorem exclude_level_287 (S : Support 287) : False := by
  have hroot : 5883333886727775976698171995576890538388396263932623497320688846646076849658269832556052481 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h17 : 17 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h17 (by decide)

/-- Fermat factor credited to R. Baillie. -/
theorem exclude_level_298 (S : Support 298) : False := by
  have hroot : 2012591544618472253233224340148465623118850772941945015628506763962128724166176665709196607489 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h17 : 17 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h17 (by decide)

/-- Fermat factor credited to A. V. Komkov. -/
theorem exclude_level_299 (S : Support 299) : False := by
  have hroot : 8877983111156101952496236720535971321424093625903297524052496806812273195606595823109462257846294937601 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h23539 : 23539 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h139 : 139 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact (by decide : 23539 ≠ 139)
    (S.unique (q:=5) h23539 h139 (by norm_num) (by decide) (by decide) (by decide))

/-- Fermat factor credited to R. M. Robinson. -/
theorem exclude_level_316 (S : Support 316) : False := by
  have hroot : 14951909251446370576765151943186864802218931656496569389629291254755538080464483850160734608556033 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h3361 : 3361 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.square (q:=41) h3361 (by norm_num) (by decide) (by decide)

/-- Fermat factor credited to H. Suyama. -/
theorem exclude_level_329 (S : Support 329) : False := by
  have hroot : 21190085021697819523320801576315515787541505446493442084092865634899624656243553944189395658999345446913 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h53759 : 53759 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h7 : 7 ∈ S.primes := S.step h53759 (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to W. Keller. -/
theorem exclude_level_334 (S : Support 334) : False := by
  have hroot : 123674225173573992898560847848428356149321021066302878018107598177018659542826127082041293423471601718919169 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h17 : 17 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h17 (by decide)

/-- Fermat factor credited to G. B. Gostin. -/
theorem exclude_level_338 (S : Support 338) : False := by
  have hroot : 247755967423497752917624201204921579598157719287536606049791179570979479089029742087772746745088985809339547649 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  exact S.square (q:=5) hroot (by norm_num) (by decide) (by decide)

/-- Fermat factor credited to V. A. Danilov. -/
theorem exclude_level_343 (S : Support 343) : False := by
  have hroot : 347206389941000077448971434244226184003078009743951298669883425833762187037434471381900460671035850318352922705921 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h41 : 41 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h13 : 13 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact (by decide : 41 ≠ 13)
    (S.unique (q:=7) h41 h13 (by norm_num) (by decide) (by decide) (by decide))

/-- Fermat factor credited to G. B. Gostin. -/
theorem exclude_level_353 (S : Support 353) : False := by
  have hroot : 1387735831131908692199243055807000081114674973080411132276928132381881519464873595521804469200103443236187789066241 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h241 : 241 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.square (q:=11) h241 (by norm_num) (by decide) (by decide)

/-- Fermat factor credited to G. B. Gostin. -/
theorem exclude_level_375 (S : Support 375) : False := by
  have hroot : 225715315980566002163147019003675038798347842967250462771248078804348279177125790453360329262973588113571099847816118273 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h401 : 401 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h67 : 67 ∈ S.primes := S.step h401 (by norm_num) (by decide) (by decide)
  exact S.reserved h67 (by decide)

/-- Fermat factor credited to G. B. Gostin. -/
theorem exclude_level_376 (S : Support 376) : False := by
  have hroot : 498911280740480989104565665048026261719748180497263990822582224544981535767711078981306456058903964727927961631076646913 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h461 : 461 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact (by decide : 461 ≠ 498911280740480989104565665048026261719748180497263990822582224544981535767711078981306456058903964727927961631076646913)
    (S.unique (q:=11) h461 hroot (by norm_num) (by decide) (by decide) (by decide))

/-- Fermat factor credited to H. Suyama. -/
theorem exclude_level_416 (S : Support 416) : False := by
  have hroot : 5834384788483228338551355432892880478495764441568399184910733277665385999017745909419321144094623785063821984198324557029767643137 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h43649 : 43649 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.square (q:=5) h43649 (by norm_num) (by decide) (by decide)

/-- Fermat factor credited to G. B. Gostin. -/
theorem exclude_level_417 (S : Support 417) : False := by
  have hroot : 639483388234682729652752441430977387718779128213782470831766701242328984008727534420659402071397414330001897530822447355859581490167809 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h3847 : 3847 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h13 : 13 ∈ S.primes := S.step h3847 (by norm_num) (by decide) (by decide)
  have h7 : 7 ∈ S.primes := S.step h13 (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to G. B. Gostin. -/
theorem exclude_level_425 (S : Support 425) : False := by
  have hroot : 15559325025395938443023966129605385671957332328346116710861796244627010890557329458770453474532469216806014151603094000315394547542632293203969 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h109 : 109 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact (by decide : 109 ≠ 15559325025395938443023966129605385671957332328346116710861796244627010890557329458770453474532469216806014151603094000315394547542632293203969)
    (S.unique (q:=5) h109 hroot (by norm_num) (by decide) (by decide) (by decide))

/-- Fermat factor credited to G. B. Gostin. -/
theorem exclude_level_431 (S : Support 431) : False := by
  have hroot : 255941146819932885714285620421822890623684557958553086878118724595939607868854061161922859864328334493177722440503379294389170785946173441 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h977 : 977 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h163 : 163 ∈ S.primes := S.step h977 (by norm_num) (by decide) (by decide)
  have h41 : 41 ∈ S.primes := S.step h163 (by norm_num) (by decide) (by decide)
  have h7 : 7 ∈ S.primes := S.step h41 (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to R. M. Robinson. -/
theorem exclude_level_452 (S : Support 452) : False := by
  have hroot : 2511954631165617413738463080060943670726184542535371216332830128368289379719903223015316271266766882577995274671255910938295583228492251137 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h1579 : 1579 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h79 : 79 ∈ S.primes := S.step h1579 (by norm_num) (by decide) (by decide)
  exact (by decide : 79 ≠ 1579)
    (S.unique (q:=5) h79 h1579 (by norm_num) (by decide) (by decide) (by decide))

/-- Fermat factor credited to R. Propper. -/
theorem exclude_level_459 (S : Support 459) : False := by
  have hroot : 519138313446982790839444619513901486389414368266098168519329674185369831491552397408102982000740945950717303990763080715328636758752907197076210301534209 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to V. A. Danilov. -/
theorem exclude_level_480 (S : Support 480) : False := by
  have hroot : 283403264262669677217939423810955702603540644222494585324778425150068513881709235180235551690329800020295944364397153454166968101161591081621787858457067521 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to V. S. Maiorov. -/
theorem exclude_level_517 (S : Support 517) : False := by
  have hroot : 291675363813893396835829399522430668258063953021096166863226950723300150980461320189252680402113872473383784533266925139951127792754319645771850195857716328129749843969 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h29 : 29 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact (by decide : 29 ≠ 291675363813893396835829399522430668258063953021096166863226950723300150980461320189252680402113872473383784533266925139951127792754319645771850195857716328129749843969)
    (S.unique (q:=5) h29 hroot (by norm_num) (by decide) (by decide) (by decide))

/-- Fermat factor credited to R. Baillie. -/
theorem exclude_level_544 (S : Support 544) : False := by
  have hroot : 103654973826275244659954807217085022028357821605676159226641408392976737858671080532150697407833645348734177780996321423638718449918588664834756189767133375222303948801 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h17 : 17 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h17 (by decide)

/-- Fermat factor credited to G. B. Gostin. -/
theorem exclude_level_547 (S : Support 547) : False := by
  have hroot : 285173721235758208215229266419071564426248645773596592799282924701275059388102833718621316029366896929742381303472084010556199733310244804228228611399519259540487560757249 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  exact S.square (q:=5) hroot (by norm_num) (by decide) (by decide)

/-- Fermat factor credited to S. Kuzmin. -/
theorem exclude_level_569 (S : Support 569) : False := by
  have hroot : 818241976915914640716790324120916391741122998161921580405715222043674442752043550974946992483230258506931963939895456073705550314552797426695434976107721739557639585629450386014208001 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  exact S.square (q:=7) hroot (by norm_num) (by decide) (by decide)

/-- Fermat factor credited to T. Taura. -/
theorem exclude_level_579 (S : Support 579) : False := by
  have hroot : 505395440988231174677971517424629443726522509578216061723465715571347273063493032144068749286408577597722580820826973974567487443454324584858123107908257184737420798087904466279858177 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to A. Vuori. -/
theorem exclude_level_600 (S : Support 600) : False := by
  have hroot : 825014840099307234040894887379208911733247107969976047010011452154810417311069831296885590518351080011909699691156757619335517806682584983141491918731152258368765397779747077000066555199881217 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h149 : 149 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.square (q:=5) h149 (by norm_num) (by decide) (by decide)

/-- Fermat factor credited to G. B. Gostin. -/
theorem exclude_level_620 (S : Support 620) : False := by
  have hroot : 702030860782307454136709638627290976887514132878326421919415115610371621458906237625688508957378676524890103733913816530340815819056940165880395360921095103554285550346343941558741226804746387457 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h27733 : 27733 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.square (q:=7) h27733 (by norm_num) (by decide) (by decide)

/-- Fermat factor credited to G. B. Gostin. -/
theorem exclude_level_635 (S : Support 635) : False := by
  have hroot : 621802840934398699842981068930362273491277998546334864786503640662084385675623859420914113255412708059450951839534001128117429406257242929611523880153894273960553344838790619418848302221447945705750529 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h67 : 67 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h67 (by decide)

/-- Fermat factor credited to W. Keller. -/
theorem exclude_level_637 (S : Support 637) : False := by
  have hroot : 436862814018560436575329463589014294941176416026064110472818841973891395810565277112714163509260946271604558426290811688813064854481140939208688826686041452953504994059344089500335369655996804759553 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to T. Taura. -/
theorem exclude_level_642 (S : Support 642) : False := by
  have hroot : 3864859579977785481793229582371514537547178690946256748101548509937219285979461863992397427374646130977757517718998474662708652364737028311868591225347114176617634347703748977112066221295241842640551937 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to R. Maznichenko. -/
theorem exclude_level_666 (S : Support 666) : False := by
  have hroot : 266896738755652501605591109730564695224046518097201620134749809921816555525589965014364930281470086850850680147625232237757821357251029725986848655614328870628739715437786780853313347604998847020435389182380081153 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h17 : 17 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h17 (by decide)

/-- Fermat factor credited to T. Taura. -/
theorem exclude_level_667 (S : Support 667) : False := by
  have hroot : 1204214491587147171054622635924249549176376442930838077832974728215736448523205604241205550716285371797337628949022494698945867739796215158350121023780010366882589573911437145593791446851422690066491907881566209 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h26981 : 26981 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h1499 : 1499 ∈ S.primes := S.step h26981 (by norm_num) (by decide) (by decide)
  exact S.square (q:=5) h1499 (by norm_num) (by decide) (by decide)

/-- Fermat factor credited to A. O. L. Atkin & N. W. Rickert. -/
theorem exclude_level_692 (S : Support 692) : False := by
  have hroot : 117859920044068243896618429563282882912487301207006739289383356484383779832218967170484340828469716235304587145933743190632341653855680855308207599704918705294309230381221711778231966075095605883859914421704851457 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to G. B. Gostin. -/
theorem exclude_level_851 (S : Support 851) : False := by
  have hroot : 1912433845940240030780303390415061030638234143917198358582728684434187696118532593094032867077053876349420508016120675083460906634186762952840930000046826830940019392268070067304893460248932559942129589202924549884513345492603382906861999417309288584396684161712129 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to G. B. Gostin. -/
theorem exclude_level_885 (S : Support 885) : False := by
  have hroot : 17106629889460279264863661995685827935467506444346743514136598568344760944949294704104500412000415293844958788903935435761839377552045828162873336862105657778563605323501604084820929028956945878499311922580078875666370618979491893196562584660667576126335124303056674563817473 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : 7 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h7 (by decide)

/-- Fermat factor credited to W. Keller. -/
theorem exclude_level_931 (S : Support 931) : False := by
  have hroot : 144127371256269500959675491153689092376003491225287988341098981481549912327314584056990190638421404097692893882985012280525017173457355362791249936693762369735312359291416398914855103687552783578487539239646855608107640682771122655028898505692972963612251442105784944675545616083845121 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h569 : 569 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  have h113 : 113 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact (by decide : 569 ≠ 113)
    (S.unique (q:=19) h569 h113 (by norm_num) (by decide) (by decide) (by decide))

/-- Fermat factor credited to A. Sen. -/
theorem exclude_level_943 (S : Support 943) : False := by
  have hroot : 728762615413459547674942815654390986685138205643029348093590013993458929626137971221671506867051428262669340196129669158164150021306495470459958193268756568951326462819622740729371759078037368069766626184028331154712505837524481028258651549795987819264082794862880265261077680868885640084356857857 ∈ S.primes :=
    root_of_residue S (by decide) (by decide) (by decide) (by decide +kernel)
  have h67 : 67 ∈ S.primes := S.step hroot (by norm_num) (by decide) (by decide)
  exact S.reserved h67 (by decide)

/-- Exact levels, inclusive of every odd multiplier. -/
def excludedLevels : List ℕ :=
  [36, 38, 39, 43, 52, 55, 58, 61, 62, 64, 65, 66, 73, 75, 77, 81, 86, 88, 90, 93, 99, 103, 107, 116, 125, 132, 133, 144, 147, 150, 164, 166, 172, 184, 195, 201, 207, 228, 232, 251, 268, 275, 284, 286, 287, 298, 299, 316, 329, 334, 338, 343, 353, 375, 376, 416, 417, 425, 431, 452, 459, 480, 517, 544, 547, 569, 579, 600, 620, 635, 637, 642, 666, 667, 692, 851, 885, 931, 943]

theorem excludes_catalogue {s : ℕ} (S : Support s) (h : s ∈ excludedLevels) : False := by
  simp only [excludedLevels,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_level_36 S
  · exact exclude_level_38 S
  · exact exclude_level_39 S
  · exact exclude_level_43 S
  · exact exclude_level_52 S
  · exact exclude_level_55 S
  · exact exclude_level_58 S
  · exact exclude_level_61 S
  · exact exclude_level_62 S
  · exact exclude_level_64 S
  · exact exclude_level_65 S
  · exact exclude_level_66 S
  · exact exclude_level_73 S
  · exact exclude_level_75 S
  · exact exclude_level_77 S
  · exact exclude_level_81 S
  · exact exclude_level_86 S
  · exact exclude_level_88 S
  · exact exclude_level_90 S
  · exact exclude_level_93 S
  · exact exclude_level_99 S
  · exact exclude_level_103 S
  · exact exclude_level_107 S
  · exact exclude_level_116 S
  · exact exclude_level_125 S
  · exact exclude_level_132 S
  · exact exclude_level_133 S
  · exact exclude_level_144 S
  · exact exclude_level_147 S
  · exact exclude_level_150 S
  · exact exclude_level_164 S
  · exact exclude_level_166 S
  · exact exclude_level_172 S
  · exact exclude_level_184 S
  · exact exclude_level_195 S
  · exact exclude_level_201 S
  · exact exclude_level_207 S
  · exact exclude_level_228 S
  · exact exclude_level_232 S
  · exact exclude_level_251 S
  · exact exclude_level_268 S
  · exact exclude_level_275 S
  · exact exclude_level_284 S
  · exact exclude_level_286 S
  · exact exclude_level_287 S
  · exact exclude_level_298 S
  · exact exclude_level_299 S
  · exact exclude_level_316 S
  · exact exclude_level_329 S
  · exact exclude_level_334 S
  · exact exclude_level_338 S
  · exact exclude_level_343 S
  · exact exclude_level_353 S
  · exact exclude_level_375 S
  · exact exclude_level_376 S
  · exact exclude_level_416 S
  · exact exclude_level_417 S
  · exact exclude_level_425 S
  · exact exclude_level_431 S
  · exact exclude_level_452 S
  · exact exclude_level_459 S
  · exact exclude_level_480 S
  · exact exclude_level_517 S
  · exact exclude_level_544 S
  · exact exclude_level_547 S
  · exact exclude_level_569 S
  · exact exclude_level_579 S
  · exact exclude_level_600 S
  · exact exclude_level_620 S
  · exact exclude_level_635 S
  · exact exclude_level_637 S
  · exact exclude_level_642 S
  · exact exclude_level_666 S
  · exact exclude_level_667 S
  · exact exclude_level_692 S
  · exact exclude_level_851 S
  · exact exclude_level_885 S
  · exact exclude_level_931 S
  · exact exclude_level_943 S

theorem unitary_level_exclusions {n s m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=11)
    (ha : padicValNat 2 n = 2^s*m) (hm : Odd m) : s ∉ excludedLevels := by
  obtain ⟨S⟩ := support_of_unitary hn hk he ha hm
  exact excludes_catalogue S

end Erdos1052FermatLevels
