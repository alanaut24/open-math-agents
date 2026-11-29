import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2
import Mathlib
set_option maxHeartbeats 0
set_option maxRecDepth 4096

/-!
Exact odd binary-source component with total 3-charge four. Its mandatory seed
factor 3 leaves successor ledger three. The source exponent is at least 100.
The checker and soundness adapt @gregplumbly #41247, @aroth01 and
@adammcarter's merged path/tail bounds; the component strategy follows
@drdedge #47497. All numerical acceptance requires an exact proper divisor
or rational inequality; GitHub Lean checking remains required.
-/

namespace Erdos1052ElevenFourComponentCertificate

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
   B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)

/-- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/-- Generate only subproducts that can fit the current candidate window.
The harmless empty product is retained even for N=0. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t =>
      let D := subProdsLe N t
      D ++ ((D.map (fun d => c * d)).filter (fun d => decide (d ≤ N)))

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, 1 ≤ c) →
    ∀ d : ℕ, d ∈ subProds l → d ≤ N → d ∈ subProdsLe N l
  | [], _, d, hd, _ => by simpa only [subProds, subProdsLe] using hd
  | c :: t, hl, d, hd, hle => by
    have ht : ∀ x ∈ t, 1 ≤ x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [subProds, List.mem_append, List.mem_map] at hd
    rw [subProdsLe, List.mem_append]
    rcases hd with hd | ⟨u, hu, rfl⟩
    · exact Or.inl (mem_subProdsLe N t ht d hd hle)
    · have huN : u ≤ N := by
        have humul : u ≤ c * u := by
          simpa only [one_mul] using Nat.mul_le_mul_right u (hl c List.mem_cons_self)
        exact humul.trans hle
      refine Or.inr ?_
      simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
      exact ⟨⟨u, mem_subProdsLe N t ht u hu huN, rfl⟩, hle⟩


/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/- Untrusted numerical hints; every accepted hint is checked as a proper divisor.
Bucket acceleration follows @ryansolves #43638. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def factorHint (k : ℕ) : ℕ :=
  (if k < 128 then (if k < 64 then (if k < 32 then (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 273769818025806777389 else 113989413897348089) else (if k < 3 then 221776666182983762962079683 else 2311267902471410597)) else (if k < 6 then (if k < 5 then 48492431711867 else 3523782936383) else (if k < 7 then 2143621527782869224548532778638565081 else 567537293586985579))) else (if k < 12 then (if k < 10 then (if k < 9 then 4353575317631969 else 460524779156299) else (if k < 11 then 10732274267 else 19858639823737)) else (if k < 14 then (if k < 13 then 213084443 else 60644450773065260495251) else (if k < 15 then 12213243139 else 5078702690227309)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 375159221723 else 723949466353616156797) else (if k < 19 then 4576784241606470774023 else 1619359239634200572651)) else (if k < 22 then (if k < 21 then 46183560777499153491144137229544147672639181 else 715279792909661837) else (if k < 23 then 324620021642476929311899021 else 14038773426448441816717))) else (if k < 28 then (if k < 26 then (if k < 25 then 13494366361008793 else 26912710591) else (if k < 27 then 20047550237 else 3549772781680301)) else (if k < 30 then (if k < 29 then 114703253255858264569 else 7136206634139869) else (if k < 31 then 158118326301991 else 1380181944615617))))) else (if k < 48 then (if k < 40 then (if k < 36 then (if k < 34 then (if k < 33 then 267862325194327127407 else 97021160410760271257) else (if k < 35 then 26516572511 else 187643052562969)) else (if k < 38 then (if k < 37 then 32378601144096380311697 else 2300484826394398423) else (if k < 39 then 187737095117 else 33504495054950669))) else (if k < 44 then (if k < 42 then (if k < 41 then 300733946227 else 286924648341326281) else (if k < 43 then 794909770191999627793799149 else 870102290114629)) else (if k < 46 then (if k < 45 then 1172425859 else 7122303852916989659) else (if k < 47 then 750168256287361493756674279 else 52831970741)))) else (if k < 56 then (if k < 52 then (if k < 50 then (if k < 49 then 2239159373857513003 else 218310665172705106469611) else (if k < 51 then 7073443 else 164846605523576224261)) else (if k < 54 then (if k < 53 then 60931 else 4853205071) else (if k < 55 then 143887085605241 else 44786992428687424487))) else (if k < 60 then (if k < 58 then (if k < 57 then 457909622963247169 else 3265874042232659) else (if k < 59 then 289946003948887 else 4993670081007339482293)) else (if k < 62 then (if k < 61 then 7775382347425147599001 else 379208535204402552207561835261) else (if k < 63 then 2078638133 else 17757999292319)))))) else (if k < 96 then (if k < 80 then (if k < 72 then (if k < 68 then (if k < 66 then (if k < 65 then 218693047957736697389 else 52233933441357867166153043) else (if k < 67 then 53042776127 else 1767781261185258871081)) else (if k < 70 then (if k < 69 then 1919165228803537 else 293436394210201099) else (if k < 71 then 326765179566098905026837928673 else 16185649909))) else (if k < 76 then (if k < 74 then (if k < 73 then 1157909818429963 else 1855893096024239423281) else (if k < 75 then 103868074323233 else 8018127451441362893)) else (if k < 78 then (if k < 77 then 3473058241 else 26606695159) else (if k < 79 then 103863864193508633383 else 965819723)))) else (if k < 88 then (if k < 84 then (if k < 82 then (if k < 81 then 150361656240653 else 587344405459191646981) else (if k < 83 then 271014014610200741 else 4635054715901635360111770084323088245716015039)) else (if k < 86 then (if k < 85 then 285894266187448206869834931021988547917 else 82272599585891) else (if k < 87 then 3008224883947353593 else 369283169097493332058131498523))) else (if k < 92 then (if k < 90 then (if k < 89 then 5524671825082511311067 else 4983175224281082293167444339) else (if k < 91 then 1615380420738865321619 else 1098456930864071207)) else (if k < 94 then (if k < 93 then 1439850761 else 401424039206539063) else (if k < 95 then 1249273388824273537180039121060237 else 44060154916022166643183759))))) else (if k < 112 then (if k < 104 then (if k < 100 then (if k < 98 then (if k < 97 then 28532913366217 else 13387070508617) else (if k < 99 then 13026485779757243181125803887161197 else 231299981225097499)) else (if k < 102 then (if k < 101 then 6757954783537867427437439 else 198714371713) else (if k < 103 then 4032272976017 else 7893610816717113499))) else (if k < 108 then (if k < 106 then (if k < 105 then 4776274843969324027517967067 else 1153357664490889) else (if k < 107 then 7047576610229563847958233 else 3964811754615628631)) else (if k < 110 then (if k < 109 then 236347350174894673 else 603353318857354021712331753853) else (if k < 111 then 188609574913573 else 4764902098849288721)))) else (if k < 120 then (if k < 116 then (if k < 114 then (if k < 113 then 4667450359 else 2556172637323891157) else (if k < 115 then 32173046737 else 1892742203)) else (if k < 118 then (if k < 117 then 886167701931941 else 1779430595602107877) else (if k < 119 then 1026578769025540133 else 135397352384437))) else (if k < 124 then (if k < 122 then (if k < 121 then 2262584460037839486263 else 293211371377124609123) else (if k < 123 then 14356568820940922237609233 else 79394921296496663)) else (if k < 126 then (if k < 125 then 84644491842229603141 else 46276604240469516518073382507) else (if k < 127 then 2791855635815865405687888365233999 else 12341573796339783281))))))) else (if k < 192 then (if k < 160 then (if k < 144 then (if k < 136 then (if k < 132 then (if k < 130 then (if k < 129 then 154334217479 else 7663286694947656142378822263440352803727) else (if k < 131 then 822859803623 else 3737974437125484080560607)) else (if k < 134 then (if k < 133 then 64685082114174609559043 else 90300533332589462171278921) else (if k < 135 then 13440970541141 else 39635639688636688227570611))) else (if k < 140 then (if k < 138 then (if k < 137 then 617299434037163773776328373019991 else 202465191782952241) else (if k < 139 then 235463080283886099359 else 112956455047189)) else (if k < 142 then (if k < 141 then 184407612526196261026299117409 else 1639704403204109) else (if k < 143 then 950641994819 else 10798865668981)))) else (if k < 152 then (if k < 148 then (if k < 146 then (if k < 145 then 868620206622599529153180767395039 else 1011179354779) else (if k < 147 then 10706864899482982948014869 else 572925068960189)) else (if k < 150 then (if k < 149 then 1300218129590141419894093 else 5181912174967) else (if k < 151 then 604747399901064871 else 273640673821337537))) else (if k < 156 then (if k < 154 then (if k < 153 then 965718541 else 5543911536890467203558833837) else (if k < 155 then 2840438369797929675759413 else 1435600035352849607698338935911)) else (if k < 158 then (if k < 157 then 9508931260372254921463328867 else 303822398832502926563) else (if k < 159 then 478207974671070677891 else 112411714754067968818510789))))) else (if k < 176 then (if k < 168 then (if k < 164 then (if k < 162 then (if k < 161 then 403474323446922818233 else 1024085616796957) else (if k < 163 then 2014930297523 else 4176678077)) else (if k < 166 then (if k < 165 then 109445430767027641 else 58226578847987) else (if k < 167 then 2897084470689363079411 else 1465552231))) else (if k < 172 then (if k < 170 then (if k < 169 then 247446025139863 else 18799841688342182897) else (if k < 171 then 4163691964519569383 else 482321082344952104744740627)) else (if k < 174 then (if k < 173 then 7615260059962812023 else 632424458868965983) else (if k < 175 then 26210237244763 else 6337489049128949323183)))) else (if k < 184 then (if k < 180 then (if k < 178 then (if k < 177 then 1885559940636229 else 1420938147623479233369930023) else (if k < 179 then 10227851127084767 else 61578160932431)) else (if k < 182 then (if k < 181 then 44527210899467584300918760423899 else 16861557930645192405345991) else (if k < 183 then 3601050109137615629 else 5287435471797543924495779))) else (if k < 188 then (if k < 186 then (if k < 185 then 568394864925220277098306321 else 78360965622982788463044305954833) else (if k < 187 then 5455676521712649633727469 else 5618859891554497807140711647)) else (if k < 190 then (if k < 189 then 12558563 else 23248546181098612723828028050563057853) else (if k < 191 then 228211402861 else 15541966034023)))))) else (if k < 224 then (if k < 208 then (if k < 200 then (if k < 196 then (if k < 194 then (if k < 193 then 88484428483538976307656393587026453 else 864231547157) else (if k < 195 then 408202327 else 6981001570631)) else (if k < 198 then (if k < 197 then 2234949821507693719 else 553684303325902951350623573995919) else (if k < 199 then 3805311497273 else 15260334215647068037633))) else (if k < 204 then (if k < 202 then (if k < 201 then 15837580023150103091995693 else 46913426848587069787) else (if k < 203 then 3041074103805051498041 else 8869933787)) else (if k < 206 then (if k < 205 then 19600601060500131699313 else 137883697526399) else (if k < 207 then 3184952350859782046673233 else 92328430488581169314861)))) else (if k < 216 then (if k < 212 then (if k < 210 then (if k < 209 then 159698492756423 else 18124383310063324151) else (if k < 211 then 363010232284271 else 889831223379527)) else (if k < 214 then (if k < 213 then 9786377577783169 else 8905156260909325663197875209) else (if k < 215 then 41577449848561 else 676453220483454089))) else (if k < 220 then (if k < 218 then (if k < 217 then 7090618661950109 else 743029441727478888012090687847864633179619) else (if k < 219 then 365072804653063793 else 15580302252557835991)) else (if k < 222 then (if k < 221 then 424660410692895773 else 20913095172263175345383909561) else (if k < 223 then 60774423853 else 27405772793201))))) else (if k < 240 then (if k < 232 then (if k < 228 then (if k < 226 then (if k < 225 then 421911457 else 20367207710093377848434291) else (if k < 227 then 229369375146970244141 else 23656992533842987)) else (if k < 230 then (if k < 229 then 24068652751 else 557904848062029671328311965626133) else (if k < 231 then 82383550514002701985879 else 2750807115032233813369))) else (if k < 236 then (if k < 234 then (if k < 233 then 597333378207328326421 else 1084751) else (if k < 235 then 14799913418695810807753 else 26139358109604750440085227)) else (if k < 238 then (if k < 237 then 8726266290643478023245227 else 34114832201281873327) else (if k < 239 then 125082704500073519668923251690321 else 119985726443)))) else (if k < 248 then (if k < 244 then (if k < 242 then (if k < 241 then 34725947442914849 else 14981) else (if k < 243 then 5788438513 else 16878404193987548231875921)) else (if k < 246 then (if k < 245 then 38687305943 else 1684349381) else (if k < 247 then 9493423317257 else 825735362904023))) else (if k < 252 then (if k < 250 then (if k < 249 then 71769132585293 else 636167206302032819788121) else (if k < 251 then 8668908173672478661639307 else 80923014164202353)) else (if k < 254 then (if k < 253 then 177330290738361872969 else 866224123380671) else (if k < 255 then 684827 else (if k < 256 then 1007350487 else 1)))))))))

def retryHint (v : ℕ) : ℕ :=
  (if v < 2231 then (if v < 319 then (if v < 187 then (if v == 143 then 13 else 1) else (if v < 253 then (if v == 187 then 11 else 1) else (if v == 253 then 11 else 1))) else (if v < 1219 then (if v < 703 then (if v == 319 then 11 else 1) else (if v == 703 then 19 else 1)) else (if v < 1261 then (if v == 1219 then 23 else 1) else (if v == 1261 then 13 else 1)))) else (if v < 5681 then (if v < 2431 then (if v == 2231 then 23 else 1) else (if v < 2941 then (if v == 2431 then 13 else 1) else (if v == 2941 then 17 else 1))) else (if v < 15067 then (if v < 12191 then (if v == 5681 then 13 else 1) else (if v == 12191 then 167 else 1)) else (if v < 727283 then (if v == 15067 then 13 else 1) else (if v == 727283 then 23 else 1)))))

def hintedDivisor (v : ℕ) : ℕ :=
  let g := Nat.gcd v (factorHint ((v / 2) % 257))
  if g == v then retryHint v else g

def hasFactor (F : List ℕ) (v : ℕ) : Bool :=
  (F.take 3).any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) ||
    (let d := hintedDivisor v
     decide (1 < d) && decide (d < v) && v % d == 0)

theorem hasFactor_sound {F : List ℕ} {v : ℕ} (h : hasFactor F v = true) :
    ∃ f : ℕ, 1 < f ∧ f < v ∧ f ∣ v := by
  unfold hasFactor at h
  rcases Bool.or_eq_true_iff.mp h with hsmall | hlarge
  · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsmall
    obtain ⟨f, _, ⟨hf1, hfv⟩, hmod⟩ := hsmall
    exact ⟨f, hf1, hfv, Nat.dvd_of_mod_eq_zero hmod⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hlarge
    exact ⟨hintedDivisor v, hlarge.1.1, hlarge.1.2, Nat.dvd_of_mod_eq_zero hlarge.2⟩

/-- A candidate `v` is harmless: above the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    hasFactor F v

/-- The window check: for `d` a product of distinct open members of `X` and `3 ^ j` allowed by the ledger, the
only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)` is harmless. -/
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProdsLe N (opens X)).all (fun d => (List.range 4).all (fun j =>
      (3 ^ j * succProd X) % 3 ^ 4 == 0 || decide (N < 3 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide (2 * 81 * X.prod ≤ 128 * succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (3 ^ 1 * succProd X) % 3 ^ 4 == 0 then 0
  else if (3 ^ 2 * succProd X) % 3 ^ 4 == 0 then 1
  else if (3 ^ 3 * succProd X) % 3 ^ 4 == 0 then 2
  else 3

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 100 + 1) * 128 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 100 * 81 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 128 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 81 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 3 ^ 4 ∣ ∏ p ∈ P, (p + 1)
  hm : 100 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
  | [], _, d, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProds
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      exact Or.inr ⟨d', mem_subProds t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProds t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X)
    (hopen : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  simp only [opens, List.mem_filter, List.all_eq_true, bne_iff_ne]
  exact ⟨hc, fun x hx => fun he => hopen x hx (Nat.dvd_of_mod_eq_zero he)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 4 ∣ 3 ^ a * s) : 3 ^ 4 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: the closure of the known set moves from `N` to `N'`.

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y F : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hchk : winOk X Y F N N' = true) : St P X Y N' := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hN2, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 4 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 4 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hdN : d ≤ N := by
    have hdw : d ≤ 3 ^ j * d := by
      simpa only [one_mul] using Nat.mul_le_mul_right d (show 1 ≤ 3 ^ j from Nat.one_le_pow _ _ (by norm_num))
    exact hdw.trans hwN
  have hmemBound : d ∈ subProdsLe N (opens X) := mem_subProdsLe N _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1.one_le) d hmem hdN
  have h1 := hall d hmemBound j (List.mem_range.mpr hjL)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · have h2 : 3 ^ 4 ∣ 3 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  · exact absurd (of_decide_eq_true h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ((h1 | h1) | h1) | h1
    · omega
    · exact hpX h1
    · exact hY p h1 hp
    · obtain ⟨f, hf1, hfp, hfd⟩ := hasFactor_sound h1
      rcases (Nat.dvd_prime hpp).mp hfd with h | h <;> omega

-- Section 3. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 81 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 128 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 81 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 81 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (128 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (128 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 128 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (128 / 81) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 128 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 81 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp [ne_of_gt this]
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp [h2.ne', hY.ne']
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 100 + 1) * 128 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 100 * 81 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 100) * (128 / 81) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 100) * (128 / 81) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 100 + 1) * 128 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 100 * 81 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp <;> ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 4 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3
    · exact pow_mul_dvd (by omega : 1 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega : 2 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega : 3 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega : 4 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm128 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 100 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (128 / 81) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 100) * (128 / 81) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (128 / 81) ≤ (1 + 1 / (2 : ℚ) ^ 100) * (128 / 81) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (128 / 81) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 100) * (128 / 81) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith


/- Proper-divisor witnesses, in frequency order. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def factors : List ℕ := [3, 5, 7]

/-- The least candidate not already certified harmless, capped by the window. -/
def advance (X Y : List ℕ) (N : ℕ) : ℕ :=
  let S := succProd X
  (subProdsLe N (opens X)).foldl (fun b d =>
    (List.range 4).foldl (fun b j =>
      if (3 ^ j * S) % 3 ^ 4 == 0 || decide (N < 3 ^ j * d) then b
      else
        let v := 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1
        if candOk X Y factors b v then b else v) b) (2 * N - 1)

/-! Cached state variant. The equality lemmas keep the established arithmetic soundness proof unchanged. Unchecked locally. -/

def cachedLedger (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 4 == 0 then 0
  else if (3 ^ 2 * S) % 3 ^ 4 == 0 then 1
  else if (3 ^ 3 * S) % 3 ^ 4 == 0 then 2 else 3

def cachedUpOk (S Pi : ℕ) : Bool :=
  decide (2 * 81 * Pi ≤ 128 * S)

def cachedLowOk (O : List ℕ) (S Pi N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 100 + 1) * 128 * S * (N + 1) ^ (O.length + cachedLedger S + 1) <
      2 * 2 ^ 100 * 81 * Pi * (N - 1) ^ (O.length + cachedLedger S) * (N - 3))

def cachedAdvance (O : List ℕ) (S : ℕ) (X Y : List ℕ) (N : ℕ) : ℕ :=
  (subProdsLe N O).foldl (fun b d =>
    (List.range 4).foldl (fun b j =>
      if (3 ^ j * S) % 3 ^ 4 == 0 || decide (N < 3 ^ j * d) then b
      else
        let v := 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1
        if candOk X Y factors b v then b else v) b) (2 * N - 1)

def cachedWinOk (O : List ℕ) (S : ℕ) (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProdsLe N O).all (fun d => (List.range 4).all (fun j =>
      (3 ^ j * S) % 3 ^ 4 == 0 || decide (N < 3 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))


theorem cachedUpOk_eq (X : List ℕ) : cachedUpOk (succProd X) X.prod = upOk X := rfl
theorem cachedLowOk_eq (X : List ℕ) (N : ℕ) :
    cachedLowOk (opens X) (succProd X) X.prod N = lowOk X N := rfl
theorem cachedAdvance_eq (X Y : List ℕ) (N : ℕ) :
    cachedAdvance (opens X) (succProd X) X Y N = advance X Y N := rfl
theorem cachedWinOk_eq (X Y F : List ℕ) (N N' : ℕ) :
    cachedWinOk (opens X) (succProd X) X Y F N N' = winOk X Y F N N' := rfl

def cachedChunkSearch (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, X, Y, N, O, S, Pi =>
      if (X, Y, N) ∈ holes then true
      else if cachedUpOk S Pi = true then true
      else if cachedLowOk O S Pi N = true then true
      else
        let N' := cachedAdvance O S X Y N
        if N < N' then cachedWinOk O S X Y factors N N' && cachedChunkSearch holes fuel X Y N' O S Pi
        else decide (N ∉ X) &&
          cachedChunkSearch holes fuel (N :: X) Y N (opens (N :: X)) ((N + 1) * S) (N * Pi) &&
          cachedChunkSearch holes fuel X (N :: Y) N O S Pi

theorem cached_chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ A B k, (A, B, k) ∈ holes → St P A B k → False) :
    ∀ (fuel : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ),
      O = opens X → S = succProd X → Pi = X.prod →
      cachedChunkSearch holes fuel X Y N O S Pi = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, h, _ => by simp [cachedChunkSearch] at h
  | fuel + 1, X, Y, N, O, S, Pi, hO, hS, hPi, h, hs => by
      subst O
      subst S
      subst Pi
      by_cases hhole : (X, Y, N) ∈ holes
      · exact hh X Y N hhole hs
      by_cases hu : upOk X = true
      · exact up_kill C hs hu
      by_cases hl : lowOk X N = true
      · exact low_kill C hs hl
      change (if (X, Y, N) ∈ holes then true
        else if upOk X = true then true
        else if lowOk X N = true then true
        else if N < advance X Y N then
          winOk X Y factors N (advance X Y N) &&
            cachedChunkSearch holes fuel X Y (advance X Y N) (opens X) (succProd X) X.prod
        else decide (N ∉ X) &&
          cachedChunkSearch holes fuel (N :: X) Y N (opens (N :: X))
            ((N + 1) * succProd X) (N * X.prod) &&
          cachedChunkSearch holes fuel X (N :: Y) N (opens X) (succProd X) X.prod) = true at h
      rw [if_neg hhole, if_neg hu, if_neg hl] at h
      by_cases hw : N < advance X Y N
      · rw [if_pos hw] at h
        simp only [Bool.and_eq_true] at h
        exact cached_chunk_sound C holes hh fuel X Y (advance X Y N) _ _ _ rfl rfl rfl
          h.2 (extend C hs h.1)
      · rw [if_neg hw] at h
        have hstep : (N ∉ X ∧
            cachedChunkSearch holes fuel (N :: X) Y N (opens (N :: X))
              ((N + 1) * succProd X) (N * X.prod) = true) ∧
            cachedChunkSearch holes fuel X (N :: Y) N (opens X) (succProd X) X.prod = true := by
          simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
        by_cases hy : N ∈ P
        · exact cached_chunk_sound C holes hh fuel (N :: X) Y N _ _ _ rfl rfl rfl
            hstep.1.2 (incl hs hy hstep.1.1)
        · exact cached_chunk_sound C holes hh fuel X (N :: Y) N _ _ _ rfl rfl rfl
            hstep.2 (excl hs hy)


def cachedSearch (holes : List (List ℕ × List ℕ × ℕ)) (fuel : ℕ) (X Y : List ℕ) (N : ℕ) : Bool :=
  cachedChunkSearch holes fuel X Y N (opens X) (succProd X) X.prod

theorem cached_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ A B k, (A, B, k) ∈ holes → St P A B k → False)
    (fuel : ℕ) (X Y : List ℕ) (N : ℕ) (h : cachedSearch holes fuel X Y N = true) :
    St P X Y N → False :=
  cached_chunk_sound C holes hh fuel X Y N _ _ _ rfl rfl rfl h


end Erdos1052ElevenFourComponentCertificate


/- Primitive and forced guards for the exact charge-four certificate.
The initial exclusion list is checked once per chunk. Every short skip
implies the canonical candidate guard, independently of trace ordering. -/
namespace Erdos1052ElevenFourFast
universe u
open Erdos1052ElevenFourComponentCertificate
  (Ctx St opens succProd subProdsLe candOk hasFactor factors cachedLedger
   cachedWinOk upOk lowOk up_kill low_kill extend incl excl)

def memL (q : ℕ) : List ℕ → Bool
  | [] => false
  | p :: ps => Nat.beq p q || memL q ps

theorem memL_true (q : ℕ) : ∀ ps, memL q ps = true ↔ q ∈ ps
  | [] => by simp [memL]
  | p :: ps => by
      simp only [memL, Bool.or_eq_true, Nat.beq_eq, List.mem_cons, memL_true q ps]
      exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩

def withNat {α : Sort u} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem withNat_eq {α : Sort u} (n : ℕ) (f : ℕ → α) : withNat n f = f n := by
  cases n <;> rfl

def base : List ℕ := [3,7,17,67,83,331,661]
def baseOk (Y : List ℕ) : Bool := base.all (fun q => memL q Y)

theorem baseOk_sound {Y : List ℕ} (h : baseOk Y = true) :
    ∀ q ∈ base, q ∈ Y := by
  intro q hq
  exact (memL_true q Y).mp (List.all_eq_true.mp h q hq)

def candidateOk (X Y F : List ℕ) (N N' q : ℕ) : Bool :=
  Nat.ble N' q ||
    (Nat.beq q N && (memL N X || memL N Y)) ||
    (Nat.ble N 661 && memL q base) || hasFactor F q

theorem candidate_old {X Y F : List ℕ} {N N' q : ℕ}
    (hb : ∀ q ∈ base, q ∈ Y) (h : candidateOk X Y F N N' q = true) :
    candOk X Y F N' q = true := by
  simp only [candidateOk, Bool.or_eq_true, Bool.and_eq_true,
    Nat.ble_eq, Nat.beq_eq, memL_true] at h
  simp only [candOk, Bool.or_eq_true, decide_eq_true_eq]
  rcases h with ((hhi | ⟨he, hm⟩) | ⟨_, hbase⟩) | hf
  · exact Or.inl (Or.inl (Or.inl hhi))
  · subst q
    rcases hm with hx | hy
    · exact Or.inl (Or.inl (Or.inr hx))
    · exact Or.inl (Or.inr hy)
  · exact Or.inl (Or.inr (hb q hbase))
  · exact Or.inr hf

def window (O : List ℕ) (S : ℕ) (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  Nat.blt N' (2 * N) &&
    (subProdsLe N O).all (fun d => (List.range 4).all (fun j =>
      Nat.beq ((3 ^ j * S) % 3 ^ 4) 0 || Nat.blt N (3 ^ j * d) ||
        withNat (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)
          (candidateOk X Y F N N')))

theorem window_old {O : List ℕ} {S : ℕ} {X Y F : List ℕ} {N N' : ℕ}
    (hb : ∀ q ∈ base, q ∈ Y) (h : window O S X Y F N N' = true) :
    cachedWinOk O S X Y F N N' = true := by
  simp only [window, withNat_eq, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  simp only [cachedWinOk, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨h.1, ?_⟩
  intro d hd j hj
  rcases h.2 d hd j hj with (hled | hwide) | hc
  · exact Or.inl (Or.inl hled)
  · exact Or.inl (Or.inr hwide)
  · exact Or.inr (candidate_old hb hc)

def advance (O : List ℕ) (S : ℕ) (X Y : List ℕ) (N : ℕ) : ℕ :=
  (subProdsLe N O).foldl (fun b d =>
    (List.range 4).foldl (fun b j =>
      if Nat.beq ((3 ^ j * S) % 3 ^ 4) 0 || Nat.blt N (3 ^ j * d) then b
      else withNat (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)
        (fun q => if candidateOk X Y factors N b q then b else q)) b) (2 * N - 1)

def upper (S Pi : ℕ) : Bool := Nat.ble (2 * 81 * Pi) (128 * S)
def lower (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 100 + 1) * 128 * S * (N + 1) ^ (O.length + cachedLedger S + 1))
      (2 * 2 ^ 100 * 81 * Pi * (N - 1) ^ (O.length + cachedLedger S) * (N - 3))

theorem upper_old (X : List ℕ) : upper (succProd X) X.prod = true ↔ upOk X = true := by
  simp only [upper, upOk, Nat.ble_eq, decide_eq_true_eq]

theorem lower_old (X : List ℕ) (N : ℕ) :
    lower (opens X) (succProd X) X.prod N = true ↔ lowOk X N = true := by
  change lower (opens X) (succProd X) X.prod N = true ↔
    Erdos1052ElevenFourComponentCertificate.cachedLowOk (opens X) (succProd X) X.prod N = true
  simp only [lower, Erdos1052ElevenFourComponentCertificate.cachedLowOk,
    Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq]

def chunk (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, X, Y, N, O, S, Pi =>
      if (X,Y,N) ∈ holes then true
      else if upper S Pi = true then true
      else if lower O S Pi N = true then true
      else withNat (advance O S X Y N) (fun N' =>
        if Nat.blt N N' then window O S X Y factors N N' && chunk holes fuel X Y N' O S Pi
        else (!memL N X) &&
          chunk holes fuel (N :: X) Y N (opens (N :: X)) ((N + 1) * S) (N * Pi) &&
          chunk holes fuel X (N :: Y) N O S Pi)

theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ A B k, (A,B,k) ∈ holes → St P A B k → False) :
    ∀ fuel X Y N O S Pi,
      O = opens X → S = succProd X → Pi = X.prod →
      (∀ q ∈ base, q ∈ Y) →
      chunk holes fuel X Y N O S Pi = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [chunk] at h
  | fuel + 1, X, Y, N, O, S, Pi, hO, hS, hPi, hb, h, hs => by
      subst O
      subst S
      subst Pi
      by_cases hhole : (X,Y,N) ∈ holes
      · exact hh X Y N hhole hs
      by_cases hu : upper (succProd X) X.prod = true
      · exact up_kill C hs ((upper_old X).mp hu)
      by_cases hl : lower (opens X) (succProd X) X.prod N = true
      · exact low_kill C hs ((lower_old X N).mp hl)
      rw [chunk, if_neg hhole, if_neg hu, if_neg hl, withNat_eq] at h
      by_cases hw : Nat.blt N (advance (opens X) (succProd X) X Y N) = true
      · rw [if_pos hw] at h
        simp only [Bool.and_eq_true] at h
        exact chunk_sound C holes hh fuel X Y _ _ _ _ rfl rfl rfl hb h.2
          (extend C hs (window_old hb h.1))
      · rw [if_neg hw] at h
        have hnot : N ∉ X := by
          intro hn
          have hhN : memL N X = true := (memL_true N X).mpr hn
          simp only [Bool.and_eq_true, hhN, Bool.not_true, Bool.false_eq_true,
            false_and] at h
        have hsteps : chunk holes fuel (N :: X) Y N (opens (N :: X))
              ((N + 1) * succProd X) (N * X.prod) = true ∧
            chunk holes fuel X (N :: Y) N (opens X) (succProd X) X.prod = true := by
          simp only [Bool.and_eq_true] at h
          exact ⟨h.1.2,h.2⟩
        by_cases hy : N ∈ P
        · exact chunk_sound C holes hh fuel (N :: X) Y N _ _ _ rfl rfl rfl hb
            hsteps.1 (incl hs hy hnot)
        · exact chunk_sound C holes hh fuel X (N :: Y) N _ _ _ rfl rfl rfl
            (fun q hq => List.mem_cons_of_mem N (hb q hq)) hsteps.2 (excl hs hy)

def search (holes : List (List ℕ × List ℕ × ℕ)) (fuel : ℕ)
    (X Y : List ℕ) (N : ℕ) : Bool :=
  baseOk Y && chunk holes fuel X Y N (opens X) (succProd X) X.prod

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ A B k, (A,B,k) ∈ holes → St P A B k → False)
    (fuel : ℕ) (X Y : List ℕ) (N : ℕ) (h : search holes fuel X Y N = true) :
    St P X Y N → False := by
  simp only [search, Bool.and_eq_true] at h
  exact chunk_sound C holes hh fuel X Y N _ _ _ rfl rfl rfl (baseOk_sound h.1) h.2

end Erdos1052ElevenFourFast

#print axioms Erdos1052ElevenFourComponentCertificate.cached_sound
#print axioms Erdos1052ElevenFourFast.memL_true
#print axioms Erdos1052ElevenFourFast.withNat_eq
#print axioms Erdos1052ElevenFourFast.baseOk_sound
#print axioms Erdos1052ElevenFourFast.candidate_old
#print axioms Erdos1052ElevenFourFast.window_old
#print axioms Erdos1052ElevenFourFast.upper_old
#print axioms Erdos1052ElevenFourFast.lower_old
#print axioms Erdos1052ElevenFourFast.chunk_sound
#print axioms Erdos1052ElevenFourFast.sound

namespace ElevenFourFastV55Profiles
open Erdos1052ElevenFourComponentCertificate (Ctx St)
def x101 : List ℕ := [1048573,524287,499711,131071,191,61,31,5]
def y101 : List ℕ := [1310719,786431,488959,374783,349529,245759,234239,117119,81919,78079,36671,31231,30559,20479,15359,14639,8191,7639,6143,5119,4583,3659,2927,1951,1279,487,479,383,239,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
def x102 : List ℕ := [524287,499711,131071,191,61,31,5]
def y102 : List ℕ := [786431,488959,374783,349529,245759,234239,117119,81919,78079,36671,31231,30559,20479,15359,14639,8191,7639,6143,5119,4583,3659,2927,1951,1279,487,479,383,239,179,127,89,79,71,59,47,29,23,19,11,3,7,17,67,83,331,661]
def holes : List (List ℕ × List ℕ × ℕ) := [(x101,y101,1955839)]

set_option profiler true in
theorem old_checked : Erdos1052ElevenFourComponentCertificate.cachedSearch holes 192 x102 y102 1048573 = true := by decide +kernel
#print axioms ElevenFourFastV55Profiles.old_checked
theorem old_kills {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hh : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False) :
    St P x102 y102 1048573 → False :=
  Erdos1052ElevenFourComponentCertificate.cached_sound C holes hh 192 x102 y102 1048573 old_checked
#print axioms ElevenFourFastV55Profiles.old_kills

set_option profiler true in
theorem fast_checked : Erdos1052ElevenFourFast.search holes 192 x102 y102 1048573 = true := by decide +kernel
#print axioms ElevenFourFastV55Profiles.fast_checked
theorem fast_kills {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hh : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False) :
    St P x102 y102 1048573 → False :=
  Erdos1052ElevenFourFast.sound C holes hh 192 x102 y102 1048573 fast_checked
#print axioms ElevenFourFastV55Profiles.fast_kills
end ElevenFourFastV55Profiles
