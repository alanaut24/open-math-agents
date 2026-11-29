import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @alanaut24
/-!
Complete odd-exponent case for the sole repeated odd prime power3^5.
Cancel the forced chain31,61 and the seed's factor3, leaving the virtual3^4
ledger and residual ratio243/128. A proof-guided forest certificate excludes
every exponent at least128. Its51,041 states use checked source windows,
distinct-source capacity, mixed charged-root weights and a finite Mersenne tail.

Credit: @aroth01 PR38177 identified the complete odd-case finite search and
split it into four targets because of certificate size. The path and tail
bounds derive from @adammcarter; the spent-ledger checker adapts @gregplumbly
PR41247 and @aroth01. The current exact integer/rational search was separately
replayed. Lossless bounded syntax decoding merely supplies untrusted guidance;
every decoded proper divisor, interval, and rational gap is checked in Lean.
The packed chunks and all state boundaries were independently reconstructed.
-/

namespace Erdos1052Sole3FiveOddCertificate

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
   B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def witnessProduct : ℕ := 833450702861953100739507138825147189945977520027029883932601316955484487622935519777002198987294400159355637082599129309768323023359208331191022971315287575026611249584784748612203820184159224881411482828504535769218565426923871219612323416626640299936238308357971712406893198559533100534453809036597279609649811586362950405873160702776005283719476414706879579933569308062764952855682972631975070083807021245693378048493884700345362123084533135468183001278048360548317078927795339772962068922833779183735513373145430926028113702996844622194189355731020742924554232704488647063913937194639239904481892505271956283651615841620633529747072189830636578254153806535819009783986316895498627125163081158986872332060195142572452888410737351704638932689727882902409797890388804377961129114320771498519243607946627616978144059694712278378709914997923536587260342973301891530726718099151651594743785893906652420847513925545419379333860066717353341627446479904771875873277508946681015995511267240984209403870496971906848299185534930524187000904377307746006187848686251343996431051497693633370443055055724787173198947177798256307919332802276123260889390747686230642750595640024918695888374012458365109045747041518580080721627753646383508356873491048843135030714457857836810936280747506081797371373654124808523052771272767083711623194815614430798425820393260027273878914456067352300142757608812026206215710837737360785260764675826318173450828100494125754695538688939175525271057286377529465609858583826308774316381009766631738484045743270998481310089111997044513808734744680438282335431905718159595065523814990541491882178277609197067176449260544023741332718042681603784047929191833172076621563487885354871358323048786757542928836512410283418328984267652254270088588527051891301070162604388693055908228468298328664312641105048435508031248152008208153218159249394321562960896953089657222766604930939053531012389621143238383064494023215322106804254976355476453020463109661458622909243615280318125046841271017477238973099792537696811017077784070760985585754939287764699948901627230193765115174207030592195084391270398735034811585865964536015596072972801132858601790772260444546294886670318415138863265797947921324011734996418381342168580146691558947901163942997881073506120704766566820781432504002518387658566732235855676880642461245710307939338312864039071550885427364151908567185863961664748750565930099971658097243160451535107302787330720332537750154140008481155045476726840012029270780459286053710944271159471522818550444982016428189573197353329904495721673934473410663715212523344979889594292936343323822568308696083521152262263318309242372526956088692207999790998143203973124660931243987554411817686124193159488235492770887808621343689164810011776059072016484282484388257751797286865094525096128287310591128243972999718518641429601782807304634448926395756434333241391138607417868681175649162091446742974557246127773060851845523496062433282146191217463858930326663171537425507995673830919123718187592729547482679934601986230062714933484609641335627330198096526126952103531241487631456247814698553356438636593829329145560599360438725812005333355261230994046128774685357588555949119011826527591271149750445093607013668288800731313585269675391758724107107625005007238002141819281495829998170015

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def hasFactor (F : List ℕ) (v : ℕ) : Bool :=
  (F.take 8).any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) ||
    (let g := Nat.gcd v witnessProduct
     if g = 1 then false
     else if 1 < g ∧ g < v then true
     else F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem any_factor_sound {F : List ℕ} {v : ℕ}
    (h : F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) = true) :
    ∃ f : ℕ, 1 < f ∧ f < v ∧ f ∣ v := by
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨f, _, ⟨hf1, hfv⟩, hmod⟩ := h
  exact ⟨f, hf1, hfv, Nat.dvd_of_mod_eq_zero hmod⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem hasFactor_sound {F : List ℕ} {v : ℕ} (h : hasFactor F v = true) :
    ∃ f : ℕ, 1 < f ∧ f < v ∧ f ∣ v := by
  unfold hasFactor at h
  rcases Bool.or_eq_true_iff.mp h with hsmall | hlarge
  · exact any_factor_sound hsmall
  · dsimp only at hlarge
    by_cases h1 : Nat.gcd v witnessProduct = 1
    · simp only [if_pos h1, Bool.false_eq_true] at hlarge
    by_cases hg : 1 < Nat.gcd v witnessProduct ∧ Nat.gcd v witnessProduct < v
    · exact ⟨Nat.gcd v witnessProduct, hg.1, hg.2, Nat.gcd_dvd_left v witnessProduct⟩
    have hF : F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) = true := by
      simpa only [if_neg h1, if_neg hg] using hlarge
    exact any_factor_sound hF

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    hasFactor F v

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProds (opens X)).all (fun d => (List.range 5).all (fun j =>
      (3 ^ j * succProd X) % 3 ^ 5 == 0 || decide (N < 3 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def upOk (X : List ℕ) : Bool := decide (2 * 243 * X.prod ≤ 256 * succProd X)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def ledgerLeft (X : List ℕ) : ℕ :=
  if (3 ^ 1 * succProd X) % 3 ^ 5 == 0 then 0
  else if (3 ^ 2 * succProd X) % 3 ^ 5 == 0 then 1
  else if (3 ^ 3 * succProd X) % 3 ^ 5 == 0 then 2
  else if (3 ^ 4 * succProd X) % 3 ^ 5 == 0 then 3 else 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 128 + 1) * 256 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 128 * 243 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 256 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)
  hm : 128 ≤ m

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X)
    (hopen : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  simp only [opens, List.mem_filter, List.all_eq_true, bne_iff_ne]
  exact ⟨hc, fun x hx => fun he => hopen x hx (Nat.dvd_of_mod_eq_zero he)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 5 ∣ 3 ^ a * s) : 3 ^ 5 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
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
  have hjL : j < 5 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 5 ≤ j)).trans hjdvd).trans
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
  have h1 := hall d hmem j (List.mem_range.mpr hjL)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · have h2 : 3 ^ 5 ∣ 3 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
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
  have key : 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 256 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 243 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (256 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (256 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 256 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (256 / 243) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 256 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, (p : ℚ) := by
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 128 + 1) * 256 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 128 * 243 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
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
  have e : (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 128 + 1) * 256 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 128 * 243 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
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
  have hledB : ¬ 3 ^ 5 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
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
    split_ifs at hlt with h1 h2 h3 h4
    · exact pow_mul_dvd (by omega : 1 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega : 2 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega : 3 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega : 4 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega : 5 ≤ _) (Dvd.intro _ rfl)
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
  have hm128 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (256 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (256 / 243) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (256 / 243) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

end Erdos1052Sole3FiveOddCertificate

namespace Erdos1052SourceWindow
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem other_factor_below_of_ne {N L c q r : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hrc : r ≠ c)
    (hr : r.Prime) (hr2 : r ≠ 2) (hodd : 2 ∣ q + 1)
    (hcd : c ∣ q + 1) (hrd : r ∣ q + 1)
    (hroom : L < 2 * c * N) (hqL : q < L) : r < N := by
  by_contra hrN
  have hcr : Nat.Coprime c r := (Nat.coprime_primes hc hr).mpr (Ne.symm hrc)
  have h2c : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  have h2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2)
  have hprod : 2 * (c * r) ∣ q + 1 :=
    (h2c.mul_right h2r).mul_dvd_of_dvd_of_dvd hodd
      (hcr.mul_dvd_of_dvd_of_dvd hcd hrd)
  have hle := Nat.le_of_dvd (show 0 < q + 1 by omega) hprod
  have hlarge : 2 * c * N ≤ q + 1 := calc
    2 * c * N ≤ 2 * c * r := Nat.mul_le_mul_left _ (by omega : N ≤ r)
    _ = 2 * (c * r) := by ring
    _ ≤ q + 1 := hle
  omega

end Erdos1052SourceWindow

namespace Erdos1052FullSourceWindow
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd subProds mem_subProds dvd_of_primes mem_opens prod_mul_dvd)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def rejected (X Y F : List ℕ) (N L p : ℕ) : Bool :=
  decide (p < N) || decide (L ≤ p) || decide (p ∈ X) || decide (p ∈ Y) ||
    F.any (fun f => decide (1 < f) && decide (f < p) && p % f == 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem rejected_false {P : Finset ℕ} {X Y F : List ℕ} {N L p : ℕ}
    (hP : ∀ q ∈ P, q.Prime) (h : St P X Y N) (hp : p ∈ P)
    (hpX : p ∉ X) (hpL : p < L) : rejected X Y F N L p ≠ true := by
  intro hc
  have hpN : N ≤ p := by
    by_contra hh
    exact hpX (h.2.2.2 p hp (by omega))
  simp only [rejected, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with (((hlo | hhi) | hx) | hy) | hf
  · omega
  · omega
  · exact hpX hx
  · exact h.2.2.1 p hy hp
  · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    obtain ⟨f, _, ⟨hf1, hfp⟩, hfd⟩ := hf
    rcases (Nat.dvd_prime (hP p hp)).mp (Nat.dvd_of_mod_eq_zero hfd) with hh | hh <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem factorization {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N p : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X)
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ X) :
    ∃ i j d, 0 < i ∧ j < 5 ∧ d ∈ subProds (opens X) ∧
      p + 1 = 2 ^ i * (3 ^ j * d) ∧ ¬ 3 ^ 5 ∣ 3 ^ j * succProd X ∧
      ¬ 2 ∣ d ∧ ¬ 3 ∣ d := by
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := by
    intro c hc hcd
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    refine mem_opens (hknown c hc hc2 hcz hcp) fun x hx hcx => ?_
    have hpx := C.s3 c hc hc2 hcz p hp x (h.1 x hx) hcp hcx
    exact hpX (hpx.symm ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (h.1 c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 5 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 5 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 0 < i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hled : ¬ 3 ^ 5 ∣ 3 ^ j * succProd X := by
    intro hh
    have hmul := prod_mul_dvd h.1 h.2.1 (T := {p})
      (Finset.singleton_subset_iff.mpr hp)
      (by intro q hq; have hqp := Finset.mem_singleton.mp hq; subst q; exact hpX)
    rw [Finset.prod_singleton] at hmul
    exact C.led (hh.trans ((Nat.mul_dvd_mul_right hjdvd _).trans hmul))
  refine ⟨i, j, d, hi1, hjL, hmem, ?_, hled, ?_, hd⟩
  · rw [hiu, hjd]
  · intro h2
    exact hu (by rw [hjd]; exact h2.mul_left _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def openWindowOk (X Y F : List ℕ) (N L : ℕ) : Bool :=
  (subProds (opens X)).all (fun d => (List.range 5).all (fun j =>
    (List.range (Nat.log2 L + 1)).all (fun i =>
      decide (i = 0) || decide (d = 1) ||
        ((3 ^ j * succProd X) % 3 ^ 5 == 0) ||
        rejected X Y F N L (2 ^ i * (3 ^ j * d) - 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def threeWindowOk (X Y F : List ℕ) (N L : ℕ) : Bool :=
  (List.range 5).all (fun j => (List.range (Nat.log2 L + 1)).all (fun i =>
    decide (i = 0) || decide (j = 0) ||
      ((3 ^ j * succProd X) % 3 ^ 5 == 0) ||
      rejected X Y F N L (2 ^ i * 3 ^ j - 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem exponent_in_window {i w p L : ℕ} (hpL : p < L)
    (hval : p + 1 = 2 ^ i * w) : i < Nat.log2 L + 1 := by
  have hw : 0 < w := by
    by_contra hh
    have : w = 0 := by omega
    simp only [this, mul_zero] at hval
    omega
  have hpow : 2 ^ i ≤ L := by
    have hle : 2 ^ i ≤ 2 ^ i * w := by
      simpa using Nat.mul_le_mul_left (2 ^ i) (show 1 ≤ w by omega)
    omega
  have := (Nat.le_log2 (by omega : L ≠ 0)).mpr hpow
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem source_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p c : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hcO : c ∈ opens X) (hc3 : c ≠ 3)
    (hcd : c ∣ p + 1) (hroom : L < 2 * c * N)
    (hcheck : openWindowOk X Y F N L = true) : L ≤ p := by
  by_contra hpL
  have hpL' : p < L := by omega
  have hcX : c ∈ X := (List.mem_filter.mp hcO).1
  have hc := (C.hP c (h.1 c hcX)).1
  have hc2 := (C.hP c (h.1 c hcX)).2
  have htwo : 2 ∣ p + 1 := by
    rcases (C.hP p hp).1.eq_two_or_odd with h2 | hodd
    · exact absurd h2 (C.hP p hp).2
    · exact ⟨(p + 1) / 2, by omega⟩
  have hknown : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p + 1 → r ∈ X := by
    intro r hr hr2 hr3 hrp
    by_cases hrc : r = c
    · simpa [hrc] using hcX
    · have hrN := Erdos1052SourceWindow.other_factor_below_of_ne hc hc2 hrc
        hr hr2 htwo hcd hrp hroom hpL'
      exact h.2.2.2 r (C.s1 r hr hr2 hr3 p hp hrp) hrN
  obtain ⟨i, j, d, hi, hj, hd, hval, hled, -, -⟩ := factorization C h hp hpX hknown
  have hcdiv : c ∣ d := by
    have hh : c ∣ 2 ^ i * (3 ^ j * d) := hval ▸ hcd
    rcases hc.dvd_mul.mp hh with h2 | h3d
    · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2))).elim
    · rcases hc.dvd_mul.mp h3d with h3 | hdd
      · exact (hc3 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h3))).elim
      · exact hdd
  have hd1 : d ≠ 1 := by
    intro he
    rw [he] at hcdiv
    exact hc.ne_one (Nat.dvd_one.mp hcdiv)
  have hiRange := exponent_in_window hpL' hval
  simp only [openWindowOk, List.all_eq_true] at hcheck
  have hchk := hcheck d hd j (List.mem_range.mpr hj) i (List.mem_range.mpr hiRange)
  have hv : 2 ^ i * (3 ^ j * d) - 1 = p := by omega
  rw [hv] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ((h0 | h1) | hbudget) | hrejected
  · omega
  · exact hd1 h1
  · exact hled (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hbudget))
  · exact rejected_false (fun q hq => (C.hP q hq).1) h hp hpX hpL' hrejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem three_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hp3 : 3 ∣ p + 1)
    (hpure : ∀ r, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 3)
    (hcheck : threeWindowOk X Y F N L = true) : L ≤ p := by
  by_contra hpL
  have hpL' : p < L := by omega
  have hknown : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p + 1 → r ∈ X :=
    fun r hr hr2 hr3 hrp => (hr3 (hpure r hr hr2 hrp)).elim
  obtain ⟨i, j, d, hi, hj, hdmem, hval, hled, hd2, hd3⟩ := factorization C h hp hpX hknown
  have hd1 : d = 1 := by
    by_contra hh
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hh
    have hrp : r ∣ p + 1 := hrd.trans ⟨2 ^ i * 3 ^ j, by rw [hval]; ring⟩
    have hr2 : r ≠ 2 := fun he => hd2 (he ▸ hrd)
    exact hd3 ((hpure r hr hr2 hrp) ▸ hrd)
  subst d
  simp only [mul_one] at hval
  have hj0 : j ≠ 0 := by
    intro he
    rw [he, pow_zero, mul_one] at hval
    have h3pow : 3 ∣ 2 ^ i := hval ▸ hp3
    exact (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h3pow)
  have hiRange := exponent_in_window hpL' hval
  simp only [threeWindowOk, List.all_eq_true] at hcheck
  have hchk := hcheck j (List.mem_range.mpr hj) i (List.mem_range.mpr hiRange)
  have hv : 2 ^ i * 3 ^ j - 1 = p := by omega
  rw [hv] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ((h0 | h1) | hbudget) | hrejected
  · omega
  · exact hj0 h1
  · exact hled (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hbudget))
  · exact rejected_false (fun q hq => (C.hP q hq).1) h hp hpX hpL' hrejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def attachedWindowOk (X Y F : List ℕ) (N L c : ℕ) : Bool :=
  (subProds (opens X)).all (fun d => (List.range 5).all (fun j =>
    (List.range (Nat.log2 L + 1)).all (fun i =>
      decide (i = 0) || decide (d = 1) ||
        ((3 ^ j * succProd X) % 3 ^ 5 == 0) ||
        decide (¬ c ∣ 2 ^ i * (3 ^ j * d)) ||
        rejected X Y F N L (2 ^ i * (3 ^ j * d) - 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem attached_source_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p c : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hcO : c ∈ opens X) (hc3 : c ≠ 3)
    (hcd : c ∣ p + 1) (hroom : L < 2 * c * N)
    (hcheck : attachedWindowOk X Y F N L c = true) : L ≤ p := by
  by_contra hpL
  have hpL' : p < L := by omega
  have hcX : c ∈ X := (List.mem_filter.mp hcO).1
  have hc := (C.hP c (h.1 c hcX)).1
  have hc2 := (C.hP c (h.1 c hcX)).2
  have htwo : 2 ∣ p + 1 := by
    rcases (C.hP p hp).1.eq_two_or_odd with h2 | hodd
    · exact absurd h2 (C.hP p hp).2
    · exact ⟨(p + 1) / 2, by omega⟩
  have hknown : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p + 1 → r ∈ X := by
    intro r hr hr2 hr3 hrp
    by_cases hrc : r = c
    · simpa [hrc] using hcX
    · have hrN := Erdos1052SourceWindow.other_factor_below_of_ne hc hc2 hrc
        hr hr2 htwo hcd hrp hroom hpL'
      exact h.2.2.2 r (C.s1 r hr hr2 hr3 p hp hrp) hrN
  obtain ⟨i, j, d, hi, hj, hd, hval, hled, -, -⟩ := factorization C h hp hpX hknown
  have hcdiv : c ∣ d := by
    have hh : c ∣ 2 ^ i * (3 ^ j * d) := hval ▸ hcd
    rcases hc.dvd_mul.mp hh with h2 | h3d
    · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2))).elim
    · rcases hc.dvd_mul.mp h3d with h3 | hdd
      · exact (hc3 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h3))).elim
      · exact hdd
  have hd1 : d ≠ 1 := by
    intro he
    rw [he] at hcdiv
    exact hc.ne_one (Nat.dvd_one.mp hcdiv)
  have hiRange := exponent_in_window hpL' hval
  simp only [attachedWindowOk, List.all_eq_true] at hcheck
  have hchk := hcheck d hd j (List.mem_range.mpr hj) i (List.mem_range.mpr hiRange)
  have hv : 2 ^ i * (3 ^ j * d) - 1 = p := by omega
  have hcdval : c ∣ 2 ^ i * (3 ^ j * d) := hval ▸ hcd
  rw [hv] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with (((h0 | h1) | hbudget) | hnotdiv) | hrejected
  · omega
  · exact hd1 h1
  · exact hled (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hbudget))
  · exact hnotdiv hcdval
  · exact rejected_false (fun q hq => (C.hP q hq).1) h hp hpX hpL' hrejected

end Erdos1052FullSourceWindow

namespace Erdos1052KnownMersenneFloor

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem composite_of_factor {q f : ℕ}
    (hf : 1 < f) (hfq : f < q) (hd : f ∣ q) : ¬ q.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem exponent_alternatives (k : ℕ) (hp : (2 ^ k - 1).Prime) :
    k ∈ ([2,3,5,7,13,17,19,31,61] : List ℕ) ∨ 89 ≤ k := by
  by_cases h89 : 89 ≤ k
  · exact Or.inr h89
  have hk : k ≤ 88 := by omega
  interval_cases k
  · norm_num at hp
  · norm_num at hp
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact Or.inl (by decide)
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact Or.inl (by decide)
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 23) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact Or.inl (by decide)
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact Or.inl (by decide)
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact Or.inl (by decide)
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 47) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 31) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 233) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact Or.inl (by decide)
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 31) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 223) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 13367) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 431) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 2351) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 127) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 6361) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 31) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 179951) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact Or.inl (by decide)
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 31) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 193707721) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 228479) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 439) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 127) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 2687) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 167) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 31) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (composite_of_factor (f := 3) (by decide) (by decide) (by decide) hp).elim

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def knownFloor (N : ℕ) : ℕ :=
  if N ≤ 7 then 7
  else if N ≤ 31 then 31
  else if N ≤ 127 then 127
  else if N ≤ 8191 then 8191
  else if N ≤ 131071 then 131071
  else if N ≤ 524287 then 524287
  else if N ≤ 2147483647 then 2147483647
  else if N ≤ 2305843009213693951 then 2305843009213693951
  else 618970019642690137449562111

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem floor_le_max (N : ℕ) : knownFloor N ≤ 618970019642690137449562111 := by
  unfold knownFloor
  split_ifs <;> norm_num

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem floor_ge_four (N : ℕ) : 4 ≤ knownFloor N := by
  unfold knownFloor
  split_ifs <;> norm_num

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem floor_le_supported (N q : ℕ)
    (hq : q ∈ ([7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951, 618970019642690137449562111] : List ℕ)) (hNq : N ≤ q) : knownFloor N ≤ q := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold knownFloor; split_ifs <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mersenne_floor {N q : ℕ} (hq : q.Prime)
    (hN5 : 5 ≤ N) (hNq : N ≤ q) (hpow : ∃ k, q + 1 = 2 ^ k) :
    knownFloor N ≤ q := by
  obtain ⟨k, hk⟩ := hpow
  have hqeq : q = 2 ^ k - 1 := by omega
  obtain hsmall | hlarge := exponent_alternatives k (hqeq ▸ hq)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hsmall
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num at hk
      omega
    · have hqv : q = 7 := by norm_num at hk; omega
      exact floor_le_supported N q (by rw [hqv]; decide) hNq
    · have hqv : q = 31 := by norm_num at hk; omega
      exact floor_le_supported N q (by rw [hqv]; decide) hNq
    · have hqv : q = 127 := by norm_num at hk; omega
      exact floor_le_supported N q (by rw [hqv]; decide) hNq
    · have hqv : q = 8191 := by norm_num at hk; omega
      exact floor_le_supported N q (by rw [hqv]; decide) hNq
    · have hqv : q = 131071 := by norm_num at hk; omega
      exact floor_le_supported N q (by rw [hqv]; decide) hNq
    · have hqv : q = 524287 := by norm_num at hk; omega
      exact floor_le_supported N q (by rw [hqv]; decide) hNq
    · have hqv : q = 2147483647 := by norm_num at hk; omega
      exact floor_le_supported N q (by rw [hqv]; decide) hNq
    · have hqv : q = 2305843009213693951 := by norm_num at hk; omega
      exact floor_le_supported N q (by rw [hqv]; decide) hNq
  · have hle : (2 : ℕ) ^ 89 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hlarge
    have hmaxq : 618970019642690137449562111 ≤ q := by norm_num at hle; omega
    exact (floor_le_max N).trans hmaxq

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def supportedPrimes : List ℕ :=
  [7,31,127,8191,131071,524287,2147483647,2305843009213693951]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def floorAvoidOk (X Y : List ℕ) (N M : ℕ) : Bool :=
  decide (M ≤ 618970019642690137449562111) &&
    supportedPrimes.all (fun q =>
      decide (q < N) || decide (M ≤ q) || decide (q ∈ X) || decide (q ∈ Y))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mersenne_alternatives {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hpow : ∃ k, q + 1 = 2 ^ k) :
    q ∈ supportedPrimes ∨ 618970019642690137449562111 ≤ q := by
  obtain ⟨k, hk⟩ := hpow
  have he : q = 2 ^ k - 1 := by omega
  obtain hsmall | hlarge := exponent_alternatives k (he ▸ hq)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hsmall
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num at hk
      omega
    · have hqv : q = 7 := by norm_num at hk; omega
      exact Or.inl (by rw [hqv]; decide)
    · have hqv : q = 31 := by norm_num at hk; omega
      exact Or.inl (by rw [hqv]; decide)
    · have hqv : q = 127 := by norm_num at hk; omega
      exact Or.inl (by rw [hqv]; decide)
    · have hqv : q = 8191 := by norm_num at hk; omega
      exact Or.inl (by rw [hqv]; decide)
    · have hqv : q = 131071 := by norm_num at hk; omega
      exact Or.inl (by rw [hqv]; decide)
    · have hqv : q = 524287 := by norm_num at hk; omega
      exact Or.inl (by rw [hqv]; decide)
    · have hqv : q = 2147483647 := by norm_num at hk; omega
      exact Or.inl (by rw [hqv]; decide)
    · have hqv : q = 2305843009213693951 := by norm_num at hk; omega
      exact Or.inl (by rw [hqv]; decide)
  · have hle : (2 : ℕ) ^ 89 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hlarge
    right
    norm_num at hle
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mersenne_floor_avoid {X Y : List ℕ} {N M q : ℕ}
    (hq : q.Prime) (hN5 : 5 ≤ N) (hNq : N ≤ q)
    (hqX : q ∉ X) (hqY : q ∉ Y) (hpow : ∃ k, q + 1 = 2 ^ k)
    (hcheck : floorAvoidOk X Y N M = true) : M ≤ q := by
  simp only [floorAvoidOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck
  obtain ⟨hMmax, hall⟩ := hcheck
  obtain hsmall | hlarge := mersenne_alternatives hq (by omega) hpow
  · have hh := hall q hsmall
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
    rcases hh with ((hlo | hhi) | hx) | hy
    · omega
    · exact hhi
    · exact (hqX hx).elim
    · exact (hqY hy).elim
  · exact hMmax.trans hlarge

end Erdos1052KnownMersenneFloor

namespace Erdos1052SupportedMersenneProduct
open scoped BigOperators
open Erdos1052KnownMersenneFloor (supportedPrimes mersenne_alternatives)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (tail_bound)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def cutoff : ℕ := 618970019642690137449562111
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def weight (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def survivors (X Y : List ℕ) (N : ℕ) : Finset ℕ :=
  supportedPrimes.toFinset.filter (fun q => N ≤ q ∧ q ∉ X ∧ q ∉ Y)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem supported_ge (q : ℕ) (hq : q ∈ supportedPrimes) : 7 ≤ q := by
  simp only [supportedPrimes, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem survivor_ge {X Y : List ℕ} {N q : ℕ} (hq : q ∈ survivors X Y N) : 7 ≤ q :=
  supported_ge q (List.mem_toFinset.mp (Finset.mem_filter.mp hq).1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem one_le_weight {q : ℕ} (hq : 2 ≤ q) : (1 : ℚ) ≤ weight q := by
  have hqQ : (2 : ℚ) ≤ q := by exact_mod_cast hq
  unfold weight
  rw [le_div_iff₀ (by linarith)]
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem supported_product_bound (β : ℕ → ℚ) (R : Finset ℕ)
    (X Y : List ℕ) (N : ℕ) (hN : 5 ≤ N)
    (hprime : ∀ q ∈ R, q.Prime)
    (hpow : ∀ q ∈ R, ∃ k, q + 1 = 2 ^ k)
    (hRN : ∀ q ∈ R, N ≤ q)
    (hRX : ∀ q ∈ R, q ∉ X) (hRY : ∀ q ∈ R, q ∉ Y)
    (hβ : ∀ q ∈ R, 0 ≤ β q ∧ β q ≤ weight q) :
    ∏ q ∈ R, β q ≤ (∏ q ∈ survivors X Y N, weight q) *
      (((cutoff : ℚ) + 1) / ((cutoff : ℚ) - 3)) := by
  classical
  have hsmall : ∏ q ∈ R.filter (fun q => q < cutoff), β q ≤
      ∏ q ∈ survivors X Y N, weight q := by
    have hsub : R.filter (fun q => q < cutoff) ⊆ survivors X Y N := by
      intro q hq
      obtain ⟨hqR, hlt⟩ := Finset.mem_filter.mp hq
      have hknown : q ∈ supportedPrimes := by
        obtain hs | hl := mersenne_alternatives (hprime q hqR)
          (hN.trans (hRN q hqR)) (hpow q hqR)
        · exact hs
        · exact (not_lt_of_ge hl hlt).elim
      exact Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hknown, hRN q hqR, hRX q hqR, hRY q hqR⟩
    have hle : ∏ q ∈ R.filter (fun q => q < cutoff), β q ≤
        ∏ q ∈ R.filter (fun q => q < cutoff), weight q :=
      Finset.prod_le_prod
        (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1)
        (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).2)
    refine hle.trans (Finset.prod_le_prod_of_subset_of_one_le hsub ?_ ?_)
    · intro q hq
      exact zero_le_one.trans (one_le_weight (hprime q (Finset.mem_filter.mp hq).1).two_le)
    · intro q hq _
      exact one_le_weight (by have := survivor_ge hq; omega)
  have htail : ∏ q ∈ R.filter (fun q => ¬ q < cutoff), β q ≤
      ((cutoff : ℚ) + 1) / ((cutoff : ℚ) - 3) := by
    have hmem : ∀ q ∈ R.filter (fun q => ¬ q < cutoff), q ∈ R ∧ cutoff ≤ q := by
      intro q hq
      obtain ⟨hqR, hqcut⟩ := Finset.mem_filter.mp hq
      exact ⟨hqR, by omega⟩
    have hle : ∏ q ∈ R.filter (fun q => ¬ q < cutoff), β q ≤
        ∏ q ∈ R.filter (fun q => ¬ q < cutoff), weight q :=
      Finset.prod_le_prod (fun q hq => (hβ q (hmem q hq).1).1)
        (fun q hq => (hβ q (hmem q hq).1).2)
    apply hle.trans
    refine tail_bound _ _ cutoff rfl (by norm_num [cutoff])
      (fun q hq => (hmem q hq).2) ?_
    intro q hq q' hq' hlt
    obtain ⟨k, hk⟩ := hpow q (hmem q hq).1
    obtain ⟨k', hk'⟩ := hpow q' (hmem q' hq').1
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  rw [← Finset.prod_filter_mul_prod_filter_not R (fun q => q < cutoff) β]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1)
    (Finset.prod_nonneg fun q hq => zero_le_one.trans
      (one_le_weight (by have := survivor_ge hq; omega)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem supported_product_ratio (X Y : List ℕ) (N : ℕ) :
    (∏ q ∈ survivors X Y N, weight q) =
      ((∏ q ∈ survivors X Y N, (q + 1) : ℕ) : ℚ) /
        ((∏ q ∈ survivors X Y N, (q - 1) : ℕ) : ℚ) := by
  calc
    (∏ q ∈ survivors X Y N, weight q) =
        ∏ q ∈ survivors X Y N, (((q + 1 : ℕ) : ℚ) / ((q - 1 : ℕ) : ℚ)) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have h1 : 1 ≤ q := by have := survivor_ge hq; omega
      simp only [weight, Nat.cast_add, Nat.cast_one, Nat.cast_sub h1]
    _ = _ := by simp only [Finset.prod_div_distrib, Nat.cast_prod]

end Erdos1052SupportedMersenneProduct

namespace Erdos1052ChargedRootTail
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound B_step B_anti one_add_le_B two_mul_le)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def gamma (c : ℕ) : ℚ := 2 * ((c : ℚ) + 1) / (2 * (c : ℚ) - 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def mixed (c : ℕ) : ℚ :=
  if c % 3 = 2 then gamma c else ((c : ℚ) + 1) / ((c : ℚ) - 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem four_mul_le_of_two_mod_three {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hc3 : c % 3 = 2) (hd : c ∣ p + 1) : 4 * c ≤ p + 1 := by
  have hcodd : c % 2 = 1 := hc.eq_two_or_odd.resolve_left hc2
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have htwo := two_mul_le hc hc2 hp hp2 hd
  obtain ⟨k, hk⟩ := hd
  have hkeven : k % 2 = 0 := by
    have hmod := congrArg (fun n : ℕ => n % 2) hk
    norm_num [Nat.add_mod, Nat.mul_mod, hcodd, hpodd] at hmod
    omega
  by_contra hlt
  have hklo : 2 ≤ k :=
    Nat.le_of_mul_le_mul_left (show c * 2 ≤ c * k by omega) hc.pos
  have hkhi : k < 4 := by
    by_contra hge
    have hmul := Nat.mul_le_mul_left c (show 4 ≤ k by omega)
    omega
  have hk2 : k = 2 := by omega
  rw [hk2] at hk
  have hpmod : p % 3 = 0 := by
    have hmod := congrArg (fun n : ℕ => n % 3) hk
    norm_num [Nat.add_mod, Nat.mul_mod, hc3] at hmod
    omega
  have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero hpmod
  rcases (Nat.dvd_prime hp).mp h3 with h | h
  · norm_num at h
  · have := hc.two_le
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem gamma_one_le {c : ℕ} (hc : 2 ≤ c) : (1 : ℚ) ≤ gamma c := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  unfold gamma
  rw [le_div_iff₀ (by linarith)]
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem gamma_nonneg {c : ℕ} (hc : 2 ≤ c) : (0 : ℚ) ≤ gamma c :=
  le_trans (by norm_num) (gamma_one_le hc)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem gamma_le_B {c : ℕ} (hc : 2 ≤ c) :
    gamma c ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  unfold gamma
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem one_add_le_gamma {c : ℕ} (hc : 2 ≤ c) :
    1 + 1 / (c : ℚ) ≤ gamma c := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℚ) < c := by linarith
  have he : 1 + 1 / (c : ℚ) = ((c : ℚ) + 1) / c := by
    field_simp [hc0.ne']
  rw [he]
  unfold gamma
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem gamma_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    gamma b ≤ gamma a := by
  have haq : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have habq : (a : ℚ) ≤ b := by exact_mod_cast hab
  unfold gamma
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem gamma_step {c p : ℕ} (hc : 2 ≤ c) (hp : 4 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ gamma c := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hpq : 4 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have hc0 : (0 : ℚ) < c := by linarith
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hc1 : (0 : ℚ) < 2 * (c : ℚ) - 1 := by linarith
  have he : 1 + 1 / (c : ℚ) = ((c : ℚ) + 1) / c := by
    field_simp [hc0.ne']
  rw [he, gamma, div_mul_div_comm, div_le_div_iff₀ (mul_pos hc0 hp1) hc1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)
    (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 4 * c)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mixed_le_B {c : ℕ} (hc : 2 ≤ c) :
    mixed c ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  unfold mixed
  split_ifs
  · exact gamma_le_B hc
  · exact le_rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem one_add_le_mixed {c : ℕ} (hc : 2 ≤ c) :
    1 + 1 / (c : ℚ) ≤ mixed c := by
  unfold mixed
  split_ifs
  · exact one_add_le_gamma hc
  · exact one_add_le_B hc

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mixed_nonneg {c : ℕ} (hc : 2 ≤ c) : (0 : ℚ) ≤ mixed c := by
  have hweight : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
  exact hweight.trans (one_add_le_mixed hc)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mixed_step {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : (1 + 1 / (c : ℚ)) * mixed p ≤ mixed c := by
  have hupper : (1 + 1 / (c : ℚ)) * mixed p ≤
      (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    mul_le_mul_of_nonneg_left (mixed_le_B hp.two_le) (by positivity)
  by_cases hc3 : c % 3 = 2
  · have he : mixed c = gamma c := by simp only [mixed, if_pos hc3]
    rw [he]
    exact hupper.trans (gamma_step hc.two_le
      (four_mul_le_of_two_mod_three hc hc2 hp hp2 hc3 hd))
  · have he : mixed c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
      simp only [mixed, if_neg hc3]
    rw [he]
    exact hupper.trans (B_step hc.two_le (two_mul_le hc hc2 hp hp2 hd))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mixed_path_bound (g : ℕ → ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hgd : ∀ p ∈ P, g p ∈ P → g p ∣ p + 1)
    (hginj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') :
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      ∏ q ∈ P.filter (fun q => g q ∉ P), mixed q := by
  refine path_bound g mixed P.card P rfl
    (fun p hp => (hP p hp).1.pos) ?_ hginj
    (fun p hp => one_add_le_mixed (hP p hp).1.two_le) ?_
  · intro p hp hg
    have htwo := two_mul_le (hP (g p) hg).1 (hP (g p) hg).2
      (hP p hp).1 (hP p hp).2 (hgd p hp hg)
    have := (hP (g p) hg).1.two_le
    omega
  · intro p hp hg
    exact mixed_step (hP (g p) hg).1 (hP (g p) hg).2
      (hP p hp).1 (hP p hp).2 (hgd p hp hg)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mixed_eq_gamma_of_three_dvd {q : ℕ} (hq : 3 ∣ q + 1) :
    mixed q = gamma q := by
  have hmod := Nat.mod_eq_zero_of_dvd hq
  have hq3 : q % 3 = 2 := by omega
  simp only [mixed, if_pos hq3]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem charged_product_bound {R : Finset ℕ} {J E : ℕ} (hJ : 2 ≤ J)
    (hRJ : ∀ q ∈ R, J ≤ q) (hR3 : ∀ q ∈ R, 3 ∣ q + 1)
    (hcard : R.card ≤ E) :
    ∏ q ∈ R, mixed q ≤ (gamma J) ^ E := by
  calc
    (∏ q ∈ R, mixed q) ≤ ∏ _q ∈ R, gamma J := by
      apply Finset.prod_le_prod
      · intro q hq
        exact mixed_nonneg (hJ.trans (hRJ q hq))
      · intro q hq
        rw [mixed_eq_gamma_of_three_dvd (hR3 q hq)]
        exact gamma_anti hJ (hRJ q hq)
    _ = (gamma J) ^ R.card := by rw [Finset.prod_const]
    _ ≤ (gamma J) ^ E := pow_le_pow_right₀ (gamma_one_le hJ) hcard

end Erdos1052ChargedRootTail

namespace Erdos1052MonotoneCapacityList
open scoped BigOperators
variable {w : ℕ → ℚ}
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem one_le_list (hw : ∀ q, 2 ≤ q → 1 ≤ w q)
    (l : List ℕ) (hl : ∀ h ∈ l, 2 ≤ h) :
    1 ≤ (l.map w).prod := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le
      (hw _ (hl x List.mem_cons_self))
      (ih fun h hh => hl h (List.mem_cons_of_mem x hh))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem take_mono (hw : ∀ q, 2 ≤ q → 1 ≤ w q)
    (l : List ℕ) (hl : ∀ h ∈ l, 2 ≤ h)
    {k n : ℕ} (hkn : k ≤ n) :
    ((l.take k).map w).prod ≤ ((l.take n).map w).prod := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [List.take_add, List.map_append, List.prod_append]
  have h0 : (0 : ℚ) ≤ ((l.take k).map w).prod :=
    zero_le_one.trans (one_le_list hw _ fun h hh => hl h (List.mem_of_mem_take hh))
  have h1 := one_le_list hw ((l.drop k).take d)
    (fun h hh => hl h (List.mem_of_mem_drop (List.mem_of_mem_take hh)))
  exact le_mul_of_one_le_right h0 h1

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem list_bound (hw : ∀ q, 2 ≤ q → 1 ≤ w q)
    (hanti : ∀ {a b : ℕ}, 2 ≤ a → a ≤ b → w b ≤ w a)
    (L : ℕ) (hL : 2 ≤ L) (good : ℕ → Prop) :
    ∀ hs : List ℕ, hs.Pairwise (· < ·) →
    (∀ h ∈ hs, 2 ≤ h ∧ h < L) → ∀ lb : ℕ,
    (∀ u, good u → lb ≤ u → u < L → u ∈ hs) →
    ∀ R : Finset ℕ, (∀ q ∈ R, good q ∧ 2 ≤ q ∧ lb ≤ q) →
    ∏ q ∈ R, w q ≤ ((hs.take R.card).map w).prod * (w L) ^ (R.card - hs.length) := by
  intro hs
  induction hs with
  | nil =>
    intro _ _ lb hcover R hR
    simp only [List.take_nil, List.map_nil, List.prod_nil, one_mul, List.length_nil, Nat.sub_zero]
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod
      (fun q hq => zero_le_one.trans (hw _ (hR q hq).2.1)) ?_
    intro q hq
    have hLq : L ≤ q := by
      by_contra hh
      have := hcover q (hR q hq).1 (hR q hq).2.2 (by omega)
      simp at this
    exact hanti hL hLq
  | cons h t ih =>
    intro hpw hpos lb hcover R hR
    rcases R.eq_empty_or_nonempty with hR0 | hne
    · subst hR0
      simp
    · have hmR : R.min' hne ∈ R := R.min'_mem hne
      have hcard : R.card = (R.erase (R.min' hne)).card + 1 :=
        (Finset.card_erase_add_one hmR).symm
      rw [← Finset.mul_prod_erase R w hmR, hcard, List.take_succ_cons,
        List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_add_right, mul_assoc]
      have hpw' := List.pairwise_cons.mp hpw
      have hh := hpos h (List.mem_cons.mpr (Or.inl rfl))
      have hhm : h ≤ R.min' hne := by
        by_cases hmL : R.min' hne < L
        · have := hcover _ (hR _ hmR).1 (hR _ hmR).2.2 hmL
          rcases List.mem_cons.mp this with he | ht
          · omega
          · exact (hpw'.1 _ ht).le
        · omega
      have hih := ih hpw'.2
        (fun x hx => hpos x (List.mem_cons_of_mem h hx)) (max lb (h + 1))
        (fun u hu hlb huL => by
          rcases List.mem_cons.mp (hcover u hu (by omega) huL) with he | ht
          · omega
          · exact ht)
        (R.erase (R.min' hne)) (fun x hx => by
          have hxR := Finset.mem_of_mem_erase hx
          have hle : R.min' hne ≤ x := R.min'_le x hxR
          have hne' : x ≠ R.min' hne := Finset.ne_of_mem_erase hx
          have hlbm := (hR _ hmR).2.2
          exact ⟨(hR x hxR).1, (hR x hxR).2.1, by omega⟩)
      exact mul_le_mul (hanti hh.1 hhm) hih
        (Finset.prod_nonneg fun x hx => zero_le_one.trans
          (hw _ (hR x (Finset.mem_of_mem_erase hx)).2.1))
        (zero_le_one.trans (hw _ hh.1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem capacity_bound (hw : ∀ q, 2 ≤ q → 1 ≤ w q)
    (hanti : ∀ {a b : ℕ}, 2 ≤ a → a ≤ b → w b ≤ w a)
    {L lb n : ℕ} {hs : List ℕ} {good : ℕ → Prop}
    {R : Finset ℕ} (hL : 2 ≤ L) (hpw : hs.Pairwise (· < ·))
    (hpos : ∀ h ∈ hs, 2 ≤ h ∧ h < L)
    (hcover : ∀ q, good q → lb ≤ q → q < L → q ∈ hs)
    (hR : ∀ q ∈ R, good q ∧ 2 ≤ q ∧ lb ≤ q) (hcard : R.card ≤ n) :
    ∏ q ∈ R, w q ≤ ((hs.take n).map w).prod * (w L) ^ (n - hs.length) := by
  have h := list_bound hw hanti L hL good hs hpw hpos lb hcover R hR
  have ht := take_mono hw hs (fun q hq => (hpos q hq).1) hcard
  have hp := pow_le_pow_right₀ (hw _ hL)
    (Nat.sub_le_sub_right hcard hs.length)
  exact h.trans (mul_le_mul ht hp (pow_nonneg (zero_le_one.trans (hw _ hL)) _)
    (zero_le_one.trans (one_le_list hw _ fun q hq => (hpos q (List.mem_of_mem_take hq)).1)))

end Erdos1052MonotoneCapacityList

namespace Erdos1052GammaFiniteSourceTail
open scoped BigOperators
open Erdos1052ChargedRootTail
  (mixed gamma mixed_path_bound mixed_nonneg mixed_le_B mixed_eq_gamma_of_three_dvd
   gamma_anti gamma_one_le charged_product_bound)
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd mem_opens prod_mul_dvd pow_mul_dvd ledgerLeft)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound tail_bound two_mul_le B_step B_anti B_nonneg
   one_add_le_B two_pow_of_no_odd_prime)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def β (n : ℕ) : ℚ := ((n : ℚ) + 1) / ((n : ℚ) - 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem one_le_β {n : ℕ} (hn : 2 ≤ n) : 1 ≤ β n := by
  have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
  unfold β
  rw [le_div_iff₀ (by linarith)]
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem individual_open_bound {R O : Finset ℕ} {g f : ℕ → ℕ}
    (hF : ∀ c ∈ O, 2 ≤ f c) (hfloor : ∀ q ∈ R, f (g q) ≤ q)
    (hgO : ∀ q ∈ R, g q ∈ O) (hinj : Set.InjOn g R) :
    ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ∏ c ∈ O, β (f c) := by
  classical
  have hsub : R.image g ⊆ O := by
    intro c hc
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc
    exact hgO q hq
  have h1 : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ∏ q ∈ R, β (f (g q)) := by
    refine Finset.prod_le_prod ?_ (fun q hq => B_anti (hF _ (hgO q hq)) (hfloor q hq))
    intro q hq
    have hq2 : (2 : ℚ) ≤ q := by
      exact_mod_cast (hF _ (hgO q hq)).trans (hfloor q hq)
    exact div_nonneg (by linarith) (by linarith)
  have h2 : ∏ c ∈ R.image g, β (f c) ≤ ∏ c ∈ O, β (f c) :=
    Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun c hc => zero_le_one.trans (one_le_β (hF c (hsub hc))))
      (fun c hc _ => one_le_β (hF c hc))
  rw [Finset.prod_image hinj] at h2
  exact h1.trans h2

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def mersenneTail (X Y : List ℕ) (N : ℕ) : ℚ :=
  (∏ q ∈ Erdos1052SupportedMersenneProduct.survivors X Y N, β q) *
    (((Erdos1052SupportedMersenneProduct.cutoff : ℚ) + 1) /
      ((Erdos1052SupportedMersenneProduct.cutoff : ℚ) - 3))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem finite_tail {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N J : ℕ} {A : ℚ} (h : St P X Y N)
    (hN : 5 ≤ N) (hJ2 : 2 ≤ J) (hA0 : 0 ≤ A)
    (hsourceProduct : ∀ (R : Finset ℕ) (g : ℕ → ℕ),
      (∀ q ∈ R, q ∈ P ∧ q ∉ X) →
      (∀ q ∈ R, g q ∈ opens X) →
      (∀ q ∈ R, g q ≠ 3 ∧ g q ∣ q + 1) → Set.InjOn g R →
      ∏ q ∈ R, β q ≤ A)
    (hthree : ∀ q ∈ P, q ∉ X → 3 ∣ q + 1 →
      (∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) → J ≤ q) :
    ∏ q ∈ P.filter (fun q => q ∉ X), (1 + 1 / (q : ℚ)) ≤
      A * (gamma J) ^ ledgerLeft X * mersenneTail X Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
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
  have hpath := mixed_path_bound g (P.filter (fun p => p ∉ X))
    (fun p hp => C.hP p (hQP p hp)) (fun p _ _ => (hg p).1)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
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
    have hqx := C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx
    exact hQX q (hRQ q hq) (hqx.symm ▸ hx)
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ mixed q := fun q hq =>
    mixed_nonneg (C.hP q (hRP q hq)).1.two_le
  have hBJ1 : (1 : ℚ) ≤ gamma J := gamma_one_le hJ2
  have hβB : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      mixed q ≤ gamma J := by
    intro q hq
    obtain ⟨hq1, hq3⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqR, hgq⟩ := Finset.mem_filter.mp hq1
    rw [mixed_eq_gamma_of_three_dvd hq3]
    refine gamma_anti hJ2 (hthree q (hRP q hqR) (hQX q (hRQ q hqR)) hq3 ?_)
    intro c hc hc2 hcd
    have hz := (hg q).2.1 (not_not.mp hgq) c hc hc2 hcd
    simpa only [Finset.mem_singleton] using hz
  have hinjA : Set.InjOn g (R.filter (fun q => g q ≠ 1)) := by
    intro q hq q' hq' he
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
    exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 5 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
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
    split_ifs at hlt with h1 h2 h3 h4
    · exact pow_mul_dvd (by omega : 1 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega : 2 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega : 3 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega : 4 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega : 5 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      mixed q ≤ mersenneTail X Y N := by
    let T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1)
    have hTR : ∀ q ∈ T, q ∈ R := fun q hq =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    refine Erdos1052SupportedMersenneProduct.supported_product_bound mixed T X Y N hN
      (fun q hq => (C.hP q (hRP q (hTR q hq))).1) hpow
      (fun q hq => hQN q (hRQ q (hTR q hq)))
      (fun q hq => hQX q (hRQ q (hTR q hq)))
      (fun q hq hqY => hY q hqY (hRP q (hTR q hq))) ?_
    intro q hq
    exact ⟨hβ0 q (hTR q hq), mixed_le_B (C.hP q (hRP q (hTR q hq))).1.two_le⟩
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), mixed q ≤ A := by
    apply le_trans (Finset.prod_le_prod
      (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => mixed_le_B (C.hP q (hRP q (Finset.mem_filter.mp hq).1)).1.two_le))
    apply hsourceProduct (R.filter (fun q => g q ≠ 1)) g
    · intro q hq
      have hqR := (Finset.mem_filter.mp hq).1
      exact ⟨hRP q hqR, hQX q (hRQ q hqR)⟩
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
      exact hA q hqR h1
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
      exact ⟨(hgp q (hRP q hqR) h1).2.2.1, (hg q).1⟩
    · exact hinjA
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      mixed q ≤
      (gamma J) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβB q hq)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    mixed
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    mixed
  have hBfinal := hprodB.trans (pow_le_pow_right₀ hBJ1 hcardB)
  have hRbound : ∏ q ∈ R, mixed q ≤
      A * (gamma J) ^ ledgerLeft X * mersenneTail X Y N := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (mul_le_mul hprodA hBfinal ?_ ?_) hprodC ?_ ?_
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact hA0
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact mul_nonneg hA0
        (pow_nonneg (zero_le_one.trans hBJ1) _)
  exact hpath.trans hRbound

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem individual_tail {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N J : ℕ} (f : ℕ → ℕ) (h : St P X Y N)
    (hN : 5 ≤ N) (hJ2 : 2 ≤ J) (hF2 : ∀ c ∈ opens X, 2 ≤ f c)
    (hsource : ∀ q ∈ P, q ∉ X → ∀ c ∈ opens X, c ≠ 3 → c ∣ q + 1 → f c ≤ q)
    (hthree : ∀ q ∈ P, q ∉ X → 3 ∣ q + 1 →
      (∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) → J ≤ q) :
    ∏ q ∈ P.filter (fun q => q ∉ X), (1 + 1 / (q : ℚ)) ≤
      (∏ c ∈ (opens X).toFinset, β (f c)) *
      (gamma J) ^ ledgerLeft X * mersenneTail X Y N := by
  classical
  refine finite_tail C h hN hJ2 ?_ ?_ hthree
  · exact Finset.prod_nonneg fun c hc =>
      zero_le_one.trans (one_le_β (hF2 c (List.mem_toFinset.mp hc)))
  · intro R g hRP hgO hgd hinj
    refine individual_open_bound
      (fun c hc => hF2 c (List.mem_toFinset.mp hc)) ?_
      (fun q hq => List.mem_toFinset.mpr (hgO q hq)) hinj
    intro q hq
    exact hsource q (hRP q hq).1 (hRP q hq).2 (g q)
      (hgO q hq) (hgd q hq).1 (hgd q hq).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem capacity_tail {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y hs : List ℕ} {N J L : ℕ} (h : St P X Y N)
    (hN : 5 ≤ N) (hJ2 : 2 ≤ J) (hL : 2 ≤ L)
    (hpw : hs.Pairwise (· < ·)) (hpos : ∀ q ∈ hs, 2 ≤ q ∧ q < L)
    (hcover : ∀ q ∈ P, q ∉ X → N ≤ q → q < L →
      (∃ c ∈ opens X, c ≠ 3 ∧ c ∣ q + 1) → q ∈ hs)
    (hthree : ∀ q ∈ P, q ∉ X → 3 ∣ q + 1 →
      (∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) → J ≤ q) :
    ∏ q ∈ P.filter (fun q => q ∉ X), (1 + 1 / (q : ℚ)) ≤
      (((hs.take (opens X).length).map β).prod *
        (β L) ^ ((opens X).length - hs.length)) *
      (gamma J) ^ ledgerLeft X * mersenneTail X Y N := by
  classical
  refine finite_tail C h hN hJ2 ?_ ?_ hthree
  · apply mul_nonneg
    · exact zero_le_one.trans (Erdos1052MonotoneCapacityList.one_le_list
        (fun q hq => one_le_β hq) _
        (fun q hq => (hpos q (List.mem_of_mem_take hq)).1))
    · exact pow_nonneg (zero_le_one.trans (one_le_β hL)) _
  · intro R g hRP hgO hgd hinj
    have hcard : R.card ≤ (opens X).length := by
      refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ hinj).trans
        (List.toFinset_card_le _)
      intro q hq
      exact List.mem_toFinset.mpr (hgO q hq)
    refine Erdos1052MonotoneCapacityList.capacity_bound
      (fun q hq => one_le_β hq) (fun {a b} ha hab => B_anti ha hab)
      (lb := N)
      (good := fun q => q ∈ P ∧ q ∉ X ∧ ∃ c ∈ opens X, c ≠ 3 ∧ c ∣ q + 1)
      hL hpw hpos ?_ ?_ hcard
    · intro q hq hqN hqL
      exact hcover q hq.1 hq.2.1 hqN hqL hq.2.2
    · intro q hq
      have hqP := (hRP q hq).1
      have hqX := (hRP q hq).2
      have hqN : N ≤ q := by
        by_contra hlt
        exact hqX (h.2.2.2 q hqP (by omega))
      exact ⟨⟨hqP, hqX, g q, hgO q hq, hgd q hq⟩,
        (C.hP q hqP).1.two_le, hqN⟩

end Erdos1052GammaFiniteSourceTail

namespace Erdos1052Sole3FiveOddCertificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t =>
      let D := subProdsLe N t
      D ++ ((D.map (fun d => c * d)).filter (fun d => decide (d ≤ N)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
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

end Erdos1052Sole3FiveOddCertificate

namespace Erdos1052FullSourceWindow
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd subProdsLe mem_subProdsLe)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def sharedSourceWindowOk (X Y F : List ℕ) (N L : ℕ) (f : ℕ → ℕ) : Bool :=
  let O := opens X
  let S := succProd X
  (subProdsLe L O).all (fun d => decide (d = 1) ||
    (List.range 5).all (fun j => ((3 ^ j * S) % 3 ^ 5 == 0) ||
      (List.range (Nat.log2 L + 1)).all (fun i => decide (i = 0) ||
        (O.all (fun c => decide (¬ c ∣ 2 ^ i * (3 ^ j * d) ∨
          f c ≤ 2 ^ i * (3 ^ j * d) - 1))) ||
        rejected X Y F N L (2 ^ i * (3 ^ j * d) - 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem shared_source_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p c : ℕ} (f : ℕ → ℕ) (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hcO : c ∈ opens X) (hc5 : c ≠ 3)
    (hcd : c ∣ p + 1) (hroom : f c < 2 * c * N) (hupper : f c ≤ L)
    (hcheck : sharedSourceWindowOk X Y F N L f = true) : f c ≤ p := by
  by_contra hpF
  have hpF' : p < f c := by omega
  have hpL : p < L := by omega
  have hcX : c ∈ X := (List.mem_filter.mp hcO).1
  have hc := (C.hP c (h.1 c hcX)).1
  have hc2 := (C.hP c (h.1 c hcX)).2
  have htwo : 2 ∣ p + 1 := by
    rcases (C.hP p hp).1.eq_two_or_odd with h2 | hodd
    · exact absurd h2 (C.hP p hp).2
    · exact ⟨(p + 1) / 2, by omega⟩
  have hknown : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p + 1 → r ∈ X := by
    intro r hr hr2 hr5 hrp
    by_cases hrc : r = c
    · simpa [hrc] using hcX
    · have hrN := Erdos1052SourceWindow.other_factor_below_of_ne hc hc2 hrc
        hr hr2 htwo hcd hrp hroom hpF'
      exact h.2.2.2 r (C.s1 r hr hr2 hr5 p hp hrp) hrN
  obtain ⟨i, j, d, hi, hj, hd, hval, hled, -, -⟩ := factorization C h hp hpX hknown
  have hcdiv : c ∣ d := by
    have hh : c ∣ 2 ^ i * (3 ^ j * d) := hval ▸ hcd
    rcases hc.dvd_mul.mp hh with h2 | h5d
    · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp
        (hc.dvd_of_dvd_pow h2))).elim
    · rcases hc.dvd_mul.mp h5d with h5 | hdd
      · exact (hc5 ((Nat.prime_dvd_prime_iff_eq hc (show Nat.Prime 3 by norm_num)).mp
          (hc.dvd_of_dvd_pow h5))).elim
      · exact hdd
  have hd1 : d ≠ 1 := by
    intro he
    rw [he] at hcdiv
    exact hc.ne_one (Nat.dvd_one.mp hcdiv)
  have hdL : d ≤ L := by
    have hmul : d ≤ (2 ^ i * 3 ^ j) * d := by
      simpa only [one_mul] using
        Nat.mul_le_mul_right d (show 1 ≤ 2 ^ i * 3 ^ j by
          have hpos : 0 < 2 ^ i * 3 ^ j := by positivity
          omega)
    rw [mul_assoc] at hmul
    omega
  have hdBound := mem_subProdsLe L (opens X)
    (fun r hr => (C.hP r (h.1 r (List.mem_filter.mp hr).1)).1.pos) d hd hdL
  have hiRange := exponent_in_window hpL hval
  simp only [sharedSourceWindowOk, List.all_eq_true] at hcheck
  have hchk := hcheck d hdBound
  rcases Bool.or_eq_true_iff.mp hchk with h1 | hrest
  · exact hd1 (of_decide_eq_true h1)
  simp only [List.all_eq_true] at hrest
  have hjchk := hrest j (List.mem_range.mpr hj)
  rcases Bool.or_eq_true_iff.mp hjchk with hbudget | his
  · exact hled (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hbudget))
  simp only [List.all_eq_true] at his
  have hic := his i (List.mem_range.mpr hiRange)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hic
  have hv : 2 ^ i * (3 ^ j * d) - 1 = p := by omega
  rcases hic with (h0 | hall) | hrejected
  · omega
  · rcases hall c hcO with hnot | hle
    · exact hnot (hval ▸ hcd)
    · omega
  · rw [hv] at hrejected
    exact rejected_false (fun q hq => (C.hP q hq).1) h hp hpX hpL hrejected

end Erdos1052FullSourceWindow

namespace Erdos1052FullSourceWindow
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd subProds)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def capacityWindowOk (X Y F hs : List ℕ) (N L : ℕ) : Bool :=
  (subProds (opens X)).all (fun d => (List.range 5).all (fun j =>
    (List.range (Nat.log2 L + 1)).all (fun i =>
      decide (i = 0) || decide (d = 1) ||
        ((3 ^ j * succProd X) % 3 ^ 5 == 0) ||
        decide ((2 ^ i * (3 ^ j * d) - 1) ∈ hs) ||
        rejected X Y F N L (2 ^ i * (3 ^ j * d) - 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem capacity_cover {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F hs : List ℕ} {N L p c : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hcO : c ∈ opens X) (hc5 : c ≠ 3)
    (hcd : c ∣ p + 1) (hroom : L < 2 * c * N)
    (hpL' : p < L) (hcheck : capacityWindowOk X Y F hs N L = true) : p ∈ hs := by
  by_contra hpHs
  have hcX : c ∈ X := (List.mem_filter.mp hcO).1
  have hc := (C.hP c (h.1 c hcX)).1
  have hc2 := (C.hP c (h.1 c hcX)).2
  have htwo : 2 ∣ p + 1 := by
    rcases (C.hP p hp).1.eq_two_or_odd with h2 | hodd
    · exact absurd h2 (C.hP p hp).2
    · exact ⟨(p + 1) / 2, by omega⟩
  have hknown : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p + 1 → r ∈ X := by
    intro r hr hr2 hr5 hrp
    by_cases hrc : r = c
    · simpa [hrc] using hcX
    · have hrN := Erdos1052SourceWindow.other_factor_below_of_ne hc hc2 hrc
        hr hr2 htwo hcd hrp hroom hpL'
      exact h.2.2.2 r (C.s1 r hr hr2 hr5 p hp hrp) hrN
  obtain ⟨i, j, d, hi, hj, hd, hval, hled, -, -⟩ := factorization C h hp hpX hknown
  have hcdiv : c ∣ d := by
    have hh : c ∣ 2 ^ i * (3 ^ j * d) := hval ▸ hcd
    rcases hc.dvd_mul.mp hh with h2 | h5d
    · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2))).elim
    · rcases hc.dvd_mul.mp h5d with h3 | hdd
      · exact (hc5 ((Nat.prime_dvd_prime_iff_eq hc (show Nat.Prime 3 by norm_num)).mp (hc.dvd_of_dvd_pow h3))).elim
      · exact hdd
  have hd1 : d ≠ 1 := by
    intro he
    rw [he] at hcdiv
    exact hc.ne_one (Nat.dvd_one.mp hcdiv)
  have hiRange := exponent_in_window hpL' hval
  simp only [capacityWindowOk, List.all_eq_true] at hcheck
  have hchk := hcheck d hd j (List.mem_range.mpr hj) i (List.mem_range.mpr hiRange)
  have hv : 2 ^ i * (3 ^ j * d) - 1 = p := by omega
  rw [hv] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with (((h0 | h1) | hbudget) | hmember) | hrejected
  · omega
  · exact hd1 h1
  · exact hled (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hbudget))
  · exact hpHs hmember
  · exact rejected_false (fun q hq => (C.hP q hq).1) h hp hpX hpL' hrejected

end Erdos1052FullSourceWindow

namespace Erdos1052GammaCheckedTail
open scoped BigOperators
open Erdos1052ChargedRootTail (gamma)
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd ledgerLeft weight_list balance_q)
open Erdos1052GammaFiniteSourceTail (β mersenneTail individual_tail capacity_tail)
open Erdos1052FullSourceWindow
  (attachedWindowOk attached_source_bound threeWindowOk three_bound capacityWindowOk capacity_cover)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem ratio_contradiction {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N : ℕ} {T : ℚ} (h : St P X Y N)
    (hTail : ∏ q ∈ P.filter (fun q => q ∉ X), (1 + 1 / (q : ℚ)) ≤ T)
    (hgap : (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ)) * T < 2) : False := by
  have hXP := h.1
  have hXn := h.2.1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplit := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X)
    (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplit
  have hbal := balance_q C
  rw [← hsplit] at hbal
  have hm128 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hcoef : (1 + 1 / (2 : ℚ) ^ m) * (256 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ)) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ)) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)) hSq
  have hnonneg : (0 : ℚ) ≤ ∏ q ∈ P.filter (fun q => q ∉ X), (1 + 1 / (q : ℚ)) :=
    Finset.prod_nonneg fun q hq => by positivity
  have hchain := mul_le_mul hcoef hTail hnonneg (by positivity)
  nlinarith only [hbal, hchain, hgap]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem individual_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N J : ℕ} (f : ℕ → ℕ) (h : St P X Y N)
    (hN : 5 ≤ N) (hJ : 2 ≤ J)
    (hF : ∀ c ∈ opens X, 2 ≤ f c)
    (hroom : ∀ c ∈ opens X, f c < 2 * c * N)
    (hcheck : ∀ c ∈ opens X, attachedWindowOk X Y F N (f c) c = true)
    (hfive : threeWindowOk X Y F N J = true)
    (hgap : (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ)) *
      ((∏ c ∈ (opens X).toFinset, β (f c)) *
        (gamma J) ^ ledgerLeft X * mersenneTail X Y N) < 2) : False := by
  refine ratio_contradiction C h ?_ hgap
  refine individual_tail C f h hN hJ hF ?_ ?_
  · intro q hq hqX c hc hc5 hcd
    exact attached_source_bound C h hq hqX hc hc5 hcd (hroom c hc) (hcheck c hc)
  · intro q hq hqX hq5 hpure
    exact three_bound C h hq hqX hq5 hpure hfive

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem capacity_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F hs : List ℕ} {N J L : ℕ} (h : St P X Y N)
    (hN : 5 ≤ N) (hJ : 2 ≤ J) (hL : 2 ≤ L)
    (hpw : hs.Pairwise (· < ·)) (hpos : ∀ q ∈ hs, 2 ≤ q ∧ q < L)
    (hroom : ∀ c ∈ opens X, L < 2 * c * N)
    (hcheck : capacityWindowOk X Y F hs N L = true)
    (hfive : threeWindowOk X Y F N J = true)
    (hgap : (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ)) *
      ((((hs.take (opens X).length).map β).prod *
        (β L) ^ ((opens X).length - hs.length)) *
        (gamma J) ^ ledgerLeft X * mersenneTail X Y N) < 2) : False := by
  refine ratio_contradiction C h ?_ hgap
  refine capacity_tail C h hN hJ hL hpw hpos ?_ ?_
  · intro q hq hqX _ hqL hsource
    obtain ⟨c, hc, hc5, hcd⟩ := hsource
    exact capacity_cover C h hq hqX hc hc5 hcd (hroom c hc) hqL hcheck
  · intro q hq hqX hq5 hpure
    exact three_bound C h hq hqX hq5 hpure hfive

end Erdos1052GammaCheckedTail

namespace Erdos1052GammaGuided4096
open scoped BigOperators
open Erdos1052ChargedRootTail (gamma)
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd ledgerLeft upOk lowOk winOk up_kill low_kill extend incl excl)
open Erdos1052GammaFiniteSourceTail (β mersenneTail individual_tail)
open Erdos1052FullSourceWindow
  (sharedSourceWindowOk shared_source_bound threeWindowOk three_bound capacityWindowOk)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def chargedFloor (N code : ℕ) : ℕ :=
  if code = 0 then 4096 * N else N + code - 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def sourceFloor (X : List ℕ) (N : ℕ) (codes : List ℕ) (c : ℕ) : ℕ :=
  let code := codes.getD ((opens X).idxOf c) 0
  if code = 0 then min (4096 * N) (2 * c * N - 1) else N + code - 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def sourceLimit (X : List ℕ) (N : ℕ) (codes : List ℕ) : ℕ :=
  ((opens X).map (sourceFloor X N codes)).foldl max 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def individualOk (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (jcode : ℕ) : Bool :=
  let f := sourceFloor X N codes
  let L := sourceLimit X N codes
  let J := chargedFloor N jcode
  decide (5 ≤ N) && decide (2 ≤ J) &&
    (opens X).all (fun c => decide (2 ≤ f c) && decide (f c < 2 * c * N) && decide (f c ≤ L)) &&
    sharedSourceWindowOk X Y F N L f && threeWindowOk X Y F N J &&
    decide ((1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ)) *
      ((∏ c ∈ (opens X).toFinset, β (f c)) *
        (gamma J) ^ ledgerLeft X * mersenneTail X Y N) < 2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem individualOk_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F codes : List ℕ} {N jcode : ℕ} (h : St P X Y N)
    (hcheck : individualOk X Y F N codes jcode = true) : False := by
  let f := sourceFloor X N codes
  let L := sourceLimit X N codes
  let J := chargedFloor N jcode
  simp only [individualOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨hN, hJ⟩, hrooms⟩, hshared⟩, hfive⟩, hgap⟩ := hcheck
  refine Erdos1052GammaCheckedTail.ratio_contradiction C h ?_ hgap
  refine individual_tail C f h hN hJ (fun c hc => (hrooms c hc).1.1) ?_ ?_
  · intro q hq hqX c hc hc5 hcd
    exact shared_source_bound C f h hq hqX hc hc5 hcd
      (hrooms c hc).1.2 (hrooms c hc).2 hshared
  · intro q hq hqX hq5 hpure
    exact three_bound C h hq hqX hq5 hpure hfive

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def capacityOk (X Y F : List ℕ) (N : ℕ) (offsets : List ℕ) (ldelta jcode : ℕ) : Bool :=
  let hs := offsets.map (N + ·)
  let L := N + ldelta
  let J := chargedFloor N jcode
  decide (5 ≤ N) && decide (2 ≤ J) && decide (2 ≤ L) &&
    decide (hs.Pairwise (· < ·)) && hs.all (fun q => decide (2 ≤ q ∧ q < L)) &&
    (opens X).all (fun c => decide (L < 2 * c * N)) &&
    capacityWindowOk X Y F hs N L && threeWindowOk X Y F N J &&
    decide ((1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ)) *
      ((((hs.take (opens X).length).map β).prod *
        (β L) ^ ((opens X).length - hs.length)) *
        (gamma J) ^ ledgerLeft X * mersenneTail X Y N) < 2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem capacityOk_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F offsets : List ℕ} {N ldelta jcode : ℕ} (h : St P X Y N)
    (hcheck : capacityOk X Y F N offsets ldelta jcode = true) : False := by
  simp only [capacityOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hN, hJ⟩, hL⟩, hpw⟩, hpos⟩, hroom⟩, hcap⟩, hfive⟩, hgap⟩ := hcheck
  exact Erdos1052GammaCheckedTail.capacity_kill C h hN hJ hL hpw hpos hroom hcap hfive hgap

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
inductive Certificate where
  | u
  | l
  | w : ℕ → Certificate → Certificate
  | d : Certificate → Certificate
  | b : Certificate → Certificate → Certificate
  | t : List ℕ → ℕ → Certificate
  | c : List ℕ → ℕ → ℕ → Certificate

open Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def check (F : List ℕ) : Certificate → List ℕ → List ℕ → ℕ → Bool
  | u, X, _, _ => upOk X
  | l, X, _, N => lowOk X N
  | w delta child, X, Y, N => winOk X Y F N (N + delta) && check F child X Y (N + delta)
  | d child, X, Y, N => winOk X Y F N (2 * N - 1) && check F child X Y (2 * N - 1)
  | b t1 t2, X, Y, N => decide (N ∉ X) && check F t1 (N :: X) Y N && check F t2 X (N :: Y) N
  | t codes jcode, X, Y, N => individualOk X Y F N codes jcode
  | c offsets ldelta jcode, X, Y, N => capacityOk X Y F N offsets ldelta jcode

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (F : List ℕ) :
    ∀ (cert : Certificate) (X Y : List ℕ) (N : ℕ),
      check F cert X Y N = true → St P X Y N → False
  | u, _, _, _, h, hs => up_kill C hs (by simpa only [check] using h)
  | l, _, _, _, h, hs => low_kill C hs (by simpa only [check] using h)
  | w delta child, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true] at h
    exact sound C F child X Y (N + delta) h.2 (extend C hs h.1)
  | d child, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true] at h
    exact sound C F child X Y (2 * N - 1) h.2 (extend C hs h.1)
  | b t1 t2, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hy : N ∈ P
    · exact sound C F t1 (N :: X) Y N h.1.2 (incl hs hy h.1.1)
    · exact sound C F t2 X (N :: Y) N h.2 (excl hs hy)
  | t _ _, _, _, _, h, hs => individualOk_false C hs (by simpa only [check] using h)
  | c _ _ _, _, _, _, h, hs => capacityOk_false C hs (by simpa only [check] using h)

end Erdos1052GammaGuided4096

namespace Erdos1052GammaEncoded4096
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd ledgerLeft upOk lowOk winOk up_kill low_kill extend incl excl)
open Erdos1052GammaGuided4096 (individualOk_false capacityOk_false)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def subsetProduct : ℕ → List ℕ → ℕ
  | _, [] => 1
  | mask, q :: qs => (if mask % 2 = 1 then q else 1) * subsetProduct (mask / 2) qs

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def candidate (X : List ℕ) (code : ℕ) : ℕ :=
  let z := code - 1
  2 ^ (z % 128) * (3 ^ ((z / 128) % 5) * subsetProduct (z / 640) (opens X)) - 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def floorOffset (X : List ℕ) (N code : ℕ) : ℕ :=
  if code = 0 then 0 else candidate X code + 1 - N

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def capacityLimit (X hs : List ℕ) (N : ℕ) : ℕ :=
  if hs.length = (opens X).length ∧ hs ≠ [] then hs.getLast! + 1
  else ((opens X).map (fun c => 2 * c * N - 1)).foldl min (4096 * N)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def individualOk (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (jcode : ℕ) : Bool :=
  Erdos1052GammaGuided4096.individualOk X Y F N
    (codes.map (floorOffset X N)) (floorOffset X N jcode)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def capacityOk (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (jcode : ℕ) : Bool :=
  let hs := codes.map (candidate X)
  Erdos1052GammaGuided4096.capacityOk X Y F N (hs.map (fun q => q - N))
    (capacityLimit X hs N - N) (floorOffset X N jcode)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
inductive Certificate where
  | hole
  | u
  | l
  | w : ℕ → Certificate → Certificate
  | d : Certificate → Certificate
  | b : Certificate → Certificate → Certificate
  | t : List ℕ → ℕ → Certificate
  | c : List ℕ → ℕ → Certificate

open Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def check (F : List ℕ) (holes : List (List ℕ × List ℕ × ℕ)) : Certificate → List ℕ → List ℕ → ℕ → Bool
  | hole, X, Y, N => decide ((X,Y,N) ∈ holes)
  | u, X, _, _ => upOk X
  | l, X, _, N => lowOk X N
  | w code child, X, Y, N => winOk X Y F N (candidate X code) && check F holes child X Y (candidate X code)
  | d child, X, Y, N => winOk X Y F N (2 * N - 1) && check F holes child X Y (2 * N - 1)
  | b t1 t2, X, Y, N => decide (N ∉ X) && check F holes t1 (N :: X) Y N && check F holes t2 X (N :: Y) N
  | t codes jcode, X, Y, N => individualOk X Y F N codes jcode
  | c codes jcode, X, Y, N => capacityOk X Y F N codes jcode

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (F : List ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False) :
    ∀ (cert : Certificate) (X Y : List ℕ) (N : ℕ),
      check F holes cert X Y N = true → St P X Y N → False
  | hole, X, Y, N, h, hs => by
    exact hholes X Y N (by simpa only [check, decide_eq_true_eq] using h) hs
  | u, _, _, _, h, hs => up_kill C hs (by simpa only [check] using h)
  | l, _, _, _, h, hs => low_kill C hs (by simpa only [check] using h)
  | w code child, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true] at h
    exact sound C F holes hholes child X Y (candidate X code) h.2 (extend C hs h.1)
  | d child, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true] at h
    exact sound C F holes hholes child X Y (2 * N - 1) h.2 (extend C hs h.1)
  | b t1 t2, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hy : N ∈ P
    · exact sound C F holes hholes t1 (N :: X) Y N h.1.2 (incl hs hy h.1.1)
    · exact sound C F holes hholes t2 X (N :: Y) N h.2 (excl hs hy)
  | t _ _, _, _, _, h, hs => individualOk_false C hs (by simpa only [check, individualOk] using h)
  | c _ _, _, _, _, h, hs => capacityOk_false C hs (by simpa only [check, capacityOk] using h)

end Erdos1052GammaEncoded4096

namespace Erdos1052GammaEncoded4096
open Erdos1052Sole3FiveOddCertificate (Ctx St)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
inductive CodeTree where
  | leaf : ℕ → CodeTree
  | branch : CodeTree → CodeTree → CodeTree

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def readCode : ℕ → CodeTree → ℕ → Option (ℕ × ℕ)
  | _, CodeTree.leaf value, bits => some (value, bits)
  | 0, CodeTree.branch _ _, _ => none
  | fuel + 1, CodeTree.branch left right, bits =>
      readCode fuel (if bits % 2 = 0 then left else right) (bits / 2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def readCodes (book : CodeTree) : ℕ → ℕ → Option (List ℕ × ℕ)
  | 0, bits => some ([], bits)
  | n + 1, bits => do
      let (value, rest) ← readCode 32 book bits
      let (values, final) ← readCodes book n rest
      return (value :: values, final)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def parse (book : CodeTree) : ℕ → ℕ → Option (Certificate × ℕ)
  | 0, _ => none
  | fuel + 1, bits => do
      let tag := bits % 8
      let rest := bits / 8
      if tag = 0 then return (Certificate.u, rest)
      else if tag = 1 then return (Certificate.l, rest)
      else if tag = 2 then
        let (code, rest) ← readCode 32 book rest
        let (child, rest) ← parse book fuel rest
        return (Certificate.w code child, rest)
      else if tag = 3 then
        let (child, rest) ← parse book fuel rest
        return (Certificate.d child, rest)
      else if tag = 4 then
        let (left, rest) ← parse book fuel rest
        let (right, rest) ← parse book fuel rest
        return (Certificate.b left right, rest)
      else if tag = 5 then
        let (codes, rest) ← readCodes book (rest % 32) (rest / 32)
        let (code, rest) ← readCode 32 book rest
        return (Certificate.t codes code, rest)
      else if tag = 6 then
        let (codes, rest) ← readCodes book (rest % 32) (rest / 32)
        let (code, rest) ← readCode 32 book rest
        return (Certificate.c codes code, rest)
      else return (Certificate.hole, rest)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def packedCheck (book : CodeTree) (fuel bits : ℕ) (F : List ℕ)
    (holes : List (List ℕ × List ℕ × ℕ)) (X Y : List ℕ) (N : ℕ) : Bool :=
  match parse book fuel bits with
  | none => false
  | some (cert, rest) => (rest == 0) && check F holes cert X Y N

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem packed_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (book : CodeTree) (fuel bits : ℕ) (F : List ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    (X Y : List ℕ) (N : ℕ)
    (hcheck : packedCheck book fuel bits F holes X Y N = true)
    (h : St P X Y N) : False := by
  cases hp : parse book fuel bits with
  | none => simp only [packedCheck, hp, Bool.false_eq_true] at hcheck
  | some value =>
      obtain ⟨cert, rest⟩ := value
      simp only [packedCheck, hp, Bool.and_eq_true] at hcheck
      exact sound C F holes hholes cert X Y N hcheck.2 h

end Erdos1052GammaEncoded4096

namespace Erdos1052GammaEncoded4096
open Erdos1052Sole3FiveOddCertificate (Ctx St)
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def codebook : CodeTree := (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2566) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23046) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 651) (CodeTree.leaf 15370)) (CodeTree.leaf 30734))) (CodeTree.leaf 25606)) (CodeTree.branch (CodeTree.leaf 10260) (CodeTree.leaf 23042)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 3844) (CodeTree.leaf 21123)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 656) (CodeTree.leaf 21128)) (CodeTree.branch (CodeTree.leaf 143363) (CodeTree.branch (CodeTree.leaf 7687) (CodeTree.leaf 7812))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 17923) (CodeTree.leaf 25616)) (CodeTree.branch (CodeTree.leaf 32002) (CodeTree.leaf 42245))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 81946) (CodeTree.leaf 92171)) (CodeTree.branch (CodeTree.leaf 133127) (CodeTree.branch (CodeTree.leaf 1420) (CodeTree.leaf 2704))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 3206) (CodeTree.leaf 5767)) (CodeTree.branch (CodeTree.leaf 6532) (CodeTree.leaf 20503))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 25735) (CodeTree.leaf 33283)) (CodeTree.branch (CodeTree.leaf 40987) (CodeTree.leaf 42370)))) (CodeTree.leaf 20495)))) (CodeTree.leaf 30724)) (CodeTree.branch (CodeTree.leaf 2564) (CodeTree.leaf 10246))) (CodeTree.branch (CodeTree.leaf 1284) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51210) (CodeTree.branch (CodeTree.leaf 41606) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51333) (CodeTree.leaf 62722)) (CodeTree.branch (CodeTree.leaf 64003) (CodeTree.leaf 81944))) (CodeTree.leaf 133)))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1413) (CodeTree.leaf 10258)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5264) (CodeTree.leaf 12807)) (CodeTree.branch (CodeTree.leaf 46087) (CodeTree.leaf 51331))))) (CodeTree.branch (CodeTree.leaf 20494) (CodeTree.branch (CodeTree.leaf 3842) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 102410) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 84490) (CodeTree.leaf 122897)) (CodeTree.leaf 3846))) (CodeTree.leaf 3202)))))))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1286) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 652) (CodeTree.branch (CodeTree.leaf 1410) (CodeTree.branch (CodeTree.leaf 2567) (CodeTree.branch (CodeTree.leaf 772) (CodeTree.branch (CodeTree.leaf 8) (CodeTree.leaf 5122)))))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20492) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 12810) (CodeTree.leaf 15492)) (CodeTree.branch (CodeTree.leaf 82562) (CodeTree.branch (CodeTree.leaf 6530) (CodeTree.leaf 7689)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 7811) (CodeTree.leaf 10259)) (CodeTree.branch (CodeTree.leaf 15499) (CodeTree.leaf 20630))) (CodeTree.leaf 42246)))) (CodeTree.branch (CodeTree.leaf 2574) (CodeTree.leaf 7684))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15364) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 122885) (CodeTree.leaf 122896)) (CodeTree.leaf 5257)) (CodeTree.branch (CodeTree.leaf 15490) (CodeTree.leaf 20498))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23047) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 256004) (CodeTree.leaf 256007)) (CodeTree.branch (CodeTree.leaf 286722) (CodeTree.leaf 286729))) (CodeTree.leaf 777)) (CodeTree.leaf 258)) (CodeTree.leaf 11527))) (CodeTree.leaf 6406))) (CodeTree.leaf 770))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 46082) (CodeTree.branch (CodeTree.leaf 2690) (CodeTree.leaf 5762))) (CodeTree.leaf 25602))) (CodeTree.branch (CodeTree.leaf 644) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10253) (CodeTree.branch (CodeTree.leaf 1285) (CodeTree.leaf 5138))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23170) (CodeTree.leaf 84483)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30738) (CodeTree.leaf 30859)) (CodeTree.branch (CodeTree.leaf 128002) (CodeTree.branch (CodeTree.leaf 1418) (CodeTree.leaf 2584))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 3203) (CodeTree.leaf 5139)) (CodeTree.branch (CodeTree.leaf 5254) (CodeTree.leaf 5261))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 7694) (CodeTree.leaf 10370)) (CodeTree.branch (CodeTree.leaf 20501) (CodeTree.leaf 20626)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 41106) (CodeTree.leaf 51334)) (CodeTree.branch (CodeTree.leaf 61573) (CodeTree.leaf 66564))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 82566) (CodeTree.leaf 92163)) (CodeTree.branch (CodeTree.leaf 92292) (CodeTree.leaf 122889))))))) (CodeTree.branch (CodeTree.leaf 32) (CodeTree.leaf 12806))))))) (CodeTree.leaf 0)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 286726) (CodeTree.branch (CodeTree.leaf 1417) (CodeTree.leaf 1422))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2577) (CodeTree.leaf 2582)) (CodeTree.branch (CodeTree.leaf 3847) (CodeTree.leaf 5263)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 11529) (CodeTree.leaf 15501)) (CodeTree.branch (CodeTree.leaf 16002) (CodeTree.leaf 20616))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21251) (CodeTree.leaf 25734)) (CodeTree.branch (CodeTree.leaf 41111) (CodeTree.leaf 41610))))) (CodeTree.leaf 2571)) (CodeTree.branch (CodeTree.leaf 10262) (CodeTree.leaf 10380))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21126) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 46096) (CodeTree.leaf 61464)) (CodeTree.branch (CodeTree.leaf 71690) (CodeTree.leaf 81942))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 84489) (CodeTree.leaf 84491)) (CodeTree.branch (CodeTree.leaf 92169) (CodeTree.leaf 122904)))) (CodeTree.leaf 2563))) (CodeTree.leaf 20493))) (CodeTree.branch (CodeTree.leaf 647) (CodeTree.leaf 650))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 147) (CodeTree.branch (CodeTree.leaf 30725) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15369) (CodeTree.leaf 25609)) (CodeTree.branch (CodeTree.leaf 25730) (CodeTree.leaf 43528))))) (CodeTree.leaf 12802))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51209) (CodeTree.leaf 81940)) (CodeTree.branch (CodeTree.leaf 122894) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 123019) (CodeTree.leaf 164484)) (CodeTree.branch (CodeTree.leaf 166404) (CodeTree.leaf 174082))) (CodeTree.leaf 10885)))) (CodeTree.leaf 1294)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20496) (CodeTree.branch (CodeTree.leaf 23050) (CodeTree.leaf 92170))) (CodeTree.leaf 1296))) (CodeTree.leaf 25604)) (CodeTree.leaf 5126))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2562) (CodeTree.leaf 40980)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 12812) (CodeTree.leaf 20512)) (CodeTree.branch (CodeTree.leaf 21890) (CodeTree.leaf 25733))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30850) (CodeTree.leaf 30857)) (CodeTree.branch (CodeTree.leaf 46092) (CodeTree.leaf 51335)))) (CodeTree.branch (CodeTree.leaf 30727) (CodeTree.leaf 2696))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51212) (CodeTree.branch (CodeTree.leaf 776) (CodeTree.leaf 2578))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5763) (CodeTree.leaf 6403)) (CodeTree.branch (CodeTree.leaf 20620) (CodeTree.leaf 25607)))))) (CodeTree.leaf 642)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30722) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 12805) (CodeTree.leaf 15365)) (CodeTree.branch (CodeTree.leaf 46088) (CodeTree.branch (CodeTree.leaf 51214) (CodeTree.leaf 5142)))) (CodeTree.leaf 6402))) (CodeTree.leaf 1282)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 46084) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5125) (CodeTree.leaf 42243)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 46085) (CodeTree.leaf 66562)) (CodeTree.branch (CodeTree.leaf 92166) (CodeTree.branch (CodeTree.leaf 136) (CodeTree.leaf 653)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1922) (CodeTree.leaf 5259)) (CodeTree.branch (CodeTree.leaf 10376) (CodeTree.leaf 10381))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30851) (CodeTree.leaf 51216)) (CodeTree.branch (CodeTree.leaf 71685) (CodeTree.leaf 71686)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 83203) (CodeTree.leaf 87047)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 132) (CodeTree.leaf 2697)) (CodeTree.branch (CodeTree.leaf 10383) (CodeTree.leaf 11010)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15495) (CodeTree.leaf 20489)) (CodeTree.branch (CodeTree.leaf 20507) (CodeTree.leaf 23171))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 35848) (CodeTree.leaf 41105)) (CodeTree.branch (CodeTree.leaf 41605) (CodeTree.leaf 46210)))))) (CodeTree.leaf 51206))) (CodeTree.branch (CodeTree.leaf 10250) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 66567) (CodeTree.leaf 71689)) (CodeTree.branch (CodeTree.leaf 81952) (CodeTree.leaf 84488))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 87051) (CodeTree.leaf 92295)) (CodeTree.branch (CodeTree.leaf 143367) (CodeTree.leaf 143374)))) (CodeTree.leaf 645)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40977) (CodeTree.leaf 133122)) (CodeTree.leaf 2569))) (CodeTree.branch (CodeTree.leaf 10256) (CodeTree.branch (CodeTree.leaf 30723) (CodeTree.leaf 771)))))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2568) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51208) (CodeTree.branch (CodeTree.leaf 12808) (CodeTree.leaf 43523))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 46083) (CodeTree.branch (CodeTree.leaf 5258) (CodeTree.branch (CodeTree.leaf 5137) (CodeTree.leaf 11650)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30856) (CodeTree.leaf 42247)) (CodeTree.branch (CodeTree.leaf 42248) (CodeTree.leaf 102402))) (CodeTree.leaf 15374))))) (CodeTree.branch (CodeTree.leaf 20) (CodeTree.leaf 2570)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1287) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20624) (CodeTree.leaf 87044)) (CodeTree.leaf 25603))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 25612) (CodeTree.leaf 61456)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 286723) (CodeTree.leaf 260)) (CodeTree.leaf 1414)) (CodeTree.leaf 774)) (CodeTree.leaf 10244)) (CodeTree.branch (CodeTree.leaf 122886) (CodeTree.branch (CodeTree.leaf 12931) (CodeTree.leaf 30855)))))) (CodeTree.leaf 5128)) (CodeTree.branch (CodeTree.leaf 15366) (CodeTree.branch (CodeTree.leaf 12804) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40984) (CodeTree.leaf 92168)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2702) (CodeTree.leaf 3843)) (CodeTree.branch (CodeTree.leaf 5123) (CodeTree.leaf 10371)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15376) (CodeTree.leaf 15378)) (CodeTree.branch (CodeTree.leaf 17924) (CodeTree.leaf 25611))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 25615) (CodeTree.leaf 43650)) (CodeTree.branch (CodeTree.leaf 46093) (CodeTree.leaf 46211))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 92165) (CodeTree.leaf 102411)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1295) (CodeTree.leaf 1300)) (CodeTree.branch (CodeTree.leaf 1419) (CodeTree.leaf 2694)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2701) (CodeTree.leaf 5255)) (CodeTree.branch (CodeTree.leaf 7698) (CodeTree.leaf 7813))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 7816) (CodeTree.leaf 10263)) (CodeTree.branch (CodeTree.leaf 10267) (CodeTree.leaf 10272))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10382) (CodeTree.leaf 12814)) (CodeTree.branch (CodeTree.leaf 15497) (CodeTree.leaf 16643))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20632) (CodeTree.leaf 23051)) (CodeTree.branch (CodeTree.leaf 30737) (CodeTree.leaf 40978)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 41608) (CodeTree.leaf 46215)) (CodeTree.branch (CodeTree.leaf 51330) (CodeTree.leaf 66569))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 81937) (CodeTree.leaf 82567)) (CodeTree.branch (CodeTree.leaf 83207) (CodeTree.leaf 83210)))))))))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10252) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 84492) (CodeTree.leaf 92174)) (CodeTree.branch (CodeTree.leaf 112643) (CodeTree.leaf 122891))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 123022) (CodeTree.leaf 128006)) (CodeTree.branch (CodeTree.leaf 143364) (CodeTree.leaf 168964)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 655) (CodeTree.leaf 658)) (CodeTree.branch (CodeTree.leaf 780) (CodeTree.leaf 1297))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2581) (CodeTree.leaf 3330)) (CodeTree.branch (CodeTree.leaf 3972) (CodeTree.leaf 5768)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 6410) (CodeTree.leaf 7819)) (CodeTree.branch (CodeTree.leaf 8962) (CodeTree.leaf 10268))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10374) (CodeTree.leaf 11013)) (CodeTree.branch (CodeTree.leaf 12935) (CodeTree.leaf 20510)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20622) (CodeTree.leaf 20623)) (CodeTree.branch (CodeTree.leaf 21129) (CodeTree.leaf 21130))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21772) (CodeTree.leaf 23175)) (CodeTree.branch (CodeTree.leaf 30744) (CodeTree.leaf 30854)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 33284) (CodeTree.leaf 33289)) (CodeTree.branch (CodeTree.leaf 35972) (CodeTree.leaf 41112))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 41609) (CodeTree.leaf 41612)) (CodeTree.branch (CodeTree.leaf 42249) (CodeTree.leaf 42373))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51215) (CodeTree.leaf 51220)) (CodeTree.branch (CodeTree.leaf 56325) (CodeTree.leaf 56328))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 61472) (CodeTree.leaf 61581)) (CodeTree.branch (CodeTree.leaf 61583) (CodeTree.leaf 66566)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 71693) (CodeTree.leaf 81932)) (CodeTree.branch (CodeTree.leaf 81933) (CodeTree.leaf 82563))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 83205) (CodeTree.leaf 84494)) (CodeTree.branch (CodeTree.leaf 87049) (CodeTree.leaf 122902))))))) (CodeTree.branch (CodeTree.leaf 11523) (CodeTree.leaf 15372))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23043) (CodeTree.leaf 35842)) (CodeTree.leaf 42242)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5133) (CodeTree.leaf 51205)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 11525) (CodeTree.leaf 15493)) (CodeTree.branch (CodeTree.leaf 83204) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 123015) (CodeTree.leaf 123522)) (CodeTree.branch (CodeTree.leaf 124162) (CodeTree.leaf 128005))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 133125) (CodeTree.leaf 143369)) (CodeTree.branch (CodeTree.leaf 165124) (CodeTree.leaf 165127)))) (CodeTree.leaf 12809))))) (CodeTree.leaf 61446)) (CodeTree.leaf 1292)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20486) (CodeTree.leaf 20504)) (CodeTree.branch (CodeTree.leaf 21763) (CodeTree.leaf 61450))) (CodeTree.leaf 11522)) (CodeTree.branch (CodeTree.leaf 21762) (CodeTree.branch (CodeTree.leaf 10882) (CodeTree.branch (CodeTree.leaf 5131) (CodeTree.leaf 25610))))) (CodeTree.branch (CodeTree.leaf 20500) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10247) (CodeTree.leaf 10886)) (CodeTree.branch (CodeTree.leaf 61460) (CodeTree.leaf 71684))) (CodeTree.leaf 61452)) (CodeTree.leaf 51204)))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15362) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21125) (CodeTree.leaf 43525)) (CodeTree.branch (CodeTree.leaf 84486) (CodeTree.leaf 143366))) (CodeTree.leaf 41604)) (CodeTree.leaf 25608)) (CodeTree.leaf 5134))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15363) (CodeTree.branch (CodeTree.leaf 12930) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 166402) (CodeTree.leaf 168962)) (CodeTree.branch (CodeTree.leaf 245776) (CodeTree.leaf 250882))) (CodeTree.leaf 5135)) (CodeTree.leaf 6405)))) (CodeTree.branch (CodeTree.leaf 649) (CodeTree.leaf 71682))) (CodeTree.branch (CodeTree.leaf 5124) (CodeTree.leaf 5140))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5127) (CodeTree.branch (CodeTree.leaf 5253) (CodeTree.leaf 10257))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40975) (CodeTree.leaf 46089)) (CodeTree.branch (CodeTree.leaf 46094) (CodeTree.branch (CodeTree.leaf 5765) (CodeTree.leaf 10379)))) (CodeTree.leaf 23048))) (CodeTree.leaf 18))))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 646) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 61444) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21769) (CodeTree.leaf 40970)) (CodeTree.branch (CodeTree.leaf 41110) (CodeTree.leaf 61455))) (CodeTree.leaf 773)) (CodeTree.leaf 1283))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40972) (CodeTree.leaf 40974)) (CodeTree.leaf 1412)) (CodeTree.leaf 20506))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2565) (CodeTree.leaf 5129)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 61577) (CodeTree.leaf 71687)) (CodeTree.leaf 140)) (CodeTree.leaf 1411)) (CodeTree.leaf 12803))) (CodeTree.leaf 10248)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 25605) (CodeTree.branch (CodeTree.leaf 5250) (CodeTree.leaf 30852))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 87042) (CodeTree.branch (CodeTree.leaf 21765) (CodeTree.leaf 35846))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40992) (CodeTree.leaf 102408)) (CodeTree.leaf 654)))) (CodeTree.branch (CodeTree.leaf 61442) (CodeTree.leaf 61448))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 11524) (CodeTree.branch (CodeTree.leaf 40986) (CodeTree.branch (CodeTree.leaf 20502) (CodeTree.leaf 30736)))) (CodeTree.leaf 648))) (CodeTree.branch (CodeTree.leaf 30726) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 84482) (CodeTree.leaf 30729)) (CodeTree.leaf 11526)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 84484) (CodeTree.branch (CodeTree.leaf 11528) (CodeTree.leaf 61575))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 82564) (CodeTree.leaf 87048)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1293) (CodeTree.leaf 1298)) (CodeTree.branch (CodeTree.leaf 2695) (CodeTree.leaf 2699)))))) (CodeTree.leaf 1290)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5262) (CodeTree.leaf 6407)) (CodeTree.branch (CodeTree.leaf 7690) (CodeTree.leaf 7814))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15371) (CodeTree.leaf 61458)) (CodeTree.branch (CodeTree.leaf 64002) (CodeTree.leaf 66563)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 87050) (CodeTree.branch (CodeTree.leaf 5890) (CodeTree.leaf 6531))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10375) (CodeTree.leaf 10390)) (CodeTree.branch (CodeTree.leaf 12811) (CodeTree.leaf 12933)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20484) (CodeTree.leaf 20499)) (CodeTree.branch (CodeTree.leaf 21250) (CodeTree.leaf 21891))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 25613) (CodeTree.leaf 30735)) (CodeTree.branch (CodeTree.leaf 40968) (CodeTree.leaf 40976)))))) (CodeTree.leaf 643)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40983) (CodeTree.leaf 41101)) (CodeTree.branch (CodeTree.leaf 46091) (CodeTree.leaf 56323))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 61572) (CodeTree.leaf 61576)) (CodeTree.branch (CodeTree.leaf 66565) (CodeTree.leaf 83208)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 87172) (CodeTree.leaf 102414)) (CodeTree.branch (CodeTree.leaf 122882) (CodeTree.leaf 122895))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 125442) (CodeTree.leaf 128004)) (CodeTree.branch (CodeTree.leaf 133123) (CodeTree.leaf 133126))))) (CodeTree.branch (CodeTree.leaf 135) (CodeTree.leaf 1289))) (CodeTree.leaf 46086))) (CodeTree.branch (CodeTree.leaf 30728) (CodeTree.branch (CodeTree.leaf 20490) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51203) (CodeTree.leaf 61453)) (CodeTree.branch (CodeTree.leaf 5260) (CodeTree.leaf 10251)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 41603) (CodeTree.leaf 61447)) (CodeTree.branch (CodeTree.leaf 102406) (CodeTree.branch (CodeTree.leaf 2698) (CodeTree.leaf 20625)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21127) (CodeTree.leaf 21767)) (CodeTree.branch (CodeTree.leaf 102405) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 266242) (CodeTree.branch (CodeTree.leaf 256002) (CodeTree.leaf 131))) (CodeTree.leaf 775)))) (CodeTree.leaf 30730))) (CodeTree.branch (CodeTree.leaf 43524) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1291) (CodeTree.leaf 2693)) (CodeTree.branch (CodeTree.leaf 5144) (CodeTree.leaf 5146))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 17922) (CodeTree.leaf 92164)) (CodeTree.leaf 20488)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2580) (CodeTree.leaf 10883)) (CodeTree.branch (CodeTree.leaf 21768) (CodeTree.leaf 33282)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5251) (CodeTree.leaf 7685)) (CodeTree.branch (CodeTree.leaf 15491) (CodeTree.leaf 25614))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30853) (CodeTree.leaf 102412)) (CodeTree.branch (CodeTree.leaf 122900) (CodeTree.leaf 143362)))) (CodeTree.leaf 30732))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2700) (CodeTree.leaf 10373)) (CodeTree.branch (CodeTree.leaf 10887) (CodeTree.leaf 16642))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20487) (CodeTree.leaf 43534)) (CodeTree.branch (CodeTree.leaf 46212) (CodeTree.leaf 83206)))) (CodeTree.leaf 2692)) (CodeTree.branch (CodeTree.leaf 10884) (CodeTree.branch (CodeTree.leaf 5764) (CodeTree.leaf 7688)))) (CodeTree.leaf 23044)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5136) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23045) (CodeTree.leaf 15367)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2691) (CodeTree.leaf 7810)) (CodeTree.branch (CodeTree.leaf 20621) (CodeTree.leaf 51207))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 61451) (CodeTree.leaf 102404)) (CodeTree.branch (CodeTree.leaf 122884) (CodeTree.leaf 122892))) (CodeTree.leaf 14)) (CodeTree.branch (CodeTree.leaf 61445) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 122898) (CodeTree.branch (CodeTree.leaf 84487) (CodeTree.leaf 1415))) (CodeTree.leaf 7683)))))) (CodeTree.branch (CodeTree.leaf 5130) (CodeTree.branch (CodeTree.leaf 10254) (CodeTree.branch (CodeTree.leaf 7686) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10249) (CodeTree.leaf 71683)) (CodeTree.leaf 43526))))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1288) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20497) (CodeTree.leaf 83202)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10385) (CodeTree.leaf 35844)) (CodeTree.branch (CodeTree.leaf 51332) (CodeTree.leaf 61449)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 6408) (CodeTree.leaf 10372)) (CodeTree.branch (CodeTree.leaf 10377) (CodeTree.leaf 10888))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 11530) (CodeTree.leaf 15496)) (CodeTree.branch (CodeTree.leaf 20491) (CodeTree.leaf 21770)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23052) (CodeTree.leaf 35845)) (CodeTree.branch (CodeTree.leaf 43529) (CodeTree.leaf 61443))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 71688) (CodeTree.leaf 102407)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5265) (CodeTree.leaf 7692)) (CodeTree.branch (CodeTree.leaf 12936) (CodeTree.leaf 15494)))))))) (CodeTree.leaf 2572)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 17926) (CodeTree.leaf 20631)) (CodeTree.branch (CodeTree.leaf 23054) (CodeTree.leaf 23172))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 25736) (CodeTree.leaf 28162)) (CodeTree.branch (CodeTree.leaf 43532) (CodeTree.leaf 51336)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 56322) (CodeTree.leaf 61457)) (CodeTree.branch (CodeTree.leaf 61582) (CodeTree.leaf 64004))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 71811) (CodeTree.leaf 87052)) (CodeTree.branch (CodeTree.leaf 102535) (CodeTree.leaf 122890))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 778) (CodeTree.leaf 1421)) (CodeTree.branch (CodeTree.leaf 2575) (CodeTree.leaf 2586))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 3845) (CodeTree.leaf 11531)) (CodeTree.branch (CodeTree.leaf 11651) (CodeTree.leaf 11652)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 12815) (CodeTree.leaf 12934)) (CodeTree.branch (CodeTree.leaf 18053) (CodeTree.leaf 20618))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21892) (CodeTree.leaf 23173)) (CodeTree.branch (CodeTree.leaf 25738) (CodeTree.leaf 30740))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 32003) (CodeTree.leaf 35847)) (CodeTree.branch (CodeTree.leaf 41100) (CodeTree.leaf 43651))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 43653) (CodeTree.leaf 53762)) (CodeTree.branch (CodeTree.leaf 66568) (CodeTree.leaf 71694)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 81935) (CodeTree.leaf 82568)) (CodeTree.branch (CodeTree.leaf 92167) (CodeTree.leaf 128003))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 153602) (CodeTree.branch (CodeTree.leaf 4) (CodeTree.leaf 167))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1923) (CodeTree.leaf 2705)) (CodeTree.branch (CodeTree.leaf 2818) (CodeTree.leaf 3971)))))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 3974) (CodeTree.leaf 5143)) (CodeTree.branch (CodeTree.leaf 5266) (CodeTree.leaf 5268))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5269) (CodeTree.leaf 5270)) (CodeTree.branch (CodeTree.leaf 6409) (CodeTree.leaf 6536)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 7691) (CodeTree.leaf 7693)) (CodeTree.branch (CodeTree.leaf 7696) (CodeTree.leaf 7699))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 7820) (CodeTree.leaf 8964)) (CodeTree.branch (CodeTree.leaf 10261) (CodeTree.leaf 10270))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10396) (CodeTree.leaf 10889)) (CodeTree.branch (CodeTree.leaf 10890) (CodeTree.leaf 11656))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 12813) (CodeTree.leaf 12816)) (CodeTree.branch (CodeTree.leaf 12940) (CodeTree.leaf 14082)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15375) (CodeTree.leaf 15505)) (CodeTree.branch (CodeTree.leaf 20485) (CodeTree.leaf 21131))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21253) (CodeTree.leaf 21771)) (CodeTree.branch (CodeTree.leaf 21893) (CodeTree.leaf 26882)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 28163) (CodeTree.leaf 28168)) (CodeTree.branch (CodeTree.leaf 30741) (CodeTree.leaf 30742))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30748) (CodeTree.leaf 30858)) (CodeTree.branch (CodeTree.leaf 31362) (CodeTree.leaf 31363)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 33286) (CodeTree.leaf 33290)) (CodeTree.branch (CodeTree.leaf 35850) (CodeTree.leaf 35852))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 35853) (CodeTree.leaf 42252)) (CodeTree.branch (CodeTree.leaf 42253) (CodeTree.leaf 42254))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 43533) (CodeTree.leaf 43536)) (CodeTree.branch (CodeTree.leaf 43652) (CodeTree.leaf 48648))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51224) (CodeTree.leaf 56324)) (CodeTree.branch (CodeTree.leaf 61574) (CodeTree.leaf 62724)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 71691) (CodeTree.leaf 71692)) (CodeTree.branch (CodeTree.leaf 81934) (CodeTree.leaf 82565))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 83209) (CodeTree.leaf 83211)) (CodeTree.branch (CodeTree.leaf 83212) (CodeTree.leaf 83214))))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 87054) (CodeTree.leaf 92172)) (CodeTree.branch (CodeTree.leaf 102413) (CodeTree.leaf 102420))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 122893) (CodeTree.leaf 123021)) (CodeTree.branch (CodeTree.leaf 133130) (CodeTree.leaf 143365)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 143492) (CodeTree.leaf 166406)) (CodeTree.branch (CodeTree.leaf 166407) (CodeTree.leaf 168967))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 168970) (CodeTree.leaf 168972)) (CodeTree.branch (CodeTree.leaf 174084) (CodeTree.leaf 174091))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 184331) (CodeTree.leaf 184334)) (CodeTree.branch (CodeTree.leaf 204811) (CodeTree.leaf 245764))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 245778) (CodeTree.leaf 245780)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 660) (CodeTree.leaf 779)) (CodeTree.branch (CodeTree.leaf 1301) (CodeTree.leaf 1302))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1424) (CodeTree.leaf 1425)) (CodeTree.branch (CodeTree.leaf 1924) (CodeTree.leaf 1926))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2706) (CodeTree.leaf 2708)) (CodeTree.branch (CodeTree.leaf 3205) (CodeTree.leaf 3208)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 3332) (CodeTree.leaf 3849)) (CodeTree.branch (CodeTree.leaf 3850) (CodeTree.leaf 5145))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5152) (CodeTree.leaf 5892)) (CodeTree.branch (CodeTree.leaf 6412) (CodeTree.leaf 6414))))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 6533) (CodeTree.leaf 6534)) (CodeTree.branch (CodeTree.leaf 7042) (CodeTree.leaf 7704))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 8322) (CodeTree.leaf 8963)) (CodeTree.branch (CodeTree.leaf 8965) (CodeTree.leaf 10242)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10265) (CodeTree.leaf 10393)) (CodeTree.branch (CodeTree.leaf 10891) (CodeTree.leaf 11011))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 11012) (CodeTree.leaf 11653)) (CodeTree.branch (CodeTree.leaf 11654) (CodeTree.leaf 12938))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 14083) (CodeTree.leaf 15377)) (CodeTree.branch (CodeTree.leaf 15379) (CodeTree.leaf 15380))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15384) (CodeTree.leaf 15500)) (CodeTree.branch (CodeTree.leaf 15502) (CodeTree.leaf 17927)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20613) (CodeTree.leaf 20627)) (CodeTree.branch (CodeTree.leaf 20635) (CodeTree.leaf 21252))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23055) (CodeTree.leaf 23056)) (CodeTree.branch (CodeTree.leaf 23067) (CodeTree.leaf 23174)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 24323) (CodeTree.leaf 24327)) (CodeTree.branch (CodeTree.leaf 25617) (CodeTree.leaf 25618))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 25743) (CodeTree.leaf 26242)) (CodeTree.branch (CodeTree.leaf 26246) (CodeTree.leaf 26884)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 28164) (CodeTree.leaf 30739)) (CodeTree.branch (CodeTree.leaf 30861) (CodeTree.leaf 30863))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30865) (CodeTree.leaf 31364)) (CodeTree.branch (CodeTree.leaf 32004) (CodeTree.leaf 33285))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 33288) (CodeTree.leaf 35849)) (CodeTree.branch (CodeTree.leaf 35970) (CodeTree.leaf 40971))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40990) (CodeTree.leaf 40993)) (CodeTree.branch (CodeTree.leaf 42371) (CodeTree.leaf 43531)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 43535) (CodeTree.leaf 43539)) (CodeTree.branch (CodeTree.leaf 46098) (CodeTree.leaf 46213))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 46216) (CodeTree.leaf 47362)) (CodeTree.branch (CodeTree.leaf 48642) (CodeTree.leaf 51338)))))))))) (CodeTree.leaf 7682)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21766) (CodeTree.leaf 61454)) (CodeTree.leaf 43522)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40973) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51842) (CodeTree.leaf 61462)) (CodeTree.branch (CodeTree.leaf 61468) (CodeTree.leaf 62082))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 62084) (CodeTree.leaf 62088)) (CodeTree.branch (CodeTree.leaf 62723) (CodeTree.leaf 62728)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 66570) (CodeTree.leaf 71812)) (CodeTree.branch (CodeTree.leaf 76802) (CodeTree.leaf 82570))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 82690) (CodeTree.leaf 84485)) (CodeTree.branch (CodeTree.leaf 87045) (CodeTree.leaf 87053))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 87055) (CodeTree.leaf 87056)) (CodeTree.branch (CodeTree.leaf 92182) (CodeTree.leaf 97283))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 103682) (CodeTree.leaf 104962)) (CodeTree.branch (CodeTree.leaf 104964) (CodeTree.leaf 107522)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 112646) (CodeTree.leaf 112649)) (CodeTree.branch (CodeTree.leaf 124163) (CodeTree.leaf 125443))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 125446) (CodeTree.leaf 128007)) (CodeTree.branch (CodeTree.leaf 143370) (CodeTree.leaf 163866)))))) (CodeTree.leaf 10245))) (CodeTree.leaf 6404)) (CodeTree.branch (CodeTree.leaf 10264) (CodeTree.leaf 21124)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5256) (CodeTree.leaf 46090)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 12932) (CodeTree.leaf 25731)) (CodeTree.branch (CodeTree.leaf 25732) (CodeTree.leaf 102416)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 122888) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 165122) (CodeTree.leaf 165126)) (CodeTree.branch (CodeTree.leaf 166405) (CodeTree.leaf 168971))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 168974) (CodeTree.leaf 174088)) (CodeTree.branch (CodeTree.leaf 174092) (CodeTree.leaf 184330)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 184332) (CodeTree.leaf 204804)) (CodeTree.branch (CodeTree.leaf 204810) (CodeTree.leaf 204814))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 204816) (CodeTree.leaf 225283)) (CodeTree.branch (CodeTree.leaf 245772) (CodeTree.leaf 245774))))) (CodeTree.leaf 3204))) (CodeTree.leaf 30733)) (CodeTree.leaf 42244))) (CodeTree.branch (CodeTree.leaf 21122) (CodeTree.leaf 163))) (CodeTree.leaf 5132)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10266) (CodeTree.leaf 41602)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1416) (CodeTree.leaf 51211)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 43530) (CodeTree.leaf 61579)) (CodeTree.branch (CodeTree.leaf 92162) (CodeTree.branch (CodeTree.leaf 10386) (CodeTree.leaf 15373)))))) (CodeTree.branch (CodeTree.leaf 21764) (CodeTree.leaf 51202))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23049) (CodeTree.leaf 30731)) (CodeTree.branch (CodeTree.leaf 40982) (CodeTree.leaf 41607))) (CodeTree.leaf 10255)) (CodeTree.branch (CodeTree.leaf 10384) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 42250) (CodeTree.leaf 51213)) (CodeTree.leaf 2573)))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5252) (CodeTree.branch (CodeTree.leaf 10378) (CodeTree.leaf 35843))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 43527) (CodeTree.leaf 87043)) (CodeTree.branch (CodeTree.leaf 87046) (CodeTree.branch (CodeTree.leaf 133124) (CodeTree.leaf 5766)))))) (CodeTree.branch (CodeTree.leaf 2576) (CodeTree.leaf 15368))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def factors : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,53,47,59,79,61,97,73,67,83,71,113,107,131,89,151,101,103,167,109,127,157,173,163,139,149,181,211,283,137,197,313,269,223,233,179,191,281,229,227,271,563,199,251,277,239,193,307,379,317,241,293,373,311,331,257,367,347,349,409,821,419,337,509,449,401,389,677,383,647,557,541,443,709,263,457,467,421,479,569,941,397,487,353,491,359,653,673,503,829,577,761,619,431,839,1013,641,751,683,463,1187,461,1877,631,743,439,1129,433,739,1289,719,997,1123,1571,887,1063,857,991,1681,1033,547,983,2153,607,661,659,3529,523,1153,2633,521,499,919,593,1201,643,617,1777,1171,1151,937,1447,1607,1109,3149,1091,1237,1051,1021,1493,859,1823,773,1367,1319,2543,1307,1223,1103,1381,1867,947,3571,571,1087,1499,811,1733,971,883,877,1277,10909,1009,3361,787,1321,587,809,733,769,613,853,967,1543,1019,2099,863,2551,1931,1531,2137,5669,1987,2609,4603,3779,1511,7949,1031,1283,701,1451,1423,2011,2053,4591,11071,2683,827,3391,599,3137,2531,2503,1097,4889,1567,3557,1811,1789,4241,5051,7817,2969,2017,727,1723,1399,1217,1213,5969,3673,4507,881,1721,7247,6101,3023,7829,9403,6199,3299,5059,2207,3931,1483,3079,1627,3869,2251,11183,1453,2111,2113,1409,1487,2579,2389,2887,2351,911,2339,3109,1889,1093,1609,2803,1429,1901,2789,13841,2287,2663,601,2357,1373,1693,2341,3389,929,1873,1291,1847,2213,1667,7741,1747,2267,2081,2293,10357,8321,4253,7213,1783,1549,3067,3623,823,2953,6571,3271,1663,1061,5003,3163,2677,1621,5197,953,46141,3569,4271,3019,1601,1699,6089,2069,3517,6091,9007,2699,1999,2767,2437,2939,37831,1933,4219,2243,5693,1117,10993,4987,2971,5371,8629,5879,4217,2617,3889,4999,6229,17957,104347,1583,6689,16381,6971,12899,10331,1973,4243,14639,5237,6113,797,3313,2273,8123,2749,1039,9263,1361,1669,1951,6803,1759,2027,20333,10513,2129,4817,1523,3727,3127,29959,12619,6599,10939,2269,2879,3259,9857,757,9901,12241,5623,6197,3461,2063,1279,17359,2963,14387,9173,12659,5527,5671,2707,7193,3701,7349,12433,11251,4723,977,8297,1801,2477,3631,17291,3037,3929,7129,2447,3217,10159,2689,7879,8737,2801,7681,2161,3089,1697,5923,3511,6827,5737,19801,8627,72313,2473,106397,1439,9377,77863,2659,15083,6361,10867,15131,32233,1259,12809,2837,19991,4289,70901,2237,14327,691,1249,3767,1297,5779,7237,110023,6247,1597,11887,2309,3181,10691,2671,6563,4423,4099,1741,22577,12907,22739,3671,1753,6133,3257,4871,3677,6427,1303,8467,2687,6421,8233,5987,2621,7559,39503,4993,3301,1979,3119,6869,8501,9167,3541,3307,11701,4937,5351,4049,3911,15661,1997,907,2777,7591,3011,3499,1301,6451,3659,3547,13381,1181,9001,3877,9949,16693,1163,15349,6131,1229,4307,8923,6397,1613,1831,3329,4327,40591,3919,9293,3539,1553,8941,33601,23879,21407,36857,2297,13043,12347,3583,31883,1709,12757,6221,2039,20323,1879,102061,2029,3373,20897,3469,14447,40993,64811,16649,25799,5113,4451,93179,28627,439063,9241,71719,1427,3167,725723,241807,958289,513053,13291,326449,90703,196579,1027003,197341,18041,20921,24169,8221,40357,255847,80513,468371,17729,519427,65437,58439,258443,24109,18583,857419,92369,75937,33773,127033,66587,2861,42821,6277,210437,3719,5483,50459,11633,596707,43661,159407,23227,58741,107881,2372141,36979,2851,212671,3821,2393,25097,9967,13729,114769,72053,194309,194989,27617,5701,9619,11351,421559,12449,402559,10243,32203,18719,577007,559201,716173,122011,107057,22073,35107,9479,9133,4691,3457,4001,50423,8831,8363,21841,149867,66499,28867,53173,8237,4159,303529,28961,13217,5023,7013,99497,5399,172969,4597,4877,5179,55813,7481,7057,60737,27103,5647,85037,48341,45659,13199,58549,97973,7151,8677,27239,39779,41687,125743,213589,8669,6163,1433,30829,7937,26849,700751,44843,2311333,31013,1389587,16349,14633,1657,16139,386303,172259,7187,196171,195281,9719,47387,145687,6343,113089,287801,4127,598487,1579051,390211,76283,6389,59567,4261,114901,267727,1871447,1861,117353,8107219,11621,13093,77617,16223,16883,4673,23917,4153,16069,4951,10139,11813,18427,12437,76387,11003,21227,4991303,13187,3041,5147,3559,82699,101483,287219,472541,17837,32423,2557,66697,3169,11321,752299,704303,25939,8017,3463,22147,236507,227569,2719,3881,12697,4909,78191,348731,9791,280373,7867,38639,3229,24337,184879,21997,5119,96289,51839,1801913,135617,2203,30097,141443,28031,16067,16799,24413,12823,6521,9811,20359,234463,15443,1212121,46489,18379,63391,15551,188273,230353,20879,2927,7669,51349,104119,24181,2239,3851,4621,28771,382253,9461,13963,29851,24821,12037,88747,19571,3413,13619,28591,26489,36709,9199,50817757,8009,7811,3643,38651,39181,6733,77471,10333,8821,2087,55243,65269,1185697,14891,19301,446123,2833,2684611,10133,28597,75917,73061,79159,4561,426193,11347909,93893,15991,18401,12868027,18947,6761,1913,17609,2198003,675187,127597,523793,55163,22613,182803,80527,99089,145177,11393,4457,24023,42643,74887,6011,1076297,72221,544171,177091,4643,2417,73523,70667,173267,11437,80447,13171,49739,147229,332467,13789,288853,42509,47857,182239,7333,38327,78203,2207017,9029,14009,3251,25469,80683,6607,198571,9721,26561,10009,2347,15601,7351,21157,7759,16603,2549,10663,8219,23537,21023,72953,6857,38047,4363,3923,5309,158017,80909,1742249,1457419,56671,378823,2539,4441,245899,35797,11119,2819,180751,96527,3433,623221,27793,122131,64717,29423,16451,117731,38449,42461,11959,182027,5107,10837,2383,7877,4549,47293,170123,36319,43013,20549,89491,3761,41243,27917,5087,3847,3833,13553,94613,24419,3798107,208213,224131,134339,387853,3331,13177,606311,118799,2741,6313,47148307,4463,8329,29153,8089,11471,3527,35879,73277,19717,16561,892439,156371,32839,6203,1430279,119653,284413,89273,3337777,4337,9103,4073,7019,15173,26189,11069,207497,5749,11597,4733,207811,8273,10937,89527,44101,27138301,19458107,2617067,18713,3175591,13367,3623821,13331,244753,4177,81071,537001,99793,12683863,21304891,40801,6299,1279661,2467,15277,1312093,816401,24671,10321,361223,40093,8263,153269,78157,201491,14281,16763,11681,12917,10949,60337,30011,8707,18517,28069,12301,9277,303469,6961,17231,10979,11987,292661,17387,84463,2441,59729,37783,453571,22201,9497,7253,376793,372943,923453,32141,58271,6959,3061,7069,13997,225263,1029481,32299,1811683,26227,191071,254489,211969,1192417,31469,13261,370571,15331,1049,211663,5813,1238771,1457891,11467,8191,195479,41947,23563,51169,400739,4447,13691,245591,100769,20399,4481,6997057,15731,125107,150779,317197,9349,16703,4229,38279,8039,12539,54979,81343,554923,2481851,27449,5689,16273,1619,54101,9281,24077,58733,9551,9623,94837,37699,9109,116969,5233,65899,7181,11093,35747,12997,30029,2600453,3863,40063,5939,4013,158129,27647,68389,10099,7517,44917,39241,2131,146743,4799,43711,9817,36793,109537,19379,34883,18587,3359,2141,11047,22699,36307,1559,18131,14411,4021,24421,17539,13207,14057,199877,18223,9787,196663,49789,3739,13921,19813,57571,108803,41759,354479,104311,13667,194101,1833157,4099517,172517,4679,81841,20509,2843,19501,26177,15451,41357,597187,93103,38377,31387,102533,16453,1074299,192601,34231,3491,2784871,77659,3253,29311,7331,3449,115259,4651,5639,79433,66467,426311,6529,1564363,21613,69557,6151,44273,2377,245527,49787,155377,28979,10501,130469,19237,186859,17093,36973,30431,2658203,34651,3733,2647,4057,18371,8563,8927,7703,9907,111871,14533,6493,95189,2472227,8311,92683,50441,3917,2371,3386857,1238921,14549,4903,56210591,2116651,38611,198277,22367,4259,36877,8389,42043,38543,426077,25747,49363,31019,21323,1090613,2065429,152791,30931,7873,2423,24229,33127,26021,3607,5867,63421,12979,55667,136739,26683,13613,242483,40693,26017,10667,53693,21937,21433,142591,111577,40177,33391,100361,14081,6047,2143,29297,10337,32309,188983,4339,22937,75781,220543,16937,86263,22973,3691,19997,10223,4201,29759,13931,9851,1489,83857,58099,109609,9689,305593,143999,39341,357083,888157,142433,101627,434459,10643483,12479,62539,58073,524047,19427,245983,42403,3209,7951,12161,15347,553193,30089,4397,1143193,16447,36947,44179,379087,44089,46811,148303,9431,473953,76949,118163,1471,57367,52009,25147,14983,26893,14369,6547,6271,93239,12713,10589,59671,5591,14759,53549,5081,19609,25573,59159,181943,39239,747463,29287,7477,273181,6841,28123,139267,35363,12373,66089,580529,62299,6791,100999,136751,58189,37139,1671437,2209853,1481,7121,21193,2711,2221,50129,6793,273929,64927,23869,3343,597781,139949,22093,585551,47059,43133,172607,8779,109819,3581,56053,107981,3637,24989,70373,9397,21821,5171,443867,3221,35023,67189,723263,317771,22921,1396819,14879,6577,727241,8623,21061,4973,89519,12959,173431,3518413,495589,26627,7757,12022303,5416303,2441809,543637,304961,14946797,5347,224633,160639,629143,94021,165367,5857,25943,12391,1993,16103,12263,14767,11131,188677,100343,6691,26993,4513,4297,159779,113279,757291,8243,5839,504677,10079,94151,27739,92639,17431,8269,12071,9437,55949,9283,6217,36017,12473,12569,51353,16477,5413,188311,5431,15439,4027,17389,12547,4493,95723,421501,33721,39521,24767,2399,6121,40699,6553,7541,37379,5437,4919,79697,4129,6863,89293,6673,22159,7027,24517,72481,36313,13469,12583,48299,2797,9539,267199,114599,126547,112691,6373,18553,23081,8819,2521,26879,116141,109097,17191,14713,34513,14813,31271,290141,5333,158663,2601817,264553,816691,2083,169843,5573471,13241,19447,54181,8807,17317,7699,5717,37199,2729,6269,64279,64499,14071,1025029,440651,420191,342569,130769,38851,12781,189353,21871,334861,11927,7657613,560137,32801,5827,10889,51203,71261,162709,927541,7547,12853,857431,1104119,22079,389927,175811,600239,55889,134047,1700269,37633,6581,41491,54367,5303,8641,53149,104971,27953,129527,67559,20231,15541,8069,1949,49823,53197,3203,7489,69539,22109,9209,115553,64301,24907,3001,163811,68743,121351,36187,1069,25037,35753,2731,5507,1871,4091,102539,28547,401839,41941,987809,235747,39047,5323,28409,406037,223759,665747,2167519,3467,6829,5903,1046849,9679,23549,140831,18217,29429,28163,594899,11833,74959,22441,219649,6653,8429,43499,22247,5443,10487,18521,40361,5279,12829,8377,784313,5227,193811,3943,225629,6737,81749,224629,15497,44483,167329,42293,281033,373777,10399,4759,181609,17747,3947,2713,8837,43607,58693,134867,8521,20357,1459,2179,6659,618757,3769,632447,29473,98143,250673,14783,33613,8419,5189,2693]
private def x0 : List ℕ := [541,271,43,37,19,17,13,11,7,5]
private def y0 : List ℕ := [3181,1663,1117,127,103,73,67,3,31,61]
private def z0 : ℕ := 330945387404206985293906681195697760022480050966886704192691656895541265109209259516576309763944119258653528371260759286158773827766006684017384574498302085065863881286865600047939738861067495281919962712493829288361070047330866331865350526752215217804513515405640856309363443620259921263090836450707042831594714536458481345956514890904261395060173135596687699446655926655912015688159100863673642482579670024693454781380331736977667979784595499366843546689671550196379689674367827779442990203979556037039690330541768180906154738630096895859909390741159338515328550768300738915501066855743192784466047594250732615796169376041320165993740367234719111498225523543894683666118987689597600706303394693882145338027912267796278615207085625904585143148777754785626542036613159083069062682772744871698516057430040941676651639452955035789823925064073114036074767791741496525608793801389495408815661836441235848903965119766069551773721827950554155689909107743454938138709834216540932976925332588864407255466273084660491285614770218330880866198515841745316906164570254804479837910030254623602283008454157980543037342165493309812446398321278275346111777636994567832360781368086830954400972923817822216100102868098090873664249822146115540990918176041030449084657729998033656776972590256146371562596422833650612816007496720641930642180572945930465868248352426609514888914448980390447705071132035941962513779766742023604422930674107363855904576936474133989961700141922172896579451798954337956826577342565557850906862777513584600734372664660083120624761451140094995785717225675789730234057608039376690606481834336005614123341698557882789929872144771001112823756614077597630813579648787039764
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c0 : packedCheck codebook 256 z0 factors [] x0 y0 3847 = true := by decide +kernel
private theorem k0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x0 y0 3847 → False := by
  apply packed_sound C codebook 256 z0 factors [] ?_ x0 y0 3847 c0
  intro X Y N hh
  simp at hh
private def x1 : List ℕ := [33554167,4194271,1048573,524287,262111,210943,131071,8191,541,271,103,73,37,19,17,13,11,7,5]
private def y1 : List ℕ := [30797677,27803071,9281491,4431871,3289087,1737691,524221,149503,69247,18127,16381,13183,9343,4327,823,127,67,43,3,31,61]
private def z1 : ℕ := 40557376516931025728007070572330675757904160861149258592775128218330155457951684635843244139772331205239778307568787831564741832475704218802836819078791403731090298032853894282391744604709751688742551518812161642151820187948292099440454666194190123195273824872095215888045212492625394795635349967295112415777231053267450486945210106837064147693152035640329085382103511283709725654736292403785534615220338178317977467301733826128368116998795003958764873809477634961806154394667203966525158864543170962475675767977817972242941154613776920077490052063152453677843744122681324873905338621525882688633651868715127282380525035054986691712799654004789098252056867091105281499780985953951858528242852452904090843133039881117662805867574470160848167710806993362045498102652625878503706492874505511393264447924448377815602011452026546599010614965693979289673441350664839175539395442291679336316953661178753338365968266081440645435279445380873833006251857082189230028007792545521681803882744781802649248730805189503487463851337996690051564058855536678601945278485575568484084057732713934609485377012784582685154433971060292548549704004070942680233427333768786422041686167461001063637656554427743679976939867518462734490598213802965614382900358750293102153554607418199482176316808020049173361442380833240825942941008934949986508331988282071515203462120907134338981030722654640713937739719869890323021728592113197490604335082380209141526115675110146278510249771787598378908800146268955458081768936835482561672473963904651299830132070157514531111291598667812445135015639919163660119145263895073081801612759401842414559133262460371338240942773370829230888645653202250940701893117534768474019959259853947684484
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c1 : packedCheck codebook 256 z1 factors [] x1 y1 37125967 = true := by decide +kernel
private theorem k1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1 y1 37125967 → False := by
  apply packed_sound C codebook 256 z1 factors [] ?_ x1 y1 37125967 c1
  intro X Y N hh
  simp at hh
private def x2 : List ℕ := [262111,210943,131071,8191,541,271,103,73,37,19,17,13,11,7,5]
private def y2 : List ℕ := [524221,149503,69247,18127,16381,13183,9343,4327,823,127,67,43,3,31,61]
private def z2 : ℕ := 13791111385637980206726805689069029423521902947714708008412628524330693107429073246540369768243362972338277387293294446378096945454030566929664405386506445606050944206323163153113890177346948481612625617276427967517798796627699909458684488868648352520278781661067067742304888683343650065886509367098362893366118394825282995186459288753321367977329306288169293758609539184531235075707121090802520273418446991579310571218888121686520731192242484789064727686394675882120872512259280687703527114919909197490059253517706624029405867462907160224076920792149166897868263570442473094118325174675232094594222458841884962304106581936767844820976145920384198466240532755358088181493329865758033776314358799671717706922744557028420127720500089006080900731116207691794270332819554375455827482914305653284081666440713025887816033943829587739634495438892637107487191074142727402472769116261863086521938250051805292386555397301288900839581606400856556710928964182407933745267709550990194422532696837913417716064568949622533599519252537666731947159231012922584004447194415309095810470033768242678473859797369017478606378207836355760455730193423520959472881829437205035999470431459238100895868821867439991767929280745536679144774284749398989742301239056641654947869840875368229228657985209684738769801178802443324877121450900900502657377711711451507125782390891629077546147320651663967303602863312648312080164275536669946092477518684332037727042839350607553393366873374474428560994155142195601135966538233328722771279575310575738032411211560911631578992010092819096406031376874814546705265120395753749863792172249974360321843311560784607255147371787548
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c2 : packedCheck codebook 256 z2 factors [(x1,y1,37125967)] x2 y2 524287 = true := by decide +kernel
private theorem k2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2 y2 524287 → False := by
  apply packed_sound C codebook 256 z2 factors [(x1,y1,37125967)] ?_ x2 y2 524287 c2
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k1 C
private def x3 : List ℕ := [131071,8191,541,271,103,73,37,19,17,13,11,7,5]
private def y3 : List ℕ := [69247,18127,16381,13183,9343,4327,823,127,67,43,3,31,61]
private def z3 : ℕ := 468295839671384723903709269001855625889005544542896351952231633658422837992333759678812365496573611734671468192249128612973044223808889717644892039179467263884197802887523658085947784723743407252928843793789479580216258116004168791781325553845845662521053622234771068271086843731588957667831977502724809050853164404527393698965925762813402920304247327660848171929741724557097646808638224938273580637695369543973589451541912304738610772981661863138521144967868813155674297925140098917545222985379952407984567735254923457131739859292757195239864791204412189547011543590313778529462196103988772244158885742393382559256439231006289864354980775059093907229313532368051003494404113169306358913567379465185548578463665883320258437085547956482629274314285691092867615816080647358256666412902591342946469406366647666521674560666393272007735188202707389074999000729989822196395907016821237437071964996984896835756239390488953154675155625333285473754567160387381591107923430629330386287894226810178244688065441391364150744213869384674673226363629660895487310944112305905968870987829729973829111662109563013747071781514720081087863211634769574250768194742857613836618775426166916340048706259484387753846383799108701079003496282198420743227780255852091929701045429457773618090894914100096962009199947662869748305724813856954083002266042698283886891896987008178144826768653175330607241962522566820108677695107592753935657088041748620670490274258223016389727179483783409805769355600750739504093429266090032533398577456413200035884575338384613192382988841542135690742521266647098605485115614339840807757143857158960918568220878151730870780585187441742270704253013513273826321366429651884826919108873400103310698097880726077969107981201356138805442564196205155323250129976156833363678363363604392960441304752268216452519847325218821262733710228556179241247345858333126484549632416788082420269710552747316659127450278431266320887807859154717687197080991525078326157079034255632225567553080149737050631580998810598725377175914729544506203063848587947477515241458032677610456158004358895664131593105737556
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c3 : packedCheck codebook 256 z3 factors [(x2,y2,524287)] x3 y3 149503 = true := by decide +kernel
private theorem k3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3 y3 149503 → False := by
  apply packed_sound C codebook 256 z3 factors [(x2,y2,524287)] ?_ x3 y3 149503 c3
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k2 C
private def x4 : List ℕ := [8191,541,271,103,73,37,19,17,13,11,7,5]
private def y4 : List ℕ := [18127,16381,13183,9343,4327,823,127,67,43,3,31,61]
private def z4 : ℕ := 1104504590345431545705128519704144256169269932998046935632245027234619216812923881044863739802921806491029205350008406780075433662758669952063336789623827696038593674451518196315678726372509803708151691346845700662940634492341314588836187746155584706684694464868252160391222500731853930562176208804111252716351599861326580433479637391561238306383611728952603063734037537353059666374578661206687563577611311267824666012446940738808108188430540762308579401514602755794638360080365159651948739768822529866136215122057954205876408680968441477056755544695983951889976805554275357922286659969395688535022679354232319068970379130928394483070690366418745704949808557108871440607966048030835122914110865224862271984001936592312274160902976279505875828194820642126718269409726182049295211132251197160915142430517660848885554181092782716207779252188185029216966985820107285959040206139696430660878981518843403482290572883499307521693460025561869848879785269145902866764491453637321583084857125424914551332269952498098570507563310636304098101786905575105989560529703388187344984049937589570355971108303766994174064526513803269855012012241392816521447030267343815471442031218384625822335833775753632069862168153666821931547368588508553637760020113734096651240858559492781136526269282148655644994292616424764108087208899505767718175583676015978792408555344886664741666508918030789767506476676067708884702907326777768740646262118071055409493777659493695730497174712813796357443730551636713519962913528325711964248130315173448889644730676925130617958318027771716256861043194639790842985454929887158613976021989332918036570029021716743808786120100748272910891347709726525861930787367576700381291356128371268894230485626495113963623913274033792460000342871004716137891468162209662187513730932515844820869990601891922960767047968250595354559240407892757175007842773581012
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c4 : packedCheck codebook 256 z4 factors [(x3,y3,149503)] x4 y4 69247 = true := by decide +kernel
private theorem k4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4 y4 69247 → False := by
  apply packed_sound C codebook 256 z4 factors [(x3,y3,149503)] ?_ x4 y4 69247 c4
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k3 C
private def x5 : List ℕ := [8191,571,541,271,127,73,37,19,17,13,11,7,5]
private def y5 : List ℕ := [9343,4567,4327,103,67,43,3,31,61]
private def z5 : ℕ := 73335879850366361111299307109707656909732944921790580401895877690800920731137463936405290160181778295325490453234251230124397199206113135504424737469627289606323316384201721077129866499403210767100585194194364931578160875780413300586651175739269222228251017120627357608464341981088626160498923220761991403410286563017019507866773763126446759620428761297879224653069302309776803564655531279739282658682494350403056237154138082711913491400143886978151144440199603518775118902296864977293904125164057204446474036173547099389413458058599943089157862706865896955129015133556827529797238814798450204459648015401736651931120414480539620916082092482689261590772573424314803721915173540630175629101048998590050515596735616880542308185421930786246744340956599946583181723928808202503847670597283951928629018760519828992433851150976072867891520351561569041006063234023115066893338816620068080487741968395405385407481030800064433221658448565018283340734053912081943762760127072049448233448747411205173556928874180560861763177221108189923824390945103847678706342500858070494704682537833668074554574319988086598666312015555648598696284352859282367249172604858927172653766777710245495949662508190700352081319840452066548585961980554725633910842771637435594237312689210339926600819661738429606124640614174767985658635190614052462160321976669846987723447692142058229783302626913406186647477059849228024610686958743482136856242525606995638087149026486133993384763604477779933075163276413231169741459567071937246231878055541322391334325598636747535977988204828278173212413137688192151249206613891067483145745887718146933349762627982989200339452488029369556844472675818704907787388787422146568538958182511697345865114871850176031321791722839844625054597093013070851489740192925020803691547751682196383435053787616777893411854435136679652813543474206755187356087606557536496191617986514725549100555505113196210929311113156533813968530071188109682711491222357599492340759487442149750713389177861352226197974683786191696376784062311250595673968561883930584922040162524169626685571185423760710169413033385203893641942174565593953398847335251986153903279697547205782915582398322001082953809640787636903943111236495003234288954602290819303506507111130164598671206113910704857600364405036352570810357827983934676
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c5 : packedCheck codebook 256 z5 factors [] x5 y5 16381 = true := by decide +kernel
private theorem k5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5 y5 16381 → False := by
  apply packed_sound C codebook 256 z5 factors [] ?_ x5 y5 16381 c5
  intro X Y N hh
  simp at hh
private def x6 : List ℕ := [37,19,17,13,11,7,5]
private def y6 : List ℕ := [43,3,31,61]
private def z6 : ℕ := 9844922176735560123993177382781622440929437275915105610066266061245288378546769793100747757100381527092974575398327474441348259298550701664067996059398357924191600188161309495173076335686363079982972471027941078472233912870921303449291771092090497818501625307849594741244925943898703691547897848040343621115230617833514688560406215564086982201725039531543303007310148216269365348202956402745241029379238640628628574116350130380720877383309337663386551633840415023528726134280903179406119366779475512836091252844229848292899063547277890956114058321962797154151721762255671109432482810639540484843692808667907480758279880165455841249535564397026326160493919867662403207628263304959306361280670242428469307248883264986182264528082979781219824675876388103618272793576826745568173460557800881607062513868229264374135725935898830855051391320158920332484351138442908962908317437986344268539235613981962926312977590140095689791630810616527559649647553707094323920369020104641092787891966712844994825401440889797824938511404934929056894060579987149474472661007246146726275932578050005913732725114701973742079948750584299232012579916985675314637659606387690894265847617647037768472555329888879345379309413720026384852656340607812461172571563569583362740438936878106446600288060119820763956786783392919321242772973603654888306377980709684476637084609368584495210402557135534708617023666310899725672757366582725997847858872589553129776601198281461067844601709785921449512878283373615629126033981534846782091811800219944767341954949791719086413678609991435825966094327149741854358659362323756612834199939421933213452393866448446117317977666977744737849178254803801227271406814384376396539278572226180771853591306605491587509472402530172628248094430592261030495977485020316791636671783268407442056536238375465008899703973566762162231034893500829108911583613131609710659463438834924938642084384683634141557740292065032343917825335024479766878620777420311737769198168681894848953197101766179136687050809538462699092
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c6 : packedCheck codebook 256 z6 factors [(x4,y4,69247),(x5,y5,16381)] x6 y6 67 = true := by decide +kernel
private theorem k6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x6 y6 67 → False := by
  apply packed_sound C codebook 256 z6 factors [(x4,y4,69247),(x5,y5,16381)] ?_ x6 y6 67 c6
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k4 C
  · exact k5 C
private def x7 : List ℕ := [34303,16381,13183,8191,127,103,67,43,19,17,13,11,7,5]
private def y7 : List ℕ := [5503,2143,823,607,151,37,3,31,61]
private def z7 : ℕ := 259105781414211125170571646265860360642911137592481154939572573129526038534852626415860806436557434566578617511902752090060270775606484996621491411891453506906893610303461728905423060321183230094087709877389912756339008407462021339440312836533826260618448636665761452876621268954349497107853351212266085564802730666191705343831997250575434928990185268167970854610419573977522176534931458865788182277987328005310149137348741304852518452228467633364522151737478556967649306794164771124353709209340254839570232043475382933395873319973159187640075168517041380122462897587763309156974364465198996805749517021380762369215000270311203065899940424610703894286473445735914635442426023809168572321688197334611416063372153122892505682873889188403442742950470603021444276156563100103103983949094809108851867626891185592626736262244908881319493500375766391781690550277405368379903404379386521824690955730650612677316994713770986280557859863345201726514238719606119418009183248219064526966383729940176418453230570724462876386122159729681477822399280074808059972769480600532687330890925421769428179168075855767695505913356617962510730702556982279733793038234181481967390419316236204808377333540929417989438121013671883096991005680557371935849370233963057703844545505764495866279093624192474149862312634500651981824060612247939196887906979341576113971823841686378318698492767813261623938866363978986999356554147140941366745423646433434209942115177153350405897581442261946929431782786897830797377248412270346004195719529193820997334881905370808549883426247583465203384677163342392438437118815326271323355070381555891765276205081028925147368660
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c7 : packedCheck codebook 256 z7 factors [] x7 y7 131071 = true := by decide +kernel
private theorem k7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x7 y7 131071 → False := by
  apply packed_sound C codebook 256 z7 factors [] ?_ x7 y7 131071 c7
  intro X Y N hh
  simp at hh
private def x8 : List ℕ := [103,67,43,19,17,13,11,7,5]
private def y8 : List ℕ := [37,3,31,61]
private def z8 : ℕ := 787284065935346909623767982845465388982894161415343465279875364004053526949679898412438888780605055040919538526814952927788928633823412852142150086132121319720483562417451351221703698551967789592792007710432134462020994049677591689858066299440896784904389243009279021460435789971190205391183477826397006266371399723362398932019121321647416342164140764766298891407612222681130210380671337590186022044167641974744999287757528638920592428638722519393369153043260625257547835679360215526554782248315935382278607775109900962187568692389664416751115139300745887764522101812548059838181882045205132329829601326284526135052583424660554928331311457364999033016698977286600440441788508814975877954406632442242682587301741472168268065492880453950471924734979278523127516872597828652338497362910044856137087583016211714612907442379404065497446332252834885003094939768348865205794314163728786226652663663994837113446684291465740852817810732520808458454165266790692590419648464643917767866963213185574364590317764667156321647181424109942322551321860164593512477536652544324073784006556878775630719486790583868044015867856737885341674914405994822253646338844001439351417797703694992662056637179655956353607786366072782085628076611265378398162619048066850564367313396674307348521430014966240997432246397955317366176459221053438432559549537681389463971881710979560661250019079244942269682594187706705742028430000835607995243511111678922697085118577862517505707401070609998254162196651441260321288497808191651396798842533445573502343931227566643346011820703256166812602337931646310638076132138493080964352991953395289138079084257659928060258294521210921952953330117602239484460008234954222378971859317932412380883693572954334762832464954545435680059259338504238573747336487978890340669173749309291853077429273683871065876433887704624057521748214895549023269334256964302598914240943684253123066584209501864783667413303708626591394845463243672222277182562251824297202736369368971827198295819269173302534976618510879464638762425493043942603867223984291970697580312491953137369703943999786994194199141864707615698315370992629458980552766978336766909141793398225506110726871757275094448111424630683794938090990049640321187295580778589935209801895260576765965113941266195822752112325930301420325250602530630335022795513587354675030808702374337233270753944441366939652772870013674365717309849535972945606167779231942733653172245580773654825350638064980888044287434744364519425975712426959592553250775297948751153950635001371882222438130983316595758989760278376929996062411903902245716
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c8 : packedCheck codebook 256 z8 factors [(x7,y7,131071)] x8 y8 127 = true := by decide +kernel
private theorem k8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x8 y8 127 → False := by
  apply packed_sound C codebook 256 z8 factors [(x7,y7,131071)] ?_ x8 y8 127 c8
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k7 C
private def x9 : List ℕ := [367,257,73,43,37,23,19,13,11,7,5]
private def y9 : List ℕ := [4111,1663,733,191,137,127,103,47,17,3,31,61]
private def z9 : ℕ := 2725696610352330927014532575667443614936030940444429483934893489129122495020049382268172806792307116353186750995149930804459888221221552318020974129367287263695204503559866937356529237193414198421410426923958027581905669810663883552504556984780414868597729324215371879669824699539347164554267239344468076017061086859589699139106969037136489761747393852454007270144114521938843670544261120822741454173905972265947432682338893406877476637356365445987238628185490066779138187708714455694466186345992318632449088958610686213060563844676435373494352932204640165778929741633161224398875567399766184271451371256398440082199063500146435369908290054480107476328399062597365689305421631283366158470122783214862347335371563445629440176734903634265967925368093317250843483655342989450720951189456166415340187391888232877104955154052437464315259029210438825660560670035851442347531017263690440117608707658342566297723679934675504067186915110406966277760238282075327487859237522594580781708754306741874806154482527810171318131200066273319918435401545108290515776197277797994719605245417059902697791545252084420874196546645888006090898669424344581552935511342185145060190677954450045530720594343438154683442601063006779188219838806117896171295410845589869885211974549849221681391857605806099823633598088267501444724296589617235646975965106441013728455021159566358861317685326761736627007707812282701140552023988211930879895924553031800118478197431599308464650743509567058375615897365250350434258551554094271712305960168831780134117609092814805218656425264824393167263428701510630835987542975060182230676948
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c9 : packedCheck codebook 256 z9 factors [] x9 y9 7591 = true := by decide +kernel
private theorem k9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x9 y9 7591 → False := by
  apply packed_sound C codebook 256 z9 factors [] ?_ x9 y9 7591 c9
  intro X Y N hh
  simp at hh
private def x10 : List ℕ := [1048447,524287,131071,98047,9343,8191,733,383,367,73,43,37,23,19,13,11,7,5]
private def y10 : List ℕ := [1048573,1008607,851863,819493,803497,262111,252151,76231,71551,16381,7591,6277,5503,1663,1531,1117,311,257,191,137,127,103,47,17,3,31,61]
private def z10 : ℕ := 1086821884388110559600829197771936999363827824985853340032265576036517074574889125320574960110608454591735717988558566308782238487651034347600061271354143556994098935031888814106390972656501567306755712737682849101059792614823468921063704191512626745755702793469898720808550959295291012189183551817966362677823438448878645798647049710051691480240834625621239958338317473657060433369323368869501294372440690176096073654336838080956530690810051510874970488963434433121667231249016848895185424345967759326174314059768068389892909378994426521372871048093995727249553752294010755479263561835834865499557871101577624224101469300950586687569985711068586714002153958270386600722798110794025569012867903601785227562617851376155445491980013235754226438792241916409604469353891120772922754156029334243664234010155043729586393758019537993602495233488521735752400167958822933017891434612716919970480305400863117157830431611730293524272411629363633773635962099043477809231742436855104200724072290526525787982311766361554060453357987990874421323651372769796318790255210063897631375330177618895817415412250803864888385956079691561195662775055187541609588940071386510936806192970565979743093088923523769854205748659914843020184933119624445488954020727562327991229389289999527646799183959440899373865157648521588644581489565197975084869037690861913711542372133623019256009086046743076256096845849036828623557381290926565319750825826732610051984651883014363336253074428402818953185089614444787014272652753085383945135186008138220231920457483952207143872284103348286161800342975224903012922885002750290548023158606982253846946170198918116281765613493995087149643339240420444151206612567249891057678512733211632797288759100859787115031059948787775187252446179813193408820214042483615047350349333701942509164941646666135686473801283099373533007212907108150773652641378348286228566859234942386666124762738523488068482648829221831451917441033186878469440496116663774822033638872792920458267010127706625533312415122953214920997862355223628916567303417931559116672958168315381716933492470594207900
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c10 : packedCheck codebook 256 z10 factors [] x10 y10 2096893 = true := by decide +kernel
private theorem k10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x10 y10 2096893 → False := by
  apply packed_sound C codebook 256 z10 factors [] ?_ x10 y10 2096893 c10
  intro X Y N hh
  simp at hh
private def x11 : List ℕ := [9343,8191,733,383,367,73,43,37,23,19,13,11,7,5]
private def y11 : List ℕ := [71551,16381,7591,6277,5503,1663,1531,1117,311,257,191,137,127,103,47,17,3,31,61]
private def z11 : ℕ := 195198496463298378099658780956565901595498327283803154354799439426983125213592614672739929709841664642773562057325426784745992313226736225630916674642954693035505831793005709376674425550649067235093426035234509290740057938205003055852751193818669080988105237252540827506707691281045741452754853846655265080541325261277082952973541351219251122803372151590489495317813668955222688591564761389709920663027237089242953802209662822581476577795877068461246534688808311059103051450715784775112114882731010919279530655035029712215990885161567187780450236987836362825208688351668828759975867847184796568473075852582129063115138140678793645150004438444132796771990542116968527078569089971044162763185314201841099010777629747168652700620456973609963329115559504576926533328887471697599618499884829046469781372503484843219465442120062169742778824459782381849029813432349911921474129049842252707349831587100814333344297886831719377740426372584374638325555175792319883176617315174137855335987733674229090902930670761671374564309191856144241895159312436538418282169759080230555546475156643699107128441866444788030454080293206279897623929373259019528561039482730671786504775228747301311828839217997319903599007357058622613904680939522948415814960389461519524956852954433275104789631545334177084760182268541798941368160969636316776954433425691484017699512099546968669899302829129558117786149166857840695211953272319825962210435540300533971394578562192824701873101743960006319995336506102257968740792000647352819762228444895840696583857197990355484979110089959866141846911154502467061366813480911909452151833639401352580475873155549336646759734200867438575398123951026208227369354487054618433553198348924855805930917483494096763383094624165122168177705341966483546189569022784268707829145846197919641660609760335439481405710860242304240012453270555370919529898791996501048074810206710655340963157333706187637360639437971758660566811671755520460258739971957974182389203851162355675484090198025088785624967094722146662684763289611822441498981574805545762148776024110198023465128996424007727695430067292768128070807966115221186772396772501644507529905757595753169889045120130341501728357944379745448397909502391311262713004233080756831753758736902931793459671804823896996821150837653870437004590245088311110212734589609675591548003762915900183532924956071032870060237193090556638004446936638854736989218301798654706312112157259943844387168098686735606954543104201544242580414970036899208443329084927114093296090798565113546523784309697061175874689273235077845463075100968636782980837599573655438138521286766199969756021596933836499403240153802713616214387137452592859910972050121040936147871475334157124567894838027518707222660174905836468705959740185848030676574057241549401050191938389367797678549570984310147481969538460185717414612
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c11 : packedCheck codebook 256 z11 factors [(x10,y10,2096893)] x11 y11 76231 = true := by decide +kernel
private theorem k11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11 y11 76231 → False := by
  apply packed_sound C codebook 256 z11 factors [(x10,y10,2096893)] ?_ x11 y11 76231 c11
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k10 C
private def x12 : List ℕ := [50221,25111,16381,8191,733,383,367,73,43,37,23,19,13,11,7,5]
private def y12 : List ℕ := [98047,76231,9343,7591,6277,5503,1663,1531,1117,311,257,191,137,127,103,47,17,3,31,61]
private def z12 : ℕ := 1349169483098514054090008149865790548661143325566525270873902722506398187717607942086154189894210888026056324679238073962264277035286405262339044942058440228129796264674578734892995301135030525914131357305957810790654477831405728890485864340733020679873688068773303791783839632970809866483607441547288170825211298783970258707472929614230802270326723917624038202071488183360493126679788907945428984205275423355439427110942129741627242652556962843619961857597387345937443219505975971919532742642616696496048898078732392794616954396489407744069779727501046893992591671834737735867837818504681936203306025484252194905214621078452512279604730098703703714066657805328190914698191278743757719198429008441975292318466599495379633080811403349797718457444186459313690249891836365418353183087150395924064442977429460663292295476616238226390093769154479899890424689356255313652348702858149005365675934254422793049129040046297634110173001200202549484573307866656376214239802334792096263904960884214546950276154929327872920075011620265228003749761123002902261141559075090729928679590083699489089374771882675675918768672298948519543044864556465207411042118548075039416450564592451655637992131788781010239544140450813196323568827959408562364168494140189674471955153507902967937142861933591094109469653817358188607468980103396922744284987849803740271959839919014483627629877179390164327338351055434802332707217606544559206119927370224374939308081568737178
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c12 : packedCheck codebook 256 z12 factors [] x12 y12 98047 = true := by decide +kernel
private theorem k12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x12 y12 98047 → False := by
  apply packed_sound C codebook 256 z12 factors [] ?_ x12 y12 98047 c12
  intro X Y N hh
  simp at hh
private def x13 : List ℕ := [733,383,367,73,43,37,23,19,13,11,7,5]
private def y13 : List ℕ := [5503,1663,1531,1117,311,257,191,137,127,103,47,17,3,31,61]
private def z13 : ℕ := 596613556439684686385962213109860392708563378993075786896199421638989805473838555682146413235400055844987780765029850027748067605882424076060265817533337364314335124965748211107914285891602798214866283639480285798991044813725513976270350763813876855895636915942777740019575917316909477255707251165851267455652215527818060512033975134717534674613522256379740735127046756233560812662129387503129943489560112636852880043791982166907482382646742437857994996245318052450698025430896162132716377755733144426272250309519396253936569395991824689959285657753173274986345494207927332280321769780169308666494285432063772542844666142864128787211150688609877095588220163284540710673794146812234814566302577195200702115909929679238484319015530240733781250622181673529311198380060194843545392833303822676087810879650196610127764137738825534084529589721379815741080744143826228536530245086850001309466355520662216615256134444532394220070062252347685789877833255117582520156213827306775867416718950463473884256038031752517902243296322013873494884833396511761328259118047193848089209124118371470616032383217542661552209986041837241619552413079588869856521338075489660745901330712434410281563166252140083677677283065274657140565172603574096297580338506803846442875943275489333051839153383802582123300689371794815411831893111873051018796869049272014670756144527682307416703337840836808031430406180159898497864506740302915725748992056930458566688866154808987920355277128551195361693747395356964521913753498626803504880012653813642370768243819592120587650215655374841510858030342273593560138146979836831080093872327493451493091336353773730377316568792278154488151617808277753026557953701307647822451470170199755406827928160308348466952453668933120342267985115847001764433266061440454225486778439423809146320243659292641829730292117324313637079227516442388411424115457102096417832816155611571699452843346659100086415987620207441364
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c13 : packedCheck codebook 256 z13 factors [(x11,y11,76231),(x12,y12,98047)] x13 y13 6277 = true := by decide +kernel
private theorem k13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13 y13 6277 → False := by
  apply packed_sound C codebook 256 z13 factors [(x11,y11,76231),(x12,y12,98047)] ?_ x13 y13 6277 c13
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k11 C
  · exact k12 C
private def x14 : List ℕ := [12241,8191,6121,5503,3061,1531,383,367,73,43,37,23,19,13,11,7,5]
private def y14 : List ℕ := [11743,9343,7591,1663,1117,733,311,257,191,137,127,103,47,17,3,31,61]
private def z14 : ℕ := 2222062231832944783817574509436111742750874678987299645937639056487938475595324357686369516152325273900356136333386957756884316385651279070832881333447404894010849318951603084637929301209346361123508841610782268663872752579475375415715441329645212792192538839845940316926883551737326732199377250897454405624921625975283448613463561963701711779592722312656685019652408436227188214616778780665318578945814959764753277917517714467706955870330215945124027443760727474706241066077721146371723350155143819274944360761108327896300361205287190768340155629348574203303024071538477004536908725297477971933945762575901162840642150694800244011034317557843899375312978637336205460334283646198731860575516767210976666730424089708287486697084077291611363050168534295331705211401725946667722157296005650780676867128876146671009263092667404172412016220900848196455483182764962828717781274485030330303802215472838839255827445079255783785453221518066287264383514797872493553131935533654082383671508525967607539695088665149898073433610055226483389309412715892717042250284303922519113755131782987534256119341654396334136129532529870355534814892508302465739037834596834142347555702841500120505149250507967951194290783828352907911591286834891248367520540685861689014575561869838065549898837184096806804573786624005322938573030979170603690199170745264875050695168470562258119333676163549223236079484205783424403012686803809571343565774832002768246989995245407636515608986846654790910645696289010448584995058754856565016017241327068746893991655235200039317771650597886108455203424587012279564262071860936344194844490219877516633974687208385998988403406747282361866173969403202903379989998785940108288774682847787644513776898027482001081386407991864375790463180953237362329792642374042692100298716747878408662545233519191663014057088438933155348894620375905269142577009062399971730049274776139931342040651797789374974803190603821686403330677483878154600793282838940914256901696778963555753591867118953934752960210787983861473592684242098783604745665767567030844716146619067309862642169779726214350943917190354699530361808405168385842567871937372376293571380442335437229029463513461687475275261200850136641641203502966961380284346063931701062574589272636769322394194245968705435503258538526134174822298201856834545452026339236932890288158322654621192114854458399318645592729582764718918746477517882221359402723948597125943864525289158104444260759470632929659570734674330730002620140742757315378869641207034891586312351994873237633814307901845240439377379098175851762822525310149512268982417279095595976929877036480797773707780283905254003934563319164133179493536582138310263555885052106133307559361533952594195592401724801972908431567966657267731111588977758815339550304074777680853414334856440999683567110446373517993650657165634668902697404412606964856699951670197811555587926454117209826507851583060
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c14 : packedCheck codebook 256 z14 factors [] x14 y14 16381 = true := by decide +kernel
private theorem k14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x14 y14 16381 → False := by
  apply packed_sound C codebook 256 z14 factors [] ?_ x14 y14 16381 c14
  intro X Y N hh
  simp at hh
private def x15 : List ℕ := [6121,5503,3061,1531,383,367,73,43,37,23,19,13,11,7,5]
private def y15 : List ℕ := [7591,1663,1117,733,311,257,191,137,127,103,47,17,3,31,61]
private def z15 : ℕ := 1382989689031806163717215770859678026220585501011980185433101928721402791129234154950222432645391575018680176986772870474905908515343285414151804046279702398355591539513738158667245953042775374785344973811328137691610122718841113535443705927957520335576237257883903057196754250933330716609440804902580185330642356390509253395406173376324294919226650126815488975736054048863817642129646431770656623679562739600081034687185599340168498812519721443004253703536291158451026933940642265386226689161300574795471762170385145544437372826588514731172858901311635335327801956356114208744302754520090357416033266536175900341746726290591510762226295035882770487071810282088522232768187268578562787255235325348591947066977690198429229622682663965675086287321495490387858956443424466469038120793156206439222177421172007505342856175259568005938235210643337699735536044708263927175831904066659760136747785185661098793903031153895505641125899717076162147496739616067157353809468742910922274715852971376003462292508904128493353721955154599814952543660771674612708257515547026716570798260415556410668830064891383433205137023242318579779774714747339127461043982926857705755000722200803278878389376707331595859653438759776192686187652788886171604613067830907794620513443456427577901606723724845509009016368546615207254093499013923275396412287621529266898750314372089161094501045002794139689554838724125722360300796915660791062565646145133294884183113651968078004188653697410790795350832679129232995118805632177895386272719425817932121135012062231022735081390822342369920248766402753190124409480093317857759296675575592104280453159901691662292339520786295157390915903466238835845653369594355124870843730966486538292928643748724884939555590866697705766842836836023930547967618494021084743572278019920124800375203709819489136643215381456835633900746125013011681755393812417510573465359097921635954977913777644727003354465899339590095614589804352797052663699816840777395801181923535893841793634549970562068535461853207737962029568713061839580968911154551252662996
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c15 : packedCheck codebook 256 z15 factors [(x14,y14,16381)] x15 y15 8191 = true := by decide +kernel
private theorem k15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x15 y15 8191 → False := by
  apply packed_sound C codebook 256 z15 factors [(x14,y14,16381)] ?_ x15 y15 8191 c15
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k14 C
private def x16 : List ℕ := [12241,8191,6277,6121,3061,1531,383,367,73,43,37,23,19,13,11,7,5]
private def y16 : List ℕ := [11743,5503,1663,1117,733,311,257,191,137,127,103,47,17,3,31,61]
private def z16 : ℕ := 3123929458887373891964109126121717731944860442043574127788754628638123634262295680113363785025561466327989462345472667866521884533161160528573588657078558247968828829901754219191929911629686227034227939150370298949700617683585512689130990735940899278499800910329116396310366425443055073353542261378296004530828793522203472768319475431631272570075855288359120819666692046061803508204181732367175140213767890091981847393729604700774247936031417003443786144876832862150311735393394059128246865588789568842253283360019516113494721576195778362499110082778963667187431413164550821574389666626200323582395800722101826347286009166410835227357870901896057388624215486102332866842382524008195991611389960862045389690994076528284982524831983966240289152005405426066909126634453252874556084469082887293416484048638972412103708007752896613903849554689946570010348617399522253562723689812439290511652009878898690556558453591883400979959100698011899236973294437411871186631023654444154435053147863043787753525986683221996720537673825278029316777194286072401514602574335384114812836678266560741602260227653161069808128979322882091469035009385826552849898604499973480741303535738364563086356577954894010578292086063162904615080692636314496420291363732531063664322010460096102706042659174047362569300684859893971808813152236579904369887569101662059390407643718008312594664009697790819670010354845896135370003272740309118348419215036318520143653371874336954980469507398510301076028689889601352154766237332257828368362642513215211501161528200935338652413590023807064936216782618585693859753838020818550472407385134814181922487496933972
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c16 : packedCheck codebook 256 z16 factors [] x16 y16 12553 = true := by decide +kernel
private theorem k16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16 y16 12553 → False := by
  apply packed_sound C codebook 256 z16 factors [] ?_ x16 y16 12553 c16
  intro X Y N hh
  simp at hh
private def x17 : List ℕ := [131071,16381,12241,11743,9343,8191,6121,3061,1531,383,367,73,43,37,23,19,13,11,7,5]
private def y17 : List ℕ := [97927,71551,24481,7591,6277,5503,1663,1117,733,311,257,191,137,127,103,47,17,3,31,61]
private def z17 : ℕ := 10717249340824143584905972409868584250104640588147495525593712773976527338753600187490672909021079090772837290479910588029553532380993412793263930580495125067605576257027654432483153263438102638886699876727063155861001296382814566733344316080321113312494013122769462736888846356901844398521352584784199864394523250708551808155771553174850293464622062747039983436212555758901417105024762935401986701026279060745090818662069929593000056251759990259979636873257085757615968719051036144802682081009929590816739019104586139156345473157103084467486461276452527365648523587198842827847417281728216372745499657533691242349664289442633296024326109808663124575039530776837866933173523239711448611048039960783160150427545865345035014511772295537417683389903035564404413144217588514879925256253551221003512965820262339549215175078624503519360074662780118104669503942688102901157586668910914201607185401122975350431376664675302282077677747141783580877701621419664776986489625749041092916372481252117662728296113270158466572278762745102543063231585305644688597782486677880017545596927309163025389009446808484442943815308157701968367844051018016207972632451939539296691801836020596191186390745270639827387616864916637472103580223893507972997762520096041636834536961308888153209937850714829389078317312319806739619535258475068788448091953399064046328956886598142899590775546659764019220076658037149076442301630849197950483342863002517848542985238500992509878316622755672354576523922329479927087986943686882782132709211488058816476016126425902435736652468583408213063472146176803144250561792441579446429157314534918208956280129813348983943997307980430935380647450132162624982546950166206285182931220290718288571648643910796583699216156947948635461539343889016396414387292156188771287933120547502480413686094618377294572918053406784078088261089402082960878128535435414872103109425486921050120855426609328837769777581796575659222874686492620885390968809105197368656304516778143787762003869076911447095028727720508694308747456605307715469315331586860538408531343875682571390222699092983954658154089605886205456880847256729175100756
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c17 : packedCheck codebook 256 z17 factors [] x17 y17 391711 = true := by decide +kernel
private theorem k17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x17 y17 391711 → False := by
  apply packed_sound C codebook 256 z17 factors [] ?_ x17 y17 391711 c17
  intro X Y N hh
  simp at hh
private def x18 : List ℕ := [6121,3061,1531,383,367,73,43,37,23,19,13,11,7,5]
private def y18 : List ℕ := [6277,5503,1663,1117,733,311,257,191,137,127,103,47,17,3,31,61]
private def z18 : ℕ := 2230088747020729645521238357575803541252159009356426504490725319523657939719188457328209702545683640763265597669401144704941434964696013686177818660421100028598674807308176071761298074121082874767457213446252036529347573302835576291618519104535719341544184575600865481411133809821336408034537363416135033396320238020089462491049888782454241116673947292331831244177281602503754196440905849895571499673074645642201833676905367167598617560116811747470346552334313441533666837912649321330831984224361917647003035463811059437472026469956427967855133944449096173630128444009787220122240424461471433556480763917561028240683577071799080623409545117863581764702063782239404524280339274130963231502177897329612816012268322314025167026673935077887323222889344346960275740912614070182497130962133241622665764665339129144206106795087308768766877084943832864504095547847285952297687556565219923377126069367094566978102227534888554966890631800247723446578667532035627235973882334463005773927899997306167767136759045377432005974499811188264091296814466633021147767620837767694292224425720140048290671042132646799058339298703543735722778520267244201503907559434306184522940119260482078466296314876378102218475767470896622569549986701595457515734853937837038752602815142400295370943889716013812110639264067896042785921200155218417913227400331144081858424431352051482573831592880839662827750635805777427764113693409352284926627576470969462572470872814889128931746630431825672847775522825664468785136159566598688417219845346701396075367268254969291500918461889633435322048863620606266400988000826654747643087518497287343625681165565476836811117293802361759214169852291632856710658604135593894077407780948375308114448684944236906581360080693328468725314592376515688557607333673387826764732493874317548534580876801684772179063184822373455887001637484463848871613524308975958853000035406071584065442948383437147161561328001093698505008257900305450165308352378322741892231209423434296243974845330217084388661152276319754037703644301356298994224918548401149017191863405485404774757616038225668141800185872674837997252859144292559856003084136848248942860152854232992314333773175213781371155240818842317303344607282893474543080235739017976204015922499556099312445143118360080210998097202413105705652355561567466658612133313185552566001339110461711128618081476800125379285565559055927692339946838767392926409776265634179766748368698302926020720084
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c18 : packedCheck codebook 256 z18 factors [(x17,y17,391711)] x18 y18 7591 = true := by decide +kernel
private theorem k18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18 y18 7591 → False := by
  apply packed_sound C codebook 256 z18 factors [(x17,y17,391711)] ?_ x18 y18 7591 c18
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k17 C
private def x19 : List ℕ := [3061,1531,383,367,73,43,37,23,19,13,11,7,5]
private def y19 : List ℕ := [1663,1117,733,311,257,191,137,127,103,47,17,3,31,61]
private def z19 : ℕ := 397859524938027075735754786175913856304119656695300718903335969408234621592201457332553266243088535179328843530031617110414215054704662630908145504475760978097035272702635347203408297454961419946832121652873736587106771480892834582651862237879211752805622502438325668081586341320669956147725462802486493219643503862871078008142780012822520168462988796916863374270595838807947860325470250377964091365874041355951964860583795990042150294580846403642056180391026609704401414397667177099505603117091235057374660366907129600565910601105442333054158785749917940498025060828719075680895415173838174226123421284590390063254822861912104658967169726652283196675237059756184260166523220868227363328260812609517781390535788260228233186259292004672607468846045555541128502035907375373967800523265595852168494375156056977687653968972953093815163924541407210471550556886681771993431948599737968966893577163915945969285224995692544234495635202325847397356618462528260560567553008626820048318542429298871562529835401828759946810056183894803737163778279795390235929097100701540252620898819420124504521331230945086245035291079583154103401703002987255415471519123119702548735385523859970673265807681712776657727716472524353693826637490864820617649909166575479651242391610774943000839921583933638662247346887777419367513352941552018296586974578918118281846360515790350640821021995576029318992605273988825501270551845555118711755967066382657019375237919132402329864866684662855190026398685531620455638573188061737771289890335289720192695388596431863487433174282845550713958884447005475851594803630049178660671841655594324661192025214325077280281485954131061046013556536924773264882596530428006475785873753610572168771593879128588777652563688561473409452844614202734594789107040499655446715218671792149850273502684442552682199264441295980155393843107196146205152550170282718801676325779756943159419486196871431653720982644042382896099622940617459493158518975463365509190470001634537854915378349376129140406005917776047569235255081375514021227722391609714995644039023427109713707997005294497525617933018894958274942601160532801226882206776992390558647088127934678419703528785264609279092782427470614568755047825041817833200348941504563998237139876929263589702098250747398038646159852696334865000168110841148355692444160701997001197820016102323927558400915384150824418544515928502780185202079944594953265915052759930976340917923064189655252460701119428416508748051907733531093071459077716
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c19 : packedCheck codebook 256 z19 factors [(x15,y15,8191),(x16,y16,12553),(x18,y18,7591)] x19 y19 5503 = true := by decide +kernel
private theorem k19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x19 y19 5503 → False := by
  apply packed_sound C codebook 256 z19 factors [(x15,y15,8191),(x16,y16,12553),(x18,y18,7591)] ?_ x19 y19 5503 c19
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k15 C
  · exact k16 C
  · exact k18 C
private def x20 : List ℕ := [73,43,37,23,19,13,11,7,5]
private def y20 : List ℕ := [311,257,191,137,127,103,47,17,3,31,61]
private def z20 : ℕ := 5392450482510261176905255255044805207040600789010611988089135750828803325488807704261188123743629411128131997737652362354555970357654046400808826884904658955117288221092926888556462754722414690151788781288907795565811182044814075290289300058265097934978252548824273985982979687988621067101657120413664980296102360076777650026622469333759557003729749457666245297466098727920493110544703100423784725298017667626863059437587774501738474711272824427749974889498961385912966102235969435671655547435844822083070632618976147057171268962012357636535645137856048512544129851387774249593330783888823811966695058285303166222961559221356784624977082038125645108534533678996762200045852830784177116869652295443677716791693178346122560965755269932169113968550569792991360319031513462907565210905548618181737292363459548516961103764627566793532503502443325421967210449795044190752683729827519406749318562289285432254232046125657975458923633337087406676822404754330235056728141502624711104404282575368518571647277587946492447663639123083795098346813895229945034481677323599778757974131069357679553624987862490470187910375421491053311924320954985127468608069323190735868119862472748151282470277077545150018024423471020437591566715344440599582292135212660450696582814450892745218900937944334666044264766987002124654389804813467100117039828373010110706984004832795854377884638029930845900088269368407552092315542137128920201210996745518025861175505330451418461872075275272069904601711080962533281112371438052551362703487532959109240301526300909196170659641982436894769666887563894163268177747328625001634932904543367599225850330477442121751617418010848848311114034009414639274975513417623885318164963668
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c20 : packedCheck codebook 256 z20 factors [(x13,y13,6277),(x19,y19,5503)] x20 y20 367 = true := by decide +kernel
private theorem k20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x20 y20 367 → False := by
  apply packed_sound C codebook 256 z20 factors [(x13,y13,6277),(x19,y19,5503)] ?_ x20 y20 367 c20
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k13 C
  · exact k19 C
private def x21 : List ℕ := [73,43,37,23,19,13,11,7,5]
private def y21 : List ℕ := [137,127,103,47,17,3,31,61]
private def z21 : ℕ := 9031057992228541988432861803851749167188909917301889803537165262296996364754421793225076566408826125647344449245533394116048940595623421933683541984964363100908109123217324512246837581620651854332078499062429333305620191967817183909757449278861590820200292443944928491177623794927867362578947736642826993154141741957780206777723538921865261563786274429849929703253428761636779188801666061024875517462812486618400993405941511127031559715379417290146350784554839165664809532589932388795462618121956708680630217532588488447843994128908197069547316269949229528479683116254732170255665104068042567734095145190902037228711424547862150804655248104161365694523008580644537252330260388343394039208834976124310258085535770447773456503252322606648159674571787503540268981796988139492584351056483357128367909273242702718429184656737095796136333660008160045600200668553031588885620674448751155701147300636079989216140111159908869484423249318500701294369334292972838937897531841209544513806989635379206412918062437034239318464330720863489842529426174653562793569729408505616709894091849435749401516283441567531080379761528956077732246778952404379532020488920708363339049917380536288115405526626456305935792952516021493799640574892082659617829819560399129715171245550337365163932887887684154579822380351992686376543378279002574864964371366259719827696352086070553192304055913689433118533328945730775908595444087228673739647367050799543071760616601782439736175622302435063797030671245718616798050763834402833988773728184209316230899523674011991726922570899100194261508088518103998414670935370494888896075886910292707263319029259212970116820117053165192241312094160791671645861327807653086457630270555786672579302387606901212017356122678203012340650709905999221163962031644423411738361485723037043664960233641751637159163296199056540578300137531906061737463235277075397026350253866234647615648231659627317555958097323347024122008563487370384081928188971609939672426588881266840844445113298768459583399010860483732374283151316820851381404235479370493894515696593475240126671156966711492161548500749375277855906357272038198236482646522808027111876823198087058401337948830658146624384156291800997215877118313596263719161672126468419121416683577611837839069541429336330277413186641763737723487338934472318903766664739713759251276116
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c21 : packedCheck codebook 256 z21 factors [(x9,y9,7591),(x20,y20,367)] x21 y21 191 = true := by decide +kernel
private theorem k21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x21 y21 191 → False := by
  apply packed_sound C codebook 256 z21 factors [(x9,y9,7591),(x20,y20,367)] ?_ x21 y21 191 c21
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k9 C
  · exact k20 C
private def x22 : List ℕ := [3181,367,127,103,43,37,23,19,13,11,7,5]
private def y22 : List ℕ := [79103,76343,48767,39551,26161,25447,13183,11743,9887,8807,8191,6361,6143,4943,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z22 : ℕ := 7730203905579173039369777577244596223812728851055471865325079428475091786428374534327759986681035386325748486396425126152493734769648762411806944657158858913664286467876685143652882063500612918534690541644254037095331020661072389312889098836465360360897731929683403823281173934313074142757514088998700471104024597374089949239219717846633790277066634094039853689154971538331364790361402433418582307140135368684810347979137001154376113713993364758984608257563062864630075867566761911509686131228139994890656044671809077029094705960131981144800977864532663048659831775159736382327884784570120028185150282192293720205954438982958733335624329010748373249286027876837444796255670903016996100559267109226406729123427435315298463411372363115230673538878557450178238062715830373944344395962713778459831029068075513003174464096458318847613188576832146598017583163387493090321229032244528056216532216031435379916354951966822505217050580639814346951383910556301687881626327002633161458970261237934333852151726145252928786362108635939443611978526269724990813700173110927057120314781512981740966798811579829064680193703257098515061707996278119132905806030294285691244363955268150252925203627206407999049100323331023904420056754638371306985582253229961865284010838087413532388250502076495772897470085834630925786803002337819411270116581180796465855705434958056295869070156694742153545079167389622551292458553635168096351330788947709561084007453198850767071895733579053010787213195622842506957335056383258224058445353882355350630445793354791640076983332682749689584990384574668689195090793141310133841913000770233638371444033752300514885189252062103088785340884
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c22 : packedCheck codebook 256 z22 factors [] x22 y22 131071 = true := by decide +kernel
private theorem k22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x22 y22 131071 → False := by
  apply packed_sound C codebook 256 z22 factors [] ?_ x22 y22 131071 c22
  intro X Y N hh
  simp at hh
private def x23 : List ℕ := [7621,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y23 : List ℕ := [11743,8807,8191,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z23 : ℕ := 2061426503554295370143599667848909325060100752932429726308005247262509855780309133868161538366663166198614412145664792146731556411050835688768463029737876510090878985006282764146962797766400316747338356927782301872208143050507700988711782057248078811371082158301436727171187394550594386501971047668433958758030397825963460876732135459876259875450918165230065604823841473751231965533914868505433415656233789548362982046645095981950734294073854029343242859206806770383550365098576755222612329197028851775749568412585241679681445294957535399637450055180508039615775272225594509066992230740983073449545808863617330180871321982333980874771321091650145568533245360952171918850606423650610069868622786977984506352534751404324530097893690031707651057901597461034821595551140004365650696721435617348333781962348090793775295686487158400871464119346642727998960759854406529624265472899096387050920844742077126563546975474499227126075288339422381685114077416386049844375878609774993194315758380440054722397717278659581837385594340518440835671846360584154188325519165820408047054822195101909433473413467566065717600929783025859078276477492186765438312932258890875904742758203454038728396904627579025684144797433076744499115108074846598697021679760471200932367973999193273107097617425266983785651775179979418468734771575191237517391428766859664680078602934203316344375325492281180984700150999549840874284438236820676
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c23 : packedCheck codebook 256 z23 factors [] x23 y23 15241 = true := by decide +kernel
private theorem k23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x23 y23 15241 → False := by
  apply packed_sound C codebook 256 z23 factors [] ?_ x23 y23 15241 c23
  intro X Y N hh
  simp at hh
private def x24 : List ℕ := [108631,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y24 : List ℕ := [196583,195071,156971,132071,131071,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z24 : ℕ := 314178304836802976621609959974986535377259741637308463723685219757262239071949290310120862088848679064382612041147545527929726050347843441313800699106200816495238392507906804252306286551956165992217304422900761229843131926020072690714776786396770750421849721858075958055937416503827397362288149346687721090526189311911116060010286608539821589369608634381176213139581408968322644675853073930101867191258628017566668564958551051109140081549893784705210839404968813676651644363415676533527510844281625796529490179053498769343026861273429410500778773753900892458436067226731695840093977988801490910170778852123355958535945074832912857501045737402765856226635355706253863139777047994155215100646092281240606236869430827524302989999516119887532811963905472691688530134521579067722480685652802852840146112926962999386840244233054444463785003702259687779127370558594356504722477065975392833673116050626821534948891448930934203109682832501495547024955052144445048076715408278025656678292697055574090796171345910987652374054665948072774591252578080701369353322839976413730541573888315138250370642947188495080893261503867681324008760467033055683546864922500780226597777142211577470492496906146780099424241529138015768192988873791430790942192941270523448899926810002112544497195278891816404070930112509787921891475152800582139263740096094338737066908356406013152229395321616719336407668986012046685763313564998590266060107121528606501935334849865333393613080453989862304818787057915278124811151592766653972081183972343175680046571721749296326706754566595866213502244633799856078956698923838821562686874431888335393866893087079939948378375640080085409495508871403442886795828578908704900993503436187883230157761509381310936552857848393459000187443080093382371736066041844292697804570293681367450547807214109803602538405676566475750619398889429253029009282453112137405974404432598661611735490481593214403247808293449140540545904868556621025457947794613730110502982496750935320181768518126600921656125950843681678116626896266765004213080828229141012209684
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c24 : packedCheck codebook 256 z24 factors [] x24 y24 210943 = true := by decide +kernel
private theorem k24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x24 y24 210943 → False := by
  apply packed_sound C codebook 256 z24 factors [] ?_ x24 y24 210943 c24
  intro X Y N hh
  simp at hh
private def x25 : List ℕ := [108631,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y25 : List ℕ := [91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z25 : ℕ := 2874574665808070771975013829551877005562434607396303027108116925936442013963249329819963387368177862944001941942825769045843467111618258585650518987480441185707925083525702833051308959526776084430345873392351117710947590692306569246497114024474428969390141081766976979348324326270420759342623839644620161452078990369684591239664265101542753473510930554819035927989060368146006358519345890480085731059345228737574294033270719082012861978199794193173438493937691139195664651437129786287520993952103457856228773902665826789523741738440149210749798521149755038182464708195401299104491779653322801649675033177922736866044491725514905728033033243626877329923855023537733982799873700391839766695664950906254308646339309887411679049940602843316410143793188014395543536407244953347057167020686987255791777397734452203490866509601563878450447888376279453777672318228980128541062239899084378446307407871688392998302322550597419500196476097200521745195971845003753518342096791857490702474608395431038117307618725066263486633437569324962502611028851272806605257200897664286072698958582318687465110708041181474966719455879049233280556296804741653060775581398926903366079244748540986000292231196966187070068591557880959652934031511329660357594217397271007766790252143833084067912503843955875577536679270198625436335532078252273237679844445549372531727268360582884973175213098996490700339911322557888165719032300351463073240574671402465326083049293221615093230695448293722575826996015043667196506689228421001294958346498266461902222765899651137602677517405876228303287717353026736860885150676780874151932046774798161603984789287418816325918371367398113967228432374102323638008965047888273484615937762713938885936114461079324617933560960439328929223951668611614123266215275511263816679355808065227688262124495550234768596003732555320156637133010576760370702676439326543776994467969001479059519711747309072947918777211356765193309816009618526374769265042707921112993735043891244773115720013580912045821466996236630057737407684570030718167342191431957816427554071022974347834016961286930567228617084171509043921858324847028270207084602071360999192984178951002859800158865954211127252
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c25 : packedCheck codebook 256 z25 factors [(x24,y24,210943)] x25 y25 131071 = true := by decide +kernel
private theorem k25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x25 y25 131071 → False := by
  apply packed_sound C codebook 256 z25 factors [(x24,y24,210943)] ?_ x25 y25 131071 c25
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k24 C
private def x26 : List ℕ := [131071,121951,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y26 : List ℕ := [372871,262111,196583,195071,132071,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z26 : ℕ := 9501136532694533808006318327481951277045915316833276064218790859936960174915240647128906235064262529573834217754827698905215681577365083477204503061150063987143376886267837902189272428639499448685710539816910305085309360535876972635695304688987966021139173104861574460253041718166201604457816965961159037248298871621202604665912453042574380243849140072558662888503544745107420993021412587774542001258934204285447365246390640099977316624861827825549172680056153197405939543904718557969358918619351290086697239798180723888619572482049215673976915857336456918386298850994238399757437605604155491034569809270085595774042753098214313598438677927341512161168749095359028764264214527180385617585857615946407065631175553603312280219112179362289698227637234777077015912463256040708981996752877298763929382349996768557062789630075002289630962910927038048013323599531752366763670381683457865564743142689624107955887550990995451854004559296533723118529036379821969744728808417549161399646811919783407036313943421124743109350263968211972107751922700123734667240300556726782698850156843120703766042137294796098223081031914502424581603332302034331025504527446588252486102418781025665488026371370456749319264571770113924319367322901804071179626345169025965957704593683969596740031334618022778427052052887275288328512724224344703718354593164872700638664920948993789112762730805098963850951465698637514027271388156797544594844346070287830873365220320071362792379181346594746714455428066401460742594183680452251290265263978668818439411606766622553469105006591444398039487058811383130216001551009217265682167549575810991492071629980215291911895106174436451547553681140449075845605343805744158202410876595537630190051538041127468782357747688548899275413078202696998110209443164648214601731268311640181255448958129864979177139224952413686351666941458316006069801136446488611912318467824161310468733554545350814939805098246460479648585446861433900445872352517549131863414936287373180417555900137624735203985069825172404155247160715277448913133972403729119059321867502798214593759104527342356044109028760392003805092038914158260258374567137354915177831678668852602625205433704081045129307204595361575473410811508780975583935582699056105599530687476720048905081489089079988563373747683125338875764081643056486189376117672967112486534104739975595000587230339529172856360448820131827810270454491427904605586468538089599916133774504945658985641784552134956808231709150164
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c26 : packedCheck codebook 256 z26 factors [] x26 y26 524287 = true := by decide +kernel
private theorem k26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x26 y26 524287 → False := by
  apply packed_sound C codebook 256 z26 factors [] ?_ x26 y26 524287 c26
  intro X Y N hh
  simp at hh
private def x27 : List ℕ := [195071,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y27 : List ℕ := [262111,210943,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z27 : ℕ := 3024415414343832850709478551158309835710098202199944145265711777691858344559507653623877112438221333782436190578750943215646669789109632827641961608236299189744302085739393083782013290261482802173934342688788869030707963208196430810675769395625278353535945433969484519745767179482440634885791343567245549742375565845862075919535220835127353654059157456552267248989117185784927593938290798664262802511608129947347149807372268187448740355305035258636551593018482829478490014283066433733968901273270200292339547903396698926031276860137158968754255944228947151431122603760446730728340469495875944903589297283221860728459425226120657037528895366242900197822731429123446756597462772647673082944369417797363197727171055293574990139454332721772510901667763530678458537973194105220116122147921847748305361277747850591424176071707426984533437383343578395139935061164569226029183077272799457964187027827855506108853456460655944561981736721607659434524942918878474576987094424776486316354173277186565322697242081177985373450147382656896091888173621178368708844937173273030850968021674875472318422634159538785042586625295400055804128880351305794256979083540182102032713589816768481195618769853398876804929640577964793394841145341133507936885856076250428036440627467373361226019087478814759507974874856096778046882489688336552238019155016163448307098718274417472620917120237387778569218194122216368324195853586310781668095091352473538529366388951408246999313241592975132382413222313214304087926293270222128710740714058988417538373702744564157801617823181016773545643057808842957082288616305660063568376310957477670448964486005977492426889624768622744025832501524446244952587091995238032705719966698314697025557829708185793748262274269438355422173699809342310552969025458867722411322823530318990529014832870280658767252075563819414125096716043794055964620003462516052
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c27 : packedCheck codebook 256 z27 factors [] x27 y27 407221 = true := by decide +kernel
private theorem k27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x27 y27 407221 → False := by
  apply packed_sound C codebook 256 z27 factors [] ?_ x27 y27 407221 c27
  intro X Y N hh
  simp at hh
private def x28 : List ℕ := [196583,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y28 : List ℕ := [210943,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z28 : ℕ := 7733386338726337847313961955342953624642768783149275397228030262678456844927567831656329009278788199622295967188097385075370579023031314424830625820610390923721156874413982341233781236157951049685021417385740916685604446672944873228476727950754837836379120984040391948222884794656428066391992053234970751448382112045151923586144464260433045648249684030295009069205401176118398262129678300983154836393047072109001165301115168675431298291780751378242178736571997364400645403827783915265683586597857643314732062286289405459926880032771298128664981974554095386835163650689325749070317738796528006700000293893514889119583229619582852349644298627443764980227672550314721672832090765037223865900917210486301855483478320747891362380035525777834586694280177375006409508779699461108337088328706478946369681735180110091786083521827128007562237827505176057981894581135379544037543621624792301703416283912385918429943369390082946684377421256641587493862475212207254555135161132468043791667060709708415584378303592272549220871285835006317938724349042013767686065571078774436957986259756545710424429266579309356507123630166609260411795343414271448740289562619202579223627069954439428816128393776540947062621160318899819263579085628931258419725337583654789546280681018772060613802889768264319676795929506282281435589737581812261263869638422509133965859815875789524172772474049507165030555038128423570005950357806492370998284069712621011097879919147714289289999093386865365079292477226418227531167054239887241493714636943790729027974283352586737736037768125248204124410625582398287559150259948826444065459423509392534947901266526203488197060091822844433753101619654809557818623134894297802629317045882693477177374302923521475047985066504522033103851033334093213421472293020262326045963802802146695127594232228853975546562818179257502322383835263304314277292121825943010651979467460774571727821588
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c28 : packedCheck codebook 256 z28 factors [] x28 y28 372871 = true := by decide +kernel
private theorem k28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x28 y28 372871 → False := by
  apply packed_sound C codebook 256 z28 factors [] ?_ x28 y28 372871 c28
  intro X Y N hh
  simp at hh
private def x29 : List ℕ := [524287,262111,210943,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y29 : List ℕ := [4886663,4194271,3145721,2607167,1397761,1265657,1048573,786431,780287,524221,451103,407221,372871,196583,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z29 : ℕ := 292312635721864442234542838829722494856096239106899536378279038131596755715589433952115599809119406520313928489367845155540347286870361870504753295556442756413425045629561854390582061878896215806548187755950838844364011509079861076813939908187607751409267882867573361843335847120090376479624601173292860075422609880225746721433272546720979644807139635976792119180946175840257722605832271176445720519609526434983112319910519134902309706857289880909012948168718463545505368371781141914083715270872215191285377918400713871980524370532134398503806389727315145874104719322757163387972437262287085783908101155101541394875747920881967178083498996358591529066473331104517726765262945759237987705363554200176361623445793776521828613709238551928546614535452368302658556897430493494860653121006654839226572564722255042170080182867601353469442763869981966025299622052198466473856612031746969555581313701801181069920625155219502233378508035965140335226614235541675705723091191162934536452709160047842042299970094733209340096245943069838996342994423499217181507204008871676016524777048128050792540523214690398648334738003898968932121980111525344105661364100006830992054726355849719391176940018594668438980078702967528679486812594078102407777937561357953583347474653154497928516926248125387839853349996777678652983780016581684234239144451594013467272140970061328413212766144448452031280281852053602170266730107648804338733572468938579360178769187834070458278297706596484500356504302624438896503126516985255504155152650732390434184189720432277764654625368108491600428394094058502509279717643290142571633899970070870426995254974621561086117720222754590446711562507363882020346618191467263448541691329710539376267561171527893871996377801173024718229811217984917983052950587544792924348887239596464993381494226414098856761464729886160031140281753571877310314299802940273563352151391280412727095032303872361585697219642876668061781920652486361972486918007288139022755092943687756212064009763529438530204484738102490333464824629909097906365645850826325206861106643471219485142268069633563494650403517465323557193633424195580578367571503485527827788696637688789471181482576743641010641386171643512950079164951738038258712309343355836394058459543854808422209946609956246249188727937157059273392425781190107110301735875435269868035449396960160758765202427999232922095526436136980660939503603706220010930632349615877240260964531793038671699882210908311810552900277659913900314675833832227972359249060034917994724093501801437472840880808985572894551572988975604178827159551867689842353427275588240417975270572624028
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c29 : packedCheck codebook 256 z29 factors [] x29 y29 8386571 = true := by decide +kernel
private theorem k29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x29 y29 8386571 → False := by
  apply packed_sound C codebook 256 z29 factors [] ?_ x29 y29 8386571 c29
  intro X Y N hh
  simp at hh
private def x30 : List ℕ := [524287,372871,210943,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y30 : List ℕ := [786431,745741,407221,262111,196583,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z30 : ℕ := 996090082871933868970163755179782366803288596946483620675265482047252853960181565298509199464754020980037530474842710255246530256115472601919366583579548109880131811875156136475352468754296742479689763789763664869096973142762250606282725830327561433366970153160683930862670675082509191050895611754327274625863095530293680051334821057518723709056283191276603229533166903679167073028985402567206399189420000687925021897206500747700807335005658885072180281594546351755957123254214720351435852621413613938202064543860579891006443624860309508695686547246963939411361009566029265318160997500878372523432666878290025244689685980350328520451742758266385971159273708896916641569215007490354071085387119430910151075874893779525154193310380264213874066340178033329737206146821386385723572185299274719521667758070786273749681984886735395985342016612798228685501787986936255419285171916689118747018859146561492566531527981914723998875688603959875859685424182887677873204577111816927310584684827184281738812239383350746451004124828880264065083325975742967427092157765092373027371572882744375560593611101221225318831461742108092993986706751138566167239312530493679529965542957071081366156369095409514831801322042330384585427995199791749862209309308758426727388569161929809191353625258543748950030742662340080712114749471255331807503198204772096742758263657015404618768223382336658784730472500880500096974331552433341954216791115406986469151166807936004420484194979709185935027570427870842733006564388901330322924689905508715792983678339509636164868774748106903242833768969012704073874120339226168727658862575798025182035369367058324948118099136962312900116826525548001694533606798085721141665325879165589308790189229753680618951131725501827925455615316987841373629073278240814340932553868586313507425669421581272406929566540014300193408785031689830150889137444137214285239966619438515957472673790603523140711102032317278147633221245955421403759711832034616232110739347425635856671264441621871250649802972517327555857984864005598137262463750171632562465834012794247576693674593403250293081876050513919334133747137488147376575661855028980131097417536464763755551328616779500284861225270530262872463672911625598297800734416306348245879813919945666482241621836448920838055094628750803357268
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c30 : packedCheck codebook 256 z30 factors [] x30 y30 1048447 = true := by decide +kernel
private theorem k30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x30 y30 1048447 → False := by
  apply packed_sound C codebook 256 z30 factors [] ?_ x30 y30 1048447 c30
  intro X Y N hh
  simp at hh
private def x31 : List ℕ := [524287,210943,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y31 : List ℕ := [780287,451103,407221,372871,262111,196583,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z31 : ℕ := 28650747134524253846118275592163586007103877131031139219955947999042570914330532190594872557661325812349395168126723204734071389601505502138506170817032796283446555017403924732703510400390843508453517322504946613075087713160521408922821901506370395351097379174476225687648161850472143844812312545774830501866467678382981208625058840449275454638554163363475420277079745778359251566364836096659318099889861745704624190151901882199783055257912301226206964189509319476547718019646564338986470243985799809175929120122552646223171916281408226593274790869247894172678280623756095331868688435855563378720457239932309873655049873570217765271029357168227717136812229522851953693481772373574796094192830115415815808700435801455511155399013031776452903086611040792690566143602010714157890158180051566114419465033140948763800783457741777606355131279096989351346180353513856992495764010993220727869125108225282540826224196095770098806442994891313361513627297563968889762747212900588356444299604643178845735582123639766861498545871077552670491186315727185880454581427865905949987345767088302638946219928891013687955603051137077972753873377515539712669156825053558331073786454089737312345068374794233725892152023625494441992522973364142508758535175262448738940222904635475941133284476139480478588155236385705706597257979438851790806947917376732784804809585039757080733727884710033144692591734885976077879446388799309664749476451355329852206521170030117188229692242986106376092523632476715436832238260618228657310788169013244010685183644966448256027269516920887499016670268721441726776157719894341921990730209478247383105588701336473714563256061215771058253449453320327685188713512173173631412680262714736018236387006811046351658222990291336489225137399567229641686369466681072443527440665062093187820599131469607520737355773271015156206110004649672995861302928232975900361411935766877957617959475529713055387258822943679313443236678943129026425606939139154463940507696635373625390963889312943202861410946402669989439114121804874677644068762192997235273880247832790514694906455518806815989804664443240713762633972906082019576107727938763663011565846821821801952049164079419679210798742451785453084191406460593817968186777434978002762099721106998624695824317227307667123397755663027742568104782015442420301849203642941782341337413729083505472428548474385830195521105191383596203824144470365721740040559825087753496708721643097742486740219793677069853513790946685649368484686367250086563972194309846059139752144438643514834894603303610055923132102011656370687530558302447701591397977774453498155588156743821196059047269315384070422749740045478608432628051557695849302806072073196077157762537269002424222759890114550897202648788666862802796533844484463543603923802484219364233048425014804847250662611560532872554625052761910529921569680801366391865424918646742616127791932044901017958348328944653641906273951001976977994610196985867773831855725490658007928587341485212336716262558120234829838872089111250467452342365964672525082048984252446251713486100617947376859508968034042517892945701058724242076700458595894097178506537931232784276777079210187161680492215185211366276482139174607720231032511772786148645938222934043874758515913183597856198917850412348875550073730494864394559026644281980611056285313619769111041691709820746752715715010515445501256121647496117478128197887468602252475632500699315105824587235686551765425150127163205089880102670003892385668845883393677231575031820401364
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c31 : packedCheck codebook 256 z31 factors [] x31 y31 786431 = true := by decide +kernel
private theorem k31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31 y31 786431 → False := by
  apply packed_sound C codebook 256 z31 factors [] ?_ x31 y31 786431 c31
  intro X Y N hh
  simp at hh
private def x32 : List ℕ := [210943,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y32 : List ℕ := [372871,262111,196583,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z32 : ℕ := 183284172774530881648294665382901352667625299659472705539617446981606220163732033355312003004265902943340297260211227923348181730208303931739454534512097594905686518651281321649907274597778051883356628151700481697988078779265765112087349451847637475102034648327765402860357972177687561504021310725642932538009564847956866299928526429478466646381033310496136723444658640666418726228880597654092198111844499278662500728305453403505253441423176561486434229321731103894972520982885128480931381920272306205209610213899242637004526316914713037725556374417988697313117251695735065817475404836791297707132017039045664541395643451229359881041319597966833783368037634573935490244822007025327446211813952866360931767117502247542722641304014898017996259715787374158356009461493888278634712489968607999599465082417022046233006516377481342233644186406675409574782897314103455005235581056069740745978954808722141610033218765357397941703944720273891580630753083518791453193098604328525493441788502729247045217963549217811121904630716456311385590187258854860111576593928949670834086257348370354451425479562525804038092811509875509807747115322529054028469690299153535258166206464335386185694492872311860735808591719178280721407310654565662426715949440153698092762696241814349268886174272951560393226305181968027804025461561722870042216907290144270191406220545298908687156214529210953131277368556704613923879607973789479203914513631419922232430457153232553543967593431280042802161544028530628174004475916830101355992680904450677688439482033728397486300266788298768870702762037321874654456192034983374147332910608463858141629510197051319634461221836418762132466831111518033578288858741245584269797713511282600426846215590894931252993973997007261867419411123233787878038818588829314126056550508605318299359819018583152785417275516986409186600390264212427665977769470422276545225239537358322852376097172670181350915988559134265099666394034047649275708117494219323731493399166485576466682349188158771355646352344468934116320894811637787591314303940987239092088374825169770006974928637282643001318934819837295169931973991738315665186569202219842884103280379174147401865677332819585060623369633006682016003224720288438818132892901418210299022312128523042532978846197163788436816839191958833113399107365284835635450668020362140554438872363709317367169731499778230874439641472237830370773386625793187462254698072119730195285688975521917043433455414345433710949923820424262919881373219568520323583653743865156257393917620584945250916364604411527528997471524689023859006452933496148
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c32 : packedCheck codebook 256 z32 factors [(x31,y31,786431)] x32 y32 407221 = true := by decide +kernel
private theorem k32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x32 y32 407221 → False := by
  apply packed_sound C codebook 256 z32 factors [(x31,y31,786431)] ?_ x32 y32 407221 c32
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k31 C
private def x33 : List ℕ := [210943,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y33 : List ℕ := [196583,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z33 : ℕ := 13824063088241265187588777842418178877843243513298289450121647148238340981656601667244751622480490284474620436270723403349018871412805100093167603282340611161681222218114155316206151973070101824539635022665830049564791471420987434882923543050682485111871939971491554498732499546243860613980247414956674500072457487659396814009090952909519621327707706790537327915385253676442268008595360951796623897735180837249466721976372792274165439199349209408409207448653052100964551674774496661101690546281438275286259008621031739117204848647330924266463531434148728808056329249582666763895122428319769509053156641640743312855777838730842092096099478898635863317435230589015281231263173541658120867177965421387502054242042726203954728188841446142942392024966899323427440773541811945576952848101688860781036823181916426068644156978608935307188998265461099943895633593851836173491123639504744955829985449626138834610711961146749061124686709151174928773732553741157323518704782385938383230317033231748224291269076002918584595224965455645492395341206052829337697298231676262081606308499617952946404092092926596419600005252703402919281774152594659600394072760002635146894759595460204884942702800697001865802873768373940726283685339997538229149808696044814255494436115252550017277716783476787269697896463311451111635016005674153276130083683702186421551466408064212094376998582815198275257783015519456765416107842251491699536533632950202175284733647735076778814990257023867731925889236127427896150837302624327787695190800809252604764442514897417874842267546648266667010313706942772446519251910388534964987285045240981001758697714111630401171143580139328027753431094798983905244992545273267089119030471093844444208531328583222332967018920185642540878382687876737985843469823487071472157211638733289384168614339050643856277078647619274523901068405818955258030641153580268580196559571104796341972645884693201326336370797438995754926484000345435317594930308604103041315564287120098703339146719885654691776644735430007591013285234610043601336073647639674301116980255808383676630541706186897694551020800040980728322889048033057751204290799723059471675131275920450154710645300392916265706281080040212202854164752523157347577461646962872236792284546476143510975907711202281007208363159789952555344503697920898055161798301030074941938464037077455080033038854728757315121168204129878987765225133819216883039204094704478661921601279131396888834213058757157387876428296649788959344192893508535923160576755687803388462829943625029185553242090884933846044614451761706471956
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c33 : packedCheck codebook 256 z33 factors [(x29,y29,8386571),(x30,y30,1048447),(x32,y32,407221)] x33 y33 262111 = true := by decide +kernel
private theorem k33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x33 y33 262111 → False := by
  apply packed_sound C codebook 256 z33 factors [(x29,y29,8386571),(x30,y30,1048447),(x32,y32,407221)] ?_ x33 y33 262111 c33
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k29 C
  · exact k30 C
  · exact k32 C
private def x34 : List ℕ := [524287,524221,372871,262111,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y34 : List ℕ := [3145721,1048573,786431,745741,731711,407221,210943,196583,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z34 : ℕ := 95845415324261302452477678516183706794866322666138395938676212959496615462308633223215970300761026711069595123533623192859666802375777189653684271510003701949978527667209611086920308755266009572145996874973670278411847602337035922183420356034942912925533504901532707569121729043827543699563262938121864834065039277870069359475264442060425171175151709298195515444699924759413704192926762572873401868755379847456571078501386885458765335193329523093463193675969940349504685785201141342875478695304428011284267910377625674573798870776462182691246759467263945041583354143295646148147670601497744958237831915648623442888709774843126494147424053529052522775947849215485797176399719997064067132926291936196613969981692677856270037046984344264751644733849367896407213789814053738390616239070611455715053751925069124966092960366447790734540996755991359706179799696163157702605218414275166644359745869521182206286380944512216908492738155548203222094414385072729501796260697094685496129506807454185813124761420161047515128065363391049998128371310327159904694132620199037762085906096371481619122051422663212999489615868154753462630548079151237208040066054452103511093696122998668746453786822181490207082777400568249637373491478549847087620881902485531891753761691714208680145652690494947755888996730301273061751286344963549336962569328731983522631425603194555989350418981126622232797304843930145108026040322977236263864127354149839659353074118129092176656468380757259923915490445887076779172758895838900427518342628487394477119803406049376705474260346407630157507832755577652106840624328165569619679384360077694786513203954831893277732891366475494161081585587280010623302286615501563866658047707619173377818098920118732133601974965816076069353178903168381682369674199321172563934938253403489007518225533342935287072732272116243894769466504746804109870794907580960593863369418414685302438455899754662550512269586289809908901442348385249836273757693002807513859556372151449792705554849969863019457117299113843380842653928495579720123870533145564976932279564490865042061880877672392126605094274317272666086609428
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c34 : packedCheck codebook 256 z34 factors [] x34 y34 4194271 = true := by decide +kernel
private theorem k34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x34 y34 4194271 → False := by
  apply packed_sound C codebook 256 z34 factors [] ?_ x34 y34 4194271 c34
  intro X Y N hh
  simp at hh
private def x35 : List ℕ := [407221,262111,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y35 : List ℕ := [372871,210943,196583,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z35 : ℕ := 612649297478949056400368687657527033979211257040348921149225161807558808393603331824082523053266868587827443888986562622856178453601196188566847442526687273977934839542232886807282485314351865360764351195445830042931035556346246047411925242843631399953605063037222909605898339737707537624844759327497806504784640632489615251202128433014964737185900757566517848817554128285466653752255980554844597499636373871484329545474249917881153631639498359256017403053432281445703374320018771564839901186863554320824481780260893201316897511445905369010774427951743908416036873027210735207202538145611701949828537139305371821337067677925377470546889644888036263663441946122461935104474497416190017965687696271790648090176819639194959004932744347738855166794772231243403982052733778212079732721814657900703012519826073077519267962610554918830103871502976425399434627322654471933088668701166649853775369842197522231903787529788181753891500492721352955602828761548021806236689698376100523261707508126582968523602745267024703887796514097073184279356275301367956128143249491996089622309350070399523195194586012763934093137300156519679012434319328458832172435466989375361637928821679806660087826648687363330657850132800804787151579020200523294869374342106984332271782825370450227027650986141514117053848589635234400790599434399209377359130041934994282245475908260686428223311362399298606495469760984633553954698851446825238194532140465968083120221176589089816232999866499744313705932723337596855476574846374246423237930595876559879457665478859511985219897737340767250536243727427047957399116631479973419652872795221736967607307709571777821726236368056156492890288134911918118076711120360207407151855745891708528736722458000569610616034667889182628358076186393643487119492881271533127398364655180495254822413013515603612336673251226768295081126228923232513499268844310497421450730876887031101017845405789339497955283146322701575369735703892
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c35 : packedCheck codebook 256 z35 factors [] x35 y35 524221 = true := by decide +kernel
private theorem k35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x35 y35 524221 → False := by
  apply packed_sound C codebook 256 z35 factors [] ?_ x35 y35 524221 c35
  intro X Y N hh
  simp at hh
private def x36 : List ℕ := [524287,524221,262111,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y36 : List ℕ := [907223,786431,780287,731711,451103,407221,372871,210943,196583,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z36 : ℕ := 64887789844795876039362260042559662231373782882366324395394907878200742691958243657925521862503944145827418088767153928996556769350855049170111434120827674650306665400297299447141483294985388976800882241377426626350193232845554240020241044865395284899646611674263618734414151999723046660098259952877890873232146435039373771344375367763737584072262135669704670987252921111387944215777779408156525214728452555291758565808269895551449434217980665479648208528136889355854288593238692620826188111837175452611179649127944980378811778670932746269535374086427733270068592837182687231405126800217452428530576682176871309263970450190971880392845150840178098233281493939495872829006751052596343772987067692436159998219946691342502430140042363668342011178136647431963091937851256130696712573815560196096927150792978924755519498401855918138008938873547916145375503476837153478781570431534720138298305116918953594828614930882772858458386786890390421692530492365554706450664598747015474144674726357001193554925531168029862857017996789913691114467594155683999552535297443385561358093917226343009216537587814231449791993304692170492717961204225849620321939614887548219258833282708459913948007798650804340860125522475016508915087196628074613580916587264642260416950653227020018162895445265748951102348196335599497428694207899712159291704624502406556169389914108340085206481135966477415347465839612789067221804695421182702562854321178951503045871458427522630917725106524644332588208406874999518250396402323544499317059532951934129860167407153804740926622050442984964923376988272844533622518580681961976380060918688425174629363303252588276136092854196275247255583337339137347469453787970829263664920350275660000085938335884358629859407322096245976859659074662297088446274291799101197055762373234262148436994223865206001123179575026776992925319448124267300955410762910940537109580301657279198212143890552876122266257045579656259152619057193527857888571491227674160421198269383081034676250925224667922371897711831617459247211567705206869464523098319850842956934436682430772500842850504124176742872273748055761922973844320413720547671297904457055606422601631055555459144685760653509419664381621366103549117682711781680629614074708520923603300554801454508612890627841345846026790415825258623030453940564
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c36 : packedCheck codebook 256 z36 factors [] x36 y36 1048573 = true := by decide +kernel
private theorem k36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x36 y36 1048573 → False := by
  apply packed_sound C codebook 256 z36 factors [] ?_ x36 y36 1048573 c36
  intro X Y N hh
  simp at hh
private def x37 : List ℕ := [262111,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y37 : List ℕ := [451103,407221,372871,210943,196583,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z37 : ℕ := 625634311905269215435395461758011734842153285169256294046119261530922429673670263622598236026620280706247625881783011854661671968098023279939854635658779575626980097520272862246326403768881971204995802745993108212511459688930075745973774130086975395573526064351153495696612495750071780544266176044227390490789148269878756938399122134071999019068693757006037070371137111883873361944541902705501178944385826519960795783356952908936729542561518048587791941090862721558916945756497844221063177283820907676259783297823934117782029724850001554672936706172307492403701527121648219900260855692914275976158322389545746323069565097814445950113493546284549223436510095985931793785503320563185303177520522364320059076567291723213681835283048466485001828525536889098368777847799464969518163864758777470481673429462694756089547992021912940091467563443707169958770749960424684989471316472949878187710786219529011247873754146314625242218511219271676824530559337393797164226074999298184797004003078150506033181058599135291649560439016989891091718265037977644730189048743717817959760085130481243559913300912436347284076234285916861679508744591244474417877733067329005389754413679665043142258079981854780884056384027617808837769898289044818577026956487437835849543737529757961255661278566501908982101926000554351287389393649994770630796637004049740328644367538430109596151257012791476438473684581105867312264296128569736066135953287117723333338183321780450676157966124389055433465699200798402771621651483014860221229222550013691108477309298335993761259505678457605217398024657806714938912308658965933549079598689112298860135357468502221964049649544215553366788022359302349483615130118840395014697044826991270682678021742810284679100634650262941263658347680486756029130632737131081265244160776709286289711549675489370676436437004104518738067535529271151565579907914462310134765539827682167984562115851418618503579668902615675805754425218765301728415009973584178437392644572393041775590802002920072629074785883150167204013830566351497430887168498629248944829744415636978364542247769026380748397080636301574153441827419203258736848970231106523491309119245338226550269865082359146769677183082653584557951651629531624001085095323878029231186910222321906961437619768878842721865808676464368587768645143900099399693306600138710030493661662749686356307286588399055871731757439416027488203630950115483018783425974867811419412153491732091284642996848286447140618937934050532065754099821218209170349641450579393236608768050758919387665553508770006459797398668002312307896605353092980398251869514453341510625040756410264289091027971975481556116890863400999719468865787235281824118547420153433107227637076495513243608650320203369700427723551329537942710733983124267671107023778124176320431695212019753252176510866448411363825457787542038829670913263333756475425477177880463243063193504715142371838005323278611369531817151601041008659796
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c37 : packedCheck codebook 256 z37 factors [(x36,y36,1048573)] x37 y37 524221 = true := by decide +kernel
private theorem k37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x37 y37 524221 → False := by
  apply packed_sound C codebook 256 z37 factors [(x36,y36,1048573)] ?_ x37 y37 524221 c37
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k36 C
private def x38 : List ℕ := [262111,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y38 : List ℕ := [210943,196583,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z38 : ℕ := 2522694891235919197322477199275557947994732301782167724682214732161824709571048298133996511571103668119213073644536290695529460002908055438961717514525458441360066389142301884579740781702752855181629961112518252984697906131096844228209416396983790524679205429457216058775803721459518605803334811336538852773735576722963465853724586507371850759103813811383568943876137956274541759381782208968881997455329613846601536771413174375982154809495679963121166914236302949416018879685723600333852080698213578741228435257320651089529612022420828574344492980723261348158549297184632050918192198970645910653306874454214256232879949111914767600046605847195079323135365745924362994799791986200203647875436022233569929671401493038112916229237814365277533759945432688589125570569169308694020442105451572441626013875026149739395423906833325356134389941938247511064687368899945425763769592356531391592246083347962013346180217005842392026789993607866339138249589414582858237663059976985037828278579769463198005002801191864898261876969879769112408292533521297658121529773828774272144905264431652825994584098898521916001411275155856162063071265813136783376487961545359475935680445945763915952200385430124643791425269112852583825993532981738321085977019327770625133441303701006506141565687113128809877808334151891548587106674195102765311830553148419374495080949279642855787314158495338785403696654604806468010553678329145194245269657690006181452012195324863869564141461770559386001170173265823198800457228727109811608158049976458521547310237296376589603975605708232776677558259995142246256145077828966647887920897485007867511325527841432151788924319984910872745343670295216747740177405004467585543317249699373312346101029652
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c38 : packedCheck codebook 256 z38 factors [(x34,y34,4194271),(x35,y35,524221),(x37,y37,524221)] x38 y38 372871 = true := by decide +kernel
private theorem k38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x38 y38 372871 → False := by
  apply packed_sound C codebook 256 z38 factors [(x34,y34,4194271),(x35,y35,524221),(x37,y37,524221)] ?_ x38 y38 372871 c38
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k34 C
  · exact k35 C
  · exact k37 C
private def x39 : List ℕ := [131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y39 : List ℕ := [262111,210943,196583,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z39 : ℕ := 18297578564578329474622625477382683984573089115232043085975990615564898148850605984659541269271031578201597093355738976275856420325030823786760260225552419750706027902083168546479944325364380506147778642467431100404206259826404512296105200437008849996398849755430159338570382961100132064692833663867427789816485387515985113887790978225762177230846826933734784052999798108910524246856172504636978138938748372341367660292898537538843729377128603479152983771400645609294610736895229985354693755492673477761740995893589800671328786328837931822215117155651247902628949524439150546710245578065139573014824177968455652531793709625555904676686454458615453067353556146694806422230477053431675155854287146088974275993122019784482896378830138279670985293590227984222149162698591686027146982511977575049753110082090340111067238248927485958212980279600165409822217970193436539899925804656382748175348977767195445430195878877251324002221608476835596493601106450438647359356371193232749319869286664437052447723428333239975899181757060210060022614562953089704286373674846398406620677619689823428526545480540720670502617051634537042797748204464760269075989420306728144469388159714411543325829343809652896460528872430056202412977617264803449119932659491186636909021264539908187421861734756119532598708617641490416846242523051594287073793316598241795310501512891115676746074723271281318311912639330967407738971647400715956957665468707994644827946519329631170958411913444947902579568999376826316270342816219455525993986647452117551366964529480400529806001730464273940843449980478922585338617496595875084786652978187105929114772000621274761457980077401249092049337290418527582836067480318328546415407613255239461984385941895245172876205400218717316121886126619107919098073180531727653645042982690716022913032494122549427353461980517314381477561486229057194423367142915348691402498740193512291794110845828516129682862552155553531755894040152186372170845894671398062050947483637716615583565705456399135288272046413968053660213477375841742774885694539313272002594232945338499471610743450868372212249436162357051963945569675046978065785920546208177871626862601385562459009762891513570305913421563998432067780929702921005829348323022607674202175271242042921791479702426153228686545168309581945712087115796970553495776039633911726343306842134194088450520598553997350892680479291415679294019006495503139714281600593012708395935423578763609980815625797677455421887355950880726975756372063818502455457939887514509625535247696729856917521420138649508265280048366134014889782408934673628300819371053176062846482359713980304625846447597268251613972
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c39 : packedCheck codebook 256 z39 factors [] x39 y39 372871 = true := by decide +kernel
private theorem k39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x39 y39 372871 → False := by
  apply packed_sound C codebook 256 z39 factors [] ?_ x39 y39 372871 c39
  intro X Y N hh
  simp at hh
private def x40 : List ℕ := [131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y40 : List ℕ := [156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z40 : ℕ := 1028730633981513027761426626041731869742305912867166422376427521494337948054349962343495912566955579209237220124126261979390175630866090117719324899076151819221230702053002386527317730616130800561855638690575139165508413766957941293146957778735442526704502987945634350452314753601340611646333454845124466239147660236741070484682958078386221402702023710742059063840604991709739836653033745605860092808165658877588683930062404737090279173742651624283457670001656852835180171770735916166714096637904945917524452317340542458650349734870125235573935552108615465453135678258004111905259640049433437575055924275558461782810552553334547991536950503087974788389517370172328645273949300960046257916770586633390147835555664187063164265645733144141081639230590220729172174665625113763299068380955596838898570627483234991285091346255405862856095344261647125641621290309110552579630981705765301516866242366449523196197348349148360426418778574854645603728233008327066752265412741423228805750202406565535504607283755264736824884228343998646605767373654189404443894156216953973546657155294151582686940625241054900343648154810787452440533343488800806939314638430803226268648095825320816256021621014035653276739784918209478447570384270836132512248314895846947966581390304588998505438077593916325044186584323881159994347791606805596450062515627112831652660176775066507925177379970121972544582316183391117548811906450996776988983794563661707365125253146738588170733867235039300408172754308657996582567933269035507474833469376567014093615982455045779763826208316714415549816463205301691579048303861992549717229022142009968090573898631470641751838346997360392584575551816796086322194711519429795784112744886651430501714627425516683138104168437854837458417814580543331250137576962295137155652612644134523168324230925568467901254789029992657438866601837550498897522641371770306408025364
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c40 : packedCheck codebook 256 z40 factors [(x27,y27,407221),(x28,y28,372871),(x33,y33,262111),(x38,y38,372871),(x39,y39,372871)] x40 y40 162947 = true := by decide +kernel
private theorem k40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x40 y40 162947 → False := by
  apply packed_sound C codebook 256 z40 factors [(x27,y27,407221),(x28,y28,372871),(x33,y33,262111),(x38,y38,372871),(x39,y39,372871)] ?_ x40 y40 162947 c40
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k27 C
  · exact k28 C
  · exact k33 C
  · exact k38 C
  · exact k39 C
private def x41 : List ℕ := [131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y41 : List ℕ := [121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z41 : ℕ := 3759981720026737344057863520815285195487420330457471436991725668987943331764775259154885013143669406141258577301622947836561433539574396877456239274178600288194981035386766248423153271957908463922852811056931446493900617110908463606541981849831542212202080104053843038717475610352335115029840770997852576035512894557038520024492365902185031318888784561454867785397088075551046449855094678149892632360683746459279871559368000906160878966729928280241991182547640138625578472469287142144935432124315713453618257884264009864454471826843193752943530044511229626375841617635676707488608341684055873083221033865068107904515353737606876148651104845726991788959726086729283615245838458309560745012130823169770050078480878934542911848565513029104440336023035401529579570815606018113676415704448476978041311802391029978476185975120901375200453974411335112839630867275115732496045090982738944049832312551051318670914790081745979984767001078990446715063597037482392325948230726158555212676051012137692717471556229949060540843443358855670582090256886839248802020606099395900980413463051775588734180232073167533020897579721561574034483783297565473489974928193253440651232901943909393089497147158977014132811720182043464401607715803464870550321991117050597764166218543491793561806177170447315451052098067078350538173864482055046033482711277363177510578777986466862572257373707519828258981029528585088902649635484272928964695842356244912065942855388476441786593082959078381576535772951157003513341440658575089360412141184588145529991836657098906201113601752342543618016667597638934986054200931951682631725889525632811873073636817678332382510582540829819154751083439844277249406479353282862180113140746644463509143434964510984238642339295178982604460769548041493515358992026739553264440455857360128294893360098469559112091928607876305732983026898603098933573949693949937902446890735926569737401967499452867445168153139572702038749207385916364247143021131290463296150286391127133547176080061582311870790264234791272418710531060606813920314615961097628784627610657293224385615068170472894325971436319583465654162885908
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c41 : packedCheck codebook 256 z41 factors [(x40,y40,162947)] x41 y41 132071 = true := by decide +kernel
private theorem k41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41 y41 132071 → False := by
  apply packed_sound C codebook 256 z41 factors [(x40,y40,162947)] ?_ x41 y41 132071 c41
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k40 C
private def x42 : List ℕ := [8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y42 : List ℕ := [196583,195071,182927,162947,156971,132071,131071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z42 : ℕ := 107927442304323618028787040597337580242308028044882664220189273641734288294365454156830162685192950370042644547070298048750441381184699772033241639895501016740896913365384381423980574919659467123297478544883258034179236862030285803790225183501831295620471198086504759147563176308237324710337411628258011643472199868649861040903461653457641363794918508784192875776762380943479196558982534102436687231124341382998627427649545126725785073801452849116525289034568026881020858935110641970280241633279738772853094626579689012635533251786752880941074633269560194726498991039838102712874408745082737217708501470373956525847189793192079192952386366294582983800074252166424368782469341703075612345903658156902982456799543505160033187402591375880199381081788245971140817879573739085212864324047784667460298745398140284385529678588352449168604779523589123297507417129551144942249031567364069566316409010419197387152767228153242078675911943098500645859376118459396536108492007346014140467621369961051344934089574126244753896034896969907266500216516979173849160597371039905501918701178312247397250288691435208530593793367637695302593147869599543354664727348133923383124739412800447686247995797438553284977566891273928577634680420498834425180991405977518777051706387327481959875334280028634163271214686317657315523142952290882895776789673292633616117603417026215430962676902805781093348870736632895328458960237931468633490710080310302771892897725293285183848524270752534371744623275357325232281133755954594623352006101291497448777241504585894965980716126644439828920520493988758504955701285146200112974432513593944861324951802825925858766324229402361187608615280657198864140895878975681788251400580623622269433214527930765618444795701907821045343215772876595499104495251114932605382244763748919197763844659297820284010734795989033176984166556405138201599599043972198560671173736431331511987541028457219055357415611390476786879075030991145927184773831780382419980477488360669049708723388606734281227599790148427948750354793672157943807991692137082993995674942156696685835557108681852111152449898042542865536096976360092957119862062109574550530677815665748577213031680063085575016599519921206482480051638230042951611985116690485330413267782610984821646286386699123542226718050392009692345140491744716063790642232896308779148574144944583340426724861713881823451988918335706569964340261599623098958624799767497866459818711847289902835377625631865699220059336833240499973109247733970550810270808010775548896369312519792150669866521108756
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c42 : packedCheck codebook 256 z42 factors [] x42 y42 210943 = true := by decide +kernel
private theorem k42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x42 y42 210943 → False := by
  apply packed_sound C codebook 256 z42 factors [] ?_ x42 y42 210943 c42
  intro X Y N hh
  simp at hh
private def x43 : List ℕ := [8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y43 : List ℕ := [131071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z43 : ℕ := 61657784013996389588848870686539645122343577171077849005166542420999973714311716954590645091737649710281127120980460399171427362713126121373171635978596109831642739006195344248356748356986881426577055720408616129439694846676122402307163157626440381351056894294821831142992457289899045505941534583208915023966729698589899864278756576419398422349401623437578046158485518628817077563948563931950286642707159511503116813250231137080360695494487975994463385236194764574282749944001279128173955427676649257499928196406600481785938189640601996609487825804637155946966426490511157994609722977474453642717622341059257436660342378910241198013145351903911963666621719378238935819542890614928246586403217467829202953271801124764091830030549308962185828663092946316801968565714651852576287341307274409764098440434225634175116656427868914600256855397312342054114119431240800701457839262740515371496285839765921058832327758442165739521992787708866956118695220397555860127703803569194079844474373581795746750359997574734298439431497582317430761794195074270767206988819521484829680323803046476087326704513258668103086525188345807347142702560134110712981993214904899857427301464552186470151283940332298364436903533077510566664551257972161155116797702670609418705590482647386282393844513536755500735075948798405166091201069327693726158485422047166963345762461141166985322403000185141178329862018193084854192401379689830566422204335778399482076668175009556918410425630871602558752095594781915854987118185158884905309234986453775093764194038827259811218115259350437842835259814041614157728518632805288374507126394536569917720170404726570476956334110095153483213546144901330324072033583449526929236
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c43 : packedCheck codebook 256 z43 factors [(x42,y42,210943)] x43 y43 132071 = true := by decide +kernel
private theorem k43 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x43 y43 132071 → False := by
  apply packed_sound C codebook 256 z43 factors [(x42,y42,210943)] ?_ x43 y43 132071 c43
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k42 C
private def x44 : List ℕ := [8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y44 : List ℕ := [108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z44 : ℕ := 1903230451834858196132798080269112893462891787704173905027768694203343206910611329270877521022806857237476045294028276108114438421446289824306976491765245512160236717149304892685283542445139943707822846083511615996590651247026220682740434224878291363421509485043322347245762193400804575427730946770126784282306599112837591861893318517380807256112090865909977218420700491157514832191813372616566888007151698100165573847392170987641080595455032959372726513494806400997661410544565619023960528095497295943430687601375690231539053299609398412788733117118813622145137460347162604447279968122602983095026149636536638706275525527144159102782453031289197678031328814325142605783179359467705020822248183893867669128175719772133488951629710557096245535108412879306110805335880053697501755799236170927963492043452828480714538744557147776640560171891925235414835665835676529668514889277599786779722467279354647325615783108346278836413404499600273603570224641871063941810746658947216978652253806457138242410570385483343476292276252219552929262634204862069715063761392004263796215887322597333955923986626240898709284939148447543907508836832613372640876726113301004967963722303470546965247024752831031663031314896455118258026217531973193587100704149162316988909284017702012845556801697156408433120791795838117964698526753271880627106034082995388534834319040271538361254263650380363903173318346018779761896002498797530400161315461436509450102461704348428825350865117466231704014860695066548582253624132227652194931696173747698117510435419170987698910616950852828990196967893679651619855940191229411396177603439874948723190674988511409088790031883031300445831999426811833883441713626
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c44 : packedCheck codebook 256 z44 factors [(x26,y26,524287),(x41,y41,132071),(x43,y43,132071)] x44 y44 108631 = true := by decide +kernel
private theorem k44 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x44 y44 108631 → False := by
  apply packed_sound C codebook 256 z44 factors [(x26,y26,524287),(x41,y41,132071),(x43,y43,132071)] ?_ x44 y44 108631 c44
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k26 C
  · exact k41 C
  · exact k43 C
private def x45 : List ℕ := [8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y45 : List ℕ := [48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z45 : ℕ := 7569372802798785089319482675944894064095913031715937512676958919179107567060845700252990428497005249919905514256624998573289200339024960952225570327938073909106881923942368047592469855611766533516402620708874256976348445082265713433022227342564376612208292914809969751134269308114303598902618944259756929438116195390387666641992734403724758740130077498482153386062797363810279642560823550854806640595505304999124032767857985204166691780280370317936563214582843424234562958125466345187782080478399439827466415726732292732735740985032907559316815134377290046738703790248521427128043547630689368322079708067697236626178330950982267446499460341350137646507539134842987324135051601362889764991627057118472650903530236089385180954935301387207878073984628033685144073712810742295731510941260657724237954938391095346182103027907037836323412981359272366075059384837771240723902925290909449066672100422789888428796010174621540318167600819958000055004342374309090739526142673622484139018389594888728545405400150403803342261141679575894552701339648010145518893289417239087225891462112373289510406608853410884479594093269077008628528495318921273483176751444095111946528637671065013877581875904033287817380958693293778667155668611360241118418877562957609367182074690052511763667013656499220841595166463616450895795448673678065888921811010058456952721438843552137028577347260564484262833188055407399125841690866801826746656828888270642060415003679032618342474024033037853492011669301648767955915525871909289478883633894270177225039168804157190404226530708426237334684724237202874736462679700800797472813214301218471549048397942967709231790838408038589032286351553417775715412
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c45 : packedCheck codebook 256 z45 factors [(x25,y25,131071),(x44,y44,108631)] x45 y45 79103 = true := by decide +kernel
private theorem k45 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x45 y45 79103 → False := by
  apply packed_sound C codebook 256 z45 factors [(x25,y25,131071),(x44,y44,108631)] ?_ x45 y45 79103 c45
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k25 C
  · exact k44 C
private def x46 : List ℕ := [37591,11743,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y46 : List ℕ := [39551,26161,14207,13183,9887,9397,8807,8191,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z46 : ℕ := 2626589662303438683909300099261786502710061941070375753965134083598482606392297090890504852284138098075077217392397267870218372438917326295587493906404915544480138314553409311243434612456456582027964867738616616310084230303664453459622867338575676089480817254981800449746267767103395534006310617860452124405466585033781865743635760971847257203071788930008520035225029073360899791576560938169198849914359089124569265611384793120335170114563935231372817231150405030435453546513268046524838574693326726693003939693204693510951453659122543168855712564435627731629178788038988690169048458689948509715323143053585929278427570980882483047340125876400067281622514808167759735722335099479671129367878700975068402851800561518071910142237255707416163302136798413174199089298195736496571419717230636720036114246132587968581859236338541091474447516038712541165446309451638913277251324173003349705516302446688068057449200065203553729261066538121969519093933974082467842483934037522889628123290875799510607211399290292441612471433349479607623090311730143942222415696550612592090561794467049281122649420545893025274699878915211724345980774670165232341657147277485746947946050317026227031341640389038460446461683879306127950190765826944984665572404293187003949473862351992174376356349292603077686911234122938665749192045196050818217037131878657053071074428704497023520819330788042068399064889012803533039081814687614521552226704419321199889788220053085824271584696164078920272210329394846331376416660165041577570482175133922517877697194378299804155008616766543408453758936812995354779108115075310885558727680105676959603862337365561378075452873940639639955226391006821175667623525593634247397530214860397601516829940022933167973764817207679385780926511394657011563391082036041492290626954675020160563498593306521109810647876843380241938747028334476514617112619128842028315905882999049812
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c46 : packedCheck codebook 256 z46 factors [] x46 y46 70457 = true := by decide +kernel
private theorem k46 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x46 y46 70457 → False := by
  apply packed_sound C codebook 256 z46 factors [] ?_ x46 y46 70457 c46
  intro X Y N hh
  simp at hh
private def x47 : List ℕ := [5503,367,127,103,43,37,23,19,13,11,7,5]
private def y47 : List ℕ := [8191,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z47 : ℕ := 2741000595777098711446560885969797723433036343513540068444479222741129832141178581183481380392033783286740578172911098484675995085794895870713296461217647306296996132667097581320532971995375410619038779410093121501135135707557245728524047200889711198886719135675450046609458947146173169971789287040878013808028289142756571508873646594938185981904699528610960393796259285854852156955029606153419803583866847976810783618248900566147963989688805643577724933713858334157782879329956300031709367129927734232980538523176447835459020599282201985498404972381804054389071599714000261784940569768651517561282931869762777841548266517988104251821942204271640915041278093251711813498451184934607511461712688837308327717529722886084480216119203438396208954794989749101855651493965120219295462398268287481451637073088629549676501717923868259311797809733572793303218333662623340811624978430597580432312749278051721740514781028720426664989735628625542368246719069933006947745246278187966482472262358202262129192803749918767823041486856944746742327483660766088131343710096670883820750175250638829979864147092491099132874097716849663152650897093893233314805543556594059654036501288048410507160535278398133496731122638459947545414837925223695552357715464221035516200811336259316112222267663860418240489109880073876589639878995051154824660694208744320185960567567900249123865442145754805935371899465771163270706567643806494946099369355919225751075169161358199167803640366752910734515738689333055125230486361711839857482359365639219042524251277022250952864341717941906267143486353690287750882196179668125471924967563659356036850654066759202878331780733603571358996925147896560979268378686169683653038233399675646550513235455909584748902845572402131646886683644021529235967474871462748140426691254483048551102080098716356952359472820165925036088020479155821764770646388646163689216713050106337728596
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c47 : packedCheck codebook 256 z47 factors [(x46,y46,70457)] x47 y47 8807 = true := by decide +kernel
private theorem k47 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x47 y47 8807 → False := by
  apply packed_sound C codebook 256 z47 factors [(x46,y46,70457)] ?_ x47 y47 8807 c47
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k46 C
private def x48 : List ℕ := [524287,131071,37591,8191,6143,367,127,103,43,37,23,19,13,11,7,5]
private def y48 : List ℕ := [1209631,1048573,1048447,566911,504991,262111,210943,75181,26161,24571,16381,13183,11743,9397,7621,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z48 : ℕ := 174873030195209352206515457499984033207248366847524159634954936825953360425982003775142030737314762637266596732766481092018742282426112702157111572287162615347685204225351249804340411581527021586952304394037380570416047681552088359289991709113246411649288129352994358137988281383911662704097469957269020402540404128077437855226952544462667157231605567463299214501772269421517744106560907853026550458969586013121295464314930776308340823761654773228612066041076266905620219346385507283995301956683831659755784652504249388089804623380010050349334764506960859490169292555349675213259580037487946140578096823675314464322410700086048849627110028054959265425670011677007971252791949564079450624210617821040684347540628760626214188739870858495277836963461049693423408868863945772401747394470480939267265424073952517162743166969211252580459740830183275114827754250449913652323221824962125821248663372091500915782829548443804109882599947842201976826839458300124711429914690021883280936813492973790499818917346418344121605935600453653538839588618759402557245248282060673302908725074828306501367544858299920641280198947130055694947983998448927765203174009563611866086642519323916121593014646438025700007463976236086064761832435042479478254178467353818230932795026586642002276426112006631665089434006679734307219209193800531866938003018781270112721592756632822893726970682566734088749569417091526386775136746549599769669064766611893467018015575619711121963326691406797894645205026959688357102906977720465556889662651734601753772212109668881249771180963462124023830666975323013745902940158962112365559903036693810175909857713227415506351878274309893512174739140736231691209978685108592676595998263924277020484086568160681309410942476330954660186312158498839903216389264521938020118811283320630562495274687063394942070722427828412889090265336957722288224414187296764047159221833436535522561458806441554727533754447056575041390035843690343793149874120898321506144966089862102360905089111984984023341991668639879454744852243451520027379412
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c48 : packedCheck codebook 256 z48 factors [] x48 y48 1572607 = true := by decide +kernel
private theorem k48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48 y48 1572607 → False := by
  apply packed_sound C codebook 256 z48 factors [] ?_ x48 y48 1572607 c48
  intro X Y N hh
  simp at hh
private def x49 : List ℕ := [524287,131071,37591,8191,6143,367,127,103,43,37,23,19,13,11,7,5]
private def y49 : List ℕ := [1048447,566911,504991,262111,210943,75181,26161,24571,16381,13183,11743,9397,7621,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z49 : ℕ := 352498953846229865242316645991123967010249522024073380220611859047829125656792974581131274742961909611509599750133438898924061188928395674562165725579073566021848933337573408468356357259808534497866898431110960912638793737901747364262312684146898967757792628683603796318648880614143475920796922320819835312972566354166285798171787966341705454951687563086600256989100740333761903417321615113211995935819144132598340717035265780341046501729437762183093262734509586799139913167423733750129116962895083281865258115588032564822246699081191316925059831739963709496485446537769744264450637580683045364340083328169755737538578905565105120345732590149630631153323819497329261151521914865607374277830550407686617745190156516641220157974816959739688661948782781696203757654091281245072928357058845108948776190584357515818026783159086819694674865707977756209659331354835520508635935628889417671343939064236581835271391845986458317032566209044814032430072928381294943815123434404330102380814537632333338274658795540950073804405091146129738859612672358331307668465972247358184431935799081903551769268877864528253486871459926226114202769718444702897014349549428439213961436264812997462997782104877525019965244947292304188055827493889533553056038122898457925761391889144742470128528892553998235804739692407811740924153961750065449777096014366272771963701351744871065571199060719265600934046131488322843374560269718592253081210127776712661714307770219648311936220920289405880109426325710974421087647457908683117058079771407728486823883086530489366839491806084901868489783310687671320830276603248784031977639739423784434960950878470533354301463088876910196846260576193611181237201529368088456979159686872422534508870216277668349786103739297230959872384486199284113659804879085120625088717884121220927386178424266011588302430770183255518213306969999533013721205510181053636890792006338391987850842325430467824503738264311644446543333762337918619459530434550398740022796089297391383596836594181622355745363840993884760257444870277483477531717016230505319470616343595321287466666170560085175598230294906387564793780938048548465592997737006258191950226038477324024858899637879981827490071233140207091377804514357175687006225977330930745657027849505963057720988054795285610069285493491756568234318068111402091707794798107711605520878193812266810652566624990605025213140030031055120215075681809544997851699946705978567287128670454475104867639585802100418889630631394494490300727548825261481414899976619177102418966712482484221290557268
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c49 : packedCheck codebook 256 z49 factors [(x48,y48,1572607)] x49 y49 1048573 = true := by decide +kernel
private theorem k49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x49 y49 1048573 → False := by
  apply packed_sound C codebook 256 z49 factors [(x48,y48,1572607)] ?_ x49 y49 1048573 c49
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k48 C
private def x50 : List ℕ := [131071,37591,8191,6143,367,127,103,43,37,23,19,13,11,7,5]
private def y50 : List ℕ := [504991,262111,210943,75181,26161,24571,16381,13183,11743,9397,7621,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z50 : ℕ := 38014146899306844035797650822582380083863440168082265449120509955972699791231696378079111216452770271791396330010381424292994129605795784615245586985778581900676625290592205226742960596550897998000173665100709627886023781408620293997575786783611754324169347367420383906183678070992895427756959695163613373513469123049991245217703192990046625891383132630666525894941159301195063013750449419712080096580605096834407881230589018204111063158880225385304820926337172825706213051682199280885934737595117948757143812651813586749123987901355446533518975169932217419655981664773202941559806448320274126674406891570406452302515795095721689908306416604071153373535262768932657758865859444571354864536197118328601123395654446007581366021340974881671391716368263465887042169060008161369822480729708700486745687525553823258326529344952526804218943972136175500670111491845779982643355148113626372176610008008218738198447489215138912448362939269589221697634087051466150077677796171862445633716566157414613801448126606825958329580879047399112542623342801091673635226390027086129630622279174201504863487203774068440644204491807730633618020020181632239791787143414455247088607629817768897132554850861277349323646092388212426196294874765874423182579356648385471771769276034007192800424321363616419803578526917812156037760212570421238779504054482655471211824622087112838910350342850753858795492285266101362807954129652629797561177792953148953521121262784235336272507375782301847889713810626044719285102172902628443434775037409505658244583038864367287542587859876178763656841992847914440037216238735186243520069118910121816669491237698875861943782689533532343503786972749501793453502327716795565984596748854647639928363786091679935354120089947359254196251166357619056158302735183741670442972751123159376839182129125959215548999281985955994670051671033407363833582053739610105607285003188605163216482663293577829148867828376001291475530163171494026515282637282655585387497123128993232153115551346113255044341218954225721838143632043727212644437324195177581463019569502942206863634479152181648468933978910044693837118974615260027871440529403759289118715478303762456871933628583254979518884156533108199164047836000456026855580890283956610255530338351520118156954869966096433887072493826266220316341329241060646539646784932469023353012523535998310941623776239424276056205610062216687289661349622925409664998365368275508491610625951107261513088020488942568907380686071156282332497313802043495505393923165537068176982148043794084433317730780236487039770082093119479499989073978559062811111938446592037272264312490402674370962984867560479860670556032691845389326547926426929344540153197652277797470782799256121408997724022473489786855260898769579047538187663463341717435954856319645314720595101056274473924667057973920017358050308424719648504527856680535498742192969912398103832310846107116463117146775739618759466246596163592425231335490681668255604033619449198143247072461730439369898529886913068975354738184552029636564
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c50 : packedCheck codebook 256 z50 factors [(x49,y49,1048573)] x50 y50 524287 = true := by decide +kernel
private theorem k50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x50 y50 524287 → False := by
  apply packed_sound C codebook 256 z50 factors [(x49,y49,1048573)] ?_ x50 y50 524287 c50
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k49 C
private def x51 : List ℕ := [37591,8191,6143,367,127,103,43,37,23,19,13,11,7,5]
private def y51 : List ℕ := [131071,75181,26161,24571,16381,13183,11743,9397,7621,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z51 : ℕ := 171739462713321603088580427209161353073319377382854427199705156141121276208088101298017389897735445667870652198848293550393729899247662790194626773726018177202444943636327970772354633158036819345979873816892515409705395611962355383740063961747178220163053058338879068025263643970046884380824426978320259351496281236185844146447347100215263830451285038713846413288647208381856027478695051012529475061629839557276865129177729653699907238031268326407133800032057350210778880854035891964380571817851831919844325664353850279801945429596941251396323522202259863306076494687956227771309661034673039105757389486177965274398109448706709664388067490585954171927092614735061400277992650582897887268605337440527091611367884767973036831972062732459509696967528849460321169950695767450499040603955844927198030536942002641371771904578837518433558251376310472431102783591291206137386194857367270812827454798878539150337107575041605667988304600048686978600216575895570971997251579026902724570523977742330225142483760976357635230211662460038422254746470416798189893525983447421007230759582449790020245898933709428434415260902836066944665206106578972404972997268064466003610660081430585726404311393288840654934746574272691082363691995698530454405073466749598021053897242492670447169909747346447708299194043503976205836566235626680355299045787066273176879144962061984025715896128763828955638753779057992716569204508269618194582101080593625357377497735588542327274014588672112600370274126844971590159359608962020701699657018557019752417798813844658367981066548643267922059186235776900981486365595323179787891816839425441489879779039144819467374428849797175009112902619061142084712927960478298412098511918392491616485797674506120774835597780961275158141659673177347371902462034363826602068890663005390543661411041390669630335472657983787923199687963492483387167214878651625394443954804321920410259810274034821998492320836763443988655567546547750349688277605158990462298329516756764777231564918480319197011105631831972294070912445619787209907168089748411457598591217528808055370145177918748753749747995860758957349970873555086398656052678920562538073069915459619344133384926044961617276413021840764013643210772
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c51 : packedCheck codebook 256 z51 factors [] x51 y51 210943 = true := by decide +kernel
private theorem k51 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x51 y51 210943 → False := by
  apply packed_sound C codebook 256 z51 factors [] ?_ x51 y51 210943 c51
  intro X Y N hh
  simp at hh
private def x52 : List ℕ := [6143,367,127,103,43,37,23,19,13,11,7,5]
private def y52 : List ℕ := [8191,7621,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z52 : ℕ := 7146493311735248051344428095626539911262424567633157885797505070046099962782150799513180925512278854793275781509468393089658576225934810669689032723962904674615736003632519479084973011423943692920600039222844682521549959279523765346052231480797356947772696163244783161057779968208012158833549280116939639391677715157460640262362667715743227090092403560990116967219526115398941308075415898162168080737781437735460417660352562441117982482065222559313731824398828401261104924086268142929715752677785614724705863582725974297350834983247247952922338066635116308894443852563644456128393618832146108443200337423500839747320876786436108472615290736515739827735768658090199785837035608168688988431096273278993453090573440686216211061273538260247566695635305062017280593802590504153700749699377508457659535687007833203149907843275898675112236756502627625914181386417894189288459897745489692664816290637688385195379522001010098382533466895865325516503280239945864372528945549844170033819097955548624374324729254833747494862844113742143694667639527886820513473158240464023558197832152919312349525837072110168034885718984034806237082630541145565571651002286661394068289919533783571988844056734914164571617680323307933340891141294455719344884048014822791283024743001048547300168884116284879094635799193322183155885374816185440173564825116149457154113776413599366911482395328789780249894612529979658663250176581898058886090043858350492872092600539589031275308354391189815740617892264860270246552053883381696581169411125614027454972220667372403374275346151481403022531372840872386810937531518427765038094111544752907298166891018949840931551992283660312714174683437281380793273015961566474061474661181248287902691697174409194478195924070347333732777259083541514478885989382635166231336284172788623169081956437464628640996267793838001390286893664988382777168915532108019452343600661275581908843870035277494689165482973061415020161132633255406112398077406489955939106336491635873359116724717536238822869408301074715197073629148074716886127807075632069880540329142094103594405235035296409816459965960414109619993137147342002810409291879200027270580433928185981546216290565806546656255390205686251077330078526343065642050265813256939952640778441902277489637873142201112022569172756482278858974725462371130946533702523995888903880490185424707188884556372732983330921364129308066226935495945052542903418743367673072245267979393211563017971335661795945756210688796318810729500736935357010763035281194306686510725454405004653618232588877236650095990340210913494724266407772609653029172493426708
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c52 : packedCheck codebook 256 z52 factors [] x52 y52 9397 = true := by decide +kernel
private theorem k52 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x52 y52 9397 → False := by
  apply packed_sound C codebook 256 z52 factors [] ?_ x52 y52 9397 c52
  intro X Y N hh
  simp at hh
private def x53 : List ℕ := [56821,28411,8191,7103,367,127,103,43,37,23,19,13,11,7,5]
private def y53 : List ℕ := [131071,26161,16381,13183,11743,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z53 : ℕ := 5351276013678822854187148448296983651782243474046652257490350915610722334457200376854743511388436114360927798224374993436416888426561816531148681020399610139501384277329953114172527703237532312606287398582211144402508732583110991674998118449746732613374176957341819385312248561147516965496197267720792323418913293979697846399565812470656101602951384931659222216915585179882091168078891110237506747066147700266345300977642910224964859745426639092974435975666957784453401656445745116099549330856495320525770414306893013476951607695158573153959757478240212821175846440636675929873241482846493329841844603465623992452784799725458464515285358380919748357023788520939068593248766983226168349636763316495325326993343866579889420248748154281205856610602071066013478530348600908371984276270743283456014979615263963167466291676559152660939377995561650211991905784963685026556516656837452948705226083472703527541624183956272539479895287551204348210546110628043920223811585366512041777498881133947394814383088771697470725560271520103977430555297153528702539587681342831923721500454052369151255324384648314153199089709706638096331374260653762462741253199396975943593836815141225238807139408280132998538872587314477988830213854143049137163698137157739290778144448185658717240316106689887683372869980342404514855510854505483350099207540975818551464846176082439992775611654368210566791608778213525669942046978893317316713671787697012139851407346131154956647840795650372114868676813062976282931873034893828588923623166932545065832225408016028451970347715888451234171729090914164072030042199137633064211714753080147986899016406707791439383952428718290058531359771084685266045219979616830261710953305414482881617709733027750031785869396408703625158647232949259756304782947439797732060002490941752413862063515510414103165788492630872432540195647274622996
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c53 : packedCheck codebook 256 z53 factors [] x53 y53 210943 = true := by decide +kernel
private theorem k53 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x53 y53 210943 → False := by
  apply packed_sound C codebook 256 z53 factors [] ?_ x53 y53 210943 c53
  intro X Y N hh
  simp at hh
private def x54 : List ℕ := [8191,7103,367,127,103,43,37,23,19,13,11,7,5]
private def y54 : List ℕ := [16381,13183,11743,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z54 : ℕ := 3731781292971121235226690105804139548416670405749902187968567083916593420190072489703914184449658767127261270067566079729748270736326473453192135926927367722764371286997159873348012094899972358648749476390658391137014750560777546811544473926632696255370564371861608065270354938181096619486920707569009823255607623432992702727854866537672954242347488444743874673692705867269589917641113048531714663672407807974683666608286294904290174386072373260929357039498534295219992247735850841355089946836474378480670379674456634985547256757899187491873089348061859828449395627447184258535117783609674473754355486044314592494546083134324602824858658738132299316522342676123485897559759193722688470730012885440168504427653766775622990069112006342173692862522389189289452904174730185661598857627850547341489645456595458205259961684662560780869759295691285111651926142142226974673724266196945963083893595402900867252300853915635482223366521855657428213065215118728640019433903665413296270497059296958775522230313056571407938808330543057471958733030044465332285919116912164113676279762609786204256668721298210985688860917699074894362093118400441381887032075391915015658450621242038328969076671950944086981843456283253180545646422461285068623891749737342345786877626040837100880275147323932191408316657592043514455425447828650788928567934185625217996193025095884068981232624203930156071713373404319231190416461750821755025868075918944921301112085115836608397385966493144466327780519421474390538775062734797102677273918150717511154940299674048884087681506429854564918450719291799638197035436133331409150707424417175908857822693638368474619932796362487252965283003413466353486528977119729521128541644131539466415861604090869409324930265697993113940355848356641402047674494450315263422376482942270920293468250976151795142056685545233920014560826285997351907982708780564381168700177496391682530837421182741909418259634525398699769532660401246761177073399434217505095387767384657506033447229600153338230039521103723820729407207263047973453887698145136169754516922230780179876300766297520028309041727457604794598286394406000798840812141619937179760188809855203922877696811560853944153440059370898656614687097408194555290826167052102692342029293473100035391827946867142169343680180019320172521891092234071844318296951678267648123024890795416625672360890991731794402008297752670509238568636610951165432874250169140075998568376667565818730654897499458617454349313147269588760791588244723785072288981396525444305417784775609975084651411089930420633108816026239396064036193615464719477670274492071816225523169409457623209013706954017061916277504404235132321095449465426905432520342097029437634119773898654492812695818900882551145759288664174945051412253036004468013411616231996035724905235890387293716453752608142765170772
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c54 : packedCheck codebook 256 z54 factors [(x53,y53,210943)] x54 y54 26161 = true := by decide +kernel
private theorem k54 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x54 y54 26161 → False := by
  apply packed_sound C codebook 256 z54 factors [(x53,y53,210943)] ?_ x54 y54 26161 c54
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k53 C
private def x55 : List ℕ := [15241,8191,7621,367,127,103,43,37,23,19,13,11,7,5]
private def y55 : List ℕ := [504991,372871,262127,262111,196583,195071,131071,131063,66047,48767,33023,16381,11743,8807,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z55 : ℕ := 64055802894833113443422726383367062158208636931054437076554927146504043171776635889684506055416086506945215213074235324129665346782537572135414700839377825775009886935031008572581598796036819679295672205667465183516405994512464033493392003137316580188970238672814942775147072650089068284642018350855673618940834823648295168262961622993560866817591256967691541821505439996735171759744644608314945293497160486287183245861123844780049495346733810774672287030958808574062267699540289298107291790911787348433639742546196146538447154367285020830525917643355589437599047271886919483605201839765669608433203258662776923833120511501769220742935571505545686685610973972271232678810807537698752932492404917456040739297717573891862656388303583152037645368610089126307064249222612976688671592132572829776840608426096826261123811937791575984483089913541147764520142266557493828742208505315398218133095604339212585598019024264719067593564730666647287038711041302941453316593886903593182530052031527583126858088603775166909487840069859029977345382081152149374961361247203201526551727052183444769352224881432909215239146829059787497552443993613628107278290058144607934719409569074433765348890261224208843661568313230129246855375670929156272155840744762649190129292179847769309092772324383259592921453664382295781927290186061300228018876390082264503275310029608835870522887174987232908111033631261223463925460178220595708119257285854788341547039548558349094932499153215849901540809068673173117099619072585123884051000743159206246465901776923707956505287831452627222648854348458154243365268119757444884739645627258140696819899799222454691703390702635154095118499124146757694733842716114720316399048881764904076386405775593706326728858701462512799404136415618767080294619075716892474728800011363228969814000954682840532444011017476646576859599262322569117426923908740944803199484548837608163861952030292112483523035270462841876006740629727584356286893643566762148660265541292504870813294281212879295956
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c55 : packedCheck codebook 256 z55 factors [] x55 y55 524287 = true := by decide +kernel
private theorem k55 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x55 y55 524287 → False := by
  apply packed_sound C codebook 256 z55 factors [] ?_ x55 y55 524287 c55
  intro X Y N hh
  simp at hh
private def x56 : List ℕ := [131071,16381,8191,7621,367,127,103,43,37,23,19,13,11,7,5]
private def y56 : List ℕ := [33292033,32319487,31459487,23411711,16781441,16776191,12482321,11184127,8454143,6059903,5852927,4226297,4194271,3901951,2097023,2019967,786431,780287,757487,699007,528383,524287,504991,393143,372871,262127,243871,195071,131063,66047,48767,33023,15241,11743,8807,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z56 : ℕ := 2500616996853068022365889294870137282801073835112491443855453705490548282243891772092821411933645724232693572518619195756474775068615207547307738756272451080185353583105240735414886715904275291316094309762386571333686841862753657606132298946168924078732579214471406563628685076247141741419039936960369380487596256053034843476551655973098379685050066513090327311700697115957661230009688391424528436745817302767585321818847392331640576467794667244477466256313281032136703180124988070868198575287217752415931958787082234209253895549486070974970666713030446938816787666538109816454569567552788462356334197725145392872629164007577695585355373119877499664755046617135275472156444432603352523739197107896693094068333479145801432058234588718727694143018874104829571701901684678799737430790099713735709043501731970916039757418171685438862553969572155474640334202635855280461680191561013738117308169708245886613150067654194372406814732281317783932492909033589843524575418423459509408054331693557774441629585783199565206973633136773994041090138151894225422140916127673299109809773043752561505938402356320423434312469735596671225573879704524224524740470559606387549744048072701889377587660400525571575494737083362058673414281231938835880967488350754969323910400029940601079014659048274991550244458086926115190856140112700625403119239322678971791190816444661503937155351052086240090813566910412037780146847064582107204595378214811740460953436652111808032100529096558374477156567529826616211607529134077037227323861241316950148487820092033370505867539499262406342098959340485384991603127591246419121013275119141748861204790435680098207579659987943624475566286017118701894802812759155252525465886284256189640553149156016693546243003120938669458986646685028582344663600240288587336502717065467690115609724630425243882649860055974011766655812311887812121722315775047428174994878464844437040754845558126770668465684
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c56 : packedCheck codebook 256 z56 factors [] x56 y56 33548287 = true := by decide +kernel
private theorem k56 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x56 y56 33548287 → False := by
  apply packed_sound C codebook 256 z56 factors [] ?_ x56 y56 33548287 c56
  intro X Y N hh
  simp at hh
private def x57 : List ℕ := [16381,8191,7621,367,127,103,43,37,23,19,13,11,7,5]
private def y57 : List ℕ := [195071,131071,131063,66047,48767,33023,15241,11743,8807,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z57 : ℕ := 5699700903782845380025290870563122222861294017433539128628673031599435957293977143780382566511180888439247251461261557297435386470239432938982217712717811215961546696513172532726369621441291217559372267015519710192792043027091819768849683996916405457875472736405317691254929356418000551156719978110403631020208644164823079419370614583683388018397513191467711899949936679768712976048895455731494678075810832853335258292388297690673850176586794651017069547224560244395172896861786370080921439120368915865209444753737162719000811944210829428127206911309791451070128674167519617649753607808646462419833084550472627112895145658571402142572136093520966073630963105585194882447589353136934116757568247886111661937394580353506630212230947284028470962297143569138941523819735027788703367136681963704461877403157603946812562660482542617300555981380971600110097862859551363859372392484630585165943209303988221825552303870181472589076992202545346378811153373322373054378822164996520877543847201763860969119947793243444564153996512246800958071611355387735719169928942922304247167310221105322430518516784662823384950794728452355667740724253345682544261221470665491723779462342229104140196312260040329142219355155549140131108319298548276069874785758672384365952515940656397537761306229842521008453683971712671938652531346356714658167956431497485243478737177047856431023581143232978199884094734171844421841224792740646777970784009978304368721380221838390536423912148160960026103376331499869319742879789467358138055380349804017777216128538326492000867403950803296142968641019785884251256303450983488610920497942865354991969437132525834001904639316004869102596204044309305766671733137048690324656908446003712717733154182562514933772491926977507322750926637573931503102045237117884128993576316911160158308134207589932422678346259087488327166516037555765101021357031096266940771876238914721400891214939763476094759094603206968740457261114221897941497641631465162695185462581718753979701913199861285976241906863267691942786379586304361519142462107860841878145613334218107070454831973384240126871901446324740471852185980145178516303240418581420907278595544905878574287526158074009618977489972721049806836920938646941557820141223016444434523444846001340804587028299137674930780347939466525371840543630572907633739280002329659627774222663533096382636386683541942534076031427630523849254622374212512949591499661884179064749560208314193787940783502414840035837290694834964212902210737669142413073591771292292106836995049943698360919105377884913671224886347148383428195448161384708575270092511096678691865520846117196769845723179689122140362042308368264807181377917728480471802399419296561368747860
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c57 : packedCheck codebook 256 z57 factors [] x57 y57 243871 = true := by decide +kernel
private theorem k57 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x57 y57 243871 → False := by
  apply packed_sound C codebook 256 z57 factors [] ?_ x57 y57 243871 c57
  intro X Y N hh
  simp at hh
private def x58 : List ℕ := [16381,8191,7621,367,127,103,43,37,23,19,13,11,7,5]
private def y58 : List ℕ := [131063,66047,48767,33023,15241,11743,8807,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z58 : ℕ := 19141122398554526805009439076736515447991240255162082833836647766466781183620459536456376607590562284504036637612049112480179207929302515001861034657597283590497882502010563761716591659345936782292385109797206556084048915774001276933057965524152813700889538873554836586789695410622589686839961458564478495906650327031211099089889005692632152269506708459416975872499854985586276732174895080829542980339916249918071401838834924274904341781452235171883086063799692479217406053332884624043472915659794075218835627031806865266842321434347436276916322117033248672851418805522037669985043032412441773854959055080374719493017910202695397292189357485091238630924671061751469699273116917118891835205258987073573772538951019014665984052784446270705795722624120603436480717691204088737352061992046684125083920830576838358832914082335542827780618934930838047802885078978422895770943795710585426510386896306947625176938815872328804714189457866448620343410990362095782518460694816502486719408226854607793601460544614172521149926246572900243650184948854384048902721102189554438552402200461006036629234984689959524605422131744974909204802194375248938263377403608302253478715779423492304480503405249815238536593939465315170234016514943264489278720766898366153206393521581325534681308348916267753194793804990335979484062474402721981937257885337039278383228396272627998468332535203144111912840014320279830142763883461911922733575999118236882816191218937635102676
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c58 : packedCheck codebook 256 z58 factors [(x56,y56,33548287),(x57,y57,243871)] x58 y58 131071 = true := by decide +kernel
private theorem k58 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x58 y58 131071 → False := by
  apply packed_sound C codebook 256 z58 factors [(x56,y56,33548287),(x57,y57,243871)] ?_ x58 y58 131071 c58
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k56 C
  · exact k57 C
private def x59 : List ℕ := [13183,8807,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y59 : List ℕ := [37591,35227,16381,9397,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z59 : ℕ := 86061063536613162815668003522986277652386414930186084315031287667405504047957083737656368773277154521020797382449201345385274595837157834805624175483824425843487313607082551960703373368318815441302908502418018768962916589138124015831260343421585600486814675222969727504630484305583505156374242219142789677111152440775673943692981370976500848235356052716912637244228305681837371424278461747434333440016750763846214788918800098483600898751196644568188530542946330303399866376776070714280223490086876672932074971163661437856691176122470512234391279610191913390710429094067019792718158589181138576063867445352450223404390744851611295404048895689285397601576987722609902178100076321352055238267475398710738647380499765161483548024928156623371763653049905234645017690708241774962238919845560548926822446099189454754615281873845532028274190056706971745847078031765426983150178067426856789693439938418130007193484462605702493634917967911696584365253714324116351121767450678579084581808814428998380343747201212670890389430215858966482635449780791480649899487827159154855106385971804175160824234564958169130503004610360174333420563530677273486250608607983123379540096852614351659809727373814351071275436788756809400015445351732427330353595396709231181285641387379489065810196383650114056321024123308709210140844446637271020881445640846194091179934347121749545191421022511719244473952961359041328317651531245271197239643218936136169328734447334887085350830030868852851168825572567240425568668043667929675521312447084382503625808939244737306015512630647616856892221386755960601204776253593407990995771749782650913296510874526689418173012816421893353024692029199744457894297720656356367119731775120028000197559841081553887721706351449914418920248222406796146929501219340009176476807373315802978177580880849151390650936200404541170530682144090907361560748670133038648768222391514540679847402160346195160439696017420565590419911825021418955544669894068633953025633557487267325505026990942169460800717893184261385506145880391304624564229770727300650103045115634938114398368175855652056340823021774423877129126292123307091969324708340931277068137426823216877800979940073260874346012129275189649506496659884640196104493586071000766237780
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c59 : packedCheck codebook 256 z59 factors [] x59 y59 131071 = true := by decide +kernel
private theorem k59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x59 y59 131071 → False := by
  apply packed_sound C codebook 256 z59 factors [] ?_ x59 y59 131071 c59
  intro X Y N hh
  simp at hh
private def x60 : List ℕ := [75181,37591,35227,8807,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y60 : List ℕ := [26161,16381,13183,9397,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z60 : ℕ := 1707911261637054357968507844559299299355282250275392870833085644678641469180110183097864116424284152104638902850664157732307058892107258510762989808831969350713374963745482957637787779828800025279870317277019928617567084787103643312536150062439123822789424162206432861360153269138954678984043673329064341524735285515731234656913952949509494637675390707634126845257448865789477036301078756079442816909271393170541638268001752821926303705540556873305703048256094271090509076212533226274315926848117962697775260807431484733235439674964065958233716472520214714746122335085263270682358531670914799270297136598170393443661317432820495778873846242077793234541563286632272175597726850948589607494890655429712239216743222081955173855721072103773605845751931088417755272013864588821830427378647328896136948278854197303204340796599003084144717523684968505667531477616331885705740022502205290592238530018820007508666308774807603883536140414668254047971372632310202610558745675951022609178320569125862472276533551050936454280063396807723785138405073728183920461687141862970010424649116245046227873111717961359949452712160372926601701080048659300254566472113952932438323044291957184445791435123753072624890914318413193150203111504032411833798110323534505792900614679282879270751147703378815338776345834038116850805716244997557099603200685795451370008823067896851125982917407948168630415144084487908419559323974058491051529670387188583671792278130630863150433907496329399393067223364821343997364736220488189817482981353135617473035172411840300082516214588359148539868629072730496314998392025649416409685827202617870236408466536840340351411324939623827000795025460137377256197819879195457904564348291171938911529592276990611482595026453874716407345122046866965636007921563357095418562388
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c60 : packedCheck codebook 256 z60 factors [] x60 y60 131071 = true := by decide +kernel
private theorem k60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x60 y60 131071 → False := by
  apply packed_sound C codebook 256 z60 factors [] ?_ x60 y60 131071 c60
  intro X Y N hh
  simp at hh
private def x61 : List ℕ := [11743,9397,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y61 : List ℕ := [210943,196583,131071,79103,70457,66047,53147,39551,33023,26573,18793,16381,13183,9887,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z61 : ℕ := 688483045685002931499756157720480074723695585345028807553711158037200189248344661229266903939514905844972047964923611056142849072417701825176290821136896247432671032257436557576118555618114991938382005032775243532260994084989814892335778712999024765575326839989286970258391297526884026956876308790477221537325955776596244708723644902721147553040019930986202711709288347317424513846332870927860675543595980295516586860212730283189906908778151346991259906036259093312287405214956355538692249382263456871046659370686532519340351316812559357513029441019729160066870585297400168233275958932265114640115935847662881109078698118455822477368278614108894539526490998085018046338823995697626193448005244594263539110479713424981744206074163864182529984290213960508495856981297274325237581802157827448242625804319508736339980494349972500484544831254285758492685168577904841591145084946021539381767672820537792881532706749910131112049414534032371665940026957337485417085638968285017477404483687041089218771997611103077872510046546953772921319605576772940135521895586832468780742284775697138639944264390966935219757779630872843883666777190254579599511791651303986484691147475216553942886125174018881173143544916950527582779097234460060666750060700820836286913748139350789314842605815701776440375077520359945596225005384518073935042181417912315787628221176992746354031516255250113504951104072477283697589621973231581082783589276450503800204410973062584387375640816033868147300632094199521930597863827110461496538684337783557008853988286061385571325746896069170793174077656961638432190538899762694161876360123341043734082968137290232483031159798892598208350857776540010395317365025049403886113601701827992925496759371660723010856520102992582382419600264691940268312840072076469713934833608670916524020113558125108203746300982966694121760357673608448729142248521854484838618009087251383106014807826833707891946202495293014125475082310894602428461968367079562428281329814915522554943541955421088034780377838814054824605968659019746638405368999418308803232354667124547604
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c61 : packedCheck codebook 256 z61 factors [] x61 y61 225527 = true := by decide +kernel
private theorem k61 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x61 y61 225527 → False := by
  apply packed_sound C codebook 256 z61 factors [] ?_ x61 y61 225527 c61
  intro X Y N hh
  simp at hh
private def x62 : List ℕ := [11743,9397,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y62 : List ℕ := [79103,70457,66047,53147,39551,33023,26573,18793,16381,13183,9887,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z62 : ℕ := 6734589739476074158584785779289845163978607086760082097166383455666894447330220570639082064500362600303191292855025721310723218522825065730485346653279252745134358158614724812983604478780371434472819751652823423188736442947270737720498867970004109020318370358294032219135556664554198941961042336793691798709857886672109590929662092107267139356738152028749329692545580331944988621652783808072678052802546052526546367895835258803908498480831530550955812077656027064174012727647395250924181549972425287992451840295143090129801460564772987622399109609248943277713712533347710191120067008745755124554498893982728157443170252506620315495238318880609557669467418184001804336857617585112924122943452080520846792653230709253065943977807773201603477627742647213725802393226745462336245797467924921185174632100847012818732401397397884147356090043573307789993033899043405516377601201186394130327395930194789850775144895264542770768318722251019114552569630975165700078366480186819812241864635028632537248000552053079599429837567681430089281680144656732003635139372400396852104411848045825177010057072293112827599708341701303442080773569351943701012925459470568219675862846029801902256365875160613639701851286805025427514790521269288863975038453498737603632387333155739962262814000681041361382602126348501440223215029701771199200732074974440856377756736650068544804452004388652868445651373857013345478033498001795352318180216959704803761186714482756388166937943846051177659558670531207263411754265573353645321946266521396474481547617760432873600367255250658065265522658661211457929282549793306985684006061184845758705700615279976623096076098671920166418285764106043019490898343066530343160322925864835396725429218098469717689849746832350065384520963672096729837154814090569544925045528399274852158883069674115607757169427730161626319794385540787844782705725920706646919655090066366563601604306637521900927531707044815039334149888592713548615918758021747563124014165339355335189844964653297878613966853305573991305036126582909037320702748464196733094084149665524975846488523796448010808177710726734675062530104776855829908670039894509452291960124559127187361436097691204801390249674376648804171409676767152260303884203615634189589573450443321234967607956705609261328271426072935341774538319710105315911820257132055847404715986066873289507839680461251386306129956873369914145080263698950038108342551450294301263608217538292941948489957164096554345814046004700486967002986311778757460512131993321952070867781759196824765811211087002778141837852168785985131677796984362688731439548098437746675278640484410822522591917899251413745467772063544093944032982698167496552485587808599792214095678811223116079004463002274661468939719083813001367220906674730078655326266407524331373173287289041644492391413954255034414071306554486469557827286624101226073607836936148787727056270950910766462053509770010580
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c62 : packedCheck codebook 256 z62 factors [(x61,y61,225527)] x62 y62 131071 = true := by decide +kernel
private theorem k62 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x62 y62 131071 → False := by
  apply packed_sound C codebook 256 z62 factors [(x61,y61,225527)] ?_ x62 y62 131071 c62
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k61 C
private def x63 : List ℕ := [262111,131071,13183,9397,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y63 : List ℕ := [316391,225527,196583,66047,33023,18793,16381,11743,9887,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z63 : ℕ := 27100773068461772586656312826927652701003744698804415976377898142383869240651864894757896204122876899080005637268960877249967862332317551833777406377799332542066628931377437244680428625602475080293624390134119859268197059374274175118245941600253597489380576799687587584168674635727456212591355048209387849440057953777843060395486586718596125832623798932635751681260537030817910818986611847953351280479727277061957019114868802144775581984493126321182778600776489833985743963449614198395450259716846546676548891240255766347994349741189837930775001473206028987503355277358358294149869796575355720089994447229675486763404649268222133590525326988538297189067101961163746030911360078037567207740556477138415760388969360198967878470612334885723132361302680007754905290179696814318161087099358188417873789194572034425231194605268646411439206445055448832104197031683302170920851139603603092644536155682943971574009659110276515785606364205238371351353941296185277209287769506913145821099407911674524271378193019820346843322722546499443768577968663080074978626698047553228643772543142177536875286699317985618238438338302070337542980972695138367763298645004844828143487596165210133168547373643669573685146094744505413786923662639714662976142108900133078180522597124083875640978218144067845962090519055418001289891128824520319968246816083239918493470497524425196176863729513306021147951464182807448923890855935208215421483547783940658067024679437432407982024112933008701420941479954585834661928829297041917407402496936436948016466207889551987144163267553962637556125836926298853500549594636171366229255245031493481601266404409155709383866119247481282129882135560340039668613009997317120832491877205630633904245685120547463948354555614677651832280052091157389720390345429910323240543926495232020910352530526774102162126737837932809789708945658651606919578871376413729732562144399615346137978835254289286274625653568275661223429699368681367471477571683207551497654945358713352809882633125914466537836804833772292399179772292262122060942090091301112518210863576104668553475675883637535963263173351157637458186805180260820398289457766021946712963682839972138381584527307200286906732116
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c63 : packedCheck codebook 256 z63 factors [] x63 y63 504991 = true := by decide +kernel
private theorem k63 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x63 y63 504991 → False := by
  apply packed_sound C codebook 256 z63 factors [] ?_ x63 y63 504991 c63
  intro X Y N hh
  simp at hh
private def x64 : List ℕ := [13183,9397,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y64 : List ℕ := [33023,18793,16381,11743,9887,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z64 : ℕ := 200842124874219423570020401599521823168251771741776669001325913371786534907144948046926567567237941691146981256653262462840093807980336041965196092195164094568864764939421146945703592867550113392833717765434188224189971910222697474604709135289816755349975275836295983797302351657023841101405482667166344623840681673095376842812051721974614795463041534022093113145825687111490858793495648838909434330554969582420740278800358920327690296891262936066811815916635272281514443991401543652151872048369544987630756503070866084021924072836975463799456445910166890417020885356926695709308910979420927941144664394245932886288293882429110342449720055769543300827826863926397755620372147740028432544840234299649451231514964863447112756629632669912334293900091361502605232730859539855914906149210494080300447965015415167289074161744289072007944311699790940177776579558596500701965323112185062217120356140584027396767918776438934846671412522980760909551965742322852283673976791328760108530485183938942938873832228165486623556636632168624777280912756182061405358344552877134000338553568258458142160457332076010853030529705940266929522965990451240393659446950435922797099034286281670188274544465140487848569758093123988342963486215742259674718885407120381273180159645377453122051975409551790236517119764321987965958695551500840826092121284578890319354109068728339692542277859095895909653690972240686052519546597577027070669137986584239926823567259781308775247263532745513279237579233673392339420128179177808546928761194926238908467485365230520217264610077500987061812193142482523131763262015742282071501727859687952169045076079599458718272644087865397279902907207557891457132593443362406410778153711437690052756185460789601932976691757679224761112977200731559877267907449640003185556668517840919294527753195037007997695815842896076387328749725102167170923786000514938895780822169247347048121056307867290246921428
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c64 : packedCheck codebook 256 z64 factors [(x63,y63,504991)] x64 y64 66047 = true := by decide +kernel
private theorem k64 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x64 y64 66047 → False := by
  apply packed_sound C codebook 256 z64 factors [(x63,y63,504991)] ?_ x64 y64 66047 c64
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k63 C
private def x65 : List ℕ := [33023,18793,9397,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y65 : List ℕ := [131071,26573,16381,13183,11743,9887,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z65 : ℕ := 4614916974278365717928217906400782186812751956979168791705802812284380704330135037394058198549182381997053817955598348245294731224867752641494722397123168346840140550294717121176650823196992670808445724473725003988106897410048596920016171574432869392905137159658713718629577921466389351120647686638068907974086642388954303236759806387678494681064291219533380861879787229299597229221688586804422069219654697705696837153357227002600752558540852496989371562523458361893424547085779861995932117976085627205952732352340760868612316892521290026119578577809875466054199836550750956709207996283567022604808791623893104974488970573151111177342575225861064166325154452309824166455651160411106237863945685722224069729923584174269854091815390231431799274530238312565177371778123815027051164549586701306502951923731096527499618080006985239125223948045267002556235148302820950108075512254990095596260894943293453960046027997978073388484463028367016979075854774283857815563543758065499010800109642445835782838385273481441811138172070240302712342459534526428221877576304902219188420373874682716577114551243833578578272223013073331196816626460886175825578580328365428406296933589808562948601083286566278129373533108000309836101311002126218331111683529044845956524697981129262358477838606090381314361962235306504849418364939667826661776463220298946918862896311158104036078202329943122030936713802076802673764510903282406432558532945124159451323175387301269668345757164160774909918652328922732109236609779540
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c65 : packedCheck codebook 256 z65 factors [] x65 y65 150343 = true := by decide +kernel
private theorem k65 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x65 y65 150343 → False := by
  apply packed_sound C codebook 256 z65 factors [] ?_ x65 y65 150343 c65
  intro X Y N hh
  simp at hh
private def x66 : List ℕ := [18793,9397,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y66 : List ℕ := [39551,33023,26573,16381,13183,11743,9887,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z66 : ℕ := 11299739276306177254127762096225588094891281003316212184385213484063065962150432495341652886546939472307816118553637838004356230483143592970024024020137648002327802206028675177570306184279140291236950511897313122401638031399249726726724576006873323520000109335070097913108195525720325777364598863727912271742197630076123609444300999009943214935324999647441259301575618182924808948271075959878046864051967280212916935130767495190424450709712418163701531129809289085119524516918404211047345728208726699217698491819848705932643561724425489015481291373996129824223957690849556066263747780415953082434048741751036314696378136778429035958289702784574537926868386531837385021311763129201369664490310688689527138306541611912362320576944543815285553381244695721576123719854865476076676645051140925108387906963758012411897968237357558516408547170962615995057621132188787170045823137448047159012224341722074421284466517071300688701083749406996143337015372723462569193958827848382881236806472253476648764527065443681926261182489424364466403916907660063545807253566433468333345433335902487077825737238833158805016303299193852813966009959734761395890999513289365945511835512845525332383062821658113969898269444674611672841285898195265432084583365765032565397177906187009962679229034050498247607940233576965929302188289491773445637134611682182855448298341036803712769736719189341224261305077592916512184726196890244872712738087349088948729411585009360268214432357750528962730352593657027262009779069504869835729225697083086934735758541590963196276337314796440556932103424768571182266233530980269824482225838227202866407417177353670319500513421224207566712642117871170800074719923790554706947691432456242126071474444231243527122128708663342295619219634613742997614439186407658962337230513429970998564451547170316347344566268515118585674282857095204405973562276324214945323318199732912600112667727827956029881584913302603124408691635971840728765454705370662573844418567272167962699420
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c66 : packedCheck codebook 256 z66 factors [] x66 y66 53147 = true := by decide +kernel
private theorem k66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x66 y66 53147 → False := by
  apply packed_sound C codebook 256 z66 factors [] ?_ x66 y66 53147 c66
  intro X Y N hh
  simp at hh
private def x67 : List ℕ := [18793,9397,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y67 : List ℕ := [26573,16381,13183,11743,9887,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z67 : ℕ := 63955618977408041034835803510016425514062593642861371478448091977846001077304120043022445765876757427838481815380223481838257665363248270500231353491828855579691580270244913473492199521461001880320515614905999596092206823441449183483918065825002747657461707698847249303514489938075919781368564426737057379321715392181944395234068850117294667341519560823011685209086111690278241559485528394013409901289937882682803099916079452139561028199963941441749065220804850143817441183963302108910025026868104149008793517655183874120734272838098613730584001601637071446526860190918961060077149986955558253510270281411407421237401199114801108938759278730495841045516808667284778512751982223184859751382027882872418690841340622636169869679320602274855284559559915842317943233147571464398807577911857526395806483769350601212366028490774164730022151807773415390708536179150738931107752791490310880218659563254695168697705906448855174346147096176563068166671331881331646935579034489103536932270936720330411874414251913791308758964280383824356281259879226426815525922100207025047124068830926026671863060504206022275976976420828290244392221262232263640092583341472835472228713741032101563651705517894587406453134760435242670408886614677744320946004002550038372406300904387294045996026599642867993061981539646292594433705834110494795381502298353997601011046416294897638048946492227586444448038804757049844516489825440434153103869514736909807695437709200710229257349619601452994766388448312225431870708111442176286181284452356302281344918454890925586434918479563598272798361727193940876739315954403833493162351993558744075246801633187895057464072082839113897121155141298731948869559878947636639099221871580491493167305675903425026585505575641973198117845055554212429114557283355906089896982819096508189096314730043885217177320610867752819430404237207902209864231937375542069477851723355507757692598881938230988818299337042501379590485377218780910613075655595447502393489616282801482254584925456332050942882013505403983734069533672279264590914896127644
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c67 : packedCheck codebook 256 z67 factors [(x65,y65,150343),(x66,y66,53147)] x67 y67 33023 = true := by decide +kernel
private theorem k67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x67 y67 33023 → False := by
  apply packed_sound C codebook 256 z67 factors [(x65,y65,150343),(x66,y66,53147)] ?_ x67 y67 33023 c67
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k65 C
  · exact k66 C
private def x68 : List ℕ := [131071,11743,9887,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y68 : List ℕ := [37591,16381,9397,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z68 : ℕ := 2977211035484256567893604157533412853675825280462271930843873513501359754512905041466068215283490461765373647933282353081471058070978277470753102321164328815970095639535802181292985065598762509700683521562952419575137519681801582383462119222105834944421295686757423923570475622181220176693307962274687610906605831385293762396373904192059437559424775537560997927519538675802202850664112901646120002367446584687766212392997083263146093462083835583126945834563385271466075155128913552722411867958631553286437594453568551137497341005069563375785642541126460174595537492475794571399012284574900829332832878435200348188704623993927934978635878801395407518913096863934216852916495827995569669011588877886610038321705924359928735787577254456797818275227679643253922434971400004044918965525042150573586259626762070613020382436607521985058112511866325763943431129131037079011604577360030172978335350993444410752951011738561009401572022434091704234842283528463020290826763131362803976929522822726438311342666229595929286625451037369318874596215384821605924790234521580000779524576789694619017068454302674230110379770857307440078877227752034627182988570943474779063820071283284214085123185653215424229309270059370362547690378941383053721929676240320416863469545514012366483493791971794145756631050548085305817667347180303853211169836103515812235191915864187277615110157000518504298333780357825851708670335750707984501281877288439459227464393397164983837610781134847362352186753974921746572700527014949162585657689152329492516927813956672742593500775444656217902655782381914402452277839164909700569407730026312876772826881533304831804291428710884473196877481531809216763694978783817374217996344027628927234832202823709162914176328475063943461873079335170630765262966083469468754035410171921605162091756680222893047609657109829997242152263576682892480005995703923560266482200865239943485460563704827977293887596819491591211210612935734502741365805026740375178383762021890956795124225935383042753347155347268900859152090270343904620691536974379016938976011057564516085763394259131028539221060259167830369122243606842942316643135103977148797390816841327974762454404886396139617372034948442725450492999742835245413263812295387718425030997257640467003869685790127823639808763748490569985149698141448960743666821432999830971102199401074131391293540676970249722073099713767605208890973238941074051136431964291853049499848616205966966219288372533447527764336603586355174719210168444556606616200796222362006476161715373547150997569931558370799228561289005420567238829258596311969704958453057633596525780
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c68 : packedCheck codebook 256 z68 factors [] x68 y68 262111 = true := by decide +kernel
private theorem k68 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x68 y68 262111 → False := by
  apply packed_sound C codebook 256 z68 factors [] ?_ x68 y68 262111 c68
  intro X Y N hh
  simp at hh
private def x69 : List ℕ := [524287,131071,37591,13183,11743,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y69 : List ℕ := [786431,563663,528383,316391,262111,196583,75181,70457,66047,33023,16381,14207,9887,9397,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z69 : ℕ := 12891066680710797364315198459261583182154675606975136425778161174380879403267142383298278613785399194153842127863285820559928940142203793940397703428976735184794061631792391385046723819556521691790241721420639674314471352815271564221001683239114154454294484747692799494636620117963595275536036686040232177683833245711238084011874646337897944578014998213147272107870398228085848631257986695973788589967044390550366958859976453984510231617361203143608677990497877769806086925368383420841079804687996621932388696378719404409986250839998871223108080047336254152461227936872352317806406438784380819940139756291753511741036802457730221998295863075686896604020094040365870902727533379341076989018797685955306505567732922773978400135708549938953620004409411690432977052451164636161837709037253791687086317802762892540274211495961417405155853542920666853106887500657252885373560913598602117020032860918066065864629624928624901333846028421966076304548303588842821702351635788526250597216442441937478293011083842703552953669445668916125093908781000834280418991670167084031760654631204935372585638181165236071098473257233861082902022783509695008337516771490648655595811955899068758489003045801044324598823172104683218009695279854289040957025722899541883853703257838016893363754015890456931450655721391394021159990524113827070693733943527605814997565692596267359828367642689812430711906161668921118432200389217255502871827292375819311581998773294836173152466117574381510085770722430098000941558336650621145922227111683187028546802062925706394802456332579121919443611291274072486531445248562428972971107046267082869046356819001842040949051534770714589905568752332756817122990754669438299235377101197865063560195419220231538895913750498437780000548561319210128470067608019508812317471955272617714566562239480978353029117395257992819560305488815509019662041548240016566127386666248142453859194857948539901853036433728156708633181546153326666147318041306016472724006187288431099065270689557084645095329982239968712487204535187004149546741944192967404182759012756667836269993400559408323141263499320121969395953816035213319846180235829321297077538821081682601640201761768837012816493949721932363218699511225099262884138580
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c69 : packedCheck codebook 256 z69 factors [] x69 y69 1048447 = true := by decide +kernel
private theorem k69 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x69 y69 1048447 → False := by
  apply packed_sound C codebook 256 z69 factors [] ?_ x69 y69 1048447 c69
  intro X Y N hh
  simp at hh
private def x70 : List ℕ := [131071,37591,13183,11743,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y70 : List ℕ := [196583,75181,70457,66047,33023,16381,14207,9887,9397,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z70 : ℕ := 8071376510994455095918151303859136334672325393617083755083129639855046028338139469963314200394336162408234790703876030116284121457841098195914591569643934943096936183860395016129176538469929123703678535508126529781691097162754285318714251067928556883699071363190775246274950866881359748128023191555429534478731808754963499182792068682390067219137066674511569043400988607401137797898432559313182874539775648544889744458627384018842285094755837634978476213187089596108752383509249981642238829559438279075610515223738851161534407424383487725973049499899824544898517522750584261114178263900566778530152212306211565197764402871107566180452622680379426514146303799064925284268501461580069680700682235545862427937369564020730935115620123725331528275298228417259797156864395891984264747812990307879080367829527268831676041344361298264544382096862171902388302277388229656458666363303617443285248496219991815754998447971131784084785168912258092079649325652306520533966084588083232488268401891136143198556776711491420516344643693973310663110306348588073916850869614562903440773635658220768603974954979105505708483566105797101215564411042432687513463583012469451067732340069745394522239208684386096942704547719985982212648610969815777078024547963804460513918472356340015048903554859043376076335209921563134201308969475581811874346319236842478146012580114155488590753120664717322083855574719052614418837960857215320809481993681692100273691572031192819720491387657172737238112699120578101516996354932969469585334130012282447709999907779972897543469680110950690698985907532862111261940405363157681615348828547950267958700702210496520400213110090113289143265006016235507917656946191737750859645602699920862651384732592533839791290321708095725045751815148364605448148
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c70 : packedCheck codebook 256 z70 factors [(x69,y69,1048447)] x70 y70 262111 = true := by decide +kernel
private theorem k70 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x70 y70 262111 → False := by
  apply packed_sound C codebook 256 z70 factors [(x69,y69,1048447)] ?_ x70 y70 262111 c70
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k69 C
private def x71 : List ℕ := [13183,11743,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y71 : List ℕ := [16381,14207,9887,9397,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z71 : ℕ := 894073242771553371031652854489548868658509821730185865905508481810664375707694951954986213331874476509123074079050708762282074163685584548759831317406019009491561816016848792577167813060998986431347013734718142242659943619616200256506996934856480259667678238987688531487892024427698666036154589842077351946367908643551167413706648910259819968066623470241258758152061016723773566386691501956749888762085006879106539755765891010882792869584121008899036985254106645295510900855690869626446182988822498735653468157700762138474256983998161714079992525323701036700455376294208144182360879667869976633829230899021210390154627752101899662454164292101110966657457963673627024385831202801099536355097441470382781619037264546848688268416128590910278903665366905584993422451056515891630512816169183692541521908028796118001532159741583519536910874897521999624366939735650014720237464077161206563996535244255385361521156131942680603906941232996247215674399655927986728298025053955885439011465712947934595170060181078051703540892348985116595537970971810589929579136342293790932156614311976927071626417426244091006190138593408634532497461969372904654044265420555100345079327662291213068378783151364452693050650267679114076123359341516679458296478855796301873868243045022355611010986860770438732130012620919747343593991863123482974633847141369920834151682724649642182759825526074723190395534915240155297721171959806687004889230528706120562341395613920993517503458239739737725894257686170232915132949476464136911747734675879703053964855087826079819091512588984590424543619681455987538494882507275219071836570304283882173242410765045935278238920165623660622244835557668856737970553545018245871245709666258068006990903641502427267043195816949842982448909022000865759605002501328578810190121939059330716549719728414309971232351990348102167140212899489932690579057317372293718285632452559529449088037604587114515813218041111187745135857304863898754483889241631534656366883339549733053266910695535313501584096510514774059586980845207067746506388267630520430018033915654637511298793589241404167840842435276505496148148461183247043565780570258031967849697424093950304149761250197287848784900885058405821411408405817009812644878514174970631048357659974938649405822652334649580299905604593956747052284749821330249224629094855145905036678141513763047728342666074840982151979280427888302686125878228020297436794281149391546895838348276691285792118601010006213607911819645105857825689049759058981426444460836219108815046729812267308992908683437608726468786442815394932835953453584840037605617249089334576153631787278536255868011306133691799874786464495743822437611681911284686205865274873781806547797802054499674416881027954318010993410604874287241171690520241836502327499629025293268126642721111298477100277207572
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c71 : packedCheck codebook 256 z71 factors [(x70,y70,262111)] x71 y71 33023 = true := by decide +kernel
private theorem k71 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x71 y71 33023 → False := by
  apply packed_sound C codebook 256 z71 factors [(x70,y70,262111)] ?_ x71 y71 33023 c71
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k70 C
private def x72 : List ℕ := [524287,131071,75181,37591,16381,11743,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y72 : List ℕ := [393143,210943,79103,70457,66047,53147,39551,33023,26573,26161,14207,13183,9887,9397,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z72 : ℕ := 669753790742350576876897226552289666025834886441033976422488042153245404478463310621988027427430644155609981654738999615552114178518280358480809396149742951199158790705508724126344497913364160606560853052462362112293555439616106007702369423044773258313896070283956433295243114680663376980430593277558654299873598872293905327720083801247400065999094731433667841980892714943288061591861519700333291330516870600861311816387117572827109412394896991949671520509276909136373510260626913968941105735717839719582465492157331017829797347389946597457946521284277686025357146055890364173645152187755155007981803555940535599606471738716645878557942612888380747408945075479699570713806827814111864123726266420236179080131205485834141618702279056950005610382604196398162350145455292603170346139463414123651494030048744584649025413381223006984815259107590609098369890498702906479352651835572385657770726676463540583311966520629198781101663697979045563853670216227413106550543866376330577929269981335807806055521740491868475396916268152553951890498868015893292127214864151394409057421227030606972678858808371092629417112105123891882151877650273350490152235169979200569283285418130713676994873092504898480214796703317505550824719405747517713716918728510390150426213364367432874617685807500315669163419913373664507761595784815628525640221039934007931085614292040543349400566252644747139965061928470282144931229307209199772135200882492315233126312227546652593860580878034280168241877146010604419417383257522515654365970781924345771668804747785509387707595386218991285971063493276176720120922150575665413090760846465998181735577905192422769987387131618039691626200162763042417102908412457411207614434907592333200292193214073217728786740620735482300106800826700653372463506881250061327622629820248622652250617935793012040807988405494085372108041161141782171220
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c72 : packedCheck codebook 256 z72 factors [] x72 y72 528383 = true := by decide +kernel
private theorem k72 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x72 y72 528383 → False := by
  apply packed_sound C codebook 256 z72 factors [] ?_ x72 y72 528383 c72
  intro X Y N hh
  simp at hh
private def x73 : List ℕ := [75181,37591,16381,11743,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y73 : List ℕ := [70457,66047,53147,39551,33023,26573,26161,14207,13183,9887,9397,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z73 : ℕ := 486007051069329816583011417329570949940146012509400872598261040258201978091752639840040328500473366972920526078429179988498663146300126861682298543412688131108488759693635577798330038917234227345880693122184558645906640049404772253325360862656949243814880132370894510022185842762300020148040573535611316920144386049872627113240426956894220739168201118419648286709482273814282264881144045466034394924368388387477678037710822552397601300357078884641395860992302849164868975954228608732515397149086157342372070612302991021864331069820970401156896635375129870290634666290820510098461724747253980970340177207894426315115323380765941521373332109719193067877390366838717883994042296799531121042456768376430435687477268232782133342499731911153387343304895914729115801114075063647435751830265586481147014366324185323883509378653429253671344505531037684101711383870773796967498258792734757962474445062087456836371491152312367282472082354907060160992736350447195223681936000774516660184173908968500295599142061205220918905802664158721650834073026092233023933948516588591810681006888671839005704971929002706021980293817576390838753341444843852223100209193571348944960532494620451759876413529925022879864325393113063218050818871013414703197839870696044689942702847761566665997494821439478028123442319073840110454515599883898027076424504940461807945455350184694849039287901794360857363313857351436344014441978927599233828705716253754793457649665796317437402131752381711072052351663900333907123784080926504472349921342010064667740490775690200068249914983733822338604451494937286245391545836095675155598699736545842627935342435165068130509643174699632373473392046816451509825643737217982859327711326794567203115027222296627716275850600602469144357307120171510009619217220918729598876524386138345407359589412530859357827760577129573451611673541844
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c73 : packedCheck codebook 256 z73 factors [(x72,y72,528383)] x73 y73 79103 = true := by decide +kernel
private theorem k73 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x73 y73 79103 → False := by
  apply packed_sound C codebook 256 z73 factors [(x72,y72,528383)] ?_ x73 y73 79103 c73
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k72 C
private def x74 : List ℕ := [16381,11743,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y74 : List ℕ := [14207,13183,9887,9397,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z74 : ℕ := 1688580752588308925762145078231239946772904484518980962821372311903353206221724495094127577702399146334513077608011032389916758687639224153667616900087230864233844881065244799755602901315498477729423861151197279971196110513159739756411223293079074696423992630786225386362319572947637376447783398573646446323764136684541253286255484800528383261243289225623728625412719905105610410640347332459959926651279457059191618842164232434264607991722694127641506559616837089784885725820841873418304172255634099144173551173769781071072974661889965498125054644057986842365186010586910913651591810330037598355333798344598072651618247265797157344822006193279528128053579405951818117366275148800738637515021793784827165277618144973881272743966362659258316439400362243505935556763719901505522452495467472901037340798457259171896576289334167472500096288313498741313282734680415564123318895344918647371671955376126672597057519972724785197525620838051441414314641337311982050534293919246049262091085435298189852419340470098070372233654704985567551836336991548542363049786339814877471072911600806007813021192440878086898584665934151643210530943093430623386088362078736530239904831507401510374456246453373092823372499239279498667257805336207585504448295772929277097584020850214240402821944299222871723001767703081305473071919460900443682133898547073028262278314736314627396915058466186470803149452897306583250307856123957280792183469204991182363365855212834426192396294128122040111295993253109054725634089304150849488448768182350244288004210084652800220569396961134020493656768272587553946935040593172679659572424226072807330823873942696052549624574829633951148209415329342167410733678079541202056439765529131099952492440024293187578941776914016874031956106740360359592862451031474122633664845817606895190028622224775343066858548906833179769343506966079391985692669735079458625865075408591237182769679388444685767074379746632710511873213928605817879335546156713572091218457299428951775658580423542854773297736827273986630437955686715868967314510220719159172615998990677235854244738681940873534672585447931636654656519193369263408310865785512294892024895266063856207541767377198802080532
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c74 : packedCheck codebook 256 z74 factors [(x73,y73,79103)] x74 y74 26161 = true := by decide +kernel
private theorem k74 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x74 y74 26161 → False := by
  apply packed_sound C codebook 256 z74 factors [(x73,y73,79103)] ?_ x74 y74 26161 c74
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k73 C
private def x75 : List ℕ := [524287,131071,52321,26161,16381,14207,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y75 : List ℕ := [504991,56827,13183,11743,9887,9397,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z75 : ℕ := 5169949661744536221572156982652555558467558881876886998076842694807690766511526105065805016664831557281849410005861584381407170354429036477986110728804498222643704542947939284141334173781808034052229227570880335213057080361443682914219133408281344196792154684810986099484103664945229861299207826612186367927514971074708111711514958765309481070067800897570522504810369175419217127633999032532115670476572263177684190990990853830047134223955534216345186198804083395966608486687621579952478457487726050909325432171137717026428892841305507785355860308967460281875821688047416503193250008512685900956894969012888207243958901708533708074982188517335378003469671923437960544383483870939714006177986633270376393652788773525489236165080383927880319446880482560094179628446412188800185282897253646459966579307530576047990809337170330905441943745690283128097285174459249695268666412884212534738810172367021604554534486223476202297679451629213712297031095839076373670157458581258598654628813400260118607896002304290850104785619708652536940429988358331196703922168742467844656177533730913470609396512704763168237327935293194808957051045195501315804045617854577805282529470987725028722990446527744071158725941274591158316177462514342820908111735763533698644920170544944372098777246272194694290394185320328119487434896090068747530366297029173398113764918803142597904246751491849454175622832441756584347584327606247442659621255658473383163805991255079876839066666791717955577577024028453937755356063200209688448804158206626428346258725892528662612820751327710819342969016970687209451238745604907674726528429769351434115527925441229865643510055599447191005649134930565122013672027436495818155997522120895862107346979187841568165080317841662641042362615768345309987692612255852198839638356714105382383466510375637814524243472747246935839184261676626628180
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c75 : packedCheck codebook 256 z75 factors [] x75 y75 909247 = true := by decide +kernel
private theorem k75 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x75 y75 909247 → False := by
  apply packed_sound C codebook 256 z75 factors [] ?_ x75 y75 909247 c75
  intro X Y N hh
  simp at hh
private def x76 : List ℕ := [8191,367,127,103,43,37,23,19,13,11,7,5]
private def y76 : List ℕ := [11743,9887,9397,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z76 : ℕ := 864697931198230753030339909250367928849566490322359082644216297948631547035973812661455102097834812800024049717191658025398993564053839288986586673641146468605538710816001696361805770385996700917820543529948749733162629619681684589119073559431222336158999098031804994106445014073803639037288352056095206247422763466063280396020702484448536738817081781259945463692032571898652701643664773788091472914619424071032007335547438954596979485780888170817941835294874275757334033021387153297551875150941529580849991879073156438334564228933458241029293560213494654056522292967099877233505444258021558283156997088515549849274971352242442297154616695972797544931333050038460322068710565659304580102553528494328833109702442038285464821053925876036413513050741668888618571235556678865502486944528200344149309185270369508532428760834880524280687011636327799541960034133331114689679349116400396156937347426448290851830190143441894565910676111969422899833435741839513387413515014531186412409287485344282536865823656199469495270461977314590270580750384157251740055114391732261761421412240808846364329946982671207725237424738707075843459053716401716041706214459079533302430161508925503628001802300754189253346897777857055456164668997540171326733974822392788463439103239329917344253444468593129103362414458055589830794214024673230547988008712126195130181528847420450940861219829050080096354724657993229312947869199948889093514939162935024988338687805952334973255747766312497943694927845744213768473004376894213180294460727992689653881236171632742868693479958440021205528248394471795712034750953622195773111006641459628000786980562431961622334419445775240203521486464417533164605769060682124083092599947263506598259990686160263133330568016969613923195923943387428938959897859590943544021375650885375585153760678182705733865384002842987222170406833155856965002657926432729904079747051314348657615268176813839457222049291273134375286459982095113794860647770080049195988388082329682454953573585646660169325875340673488907060901615164104153082091589387300479117195202142569825649376098065304006809352835664845390183211811679191355163802615255899551115474807130966533943592979555082808555536468
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c76 : packedCheck codebook 256 z76 factors [(x75,y75,909247)] x76 y76 13183 = true := by decide +kernel
private theorem k76 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x76 y76 13183 → False := by
  apply packed_sound C codebook 256 z76 factors [(x75,y75,909247)] ?_ x76 y76 13183 c76
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k75 C
private def x77 : List ℕ := [8191,367,127,103,43,37,23,19,13,11,7,5]
private def y77 : List ℕ := [9397,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z77 : ℕ := 3588736038328359974046678125091329488947564161948899629654702029776805642829522435118609561261119047152805937617323037060128142418396827330413493881828967880673389541183292871897607947474777437141040105762869566580420037524807125425651897758473339660199057100389485186397866324808409948093291856071767710891664948633760157753289972505530717587725463230588951924308952584424902319251029986700825658699546135081872661913578500357866734750846839677494021155643800193517356333260863701322246939849882063312424661687330245522789537930261166062798711655260919951639223257119604209692032507805509471142231484649816354286556190766118624294671602547014223725476385672610609482844947404324539245735761513264053801153947929636925229020271388556181133095341675276023787711336961918657525013912823834010487932120831830176474182276426341528668461306570839106181861998616042030539718263550999699873965878097892085615772603470852864308375436532669340958854460265089089915147961441350375512738028260376303402978806852715266903784173499102538474808921847578992296448177828541462543069432419507284773770740768391134532873774680413588633675113895509435900619118170061582008129114411790506122280129007898072528983255824015453054940944252647538103374412541932313363780175864004680804712916537125550316262863284339670692869188501987805144552828629643209077296645409017023003655618430954915161486992206211005057271963401342608727920568552721578721023523733978103870847062179372658099267687507531485920705860083846812194413691133998429605643097079198198336996656524747954041712746181685508938969173435567751701304140199408851711015501723255034281419718551268972340908268101785683387271857997991456489662745161422364289595872009655509216935239713096446691494866051160240870058192185483913850034776829836020665976036536799597415191710772634399812157599924583570218207401705539893684936896505923790366986148531316702664347359185768866583662886477424125831849746727541466633025520943639208150556370142118435974479742788984358546231841913870121824914436552801306330067577682520967617739998841056062530848508816166263909552136212
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c77 : packedCheck codebook 256 z77 factors [(x68,y68,262111),(x71,y71,33023),(x74,y74,26161),(x76,y76,13183)] x77 y77 9887 = true := by decide +kernel
private theorem k77 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x77 y77 9887 → False := by
  apply packed_sound C codebook 256 z77 factors [(x68,y68,262111),(x71,y71,33023),(x74,y74,26161),(x76,y76,13183)] ?_ x77 y77 9887 c77
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k68 C
  · exact k71 C
  · exact k74 C
  · exact k76 C
private def x78 : List ℕ := [8191,367,127,103,43,37,23,19,13,11,7,5]
private def y78 : List ℕ := [7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z78 : ℕ := 2436029576532186599980284031892080287158467401392837815656886918905939889768447233564379854673870622798585324366756410921975555890327965676230732639763606019102297624201919429283029906472113193687814013431780165297374936208530790964187488699033173961627102861276669901778352865986310677693498465864662024044982937292859343899341398790341156910386940682460150172206116784654153260709286742804819767758555728401896944084999036155812076432470912119199516419203579967139872739594519478765443199926639978820250796578715215868207302364665061810052057277877503334439285361300521168748737501849176638011002263329863316278023183803344800666317152096927176178012921034879942792771339032646801034140956624522759060925756672719961760532433440245209983530346729185705004882207174845046842310903094319841871641586090362607241366445757983792237242675150412366548516060806339067864297524164126760073740605907726559065850832979241569930737746686034522161419517743716135139823527008257462409461304520711236475884935375802671016393797381274014106572448515372774604559405975000580252641478297608184224021511507643232928373268698111992264162765873127018791970247773295022681953008120980105900887257920828858240031972249905947621461420145539965824265377317122856706782630281783263551091024393837821548621003032133281965974762688911892357539748342272593621766695051900457148792638456579151964319444106666223601841152411296600483075075059770700513188229141784134027280332331598879330408618678743387292882967820963446046098823706259456736572854561184788
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c78 : packedCheck codebook 256 z78 factors [(x59,y59,131071),(x60,y60,131071),(x62,y62,131071),(x64,y64,66047),(x67,y67,33023),(x77,y77,9887)] x78 y78 8807 = true := by decide +kernel
private theorem k78 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x78 y78 8807 → False := by
  apply packed_sound C codebook 256 z78 factors [(x59,y59,131071),(x60,y60,131071),(x62,y62,131071),(x64,y64,66047),(x67,y67,33023),(x77,y77,9887)] ?_ x78 y78 8807 c78
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k59 C
  · exact k60 C
  · exact k62 C
  · exact k64 C
  · exact k67 C
  · exact k77 C
private def x79 : List ℕ := [367,127,103,43,37,23,19,13,11,7,5]
private def y79 : List ℕ := [7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z79 : ℕ := 231375408576647964445038427836896681135516849248559004428465285632565626146354916750269844058046637930567297604527130065621279808870407665974442288248920524783600265139745404335049944968721762255233388117065989570826976742624953117854011833734717589948465284235070490973342669715493976537559737195268312708657614668888560966528730486435812390198680317937624104917157253310084892907758801256969163490648505969769732158584920755657758897000329631189101768393897709439575385012040383384330150015159151834847335952906521836276461424729395738101871773107790007527399464974143290838495812934545890019402722417456446158419121090892457571490844015247357590848396991264198658481310581634234775962521470999773960505195879786841650985517610544744114904346226525359980232425577475770602071372429536785194233960576281758635851985040725611665664692343851909548980284635140392548809343748775388364598770282971145089129056384577478224354246967814108994024296850614152112435526465556853932642369356994721875894212742592511786239950187261833171404151054992657144520127316009664435166356813443858077895156116112060615561378346874360685019054365755545759393000161172469871162431359216707381314897416154074279977041705357441190257509210637831991178410738665342418290843123939013276267098492523980019075745069863537831047356223789988945881853063243064411620683899025751503946370590896520888268318753118977314738413830860030716057449639165507229533463113229319324565058880309014807487211668759515930957277698083159597532429193773593980988253210173995342434649951310185519618492995355096499598042208772758543547246683594369877331968753815264889979876231963431427507454430650799891306375070579583914086618600465979351929348771105022305205493068592076937289520175218252431813863496869371560983895168136557656855772246843565062312627715128438295127580029835734986928406539630061101159557544165397348794068001495638437851475564654174399068604270816200992005675424357507918619092149373400057328697463415649840847632455420562334648880179164226537601135711580902698114573242550434311948589782344851652309612132679741626398698548160748314515308994461887581135321705512983977443648058465409718519294956602313723583577580480526573503399731459093692829825345243672216714940269858147634110823946976669026208010618576863043909029423610522761466219399398800501618819862779299821165210253643302644024812984726670269276829099324512080956893768684076418901299886934226156141634760348687906480742893473478205392304285871316446191533255045191442148205031701715667212348087309633853008739747375333378901101197412704987838475909006464816963822311554107584067028
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c79 : packedCheck codebook 256 z79 factors [(x55,y55,524287),(x58,y58,131071),(x78,y78,8807)] x79 y79 7621 = true := by decide +kernel
private theorem k79 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x79 y79 7621 → False := by
  apply packed_sound C codebook 256 z79 factors [(x55,y55,524287),(x58,y58,131071),(x78,y78,8807)] ?_ x79 y79 7621 c79
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k55 C
  · exact k58 C
  · exact k78 C
private def x80 : List ℕ := [367,127,103,43,37,23,19,13,11,7,5]
private def y80 : List ℕ := [5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z80 : ℕ := 187922326387834934276659471815747318378617970434253794708085464387042791350276515891893805113079300086566444619614036247291569956913376060074177561312992948224648397152290069454076847190321814457607198541573645302726673303219117337728630880042473908381170314863415445807865138325944888154971535497025685326093230744525124803892700768784802140139106500766565242909003530401551750909861860595719696763955004191227629715621096336510040412733522911294469018897781874395240609437273387559380997206675261392713624420840520598217704233497557105063492665244703672353550097224600504919707957402520119706907632064343562933788596058961087749150800219310700053888220819041754080559270597694909545823442640448489126586780841784733972943829068694518621781911083010102535691191870854367227547864643707318866745420348506207126924969264127254437076267842466969730976310298894694170396376537630970893553748647460055612857419973331976750454712996890855954616777523656807324010890509074868632531589695925892735308922378828142874937723294873080314190323373977473919234122222505575791923603157109995467364538951495015893109750279773687277959343539765339085005705803105916023491417384207261628154412264717479800252828086129487621542351710469503141627536468611848007027311633682910529628499612306842431525425583237981487698071048635528493131125049015775909676076354307846863412515310551550652771916398381566266280244460258305052399182412997432484995953865848456750972167312561815151705415842327749666961589552759757494873981669780890503639016682489270383224849950917633325573436196778870799660039967102808300803289580096529323544910705852896944499978530526117153374909230697096063606155292733963553743591430819246531856865120575604452062223431659142957161887528507117446845900897777602721633000842889114728418292479698374985221053204
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c80 : packedCheck codebook 256 z80 factors [(x50,y50,524287),(x51,y51,210943),(x52,y52,9397),(x54,y54,26161),(x79,y79,7621)] x80 y80 6143 = true := by decide +kernel
private theorem k80 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x80 y80 6143 → False := by
  apply packed_sound C codebook 256 z80 factors [(x50,y50,524287),(x51,y51,210943),(x52,y52,9397),(x54,y54,26161),(x79,y79,7621)] ?_ x80 y80 6143 c80
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k50 C
  · exact k51 C
  · exact k52 C
  · exact k54 C
  · exact k79 C
private def x81 : List ℕ := [367,127,103,43,37,23,19,13,11,7,5]
private def y81 : List ℕ := [2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z81 : ℕ := 338930847916634689233389155866093610173718764052131867993538108063480022582013042906933979510249883633981596241543587717993214183515067446871228898592719189227169556424734896030610741887976901379452558585803572090365950269553628138328783437570647379610307704819003579109718652519889954875153192782033153762003463605688959171569853854213867880182764158905930847400751689522659410083008360588057888375017433402856154984716794888711517269873186027221434404225484717096373187675434354591794211530375061321721533690470147791600474078731219001624757247763620765733705702040695577971092749656847676277321310880231789517874410322921449791140015832049898322843589617119269231953213506133575259275602429581250155339331867958090653203153915920544687860068146616522561410538378570929090825001707044215293886041090945143533336382543984157654144545343627321801396472835497085023432450575350028942224492803166338250667890342619020856318546222473025993937345721732117614431464259684755410115752464410416998056636483179329821028807525201895982605346699087120587442370817170866691848289715492164495717884959426856825256451071615361427842263989482501661602512460000216444731522449183617289076999696456916
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c81 : packedCheck codebook 256 z81 factors [(x22,y22,131071),(x23,y23,15241),(x45,y45,79103),(x47,y47,8807),(x80,y80,6143)] x81 y81 3181 = true := by decide +kernel
private theorem k81 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x81 y81 3181 → False := by
  apply packed_sound C codebook 256 z81 factors [(x22,y22,131071),(x23,y23,15241),(x45,y45,79103),(x47,y47,8807),(x80,y80,6143)] ?_ x81 y81 3181 c81
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k22 C
  · exact k23 C
  · exact k45 C
  · exact k47 C
  · exact k80 C
private def x82 : List ℕ := [131071,94207,9397,8191,5503,383,127,103,43,37,23,19,13,11,7,5]
private def y82 : List ℕ := [98047,18793,16381,13183,7621,3181,1531,1471,823,367,257,191,137,73,47,17,3,31,61]
private def z82 : ℕ := 161232833413629235956782802909331478714860968008046414032723785764509051707327862508540912372393147259155028774161580478452577775817327221047240566291055046444758132347153891388216690221100989352005962701737926270765531890790320764989233064117349098371447313189619994500716824959585419079771822052534520910657901601259386802722223943150330038742196303032012645206561678029446640525372029306896333324669154041886113761295637643517785311338832936695204750373912267651311275829289210387789038830923976286557052870089676460725298887972554700507549488710800877902940944187492867944264727451103190746197251616132229112622551018100648783894302882358662949220989588612242975066035963324473463391351939342916679417100073128803181037903577961064612968994007278411566521363738621728536252655909192877400322640979204194501404621790883691740377568977702372384008692215724446442343181200331788225397463587756712345369796772509684060338629792856540348863951303882926311214602971740391770595690141037225680191966259763016039642066079259298191684470109940660753744488479016799937477960063586320548894294025874501876918375464307444398100689572914541588720497296468969974449944546443541098921507119092287839206260457721855000465026814239731966971367902518033341015319096934409915313613047068826594134558010537350180935007888097199776598803304584537682600459361436132851569729017843227312128896563958433485077750512649335255506387222231134837394376959363337989644141605637450796699614802259917438630718771510436339747458640877840791336146226055345444879257753605408052000600276539444112502339951698262475164620101431920676039923592023702634746087198752926823010189214455045622087996836365767819859678551770635880002129300014399789745538219969475480169945162242904820918499544159930981006312486253452909841182049655159351016166068236086219875491996699104459104399721636325794318613113550231952747650695461329943014317031113749921387101373646207046960197020463400177016669528052755967746992620590351689534873189161259405726613570906
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c82 : packedCheck codebook 256 z82 factors [] x82 y82 131071 = true := by decide +kernel
private theorem k82 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x82 y82 131071 → False := by
  apply packed_sound C codebook 256 z82 factors [] ?_ x82 y82 131071 c82
  intro X Y N hh
  simp at hh
private def x83 : List ℕ := [2405791,524287,524221,262111,131071,75181,37591,13183,8191,5503,383,127,103,43,37,23,19,13,11,7,5]
private def y83 : List ℕ := [2025103,1568767,1048573,281887,98047,94207,16381,9397,7621,3181,1531,1471,823,367,257,191,137,73,47,17,3,31,61]
private def z83 : ℕ := 719860649565921677087083577031507730089595036473262599290296518139466215241509608015389861502030449327312317286334356385609420453584548782747839793895282807739837399939859306200774600873721928476673297035691547136954014093450679811996261621337296921769738470160845482587823465219477435000017678899446683889306288870413123457088544202610544024948714664054493847994460548784411181672416231634243427906650283664624290206642781696752430954096970945167536707123699146354632595926215940633476349114736362096595473085004353565012392048741677391176122266682413504765074996892870347016746986317954231059422643214677153758809785899302273190125859893239826219515693527471310134953756007386690697495709478285078707565119214379058162480649411770682702961917273534126685416315886407443295980521676861561226377133612091594917555711691438207491567447926981055125830485469657031424030571304362183789442388765088114732475434784582194216307527070165928700273176861969203908409749380588447410606720375298846751896556364061105414765276079978771255428892805522592225255417873601767544492888246797685299163035135965068277144951587319211699882572535954564602886666867383872579733871562339018378543397449328314109857537731836913313132534233661780846117344815157964260962344998441030431222492940687855553443646057081513599114179935719838836518976551010691409818626195359682050064575018365782769264666763609134352578177664323136281506092072077990935177650141350335238891269112405059710937662162594768852717635513207815496833011426659953372307860530926108927327618727104317908057452604066943311772860019689141806570551261897895436936419712355884454709714398011352007315055758477234157661183755269125366655588113733723272588793926866240880243000085334297520199178837987696616654308042347849626257855451189711438518322213969283410257631076917729481230710854584594949081994642659215281506406729052224103031047179281684186482172871848677468708955037118203321900616489961240974163476468478418927383510915171070171251626429100298663178897029457291129105604612566345769526275123596710229924439217612770395182982556150672062972671834436451474950526818682049120950802702781312433072199631790881917278300918836309064873700051780489193928493349022169395366760295293692845690638773698046987002842737753300965780266073770433343762601529100185962790500722261359359019155016159141629406811620467786128650653852814448240451575750345404298988828367598175597597669747374015179969411296160792493616008093590595974487576042931603980273072480257670459865779663627936461707591345985325928398852976328592980
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c83 : packedCheck codebook 256 z83 factors [] x83 y83 4194271 = true := by decide +kernel
private theorem k83 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x83 y83 4194271 → False := by
  apply packed_sound C codebook 256 z83 factors [] ?_ x83 y83 4194271 c83
  intro X Y N hh
  simp at hh
private def x84 : List ℕ := [75181,37591,13183,8191,5503,383,127,103,43,37,23,19,13,11,7,5]
private def y84 : List ℕ := [94207,16381,9397,7621,3181,1531,1471,823,367,257,191,137,73,47,17,3,31,61]
private def z84 : ℕ := 3001868428003926328314927047330755142112018044235196549110939527976026240382535015263568464353412931609188026018417145058690339123363958699746314129704575582080299481958112119288777521541402047662214035200506106058805497950323629112343807779869253778095897262403712255724586380983120187887826513282850865725832798958933150454321071847215160879007509372669824171756525918473053895696861941095009773017551997591555156608162216651969734136285522695002246757749627607449522342934881041466302347114558936890119546224855020994406677302680919030879474382783542374702109195738020520961065482265939217987794519625556634501695965483630983575493140964672756089074099703515540298129790234116931753076987402458150694137543829188069129094356297107311815194538328685403003755464198406935965244267952346750628896313054343041291871934088607916988739817316124078664350370657472149386869704601508211909822788613602711604682793500046760700318484117159114764721544395241211176210496346665811079048080748222104096607654043285402703545032831187219199783519632491581361962750128048326325324070351826611930207308195782717827155787276084032614709729428365095540986197327006053504141427163339669235360141199159404107096880515911735254510363720213986372763777602559181210029992793453466049285979822988168655232963898298385934724697633621716333755778224046078741822207637144500330121812934586550396185774021183347240121404844806835443059633823848099134278106712201401191099423250172195293372231199365445723984946273083704621442842677777522143365793993797335735000209486927629015936188723719515630455243994640084240941504960232000753000402945914717336787289557270350637258582610544899444256042904663774166716233582621618081402077444220906269439319226511174143069124160517466710168009707789072217996305974295090860424713334887453052594461868087269978180648409470722455564230078318902382559222723632661548856392854023757869367973651786978278156432706309070135085543475509392534358464954095754828154584478021834187131724457873080884324480677680522777177387487595093835253463944743613182543191822811273538834419144915999268755390123286148852125463179050530867404553509797687302305441987796
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c84 : packedCheck codebook 256 z84 factors [(x83,y83,4194271)] x84 y84 98047 = true := by decide +kernel
private theorem k84 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x84 y84 98047 → False := by
  apply packed_sound C codebook 256 z84 factors [(x83,y83,4194271)] ?_ x84 y84 98047 c84
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k83 C
private def x85 : List ℕ := [1048573,524287,407221,131071,52321,26161,16381,8191,5503,383,127,103,43,37,23,19,13,11,7,5]
private def y85 : List ℕ := [1674271,1568767,281887,98047,94207,13183,9397,7621,3181,1531,1471,823,367,257,191,137,73,47,17,3,31,61]
private def z85 : ℕ := 1362565786417722167489057935923023957808764803633060612900264933396114625303847045153221471529798253504284753889851824770714671070431030705357125833339679572932879041551153301596772850184838986366201710167915090336589743753788472850807922954374282282879637523993234154725411911760695114742610116962108230576977289727428799633240859822746516929628577763371109174714295777825160121048624883025731314840325855370274972962570867295062409187578425693914242729211436444895504295883171747872542218933275154189340370756936616074446906255415641686279524926558400584350508672285728095612159214006222821981841254244233684435707976484106084383550776894854291081865835559370270364444606782284755173355342187350814516621649201844454796120671651928997698897476918803981468034517504244708961522306777067545230052544759641564427808252155819446678098233066844859871682508052441544980304119741286137394062643608493929712341725820266692036685664669993482798507134678847698188564487047231722596956578307637161695575518556178191660781144526831158277607419251768519448768320275084787815282514879384106934922141202874973205396585700931712058232101371859809989163142122763026836341870999961889229208015791226298093063275801105205524665360901587616258385500422381079430626688870841424268985698096007632850030372918150417760059202352452434218438810319165861520642243661463088121212211064084053289221382507938324289835210857809666904727378704441633640628941702717373257203471597307405756744138560316775533006073718290993373698229383382206951510056532502354992612923239011703936555035026430676797367515429367372063082385348214689192477808977148050816513714965111483608105397925784313720161134481557707186272578827201967472698084257276446226306636405739415091140397584142081120871920980
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c85 : packedCheck codebook 256 z85 factors [] x85 y85 4194271 = true := by decide +kernel
private theorem k85 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x85 y85 4194271 → False := by
  apply packed_sound C codebook 256 z85 factors [] ?_ x85 y85 4194271 c85
  intro X Y N hh
  simp at hh
private def x86 : List ℕ := [52321,26161,16381,8191,5503,383,127,103,43,37,23,19,13,11,7,5]
private def y86 : List ℕ := [98047,94207,13183,9397,7621,3181,1531,1471,823,367,257,191,137,73,47,17,3,31,61]
private def z86 : ℕ := 224255497362339901795282825378933625686355361907648378093919793196878625543279192874858078428542440816492026180639500719978600605534522491530846130356116879983745052830911894717221202270763346164243174268471754084628632982929937463521652161563298616999516532308792967040165302490486234348535833178545413187800511495853909294577170335381164118772936260060154718980557262159711044551740142406125854000524060877090987341924863871662727714946937917625979639249887395281569709114373532862903267529786372492929700773192770856144493998699477574177713423354177865404816497596173136537306403446068088402102244243451843257142897312020454937566734574489446059295172465854028312421559215249586564357957756463182072918677717317253895374009203770623177496990735014466980755143006451537981801448316084802412081680751415833710536137174926202252818670713390820136651774640023765054603856012136480147868542732278283094903647452634706910770953692174220390286195370783993061889252157082609693767746010939137854486682892456133376469402608090294132719925902184309441142666456289839223486463079821613529552990358883272847339791427501673907611316610683989810418387730530910948677137416122136544750942797788197184094906140627918494404796684751927303512181787376156590035941474481717677992900539802417262039398534016036887467854096854851109095677855645165717040159451086894741317089673402139560527618825739853996161999736706062844433827998543603806240069382973375454910498983789586392365948862602402506202262940517164895416562753573497023340758321442567274466061259704796472837464797618763040238358705601299344516702207900285812718966599986949118975144743224787292127746335023761276360475538760393562879128139810111285785050406588075557739775204031614708639736658841628491930274909778795356659254137701304327879721511126338785990212738294373417275850431010151782083429395016999903978816255779585762517216084314965316250829436062364
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c86 : packedCheck codebook 256 z86 factors [(x85,y85,4194271)] x86 y86 131071 = true := by decide +kernel
private theorem k86 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x86 y86 131071 → False := by
  apply packed_sound C codebook 256 z86 factors [(x85,y85,4194271)] ?_ x86 y86 131071 c86
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k85 C
private def x87 : List ℕ := [52321,26161,16381,8191,5503,383,127,103,43,37,23,19,13,11,7,5]
private def y87 : List ℕ := [13183,9397,7621,3181,1531,1471,823,367,257,191,137,73,47,17,3,31,61]
private def z87 : ℕ := 13129824646709336151486085291422893897566732956320363901444539326399588986617940603439645690591423389749506395221720572986169657527526129063212198456621756038062517065948589400694023906661320112651280037395961976315751120742084915927351399801766347423895026721624462089001698065154157391537158846395027189665450672046863118213183431248973235226290042408489012827849845217765206909356636991728124711102800854239309926456183252159096447364872615078688788808315500889075331083668592847130120262517311410043210251845041326476799297050102685732473116930493121408214684473870212219493371489523375075013593081309949885494349535793721656115971591841997122900807360481461508210239313545915540146884618280018565705068113142276193826263604732932574427765886863418932143343952631964192024465665364543916023587625340236920946649107708565606401599829175000395427244439803494973812368802289937346062988109857808326260479350567267234982772211268342863520412035192144528820290786249573696948464181806596229174544039287859202640218519321724475387296251917343862899160859970419081931442362396244394804172952508780362059436939161739908388694349584600646871953668437713865108026006287132292392235937342149168140653391646837974358616769017736909187176383033942479844919595916142928576904601990829488922782933123315008124098221576073904494243643754911699758628861018712646615400247625317607473940345000301744588396683677607846023321906591407299440075958961500930597745823067209067283335387138865300810370210712863808703419448367035345514887783031355461377982577639909199989734868
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c87 : packedCheck codebook 256 z87 factors [(x86,y86,131071)] x87 y87 94207 = true := by decide +kernel
private theorem k87 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x87 y87 94207 → False := by
  apply packed_sound C codebook 256 z87 factors [(x86,y86,131071)] ?_ x87 y87 94207 c87
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k86 C
private def x88 : List ℕ := [16381,8191,5503,383,127,103,43,37,23,19,13,11,7,5]
private def y88 : List ℕ := [13183,9397,7621,3181,1531,1471,823,367,257,191,137,73,47,17,3,31,61]
private def z88 : ℕ := 45290109140632045328070783185018619267946122222211551414371303686955441761137495235949259549339720163631387308625709733075234931223675143080648105136296102136424480784999765653902295862377272421381279534425473772725459795825365039929098310280336464905545601028297707609811357286147354114234824449540936690937297228518723568505731931254517339432410063090364586341876683756474412698793448272554408273318814023963166976254274753951292917606588226943584771146821644224338892815103055729663703570397052230025744821889520334346535465917455565103326175446486581945615514971461668557366297975752454309624494939389361433277360225748333623986163469900074292994089173986990558035233670424738960836007244275650773461353781960875775853090648564528862148286532227090333580324685218755719336937533935190653179651476623782415915984810781976340357269646573685195130013103510114863311331361507148143793141584166156657660312660218889663781278197330016920384911796539039435927731195625712155701316200318711153187697447328688786856776997223002876591451511286974165248734555166493537512449502876129614408651206354004907360620709949012462993430301301371616567327126408941114721206988076197793013549776262000928162625737337043493698882976954339098798239530664332868584262830150719832633175388744287047001279505049803915690073821552789252756739138724288604660997215124383539842145350657938648533905335110439915535954924259993054304902868843442461091002339041679678724718108633839073637099579756322994252012941066596054182755377981348502377577325640396463605700046557659999807652031303902278365298234351902249963575217197520968740443305347951735295692360748562068351150619563642984902931850610336875225944209020741603672719536948713394755760111842147975870845780212357016042068711609287412157994277563792695291161065866937553712673733083927896253990524805445737216030308066397709496026587089787593515900654620247614832081140779128833292325930065737698426308156398500015821775785103206487680417781860713703976887088290348816197764968480710054322700472203496165616186451150767634421346774925967786646250157067599869397595967121053826360066293271662964304383937549506633026910927794090156633097976068826992541590696006126205785161546128113638221309742457298819359595928958740999211608653799734489204816810575672247395923834242954300829485896327562768068740513454310647557198007773658081719227676
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c88 : packedCheck codebook 256 z88 factors [(x87,y87,94207)] x88 y88 26161 = true := by decide +kernel
private theorem k88 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x88 y88 26161 → False := by
  apply packed_sound C codebook 256 z88 factors [(x87,y87,94207)] ?_ x88 y88 26161 c88
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k87 C
private def x89 : List ℕ := [8191,5503,383,127,103,43,37,23,19,13,11,7,5]
private def y89 : List ℕ := [7621,3181,1531,1471,823,367,257,191,137,73,47,17,3,31,61]
private def z89 : ℕ := 307292875557007047527581868317097027200772270146616357920535467701852199270461541889104426350332708438770464196137026963672018816579965765912943895352243903253367218540705789515494891120901534503830899508750220912035866129061177075459585012057078438747887678993633821928026722925660817899978312088913683634241047202983709517727495612670705827517607476304661997802682814903110171157953598938592472206322238305156130146662381083218345345225638972229501321459277158218251687848758943643221798939179137017448285043975508571931873929749026494495755877713046566665896685373473842146295583576609988287542179749654321938968759762898449309464793299121682687466259539169863721867336218379393959755565900118640963114972676259267376745312329080010250237874321002340134581399382307103363432265444808987027356664786807788538229990245435994833992949012810704941658066858671944775344333260218316347837784781629656270143562002183212566766155424338238226512764621627706501975163725231096533212404303770170497218017009515725906437206946718606209359538702987292470438279038405477920889822998363476177573243767271573363715281821747019102032093637436040042888208340122372201611903614071534791933795330262672937925600309661151741637492318255695496848969754398167329392062522555058133451890921777078661560521427817358148099390938869956945109423951038362472230956004033772267983936168043830913328506511572003792369804008167053917688643602478543251636789266820255692649811876756346595000642771104138929530820562350757721450702243177714264544045991929339166981350784372455453389257593127830471335077852884674468653688073661990326306699893520719870496095118552031445557190084357794442016060474389494444354333617090298544549100641401565004745846374786232310200313502861658121945493114600873931819379494805753169952146424982037159799093448530768591090779533109511830513752356209728548266684263188328982396131558663923556311367917410147460667800571857477582205376771510825792179168201290697519600737425363884063844306318396481501082407008893421520481958254064789937629135911029888975159943794276746712730295632488207383279326022818975860857786006393823480771758490592909083026694950980829024910858999857229614846600721906893017010539732029966011124073918111520519995928873219257636623198783033891457057180761001426511676056695380811832614028957473334435788303211503284173300472041979927413986484218663179438295807251673300027014746794589387160940210226171593439388293350585734085112268721927843278895910246804386619612485159144607023616991301740287029758989989126794311052437344472871237121989856206769008673218549348336118466464345468996411466029731506281739239913459613579130341766302393014882316259726871869823819756062261396969300076885277528665808833106215606731200291653886245472618805390140622392210990285468012019331140773748107215971098517963271921939946018091282515034060384548046300327975300197704722301545140656834062518769371882962724621336516719128491687308120983869079824406991946050507525074224357633610670820899540
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c89 : packedCheck codebook 256 z89 factors [(x82,y82,131071),(x84,y84,98047),(x88,y88,26161)] x89 y89 9397 = true := by decide +kernel
private theorem k89 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x89 y89 9397 → False := by
  apply packed_sound C codebook 256 z89 factors [(x82,y82,131071),(x84,y84,98047),(x88,y88,26161)] ?_ x89 y89 9397 c89
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k82 C
  · exact k84 C
  · exact k88 C
private def x90 : List ℕ := [5503,383,127,103,43,37,23,19,13,11,7,5]
private def y90 : List ℕ := [3181,1531,1471,823,367,257,191,137,73,47,17,3,31,61]
private def z90 : ℕ := 1269158766999401603699681565408627633014212785212125779723009962039363128104935353934133781186658722774335960497241638912166374787212862947337888398218405325420606154518782842045802995024430815933595672147014458469297790182916783144157338771728239516452541059610035890740696435947079493778922334726133249691022060698843442273309571999576301804641936112416274738043379011816847697330901273371910797402525907093188217981739017162859408084676510050764402012785812711453307491460334758522403991492144853792940188345220805802296465550283978081407316671211815531836797156717406756873258502782499916693140584929504911717997540611866312720510904091805139221761054560060829101298817985832897477670585098739454287370034742871605057220469350882846991085596286037045003052561706791308594025343923495165311465334889958631429178197552779516642229155125936552900604565773736368695206301803427543078515930954451539162054824897177574360491232509915920038893881729785997468857666596547520174555687502381696011540180311623905327268654672276995458286617477867209394109721850000357844822981143713362158494844929419978652355216743801723280664712413467675002486345145921631425060164018937425836347663624529155185530014387187452551076915838801112505756769685863815683555547218488621220154938111414390344193046164818950783138566949332377440283227533684800150784936059452697333864003729927984590515872368952513123412073082906776096828832376143408356401744634794052707829977893304417032120084375512422508882999666864099025801917849798537647494581812366286910742959203376308286583904230221191436790471847810961406917635844196229108557098918167242810256462415355904031694506567084062164
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c90 : packedCheck codebook 256 z90 factors [(x89,y89,9397)] x90 y90 7621 = true := by decide +kernel
private theorem k90 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x90 y90 7621 → False := by
  apply packed_sound C codebook 256 z90 factors [(x89,y89,9397)] ?_ x90 y90 7621 c90
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k89 C
private def x91 : List ℕ := [13183,9397,8191,383,127,103,43,37,23,19,13,11,7,5]
private def y91 : List ℕ := [7621,5503,3181,1531,1471,823,367,257,191,137,73,47,17,3,31,61]
private def z91 : ℕ := 1744305302633691062712972017233180692502224704788256065256352107121115715986485515853599952622474980644547282451455100295985177999057693454845067356706146080721753214734413872488931924689990109452763424857948477783838726626111099666402868090799075051055564761598357278920309462116430443285134465170839508608012366783033723607184586049023636332395605792938152353315634570494468972722833416331140700820224755948521713117563812780570717811946532622737812286689732268521995109911970079613229394477505023903998584816593840564378406650002542940952713950396138236659329584139174773850901824449564864797131579850825748519864587341427819385849938600375842927203483591358443782231969111892184783371379081304573937228566366192854622121132086007460972443662804922036878018774297998477817856954073827399270911665201309023362259088716838854183073849767761951315138015462627707665235606860555829501460136267017878643697425101325930773214315780001872795229724168041264441429432464426815847098530984718083692781569572503766329400324460198916737626080677303192981104925323097210396590060349379992242202871347121854066276406254284909774451075096725382967844881132502344598703886823644621261669350106759533508505627992873187883640363949948689849494034748600028388408590766519063073922026859532006928691039701148670888058243343483803590512722617668521259796653181328833521163422020022474407092468146045107258866583512033757462624848812623864225305541647365201881598321395925838254911286107935551522083413074973985700357972280189912565598986840144831928626264935555716669697006452449800736184074105109825747532581650311058879705576317741723498836582082569922706478116543228386288800121951474529550807140587336350759065495882556616527892113903303240160100858809226977121880311275261302451052601866268219435390393672473816128568754707674695898262079594846558219880017520695634365383967727647512932768454052020743020569829673232381037107861394213509150563658856817186023345960806804418093423671388054727440798661165235220277916224656398358528745477775318067478771048895833947168528365598662068771356121300168828429048689636157148443368499905610648515701042934722909709061845124216101381452933578010786618977305355772763900754795987297213954821319195402321320779577376708372830371774064747789082831451753401692505981744820548714455210574821470890963677436251890304320918787679135945691188957377140416123973518566611615551888347234063087083304227869727555035357275210909914140076918632767725049896416491272590398299415372829952953723263249490145290485710944553960384150661637357233878464719500921857213650243834721308294816383438242381628414848168688129603235675540544034995328424902419371639186436103990965718877076854859043902967806780628676048828039954300275832722092061972
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c91 : packedCheck codebook 256 z91 factors [] x91 y91 15823 = true := by decide +kernel
private theorem k91 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x91 y91 15823 → False := by
  apply packed_sound C codebook 256 z91 factors [] ?_ x91 y91 15823 c91
  intro X Y N hh
  simp at hh
private def x92 : List ℕ := [383,127,103,43,37,23,19,13,11,7,5]
private def y92 : List ℕ := [5503,3181,1531,1471,823,367,257,191,137,73,47,17,3,31,61]
private def z92 : ℕ := 272844836378945478126247636543865955697324967367877534180923051822894639912842219159180050273969875511692135372179124527688105878857495053024352937084158105018166888097173241820393597417986209381057014999811859888184069787015516740790656980163636195827776091159953701530897685615092772456647759901381301880328475303071478241247602505197288704886828925887926319655898641607591782568374945948659761863798183350354519469959890518853421185271341496567795659259612157362593170528795757030528788610121899942223559595661152267770059090983905430712016931793010554027046860177638350583686726130998460607260789706210408218205453458024112349944610595912697794559813917116933951115424698617576743610890394649623169424832037934620261628765015389540292425060650041185882198248323327437418540697408479921770494383382217819571170130659082793077475584586248941331147862245950725049266321294312983274579702909296629153834243105725916551017305793992813634693120195947003388452095235240729408450292365628795296295510854618049165245373430431408751094918000518052320556863696414509692283294024826462783483470132578528512178524949448055143651262899691872944866665266304140524728646175053876679849191021536937157504911157217455879910102818140320429021009468268563892099811891089573456467990937639551003486864596522022072947706996478759764716962098700373770046805690665712205536873480550549633253314824938434453912960432725774833208698436398067640977925774227285810181828837757011153006710153279435437995026283909431984836511479211937520833408029952049172965463801914591449990681939315225189090084332384669596380168595754827770657728065816298703151040497604976774724010335169913632202124180453103839504909580429843819066461902699304445808068167390922027438229215812793335374261176834117352332653123741980654183777751412494387891655919406345654155765656849212588098969971322681934735282049306966667510377797758022750947046401300436691145569685279676144834872699486784744714317815163458353220076419986900
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c92 : packedCheck codebook 256 z92 factors [(x91,y91,15823)] x92 y92 7621 = true := by decide +kernel
private theorem k92 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x92 y92 7621 → False := by
  apply packed_sound C codebook 256 z92 factors [(x91,y91,15823)] ?_ x92 y92 7621 c92
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k91 C
private def x93 : List ℕ := [524287,262111,131071,8191,4933,2467,1471,617,127,103,43,37,23,19,13,11,7,5]
private def y93 : List ℕ := [1696951,1460167,1048573,699007,524221,404113,37591,16381,9397,5503,3181,443,383,367,257,191,137,73,47,17,3,31,61]
private def z93 : ℕ := 16179608607957253646764637152799232853042240598665733808888508308012426543628800755762952163986221004537363389504529874555436867037663883022189001261563038726361937289374532168926042022390611674448524598860145675752495540383367258078905856579403941145495255388749830946585173100617960342048379737008900916284681437539531786291407637043159127253659662228877122368972315243327339675950286184380174048604894257796616739401706644432149507833538579781146633909293791549125762096874876560736540775669381750410178503317911755559665407576882664803930179007995707045243726973770365256609531625339825064839073144808183500814499365800673469093317643500595637710482436921319839132668631476153230534547715714339366665788476376681974753160566480157175814139438394071000343607116166640628869359021900399972605981746656877473282525865646342396500177027696895883365421184633458926542701639270647295943921911961151492761480465281609995099976342647582918227878876337900704532109717082768888788368337359396955716566255118175766040250919519201323278190776104775595988664412058337014664724571454351803854087893020902657196450602298054907344451056577657570505939691639520044998458882566438432209663152623681318270979216049618129027158482491301435720070029486021212013329246352794206572063960014860270154645578046227374898806532709400286341327317692085651550454792506914210088552761622403464877076028527250108309250791513589854295510690063717259158375263919382129593359937531026647518399493415985896133068912625202118356168077785474361953090627900392764440646113358017249357074933083019172379347908647165747675740587287313090565777148507105752075400726416175908548358596505801696772339888481949280687791543767083064145434985033011293098465233168244272681636813082653317620355092276727054273012835557681608879559253250059224596506856983918505512639147407941656294154939517797762625522164377529135909107069522447440937675253317783967016102251863169755082820462248893145718786016808985116587551585006161656421989769595583862153233260453525298565446912425992864885414207884978981573150272410626
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c93 : packedCheck codebook 256 z93 factors [] x93 y93 3393901 = true := by decide +kernel
private theorem k93 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x93 y93 3393901 → False := by
  apply packed_sound C codebook 256 z93 factors [] ?_ x93 y93 3393901 c93
  intro X Y N hh
  simp at hh
private def x94 : List ℕ := [262111,131071,8191,4933,2467,1471,617,127,103,43,37,23,19,13,11,7,5]
private def y94 : List ℕ := [404113,37591,16381,9397,5503,3181,443,383,367,257,191,137,73,47,17,3,31,61]
private def z94 : ℕ := 822797715131935788568552309966557220861760669336840808850351765300977011115343479489344069441992359694954659657392252032966523230953280405609739853938158387206930894889902137009766013437907387507856859552627834907096352508883214490535704576303141521453914785725713412246114101583158793261428891918117218394052451929826350627458823594756319641758145380078235446461171552704281795650890460608479070285937602195169615193283302736641236094138786432535807027118287629242794965488727404231299788912848969953626166659896617817963665460870248064323775003253061645283765282272703416019321644623572889509580564922679949738833523349240772881193932911814907071873466528394560258696103283999644665745836772190138450262194801298991599282263026710777016355815335779081636317799006375123802618996051874979455683989525232715953778716875657305512537642869990201625655176813982882121641068650381898235823197464817224867631329927210526681401905051222486708512802625735268603974307591631317000498804104876175251113681578599861705394689969204673039247913970455978097190576398464153204568178925324219799655589893615171840431179463469312575554091956372833431920920892468884328100886542953114572121680241272985706635124121173235895371994916206957310804641616169745026361950168735040444740525640750414168254122546292024038334517399897682111014629639807368112623906624870599353474922418161620202381353771251653310273289829630783311257789959057214600143680872229546796622643136565110113568460337503801563402733528829155584678560810140229591294291808621952285390086160001073061827975317212046791048406426412542074884579963236492298596121752649782880103623504227953972461503353426314871465095812927486101721470754760766714084230619240017243863947531195446289744066978231788587600412194059926466558562127646475979872191290208904049407327756004545467130108823626695163831263247838854003133160050851386712636353517764781050271787556103000856413044491345091990593553357114708
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c94 : packedCheck codebook 256 z94 factors [(x93,y93,3393901)] x94 y94 524221 = true := by decide +kernel
private theorem k94 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x94 y94 524221 → False := by
  apply packed_sound C codebook 256 z94 factors [(x93,y93,3393901)] ?_ x94 y94 524221 c94
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k93 C
private def x95 : List ℕ := [2467,1471,617,127,103,43,37,23,19,13,11,7,5]
private def y95 : List ℕ := [3181,443,383,367,257,191,137,73,47,17,3,31,61]
private def z95 : ℕ := 22754788403327504656191976280164738076846639571803750716819383828451320448321571155909514421011851357458919440390980957586984106897576334946328563533520172471136482566795636130291363468857380366913340419206584895812440395401482327407615593989942101346518758383169455699953380664519328248554664898584382112341104792215713232307871996353383997960244058444662204216969608958256482326320656755329114358390499919904512448028525951196621524823643045453874600236543077646248310021866315949076197995234557563767059830460347805246624594784967045715271624489307700473662565996597133740053035567279549593731368143810533854792518456766410763569950677942408363164563160636576834446072080497153824115716487338758403410629102821768029666709792600903304099807914935243920570359495399959113535259100152335335010966098111373864578887450158456084741459522556305993078650506934454630797225441202657883130694893176769761890641947236973827451344441340004452300764534603198561805629491637287505598984141310412061846275502622383169989991410151966190697075720297997136963471215292951887679290747989473824518322105462775611795996435893902635470097264440908415379022749382015482443959824082173170753382576475840017136892185772977158594496925774029562092158640094295566412991126487314840803079139327973271318952740168608920472698262245197325840679343064998292599072907100623425943878451448562447223898844875875298942080479801089477248525279791361335954343302263473750085522596703822621597973081750050726294327900569598892001434386032796953984791949727651699175905267659128427203458751974134447316461143601264984517341306558808418162037996397205616603770495244638730722775959182010849053185147245984922275277164335665482333787536166940861582268226207681901081309356271607629886454557317029525781955311230063952696366142340306438498973021653885049023147335788497920678390271200608064097411398687802750798161660680095983119141566238886846364595633220955044563940107437567255257771364603639048924488063810233761789205053198929670861888329392463002771323618215153869860866198255585014802584404
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c95 : packedCheck codebook 256 z95 factors [(x94,y94,524221)] x95 y95 4933 = true := by decide +kernel
private theorem k95 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x95 y95 4933 → False := by
  apply packed_sound C codebook 256 z95 factors [(x94,y94,524221)] ?_ x95 y95 4933 c95
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k94 C
private def x96 : List ℕ := [617,127,103,43,37,23,19,13,11,7,5]
private def y96 : List ℕ := [443,383,367,257,191,137,73,47,17,3,31,61]
private def z96 : ℕ := 8601621905165867764392972257404831991173259047924108915339914602955416642684438657942177336301565609827930721691261257641949567204734935285478303145913163177433245678677765917550123545268112065857038137068094184991413474088737253262744376944449489655599772604042205754510568474799204168226564972568267075323532297676598885705767830648919019771463721269959265558996510543207720780126980878625714117005380772105974701951738022653411425531068063935630833801467699566283427604936985062039873661004859927751377563767482700020945087267855405203328282320021094089601956905840300957736287102734264994510690789371536715637914475270046212628709031737581825573655518512708170582005956308175281735802154180693049858382502560022121883292828090775112472356136257456979212060592402128227791388715838125749506631794528341586624653026730226555647995116466523994116571975915813630505268266125770796522230156553038896923474040008575251086128528636975833433891099994623667156511267330502171073687497936409726674809494366934047020773445804696768078926872483842562860095044079421671912715272029545647995054422742809868315053212560879857528057868984047472347924093026022931345875817560015733815286647116982787333525894637986307255767766444622922212323964234842911228458691918552923202846671587456990425374497814610571438261745056775771308615675260107387708749745436569066536156513290983528247036796614352023764293334747537380090240868744269919043876096522012306403056913683419039719176679010732808845301919268754018702588093065595121061570417693268545735444949747156108407004020066711405219262837191025307051558835554574845115699587900976634121880365412103336240370524691989126671217369359396844675835053734184958547368157596144537692538475603453424190638671341893464199021861419635025902943074376437975477569287594684790000175429034426631950452840968041781416651180756
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c96 : packedCheck codebook 256 z96 factors [(x95,y95,4933)] x96 y96 1471 = true := by decide +kernel
private theorem k96 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x96 y96 1471 → False := by
  apply packed_sound C codebook 256 z96 factors [(x95,y95,4933)] ?_ x96 y96 1471 c96
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k95 C
private def x97 : List ℕ := [37591,8191,1471,1031,823,127,103,43,37,23,19,13,11,7,5]
private def y97 : List ℕ := [16381,9397,887,761,617,443,383,367,257,191,137,73,47,17,3,31,61]
private def z97 : ℕ := 61371631467434230790568519107150122159369438261581626203495003121049235738219393276088523134625938016797890701569308247826721374054204007460941788749214033164764667922922539601734804864278893710277348210263000817827012771451541097897835428723265421718130801515772926850585745802130597691141141315488479239084823161699515162015913022133063600569840077191256185854030417324045121141868820162596368777319380046031806310904197413185970230401130180037304357625619405179235448913554280147725921716588075466055885143789532204240002132541276133455613323997500193445402641214038945870395833441537507457334824477513848423572639868524273650032448100628279553920089756832157325674553677976273732018304557304448153526095445496601207558342361443831997743540910181876313346927715516807416904469698462982278070074998201548252610071841796975536789719488628996632843397769409792234308848275055361466539793247963424793318055705057184621267546091562546355180845832251392484039194726758222481834906899071075319903040024723246862730593836677459966682118776920811127086164509348178918048212174513292629564427820723121441887717957533417021669439721417961466224298686430376881126488160183000585588847956753001946611104350952702052444727987293266323977017911215205894289832980458058394114626718944574647528174209069414714660628701916007486676289004861681978552210571009033445219286775919831917352252933848534671357865767532964199636764316493341075183394700145686113932458452242377555432481389690589740746524842834073483391349418723160923694512092600473982653352324660710111049964123941500123732033406027180661041442299522354843878940446563317194629474459256918310856933854804
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c97 : packedCheck codebook 256 z97 factors [] x97 y97 65983 = true := by decide +kernel
private theorem k97 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x97 y97 65983 → False := by
  apply packed_sound C codebook 256 z97 factors [] ?_ x97 y97 65983 c97
  intro X Y N hh
  simp at hh
private def x98 : List ℕ := [1471,823,127,103,43,37,23,19,13,11,7,5]
private def y98 : List ℕ := [1103,1031,887,761,617,443,383,367,257,191,137,73,47,17,3,31,61]
private def z98 : ℕ := 136607595559881175625253310895995421955587034828542666664735978587254386046953113355254316641328487699997580156403791167952626821939991424718586565618904908745222858809279765122849816143658395282710685413915533498385919015737819503124482731720132333655561239474251049671284287183502734856590075709458670777482520558810152008320027938180259172766367323906214802595687282639884851683003444985359291560294570933437239164296132162509197961774814341139580166740817338760566382583329973128661784206892125307679610530453148627624209652484034814216947896095307517907585279061247945455694518068081650406114805920292279147933247375340993389380115662815531100725166238903799204298101259194059833134638284788208809212100896970726084128674483741417106955682098494367318285224862422811473725841560495089002184521088473479398216856646613475549826410514278984352734925502386427061712296883779334596972864503385840072895233564696290581829785311438118189469385318854518223842531448037502364919349354091069011161715094438155573991452276611891816655515459578651367778147235863609781975020222704963876219050150324899304905643273522588502039822983239018139314685367766183551192626002143056297369986326940840821811875536542699568990735874172591729262514950536052467912319933107223854499621577835085838971606635734150135099910780414102975192303823631056161337938030545374839437443786254412881652818822469603163439886468665319697991360556761899480004358196741841662553439159528514275027704988260012934838044819917684977563806702623484125115664992915155510032770207004139891722673847694206173868323986343930779433461682599462660626193371905538944136115020789629420645590640342345393505418130800428412671675600414408571837589052941214811039365843905206643918103150502229239626069905186699371647291083413404410416213051368368411453722582523133248965614946750079221432161937052
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c98 : packedCheck codebook 256 z98 factors [] x98 y98 1523 = true := by decide +kernel
private theorem k98 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x98 y98 1523 → False := by
  apply packed_sound C codebook 256 z98 factors [] ?_ x98 y98 1523 c98
  intro X Y N hh
  simp at hh
private def x99 : List ℕ := [127,103,43,37,23,19,13,11,7,5]
private def y99 : List ℕ := [617,443,383,367,257,191,137,73,47,17,3,31,61]
private def z99 : ℕ := 8343753443899250064837666646970727140207437415013196803682137944987995283778650870815392350927237588638801012874902237450382079773313534140469342790525441831826845457413431030561086104282329931369431972769108167248188797620720264527598543503288603811972095179390277878991749528108656585735026571699295988898838839378210557673815624138940360231716765460870749933897680671697729324564787415470212991086421415772895654213881279013925015784763790011688256271265184944649997760579747559684837240645860432022060136299499759285161506787319721909222504194088011747686378658272795350610479356210334965558544771233952097346130353239164684663868975345278811432016205543689886937324730367764901701549287160069270480230214377041728448880958851465735373226984956493009678661823357649442279347925656328412214464725726254785796382221537835030497279362267449178013489257886517086864844197416296824846070650908278039441497192774540338078705787266376421932957004977468696405542928618038134183884480958828568794528182270879749374753507929373399433786082046725357259493027668867842716292564306838431678509328218106347498544507995803507524979865876905320480120472287692341311860866033799901782264271145295076277260987155358385534863741941481012720405669514726676120098710233894308563395259871269817254957028518568658863104752798031384321600601658763116717536048808021763418280910530297301583823492184288315368901226793965876142439958506194191254943599098769821847688268467804596610747096137517269263760777539512839437123260571753521373319659620973552457720679035887736965567217425346154382446714280348582404338091819564064972645632284168807075546138768946266266305013335988461886064998795441003056293095999993441664463990546315510317864639218696426143824371579685258294115725490557945662567463932680314253509169540309971892782705447688353219277154026106038448117686455063140030675957908078977774792560819531701526263501046843904066048201771533307790512987202290641404110218037003080717116647868030051505674247537968439217855284169987838771867065895686823880593915416511775050939695611255223624763714073449288773336334365500101377147123955272444018988825983865609946426403315558942707029894071471565466324947327885077313079152104145222140998427057841407553682966343150077002240142284505024406991034877227502862263782431324259403024916829157164350977694311900840181911331358228
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c99 : packedCheck codebook 256 z99 factors [(x97,y97,65983),(x98,y98,1523)] x99 y99 761 = true := by decide +kernel
private theorem k99 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x99 y99 761 → False := by
  apply packed_sound C codebook 256 z99 factors [(x97,y97,65983),(x98,y98,1523)] ?_ x99 y99 761 c99
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k97 C
  · exact k98 C
private def x100 : List ℕ := [103,43,37,23,19,13,11,7,5]
private def y100 : List ℕ := [73,47,17,3,31,61]
private def z100 : ℕ := 51147895412000104960807063062079451518307661027257865533578528688887951223280766398314534568899560224808069322091235319579129825776536090810790147139718213201307077050217345333830488346209441157224853247613506973570269673560272193475004976901190110710211362932595563354733173411658996830393131656747146312555878040342358547775185278672251219313457628055283591862465925189626806513811003200274325041084880865366031465292647193917126206423336216573063076207157260791534293313995828200536697591811845298307944189054820205134353387895653759623708290887439104847899829374917665874852817933459968895393675101087623085869228174988308741229504631588610575505955998583792019977959809386420211465248843096984593556984784533258817679662315958029935432175911514737869904104068298725336042611657666228454708912835782660000181235594826188966060562647995056876056932586849074196344293366791365988964905756146006509143367691980468496182702773737305793093099059171593072826887162058812475153849216856543007344218280007975689290171676631919543954902968045130046136042101174893852103780219446648700501258807023229735740719648211528803256859232580177323590706189085171366423016704525230318983615742723212934340966840527358010033614606727590106038170171275525933735182702664224209499407309221077384850084954628254213988027527714660337782919604468955873148450549546678551893282150465223666519112653442749951226477256668463368340373046567638269991554060247779822002216968551417390743588150414474144083355673156114896663500546219665371897052416406214394354578674038462599959838441388029736368436328434086451489276328336399127883812257127649327770463412328050036188807778375419419428457629799393750521543397885723478890959056032454035896511028917255814280623210968555652957902989764421776622685726823918041354919226209402540265169621357356355216641921849138366248036055100117785495169398049378124851983593495344042378909411870055114376831731039179404688307207930364517020449540206185696752755198912176041156610955421953660347197662186207064616057996593043259649837536288888860398975269918951280092454567821349662424980835739365032331819942036716929294904584846103601494243292245447666304627554479592671111768526626888558242304692941598861267758353588040363540740238397709474014921973067666886739606149822251694367134026180739876261350844180261785824124137888321063700293715280575295632734313349690924958425134887326407367924226813716
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c100 : packedCheck codebook 256 z100 factors [(x81,y81,3181),(x90,y90,7621),(x92,y92,7621),(x96,y96,1471),(x99,y99,761)] x100 y100 127 = true := by decide +kernel
private theorem k100 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x100 y100 127 → False := by
  apply packed_sound C codebook 256 z100 factors [(x81,y81,3181),(x90,y90,7621),(x92,y92,7621),(x96,y96,1471),(x99,y99,761)] ?_ x100 y100 127 c100
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k81 C
  · exact k90 C
  · exact k92 C
  · exact k96 C
  · exact k99 C
private def x101 : List ℕ := [18541,16381,9151,8191,1471,127,73,47,37,23,19,13,11,7,5]
private def y101 : List ℕ := [18301,13723,9343,7591,3301,2287,1663,1033,751,571,367,103,43,17,3,31,61]
private def z101 : ℕ := 8666304108225378150193403016840659397846724686999508161658689196465664708644755212412586810429925419488781146045230352325207302444454182936353521455076666634774426272166079674104973596721510816164130340511347324785660855159542677868411157733558263619146887121129909130614870974741750045368673880742256666498765049642935517493879341983626153707120457954140458629447849412724271434730580680109797789800226528305422225536210103100376686303642228676186213804454267425751794834003665971245174359779603912921769772073529346648162454616902864455264561992215745855870908639554019246300265592096282767498787651815119317207607133145240230841054059667673089233767583376231570776439553371120820129378875491371095734787349284834268136998341650023196092739998589793403452584506768781944463569764690469710628489307098000222408251171945823430437833627213449188338810767612280083844433367376715638676465064603926200587077450326249638808754249992771336006673362760677536861523260582223194781344430095616272561866523154590524974289552447067772124350100452686867720506828937883857728240503593273611828983636136302062724176577798519332455749990527134499766511694884907530244732645462104479061192331302012118300060980091421819630960290913976670461001129966866106862091269205560066768940175868849550530123888991290193281241186610340253602927014205505731529469387695289751140338943764723081133702511223733489723968348801803209691094690756750978650226374471915377164401793377137618095044348990733674225542281797447353809257959275802090801464820949798215093266909522327220271930009243
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c101 : packedCheck codebook 256 z101 factors [] x101 y101 18541 = true := by decide +kernel
private theorem k101 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x101 y101 18541 → False := by
  apply packed_sound C codebook 256 z101 factors [] ?_ x101 y101 18541 c101
  intro X Y N hh
  simp at hh
private def x102 : List ℕ := [131071,18541,18301,9151,8191,1471,127,73,47,37,23,19,13,11,7,5]
private def y102 : List ℕ := [146407,16381,13723,9343,7591,3301,2287,1663,1033,751,571,367,103,43,17,3,31,61]
private def z102 : ℕ := 2170083693668677886319256846158978542286597458544116656602081634305438802519752333482409661000976177886948267929369832571777163557955040460157925204993640240801854703973345692800343175486864924583697193560431789240506841646851275253299021048957672985232774285662272161235324321890203576478274964560644903369913213881570294335112597513599964086845048946116088737929201180834684005310807357038227966156022965456761336369078395109679096862020614132552621248334607602980414038973854457665457070377282710110173033645831902548326290059178298891439552951755832022402506531617464443262477437886952769927974781432788412626019579778870158057467301993189724404330906869688084182885322917078513857207033139612623315495151348540190325971491728999763104117022373438736448256720721938541713707048507321415861039107963545216340814823605103008008492435027470923821542104408772080123209122842328712725623046978381748946395258981825838675186636887807060898651165246611650658330832406009390545087903047174020273905782114670929614560259211929943135624648841558234505797606022176357966136925238344209838876314655405812149573392879270373224330964127945312573249615927469897247830494841554820854811845641175041452184773568085747395333419308598027481915151987652066144128608688242645314849962446348583441175675432127035075117109377196514652951361635871904376911199303774496187024372465753054554166659003804440357318631543947929673136548021832278828070800577729610475021546359809464053443443769119743989005050385594107840909786498123269679748236358388027109624080528931981620169536345624292346358698303763997105886076167982834181777063091782646927827981132667696951173488272584645148239385870198237545197804389862425949851933678824418390547106656060096820860836334618069198105500395747062591883845394000225530898043737615128155227582462511333521248555057743267702845962148979270353410897631582118228477591474567823709468
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c102 : packedCheck codebook 256 z102 factors [] x102 y102 262111 = true := by decide +kernel
private theorem k102 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x102 y102 262111 → False := by
  apply packed_sound C codebook 256 z102 factors [] ?_ x102 y102 262111 c102
  intro X Y N hh
  simp at hh
private def x103 : List ℕ := [9151,8191,1471,127,73,47,37,23,19,13,11,7,5]
private def y103 : List ℕ := [13723,9343,7591,3301,2287,1663,1033,751,571,367,103,43,17,3,31,61]
private def z103 : ℕ := 1648635680599656699269530255570707474138857074950069318846398986168920931130098694201740806232777895436813898043210339541953296653435924852351904964473339260447652262236769812603405495967465213191272343511221611266584700453990906930932380214108664322260425474808357687011454679300542589783314429802519638418881374598598726106552859632999479625810793450272538989185279270981509240908354384002677496041487077323448274858771503179289455532214765457375266334403642593940869657106410790457609631061283633101791351927005815455410069758251180770326764622018349123177559159150197854583665864207561816241398370550656863030126112244736619652511222230925348249742609224939505544127603648217871818538002907900595772788462473607921800288788775642929784498710186800913119761602785777472347112761072321378903232426302543802761314624029466497052650482755821975870828239105102627901743596087552771816719005616406249643534093318971744944550655041669276428894279929821647463384675282219625147126002161856773677029161870352150555492552985295242821401845478662574617416863815049444499637757886836372985677947722158552906020587209402162422762351122150851971744820252593723460652515224558668322330673878492991364512181156862422170770059375865921105246795945667367533270130109319126763568722304763009142631659191339669972809570946366100274950415906574757921247849191154567632695043639013819361868685086980276341022634942796707711802658198846779953885615289816908320519980164668949328266117404136748722796968264169214513130940428366276721844527894077300436979653624421684259329618853529762003949747148498011300507972255100972729724625861251728760424883743541230713786754210106630548997768606835895398140857182252565745505646692266490739670295813048638516574388848289002159971967283511142562506523507001001733450384969190812635498876170689067890414069595959514238096199953504434359056714020336082932696822326375115782989280427975861428764122014915099687371052752506316917100112804881788815495611342089990466482287665844705783021124850930397365353453929944938643136059673237219711685741131716391657503397572350633819233559999500781343828070076586557587696178011047016844993514515281565082419192481816408495071736456846589822508396097440815230761304109347885175579992096280731249686927137239563298628518085691018174949186091188249082202781460559722885761191255305713525169480655280762980282931859398003873244618611561072775278149140586507768814193288209662541772984827795695485662713194126972749172308
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c103 : packedCheck codebook 256 z103 factors [(x101,y101,18541),(x102,y102,262111)] x103 y103 16381 = true := by decide +kernel
private theorem k103 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x103 y103 16381 → False := by
  apply packed_sound C codebook 256 z103 factors [(x101,y101,18541),(x102,y102,262111)] ?_ x103 y103 16381 c103
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k101 C
  · exact k102 C
private def x104 : List ℕ := [8191,1471,127,73,47,37,23,19,13,11,7,5]
private def y104 : List ℕ := [7591,3301,2287,1663,1033,751,571,367,103,43,17,3,31,61]
private def z104 : ℕ := 22571108524489646857647420504172843307701352013722651297491942083150762290851167499152163177946494149029042472972632717121724486857126850559398031685701928070547605417459589555184301234837303347837374049945995628086373862423897247327740461629220183501862073803442271072278553730816847921963030753363029928343389251487107953993399330929917939666130107230921596794209810084761113390779474969374853393246214993435461785285580864414887539393209784226155673842475012240014135521849658805368890778892842945730796240024452353390733155514219295202240241355700091501995194840599450958804420261858366644228266438369146217967806037055517924723557326104646036826084315218082616951981640550919606300081647014436657590957159142238789714261138942278076172129554316221355571912912714221276005832648368459322784342972097449472084358934174719083066615409361674043167179078527384693902022417019073131415697872230713652169906204119728245275887872943733338424992477236085368162977141994726581045016649833042966329254374746500081985023422232562356055627529698826432646171935526792227442143116804465947000412790767497078858131031992232237634635065511418983887289926027827609371614659383975219847841400619562599122361838687484314021707792962777710195124977577107487633567861959332807482581917986632317956759732843252790384653611412069591452862448207351358750335598679154395260489113855083688602930270695224145961337060324076046873831299056419386941934261002797813295222986537807736574125191700145290215359479300561055962200097819809388927084436773657836805579204131432856524471592124196395851087536063785134285941010691584427258318059382821629571480549800140816604813073168670859802291740951396071282633765641952371465312787170741793925361613936189743299570513341416625917552722227908301613723606358707803124479504231867723255783261928907158639565156769033964147465114444723891118271482779758073115766553171157792284466095138053578689002316374633774194836201626038090753499352612720276456135447230783987714824566993051437312413999298712736277002862803081767996574404052413939284243808679734838682543160214985058939674221123162941357421830426703871209993204504327105760051740785392626538837531896682165513774553851937835494438816308945274704150540824138229210915901987993902908913356232613156960912187533811188231930842661075668
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c104 : packedCheck codebook 256 z104 factors [(x103,y103,16381)] x104 y104 9151 = true := by decide +kernel
private theorem k104 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x104 y104 9151 → False := by
  apply packed_sound C codebook 256 z104 factors [(x103,y103,16381)] ?_ x104 y104 9151 c104
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k103 C
private def x105 : List ℕ := [2161,127,73,47,37,23,19,13,11,7,5]
private def y105 : List ℕ := [1663,1471,1033,751,571,367,103,43,17,3,31,61]
private def z105 : ℕ := 2539875475087396690184751252584440028667098293003690935707075660374884474839185983908676433324092470900591308272951888493263746535571954432287838467189522648585261711367555933833530802145061978200813711982692274264471263461210342532113243880130968561311497366067619325833886532091734328997554325564908571337075164272618669395189232704237362627168710167251671520247318180059464893999525911708144483247972135098639848725101800310197288504773932749224356989501592074099461092185130968392516412884124085273563086154596532037918699779020197165385936291958460554579341864326349645513021060728215185954803348212591730679728483084613681866093202831670684523852770708083959552346548638108916773677347413802239903808343854291518040893688991368951005734941883390476435020293868068444995607160005766838660009583159381004518670338646207529353041748175037838820963572046522634841636384142532131308693619197860697514252715669103484433337293237895211154616476520010199317500344578922319769983146662884545899493769685975102979624034143066113412601979059591321468252492088893121219557716710387565469239549391405021986029062871648077867119981052603721043476351830179919822766556852120181559863970201310257618495269402606629142210155545768477855755927488563136467014783237066201922394020961374833769376177388419296166008129989679332420711860985317948011332040871196477136074936341931542243526355948453066776951161643582276048487177917990088707492602074729561273205639484007188716977587412409840178633638707796212788029710990132040336342341124076079474136574597602144640379295259801718236349143808773022526888115344152659915707649870428751756577208830719193340807648845310885367973397203144768774337265470840381692301814829859365699607304714944817219387977209267758516643318636483639221577116495823371404359906193240412492016392366666009124340005844333905814411221905810667825185718856010553906793468741706129443746280813614695067807108547216021568760097048855686249262358192612660701564294678398178914175012765669309420386093804889241029249181417136840367614952565505162076477460093153441585910803850547103878414834199466204371097074199261532759760506963557242467493515240388774641205315666746074943759018354734289021053803691324485687601899275256875459780209164714849364489888738613650001343540766981852853076863113896413882291228776486032145298208300737841157203029962643484003431095092080751339529391115381335475967671789648475961105726198260664780347307157196762392164185229444018164435174623114274669398380955269512053137096949595825197636876254797880413610170564104662543229643360035806177073076347913048084394241155346296143190737164015405214154824407284961805831388671936516736557102458848892399789626749998750261073760823291299820654550227578367644
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c105 : packedCheck codebook 256 z105 factors [] x105 y105 2287 = true := by decide +kernel
private theorem k105 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x105 y105 2287 → False := by
  apply packed_sound C codebook 256 z105 factors [] ?_ x105 y105 2287 c105
  intro X Y N hh
  simp at hh
private def x106 : List ℕ := [127,73,47,37,23,19,13,11,7,5]
private def y106 : List ℕ := [1033,751,571,367,103,43,17,3,31,61]
private def z106 : ℕ := 11317907437789830503636750222456380799969527399401580254836793112218230633097982137950476218739350666326637505549995006819254001873090114578656604510235366426347013027461184651512789836724339812535920313939216718497465337493416333636424753853056169621141926411735750248075054348056973370244358877147113616767602559336450112965028333228401388256576279441682573203476827715434273232523390591249388301090627676152080920334532236235618098288091813515848636275776340932193614505860051371312265130779995333984310215736005884801727425341680215189484848946409539003425729905083583014001974209301566525720213907678145179447621859239160108763022057961223442824511898278866480704993127089591394029828358727028765144651658418714092249001701746585985459665969667159535486598328244687945049122785763408271229668289207176252134730926040414798560712122328223078438221279275929120317757240828233481862977622912666653790281002671026838163918603836201294388424685235653112800577153226286302474008617730485476853953301744931415316086179485749959299298769774312868331709459018061173390349566075444620300558123183455246878915588295351981671859922263015492392417888864260783907399327058362648189831434654788382635783564980942389354902642206544538047958683612084489613122946152272332854841895352795453999595279683501963540174091583817179956936782356738090124996311042091631112070779209155825711612268517838777029665609728927210086705911415202273326667633301677268056721086253458505092171020736190349847626147966731486043533880429869282320210656732086841619459421214093995641930709747758273716808590328166973420157384131632209730291115937469202144473669095957965124567794891213337352213760072309547716180711132733655971293941935282115163800732756209174774264727756153870637493107672831417194254064087201064688133136064315501509409001755607966961568798812924559970637459413133418797992405074370167147113150281906414890695970971390319907969752768467873871554117161140290853519531791734624058399741524881887512724563812461394485596279615775993149995388657912384708666007457057679945065744903671137490397847243047148579389667963482465530503153736602104562300050076939658730415892502553098047680268520806350908861373631094297121573354602454403070676
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c106 : packedCheck codebook 256 z106 factors [(x104,y104,9151),(x105,y105,2287)] x106 y106 1471 = true := by decide +kernel
private theorem k106 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x106 y106 1471 → False := by
  apply packed_sound C codebook 256 z106 factors [(x104,y104,9151),(x105,y105,2287)] ?_ x106 y106 1471 c106
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k104 C
  · exact k105 C
private def x107 : List ℕ := [1627,751,367,127,103,47,37,23,19,13,11,7,5]
private def y107 : List ℕ := [3253,823,733,73,43,17,3,31,61]
private def z107 : ℕ := 190340919463876860291843002984065527136705506454159593276006736520160981068986764727516911291015152428064098489949963616682094887443432839890684499010487172012833985784703701021039719474105801685908259976810144663682948897159763985063331650741741313251102963054789682513782908813324848732111844712243095065529492468382992217079077186766332441267952916598631029118614060192853074884547453806225424762443296044159895690460148929182744605183672115570606803120756830679019259030062643781896104854251409568586484862020126279261742629305807624023005849892517928556502901525588970284493964862182219024628296355772530330519927874074182999409814859249754218781976874118300925924447611089254289437167772661773817784585307855665041560461526313371471276364734647813016297052533220616026891931692273783761613544800159233569741370539381878556988670584162329858852507383734436549811190424861449026286623739496484910909515077375599816818960283442747857278825549894609379709828394261980778571944208338639084569582570501122093817374571387166734059387761602841016710032562692822765930550870573811641222200604627020773741099116465257623421245321036053197177718954038615310177384671502117126887597444492068436350636127185604236306615670527350063141003516661841365361405102275920335772939793342579922864889253889900352894851560172970454238836262665313742923969584915643499287082062958527282839847248602486953728795039053650414347271554405101618629170264213298651080066056090720444273371296617472608542990266853427649718576275937863282293369260016210054869479555411354893776012561958409479549103772706625367410688268156574032741240351385841354651842550164865741514515864063150138959387899840944322879738710483212125901478101773710307789805172151309248006055416460068094715213193701046814389675738656929416254026563299795136005275088497902651652296714153857845117008041307296820887391505298680639600207466391892646467096143584461038753553063090122871269137314758255990164975187271306743660845511465145771922052101903257715495581654227305387832788
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c107 : packedCheck codebook 256 z107 factors [] x107 y107 6007 = true := by decide +kernel
private theorem k107 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x107 y107 6007 → False := by
  apply packed_sound C codebook 256 z107 factors [] ?_ x107 y107 6007 c107
  intro X Y N hh
  simp at hh
private def x108 : List ℕ := [127,103,47,37,23,19,13,11,7,5]
private def y108 : List ℕ := [73,43,17,3,31,61]
private def z108 : ℕ := 3904803097539949884021400637326081954536441148636217653173233650782592975814183644797361826618018694509307241625736991401654195505236709763180333348412589427336833489381021036982220249651446166323300757521001872269896582718119798160906436787500312125308963036404042688392679915953011066677244233443093882954134373612636352189542995784821569711712749863168460869295058858100487600318932232067595953251749148063995620359172589121585899319077403384659970876441129237624495156962307432452870185319797197392287191304561844260355021521033408653271904279950828954305615372071276423765875310381402485748560604996433719165515136910717391782707588396520035582233337242386371406025283500877046518087476610725274879996550755495980433930591970739320502649771748524756325257382541776664841371811980547065185511371256061470227743040896342644433711260849575400674025440070153701125110110251473217374873582980902473710674039319537751496677387218233525801881488881538004691661004598445405698278515319304611886598930620695467083259521400090374429176033276425353165018062566617763645809074555475370821139294081540055124200936578265872490712758728284739057672358844080039742895081775528688540657046709824811898043806751001334434112740806845540662311692434609566318991744135733898655648695089448713064785282494877394212507545667401527341069721003968220793223576331887255186205441196894236064230216832783494462503228757738618135867482373893266774711010197036055625803210755660049972802765649638966974669677193465349077411486305497002016618755932629574865910071543824730562816795697075767892292600692834972224295641425161113790926719008600061837994882230956317580122240170435677356372016095745937375880910347846966537132968777791280759499769055290086259744249080365188122447975965596083000140294247545147605584294991132
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c108 : packedCheck codebook 256 z108 factors [(x107,y107,6007)] x108 y108 367 = true := by decide +kernel
private theorem k108 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x108 y108 367 → False := by
  apply packed_sound C codebook 256 z108 factors [(x107,y107,6007)] ?_ x108 y108 367 c108
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k107 C
private def x109 : List ℕ := [16381,8191,523,367,131,127,103,73,37,23,19,13,11,7,5]
private def y109 : List ℕ := [74167,66943,26161,18541,13183,11743,9343,823,733,47,43,17,3,31,61]
private def z109 : ℕ := 39359122848328276267522219485310141491988416046115450541207277773588606443641148037480842400016432266567544580302624601696404229436085613539263142151730320848872055182747469712400803004575449588268792178915626439310461048666922089142520833571065557427428419123775429992128718069640833375438475073158044112828807785600020777806835320561249079952832479449885536983521691622696887529681935345441623103118642999244928119607069096586338439671698864273677486981995624721382908305104625033601896472061647270966266891350978666747096795810845195391525412812465589442497686966965197678772685760307065004628183645446554180264716631560693226495094975651733275689857485576259162655080278613274569892531305382299362292307291903179561103883883148509072475538604806635830141888865649369105762024194083525150991160701236300590299705617664663276235642898898000301777499757637092836287691180528830544939992440421277856463807036554212221159970270646292013897243258351350632141930788274653842144510189335823277820089014699640828678113989112576774728475057914474719437770299701362067266656004893613577671340313075166143740644330386191718840144095236351328842736457176299596333451483154034277765545363341023391562619774046906598238555517668860375681808373037387963097102131294523240448063688535661332181578982339260591719838799391897655312945282183384518667435478135334238084789411602898232119688359268585173220785276911433909980190630862993923033339113678355506875258154664121873515899906775839579924871801949736554520156845927583081389571214913231999767627300596096837531375053184771279227440483604282851382414139547213464266155374989710037239729301963844680481531063927659577044525647505909130743488088528044453029157184366730150214550924453669008192388533548767818621558724850149571801839866532919107551884132069595606229864987578990893786191551332779933938660081996976653648011448722968970317702539502670040024899620415883862285063612974013149018532252163914168499046638257944175685416357942669959981657697110381783766571410496170450524331396032814048150283651203626963369653184671624913365356323163817145846439668818637416936819212020776121562535319797175140231195467688606740650041849896552521216049096366437797519350097295452184551119855272232836553382327703013033448222272177976645892638069010025918135408295419303103010839819677899375105103194297480438909735947430066242458796980839851705978794391552543682481251614493947172080052745414634071731056128922324252516248499981013271764814025407030297841704281010105518572911703480150629156430220614541093924243605770442868533972
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c109 : packedCheck codebook 256 z109 factors [] x109 y109 131071 = true := by decide +kernel
private theorem k109 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x109 y109 131071 → False := by
  apply packed_sound C codebook 256 z109 factors [] ?_ x109 y109 131071 c109
  intro X Y N hh
  simp at hh
private def x110 : List ℕ := [131071,18541,8191,523,367,131,127,103,73,37,23,19,13,11,7,5]
private def y110 : List ℕ := [66943,16381,13183,11743,9343,823,733,47,43,17,3,31,61]
private def z110 : ℕ := 1302867441311564939517716028435332745040783682369172278835997768166831109337966212056826014899635509771891351230257446256326323169703481235821262036300451883110841871370363300518266768327980870783554694033678981553306527895680371644572132269161819430801564441756269604389861470899528241258850731131733357222367760182419438259320936487699276065190475431616809904829349435714656222616659973328242239460889825477526003014303174304826435685298651729588991090074497308074601914965892419897338531170924199728386469360383406560873021098182789675435995401588075967342093572705168013912354620533760389210091814093246639588512189837051968358606825541309421873578710280925428742913323163215771992328768552885929592619561740712804090415739674881473048952084197072163720548320305939217526499377067207709946970446109759976208085316290233066676851932344576136507863279494214240587849724571488497143238324534134957821787785078052796958883140692693149811403518183916847037212085484474579429877976856906475447711062930181212125223034140494578739582596303322577250022782512572687788473025033509935555255787981952331003371523278886134122428274703957646489338241661042136324642861808078449011657854423417241299542050132956103641012793737553954433124767543163922199834890573329371526696227059509812642046804725380110463745982239448196236840812771922385938211564160029980600539967484177774961980231736052379051534832500569874961849737710771634847709399635128529127396296527547152835356359268273734504903587849771523729516200640895985010699622130406227113935533452358807527197677754585142102413460884386675509993398141286675075406325977487644821088203803425018200231773604966410847433926804565298562878870604185523253275097063501534962409810305613142539392917786811695301767911536766386871558583174627984466517389669475588545930972083341498070747326740250360275553364
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c110 : packedCheck codebook 256 z110 factors [] x110 y110 210943 = true := by decide +kernel
private theorem k110 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x110 y110 210943 → False := by
  apply packed_sound C codebook 256 z110 factors [] ?_ x110 y110 210943 c110
  intro X Y N hh
  simp at hh
private def x111 : List ℕ := [26161,8191,523,367,131,127,103,73,37,23,19,13,11,7,5]
private def y111 : List ℕ := [18541,16381,13183,11743,9343,823,733,47,43,17,3,31,61]
private def z111 : ℕ := 19397884666124193624242398580215160620351627034653801649645086302546580908701523019090460761605589316078970095752792341780313826040135737025556999166112829354378199615279226649706326357042365706440744851820784493678268229958270045935968923317458408814717477290407735941728342223805224153799872778190193187481809537789708141036664700108217295412154588901967564129382488584855936864512690491453812961770691454230489952657067349034981031402312086650791660942958623871415482102952458024933834892095819073528360368234872802867643928866419404492240177556742277590433839077262095978114664738205451903677666891536756086316321267023864325112435796996461693237590091402629723372250018784934144176940646776194205668388089042960635079666340902566836630060789578312174725491795592228337555028422584701683995030141364151763153561755911672702218816483011825755846289214560416204370331870038727184718466739564867883019512820460165126785813229010483036174285118717099405855208863658484475978570169463658147374698837558052795166343202723846747623819923876453049049503508462443053468929755041244886553455580381807701530029846261503459538502043920151399129004356965957357609825142440285751737941419060429197017761096374658435542576895620595289227784450611837931256084495526371324571554772785266728691879524542551377861702407206451706105467337538606648113471948550895767067592056162196947813843981641561510567848262962455264298957369212163727533724064912438698895132507993425452270679336454197432561188361345074915366400814524497963259614975377995523147062958310956062302027878735547762404776592145466258347949767224280644216659039121536071527677463203086497502205841824148446180581498868298448891319393580725057842075708069051123788799880827519918115900686686201957533833272239632450900
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c111 : packedCheck codebook 256 z111 factors [] x111 y111 52321 = true := by decide +kernel
private theorem k111 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x111 y111 52321 → False := by
  apply packed_sound C codebook 256 z111 factors [] ?_ x111 y111 52321 c111
  intro X Y N hh
  simp at hh
private def x112 : List ℕ := [523,367,131,127,103,73,37,23,19,13,11,7,5]
private def y112 : List ℕ := [823,733,47,43,17,3,31,61]
private def z112 : ℕ := 63226717896178245292571880469830252733962486343206259278761991394367646692324043429781741732240408346536358210771091961053848521867934175403789575082159069238045490250960666924551843388035364612526812367038092983292383560496285638679626038120261099325347819117735307487390275937085811516651157858363192195104721929907691984679360176361290602133824507840427368181973616387977335451785593862955457611397140878458784252954981570777525305295492379810740169466713430120032480672518588214143509644399365331352905195113278433834305711456749265098414327401370372832351391640854602033506345486903270253025153744361247379999600995874313618892050832964729885013962521088788224340794447891043219062514861691788501411197363855441344609058321658533034198237601439145378174553190883506114176029668864608843522187906277528755945581221809217257527972537268413630030607374626466425696567994076787044866555836192960617572026524793535683335174263793230609301611368418651819561609196978905511855321002450965815044459095163376479296988772702510661507978618852896048506889177097007957296761847301287498293240389459450080118972500382513538542788569846042376279018156597809992551457346242787623794577716602325569347990521856005614722606035779387148557152709179767858639989306739827700487861191195762838138359703711431271270247064143986599320890625001067828282822694853692084097302424779815631815391051320127887281495192555651886882275677494792013890567607913119494351410731476
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c112 : packedCheck codebook 256 z112 factors [(x109,y109,131071),(x110,y110,210943),(x111,y111,52321)] x112 y112 8191 = true := by decide +kernel
private theorem k112 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x112 y112 8191 → False := by
  apply packed_sound C codebook 256 z112 factors [(x109,y109,131071),(x110,y110,210943),(x111,y111,52321)] ?_ x112 y112 8191 c112
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k109 C
  · exact k110 C
  · exact k111 C
private def x113 : List ℕ := [37,23,19,13,11,7,5]
private def y113 : List ℕ := [43,17,3,31,61]
private def z113 : ℕ := 1393628402501925507689760810783655906394399489004936317781975433471875911142498680210895712811089006581043630842986337199026825051427151958753398383917943778749218727048017674534893681487323235089563063189987059722555671012723453930941200671403084509511486643743645436119409755355344752251172808376183786983715380166526575638255127255414219272477277738169988885655858147250863128962271392539535353096208798480365536171694114483456346929387278138576507473447011878832934200496237232197711155459625913615624673913932555709511454290920584079567034735452523353447038421089033133595878740239656002281538102164927552421462093549852601929283899703265880612101362197509713820550689067284857965919132722428807126228184053349839581594166624943722920258062919747006494230259975632268081970802992185522739597050716494252391678187561501006103214067216973361603509625151278884735885661848912267164809232541508244297467348063698395441681447705781872568737399188814742928989302643350123253185853884892230640616960109543025104357738201513226308716037357217844512743714177127343092117738707825033293244785877894898474922433392541579099665228032998187018221458618075491289138436413350584462056734557410894429872716639771641192158659382003882498149171829971424863052690842704557709969136027511577477715596331368324621736297469061547979591190491657687329402748271860898636116786267168638070336649750435990714397734896663281572188471919326692466492776723459193026766832335761938058776086156203125611721233203724509316834147063691628840404217449669416880603861882279885515986688121708221678843279342618264284243464831947467191682506339965172806197415208100013448638660620914069758266112795238646776683115967480595909417561239348158612013436529596114077705574119771133107844826363373769570664104924956614853316858377696569331641235412193566516162395565922485272433780800104748214665869833066846235536538287017822987181306063945227461841648434385008311287525192345647501145919587963697794690981578832609300337130936182098287945244620188374620824945497066690614423640901195501566726746756996160763267182377313572537007921665184375799609487397831510687057549432654413851837996469763628453679228363224857449870983302994226284772136598093642298237258862709172121828299145707664572426464502633274699606967212083039869685332
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c113 : packedCheck codebook 256 z113 factors [(x106,y106,1471),(x108,y108,367),(x112,y112,8191)] x113 y113 47 = true := by decide +kernel
private theorem k113 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x113 y113 47 → False := by
  apply packed_sound C codebook 256 z113 factors [(x106,y106,1471),(x108,y108,367),(x112,y112,8191)] ?_ x113 y113 47 c113
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k106 C
  · exact k108 C
  · exact k112 C
private def x114 : List ℕ := [26161,8191,6007,5503,4831,751,151,127,103,47,43,23,19,13,11,7,5]
private def y114 : List ℕ := [94207,52321,16381,13183,9661,1471,823,367,37,17,3,31,61]
private def z114 : ℕ := 7325060603172013153831156854699802141414225758068073412365664579387607023517056902961415972873110057835076499827089575048728640887871198640246395293973071337017779838948721876561995694621329390343929920231780072254697728121089306365259783470441238680484850330411020769652663685338770992132828290671426940997513760780549111025793741587179889495294635744151310576120357323241365842523103940342750162263709571270014736705224648742566596808036831694161080373068545536800704317324567679502297335475185108782075483809620069663680373331845118721686359935138406659790584941261576916203905148997296728664501522937945899636834956985951509918168662860059444171339117550784895181145543735105946139727810439798633770476215982766700528421875333471658633162230587420022714250892358987950168374336466951166691727266358307197010170228101268646794926573849453192648796513473276743295863690963325787967266706098450861722186506787032660046512996561647012863221970660479738635630387209650827898183427826597995275738076869528246372914873681930880646902982611158944765573068957104727747195608282519505888743340710706348597014133209721607807405603541220118364878440256737723138743096251280261635765170299710792811107296148686511593750067708743539229502035899927773240844142779944191066846061894683057231323558495397690901606349079324864432441875173904050517283375365462245621589789924599120959310528183704342210347816881460945833718938811605506332818212368289786771608586969431843623575304720811133084418535034724138149438485394309532292509337840736209739765474881155593021342984245853216569553114001768053574585562964380304000474932241864081823633758110642567331328260159639512708901701072655030371453122581888162164961099972701861299092865360791052574568185221423141373143554607537643987788233192895118008830959113172753486945660739004554018188533390836770301463234354982463720476077194057064246702546426281168682291837510826881997596682049116648078326757663565734063588354031116996944314327482705182477306306856385248473679584603488934146365936416593787337731225713747984712307337124980577062327721050747390602644492532045291237259813921096686832500305130238910657933118462627427183528952056806606355112079301266349102659303674828655904564036245391214093052847275448205524
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c114 : packedCheck codebook 256 z114 factors [] x114 y114 131071 = true := by decide +kernel
private theorem k114 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x114 y114 131071 → False := by
  apply packed_sound C codebook 256 z114 factors [] ?_ x114 y114 131071 c114
  intro X Y N hh
  simp at hh
private def x115 : List ℕ := [5503,4831,751,151,127,103,47,43,23,19,13,11,7,5]
private def y115 : List ℕ := [1471,823,367,37,17,3,31,61]
private def z115 : ℕ := 206590219679725199891091835104696316438188162905263952337492498050741283656499075712174925329335261342336939594681995041741888212918270191757246877848505277696891166685694517764818298605449197933174288405308398878758483505389137487530647226448102512306960032669960962285068807814860383240761903741911662667695989580683055413991852138995972584920463152645255584630123828768574959409706234456531847235534667428627401639036177014025628452279075262958348152846493586858686024549094323101925341015431794072258994873064723254386875790406554654643066616715148666782385339248459096009149998953673650625949313941559802335167061079213658804519256705572896506880712025321559937730491321282947946269215611332450800869017665566967047236188490964304530594046371263314074909137709527737395159121580797582773301428328292966595582955745956348164838072213101366084947475535099225098043613614038955816398190495718746493863349836988604427322693556941843916367069282381402788355648804058121722589614324312133135193753613263420506147951551913564488469940173557423116977170351835064471080365929392409793694803479830280430717944015852094284018548874099688967666239776845937232121478185960055023784994834114327757402536723782802943708042113907523969534425873264404826788363935608865005662085650139911806113766853789799443286207605816348765752884507916300259589022942458944750054142734930607284891162955511156794065901271951688605045481041609460999973172556652813528038334612359231990032733170413730188978799541696185534612861050912542805823854121006415019108736438683478376633721518406794417239075450079956414706357431540244139568111123865011761906798497712807079912763153708734571703430173039325194224625901850946
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c115 : packedCheck codebook 256 z115 factors [(x114,y114,131071)] x115 y115 5503 = true := by decide +kernel
private theorem k115 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x115 y115 5503 → False := by
  apply packed_sound C codebook 256 z115 factors [(x114,y114,131071)] ?_ x115 y115 5503 c115
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k114 C
private def x116 : List ℕ := [751,151,127,103,47,43,23,19,13,11,7,5]
private def y116 : List ℕ := [823,367,37,17,3,31,61]
private def z116 : ℕ := 45077115380198371035039925011865600703412380909603501051525484463947807636716026767691564589725766282027965938456545804230493138187206874359882397095021467039429831849346846641274291550327227525845739110989248490909035099274525534476482322151893327182227317244671044790527977098514074741968581481659696185236050473198110391352062479516208439140936109027878552529640287936103052351468508789956883870139871159974689941602919948432130721590984491068426262618368915697499524356967536092440630849032295965073320887420323632885599245177159785853989916042188914194826227510968775008393058109863810178963014556144341399967865191954490558662753200835851257103542761980690931281271209564897407855536615701844211799800543701422326981871019965832708977327774421068881519065732092709525517320725507404911925864741885486625428298927074365899802008824758648704803445709804488485694479262175504822139687451936712667223986396107716028439633063061489663547297607859875006216801886072591767353981535707576442177440363136274656937094897317260035434683214206157895163531931412352668682240223803524072024639400584398183775112409811481311452589132825765304061991956742491375300707555576925182460682717662444630070957523996385968621322696498544669385078681875633130604253715871996247316192603759261213714679397437619102098837884399741258855505062300130923413497478906591244823791347391602698031054607607529626264723863762712721831963025714968187345234724848477620095594994961669206227617960851618495168419580022749469414051584394657995184163034988956020617248338845359105012577735568515559421765279851499914997385991706385899517777140702290183004853072345100744927815115643914998598904732558627094709742146416891910002110314013812848749106335331025169776731863909853390023616582681324047355552847322158456133004929287707321136579958103542984366404920254747147483189656690108808289298630026642897453069191025018821652683851097844361240881568901229049037258908
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c116 : packedCheck codebook 256 z116 factors [(x115,y115,5503)] x116 y116 1471 = true := by decide +kernel
private theorem k116 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x116 y116 1471 → False := by
  apply packed_sound C codebook 256 z116 factors [(x115,y115,5503)] ?_ x116 y116 1471 c116
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k115 C
private def x117 : List ℕ := [823,151,127,103,47,43,23,19,13,11,7,5]
private def y117 : List ℕ := [751,367,37,17,3,31,61]
private def z117 : ℕ := 1703097885051045702224216320419211020385279582516556503419595969006418143286771542964433600019886210128927664019698720423273260433929555743471188880302492300719494230559942974157212498536221643040522514846960201820956032232470558449409269154077200114251188950446204936268075932014121781235298190390256571371726584094009885669892185494579366160083266072929110288397067312010043387813114757015173168658153417012531036389363354358527753116576256294877360361481581618112489856228094006074433033942555012496876298795436261474526969233853686902873619854381678351548934243812246790442274612864651789067827109824773950519647858586081676252975355253972661237822314572003949446245342910604145225220960578188992378690149019403597900275144938787685594703699874051141045357767161455218971481266915059459535923577871538603084679840371221742755095222944429221977819860033358095808994611074084826742259440523610028950943986335324610787023371324181266110966469755871834670357833445835444101796922642048286470036364218935373329258273558190773654589529975538543828945087533969799519173666536027389702822187706141871305090745047094969312193098833039612339887750316705880636280374559755269125645883190100044950361959596837146960622465910328949419954240471491560208078260052275112939591118560744035507594770250958038780361823500373794624771417329488812578440590063453017977333551217592919681006309886328548781166816493515928348959593534332066550328316458032294954173441433276822484452469421299699825182345399100107282454048103923073436537430746265231522806095983926568443080171913527549281884150583366631657324983830518284604501049300971353870098318498652289261047443120385717381181339871578161465164814110050455366598713554643659430682322881283788868509920557145591139703326329428224513316893420559488768183227675663769943460792881243262511391167649976931616644698892667784196735160177554062530535330042853169544352142813953897369545086961114865189389271218967075268124075682376006181969835494155151045296316022293434655330693580035356380564319198983421270887325300458503594374561468985846802937826089706371801698823427948075141559957235354642840928804457522744517296998263093754116006871479580274927225340343735515724785201415189125330228516642174291435879172633532984631775587881153549108483981632303419775474547282352414369895364347463852842797504873741591244306082968038950648390276762477868894014330783311900233522014618759041886793224835241959001843912588622892397890427942753006042160425550883271983028990598272001059434893765774659333830301542652065220061242215870089847694312108560579551221721280099405920132095112839052310965331481911931134066554700211169537841188856215708962119866288873589618069490092838645796992102581491865705636594481475140514327135563547839488314289860500324508
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c117 : packedCheck codebook 256 z117 factors [] x117 y117 1471 = true := by decide +kernel
private theorem k117 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x117 y117 1471 → False := by
  apply packed_sound C codebook 256 z117 factors [] ?_ x117 y117 1471 c117
  intro X Y N hh
  simp at hh
private def x118 : List ℕ := [127,103,47,43,23,19,13,11,7,5]
private def y118 : List ℕ := [37,17,3,31,61]
private def z118 : ℕ := 21079392051254450136271588349950912234287645226528866487550774792108925179749002597417324087899088200922718379183019686298328861690527348625100759376834683728954930021023386279505220115579871821665094301039592383226661989173135295404006329647249915281473176965391147615678922725349753354336704584569373653905073682703914628313663556714697382044231153575573447377133634837314215546800923664450601221006130239704630731479451785172322289339395761728703809706173883975037581884266930539876203615033297901864658241184229790722023695034006958978830774739462062394362193165753545826436406719920838334723010588191084745516848121203441102741059472371446918144340558707041470750230791331079745034578592527364810100756909915544228621103671935782766986596170065404321741298498811633248076214540988876478670319371172165160220829384963008728965674946863612577287130811561258778421728053729368737409902846313601352182735612435160135151679074602763027398530245357080783547564963103534685045235545213086532098722239020918157965220002646497164268420997855459693499558633920153195997338622978859154563492000595587566225930824965491550037085383371010877898379999585442394941679540234300254328611396039496648609354275289520351266125623383429038499233038304992123405789375879915814016641210103518979340439983290913439263307591415870657868695052040036677065469150784653186727550116783977366073481450686278685440321169355222714280971680224563391391522787343985510739730082210880844740204981757042467724332101192873167799555936166118935226665537458123731169691191878520512701979993690434917454595314782942987286325281494737539793972364699615612014243222587076900397892079897542345934656413363129733846512465183344931850683214144490864953901647394945954384493346823319474952751716694896861360879650259965084511742512831948912889854020235366991476026484249828732510659922895716271463471630645118636720678954597033100659396875120988856452725283990991069541238634921244555576634165536933840944546308646288678204172558657871763499619450048481856310952351914635732881065426532294530091771106599880084044558476706268189359079883624668804463300124046360047558538628732207004706837028304825469703477289979622739529126886528229330688768067734111256443304374999758425453696411108002318671967397464268555117792546370741085094065647989288109555651160280081162776435517722653091883042146806712193887269721197075875486302683955324689359280259421235800992318488610745253052818823571203530808327022790729372
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c118 : packedCheck codebook 256 z118 factors [(x116,y116,1471),(x117,y117,1471)] x118 y118 151 = true := by decide +kernel
private theorem k118 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x118 y118 151 → False := by
  apply packed_sound C codebook 256 z118 factors [(x116,y116,1471),(x117,y117,1471)] ?_ x118 y118 151 c118
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k116 C
  · exact k117 C
private def x119 : List ℕ := [19,13,11,7,5]
private def y119 : List ℕ := [17,3,31,61]
private def z119 : ℕ := 986635425482452219492434118569742476191539148031864436874951801356151870287870034372734289517171053710247257342888160053351280771133224655980553261563933935774064158457627819602828676454342575120481294157101435211000791703466816313159398244389331138322128265413186871212200990627094791653531800269852310952910737999146218059621047598103921076421168879320414187046834926908921469927353434883425511673911625350348344821707099985800160027389761610031145035824686113724711476548231039083708626394974333789939185405863671428130093702466032534796526783280374356976442346622956116123490442481888114531120882742291927609474094812554032367534613708633352555530463968870027364191747971303775590756765433152528050059372865719416615351775095090513196231781288847678436654723353421670462912682695732201740582729196583628293921053202319188859536127547639186681110534821119443511286176842239094012414544098491715610047238946085120116131159216985177940203110133079892925278151752315197518660511463496528506459047349829730230581617427744578232807844825190207764383271783347893361077299821825121323319896989548107719311801881488950010844342688482151475450049990224736572056768134200788739076339138518428666247669261555850755228655043551474363260273514449143752179329132710780658620545219362638790042648170687275602016957898681999124179824709019855341611024485690417082814623869947748441520347921861751371810351494282626471932431916420352446558595530387785055229689146410725588519477956953388696753885190008102571168689838203144850898078150432665669064266009457266174062936063467698309410638099908214482445062048105217052027865482337004615289730366815811147097403521126318364263259658833090592827824979028012300366884320200617138630954066365028012842468814576863946586450190548407939900414993985078785298501165758543823766425377914806124231191353539078899796364430544568857795424501421887003771313047913957096733296553597918943474201273551936872272267110735997733019644802917586702429267095395961808784173961709023399298146954422473259030114312085664221506157841465021003729450430687099245984670662723996089737423092859047401828967639805695447750011014295091051526193335409819304118681356591243034747700985587904912148717275480270114671598729649853279861218546793994326568691645035570454566499332721015334883802085065600839671393888329139253062383186247738737492562049840113674169675819475193732206957792049191580437194438427062072447058810461876415771294314599230372699376111163987901951480237891629590763426566366035411352905938030223639264878944144980
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c119 : packedCheck codebook 256 z119 factors [(x21,y21,191),(x100,y100,127),(x113,y113,47),(x118,y118,151)] x119 y119 23 = true := by decide +kernel
private theorem k119 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x119 y119 23 → False := by
  apply packed_sound C codebook 256 z119 factors [(x21,y21,191),(x100,y100,127),(x113,y113,47),(x118,y118,151)] ?_ x119 y119 23 c119
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k21 C
  · exact k100 C
  · exact k113 C
  · exact k118 C
private def x120 : List ℕ := []
private def y120 : List ℕ := [3,31,61]
private def z120 : ℕ := 2960028591673207076439896512380835839924280159122306503314565087627633056944205895292230291268679797847526926342977910701168582834284939642577243743126110233015664661906248375674397744470080265768759877014747484069722885969153721005634831913001488364348012574477354094277416139483687289597537384037848705177072015937046247880170145821206998459153777686791643749920595452727012852868179915323925730207637562311764206365575973029214634937590453989302042278875559742959636391218514355398256007326800552106132441212235101072705684108274263568545732212093549187561472864071625010924810382833223668793909902152487695213742515301770908351838762042132806949327473947329884449329785362376433668181465660844249064465021487362952436295364883527588542496186870437091606995885858316634562944824094474812587100871407528740472599290442397101457561626666605392269531294684164482098643668314251879651526284743762793416120959882677721515219869916573037741947500002834807691760549648746536321768289924415402095748332632982704554506348296913635545998764625347516087357376103208139627778196080924496760226523314733502339437809073461771089290278847120974032061603175051911967333218557126280135520811159955685091465111475655325460902574086359086400770313755073930979183327811952840138942084707430273811545419800236400134918849696848782504179073123216312588147314687865591038536549839583416175013796024728107609091418565539527603671734843407604004082467570978162215876152390227784304717668906262750669347839602445638060997526541938189185613690873543397486601950588095204299477539823025972442680493924458729321157231998874912482961052066008133971714066223811131405495154411013419493556848874595278329859085690633859964914304877354122620193008771581436817710907357785849470298108797587130899739497438920121057314889856927705064321486344846821735166804506568899190395252266964735242358162714016992723155046106296298826787205617549447760852
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c120 : packedCheck codebook 256 z120 factors [(x0,y0,3847),(x6,y6,67),(x8,y8,127),(x119,y119,23)] x120 y120 5 = true := by decide +kernel
private theorem k120 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x120 y120 5 → False := by
  apply packed_sound C codebook 256 z120 factors [(x0,y0,3847),(x6,y6,67),(x8,y8,127),(x119,y119,23)] ?_ x120 y120 5 c120
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k0 C
  · exact k6 C
  · exact k8 C
  · exact k119 C
private def x121 : List ℕ := []
private def y121 : List ℕ := [3,31,61]
private def z121 : ℕ := 59
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c121 : packedCheck codebook 256 z121 factors [(x120,y120,5)] x121 y121 3 = true := by decide +kernel
private theorem k121 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x121 y121 3 → False := by
  apply packed_sound C codebook 256 z121 factors [(x120,y120,5)] ?_ x121 y121 3 c121
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k120 C
theorem root_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P [] [3,31,61] 3 → False := k121 C
end Erdos1052GammaEncoded4096

namespace Erdos1052Sole3FiveOddCertificate
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem forest_contradiction {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hExcluded : ∀ y ∈ ([3,31,61] : List ℕ), y ∉ P) : False := by
  apply Erdos1052GammaEncoded4096.root_kill C
  refine ⟨by simp, by simp, hExcluded, ?_⟩
  intro p hp hp3
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)
end Erdos1052Sole3FiveOddCertificate


/-!
Cancellation/context wrapper for sole repeated odd prime 3^5 and odd a.
The fixed chain {31,61} cancels to ratio243/128. The binary seed consumes
one factor of3; the virtual kernel is2^(a-7)*81, leaving budget4.
The search and source framework credit @adammcarter, @aroth01 and @gregplumbly.
-/

namespace Erdos1052ThreeFiveOddCancellation

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)

def fixedPrimes : Finset ℕ := {31, 61}

theorem fixed_forced {a : ℕ} {P : Finset ℕ}
    (ha : a % 2 = 1)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * 244 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 243 * ∏ p ∈ P, p) :
    fixedPrimes ⊆ P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 243 → c ∈ ({3} : Finset ℕ) := by
    simpa using (prime_dvd_prime_pow (e := 5) (by norm_num : Nat.Prime 3))
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hseed : 3 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 1) ha
    norm_num at hd
    simpa [add_comm] using hd
  have h61 : 61 ∈ P := S7 61 (by norm_num) (by norm_num) (by simp) (by norm_num)
  have h31 : 31 ∈ P := S1 31 (by norm_num) (by norm_num) (by simp) 61 h61 (by norm_num)
  simp [fixedPrimes, Finset.insert_subset_iff, h31, h61]

theorem fixed_cancel {a : ℕ} {P : Finset ℕ}
    (hW : fixedPrimes ⊆ P)
    (E : (2 ^ a + 1) * 244 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 243 * ∏ p ∈ P, p) :
    (2 ^ a + 1) * 128 * ∏ p ∈ P \ fixedPrimes, (p + 1) =
      2 ^ a * 243 * ∏ p ∈ P \ fixedPrimes, p := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hW,
    ← Finset.prod_sdiff (f := fun p : ℕ => p) hW] at E
  have hnum : (∏ p ∈ fixedPrimes, (p + 1)) = 1984 := by decide
  have hden : (∏ p ∈ fixedPrimes, p) = 1891 := by decide
  rw [hnum, hden, pow_succ] at E
  nlinarith only [E]

theorem residual_normalize {a : ℕ} {Q : Finset ℕ}
    (ha : a % 2 = 1) (ha7 : 7 ≤ a)
    (E : (2 ^ a + 1) * 128 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 243 * ∏ q ∈ Q, q) :
    ∃ d t : ℕ, a = 7 + d ∧ 2 ^ a + 1 = 3 * t ∧
      t * ∏ q ∈ Q, (q + 1) = (2 ^ d * 81) * ∏ q ∈ Q, q := by
  obtain ⟨d, had⟩ := Nat.exists_eq_add_of_le ha7
  have hseed : 3 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 1) ha
    norm_num at hd
    simpa [add_comm] using hd
  obtain ⟨t, ht⟩ := hseed
  refine ⟨d, t, had, ht, ?_⟩
  rw [ht, had, pow_add] at E
  norm_num only [show (2 : ℕ) ^ 7 = 128 by norm_num] at E
  nlinarith only [E]

theorem residual_facts {a : ℕ} {Q : Finset ℕ}
    (ha : a % 2 = 1) (ha7 : 7 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (h3 : 3 ∉ Q)
    (E : (2 ^ a + 1) * 128 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 243 * ∏ q ∈ Q, q) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, c ∣ p + 1 → c ∈ Q) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, ∀ p' ∈ Q, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, ¬ c * c ∣ p + 1) ∧
    (¬ 3 ^ 5 ∣ ∏ p ∈ Q, (p + 1)) := by
  obtain ⟨d, t, had, ht, Et⟩ := residual_normalize ha ha7 E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2 ^ d * 81 → c ∈ ({2, 3} : Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h2 | h3
    · have hc2 : c = 2 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow h2)
      simp [hc2]
    · have hc3 : c = 3 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow (show c ∣ 3 ^ 4 by simpa using h3))
      simp [hc3]
  have E0 : (2 ^ 0 + 1) * t * ∏ q ∈ Q, (q + 1) =
      2 ^ (0 + 1) * (2 ^ d * 81) * ∏ q ∈ Q, q := by
    norm_num
    nlinarith only [Et]
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hQ hK E0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hc3 p hp hd
    exact S1 c hc hc2 (by simp [hc2, hc3]) p hp hd
  · intro c hc hc2 hc3 p hp p' hp' hd hd'
    exact S3 c hc hc2 (by simp [hc2, hc3]) p hp p' hp' hd hd'
  · intro c hc hc2 hc3 p hp
    exact S6 c hc hc2 (by simp [hc2, hc3]) p hp
  · intro hd
    have hh : 3 ^ 5 ∣ t * ∏ p ∈ Q, (p + 1) := hd.mul_left t
    rw [Et] at hh
    have h3rhs : 3 ∣ 2 ^ d * ∏ p ∈ Q, p := by
      have hh' : 3 ^ 4 * 3 ∣ 3 ^ 4 * (2 ^ d * ∏ p ∈ Q, p) := by
        convert hh using 1 <;> ring
      exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3 ^ 4)).mp hh'
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp h3rhs with h32 | h3prod
    · have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h32)
      omega
    · obtain ⟨q, hqQ, h3q⟩ :=
        (Prime.dvd_finsetProd_iff (by norm_num : Nat.Prime 3).prime _).mp h3prod
      have hqeq : 3 = q :=
        (Nat.prime_dvd_prime_iff_eq (by norm_num) (hQ q hqQ).1).mp h3q
      subst q
      exact h3 hqQ

theorem residual_excluded {P : Finset ℕ} (h3 : 3 ∉ P) :
    ∀ y ∈ ([3, 31, 61] : List ℕ), y ∉ P \ fixedPrimes := by
  intro y hy hmem
  obtain ⟨hyP, hyW⟩ := Finset.mem_sdiff.mp hmem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · exact h3 hyP
  all_goals exact hyW (by simp [fixedPrimes])

/-- Context wrapper for the complete finite certificate. Concatenate this file
after Sole3FiveOddCertificateUnchecked.lean for checking. -/
theorem excluded_branch {a : ℕ} {P : Finset ℕ}
    (ha : a % 2 = 1) (hm : 128 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * 244 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 243 * ∏ p ∈ P, p) : False := by
  have hW := fixed_forced ha hP E
  let Q := P \ fixedPrimes
  have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 :=
    fun q hq => hP q (Finset.mem_sdiff.mp hq).1
  have h3Q : 3 ∉ Q := fun hq => h3 (Finset.mem_sdiff.mp hq).1
  have EQ : (2 ^ a + 1) * 128 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 243 * ∏ q ∈ Q, q := fixed_cancel hW E
  obtain ⟨s1, s3, s6, led⟩ := residual_facts ha (by omega : 7 ≤ a) hQ h3Q EQ
  have E256 : (2 ^ a + 1) * 256 * ∏ q ∈ Q, (q + 1) =
      2 ^ (a + 1) * 243 * ∏ q ∈ Q, q := by
    rw [pow_succ]
    nlinarith only [EQ]
  have C : Erdos1052Sole3FiveOddCertificate.Ctx Q a :=
    { hP := hQ, E := E256, s1 := s1, s3 := s3, s6 := s6, led := led, hm := hm }
  exact Erdos1052Sole3FiveOddCertificate.forest_contradiction C (residual_excluded h3)

end Erdos1052ThreeFiveOddCancellation

/-
Append after the certificate and cancellation helpers, with canonical import:
OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

Exact registered target: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.
The three supplementary exponent sieves are unnecessary for the contradiction.
-/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, fun n h hS he hm ha _ _ _ => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hnlarge : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  norm_num only [show (3 : ℕ) ^ 5 = 243 by norm_num,
    show (1 : ℕ) + 243 = 244 by norm_num] at E
  have h3not : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by
    simp
  exact (Erdos1052ThreeFiveOddCancellation.excluded_branch ha
    (by omega : 128 ≤ padicValNat 2 n) hP h3not E).elim
