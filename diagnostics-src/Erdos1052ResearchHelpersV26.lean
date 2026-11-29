import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2
import Mathlib

/-! Twenty-sixth fork-only helper and performance diagnostic. The generic prefix
is byte-identical to the locked held production candidate after its imports
and attribution. Four unchanged-state terminal profiles and one complete
930-state packed chunk test the merged proper-divisor hint table. No problem
solution is asserted. All numerical guidance remains checked in the kernel. -/
set_option maxHeartbeats 0
set_option maxRecDepth 4096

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

namespace Erdos1052GammaNatGap
open scoped BigOperators
open Erdos1052GammaFiniteSourceTail (β)
open Erdos1052ChargedRootTail (gamma)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem beta_cast {n : ℕ} (hn : 2 ≤ n) :
    β n = ((n + 1 : ℕ) : ℚ) / ((n - 1 : ℕ) : ℚ) := by
  simp only [β, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ n)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem gamma_cast {n : ℕ} (hn : 2 ≤ n) :
    gamma n = ((2 * (n + 1) : ℕ) : ℚ) / ((2 * n - 1 : ℕ) : ℚ) := by
  simp only [gamma, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    Nat.cast_sub (by omega : 1 ≤ 2 * n)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem beta_prod {ι : Type*} (F : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ F, 2 ≤ f i) :
    (∏ i ∈ F, β (f i)) =
      ((∏ i ∈ F, (f i + 1) : ℕ) : ℚ) /
      ((∏ i ∈ F, (f i - 1) : ℕ) : ℚ) := by
  simp only [Nat.cast_prod]
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i hi => beta_cast (hf i hi)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem beta_list : ∀ (L : List ℕ), (∀ n ∈ L, 2 ≤ n) →
    (L.map β).prod = (((L.map (fun n => n + 1)).prod : ℕ) : ℚ) /
      (((L.map (fun n => n - 1)).prod : ℕ) : ℚ)
  | [], _ => by simp
  | n :: L, h => by
      simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
      rw [beta_cast (h n List.mem_cons_self),
        beta_list L (fun q hq => h q (List.mem_cons_of_mem n hq)), div_mul_div_comm]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem positive_beta_den {ι : Type*} (F : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ F, 2 ≤ f i) : 0 < ∏ i ∈ F, (f i - 1) :=
  Finset.prod_pos fun i hi => by have := hf i hi; omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem gap_of_nat {k a b S Pi u v : ℕ}
    (hb : 0 < b) (hPi : 0 < Pi) (hv : 0 < v)
    (h : (2 ^ k + 1) * a * S * u < 2 * 2 ^ k * b * Pi * v) :
    (1 + 1 / (2 : ℚ) ^ k) * ((a : ℚ) / b) * ((S : ℚ) / Pi) *
      ((u : ℚ) / v) < 2 := by
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hPiq : (Pi : ℚ) ≠ 0 := by exact_mod_cast hPi.ne'
  have hvq : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  have he : (1 + 1 / (2 : ℚ) ^ k) * ((a : ℚ) / b) * ((S : ℚ) / Pi) *
      ((u : ℚ) / v) =
      (((2 ^ k + 1) * a * S * u : ℕ) : ℚ) /
      ((2 ^ k * b * Pi * v : ℕ) : ℚ) := by
    push_cast
    field_simp [hbq, hPiq, hvq] <;> ring
  rw [he, div_lt_iff₀ (show (0 : ℚ) < ((2 ^ k * b * Pi * v : ℕ) : ℚ) by
    exact_mod_cast (show 0 < 2 ^ k * b * Pi * v by positivity))]
  have h' : (2 ^ k + 1) * a * S * u < 2 * (2 ^ k * b * Pi * v) := by
    simpa only [mul_assoc] using h
  exact_mod_cast h'

end Erdos1052GammaNatGap

namespace Erdos1052GammaFastWindows
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd subProdsLe mem_subProdsLe)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def memL (v : ℕ) : List ℕ → Bool
  | [] => false
  | a :: t => Nat.beq a v || memL v t

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem memL_true (v : ℕ) : ∀ l : List ℕ, memL v l = true ↔ v ∈ l
  | [] => by simp [memL]
  | a :: t => by
      simp only [memL, Bool.or_eq_true, Nat.beq_eq, List.mem_cons, memL_true v t]
      exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def hasFactor (v : ℕ) : List ℕ → Bool
  | [] => false
  | f :: t => (Nat.blt 1 f && Nat.blt f v && Nat.beq (v % f) 0) || hasFactor v t

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem hasFactor_true (v : ℕ) : ∀ F : List ℕ,
    hasFactor v F = true ↔ ∃ f ∈ F, 1 < f ∧ f < v ∧ v % f = 0
  | [] => by simp [hasFactor]
  | a :: t => by
      simp only [hasFactor, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq,
        Nat.beq_eq, hasFactor_true v t, List.mem_cons]
      aesop

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem beq_false_iff (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro hf he
    have ht : Nat.beq a b = true := Nat.beq_eq.mpr he
    rw [ht] at hf
    cases hf
  · intro hn
    cases h : Nat.beq a b with
    | false => rfl
    | true => exact (hn (Nat.beq_eq.mp h)).elim

end Erdos1052GammaFastWindows

namespace Erdos1052GammaFastCore
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd subProds subProdsLe mem_subProds mem_subProdsLe
   mem_opens dvd_of_primes prod_mul_dvd pow_window)
open Erdos1052GammaFastWindows (memL memL_true hasFactor_true)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def factor (hint : ℕ → ℕ) (F : List ℕ) (v : ℕ) : Bool :=
  Erdos1052GammaFastWindows.hasFactor v (F.take 16) ||
    (let g := Nat.gcd v (hint v)
     (Nat.blt 1 g && Nat.blt g v) || Erdos1052GammaFastWindows.hasFactor v F)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem factor_sound {hint : ℕ → ℕ} {F : List ℕ} {v : ℕ}
    (h : factor hint F v = true) : ∃ f : ℕ, 1 < f ∧ f < v ∧ f ∣ v := by
  unfold factor at h
  rcases Bool.or_eq_true_iff.mp h with hsmall | hlarge
  · obtain ⟨f, _, hf1, hfv, hmod⟩ := (hasFactor_true v (F.take 16)).mp hsmall
    exact ⟨f, hf1, hfv, Nat.dvd_of_mod_eq_zero hmod⟩
  · dsimp only at hlarge
    rcases Bool.or_eq_true_iff.mp hlarge with hg | hfull
    · simp only [Bool.and_eq_true, Nat.blt_eq] at hg
      exact ⟨Nat.gcd v (hint v), hg.1, hg.2, Nat.gcd_dvd_left v (hint v)⟩
    · obtain ⟨f, _, hf1, hfv, hmod⟩ := (hasFactor_true v F).mp hfull
      exact ⟨f, hf1, hfv, Nat.dvd_of_mod_eq_zero hmod⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def candOk (hint : ℕ → ℕ) (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  Nat.ble N' v || memL v X || memL v Y || factor hint F v

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def winOk (hint : ℕ → ℕ) (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  let S := succProd X
  let O := opens X
  Nat.blt N' (2 * N) &&
    (subProdsLe N O).all (fun d => (List.range 5).all (fun j =>
      Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 || Nat.blt N (3 ^ j * d) ||
        candOk hint X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def upOk (X : List ℕ) : Bool := Nat.ble (2 * 243 * X.prod) (256 * succProd X)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hc : upOk X = true) : False :=
  Erdos1052Sole3FiveOddCertificate.up_kill C h
    (by simpa only [upOk, Erdos1052Sole3FiveOddCertificate.upOk, Nat.ble_eq,
      decide_eq_true_eq] using hc)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem extend (hint : ℕ → ℕ) {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y F : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hchk : winOk hint X Y F N N' = true) : St P X Y N' := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at hchk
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
  have hdle : d ≤ N := by
    have ht : 1 ≤ (3 : ℕ) ^ j := by
      have ht0 : 0 < (3 : ℕ) ^ j := by positivity
      omega
    have hmul := Nat.mul_le_mul_right d ht
    have hdu : d ≤ 3 ^ j * d := by simpa only [one_mul] using hmul
    exact hdu.trans hwN
  have hmemBound : d ∈ subProdsLe N (opens X) := mem_subProdsLe N _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1.pos) d hmem hdle
  have h1 := hall d hmemBound j (List.mem_range.mpr hjL)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · have h2 : 3 ^ 5 ∣ 3 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h1)
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  · exact absurd (Nat.blt_eq.mp h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, Nat.ble_eq, memL_true] at h1
    rcases h1 with ((h1 | h1) | h1) | h1
    · omega
    · exact hpX h1
    · exact hY p h1 hp
    · obtain ⟨f, hf1, hfp, hfd⟩ := factor_sound h1
      rcases (Nat.dvd_prime hpp).mp hfd with h | h <;> omega

end Erdos1052GammaFastCore

namespace Erdos1052GammaMergedBuckets
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def bucket (k : ℕ) : ℕ := (if Nat.blt k 128 then (if Nat.blt k 64 then (if Nat.blt k 32 then (if Nat.blt k 16 then (if Nat.blt k 8 then (if Nat.blt k 4 then (if Nat.blt k 2 then (if Nat.blt k 1 then 2088123145231 else 29748155345287720630024119146458927503096058274648138131) else (if Nat.blt k 3 then 1148672672963974483636712636999505273986030314517558739497834743001 else 527584632664920508328549635354926941151919790333521)) else (if Nat.blt k 6 then (if Nat.blt k 5 then 10335400254767349516773176213114027577309602800566347759434451 else 175999139573774931863984225775644173384209347544319386061951785287926569749994287256676734923) else (if Nat.blt k 7 then 47799908952989402598927995958680551994707 else 5184756673494143346183829649374363106755144124058988603))) else (if Nat.blt k 12 then (if Nat.blt k 10 then (if Nat.blt k 9 then 4127442838520189450866017881230556633449372582927328592188848411 else 32722850056099396814216633127489269187183469) else (if Nat.blt k 11 then 31471219703262084653363980016725537 else 13930489054671173933201236611424251935990225133939769040363971606397)) else (if Nat.blt k 14 then (if Nat.blt k 13 then 2108327913586388618425047992785741903227467648260314836906193377219311 else 331943395972485453263768191837251972169448100797375840567101925712101) else (if Nat.blt k 15 then 2039395631779959543073142303777634833063 else 5939161185523318783836757696045260309582094867)))) else (if Nat.blt k 24 then (if Nat.blt k 20 then (if Nat.blt k 18 then (if Nat.blt k 17 then 954935369132391322892682223077011894416027825687838571754818594114322994236980801724253003 else 8937242445018172795159972101803305244285785595669262181190121993558064328751725866738494674123) else (if Nat.blt k 19 then 5711830150021166274159619866611102786132820386246342998535305094893526558374042627 else 1924222844504334616761822185531267676182891)) else (if Nat.blt k 22 then (if Nat.blt k 21 then 1659339059393520464535814186070382425999248936931540108267 else 624168965979925964365703384778925938873653) else (if Nat.blt k 23 then 4184101683166110767112074717224360404478567444231014732419706004745825731 else 24144259551719129509602524645428203045153654116107314576553))) else (if Nat.blt k 28 then (if Nat.blt k 26 then (if Nat.blt k 25 then 1211636407748709229548663436763441877886953361635161743664039493386196510237119 else 3730762912237597183958256577457456826871341728085086607346755098809590349171284305067950768033) else (if Nat.blt k 27 then 6170407336654618514093241853316029635839457629779261972600088575295269451 else 676161190806112222410529910688504723493939019631656623187682122920249)) else (if Nat.blt k 30 then (if Nat.blt k 29 then 49717347845183928391032972793885318183754004014810537621 else 11574991744499189057070359249037418693854307) else (if Nat.blt k 31 then 4370583583921606688905573293379736615262542520037439851 else 449183675108049008347185156877086719961536277558532856223613))))) else (if Nat.blt k 48 then (if Nat.blt k 40 then (if Nat.blt k 36 then (if Nat.blt k 34 then (if Nat.blt k 33 then 174604566607740459220174347390764113907090689028037261661397927089 else 29685036375754980665170993290538891) else (if Nat.blt k 35 then 50100968892827287101850149807394942381313507875490084505323761 else 22379030869553822689341274483532586640305255761790431523974942867523918527)) else (if Nat.blt k 38 then (if Nat.blt k 37 then 11853002225752052449484106574226829801958603641124973 else 2174798457904936973327835306198953829863741238094256859939534316009) else (if Nat.blt k 39 then 701489323364549316992035163015476252804190411200829675141281933591806328700005605795409 else 7468834794173372605991626777177003106764109))) else (if Nat.blt k 44 then (if Nat.blt k 42 then (if Nat.blt k 41 then 408324804834986204486143266365535638065220565399305707 else 495655251762693172946252263213983842339393781965976098657955679969) else (if Nat.blt k 43 then 8761894446228040873501166746546577387259789107 else 20687975802787687732564919762303135644634721864248886596462633791219106556783715117)) else (if Nat.blt k 46 then (if Nat.blt k 45 then 1686385262921816372212321154788510094641401649536910569086879826297121 else 1931967168480069242704672530115581300867746891309263413343319236828141) else (if Nat.blt k 47 then 19859949407361591143990527504889776980600993347210573858271661922726640286239681861445437404595239 else 45045078712496668128265772516392135601640670534154054747)))) else (if Nat.blt k 56 then (if Nat.blt k 52 then (if Nat.blt k 50 then (if Nat.blt k 49 then 118136158007065742831931225187665092591693 else 149004310786843328149854281005845829745845762686135396917006231) else (if Nat.blt k 51 then 45325545142608631456432680845669278609493356511 else 3717568480813873736046627038184067062632133537678552921735079)) else (if Nat.blt k 54 then (if Nat.blt k 53 then 308529751592788739944658315048236083960194633409957957357739 else 9704543897851801938890824330778274936004495266742547) else (if Nat.blt k 55 then 23221026331338119265793897084499861932611377063320927532362525528273 else 14306870012778947703430918630732421696750862419))) else (if Nat.blt k 60 then (if Nat.blt k 58 then (if Nat.blt k 57 then 56121415964531058605453855056658211057531637 else 2463859512030661627593914726523050883770635925063236294215159948163633) else (if Nat.blt k 59 then 2106202898165521426242792574418058840461618286993314728720750750022575591 else 1151563036213444231099851197482912297008823511493277076444383)) else (if Nat.blt k 62 then (if Nat.blt k 61 then 126301015330334996645094006406040098562678493461429663573 else 35585705411001415679938328863037747002646244853862156986145375850692609) else (if Nat.blt k 63 then 150839271600331607558245039438278534977501881975452691 else 61196294154967561529552922157448319053548545130866533364277317137848836426649)))))) else (if Nat.blt k 96 then (if Nat.blt k 80 then (if Nat.blt k 72 then (if Nat.blt k 68 then (if Nat.blt k 66 then (if Nat.blt k 65 then 243165625092589134905911381308920067787 else 86040000082497881467761724464352402325872626691833744571) else (if Nat.blt k 67 then 529843578684847769405570876057957 else 2162414721232233011741638743386472306872797011406261962031)) else (if Nat.blt k 70 then (if Nat.blt k 69 then 52222924594512134071979922063860891591291445088829687 else 154716687832414098337270759182674545678890647802809) else (if Nat.blt k 71 then 37160512760701154174742896093486042917811 else 127057565710645181840395998431646045982692248512157))) else (if Nat.blt k 76 then (if Nat.blt k 74 then (if Nat.blt k 73 then 966306410807475095672956969795166201904702041061505273543098961523 else 10897761735576555254675165815605979853010760919225865247) else (if Nat.blt k 75 then 189010245767617778651080508782223996790382181790025364179731179 else 249294224992590417118463791652235256475978321)) else (if Nat.blt k 78 then (if Nat.blt k 77 then 3116772433423333488975778653657084911487669889776829234759041731 else 1574825039750044351813412890210066768855383261625653929) else (if Nat.blt k 79 then 1731797582662378660817749539107180404912089279005875705863109174970627 else 17617550422438001519228301834301807119529217815263955824519227)))) else (if Nat.blt k 88 then (if Nat.blt k 84 then (if Nat.blt k 82 then (if Nat.blt k 81 then 8033483851737621618094847746151819225037772846947301381 else 24100952925708125337097095290718474505158963300647) else (if Nat.blt k 83 then 2425497236800110905188596225297429705050418925939008234755647 else 17550439042478377067058878349818184071)) else (if Nat.blt k 86 then (if Nat.blt k 85 then 86640004349331906433894173184397445169831 else 23763417635141426351123017897342328273450246889305262641) else (if Nat.blt k 87 then 59905097471211972680712742820975195657768287037 else 4336403343802573008802978885840359138773914867))) else (if Nat.blt k 92 then (if Nat.blt k 90 then (if Nat.blt k 89 then 3796529288896711674151943036285624483969853395751683 else 71394995510468511151486195156248050243238112105257411101160827) else (if Nat.blt k 91 then 1062345705802027564778239922405650563544631 else 3275219920380131388842552268286355597)) else (if Nat.blt k 94 then (if Nat.blt k 93 then 159555267275837511376039314916021225612417824141329930513788113850676014267 else 275814702402418038725414629249955282693006778589645034908448177) else (if Nat.blt k 95 then 2810234301590793553913661033511555067611360248572834474836900295461439 else 41556863340298457360209123420864062398684344711967867907923007933196143030165139))))) else (if Nat.blt k 112 then (if Nat.blt k 104 then (if Nat.blt k 100 then (if Nat.blt k 98 then (if Nat.blt k 97 then 486083381865765624537496874786874854870088104848304081469969977 else 324135067766943502581079378706118089273971678049705648522045783853649) else (if Nat.blt k 99 then 4972987303091962798753121690056358670276721705645734936337 else 1320815451014651959450150214855571390739071362961087055054502157043)) else (if Nat.blt k 102 then (if Nat.blt k 101 then 5244575742513442935354193762464302952494417407469 else 144170250172627494907147072392696830584815902009550983715520156293917) else (if Nat.blt k 103 then 12414724884258475221359950409337741349495174558022322846234509 else 1875121138389108329058537698965741187380745864555808595638970818135836937220643))) else (if Nat.blt k 108 then (if Nat.blt k 106 then (if Nat.blt k 105 then 239575300948627728300412637326211418433421 else 10834631140298739460427843334500682416234357820395711513062910808205018100495979881) else (if Nat.blt k 107 then 55754471429947838454114028752207320326890454351873912899687716663804950187461 else 3773642066511645231493199415504439030501491117815508577459784478530038723)) else (if Nat.blt k 110 then (if Nat.blt k 109 then 128146142429210972663043899722580660607808465353798289995506883346583 else 1315915226271361472928466807243242081854249860531911041995976292258925542964231) else (if Nat.blt k 111 then 3556649638530459759237848398836296416895064895296436877760599 else 3404841992616598976784669102447833415315546087753208010017053097)))) else (if Nat.blt k 120 then (if Nat.blt k 116 then (if Nat.blt k 114 then (if Nat.blt k 113 then 796892514840359755371254381986225609202325313660280347 else 9896009642494836551614122019875251682260775931979450224356504661) else (if Nat.blt k 115 then 18628880566402375585954580814182708723496024389 else 2938002855611995340040380333546312065500678601575715139)) else (if Nat.blt k 118 then (if Nat.blt k 117 then 3963051460061420612714449883056378247597 else 94205948938719403267960385471590120555681084647199525654841334395747101466069895443) else (if Nat.blt k 119 then 5921780335126677651590977754341 else 9569137044772603871764423650574433079913902553))) else (if Nat.blt k 124 then (if Nat.blt k 122 then (if Nat.blt k 121 then 124496035674389947390707216750062062957153283582178949 else 1863077538149033564515244224226523573641710677749234216863493) else (if Nat.blt k 123 then 58697396102264477143281735548563553336762859095426554483811 else 34544342311628595311185600759555273394973309602819)) else (if Nat.blt k 126 then (if Nat.blt k 125 then 37887221864126597910698295788446892252755886248831 else 2236160223619180332984701094171642482581796750904052122136231) else (if Nat.blt k 127 then 107106031103714444266092637580046513202616907624450826493903 else 169640678195765880238761539580111861059374041727044011294579136837240427246585279))))))) else (if Nat.blt k 192 then (if Nat.blt k 160 then (if Nat.blt k 144 then (if Nat.blt k 136 then (if Nat.blt k 132 then (if Nat.blt k 130 then (if Nat.blt k 129 then 896899307751468669697523729662490879086382167628881312936979939995193 else 15805443141783336631166369033843848138937265171956169224091974791875942714413) else (if Nat.blt k 131 then 202043187477702133526082222224484002812145066165917997 else 3473511880190317043166606955654657939712878745725728140791)) else (if Nat.blt k 134 then (if Nat.blt k 133 then 88296928763691427201217649557968870941205229067572217726381299377457 else 1869285966458644786677171982923977609453) else (if Nat.blt k 135 then 11298027108648294375243584747738565265524565117 else 8776929194476817348798938545060403))) else (if Nat.blt k 140 then (if Nat.blt k 138 then (if Nat.blt k 137 then 1878274449322215689097070621 else 64639335880456437228416080792372416386310547361) else (if Nat.blt k 139 then 27336124402813014576106610872896683154512049070072758556797908247957160980388477 else 7686222065366582618767507832970095783579982955234446479901999205690718411)) else (if Nat.blt k 142 then (if Nat.blt k 141 then 1630677616281565669289489532406933631712151381939 else 25238464137322212949296529753629030727973500257359786443107428574692193055404838693) else (if Nat.blt k 143 then 244485821573962668018717958666613857137310526511494831319484775318202593233735437799 else 23496473034038776454156816323561513123840943)))) else (if Nat.blt k 152 then (if Nat.blt k 148 then (if Nat.blt k 146 then (if Nat.blt k 145 then 32501157849459492276292589822338760914153649126723 else 4598055937479407405004588529569484274859894791332528004914135111) else (if Nat.blt k 147 then 3149504949762917527169589758759468089234191974375858166083 else 15927868601853793248513434369080569935913837997111)) else (if Nat.blt k 150 then (if Nat.blt k 149 then 165769726484398426217255012560120658712574825659952513607423440584383399253583753 else 253089050653891011498476837171880994241) else (if Nat.blt k 151 then 1197640093749311241278689767655722939651880727375648383964100859 else 126442339844879283324840253934466566269043620826356452389235641438680920721))) else (if Nat.blt k 156 then (if Nat.blt k 154 then (if Nat.blt k 153 then 29561794821779551584983879835414064406578512398467 else 5121969556449430305366888943650576484851937180681661) else (if Nat.blt k 155 then 2442393296177073042955679852734559121134385011286293806741 else 54847918980610906472906227060538082284480454622155565907)) else (if Nat.blt k 158 then (if Nat.blt k 157 then 212534078848222047540848772727945813040973573547965261273984104992155583604453441 else 2580532870132700273728279117121781953971431056040053574643887851) else (if Nat.blt k 159 then 3314851819853337304237537710633348929433206204449888609 else 87267372822672208861701892233322141207761655672739739641))))) else (if Nat.blt k 176 then (if Nat.blt k 168 then (if Nat.blt k 164 then (if Nat.blt k 162 then (if Nat.blt k 161 then 45186620277734946123909636842306033712757258687 else 1319008474250362888749538057515762867402155625707) else (if Nat.blt k 163 then 7358340688172556345267077501664340642620798223878885780294172698209 else 1301939631936388101581505878970019731022302090253154474208073849282825852067)) else (if Nat.blt k 166 then (if Nat.blt k 165 then 32874572053953102084822128640720262793475558895555837 else 71428256141282592620643203701652268921289713922090365529) else (if Nat.blt k 167 then 499495580149618026209712008361423670424424012066700275201165682655426559877 else 1897536403970378849921127496417693826569051070237947087))) else (if Nat.blt k 172 then (if Nat.blt k 170 then (if Nat.blt k 169 then 2032415756205816693168366670089722991468574505408604161 else 1362429101166541797600788620609765698921311) else (if Nat.blt k 171 then 5249500367960327654106597844970089854812114335116799 else 2907041917360577117788161111448632358110790868861)) else (if Nat.blt k 174 then (if Nat.blt k 173 then 23405080677908166397399097055662357 else 1183693099740856921281217162194025204365209849) else (if Nat.blt k 175 then 64372623856668288007418924589421217132235373630864042258720264874808127 else 27589946991377789609155297331)))) else (if Nat.blt k 184 then (if Nat.blt k 180 then (if Nat.blt k 178 then (if Nat.blt k 177 then 1403017748338627920573301562883092980779600351229 else 426023215233068148538240096741410088945940083204768612673223744519619346593) else (if Nat.blt k 179 then 2058945997924680110283379718891665119214155637 else 9956169619790664766321852198230808703541919)) else (if Nat.blt k 182 then (if Nat.blt k 181 then 168207233282606679440606299735351506831860800429 else 2280809270754520369021693414394767872180831696539) else (if Nat.blt k 183 then 133549782630340783354315588502190986267325633061 else 1833751969616559273059044600069628807951711352775124330792376795353))) else (if Nat.blt k 188 then (if Nat.blt k 186 then (if Nat.blt k 185 then 50711692539852185448492917 else 3172449458078401045280733721648180588919597352995966249283097397681) else (if Nat.blt k 187 then 8234799280161711247378292963777420804116673884706647 else 187784579355924641142762012287583345278621)) else (if Nat.blt k 190 then (if Nat.blt k 189 then 7423559115912367598802228440474467307390270543013188591827 else 348136295617135400145023618004737356990859) else (if Nat.blt k 191 then 1658194881472448362317561100068677883341552686621 else 137517483990173407067960785802991678721028606642687635531203278858092382761)))))) else (if Nat.blt k 224 then (if Nat.blt k 208 then (if Nat.blt k 200 then (if Nat.blt k 196 then (if Nat.blt k 194 then (if Nat.blt k 193 then 425768445168819047369480617922799806594134488322388752915569138218982599 else 711646173053316976595889280175872563809934142210242052052111789) else (if Nat.blt k 195 then 633608632263781713786498561404552558255963325779012565884388103528687951252853431511830551202029427 else 1774514317440687099317106101032434504204028985087)) else (if Nat.blt k 198 then (if Nat.blt k 197 then 40497011680763380896824945495329 else 372601069336287426157848439547955917) else (if Nat.blt k 199 then 168521188178338753161045535258822591427149304712028420586228226915874934420813 else 9552562753978021843052787556137140212284386285600873008301503))) else (if Nat.blt k 204 then (if Nat.blt k 202 then (if Nat.blt k 201 then 4257822420334983213221810843 else 4975568691829605377947302188370337912175854815887653) else (if Nat.blt k 203 then 8997594665493927056553407131626421070344963806784953340624411 else 2978460249167380706694750387525211687526406687633425309)) else (if Nat.blt k 206 then (if Nat.blt k 205 then 564214784489702735459158389268704815422478503877899453219316870549411876413967 else 44745720814443339438263310713051199547027549) else (if Nat.blt k 207 then 3503653932595566527470324039250450207917866835128462479 else 114967897681441720920695549383094657)))) else (if Nat.blt k 216 then (if Nat.blt k 212 then (if Nat.blt k 210 then (if Nat.blt k 209 then 93011153113397287372074825658866083620622970134969803573 else 28479461302647154431043479909008484827389296952531951610859592779394429088143353828247) else (if Nat.blt k 211 then 1047021263383036762035579425065885566554025001274971214320298311888664546584819223 else 1281865864444089206536154780557339873296264680276753)) else (if Nat.blt k 214 then (if Nat.blt k 213 then 75784010135278369217089645172830265153 else 505588499909517571959386627841066318009720519741073828404221358859556478465470138081) else (if Nat.blt k 215 then 1763544032675334953390243307475797774421701250003645974000182745039234979018253821153 else 2914751747905064257691370729151470969413260594151567))) else (if Nat.blt k 220 then (if Nat.blt k 218 then (if Nat.blt k 217 then 21269476301613124147680379301072235247247998802402150759983879 else 30629680485627365511260910597908713) else (if Nat.blt k 219 then 105728843362761053873595400525680898806384721852711 else 3008198117452106065539212033511680968676770651919653640606269475118430687)) else (if Nat.blt k 222 then (if Nat.blt k 221 then 4440734295771514754069568987168386808265051531276627786622679821485788607896493 else 112745374821379624175880015338032756417873) else (if Nat.blt k 223 then 83763649633748835839271025062519961 else 4478655886020801770757700031903030939875293128814569))))) else (if Nat.blt k 240 then (if Nat.blt k 232 then (if Nat.blt k 228 then (if Nat.blt k 226 then (if Nat.blt k 225 then 167979542055368619551332895195696949197243676812749047128157124412746730675453 else 294098307439352086866095226167340862034418575321517106883720041) else (if Nat.blt k 227 then 37519453214821931 else 19690631948500610711267810337314023638924585272167)) else (if Nat.blt k 230 then (if Nat.blt k 229 then 62447537612028199176807929780077511394646401393388783 else 86254307661009741157123458230312734397622444899573779) else (if Nat.blt k 231 then 23538152275173143587401275760913491252642418015609 else 749378998422669758327893641157756714719097310312472617))) else (if Nat.blt k 236 then (if Nat.blt k 234 then (if Nat.blt k 233 then 946497432063656130170172502660941807963764881982063 else 30752971853339094388014372518773266650851668889) else (if Nat.blt k 235 then 90961701255796426283412047459832309924388173716410042642081030728881 else 143790381365337805047653065348777551658249870388105122460702547856272408817)) else (if Nat.blt k 238 then (if Nat.blt k 237 then 306000299092481512522469602165104686006663675783951 else 24993430777984476902010832871153893555144993460709926502038577631936700204733747587117) else (if Nat.blt k 239 then 1196990365864974880065929407572239103256546635388153946193947 else 13875472585972912183266937789480935665047)))) else (if Nat.blt k 248 then (if Nat.blt k 244 then (if Nat.blt k 242 then (if Nat.blt k 241 then 477443028429463633084592484925148467971710885343056703274462079 else 85197841347931333597405504827060763376451387117537403380867263081) else (if Nat.blt k 243 then 190820672914286266713871602469176550819768947180553354765211 else 135800720396621815082771434468812434843625652965132377039)) else (if Nat.blt k 246 then (if Nat.blt k 245 then 25670862357618951043820187804871754818210159792934106911758163533 else 1397908787217194220089574714986758629873798259) else (if Nat.blt k 247 then 1073927549216775129563050781857448140097153349468840736356482487577 else 117060056637652031098579530189420710431060688749))) else (if Nat.blt k 252 then (if Nat.blt k 250 then (if Nat.blt k 249 then 830200287677947671121352135810368300589177960882838953833 else 131873213428956118231812780461235279813896579) else (if Nat.blt k 251 then 2973872604354425033344584259011299 else 75340948804076384646276648740299973394314161162908132337477679)) else (if Nat.blt k 254 then (if Nat.blt k 253 then 4234744024760923252195828494200024174015250845701934203935697120331 else 3739429483313646816328583271183712616047940431692496454532814346619436679) else (if Nat.blt k 255 then 855176832623503968718593114511108575563942530680640777182365560595913453633628196894231231 else (if Nat.blt k 256 then 60524728710893133588993353928364745994230801896916070328448485997 else 676274040594847)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def witness (q : ℕ) : ℕ := bucket (q % 257)
end Erdos1052GammaMergedBuckets

namespace Erdos1052GammaHashWindows
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd subProdsLe mem_subProdsLe)
open Erdos1052GammaFastWindows (memL memL_true beq_false_iff)
open Erdos1052GammaMergedBuckets (witness)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def rejected (X Y F : List ℕ) (N L q : ℕ) : Bool :=
  Nat.blt q N || Nat.ble L q || memL q X || memL q Y ||
    Erdos1052GammaFastCore.factor witness F q

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem rejected_implies {X Y F : List ℕ} {N L q : ℕ}
    (h : rejected X Y F N L q = true) :
    Erdos1052FullSourceWindow.rejected X Y (List.range L) N L q = true := by
  simp only [rejected, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, memL_true] at h
  rcases h with (((hN | hL) | hX) | hY) | hf
  · simp [Erdos1052FullSourceWindow.rejected, hN]
  · simp [Erdos1052FullSourceWindow.rejected, hL]
  · simp [Erdos1052FullSourceWindow.rejected, hX]
  · simp [Erdos1052FullSourceWindow.rejected, hY]
  · by_cases hqL : L ≤ q
    · simp [Erdos1052FullSourceWindow.rejected, hqL]
    · obtain ⟨d, hd1, hdq, hd⟩ := Erdos1052GammaFastCore.factor_sound hf
      have hdL : d < L := hdq.trans (lt_of_not_ge hqL)
      have hfactor : (List.range L).any
          (fun f => decide (1 < f) && decide (f < q) && q % f == 0) = true :=
        List.any_eq_true.mpr ⟨d, List.mem_range.mpr hdL, by
          simp [hd1, hdq, Nat.mod_eq_zero_of_dvd hd]⟩
      simp only [Erdos1052FullSourceWindow.rejected, hfactor, Bool.or_true]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def sharedWindow (X Y F : List ℕ) (N L : ℕ) (f : ℕ → ℕ) : Bool :=
  let O := opens X
  let S := succProd X
  (subProdsLe L O).all (fun d => Nat.beq d 1 ||
    (List.range 5).all (fun j => Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 ||
      (List.range (Nat.log2 L + 1)).all (fun i => Nat.beq i 0 ||
        (O.all (fun c => !(Nat.beq ((2 ^ i * (3 ^ j * d)) % c) 0) ||
          Nat.ble (f c) (2 ^ i * (3 ^ j * d) - 1))) ||
        rejected X Y F N L (2 ^ i * (3 ^ j * d) - 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem shared_old_of_fast {X Y F : List ℕ} {N L : ℕ} {f : ℕ → ℕ}
    (h : sharedWindow X Y F N L f = true) :
    Erdos1052FullSourceWindow.sharedSourceWindowOk X Y (List.range L) N L f = true := by
  simp only [sharedWindow, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq,
    Nat.ble_eq, Bool.not_eq_true', beq_false_iff] at h
  simp only [Erdos1052FullSourceWindow.sharedSourceWindowOk, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.dvd_iff_mod_eq_zero]
  intro d hd
  rcases h d hd with he | hj
  · exact Or.inl he
  · right
    intro j hje
    rcases hj j hje with he | hi
    · exact Or.inl he
    · right
      intro i hie
      rcases hi i hie with hg | hr
      · exact Or.inl hg
      · exact Or.inr (rejected_implies hr)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def threeWindow (X Y F : List ℕ) (N L : ℕ) : Bool :=
  let S := succProd X
  (List.range 5).all (fun j => (List.range (Nat.log2 L + 1)).all (fun i =>
    Nat.beq i 0 || Nat.beq j 0 || Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 ||
      rejected X Y F N L (2 ^ i * 3 ^ j - 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem three_old_of_fast {X Y F : List ℕ} {N L : ℕ}
    (h : threeWindow X Y F N L = true) :
    Erdos1052FullSourceWindow.threeWindowOk X Y (List.range L) N L = true := by
  simp only [threeWindow, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  simp only [Erdos1052FullSourceWindow.threeWindowOk, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  intro j hj i hi
  rcases h j hj i hi with hg | hr
  · exact Or.inl hg
  · exact Or.inr (rejected_implies hr)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def capacityWindow (X Y F hs : List ℕ) (N L : ℕ) : Bool :=
  let S := succProd X
  (subProdsLe L (opens X)).all (fun d => (List.range 5).all (fun j =>
    (List.range (Nat.log2 L + 1)).all (fun i =>
      Nat.beq i 0 || Nat.beq d 1 || Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 ||
        memL (2 ^ i * (3 ^ j * d) - 1) hs ||
        rejected X Y F N L (2 ^ i * (3 ^ j * d) - 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem capacity_old_of_fast (X Y F hs : List ℕ) (N L : ℕ)
    (hpos : ∀ c ∈ opens X, 1 ≤ c) (h : capacityWindow X Y F hs N L = true) :
    Erdos1052FullSourceWindow.capacityWindowOk X Y (List.range L) hs N L = true := by
  simp only [capacityWindow, List.all_eq_true] at h
  simp only [Erdos1052FullSourceWindow.capacityWindowOk, List.all_eq_true]
  intro d hd j hj i hi
  by_cases hdL : d ≤ L
  · have hh := h d (mem_subProdsLe L (opens X) hpos d hd hdL) j hj i hi
    simp only [Bool.or_eq_true, Nat.beq_eq, memL_true] at hh
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    rcases hh with hg | hr
    · exact Or.inl hg
    · exact Or.inr (rejected_implies hr)
  · by_cases hi0 : i = 0
    · simp [hi0]
    · have hi1 : 1 ≤ i := by omega
      have hpow : 2 ≤ 2 ^ i := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by norm_num : 0 < 2) hi1
      have hthree : 1 ≤ 3 ^ j := by
        have : 0 < (3 : ℕ) ^ j := by positivity
        omega
      have hmul : 2 * d ≤ 2 ^ i * (3 ^ j * d) := by
        have hh := Nat.mul_le_mul_right d (Nat.mul_le_mul hpow hthree)
        simpa only [mul_one, mul_assoc] using hh
      have hLq : L ≤ 2 ^ i * (3 ^ j * d) - 1 := by omega
      have hr : Erdos1052FullSourceWindow.rejected X Y (List.range L) N L
          (2 ^ i * (3 ^ j * d) - 1) = true := by
        simp [Erdos1052FullSourceWindow.rejected, hLq]
      simp only [hr, Bool.or_true]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem shared_source_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p c : ℕ} (f : ℕ → ℕ) (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hc : c ∈ opens X) (hc3 : c ≠ 3)
    (hd : c ∣ p + 1) (hr : f c < 2 * c * N) (hu : f c ≤ L)
    (hcheck : sharedWindow X Y F N L f = true) : f c ≤ p :=
  Erdos1052FullSourceWindow.shared_source_bound C f h hp hpX hc hc3 hd hr hu
    (shared_old_of_fast hcheck)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem three_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hp3 : 3 ∣ p + 1)
    (hpure : ∀ c, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3)
    (hcheck : threeWindow X Y F N L = true) : L ≤ p :=
  Erdos1052FullSourceWindow.three_bound C h hp hpX hp3 hpure
    (three_old_of_fast hcheck)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem capacity_cover {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F hs : List ℕ} {N L p c : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hc : c ∈ opens X) (hc3 : c ≠ 3)
    (hd : c ∣ p + 1) (hr : L < 2 * c * N) (hpL : p < L)
    (hcheck : capacityWindow X Y F hs N L = true) : p ∈ hs :=
  Erdos1052FullSourceWindow.capacity_cover C h hp hpX hc hc3 hd hr hpL
    (capacity_old_of_fast X Y F hs N L
      (fun c hc => (C.hP c (h.1 c (List.mem_filter.mp hc).1)).1.pos) hcheck)

end Erdos1052GammaHashWindows

namespace Erdos1052GammaHashTail
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd ledgerLeft)
open Erdos1052GammaFiniteSourceTail (β mersenneTail individual_tail capacity_tail)
open Erdos1052ChargedRootTail (gamma)
open Erdos1052GammaNatGap
open Erdos1052SupportedMersenneProduct (survivors cutoff survivor_ge)
open Erdos1052GammaHashWindows
open Erdos1052GammaGuided4096 (sourceFloor sourceLimit chargedFloor)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def mersenneNum (X Y : List ℕ) (N : ℕ) : ℕ :=
  (∏ q ∈ survivors X Y N, (q + 1)) * (cutoff + 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def mersenneDen (X Y : List ℕ) (N : ℕ) : ℕ :=
  (∏ q ∈ survivors X Y N, (q - 1)) * (cutoff - 3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mersenne_den_pos (X Y : List ℕ) (N : ℕ) : 0 < mersenneDen X Y N := by
  apply Nat.mul_pos
  · apply Finset.prod_pos
    intro q hq
    have := survivor_ge hq
    omega
  · norm_num [cutoff]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mersenne_ratio (X Y : List ℕ) (N : ℕ) :
    mersenneTail X Y N = (mersenneNum X Y N : ℚ) / (mersenneDen X Y N : ℚ) := by
  have hcut : 3 ≤ cutoff := by norm_num [cutoff]
  rw [mersenneTail, beta_prod (survivors X Y N) (fun q => q)
    (fun q hq => by have := survivor_ge hq; omega)]
  simp only [mersenneNum, mersenneDen, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub hcut, Nat.cast_ofNat]
  rw [div_mul_div_comm]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def tailNum (X Y : List ℕ) (N J u : ℕ) : ℕ :=
  u * (2 * (J + 1)) ^ ledgerLeft X * mersenneNum X Y N
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def tailDen (X Y : List ℕ) (N J v : ℕ) : ℕ :=
  v * (2 * J - 1) ^ ledgerLeft X * mersenneDen X Y N

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem tail_ratio (X Y : List ℕ) (N J u v : ℕ) (hJ : 2 ≤ J) :
    ((u : ℚ) / v) * gamma J ^ ledgerLeft X * mersenneTail X Y N =
      (tailNum X Y N J u : ℚ) / (tailDen X Y N J v : ℚ) := by
  rw [gamma_cast hJ, mersenne_ratio, div_pow, div_mul_div_comm, div_mul_div_comm]
  simp only [tailNum, tailDen, Nat.cast_mul, Nat.cast_pow]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def gapOk (X Y : List ℕ) (N J u v : ℕ) : Bool :=
  Nat.blt ((2 ^ 128 + 1) * 256 * succProd X * tailNum X Y N J u)
    (2 * 2 ^ 128 * 243 * X.prod * tailDen X Y N J v)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem gap_of_check {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N J u v : ℕ} (h : St P X Y N)
    (hJ : 2 ≤ J) (hv : 0 < v) (hg : gapOk X Y N J u v = true) :
    (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ)) *
      (((u : ℚ) / v) * gamma J ^ ledgerLeft X * mersenneTail X Y N) < 2 := by
  have hPi : 0 < X.prod := List.prod_pos (fun x hx => (C.hP x (h.1 x hx)).1.pos)
  have hJpos : 0 < 2 * J - 1 := by omega
  have hden : 0 < tailDen X Y N J v := by
    unfold tailDen
    exact Nat.mul_pos (Nat.mul_pos hv (pow_pos hJpos _)) (mersenne_den_pos X Y N)
  have hh := gap_of_nat (k := 128) (a := 256) (b := 243)
    (by norm_num) hPi hden (Nat.blt_eq.mp hg)
  rw [← tail_ratio X Y N J u v hJ] at hh
  exact hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def individualNum (X : List ℕ) (f : ℕ → ℕ) : ℕ :=
  ∏ c ∈ (opens X).toFinset, (f c + 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def individualDen (X : List ℕ) (f : ℕ → ℕ) : ℕ :=
  ∏ c ∈ (opens X).toFinset, (f c - 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def individualOk (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (jcode : ℕ) : Bool :=
  let f := sourceFloor X N codes
  let L := sourceLimit X N codes
  let J := chargedFloor N jcode
  Nat.ble 5 N && Nat.ble 2 J &&
    (opens X).all (fun c => Nat.ble 2 (f c) && Nat.blt (f c) (2 * c * N) && Nat.ble (f c) L) &&
    sharedWindow X Y F N L f && threeWindow X Y F N J &&
    gapOk X Y N J (individualNum X f) (individualDen X f)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem individualOk_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F codes : List ℕ} {N jcode : ℕ} (h : St P X Y N)
    (hcheck : individualOk X Y F N codes jcode = true) : False := by
  let f := sourceFloor X N codes
  let L := sourceLimit X N codes
  let J := chargedFloor N jcode
  simp only [individualOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨hN, hJ⟩, hrooms⟩, hshared⟩, hthree⟩, hg⟩ := hcheck
  have hf : ∀ c ∈ (opens X).toFinset, 2 ≤ f c :=
    fun c hc => (hrooms c (List.mem_toFinset.mp hc)).1.1
  have hden : 0 < individualDen X f := positive_beta_den _ _ hf
  have hgap := gap_of_check C h hJ hden hg
  have hr : (∏ c ∈ (opens X).toFinset, β (f c)) =
      (individualNum X f : ℚ) / (individualDen X f : ℚ) := beta_prod _ _ hf
  rw [← hr] at hgap
  refine Erdos1052GammaCheckedTail.ratio_contradiction C h ?_ hgap
  refine individual_tail C f h hN hJ (fun c hc => (hrooms c hc).1.1) ?_ ?_
  · intro q hq hqX c hc hc3 hd
    exact shared_source_bound C f h hq hqX hc hc3 hd
      (hrooms c hc).1.2 (hrooms c hc).2 hshared
  · intro q hq hqX hq3 hpure
    exact three_bound C h hq hqX hq3 hpure hthree

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def capacityNum (X hs : List ℕ) (L : ℕ) : ℕ :=
  ((hs.take (opens X).length).map (fun q => q + 1)).prod *
    (L + 1) ^ ((opens X).length - hs.length)
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def capacityDen (X hs : List ℕ) (L : ℕ) : ℕ :=
  ((hs.take (opens X).length).map (fun q => q - 1)).prod *
    (L - 1) ^ ((opens X).length - hs.length)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem capacity_ratio (X hs : List ℕ) (L : ℕ) (hL : 2 ≤ L)
    (hpos : ∀ q ∈ hs, 2 ≤ q) :
    ((hs.take (opens X).length).map β).prod * β L ^ ((opens X).length - hs.length) =
      (capacityNum X hs L : ℚ) / (capacityDen X hs L : ℚ) := by
  rw [beta_list _ (fun q hq => hpos q (List.mem_of_mem_take hq)),
    beta_cast hL, div_pow, div_mul_div_comm]
  simp only [capacityNum, capacityDen, Nat.cast_mul, Nat.cast_pow]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def capacityOk (X Y F : List ℕ) (N : ℕ) (offsets : List ℕ) (ldelta jcode : ℕ) : Bool :=
  let hs := offsets.map (N + ·)
  let L := N + ldelta
  let J := chargedFloor N jcode
  Nat.ble 5 N && Nat.ble 2 J && Nat.ble 2 L &&
    decide (hs.Pairwise (· < ·)) && hs.all (fun q => Nat.ble 2 q && Nat.blt q L) &&
    (opens X).all (fun c => Nat.blt L (2 * c * N)) &&
    capacityWindow X Y F hs N L && threeWindow X Y F N J &&
    gapOk X Y N J (capacityNum X hs L) (capacityDen X hs L)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem capacityOk_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F offsets : List ℕ} {N ldelta jcode : ℕ} (h : St P X Y N)
    (hcheck : capacityOk X Y F N offsets ldelta jcode = true) : False := by
  let hs := offsets.map (N + ·)
  let L := N + ldelta
  let J := chargedFloor N jcode
  simp only [capacityOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq,
    decide_eq_true_eq, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hN, hJ⟩, hL⟩, hpw⟩, hpos⟩, hroom⟩, hcap⟩, hthree⟩, hg⟩ := hcheck
  have hpos' : ∀ q ∈ hs, 2 ≤ q := fun q hq => (hpos q hq).1
  have hden : 0 < capacityDen X hs L := by
    apply Nat.mul_pos
    · apply List.prod_pos
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      have := hpos' p (List.mem_of_mem_take hp)
      omega
    · exact pow_pos (by omega : 0 < L - 1) _
  have hgap := gap_of_check C h hJ hden hg
  rw [← capacity_ratio X hs L hL hpos'] at hgap
  refine Erdos1052GammaCheckedTail.ratio_contradiction C h ?_ hgap
  refine capacity_tail C h hN hJ hL hpw hpos ?_ ?_
  · intro q hq hqX _ hqL hsource
    obtain ⟨c, hc, hc3, hd⟩ := hsource
    exact capacity_cover C h hq hqX hc hc3 hd (hroom c hc) hqL hcap
  · intro q hq hqX hq3 hpure
    exact three_bound C h hq hqX hq3 hpure hthree

end Erdos1052GammaHashTail

namespace Erdos1052GammaHashEncoded4096
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd ledgerLeft lowOk low_kill incl excl)
open Erdos1052GammaHashTail (individualOk_false capacityOk_false)
open Erdos1052GammaFastCore (upOk up_kill)
open Erdos1052GammaMergedBuckets (witness)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  Erdos1052GammaFastCore.winOk witness X Y F N N'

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
  Erdos1052GammaHashTail.individualOk X Y F N
    (codes.map (floorOffset X N)) (floorOffset X N jcode)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def capacityOk (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (jcode : ℕ) : Bool :=
  let hs := codes.map (candidate X)
  Erdos1052GammaHashTail.capacityOk X Y F N (hs.map (fun q => q - N))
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
    exact sound C F holes hholes child X Y (candidate X code) h.2 (Erdos1052GammaFastCore.extend witness C hs h.1)
  | d child, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true] at h
    exact sound C F holes hholes child X Y (2 * N - 1) h.2 (Erdos1052GammaFastCore.extend witness C hs h.1)
  | b t1 t2, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hy : N ∈ P
    · exact sound C F holes hholes t1 (N :: X) Y N h.1.2 (incl hs hy h.1.1)
    · exact sound C F holes hholes t2 X (N :: Y) N h.2 (excl hs hy)
  | t _ _, _, _, _, h, hs => individualOk_false C hs (by simpa only [check, individualOk] using h)
  | c _ _, _, _, _, h, hs => capacityOk_false C hs (by simpa only [check, capacityOk] using h)

end Erdos1052GammaHashEncoded4096

namespace Erdos1052GammaHashEncoded4096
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

end Erdos1052GammaHashEncoded4096



/- BEGIN GammaIntervalWindowsV26Unchecked.lean -/
/- Each row enumerates only exponents capable of placing its candidate in
[N,L). Trivial exclusions precede expensive source-floor probes. These guards
imply the already checked merged-hash windows; no numerical hint is trusted. -/
namespace Erdos1052GammaIntervalWindows
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd subProdsLe)
open Erdos1052GammaFastWindows (memL memL_true beq_false_iff)
open Erdos1052GammaMergedBuckets (witness)

def rowAll (N L w : ℕ) (g : ℕ → Bool) : Bool :=
  let lo := Nat.log2 (N / w) + 1
  let hi := Nat.log2 (L / w) + 1
  (List.range (hi - lo)).all (fun k => g (2 ^ (k + lo) * w - 1))

theorem exponent_bounds {N L w i : ℕ} (hN : 0 < N) (hi : 0 < i)
    (hlo : N ≤ 2 ^ i * w - 1) (hhi : 2 ^ i * w - 1 < L) :
    Nat.log2 (N / w) + 1 ≤ i ∧ i < Nat.log2 (L / w) + 1 := by
  have hw : 0 < w := by
    by_contra hh
    have : w = 0 := by omega
    simp only [this, mul_zero, Nat.zero_sub] at hlo
    omega
  have hpow : 0 < (2 : ℕ) ^ i := by positivity
  have hdivlo : N / w < 2 ^ i :=
    (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
  have hdivhi : 2 ^ i ≤ L / w :=
    (Nat.le_div_iff_mul_le hw).mpr (by omega)
  have hquot : L / w ≠ 0 := by omega
  have hibound := (Nat.le_log2 hquot).mpr hdivhi
  refine ⟨?_, by omega⟩
  by_cases hz : N / w = 0
  · simp only [hz, Nat.log2_zero]
    omega
  · have hlog := Nat.log2_self_le hz
    by_contra hh
    have hle : i ≤ Nat.log2 (N / w) := by omega
    have hp := Nat.pow_le_pow_right (by norm_num : 0 < 2) hle
    omega

theorem rowAll_true {N L w i : ℕ} {g : ℕ → Bool}
    (hN : 0 < N) (hi : 0 < i)
    (hlo : N ≤ 2 ^ i * w - 1) (hhi : 2 ^ i * w - 1 < L)
    (h : rowAll N L w g = true) : g (2 ^ i * w - 1) = true := by
  obtain ⟨hil, hih⟩ := exponent_bounds hN hi hlo hhi
  have hk : i - (Nat.log2 (N / w) + 1) <
      (Nat.log2 (L / w) + 1) - (Nat.log2 (N / w) + 1) := by omega
  have hh := List.all_eq_true.mp h _ (List.mem_range.mpr hk)
  simpa only [Nat.sub_add_cancel hil] using hh

def skips (X Y : List ℕ) (N L q : ℕ) : Bool :=
  Nat.blt q N || Nat.ble L q || memL q X || memL q Y

theorem skips_hash {X Y F : List ℕ} {N L q : ℕ}
    (h : skips X Y N L q = true) :
    Erdos1052GammaHashWindows.rejected X Y F N L q = true := by
  change (skips X Y N L q || Erdos1052GammaFastCore.factor witness F q) = true
  simp only [h, Bool.true_or]

theorem factor_hash {X Y F : List ℕ} {N L q : ℕ}
    (h : Erdos1052GammaFastCore.factor witness F q = true) :
    Erdos1052GammaHashWindows.rejected X Y F N L q = true := by
  simp only [Erdos1052GammaHashWindows.rejected, h, Bool.or_true]

theorem below_hash {X Y F : List ℕ} {N L q : ℕ} (h : q < N) :
    Erdos1052GammaHashWindows.rejected X Y F N L q = true := by
  apply skips_hash
  simp only [skips, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq]
  exact Or.inl (Or.inl (Or.inl h))

theorem above_hash {X Y F : List ℕ} {N L q : ℕ} (h : L ≤ q) :
    Erdos1052GammaHashWindows.rejected X Y F N L q = true := by
  apply skips_hash
  simp only [skips, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq]
  exact Or.inl (Or.inl (Or.inr h))

def sharedWindow (X Y F : List ℕ) (N L : ℕ) (f : ℕ → ℕ) : Bool :=
  let O := opens X
  let S := succProd X
  (subProdsLe L O).all (fun d => Nat.beq d 1 ||
    (List.range 5).all (fun j => Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 ||
      rowAll N L (3 ^ j * d) (fun q => skips X Y N L q ||
        O.all (fun c => !(Nat.beq ((q + 1) % c) 0) || Nat.ble (f c) q) ||
        Erdos1052GammaFastCore.factor witness F q)))

theorem shared_hash_of_bounded {X Y F : List ℕ} {N L : ℕ} {f : ℕ → ℕ}
    (hN : 0 < N) (h : sharedWindow X Y F N L f = true) :
    Erdos1052GammaHashWindows.sharedWindow X Y F N L f = true := by
  simp only [sharedWindow, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  simp only [Erdos1052GammaHashWindows.sharedWindow, List.all_eq_true,
    Bool.or_eq_true, Nat.beq_eq]
  intro d hd
  rcases h d hd with hd1 | hj
  · exact Or.inl hd1
  · right
    intro j hjmem
    rcases hj j hjmem with hj0 | hrow
    · exact Or.inl hj0
    · right
      intro i _
      by_cases hi0 : i = 0
      · exact Or.inl (Or.inl hi0)
      let q := 2 ^ i * (3 ^ j * d) - 1
      by_cases hql : q < N
      · exact Or.inr (below_hash hql)
      by_cases hqh : L ≤ q
      · exact Or.inr (above_hash hqh)
      have hh := rowAll_true hN (by omega : 0 < i) (by omega : N ≤ q)
        (by omega : q < L) hrow
      simp only [Bool.or_eq_true, List.all_eq_true] at hh
      rcases hh with (hskip | hsources) | hfactor
      · exact Or.inr (skips_hash hskip)
      · left; right
        have hqeq : 2 ^ i * (3 ^ j * d) - 1 + 1 = 2 ^ i * (3 ^ j * d) := by
          dsimp only [q] at hql
          omega
        simpa only [hqeq] using hsources
      · exact Or.inr (factor_hash hfactor)

def threeWindow (X Y F : List ℕ) (N L : ℕ) : Bool :=
  let S := succProd X
  (List.range 5).all (fun j => Nat.beq j 0 || Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 ||
    rowAll N L (3 ^ j) (Erdos1052GammaHashWindows.rejected X Y F N L))

theorem three_hash_of_bounded {X Y F : List ℕ} {N L : ℕ}
    (hN : 0 < N) (h : threeWindow X Y F N L = true) :
    Erdos1052GammaHashWindows.threeWindow X Y F N L = true := by
  simp only [threeWindow, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  simp only [Erdos1052GammaHashWindows.threeWindow, List.all_eq_true,
    Bool.or_eq_true, Nat.beq_eq]
  intro j hj i _
  rcases h j hj with (hj0 | hledger) | hrow
  · exact Or.inl (Or.inl (Or.inr hj0))
  · exact Or.inl (Or.inr hledger)
  · by_cases hi0 : i = 0
    · exact Or.inl (Or.inl (Or.inl hi0))
    let q := 2 ^ i * 3 ^ j - 1
    by_cases hql : q < N
    · exact Or.inr (below_hash hql)
    by_cases hqh : L ≤ q
    · exact Or.inr (above_hash hqh)
    exact Or.inr (rowAll_true hN (by omega : 0 < i) (by omega : N ≤ q)
      (by omega : q < L) hrow)

def capacityWindow (X Y F hs : List ℕ) (N L : ℕ) : Bool :=
  let S := succProd X
  (subProdsLe L (opens X)).all (fun d => Nat.beq d 1 ||
    (List.range 5).all (fun j => Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 ||
      rowAll N L (3 ^ j * d) (fun q => memL q hs ||
        Erdos1052GammaHashWindows.rejected X Y F N L q)))

theorem capacity_hash_of_bounded {X Y F hs : List ℕ} {N L : ℕ}
    (hN : 0 < N) (h : capacityWindow X Y F hs N L = true) :
    Erdos1052GammaHashWindows.capacityWindow X Y F hs N L = true := by
  simp only [capacityWindow, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  simp only [Erdos1052GammaHashWindows.capacityWindow, List.all_eq_true,
    Bool.or_eq_true, Nat.beq_eq]
  intro d hd j hj i _
  rcases h d hd with hd1 | hjall
  · exact Or.inl (Or.inl (Or.inl (Or.inr hd1)))
  rcases hjall j hj with hledger | hrow
  · exact Or.inl (Or.inl (Or.inr hledger))
  by_cases hi0 : i = 0
  · exact Or.inl (Or.inl (Or.inl (Or.inl hi0)))
  let q := 2 ^ i * (3 ^ j * d) - 1
  by_cases hql : q < N
  · exact Or.inr (below_hash hql)
  by_cases hqh : L ≤ q
  · exact Or.inr (above_hash hqh)
  have hh := rowAll_true hN (by omega : 0 < i) (by omega : N ≤ q)
    (by omega : q < L) hrow
  rcases Bool.or_eq_true_iff.mp hh with hmem | hr
  · exact Or.inl (Or.inr hmem)
  · exact Or.inr hr

theorem shared_source_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p c : ℕ} (f : ℕ → ℕ) (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hc : c ∈ opens X) (hc3 : c ≠ 3)
    (hd : c ∣ p + 1) (hr : f c < 2 * c * N) (hu : f c ≤ L)
    (hN : 0 < N) (hcheck : sharedWindow X Y F N L f = true) : f c ≤ p :=
  Erdos1052GammaHashWindows.shared_source_bound C f h hp hpX hc hc3 hd hr hu
    (shared_hash_of_bounded hN hcheck)

theorem three_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hp3 : 3 ∣ p + 1)
    (hpure : ∀ c, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3)
    (hN : 0 < N) (hcheck : threeWindow X Y F N L = true) : L ≤ p :=
  Erdos1052GammaHashWindows.three_bound C h hp hpX hp3 hpure
    (three_hash_of_bounded hN hcheck)

theorem capacity_cover {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F hs : List ℕ} {N L p c : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hc : c ∈ opens X) (hc3 : c ≠ 3)
    (hd : c ∣ p + 1) (hr : L < 2 * c * N) (hpL : p < L)
    (hN : 0 < N) (hcheck : capacityWindow X Y F hs N L = true) : p ∈ hs :=
  Erdos1052GammaHashWindows.capacity_cover C h hp hpX hc hc3 hd hr hpL
    (capacity_hash_of_bounded hN hcheck)

end Erdos1052GammaIntervalWindows
/- END GammaIntervalWindowsV26Unchecked.lean -/

/- BEGIN GammaIntervalTailUnchecked.lean -/
/- Primitive Boolean source windows and one integer comparison per terminal.
All rational identities are proved once, outside the numerical certificate. -/
namespace Erdos1052GammaIntervalTail
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd ledgerLeft)
open Erdos1052GammaFiniteSourceTail (β mersenneTail individual_tail capacity_tail)
open Erdos1052ChargedRootTail (gamma)
open Erdos1052GammaNatGap
open Erdos1052SupportedMersenneProduct (survivors cutoff survivor_ge)
open Erdos1052GammaIntervalWindows
open Erdos1052GammaGuided4096 (sourceFloor sourceLimit chargedFloor)

def mersenneNum (X Y : List ℕ) (N : ℕ) : ℕ :=
  (∏ q ∈ survivors X Y N, (q + 1)) * (cutoff + 1)
def mersenneDen (X Y : List ℕ) (N : ℕ) : ℕ :=
  (∏ q ∈ survivors X Y N, (q - 1)) * (cutoff - 3)

theorem mersenne_den_pos (X Y : List ℕ) (N : ℕ) : 0 < mersenneDen X Y N := by
  apply Nat.mul_pos
  · apply Finset.prod_pos
    intro q hq
    have := survivor_ge hq
    omega
  · norm_num [cutoff]

theorem mersenne_ratio (X Y : List ℕ) (N : ℕ) :
    mersenneTail X Y N = (mersenneNum X Y N : ℚ) / (mersenneDen X Y N : ℚ) := by
  have hcut : 3 ≤ cutoff := by norm_num [cutoff]
  rw [mersenneTail, beta_prod (survivors X Y N) (fun q => q)
    (fun q hq => by have := survivor_ge hq; omega)]
  simp only [mersenneNum, mersenneDen, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub hcut, Nat.cast_ofNat]
  rw [div_mul_div_comm]

def tailNum (X Y : List ℕ) (N J u : ℕ) : ℕ :=
  u * (2 * (J + 1)) ^ ledgerLeft X * mersenneNum X Y N
def tailDen (X Y : List ℕ) (N J v : ℕ) : ℕ :=
  v * (2 * J - 1) ^ ledgerLeft X * mersenneDen X Y N

theorem tail_ratio (X Y : List ℕ) (N J u v : ℕ) (hJ : 2 ≤ J) :
    ((u : ℚ) / v) * gamma J ^ ledgerLeft X * mersenneTail X Y N =
      (tailNum X Y N J u : ℚ) / (tailDen X Y N J v : ℚ) := by
  rw [gamma_cast hJ, mersenne_ratio, div_pow, div_mul_div_comm, div_mul_div_comm]
  simp only [tailNum, tailDen, Nat.cast_mul, Nat.cast_pow]

def gapOk (X Y : List ℕ) (N J u v : ℕ) : Bool :=
  Nat.blt ((2 ^ 128 + 1) * 256 * succProd X * tailNum X Y N J u)
    (2 * 2 ^ 128 * 243 * X.prod * tailDen X Y N J v)

theorem gap_of_check {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N J u v : ℕ} (h : St P X Y N)
    (hJ : 2 ≤ J) (hv : 0 < v) (hg : gapOk X Y N J u v = true) :
    (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ)) *
      (((u : ℚ) / v) * gamma J ^ ledgerLeft X * mersenneTail X Y N) < 2 := by
  have hPi : 0 < X.prod := List.prod_pos (fun x hx => (C.hP x (h.1 x hx)).1.pos)
  have hJpos : 0 < 2 * J - 1 := by omega
  have hden : 0 < tailDen X Y N J v := by
    unfold tailDen
    exact Nat.mul_pos (Nat.mul_pos hv (pow_pos hJpos _)) (mersenne_den_pos X Y N)
  have hh := gap_of_nat (k := 128) (a := 256) (b := 243)
    (by norm_num) hPi hden (Nat.blt_eq.mp hg)
  rw [← tail_ratio X Y N J u v hJ] at hh
  exact hh

def individualNum (X : List ℕ) (f : ℕ → ℕ) : ℕ :=
  ∏ c ∈ (opens X).toFinset, (f c + 1)
def individualDen (X : List ℕ) (f : ℕ → ℕ) : ℕ :=
  ∏ c ∈ (opens X).toFinset, (f c - 1)

def individualOk (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (jcode : ℕ) : Bool :=
  let f := sourceFloor X N codes
  let L := sourceLimit X N codes
  let J := chargedFloor N jcode
  Nat.ble 5 N && Nat.ble 2 J &&
    (opens X).all (fun c => Nat.ble 2 (f c) && Nat.blt (f c) (2 * c * N) && Nat.ble (f c) L) &&
    sharedWindow X Y F N L f && threeWindow X Y F N J &&
    gapOk X Y N J (individualNum X f) (individualDen X f)

theorem individualOk_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F codes : List ℕ} {N jcode : ℕ} (h : St P X Y N)
    (hcheck : individualOk X Y F N codes jcode = true) : False := by
  let f := sourceFloor X N codes
  let L := sourceLimit X N codes
  let J := chargedFloor N jcode
  simp only [individualOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨hN, hJ⟩, hrooms⟩, hshared⟩, hthree⟩, hg⟩ := hcheck
  have hf : ∀ c ∈ (opens X).toFinset, 2 ≤ f c :=
    fun c hc => (hrooms c (List.mem_toFinset.mp hc)).1.1
  have hden : 0 < individualDen X f := positive_beta_den _ _ hf
  have hgap := gap_of_check C h hJ hden hg
  have hr : (∏ c ∈ (opens X).toFinset, β (f c)) =
      (individualNum X f : ℚ) / (individualDen X f : ℚ) := beta_prod _ _ hf
  rw [← hr] at hgap
  refine Erdos1052GammaCheckedTail.ratio_contradiction C h ?_ hgap
  refine individual_tail C f h hN hJ (fun c hc => (hrooms c hc).1.1) ?_ ?_
  · intro q hq hqX c hc hc3 hd
    exact shared_source_bound C f h hq hqX hc hc3 hd
      (hrooms c hc).1.2 (hrooms c hc).2 (by omega) hshared
  · intro q hq hqX hq3 hpure
    exact three_bound C h hq hqX hq3 hpure (by omega) hthree

def capacityNum (X hs : List ℕ) (L : ℕ) : ℕ :=
  ((hs.take (opens X).length).map (fun q => q + 1)).prod *
    (L + 1) ^ ((opens X).length - hs.length)
def capacityDen (X hs : List ℕ) (L : ℕ) : ℕ :=
  ((hs.take (opens X).length).map (fun q => q - 1)).prod *
    (L - 1) ^ ((opens X).length - hs.length)

theorem capacity_ratio (X hs : List ℕ) (L : ℕ) (hL : 2 ≤ L)
    (hpos : ∀ q ∈ hs, 2 ≤ q) :
    ((hs.take (opens X).length).map β).prod * β L ^ ((opens X).length - hs.length) =
      (capacityNum X hs L : ℚ) / (capacityDen X hs L : ℚ) := by
  rw [beta_list _ (fun q hq => hpos q (List.mem_of_mem_take hq)),
    beta_cast hL, div_pow, div_mul_div_comm]
  simp only [capacityNum, capacityDen, Nat.cast_mul, Nat.cast_pow]

def capacityOk (X Y F : List ℕ) (N : ℕ) (offsets : List ℕ) (ldelta jcode : ℕ) : Bool :=
  let hs := offsets.map (N + ·)
  let L := N + ldelta
  let J := chargedFloor N jcode
  Nat.ble 5 N && Nat.ble 2 J && Nat.ble 2 L &&
    decide (hs.Pairwise (· < ·)) && hs.all (fun q => Nat.ble 2 q && Nat.blt q L) &&
    (opens X).all (fun c => Nat.blt L (2 * c * N)) &&
    capacityWindow X Y F hs N L && threeWindow X Y F N J &&
    gapOk X Y N J (capacityNum X hs L) (capacityDen X hs L)

theorem capacityOk_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F offsets : List ℕ} {N ldelta jcode : ℕ} (h : St P X Y N)
    (hcheck : capacityOk X Y F N offsets ldelta jcode = true) : False := by
  let hs := offsets.map (N + ·)
  let L := N + ldelta
  let J := chargedFloor N jcode
  simp only [capacityOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq,
    decide_eq_true_eq, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hN, hJ⟩, hL⟩, hpw⟩, hpos⟩, hroom⟩, hcap⟩, hthree⟩, hg⟩ := hcheck
  have hpos' : ∀ q ∈ hs, 2 ≤ q := fun q hq => (hpos q hq).1
  have hden : 0 < capacityDen X hs L := by
    apply Nat.mul_pos
    · apply List.prod_pos
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      have := hpos' p (List.mem_of_mem_take hp)
      omega
    · exact pow_pos (by omega : 0 < L - 1) _
  have hgap := gap_of_check C h hJ hden hg
  rw [← capacity_ratio X hs L hL hpos'] at hgap
  refine Erdos1052GammaCheckedTail.ratio_contradiction C h ?_ hgap
  refine capacity_tail C h hN hJ hL hpw hpos ?_ ?_
  · intro q hq hqX _ hqL hsource
    obtain ⟨c, hc, hc3, hd⟩ := hsource
    exact capacity_cover C h hq hqX hc hc3 hd (hroom c hc) hqL (by omega) hcap
  · intro q hq hqX hq3 hpure
    exact three_bound C h hq hqX hq3 hpure (by omega) hthree

end Erdos1052GammaIntervalTail
/- END GammaIntervalTailUnchecked.lean -/

/- BEGIN GammaIntervalEncoded4096CheckerUnchecked.lean -/
/-! Encoded proof-guided sole-three checker. Numeric guidance is untrusted: every chosen
source floor, candidate list, proper divisor, and final rational gap is checked.
Wide checks execute only at terminal t/c nodes. No certificate data is included. -/
namespace Erdos1052GammaIntervalEncoded4096
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd ledgerLeft lowOk low_kill incl excl)
open Erdos1052GammaIntervalTail (individualOk_false capacityOk_false)
open Erdos1052GammaFastCore (upOk up_kill)
open Erdos1052GammaMergedBuckets (witness)

def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  Erdos1052GammaFastCore.winOk witness X Y F N N'


/-- Select a subproduct using the binary digits of an untrusted code. -/
def subsetProduct : ℕ → List ℕ → ℕ
  | _, [] => 1
  | mask, q :: qs => (if mask % 2 = 1 then q else 1) * subsetProduct (mask / 2) qs

/-- Code0 is reserved by floor wrappers; positive codes encode mask,j,i. -/
def candidate (X : List ℕ) (code : ℕ) : ℕ :=
  let z := code - 1
  2 ^ (z % 128) * (3 ^ ((z / 128) % 5) * subsetProduct (z / 640) (opens X)) - 1

def floorOffset (X : List ℕ) (N code : ℕ) : ℕ :=
  if code = 0 then 0 else candidate X code + 1 - N

def capacityLimit (X hs : List ℕ) (N : ℕ) : ℕ :=
  if hs.length = (opens X).length ∧ hs ≠ [] then hs.getLast! + 1
  else ((opens X).map (fun c => 2 * c * N - 1)).foldl min (4096 * N)

def individualOk (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (jcode : ℕ) : Bool :=
  Erdos1052GammaIntervalTail.individualOk X Y F N
    (codes.map (floorOffset X N)) (floorOffset X N jcode)

def capacityOk (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (jcode : ℕ) : Bool :=
  let hs := codes.map (candidate X)
  Erdos1052GammaIntervalTail.capacityOk X Y F N (hs.map (fun q => q - N))
    (capacityLimit X hs N - N) (floorOffset X N jcode)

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

def check (F : List ℕ) (holes : List (List ℕ × List ℕ × ℕ)) : Certificate → List ℕ → List ℕ → ℕ → Bool
  | hole, X, Y, N => decide ((X,Y,N) ∈ holes)
  | u, X, _, _ => upOk X
  | l, X, _, N => lowOk X N
  | w code child, X, Y, N => winOk X Y F N (candidate X code) && check F holes child X Y (candidate X code)
  | d child, X, Y, N => winOk X Y F N (2 * N - 1) && check F holes child X Y (2 * N - 1)
  | b t1 t2, X, Y, N => decide (N ∉ X) && check F holes t1 (N :: X) Y N && check F holes t2 X (N :: Y) N
  | t codes jcode, X, Y, N => individualOk X Y F N codes jcode
  | c codes jcode, X, Y, N => capacityOk X Y F N codes jcode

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
    exact sound C F holes hholes child X Y (candidate X code) h.2 (Erdos1052GammaFastCore.extend witness C hs h.1)
  | d child, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true] at h
    exact sound C F holes hholes child X Y (2 * N - 1) h.2 (Erdos1052GammaFastCore.extend witness C hs h.1)
  | b t1 t2, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hy : N ∈ P
    · exact sound C F holes hholes t1 (N :: X) Y N h.1.2 (incl hs hy h.1.1)
    · exact sound C F holes hholes t2 X (N :: Y) N h.2 (excl hs hy)
  | t _ _, _, _, _, h, hs => individualOk_false C hs (by simpa only [check, individualOk] using h)
  | c _ _, _, _, _, h, hs => capacityOk_false C hs (by simpa only [check, capacityOk] using h)

end Erdos1052GammaIntervalEncoded4096
/- END GammaIntervalEncoded4096CheckerUnchecked.lean -/

/- BEGIN GammaIntervalPacked4096CheckerUnchecked.lean -/
/- A bounded syntax decoder for proof guidance. The decoded certificate is still
checked by the sound encoded checker. The codebook, bits, and all numerical
instructions are untrusted data. -/
namespace Erdos1052GammaIntervalEncoded4096
open Erdos1052Sole3FiveOddCertificate (Ctx St)

inductive CodeTree where
  | leaf : ℕ → CodeTree
  | branch : CodeTree → CodeTree → CodeTree

def readCode : ℕ → CodeTree → ℕ → Option (ℕ × ℕ)
  | _, CodeTree.leaf value, bits => some (value, bits)
  | 0, CodeTree.branch _ _, _ => none
  | fuel + 1, CodeTree.branch left right, bits =>
      readCode fuel (if bits % 2 = 0 then left else right) (bits / 2)

def readCodes (book : CodeTree) : ℕ → ℕ → Option (List ℕ × ℕ)
  | 0, bits => some ([], bits)
  | n + 1, bits => do
      let (value, rest) ← readCode 32 book bits
      let (values, final) ← readCodes book n rest
      return (value :: values, final)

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

def packedCheck (book : CodeTree) (fuel bits : ℕ) (F : List ℕ)
    (holes : List (List ℕ × List ℕ × ℕ)) (X Y : List ℕ) (N : ℕ) : Bool :=
  match parse book fuel bits with
  | none => false
  | some (cert, rest) => (rest == 0) && check F holes cert X Y N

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

end Erdos1052GammaIntervalEncoded4096
/- END GammaIntervalPacked4096CheckerUnchecked.lean -/

/- BEGIN GammaStateCacheUnchecked.lean -/
/- Isolated state-parameterized guards. Data may be supplied as already evaluated
numerals and lists. The equality invariant is explicit; no kernel sharing or
memoization assumption is used. Original modules remain unchanged. -/
namespace Erdos1052GammaStateCache
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd subProdsLe)
open Erdos1052GammaFastWindows (memL)
open Erdos1052GammaMergedBuckets (witness)
open Erdos1052GammaIntervalWindows (rowAll skips)
open Erdos1052GammaIntervalTail (mersenneNum mersenneDen)
open Erdos1052GammaIntervalEncoded4096 (subsetProduct)

structure State where
  O : List ℕ
  S : ℕ
  Pi : ℕ
  deriving DecidableEq

def ofList (X : List ℕ) : State := ⟨opens X, succProd X, X.prod⟩


def ledger (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 5 == 0 then 0
  else if (3 ^ 2 * S) % 3 ^ 5 == 0 then 1
  else if (3 ^ 3 * S) % 3 ^ 5 == 0 then 2
  else if (3 ^ 4 * S) % 3 ^ 5 == 0 then 3 else 4

def chargedFloor (N code : ℕ) : ℕ :=
  if code = 0 then 4096 * N else N + code - 1

def sourceFloor (st : State) (X : List ℕ) (N : ℕ) (codes : List ℕ) (c : ℕ) : ℕ :=
  let code := codes.getD (st.O.idxOf c) 0
  if code = 0 then min (4096 * N) (2 * c * N - 1) else N + code - 1

def sourceLimit (st : State) (X : List ℕ) (N : ℕ) (codes : List ℕ) : ℕ :=
  (st.O.map (sourceFloor st X N codes)).foldl max 2

def sharedWindow (st : State) (X Y F : List ℕ) (N L : ℕ) (f : ℕ → ℕ) : Bool :=
  let O := st.O
  let S := st.S
  (subProdsLe L O).all (fun d => Nat.beq d 1 ||
    (List.range 5).all (fun j => Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 ||
      rowAll N L (3 ^ j * d) (fun q => skips X Y N L q ||
        O.all (fun c => !(Nat.beq ((q + 1) % c) 0) || Nat.ble (f c) q) ||
        Erdos1052GammaFastCore.factor witness F q)))

def threeWindow (st : State) (X Y F : List ℕ) (N L : ℕ) : Bool :=
  let S := st.S
  (List.range 5).all (fun j => Nat.beq j 0 || Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 ||
    rowAll N L (3 ^ j) (Erdos1052GammaHashWindows.rejected X Y F N L))

def capacityWindow (st : State) (X Y F hs : List ℕ) (N L : ℕ) : Bool :=
  let S := st.S
  (subProdsLe L (st.O)).all (fun d => Nat.beq d 1 ||
    (List.range 5).all (fun j => Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 ||
      rowAll N L (3 ^ j * d) (fun q => memL q hs ||
        Erdos1052GammaHashWindows.rejected X Y F N L q)))

def tailNum (st : State) (X Y : List ℕ) (N J u : ℕ) : ℕ :=
  u * (2 * (J + 1)) ^ ledger st.S * mersenneNum X Y N

def tailDen (st : State) (X Y : List ℕ) (N J v : ℕ) : ℕ :=
  v * (2 * J - 1) ^ ledger st.S * mersenneDen X Y N

def gapOk (st : State) (X Y : List ℕ) (N J u v : ℕ) : Bool :=
  Nat.blt ((2 ^ 128 + 1) * 256 * st.S * tailNum st X Y N J u)
    (2 * 2 ^ 128 * 243 * st.Pi * tailDen st X Y N J v)

def individualNum (st : State) (X : List ℕ) (f : ℕ → ℕ) : ℕ :=
  ∏ c ∈ st.O.toFinset, (f c + 1)

def individualDen (st : State) (X : List ℕ) (f : ℕ → ℕ) : ℕ :=
  ∏ c ∈ st.O.toFinset, (f c - 1)

def individualOk (st : State) (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (jcode : ℕ) : Bool :=
  let f := sourceFloor st X N codes
  let L := sourceLimit st X N codes
  let J := chargedFloor N jcode
  Nat.ble 5 N && Nat.ble 2 J &&
    st.O.all (fun c => Nat.ble 2 (f c) && Nat.blt (f c) (2 * c * N) && Nat.ble (f c) L) &&
    sharedWindow st X Y F N L f && threeWindow st X Y F N J &&
    gapOk st X Y N J (individualNum st X f) (individualDen st X f)

def capacityNum (st : State) (X hs : List ℕ) (L : ℕ) : ℕ :=
  ((hs.take st.O.length).map (fun q => q + 1)).prod *
    (L + 1) ^ (st.O.length - hs.length)

def capacityDen (st : State) (X hs : List ℕ) (L : ℕ) : ℕ :=
  ((hs.take st.O.length).map (fun q => q - 1)).prod *
    (L - 1) ^ (st.O.length - hs.length)

def capacityOk (st : State) (X Y F : List ℕ) (N : ℕ) (offsets : List ℕ) (ldelta jcode : ℕ) : Bool :=
  let hs := offsets.map (N + ·)
  let L := N + ldelta
  let J := chargedFloor N jcode
  Nat.ble 5 N && Nat.ble 2 J && Nat.ble 2 L &&
    decide (hs.Pairwise (· < ·)) && hs.all (fun q => Nat.ble 2 q && Nat.blt q L) &&
    st.O.all (fun c => Nat.blt L (2 * c * N)) &&
    capacityWindow st X Y F hs N L && threeWindow st X Y F N J &&
    gapOk st X Y N J (capacityNum st X hs L) (capacityDen st X hs L)

def candidate (st : State) (X : List ℕ) (code : ℕ) : ℕ :=
  let z := code - 1
  2 ^ (z % 128) * (3 ^ ((z / 128) % 5) * subsetProduct (z / 640) st.O) - 1

def floorOffset (st : State) (X : List ℕ) (N code : ℕ) : ℕ :=
  if code = 0 then 0 else candidate st X code + 1 - N

def capacityLimit (st : State) (X hs : List ℕ) (N : ℕ) : ℕ :=
  if hs.length = st.O.length ∧ hs ≠ [] then hs.getLast! + 1
  else (st.O.map (fun c => 2 * c * N - 1)).foldl min (4096 * N)

def encodedIndividualOk (st : State) (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (jcode : ℕ) : Bool :=
  individualOk st X Y F N
    (codes.map (floorOffset st X N)) (floorOffset st X N jcode)

def encodedCapacityOk (st : State) (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (jcode : ℕ) : Bool :=
  let hs := codes.map (candidate st X)
  capacityOk st X Y F N (hs.map (fun q => q - N))
    (capacityLimit st X hs N - N) (floorOffset st X N jcode)


def include (X : List ℕ) (p : ℕ) (st : State) : State :=
  ⟨opens (p :: X), (p + 1) * st.S, p * st.Pi⟩

theorem include_eq (X : List ℕ) (p : ℕ) (st : State)
    (h : st = ofList X) : include X p st = ofList (p :: X) := by
  subst st
  rfl

theorem shared_eq (X Y F : List ℕ) (N L : ℕ) (f : ℕ → ℕ) :
    sharedWindow (ofList X) X Y F N L f =
      Erdos1052GammaIntervalWindows.sharedWindow X Y F N L f := rfl

theorem three_eq (X Y F : List ℕ) (N L : ℕ) :
    threeWindow (ofList X) X Y F N L =
      Erdos1052GammaIntervalWindows.threeWindow X Y F N L := rfl

theorem capacity_window_eq (X Y F hs : List ℕ) (N L : ℕ) :
    capacityWindow (ofList X) X Y F hs N L =
      Erdos1052GammaIntervalWindows.capacityWindow X Y F hs N L := rfl

theorem individual_eq (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (j : ℕ) :
    individualOk (ofList X) X Y F N codes j =
      Erdos1052GammaIntervalTail.individualOk X Y F N codes j := rfl

theorem capacity_eq (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (L j : ℕ) :
    capacityOk (ofList X) X Y F N codes L j =
      Erdos1052GammaIntervalTail.capacityOk X Y F N codes L j := rfl

theorem encoded_individual_eq (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (j : ℕ) :
    encodedIndividualOk (ofList X) X Y F N codes j =
      Erdos1052GammaIntervalEncoded4096.individualOk X Y F N codes j := rfl

theorem encoded_capacity_eq (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (j : ℕ) :
    encodedCapacityOk (ofList X) X Y F N codes j =
      Erdos1052GammaIntervalEncoded4096.capacityOk X Y F N codes j := rfl

theorem individual_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N : ℕ} {codes : List ℕ} {j : ℕ} {st : State}
    (hstate : st = ofList X) (h : St P X Y N)
    (hc : individualOk st X Y F N codes j = true) : False := by
  subst st
  rw [individual_eq] at hc
  exact Erdos1052GammaIntervalTail.individualOk_false C h hc

theorem capacity_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N : ℕ} {codes : List ℕ} {L j : ℕ} {st : State}
    (hstate : st = ofList X) (h : St P X Y N)
    (hc : capacityOk st X Y F N codes L j = true) : False := by
  subst st
  rw [capacity_eq] at hc
  exact Erdos1052GammaIntervalTail.capacityOk_false C h hc

end Erdos1052GammaStateCache
/- END GammaStateCacheUnchecked.lean -/

/- BEGIN ElevenFourComponentGenericDiagnosticUnchecked.lean -/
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



end Erdos1052ElevenFourComponentCertificate

namespace Erdos1052ElevenFourComponent

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)

theorem residual_normalize {a : ℕ} {Q : Finset ℕ}
    (ha : a % 2 = 1) (ha6 : 6 ≤ a)
    (E : (2 ^ a + 1) * 64 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 81 * ∏ q ∈ Q, q) :
    ∃ d t : ℕ, a = 6 + d ∧ 2 ^ a + 1 = 3 * t ∧
      t * ∏ q ∈ Q, (q + 1) = (2 ^ d * 27) * ∏ q ∈ Q, q := by
  obtain ⟨d, had⟩ := Nat.exists_eq_add_of_le ha6
  have hseed : 3 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 1) ha
    norm_num at hd
    simpa [add_comm] using hd
  obtain ⟨t, ht⟩ := hseed
  refine ⟨d, t, had, ht, ?_⟩
  rw [ht, had, pow_add] at E
  norm_num only [show (2 : ℕ) ^ 6 = 64 by norm_num] at E
  nlinarith only [E]

theorem residual_facts {a : ℕ} {Q : Finset ℕ}
    (ha : a % 2 = 1) (ha6 : 6 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (h3 : 3 ∉ Q)
    (E : (2 ^ a + 1) * 64 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 81 * ∏ q ∈ Q, q) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, c ∣ p + 1 → c ∈ Q) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, ∀ p' ∈ Q, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, ¬ c * c ∣ p + 1) ∧
    (¬ 3 ^ 4 ∣ ∏ p ∈ Q, (p + 1)) := by
  obtain ⟨d, t, had, ht, Et⟩ := residual_normalize ha ha6 E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2 ^ d * 27 → c ∈ ({2, 3} : Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h2 | h3
    · have hc2 : c = 2 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow h2)
      simp [hc2]
    · have hc3 : c = 3 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow (show c ∣ 3 ^ 3 by simpa using h3))
      simp [hc3]
  have E0 : (2 ^ 0 + 1) * t * ∏ q ∈ Q, (q + 1) =
      2 ^ (0 + 1) * (2 ^ d * 27) * ∏ q ∈ Q, q := by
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
    have hh : 3 ^ 4 ∣ t * ∏ p ∈ Q, (p + 1) := hd.mul_left t
    rw [Et] at hh
    have h3rhs : 3 ∣ 2 ^ d * ∏ p ∈ Q, p := by
      have hh' : 3 ^ 3 * 3 ∣ 3 ^ 3 * (2 ^ d * ∏ p ∈ Q, p) := by
        convert hh using 1 <;> ring
      exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3 ^ 3)).mp hh'
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp h3rhs with h32 | h3prod
    · have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h32)
      omega
    · obtain ⟨q, hqQ, h3q⟩ :=
        (Prime.dvd_finsetProd_iff (by norm_num : Nat.Prime 3).prime _).mp h3prod
      have hqeq : 3 = q :=
        (Nat.prime_dvd_prime_iff_eq (by norm_num) (hQ q hqQ).1).mp h3q
      subst q
      exact h3 hqQ

theorem excluded_conditional
    (forest : ∀ {m : ℕ} {Q : Finset ℕ},
      Erdos1052ElevenFourComponentCertificate.Ctx Q m →
      (∀ y ∈ ([3, 7, 17, 67, 83, 331, 661] : List ℕ), y ∉ Q) → False)
    {T : ℕ} {P : Finset ℕ}
    (hT : 100 ≤ T) (hodd : T % 2 = 1)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hY : ∀ y ∈ ([7, 17, 67, 83, 331, 661] : List ℕ), y ∉ P)
    (E : (2 ^ T + 1) * 64 * ∏ p ∈ P, (p + 1) =
      2 ^ T * 81 * ∏ p ∈ P, p) : False := by
  have hP' : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(hP p hp).1, by have := (hP p hp).2; omega⟩
  have h3 : 3 ∉ P := by intro h; have := (hP 3 h).2; omega
  obtain ⟨s1, s3, s6, led⟩ := residual_facts hodd (by omega) hP' h3 E
  have E' : (2 ^ T + 1) * 128 * ∏ p ∈ P, (p + 1) =
      2 ^ (T + 1) * 81 * ∏ p ∈ P, p := by
    rw [pow_succ]
    nlinarith only [E]
  apply forest
    ⟨hP', E', s1, s3, s6, led, hT⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h3
  · exact hY y hy

end Erdos1052ElevenFourComponent
/- END ElevenFourComponentGenericDiagnosticUnchecked.lean -/

/- BEGIN ElevenFourCachedSoundDiagnosticV26Unchecked.lean -/
/- Append after ElevenFourComponentGenericDiagnosticUnchecked. This validates
the previously omitted cached recursion, without any finite search chunks. -/
namespace Erdos1052ElevenFourComponentCertificate
open scoped BigOperators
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


#print axioms Erdos1052ElevenFourComponentCertificate.cached_chunk_sound
#print axioms Erdos1052ElevenFourComponentCertificate.cached_sound
end Erdos1052ElevenFourComponentCertificate
/- END ElevenFourCachedSoundDiagnosticV26Unchecked.lean -/

/- Generic evidence before independent performance profiles. -/
#print axioms Erdos1052GammaIntervalWindows.exponent_bounds
#print axioms Erdos1052GammaIntervalWindows.rowAll_true
#print axioms Erdos1052GammaIntervalWindows.below_hash
#print axioms Erdos1052GammaIntervalWindows.above_hash
#print axioms Erdos1052GammaIntervalWindows.shared_hash_of_bounded
#print axioms Erdos1052GammaIntervalWindows.three_hash_of_bounded
#print axioms Erdos1052GammaIntervalWindows.capacity_hash_of_bounded
#print axioms Erdos1052GammaIntervalWindows.shared_source_bound
#print axioms Erdos1052GammaIntervalWindows.three_bound
#print axioms Erdos1052GammaIntervalWindows.capacity_cover
#print axioms Erdos1052GammaIntervalTail.individualOk_false
#print axioms Erdos1052GammaIntervalTail.capacityOk_false
#print axioms Erdos1052GammaIntervalEncoded4096.sound
#print axioms Erdos1052GammaIntervalEncoded4096.packed_sound
#print axioms Erdos1052GammaStateCache.include_eq
#print axioms Erdos1052GammaStateCache.shared_eq
#print axioms Erdos1052GammaStateCache.three_eq
#print axioms Erdos1052GammaStateCache.capacity_window_eq
#print axioms Erdos1052GammaStateCache.individual_eq
#print axioms Erdos1052GammaStateCache.capacity_eq
#print axioms Erdos1052GammaStateCache.encoded_individual_eq
#print axioms Erdos1052GammaStateCache.encoded_capacity_eq
#print axioms Erdos1052GammaStateCache.individual_sound
#print axioms Erdos1052GammaStateCache.capacity_sound

/- BEGIN GammaIntervalLeafProfiles.leanpart -/
/-! Four identical-state primitive Boolean/integer terminal profiles.
Append after GammaMergedBuckets, GammaHashWindows, and GammaHashTail. These are not a whole search trace.
The arithmetic guard replay and guidance expansion independently verified each state. -/
namespace Erdos1052GammaIntervalLeafProfiles
open Erdos1052Sole3FiveOddCertificate (Ctx St)
open Erdos1052GammaIntervalTail (individualOk capacityOk individualOk_false capacityOk_false)
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def factors : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,53,47,59,79,61,97,73,67,83,71,113,107,131,89,151,101,103,167,109,127,157,173,163,139,149,181,211,283,137,197,313,269,223,233,179,191,281,229,227,271,563,199,251,277,239,193,307,379,317,241,293,373,311,331,257,367,347,349,409,821,419,337,509,449,401,389,677,383,647,557,541,443,709,263,457,467,421,479,569,941,397,487,353,491,359,653,673,503,829,577,761,619,431,839,1013,641,751,683,463,1187,461,1877,631,743,439,1129,433,739,1289,719,997,1123,1571,887,1063,857,991,1681,1033,547,983,2153,607,661,659,3529,523,1153,2633,521,499,919,593,1201,643,617,1777,1171,1151,937,1447,1607,1109,3149,1091,1237,1051,1021,1493,859,1823,773,1367,1319,2543,1307,1223,1103,1381,1867,947,3571,571,1087,1499,811,1733,971,883,877,1277,10909,1009,3361,787,1321,587,809,733,769,613,853,967,1543,1019,2099,863,2551,1931,1531,2137,5669,1987,2609,4603,3779,1511,7949,1031,1283,701,1451,1423,2011,2053,4591,11071,2683,827,3391,599,3137,2531,2503,1097,4889,1567,3557,1811,1789,4241,5051,7817,2969,2017,727,1723,1399,1217,1213,5969,3673,4507,881,1721,7247,6101,3023,7829,9403,6199,3299,5059,2207,3931,1483,3079,1627,3869,2251,11183,1453,2111,2113,1409,1487,2579,2389,2887,2351,911,2339,3109,1889,1093,1609,2803,1429,1901,2789,13841,2287,2663,601,2357,1373,1693,2341,3389,929,1873,1291,1847,2213,1667,7741,1747,2267,2081,2293,10357,8321,4253,7213,1783,1549,3067,3623,823,2953,6571,3271,1663,1061,5003,3163,2677,1621,5197,953,46141,3569,4271,3019,1601,1699,6089,2069,3517,6091,9007,2699,1999,2767,2437,2939,37831,1933,4219,2243,5693,1117,10993,4987,2971,5371,8629,5879,4217,2617,3889,4999,6229,17957,104347,1583,6689,16381,6971,12899,10331,1973,4243,14639,5237,6113,797,3313,2273,8123,2749,1039,9263,1361,1669,1951,6803,1759,2027,20333,10513,2129,4817,1523,3727,3127,29959,12619,6599,10939,2269,2879,3259,9857,757,9901,12241,5623,6197,3461,2063,1279,17359,2963,14387,9173,12659,5527,5671,2707,7193,3701,7349,12433,11251,4723,977,8297,1801,2477,3631,17291,3037,3929,7129,2447,3217,10159,2689,7879,8737,2801,7681,2161,3089,1697,5923,3511,6827,5737,19801,8627,72313,2473,106397,1439,9377,77863,2659,15083,6361,10867,15131,32233,1259,12809,2837,19991,4289,70901,2237,14327,691,1249,3767,1297,5779,7237,110023,6247,1597,11887,2309,3181,10691,2671,6563,4423,4099,1741,22577,12907,22739,3671,1753,6133,3257,4871,3677,6427,1303,8467,2687,6421,8233,5987,2621,7559,39503,4993,3301,1979,3119,6869,8501,9167,3541,3307,11701,4937,5351,4049,3911,15661,1997,907,2777,7591,3011,3499,1301,6451,3659,3547,13381,1181,9001,3877,9949,16693,1163,15349,6131,1229,4307,8923,6397,1613,1831,3329,4327,40591,3919,9293,3539,1553,8941,33601,23879,21407,36857,2297,13043,12347,3583,31883,1709,12757,6221,2039,20323,1879,102061,2029,3373,20897,3469,14447,40993,64811,16649,25799,5113,4451,93179,28627,439063,9241,71719,1427,3167,725723,241807,958289,513053,13291,326449,90703,196579,1027003,197341,18041,20921,24169,8221,40357,255847,80513,468371,17729,519427,65437,58439,258443,24109,18583,857419,92369,75937,33773,127033,66587,2861,42821,6277,210437,3719,5483,50459,11633,596707,43661,159407,23227,58741,107881,2372141,36979,2851,212671,3821,2393,25097,9967,13729,114769,72053,194309,194989,27617,5701,9619,11351,421559,12449,402559,10243,32203,18719,577007,559201,716173,122011,107057,22073,35107,9479,9133,4691,3457,4001,50423,8831,8363,21841,149867,66499,28867,53173,8237,4159,303529,28961,13217,5023,7013,99497,5399,172969,4597,4877,5179,55813,7481,7057,60737,27103,5647,85037,48341,45659,13199,58549,97973,7151,8677,27239,39779,41687,125743,213589,8669,6163,1433,30829,7937,26849,700751,44843,2311333,31013,1389587,16349,14633,1657,16139,386303,172259,7187,196171,195281,9719,47387,145687,6343,113089,287801,4127,598487,1579051,390211,76283,6389,59567,4261,114901,267727,1871447,1861,117353,8107219,11621,13093,77617,16223,16883,4673,23917,4153,16069,4951,10139,11813,18427,12437,76387,11003,21227,4991303,13187,3041,5147,3559,82699,101483,287219,472541,17837,32423,2557,66697,3169,11321,752299,704303,25939,8017,3463,22147,236507,227569,2719,3881,12697,4909,78191,348731,9791,280373,7867,38639,3229,24337,184879,21997,5119,96289,51839,1801913,135617,2203,30097,141443,28031,16067,16799,24413,12823,6521,9811,20359,234463,15443,1212121,46489,18379,63391,15551,188273,230353,20879,2927,7669,51349,104119,24181,2239,3851,4621,28771,382253,9461,13963,29851,24821,12037,88747,19571,3413,13619,28591,26489,36709,9199,50817757,8009,7811,3643,38651,39181,6733,77471,10333,8821,2087,55243,65269,1185697,14891,19301,446123,2833,2684611,10133,28597,75917,73061,79159,4561,426193,11347909,93893,15991,18401,12868027,18947,6761,1913,17609,2198003,675187,127597,523793,55163,22613,182803,80527,99089,145177,11393,4457,24023,42643,74887,6011,1076297,72221,544171,177091,4643,2417,73523,70667,173267,11437,80447,13171,49739,147229,332467,13789,288853,42509,47857,182239,7333,38327,78203,2207017,9029,14009,3251,25469,80683,6607,198571,9721,26561,10009,2347,15601,7351,21157,7759,16603,2549,10663,8219,23537,21023,72953,6857,38047,4363,3923,5309,158017,80909,1742249,1457419,56671,378823,2539,4441,245899,35797,11119,2819,180751,96527,3433,623221,27793,122131,64717,29423,16451,117731,38449,42461,11959,182027,5107,10837,2383,7877,4549,47293,170123,36319,43013,20549,89491,3761,41243,27917,5087,3847,3833,13553,94613,24419,3798107,208213,224131,134339,387853,3331,13177,606311,118799,2741,6313,47148307,4463,8329,29153,8089,11471,3527,35879,73277,19717,16561,892439,156371,32839,6203,1430279,119653,284413,89273,3337777,4337,9103,4073,7019,15173,26189,11069,207497,5749,11597,4733,207811,8273,10937,89527,44101,27138301,19458107,2617067,18713,3175591,13367,3623821,13331,244753,4177,81071,537001,99793,12683863,21304891,40801,6299,1279661,2467,15277,1312093,816401,24671,10321,361223,40093,8263,153269,78157,201491,14281,16763,11681,12917,10949,60337,30011,8707,18517,28069,12301,9277,303469,6961,17231,10979,11987,292661,17387,84463,2441,59729,37783,453571,22201,9497,7253,376793,372943,923453,32141,58271,6959,3061,7069,13997,225263,1029481,32299,1811683,26227,191071,254489,211969,1192417,31469,13261,370571,15331,1049,211663,5813,1238771,1457891,11467,8191,195479,41947,23563,51169,400739,4447,13691,245591,100769,20399,4481,6997057,15731,125107,150779,317197,9349,16703,4229,38279,8039,12539,54979,81343,554923,2481851,27449,5689,16273,1619,54101,9281,24077,58733,9551,9623,94837,37699,9109,116969,5233,65899,7181,11093,35747,12997,30029,2600453,3863,40063,5939,4013,158129,27647,68389,10099,7517,44917,39241,2131,146743,4799,43711,9817,36793,109537,19379,34883,18587,3359,2141,11047,22699,36307,1559,18131,14411,4021,24421,17539,13207,14057,199877,18223,9787,196663,49789,3739,13921,19813,57571,108803,41759,354479,104311,13667,194101,1833157,4099517,172517,4679,81841,20509,2843,19501,26177,15451,41357,597187,93103,38377,31387,102533,16453,1074299,192601,34231,3491,2784871,77659,3253,29311,7331,3449,115259,4651,5639,79433,66467,426311,6529,1564363,21613,69557,6151,44273,2377,245527,49787,155377,28979,10501,130469,19237,186859,17093,36973,30431,2658203,34651,3733,2647,4057,18371,8563,8927,7703,9907,111871,14533,6493,95189,2472227,8311,92683,50441,3917,2371,3386857,1238921,14549,4903,56210591,2116651,38611,198277,22367,4259,36877,8389,42043,38543,426077,25747,49363,31019,21323,1090613,2065429,152791,30931,7873,2423,24229,33127,26021,3607,5867,63421,12979,55667,136739,26683,13613,242483,40693,26017,10667,53693,21937,21433,142591,111577,40177,33391,100361,14081,6047,2143,29297,10337,32309,188983,4339,22937,75781,220543,16937,86263,22973,3691,19997,10223,4201,29759,13931,9851,1489,83857,58099,109609,9689,305593,143999,39341,357083,888157,142433,101627,434459,10643483,12479,62539,58073,524047,19427,245983,42403,3209,7951,12161,15347,553193,30089,4397,1143193,16447,36947,44179,379087,44089,46811,148303,9431,473953,76949,118163,1471,57367,52009,25147,14983,26893,14369,6547,6271,93239,12713,10589,59671,5591,14759,53549,5081,19609,25573,59159,181943,39239,747463,29287,7477,273181,6841,28123,139267,35363,12373,66089,580529,62299,6791,100999,136751,58189,37139,1671437,2209853,1481,7121,21193,2711,2221,50129,6793,273929,64927,23869,3343,597781,139949,22093,585551,47059,43133,172607,8779,109819,3581,56053,107981,3637,24989,70373,9397,21821,5171,443867,3221,35023,67189,723263,317771,22921,1396819,14879,6577,727241,8623,21061,4973,89519,12959,173431,3518413,495589,26627,7757,12022303,5416303,2441809,543637,304961,14946797,5347,224633,160639,629143,94021,165367,5857,25943,12391,1993,16103,12263,14767,11131,188677,100343,6691,26993,4513,4297,159779,113279,757291,8243,5839,504677,10079,94151,27739,92639,17431,8269,12071,9437,55949,9283,6217,36017,12473,12569,51353,16477,5413,188311,5431,15439,4027,17389,12547,4493,95723,421501,33721,39521,24767,2399,6121,40699,6553,7541,37379,5437,4919,79697,4129,6863,89293,6673,22159,7027,24517,72481,36313,13469,12583,48299,2797,9539,267199,114599,126547,112691,6373,18553,23081,8819,2521,26879,116141,109097,17191,14713,34513,14813,31271,290141,5333,158663,2601817,264553,816691,2083,169843,5573471,13241,19447,54181,8807,17317,7699,5717,37199,2729,6269,64279,64499,14071,1025029,440651,420191,342569,130769,38851,12781,189353,21871,334861,11927,7657613,560137,32801,5827,10889,51203,71261,162709,927541,7547,12853,857431,1104119,22079,389927,175811,600239,55889,134047,1700269,37633,6581,41491,54367,5303,8641,53149,104971,27953,129527,67559,20231,15541,8069,1949,49823,53197,3203,7489,69539,22109,9209,115553,64301,24907,3001,163811,68743,121351,36187,1069,25037,35753,2731,5507,1871,4091,102539,28547,401839,41941,987809,235747,39047,5323,28409,406037,223759,665747,2167519,3467,6829,5903,1046849,9679,23549,140831,18217,29429,28163,594899,11833,74959,22441,219649,6653,8429,43499,22247,5443,10487,18521,40361,5279,12829,8377,784313,5227,193811,3943,225629,6737,81749,224629,15497,44483,167329,42293,281033,373777,10399,4759,181609,17747,3947,2713,8837,43607,58693,134867,8521,20357,1459,2179,6659,618757,3769,632447,29473,98143,250673,14783,33613,8419,5189,2693]

/-- Profile 0: smallest individual; 12 elementary rows. -/
def X0 : List ℕ := []
def Y0 : List ℕ := [3,5,7,31,61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option profiler true in
theorem checked0 : individualOk X0 Y0 factors 7 [] 5 = true := by
  decide +kernel
theorem kills0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h : St P X0 Y0 7) : False := individualOk_false C h checked0
#print axioms Erdos1052GammaIntervalLeafProfiles.kills0

/-- Profile 1: largest individual enumeration; 3111 elementary rows. -/
def X1 : List ℕ := [67108351,16777183,524287,262111,210943,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
def Y1 : List ℕ := [3,17,31,47,61,73,137,191,257,383,443,617,733,761,823,887,1031,1523,2063,3181,4127,4943,6143,7103,7621,8807,9397,9887,11743,13183,14207,16381,26161,37591,39551,48767,79103,91463,108631,121951,132071,156971,162947,182927,195071,196583,372871,407221,451103,524221,780287,786431,1048573,1265657,1397761,2607167,3145721,4194271,4886663,8386571,14435327,19396213,33292033,33810431,36077567,39093311,41388791,49938431,57741311,62439127,64627231,100650623,100663097]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option profiler true in
theorem checked1 : individualOk X1 Y1 factors 100663097 [436203711,19763521575,209676327,1881779217,1330645191,42519751,14819527,14819527] 51438944455 = true := by
  decide +kernel
theorem kills1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h : St P X1 Y1 100663097) : False := individualOk_false C h checked1
#print axioms Erdos1052GammaIntervalLeafProfiles.kills1

/-- Profile 2: largest capacity enumeration; 19409 elementary rows. -/
def X2 : List ℕ := [2885156863,2147483647,16777183,2405791,524287,131071,98047,94207,75181,37591,16381,8191,5503,383,127,103,43,37,23,19,13,11,7,5]
def Y2 : List ℕ := [3,17,31,47,61,73,137,191,257,367,823,1471,1531,3181,7621,9397,13183,26161,210943,1048573,4194271,4534471,4811581,18137887,33548287,54001663,67108351,310506271,1036842241,1231764991,4294148101]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option profiler true in
theorem checked2 : capacityOk X2 Y2 factors 4294148101 [14179279356,15414091770,23354492922,47101304922,50993430522,64424804346,310979950866,313606054500,365005930362] 365005930363 0 = true := by
  decide +kernel
theorem kills2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h : St P X2 Y2 4294148101) : False := capacityOk_false C h checked2
#print axioms Erdos1052GammaIntervalLeafProfiles.kills2

/-- Profile 3: largest individual divisor cost; 1412 elementary rows. -/
def X3 : List ℕ := [151887871,26922241,524287,131071,18541,16381,9151,8191,1471,127,73,47,37,23,19,13,11,7,5]
def Y3 : List ℕ := [3,17,31,43,61,103,367,571,751,1033,1663,2287,3301,7591,9343,13723,18301,770047,1048573,2373247,3079627,4194271,4424767,6881551,9492991,12050431,16777183,33548287,67108351,197096191,303775741,861511711,1577046271,2147483647,3153539071,3446046847,4294148101,12614156287,20245525231,50456625151]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option profiler true in
theorem checked3 : individualOk X3 Y3 factors 50456625151 [79582531485697,82860030581197,35133579919873,18262327297,756849377281,756849377281] 0 = true := by
  decide +kernel
theorem kills3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h : St P X3 Y3 50456625151) : False := individualOk_false C h checked3
#print axioms Erdos1052GammaIntervalLeafProfiles.kills3
end Erdos1052GammaIntervalLeafProfiles
/- END GammaIntervalLeafProfiles.leanpart -/

/- BEGIN GammaStateCacheProfiles.leanpart -/
/- Comparison fixtures: same exact numerical leaf guards, with O/S/Pi as
an expression or as independently checked literal data. This isolates state
recomputation from certificate decoding. Requires original leaf fixtures. -/
namespace Erdos1052GammaStateCacheProfiles
open Erdos1052GammaIntervalLeafProfiles
open Erdos1052GammaStateCache (State ofList)

def st1 : State := ⟨[67108351, 16777183, 262111, 210943, 5503, 367, 127, 37],6115290501710677927969899767423415480245299990388181282324480,3221223240874834487647168565424463191380104537920105134041505⟩

set_option profiler true in
theorem valid1 : st1 = ofList X1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option profiler true in
theorem uncached1 : Erdos1052GammaStateCache.individualOk (ofList X1) X1 Y1 factors 100663097 [436203711,19763521575,209676327,1881779217,1330645191,42519751,14819527,14819527] 51438944455 = true := by decide +kernel
#print axioms Erdos1052GammaStateCacheProfiles.uncached1

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option profiler true in
theorem literal1 : Erdos1052GammaStateCache.individualOk st1 X1 Y1 factors 100663097 [436203711,19763521575,209676327,1881779217,1330645191,42519751,14819527,14819527] 51438944455 = true := by decide +kernel
#print axioms Erdos1052GammaStateCacheProfiles.literal1

def st2 : State := ⟨[2885156863, 2147483647, 16777183, 2405791, 131071, 98047, 94207, 16381, 103],10963013961786220755870850247250800276274480670488603988267972820074939789554850559290245120,5774756327952619634362667874119619831638762213194374290883843980896185793371620162458573135⟩

set_option profiler true in
theorem valid2 : st2 = ofList X2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option profiler true in
theorem uncached2 : Erdos1052GammaStateCache.capacityOk (ofList X2) X2 Y2 factors 4294148101 [14179279356,15414091770,23354492922,47101304922,50993430522,64424804346,310979950866,313606054500,365005930362] 365005930363 0 = true := by decide +kernel
#print axioms Erdos1052GammaStateCacheProfiles.uncached2

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option profiler true in
theorem literal2 : Erdos1052GammaStateCache.capacityOk st2 X2 Y2 factors 4294148101 [14179279356,15414091770,23354492922,47101304922,50993430522,64424804346,310979950866,313606054500,365005930362] 365005930363 0 = true := by decide +kernel
#print axioms Erdos1052GammaStateCacheProfiles.literal2

def st3 : State := ⟨[151887871, 26922241, 524287, 131071, 16381, 47],629955262747757367322110279254639472014315751636892259450880,331828286569768702676674371450145446928804493358609633461605⟩

set_option profiler true in
theorem valid3 : st3 = ofList X3 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option profiler true in
theorem uncached3 : Erdos1052GammaStateCache.individualOk (ofList X3) X3 Y3 factors 50456625151 [79582531485697,82860030581197,35133579919873,18262327297,756849377281,756849377281] 0 = true := by decide +kernel
#print axioms Erdos1052GammaStateCacheProfiles.uncached3

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option profiler true in
theorem literal3 : Erdos1052GammaStateCache.individualOk st3 X3 Y3 factors 50456625151 [79582531485697,82860030581197,35133579919873,18262327297,756849377281,756849377281] 0 = true := by decide +kernel
#print axioms Erdos1052GammaStateCacheProfiles.literal3

end Erdos1052GammaStateCacheProfiles
/- END GammaStateCacheProfiles.leanpart -/

/- BEGIN GammaIntervalDecodeProfiles.leanpart -/
namespace Erdos1052GammaIntervalDecodeProfile
open Erdos1052GammaIntervalEncoded4096
private def book : CodeTree := (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2566) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23046) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 651) (CodeTree.leaf 15370)) (CodeTree.leaf 30734))) (CodeTree.leaf 25606)) (CodeTree.branch (CodeTree.leaf 10260) (CodeTree.leaf 23042)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 3844) (CodeTree.leaf 21123)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 656) (CodeTree.leaf 21128)) (CodeTree.branch (CodeTree.leaf 143363) (CodeTree.branch (CodeTree.leaf 7687) (CodeTree.leaf 7812))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 17923) (CodeTree.leaf 25616)) (CodeTree.branch (CodeTree.leaf 32002) (CodeTree.leaf 42245))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 81946) (CodeTree.leaf 92171)) (CodeTree.branch (CodeTree.leaf 133127) (CodeTree.branch (CodeTree.leaf 1420) (CodeTree.leaf 2704))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 3206) (CodeTree.leaf 5767)) (CodeTree.branch (CodeTree.leaf 6532) (CodeTree.leaf 20503))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 25735) (CodeTree.leaf 33283)) (CodeTree.branch (CodeTree.leaf 40987) (CodeTree.leaf 42370)))) (CodeTree.leaf 20495)))) (CodeTree.leaf 30724)) (CodeTree.branch (CodeTree.leaf 2564) (CodeTree.leaf 10246))) (CodeTree.branch (CodeTree.leaf 1284) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51210) (CodeTree.branch (CodeTree.leaf 41606) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51333) (CodeTree.leaf 62722)) (CodeTree.branch (CodeTree.leaf 64003) (CodeTree.leaf 81944))) (CodeTree.leaf 133)))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1413) (CodeTree.leaf 10258)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5264) (CodeTree.leaf 12807)) (CodeTree.branch (CodeTree.leaf 46087) (CodeTree.leaf 51331))))) (CodeTree.branch (CodeTree.leaf 20494) (CodeTree.branch (CodeTree.leaf 3842) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 102410) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 84490) (CodeTree.leaf 122897)) (CodeTree.leaf 3846))) (CodeTree.leaf 3202)))))))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1286) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 652) (CodeTree.branch (CodeTree.leaf 1410) (CodeTree.branch (CodeTree.leaf 2567) (CodeTree.branch (CodeTree.leaf 772) (CodeTree.branch (CodeTree.leaf 8) (CodeTree.leaf 5122)))))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20492) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 12810) (CodeTree.leaf 15492)) (CodeTree.branch (CodeTree.leaf 82562) (CodeTree.branch (CodeTree.leaf 6530) (CodeTree.leaf 7689)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 7811) (CodeTree.leaf 10259)) (CodeTree.branch (CodeTree.leaf 15499) (CodeTree.leaf 20630))) (CodeTree.leaf 42246)))) (CodeTree.branch (CodeTree.leaf 2574) (CodeTree.leaf 7684))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15364) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 122885) (CodeTree.leaf 122896)) (CodeTree.leaf 5257)) (CodeTree.branch (CodeTree.leaf 15490) (CodeTree.leaf 20498))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23047) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 256004) (CodeTree.leaf 256007)) (CodeTree.branch (CodeTree.leaf 286722) (CodeTree.leaf 286729))) (CodeTree.leaf 777)) (CodeTree.leaf 258)) (CodeTree.leaf 11527))) (CodeTree.leaf 6406))) (CodeTree.leaf 770))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 46082) (CodeTree.branch (CodeTree.leaf 2690) (CodeTree.leaf 5762))) (CodeTree.leaf 25602))) (CodeTree.branch (CodeTree.leaf 644) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10253) (CodeTree.branch (CodeTree.leaf 1285) (CodeTree.leaf 5138))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23170) (CodeTree.leaf 84483)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30738) (CodeTree.leaf 30859)) (CodeTree.branch (CodeTree.leaf 128002) (CodeTree.branch (CodeTree.leaf 1418) (CodeTree.leaf 2584))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 3203) (CodeTree.leaf 5139)) (CodeTree.branch (CodeTree.leaf 5254) (CodeTree.leaf 5261))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 7694) (CodeTree.leaf 10370)) (CodeTree.branch (CodeTree.leaf 20501) (CodeTree.leaf 20626)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 41106) (CodeTree.leaf 51334)) (CodeTree.branch (CodeTree.leaf 61573) (CodeTree.leaf 66564))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 82566) (CodeTree.leaf 92163)) (CodeTree.branch (CodeTree.leaf 92292) (CodeTree.leaf 122889))))))) (CodeTree.branch (CodeTree.leaf 32) (CodeTree.leaf 12806))))))) (CodeTree.leaf 0)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 286726) (CodeTree.branch (CodeTree.leaf 1417) (CodeTree.leaf 1422))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2577) (CodeTree.leaf 2582)) (CodeTree.branch (CodeTree.leaf 3847) (CodeTree.leaf 5263)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 11529) (CodeTree.leaf 15501)) (CodeTree.branch (CodeTree.leaf 16002) (CodeTree.leaf 20616))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21251) (CodeTree.leaf 25734)) (CodeTree.branch (CodeTree.leaf 41111) (CodeTree.leaf 41610))))) (CodeTree.leaf 2571)) (CodeTree.branch (CodeTree.leaf 10262) (CodeTree.leaf 10380))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21126) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 46096) (CodeTree.leaf 61464)) (CodeTree.branch (CodeTree.leaf 71690) (CodeTree.leaf 81942))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 84489) (CodeTree.leaf 84491)) (CodeTree.branch (CodeTree.leaf 92169) (CodeTree.leaf 122904)))) (CodeTree.leaf 2563))) (CodeTree.leaf 20493))) (CodeTree.branch (CodeTree.leaf 647) (CodeTree.leaf 650))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 147) (CodeTree.branch (CodeTree.leaf 30725) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15369) (CodeTree.leaf 25609)) (CodeTree.branch (CodeTree.leaf 25730) (CodeTree.leaf 43528))))) (CodeTree.leaf 12802))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51209) (CodeTree.leaf 81940)) (CodeTree.branch (CodeTree.leaf 122894) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 123019) (CodeTree.leaf 164484)) (CodeTree.branch (CodeTree.leaf 166404) (CodeTree.leaf 174082))) (CodeTree.leaf 10885)))) (CodeTree.leaf 1294)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20496) (CodeTree.branch (CodeTree.leaf 23050) (CodeTree.leaf 92170))) (CodeTree.leaf 1296))) (CodeTree.leaf 25604)) (CodeTree.leaf 5126))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2562) (CodeTree.leaf 40980)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 12812) (CodeTree.leaf 20512)) (CodeTree.branch (CodeTree.leaf 21890) (CodeTree.leaf 25733))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30850) (CodeTree.leaf 30857)) (CodeTree.branch (CodeTree.leaf 46092) (CodeTree.leaf 51335)))) (CodeTree.branch (CodeTree.leaf 30727) (CodeTree.leaf 2696))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51212) (CodeTree.branch (CodeTree.leaf 776) (CodeTree.leaf 2578))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5763) (CodeTree.leaf 6403)) (CodeTree.branch (CodeTree.leaf 20620) (CodeTree.leaf 25607)))))) (CodeTree.leaf 642)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30722) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 12805) (CodeTree.leaf 15365)) (CodeTree.branch (CodeTree.leaf 46088) (CodeTree.branch (CodeTree.leaf 51214) (CodeTree.leaf 5142)))) (CodeTree.leaf 6402))) (CodeTree.leaf 1282)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 46084) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5125) (CodeTree.leaf 42243)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 46085) (CodeTree.leaf 66562)) (CodeTree.branch (CodeTree.leaf 92166) (CodeTree.branch (CodeTree.leaf 136) (CodeTree.leaf 653)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1922) (CodeTree.leaf 5259)) (CodeTree.branch (CodeTree.leaf 10376) (CodeTree.leaf 10381))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30851) (CodeTree.leaf 51216)) (CodeTree.branch (CodeTree.leaf 71685) (CodeTree.leaf 71686)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 83203) (CodeTree.leaf 87047)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 132) (CodeTree.leaf 2697)) (CodeTree.branch (CodeTree.leaf 10383) (CodeTree.leaf 11010)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15495) (CodeTree.leaf 20489)) (CodeTree.branch (CodeTree.leaf 20507) (CodeTree.leaf 23171))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 35848) (CodeTree.leaf 41105)) (CodeTree.branch (CodeTree.leaf 41605) (CodeTree.leaf 46210)))))) (CodeTree.leaf 51206))) (CodeTree.branch (CodeTree.leaf 10250) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 66567) (CodeTree.leaf 71689)) (CodeTree.branch (CodeTree.leaf 81952) (CodeTree.leaf 84488))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 87051) (CodeTree.leaf 92295)) (CodeTree.branch (CodeTree.leaf 143367) (CodeTree.leaf 143374)))) (CodeTree.leaf 645)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40977) (CodeTree.leaf 133122)) (CodeTree.leaf 2569))) (CodeTree.branch (CodeTree.leaf 10256) (CodeTree.branch (CodeTree.leaf 30723) (CodeTree.leaf 771)))))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2568) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51208) (CodeTree.branch (CodeTree.leaf 12808) (CodeTree.leaf 43523))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 46083) (CodeTree.branch (CodeTree.leaf 5258) (CodeTree.branch (CodeTree.leaf 5137) (CodeTree.leaf 11650)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30856) (CodeTree.leaf 42247)) (CodeTree.branch (CodeTree.leaf 42248) (CodeTree.leaf 102402))) (CodeTree.leaf 15374))))) (CodeTree.branch (CodeTree.leaf 20) (CodeTree.leaf 2570)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1287) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20624) (CodeTree.leaf 87044)) (CodeTree.leaf 25603))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 25612) (CodeTree.leaf 61456)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 286723) (CodeTree.leaf 260)) (CodeTree.leaf 1414)) (CodeTree.leaf 774)) (CodeTree.leaf 10244)) (CodeTree.branch (CodeTree.leaf 122886) (CodeTree.branch (CodeTree.leaf 12931) (CodeTree.leaf 30855)))))) (CodeTree.leaf 5128)) (CodeTree.branch (CodeTree.leaf 15366) (CodeTree.branch (CodeTree.leaf 12804) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40984) (CodeTree.leaf 92168)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2702) (CodeTree.leaf 3843)) (CodeTree.branch (CodeTree.leaf 5123) (CodeTree.leaf 10371)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15376) (CodeTree.leaf 15378)) (CodeTree.branch (CodeTree.leaf 17924) (CodeTree.leaf 25611))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 25615) (CodeTree.leaf 43650)) (CodeTree.branch (CodeTree.leaf 46093) (CodeTree.leaf 46211))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 92165) (CodeTree.leaf 102411)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1295) (CodeTree.leaf 1300)) (CodeTree.branch (CodeTree.leaf 1419) (CodeTree.leaf 2694)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2701) (CodeTree.leaf 5255)) (CodeTree.branch (CodeTree.leaf 7698) (CodeTree.leaf 7813))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 7816) (CodeTree.leaf 10263)) (CodeTree.branch (CodeTree.leaf 10267) (CodeTree.leaf 10272))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10382) (CodeTree.leaf 12814)) (CodeTree.branch (CodeTree.leaf 15497) (CodeTree.leaf 16643))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20632) (CodeTree.leaf 23051)) (CodeTree.branch (CodeTree.leaf 30737) (CodeTree.leaf 40978)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 41608) (CodeTree.leaf 46215)) (CodeTree.branch (CodeTree.leaf 51330) (CodeTree.leaf 66569))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 81937) (CodeTree.leaf 82567)) (CodeTree.branch (CodeTree.leaf 83207) (CodeTree.leaf 83210)))))))))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10252) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 84492) (CodeTree.leaf 92174)) (CodeTree.branch (CodeTree.leaf 112643) (CodeTree.leaf 122891))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 123022) (CodeTree.leaf 128006)) (CodeTree.branch (CodeTree.leaf 143364) (CodeTree.leaf 168964)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 655) (CodeTree.leaf 658)) (CodeTree.branch (CodeTree.leaf 780) (CodeTree.leaf 1297))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2581) (CodeTree.leaf 3330)) (CodeTree.branch (CodeTree.leaf 3972) (CodeTree.leaf 5768)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 6410) (CodeTree.leaf 7819)) (CodeTree.branch (CodeTree.leaf 8962) (CodeTree.leaf 10268))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10374) (CodeTree.leaf 11013)) (CodeTree.branch (CodeTree.leaf 12935) (CodeTree.leaf 20510)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20622) (CodeTree.leaf 20623)) (CodeTree.branch (CodeTree.leaf 21129) (CodeTree.leaf 21130))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21772) (CodeTree.leaf 23175)) (CodeTree.branch (CodeTree.leaf 30744) (CodeTree.leaf 30854)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 33284) (CodeTree.leaf 33289)) (CodeTree.branch (CodeTree.leaf 35972) (CodeTree.leaf 41112))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 41609) (CodeTree.leaf 41612)) (CodeTree.branch (CodeTree.leaf 42249) (CodeTree.leaf 42373))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51215) (CodeTree.leaf 51220)) (CodeTree.branch (CodeTree.leaf 56325) (CodeTree.leaf 56328))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 61472) (CodeTree.leaf 61581)) (CodeTree.branch (CodeTree.leaf 61583) (CodeTree.leaf 66566)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 71693) (CodeTree.leaf 81932)) (CodeTree.branch (CodeTree.leaf 81933) (CodeTree.leaf 82563))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 83205) (CodeTree.leaf 84494)) (CodeTree.branch (CodeTree.leaf 87049) (CodeTree.leaf 122902))))))) (CodeTree.branch (CodeTree.leaf 11523) (CodeTree.leaf 15372))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23043) (CodeTree.leaf 35842)) (CodeTree.leaf 42242)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5133) (CodeTree.leaf 51205)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 11525) (CodeTree.leaf 15493)) (CodeTree.branch (CodeTree.leaf 83204) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 123015) (CodeTree.leaf 123522)) (CodeTree.branch (CodeTree.leaf 124162) (CodeTree.leaf 128005))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 133125) (CodeTree.leaf 143369)) (CodeTree.branch (CodeTree.leaf 165124) (CodeTree.leaf 165127)))) (CodeTree.leaf 12809))))) (CodeTree.leaf 61446)) (CodeTree.leaf 1292)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20486) (CodeTree.leaf 20504)) (CodeTree.branch (CodeTree.leaf 21763) (CodeTree.leaf 61450))) (CodeTree.leaf 11522)) (CodeTree.branch (CodeTree.leaf 21762) (CodeTree.branch (CodeTree.leaf 10882) (CodeTree.branch (CodeTree.leaf 5131) (CodeTree.leaf 25610))))) (CodeTree.branch (CodeTree.leaf 20500) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10247) (CodeTree.leaf 10886)) (CodeTree.branch (CodeTree.leaf 61460) (CodeTree.leaf 71684))) (CodeTree.leaf 61452)) (CodeTree.leaf 51204)))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15362) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21125) (CodeTree.leaf 43525)) (CodeTree.branch (CodeTree.leaf 84486) (CodeTree.leaf 143366))) (CodeTree.leaf 41604)) (CodeTree.leaf 25608)) (CodeTree.leaf 5134))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15363) (CodeTree.branch (CodeTree.leaf 12930) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 166402) (CodeTree.leaf 168962)) (CodeTree.branch (CodeTree.leaf 245776) (CodeTree.leaf 250882))) (CodeTree.leaf 5135)) (CodeTree.leaf 6405)))) (CodeTree.branch (CodeTree.leaf 649) (CodeTree.leaf 71682))) (CodeTree.branch (CodeTree.leaf 5124) (CodeTree.leaf 5140))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5127) (CodeTree.branch (CodeTree.leaf 5253) (CodeTree.leaf 10257))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40975) (CodeTree.leaf 46089)) (CodeTree.branch (CodeTree.leaf 46094) (CodeTree.branch (CodeTree.leaf 5765) (CodeTree.leaf 10379)))) (CodeTree.leaf 23048))) (CodeTree.leaf 18))))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 646) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 61444) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21769) (CodeTree.leaf 40970)) (CodeTree.branch (CodeTree.leaf 41110) (CodeTree.leaf 61455))) (CodeTree.leaf 773)) (CodeTree.leaf 1283))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40972) (CodeTree.leaf 40974)) (CodeTree.leaf 1412)) (CodeTree.leaf 20506))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2565) (CodeTree.leaf 5129)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 61577) (CodeTree.leaf 71687)) (CodeTree.leaf 140)) (CodeTree.leaf 1411)) (CodeTree.leaf 12803))) (CodeTree.leaf 10248)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 25605) (CodeTree.branch (CodeTree.leaf 5250) (CodeTree.leaf 30852))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 87042) (CodeTree.branch (CodeTree.leaf 21765) (CodeTree.leaf 35846))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40992) (CodeTree.leaf 102408)) (CodeTree.leaf 654)))) (CodeTree.branch (CodeTree.leaf 61442) (CodeTree.leaf 61448))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 11524) (CodeTree.branch (CodeTree.leaf 40986) (CodeTree.branch (CodeTree.leaf 20502) (CodeTree.leaf 30736)))) (CodeTree.leaf 648))) (CodeTree.branch (CodeTree.leaf 30726) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 84482) (CodeTree.leaf 30729)) (CodeTree.leaf 11526)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 84484) (CodeTree.branch (CodeTree.leaf 11528) (CodeTree.leaf 61575))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 82564) (CodeTree.leaf 87048)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1293) (CodeTree.leaf 1298)) (CodeTree.branch (CodeTree.leaf 2695) (CodeTree.leaf 2699)))))) (CodeTree.leaf 1290)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5262) (CodeTree.leaf 6407)) (CodeTree.branch (CodeTree.leaf 7690) (CodeTree.leaf 7814))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15371) (CodeTree.leaf 61458)) (CodeTree.branch (CodeTree.leaf 64002) (CodeTree.leaf 66563)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 87050) (CodeTree.branch (CodeTree.leaf 5890) (CodeTree.leaf 6531))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10375) (CodeTree.leaf 10390)) (CodeTree.branch (CodeTree.leaf 12811) (CodeTree.leaf 12933)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20484) (CodeTree.leaf 20499)) (CodeTree.branch (CodeTree.leaf 21250) (CodeTree.leaf 21891))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 25613) (CodeTree.leaf 30735)) (CodeTree.branch (CodeTree.leaf 40968) (CodeTree.leaf 40976)))))) (CodeTree.leaf 643)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40983) (CodeTree.leaf 41101)) (CodeTree.branch (CodeTree.leaf 46091) (CodeTree.leaf 56323))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 61572) (CodeTree.leaf 61576)) (CodeTree.branch (CodeTree.leaf 66565) (CodeTree.leaf 83208)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 87172) (CodeTree.leaf 102414)) (CodeTree.branch (CodeTree.leaf 122882) (CodeTree.leaf 122895))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 125442) (CodeTree.leaf 128004)) (CodeTree.branch (CodeTree.leaf 133123) (CodeTree.leaf 133126))))) (CodeTree.branch (CodeTree.leaf 135) (CodeTree.leaf 1289))) (CodeTree.leaf 46086))) (CodeTree.branch (CodeTree.leaf 30728) (CodeTree.branch (CodeTree.leaf 20490) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51203) (CodeTree.leaf 61453)) (CodeTree.branch (CodeTree.leaf 5260) (CodeTree.leaf 10251)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 41603) (CodeTree.leaf 61447)) (CodeTree.branch (CodeTree.leaf 102406) (CodeTree.branch (CodeTree.leaf 2698) (CodeTree.leaf 20625)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21127) (CodeTree.leaf 21767)) (CodeTree.branch (CodeTree.leaf 102405) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 266242) (CodeTree.branch (CodeTree.leaf 256002) (CodeTree.leaf 131))) (CodeTree.leaf 775)))) (CodeTree.leaf 30730))) (CodeTree.branch (CodeTree.leaf 43524) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1291) (CodeTree.leaf 2693)) (CodeTree.branch (CodeTree.leaf 5144) (CodeTree.leaf 5146))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 17922) (CodeTree.leaf 92164)) (CodeTree.leaf 20488)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2580) (CodeTree.leaf 10883)) (CodeTree.branch (CodeTree.leaf 21768) (CodeTree.leaf 33282)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5251) (CodeTree.leaf 7685)) (CodeTree.branch (CodeTree.leaf 15491) (CodeTree.leaf 25614))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30853) (CodeTree.leaf 102412)) (CodeTree.branch (CodeTree.leaf 122900) (CodeTree.leaf 143362)))) (CodeTree.leaf 30732))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2700) (CodeTree.leaf 10373)) (CodeTree.branch (CodeTree.leaf 10887) (CodeTree.leaf 16642))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20487) (CodeTree.leaf 43534)) (CodeTree.branch (CodeTree.leaf 46212) (CodeTree.leaf 83206)))) (CodeTree.leaf 2692)) (CodeTree.branch (CodeTree.leaf 10884) (CodeTree.branch (CodeTree.leaf 5764) (CodeTree.leaf 7688)))) (CodeTree.leaf 23044)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5136) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23045) (CodeTree.leaf 15367)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2691) (CodeTree.leaf 7810)) (CodeTree.branch (CodeTree.leaf 20621) (CodeTree.leaf 51207))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 61451) (CodeTree.leaf 102404)) (CodeTree.branch (CodeTree.leaf 122884) (CodeTree.leaf 122892))) (CodeTree.leaf 14)) (CodeTree.branch (CodeTree.leaf 61445) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 122898) (CodeTree.branch (CodeTree.leaf 84487) (CodeTree.leaf 1415))) (CodeTree.leaf 7683)))))) (CodeTree.branch (CodeTree.leaf 5130) (CodeTree.branch (CodeTree.leaf 10254) (CodeTree.branch (CodeTree.leaf 7686) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10249) (CodeTree.leaf 71683)) (CodeTree.leaf 43526))))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1288) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20497) (CodeTree.leaf 83202)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10385) (CodeTree.leaf 35844)) (CodeTree.branch (CodeTree.leaf 51332) (CodeTree.leaf 61449)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 6408) (CodeTree.leaf 10372)) (CodeTree.branch (CodeTree.leaf 10377) (CodeTree.leaf 10888))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 11530) (CodeTree.leaf 15496)) (CodeTree.branch (CodeTree.leaf 20491) (CodeTree.leaf 21770)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23052) (CodeTree.leaf 35845)) (CodeTree.branch (CodeTree.leaf 43529) (CodeTree.leaf 61443))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 71688) (CodeTree.leaf 102407)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5265) (CodeTree.leaf 7692)) (CodeTree.branch (CodeTree.leaf 12936) (CodeTree.leaf 15494)))))))) (CodeTree.leaf 2572)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 17926) (CodeTree.leaf 20631)) (CodeTree.branch (CodeTree.leaf 23054) (CodeTree.leaf 23172))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 25736) (CodeTree.leaf 28162)) (CodeTree.branch (CodeTree.leaf 43532) (CodeTree.leaf 51336)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 56322) (CodeTree.leaf 61457)) (CodeTree.branch (CodeTree.leaf 61582) (CodeTree.leaf 64004))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 71811) (CodeTree.leaf 87052)) (CodeTree.branch (CodeTree.leaf 102535) (CodeTree.leaf 122890))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 778) (CodeTree.leaf 1421)) (CodeTree.branch (CodeTree.leaf 2575) (CodeTree.leaf 2586))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 3845) (CodeTree.leaf 11531)) (CodeTree.branch (CodeTree.leaf 11651) (CodeTree.leaf 11652)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 12815) (CodeTree.leaf 12934)) (CodeTree.branch (CodeTree.leaf 18053) (CodeTree.leaf 20618))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21892) (CodeTree.leaf 23173)) (CodeTree.branch (CodeTree.leaf 25738) (CodeTree.leaf 30740))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 32003) (CodeTree.leaf 35847)) (CodeTree.branch (CodeTree.leaf 41100) (CodeTree.leaf 43651))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 43653) (CodeTree.leaf 53762)) (CodeTree.branch (CodeTree.leaf 66568) (CodeTree.leaf 71694)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 81935) (CodeTree.leaf 82568)) (CodeTree.branch (CodeTree.leaf 92167) (CodeTree.leaf 128003))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 153602) (CodeTree.branch (CodeTree.leaf 4) (CodeTree.leaf 167))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1923) (CodeTree.leaf 2705)) (CodeTree.branch (CodeTree.leaf 2818) (CodeTree.leaf 3971)))))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 3974) (CodeTree.leaf 5143)) (CodeTree.branch (CodeTree.leaf 5266) (CodeTree.leaf 5268))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5269) (CodeTree.leaf 5270)) (CodeTree.branch (CodeTree.leaf 6409) (CodeTree.leaf 6536)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 7691) (CodeTree.leaf 7693)) (CodeTree.branch (CodeTree.leaf 7696) (CodeTree.leaf 7699))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 7820) (CodeTree.leaf 8964)) (CodeTree.branch (CodeTree.leaf 10261) (CodeTree.leaf 10270))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10396) (CodeTree.leaf 10889)) (CodeTree.branch (CodeTree.leaf 10890) (CodeTree.leaf 11656))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 12813) (CodeTree.leaf 12816)) (CodeTree.branch (CodeTree.leaf 12940) (CodeTree.leaf 14082)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15375) (CodeTree.leaf 15505)) (CodeTree.branch (CodeTree.leaf 20485) (CodeTree.leaf 21131))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21253) (CodeTree.leaf 21771)) (CodeTree.branch (CodeTree.leaf 21893) (CodeTree.leaf 26882)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 28163) (CodeTree.leaf 28168)) (CodeTree.branch (CodeTree.leaf 30741) (CodeTree.leaf 30742))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30748) (CodeTree.leaf 30858)) (CodeTree.branch (CodeTree.leaf 31362) (CodeTree.leaf 31363)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 33286) (CodeTree.leaf 33290)) (CodeTree.branch (CodeTree.leaf 35850) (CodeTree.leaf 35852))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 35853) (CodeTree.leaf 42252)) (CodeTree.branch (CodeTree.leaf 42253) (CodeTree.leaf 42254))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 43533) (CodeTree.leaf 43536)) (CodeTree.branch (CodeTree.leaf 43652) (CodeTree.leaf 48648))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51224) (CodeTree.leaf 56324)) (CodeTree.branch (CodeTree.leaf 61574) (CodeTree.leaf 62724)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 71691) (CodeTree.leaf 71692)) (CodeTree.branch (CodeTree.leaf 81934) (CodeTree.leaf 82565))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 83209) (CodeTree.leaf 83211)) (CodeTree.branch (CodeTree.leaf 83212) (CodeTree.leaf 83214))))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 87054) (CodeTree.leaf 92172)) (CodeTree.branch (CodeTree.leaf 102413) (CodeTree.leaf 102420))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 122893) (CodeTree.leaf 123021)) (CodeTree.branch (CodeTree.leaf 133130) (CodeTree.leaf 143365)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 143492) (CodeTree.leaf 166406)) (CodeTree.branch (CodeTree.leaf 166407) (CodeTree.leaf 168967))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 168970) (CodeTree.leaf 168972)) (CodeTree.branch (CodeTree.leaf 174084) (CodeTree.leaf 174091))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 184331) (CodeTree.leaf 184334)) (CodeTree.branch (CodeTree.leaf 204811) (CodeTree.leaf 245764))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 245778) (CodeTree.leaf 245780)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 660) (CodeTree.leaf 779)) (CodeTree.branch (CodeTree.leaf 1301) (CodeTree.leaf 1302))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1424) (CodeTree.leaf 1425)) (CodeTree.branch (CodeTree.leaf 1924) (CodeTree.leaf 1926))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2706) (CodeTree.leaf 2708)) (CodeTree.branch (CodeTree.leaf 3205) (CodeTree.leaf 3208)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 3332) (CodeTree.leaf 3849)) (CodeTree.branch (CodeTree.leaf 3850) (CodeTree.leaf 5145))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5152) (CodeTree.leaf 5892)) (CodeTree.branch (CodeTree.leaf 6412) (CodeTree.leaf 6414))))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 6533) (CodeTree.leaf 6534)) (CodeTree.branch (CodeTree.leaf 7042) (CodeTree.leaf 7704))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 8322) (CodeTree.leaf 8963)) (CodeTree.branch (CodeTree.leaf 8965) (CodeTree.leaf 10242)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10265) (CodeTree.leaf 10393)) (CodeTree.branch (CodeTree.leaf 10891) (CodeTree.leaf 11011))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 11012) (CodeTree.leaf 11653)) (CodeTree.branch (CodeTree.leaf 11654) (CodeTree.leaf 12938))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 14083) (CodeTree.leaf 15377)) (CodeTree.branch (CodeTree.leaf 15379) (CodeTree.leaf 15380))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15384) (CodeTree.leaf 15500)) (CodeTree.branch (CodeTree.leaf 15502) (CodeTree.leaf 17927)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20613) (CodeTree.leaf 20627)) (CodeTree.branch (CodeTree.leaf 20635) (CodeTree.leaf 21252))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23055) (CodeTree.leaf 23056)) (CodeTree.branch (CodeTree.leaf 23067) (CodeTree.leaf 23174)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 24323) (CodeTree.leaf 24327)) (CodeTree.branch (CodeTree.leaf 25617) (CodeTree.leaf 25618))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 25743) (CodeTree.leaf 26242)) (CodeTree.branch (CodeTree.leaf 26246) (CodeTree.leaf 26884)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 28164) (CodeTree.leaf 30739)) (CodeTree.branch (CodeTree.leaf 30861) (CodeTree.leaf 30863))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30865) (CodeTree.leaf 31364)) (CodeTree.branch (CodeTree.leaf 32004) (CodeTree.leaf 33285))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 33288) (CodeTree.leaf 35849)) (CodeTree.branch (CodeTree.leaf 35970) (CodeTree.leaf 40971))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40990) (CodeTree.leaf 40993)) (CodeTree.branch (CodeTree.leaf 42371) (CodeTree.leaf 43531)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 43535) (CodeTree.leaf 43539)) (CodeTree.branch (CodeTree.leaf 46098) (CodeTree.leaf 46213))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 46216) (CodeTree.leaf 47362)) (CodeTree.branch (CodeTree.leaf 48642) (CodeTree.leaf 51338)))))))))) (CodeTree.leaf 7682)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21766) (CodeTree.leaf 61454)) (CodeTree.leaf 43522)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40973) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51842) (CodeTree.leaf 61462)) (CodeTree.branch (CodeTree.leaf 61468) (CodeTree.leaf 62082))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 62084) (CodeTree.leaf 62088)) (CodeTree.branch (CodeTree.leaf 62723) (CodeTree.leaf 62728)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 66570) (CodeTree.leaf 71812)) (CodeTree.branch (CodeTree.leaf 76802) (CodeTree.leaf 82570))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 82690) (CodeTree.leaf 84485)) (CodeTree.branch (CodeTree.leaf 87045) (CodeTree.leaf 87053))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 87055) (CodeTree.leaf 87056)) (CodeTree.branch (CodeTree.leaf 92182) (CodeTree.leaf 97283))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 103682) (CodeTree.leaf 104962)) (CodeTree.branch (CodeTree.leaf 104964) (CodeTree.leaf 107522)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 112646) (CodeTree.leaf 112649)) (CodeTree.branch (CodeTree.leaf 124163) (CodeTree.leaf 125443))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 125446) (CodeTree.leaf 128007)) (CodeTree.branch (CodeTree.leaf 143370) (CodeTree.leaf 163866)))))) (CodeTree.leaf 10245))) (CodeTree.leaf 6404)) (CodeTree.branch (CodeTree.leaf 10264) (CodeTree.leaf 21124)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5256) (CodeTree.leaf 46090)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 12932) (CodeTree.leaf 25731)) (CodeTree.branch (CodeTree.leaf 25732) (CodeTree.leaf 102416)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 122888) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 165122) (CodeTree.leaf 165126)) (CodeTree.branch (CodeTree.leaf 166405) (CodeTree.leaf 168971))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 168974) (CodeTree.leaf 174088)) (CodeTree.branch (CodeTree.leaf 174092) (CodeTree.leaf 184330)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 184332) (CodeTree.leaf 204804)) (CodeTree.branch (CodeTree.leaf 204810) (CodeTree.leaf 204814))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 204816) (CodeTree.leaf 225283)) (CodeTree.branch (CodeTree.leaf 245772) (CodeTree.leaf 245774))))) (CodeTree.leaf 3204))) (CodeTree.leaf 30733)) (CodeTree.leaf 42244))) (CodeTree.branch (CodeTree.leaf 21122) (CodeTree.leaf 163))) (CodeTree.leaf 5132)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10266) (CodeTree.leaf 41602)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1416) (CodeTree.leaf 51211)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 43530) (CodeTree.leaf 61579)) (CodeTree.branch (CodeTree.leaf 92162) (CodeTree.branch (CodeTree.leaf 10386) (CodeTree.leaf 15373)))))) (CodeTree.branch (CodeTree.leaf 21764) (CodeTree.leaf 51202))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23049) (CodeTree.leaf 30731)) (CodeTree.branch (CodeTree.leaf 40982) (CodeTree.leaf 41607))) (CodeTree.leaf 10255)) (CodeTree.branch (CodeTree.leaf 10384) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 42250) (CodeTree.leaf 51213)) (CodeTree.leaf 2573)))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5252) (CodeTree.branch (CodeTree.leaf 10378) (CodeTree.leaf 35843))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 43527) (CodeTree.leaf 87043)) (CodeTree.branch (CodeTree.leaf 87046) (CodeTree.branch (CodeTree.leaf 133124) (CodeTree.leaf 5766)))))) (CodeTree.branch (CodeTree.leaf 2576) (CodeTree.leaf 15368))))))))))
private def bits : ℕ := 1323330631258780121472020024534865496245126855641879843608139209318556486813711379057833085261592264096467291338188113366033421495478222546792650914943802006876789640649632465462674802207515172767230233373635112266152583526016244266193509082648740773531930396953484010736979965093447123495449684986006761202633303779072172335222197405637314353191324340440783960746274822241978758165225831854477894695101833545797109572981767184059879383066106105973504644833135905160507083520382695804912754160212709265926020055562668339769046609626636920772101591120123246692770606532831175351455735342368974444724416435513009383273544243289987429015531896296122438565283893806931392720357113684132599703260383534168465581967435262001960330879071763462398558525872575030478812896882269624467545236050517319992250191872309467277081163643504551922259351090637013779959684979431920919766011226774959159388724632886230950993080606240320467964475286398664051777108871852180381708492488106275540891058317351906176173130377394940395219348163249989110131208672768705344959008552283454214441042794047043444392589782003363575247009292611047346416620328466627813475265750794805398633676559034456011666679212719301638349008863240898439660317500221266298960327396358679371010265357652810697591259555152037629816241605469144190549921278015339446187254137526251823566998614572749419589880814708479229294139315240935777446243365770774228881137578652817102511884142442287078999235824485465454494000168029743554094628556713080598754667048589505206224574649141625024944586513951747567263960348880612279786679671316276054498780167460594203651021681820396780552203874253155210355829000994111927431430906159870798444539866327874546639166331076218972858771793342344847403260754599864932015944567045086593656169651828057946982687174040146477805775937479149713979366507974946582746631284494755686380267619845621357965774726498626523838191155655102669569982286710018754330769896219430780275997769788851826943212592929576738140046724639919863725391618520618282048480979497363964581054632467441703737951198906524588907683742921471889019191646128396391482522132397067973848630292617695294830800808471687583925807633859297989923110723877223227190380248778400261068559349866489863544678758747718505081429981557032949366967330473830388062814995603508046246674846356700558961035376333762890355279092357798362384458057935588415327136934148876263595102951771538407552213029006692480183436872846257160323278035378278516931108693056049790842766979611845506077871793737844879534600544420206135587684438404075033158896832533023406661460634487523469773473069980547214596852931320348228906324303295474339376093426126308812120793518680208034867861054600436737487341635122597745532390369527423222996768508407071558700025118907135436212742933408639306588449825176431698423697028301340234598946378442579628091138114776741844566896361810399048076810016575609429893442104820562338872401135306679509999009472629043476281564277785231711079989977763607270215362690924362712969170755593258172160974581893915422946058373967075146957760023063829645005992911024061043087039420629351189355235939047870520206529261086096932943620290256240443285484191849546741113235843443655053303061643938355304853935484904037653960575402867065180798458216898407765680374894456200247374310741283157608048573280161155032364707243673377830637412715489899707131700008201799389712340189160447501334879311922748372804956214197532807191381271227691584805256521045065583468730680074093824354013943872612980788224654530806052489712165065126112002477401548519712565596743618293715398053390972816327307946662535413292925052201257722220497054462769909046030459407432578950657576583967032386836777589867316755450858913465018289634714347425376740272536219407031871119736973486690829011916593370517175818381726536089814778824125080325593418496079928458102016767278815941550895859311091250871973226285657650252264788033488103760018866795899323562834868290307900647921036579043221494274532544162292120045768002395832938608808162205439326505550458152488185920638801144404001963491786109355668074235205139031867189805732103223332331833110119301032831550639250245067311272320701059734521632623973973716468137012894318736176347515588092056520519854340376748270745518811118857894489733379993922216123342862846489581564448381588511199250774103768672598299257983114845316463839388526070365971381908685635808428287828342369668510146642939748727421868176095448579250731956982874164028079015313714828748432974581688282825939212524755314503009607694588999070874786718215635540

set_option profiler true in
theorem decodeSome : (parse book 256 bits).isSome = true := by decide +kernel
set_option profiler true in
theorem decodeRestZero :
    (match parse book 256 bits with
      | none => false
      | some (_, rest) => Nat.beq rest 0) = true := by decide +kernel
end Erdos1052GammaIntervalDecodeProfile
#print axioms Erdos1052GammaIntervalDecodeProfile.decodeSome
#print axioms Erdos1052GammaIntervalDecodeProfile.decodeRestZero
/- END GammaIntervalDecodeProfiles.leanpart -/

/- BEGIN GammaIntervalUnpackedChunkProfile.leanpart -/
namespace Erdos1052GammaIntervalUnpackedProfile
open Erdos1052GammaIntervalEncoded4096
open Erdos1052Sole3FiveOddCertificate (Ctx St)
open Certificate
private def factors : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,53,47,59,79,61,97,73,67,83,71,113,107,131,89,151,101,103,167,109,127,157,173,163,139,149,181,211,283,137,197,313,269,223,233,179,191,281,229,227,271,563,199,251,277,239,193,307,379,317,241,293,373,311,331,257,367,347,349,409,821,419,337,509,449,401,389,677,383,647,557,541,443,709,263,457,467,421,479,569,941,397,487,353,491,359,653,673,503,829,577,761,619,431,839,1013,641,751,683,463,1187,461,1877,631,743,439,1129,433,739,1289,719,997,1123,1571,887,1063,857,991,1681,1033,547,983,2153,607,661,659,3529,523,1153,2633,521,499,919,593,1201,643,617,1777,1171,1151,937,1447,1607,1109,3149,1091,1237,1051,1021,1493,859,1823,773,1367,1319,2543,1307,1223,1103,1381,1867,947,3571,571,1087,1499,811,1733,971,883,877,1277,10909,1009,3361,787,1321,587,809,733,769,613,853,967,1543,1019,2099,863,2551,1931,1531,2137,5669,1987,2609,4603,3779,1511,7949,1031,1283,701,1451,1423,2011,2053,4591,11071,2683,827,3391,599,3137,2531,2503,1097,4889,1567,3557,1811,1789,4241,5051,7817,2969,2017,727,1723,1399,1217,1213,5969,3673,4507,881,1721,7247,6101,3023,7829,9403,6199,3299,5059,2207,3931,1483,3079,1627,3869,2251,11183,1453,2111,2113,1409,1487,2579,2389,2887,2351,911,2339,3109,1889,1093,1609,2803,1429,1901,2789,13841,2287,2663,601,2357,1373,1693,2341,3389,929,1873,1291,1847,2213,1667,7741,1747,2267,2081,2293,10357,8321,4253,7213,1783,1549,3067,3623,823,2953,6571,3271,1663,1061,5003,3163,2677,1621,5197,953,46141,3569,4271,3019,1601,1699,6089,2069,3517,6091,9007,2699,1999,2767,2437,2939,37831,1933,4219,2243,5693,1117,10993,4987,2971,5371,8629,5879,4217,2617,3889,4999,6229,17957,104347,1583,6689,16381,6971,12899,10331,1973,4243,14639,5237,6113,797,3313,2273,8123,2749,1039,9263,1361,1669,1951,6803,1759,2027,20333,10513,2129,4817,1523,3727,3127,29959,12619,6599,10939,2269,2879,3259,9857,757,9901,12241,5623,6197,3461,2063,1279,17359,2963,14387,9173,12659,5527,5671,2707,7193,3701,7349,12433,11251,4723,977,8297,1801,2477,3631,17291,3037,3929,7129,2447,3217,10159,2689,7879,8737,2801,7681,2161,3089,1697,5923,3511,6827,5737,19801,8627,72313,2473,106397,1439,9377,77863,2659,15083,6361,10867,15131,32233,1259,12809,2837,19991,4289,70901,2237,14327,691,1249,3767,1297,5779,7237,110023,6247,1597,11887,2309,3181,10691,2671,6563,4423,4099,1741,22577,12907,22739,3671,1753,6133,3257,4871,3677,6427,1303,8467,2687,6421,8233,5987,2621,7559,39503,4993,3301,1979,3119,6869,8501,9167,3541,3307,11701,4937,5351,4049,3911,15661,1997,907,2777,7591,3011,3499,1301,6451,3659,3547,13381,1181,9001,3877,9949,16693,1163,15349,6131,1229,4307,8923,6397,1613,1831,3329,4327,40591,3919,9293,3539,1553,8941,33601,23879,21407,36857,2297,13043,12347,3583,31883,1709,12757,6221,2039,20323,1879,102061,2029,3373,20897,3469,14447,40993,64811,16649,25799,5113,4451,93179,28627,439063,9241,71719,1427,3167,725723,241807,958289,513053,13291,326449,90703,196579,1027003,197341,18041,20921,24169,8221,40357,255847,80513,468371,17729,519427,65437,58439,258443,24109,18583,857419,92369,75937,33773,127033,66587,2861,42821,6277,210437,3719,5483,50459,11633,596707,43661,159407,23227,58741,107881,2372141,36979,2851,212671,3821,2393,25097,9967,13729,114769,72053,194309,194989,27617,5701,9619,11351,421559,12449,402559,10243,32203,18719,577007,559201,716173,122011,107057,22073,35107,9479,9133,4691,3457,4001,50423,8831,8363,21841,149867,66499,28867,53173,8237,4159,303529,28961,13217,5023,7013,99497,5399,172969,4597,4877,5179,55813,7481,7057,60737,27103,5647,85037,48341,45659,13199,58549,97973,7151,8677,27239,39779,41687,125743,213589,8669,6163,1433,30829,7937,26849,700751,44843,2311333,31013,1389587,16349,14633,1657,16139,386303,172259,7187,196171,195281,9719,47387,145687,6343,113089,287801,4127,598487,1579051,390211,76283,6389,59567,4261,114901,267727,1871447,1861,117353,8107219,11621,13093,77617,16223,16883,4673,23917,4153,16069,4951,10139,11813,18427,12437,76387,11003,21227,4991303,13187,3041,5147,3559,82699,101483,287219,472541,17837,32423,2557,66697,3169,11321,752299,704303,25939,8017,3463,22147,236507,227569,2719,3881,12697,4909,78191,348731,9791,280373,7867,38639,3229,24337,184879,21997,5119,96289,51839,1801913,135617,2203,30097,141443,28031,16067,16799,24413,12823,6521,9811,20359,234463,15443,1212121,46489,18379,63391,15551,188273,230353,20879,2927,7669,51349,104119,24181,2239,3851,4621,28771,382253,9461,13963,29851,24821,12037,88747,19571,3413,13619,28591,26489,36709,9199,50817757,8009,7811,3643,38651,39181,6733,77471,10333,8821,2087,55243,65269,1185697,14891,19301,446123,2833,2684611,10133,28597,75917,73061,79159,4561,426193,11347909,93893,15991,18401,12868027,18947,6761,1913,17609,2198003,675187,127597,523793,55163,22613,182803,80527,99089,145177,11393,4457,24023,42643,74887,6011,1076297,72221,544171,177091,4643,2417,73523,70667,173267,11437,80447,13171,49739,147229,332467,13789,288853,42509,47857,182239,7333,38327,78203,2207017,9029,14009,3251,25469,80683,6607,198571,9721,26561,10009,2347,15601,7351,21157,7759,16603,2549,10663,8219,23537,21023,72953,6857,38047,4363,3923,5309,158017,80909,1742249,1457419,56671,378823,2539,4441,245899,35797,11119,2819,180751,96527,3433,623221,27793,122131,64717,29423,16451,117731,38449,42461,11959,182027,5107,10837,2383,7877,4549,47293,170123,36319,43013,20549,89491,3761,41243,27917,5087,3847,3833,13553,94613,24419,3798107,208213,224131,134339,387853,3331,13177,606311,118799,2741,6313,47148307,4463,8329,29153,8089,11471,3527,35879,73277,19717,16561,892439,156371,32839,6203,1430279,119653,284413,89273,3337777,4337,9103,4073,7019,15173,26189,11069,207497,5749,11597,4733,207811,8273,10937,89527,44101,27138301,19458107,2617067,18713,3175591,13367,3623821,13331,244753,4177,81071,537001,99793,12683863,21304891,40801,6299,1279661,2467,15277,1312093,816401,24671,10321,361223,40093,8263,153269,78157,201491,14281,16763,11681,12917,10949,60337,30011,8707,18517,28069,12301,9277,303469,6961,17231,10979,11987,292661,17387,84463,2441,59729,37783,453571,22201,9497,7253,376793,372943,923453,32141,58271,6959,3061,7069,13997,225263,1029481,32299,1811683,26227,191071,254489,211969,1192417,31469,13261,370571,15331,1049,211663,5813,1238771,1457891,11467,8191,195479,41947,23563,51169,400739,4447,13691,245591,100769,20399,4481,6997057,15731,125107,150779,317197,9349,16703,4229,38279,8039,12539,54979,81343,554923,2481851,27449,5689,16273,1619,54101,9281,24077,58733,9551,9623,94837,37699,9109,116969,5233,65899,7181,11093,35747,12997,30029,2600453,3863,40063,5939,4013,158129,27647,68389,10099,7517,44917,39241,2131,146743,4799,43711,9817,36793,109537,19379,34883,18587,3359,2141,11047,22699,36307,1559,18131,14411,4021,24421,17539,13207,14057,199877,18223,9787,196663,49789,3739,13921,19813,57571,108803,41759,354479,104311,13667,194101,1833157,4099517,172517,4679,81841,20509,2843,19501,26177,15451,41357,597187,93103,38377,31387,102533,16453,1074299,192601,34231,3491,2784871,77659,3253,29311,7331,3449,115259,4651,5639,79433,66467,426311,6529,1564363,21613,69557,6151,44273,2377,245527,49787,155377,28979,10501,130469,19237,186859,17093,36973,30431,2658203,34651,3733,2647,4057,18371,8563,8927,7703,9907,111871,14533,6493,95189,2472227,8311,92683,50441,3917,2371,3386857,1238921,14549,4903,56210591,2116651,38611,198277,22367,4259,36877,8389,42043,38543,426077,25747,49363,31019,21323,1090613,2065429,152791,30931,7873,2423,24229,33127,26021,3607,5867,63421,12979,55667,136739,26683,13613,242483,40693,26017,10667,53693,21937,21433,142591,111577,40177,33391,100361,14081,6047,2143,29297,10337,32309,188983,4339,22937,75781,220543,16937,86263,22973,3691,19997,10223,4201,29759,13931,9851,1489,83857,58099,109609,9689,305593,143999,39341,357083,888157,142433,101627,434459,10643483,12479,62539,58073,524047,19427,245983,42403,3209,7951,12161,15347,553193,30089,4397,1143193,16447,36947,44179,379087,44089,46811,148303,9431,473953,76949,118163,1471,57367,52009,25147,14983,26893,14369,6547,6271,93239,12713,10589,59671,5591,14759,53549,5081,19609,25573,59159,181943,39239,747463,29287,7477,273181,6841,28123,139267,35363,12373,66089,580529,62299,6791,100999,136751,58189,37139,1671437,2209853,1481,7121,21193,2711,2221,50129,6793,273929,64927,23869,3343,597781,139949,22093,585551,47059,43133,172607,8779,109819,3581,56053,107981,3637,24989,70373,9397,21821,5171,443867,3221,35023,67189,723263,317771,22921,1396819,14879,6577,727241,8623,21061,4973,89519,12959,173431,3518413,495589,26627,7757,12022303,5416303,2441809,543637,304961,14946797,5347,224633,160639,629143,94021,165367,5857,25943,12391,1993,16103,12263,14767,11131,188677,100343,6691,26993,4513,4297,159779,113279,757291,8243,5839,504677,10079,94151,27739,92639,17431,8269,12071,9437,55949,9283,6217,36017,12473,12569,51353,16477,5413,188311,5431,15439,4027,17389,12547,4493,95723,421501,33721,39521,24767,2399,6121,40699,6553,7541,37379,5437,4919,79697,4129,6863,89293,6673,22159,7027,24517,72481,36313,13469,12583,48299,2797,9539,267199,114599,126547,112691,6373,18553,23081,8819,2521,26879,116141,109097,17191,14713,34513,14813,31271,290141,5333,158663,2601817,264553,816691,2083,169843,5573471,13241,19447,54181,8807,17317,7699,5717,37199,2729,6269,64279,64499,14071,1025029,440651,420191,342569,130769,38851,12781,189353,21871,334861,11927,7657613,560137,32801,5827,10889,51203,71261,162709,927541,7547,12853,857431,1104119,22079,389927,175811,600239,55889,134047,1700269,37633,6581,41491,54367,5303,8641,53149,104971,27953,129527,67559,20231,15541,8069,1949,49823,53197,3203,7489,69539,22109,9209,115553,64301,24907,3001,163811,68743,121351,36187,1069,25037,35753,2731,5507,1871,4091,102539,28547,401839,41941,987809,235747,39047,5323,28409,406037,223759,665747,2167519,3467,6829,5903,1046849,9679,23549,140831,18217,29429,28163,594899,11833,74959,22441,219649,6653,8429,43499,22247,5443,10487,18521,40361,5279,12829,8377,784313,5227,193811,3943,225629,6737,81749,224629,15497,44483,167329,42293,281033,373777,10399,4759,181609,17747,3947,2713,8837,43607,58693,134867,8521,20357,1459,2179,6659,618757,3769,632447,29473,98143,250673,14783,33613,8419,5189,2693]
private def x40 : List ℕ := [8807,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y40 : List ℕ := [9397,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def holes : List (List ℕ × List ℕ × ℕ) := []
private def cert : Certificate := (b (w 2562 (b u (d (w 1283 (b u (w 25604 (b u (d (w 18 (b (w 5126 (b u (w 71682 (b (w 20 (b u (w 10248 (b u (d (d (w 1286 (b (d (w 5131 (b (t [646,1284,2576] 0) (t [644,1296,0,15369,15369] 0)))) (t [656,1290,0,5131,11522] 0))))))))) (w 20 (b (w 61448 (b u (w 10248 (b (w 1282 (b u (w 642 (b u (w 25602 (b u (w 87044 (b u (w 2566 (b u (w 46084 (b u (w 10251 (b u (w 61452 (b u (w 25604 (b u (w 1286 (b (w 23042 (b u (d (w 2570 (b u (w 83202 (b u (w 102416 (b (w 51210 (b u (t [0,42250,2574,5140,12802,21763] 0))) (w 133125 (b (d (b (d (d (w 32 (b (w 46086 (b (t [0,0,0,25606,10260,25606] 0) (t [0,0,23046,5134,51210,25602,40986] 0))) (t [0,11526,23046,25610,12802,23046] 0))))) (t [21122,0,23046,25610,12802,23046] 0))) (w 46090 (b (t [21122,42246,23046,66564,71691,23046,66564] 0) (d (w 122900 (b (t [0,21763,43526,46090,12802,61457,43526] 0) (c [87052,64002,143374,122902,21766,20506,104964,125446] 0))))))))))))))))) (w 23042 (b (d (w 42242 (b (t [0,21766,0,25610,0,25610] 0) (t [41602,1294,43534,25610,71685,71685,71685] 0)))) (d (w 2570 (b (w 83202 (b (t [21122,1284,0,46090,71689,20506,46090] 0) (c [102416,133125,46090,644,122900,87052,143374,122902] 0))) (c [82562,102416,133125,46090,122900,87052,64002,143374] 0)))))))))))))))))))))))))) (w 642 (b (d (w 23042 (b u (w 84484 (b u (w 1286 (b u (w 43524 (b u (w 5131 (b u (w 61452 (b u (w 23044 (b u (d (w 21762 (b (w 30728 (b (c [23044,25612,2572,21762] 0) (d (w 51210 (b (t [648,21766,2572,25610,0,25610] 0) (c [66565,23050,42244,61460,43532,1292,41602] 0)))))) (w 51208 (b (w 2570 (b (c [61456,43524,644,46092,2572,20506] 0) (t [21122,42244,64004,46092,71691,61456,61456] 0))) (w 1290 (b (d (w 102416 (b (t [0,1284,2572,46090,30729,30729,46090] 0) (c [92170,128005,43530,83204,644,122900,84492,143374] 0)))) (c [102416,92170,128005,43530,82564,122900,84492,62722] 0))))))))))))))))))))))) (d (w 23042 (b (w 2566 (b (c [5131,2566,644,30728,51210,66565] 0) (t [650,1286,2570,5131,30728,30728,51210] 0))) (w 84484 (b (w 2566 (b (w 1282 (b (w 5131 (b (w 61452 (b (w 10246 (b (w 1282 (b (t [0,0,2566,5128,10244] 0) (t [0,0,2566,5128,10244] 0))) (t [642,1286,2568,5124] 0))) (t [646,1288,2564,5126,51208,21762,51208] 0))) (w 61452 (b (t [642,1288,2564,5126,30729,30729] 0) (t [648,1284,2566,66569,51208,21122,51208] 0))))) (w 5131 (b (w 61452 (b (t [642,1286,2564,5126,10246] 0) (t [646,1284,2566,5126,51208,23042,51208] 0))) (c [61452,2566,644,51208,1286] 0))))) (w 642 (b (w 5131 (b (c [61452,2566,25602,51208,5130,646] 0) (t [648,1286,23042,66569,51208,61452,61452] 0))) (c [5131,61452,1286,23042,51208,2570,646] 0))))) (w 1286 (b (w 43524 (b (t [21122,1284,2566,5131,51210,61456,61456] 0) (w 5131 (b (c [61452,25604,2566,1284,51208,102416,92170,646] 0) (t [644,1286,23044,128005,51208,61452,61452,102416] 0))))) (w 43524 (b (t [21122,1286,23042,5131,51210,23042,61456] 0) (t [646,21762,23044,5131,51208,61452,61452,102416] 0)))))))))))))))) (w 30728 (b (w 10248 (b (d (b (w 25604 (b u (w 2566 (b u (d (w 10251 (b u (d (w 1286 (b (d (w 2570 (b (d (c [644,25612,1288] 0)) (t [648,21770,2580,25612,0,25612] 0)))) (t [21130,6402,2570,25612,0,25612] 0))))))))))) (w 25604 (b (w 5126 (b (w 1282 (b u (w 10251 (b u (d (w 5126 (b (w 1284 (b u (d (w 2566 (b u (t [648,1296,2570,5134,11523] 0)))))) (w 644 (b (t [646,1286,2574] 0) (t [0,1286,2574] 0)))))))))) (w 642 (b (w 10251 (b (d (w 5126 (b (d (w 10250 (b u (d (d (w 1286 (b (d (w 2568 (b (d (w 32 (b u (w 2568 (b u (d (w 5134 (b (t [0,0,0,5136,10260] 0) (t [0,0,2576,5138,10260] 0))))))))) (d (w 32 (b (w 2568 (b (t [648,0,0,0,10254,20500] 0) (t [0,0,2576,0,10254,20500] 0))) (t [0,1288,0,5134,10260] 0))))))) (t [648,0,2568,5134,10260] 0)))))))) (t [646,1288,2574,0,10250] 0)))) (t [648,1294,2566,5130] 0))) (w 10251 (b (t [646,1286,2574,5126,10250] 0) (t [646,1294,2566,5130] 0))))))) (w 2566 (b (d (w 10251 (b (c [5126,1284,23042,646] 0) (t [644,21762,2566,25612,0,21762] 0)))) (t [21122,1286,2570,25612,10251,21122] 0))))))) (c [23044,1286,5131,646,1290] 0))) (w 5128 (b (d (b (w 12802 (b (t [650,0,2566,5131,35845,35845] 0) (w 43524 (b (c [2566,642,5131,30732,12802,2570] 0) (w 1286 (b (c [23044,5131,30732,12804,644,51216,66565] 0) (t [10882,11522,23044,5131,30732,23044,51216] 0))))))) (w 12802 (b (t [650,21762,2566,5131,35845,21762] 0) (w 43524 (b (t [642,11526,2566,5131,30732,30732] 0) (t [41602,1286,23044,5131,30732,23044,41602] 0))))))) (t [646,11522,2571,25608,11522,21764,42244] 0))))))))))) (w 2566 (b (w 35842 (b (w 1282 (b (w 20 (b (d (b u (t [646,0,0,0,10251] 0))) (t [0,0,0,5131] 0))) (t [0,0,0,5131] 0))) (w 642 (b (w 20 (b (w 30728 (b (w 1282 (b (d (w 25604 (b (d (b (w 10251 (b (d (w 5126 (b (d (d (d (w 1286 (b (d (w 2568 (b u (d (w 5132 (b (w 32 (b u (w 2568 (b u (t [0,0,2576,0,10260] 0))))) (w 32 (b (w 2568 (b u (t [0,0,2576,0,10264,20500] 0))) (w 1288 (b (t [648,0,0,5144,10260] 0) (t [0,1296,0,5144,10260] 0))))))))))) (d (w 2568 (b (t [0,1288,2578,5132,10260] 0) (t [648,1298,0,5132,10260] 0))))))))) (t [646,1288,2572] 0)))) (t [648,1292,2566] 0))) (w 10251 (b (t [646,1286,2572,5126] 0) (t [646,1292,2566] 0))))) (t [21124,1286,23046,25612,10251] 0)))) (t [646,1286,23046,25604,10251,25604] 0))) (w 642 (b (d (w 12802 (b (t [650,21764,23046,5131,35845,35845] 0) (t [41604,42246,43524,5131,30732,23044,43524] 0)))) (t [646,42246,12802,5131,12802,23044,43524] 0))))) (c [15368,6402,21764,11524,2571,15372] 0))) (w 20 (b (w 30728 (b (t [646,1282,23042,25604,10251,25604] 0) (t [642,42242,12802,5131,12802,23044,43524] 0))) (c [15368,6402,21764,11524,2571,15372] 0))))))) (w 35842 (b (t [0,0,2571,5128] 0) (c [15368,2568,5762,21124,10884,1291] 0))))))))))))))) (w 1282 (b (w 7682 (b u (w 1283 (b u (w 23044 (b u (d (w 25606 (b (w 18 (b (c [30728,646,5131,30732] 0) (t [652,1292,2571,15368,15368] 0))) (w 18 (b (w 10252 (b (c [71682,30728,1286,5131,30732] 0) (c [66562,30728,25608,12803,646,35844,2571] 0))) (w 5132 (b (t [21124,1292,2571,35842,35842,35842] 0) (t [652,6403,33282,15368,33282,33282] 0)))))))))))))) (w 7682 (b (w 1283 (b (w 1282 (b (d (w 18 (b u (w 2566 (b u (d (w 20 (b u (w 2568 (b u (w 1286 (b u (w 646 (b (d (d (w 6404 (b (d (d (d (w 7690 (b (d (d (t [648] 0))) (t [5764,6414,0,5764] 0)))))) (c [7688,16642,12810,15380] 0))))) (c [648,6404,650,7688,10886] 0))))))))))))))) (d (w 18 (b (w 5126 (b (d (b (w 20 (b (d (b (t [41604,42246,2566,5126,30724,30724] 0) (t [646,42246,2566,5126,30724,30724] 0))) (t [21126,1286,2566,15364,15364] 0))) (t [21122,1286,2566,15364,15364,21122] 0))) (t [646,1286,12804,5128,12804] 0))) (t [646,6404,2566,6404] 0)))))) (w 642 (b (d (t [646,1291,2566] 0)) (t [5764,1291,2566] 0))))) (w 643 (b (w 23044 (b (d (b (w 18 (b (w 10252 (b (w 10246 (b (d (b (w 20 (b u (d (w 10246 (b u (d (w 5126 (b u (w 2566 (b u (d (w 5128 (b u (w 30724 (b u (d (d (w 2570 (b (w 23044 (b u (c [23046,644] 0))) (w 21764 (b (t [646,6402,7682,7682,15366] 0) (t [5762,21766,7682,7682,15366,21766] 0)))))))))))))))))))))) (w 20 (b (d (b u (w 20486 (b u (d (w 10246 (b u (w 5126 (b u (d (w 10248 (b u (w 61444 (b u (w 646 (b u (d (w 5130 (b (w 46084 (b u (w 43524 (b (d (d (w 1284 (b (w 1284 (b u (d (w 32 (b (t [0,0,0,0,0,20500,61446] 0) (t [0,0,0,0,10260,30726] 0)))))) (w 644 (b (t [0,1296,0,0,10260,30726] 0) (t [0,1296,0,0,10260,30726] 0))))))) (c [46086,644] 0))))) (w 43524 (b (t [646,3842,3842,15362,15362,30726] 0) (w 42244 (b (t [644,0,0,15362,15362,30726] 0) (t [1922,42252,43526,15362,15362,30726,43526] 0)))))))))))))))))))))))) (d (w 10246 (b (d (w 10246 (b (w 10246 (b (w 1282 (b (d (b (d (w 1284 (b (d (w 30724 (b (t [646,1286,2564,5136] 0) (w 1284 (b (c [25604,30726,1286] 0) (c [25604,30726,646,1288,21764] 0)))))) (d (w 30724 (b (t [646,1284,2576,5136] 0) (t [644,1296,23050,25604,30726,25604] 0))))))) (t [646,1284,23050,25604,30724,30724] 0))) (t [644,1290,0,25604,30724,30724] 0))) (t [642,0,23044,25604,10250,25604] 0))) (t [0,21764,23044,5126,10248,23044] 0)))) (t [21124,21764,2566,5126,30724,30724] 0)))))))) (d (w 20 (b (w 20488 (b (w 1282 (b (w 20486 (b (w 2562 (b (w 20486 (b (w 20486 (b u (w 642 (b u (t [650,0,0,5132,51204,20490,51204] 0))))) (w 10246 (b (t [644,0,0,5132,51204,20488,51204] 0) (t [0,0,2572,46084,10250,20488,46084] 0))))) (w 20486 (b (w 20486 (b (w 1282 (b (d (b (d (w 1284 (b (d (w 61444 (b (t [646,1286,2564,5136,10252,20494] 0) (t [646,1284,43530,5132,10254,61446,61446] 0)))) (t [644,0,43530,5132,10254,61444,61444] 0)))) (t [646,1284,43530,5132,10254,61444,61444] 0))) (t [644,1290,0,5132,10254,61444,61444] 0))) (t [642,0,2572,5134,51204,20490,51204] 0))) (t [0,1292,2574,46084,10246,20488,46084] 0))))) (w 1282 (b (w 10246 (b (w 10246 (b (c [1282,61444,644,51204,51206] 0) (t [642,0,2572,46084,10250,61444,61444] 0))) (t [0,1292,43524,5126,10248,61444,61444] 0))) (t [652,0,43524,5126,10246,61444,61444] 0))))) (w 20486 (b (w 1282 (b (t [0,0,2566,46084,10246,20486,46084] 0) (t [0,0,2566,46084,10246,20486,46084] 0))) (t [642,1286,43524,5126,10246,61444,61444] 0))))) (w 642 (b (w 10246 (b (t [0,1292,43524,5126,10246,61448,61448] 0) (t [652,42244,2566,5126,51204,61448,51204] 0))) (t [646,42244,2566,5126,10246,61448,51204] 0))))) (t [21124,1286,2566,5126,10248,25604] 0)))))) (w 5126 (b (d (b (w 20 (b (w 61448 (b (w 1282 (b (w 20486 (b u (d (w 10246 (b u (w 5126 (b u (d (w 10248 (b (t [0,1292,2570,0,10250] 0) (t [652,1290,0,5130,15362] 0))))))))))) (w 20486 (b (d (w 20486 (b u (w 10246 (b u (d (w 20488 (b (w 5126 (b (t [0,0,2576,5130,0,20490] 0) (t [0,1296,2570,0,0,20490] 0))) (t [656,1290,2566,0,10250,30722] 0))))))))) (d (w 10246 (b (w 10246 (b (w 1282 (b (d (b (w 5126 (b (w 2564 (b (t [646,0,2564,5130] 0) (t [0,1284,0,5130] 0))) (t [644,1284,2570] 0))) (t [646,1284,2570,5126] 0))) (t [644,1290,2570,5126] 0))) (t [642,1290,2566,0,10250] 0))) (t [650,1286,0,5126,10248] 0)))))))) (w 642 (b (w 10246 (b (d (w 10246 (b (w 10246 (b (w 1282 (b (d (b (d (w 1284 (b (w 20500 (b (w 2564 (b u (t [41602,1286,2568,46090,10252,20500,43524] 0))) (w 1284 (b (t [0,1286,43530,5132,10260,61460,61460] 0) (t [646,1288,43530,5132,10260,61460,61460] 0))))) (w 20500 (b (t [41602,1284,2576,46090,10252,0,42244] 0) (t [644,1296,43530,5132,0,61460,61460] 0)))))) (t [646,1284,43530,5132,0,20500] 0))) (t [644,1290,0,5132,0,20500] 0))) (t [642,0,2572,0,10250,20500] 0))) (t [0,1292,0,5126,10248,20500] 0)))) (t [652,0,2566,5126,51204,20500,51204] 0))) (w 10246 (b (t [0,1286,0,5126,10246,20500] 0) (t [646,0,2566,5126,51204,20500,51204] 0))))))) (w 30728 (b (w 10246 (b (t [0,1290,0,5126,10246] 0) (t [650,0,2566,5126] 0))) (t [0,1286,2566,5126,10260,25604] 0))))) (w 20 (b (w 61448 (b (w 1282 (b (w 20486 (b (d (w 20486 (b (w 20486 (b (t [644,1282,0,5132,10250] 0) (t [642,0,2572,5130,0,20490] 0))) (t [0,1292,2570,0,10246,20488] 0)))) (t [652,1290,0,5126,10246] 0))) (w 20486 (b (t [0,1290,2566,0,10246,20486] 0) (t [650,1286,0,5126,10246] 0))))) (w 642 (b (t [652,42244,2566,5126,10246,20500,51204] 0) (t [646,42244,2566,5126,10246,20500,51204] 0))))) (w 30728 (b (t [650,0,2566,5126,10246] 0) (t [21124,1286,2566,5126,10260,25604] 0))))))) (d (w 20 (b (w 61448 (b (w 20488 (b (w 2562 (b (t [652,1282,2570,5126,10246,20486] 0) (t [642,1290,2566,5126,10246,20486] 0))) (t [650,1282,2566,5126,10246,25602] 0))) (t [642,1286,2566,5126,10248,30724,46084] 0))) (c [30728,5128,2566,1286,646,15364] 0)))))))) (w 5132 (b (w 5126 (b (d (b (t [0,11524,2566,5126,15364] 0) (t [10884,11524,2566,5126,15364] 0))) (t [10884,1286,2566,5128,12804] 0))) (w 2566 (b (c [642,15368,2566,1286,1288] 0) (t [646,1286,2568,15368,15368] 0))))))) (w 18 (b (w 10252 (b (t [21124,1286,2568,5126,10246,25604] 0) (t [646,1288,2566,5126,30728,30728] 0))) (t [648,1286,2566,5132,15368] 0))))) (d (w 25606 (b (t [652,1286,2566,15368,15368] 0) (t [646,1286,33282,5132,33282,33282] 0)))))) (w 23044 (b (d (b (t [646,6403,2566,5132,15368] 0) (t [648,6403,2566,5132,15368] 0))) (t [5763,1286,33282,25606,33282,25606] 0))))))))))
set_option profiler true in
theorem checked : check factors holes cert x40 y40 13183 = true := by decide +kernel
theorem kills {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hh : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False) :
    St P x40 y40 13183 → False :=
  sound C factors holes hh cert x40 y40 13183 checked
end Erdos1052GammaIntervalUnpackedProfile
#print axioms Erdos1052GammaIntervalUnpackedProfile.checked
#print axioms Erdos1052GammaIntervalUnpackedProfile.kills
/- END GammaIntervalUnpackedChunkProfile.leanpart -/

/- BEGIN GammaIntervalChunkProfile.leanpart -/
namespace Erdos1052GammaIntervalChunkProfile
open Erdos1052GammaIntervalEncoded4096
open Erdos1052Sole3FiveOddCertificate (Ctx St)
private def book : CodeTree := (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2566) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23046) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 651) (CodeTree.leaf 15370)) (CodeTree.leaf 30734))) (CodeTree.leaf 25606)) (CodeTree.branch (CodeTree.leaf 10260) (CodeTree.leaf 23042)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 3844) (CodeTree.leaf 21123)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 656) (CodeTree.leaf 21128)) (CodeTree.branch (CodeTree.leaf 143363) (CodeTree.branch (CodeTree.leaf 7687) (CodeTree.leaf 7812))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 17923) (CodeTree.leaf 25616)) (CodeTree.branch (CodeTree.leaf 32002) (CodeTree.leaf 42245))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 81946) (CodeTree.leaf 92171)) (CodeTree.branch (CodeTree.leaf 133127) (CodeTree.branch (CodeTree.leaf 1420) (CodeTree.leaf 2704))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 3206) (CodeTree.leaf 5767)) (CodeTree.branch (CodeTree.leaf 6532) (CodeTree.leaf 20503))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 25735) (CodeTree.leaf 33283)) (CodeTree.branch (CodeTree.leaf 40987) (CodeTree.leaf 42370)))) (CodeTree.leaf 20495)))) (CodeTree.leaf 30724)) (CodeTree.branch (CodeTree.leaf 2564) (CodeTree.leaf 10246))) (CodeTree.branch (CodeTree.leaf 1284) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51210) (CodeTree.branch (CodeTree.leaf 41606) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51333) (CodeTree.leaf 62722)) (CodeTree.branch (CodeTree.leaf 64003) (CodeTree.leaf 81944))) (CodeTree.leaf 133)))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1413) (CodeTree.leaf 10258)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5264) (CodeTree.leaf 12807)) (CodeTree.branch (CodeTree.leaf 46087) (CodeTree.leaf 51331))))) (CodeTree.branch (CodeTree.leaf 20494) (CodeTree.branch (CodeTree.leaf 3842) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 102410) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 84490) (CodeTree.leaf 122897)) (CodeTree.leaf 3846))) (CodeTree.leaf 3202)))))))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1286) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 652) (CodeTree.branch (CodeTree.leaf 1410) (CodeTree.branch (CodeTree.leaf 2567) (CodeTree.branch (CodeTree.leaf 772) (CodeTree.branch (CodeTree.leaf 8) (CodeTree.leaf 5122)))))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20492) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 12810) (CodeTree.leaf 15492)) (CodeTree.branch (CodeTree.leaf 82562) (CodeTree.branch (CodeTree.leaf 6530) (CodeTree.leaf 7689)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 7811) (CodeTree.leaf 10259)) (CodeTree.branch (CodeTree.leaf 15499) (CodeTree.leaf 20630))) (CodeTree.leaf 42246)))) (CodeTree.branch (CodeTree.leaf 2574) (CodeTree.leaf 7684))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15364) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 122885) (CodeTree.leaf 122896)) (CodeTree.leaf 5257)) (CodeTree.branch (CodeTree.leaf 15490) (CodeTree.leaf 20498))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23047) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 256004) (CodeTree.leaf 256007)) (CodeTree.branch (CodeTree.leaf 286722) (CodeTree.leaf 286729))) (CodeTree.leaf 777)) (CodeTree.leaf 258)) (CodeTree.leaf 11527))) (CodeTree.leaf 6406))) (CodeTree.leaf 770))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 46082) (CodeTree.branch (CodeTree.leaf 2690) (CodeTree.leaf 5762))) (CodeTree.leaf 25602))) (CodeTree.branch (CodeTree.leaf 644) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10253) (CodeTree.branch (CodeTree.leaf 1285) (CodeTree.leaf 5138))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23170) (CodeTree.leaf 84483)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30738) (CodeTree.leaf 30859)) (CodeTree.branch (CodeTree.leaf 128002) (CodeTree.branch (CodeTree.leaf 1418) (CodeTree.leaf 2584))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 3203) (CodeTree.leaf 5139)) (CodeTree.branch (CodeTree.leaf 5254) (CodeTree.leaf 5261))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 7694) (CodeTree.leaf 10370)) (CodeTree.branch (CodeTree.leaf 20501) (CodeTree.leaf 20626)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 41106) (CodeTree.leaf 51334)) (CodeTree.branch (CodeTree.leaf 61573) (CodeTree.leaf 66564))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 82566) (CodeTree.leaf 92163)) (CodeTree.branch (CodeTree.leaf 92292) (CodeTree.leaf 122889))))))) (CodeTree.branch (CodeTree.leaf 32) (CodeTree.leaf 12806))))))) (CodeTree.leaf 0)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 286726) (CodeTree.branch (CodeTree.leaf 1417) (CodeTree.leaf 1422))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2577) (CodeTree.leaf 2582)) (CodeTree.branch (CodeTree.leaf 3847) (CodeTree.leaf 5263)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 11529) (CodeTree.leaf 15501)) (CodeTree.branch (CodeTree.leaf 16002) (CodeTree.leaf 20616))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21251) (CodeTree.leaf 25734)) (CodeTree.branch (CodeTree.leaf 41111) (CodeTree.leaf 41610))))) (CodeTree.leaf 2571)) (CodeTree.branch (CodeTree.leaf 10262) (CodeTree.leaf 10380))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21126) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 46096) (CodeTree.leaf 61464)) (CodeTree.branch (CodeTree.leaf 71690) (CodeTree.leaf 81942))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 84489) (CodeTree.leaf 84491)) (CodeTree.branch (CodeTree.leaf 92169) (CodeTree.leaf 122904)))) (CodeTree.leaf 2563))) (CodeTree.leaf 20493))) (CodeTree.branch (CodeTree.leaf 647) (CodeTree.leaf 650))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 147) (CodeTree.branch (CodeTree.leaf 30725) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15369) (CodeTree.leaf 25609)) (CodeTree.branch (CodeTree.leaf 25730) (CodeTree.leaf 43528))))) (CodeTree.leaf 12802))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51209) (CodeTree.leaf 81940)) (CodeTree.branch (CodeTree.leaf 122894) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 123019) (CodeTree.leaf 164484)) (CodeTree.branch (CodeTree.leaf 166404) (CodeTree.leaf 174082))) (CodeTree.leaf 10885)))) (CodeTree.leaf 1294)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20496) (CodeTree.branch (CodeTree.leaf 23050) (CodeTree.leaf 92170))) (CodeTree.leaf 1296))) (CodeTree.leaf 25604)) (CodeTree.leaf 5126))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2562) (CodeTree.leaf 40980)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 12812) (CodeTree.leaf 20512)) (CodeTree.branch (CodeTree.leaf 21890) (CodeTree.leaf 25733))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30850) (CodeTree.leaf 30857)) (CodeTree.branch (CodeTree.leaf 46092) (CodeTree.leaf 51335)))) (CodeTree.branch (CodeTree.leaf 30727) (CodeTree.leaf 2696))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51212) (CodeTree.branch (CodeTree.leaf 776) (CodeTree.leaf 2578))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5763) (CodeTree.leaf 6403)) (CodeTree.branch (CodeTree.leaf 20620) (CodeTree.leaf 25607)))))) (CodeTree.leaf 642)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30722) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 12805) (CodeTree.leaf 15365)) (CodeTree.branch (CodeTree.leaf 46088) (CodeTree.branch (CodeTree.leaf 51214) (CodeTree.leaf 5142)))) (CodeTree.leaf 6402))) (CodeTree.leaf 1282)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 46084) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5125) (CodeTree.leaf 42243)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 46085) (CodeTree.leaf 66562)) (CodeTree.branch (CodeTree.leaf 92166) (CodeTree.branch (CodeTree.leaf 136) (CodeTree.leaf 653)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1922) (CodeTree.leaf 5259)) (CodeTree.branch (CodeTree.leaf 10376) (CodeTree.leaf 10381))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30851) (CodeTree.leaf 51216)) (CodeTree.branch (CodeTree.leaf 71685) (CodeTree.leaf 71686)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 83203) (CodeTree.leaf 87047)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 132) (CodeTree.leaf 2697)) (CodeTree.branch (CodeTree.leaf 10383) (CodeTree.leaf 11010)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15495) (CodeTree.leaf 20489)) (CodeTree.branch (CodeTree.leaf 20507) (CodeTree.leaf 23171))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 35848) (CodeTree.leaf 41105)) (CodeTree.branch (CodeTree.leaf 41605) (CodeTree.leaf 46210)))))) (CodeTree.leaf 51206))) (CodeTree.branch (CodeTree.leaf 10250) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 66567) (CodeTree.leaf 71689)) (CodeTree.branch (CodeTree.leaf 81952) (CodeTree.leaf 84488))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 87051) (CodeTree.leaf 92295)) (CodeTree.branch (CodeTree.leaf 143367) (CodeTree.leaf 143374)))) (CodeTree.leaf 645)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40977) (CodeTree.leaf 133122)) (CodeTree.leaf 2569))) (CodeTree.branch (CodeTree.leaf 10256) (CodeTree.branch (CodeTree.leaf 30723) (CodeTree.leaf 771)))))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2568) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51208) (CodeTree.branch (CodeTree.leaf 12808) (CodeTree.leaf 43523))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 46083) (CodeTree.branch (CodeTree.leaf 5258) (CodeTree.branch (CodeTree.leaf 5137) (CodeTree.leaf 11650)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30856) (CodeTree.leaf 42247)) (CodeTree.branch (CodeTree.leaf 42248) (CodeTree.leaf 102402))) (CodeTree.leaf 15374))))) (CodeTree.branch (CodeTree.leaf 20) (CodeTree.leaf 2570)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1287) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20624) (CodeTree.leaf 87044)) (CodeTree.leaf 25603))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 25612) (CodeTree.leaf 61456)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 286723) (CodeTree.leaf 260)) (CodeTree.leaf 1414)) (CodeTree.leaf 774)) (CodeTree.leaf 10244)) (CodeTree.branch (CodeTree.leaf 122886) (CodeTree.branch (CodeTree.leaf 12931) (CodeTree.leaf 30855)))))) (CodeTree.leaf 5128)) (CodeTree.branch (CodeTree.leaf 15366) (CodeTree.branch (CodeTree.leaf 12804) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40984) (CodeTree.leaf 92168)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2702) (CodeTree.leaf 3843)) (CodeTree.branch (CodeTree.leaf 5123) (CodeTree.leaf 10371)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15376) (CodeTree.leaf 15378)) (CodeTree.branch (CodeTree.leaf 17924) (CodeTree.leaf 25611))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 25615) (CodeTree.leaf 43650)) (CodeTree.branch (CodeTree.leaf 46093) (CodeTree.leaf 46211))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 92165) (CodeTree.leaf 102411)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1295) (CodeTree.leaf 1300)) (CodeTree.branch (CodeTree.leaf 1419) (CodeTree.leaf 2694)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2701) (CodeTree.leaf 5255)) (CodeTree.branch (CodeTree.leaf 7698) (CodeTree.leaf 7813))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 7816) (CodeTree.leaf 10263)) (CodeTree.branch (CodeTree.leaf 10267) (CodeTree.leaf 10272))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10382) (CodeTree.leaf 12814)) (CodeTree.branch (CodeTree.leaf 15497) (CodeTree.leaf 16643))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20632) (CodeTree.leaf 23051)) (CodeTree.branch (CodeTree.leaf 30737) (CodeTree.leaf 40978)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 41608) (CodeTree.leaf 46215)) (CodeTree.branch (CodeTree.leaf 51330) (CodeTree.leaf 66569))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 81937) (CodeTree.leaf 82567)) (CodeTree.branch (CodeTree.leaf 83207) (CodeTree.leaf 83210)))))))))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10252) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 84492) (CodeTree.leaf 92174)) (CodeTree.branch (CodeTree.leaf 112643) (CodeTree.leaf 122891))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 123022) (CodeTree.leaf 128006)) (CodeTree.branch (CodeTree.leaf 143364) (CodeTree.leaf 168964)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 655) (CodeTree.leaf 658)) (CodeTree.branch (CodeTree.leaf 780) (CodeTree.leaf 1297))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2581) (CodeTree.leaf 3330)) (CodeTree.branch (CodeTree.leaf 3972) (CodeTree.leaf 5768)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 6410) (CodeTree.leaf 7819)) (CodeTree.branch (CodeTree.leaf 8962) (CodeTree.leaf 10268))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10374) (CodeTree.leaf 11013)) (CodeTree.branch (CodeTree.leaf 12935) (CodeTree.leaf 20510)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20622) (CodeTree.leaf 20623)) (CodeTree.branch (CodeTree.leaf 21129) (CodeTree.leaf 21130))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21772) (CodeTree.leaf 23175)) (CodeTree.branch (CodeTree.leaf 30744) (CodeTree.leaf 30854)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 33284) (CodeTree.leaf 33289)) (CodeTree.branch (CodeTree.leaf 35972) (CodeTree.leaf 41112))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 41609) (CodeTree.leaf 41612)) (CodeTree.branch (CodeTree.leaf 42249) (CodeTree.leaf 42373))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51215) (CodeTree.leaf 51220)) (CodeTree.branch (CodeTree.leaf 56325) (CodeTree.leaf 56328))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 61472) (CodeTree.leaf 61581)) (CodeTree.branch (CodeTree.leaf 61583) (CodeTree.leaf 66566)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 71693) (CodeTree.leaf 81932)) (CodeTree.branch (CodeTree.leaf 81933) (CodeTree.leaf 82563))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 83205) (CodeTree.leaf 84494)) (CodeTree.branch (CodeTree.leaf 87049) (CodeTree.leaf 122902))))))) (CodeTree.branch (CodeTree.leaf 11523) (CodeTree.leaf 15372))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23043) (CodeTree.leaf 35842)) (CodeTree.leaf 42242)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5133) (CodeTree.leaf 51205)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 11525) (CodeTree.leaf 15493)) (CodeTree.branch (CodeTree.leaf 83204) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 123015) (CodeTree.leaf 123522)) (CodeTree.branch (CodeTree.leaf 124162) (CodeTree.leaf 128005))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 133125) (CodeTree.leaf 143369)) (CodeTree.branch (CodeTree.leaf 165124) (CodeTree.leaf 165127)))) (CodeTree.leaf 12809))))) (CodeTree.leaf 61446)) (CodeTree.leaf 1292)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20486) (CodeTree.leaf 20504)) (CodeTree.branch (CodeTree.leaf 21763) (CodeTree.leaf 61450))) (CodeTree.leaf 11522)) (CodeTree.branch (CodeTree.leaf 21762) (CodeTree.branch (CodeTree.leaf 10882) (CodeTree.branch (CodeTree.leaf 5131) (CodeTree.leaf 25610))))) (CodeTree.branch (CodeTree.leaf 20500) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10247) (CodeTree.leaf 10886)) (CodeTree.branch (CodeTree.leaf 61460) (CodeTree.leaf 71684))) (CodeTree.leaf 61452)) (CodeTree.leaf 51204)))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15362) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21125) (CodeTree.leaf 43525)) (CodeTree.branch (CodeTree.leaf 84486) (CodeTree.leaf 143366))) (CodeTree.leaf 41604)) (CodeTree.leaf 25608)) (CodeTree.leaf 5134))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15363) (CodeTree.branch (CodeTree.leaf 12930) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 166402) (CodeTree.leaf 168962)) (CodeTree.branch (CodeTree.leaf 245776) (CodeTree.leaf 250882))) (CodeTree.leaf 5135)) (CodeTree.leaf 6405)))) (CodeTree.branch (CodeTree.leaf 649) (CodeTree.leaf 71682))) (CodeTree.branch (CodeTree.leaf 5124) (CodeTree.leaf 5140))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5127) (CodeTree.branch (CodeTree.leaf 5253) (CodeTree.leaf 10257))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40975) (CodeTree.leaf 46089)) (CodeTree.branch (CodeTree.leaf 46094) (CodeTree.branch (CodeTree.leaf 5765) (CodeTree.leaf 10379)))) (CodeTree.leaf 23048))) (CodeTree.leaf 18))))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 646) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 61444) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21769) (CodeTree.leaf 40970)) (CodeTree.branch (CodeTree.leaf 41110) (CodeTree.leaf 61455))) (CodeTree.leaf 773)) (CodeTree.leaf 1283))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40972) (CodeTree.leaf 40974)) (CodeTree.leaf 1412)) (CodeTree.leaf 20506))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2565) (CodeTree.leaf 5129)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 61577) (CodeTree.leaf 71687)) (CodeTree.leaf 140)) (CodeTree.leaf 1411)) (CodeTree.leaf 12803))) (CodeTree.leaf 10248)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 25605) (CodeTree.branch (CodeTree.leaf 5250) (CodeTree.leaf 30852))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 87042) (CodeTree.branch (CodeTree.leaf 21765) (CodeTree.leaf 35846))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40992) (CodeTree.leaf 102408)) (CodeTree.leaf 654)))) (CodeTree.branch (CodeTree.leaf 61442) (CodeTree.leaf 61448))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 11524) (CodeTree.branch (CodeTree.leaf 40986) (CodeTree.branch (CodeTree.leaf 20502) (CodeTree.leaf 30736)))) (CodeTree.leaf 648))) (CodeTree.branch (CodeTree.leaf 30726) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 84482) (CodeTree.leaf 30729)) (CodeTree.leaf 11526)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 84484) (CodeTree.branch (CodeTree.leaf 11528) (CodeTree.leaf 61575))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 82564) (CodeTree.leaf 87048)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1293) (CodeTree.leaf 1298)) (CodeTree.branch (CodeTree.leaf 2695) (CodeTree.leaf 2699)))))) (CodeTree.leaf 1290)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5262) (CodeTree.leaf 6407)) (CodeTree.branch (CodeTree.leaf 7690) (CodeTree.leaf 7814))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15371) (CodeTree.leaf 61458)) (CodeTree.branch (CodeTree.leaf 64002) (CodeTree.leaf 66563)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 87050) (CodeTree.branch (CodeTree.leaf 5890) (CodeTree.leaf 6531))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10375) (CodeTree.leaf 10390)) (CodeTree.branch (CodeTree.leaf 12811) (CodeTree.leaf 12933)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20484) (CodeTree.leaf 20499)) (CodeTree.branch (CodeTree.leaf 21250) (CodeTree.leaf 21891))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 25613) (CodeTree.leaf 30735)) (CodeTree.branch (CodeTree.leaf 40968) (CodeTree.leaf 40976)))))) (CodeTree.leaf 643)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40983) (CodeTree.leaf 41101)) (CodeTree.branch (CodeTree.leaf 46091) (CodeTree.leaf 56323))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 61572) (CodeTree.leaf 61576)) (CodeTree.branch (CodeTree.leaf 66565) (CodeTree.leaf 83208)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 87172) (CodeTree.leaf 102414)) (CodeTree.branch (CodeTree.leaf 122882) (CodeTree.leaf 122895))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 125442) (CodeTree.leaf 128004)) (CodeTree.branch (CodeTree.leaf 133123) (CodeTree.leaf 133126))))) (CodeTree.branch (CodeTree.leaf 135) (CodeTree.leaf 1289))) (CodeTree.leaf 46086))) (CodeTree.branch (CodeTree.leaf 30728) (CodeTree.branch (CodeTree.leaf 20490) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51203) (CodeTree.leaf 61453)) (CodeTree.branch (CodeTree.leaf 5260) (CodeTree.leaf 10251)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 41603) (CodeTree.leaf 61447)) (CodeTree.branch (CodeTree.leaf 102406) (CodeTree.branch (CodeTree.leaf 2698) (CodeTree.leaf 20625)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21127) (CodeTree.leaf 21767)) (CodeTree.branch (CodeTree.leaf 102405) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 266242) (CodeTree.branch (CodeTree.leaf 256002) (CodeTree.leaf 131))) (CodeTree.leaf 775)))) (CodeTree.leaf 30730))) (CodeTree.branch (CodeTree.leaf 43524) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1291) (CodeTree.leaf 2693)) (CodeTree.branch (CodeTree.leaf 5144) (CodeTree.leaf 5146))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 17922) (CodeTree.leaf 92164)) (CodeTree.leaf 20488)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2580) (CodeTree.leaf 10883)) (CodeTree.branch (CodeTree.leaf 21768) (CodeTree.leaf 33282)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5251) (CodeTree.leaf 7685)) (CodeTree.branch (CodeTree.leaf 15491) (CodeTree.leaf 25614))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30853) (CodeTree.leaf 102412)) (CodeTree.branch (CodeTree.leaf 122900) (CodeTree.leaf 143362)))) (CodeTree.leaf 30732))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2700) (CodeTree.leaf 10373)) (CodeTree.branch (CodeTree.leaf 10887) (CodeTree.leaf 16642))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20487) (CodeTree.leaf 43534)) (CodeTree.branch (CodeTree.leaf 46212) (CodeTree.leaf 83206)))) (CodeTree.leaf 2692)) (CodeTree.branch (CodeTree.leaf 10884) (CodeTree.branch (CodeTree.leaf 5764) (CodeTree.leaf 7688)))) (CodeTree.leaf 23044)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5136) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23045) (CodeTree.leaf 15367)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2691) (CodeTree.leaf 7810)) (CodeTree.branch (CodeTree.leaf 20621) (CodeTree.leaf 51207))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 61451) (CodeTree.leaf 102404)) (CodeTree.branch (CodeTree.leaf 122884) (CodeTree.leaf 122892))) (CodeTree.leaf 14)) (CodeTree.branch (CodeTree.leaf 61445) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 122898) (CodeTree.branch (CodeTree.leaf 84487) (CodeTree.leaf 1415))) (CodeTree.leaf 7683)))))) (CodeTree.branch (CodeTree.leaf 5130) (CodeTree.branch (CodeTree.leaf 10254) (CodeTree.branch (CodeTree.leaf 7686) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10249) (CodeTree.leaf 71683)) (CodeTree.leaf 43526))))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1288) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20497) (CodeTree.leaf 83202)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10385) (CodeTree.leaf 35844)) (CodeTree.branch (CodeTree.leaf 51332) (CodeTree.leaf 61449)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 6408) (CodeTree.leaf 10372)) (CodeTree.branch (CodeTree.leaf 10377) (CodeTree.leaf 10888))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 11530) (CodeTree.leaf 15496)) (CodeTree.branch (CodeTree.leaf 20491) (CodeTree.leaf 21770)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23052) (CodeTree.leaf 35845)) (CodeTree.branch (CodeTree.leaf 43529) (CodeTree.leaf 61443))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 71688) (CodeTree.leaf 102407)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5265) (CodeTree.leaf 7692)) (CodeTree.branch (CodeTree.leaf 12936) (CodeTree.leaf 15494)))))))) (CodeTree.leaf 2572)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 17926) (CodeTree.leaf 20631)) (CodeTree.branch (CodeTree.leaf 23054) (CodeTree.leaf 23172))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 25736) (CodeTree.leaf 28162)) (CodeTree.branch (CodeTree.leaf 43532) (CodeTree.leaf 51336)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 56322) (CodeTree.leaf 61457)) (CodeTree.branch (CodeTree.leaf 61582) (CodeTree.leaf 64004))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 71811) (CodeTree.leaf 87052)) (CodeTree.branch (CodeTree.leaf 102535) (CodeTree.leaf 122890))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 778) (CodeTree.leaf 1421)) (CodeTree.branch (CodeTree.leaf 2575) (CodeTree.leaf 2586))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 3845) (CodeTree.leaf 11531)) (CodeTree.branch (CodeTree.leaf 11651) (CodeTree.leaf 11652)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 12815) (CodeTree.leaf 12934)) (CodeTree.branch (CodeTree.leaf 18053) (CodeTree.leaf 20618))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21892) (CodeTree.leaf 23173)) (CodeTree.branch (CodeTree.leaf 25738) (CodeTree.leaf 30740))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 32003) (CodeTree.leaf 35847)) (CodeTree.branch (CodeTree.leaf 41100) (CodeTree.leaf 43651))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 43653) (CodeTree.leaf 53762)) (CodeTree.branch (CodeTree.leaf 66568) (CodeTree.leaf 71694)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 81935) (CodeTree.leaf 82568)) (CodeTree.branch (CodeTree.leaf 92167) (CodeTree.leaf 128003))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 153602) (CodeTree.branch (CodeTree.leaf 4) (CodeTree.leaf 167))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1923) (CodeTree.leaf 2705)) (CodeTree.branch (CodeTree.leaf 2818) (CodeTree.leaf 3971)))))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 3974) (CodeTree.leaf 5143)) (CodeTree.branch (CodeTree.leaf 5266) (CodeTree.leaf 5268))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5269) (CodeTree.leaf 5270)) (CodeTree.branch (CodeTree.leaf 6409) (CodeTree.leaf 6536)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 7691) (CodeTree.leaf 7693)) (CodeTree.branch (CodeTree.leaf 7696) (CodeTree.leaf 7699))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 7820) (CodeTree.leaf 8964)) (CodeTree.branch (CodeTree.leaf 10261) (CodeTree.leaf 10270))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10396) (CodeTree.leaf 10889)) (CodeTree.branch (CodeTree.leaf 10890) (CodeTree.leaf 11656))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 12813) (CodeTree.leaf 12816)) (CodeTree.branch (CodeTree.leaf 12940) (CodeTree.leaf 14082)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15375) (CodeTree.leaf 15505)) (CodeTree.branch (CodeTree.leaf 20485) (CodeTree.leaf 21131))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21253) (CodeTree.leaf 21771)) (CodeTree.branch (CodeTree.leaf 21893) (CodeTree.leaf 26882)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 28163) (CodeTree.leaf 28168)) (CodeTree.branch (CodeTree.leaf 30741) (CodeTree.leaf 30742))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30748) (CodeTree.leaf 30858)) (CodeTree.branch (CodeTree.leaf 31362) (CodeTree.leaf 31363)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 33286) (CodeTree.leaf 33290)) (CodeTree.branch (CodeTree.leaf 35850) (CodeTree.leaf 35852))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 35853) (CodeTree.leaf 42252)) (CodeTree.branch (CodeTree.leaf 42253) (CodeTree.leaf 42254))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 43533) (CodeTree.leaf 43536)) (CodeTree.branch (CodeTree.leaf 43652) (CodeTree.leaf 48648))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51224) (CodeTree.leaf 56324)) (CodeTree.branch (CodeTree.leaf 61574) (CodeTree.leaf 62724)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 71691) (CodeTree.leaf 71692)) (CodeTree.branch (CodeTree.leaf 81934) (CodeTree.leaf 82565))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 83209) (CodeTree.leaf 83211)) (CodeTree.branch (CodeTree.leaf 83212) (CodeTree.leaf 83214))))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 87054) (CodeTree.leaf 92172)) (CodeTree.branch (CodeTree.leaf 102413) (CodeTree.leaf 102420))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 122893) (CodeTree.leaf 123021)) (CodeTree.branch (CodeTree.leaf 133130) (CodeTree.leaf 143365)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 143492) (CodeTree.leaf 166406)) (CodeTree.branch (CodeTree.leaf 166407) (CodeTree.leaf 168967))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 168970) (CodeTree.leaf 168972)) (CodeTree.branch (CodeTree.leaf 174084) (CodeTree.leaf 174091))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 184331) (CodeTree.leaf 184334)) (CodeTree.branch (CodeTree.leaf 204811) (CodeTree.leaf 245764))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 245778) (CodeTree.leaf 245780)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 660) (CodeTree.leaf 779)) (CodeTree.branch (CodeTree.leaf 1301) (CodeTree.leaf 1302))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1424) (CodeTree.leaf 1425)) (CodeTree.branch (CodeTree.leaf 1924) (CodeTree.leaf 1926))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 2706) (CodeTree.leaf 2708)) (CodeTree.branch (CodeTree.leaf 3205) (CodeTree.leaf 3208)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 3332) (CodeTree.leaf 3849)) (CodeTree.branch (CodeTree.leaf 3850) (CodeTree.leaf 5145))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5152) (CodeTree.leaf 5892)) (CodeTree.branch (CodeTree.leaf 6412) (CodeTree.leaf 6414))))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 6533) (CodeTree.leaf 6534)) (CodeTree.branch (CodeTree.leaf 7042) (CodeTree.leaf 7704))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 8322) (CodeTree.leaf 8963)) (CodeTree.branch (CodeTree.leaf 8965) (CodeTree.leaf 10242)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10265) (CodeTree.leaf 10393)) (CodeTree.branch (CodeTree.leaf 10891) (CodeTree.leaf 11011))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 11012) (CodeTree.leaf 11653)) (CodeTree.branch (CodeTree.leaf 11654) (CodeTree.leaf 12938))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 14083) (CodeTree.leaf 15377)) (CodeTree.branch (CodeTree.leaf 15379) (CodeTree.leaf 15380))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 15384) (CodeTree.leaf 15500)) (CodeTree.branch (CodeTree.leaf 15502) (CodeTree.leaf 17927)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 20613) (CodeTree.leaf 20627)) (CodeTree.branch (CodeTree.leaf 20635) (CodeTree.leaf 21252))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23055) (CodeTree.leaf 23056)) (CodeTree.branch (CodeTree.leaf 23067) (CodeTree.leaf 23174)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 24323) (CodeTree.leaf 24327)) (CodeTree.branch (CodeTree.leaf 25617) (CodeTree.leaf 25618))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 25743) (CodeTree.leaf 26242)) (CodeTree.branch (CodeTree.leaf 26246) (CodeTree.leaf 26884)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 28164) (CodeTree.leaf 30739)) (CodeTree.branch (CodeTree.leaf 30861) (CodeTree.leaf 30863))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 30865) (CodeTree.leaf 31364)) (CodeTree.branch (CodeTree.leaf 32004) (CodeTree.leaf 33285))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 33288) (CodeTree.leaf 35849)) (CodeTree.branch (CodeTree.leaf 35970) (CodeTree.leaf 40971))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40990) (CodeTree.leaf 40993)) (CodeTree.branch (CodeTree.leaf 42371) (CodeTree.leaf 43531)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 43535) (CodeTree.leaf 43539)) (CodeTree.branch (CodeTree.leaf 46098) (CodeTree.leaf 46213))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 46216) (CodeTree.leaf 47362)) (CodeTree.branch (CodeTree.leaf 48642) (CodeTree.leaf 51338)))))))))) (CodeTree.leaf 7682)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 21766) (CodeTree.leaf 61454)) (CodeTree.leaf 43522)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 40973) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 51842) (CodeTree.leaf 61462)) (CodeTree.branch (CodeTree.leaf 61468) (CodeTree.leaf 62082))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 62084) (CodeTree.leaf 62088)) (CodeTree.branch (CodeTree.leaf 62723) (CodeTree.leaf 62728)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 66570) (CodeTree.leaf 71812)) (CodeTree.branch (CodeTree.leaf 76802) (CodeTree.leaf 82570))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 82690) (CodeTree.leaf 84485)) (CodeTree.branch (CodeTree.leaf 87045) (CodeTree.leaf 87053))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 87055) (CodeTree.leaf 87056)) (CodeTree.branch (CodeTree.leaf 92182) (CodeTree.leaf 97283))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 103682) (CodeTree.leaf 104962)) (CodeTree.branch (CodeTree.leaf 104964) (CodeTree.leaf 107522)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 112646) (CodeTree.leaf 112649)) (CodeTree.branch (CodeTree.leaf 124163) (CodeTree.leaf 125443))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 125446) (CodeTree.leaf 128007)) (CodeTree.branch (CodeTree.leaf 143370) (CodeTree.leaf 163866)))))) (CodeTree.leaf 10245))) (CodeTree.leaf 6404)) (CodeTree.branch (CodeTree.leaf 10264) (CodeTree.leaf 21124)))))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5256) (CodeTree.leaf 46090)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 12932) (CodeTree.leaf 25731)) (CodeTree.branch (CodeTree.leaf 25732) (CodeTree.leaf 102416)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 122888) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 165122) (CodeTree.leaf 165126)) (CodeTree.branch (CodeTree.leaf 166405) (CodeTree.leaf 168971))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 168974) (CodeTree.leaf 174088)) (CodeTree.branch (CodeTree.leaf 174092) (CodeTree.leaf 184330)))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 184332) (CodeTree.leaf 204804)) (CodeTree.branch (CodeTree.leaf 204810) (CodeTree.leaf 204814))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 204816) (CodeTree.leaf 225283)) (CodeTree.branch (CodeTree.leaf 245772) (CodeTree.leaf 245774))))) (CodeTree.leaf 3204))) (CodeTree.leaf 30733)) (CodeTree.leaf 42244))) (CodeTree.branch (CodeTree.leaf 21122) (CodeTree.leaf 163))) (CodeTree.leaf 5132)) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 10266) (CodeTree.leaf 41602)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 1416) (CodeTree.leaf 51211)) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 43530) (CodeTree.leaf 61579)) (CodeTree.branch (CodeTree.leaf 92162) (CodeTree.branch (CodeTree.leaf 10386) (CodeTree.leaf 15373)))))) (CodeTree.branch (CodeTree.leaf 21764) (CodeTree.leaf 51202))) (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.branch (CodeTree.leaf 23049) (CodeTree.leaf 30731)) (CodeTree.branch (CodeTree.leaf 40982) (CodeTree.leaf 41607))) (CodeTree.leaf 10255)) (CodeTree.branch (CodeTree.leaf 10384) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 42250) (CodeTree.leaf 51213)) (CodeTree.leaf 2573)))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 5252) (CodeTree.branch (CodeTree.leaf 10378) (CodeTree.leaf 35843))) (CodeTree.branch (CodeTree.branch (CodeTree.leaf 43527) (CodeTree.leaf 87043)) (CodeTree.branch (CodeTree.leaf 87046) (CodeTree.branch (CodeTree.leaf 133124) (CodeTree.leaf 5766)))))) (CodeTree.branch (CodeTree.leaf 2576) (CodeTree.leaf 15368))))))))))
private def factors : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,53,47,59,79,61,97,73,67,83,71,113,107,131,89,151,101,103,167,109,127,157,173,163,139,149,181,211,283,137,197,313,269,223,233,179,191,281,229,227,271,563,199,251,277,239,193,307,379,317,241,293,373,311,331,257,367,347,349,409,821,419,337,509,449,401,389,677,383,647,557,541,443,709,263,457,467,421,479,569,941,397,487,353,491,359,653,673,503,829,577,761,619,431,839,1013,641,751,683,463,1187,461,1877,631,743,439,1129,433,739,1289,719,997,1123,1571,887,1063,857,991,1681,1033,547,983,2153,607,661,659,3529,523,1153,2633,521,499,919,593,1201,643,617,1777,1171,1151,937,1447,1607,1109,3149,1091,1237,1051,1021,1493,859,1823,773,1367,1319,2543,1307,1223,1103,1381,1867,947,3571,571,1087,1499,811,1733,971,883,877,1277,10909,1009,3361,787,1321,587,809,733,769,613,853,967,1543,1019,2099,863,2551,1931,1531,2137,5669,1987,2609,4603,3779,1511,7949,1031,1283,701,1451,1423,2011,2053,4591,11071,2683,827,3391,599,3137,2531,2503,1097,4889,1567,3557,1811,1789,4241,5051,7817,2969,2017,727,1723,1399,1217,1213,5969,3673,4507,881,1721,7247,6101,3023,7829,9403,6199,3299,5059,2207,3931,1483,3079,1627,3869,2251,11183,1453,2111,2113,1409,1487,2579,2389,2887,2351,911,2339,3109,1889,1093,1609,2803,1429,1901,2789,13841,2287,2663,601,2357,1373,1693,2341,3389,929,1873,1291,1847,2213,1667,7741,1747,2267,2081,2293,10357,8321,4253,7213,1783,1549,3067,3623,823,2953,6571,3271,1663,1061,5003,3163,2677,1621,5197,953,46141,3569,4271,3019,1601,1699,6089,2069,3517,6091,9007,2699,1999,2767,2437,2939,37831,1933,4219,2243,5693,1117,10993,4987,2971,5371,8629,5879,4217,2617,3889,4999,6229,17957,104347,1583,6689,16381,6971,12899,10331,1973,4243,14639,5237,6113,797,3313,2273,8123,2749,1039,9263,1361,1669,1951,6803,1759,2027,20333,10513,2129,4817,1523,3727,3127,29959,12619,6599,10939,2269,2879,3259,9857,757,9901,12241,5623,6197,3461,2063,1279,17359,2963,14387,9173,12659,5527,5671,2707,7193,3701,7349,12433,11251,4723,977,8297,1801,2477,3631,17291,3037,3929,7129,2447,3217,10159,2689,7879,8737,2801,7681,2161,3089,1697,5923,3511,6827,5737,19801,8627,72313,2473,106397,1439,9377,77863,2659,15083,6361,10867,15131,32233,1259,12809,2837,19991,4289,70901,2237,14327,691,1249,3767,1297,5779,7237,110023,6247,1597,11887,2309,3181,10691,2671,6563,4423,4099,1741,22577,12907,22739,3671,1753,6133,3257,4871,3677,6427,1303,8467,2687,6421,8233,5987,2621,7559,39503,4993,3301,1979,3119,6869,8501,9167,3541,3307,11701,4937,5351,4049,3911,15661,1997,907,2777,7591,3011,3499,1301,6451,3659,3547,13381,1181,9001,3877,9949,16693,1163,15349,6131,1229,4307,8923,6397,1613,1831,3329,4327,40591,3919,9293,3539,1553,8941,33601,23879,21407,36857,2297,13043,12347,3583,31883,1709,12757,6221,2039,20323,1879,102061,2029,3373,20897,3469,14447,40993,64811,16649,25799,5113,4451,93179,28627,439063,9241,71719,1427,3167,725723,241807,958289,513053,13291,326449,90703,196579,1027003,197341,18041,20921,24169,8221,40357,255847,80513,468371,17729,519427,65437,58439,258443,24109,18583,857419,92369,75937,33773,127033,66587,2861,42821,6277,210437,3719,5483,50459,11633,596707,43661,159407,23227,58741,107881,2372141,36979,2851,212671,3821,2393,25097,9967,13729,114769,72053,194309,194989,27617,5701,9619,11351,421559,12449,402559,10243,32203,18719,577007,559201,716173,122011,107057,22073,35107,9479,9133,4691,3457,4001,50423,8831,8363,21841,149867,66499,28867,53173,8237,4159,303529,28961,13217,5023,7013,99497,5399,172969,4597,4877,5179,55813,7481,7057,60737,27103,5647,85037,48341,45659,13199,58549,97973,7151,8677,27239,39779,41687,125743,213589,8669,6163,1433,30829,7937,26849,700751,44843,2311333,31013,1389587,16349,14633,1657,16139,386303,172259,7187,196171,195281,9719,47387,145687,6343,113089,287801,4127,598487,1579051,390211,76283,6389,59567,4261,114901,267727,1871447,1861,117353,8107219,11621,13093,77617,16223,16883,4673,23917,4153,16069,4951,10139,11813,18427,12437,76387,11003,21227,4991303,13187,3041,5147,3559,82699,101483,287219,472541,17837,32423,2557,66697,3169,11321,752299,704303,25939,8017,3463,22147,236507,227569,2719,3881,12697,4909,78191,348731,9791,280373,7867,38639,3229,24337,184879,21997,5119,96289,51839,1801913,135617,2203,30097,141443,28031,16067,16799,24413,12823,6521,9811,20359,234463,15443,1212121,46489,18379,63391,15551,188273,230353,20879,2927,7669,51349,104119,24181,2239,3851,4621,28771,382253,9461,13963,29851,24821,12037,88747,19571,3413,13619,28591,26489,36709,9199,50817757,8009,7811,3643,38651,39181,6733,77471,10333,8821,2087,55243,65269,1185697,14891,19301,446123,2833,2684611,10133,28597,75917,73061,79159,4561,426193,11347909,93893,15991,18401,12868027,18947,6761,1913,17609,2198003,675187,127597,523793,55163,22613,182803,80527,99089,145177,11393,4457,24023,42643,74887,6011,1076297,72221,544171,177091,4643,2417,73523,70667,173267,11437,80447,13171,49739,147229,332467,13789,288853,42509,47857,182239,7333,38327,78203,2207017,9029,14009,3251,25469,80683,6607,198571,9721,26561,10009,2347,15601,7351,21157,7759,16603,2549,10663,8219,23537,21023,72953,6857,38047,4363,3923,5309,158017,80909,1742249,1457419,56671,378823,2539,4441,245899,35797,11119,2819,180751,96527,3433,623221,27793,122131,64717,29423,16451,117731,38449,42461,11959,182027,5107,10837,2383,7877,4549,47293,170123,36319,43013,20549,89491,3761,41243,27917,5087,3847,3833,13553,94613,24419,3798107,208213,224131,134339,387853,3331,13177,606311,118799,2741,6313,47148307,4463,8329,29153,8089,11471,3527,35879,73277,19717,16561,892439,156371,32839,6203,1430279,119653,284413,89273,3337777,4337,9103,4073,7019,15173,26189,11069,207497,5749,11597,4733,207811,8273,10937,89527,44101,27138301,19458107,2617067,18713,3175591,13367,3623821,13331,244753,4177,81071,537001,99793,12683863,21304891,40801,6299,1279661,2467,15277,1312093,816401,24671,10321,361223,40093,8263,153269,78157,201491,14281,16763,11681,12917,10949,60337,30011,8707,18517,28069,12301,9277,303469,6961,17231,10979,11987,292661,17387,84463,2441,59729,37783,453571,22201,9497,7253,376793,372943,923453,32141,58271,6959,3061,7069,13997,225263,1029481,32299,1811683,26227,191071,254489,211969,1192417,31469,13261,370571,15331,1049,211663,5813,1238771,1457891,11467,8191,195479,41947,23563,51169,400739,4447,13691,245591,100769,20399,4481,6997057,15731,125107,150779,317197,9349,16703,4229,38279,8039,12539,54979,81343,554923,2481851,27449,5689,16273,1619,54101,9281,24077,58733,9551,9623,94837,37699,9109,116969,5233,65899,7181,11093,35747,12997,30029,2600453,3863,40063,5939,4013,158129,27647,68389,10099,7517,44917,39241,2131,146743,4799,43711,9817,36793,109537,19379,34883,18587,3359,2141,11047,22699,36307,1559,18131,14411,4021,24421,17539,13207,14057,199877,18223,9787,196663,49789,3739,13921,19813,57571,108803,41759,354479,104311,13667,194101,1833157,4099517,172517,4679,81841,20509,2843,19501,26177,15451,41357,597187,93103,38377,31387,102533,16453,1074299,192601,34231,3491,2784871,77659,3253,29311,7331,3449,115259,4651,5639,79433,66467,426311,6529,1564363,21613,69557,6151,44273,2377,245527,49787,155377,28979,10501,130469,19237,186859,17093,36973,30431,2658203,34651,3733,2647,4057,18371,8563,8927,7703,9907,111871,14533,6493,95189,2472227,8311,92683,50441,3917,2371,3386857,1238921,14549,4903,56210591,2116651,38611,198277,22367,4259,36877,8389,42043,38543,426077,25747,49363,31019,21323,1090613,2065429,152791,30931,7873,2423,24229,33127,26021,3607,5867,63421,12979,55667,136739,26683,13613,242483,40693,26017,10667,53693,21937,21433,142591,111577,40177,33391,100361,14081,6047,2143,29297,10337,32309,188983,4339,22937,75781,220543,16937,86263,22973,3691,19997,10223,4201,29759,13931,9851,1489,83857,58099,109609,9689,305593,143999,39341,357083,888157,142433,101627,434459,10643483,12479,62539,58073,524047,19427,245983,42403,3209,7951,12161,15347,553193,30089,4397,1143193,16447,36947,44179,379087,44089,46811,148303,9431,473953,76949,118163,1471,57367,52009,25147,14983,26893,14369,6547,6271,93239,12713,10589,59671,5591,14759,53549,5081,19609,25573,59159,181943,39239,747463,29287,7477,273181,6841,28123,139267,35363,12373,66089,580529,62299,6791,100999,136751,58189,37139,1671437,2209853,1481,7121,21193,2711,2221,50129,6793,273929,64927,23869,3343,597781,139949,22093,585551,47059,43133,172607,8779,109819,3581,56053,107981,3637,24989,70373,9397,21821,5171,443867,3221,35023,67189,723263,317771,22921,1396819,14879,6577,727241,8623,21061,4973,89519,12959,173431,3518413,495589,26627,7757,12022303,5416303,2441809,543637,304961,14946797,5347,224633,160639,629143,94021,165367,5857,25943,12391,1993,16103,12263,14767,11131,188677,100343,6691,26993,4513,4297,159779,113279,757291,8243,5839,504677,10079,94151,27739,92639,17431,8269,12071,9437,55949,9283,6217,36017,12473,12569,51353,16477,5413,188311,5431,15439,4027,17389,12547,4493,95723,421501,33721,39521,24767,2399,6121,40699,6553,7541,37379,5437,4919,79697,4129,6863,89293,6673,22159,7027,24517,72481,36313,13469,12583,48299,2797,9539,267199,114599,126547,112691,6373,18553,23081,8819,2521,26879,116141,109097,17191,14713,34513,14813,31271,290141,5333,158663,2601817,264553,816691,2083,169843,5573471,13241,19447,54181,8807,17317,7699,5717,37199,2729,6269,64279,64499,14071,1025029,440651,420191,342569,130769,38851,12781,189353,21871,334861,11927,7657613,560137,32801,5827,10889,51203,71261,162709,927541,7547,12853,857431,1104119,22079,389927,175811,600239,55889,134047,1700269,37633,6581,41491,54367,5303,8641,53149,104971,27953,129527,67559,20231,15541,8069,1949,49823,53197,3203,7489,69539,22109,9209,115553,64301,24907,3001,163811,68743,121351,36187,1069,25037,35753,2731,5507,1871,4091,102539,28547,401839,41941,987809,235747,39047,5323,28409,406037,223759,665747,2167519,3467,6829,5903,1046849,9679,23549,140831,18217,29429,28163,594899,11833,74959,22441,219649,6653,8429,43499,22247,5443,10487,18521,40361,5279,12829,8377,784313,5227,193811,3943,225629,6737,81749,224629,15497,44483,167329,42293,281033,373777,10399,4759,181609,17747,3947,2713,8837,43607,58693,134867,8521,20357,1459,2179,6659,618757,3769,632447,29473,98143,250673,14783,33613,8419,5189,2693]
private def x40 : List ℕ := [8807,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y40 : List ℕ := [9397,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def bits : ℕ := 1323330631258780121472020024534865496245126855641879843608139209318556486813711379057833085261592264096467291338188113366033421495478222546792650914943802006876789640649632465462674802207515172767230233373635112266152583526016244266193509082648740773531930396953484010736979965093447123495449684986006761202633303779072172335222197405637314353191324340440783960746274822241978758165225831854477894695101833545797109572981767184059879383066106105973504644833135905160507083520382695804912754160212709265926020055562668339769046609626636920772101591120123246692770606532831175351455735342368974444724416435513009383273544243289987429015531896296122438565283893806931392720357113684132599703260383534168465581967435262001960330879071763462398558525872575030478812896882269624467545236050517319992250191872309467277081163643504551922259351090637013779959684979431920919766011226774959159388724632886230950993080606240320467964475286398664051777108871852180381708492488106275540891058317351906176173130377394940395219348163249989110131208672768705344959008552283454214441042794047043444392589782003363575247009292611047346416620328466627813475265750794805398633676559034456011666679212719301638349008863240898439660317500221266298960327396358679371010265357652810697591259555152037629816241605469144190549921278015339446187254137526251823566998614572749419589880814708479229294139315240935777446243365770774228881137578652817102511884142442287078999235824485465454494000168029743554094628556713080598754667048589505206224574649141625024944586513951747567263960348880612279786679671316276054498780167460594203651021681820396780552203874253155210355829000994111927431430906159870798444539866327874546639166331076218972858771793342344847403260754599864932015944567045086593656169651828057946982687174040146477805775937479149713979366507974946582746631284494755686380267619845621357965774726498626523838191155655102669569982286710018754330769896219430780275997769788851826943212592929576738140046724639919863725391618520618282048480979497363964581054632467441703737951198906524588907683742921471889019191646128396391482522132397067973848630292617695294830800808471687583925807633859297989923110723877223227190380248778400261068559349866489863544678758747718505081429981557032949366967330473830388062814995603508046246674846356700558961035376333762890355279092357798362384458057935588415327136934148876263595102951771538407552213029006692480183436872846257160323278035378278516931108693056049790842766979611845506077871793737844879534600544420206135587684438404075033158896832533023406661460634487523469773473069980547214596852931320348228906324303295474339376093426126308812120793518680208034867861054600436737487341635122597745532390369527423222996768508407071558700025118907135436212742933408639306588449825176431698423697028301340234598946378442579628091138114776741844566896361810399048076810016575609429893442104820562338872401135306679509999009472629043476281564277785231711079989977763607270215362690924362712969170755593258172160974581893915422946058373967075146957760023063829645005992911024061043087039420629351189355235939047870520206529261086096932943620290256240443285484191849546741113235843443655053303061643938355304853935484904037653960575402867065180798458216898407765680374894456200247374310741283157608048573280161155032364707243673377830637412715489899707131700008201799389712340189160447501334879311922748372804956214197532807191381271227691584805256521045065583468730680074093824354013943872612980788224654530806052489712165065126112002477401548519712565596743618293715398053390972816327307946662535413292925052201257722220497054462769909046030459407432578950657576583967032386836777589867316755450858913465018289634714347425376740272536219407031871119736973486690829011916593370517175818381726536089814778824125080325593418496079928458102016767278815941550895859311091250871973226285657650252264788033488103760018866795899323562834868290307900647921036579043221494274532544162292120045768002395832938608808162205439326505550458152488185920638801144404001963491786109355668074235205139031867189805732103223332331833110119301032831550639250245067311272320701059734521632623973973716468137012894318736176347515588092056520519854340376748270745518811118857894489733379993922216123342862846489581564448381588511199250774103768672598299257983114845316463839388526070365971381908685635808428287828342369668510146642939748727421868176095448579250731956982874164028079015313714828748432974581688282825939212524755314503009607694588999070874786718215635540
private def holes : List (List ℕ × List ℕ × ℕ) := []
set_option profiler true in
theorem checked : packedCheck book 256 bits factors holes x40 y40 13183 = true := by decide +kernel
theorem kills {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hh : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False) :
    St P x40 y40 13183 → False :=
  packed_sound C book 256 bits factors holes hh x40 y40 13183 checked
end Erdos1052GammaIntervalChunkProfile
#print axioms Erdos1052GammaIntervalChunkProfile.checked
#print axioms Erdos1052GammaIntervalChunkProfile.kills
/- END GammaIntervalChunkProfile.leanpart -/
#print axioms Erdos1052GammaStateCacheProfiles.valid1
#print axioms Erdos1052GammaStateCacheProfiles.valid2
#print axioms Erdos1052GammaStateCacheProfiles.valid3
