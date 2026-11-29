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
The bounded primitive W checker uses untrusted residue-bucket products, accepting
a gcd only after checking it is a strict proper divisor. Primitive Boolean
loops follow @kleinebossie's accepted Wall6 proof (commit7f2f7139).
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
def rejected (X Y F : List ℕ) (N L q : ℕ) : Bool :=
  Nat.blt q N || Nat.ble L q || memL q X || memL q Y || hasFactor q F

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem rejected_true_iff (X Y F : List ℕ) (N L q : ℕ) :
    rejected X Y F N L q = true ↔ Erdos1052FullSourceWindow.rejected X Y F N L q = true := by
  simp only [rejected, Erdos1052FullSourceWindow.rejected, Bool.or_eq_true,
    Nat.blt_eq, Nat.ble_eq, memL_true, hasFactor_true, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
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
theorem shared_true_iff (X Y F : List ℕ) (N L : ℕ) (f : ℕ → ℕ) :
    sharedWindow X Y F N L f = true ↔
      Erdos1052FullSourceWindow.sharedSourceWindowOk X Y F N L f = true := by
  simp only [sharedWindow, Erdos1052FullSourceWindow.sharedSourceWindowOk,
    List.all_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq,
    Bool.not_eq_true', beq_false_iff, decide_eq_true_eq, beq_iff_eq, Nat.dvd_iff_mod_eq_zero,
    rejected_true_iff]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def threeWindow (X Y F : List ℕ) (N L : ℕ) : Bool :=
  let S := succProd X
  (List.range 5).all (fun j => (List.range (Nat.log2 L + 1)).all (fun i =>
    Nat.beq i 0 || Nat.beq j 0 || Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 ||
      rejected X Y F N L (2 ^ i * 3 ^ j - 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem three_true_iff (X Y F : List ℕ) (N L : ℕ) :
    threeWindow X Y F N L = true ↔
      Erdos1052FullSourceWindow.threeWindowOk X Y F N L = true := by
  simp only [threeWindow, Erdos1052FullSourceWindow.threeWindowOk,
    List.all_eq_true, Bool.or_eq_true, Nat.beq_eq, decide_eq_true_eq,
    beq_iff_eq, rejected_true_iff]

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
    Erdos1052FullSourceWindow.capacityWindowOk X Y F hs N L = true := by
  simp only [capacityWindow, List.all_eq_true] at h
  simp only [Erdos1052FullSourceWindow.capacityWindowOk, List.all_eq_true]
  intro d hd j hj i hi
  by_cases hdL : d ≤ L
  · have hh := h d (mem_subProdsLe L (opens X) hpos d hd hdL) j hj i hi
    simp only [Bool.or_eq_true, Nat.beq_eq, memL_true, rejected_true_iff] at hh
    simpa only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] using hh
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
      have hr : Erdos1052FullSourceWindow.rejected X Y F N L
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
    ((shared_true_iff X Y F N L f).mp hcheck)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem three_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hp3 : 3 ∣ p + 1)
    (hpure : ∀ c, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3)
    (hcheck : threeWindow X Y F N L = true) : L ≤ p :=
  Erdos1052FullSourceWindow.three_bound C h hp hpX hp3 hpure
    ((three_true_iff X Y F N L).mp hcheck)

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

end Erdos1052GammaFastWindows

namespace Erdos1052GammaFastTail
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd ledgerLeft)
open Erdos1052GammaFiniteSourceTail (β mersenneTail individual_tail capacity_tail)
open Erdos1052ChargedRootTail (gamma)
open Erdos1052GammaNatGap
open Erdos1052SupportedMersenneProduct (survivors cutoff survivor_ge)
open Erdos1052GammaFastWindows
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

end Erdos1052GammaFastTail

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

namespace Erdos1052GammaFastCore
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def bucket (k : ℕ) : ℕ := (if Nat.blt k 128 then (if Nat.blt k 64 then (if Nat.blt k 32 then (if Nat.blt k 16 then (if Nat.blt k 8 then (if Nat.blt k 4 then (if Nat.blt k 2 then (if Nat.blt k 1 then 15677 else 10670059) else (if Nat.blt k 3 then 125017110010555930763 else 1690112241544211)) else (if Nat.blt k 6 then (if Nat.blt k 5 then 348203205348851 else 435568843) else (if Nat.blt k 7 then 2682907265778098687 else 20668650684646309))) else (if Nat.blt k 12 then (if Nat.blt k 10 then (if Nat.blt k 9 then 5274430018214198032549536403 else 166305538427263) else (if Nat.blt k 11 then 1 else 183668454187)) else (if Nat.blt k 14 then (if Nat.blt k 13 then 49929580896023 else 4016506932995371) else (if Nat.blt k 15 then 7769142912607 else 492120047870735708001577)))) else (if Nat.blt k 24 then (if Nat.blt k 20 then (if Nat.blt k 18 then (if Nat.blt k 17 then 25011218604299 else 36888625857287) else (if Nat.blt k 19 then 2184847528333 else 11682401)) else (if Nat.blt k 22 then (if Nat.blt k 21 then 2807026441 else 1) else (if Nat.blt k 23 then 19684036661 else 2756900677))) else (if Nat.blt k 28 then (if Nat.blt k 26 then (if Nat.blt k 25 then 15448276445694183924158147 else 12373074763748553431) else (if Nat.blt k 27 then 260150359669415607752819 else 46010593957)) else (if Nat.blt k 30 then (if Nat.blt k 29 then 3466456117 else 141550927915231) else (if Nat.blt k 31 then 3315022783 else 1768918418369969))))) else (if Nat.blt k 48 then (if Nat.blt k 40 then (if Nat.blt k 36 then (if Nat.blt k 34 then (if Nat.blt k 33 then 59110757315087 else 17231) else (if Nat.blt k 35 then 25358442757 else 25011174060685244798131882411)) else (if Nat.blt k 38 then (if Nat.blt k 37 then 122605495709 else 37547199811369095739) else (if Nat.blt k 39 then 1449481203277894657136171 else 2233333007537))) else (if Nat.blt k 44 then (if Nat.blt k 42 then (if Nat.blt k 41 then 369671578189724883421 else 197108304749450683) else (if Nat.blt k 43 then 52993 else 19914698759124339323)) else (if Nat.blt k 46 then (if Nat.blt k 45 then 37052447560301 else 125857492365932762363) else (if Nat.blt k 47 then 50698375143234995540449 else 38044688062134080279)))) else (if Nat.blt k 56 then (if Nat.blt k 52 then (if Nat.blt k 50 then (if Nat.blt k 49 then 4652819 else 67301504541493) else (if Nat.blt k 51 then 24785326261099 else 76217930427796151609)) else (if Nat.blt k 54 then (if Nat.blt k 53 then 10200409 else 100512430126266947) else (if Nat.blt k 55 then 157 else 119403458940713559743))) else (if Nat.blt k 60 then (if Nat.blt k 58 then (if Nat.blt k 57 then 22507 else 24917931139061789) else (if Nat.blt k 59 then 7156192730202889 else 143658795925961)) else (if Nat.blt k 62 then (if Nat.blt k 61 then 515549 else 479084423) else (if Nat.blt k 63 then 17697343 else 1836452458663)))))) else (if Nat.blt k 96 then (if Nat.blt k 80 then (if Nat.blt k 72 then (if Nat.blt k 68 then (if Nat.blt k 66 then (if Nat.blt k 65 then 4158220333 else 653) else (if Nat.blt k 67 then 100286657 else 2255419974497)) else (if Nat.blt k 70 then (if Nat.blt k 69 then 1141972463 else 14906686583) else (if Nat.blt k 71 then 28591 else 44942973212367379))) else (if Nat.blt k 76 then (if Nat.blt k 74 then (if Nat.blt k 73 then 6726469 else 794272017106227689) else (if Nat.blt k 75 then 228128777 else 3938735153)) else (if Nat.blt k 78 then (if Nat.blt k 77 then 489752106605381 else 254094193) else (if Nat.blt k 79 then 800449983701 else 10142020949)))) else (if Nat.blt k 88 then (if Nat.blt k 84 then (if Nat.blt k 82 then (if Nat.blt k 81 then 30074854541863 else 211650756802740793661) else (if Nat.blt k 83 then 26149 else 31379693657640131)) else (if Nat.blt k 86 then (if Nat.blt k 85 then 1499 else 428257) else (if Nat.blt k 87 then 15924847453 else 486531905479))) else (if Nat.blt k 92 then (if Nat.blt k 90 then (if Nat.blt k 89 then 6113 else 1216673659907) else (if Nat.blt k 91 then 857 else 2340986987)) else (if Nat.blt k 94 then (if Nat.blt k 93 then 1825695138201575206997 else 5307284423606396369) else (if Nat.blt k 95 then 4248119 else 14122230919673718823))))) else (if Nat.blt k 112 then (if Nat.blt k 104 then (if Nat.blt k 100 then (if Nat.blt k 98 then (if Nat.blt k 97 then 6285858188608619 else 577312127976637) else (if Nat.blt k 99 then 3234400983743 else 2612994511119259)) else (if Nat.blt k 102 then (if Nat.blt k 101 then 91287379 else 414053903737249) else (if Nat.blt k 103 then 7274320127 else 13831038071))) else (if Nat.blt k 108 then (if Nat.blt k 106 then (if Nat.blt k 105 then 15827541733 else 109547401) else (if Nat.blt k 107 then 6030308150481447706958233 else 1346414234547397)) else (if Nat.blt k 110 then (if Nat.blt k 109 then 8986331 else 95821018829) else (if Nat.blt k 111 then 762462616300396681387 else 280493)))) else (if Nat.blt k 120 then (if Nat.blt k 116 then (if Nat.blt k 114 then (if Nat.blt k 113 then 24988849 else 1259913963653) else (if Nat.blt k 115 then 789469611388948463933 else 45385537)) else (if Nat.blt k 118 then (if Nat.blt k 117 then 39848586139 else 67752894683529116115881) else (if Nat.blt k 119 then 66007307 else 1121326800227))) else (if Nat.blt k 124 then (if Nat.blt k 122 then (if Nat.blt k 121 then 4843932246899 else 10868794031) else (if Nat.blt k 123 then 830271388966603583 else 120629)) else (if Nat.blt k 126 then (if Nat.blt k 125 then 9012089 else 27879314793745082539) else (if Nat.blt k 127 then 457365264420787 else 619028998465724295089))))))) else (if Nat.blt k 192 then (if Nat.blt k 160 then (if Nat.blt k 144 then (if Nat.blt k 136 then (if Nat.blt k 132 then (if Nat.blt k 130 then (if Nat.blt k 129 then 632633260620949139 else 807283441842435893) else (if Nat.blt k 131 then 47734108759564379 else 48507843149)) else (if Nat.blt k 134 then (if Nat.blt k 133 then 3382635701 else 214410181) else (if Nat.blt k 135 then 29012273 else 67737811))) else (if Nat.blt k 140 then (if Nat.blt k 138 then (if Nat.blt k 137 then 829 else 131531) else (if Nat.blt k 139 then 627422371 else 62628143)) else (if Nat.blt k 142 then (if Nat.blt k 141 then 30762435479 else 4215095039088771030293) else (if Nat.blt k 143 then 270032895301149816581368979581 else 18002245455301)))) else (if Nat.blt k 152 then (if Nat.blt k 148 then (if Nat.blt k 146 then (if Nat.blt k 145 then 88409 else 407993167) else (if Nat.blt k 147 then 14168263 else 411415037067598511)) else (if Nat.blt k 150 then (if Nat.blt k 149 then 27638053549047297638592977 else 467282861) else (if Nat.blt k 151 then 128006657018761 else 31723639))) else (if Nat.blt k 156 then (if Nat.blt k 154 then (if Nat.blt k 153 then 18091 else 1868369) else (if Nat.blt k 155 then 9203155272629 else 32575604085958815991)) else (if Nat.blt k 158 then (if Nat.blt k 157 then 1028330738873033 else 48230197209211) else (if Nat.blt k 159 then 2807093 else 4075450073280479))))) else (if Nat.blt k 176 then (if Nat.blt k 168 then (if Nat.blt k 164 then (if Nat.blt k 162 then (if Nat.blt k 161 then 7619604739057 else 241635679) else (if Nat.blt k 163 then 774270252787 else 74690588105017)) else (if Nat.blt k 166 then (if Nat.blt k 165 then 1449867641 else 2140886099069771) else (if Nat.blt k 167 then 26297473 else 7830125329189013))) else (if Nat.blt k 172 then (if Nat.blt k 170 then (if Nat.blt k 169 then 746961921661477 else 760243620187) else (if Nat.blt k 171 then 3241880227 else 89)) else (if Nat.blt k 174 then (if Nat.blt k 173 then 3888018259 else 1) else (if Nat.blt k 175 then 108308131 else 157)))) else (if Nat.blt k 184 then (if Nat.blt k 180 then (if Nat.blt k 178 then (if Nat.blt k 177 then 179 else 341637066710750021226581) else (if Nat.blt k 179 then 1108193311 else 328136971)) else (if Nat.blt k 182 then (if Nat.blt k 181 then 11049943 else 84107) else (if Nat.blt k 183 then 11937413 else 547846091645426089))) else (if Nat.blt k 188 then (if Nat.blt k 186 then (if Nat.blt k 185 then 8023 else 1570625573723513) else (if Nat.blt k 187 then 3707560317940261 else 2243862683)) else (if Nat.blt k 190 then (if Nat.blt k 189 then 3840833 else 530000897483) else (if Nat.blt k 191 then 5213133817953553 else 15611)))))) else (if Nat.blt k 224 then (if Nat.blt k 208 then (if Nat.blt k 200 then (if Nat.blt k 196 then (if Nat.blt k 194 then (if Nat.blt k 193 then 1968612416737 else 21930941446573818961) else (if Nat.blt k 195 then 205085148520998718986328157 else 54205130131)) else (if Nat.blt k 198 then (if Nat.blt k 197 then 20109361 else 631) else (if Nat.blt k 199 then 5869713619942289071 else 1076321459866280161))) else (if Nat.blt k 204 then (if Nat.blt k 202 then (if Nat.blt k 201 then 26329 else 436539879731) else (if Nat.blt k 203 then 1454233340028496873 else 390208851010101377233849)) else (if Nat.blt k 206 then (if Nat.blt k 205 then 12091 else 1) else (if Nat.blt k 207 then 710613787353089 else 109201529)))) else (if Nat.blt k 216 then (if Nat.blt k 212 then (if Nat.blt k 210 then (if Nat.blt k 209 then 12695084405707149119 else 123579360938323) else (if Nat.blt k 211 then 373 else 1236415570331)) else (if Nat.blt k 214 then (if Nat.blt k 213 then 215009 else 187942008647764497133387) else (if Nat.blt k 215 then 26978917673 else 120139476357361543))) else (if Nat.blt k 220 then (if Nat.blt k 218 then (if Nat.blt k 217 then 817120464943 else 104409835757) else (if Nat.blt k 219 then 580924511602493 else 7022483355676784688061)) else (if Nat.blt k 222 then (if Nat.blt k 221 then 390906575341338059 else 137154942037) else (if Nat.blt k 223 then 79 else 719436525409187))))) else (if Nat.blt k 240 then (if Nat.blt k 232 then (if Nat.blt k 228 then (if Nat.blt k 226 then (if Nat.blt k 225 then 3928805179218417223028131 else 143332651093128617) else (if Nat.blt k 227 then 3572507 else 826725721211209)) else (if Nat.blt k 230 then (if Nat.blt k 229 then 2306932794533089 else 412111108322773) else (if Nat.blt k 231 then 528481 else 20039545797875503))) else (if Nat.blt k 236 then (if Nat.blt k 234 then (if Nat.blt k 233 then 1836878758540471 else 65234503974305137) else (if Nat.blt k 235 then 96414542374306948469 else 11157361099)) else (if Nat.blt k 238 then (if Nat.blt k 237 then 3040619 else 22683434338990677127) else (if Nat.blt k 239 then 2899879 else 14173720544681)))) else (if Nat.blt k 248 then (if Nat.blt k 244 then (if Nat.blt k 242 then (if Nat.blt k 241 then 157450303 else 5776247696773) else (if Nat.blt k 243 then 254311661996731 else 171924860923)) else (if Nat.blt k 246 then (if Nat.blt k 245 then 745703459 else 375073) else (if Nat.blt k 247 then 21501929945439989 else 127280303946431))) else (if Nat.blt k 252 then (if Nat.blt k 250 then (if Nat.blt k 249 then 978521078276761 else 166442519899) else (if Nat.blt k 251 then 62916277736012621 else 6101)) else (if Nat.blt k 254 then (if Nat.blt k 253 then 3086197217 else 709925622185821373) else (if Nat.blt k 255 then 651054157993 else (if Nat.blt k 256 then 189412777 else 1)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def windowWitness (q : ℕ) : ℕ := bucket (q % 257)
end Erdos1052GammaFastCore

namespace Erdos1052GammaFastCoreEncoded4096
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd ledgerLeft lowOk low_kill incl excl)
open Erdos1052GammaFastTail (individualOk_false capacityOk_false)
open Erdos1052GammaFastCore (upOk up_kill windowWitness)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  Erdos1052GammaFastCore.winOk windowWitness X Y F N N'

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
  Erdos1052GammaFastTail.individualOk X Y F N
    (codes.map (floorOffset X N)) (floorOffset X N jcode)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def capacityOk (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (jcode : ℕ) : Bool :=
  let hs := codes.map (candidate X)
  Erdos1052GammaFastTail.capacityOk X Y F N (hs.map (fun q => q - N))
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
    exact sound C F holes hholes child X Y (candidate X code) h.2 (Erdos1052GammaFastCore.extend windowWitness C hs h.1)
  | d child, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true] at h
    exact sound C F holes hholes child X Y (2 * N - 1) h.2 (Erdos1052GammaFastCore.extend windowWitness C hs h.1)
  | b t1 t2, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hy : N ∈ P
    · exact sound C F holes hholes t1 (N :: X) Y N h.1.2 (incl hs hy h.1.1)
    · exact sound C F holes hholes t2 X (N :: Y) N h.2 (excl hs hy)
  | t _ _, _, _, _, h, hs => individualOk_false C hs (by simpa only [check, individualOk] using h)
  | c _ _, _, _, _, h, hs => capacityOk_false C hs (by simpa only [check, capacityOk] using h)

end Erdos1052GammaFastCoreEncoded4096

namespace Erdos1052GammaFastCoreEncoded4096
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

end Erdos1052GammaFastCoreEncoded4096

namespace Erdos1052GammaFastCoreEncoded4096
open CodeTree
open Erdos1052Sole3FiveOddCertificate (Ctx St)
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def codebook : CodeTree := (branch (branch (branch (branch (branch (leaf 2566) (branch (branch (branch (leaf 23046) (branch (branch (leaf 651) (leaf 15370)) (leaf 30734))) (leaf 25606)) (branch (leaf 10260) (leaf 23042)))) (branch (branch (branch (branch (branch (branch (leaf 3844) (leaf 21123)) (branch (branch (leaf 656) (leaf 21128)) (branch (leaf 143363) (branch (leaf 7687) (leaf 7812))))) (branch (branch (branch (branch (leaf 17923) (leaf 25616)) (branch (leaf 32002) (leaf 42245))) (branch (branch (leaf 81946) (leaf 92171)) (branch (leaf 133127) (branch (leaf 1420) (leaf 2704))))) (branch (branch (branch (branch (leaf 3206) (leaf 5767)) (branch (leaf 6532) (leaf 20503))) (branch (branch (leaf 25735) (leaf 33283)) (branch (leaf 40987) (leaf 42370)))) (leaf 20495)))) (leaf 30724)) (branch (leaf 2564) (leaf 10246))) (branch (leaf 1284) (branch (branch (branch (leaf 51210) (branch (leaf 41606) (branch (branch (branch (leaf 51333) (leaf 62722)) (branch (leaf 64003) (leaf 81944))) (leaf 133)))) (branch (branch (leaf 1413) (leaf 10258)) (branch (branch (leaf 5264) (leaf 12807)) (branch (leaf 46087) (leaf 51331))))) (branch (leaf 20494) (branch (leaf 3842) (branch (branch (leaf 102410) (branch (branch (leaf 84490) (leaf 122897)) (leaf 3846))) (leaf 3202)))))))) (branch (branch (leaf 1286) (branch (branch (leaf 652) (branch (leaf 1410) (branch (leaf 2567) (branch (leaf 772) (branch (leaf 8) (leaf 5122)))))) (branch (branch (leaf 20492) (branch (branch (branch (leaf 12810) (leaf 15492)) (branch (leaf 82562) (branch (leaf 6530) (leaf 7689)))) (branch (branch (branch (leaf 7811) (leaf 10259)) (branch (leaf 15499) (leaf 20630))) (leaf 42246)))) (branch (leaf 2574) (leaf 7684))))) (branch (branch (branch (leaf 15364) (branch (branch (branch (branch (branch (leaf 122885) (leaf 122896)) (leaf 5257)) (branch (leaf 15490) (leaf 20498))) (branch (branch (leaf 23047) (branch (branch (branch (branch (branch (leaf 256004) (leaf 256007)) (branch (leaf 286722) (leaf 286729))) (leaf 777)) (leaf 258)) (leaf 11527))) (leaf 6406))) (leaf 770))) (branch (branch (leaf 46082) (branch (leaf 2690) (leaf 5762))) (leaf 25602))) (branch (leaf 644) (branch (branch (branch (leaf 10253) (branch (leaf 1285) (leaf 5138))) (branch (branch (branch (leaf 23170) (leaf 84483)) (branch (branch (leaf 30738) (leaf 30859)) (branch (leaf 128002) (branch (leaf 1418) (leaf 2584))))) (branch (branch (branch (branch (leaf 3203) (leaf 5139)) (branch (leaf 5254) (leaf 5261))) (branch (branch (leaf 7694) (leaf 10370)) (branch (leaf 20501) (leaf 20626)))) (branch (branch (branch (leaf 41106) (leaf 51334)) (branch (leaf 61573) (leaf 66564))) (branch (branch (leaf 82566) (leaf 92163)) (branch (leaf 92292) (leaf 122889))))))) (branch (leaf 32) (leaf 12806))))))) (leaf 0)) (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (leaf 286726) (branch (leaf 1417) (leaf 1422))) (branch (branch (leaf 2577) (leaf 2582)) (branch (leaf 3847) (leaf 5263)))) (branch (branch (branch (leaf 11529) (leaf 15501)) (branch (leaf 16002) (leaf 20616))) (branch (branch (leaf 21251) (leaf 25734)) (branch (leaf 41111) (leaf 41610))))) (leaf 2571)) (branch (leaf 10262) (leaf 10380))) (branch (branch (leaf 21126) (branch (branch (branch (branch (leaf 46096) (leaf 61464)) (branch (leaf 71690) (leaf 81942))) (branch (branch (leaf 84489) (leaf 84491)) (branch (leaf 92169) (leaf 122904)))) (leaf 2563))) (leaf 20493))) (branch (leaf 647) (leaf 650))) (branch (branch (leaf 147) (branch (leaf 30725) (branch (branch (leaf 15369) (leaf 25609)) (branch (leaf 25730) (leaf 43528))))) (leaf 12802))) (branch (branch (branch (branch (branch (branch (leaf 51209) (leaf 81940)) (branch (leaf 122894) (branch (branch (branch (leaf 123019) (leaf 164484)) (branch (leaf 166404) (leaf 174082))) (leaf 10885)))) (leaf 1294)) (branch (branch (leaf 20496) (branch (leaf 23050) (leaf 92170))) (leaf 1296))) (leaf 25604)) (leaf 5126))) (branch (branch (branch (branch (leaf 2562) (leaf 40980)) (branch (branch (branch (branch (branch (leaf 12812) (leaf 20512)) (branch (leaf 21890) (leaf 25733))) (branch (branch (leaf 30850) (leaf 30857)) (branch (leaf 46092) (leaf 51335)))) (branch (leaf 30727) (leaf 2696))) (branch (branch (leaf 51212) (branch (leaf 776) (leaf 2578))) (branch (branch (leaf 5763) (leaf 6403)) (branch (leaf 20620) (leaf 25607)))))) (leaf 642)) (branch (branch (leaf 30722) (branch (branch (branch (leaf 12805) (leaf 15365)) (branch (leaf 46088) (branch (leaf 51214) (leaf 5142)))) (leaf 6402))) (leaf 1282)))) (branch (branch (branch (branch (branch (leaf 46084) (branch (branch (leaf 5125) (leaf 42243)) (branch (branch (leaf 46085) (leaf 66562)) (branch (leaf 92166) (branch (leaf 136) (leaf 653)))))) (branch (branch (branch (branch (branch (leaf 1922) (leaf 5259)) (branch (leaf 10376) (leaf 10381))) (branch (branch (leaf 30851) (leaf 51216)) (branch (leaf 71685) (leaf 71686)))) (branch (branch (branch (leaf 83203) (leaf 87047)) (branch (branch (leaf 132) (leaf 2697)) (branch (leaf 10383) (leaf 11010)))) (branch (branch (branch (leaf 15495) (leaf 20489)) (branch (leaf 20507) (leaf 23171))) (branch (branch (leaf 35848) (leaf 41105)) (branch (leaf 41605) (leaf 46210)))))) (leaf 51206))) (branch (leaf 10250) (branch (branch (branch (branch (branch (branch (leaf 66567) (leaf 71689)) (branch (leaf 81952) (leaf 84488))) (branch (branch (leaf 87051) (leaf 92295)) (branch (leaf 143367) (leaf 143374)))) (leaf 645)) (branch (branch (leaf 40977) (leaf 133122)) (leaf 2569))) (branch (leaf 10256) (branch (leaf 30723) (leaf 771)))))) (branch (branch (leaf 2568) (branch (branch (leaf 51208) (branch (leaf 12808) (leaf 43523))) (branch (branch (leaf 46083) (branch (leaf 5258) (branch (leaf 5137) (leaf 11650)))) (branch (branch (branch (leaf 30856) (leaf 42247)) (branch (leaf 42248) (leaf 102402))) (leaf 15374))))) (branch (leaf 20) (leaf 2570)))) (branch (branch (branch (branch (branch (leaf 1287) (branch (branch (leaf 20624) (leaf 87044)) (leaf 25603))) (branch (branch (leaf 25612) (leaf 61456)) (branch (branch (branch (branch (branch (leaf 286723) (leaf 260)) (leaf 1414)) (leaf 774)) (leaf 10244)) (branch (leaf 122886) (branch (leaf 12931) (leaf 30855)))))) (leaf 5128)) (branch (leaf 15366) (branch (leaf 12804) (branch (branch (branch (branch (leaf 40984) (leaf 92168)) (branch (branch (leaf 2702) (leaf 3843)) (branch (leaf 5123) (leaf 10371)))) (branch (branch (branch (leaf 15376) (leaf 15378)) (branch (leaf 17924) (leaf 25611))) (branch (branch (leaf 25615) (leaf 43650)) (branch (leaf 46093) (leaf 46211))))) (branch (branch (branch (branch (leaf 92165) (leaf 102411)) (branch (branch (leaf 1295) (leaf 1300)) (branch (leaf 1419) (leaf 2694)))) (branch (branch (branch (leaf 2701) (leaf 5255)) (branch (leaf 7698) (leaf 7813))) (branch (branch (leaf 7816) (leaf 10263)) (branch (leaf 10267) (leaf 10272))))) (branch (branch (branch (branch (leaf 10382) (leaf 12814)) (branch (leaf 15497) (leaf 16643))) (branch (branch (leaf 20632) (leaf 23051)) (branch (leaf 30737) (leaf 40978)))) (branch (branch (branch (leaf 41608) (leaf 46215)) (branch (leaf 51330) (leaf 66569))) (branch (branch (leaf 81937) (leaf 82567)) (branch (leaf 83207) (leaf 83210)))))))))) (branch (branch (leaf 10252) (branch (branch (branch (branch (branch (branch (branch (leaf 84492) (leaf 92174)) (branch (leaf 112643) (leaf 122891))) (branch (branch (leaf 123022) (leaf 128006)) (branch (leaf 143364) (leaf 168964)))) (branch (branch (branch (branch (leaf 655) (leaf 658)) (branch (leaf 780) (leaf 1297))) (branch (branch (leaf 2581) (leaf 3330)) (branch (leaf 3972) (leaf 5768)))) (branch (branch (branch (leaf 6410) (leaf 7819)) (branch (leaf 8962) (leaf 10268))) (branch (branch (leaf 10374) (leaf 11013)) (branch (leaf 12935) (leaf 20510)))))) (branch (branch (branch (branch (branch (leaf 20622) (leaf 20623)) (branch (leaf 21129) (leaf 21130))) (branch (branch (leaf 21772) (leaf 23175)) (branch (leaf 30744) (leaf 30854)))) (branch (branch (branch (leaf 33284) (leaf 33289)) (branch (leaf 35972) (leaf 41112))) (branch (branch (leaf 41609) (leaf 41612)) (branch (leaf 42249) (leaf 42373))))) (branch (branch (branch (branch (leaf 51215) (leaf 51220)) (branch (leaf 56325) (leaf 56328))) (branch (branch (leaf 61472) (leaf 61581)) (branch (leaf 61583) (leaf 66566)))) (branch (branch (branch (leaf 71693) (leaf 81932)) (branch (leaf 81933) (leaf 82563))) (branch (branch (leaf 83205) (leaf 84494)) (branch (leaf 87049) (leaf 122902))))))) (branch (leaf 11523) (leaf 15372))) (branch (branch (leaf 23043) (leaf 35842)) (leaf 42242)))) (branch (branch (branch (branch (leaf 5133) (leaf 51205)) (branch (branch (leaf 11525) (leaf 15493)) (branch (leaf 83204) (branch (branch (branch (branch (leaf 123015) (leaf 123522)) (branch (leaf 124162) (leaf 128005))) (branch (branch (leaf 133125) (leaf 143369)) (branch (leaf 165124) (leaf 165127)))) (leaf 12809))))) (leaf 61446)) (leaf 1292)))))) (branch (branch (branch (branch (branch (branch (branch (branch (leaf 20486) (leaf 20504)) (branch (leaf 21763) (leaf 61450))) (leaf 11522)) (branch (leaf 21762) (branch (leaf 10882) (branch (leaf 5131) (leaf 25610))))) (branch (leaf 20500) (branch (branch (branch (branch (leaf 10247) (leaf 10886)) (branch (leaf 61460) (leaf 71684))) (leaf 61452)) (leaf 51204)))) (branch (branch (leaf 15362) (branch (branch (branch (branch (branch (leaf 21125) (leaf 43525)) (branch (leaf 84486) (leaf 143366))) (leaf 41604)) (leaf 25608)) (leaf 5134))) (branch (branch (branch (branch (leaf 15363) (branch (leaf 12930) (branch (branch (branch (branch (leaf 166402) (leaf 168962)) (branch (leaf 245776) (leaf 250882))) (leaf 5135)) (leaf 6405)))) (branch (leaf 649) (leaf 71682))) (branch (leaf 5124) (leaf 5140))) (branch (branch (branch (leaf 5127) (branch (leaf 5253) (leaf 10257))) (branch (branch (branch (leaf 40975) (leaf 46089)) (branch (leaf 46094) (branch (leaf 5765) (leaf 10379)))) (leaf 23048))) (leaf 18))))) (branch (branch (leaf 646) (branch (branch (branch (leaf 61444) (branch (branch (branch (branch (leaf 21769) (leaf 40970)) (branch (leaf 41110) (leaf 61455))) (leaf 773)) (leaf 1283))) (branch (branch (branch (leaf 40972) (leaf 40974)) (leaf 1412)) (leaf 20506))) (branch (branch (branch (leaf 2565) (leaf 5129)) (branch (branch (branch (branch (leaf 61577) (leaf 71687)) (leaf 140)) (leaf 1411)) (leaf 12803))) (leaf 10248)))) (branch (branch (branch (branch (branch (leaf 25605) (branch (leaf 5250) (leaf 30852))) (branch (branch (leaf 87042) (branch (leaf 21765) (leaf 35846))) (branch (branch (leaf 40992) (leaf 102408)) (leaf 654)))) (branch (leaf 61442) (leaf 61448))) (branch (branch (leaf 11524) (branch (leaf 40986) (branch (leaf 20502) (leaf 30736)))) (leaf 648))) (branch (leaf 30726) (branch (branch (branch (branch (leaf 84482) (leaf 30729)) (leaf 11526)) (branch (branch (leaf 84484) (branch (leaf 11528) (leaf 61575))) (branch (branch (leaf 82564) (leaf 87048)) (branch (branch (leaf 1293) (leaf 1298)) (branch (leaf 2695) (leaf 2699)))))) (leaf 1290)))))) (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (leaf 5262) (leaf 6407)) (branch (leaf 7690) (leaf 7814))) (branch (branch (leaf 15371) (leaf 61458)) (branch (leaf 64002) (leaf 66563)))) (branch (branch (branch (leaf 87050) (branch (leaf 5890) (leaf 6531))) (branch (branch (leaf 10375) (leaf 10390)) (branch (leaf 12811) (leaf 12933)))) (branch (branch (branch (leaf 20484) (leaf 20499)) (branch (leaf 21250) (leaf 21891))) (branch (branch (leaf 25613) (leaf 30735)) (branch (leaf 40968) (leaf 40976)))))) (leaf 643)) (branch (branch (branch (branch (branch (branch (leaf 40983) (leaf 41101)) (branch (leaf 46091) (leaf 56323))) (branch (branch (leaf 61572) (leaf 61576)) (branch (leaf 66565) (leaf 83208)))) (branch (branch (branch (leaf 87172) (leaf 102414)) (branch (leaf 122882) (leaf 122895))) (branch (branch (leaf 125442) (leaf 128004)) (branch (leaf 133123) (leaf 133126))))) (branch (leaf 135) (leaf 1289))) (leaf 46086))) (branch (leaf 30728) (branch (leaf 20490) (branch (branch (leaf 51203) (leaf 61453)) (branch (leaf 5260) (leaf 10251)))))) (branch (branch (branch (branch (branch (leaf 41603) (leaf 61447)) (branch (leaf 102406) (branch (leaf 2698) (leaf 20625)))) (branch (branch (branch (leaf 21127) (leaf 21767)) (branch (leaf 102405) (branch (branch (leaf 266242) (branch (leaf 256002) (leaf 131))) (leaf 775)))) (leaf 30730))) (branch (leaf 43524) (branch (branch (leaf 1291) (leaf 2693)) (branch (leaf 5144) (leaf 5146))))) (branch (branch (branch (branch (leaf 17922) (leaf 92164)) (leaf 20488)) (branch (branch (leaf 2580) (leaf 10883)) (branch (leaf 21768) (leaf 33282)))) (branch (branch (branch (branch (leaf 5251) (leaf 7685)) (branch (leaf 15491) (leaf 25614))) (branch (branch (leaf 30853) (leaf 102412)) (branch (leaf 122900) (leaf 143362)))) (leaf 30732))))) (branch (branch (branch (branch (branch (branch (branch (branch (leaf 2700) (leaf 10373)) (branch (leaf 10887) (leaf 16642))) (branch (branch (leaf 20487) (leaf 43534)) (branch (leaf 46212) (leaf 83206)))) (leaf 2692)) (branch (leaf 10884) (branch (leaf 5764) (leaf 7688)))) (leaf 23044)) (branch (branch (leaf 5136) (branch (branch (leaf 23045) (leaf 15367)) (branch (branch (leaf 2691) (leaf 7810)) (branch (leaf 20621) (leaf 51207))))) (branch (branch (branch (branch (leaf 61451) (leaf 102404)) (branch (leaf 122884) (leaf 122892))) (leaf 14)) (branch (leaf 61445) (branch (branch (leaf 122898) (branch (leaf 84487) (leaf 1415))) (leaf 7683)))))) (branch (leaf 5130) (branch (leaf 10254) (branch (leaf 7686) (branch (branch (leaf 10249) (leaf 71683)) (leaf 43526))))))) (branch (branch (branch (branch (leaf 1288) (branch (branch (branch (leaf 20497) (leaf 83202)) (branch (branch (leaf 10385) (leaf 35844)) (branch (leaf 51332) (leaf 61449)))) (branch (branch (branch (branch (leaf 6408) (leaf 10372)) (branch (leaf 10377) (leaf 10888))) (branch (branch (leaf 11530) (leaf 15496)) (branch (leaf 20491) (leaf 21770)))) (branch (branch (branch (leaf 23052) (leaf 35845)) (branch (leaf 43529) (leaf 61443))) (branch (branch (leaf 71688) (leaf 102407)) (branch (branch (leaf 5265) (leaf 7692)) (branch (leaf 12936) (leaf 15494)))))))) (leaf 2572)) (branch (branch (branch (branch (branch (branch (branch (branch (leaf 17926) (leaf 20631)) (branch (leaf 23054) (leaf 23172))) (branch (branch (leaf 25736) (leaf 28162)) (branch (leaf 43532) (leaf 51336)))) (branch (branch (branch (leaf 56322) (leaf 61457)) (branch (leaf 61582) (leaf 64004))) (branch (branch (leaf 71811) (leaf 87052)) (branch (leaf 102535) (leaf 122890))))) (branch (branch (branch (branch (branch (leaf 778) (leaf 1421)) (branch (leaf 2575) (leaf 2586))) (branch (branch (leaf 3845) (leaf 11531)) (branch (leaf 11651) (leaf 11652)))) (branch (branch (branch (leaf 12815) (leaf 12934)) (branch (leaf 18053) (leaf 20618))) (branch (branch (leaf 21892) (leaf 23173)) (branch (leaf 25738) (leaf 30740))))) (branch (branch (branch (branch (leaf 32003) (leaf 35847)) (branch (leaf 41100) (leaf 43651))) (branch (branch (leaf 43653) (leaf 53762)) (branch (leaf 66568) (leaf 71694)))) (branch (branch (branch (leaf 81935) (leaf 82568)) (branch (leaf 92167) (leaf 128003))) (branch (branch (leaf 153602) (branch (leaf 4) (leaf 167))) (branch (branch (leaf 1923) (leaf 2705)) (branch (leaf 2818) (leaf 3971)))))))) (branch (branch (branch (branch (branch (branch (branch (leaf 3974) (leaf 5143)) (branch (leaf 5266) (leaf 5268))) (branch (branch (leaf 5269) (leaf 5270)) (branch (leaf 6409) (leaf 6536)))) (branch (branch (branch (leaf 7691) (leaf 7693)) (branch (leaf 7696) (leaf 7699))) (branch (branch (leaf 7820) (leaf 8964)) (branch (leaf 10261) (leaf 10270))))) (branch (branch (branch (branch (leaf 10396) (leaf 10889)) (branch (leaf 10890) (leaf 11656))) (branch (branch (leaf 12813) (leaf 12816)) (branch (leaf 12940) (leaf 14082)))) (branch (branch (branch (leaf 15375) (leaf 15505)) (branch (leaf 20485) (leaf 21131))) (branch (branch (leaf 21253) (leaf 21771)) (branch (leaf 21893) (leaf 26882)))))) (branch (branch (branch (branch (branch (leaf 28163) (leaf 28168)) (branch (leaf 30741) (leaf 30742))) (branch (branch (leaf 30748) (leaf 30858)) (branch (leaf 31362) (leaf 31363)))) (branch (branch (branch (leaf 33286) (leaf 33290)) (branch (leaf 35850) (leaf 35852))) (branch (branch (leaf 35853) (leaf 42252)) (branch (leaf 42253) (leaf 42254))))) (branch (branch (branch (branch (leaf 43533) (leaf 43536)) (branch (leaf 43652) (leaf 48648))) (branch (branch (leaf 51224) (leaf 56324)) (branch (leaf 61574) (leaf 62724)))) (branch (branch (branch (leaf 71691) (leaf 71692)) (branch (leaf 81934) (leaf 82565))) (branch (branch (leaf 83209) (leaf 83211)) (branch (leaf 83212) (leaf 83214))))))) (branch (branch (branch (branch (branch (branch (leaf 87054) (leaf 92172)) (branch (leaf 102413) (leaf 102420))) (branch (branch (leaf 122893) (leaf 123021)) (branch (leaf 133130) (leaf 143365)))) (branch (branch (branch (leaf 143492) (leaf 166406)) (branch (leaf 166407) (leaf 168967))) (branch (branch (leaf 168970) (leaf 168972)) (branch (leaf 174084) (leaf 174091))))) (branch (branch (branch (branch (leaf 184331) (leaf 184334)) (branch (leaf 204811) (leaf 245764))) (branch (branch (leaf 245778) (leaf 245780)) (branch (branch (leaf 660) (leaf 779)) (branch (leaf 1301) (leaf 1302))))) (branch (branch (branch (branch (leaf 1424) (leaf 1425)) (branch (leaf 1924) (leaf 1926))) (branch (branch (leaf 2706) (leaf 2708)) (branch (leaf 3205) (leaf 3208)))) (branch (branch (branch (leaf 3332) (leaf 3849)) (branch (leaf 3850) (leaf 5145))) (branch (branch (leaf 5152) (leaf 5892)) (branch (leaf 6412) (leaf 6414))))))) (branch (branch (branch (branch (branch (branch (leaf 6533) (leaf 6534)) (branch (leaf 7042) (leaf 7704))) (branch (branch (leaf 8322) (leaf 8963)) (branch (leaf 8965) (leaf 10242)))) (branch (branch (branch (leaf 10265) (leaf 10393)) (branch (leaf 10891) (leaf 11011))) (branch (branch (leaf 11012) (leaf 11653)) (branch (leaf 11654) (leaf 12938))))) (branch (branch (branch (branch (leaf 14083) (leaf 15377)) (branch (leaf 15379) (leaf 15380))) (branch (branch (leaf 15384) (leaf 15500)) (branch (leaf 15502) (leaf 17927)))) (branch (branch (branch (leaf 20613) (leaf 20627)) (branch (leaf 20635) (leaf 21252))) (branch (branch (leaf 23055) (leaf 23056)) (branch (leaf 23067) (leaf 23174)))))) (branch (branch (branch (branch (branch (leaf 24323) (leaf 24327)) (branch (leaf 25617) (leaf 25618))) (branch (branch (leaf 25743) (leaf 26242)) (branch (leaf 26246) (leaf 26884)))) (branch (branch (branch (leaf 28164) (leaf 30739)) (branch (leaf 30861) (leaf 30863))) (branch (branch (leaf 30865) (leaf 31364)) (branch (leaf 32004) (leaf 33285))))) (branch (branch (branch (branch (leaf 33288) (leaf 35849)) (branch (leaf 35970) (leaf 40971))) (branch (branch (leaf 40990) (leaf 40993)) (branch (leaf 42371) (leaf 43531)))) (branch (branch (branch (leaf 43535) (leaf 43539)) (branch (leaf 46098) (leaf 46213))) (branch (branch (leaf 46216) (leaf 47362)) (branch (leaf 48642) (leaf 51338)))))))))) (leaf 7682)) (branch (branch (branch (leaf 21766) (leaf 61454)) (leaf 43522)) (branch (branch (branch (leaf 40973) (branch (branch (branch (branch (branch (branch (leaf 51842) (leaf 61462)) (branch (leaf 61468) (leaf 62082))) (branch (branch (leaf 62084) (leaf 62088)) (branch (leaf 62723) (leaf 62728)))) (branch (branch (branch (leaf 66570) (leaf 71812)) (branch (leaf 76802) (leaf 82570))) (branch (branch (leaf 82690) (leaf 84485)) (branch (leaf 87045) (leaf 87053))))) (branch (branch (branch (branch (leaf 87055) (leaf 87056)) (branch (leaf 92182) (leaf 97283))) (branch (branch (leaf 103682) (leaf 104962)) (branch (leaf 104964) (leaf 107522)))) (branch (branch (branch (leaf 112646) (leaf 112649)) (branch (leaf 124163) (leaf 125443))) (branch (branch (leaf 125446) (leaf 128007)) (branch (leaf 143370) (leaf 163866)))))) (leaf 10245))) (leaf 6404)) (branch (leaf 10264) (leaf 21124)))))) (branch (branch (branch (branch (branch (branch (leaf 5256) (leaf 46090)) (branch (branch (leaf 12932) (leaf 25731)) (branch (leaf 25732) (leaf 102416)))) (branch (branch (branch (leaf 122888) (branch (branch (branch (branch (branch (leaf 165122) (leaf 165126)) (branch (leaf 166405) (leaf 168971))) (branch (branch (leaf 168974) (leaf 174088)) (branch (leaf 174092) (leaf 184330)))) (branch (branch (branch (leaf 184332) (leaf 204804)) (branch (leaf 204810) (leaf 204814))) (branch (branch (leaf 204816) (leaf 225283)) (branch (leaf 245772) (leaf 245774))))) (leaf 3204))) (leaf 30733)) (leaf 42244))) (branch (leaf 21122) (leaf 163))) (leaf 5132)) (branch (branch (branch (branch (leaf 10266) (leaf 41602)) (branch (branch (leaf 1416) (leaf 51211)) (branch (branch (leaf 43530) (leaf 61579)) (branch (leaf 92162) (branch (leaf 10386) (leaf 15373)))))) (branch (leaf 21764) (leaf 51202))) (branch (branch (branch (branch (branch (branch (leaf 23049) (leaf 30731)) (branch (leaf 40982) (leaf 41607))) (leaf 10255)) (branch (leaf 10384) (branch (branch (leaf 42250) (leaf 51213)) (leaf 2573)))) (branch (branch (leaf 5252) (branch (leaf 10378) (leaf 35843))) (branch (branch (leaf 43527) (leaf 87043)) (branch (leaf 87046) (branch (leaf 133124) (leaf 5766)))))) (branch (leaf 2576) (leaf 15368))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def factors : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,53,47,59,79,61,97,73,67,83,71,113,107,131,89,151,101,103,167,109,127,157,173,163,139,149,181,211,283,137,197,313,269,223,233,179,191,281,229,227,271,563,199,251,277,239,193,307,379,317,241,293,373,311,331,257,367,347,349,409,821,419,337,509,449,401,389,677,383,647,557,541,443,709,263,457,467,421,479,569,941,397,487,353,491,359,653,673,503,829,577,761,619,431,839,1013,641,751,683,463,1187,461,1877,631,743,439,1129,433,739,1289,719,997,1123,1571,887,1063,857,991,1681,1033,547,983,2153,607,661,659,3529,523,1153,2633,521,499,919,593,1201,643,617,1777,1171,1151,937,1447,1607,1109,3149,1091,1237,1051,1021,1493,859,1823,773,1367,1319,2543,1307,1223,1103,1381,1867,947,3571,571,1087,1499,811,1733,971,883,877,1277,10909,1009,3361,787,1321,587,809,733,769,613,853,967,1543,1019,2099,863,2551,1931,1531,2137,5669,1987,2609,4603,3779,1511,7949,1031,1283,701,1451,1423,2011,2053,4591,11071,2683,827,3391,599,3137,2531,2503,1097,4889,1567,3557,1811,1789,4241,5051,7817,2969,2017,727,1723,1399,1217,1213,5969,3673,4507,881,1721,7247,6101,3023,7829,9403,6199,3299,5059,2207,3931,1483,3079,1627,3869,2251,11183,1453,2111,2113,1409,1487,2579,2389,2887,2351,911,2339,3109,1889,1093,1609,2803,1429,1901,2789,13841,2287,2663,601,2357,1373,1693,2341,3389,929,1873,1291,1847,2213,1667,7741,1747,2267,2081,2293,10357,8321,4253,7213,1783,1549,3067,3623,823,2953,6571,3271,1663,1061,5003,3163,2677,1621,5197,953,46141,3569,4271,3019,1601,1699,6089,2069,3517,6091,9007,2699,1999,2767,2437,2939,37831,1933,4219,2243,5693,1117,10993,4987,2971,5371,8629,5879,4217,2617,3889,4999,6229,17957,104347,1583,6689,16381,6971,12899,10331,1973,4243,14639,5237,6113,797,3313,2273,8123,2749,1039,9263,1361,1669,1951,6803,1759,2027,20333,10513,2129,4817,1523,3727,3127,29959,12619,6599,10939,2269,2879,3259,9857,757,9901,12241,5623,6197,3461,2063,1279,17359,2963,14387,9173,12659,5527,5671,2707,7193,3701,7349,12433,11251,4723,977,8297,1801,2477,3631,17291,3037,3929,7129,2447,3217,10159,2689,7879,8737,2801,7681,2161,3089,1697,5923,3511,6827,5737,19801,8627,72313,2473,106397,1439,9377,77863,2659,15083,6361,10867,15131,32233,1259,12809,2837,19991,4289,70901,2237,14327,691,1249,3767,1297,5779,7237,110023,6247,1597,11887,2309,3181,10691,2671,6563,4423,4099,1741,22577,12907,22739,3671,1753,6133,3257,4871,3677,6427,1303,8467,2687,6421,8233,5987,2621,7559,39503,4993,3301,1979,3119,6869,8501,9167,3541,3307,11701,4937,5351,4049,3911,15661,1997,907,2777,7591,3011,3499,1301,6451,3659,3547,13381,1181,9001,3877,9949,16693,1163,15349,6131,1229,4307,8923,6397,1613,1831,3329,4327,40591,3919,9293,3539,1553,8941,33601,23879,21407,36857,2297,13043,12347,3583,31883,1709,12757,6221,2039,20323,1879,102061,2029,3373,20897,3469,14447,40993,64811,16649,25799,5113,4451,93179,28627,439063,9241,71719,1427,3167,725723,241807,958289,513053,13291,326449,90703,196579,1027003,197341,18041,20921,24169,8221,40357,255847,80513,468371,17729,519427,65437,58439,258443,24109,18583,857419,92369,75937,33773,127033,66587,2861,42821,6277,210437,3719,5483,50459,11633,596707,43661,159407,23227,58741,107881,2372141,36979,2851,212671,3821,2393,25097,9967,13729,114769,72053,194309,194989,27617,5701,9619,11351,421559,12449,402559,10243,32203,18719,577007,559201,716173,122011,107057,22073,35107,9479,9133,4691,3457,4001,50423,8831,8363,21841,149867,66499,28867,53173,8237,4159,303529,28961,13217,5023,7013,99497,5399,172969,4597,4877,5179,55813,7481,7057,60737,27103,5647,85037,48341,45659,13199,58549,97973,7151,8677,27239,39779,41687,125743,213589,8669,6163,1433,30829,7937,26849,700751,44843,2311333,31013,1389587,16349,14633,1657,16139,386303,172259,7187,196171,195281,9719,47387,145687,6343,113089,287801,4127,598487,1579051,390211,76283,6389,59567,4261,114901,267727,1871447,1861,117353,8107219,11621,13093,77617,16223,16883,4673,23917,4153,16069,4951,10139,11813,18427,12437,76387,11003,21227,4991303,13187,3041,5147,3559,82699,101483,287219,472541,17837,32423,2557,66697,3169,11321,752299,704303,25939,8017,3463,22147,236507,227569,2719,3881,12697,4909,78191,348731,9791,280373,7867,38639,3229,24337,184879,21997,5119,96289,51839,1801913,135617,2203,30097,141443,28031,16067,16799,24413,12823,6521,9811,20359,234463,15443,1212121,46489,18379,63391,15551,188273,230353,20879,2927,7669,51349,104119,24181,2239,3851,4621,28771,382253,9461,13963,29851,24821,12037,88747,19571,3413,13619,28591,26489,36709,9199,50817757,8009,7811,3643,38651,39181,6733,77471,10333,8821,2087,55243,65269,1185697,14891,19301,446123,2833,2684611,10133,28597,75917,73061,79159,4561,426193,11347909,93893,15991,18401,12868027,18947,6761,1913,17609,2198003,675187,127597,523793,55163,22613,182803,80527,99089,145177,11393,4457,24023,42643,74887,6011,1076297,72221,544171,177091,4643,2417,73523,70667,173267,11437,80447,13171,49739,147229,332467,13789,288853,42509,47857,182239,7333,38327,78203,2207017,9029,14009,3251,25469,80683,6607,198571,9721,26561,10009,2347,15601,7351,21157,7759,16603,2549,10663,8219,23537,21023,72953,6857,38047,4363,3923,5309,158017,80909,1742249,1457419,56671,378823,2539,4441,245899,35797,11119,2819,180751,96527,3433,623221,27793,122131,64717,29423,16451,117731,38449,42461,11959,182027,5107,10837,2383,7877,4549,47293,170123,36319,43013,20549,89491,3761,41243,27917,5087,3847,3833,13553,94613,24419,3798107,208213,224131,134339,387853,3331,13177,606311,118799,2741,6313,47148307,4463,8329,29153,8089,11471,3527,35879,73277,19717,16561,892439,156371,32839,6203,1430279,119653,284413,89273,3337777,4337,9103,4073,7019,15173,26189,11069,207497,5749,11597,4733,207811,8273,10937,89527,44101,27138301,19458107,2617067,18713,3175591,13367,3623821,13331,244753,4177,81071,537001,99793,12683863,21304891,40801,6299,1279661,2467,15277,1312093,816401,24671,10321,361223,40093,8263,153269,78157,201491,14281,16763,11681,12917,10949,60337,30011,8707,18517,28069,12301,9277,303469,6961,17231,10979,11987,292661,17387,84463,2441,59729,37783,453571,22201,9497,7253,376793,372943,923453,32141,58271,6959,3061,7069,13997,225263,1029481,32299,1811683,26227,191071,254489,211969,1192417,31469,13261,370571,15331,1049,211663,5813,1238771,1457891,11467,8191,195479,41947,23563,51169,400739,4447,13691,245591,100769,20399,4481,6997057,15731,125107,150779,317197,9349,16703,4229,38279,8039,12539,54979,81343,554923,2481851,27449,5689,16273,1619,54101,9281,24077,58733,9551,9623,94837,37699,9109,116969,5233,65899,7181,11093,35747,12997,30029,2600453,3863,40063,5939,4013,158129,27647,68389,10099,7517,44917,39241,2131,146743,4799,43711,9817,36793,109537,19379,34883,18587,3359,2141,11047,22699,36307,1559,18131,14411,4021,24421,17539,13207,14057,199877,18223,9787,196663,49789,3739,13921,19813,57571,108803,41759,354479,104311,13667,194101,1833157,4099517,172517,4679,81841,20509,2843,19501,26177,15451,41357,597187,93103,38377,31387,102533,16453,1074299,192601,34231,3491,2784871,77659,3253,29311,7331,3449,115259,4651,5639,79433,66467,426311,6529,1564363,21613,69557,6151,44273,2377,245527,49787,155377,28979,10501,130469,19237,186859,17093,36973,30431,2658203,34651,3733,2647,4057,18371,8563,8927,7703,9907,111871,14533,6493,95189,2472227,8311,92683,50441,3917,2371,3386857,1238921,14549,4903,56210591,2116651,38611,198277,22367,4259,36877,8389,42043,38543,426077,25747,49363,31019,21323,1090613,2065429,152791,30931,7873,2423,24229,33127,26021,3607,5867,63421,12979,55667,136739,26683,13613,242483,40693,26017,10667,53693,21937,21433,142591,111577,40177,33391,100361,14081,6047,2143,29297,10337,32309,188983,4339,22937,75781,220543,16937,86263,22973,3691,19997,10223,4201,29759,13931,9851,1489,83857,58099,109609,9689,305593,143999,39341,357083,888157,142433,101627,434459,10643483,12479,62539,58073,524047,19427,245983,42403,3209,7951,12161,15347,553193,30089,4397,1143193,16447,36947,44179,379087,44089,46811,148303,9431,473953,76949,118163,1471,57367,52009,25147,14983,26893,14369,6547,6271,93239,12713,10589,59671,5591,14759,53549,5081,19609,25573,59159,181943,39239,747463,29287,7477,273181,6841,28123,139267,35363,12373,66089,580529,62299,6791,100999,136751,58189,37139,1671437,2209853,1481,7121,21193,2711,2221,50129,6793,273929,64927,23869,3343,597781,139949,22093,585551,47059,43133,172607,8779,109819,3581,56053,107981,3637,24989,70373,9397,21821,5171,443867,3221,35023,67189,723263,317771,22921,1396819,14879,6577,727241,8623,21061,4973,89519,12959,173431,3518413,495589,26627,7757,12022303,5416303,2441809,543637,304961,14946797,5347,224633,160639,629143,94021,165367,5857,25943,12391,1993,16103,12263,14767,11131,188677,100343,6691,26993,4513,4297,159779,113279,757291,8243,5839,504677,10079,94151,27739,92639,17431,8269,12071,9437,55949,9283,6217,36017,12473,12569,51353,16477,5413,188311,5431,15439,4027,17389,12547,4493,95723,421501,33721,39521,24767,2399,6121,40699,6553,7541,37379,5437,4919,79697,4129,6863,89293,6673,22159,7027,24517,72481,36313,13469,12583,48299,2797,9539,267199,114599,126547,112691,6373,18553,23081,8819,2521,26879,116141,109097,17191,14713,34513,14813,31271,290141,5333,158663,2601817,264553,816691,2083,169843,5573471,13241,19447,54181,8807,17317,7699,5717,37199,2729,6269,64279,64499,14071,1025029,440651,420191,342569,130769,38851,12781,189353,21871,334861,11927,7657613,560137,32801,5827,10889,51203,71261,162709,927541,7547,12853,857431,1104119,22079,389927,175811,600239,55889,134047,1700269,37633,6581,41491,54367,5303,8641,53149,104971,27953,129527,67559,20231,15541,8069,1949,49823,53197,3203,7489,69539,22109,9209,115553,64301,24907,3001,163811,68743,121351,36187,1069,25037,35753,2731,5507,1871,4091,102539,28547,401839,41941,987809,235747,39047,5323,28409,406037,223759,665747,2167519,3467,6829,5903,1046849,9679,23549,140831,18217,29429,28163,594899,11833,74959,22441,219649,6653,8429,43499,22247,5443,10487,18521,40361,5279,12829,8377,784313,5227,193811,3943,225629,6737,81749,224629,15497,44483,167329,42293,281033,373777,10399,4759,181609,17747,3947,2713,8837,43607,58693,134867,8521,20357,1459,2179,6659,618757,3769,632447,29473,98143,250673,14783,33613,8419,5189,2693]
private def x0 : List ℕ := [1048573,524287,262111,210943,131071,8191,541,271,103,73,37,19,17,13,11,7,5]
private def y0 : List ℕ := [3289087,1737691,524221,149503,69247,18127,16381,13183,9343,4327,823,127,67,43,3,31,61]
private def z0 : ℕ := 2761417158200022505870924015949326682913026943673795985232066881105478659656841589646682451811809858148184406367422937574888449276312150906761044933880605143743758627713488794360178995267962964561936373800793671006757580264883893722700386597521486035227396520920519419037086705876604778201023527714537711196129553129446757897987970407399173998486166113637298000161604797575289619472542789526635387182884714028014209503916288957603143194769079793266743276156305551474025168580916424627108559074666320135395427722316193081896074205094449903835092188320219251849991973521136862527291727379000038060538476142705629266914708251880487143777314784162904889842048473780027183428275731175165912743492180403099301041735256805200923449082222015265517383387829898397768170652688374956060614678989887883972331166686032302934992958459461470497537495895814806658178478774262870907061089732271943969846762243906212804509835245558792360790442925429662131614277973693881434437837410541041561413982274327298714533305726015134797556044318220645164790012443459199315951211217934160035410242897415522878037044723631810602566370829217114301429738538220790211900658736988158201469281788454951431062446829991465356002592804020088144318270339987699658238656154258760952479700364319914495279855845435068513682708232000074256880440547671250499745081972075551662671555267579176804058380066341324089863251940653584412248208142406489536427135199107610599485420749483044489570301907295726442511437169160986826035866471476760219656983450957222533306691912763324416433221459656174850527326190897108609269457826024462042114600974676935276758763590629067357761558882666788073491349391033562099227007137678887445058251428403185603017986874047109025005673122615552124137966655271700966325586547221123257141988143877284140971658616338064010519147662768514236226836691388253407327264987982344994933928192158949521669008454492798499773444788979424482793507879597978047711889391897228195867559510163234153037365191743556597917053129737257102228984594260869689020741319310031503882478262338273349707411443510322108179169626124255200596125778347715048373357664392364326909142607219573541988017134237820508279581800324448915286539197937446515251680143688259083832589279053215600183689199805295794776146461536926823916414562280748372857490014816447736322490224423916054333982802744177534221639139302309851019100779466284566928669821479801861859248801605601318980993620543652092894652610589609575263418346362403207992175210055366499739298585620203851270247768568766545303781581397122159718946651845552280625038069123652983122815632020842875958558713888417603564980302179197734397717210225795978794475337222676082965111277406220504894611850868398042635993102379861494252993346884963020598460052283534096138485007418830901372724225457496402902976484248460816611677638102983788598337276090659655187917617478927200662727311969269967343506535593377646185129339427316476359629491920545619921071869920482831377641951095640887753366614157707434481326257515822309901246275773685275884084795334640985726551424600893425910841114041258591553522355320834941209666480989432585806559425977647462741540189895493049181480597874351572
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c0 : packedCheck codebook 256 z0 factors [] x0 y0 4194271 = true := by decide +kernel
private theorem k0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x0 y0 4194271 → False := by
  apply packed_sound C codebook 256 z0 factors [] ?_ x0 y0 4194271 c0
  intro X Y N hh
  simp at hh
private def x1 : List ℕ := [8191,541,271,103,73,37,19,17,13,11,7,5]
private def y1 : List ℕ := [69247,18127,16381,13183,9343,4327,823,127,67,43,3,31,61]
private def z1 : ℕ := 4067089931517590436542880205825430002716698419377803457453510440807465800403520729083193547933586750547014486870421656641915150827958599943915749581708773538644837590393683754448529831080559059581923926842880752497911573974937529176151188892034630958032932737155947934416982905080835101930385483459064692914230546839782710188411921831803184562530009315274373383415665084560559995940346759599459947648944219732262426890152673136143843064322629624614260493740434486329719140973322695897377908817557167626811591351898691126367812833978228271001928059336317828240170392454546345517169949567644514936548442523013366415580922393676225676734552541948825203143140724731672329015200709351448329265513211665103991714138592415449795039313063835998346685982209524405623133608492015638724525603062258039364090641894530946352546483398100272677606933048063434096267042170322858179437659431745021889690141002322957031837214324553910866904282675081959045129801443296149503272911388913125069062552894694560439845910745903026915290228920160994737480361184380943452835742241942964312314185833106699197160004204761756830241895813037153382776825980741612650204355796729780280798217492770234036199163085007423489743693531739807113111857048905749535919715708021254332564098082927511023637302821905561995410487715838551133878341816092521777618313858353130882200959401062572348425118816403962989886501612176839263382402424959894191424414190422989838262770674023179943578427114624036443900019034111078105559183904179156208021041215409097582889565263798486649747967072454532686947347156921390351852088461144288282979187272938476572284180965720607587566403684318624889410201401870373885818095719422724926940561594394402537860601272938259119820702099272480243424978166978312157430590557487559699508429682872093082751143970032299153001045786550291508655970786462615010741540945268252062146895082070142892054835583586052750527233489898570653371339269992503250534201256542016054167044513646375662824281070713543693724471983156582750062295159797834293237496551487422471979909776262687919291881107062324986859105896932957723032098524899847745511173585512384377422713429193555445186671072948363472049592324602960134329178654551761482404532890657506660716602828921272505537889688775669204933990357602085880420222197523653411532027811915342030754287007896577749604967136860786068471649086493257376576628522897090180079845904219205677536287558541694613465964932065402526726104290758756562785899056639232336683816882042366266931290125448825079249029361306898488655326023295123775361959364991838816286484840127060459598741297676763663793153592487461238988888121512525456267900615098286579597255748489311018247525095685980813518490367835059726356396044895787837663733968126372239093175345712479334054123012649369150784336300962909054297733302224724
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c1 : packedCheck codebook 256 z1 factors [(x0,y0,4194271)] x1 y1 131071 = true := by decide +kernel
private theorem k1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1 y1 131071 → False := by
  apply packed_sound C codebook 256 z1 factors [(x0,y0,4194271)] ?_ x1 y1 131071 c1
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k0 C
private def x2 : List ℕ := [8191,571,541,271,127,73,37,19,17,13,11,7,5]
private def y2 : List ℕ := [9343,4567,4327,103,67,43,3,31,61]
private def z2 : ℕ := 73335879850366361111299307109707656909732944921790580401895877690800920731137463936405290160181778295325490453234251230124397199206113135504424737469627289606323316384201721077129866499403210767100585194194364931578160875780413300586651175739269222228251017120627357608464341981088626160498923220761991403410286563017019507866773763126446759620428761297879224653069302309776803564655531279739282658682494350403056237154138082711913491400143886978151144440199603518775118902296864977293904125164057204446474036173547099389413458058599943089157862706865896955129015133556827529797238814798450204459648015401736651931120414480539620916082092482689261590772573424314803721915173540630175629101048998590050515596735616880542308185421930786246744340956599946583181723928808202503847670597283951928629018760519828992433851150976072867891520351561569041006063234023115066893338816620068080487741968395405385407481030800064433221658448565018283340734053912081943762760127072049448233448747411205173556928874180560861763177221108189923824390945103847678706342500858070494704682537833668074554574319988086598666312015555648598696284352859282367249172604858927172653766777710245495949662508190700352081319840452066548585961980554725633910842771637435594237312689210339926600819661738429606124640614174767985658635190614052462160321976669846987723447692142058229783302626913406186647477059849228024610686958743482136856242525606995638087149026486133993384763604477779933075163276413231169741459567071937246231878055541322391334325598636747535977988204828278173212413137688192151249206613891067483145745887718146933349762627982989200339452488029369556844472675818704907787388787422146568538958182511697345865114871850176031321791722839844625054597093013070851489740192925020803691547751682196383435053787616777893411854435136679652813543474206755187356087606557536496191617986514725549100555505113196210929311113156533813968530071188109682711491222357599492340759487442149750713389177861352226197974683786191696376784062311250595673968561883930584922040162524169626685571185423760710169413033385203893641942174565593953398847335251986153903279697547205782915582398322001082953809640787636903943111236495003234288954602290819303506507111130164598671206113910704857600364405036352570810357827983934676
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c2 : packedCheck codebook 256 z2 factors [] x2 y2 16381 = true := by decide +kernel
private theorem k2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2 y2 16381 → False := by
  apply packed_sound C codebook 256 z2 factors [] ?_ x2 y2 16381 c2
  intro X Y N hh
  simp at hh
private def x3 : List ℕ := [73,37,19,17,13,11,7,5]
private def y3 : List ℕ := [67,43,3,31,61]
private def z3 : ℕ := 1411207723217514873722252717836550501033883798167696271714359417708647727702923687159384050463502158555048926789079427201360745401517452506926167758244002627344646264562648976470237371656627187917301609986975547858704916735972762147437898156620567899219505850845091942403855297715087016587518162013343947996962720391089492630947264612704879358385714277193069101141543028303664291808374812261585939148743188288464278863965735697809478384047320326179505589686352282609771067532486904816017000875791819610025313370294946201417221388090688695626249410343385574185162144096911830579673257029571063656391717021008370052104019611020439319076845653472921751973462331890747789737413752137393924972837148816701877656566760234607718002498440838191713885793428555705817652640365290236099264722951201533799170425655894277662649472683267122193538887145807086111201014183534689368243141511680883416710260558997772580851515936461896677569019331959829536786974142495195848576566077039859318089676472023949382302317033246116740996282893210692845284933952518632133029652276710802030820533992744574122295039473028722507016441079275110637387093448050335155577078871561023568624456107455029427900709085092777583315488995718200235271671190598315607337633184271195350503573065621995676039564956005333660000018528219339794298094440807091043918862587285289452443198097596637748643846045989475738295332766247529243357366618845173925918953903962954109921183416361253594680167553357262021436303610110689892056766183781159660607288057273895949514289011414459733952826050217458604749448614929467620841839623849365567788623484718404332944728514715850447006519183673791942752681206447486860366687765200829693404640971803606514754478291387890182051144807306138788548427514203009051827805526437575378237033663341729923166624191606041683009510302526067273868576779708584256312228439197802301660624076209288873261673371916694452465213455863010485674277012433522316785622573213528115399214640434033921204223103522980399917860586066483567349903920529974278405949594542954441594591065051724461986736580341787227949263936071096902795226386068756
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c3 : packedCheck codebook 256 z3 factors [(x1,y1,131071),(x2,y2,16381)] x3 y3 103 = true := by decide +kernel
private theorem k3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3 y3 103 → False := by
  apply packed_sound C codebook 256 z3 factors [(x1,y1,131071),(x2,y2,16381)] ?_ x3 y3 103 c3
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k1 C
  · exact k2 C
private def x4 : List ℕ := [37,19,17,13,11,7,5]
private def y4 : List ℕ := [3,31,61]
private def z4 : ℕ := 3372691087797220351788591150178068821635249694440908346771023080212373247282765566113633067661915112555579696836652193990405351947701960252916740729474438236352649435681030130160812031881683336379657644220321706001435208771964491511817965366089885433567199527426943104728576853979038598898872348822031693550467093328146054352065095704148591652962914505140229832548967486501100857317476805903221006685846204013792824849029115626901134965505974543736299908849103512265603137102716315949158493196556779158520826465555639359036505798167588803269510463112701240181592616189455795516551397473112813706746402822300947806001899243592299882653972216164255051009045041097749978547566357604854401588316311312242248549135075816734381473385941059770638661003491374278321503799849792840755009316483864335634218849762039162831257733970881344027498311957029049912971418496822283123638720369521935148370825253060783699718930855465562725301203318939683465016394168003130025688636987065004574273873006377779608089986838081958292254178672469349086407432255081747015769641191403619223128293125653752075199129189896705167171545996130947712633599116096043222915718354696126133003314105824202072676103267212102492498620381312850238515770290866121568099645814999472840575759862960963875196738923541762118190800547910081922664653101765758491046347886645815404030389979889537614881337205212160186053215997661579565614488234598839374953870993853879544341519289889088451324490103763706137209255407432252030486048045155825871317638517465420561889905083994899316054975654559815558905417762155327465013899422176401193747650897384851814068024722534521371599270242163607586948709354363018107848677354987253727484765326476061737258352721011953114053903263661136460231359640793780150673985385870758939504706752355408780604906895882537084624765685572497574142781783853222456703406146487367582568979662196860629263928344426978445973630837933038596394646896643007522774723684151124425436046393874190844034760735309396083643863280700750674543924052517187642873456850521735609727026104910821458698658792310775615683353663296080623454770552020926642566256526185297391975226397241548016783803894380405622107703994113072956716787540616339567485976987728414037505012776368145101163918776417876377722887610563371358982253036135395847218134404821869090472347982742191410637764447211245889661508882313715681771394985069897817592170844823594821130889332858910444961562730635247731441822314854120077241168342078180382372794686006383358679910285856455196541663067949072195700076347480975084878024508074102513484291154892483958131990883520485801375992214016016642666527744241516886455715156545379576869798492160383162368753741114416758398341803449908386724470354148532024743267371457865643474438457375062611373108910831809177764036410179865879966125273631091809365978811156595704898040593128865589594249469112973683442103897313345234403821262460185323553268628260657923252326522027463190918329248921336604674336332822905707014360797651296564578329108102229789723507314315094894222160029936857512564407792844634316184105967893384865908827725908
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c4 : packedCheck codebook 256 z4 factors [(x3,y3,103)] x4 y4 43 = true := by decide +kernel
private theorem k4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4 y4 43 → False := by
  apply packed_sound C codebook 256 z4 factors [(x3,y3,103)] ?_ x4 y4 43 c4
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k3 C
private def x5 : List ℕ := [127,103,67,43,19,17,13,11,7,5]
private def y5 : List ℕ := [2143,823,607,151,37,3,31,61]
private def z5 : ℕ := 223106935718505460740960921671913764378429026445283773265982334596289466614649918583287229130830195910710906402856798237670734368668857004113036868172410224720704014668733741973741596234707207676145564347285061929602335287407689024183217410343580490800679161024584107956880841386628743618269290922054681020000905120810695788208071202630351424685629458186697286296106663060257588929037781302742759181609477092129177006721225135284910575222254246551045873755153672963566537206316522768989452740278379796149323594426161214308089387529869530002586865661829187514890091588718821274473765173463609802685235462979556249368180352629184035419293867984817091190014568981904983379505972270339670297516454990899387242382998509182558471793094830094647709666494701816116102771057623031418678779296209679242623526956557838217213043438015887072360851924721791713451119574742668111898619347468826441480591382474574562059825900265469935701206265310045419548661380204853828280814387053191344583725450417784256998875471971449254601958542816709707542122975951489732871332338741447900664296839307866838245105748904749443238371293886028991593645704293222956677953610179665217571522028801076478652360686544196324841018636193794504472860725561922486409596028463002195865011363698098099126759431910384815347916802977858600572096273798827951113217219045854162791792531267007727118531954798589047877004243491484661405138459669285885557484490586243876874585478283764763335866315830240756432309806864855427129706751576433421739220069535667233220762363055859163425868991726228258239440855453294842510168403125513895961354425032098759700997857900793274139552404979593128011546166876473042238844276440963180761279174878180513921772593908438147081947398968322429008556956286723881501566613328780718687442449906591423211744572603312348886179953700509600696230768114867243016409498321283575073703421810106898106777076140079790908152066670297319514898347829407031043337054861201342170015281281554723245086459107304512574016945885588441536779163772715731065606281405352342516892245399528712276553021563868784837856604171531780394546760065207251512470303110317099802506460402682917108712436820621494439571949885133763555779652310023361666856002119309041152831242001688722895998665205719483706042991180652840676796635857761253990468712652179803666568670301144647072963256049350956115626357100919505788811176840885565437688421833668026041718562941185200445648143279677087430460994286407820321713574174241976203149994486863301747437664370992460339817480158410442989367525353766852335965731867446416548852910676032416785067195770727973798191869998560657381233838743778156621210016602048647351527385570331442477519481565511834539125864052040149054479736181055965375372588591738567535180867590098173411317444455402180430805078137476864369253493514129666366943207759763627998680559764857181558556821836901542161571192976350919113197044458946988236070397067048577924013238831186873254859578409246575844986242350471593262388250679474041559599290207680321520766914162772962713721419220
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c5 : packedCheck codebook 256 z5 factors [] x5 y5 5503 = true := by decide +kernel
private theorem k5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5 y5 5503 → False := by
  apply packed_sound C codebook 256 z5 factors [] ?_ x5 y5 5503 c5
  intro X Y N hh
  simp at hh
private def x6 : List ℕ := [367,257,73,43,37,23,19,13,11,7,5]
private def y6 : List ℕ := [1663,733,191,137,127,103,47,17,3,31,61]
private def z6 : ℕ := 26622466897959725055488918422915969157596886441465429659535335622990546939549047500853875874264433348385563891719128675333868703207852517565261120397266690352645474269014827517759242490843119423906596793845353924695344239225817431425765667508304220275283035767100495721231287054396119221866118364214136034174708472453597006003315376270254714554902923835899092035763533631814549367038323372709554114360458873071133188124546294533360497771050015189098170581911052512643106368066824942619645835850658412044745156536019277613501620244553883513643801097245973557435571126989363654204677835344004136645719514500909101794271449777227716068999446916496772246372768776657696718704527809499497068827223028800365627222977795719263011694066470421161881960129354169947131935009760003421221296131232289932387974324928664004663230356732134382475222935174815725829694507075871899185369291925007296889441751807695492992068790671739691414580444164080284548452201261639863226931554511658637336011372739353330683094393653811791214892920694815888860096709014242977921493360074660540259943488594585103990925387833844282104794102544040317180202893892333903206471541378971212000033138068604295326450759605510989857585170946143781792850465043941727560375853388053433341102338739721960915669082545615131430729603286501175011771169695080709418718232874000222203809873457582910413897074515604337196190566476322424578396119093394184335360532154520549665101795479332609009617295294118983710343633850850181242905087028907230390264180787802072047132118187703267375381636013067552364165288808296362759142751864111712010841553508493960343362863158792180126006098340375349577754880405914973163041031847198355460854737960765828741220420034363106790735310068094064687746981539500607526479285254764999676088053608350061278224098973090244912892123661534855959769986518931511816595005216600114212963048481020642453237441112322679069578517993372477268804137772943110051948003685868689433282128980417238908684665120279367916955142688698282496258459769772299787016197087468894470696140796711736170960184246199454134203561274776350136920944306566898585010581862250609956000296561297266769471227624531690264275435179314833416773219766162157458965488928604320531387809867578644
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c6 : packedCheck codebook 256 z6 factors [] x6 y6 4111 = true := by decide +kernel
private theorem k6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x6 y6 4111 → False := by
  apply packed_sound C codebook 256 z6 factors [] ?_ x6 y6 4111 c6
  intro X Y N hh
  simp at hh
private def x7 : List ℕ := [131071,98047,9343,8191,733,383,367,73,43,37,23,19,13,11,7,5]
private def y7 : List ℕ := [252151,76231,71551,16381,7591,6277,5503,1663,1531,1117,311,257,191,137,127,103,47,17,3,31,61]
private def z7 : ℕ := 13224012820115069916441934526728815442523676857285424254225284716143594527714211108183606983963977809110171981481824612827022553719915042895782078491440004902921633394119543944229645454491354424021953936501678320355991376557112588307728076287285191308319920554778246775341321344980231006467494872108983085021845193531806233272451256907588245391137597864199231775161007693939859622919989381214162059137417947960862717941046265091527650459617162529605677637083396676701291847934148334861092383650946602794099048563409351579223542838754010098311662126870084091037354324520543595578844313895569523128781235791399528814561099556028103677855561412838727059125212442526683837329273314166040999724222306939016987413881150490356667231207328780297978484067791978652786318164827457635595935054914206479713242097142178076837564380047630686652563708548357579867577049516811738562395452384918274346518394755970596086625092894639412194033535210514532603850945624433502682498494915870834597501426710650224338793978263757918756476821868990786738336826169181245339231368207143340512787903898879657187472694772904054093312731555676040070299112892458800407803610516095493621411222329652003285045370819824485277829255520852860565394873392530391356615739001353129363872986902999477386787481811827384859441882120007056419210259360668370251746500259773699389880742571239999128967661316868846260393569414851375285296766314445575722120525093450114377970260890455233392328266709185928410210783077659316399272876020169218455026931498984797081885066729980827254356496736252594124876358057802090325830535037667236596022893944722097346153917236372052769138400613783935856160185102197584200279099878841581039913991468515480745340973000921280355704325195358934349903884526607346322714552549880026937221202400388627457921332490230637696273613695380559954888814365918548002806034228547765190366847637047692447191016424220384903361505957168299336799191774642861084050862777729355948549614667702761613803683499901753876205929460006270825457095951468230566260346968705103599398365243179299839824655770958689220955671766249449005727854376028099908182802310250358838893332637208454518226824647104501076974377497141186969014170472066856180916413401777781300984643186321619638909799886295089825591641878938942050343438542403350076532472004648272209793719500453458631735664846506485637618779703028386079965765821799635280827493686356586662173358043916406861771636477311554934680998620670158613948351250669304554690215075375837414889366234807892633322621159113791309128143213887616910156842056745135055896238996931558010681975394340252523345158002067835147454709913878857452129237109000768583961977280030162086503690393670324578220674214706854928504587161535530652732206525725140186048080598212
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c7 : packedCheck codebook 256 z7 factors [] x7 y7 262111 = true := by decide +kernel
private theorem k7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x7 y7 262111 → False := by
  apply packed_sound C codebook 256 z7 factors [] ?_ x7 y7 262111 c7
  intro X Y N hh
  simp at hh
private def x8 : List ℕ := [16381,8191,733,383,367,73,43,37,23,19,13,11,7,5]
private def y8 : List ℕ := [9343,7591,6277,5503,1663,1531,1117,311,257,191,137,127,103,47,17,3,31,61]
private def z8 : ℕ := 88096450090176594782917057139454551559306321596703567774130038341000414637295407143948962121507779508783335573693402928318388569040056429895301044701898097476346166328971099995219448020627708029271744166535246273696368652583819919060933263914111931964395327852558144472146373838532793342835440164693877435291291737788259412092259157554511195226107062777290707411434153446833880794064472609990434372483369781289911982223653113490199360030511787400918710259616884019336027693262094223790125695015090302912892125925065548230684008040090698061734491459722743385265155694880206046666867507129955485016026328304799921616096588410961926354978244584274248222280200289712373922272555239176065170352696927510790140407147428965861518372599375668198507781582650155311908072610623304511751402473479582361124537900925775917160289029680769724985909360615487797001235210902436733855985303641549733685143698443250687478236962013234350131095602865224040987112162295228051934923486823009333977712619104482496446385919972012274422886625434801319966388525379370854660050813501620735861498168427001066165497933865522724910767765353674600801829337041274102062937333573382526594291976854072132391010454509959485955629935106792001806967190098976204103939330966053210852937211026277414082347094161310470986538582669530393748154695617713889071269490134533560716492790449785508960601365881846794101775210945568422607102654562176630466880299947197614386158127182340788758774249473115340757453668690926773592105404254046894894288358524041170749773820718443104571620081252495569099727657288752643153609316147450303735926877098391636707675031058671827036145984542761574189713952576597755500017149512310778590095887789044099756217747258475532680040390198530146365091072526615543340495943071357079496669910865176813323195633924366568678336052000878039489147381187772286960943688895741611805294085198072435458231036344333241965491251325613017869496944064723670917143363438335345317159886793835420415264746379474194962101380820014001497192849539343064749221088705818091728116906730668705862898668884788558072918833701769738933819040520687757479424736898068218696075971769088947339885656008613879801978345135520393385532748265046698113599413987335536314962883524648008432552485916287018128886363169194904314939070260873954629626987735229182913045087737461783642167868938010192116051495631090175324008476032379490428143921940321564
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c8 : packedCheck codebook 256 z8 factors [] x8 y8 25111 = true := by decide +kernel
private theorem k8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x8 y8 25111 → False := by
  apply packed_sound C codebook 256 z8 factors [] ?_ x8 y8 25111 c8
  intro X Y N hh
  simp at hh
private def x9 : List ℕ := [733,383,367,73,43,37,23,19,13,11,7,5]
private def y9 : List ℕ := [5503,1663,1531,1117,311,257,191,137,127,103,47,17,3,31,61]
private def z9 : ℕ := 25411842491149424464300238898242758837506146347289085643122070181084079103512297320443431506851766674327132214755999827674714438622185573984286160773807857674877292522475060958953972853951057407440135624511300767620739730994007758184360326342696961778334697828608518195188843812532265852690519363433362658228157386656213944104242109068162663682169154615167383520866525290204029071586594362325672948287711477443121107063357435856958789468000460208909665853950949222847450408118678121052408436163040677326839784970037872149966171077421751062239733488477877062011067719709682970902077863181683962924103436889735105400296339129189430622853473239723761885671967348664289584752134523443349000288749863649410468562636907269783469871094775577198247274382719025333928898772547843645377015309447043128208382477853607030397799527213668443306686137601948805463920334578695023130635956677119089983152274188095721026153672975017373897855545066860976710894399584725482047783242036721786498368343398942605493449788187738412610397180034746675227182332799432922170407506252029435039597578742363768619880600463241796322733988847098948461056702884094916030599450971429067056958440525171886063881947310077445034609764547519416112555513766652279272596287338841564498662891483439981231177494240033639159639044449445865296123724613969466791565518768299668633268259387991105214755970546406762749390709328311704885611032535931536781889951077551772388553177076618649546679163113432483715290578893839087459755313928490427128644023839961107444092693055996911752923405002231932914206062259645765747512243807762227224334550299649142462833979146794832348363907995784396201674825133847181323316175178828841235115260352908986477885575334821918488884137333205921048319923195328448390899154441560342033082989652969834899237875519927143990416477593595792517899082930351828215547127920292181691404577251134994446517526457216343932429200177464761773929402929854848737332325990231846365571745644041818359581526557335808479542057900511697131014959499962232074999647142972533029626822641289634897644178255897800754879549989700283827723225617475706755608956218371939963270370891522144392434659013782120023244730228153495009971144192254350389912195829778027439297241190483090086672886062187295518050730354497303413822462369866504264277672768218306664487610705358054509734088494948618278546615785850030030814178616488920363504420069943003904487037453985917311136823938622035867981361379495726064461675514652059781455931215973022173102594229310267421563553735390198508193088106231421218028677412569885338941006405867621912839959579853963628333657683130836671329609410352258033699331211821669161350075087587766777930613727826012212102254479017382471376060366446708425352686332592160050137770052460545484936870797678185435046233579069906608049986751177264692379013395674933384606473521206975307854075256737672471266484816985552633157320802876294604742990736033717885753199609483731994955485996066421340377015993174251202512887211189833606729552771546875236671226788390455086056020473471958193703523908134751574466820682205225753556436
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c9 : packedCheck codebook 256 z9 factors [(x7,y7,262111),(x8,y8,25111)] x9 y9 6277 = true := by decide +kernel
private theorem k9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x9 y9 6277 → False := by
  apply packed_sound C codebook 256 z9 factors [(x7,y7,262111),(x8,y8,25111)] ?_ x9 y9 6277 c9
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k7 C
  · exact k8 C
private def x10 : List ℕ := [12241,8191,6121,5503,3061,1531,383,367,73,43,37,23,19,13,11,7,5]
private def y10 : List ℕ := [11743,9343,7591,1663,1117,733,311,257,191,137,127,103,47,17,3,31,61]
private def z10 : ℕ := 2222062231832944783817574509436111742750874678987299645937639056487938475595324357686369516152325273900356136333386957756884316385651279070832881333447404894010849318951603084637929301209346361123508841610782268663872752579475375415715441329645212792192538839845940316926883551737326732199377250897454405624921625975283448613463561963701711779592722312656685019652408436227188214616778780665318578945814959764753277917517714467706955870330215945124027443760727474706241066077721146371723350155143819274944360761108327896300361205287190768340155629348574203303024071538477004536908725297477971933945762575901162840642150694800244011034317557843899375312978637336205460334283646198731860575516767210976666730424089708287486697084077291611363050168534295331705211401725946667722157296005650780676867128876146671009263092667404172412016220900848196455483182764962828717781274485030330303802215472838839255827445079255783785453221518066287264383514797872493553131935533654082383671508525967607539695088665149898073433610055226483389309412715892717042250284303922519113755131782987534256119341654396334136129532529870355534814892508302465739037834596834142347555702841500120505149250507967951194290783828352907911591286834891248367520540685861689014575561869838065549898837184096806804573786624005322938573030979170603690199170745264875050695168470562258119333676163549223236079484205783424403012686803809571343565774832002768246989995245407636515608986846654790910645696289010448584995058754856565016017241327068746893991655235200039317771650597886108455203424587012279564262071860936344194844490219877516633974687208385998988403406747282361866173969403202903379989998785940108288774682847787644513776898027482001081386407991864375790463180953237362329792642374042692100298716747878408662545233519191663014057088438933155348894620375905269142577009062399971730049274776139931342040651797789374974803190603821686403330677483878154600793282838940914256901696778963555753591867118953934752960210787983861473592684242098783604745665767567030844716146619067309862642169779726214350943917190354699530361808405168385842567871937372376293571380442335437229029463513461687475275261200850136641641203502966961380284346063931701062574589272636769322394194245968705435503258538526134174822298201856834545452026339236932890288158322654621192114854458399318645592729582764718918746477517882221359402723948597125943864525289158104444260759470632929659570734674330730002620140742757315378869641207034891586312351994873237633814307901845240439377379098175851762822525310149512268982417279095595976929877036480797773707780283905254003934563319164133179493536582138310263555885052106133307559361533952594195592401724801972908431567966657267731111588977758815339550304074777680853414334856440999683567110446373517993650657165634668902697404412606964856699951670197811555587926454117209826507851583060
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c10 : packedCheck codebook 256 z10 factors [] x10 y10 16381 = true := by decide +kernel
private theorem k10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x10 y10 16381 → False := by
  apply packed_sound C codebook 256 z10 factors [] ?_ x10 y10 16381 c10
  intro X Y N hh
  simp at hh
private def x11 : List ℕ := [6121,5503,3061,1531,383,367,73,43,37,23,19,13,11,7,5]
private def y11 : List ℕ := [1663,1117,733,311,257,191,137,127,103,47,17,3,31,61]
private def z11 : ℕ := 4113728096734215690607800848916659485187768721501312527696306108717182568623461424122056301946689726931576205585491677053225966252755009699640418082498746922301176338795924108781339801183464729147255319595128848916847938229032423419150135214411768365979951362398560215343048163693253723496597091575450792131926462458663175077724532130963601485446036407145032179256373185493506662963648524728833085116955949922913902063167967745324187569473265967883187097389217328023139938921340083651015496478994470001836888575624891939912418698130552104718486610829837964082698892202488899144760876607078034114381092317165186285300272102371086041250170066260682342150870494936489116688009944666443003718578266899220943593875611414736470391492786193420693651705611712598657221803185368728848262450546045066536059167507707315293723584031482101746562578357552624467085105274912136955772514660269569587748650073111948745737236532488848272643510590193435272176880805949929701827584176555554807292912781459153979508655093527057603414774960357134565677281269417765857077244849980960929351908620457354500375933809534768526546210451269472377272085385613464517635753629054675645051921979446446081852392357338569431822340836176234386691806642856625315346527297608927726148125283830977534170575317326218215096225832703574248357303886675576676751559653575996820100169651974523540469473757987076034782071638279488869043627414147100335809500984702473446622797972399308436946591811287819348539371319789115781975913686034453127581769086599764229143394881961761233588445809566363663210956291451614088123031087494561196653719089332293927520558310792271063202852606463015756191618691463919230154230281861054254563331712811742958931470490004927103361568926652797589870481860194736776102106362346665642464269542985801913940075167515322365649582120798995802106897327889681700615805922256194809375811466550632684321405402816376612658421344932368747662144490893962334227902396511142908216594577511081583768460112074072829210819495532821351035596719265881059910777591605354723792868976593361019828085803503669230113035612208907838844339146186209464361311836545145104197120545395144794608710941307552558377806790755817513969455595469211391037774361123211419210090298753005498606873008658669312092459981910618048571837538943498244676524245803035117032235163596287386908190381299955251311279128217554828586833965250046360391248257227039293347225024118297930819387800742173913670085045011074030528446409670845233028689134040086841923384896605567392611153290976984818311902889552781821441295338473737820905265679594090802505172367959291597010498794281731073068782366688501842641524702068212231142575903448441368808378510287921205849382980284365730661127393950157962541349482569391877433888015349607740843673548664518662523019227570202206855337639723977027753533994343949789550900534911543660969629272959469004501075282980699667834138675347623092265708092557850363938766313762955575744971127827562084507808216532
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c11 : packedCheck codebook 256 z11 factors [(x10,y10,16381)] x11 y11 7591 = true := by decide +kernel
private theorem k11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11 y11 7591 → False := by
  apply packed_sound C codebook 256 z11 factors [(x10,y10,16381)] ?_ x11 y11 7591 c11
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k10 C
private def x12 : List ℕ := [8191,6277,6121,3061,1531,383,367,73,43,37,23,19,13,11,7,5]
private def y12 : List ℕ := [5503,1663,1117,733,311,257,191,137,127,103,47,17,3,31,61]
private def z12 : ℕ := 1103597820643746972146688415711314910211646594038823042273261178647601213246721960929570198386048424069931267352699502126923352992585907095552920099523255882140912292292504584642517304698525277489573119604000710224295191282541748163230420045735227065030866474140980552210640195018263045412979617185469434080747555749780982822768656650021363500856042815544979314533032279275364982865756447136647255162038666536807194469578340323743736821428240721745505732082844710175008303496932685436497580667457403043735260917506068885959967450727152925646784219210096725310061839862722571873705587707163931777256052566501043805381407475715953532441635893121893634548266006843683270096602259933789303988571485362736792910491364858092569598151309080586656630625147799723093405599492373405275740868599165949132206536981554356869794567187124624587017622718543171958715804992258501696575558313676632751674074062794198166953907643887489022943261045713187400752456191896071238120259658545214242071499309169386412918826476420063266471699127889676821682927592139916864275700946128233076285534893004907360582889909926018152137537127805902094041135312297033877246777640241816505532107001809565088994894773961776091175786528554500476595792415422378026182548005815797091316111869752678277649993119872441348471200952704426975059374399221194518610571046002219085071146674976523182119922945827224621738989052051770721617623908162465320359190782990032431013494248224447544096097108711590828292461136288374933766860465231165228507212618600652107213778321663694375021794714507626483555098227809229593135278545778641290031765557941289676048875733092387030059771728422744866239502564503845302091404103815366641821756492692150420596390707453502654703132990067295415849266000871325772261560624421252163054155050572853463453716784655689955938739111591737991180869791810507788770110914868779906451497419349108214447074732168709798123895857911879225326243051172739507961349624840101905963081491137234458492402170272721324665724819638801828352994691558692411315189378411480267799448414236349986122270351743973977808276901354017005345086256497475354441676408009262322276854062754698173654022084778922806723301928667617756983074637967219670082810818485849391463985765849582788009904828046751176300461266284148731210962802277352390008404725118590164776531967087174158664747198093733669131494074491696437990617173575270619891768084421497465986363768525298851145181993411450471529088829443364369863788942454378399645014183581675230128604990753736784680176927952353313074570233455477259311656075891193768857519267223599693827409026434461812891620121241255608330523991196435555505796372
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c12 : packedCheck codebook 256 z12 factors [] x12 y12 11743 = true := by decide +kernel
private theorem k12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x12 y12 11743 → False := by
  apply packed_sound C codebook 256 z12 factors [] ?_ x12 y12 11743 c12
  intro X Y N hh
  simp at hh
private def x13 : List ℕ := [8191,6121,3061,1531,383,367,73,43,37,23,19,13,11,7,5]
private def y13 : List ℕ := [7591,6277,5503,1663,1117,733,311,257,191,137,127,103,47,17,3,31,61]
private def z13 : ℕ := 650631006891243662651666382705623672441279965971137653989753663904257987668450905626433139515653811735320523617594351898817094638021644323116356226926845077727640216527814665767566294197790850500265838875542945384106716237286158898596289740596267309845758436151536853637315797302579278686132500473312473404770817841917831023803934371858220788254419220184688879963521084733100245812437917096897488975642625357974217295055254097129371135835572800910282558376690872861569618174256774161453561920719973719036434756665087180947117978784261619833108225170526610238978292676464800619981646433252217135235331589039884108853191797388127456086135283168568470122342958487362284312138721520856287797600245564242196419275587505902536245187835691510386076943563191391422670590372360591648671949834225107713202643484164884472024471120820486601465189617084736398503742868458200531957343683144122756148097971797217667021299093734349637311204519953005339445117148758461843364877280676615917668416167953976474928900904120513168544656579529308138940752967630863670459991636486897915327954064946266296602684551969005239604127283337142466021973034370419584221698973127110363039622082156257844408549243005248489650995235123521921272779390424053611822386342235858598548739711237877931411769306675510862179389597367080988952900785256543041715958856347028464382866132328587369307285889713532563592919552333931973083734103359212857865291029527738435156822081153174306856288140261804437020963879997454810615935159332567417545585064378150969486481945976371741174836338714025756554780794380842340177644840266611887284820522281084832099122538010924429871068599722872066594903362558649304868722431487572167859021686567200090540692509177511206083027794436337797846311088650441307319493135974820661506865300440401068834268049695859394092381760534127765582664417956722758926420334676989639248679271255894532047450988359884338525403739776751265436483465318368558725843821579638641889111083697309354839062259600310161213097176362001398507979236694456224211000121968014301769432094663747732890784431543821282130280014380155738326348489051438589404267874571822116696780067495473574906881000678984168859694446944060085424196094093817287206023669186030204346517057764020055598927332243305352640923278134335622574143151822570069215100422614125409244427541825707544807300521182101452878633028280389499647219510535746333485678691800177709611736089560227256622346090378997478157949484286903685117545013727084995617414664340561543341230814769416644476206929164841290582603117923358981081827481543908805937414280017080469110579466417080352899154361027058966030254908708010333332566994348498982292608381949315117102594886822804520630755681663722837726300370329165475322166192468509701400962650242640655654506124456304525713703187416056486251122536525343739000971833328980618286046961597914866009499449059996707036464760371462445794682560945878679597193815762725095046435479234188399506708751061513329520196753447791522012386536311757480283562421604133532042602641555359493579821299063157045723754645178982348583628048113835686265165517034147576464630769444382080913745000999029950868178295266169562124970308249722177146878998922370230465341004975729528843943525811172195737565443846592089172
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c13 : packedCheck codebook 256 z13 factors [] x13 y13 9343 = true := by decide +kernel
private theorem k13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13 y13 9343 → False := by
  apply packed_sound C codebook 256 z13 factors [] ?_ x13 y13 9343 c13
  intro X Y N hh
  simp at hh
private def x14 : List ℕ := [1531,383,367,73,43,37,23,19,13,11,7,5]
private def y14 : List ℕ := [1117,733,311,257,191,137,127,103,47,17,3,31,61]
private def z14 : ℕ := 83987327660696115594420015074994270098301027194047499198057893636720462142969498291971793643009730098585258802763948478138697460307720319993286394998488457843591738326056207780510055137262623997993322338542205860643085033455882523850892258522517047362669230311937764935383519103447457396976509935370215938247225813567111568652992539691496648039353672094080810345865594735541141220028150218130804379058984536382576128815332120178866794717577770186380559701276205746326700408816138676674698393116129443675871309525254532620354755953083403314876528783734278925340216482330346853476959380647451420369284597112649892209265268329900799759471351751385537733931557434505660145339769700831977200920705322337011004213039225511267271463470033769858514025565310374264330416163807938909050392781044563197655519475988265487390042090156225202287207909227003295068929105453991727196951077925115715043303689194702760656158872553035098859430055351938599925338817955530726244818424009011574073256791637232113993104922408602352105114071708047253588822243764889307347525723284559909953498412189487253526319476420127257826782401067314359494114873939428599842526777465822474815451147079939297605537348958035449383449805874871640214969074910973231194116294809705608051170742710215930413945197982664062241624660231221573845696854577281321921400401847683633141336868476377863642256425995277249131449692124465483491852796905640699981982025508502109715045472575898716263470233084741842505263350521965775708802572180950204135542169258856529532881229389637700599739898137674506545949950532477347562550748097337480784176328925792411413905135020272750034004848044913911929027450077119809205473875584815962621869811006414612769034178168935437524953771348085480319263350258434159455548686602363077663558939464081403510934722918878992416092489391906438311321745281444298410383690265482062991819106980721182982117025536451741513034044634943657885031802390600872291480159888003818717300884386854113413008752187512075001776687147451412170634434961533812760444648956612823439201527008587604339419672341395170563900369067283794948202366234716428937626404687859885514026780839759456722741841999314579442682853601739522233638625377910156763798392489742323613586142300343760856086813428731768094131688973859524455143621833279495051476795388019951332054081581228727232386842679739391962857818552455032620377094200459815798628035170360231662492761761725337811976796742519502669521178332393521710724906817379002812512273153067586658556253921120030074140036972898070069636851161223626332313610098900684393480401417530076813587968448394068572482275774349514751297320616520502640140806122068343464849118707419185470738130591107288558688785985162101376502411665863590612044108989323637762452361213245689735140357861902380230989353249357188388877522134907970778086566383556294821861794473444838593175126188736999419994954735111764
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c14 : packedCheck codebook 256 z14 factors [(x11,y11,7591),(x12,y12,11743),(x13,y13,9343)] x14 y14 1663 = true := by decide +kernel
private theorem k14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x14 y14 1663 → False := by
  apply packed_sound C codebook 256 z14 factors [(x11,y11,7591),(x12,y12,11743),(x13,y13,9343)] ?_ x14 y14 1663 c14
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k11 C
  · exact k12 C
  · exact k13 C
private def x15 : List ℕ := [108631,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y15 : List ℕ := [195071,156971,132071,131071,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z15 : ℕ := 17899105469346465683523274383732302672798697034748954187725574471860722718053038309036276101935349075082409457371455624505778578985772365610284396354507200383992418432655977907458733675269078862986300594069670534674594042460003965033827026866770418994792198423348198092765336918931120119010406283250761704195683153270550489351560291692641354997802823376245308695463722373822221772411127981531774369616919208591419330449953279431846980704328875276504221717259893089110890916974243470576131728096002962719809196506712029742459330035810242046867891627781421991684163730827012404587814107281749955933157833359838713883921160279048938206106374085877097057498765114407847173315233901211892599608836357693233188868194365743566896488522315920675997770074229510521792969260533172854795689943187760237230063281142864497106597759508361992053751580551881017719873765815691332243932798888806461745580111353966817095536600777909580290848583334723764797352700396120224386669665547964121544944810361573171914925641643526893797272741445681870684704331113950355980751296982630214415291127523251919116516855081285240097258533471759461444653979439506492785877424581603635487577242298141991802400148755758298810916384965577544561966006518430365717062255696556114762509074462745006704174352595210746251980663145259298312395333446818809765447774971940876419198260938130785174548024107328583900698356667562214234733088907418373047357671308533578525661958316739217489397407186577115982202352219855993279468088991468897937130157806339124263552677015834284691258470781297893024296842407437036307455782434509655114595631144892351837492545073958124303112444832615205373318491209844563756773574736177569003443711687882486747012098256170550668348775731524110736630988922151594682992688502903580309961137805537974132040731518084225541796427815271850586156645312778502497709951069364917922660152981154072835118746077282057147094651557973886359611332564230476421421430719473953787072364417349779870703282557304485898222571876970572403177855204910195294352735507571924066843796856718435119392100315131043671954814339285276860330859193099692911710160719498074689954355528389150802173968185786000601327366952085940291233458870984642685168786388201367036075035116800669553363156280727312477604417412603601782855736900556053017602400217919189339277184125328164822589602141826293156566770880115615835309721131022845780
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c15 : packedCheck codebook 256 z15 factors [] x15 y15 196583 = true := by decide +kernel
private theorem k15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x15 y15 196583 → False := by
  apply packed_sound C codebook 256 z15 factors [] ?_ x15 y15 196583 c15
  intro X Y N hh
  simp at hh
private def x16 : List ℕ := [131071,121951,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y16 : List ℕ := [196583,195071,132071,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z16 : ℕ := 40807070682753857463353480177900398765177641776184398980359302532092960572915398151388528575851496022877850782582727512912836356201132727386903302151571412973088168189522675286532171883041143905915156951036135588106786193544264632149798255859958765398351993149863240913855666064047484983689051680357123271236289485246767687230110991816992658794800561769362524147611619060309029171930811292214387316785513235221779482462614781269908745245618651029516489900697849426424342377223922346562676725556039263657773649586655849399227010395902928382181451866203884132982094659502631011385568848830394155692298536243975264970189430262633152904382198359408858955406058501796613920838094897367859320200020932602346435589224600760921200816274524516320389565411086719419633817301283496519522329506386192091897921646715746658265791279700072861090105611420589458364902632253877328820561650254288956794536368492197022203710442159857856197692148813505106955201342877729594355911700542423160683708643146132708624424671382525127191060735552437603798458696078151455549178533464352124498860040445674025255655015039091152856536744430720181690692795481857846023780087283030931205600583171001418607709144621662438908711598524084135145901711274320305116151294000974115963150549101617577456742796199640485527242888840509737919932654863427469501142572574513385246264148578353608346436785015551799783322763658913914505871864249967174127958036582392350907882738738541155579419821914877678103989513994874790296069893107359333781263111953189416812234608545456171525817349700118122982003434210119176803836077469863950663452755820566881135781894054437805800682794401652230627031649302640763510298496968507336422404863332525941203613620441142381387487468094537116084697267771274065880723362102534825059225462379095714611665496965043406461533962009403939143211068647813793303133374261302242199843838841601107091713047310113899013411105582614707847148066931404446080741572253456787426558690232191467640910215342940136821775763771391913408481062068972610648221156340583074802677704862163520167385279647180957005036211984207076482777865406269079177975275973095700633641084075502742119741083040524230563874534874258879953335153003034706959977830663149383619106775660909371394845603852579381607744269723979101540324137668401553664046088048841371413217220246833764365663255103496773455999033270347986853814894955739162622801661271227761957518904259780195600499998222497646469727734390140120109188
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c16 : packedCheck codebook 256 z16 factors [] x16 y16 262111 = true := by decide +kernel
private theorem k16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16 y16 262111 → False := by
  apply packed_sound C codebook 256 z16 factors [] ?_ x16 y16 262111 c16
  intro X Y N hh
  simp at hh
private def x17 : List ℕ := [262111,210943,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y17 : List ℕ := [524221,451103,407221,372871,196583,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z17 : ℕ := 946832700033114516335478717533921632576992679905121407090842805485392624805077553707551898064292174507756049661134613525425839611009833900898897269178392099970683487665900806979596431297105599978766182982150011297326997438605332875795520346262130722995837707952668388187191431064493232873461566614254318337864403306827018295464308448089366192573095446662498550623653695205378406839264939336202369378043588457150976319538678640314111646979620340783861361882555437937016991671816740215215785992970930020456182324263329196263525567708172570038086776836823743497461740315891414571653706390548160346875599564497214139868311971014789295822076408873296019783993678338636979821923621665666247247772795567996379193454557008324513209286057232723623895380329288523646399908501434223277050198809790340557994990286386491917981757163764963100330570511099504578214881322515041650509276876461510453995255779116712963245707416206110609823396431348612222669614655153958648156744557656261433070040745476735814317544179968484778985678391976775385760691851451659374814250497710102484113556209259421892645831289846848680336739810871785440737165217049332311063383192802600221917376967326723153909231554439339515553079825501371266969647750553920795427222189902963053589395007974022927006819600135774973533948908014022402952516198048500915120535025354076816351724055882886846329040765440382326156054631423742557262849817973833012997987796471379716487796981127894868168936647968148027039229689076838807811362912347376824678845502400252841062936484000028792751471109272306185466294162181944720404808633584399665850301450096223401680044502781442774409825550055029883458792582968184878715485719805665142884762374854551763666225805776323077289277395519474672560058996877088996519796894598738065600458956068706369433611849212035045120183292566302750799238367161804927357646040714963176490830095957876287032137757318966111273996773155382648938201136023945425913398549780513260764834854852147438851911007653982988012627106495788038547968755262074145106834012411213854107564540140728901855554602594013268966099429654173802673046713270807786236127042539508470810908060878229622308400142990679850592825351626462711434752526282959375797941437592389568508303649609099629208069447726451290378324272882903272913272955754613886447507989777641300772911562198519519730595831841087069324707656122390607061782322773520262269440158562775557795739169014186016000145372144956851689904415293272490439269301037634265828199768302349629970431912048215777096501879569721592258274106314528599544579437110520318654515855618828315084324270537614624795158874873863634723408061047505744957048648986581749690228149630601374862945016933323628824738942696338073205457371657394646846147733601532148696470592587979658416981310802538386426351288387619580947614553001327902037798850350591214415128706904693721614637557941872391129558840722032206247987446278255015580327745313596362940217149749194932014398388135353463836310707454394318030120155077939519052997049848094674579680421073089536332354950372458808781861342356334821936912573096248254976382868129126902873962386436273910725644650984674984677946441959404302981265962032362285074056868276882667839676610550840052355678261932327372281028593867879181973848521049094277476782441353864113038191834439085594486868948
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c17 : packedCheck codebook 256 z17 factors [] x17 y17 524287 = true := by decide +kernel
private theorem k17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x17 y17 524287 → False := by
  apply packed_sound C codebook 256 z17 factors [] ?_ x17 y17 524287 c17
  intro X Y N hh
  simp at hh
private def x18 : List ℕ := [524287,372871,210943,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y18 : List ℕ := [745741,407221,262111,196583,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z18 : ℕ := 3767655036570281102654999754385582585027029530152467497482493181909537707469386213911442148944967239549361863141087979255961171626072331248803556346264643813397311702991008072865831746573923300873166754859454407132138568403271339120891295115440611937957523631544244684534715930578718465873044692049222651158498148364823982662007270763312823797606458371677461626293040407149723891536266544970780873527438137380613681420089199103887341183375244987253878946446733428432288006313222646580783760217028650291246834651983678458723977095505334702225413815969413129232916293791362095274489406171803772140707289688832613241671181699825157100372635054975255884450077207578950871902618238048485854918817597254007394110646313755643297260584853996935317788980918755567040164371569286606553422694844735707304691561431757743105910571542728136410737790089332623916854647442834049537209695712958881071748790832979347762952763215968150907820827673048313891137688913482173921536917842784765886097265794312614824928225577224117521776806491726159442804379144180213834463173795778594565264742800756604395561072832728960023642247056599245947682031106031878162005163483201090211784368544417568535569849361845117257935182923730668851905714710829841489073201753792303011171283044144366504136951994084645431438282252773225434597033818280102983965059880104707540824376347746304465347788344115006729241167287074511619105936916522612855238756757526791032360144402765661900810654228160899951694599403405489356919165732157843896690897989390459574532381923565141099190947620412283164772896546522717958645712394892981671534737600646747848830803828638669275287865798259485471580859462818940686766091641869419208823937728503873533407437281043219213963362515841261682943680691612784751497621213149928172947654355222753340339807306259639962689018650228357332887722899287488333999248515045667129841767413885235085533263469790048287780659852492079073959660094960269139128494650035555875548465249519649909106024347948920085430995940061147882472569372639053147372315548695188775698547980491549473034756776735815232307022221882206274912218271224402646315984777211417041132121057195459299020368473894227283746886498761692623373249338374256677034325882869725852670584352820885782658552109910794104578031234053131200193750530461920374720639286024334818857593791792909348982110890798744784741450204774726281809279602431819471115939370968480782965685477056814553400060544094250629894260436723783851694569013130837528796111031955927311914662472139885285677451710502752657913556795166503849902316067876126483876155590391740842071221005272825911700841259689337366540362662807680851315095824890304191754141611377528963527651533724684643095840179177322141120466454218678887954455173853345922862169756713513787347475067033722760117403130372856276
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c18 : packedCheck codebook 256 z18 factors [] x18 y18 786431 = true := by decide +kernel
private theorem k18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18 y18 786431 → False := by
  apply packed_sound C codebook 256 z18 factors [] ?_ x18 y18 786431 c18
  intro X Y N hh
  simp at hh
private def x19 : List ℕ := [524287,210943,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y19 : List ℕ := [780287,451103,407221,372871,262111,196583,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z19 : ℕ := 28650747134524253846118275592163586007103877131031139219955947999042570914330532190594872557661325812349395168126723204734071389601505502138506170817032796283446555017403924732703510400390843508453517322504946613075087713160521408922821901506370395351097379174476225687648161850472143844812312545774830501866467678382981208625058840449275454638554163363475420277079745778359251566364836096659318099889861745704624190151901882199783055257912301226206964189509319476547718019646564338986470243985799809175929120122552646223171916281408226593274790869247894172678280623756095331868688435855563378720457239932309873655049873570217765271029357168227717136812229522851953693481772373574796094192830115415815808700435801455511155399013031776452903086611040792690566143602010714157890158180051566114419465033140948763800783457741777606355131279096989351346180353513856992495764010993220727869125108225282540826224196095770098806442994891313361513627297563968889762747212900588356444299604643178845735582123639766861498545871077552670491186315727185880454581427865905949987345767088302638946219928891013687955603051137077972753873377515539712669156825053558331073786454089737312345068374794233725892152023625494441992522973364142508758535175262448738940222904635475941133284476139480478588155236385705706597257979438851790806947917376732784804809585039757080733727884710033144692591734885976077879446388799309664749476451355329852206521170030117188229692242986106376092523632476715436832238260618228657310788169013244010685183644966448256027269516920887499016670268721441726776157719894341921990730209478247383105588701336473714563256061215771058253449453320327685188713512173173631412680262714736018236387006811046351658222990291336489225137399567229641686369466681072443527440665062093187820599131469607520737355773271015156206110004649672995861302928232975900361411935766877957617959475529713055387258822943679313443236678943129026425606939139154463940507696635373625390963889312943202861410946402669989439114121804874677644068762192997235273880247832790514694906455518806815989804664443240713762633972906082019576107727938763663011565846821821801952049164079419679210798742451785453084191406460593817968186777434978002762099721106998624695824317227307667123397755663027742568104782015442420301849203642941782341337413729083505472428548474385830195521105191383596203824144470365721740040559825087753496708721643097742486740219793677069853513790946685649368484686367250086563972194309846059139752144438643514834894603303610055923132102011656370687530558302447701591397977774453498155588156743821196059047269315384070422749740045478608432628051557695849302806072073196077157762537269002424222759890114550897202648788666862802796533844484463543603923802484219364233048425014804847250662611560532872554625052761910529921569680801366391865424918646742616127791932044901017958348328944653641906273951001976977994610196985867773831855725490658007928587341485212336716262558120234829838872089111250467452342365964672525082048984252446251713486100617947376859508968034042517892945701058724242076700458595894097178506537931232784276777079210187161680492215185211366276482139174607720231032511772786148645938222934043874758515913183597856198917850412348875550073730494864394559026644281980611056285313619769111041691709820746752715715010515445501256121647496117478128197887468602252475632500699315105824587235686551765425150127163205089880102670003892385668845883393677231575031820401364
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c19 : packedCheck codebook 256 z19 factors [] x19 y19 786431 = true := by decide +kernel
private theorem k19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x19 y19 786431 → False := by
  apply packed_sound C codebook 256 z19 factors [] ?_ x19 y19 786431 c19
  intro X Y N hh
  simp at hh
private def x20 : List ℕ := [210943,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y20 : List ℕ := [262111,196583,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z20 : ℕ := 1076302006006253568692055840830525599255879558333881929099965040228350008033312672231296486171198489060625830200090938741786534816876150601108359601943769592643355363949523702076189657685402744079517226362659682411472967525892023350925044314561874609151122136459262459734735022022297198666012313674833161348800974956235261966580542428938723955025607258956944354939655204330499103792686823237048375680302419856413024240523892834765494825714722767559225406650650238260145938133274429120812983641466845074407025429341341856910578872932715886513277147802015294291250680166253163388586093469991447931877252892740833351831096396233239969854017908869104288040815953640241109702723236965022390867633893033822571927449492968718048950168846701534827135569468408283148637911447311677635099012515165914765028327476915809892736569460923780735039236912090260980755261456475489296441583190667788454719660905343296486769964533239795266466289230605748499678923876343329787033831300434433456181730708868792011354985085833551517932856671197404416386460191043968453097358794623948271682060161261541659987144204875641288317291193153318836012218115449514548151447652635131446072528638447528141613945340052539896655281821306678246919615065413574706708200497747987845471210068241954676912992108294848229212926211609854633508076870764430269720715822780844789396630398246381574961842760610397055076787993094117493937551460817799506303396254720362946908383471201611358098507649609543418399869784091790650332327806895778744430309682784652638196920887853561660715993693203806671669596796903846113910312838655146292218210278574672290558221251551535522305397861077043866843211566205903896076517231989162338557967054542999852941375255783104939514656039169006965834665726248750019256105008069255969632860987619241698183628867077910120084200731540947188706861670139994318978616193675681859540295484060439242189593581600909273926409316210923788992825835339799510228312470218900879722287445820522988759586922593356436607363490539882320259198312507095003565821847662973680414895789586477584562235423405510127450953112275502029455620695696567011947289605708850287043438039017314110366087425362693438236633943026670141799085446526922329625161841093343595137159150937788691177447102502541178542475332183445595041025376791020706153443674721848158314440414955137586687542185427872814922800834318015382260659478209361600123392292001770939608485088435022586003762052680784700207134013188632223455577664472343599664156056683160523144236019951125914838255738589732086355663623739247564330185125699282339933325936123568091389703024927690861184031138754426440768499613713979953627194225571761538736416954988803533708733343757449867683482116836917601720874383950459658175556430349006784198095462967412528199686389515542650006825135866414696958191379331177504742300846086748006767125399232319493942143846282164225180400258934398928112076397503919281186610652163517660004459096826787580633900533100459781118085232558780160019281991051298231667943313931133378238596657808038002152019827675299260739439612705297775203159179887870526943831187785056788538312193850997140493578928859367476353310607803964974457976778107841531826666756236480257053415636838147969538057252001154495403804603477435189558435267476101851184992776404794346911136053860368631055681108
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c20 : packedCheck codebook 256 z20 factors [(x18,y18,786431),(x19,y19,786431)] x20 y20 372871 = true := by decide +kernel
private theorem k20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x20 y20 372871 → False := by
  apply packed_sound C codebook 256 z20 factors [(x18,y18,786431),(x19,y19,786431)] ?_ x20 y20 372871 c20
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k18 C
  · exact k19 C
private def x21 : List ℕ := [372871,262111,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y21 : List ℕ := [407221,210943,196583,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z21 : ℕ := 10542270692582373006409997866252611181162546865137707263916496000526843535697389527034171453243358997104974716233561920170828202036012995832412559654822955253811061202756002442202441305489377945942180671547543615786702483372815384013294533169843511276131044885343997893641922363924974569104361461743808042326026677330248337604735895610901479377897111577242190861251766960442626537872831223255236675706690850374075366286915082720261393999168310255175816866490880940088427854089343866576734391900569732937280374682924220331419752026557300760855824197844191562037312737596558825549148312426406893121650535129980717938939050052288613745642046576577813035668202829482688300789971211106782895411414456503101689468230885402033854231048910932251544625216746380177486064921510616161814492075373400611325971094918948244916139480974705718690611069287539242887741935279406272818452936539398291000939956145455165555714539786700118567614329909660751671449604017654312722304404804646685817943558728438057048331884886804228362051081146369127625865637778403241735865801122100301897519696855692131605047097367095832413773212185409633645569473894417672282432560514800280751656951721958448368070987389491406982453151569701371115209175246055047707071522424004900085363745533228053763844588605511823646500905223887023001150571353195692179067734887825888695109132877079846768552998483501997157662111835924569902333706847122409905733132899747871012766480391467005356960085690083122203067592857801921878732483046152186811258844937843494418895285390850861199524258262998632910350763141840390149716390625749149177906626245226764340492784521943139101983097278060628611716973705269539394487023869399743895065883263358656654288367549449740082597986014494669379309040792360742649693296317365587208230874502136443261641437658242369018157189598074624575197997891486885137416938141535415957514670955419338715736303421209690948349612136518125333156189149804016038242881051539165928857919591056128194621681851122890200737464055803546215354667548544058506536553982769832152799835844638345613110243348517831038013676083164587366880893735041799885902332765468812047798910026113591647836662692180642698983287668050706776915735723486530920349888940531433663972355690535417124101431809325957115295108186415868872711038706444465341683281635004658078297456822952255000374507073039318038620049871220976940745331410635473058213776436730449405102217284824286619270491428305095451662690845945559488356754330138540434626745047154506448830402657417988581506573339323243887636286706767477021073219736899293736453976225102655085179557805469308311701913162540654314846904189661140504831741866205511363018970551059483694930448051490499798137827978062128421451839489814353446377302192783274893613816094827320477705284923319579596066824210669666403726080763158135680948448952649005129076160683800492897696225534626512874289204292723630232246412019970194264541241672014379666485440607782519536685764713318010620301599491331867387441651524228931025498586018446641052486400879179445036345573142925587835466173130867276701056446658402257868953018019236733452638217979227468185940628129094853183999753871182033372312122231452507501556953989330406740
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c21 : packedCheck codebook 256 z21 factors [] x21 y21 524221 = true := by decide +kernel
private theorem k21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x21 y21 524221 → False := by
  apply packed_sound C codebook 256 z21 factors [] ?_ x21 y21 524221 c21
  intro X Y N hh
  simp at hh
private def x22 : List ℕ := [524287,524221,262111,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y22 : List ℕ := [780287,731711,451103,407221,372871,210943,196583,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z22 : ℕ := 552184118981878743412857998807461764682539167400683066766376320581166424169681170655976757086791155794092321424753101501688772170050831554381312744745271542590930373090638954391758447062370397572453041287119368510672468572209700893032138575683938249519175341514436568825421521159085215338550486425576572904474233767895072973126294868023982852004308880651265854681175783736583267827503874600658890961240316255751000306623434002854906394351616133203906526010854856742189887001658716164006105387447811417243031154730564432941173826721369377560202521867407102442870593068565749131089075991148061437715472143208982528906568196368294218381342073594425471041618946145053939488773123314093359980396380036135736258824064960591280101402340504213834721159219438836113233455796317583505632342326224109809801208092955422860700306538619273594269003729639278748564133875275631134598002958183816623068351914496236830186527385890271183004165481127628704049692478963343538767866238320194708477648509086226135057840697677075849396577553399308549137262270730289032227253225992962924162048526794042538208720444108580915406093056689815644468389611617958922799453586814761600405972468382762453105513595891518767941040958996084380017433391388164513786656110363705306608238898715906876838850834844136431366925467483630267821772924563882671852988476583076814501003137183607867817082160344770460152676572379842155703722173258157063972480718974367454462857862076932446770603306659069428235506981228084502745102912006880331483173942493533428219816453039962745544184591977221098382670972912873072535984313460471533669739930995079916099234073713657617379073492332463413233946531944127813510620879087787619418959139049752967381133302094252177690565846400144954854044295565527195476598784699932439507792055044014949116648590012922199404700471829244253803202530800296051128688481268389067315538667771217800745336322023100020732997985413621327026886979508321228019313373289692497627198456870045686018866728411968865351134577870677830423940159958104488353035292057401537103432612747053956841373328670079538753352914198907681668588765093857395555384009618551339539057487408401730467805604504509675180477557815175384068279495517565872318951071915019704427888171730218478951177363636417681616014089897454942365098289632080293485110868593659904094697392559425184767296735515210714650999712355330255794849239075917672680579787865620981574988124343860254040472589093977986207366063563649798567577897280022647444902499028624267588878679166575494512287183898574177863546220675239111665591197966487748307216534713806671573609463951004283113481288638581046199199709825070052608440304382403686537630811912291333446340155635822023714777165709457919586453055520071928165865282960407946966102843336722170475144307716873814639842182339461796011502375565880023151963496485758188495188145951121409909736070937537972539335729987598244862228336144859195152087994662639804267234153521778310974806275662327091276362534202223139170778490655149705301330085871121912034384204983866244212644434076350659154220140358454867079922443439767779252161486717927137282323867614946341129489786248735698666318358585404489084106331391009360472713674907176043010619698288477936368993992295477536516006648667400332229554091064393282188103051957814204042914592792321679825595199302154492440716331219669902119145886054985644141457650540839349363495517585906862206426201087979682630110547921024305112491802729921458462429319786881481196040663242948372485016926067038773522711683188609421665298215217129725542382728120645312260894818689699274041568633509961446507112617681442655828
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c22 : packedCheck codebook 256 z22 factors [] x22 y22 786431 = true := by decide +kernel
private theorem k22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x22 y22 786431 → False := by
  apply packed_sound C codebook 256 z22 factors [] ?_ x22 y22 786431 c22
  intro X Y N hh
  simp at hh
private def x23 : List ℕ := [262111,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y23 : List ℕ := [372871,210943,196583,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z23 : ℕ := 51930044075573925898059321978366911181472413889741595906091405433832740475429304277016599087753574726575855086545602897423905977247525568697428008646198613068757327401070832141685119977471386387108770869053399895072541011381147446007092169405269644145301338246398797169345589295424581077288654630455361302024716734896733006390928767714515061241259862266137989343590829907106507995939380548100940634792993685283893456971445201109260139304928324419162785673615631552998527278748666990534539805216071064898417708021751732719326735763864286341464728532468023524989275548773486633878259024088453579131765419206923123232149115138368564594971397387861377050219017317583423020462552359345636752436462902572062335242212714069471809341143068819039409363648126017048813200347364847155318029010426883316911826473913066894849748969176651008383787709689020221412508423658347913806434686588798969514910482711442157388965158459611244482148736346903494893209124331041794279254383742014262922557050635925227324548080329323216756449250705983476972843232053824947965013754564939629868359540672488652328192536067869255630551603064001496532481145167599861344017136955572229182685145323920276079538553762950516151912033280800545880221730159608634499381848033264468924765311185586720496975200941449034609400293959910858094661999182674141238364252738110516397655794112428176411160026432079897214589392369813188385663809109430229127891933918295725824021392508928155300627264079730031443359893610484014849773240256931765478250680704392122296950006528274038402740319362793990390248956055613018497811520133898643000511971785735450437202780086450088623057306680611127806748409758985446265973022073846574392708496721649094890043754026180770780176892806899057257654983281106250026737341757836464507806459388241977079462403641511536436211506950697361122122471249056624654052322150480549109402167492935256661424859438155880149524957382640448306973965303347025373909505985037396820793045072193453916848136565168514281554679261665424295554376513727317870514276557808591844262397809418380513243419017740376057861497345158702229401839250964709599931354725924046110334269342699312294189055258545075130845606821720823187170870458048749142038214275385720960152605646067380375044342686500533924658528804144640938625049182228776446621415146184280415357776193849370387423488451815644824691440450975376921573419544700754003550198379384899805354461964990786134657611891963708726254646610941271279010218120419060544670909397962457688734056277943858649489538490850337843870956060115129947524436136867047435222474887360916054032736059240320850114454241133078684869757522939196049590381714927025789248160606287995310773077639416888491667883349231137539680043486724256280035257450255960068080033266871705949329614661142721041635359325117521687968778644062443485645177498082520858053294852539640442144718595370971597406609420154946019358603922300441845522855665508705885130518056213578040116029531119625606286059184837028721628835182185468891836462773453575561877258190878170348676305169086461668472315482691928323483983599576232578812347066245286688299451960558321018797283409788633453962694111409202631996174781350939427111118057603633680803809780295639941992997275316008184887052597120787001377441115498405948852772039905376196651297953800427548029193537263970872510710549189536346489050519610981866582152755845672919166685447901386912459111902028539696399633466893756519526679284000287063483899783628711480238782330875819270968540602996611060093927665375818571935655523338095763891554448680849720113883232806852718133891582467507366143637514730025393032482776435463671850694739076323563228335519750365628356028533960482614266948046293374684660697781646242495225078496613453396
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c23 : packedCheck codebook 256 z23 factors [(x22,y22,786431)] x23 y23 407221 = true := by decide +kernel
private theorem k23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x23 y23 407221 → False := by
  apply packed_sound C codebook 256 z23 factors [(x22,y22,786431)] ?_ x23 y23 407221 c23
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k22 C
private def x24 : List ℕ := [131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y24 : List ℕ := [196583,195071,182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z24 : ℕ := 8031931034492819142614784847160609791702712875919945985768821581662910810932032368930369150894823457277388412847441857583381033140146395402710967651945917143907597632164610648083297980395223848890943460784166817337948460951487112615469194899288243903333510809969375128200826279196566618210208195899939083279576579752279568532330430682872374391485739782415096564826745369299950977300845382454252657009565108972321433111675404858393844790121581223426758123797803133115441885910412008330498191750809139709048694458473804064593708229740114427162462310806007072218817422517158723686290774107296254463650263370900938360948224858711430492082364647606453154250767851087995767322232979042724539559975125827169393544510796908664408436152945162673118115037604488110213471095063811408997881208804622623847878891755269707271572200273580008377246828850358375180941205892810940694029256291353167047380568131956073265044674469116922658004948108770847488577595287351688178306221159576569605025049030630601812279164579084348660663627602507813589850909006362938293682680355236670234674828462510020359025896654240951767756848704671004034083414527896503237560170153051231849070598634193054974843980971275289229476991260647474883151244958342616177535510723887081864929885370188563084872838418219450889921959765835555058357047271987418946026781920561190676693408338634538524151044316606517524977109545041190492107603351784241477012489716785629942730684813813770673071854295823110504469469455891176082997796481564305445401919686937878711987018348919092647868891819673227868974079755500075435382468421874538027237639263576515214083779651956029173081692436052504696719458743844646724958874996039825104245374015580181212119517880987827887653917575899389737863367171446878517304133861513590659438237720982903241146511564209527158362503607862388466151723395578252358317634743228523984400683772126654323612459026363099822087851350889106590017502164460479859282455814230062424833235337559155790358120046034119616712926555224243059751882328319585125271410058834899990271526865477325520197806026289872795615544012343931910741944892181090703677347613116535811937153922274895806508188197576247411324788435965127812178555257773016518196524295686208304379208261442712786890507138345112594358912508543844165464704834056072236195967431783325532153853309471089734140923172886246256138120823409674877902562967127200967740409427613267865809614680250116294805618939083465462281069388867583977856447394224605763765417725427066573774568356378481456725582021045934632473754085625808024770342412419837565615646082317304766845876264901981070653530817767790464261460515243732256734621352013784475123769609001856158313682964304316929079626035932938160623395079706655079490775448569582707507294819187778738695593914536340403914348506496141499331530962664330702738142598482048269344824534587597927678991758208147862513215077196841117805381739658841718325751427410374306668937858588368714895329094667851939177834548534368459439893489071628088162976778689122070504855510729826329048668936178722968130599076625361632197010753921660008399263676176098450214108291541058031052954912591050565266803281929104595806220165367583444404784878032894687850406873876976350080996827374356385108099070791703092243796452029865300331087698478259416179495589200659545028402632940414250676176040354347643993672546066128711372402531980128124599911967017016803870911407755088567750963199213123185294667699593398064254395696741530360314357829560941314201257096038622277883663390554909090377499087150763362599935581742383596732844751233044
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c24 : packedCheck codebook 256 z24 factors [(x17,y17,524287),(x20,y20,372871),(x21,y21,524221),(x23,y23,407221)] x24 y24 210943 = true := by decide +kernel
private theorem k24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x24 y24 210943 → False := by
  apply packed_sound C codebook 256 z24 factors [(x17,y17,524287),(x20,y20,372871),(x21,y21,524221),(x23,y23,407221)] ?_ x24 y24 210943 c24
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k17 C
  · exact k20 C
  · exact k21 C
  · exact k23 C
private def x25 : List ℕ := [131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y25 : List ℕ := [182927,162947,156971,132071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z25 : ℕ := 35982500178762094954841943949457911593084983242304170390972218728894897843890616217644130305180410850465350279143085126397471370261629744734815663459284709449051157386965231940658728002536294909518899497407890625430888433573503055494815736052112099836417654146691519375540218696940088374040217991920815286549354142313577081378543645060779923563194646345180043142232643581129580751133723894478614040856516878278563741118793628891458992946443555451335390032606282974183087815562360058000349158920175235440830840372052204163128459053859417550525672246818865553510606519356266623509044819360558713477330960129041136641686128948140379780501538883684827435423513697855344085634070413890622004370715447494983743818465637298628406245772051244515756776881838659506619891646983048968208396490439088607780364281920131950244810362295665156870029055178594353411814437250380596319618484209890222010283980457756458083558913751667182147476498964856700331235986412058950881890748507122615525287274835557891369052712914434040737035008066167066632916144645943678630095466769545836979699688048494474107476312413591763505127430825632398620716220904373189590380366738593261076914366297012613910348981744196581171256238418136846723781895016345759661044499169419139047902415902775071017164721942832174087262182548048895037759079377950591755496958966295718215614151026800722623367900414984489036696525173605397361386008751542132703270089154822431226091232911272749272337356297480407377719986791601218918674534545750399002495335781328766427642560484115533268464727284061034946827075026144155174527116604142274767500552084262083258402329858444317105815528497849637141417219036212059310254178358033527353595262992896378280377115222912879419016045369127435966706660834376462142759469281416597102878403378609289444056520140976209511842600689419055338854003799795372224826804476039185688236167789116810623613721139845994699799122294395781982753615142822761814085984785793250154658699077417059081042071380173113871982896521096903957247292286741269667821254800725196149064031296464978784349906097754365017612979378968238573244038574256308057262660598918390553222803377927920953157241381833639931804915299267591440484482770004756870747728707523454522700962600086930616108202481014855661886251208579206544308159591070363584552622347157262635482508088800873206158021654908819769674472795656679191550525415556395831589810782587040691548513661590344773030025369819219388543372065073967965993526319762157582875159756262115450489513601213404479858781478096705055758226873085117144243961624711196938660993287894381585937771301010463167226322850349260304070077638052028038588162671386072483063473628950813425957240739674456983487093159560985635516360375372031780320696043970434549667403925339986710395415328632348789790630423380220156697969699482389207165241378120720492978623524613208333612619155652657402680897578985589433736450327887573043666970137301110398708615626451629589620540805710571252137870819157336668899339631267924141807338393282201635144705060567375868855783497646170223701489216556555928805395450846580404284585701353992421838529664661013199887222405015530963269415949826906459056566944743612536717054098058178213140019807874180193244606136064665171910232988644484190435124413834078949019287924622164105359132367790710462652152779800399154044162013882006651027526667063590072411967329222794771511339781939584369800652742900398362135109920900675615442661812101066763872197878132105794292784368284859632501191082598566968064645665067062007373997029714790099056823069205405286470706516164360160829707415319515032896683416219874508201247808934120484622682264756691272169365737220826299945557496211122109623046139579348940866627022588825910632633954689285237252873902690248764625023269848946588730438655707563211514968156244385330500378100183010432515683414857436760377888024756817075676796404070895431643353776390757970734861756653167262959328970626083481486383038168171020651131380876969365830261669014373614025338264460005702386605825836387309885894047087251103476121796451784705189275863885186111349924602229969060521156481122373300549439855734656404510952078103885175676275988
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c25 : packedCheck codebook 256 z25 factors [(x24,y24,210943)] x25 y25 195071 = true := by decide +kernel
private theorem k25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x25 y25 195071 → False := by
  apply packed_sound C codebook 256 z25 factors [(x24,y24,210943)] ?_ x25 y25 195071 c25
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k24 C
private def x26 : List ℕ := [131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y26 : List ℕ := [121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z26 : ℕ := 258052274294266476254016783928648095133649118512207939447908985448371810806867420526602498926364518487290970743120746104608851118427226815892481000369275026772852696638724057555071895899416658544493990033109991454788915947773659526404046410853628664799031111677546279743780086004997591550760592533729514658900639323169233431400559484072183277849719702596274604829648039655074652308186934171382742326753862727906132152510156208351245475497340993458677433124790337149673711878198313187423276183416228201645475520014375695274427506557388713816348847085000469709823187170303883001917586931752105945406065053138211737857768955967058189756479580009208013121249831378840636420923144886755071768843519838385857592391911860009392889574525493075777145374408172134619979938454456560345106205006733284059992247491251730430604646591672235706959853456185951310232918326838692998832086155411728635877977560521318315272471213834445381309249713401820318115117913483062343282958056933489492515764922520694364988050215048339849474366845931392788662561223492867905879257308711551556342538112973602684524601430356274668274712619364836815160018850230208775777853482041978164578425894400980598893829508819510616400560370987581018504295147796453688480191872375646207591146067149156403094542331270035188024579806630186299203679564236796402376525485533321767770752748262338716274410667247900588173702274652041919533293129826293910503046009788528789381227933759625268567936680821156489978087376911496927373404698875835062393002777618997660871615722304178476253591600949339673105026215142930982163979860430008041549814512413167518607566771102146720231576329040073215636895401835254696810996396607355823432677064729928327623794893387465234426134987088200286742359451099208044783556695156660638138765260332286235840849310206742324728612924745504079028475602205255153522309552760806877245513778097351072316524630674846239362363894929330499811310433563904640967621355111104714844175027053842452294438042282705398883840484961587601924388104459303360789479645798653632053492941781288602134970374580989118209767041684445987691722064355823345637059751324518718705496910027616311111640053657378781859654436166151466595741016556319436163782643367941478056242042372302791409416063544307072475424033172046290193003942628009498060271738150024673091520741519306697540848592902877650877952731281458015520329382660025924488573605763165139386024943947872605314577871100771942532910033246925056927421090000731663342412550319762320265589980763857576817628146651441254035435733944831966204899353072094444580565965608446202474817290051075035325587593687487403128792495166955385938488533963917075318781588725889205865191355599835786484278139657282899889094626816745105410694688012457560104676953574200173124964784624850955335037944540818973636867742139022169272785579464457943457976093471285300638728799376608905620641826680203185961886574766972673360355025027743567477258084092234133739866780561605104886973305521906040196608304787416350527570962139568095995355851695519523717691578789604022514793313224896130056786867170638887472981466029800104512630306424231679712848005800525160135610798394420366901743560677462491286170144094964568714754421220289618081336193441899844183953056683122931914074849951221734298167537168832628319654421354027536711171002412943716569581505129659855599994235274952861535986620791033277198031417976419345067341396915161258825915982335452240754928143999581405731723350557719014218150815494150276355527236134888176826525449644921898271586192660
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c26 : packedCheck codebook 256 z26 factors [(x25,y25,195071)] x26 y26 132071 = true := by decide +kernel
private theorem k26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x26 y26 132071 → False := by
  apply packed_sound C codebook 256 z26 factors [(x25,y25,195071)] ?_ x26 y26 132071 c26
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k25 C
private def x27 : List ℕ := [8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y27 : List ℕ := [182927,162947,156971,132071,131071,121951,108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z27 : ℕ := 8235551685483004058099791305803557477715008276411693726465528649967236780395315802757705001079558392610221612411619501238561931508859449417815495640423350465813673344694496372208871634729687081107245664897462123786184395593460698643110043988760956800829651859730797976351023941041703108888989613288860844195920887588751315096154106711875760770447994567099060970108085719894444201905282190590133590340996660333531194848644697457280231478890594773177660630743327415950604453862192333946136941452275715882376304606245845184579662030380966228446836704003735174685425819207308280333492796301665979124440843791793965705726265325804497460587606979349682830454378258886767884196568405977960857939252264561029252811255392710494946666641873285563399180300298969951993900215920693834710235708066179100663820949140700933803018926171796507118458748701809843623154002787164800803919532452763557546072368697166516800081505395818502525939038007520009794123989120426506053038096785583804445264069819935067159373594927624470192711261376186449944720997881891348775015548335025941529827937015937141986238641636008847672371776297373225087078847396564911151916399607450251022540341098067960992028142483147301765636269709025894230815888338651725024367954516238609633438662741173930877087682509064021656402531657694068877917426586484454610360974440907583079989449384051665537175317309796359546875304373182785845110975388835973377903632893390707977107277130446558035897403361165494905636231056543246056757652923664469531383080066279624183470953718071320639190543691183829626016824828183011742300251807122552249145778513819729927384877724708574657264725507262186432468703950810048317978248958445139206316635178014351469480734088065657903565763133036795173802022554681165279734609304675202058451104743801114351588969629413789483450806712403023759403230178644492956759132561018325857438978890907284399853358930967044011281732167957408935364578049234674100111574949389182020273240410122983412452713949418126980259916744158699130065151533006286681509601390423431824950113464151835143604588947914396228302617510670413983978069563502344647019311820081051134539385339855487666450355875709429245065048473595348399414315428661375437284282970042427200738935429529437362319929325392916446044985358468234014180800685857097270245306133644463496007475623779499764356571614250538372409013458778152518261069782302292526204680007280319475899737949679389645192963604543126258563656529725821644122958355745917653013188382256175099007930112965131335191898537577571417499982594733880198723336977461572683690222560239680890140735889423130623516149939879578006098582456932760396590626104147337300050578754343521153828473496427795490239328637590491646179955272274140533177286272600024128823677378422584221672824101026883813506985169264064558648787122713967301134422720998314687430731427802901695715512305432114221928332373754990683937344279923838671571827160564386560116263726841342363812724456784872107248211069001035571535816510402877788375869536665318391156623758096986973533636035988026040342002019131938612297485325117413012514321551834602699374048307109379304117478824352774731854838606427131643732
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c27 : packedCheck codebook 256 z27 factors [] x27 y27 195071 = true := by decide +kernel
private theorem k27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x27 y27 195071 → False := by
  apply packed_sound C codebook 256 z27 factors [] ?_ x27 y27 195071 c27
  intro X Y N hh
  simp at hh
private def x28 : List ℕ := [8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y28 : List ℕ := [108631,91463,79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z28 : ℕ := 46393226141942889933804101233656088668862514670955511603174885972699510656079515729741713616919969651167366985190493743241395369799043258122193629614822477982639042088127527136539460581973833123368375467796513286513783136884886727537703832987287872251128032972073475071824421476055337246112700606753584036585459031590642898705221464534853266447430626901098150271647141572652407835392517054791691972325748736971873684617897170355609273006153069394859031370386405905230290164457962847282870269424640429150192692919864856591536653534386665850111867195561318633021206871886049607235828956977672686220304804262620117932598586469515456962270353375185421910874212893326428998122577585316118898983151681606419142466933123732843213932701796311315066173845761098612390391727985761475983726618078032419426689730216664502281175985223627420311389608512300232918669851229742471590142551703679587042002054972474720911939557722449873292934873426891403852211527946096416673412415388336732780954767680468706657590467057357366168685439664164164041728857551103227528087471613649278986346093807550123479120895762357983541832357482280722995680959112168164532895558025988023273373796780763835486203337987926008976427701904010364121020481764446565109099009662217891653932631383708453694887284305840500723257243442988150187462581845581639115086421895299257433902932573395993745372578684187658160423763108084450429359564203676782529869932743348357699376249782209859943053400303821286458396184177391951002836418225707751735068855520284186640657384201150013779434092246722717261992760570182841863761307695611527526521446465755722990170668305240135139541857984245529621624917550875752225081835154170129736233571655157312809025905436368074235093771948390530047785700391934407054412252624723094369557468440757843700896217824595411706704345460630581562102779328498829907213050049277099457807645779723449934743152288590397123718650242667574112491852510261141815086994955834060787159239565594398111286400695525905356222540586117177761060491472257007629685500967827614843265274586390168243808624127878461173639598522165368562362434194138022129992929201718042801471870073744201283609099451555015922529687105643664147172832378390326852246411850886827367504239631234974217343005923173699929369856337078575183369919950289529063108327135147221273608888778894935495543647011672078688085634440158150034325620669639831890312190879959685025440051262403027473868318323495192999292198469139351904593954199502079217347002793802704149277872078255714502925499340437175256867321093182951467315464838429317104122884338956805133555593977541937324951635406997444304519451576162462611043581634309264762149188676351245281032347080426032307977428
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c28 : packedCheck codebook 256 z28 factors [(x16,y16,262111),(x26,y26,132071),(x27,y27,195071)] x28 y28 121951 = true := by decide +kernel
private theorem k28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x28 y28 121951 → False := by
  apply packed_sound C codebook 256 z28 factors [(x16,y16,262111),(x26,y26,132071),(x27,y27,195071)] ?_ x28 y28 121951 c28
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k16 C
  · exact k26 C
  · exact k27 C
private def x29 : List ℕ := [8191,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y29 : List ℕ := [79103,48767,39551,37591,26161,16381,14207,13183,11743,9887,9397,8807,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z29 : ℕ := 115073405408334272398037048528711835482609964722213483363071848171136014338344500774019077458381381034490557637037821533898185925700874026280182342147396777636663412138311344213368087851702210428930367229426648678050327873312013939645461064070418859768869880242283482579634852547052242955989531367201973189063862165460316115956780113610149998319607419591791456332155289740467633831198659452086249591725680224768677635167165864332500583337206475641754340543439947591429142984190494359644340639040295947837551694267720647312119136815774364290003945036504521210772773074475892567457779231230682909839787709874449173281396236496482606681379801884792588482426330791170864882593297392154009036967952609968149621491228405913866083285323441756132734137091022956700329711904978916090265017536616516456630391483858586040065251208048387397306060448355164440233666534577909914089929730654606964148661510255680710200806331401588994048180523289251621251279289141176874834713837626446352392769690295539662136116600444533357927004282315828642844434286357969049301301093121129823561937911373774238381348181094792152306949027188228223536632698338885395173197787087302763503253840957032607868865805922588331616610858742686307231939144272301618513212166883968443856121344702981423153499248622913002615193174028009015729407042599047190467823120327114326529372881010898352388961579956032543333153608436753210638483273229379646837594757509459092173184471555880286102672602046371944310471678842095188336695095611923611946014658074201707469200285903776016667583620894326820522519461647881435461714723333799769714679634467653955411460746233923370084163305327425284611627440004516018327025081770956108588284251465684845749829311282358015090896625231658628483330643019059542847855981254631164047824897707028913220738414816642482978336398022395874912775201422252741531151713260680261815942967705099780229100496684044313091990201176737884216239205772032689649652202113927775087269906207759583867963551050947673806760933713852188353109534183612396214310290123323941657299034907575776639614264420798417047760525192608498515741975923092525069815425759803838019954039785100702021110010243859865634176009148983299518238474795253040370685305673211700932954786733518512523746216618806848845592797448103199317347808232573714237111439023097898215351334665190460462164170685036528673466443962531590012260192489091892037192307330113012519606259072324089534371759157391856669607705074720308183132533317823155919734766195891582572401909425968240043493764256239329841187265964020939988
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c29 : packedCheck codebook 256 z29 factors [(x15,y15,196583),(x28,y28,121951)] x29 y29 91463 = true := by decide +kernel
private theorem k29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x29 y29 91463 → False := by
  apply packed_sound C codebook 256 z29 factors [(x15,y15,196583),(x28,y28,121951)] ?_ x29 y29 91463 c29
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k15 C
  · exact k28 C
private def x30 : List ℕ := [11743,5503,367,127,103,43,37,23,19,13,11,7,5]
private def y30 : List ℕ := [14207,13183,9887,9397,8807,8191,7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z30 : ℕ := 2336795424215722675972430795784460546570374569944197580537636907559519742448142238818951885662595755918504296122083575395646691176107312302320791651792344385856593379922362410750656366192509860114737303380041367329706153173512222642149566499211301583688369779351779736748143253128353884669708689847509645544741769212368454345570004956292547987720580422974079838521633678257631042520907945704182598661844648602302022275434943790980403263195064945353433673305694051760434006868468249512130169463987995940133003558011809944715095452858867263172576703194277231632786663937730968151021089656048727392963585308070049012586967779832857632274658451460205297644446228861275800606884516115397769897349359827845716531747039908642459244781325999132549928789184120005474175377431763293393369983342502317306795720038137454729179410654662550294074672870428989432077780244596249066948455123238390949143349834882092278408188292432155950370043078867652274691972815003767735849809883587252777401556504445670428930300848174582343685630479885041168463797567264971519925878381183742129046991331715800067181993840460863242248900759281896293907216499903804396159952316016230753652469160000916427043416083239235234832949375774122159382535535602622686109254609803801655903727676345953614980242544969266386634717612062192657598978374088692227529295858954866448635054582299731788076258436814639309736803672419254658682520394333798145003164275403054641846121696926986699794675788025180818628417323355209127543004877116622617707927926801111467773518076528418903044944571813882014994172783784523235977135528853397214472293262013181386123939970664048074142561161592366836454661015791164333117369656962023775748152482862877795676031835774435017970666806870668444715286103465500713148174876171954220809208657459199985006669550341426639015526153833661483179034576819845889868459436438128726660243858685033246878110877892603937210452936985971824087581030086972757651679876197536155699738084336976269173579775118030825750662334976727552140103293312999558269264865867307799810995540083429630599283678209764787013038716511560397800296201475234304185035835483308792156017260565710042418538714844462788579231299489632239527994503163422445443716988336598052777987174558987850372803034528273903087696728863366210145100079939372253528923527388571725817509518501783546102788305544478750402359779397626231539574314253584072320858950777912800954396581100959759945292021182124596846428589166674617577468181147490473519811941500510522898864455517480972679329844964818471214117786556757977328122771305799964
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c30 : packedCheck codebook 256 z30 factors [] x30 y30 26161 = true := by decide +kernel
private theorem k30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x30 y30 26161 → False := by
  apply packed_sound C codebook 256 z30 factors [] ?_ x30 y30 26161 c30
  intro X Y N hh
  simp at hh
private def x31 : List ℕ := [5503,367,127,103,43,37,23,19,13,11,7,5]
private def y31 : List ℕ := [7621,7103,6143,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z31 : ℕ := 148923883094700937357513495140627478606488480239109563969469993920081607206571535764223973955150532662553567026521380044474069898811222327766000232397163364607460012487529004440200421972223079739514704127248785242217686046573521185047700165460252493694098737092688007740982854428308264939826819827035795355971781676326228221855864223932136162349800801885251175695427806606508216756312429454159907519955934160772853561121609077686528435464092878028283691520538067414133191804828530273922842823227588773377983752613786833583038851738024824600959318499628166633373039957570480658961426879272527371851732239907591687849756559664590081636762730217788459635773370268474865696937998146136697999403475349486181107581015306254033356652293468513969633765101953751530071119996267109677788050225838994578614162339860119591457799714597914634379721978817577803755046244797734677078948242868967721639527821767786669077422144702112370579316799633304323053909780241729081878350201278626296154620030439985100227208517276387080736392620397346832159692752785252158390176848247519484938641317783692904433372274454487006431903730929167064367992738058977209856979585935758754220337463035763229080659527377058739546592231577159380428076494715997994747201204111203802796375299828838433058840155211772877651143064922220616830474003930174607468102013658786432020047991815287967273371495304499830810392051016947859358576352190466766485691761343660322099921562055070967499149548004528162922125230038591629476373927457651852958506607668076952597450327251723476776896806755006818247873794179836616312262867325564804704076778331254376759576217558720695927391004018346310274978605646519442052563288388094377551560859995514073061829422781742260287021120853287282372816398970970793409837730615824396126961173764124492204088541804264848786895904976461942036518294758339317064656159114142094921243944600460491707948103689159805313545863544217043718245226283485083789971879271941984166303651389737839752919663824368324213478129461416844009224682880321368130933757924902538963618056707225123948509814286005205937129682172600045562733046643377649798007249349397274257331411563347696332534023091078084926964934547061641623751140807779212389853201876
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c31 : packedCheck codebook 256 z31 factors [(x29,y29,91463),(x30,y30,26161)] x31 y31 8191 = true := by decide +kernel
private theorem k31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31 y31 8191 → False := by
  apply packed_sound C codebook 256 z31 factors [(x29,y29,91463),(x30,y30,26161)] ?_ x31 y31 8191 c31
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k29 C
  · exact k30 C
private def x32 : List ℕ := [524287,131071,37591,8191,6143,367,127,103,43,37,23,19,13,11,7,5]
private def y32 : List ℕ := [1048573,1048447,566911,504991,262111,210943,75181,26161,24571,16381,13183,11743,9397,7621,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z32 : ℕ := 32861092646908649767711793629381452904071215957389757061077288315588673812004252909234692615580284167590398208319952932706972682174138988096757173588628947154649260355869972484657102130608660711316134496550893326486575784536011704209320501341662683498433450538335673674960651123755778441462527400200341974556859356132485970145848773486499159433660147238143149620121102273325061291562954184930861824727746892859482007143540856412919589897947536477196582165275971755940760200949088551150737023697383422466951246827586011798394272279283248078082469504006855775531176099589827781578614369459949827150983807965126087140857877275808240155068102324980369812507633582126211492845380877963112392718193013872298926674937782527512512100493059760140945168225926299033232160891362284798860788375785203607573269111773651175639368963518040619870326638838226187859107193842537645068509917916776670405793940188147004613923164319073979237029090290342646545415303898613075198753694236213091156875109269645109902654563722013460041197822272695317336406608217135840583528837282087963551344881678848886152190361638049958635597850589742054479541733618783006215711649160513161434486011694482642338776924485619993478166700942348910905625929258538716906918239593234045442140638823440375931298588582357311328912502886164575865492706411400018647557825712703586280721785305882783828400598373076867058539659347603736155289970040854902217405793399898639752903390701499421714522414509067201469395375964355266552530224063505702149068852493337097138011752535840204878778982016839493750621099532380166477576156204313890242119284321080834691664720598675811111822992451457414282727587700351782873322052513663817399372896905551849333564896671867993230994809123243234507072430045371555453852987749806373821173779759453377018332911599431090091032987342925290446628497851226239571911269499420339115013892195773051940605862473316465785654849225503770111312535361416380773155889872332405683733831426767547373580582091035629643632540512952189987737678160597048294778969304327027210275948455674453236262839154080074568334582883570619825831226140971831711658927333480481928182697713987343677648379764985166406743640242283854300310448693807776061597531910769525947287577900706718826103785596785921845226335609791278703641551095865864085899920717656328533995104703975779511697319507049231175460901569830289193452480303221399763106420554420341192520391409424883581883694523863895837598512470591160993211307515802104272746285004603692432766765414859848386623269511791173652157150141840878102484156378412269176234933647897367244527700960161992118991442782394798806421135821027715532451126445046072398366938491267209847727693656677668053304249909617636887704742434285014260391829335655664044518467682381395545068200785822929236
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c32 : packedCheck codebook 256 z32 factors [] x32 y32 1209631 = true := by decide +kernel
private theorem k32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x32 y32 1209631 → False := by
  apply packed_sound C codebook 256 z32 factors [] ?_ x32 y32 1209631 c32
  intro X Y N hh
  simp at hh
private def x33 : List ℕ := [524287,131071,37591,8191,6143,367,127,103,43,37,23,19,13,11,7,5]
private def y33 : List ℕ := [566911,504991,262111,210943,75181,26161,24571,16381,13183,11743,9397,7621,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z33 : ℕ := 92545981696665669692828477096244293361904363183084377517350136604641639875955386583851444435923212253609789279418760794146967922545218831061200501204510158592893088527923148844905214613727077402919867319630908404081378315633138348885462056110983177309845649520238363570052145144349162687183295910766846687766982883659782648853981328759844772962569505012427457582575221381839895019434518300365076019538613221793510729294796697929166496542132508078457635906283464681624622192464232861517052851991737569505437593833788616269539343085561331236762418582447382170298074294058655292550314263273994922579589944677367032302223923798513973830713372069837167092241402245815474136098071467402901440601776134985675328798039060485040855043415499793931918598279320843406895328230135737698767222682501631978078445158974710001079964346891535416760657014106035855112444529573306307553288280681947300533526678148230748745514631191743951558725689265947590613331341561267255044108499704545358271472134647970408442200262874279819507609407488874353061918905332897510278523252234806426859784414674938699321033211586207717522007960261091635250302153490045060280505106166362828868287710999144565294420774602507855082529143335497021637718131769922766203864883506052487691815109648585987200339661416423329499096827916025976414618320893117597921257267469382375274536041337183091150045003833050707742871787778503307901539725310254893413063717589413863190167118513479664909670278421449498154623731425326133243845876301934614826634706524007345827357650456645973673107192326305212001215194861591928960970895476774568191085006820648295680717999374333396493448200664914792723011650102235880112502882573937853972313495195058554840357154799889613334886072565448544513367106355754637340031884903636142252751672140498895824726921994129288640070531724433138446086942621580371369222453713738401325684647847083947223019609032601168165785234779652404219333936567490223637763339832757512447052027544476147059645801350260151849714617034173805098915876849508286874171783665814192523975255896453198130199076898779628661240657426836280112789800914210175119463576652804192516822007740124340860104119142474371946223302171154251563803525827816546519354650634062385790394894435430445623136106074804205704050890616888116130145862856164956639898262726117989010171894373940025363649874151129923244069032999932181654744619796792784917963004303361799112908302123492672590680855411412168699224353252621241481264459618323243607500318158644839506415164705557699837133585216466773873523229974654593161044016884262773128001188931046810321751729768852914832106657994221815691633926759279325525457244991102312554566248749863210513274536007385378024630003694910868590038237852704288174672179300153958321194415929289867637253931391569318402484815520107402993118474893624197774606076816514734892977127840263751770594223616115336291192607398474184182803186322459351252367796961917299138511222678430412311846300773805597508480967428615170806659633011139864674735964530917021391053145220082498100524972820271925222847373577709058014964697497628464039086456619507259131807560462324962930551022401460853841731152268643081688057019443250575989380502724010056236235222331668474967847388231490487704533608344299108504701275707628201116941464371141401234471720909081779189829374351389696879238028131269708450969330490434309293108254970741971625735362776515574958195933913918800636318045891826687422015846382673900380794014589165567863691188314452423928949897941047840267038116545505855206419949097883676494134375817783920364626345741908
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c33 : packedCheck codebook 256 z33 factors [(x32,y32,1209631)] x33 y33 1048447 = true := by decide +kernel
private theorem k33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x33 y33 1048447 → False := by
  apply packed_sound C codebook 256 z33 factors [(x32,y32,1209631)] ?_ x33 y33 1048447 c33
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k32 C
private def x34 : List ℕ := [37591,8191,6143,367,127,103,43,37,23,19,13,11,7,5]
private def y34 : List ℕ := [75181,26161,24571,16381,13183,11743,9397,7621,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z34 : ℕ := 270481645434098243649659287840484221208007945983949506655886160578853876326371421613994609076929110013713209748506776026119717867429992474434403858339461087664959729860332826356513906094808135671684462593057668068255751416994904704708126099460590841796352107369914158701694580884300264817910562254293088608321484741799340566900004648747790387452378052670067998513651370695782239863034577591654852092873396932414121005958404756658946527175947877348592608044321433124773792637568456339821725508046394885656475846630991573103908380221924016688820375893277799725163658618226162456067737412547390157644697625284266139096025017540272583506888655582284246382599014163326972856745083410512740517994549096488369945155481687559535424041816600976822755128536981240932453080358643446463294209279974604732144343204812280490891132239383923940043370814136092965183607357520812649294134820083311095182890291485048859841032539994942141816298206579095512278773347339400188578373080601599163467125533336344910098706183959456543789385480976605589564437222534969557757623050885144803593119052172374648537207491478183372988989468570081234134695110467780039439160129352567970575984085680479901419292178948547226281921364640303295876364447248903569559964196899080061359067261710606049699361362112675004830376990687267678755231544319153340662704823111088702352080479919569833395392958417698948254704065177263743821215701985960505480329851196565525070690388892040111853746370123180462999654001613776925622230923185051152517509594266173391486416260339786602448716382114957806408783233526432879529925556610549001330525956116395849504551521205252915770141295263084401429079771835212680390275376897052676405066979666410936429555266518039848957223035959124430501122986287043782456046892360448182114900012050172753477096227352740323423888298016010705712421536201815730104457369952288266940507409081549318712784528528970579691838815405016657380881368556048543192650632672893828377806326862525104221431260036044420257848940342847709195947991806635211817202501337328853756625746658720201490715792155587175175218183680405275518658432928764170902432298825445611490538190848045940752841833148609272184115416025407188927264647711002497506076551215850368758429603083061866967326431332563525323653412038472240013230780557424651815112614477039879764691215262555239669028329551618866680397856095454021653028437558824907066039380471227990156219537985662392132822575177506524963167114887966953378454866028049309672847900701479900281112329835188958359732305403154820986549356700340954789539789159283860285708312739881077153626696140195898890958808819400817162875556848270854106837889439550751594392968236671771652116623707902569097504030168600188766175090480140163871873867729261535685583642615355783258452543016491680886190572916671085125515532447880092562970458827905691388481008308988649508560763228869872468292518959317115076765325956314644757236342422415441939340265680090706220334215612660144462365943312833057208054094242711792831748499761692959465417928860081470257944833701054087854896181942328611609471487272081078552615326278384133862361189489712215199074726296031631214969714750645143807476277859848904474498962802070786916178846571613891697286918474183526892230699834421168411737259866270385025677052466739313579768945311646998321833874995990485602478975614030241380275706982383762113511174693617592691996751703048874645960529209561822282903966392794759558909624341666690364785612044602617010740170556400753771162773383115127710827830088517940558426638459582385218793238899246864242126230602121828562787699370120003967434919040306214225205303182648704788772172030328230219659625930918307978303468948198540446097207214261651845970064735346403354585945995832660257213716
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c34 : packedCheck codebook 256 z34 factors [(x33,y33,1048447)] x34 y34 131071 = true := by decide +kernel
private theorem k34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x34 y34 131071 → False := by
  apply packed_sound C codebook 256 z34 factors [(x33,y33,1048447)] ?_ x34 y34 131071 c34
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k33 C
private def x35 : List ℕ := [6143,367,127,103,43,37,23,19,13,11,7,5]
private def y35 : List ℕ := [8191,7621,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z35 : ℕ := 7146493311735248051344428095626539911262424567633157885797505070046099962782150799513180925512278854793275781509468393089658576225934810669689032723962904674615736003632519479084973011423943692920600039222844682521549959279523765346052231480797356947772696163244783161057779968208012158833549280116939639391677715157460640262362667715743227090092403560990116967219526115398941308075415898162168080737781437735460417660352562441117982482065222559313731824398828401261104924086268142929715752677785614724705863582725974297350834983247247952922338066635116308894443852563644456128393618832146108443200337423500839747320876786436108472615290736515739827735768658090199785837035608168688988431096273278993453090573440686216211061273538260247566695635305062017280593802590504153700749699377508457659535687007833203149907843275898675112236756502627625914181386417894189288459897745489692664816290637688385195379522001010098382533466895865325516503280239945864372528945549844170033819097955548624374324729254833747494862844113742143694667639527886820513473158240464023558197832152919312349525837072110168034885718984034806237082630541145565571651002286661394068289919533783571988844056734914164571617680323307933340891141294455719344884048014822791283024743001048547300168884116284879094635799193322183155885374816185440173564825116149457154113776413599366911482395328789780249894612529979658663250176581898058886090043858350492872092600539589031275308354391189815740617892264860270246552053883381696581169411125614027454972220667372403374275346151481403022531372840872386810937531518427765038094111544752907298166891018949840931551992283660312714174683437281380793273015961566474061474661181248287902691697174409194478195924070347333732777259083541514478885989382635166231336284172788623169081956437464628640996267793838001390286893664988382777168915532108019452343600661275581908843870035277494689165482973061415020161132633255406112398077406489955939106336491635873359116724717536238822869408301074715197073629148074716886127807075632069880540329142094103594405235035296409816459965960414109619993137147342002810409291879200027270580433928185981546216290565806546656255390205686251077330078526343065642050265813256939952640778441902277489637873142201112022569172756482278858974725462371130946533702523995888903880490185424707188884556372732983330921364129308066226935495945052542903418743367673072245267979393211563017971335661795945756210688796318810729500736935357010763035281194306686510725454405004653618232588877236650095990340210913494724266407772609653029172493426708
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c35 : packedCheck codebook 256 z35 factors [] x35 y35 9397 = true := by decide +kernel
private theorem k35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x35 y35 9397 → False := by
  apply packed_sound C codebook 256 z35 factors [] ?_ x35 y35 9397 c35
  intro X Y N hh
  simp at hh
private def x36 : List ℕ := [28411,8191,7103,367,127,103,43,37,23,19,13,11,7,5]
private def y36 : List ℕ := [26161,16381,13183,11743,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z36 : ℕ := 6768608065810668536588926064880129412733051898954799796593504832710688050949681079238487600268738039151141093270457648618912724956579321486924865813831255607273108565677316743592138919616429037436160249318094087204773518466000232989361412858750315458339219784072718226276808421326975268050466958754288810762651440795640558736811649296548939032200358096084875070882392100682931925205724870089550751228284063633414123935677930808595019088036101450119516807912683230062431134643076777799649727211311362205117439012021005566111889272834274201123909211942071703305136508258720228398010609700825507566003128092724931123006336799507416175287177425197926774427588945691162908317042308922625297594287122229034080179015747285228562067273771751516663122251082712381547619115860134027974928450214664954906143119617798022717326842636174832330067931264348679496060257963841071008338940891457544456009371791255855712894495222183774465514452407733475079271556497280271471343896496798806353297574675314690319205088810963448870532859249186960187746317659426597890601462838244952434797816412572019761124468143503206518288889011075043096148500859989711495258149254884458726877184705215882125045910363349525278012887863393843968644544760419740360760737694727367884691517813578431966388945003836541812279517221053920011323693746227884878026312382633745481259153533700712271202636506899118430833384523020905853179894433330057789616490560404713915594448738396183064523103947168611693098987115093735673272289340162636989995659090475063279020772235196850991311736938452696789123533734036313734539316079842271868447357146118108982263572799409758898112656694617958373036391571796572989528550424621454296516767290886897933167519513857044688791207416801804440552459288067528442248585793724941567485278839395972939227447023461288323337488021665235963907701145661112473394998087384150956814301811886689111401568810700467004845353397366613523520773401272549659477943052316406343574249268261667765376248448306214991163843177836414320789676521692847155195335634257614400828973226126018024271506066235482173145689632529324769988642749138451519306009114308017406153019206499386265727068164952694469443504858027166735944978758869795299522344114969621714076168786520436786853176413152771397528466205625782152010325061503850873732016036477651125286051213081794001419362291953407717616760423546031678320480524252827038282959307612106786808908261386919992941630679619766912883668338470595337698417298542729535919321751314753215959798466261302295688059158681753299239396540175623584365971624343139602661001993587022950498763239997998976026782459940814496417011245233897449221636857408491211093369048393914807316705887625145448868615448441817405055135372653975830794321838417548565287053457334128987360692932440972573692392102660510592174054663665555917259373703180014531300392028150784729899789916238536789780101474584494791584282472274137380004395334231902296669975200222059444394418591264377285450308682368784230155543668857930744163550077532568796626346800458046399576698676845242174122647055860872952425839168128610727367035677704578362689439229308812119033272214811058173596831764454500808018461064807227068011268032519650929461005786986708631919222202245889825725938488183046614472111156974087005321871880957044137054930526481966448004710589623991449424161788216802124266310295991640181962320254890320269428305416061493129673126195759350678544165085101337159225032538300868530440674848043186655349214652377899834628406245355187874950497644324108640032153550939852742394182654040130728688234670485444015810204
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c36 : packedCheck codebook 256 z36 factors [] x36 y36 56821 = true := by decide +kernel
private theorem k36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x36 y36 56821 → False := by
  apply packed_sound C codebook 256 z36 factors [] ?_ x36 y36 56821 c36
  intro X Y N hh
  simp at hh
private def x37 : List ℕ := [131071,16381,8191,7621,367,127,103,43,37,23,19,13,11,7,5]
private def y37 : List ℕ := [31459487,23411711,16781441,16776191,12482321,11184127,8454143,6059903,5852927,4226297,4194271,3901951,2097023,2019967,786431,780287,757487,699007,528383,524287,504991,393143,372871,262127,243871,195071,131063,66047,48767,33023,15241,11743,8807,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z37 : ℕ := 5050778416832756082255463881645413219775712910170629469496250199584225737961656697576898913549060724061028291124451847132453204242650388740024485872155595061525309691199829332866100951984104781545540267868775261038426304937481722959709432320219341217357184800952630620311858452349312597230503739623851639946566488387353774414907738464152494983813970990995768375040823105899455968211440871059083446390376981225944583165056221100643924452572407511450622673211371525349130907632993276255102788627180353496958741663398229320437195366853386827285084801099483570668570272202467815228762708844205453957512217431583542421846310051603500820719924098985203005988390751781830397984015002136678794448894809035678778282993255327504545428413963978173868881051716769590556237617692073571706952407168069977198383945581316923466806013227494820978132609885118679184809005380797115126813075080681168823448566356653131760949987839202156565204221114193844700060588724590981831843782806296055557191002984734554831993333480603369883085841470740474376446503468160298029719751129091028397219914525503517929817444069472085652423712642187029550207096311405680701751400419037897385884831660392068589933153842641382123437207703732623055396908956711480614243586939445527782450577338846233210007813894365266500554316170374117452571792233387824032318398910881329099518434584237399516403247161980644882866520745479730930195603079604897126409005222336786275975643982402064087399694017920745855208291765820678523094299273432469771734186120404054912155625894371313543530021696353025108013570525718649660300849495167107592458380937718858929708200531956242515620752393503579855073963855619952711596783201446933337253683769470936094044229571364871915999729703518160272241992359092438993488942738221111531234247590044619298820119221609926892598509897475362234791864197810477001915626158398213172905286092858169149437408252335801858399149131270104923840408865504472769387725751348377512670658198725411233783341219495641266012935509344620891400245470606200473712637111178799647527539777070031083615683156890892971532576956669688111087941225892821356669892688450769716618844886239515771723124520150043221826143490061464692200076365232621521290548410128460626880019914332216927676939348254083542962130602855440358081700308209535410893673490613777696948336227189763130329373828318572962480034061787205333230042604917791773450557496847258936585210988726116278944770498614100958980468992944708168107547219364450242222793385503906135289271504533435594535765098
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c37 : packedCheck codebook 256 z37 factors [] x37 y37 31459487 = true := by decide +kernel
private theorem k37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x37 y37 31459487 → False := by
  apply packed_sound C codebook 256 z37 factors [] ?_ x37 y37 31459487 c37
  intro X Y N hh
  simp at hh
private def x38 : List ℕ := [16381,8191,7621,367,127,103,43,37,23,19,13,11,7,5]
private def y38 : List ℕ := [195071,131071,131063,66047,48767,33023,15241,11743,8807,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z38 : ℕ := 5699700903782845380025290870563122222861294017433539128628673031599435957293977143780382566511180888439247251461261557297435386470239432938982217712717811215961546696513172532726369621441291217559372267015519710192792043027091819768849683996916405457875472736405317691254929356418000551156719978110403631020208644164823079419370614583683388018397513191467711899949936679768712976048895455731494678075810832853335258292388297690673850176586794651017069547224560244395172896861786370080921439120368915865209444753737162719000811944210829428127206911309791451070128674167519617649753607808646462419833084550472627112895145658571402142572136093520966073630963105585194882447589353136934116757568247886111661937394580353506630212230947284028470962297143569138941523819735027788703367136681963704461877403157603946812562660482542617300555981380971600110097862859551363859372392484630585165943209303988221825552303870181472589076992202545346378811153373322373054378822164996520877543847201763860969119947793243444564153996512246800958071611355387735719169928942922304247167310221105322430518516784662823384950794728452355667740724253345682544261221470665491723779462342229104140196312260040329142219355155549140131108319298548276069874785758672384365952515940656397537761306229842521008453683971712671938652531346356714658167956431497485243478737177047856431023581143232978199884094734171844421841224792740646777970784009978304368721380221838390536423912148160960026103376331499869319742879789467358138055380349804017777216128538326492000867403950803296142968641019785884251256303450983488610920497942865354991969437132525834001904639316004869102596204044309305766671733137048690324656908446003712717733154182562514933772491926977507322750926637573931503102045237117884128993576316911160158308134207589932422678346259087488327166516037555765101021357031096266940771876238914721400891214939763476094759094603206968740457261114221897941497641631465162695185462581718753979701913199861285976241906863267691942786379586304361519142462107860841878145613334218107070454831973384240126871901446324740471852185980145178516303240418581420907278595544905878574287526158074009618977489972721049806836920938646941557820141223016444434523444846001340804587028299137674930780347939466525371840543630572907633739280002329659627774222663533096382636386683541942534076031427630523849254622374212512949591499661884179064749560208314193787940783502414840035837290694834964212902210737669142413073591771292292106836995049943698360919105377884913671224886347148383428195448161384708575270092511096678691865520846117196769845723179689122140362042308368264807181377917728480471802399419296561368747860
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c38 : packedCheck codebook 256 z38 factors [] x38 y38 243871 = true := by decide +kernel
private theorem k38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x38 y38 243871 → False := by
  apply packed_sound C codebook 256 z38 factors [] ?_ x38 y38 243871 c38
  intro X Y N hh
  simp at hh
private def x39 : List ℕ := [8191,7621,367,127,103,43,37,23,19,13,11,7,5]
private def y39 : List ℕ := [11743,8807,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z39 : ℕ := 209387866367563015703392406163726775609731036783257275614315264891486126102310329971467794950456305223153400804794617451096800790253178251388236515541570084053356790071684439674017873466504602400177337632239988984622623673003574026773723582763925758260751505241021157992081195817201649085981473451834054425325741321598045097464162526675804798672227547756083108186149932248676596014413190214168152725817488037516994499567386888975415346720912845436427019919624385427771788982730109210848139041022292129345549553399014863571084419990708844724589047547746732832038352616089726988444893469759391807564901694029303881634450615853750723573210591875363519801618646405188077502281697545977954438132395157018291755216334013156243722193985380459934876455855318392194290028425110028685285250226649818126148499749053553114141747610316026772130616897475999002523658809507890611770473586028465115663733461320054919232555791447905224549408194852547317015494763822458659896543047094503272101929579616929649440435964674117293942611111417800268873501144580935273331959577538186758246310596109914256010414646401985719440036175973022420423678813364664829408385948528887786450675676745635874610865030991200921566958614866017268816632168443646854750448723079175707746537188787759308912440387531414955227158086220054469708505445289051816134673557478670053211435449722552836325532414758410134014975057430720032267922187956930597716252073860497534355501153198466185841294982423758418662587789240290453866897441958502728398611868406212836195250293172836945873271570968630665639387550043077856689540782446494995879552126103877345217959882003569393738202656356373475803195700754923259836698875868263433198731239813622659220959868225443964902420182250405836441484943410535960460234053302949988455828111930812050843441681435003409529658653424107442591778381724265936008466598390837387542545074995404043185961672094774859952533614409182619464197348309472307509559183699212269212948174225745258981210505594299383970883277657894769112563709787385291114475026405491931963005060922916980360254207667659618997850856842174385213882520289135941107214485633656133912230017126775394601447986345065051745462933045265965946939468513212591356568231100965265938076527377536279127711103986378517874013612643020961630838140717328516909475376943577351363429922698662063786895346798471737268271597095661926024539285597785761622486955187377436206536877168951272171093922696367663745983327849871886697148377790347067464794781625065450255328715879788959379871652192173892522079172875883040309804680831478758185897895095273401250346162835914072806820128771184358599518171081408175473328588963930374316989404731755517093510636067178426034381274568549943982090333966645250454946186801498955017636634582348381164096696304990938870402545276858156002620603586299629643812139922392853376762257225364962775571837606023625065976879867990999331577557360576431710382525910621984572775111152578866659993417081180385699139761881840308412927143546734000722900793308770762619668280511348962968505577347790846838177760778733923931592925639525307496397602068643530593462252804077106269997747169651770743459864759071640853521036993054792840528391410649037813218117456260608108637302745244407745117683709993082644665634082262196310452677881317892836621348193935501248187988
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c39 : packedCheck codebook 256 z39 factors [(x37,y37,31459487),(x38,y38,243871)] x39 y39 15241 = true := by decide +kernel
private theorem k39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x39 y39 15241 → False := by
  apply packed_sound C codebook 256 z39 factors [(x37,y37,31459487),(x38,y38,243871)] ?_ x39 y39 15241 c39
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k37 C
  · exact k38 C
private def x40 : List ℕ := [8807,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y40 : List ℕ := [9397,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z40 : ℕ := 1323330631258780121472020024534865496245126855641879843608139209318556486813711379057833085261592264096467291338188113366033421495478222546792650914943802006876789640649632465462674802207515172767230233373635112266152583526016244266193509082648740773531930396953484010736979965093447123495449684986006761202633303779072172335222197405637314353191324340440783960746274822241978758165225831854477894695101833545797109572981767184059879383066106105973504644833135905160507083520382695804912754160212709265926020055562668339769046609626636920772101591120123246692770606532831175351455735342368974444724416435513009383273544243289987429015531896296122438565283893806931392720357113684132599703260383534168465581967435262001960330879071763462398558525872575030478812896882269624467545236050517319992250191872309467277081163643504551922259351090637013779959684979431920919766011226774959159388724632886230950993080606240320467964475286398664051777108871852180381708492488106275540891058317351906176173130377394940395219348163249989110131208672768705344959008552283454214441042794047043444392589782003363575247009292611047346416620328466627813475265750794805398633676559034456011666679212719301638349008863240898439660317500221266298960327396358679371010265357652810697591259555152037629816241605469144190549921278015339446187254137526251823566998614572749419589880814708479229294139315240935777446243365770774228881137578652817102511884142442287078999235824485465454494000168029743554094628556713080598754667048589505206224574649141625024944586513951747567263960348880612279786679671316276054498780167460594203651021681820396780552203874253155210355829000994111927431430906159870798444539866327874546639166331076218972858771793342344847403260754599864932015944567045086593656169651828057946982687174040146477805775937479149713979366507974946582746631284494755686380267619845621357965774726498626523838191155655102669569982286710018754330769896219430780275997769788851826943212592929576738140046724639919863725391618520618282048480979497363964581054632467441703737951198906524588907683742921471889019191646128396391482522132397067973848630292617695294830800808471687583925807633859297989923110723877223227190380248778400261068559349866489863544678758747718505081429981557032949366967330473830388062814995603508046246674846356700558961035376333762890355279092357798362384458057935588415327136934148876263595102951771538407552213029006692480183436872846257160323278035378278516931108693056049790842766979611845506077871793737844879534600544420206135587684438404075033158896832533023406661460634487523469773473069980547214596852931320348228906324303295474339376093426126308812120793518680208034867861054600436737487341635122597745532390369527423222996768508407071558700025118907135436212742933408639306588449825176431698423697028301340234598946378442579628091138114776741844566896361810399048076810016575609429893442104820562338872401135306679509999009472629043476281564277785231711079989977763607270215362690924362712969170755593258172160974581893915422946058373967075146957760023063829645005992911024061043087039420629351189355235939047870520206529261086096932943620290256240443285484191849546741113235843443655053303061643938355304853935484904037653960575402867065180798458216898407765680374894456200247374310741283157608048573280161155032364707243673377830637412715489899707131700008201799389712340189160447501334879311922748372804956214197532807191381271227691584805256521045065583468730680074093824354013943872612980788224654530806052489712165065126112002477401548519712565596743618293715398053390972816327307946662535413292925052201257722220497054462769909046030459407432578950657576583967032386836777589867316755450858913465018289634714347425376740272536219407031871119736973486690829011916593370517175818381726536089814778824125080325593418496079928458102016767278815941550895859311091250871973226285657650252264788033488103760018866795899323562834868290307900647921036579043221494274532544162292120045768002395832938608808162205439326505550458152488185920638801144404001963491786109355668074235205139031867189805732103223332331833110119301032831550639250245067311272320701059734521632623973973716468137012894318736176347515588092056520519854340376748270745518811118857894489733379993922216123342862846489581564448381588511199250774103768672598299257983114845316463839388526070365971381908685635808428287828342369668510146642939748727421868176095448579250731956982874164028079015313714828748432974581688282825939212524755314503009607694588999070874786718215635540
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c40 : packedCheck codebook 256 z40 factors [] x40 y40 13183 = true := by decide +kernel
private theorem k40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x40 y40 13183 → False := by
  apply packed_sound C codebook 256 z40 factors [] ?_ x40 y40 13183 c40
  intro X Y N hh
  simp at hh
private def x41 : List ℕ := [11743,9397,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y41 : List ℕ := [196583,131071,79103,70457,66047,53147,39551,33023,26573,18793,16381,13183,9887,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z41 : ℕ := 6162691138658566398084720038737934481911544642358333217374386869466877534869041339708483904298549309941033243279486402110819810003144150860109778425834091195137234172549500843880872621738439586461411862801722045762760571325617728604989247142762636543830489412289279941947861150526895464132239797369746914564387771554146746323331289824362764096801145535870244663361729741793053258107659811335677906950003952126613122079764734974560536864487584275961177283887163448704691777485662071174179754421732859833825475490293965715820892158714748758916323791071635606730311166676790150784109287561370323378473522869106347656718301961779241522932262222587486489198897194195785229146776661573293000425462786684010513213477176852607497388202811045355441038214164959324061417603560815659740120505843578578479590750526222110249327558205016585940056361600984196453327873025896583177343588909307871410421414481258444490043741803301250711773861588151013519487022646399454330714547247718470938504526659009772504708442287116925584158714645366857315946442199163489351499016249550728837089879373226853305391206424620002669179132566325195534647398156509675187892682927056665231074444335574031873013480062047905368174566189798980340277536572613125830043486652676836597260763545280634511784903013765205472897234465851222518858555780204272295037893305666181125425050477111543680399868916123250776868238806732584757775001126379886799497984988775132554018510043859167578870741582107762151322746821719260727350766941662017815859529149909261709719050169362014719183850598166833061714234699627488745076805351122187737113376509331717376834376034394879118220822444142621234307624767520161829992027134130269235049912355682695399201748385291777120095537932913766378660367288504103530577754829973555476217207701662545417138156117454225710815105166253419869623370710817065680977002914854059743420146837814904402627571879708596576350241793977539170840313840600265458866579275992299260891927379460397201271653392879001471414792954507802613634883319350177203182650604177037698929686989209444312275152083141664741173607073200014414780072724093293786675799618655237004784625258732878534238611436380761633366570772753312461939146628981260040641494268581587520333837251386743207946866942807921697713732227470181584635538697672429271656288072486204886395945101179940947512494897417015382078049165388038365197852537435345905652864913712403322314552241566670215535809914771527309771440117513688259443023575555163882768772640566228229414005512653731325136120386268682843122809265341657188299698907477206549909734091583686614732322746608948078865925691467537375423400388147724088663518939100586497830046016417824166010771345906401235501853164706685012043152729130816004497259602251573127515595460449860427978585633511311426607491964374042647370821759241916240005278727028030525154086768087498083699652331524974946568804394451603917469214994521353884747335271967642056846613421065280044241552852
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c41 : packedCheck codebook 256 z41 factors [] x41 y41 210943 = true := by decide +kernel
private theorem k41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41 y41 210943 → False := by
  apply packed_sound C codebook 256 z41 factors [] ?_ x41 y41 210943 c41
  intro X Y N hh
  simp at hh
private def x42 : List ℕ := [262111,131071,13183,9397,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y42 : List ℕ := [225527,196583,66047,33023,18793,16381,11743,9887,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z42 : ℕ := 140276488268417451578071335020176759381019080600048628355997249069550540419592783352417660702077880870701090834409596033130102661965572035642448912758217405148581986218660270509937761723372432477793443215242636462579488119460431962467291361471496828563751143595763429342471081254242903875035898102752659293500862150952096004010126932553189892229490737582112101517584163982470663519995346918754529090222711044068843191914068206762286497208387364906831676898223838544548169354384097016158029763532052163941518521238591243015906450101681710094944358303096186412225601442421343888780151920061680165322153321041547709980903731147056353978239098155317784161732992752702516090572141400120824086892096078364095997098441006430373007628225644430633112249182493123520925689659035190276737272239351475305735941490816197634369674850330055727778813295564691585923177243113729728384203755942355854145677597051018026910726594922873769616920316188902635390525104066990198964594939680593293497449436263065713802465920745004907115577198338748243934995667140466305641862104421744445495750926209109638023648629892619463016427214714767807363700858659641367491132451214563609831863509262889857228314859586338873404290153276905955292399583020860039336765898903777262721437011914523483486742629695831130594270647640982729377774678802799087067594468226674491142634594390777194891925504441673553390508385902313100274267845382113012370428945103118358105206639566549441356845501949725294120546235897119608712268958318117863224674621736011650801870925368792642532292240040332219023785093590903074706068172354684790969188357320487996539334379686870316883469654024292404553555012950276415208647226984984212553571537745350235000010199764749182222397321780866448764535800471193727398478161287402450370558897997199135274857486987953466579399429601465626863198660340797943866915398420191610344485372939040909153553165971491444551076497478938057614508296024909072835938784900040952652207567455089764551576449804921675142459484273013924455008032056569035748111868824979933540047283703650104463267391479202004569192575725672464926295558705344276538428984869803823418724654224846629455194862285610066160052213242528843645021436663722979608456838494068327211554130310560078773826320111987225538961162399663708647119137781399400820698619294769747771023244527047345130874527812164138926071666474885223970913716168880047313320805108234841495843244665645007952356552482796506320417526148184745487018008021025846807046269961290297119888713534234126013498183024618976995494685481928463627722481775387758869989190746027737024604180713245069671008312009222905565836578522412495505774513876
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c42 : packedCheck codebook 256 z42 factors [] x42 y42 316391 = true := by decide +kernel
private theorem k42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x42 y42 316391 → False := by
  apply packed_sound C codebook 256 z42 factors [] ?_ x42 y42 316391 c42
  intro X Y N hh
  simp at hh
private def x43 : List ℕ := [33023,18793,9397,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y43 : List ℕ := [26573,16381,13183,11743,9887,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z43 : ℕ := 17955034883995177860383833953089378062082940645250762487916637816217461446390472006227676477138925503319096460008947070895481970708818919006635250717558542066922822484890498280281611313750523289457182390434380065787441921293712361625618986800271251547336399892077566771109498274565573591952674611062117795968632330561466601489826367896046559126769412896204987099746272539678791649279218617379218008219257894982150195771255204242488796636681990915907583455091356679055242170494070359272152310559684743295639000129515074651006033483608265939410867778998135457728268625311702692417132999819011612978895358039406664448870980816870980932430971405409041272743901181091814853259676492611964386021943175828316372048536530831726204144605856742979025507686638116050490467856673226196547869589836600639819259254182677365547918336248287433558957275414973278604945346366938162522539636847425308977499998893152754988207887822922052922174343029361983082826921564823031521238141148726954172499452459039654815144134445512596227403464651245851040288235316021730069063247217204035801306011914214635172717903178541002600033347255822845994155609126655088970862078493451517802500097770138132049797293911021107011090391655467255429038863746297760805634578775744674642377275861245999081374750203541772330438649913206239745218102407082143495518495965856823749899010622146357758021748415962913836087255498318723390150623443592343039085526243064932182273185611194805286386203444893147370359212482647660034921477095338586291663366807755690549230473015442469167918544111309111623410724378225836255049313404593002141871265732080855885162275314898927678609198960599988676652500881932022574279607796465662440463622173138565189748614788642961751408380677022042354466532149847357537996200244108013627909309624686753341728100488656693293885397287736515353844976569868346041554863262084790442066878848609471331923538398640540808121165733289550069364538228244299965222576497608709948310296057557927123665134155862493419255659918522820315681008338952765647668750663892827320100282719779843544268978653170427114093103534734751328467779618635328856173071351394922469787753837575514545286621133838261845962386726430428763217268475887902777534881883446213223471891001057191656181724767021522366317304718407993332055539035224930086613342818059611036612151121841139038622890286197948091798969976228062360349279860332723566447314780755223051860964782477508369313392794485558100239400714779597668437166743132943310419863208259067675986577796192949751683998941189119073839831405313191074502678803691471149035237117635524953304141695248601030667540054064175540037490731392722298401249576721467324080683338472647011865748495521478564528220476389080596486779079188
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c43 : packedCheck codebook 256 z43 factors [] x43 y43 131071 = true := by decide +kernel
private theorem k43 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x43 y43 131071 → False := by
  apply packed_sound C codebook 256 z43 factors [] ?_ x43 y43 131071 c43
  intro X Y N hh
  simp at hh
private def x44 : List ℕ := [18793,9397,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y44 : List ℕ := [33023,26573,16381,13183,11743,9887,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z44 : ℕ := 1479779424883896957205565074947260491547054836089526497551844597121185209951701822653446510191786913564197754919063242912202806782925620612017960796165736226265728165782730631908028264428791967305831567955384069513420298591716944894028299490977862735131265614790318489908626279601086595247480258394743469723786416156160151778996675771801390798400075994377014892018378350343152692928322228388025006466481256508815695902581149961708282969085384898032363054122266945506202981236487232602346543370680318258210147498612074044466881307720706111077442193668454921920660263187639789100096212097850111981922614612594671225309893898397712095300846182320895940354233424496284687039992905883461816192066821704441939825261572704242069009487562846106088994598607170409712850692882413797584083750387528463172626654372079553304694130443801003796074661705622066628180692255202000985933111411987803781497999113703522288202647354595040741291374493075848590813808572728881717867994071143012747397046724051134986587790418368409533123224569852957928112758379357528966649025439837470049343674300636177813003284773477112997039898569408742888366365294068132910188775214149261388496783866415851775164796978129006285907821761590102250881205163931082663937437830929791015838840538098172060710409188060040036221487113089588053903540291357140282142660667356268601783507916928890799640457588032680791220283385878326373210106902583808747926811836199640006616316151402919576759437508624742356703503215444994741916970381560712390268674186140997720827845758161684239670003229249830810916550785941794905751628217913203586857086822001530441067574007579802664820160380309702582258165689852571786272616728308857214852418868283282966726528597444779651199661126167325796501118991007561948722807272804209227285797697021012181356794004596337892889426142038500903863133867955547945566656466692573393363490927458013999349808831170471288562071710531928359107975874989572656452664768008795970123097131528961044720862566009164720012638933741864306168026563763605128740492566846555310762915738213539652007995736075222426121483517849045803914635334026507233891465751485660913410710728981836963562018192440616393521685689295258677529345544595795941360430815179673100392091605699092610043329706556189304211118880848745285662329152632475719047519087624685055315995322169363615700980457894182941909415708002442879151744575703307293765179163201581659937636149076053861722150689474040277995500317696191430221727489991382217757980379309813826026278094772084452380892091763821516634925534518665856076911755913283457192694072511834254911069603718600114351522657640792111871677073758076247966499868148035321128035719799972403197480166814629305917846329715704063879569040087483717182383623710637135275713812076580947224220
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c44 : packedCheck codebook 256 z44 factors [] x44 y44 39551 = true := by decide +kernel
private theorem k44 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x44 y44 39551 → False := by
  apply packed_sound C codebook 256 z44 factors [] ?_ x44 y44 39551 c44
  intro X Y N hh
  simp at hh
private def x45 : List ℕ := [9397,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y45 : List ℕ := [9887,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z45 : ℕ := 24782410914729004800343818612349575136938382541151344631639773292857161593636329585192010014320320227017891189038540386628945963980266019895265284095888508766594638204533272411768863141950743091421742665147907750934734802155477788040866460675613961926445877635642943746824886902533769228588022020060170608031481982375082806958199727628572031212848949034033673499718444212576257758929193498810192300125243353145679912956961078387951206277917245360833462145107991591971236611178569310604561285680694734366975269502875590808553538950708182000708644449175143240947109101587915318692355430567208682818822655380391801103955434305601450270439576675843465781574232602320980287094907213646823449762326961223948713228002982108562315049001676041196392755083194777758821398164403189403975637940736407177020786838937235275905519285455392695336781696464165261996649955652084899372522153091886449372030602837976624346485839712524972476294905465081202811864185338286080014611012783620691370998090690434953391869326091149581226889828834856847159534604669908128477491232870980623577237516497565461162531995560568250818710248929667509063052879180789904447890193123644183758086982669705921380724714265756417948523804654725829267948402354085228339619476161677079468129295669728300734912651950653272995018164215839055827516742908926950841991804807667065799344941574609219043226491826882351277358413236417885513155794936028914074624568106137397969878587036303803793755668821985914704254950525644803289228268732487495303858127978847470126969798392993506982674258811025944167557617269337728041418769027274693714007945608565203655703656563743853592101884708964233898303669527452758994769968167548180531394691357271793177422599076644660297053495187501736647124654086950977182182709574083466029792017189663449204040237520612258717622421759452034023854193201564751837184376000161786328435765610394634761544350987560749724728376860466195382578045365308575590293520130568812604978781554489625036902436320839118003181085662652548582829519765003359299995974568710356817470783432599144847381045770772842112918521941114475518204488709720194888715508269099005042218817316221084728607483316380243582511602421542768720804428237592835695968489102911914973456612634184612004323730334813900146847969128128222093019780909845439169552775934173841611487460993216556832038774507812461694503496869089908074637055691981794665346911930419784129054539559369522916768720439149070401474955145223397218976531667848825097744294466059775837695105917114374694058867191706246235023128346422009618897655905229815498285931060759700521249432443003177096106802338937912702484583875977089787082270701953939348546013060742370551320285714303796658831467734845087376501207078149894617496226451269368717962990183786971721717444674832145632332411831598379079534441335602176064332390219515417452072570686898754564485620138798909172816028286008163796696335154333416872976175688653351366571377715891927550657748929241363124682801835783132070474165575989513335729878212427229902816103673717093278093653699358543743644069730537363575363814408803981056142971164510400032175718869720740975646856751111991328055647001447389656639040697649547446538506999974442829335400237581116799708893764033548142916091106062632499458629226946513079066312970505787865155464844128905967684553455412172926035065767786720877168348296957621317894330219616552687111805065348404085965065393271657717889172025697294107143676248297333075654976015911627821689445455495042760227857330995832688053407314109124125559811651485147358729992486304164551763140581441896715551661763993810806135078555256680997263865110425616863740253060234342545459331104260959347301848377919678426564640227323374701993576679909692491404644954444513020916844052925600211072007404193437947789429436103311013546223723451715440054941023894550931588894737938412550684472917991939097086412520286555853886554774133472524635317579311941020345130157786321791393942263029298778763031887092937835343042346071914624363466583218705928555230621692956293267308853124466638164130905855486852228132704117639507876805761079407480299673207351184811402348671107879232764185199222403369055796844082094804734464294563465792594198276129824614482441870509578892954931289334996364486165247680653259674197391325501594487951607723777808872133246555626495102314264583932342743858744477808734540628
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c45 : packedCheck codebook 256 z45 factors [(x41,y41,210943),(x42,y42,316391),(x43,y43,131071),(x44,y44,39551)] x45 y45 11743 = true := by decide +kernel
private theorem k45 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x45 y45 11743 → False := by
  apply packed_sound C codebook 256 z45 factors [(x41,y41,210943),(x42,y42,316391),(x43,y43,131071),(x44,y44,39551)] ?_ x45 y45 11743 c45
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k41 C
  · exact k42 C
  · exact k43 C
  · exact k44 C
private def x46 : List ℕ := [9887,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y46 : List ℕ := [9397,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z46 : ℕ := 1867773289296942568198483694542016380772009693521009100738921331743041425067375469768096378523672524994830624714302042087617783343178318492127208422705365568671281928057312558318483215940526906165217834781385256311641884763161340734083035356186370042803819636337881120859651458317031060782974890069787064248907156583179858734951062745758713798007781913160104193328803828213164840466944294840871860079149380099508917324281748074448806471972879146885966450539369452133655016334206117662408115273133289209035553366526245537903072660894171704425923766443280035991641898268852290207886391408588395410534342794042269205563629883833636909265823125460131021955631515444798099410405489396926171380609661515122738034262410142855325117177982039318108029072514461887036333024921267873047903279921215397184228428747651602154816643573872690367434047315678828723311231719825020131372051084888998303678822542730118815560780926104986899529326406956471426359003711410179999199864850250584688931802376184778071499132865522215290617627978574024130656099000345922561257352725584325598564564509023843529759013164143585668320282316498151614053335373422327662546861339829483294307897940046705954961604230377055371633565809308863747778951911094185013494495548741117133532249746262321705231807344584222598882644038617933829518241465685536061445470303617985398703097849012256948809579225232940466542714533779065763389979458296241201818230959884899652107842507949929760993809150041864774213464561661192590789468226922348978339553191450118230000354638439989188320404529712128798013662640663033358658093968576296664846569679080465755094921599408279588620122170860491680428509384447354579078839602661115542486409619718764570724743809128320985985072281957412623159848786599150022741693274755793005965809348757158251062072311194256535952366096482940774948802543483738931400144871485535907415447838785819788599841393189765122123502149654124853618758249154402900373827616029170679291617109663971415068720480113098474852268981974884229889597069694998265379026432131361063271663636621974490915641689379422616183324615423375417211207312264235805206723659012468511967362101767679768912797293929569066738253643964208069633780684879738799801150823110689207118365478959108088887998407087220386498991352976360124192108990926565593867306758877861144417181451559061474642948031362710743567298829476382824709510506486778806939076625305866562615636097484464994221845901775484867796558928711946589073066401483915412488445811144627448434014342158863102239681268999988196162547581180797251142191886326704369819829279559581312562992159762758816024614068738736127292357636091171120373411764687263062591952195931783728724789846632628212579921177438797521906726180603795143614416081586318746063341913507153704456870137592597470600959804803419448340510568062543889523423781533547853630615917258657402400234663103280789093251927245290046005711051573368115665115869579536627254202455349037280438855659585712195297272066271276135411597025487163633184102778917544330280292463815198613848566627052449551949431817949287683703132381008209565338527353905231182191411465940672379196348960589907422137175820958322257355104766372880148647706863579519753028626390730748873170806177755602036109499996351443786719948399037358353358913502028225366975817165161249624132897340477370794814486097252932708226443421790240754145143589800509064469621572180
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c46 : packedCheck codebook 256 z46 factors [] x46 y46 11743 = true := by decide +kernel
private theorem k46 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x46 y46 11743 → False := by
  apply packed_sound C codebook 256 z46 factors [] ?_ x46 y46 11743 c46
  intro X Y N hh
  simp at hh
private def x47 : List ℕ := [524287,131071,37591,13183,11743,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y47 : List ℕ := [528383,316391,262111,196583,75181,70457,66047,33023,16381,14207,9887,9397,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z47 : ℕ := 2105829588240311123019540172829441552786332590050532086099208863878169416265860792821179187040427366221477339248026282175707379941114728486128363366528256220223114731236599630872307906776068039758980417545887930857588525773188255157672082879930655230618379380391753709143347972355493099721072538788987607999085269276885921741970671725559731940994142625849137005116105257566596076955531084108950974415256228347264778498152807977596144214216036626764663596814931629236053568001080215101383918238026504127516033448227111603040442242304693999830478110242858933045859344875799829298367336468999875650030480693154306719338166625381231621578881064088919830052550242134962743722962016895824851006081027030680575501507128578613342582652489482871457672471122108448086711967944930622977237751373595496524505645659011146832068431150177362199431455250996153264443828543077457054407787786826820218268163153911035587638858979213029591045996415246588342774789126851540397307155926244394582841419182905367719814636688218591327225912755380438819507566980782778702686381904722064676957406848270078300724216976007812399147001754262002697742488633622073147699613834507098133679648943606294885960465714404658509071684179700482576780976387049245293148360563190768394936441453164282389161430361681271234498168179218619147077912968648407867858405130335992013731970840512697744445830033386609977116057977861815052816430407889515194665366211455873656283263654239252948272332894767621168170395325397625640465992158669092716929434378488529130593067238742276543589705088238029701049432360622864706884712725870963316302980152529780851542818310199690491983094936935057745329616449389151024495013545103032416765197968580536462364672205940053055388526680452738628400326243796035162214214287566573788150802058466153451148766080790512955496995772868508331794972228011987828358939202141509539773476499597628320414275374232455597254171346596616985826286404532620927555735028783333904484673879783206497609287170456401574924695723314248091976406182962442893986308033478700541157296708489191213239655061506333636984604165506038043717933148384998095934869754198413727008292949611528026510135328453352623396363144103833066328728640235991290234333000307912188780289701087929135563904335449557806133983377919110297181007313905252978997280560492796172754821851230294241939872384598206128584869102241402340184618546029863201218443549516905622330045714980154256946884365485705458485392466014473210767877954227421917760073303190838841420595615117886449290538351030325271457703851255019348696463977633267406771028771133543506632186297921221206260513753349038224715355421193063385863537739668565766333689134875002066908244835600393572500358827938637133503773120042132228965269222026061412515934501014248853104274391652972111644402097178721032921727749930162431774835362355181906193161620776322612011612110757661795474621189764418728775448230150773052137813249761332569102822648149433435520154267069055604142424588302276240996855744967432721691505338791065065859581633634820760559372714377591197012039995122712068442492989964973344239861289694409152555870426440667251672936527135023638961692563709915021256506770436694337345107942421420445202674774023773536152596338546759847760725220353630457266386552983688548987607600266262296397627038164
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c47 : packedCheck codebook 256 z47 factors [] x47 y47 563663 = true := by decide +kernel
private theorem k47 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x47 y47 563663 → False := by
  apply packed_sound C codebook 256 z47 factors [] ?_ x47 y47 563663 c47
  intro X Y N hh
  simp at hh
private def x48 : List ℕ := [13183,11743,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y48 : List ℕ := [16381,14207,9887,9397,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z48 : ℕ := 10557073192489796210505531053913943444072123078647968945795665731566475621783955516674011133034750127649603328740331988766689043189934486414170766844098710673949699694940912457307468056763677831274930819333493310069594433814646815370897347951576962346687342440867754255827458519202087465329480337307521937485080273469300076914155344449875169682931213949857391460876120031274452203982895640800031632000671766671593049548369876943941694655316591055496193419525155960571150382942307157366580873453542712440538034523940343071337922887316090449819492894183877158781298427836632347507334517644350503856937730711803689383050700856972008708998258977723187536258102189612635282278601066488491621553045994523781014448961705696800112850028529356223450421271298103321640340736031615532438483022531997775900045009453728439993284875541356309757898207718119779493025058551100764342809565066905904079592849692682152135523936513002147141581952860433997733405538968638879525980033641857541021646089997012586166317855571825730978917262559127613438298221560718157198718088152671343762003956764263981007362250941303028735713022995563540617552813719757636632398336760916689159139712092924481237445149496332725220328226862437349501541407897706879559031668342713499663221297525895944561872814059839812959304835546157720570052956412081258731656693138845077140855616982496189881196957757474592051073128515930185540428942387430785961035729230418494657805634455352181117541403325476217246613901801574117322202193921219740635975193145799255445877507388139924696618903355956510608905881488078948822629666435369336489495741135602369795403488289177257389666295255423345158840391001806403573233811737779635780441674290113821123683277379006145898756271807064630792580861978278763849439725509313024515255349221960509895134586677339548970544217265872602055989986190908258487695417606164732491080763352863332319095914166854630880681843981742900640829913859553140979904132320501438909217995208706436912255248820340206321106584397266005340638570975128348033408174505301183791293024780252733966621297826241932463209412420649490796020140171386345093478015720176616684468358480371892310524683153816471736462732387928264619568307820276380872509647630194459373735639749848475919610950209103300210000746294542587972551167134612286715225238593039289992833059906098069944475290695795639948540890775942678585686614471349034960269358884955222056150208338585803291514786145189532409211605389903295104911641054055592422210734083087681993244157272113366544803087143601141285895703618266636363630804872126434198268682864642150829107761215471023442695109197430710151654373525075437199681636081109977623710252477550975773999623383140404294738419884455165714821422864844056524199223550282972112307135402954750023731380221636119275069725522786899705528723051557829482166380824677942784961087556887893386698713786574260891167015128175523611430925612563406229062869391586780020514963227006132564559094854704034951117918056617847099409772445013375832612131330162168629396313631657741253260176320127531809022048172404489431713746704257718498408607236545739174397451562576924308268151215128692784412634270967642361616573172104764275678724303483876171050788425753284905221652947297622190657319025293120103587687819683816813360791278257999600369082552870992508132074601355760723683456712083886894022633786813158102305163403245227767552394940414318693132634973143717516121021113391138056253861709060040851900109332
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c48 : packedCheck codebook 256 z48 factors [(x47,y47,563663)] x48 y48 33023 = true := by decide +kernel
private theorem k48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48 y48 33023 → False := by
  apply packed_sound C codebook 256 z48 factors [(x47,y47,563663)] ?_ x48 y48 33023 c48
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k47 C
private def x49 : List ℕ := [131071,75181,37591,16381,11743,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y49 : List ℕ := [210943,79103,70457,66047,53147,39551,33023,26573,26161,14207,13183,9887,9397,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z49 : ℕ := 234609310449369137363037800102470318270577765784403148973789117524487016936287156823500738595097143483154356907782904468779505968528022395677866554239069322765228320577466693368149106791788757034053012850818325271063482014073050799886525174452303522929499462533797683215662111753050865363635251003445106424119620031725178478878432219455827230618694677588224831585706869238154918781560948800264754232918981364946119066191623844988051557634792801849420316739620101571485519508836505373782997328730610144468986057730956644803673893916987295833585767366183352747695240566053390501405065656634941884808900132044694367278347323890387694656814413559514295067106890265397805557507244418298128772253246308755974985938581830178480383802970068176405925410288527207180359692341695571170604908522547053019958531732927763320147823320354413743394767802816808034539003002550771774511547968319975601773834285352129227600283456563548604707520731312174753167802582466378170226294580297593885381473542432117369826184155172390299967218647207780389428671191983067827351558965825662480400963703664780625676391168161867981652929587371494736083049074993342193954859791892651851034457009907556389552630617016848309824804165456349751925980083859467114145301304365040825068352142536191952426602456837753121091621824504589996014881387009029834418889826078831514747613870368945418985190234774573284042727601587577447331059767848256136188341324670455922631785083605532396213712408023624007342150895365455995961491864982403441721960353717254444538583869099077614336271431253065803414148085852119232564509948805874049695819576745715907436799600557033385857261761368702577397713178567640981811310221992427169113910459055602715923497265606605626340597294586817048925271025776950186426880523081680679280162341339952421772164307084238948990677947951257730010685348819319036374262524526021798025469369811540991595606943443454127778602910500010290223820820391098172142023674820433193553173941421331983705988993984161064126112794014937873076188259858865670198881139944335393986137635151141023087672286367515908159287397726206128191755672201417725799753711534924984770919431980259461750215179787770147697395945210288512010939377562621862822020538911030980343420747647259113597630474879104595834052539730416512120757454581762480644769810202598002277812577004514524880821851591834275336577041967682224345233632803770751446222668561581209986850913699459029304212547258234446811878923976024536917679369622205897952718822320044367273316620148162805071742208999964592062183016037873960059895119638233473564843038239075433181931084234950570312958365250330971245908
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c49 : packedCheck codebook 256 z49 factors [] x49 y49 393143 = true := by decide +kernel
private theorem k49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x49 y49 393143 → False := by
  apply packed_sound C codebook 256 z49 factors [] ?_ x49 y49 393143 c49
  intro X Y N hh
  simp at hh
private def x50 : List ℕ := [16381,11743,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y50 : List ℕ := [26573,26161,14207,13183,9887,9397,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z50 : ℕ := 7191080225162918933211609904723584308211506146842551836743747351508050434863579383330167646077565949164388695806822226228009999177789727897463024947412142814389156086306517649274114550447198224575686230356407621295654311050610832321297997102363238610894945738542027718984007702580828749940204554104916736435323440561465722400838770461170709170396912642863752689569381053958997118574934127923538166713390052848933406487711943858622932332282998324308657753942549607714484895591075182637915747501891507174585497399300141675506765830531553940845165447675792738845479548705647009854797895871892984120764952882513863128663561997905000641907017730586123074416829587537276672850105138829194891132445334083740446099661977955235350878227585926141476744617119151182399038672375297920091456371852945895405104207269871128408286197152332435978219235079909081412264533552365740534500871694097737777677528230498814909923014487147029912893582010596892645305043811124004277318536050403075408224379566656880883144030254955713570229093652451924403729630911771759908875379853845793746637083647467870689196040509034469572247225666878472985838640413948691143185818547926902706555206073312427100327948382214044114254062443025390961980162856265367551567438372136948483220628666909253526539117171514545732238347042788743188689788566154378621899985530086347526144884126694617183139266833934265540568755905214693674540779020335837643354317647955467923075058440877439252568105633443364360051336433987874700937265850393284448120264496685911415628459016173419237268914680709970890009390009008480408335447891951919464511530649472145790501249511566352190395434834955010640391588772138694559580703507680428927967294163066348619804199515084038897846921772101569304068866691585414434890861843341751342843024833882845834405495822446753516046456809601003632391696274656022829494615414868693516443012393901930810767148110527266977419657269489519120051141953863406566554488394424302225618511324177953773459073013033894249067772742589723433055912529547861335439059701993644288320864220083409787705138784559428600277766051207285003014816921391781119169819878468994185214232140343376948189713816271241015264257439987925130162221182124443370052102548075473295227625948324581700809310609489526254753372774641589817662003113729383943285102682369000758657680848795356745756894355746852471665832066183096324109467594116017696023580123137635114975301844842071989611446641872041837268729847506869150134725796426272259345390691882332875941743565525894144416350265941349580836983324791810862834246185105609857680113853682796393639072469318583428617078490582580552277946311070876093269651267818363496091680315795624582255405717386781941860267900572756
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c50 : packedCheck codebook 256 z50 factors [(x49,y49,393143)] x50 y50 33023 = true := by decide +kernel
private theorem k50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x50 y50 33023 → False := by
  apply packed_sound C codebook 256 z50 factors [(x49,y49,393143)] ?_ x50 y50 33023 c50
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k49 C
private def x51 : List ℕ := [16381,14207,8191,367,127,103,43,37,23,19,13,11,7,5]
private def y51 : List ℕ := [13183,11743,9887,9397,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z51 : ℕ := 625335721537336939341482666431917035052181855574349066640681812028972767887884354341656533996374390934217783638377922724186474289680959739128754677428671064204083662503671977426798585102805408247964286118928726063148024075901487507172352257510218579137310715169081338809040061487603805300533851945096515544289612468786918321773944858536632234148489618813860724098077505770715314518912390843977458865851536587299199234724941062642713677682447761665287359717551405836553364610614852754406286599746893326592686813334211848458748201300424026790527812616676766074503139837753157976260650690529198407512094859917303319570252446973035282743875264397409076279448894662450243787684284255923616602332926779420098461643475376043118491193092088315741760292194050781670621405758941977387385073152774369723959664613968941227580379248544839850804745614539841719125749966848988926257447905341399533345518347763233024479155261125166986505185570965054795270004461966376971932952365949576379271320032119097382429154407826761437455143884058230967431030327816069807330431014542102436980900804656146550543100259686799576216030552464032756416060245857578477624461219959429729648603330318696588906714905000852639003046367836249071748578798897340111202061003220124796568469572461503199671509814945806126356278230139752283830578844223798167815819230004461733464788300999430462102088112978125231268748024184558051422226905122073396107267110104558970301855856444908684352454525032189286722264293225108025006525619928852094822031150042778792635809463536064902731877366155225616570837046426192536639998601658690610559389263712425273263722934852738604406555034028732320580649768890318204264147946794222194870641820532286957224561306954430144209348439079572625708899559797283792643835445850805601455105649878443059916318433880324113271439341776908757657146690415013510010482148225257155188586538199260755734602570927178045418875733381534068931764230786488735845619713164950770828880350969478326009165994947237042374875017725969751159689529665685028080504928257016751961723820605781003399505142573332135559835594742984214682142334814638316024822726926425745383864351025837332829972562990046504644046383060786636983686269981807693726605391875262488210675193735767327074548452498235517250597446962439518141853970858445374525961359795426588
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c51 : packedCheck codebook 256 z51 factors [] x51 y51 26161 = true := by decide +kernel
private theorem k51 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x51 y51 26161 → False := by
  apply packed_sound C codebook 256 z51 factors [] ?_ x51 y51 26161 c51
  intro X Y N hh
  simp at hh
private def x52 : List ℕ := [8191,367,127,103,43,37,23,19,13,11,7,5]
private def y52 : List ℕ := [9887,9397,8807,7621,7103,6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z52 : ℕ := 67869566763985908701432731286562982872566287665922393234021805973982387231649951857554862400618268565689569312223918878084628469721892701436279381830355899339910695003935716199423018620381851346340759644211191144373234310325816291362876476580382909850314144923919897870387634802323971430155519270032758327157103914536178142596568262100201019349711185037084928337250121703395669050130765328878272806419386422403361816983785604259826511956047781583362427988600970264933782893468496350019976251164708495224863080481324520439226712641328343658513310587423765655613004689672137676826263988696700258509397703126469412344281178647062975843177419992108492458518929099199745685344309454694335232581544522076028897351889435655909446390384649391519311621736564607342779464178214708660230460315536304801658353008471399175701828284022985365272222897375669277799587557295314226669910520813590303652743608867004271445930737348280292092287894217957467289445047006261863079281289930480203482988520219168002979462353114807774693915734823332723929007094895891717797831823932992254778525313571456885220371117147375951478091788872387751582458407698540147130354686238982244758875865082210321311140855416795185293374277849461210343534002342072842782890091731110838652019870120624820886065730788233989860319339911448027510969444340159119801631310348423920056527189863031444179051292596649399378608241972794449097322008733322685022317170579514691650631425684281336251699650414401053414674814061110307169782540576322221331247270110761414248573226318054016097708174359794650236220011237367423398477624930711595694955504288994153691819658131225999288624960934564465025976370891338911126066975494446309216769609610310270950693771467512619134431304764888108838706875928999485061121567256297996032875926367309714030186987584483658407142161282000564431495098748930830326726604430810264778919101049874334142256954062078114225694872617066220665589628442837506827444701740074013482291670050784922331575631124965017781666845707928300337407461457740114969103850500938569732975220453147728316421313519875072472123840712213455670056475500411641407418968441890902815294515142206041171769577529355642601632107531636154789651524023841164743384473391405272160484007555645615777137026390068780175270807652211003731639414999363096193830461813355122329809460592848628666773867657519621396796285334918321816411344806845021162337851666067387690512225034873716513835012532210734338760103173725225211032106712031857054883250095966642598806189234404160761333748899326942918769777996252662422036168170273633875309351702225997834343715972862637014262358069461675889832431784542242075415299061884057457333316200458069410837415134712968276973129193694021815294370705888300707474283351093050494905026544630743273854835894638397036524492475754801392774804692463504401063762782333829019117494473429561105699518881952269285135403811192842566058332509203789189254650985712478368585025351459321548559929327373119075172116196560059663938513228425233211285756242595291866525440197561831522302232195126992827149404474776968847029163491543559641580399552710860492704857489396756405659474078699322453076751422678518526059164708504959810152743198764082170267980384330395619071154248804185523055033101810799771316946816687011223048032518893944172704047369225510431885791022983465833668807857757261173236571882885036810857543108385553345974786518012459533859997475182973908500599322182004729466712921150938003338914864836215805397546850192240078961402831226196037594291344501281620
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c52 : packedCheck codebook 256 z52 factors [(x48,y48,33023),(x50,y50,33023),(x51,y51,26161)] x52 y52 11743 = true := by decide +kernel
private theorem k52 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x52 y52 11743 → False := by
  apply packed_sound C codebook 256 z52 factors [(x48,y48,33023),(x50,y50,33023),(x51,y51,26161)] ?_ x52 y52 11743 c52
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k48 C
  · exact k50 C
  · exact k51 C
private def x53 : List ℕ := [367,127,103,43,37,23,19,13,11,7,5]
private def y53 : List ℕ := [6143,5503,4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z53 : ℕ := 1748792756072153480062131772505606248347153023943654903765949799452629952331385740133873353314131703306975890728382893942984959730275098850618719549573404271668604774546010111525687544159858503349806904186546208469699097338350889042244688192125659808474864633355881773702472944067451482231373370675265165877374015936677252194930415555768805376926483476441000043801705634972952535905968990099689325897187148897195604803460423521674166635879944942713986945865837953815057376468015853080910568409648949697451597097432364976662907191191626027330173871226892751287276464962358227993515366335259401792606698351955048075266160863263685109144175385436178416325546857194424493855718323181098076630206662054833830518921442866605300884670192434664957338280731108492451963900954908842463517169871555072846280149561985861594320411957656485496750323661584351228907652546891607398179430932813895742370939067958542673055440425048383348496925022501936960292033029464687681206695890950602817709753639918819178438350456372850060672766031544657141335723627196452533272901949783661448690670908798825836654966648715210615315669839039315026887206343306604359357209550013628461063299280665106210034644535732971035820690476471457086306785570570107221262010398512437319104745527049856379499583445645076537552332545251140518047738690761205173237157960765301587500588408998098262087647348793575094473206420676059854964691681008773789832240008949421154722491533288806689451752268616872499185771809014217570318430008967847954377603233897058868304366951350806422044304611328652637064559328421567457988364755021443631296013563472642623549316864216518397544677620733786380799739936670613650995361994840171363626853527028392634734024705487025070541493129839771007839891360701726128036239569263810409303681458904043273554246920552158499686279016193339635466489223458590837640521523716439259523613226151910114335407306207060762454003208929587160982703776527800391887155945721240344816984432324926134886488599175748918429774550246829511251975363997198700871302773846771207633448971823080690803968310132096932449058948429800441865003911279606102867180571192622828257018269189692299089204108346538981090960901877840029448229422413533010305364693763106775650325747911186279959072092054719335184239120260508560020817851818528757158099749600867869124423493405423737955869034171363115607135309308913803974617225959547564698685103687507005226272144057401511606403768985466641199161660702999280869227877925853203852670740886051154972586495391949344798573315187372134863790909783891052803056891469233185421521095535964319043300079804493002545595127166338062172364386567339002684879798019454850317016537187795680931546719274692126231868091137372918296574732392171743186461997641081057142112220519262758913961085473719873629159894991545629394790086510750806968513036259085591268609113591180884108594138588539833264391702135119353351094425675833442610128009307776951145443827608818751709394154198902526962321865245130014227035328223675503161936150868244809819910040540367094198297275251611512267447764045054461357718331855696376738714040671006335698708956131089249969989207224670544385826834444834742909797629221788708062632976416352318204261498609882830265797341291872948289177288649568016304542025556204924281959591185230893922618951678432887046511438471702133168640924244652173645279755639558208765309676368754421437224147779269640988127884131902908330129932318800230386470994872993735870135911640372958404901536701557756786949763750341112369535362712836432317424872703924658848966080590620291317678486071398900284200644128042131441313396702938148519774662458027669235984585717558768144700824933236272219354739342150251909596592794300695258334792904136560228547515289274016752820640837280385011357630344213315091413703599915281228442322372966941784321622286013579947040415108744932479836927565172732899349072609668256612086800191454374538360219292263376465617449435575764
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c53 : packedCheck codebook 256 z53 factors [(x36,y36,56821),(x39,y39,15241),(x40,y40,13183),(x45,y45,11743),(x46,y46,11743),(x52,y52,11743)] x53 y53 7103 = true := by decide +kernel
private theorem k53 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x53 y53 7103 → False := by
  apply packed_sound C codebook 256 z53 factors [(x36,y36,56821),(x39,y39,15241),(x40,y40,13183),(x45,y45,11743),(x46,y46,11743),(x52,y52,11743)] ?_ x53 y53 7103 c53
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k36 C
  · exact k39 C
  · exact k40 C
  · exact k45 C
  · exact k46 C
  · exact k52 C
private def x54 : List ℕ := [367,127,103,43,37,23,19,13,11,7,5]
private def y54 : List ℕ := [4943,4127,3181,2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z54 : ℕ := 839926664648758130402139238523727928382388802781597628249783668774310942218909498264801217520264788197160574399313556210650207334494729884907709654066282428232245726723710745312580733323016511091990523289109501649597412203232971487526320079207250005781609255764049229640829641360043396370896193930963320054185604218635739053148876204672308121645133380162387815206909314796861789265647267649697049935833474552859106942678629932660360815066447261290615425874994442524414118388557850956171633466915604146120304240550537219113919996342766969992659421933462850848879146449222491447635313812106967364098612857803360778303574234315482716967998682879537144854810723254226541117868379516430023176534073527819800175556167802511560451523029980059761392399053826655608287660304597335681196532583473477620324703366981809584137878446882036036558569722642430997856948361264391426124807593269691658529215471924438392504659675211750806402150569522849979708624546778100628242237394489632765248341673397704165212569161177500155378312740197856789110008101419956679820626663481047207987838327515726830503070370246465161223897385533547949344059969178176327554166145565878163702286657128163788632374947837272321751143037511707195436635901322917360743241036014268667040745677494326578042490024533524169103388184980038408709797442224921802564340602467793804798505074967027710954311586497733881029474678652792118657007050488038492399103524652812480518241005580129701564648745777463087582943117775594918296646808937125412497783214890817958715741788363681667474669555588086018411438095873684514332907916547960789068047489349767379155375811199538578652207911922697254924417359464354245895595493936905465306250525959230025024458306926464783774505542396878566948286671825078369924320876398369110820354726017795697051558779862232587425721140061562959035008925857285857983210556309528709798179830307430245145587793037414851039801967621062685901869270961279227685157154484111049415055299810431911243197098710054752620257705112300154370341154784933232835102544318801157026756584876716544008456239343806116920971771332111307237467235854665973802399828867656606934516329138652181346799945730487883066595826760634210605780
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c54 : packedCheck codebook 256 z54 factors [(x31,y31,8191),(x34,y34,131071),(x35,y35,9397),(x53,y53,7103)] x54 y54 5503 = true := by decide +kernel
private theorem k54 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x54 y54 5503 → False := by
  apply packed_sound C codebook 256 z54 factors [(x31,y31,8191),(x34,y34,131071),(x35,y35,9397),(x53,y53,7103)] ?_ x54 y54 5503 c54
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k31 C
  · exact k34 C
  · exact k35 C
  · exact k53 C
private def x55 : List ℕ := [367,127,103,43,37,23,19,13,11,7,5]
private def y55 : List ℕ := [2063,1523,1031,887,823,761,733,617,443,383,257,191,137,73,47,17,3,31,61]
private def z55 : ℕ := 113265011593721968281489537072667561716884777466365556749458406941195478765803382553226391534392082538661061097651004978556742366406069373338426387341208894498529998766945323657310063829891882807378616070187306655724709487635341273069080350149259996651184108189654982522425002723754579682776266806092772712759782227864392019806900493319976144526801386916694065853253563740079982844403464369879268258017958816148160299859483043058856014609017614984285416451662582156493232167300385394760437278610271849382584189372719166561224544891642410979447949720251010744556390799557332828665315559324444339211858003214581921734215632852163999110217132126595508923754202481225809201994044836875674600572784386133028076792868404262571541660080470157653764092753448466662323443465535640767144284267608324257918550012837546958623421699661849913709377586308003853436191559985041919009547791596104586327944704799227778618771485797374421585947729861064610299481182833523784376524671838282041358471556090972456348860085650193186963574396293844313261176958147365605471120070754196161365821072885737218971619727728947195978064858696230560905605199353619648007005005429365214237437059911509585130870328973224286497540412857003515789652745852500836046004556547542924328270533154679151160770644463083106921939617817281154136276140925624345274468834251765171224323389261982081613117098322081980980439967493460268860211112251952697234524046125201065424757487425138428443879512115433016003253260391046731845273431575082041821495988540617509417252594571898626520895894081020624842272177030059295866203457302212925599077290668332469998162500770620460859484131588082467195703404671089985186901560005779056181220260381105821976463248389715911150905470725349841310269196637930964478344465688082212835291844070953672531666396348634176818239125844727105106784717424513055499822892006515975412666805428358233386979376431190778409102641123000518806840110124450864091218239308914788018489951511847761494974127698073336471260543359249910813052947148762368627887336820771944157308054915609538501792514484682992507449964129537174429486565325033754493676551075391987727071956256264380157884994540283024282973265050625011181508656782590009184616696171531402318629552863834465012096714375715004947397484673279920701791039366390338072166917680793842729988030216177076138914626493605089395888199092190095484056360126353104587102536573858235370255523511398383398676021068192412374183200189485549028461608687314651747172004791098894899316363545401113075816142324696262905448177081763097642052033609556747562448276117488612364320328605526730904586823290323106409307434951419376664149481950031444623933008969602835897359178925626194939130288139436382026497301716
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c55 : packedCheck codebook 256 z55 factors [(x54,y54,5503)] x55 y55 3181 = true := by decide +kernel
private theorem k55 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x55 y55 3181 → False := by
  apply packed_sound C codebook 256 z55 factors [(x54,y54,5503)] ?_ x55 y55 3181 c55
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k54 C
private def x56 : List ℕ := [9397,8191,5503,383,127,103,43,37,23,19,13,11,7,5]
private def y56 : List ℕ := [18793,16381,13183,7621,3181,1531,1471,823,367,257,191,137,73,47,17,3,31,61]
private def z56 : ℕ := 467759197100758490192076245387196647910797642642277360259863010001986862819375481360188207904022304675953509194066011712857603140718737112593514038289545999626087577802388614384208691619261213545030294114012135354982344654742677467760214333074398293214663256158273886817543554776231975243889621428971616018728782821430925314290423248416303285289267391211280749190458803130454259074843207053605486165190126783801267406499857185618299418952138106274895770876096158701591165117572682517937597169620006140067311259058857336679695145206476125666163266967305457490973898440948749340282893116586651827634511578629500286203546240023925275807539920304056794151887656176315031117663102981378835355350052072687496405086272151787694611609902075442913735045246454199973777274980029952271286821008937865664031825597835531741529389445406124615326857133483621112835132096708339054091577334695096517650635456217798024825779244381562770942540481033038691041073288454608362553365958878597491962111769870508973611727451073888670832010883223275432637987531942545668558683058399071049772173646055961419442698842699177997922922986312421905960577373214423214014963958851451979578312985678318745619142925154942477588711561173819669292648068268455412933559557210406245022749105906152931830211037858195555039214531382169123551422799255017859408929163948180640127198151054295075353301716647952058873191723940006981675222446881938088196565364336574414075421741375595698735185001191954122574475273769038950340488721152710366061250711259352001547816552032541064049209679177379113579701924140674380859079979270601583361996519799968018913551293612203337578484339363648178967690156888023649003925149557213398409823823795050457918803931777678362796433367420837578943022737678220812091368907733361640561610948767194644445496276092804381414338303334305630652305769037366012460631512659092885108715519861894808487236732480647250084393451269487637385956221414020346685270997172197338815113994279797310918986422084487395424958995129956146050072996804914693418211795969426049790729181482353611747529085051715414391599979713770318098118492926294816995322305319756856140836006177642821554269618716959047609645738879038133250913240841885887319539519296881591373852483701181982987802740583744380201685517833769424870036800547894814898513197135281527140143388404701071360067986487175856385495310069606034350756753540356692866847153775118192916206037894494582449069237118370871383717336381417135580947541716138297753390699026860653506671498021520958136404404960665841677152020199629384540167103174666629322281637380756620601304272039168375444465511497358197155110617492703179681264634412026155100490955540539200713535190548982225652494740783897873544573403913063324861318504708947646221289487035606698828655362782804203775755138880695922412484707686827690376852173788995495390159943919201115651659360109519452412374271207037044152245511927431163403917358772563912134729817848307426223177485320350786963120969635956307426815098942906386603534065158669669209747646467214708833557689621702486173836484521916134808044161269407768530387147706698906063866277395178123016668442122589952511091399772964858454114541549658135081314747770384026060230876722000241756996974131173527231025406786503853095011712335586226407771343770386864821500226136507529690589618485185496906098676103640138114078293950395916299931491636451482791600458492490320022560830125526520684856552731901951059497892278623449587606108530428921433358811768540245141322299781562393105977901603340051683460836546507550514104090341117860087018316665289687044627733349185905966770789569288283505833168681115043546590165502873731944247815840330207417733695908670914895719122147411064584436220958543167565169547184949252741436248048774018553952170541184145299151888466040417772178243838812425973579832166754436255057948953546858905347235318853132070131213393485999212881536062437323519096492509629016412028372
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c56 : packedCheck codebook 256 z56 factors [] x56 y56 94207 = true := by decide +kernel
private theorem k56 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x56 y56 94207 → False := by
  apply packed_sound C codebook 256 z56 factors [] ?_ x56 y56 94207 c56
  intro X Y N hh
  simp at hh
private def x57 : List ℕ := [524287,524221,262111,131071,75181,37591,13183,8191,5503,383,127,103,43,37,23,19,13,11,7,5]
private def y57 : List ℕ := [1568767,1048573,281887,98047,94207,16381,9397,7621,3181,1531,1471,823,367,257,191,137,73,47,17,3,31,61]
private def z57 : ℕ := 530121385532351896443338385751081792105788725237626726394953302196903216131096436934049376125355183989305252498685537888672794526872813863941042148611703523559117323004137956127345032793340694707530768372906635005116676919707616627311608528478955933291991559345878477203354938405934136719961032123246586163602772047869101200986227836526955749146992782272356380357211031105059150565985316247736662383005799432105717871139762512736575171201672649703979823753477796137801704228737954123072128834439791154603833977965446648926545708139404333330677880152261531162418214463789183637501473631914418027221439445003792991127301317152175193279389851960905595949925065544200086594263985182086629272731755011044057925363936590327039687088151169462154296880771116116588939555683941950439803526687552519677720051920592067342645772673460650297514034845715098456891671944077262620570494403797498828828020079113020573959865926934250841936092325096469343263425817118248523764383167532060410574432746581749879820220238325828463555772916346215738648794616100360950302196366327477887217341107551146846832573789564870470587792041697808741836766101106081569384423135358813516036134086180660325465577552040701785704520752662340648678013869601568724272900755677559388251685679688123057485809360751811869855919533728408376026826225077194025515204742237609957028679895679000493229699626532625679781449496042284388456361310522474829567981948408161673065370722136229635654127873191241991042386864156507542478326638392454818703973986106173630050588815392694066908991158953736841042950150449140891346530124235447971410774455117954861948040956118821186788802330533839962080264748948180134781069288692234184714346003446459684620854269458798192958057665211091955071500995944891565298368697816273744213369372563647649079623450173553063889716997625163044330920931570308276360425925030679174415906420607100093793301126416198275552917000449028832222577757658207993700850748467551528395914617659874255675470875888624874408934258907706183707543119040093504451363356528766857849752296105522690512491123495797081659006789517242636559796840086509665397649791676659331284695630467079500982264608975672787588595196423411074567930987718912786534014221893499577979153132085039326953681314696236237236355426721939469907340517653041211196982826521114140671145410485616441234049204373164516497059491893855039408513215351787822429605540877207935120810678046016942748235664314226458222267418880585443401769438820265192784886607952531505124643833197501654750628915894444451889972774364736239808837312582799936358708031514631426438339960025951588694222529158623552055336037621604036069484281490437073396467415993511329215851757564359763942227088430858000318968757912047291280226960442990632772598744116412648635438033901645554619680458177782312892787419763919506488035878558540730068638722491117704686529276166830084364820
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c57 : packedCheck codebook 256 z57 factors [] x57 y57 2025103 = true := by decide +kernel
private theorem k57 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x57 y57 2025103 → False := by
  apply packed_sound C codebook 256 z57 factors [] ?_ x57 y57 2025103 c57
  intro X Y N hh
  simp at hh
private def x58 : List ℕ := [524287,407221,131071,52321,26161,16381,8191,5503,383,127,103,43,37,23,19,13,11,7,5]
private def y58 : List ℕ := [281887,98047,94207,13183,9397,7621,3181,1531,1471,823,367,257,191,137,73,47,17,3,31,61]
private def z58 : ℕ := 18821245584243753042787651994632670174166843236973333895897537609328317351160964668881394047199556883808076599234589570736382825072319291651874155956794974953262816250590161441277618463102793098804504866700723213725783650903352359667963865651418903042402609927929542099375483336220847123133001130578047097650874416234688883319206558538044515050708083449666219299658962067049844415349156684082093061155861558103599800920524874006335591915668888447910608758734611975681593978634125994855079790385972432277638306684437386374685688859374372270110187975015951315950645399692487571441778314049893462663783194612646410769053396677631195735602216240055209757148923906196475614992485235216969461351766587732284285779848626345610280270124841871142922753971810478747358179904461112746296703616268849748305183868883770985144303322462293112564840556919354398825853565748143243882496215696918065316551693707612749111630456565318129697758186750857045500542573710090953029365330376040979965876424482093457566822755905999154695298543332137264993659180002314879033157613741624593299983210335462723409030859691029873345767930546666992685748681799348384369863195937292543419144158033668237137035105204799070470802746879720304330667661536706946649811911192037883315724491899406833471746038301010406041841742519515990588732630310616984285118087983596792747731565927757527134609286765411530790587451433343736831258665998329056572160168657425289968839755887835515930124182254393881190875239673808991587863922988201967547404496715508490195110131759623752435001935339675236255027995853655668703897101516691987028647987724935522432518426202355823883294809077456186902958140105235717609452504523313096516555574868274896119849164511344797818912650914799339083703288407648211044358110779927465609021950869170925660498014846749008869591703430272675266842553037554199654601134453455393307828229466433717996882048203975985726768658214150980060899223616496570688702936208415993363696519192164579308421533874784385577568006807265376259833894067203599388008029892600502950189756549108424144217869800485304272952415073395854487531453934935316770707420351296573442398457443691973670222966895100060743466878398593387834430453997786540690534787360034916195807247123379999152106291075005512305743144746443440580965403991312028069169048846697491923865579746907249746262620307438715463474439393811468377768847396516579684170423998303125772164075571199280950538380117475731476392410388383725513593093307392084
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c58 : packedCheck codebook 256 z58 factors [] x58 y58 1048573 = true := by decide +kernel
private theorem k58 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x58 y58 1048573 → False := by
  apply packed_sound C codebook 256 z58 factors [] ?_ x58 y58 1048573 c58
  intro X Y N hh
  simp at hh
private def x59 : List ℕ := [52321,26161,16381,8191,5503,383,127,103,43,37,23,19,13,11,7,5]
private def y59 : List ℕ := [13183,9397,7621,3181,1531,1471,823,367,257,191,137,73,47,17,3,31,61]
private def z59 : ℕ := 21975609381952582739696837930520412641901807584993721393038483463482887242699797089564990299148444146480254769843573131053923928584610073537950049075470129212221615488759831871809885523224073739796022788416527789079553798517479223279659603060406818196058089709762632866253340459116704060758406504681753669652910130176267288450965498758459231695855995106398806893925183355840199195768655770895720108716915069526051769190194305533087416755723950675731172976570260180976072534441199930445354502355022135280627530571339025859224214138168800166565181960430770924906973666170828171401477185566776308645496352284939645605194170574484800869432104205664325672871451230586867134757397219391691086968557423163232412489458473574178278595478077906464337150921257698316923353644229292253511545979435132153085646234249435373276976009549598737700680162506860058466819695400749906730658512465319942340310487135019718078111841102145021526339601963372762389943346957528584653985193022673893922044128702186743844026716895327616066457060246340824303097625339413608851900634960191940182217679297708924972886615374033052770688915633542518145870526705372800087826834850111093467200701605931196111142916460578896495354217982777939011722680584810822753901797425956770350062998861854762614031466905678993671312913988676510383398225153332478779334972753886661174991058235843047657356554139660822957267090179150545076461300368729385239041808065302610629588357094765499298203049545116228172523429609962670424256568644998961817022836289406329938551221332619402311739678351939104991073010885574432601150207055508251183259410679728975379254957564209978293546662903818617334014988668231630756934038346856053020468375052235322342360080959177758782526739576437138441054313338765699241394273277063433481442167675176260714424181683379818987004853175792854832922288322543287704414867005723843157494932847305228639110874464147569127578248642379559810232034341390635663039771079018455557295333490633703186399802838909416273304559138792397837173359403027344235312625243208577864586285734043631560555326902581948216364074252484215638337449255166939102107617040601877539381880977407504590206607480458865205041758251360084826275512862649055404599129858993125820868113521559054002332341314192264915485993727278399480896619434650976168442916106420617659130075881858447430076282832017660273328154912679854697394720737203502415964118572679196346255208542507327551027617034316236825266751425304971970349655218184416901777890686116585504265636080931559117971097173969755108821412291417386089457634622775402785517328094257955444363665857353585966518006908883472107218620546082505963779291982419971236177079577928433543945017418749790282274315605787323563673573166785341503355067280010356033234542296532
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c59 : packedCheck codebook 256 z59 factors [(x58,y58,1048573)] x59 y59 94207 = true := by decide +kernel
private theorem k59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x59 y59 94207 → False := by
  apply packed_sound C codebook 256 z59 factors [(x58,y58,1048573)] ?_ x59 y59 94207 c59
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k58 C
private def x60 : List ℕ := [8191,5503,383,127,103,43,37,23,19,13,11,7,5]
private def y60 : List ℕ := [9397,7621,3181,1531,1471,823,367,257,191,137,73,47,17,3,31,61]
private def z60 : ℕ := 150456064643875904892349926582854478133223590016666664475567792611479067249388984671296855861518037980429583440824252273643080205989379017096657695852287298523259634682952213312678412905399671542400683924890806335057597809159562850151616276812386302209125372184248900423779850241263552518617944938586348554768641065709767205654572833714691536840490131928351434542187637180160703819567045209081723052739281869103804781261381345691772961048245450846117845356937707284967762119884931762286594810673248132549862007369523507765015702185038692582436107951280308056506923574288667919956929046928892701757086397114505476802093729628320173935004945769104319769901717692888188767272352184899426402398942782976168263551898096277140886193513783395168549980153652500467376357503335331631630993905210494262936085224095496052416851303776143565575386045191509674466815288157306825648914167147865168698330860214627267569683121388355345138227595739862148618911742153217414963984613889525534887824328357908692689200492006736340549942889895364328720858726003034781588668639130902086393684970292091566826695817580980593532339576501876718190881564584248652439686147400018479728973448594468624149385601642365836415077503665563898273180307643074616737929442732736833222014995556689157222612832319333627081488108862633316178586186444833817852923320746166716074226560751726423682624424034846446468539269110073942395742754224839341483961185237213850785160013928278977408676635472194345361846833469810292491727823256970992877494560383740449831288692239573189519577319563050212052032357593448440827275162913330430744449369050185768904501323251206888702265828510382002114664076660322300938608838428386974678915949861246126338494555127998906582442706919604738613540831966030916846089628430429967140075480051422332878228039854861323513968393267366809406641196940596723657673625483521985646358619593576206783108323164257069661141133120584923470304310792260157392912604663776962345528268915131853742138478004179136457479986248008433198477096050611628469479853272933104616968340537447336528986982344973743758282243269360484123337895375586908248437366070431377013652652954097025080055344127536405806480069717543465645237744370279015608235159141568005299976452582992549267795516711626187402631931413886583147381012362019744414082978787576060894885638550761892413402132753945397986069523214982678157187256591870913995245884645656343250102869736469639158737429524535682718965718064416515511203644778492704469362234315695389791445411060956539126187136473537720632583105154801050301679294947011939902321596012980588419352643111728244228987325279543040757122291322824457101493690770516321868470354490788811391767670144061223347968663064236001801999264599616874595777740476193617572975351121844494074288865939856717542508312541809621258580253576873535928805241987299622261015062531319871641527439923814717660052304690967086838798775146032692649397823092927609627100433069633805989926846128606396222774581212323939463419647261625979600855241236598101659095334943704252857173819703051618287028854474514362051290900997158109773979841438124333280153884541279271573344756716817839489532802411666329003596315444482768006175234112991390941755138560420678349960913160595135472775603135703010095186078690170656599034835149194536475957244999083056451839939911377405060657876929896455854957065137867447556929684258976663369040121088849453806910542579063846946231587442321713736647091295963853951800252356054136372750540510685585372296519618308530316708992432234333535043137694699143879284291629793138888302753723373182857512740417292058926400839237985621783038822496211239622246412064909790348008969783855048912508153033339673360501529869676032576090961523168163759576276357316450653189047075383331475804135954184214795300854097886822493006986159623633698367631944096335827130601841314921224993150474657380821072705738604379993175143817748053421516120028997339149761295715799416671522692700753729902145947124277654140510844893154527886111586726676451939533209282541052385608455094142008584278955698399105022928595713927541309312772058428040655442597446899998518264892906492417119620158807198969724558448566410118468343457906495813340162889544046896031566203697817071492597419122923695457259816381383798207894080794975437984432463331519918516109580242575479375661633839331792250690409978324113820187708677044171537366753539369845912727355080709064889810381439859354076554332150567698599102214335359732293429375490292555911076753393572605070862795118853712857696653082620002633219979335951927471125560765259231830116242678162423252264011287561813622656278531685957765087170026545833448277182472536562858929763975443512338892075388606917685374680676099145613716756854006859135250551039774908159045890354607934087329184745214691210740581304018043751625662941486307290370221099922924957304037846944337979303524641143113108561956596527572966141394628209800105554756618623640358298500044354611162963033518183133258512169501165729120251883607472249261030356115658007231525362476845943923387761256410403474396390498097415205569685253183150437362291620227983295892313552252347300751134598500770427302044987024225765100134279106680730855634879232077428448391682252106353077682863655367059227375198264809833578701256050440623410011582201876052
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c60 : packedCheck codebook 256 z60 factors [(x57,y57,2025103),(x59,y59,94207)] x60 y60 13183 = true := by decide +kernel
private theorem k60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x60 y60 13183 → False := by
  apply packed_sound C codebook 256 z60 factors [(x57,y57,2025103),(x59,y59,94207)] ?_ x60 y60 13183 c60
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k57 C
  · exact k59 C
private def x61 : List ℕ := [13183,9397,8191,383,127,103,43,37,23,19,13,11,7,5]
private def y61 : List ℕ := [7621,5503,3181,1531,1471,823,367,257,191,137,73,47,17,3,31,61]
private def z61 : ℕ := 1744305302633691062712972017233180692502224704788256065256352107121115715986485515853599952622474980644547282451455100295985177999057693454845067356706146080721753214734413872488931924689990109452763424857948477783838726626111099666402868090799075051055564761598357278920309462116430443285134465170839508608012366783033723607184586049023636332395605792938152353315634570494468972722833416331140700820224755948521713117563812780570717811946532622737812286689732268521995109911970079613229394477505023903998584816593840564378406650002542940952713950396138236659329584139174773850901824449564864797131579850825748519864587341427819385849938600375842927203483591358443782231969111892184783371379081304573937228566366192854622121132086007460972443662804922036878018774297998477817856954073827399270911665201309023362259088716838854183073849767761951315138015462627707665235606860555829501460136267017878643697425101325930773214315780001872795229724168041264441429432464426815847098530984718083692781569572503766329400324460198916737626080677303192981104925323097210396590060349379992242202871347121854066276406254284909774451075096725382967844881132502344598703886823644621261669350106759533508505627992873187883640363949948689849494034748600028388408590766519063073922026859532006928691039701148670888058243343483803590512722617668521259796653181328833521163422020022474407092468146045107258866583512033757462624848812623864225305541647365201881598321395925838254911286107935551522083413074973985700357972280189912565598986840144831928626264935555716669697006452449800736184074105109825747532581650311058879705576317741723498836582082569922706478116543228386288800121951474529550807140587336350759065495882556616527892113903303240160100858809226977121880311275261302451052601866268219435390393672473816128568754707674695898262079594846558219880017520695634365383967727647512932768454052020743020569829673232381037107861394213509150563658856817186023345960806804418093423671388054727440798661165235220277916224656398358528745477775318067478771048895833947168528365598662068771356121300168828429048689636157148443368499905610648515701042934722909709061845124216101381452933578010786618977305355772763900754795987297213954821319195402321320779577376708372830371774064747789082831451753401692505981744820548714455210574821470890963677436251890304320918787679135945691188957377140416123973518566611615551888347234063087083304227869727555035357275210909914140076918632767725049896416491272590398299415372829952953723263249490145290485710944553960384150661637357233878464719500921857213650243834721308294816383438242381628414848168688129603235675540544034995328424902419371639186436103990965718877076854859043902967806780628676048828039954300275832722092061972
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c61 : packedCheck codebook 256 z61 factors [] x61 y61 15823 = true := by decide +kernel
private theorem k61 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x61 y61 15823 → False := by
  apply packed_sound C codebook 256 z61 factors [] ?_ x61 y61 15823 c61
  intro X Y N hh
  simp at hh
private def x62 : List ℕ := [383,127,103,43,37,23,19,13,11,7,5]
private def y62 : List ℕ := [3181,1531,1471,823,367,257,191,137,73,47,17,3,31,61]
private def z62 : ℕ := 20469226283198550919133671927160035889896777363400317303549251916792277537829247228202283974621985887332875514660576924417416195135684755325978563644393966830952641601065262065796472733995109014448856246255524740763087679917100506738649302687550652863938367749070370178365345768688730060569418170363182247329710460965766136871190435274250931486836720491077085595296877918183342275355514213549673336971151292843452582798650625863492463620314484100106546096171060279689189930264191461891069665496901964123608349901513111945636380166863508197484000896495602503880343826181319776055718006557663233487037414016453009079461710161649255745173797044849766811801742722466192722514071292745898753773293364748305243398381486215072273848085171868329928137972058680274769573714766073441350333017649506054279413409643414976745892801591753560321428049513066427445375284211996006239892007912320714920053571519506606698734458627531473540527780158918651089994699297159612567512898132771400813385954834833503014713748468158808545385187456937782004818865193467491748469752607381110806383674050222412428893482998329531898913312366140070911381806913790060699646988108890757714195836839861308557131313724631070894126408348390414832768413051564848767841483624063073125829174243259692929766373751617571271658625221537263392074583628931815843447047735515670070679212504262008213709063064428147576886236715491219038810287216081207176326440688363647918693962491193026165578317672048992634438211084965500506036116635190979122820954710549516412882139911866168425438667225665579212990615494505562911162095949441308758498111310817444060676341101845588773082637215360856786017765500370699909448955693351957114531832268239964903552037227900599867724554772233778411726616286529688020240414762062337891975145772824010830177383570001922610351654257826305723744114576748114225979718766574755530692315836587718540118772366386618835874343687476880210535276297923248297010141519516645828321106284928832868874579278896817757531443409751783874906721605310109706208290965621581883223445636861938850710119872541135015985331717381292151309267747299634468858615652676243144697223690685657008718231736240421619125493223521409150347515702053991459261647266819786866200019960136187283502863865954081931650414371890454425731738374972804061930936366771039289903346781069089092720492478900140572769815525148590731957221086611340783912586709802135703624892583030773307649552907527907686318557479209004216459795814274101050400229900005122822520814365329330715251299325238122246945416887479470800492678978480238229173502710508197994209765785969834887422660455634546106393618522906653161336600021503123345024134770880128055351819032907334837806844353232590692367836636572063382334049206371597182923190896780292820653906841547405370650276555586541716625201460405634214560991193404038819680887321041830852503329729541603256978810604061756254272724398614757835011035749122864540828392672701404403789379581093281520536642970564824596545417569218802965998054237404647825797588219000095457071960884534242031895540128998512782522993465288378897336938188199710546722985721789231134856312574288320296951260404610237579834235343861969582292004458799180249758185835417070701321475059346126561019072202442609945001594562401065123932538181361990364400758374937523634930153659350842302294289655707566341591568786594327762923697097303846970335224769808305862297441658039900866739514586792902175506228899603546847939855343988149334308133799420708302596026344236343292409438122732707847573201612577045193719630896637953496612616612245095380689837262895261866781827620905231054837194660488100468461720188567069192424003705210637218219721940
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c62 : packedCheck codebook 256 z62 factors [(x56,y56,94207),(x60,y60,13183),(x61,y61,15823)] x62 y62 5503 = true := by decide +kernel
private theorem k62 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x62 y62 5503 → False := by
  apply packed_sound C codebook 256 z62 factors [(x56,y56,94207),(x60,y60,13183),(x61,y61,15823)] ?_ x62 y62 5503 c62
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k56 C
  · exact k60 C
  · exact k61 C
private def x63 : List ℕ := [524287,262111,131071,8191,4933,2467,1471,617,127,103,43,37,23,19,13,11,7,5]
private def y63 : List ℕ := [1048573,699007,524221,404113,37591,16381,9397,5503,3181,443,383,367,257,191,137,73,47,17,3,31,61]
private def z63 : ℕ := 45062578180932604665566800069831637744059688408002412730654402935803711923908577951826696109241122534826387493039286383226340262177573838112757585633612550361973568286530127981323799718904376858497624862138856836447942358126232667949952452155027747491420010784396066001600847629685287840362449311796187850391004761187260193546187025698541629048496884253061689560235559462988600894916439314836015420061565838926934334612360417291301322273074162538402955006829284912810400202485523237319661424500812200644139464985234477734027139412608551877534594008023253586874219067378283214201520573020104138443379169474109790693225213928710888942485978114355796552474925552340320766834450242512204831683924859744172640361287870674424625068851919366620880068081445018922432955868537068165636261040777814620348327003170964785548010630865683079515546421325744579422700911237733259681083727927500785759271874884621413502605763087249658426975998853386048674948847154910731676064881082716825175071361673090024013540927167241211556710679989203893978297323100963896159228645723550479452764373705671034098784018809090072315164166944076715039737430681556216941133670393472265990596371950309848942711024500576563321524865691778107599160448467373545711862382236775685492893937926741016039038310445696999930432183435379728139575110004822995920316807452187734567513380112997421982387942607758161580431121126882714703128246024967159601638356024174978934721388233284126476124655720551445786127323747759646325821135101617585180169844606880302126938490323904389962588915968959199386909886022393238897946892029373395136256205689925021887251130017390164346180004241641579490884036539029044540725334726531563959077885302339912650508078758475932678140815918951068701176045033700714360482649183823717109413198831274914884126513181159270257586067208823556679909751758787363006100865080785577885502267282542156011273600340219076288786444925236293283437891084481384542774328660436074875885207470431714306626866212531553292916820293975055091696710749871284584074632887115688338955264674542378582259408355176966311879646713436519349610623640653568419002079942004468663231623520339241729582778090692309374473913516000530903491033837676290973847382995797699732066969819175087939813529159925969725332062255391276425249236257276450226813655478593161730171697930969603696008805941309651484853006014459738333079763916527813204051552287197088859593222891893630790400417189831852656733872270023615591999212400846662084925071595768933681843535883949305509578532337474842289946853680394992259456783901076643542172487742836647121779651797122386696579688637366675600116785618560425842406484131604099436540142349042128741656359170192658717774225654563148349070574757804761073826348557724836296995408285513712837646690736230327948354788848258945418182812608580767907511065485956939937971341477653282649231025833828245557557060660059226952048862499594908
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c63 : packedCheck codebook 256 z63 factors [] x63 y63 1460167 = true := by decide +kernel
private theorem k63 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x63 y63 1460167 → False := by
  apply packed_sound C codebook 256 z63 factors [] ?_ x63 y63 1460167 c63
  intro X Y N hh
  simp at hh
private def x64 : List ℕ := [8191,4933,2467,1471,617,127,103,43,37,23,19,13,11,7,5]
private def y64 : List ℕ := [37591,16381,9397,5503,3181,443,383,367,257,191,137,73,47,17,3,31,61]
private def z64 : ℕ := 3114532630535415288676326777155188717925504623881168322415374654852187571281018331139829397332758848794915573880065006009881506173373509915585794116230604102255850710299830811991929506580649553801929691696461347944690693043347620830824119262301144490818664704357415701650741310922303469924361215666277828339776943556141597967414279836787727222943673229354656344127206976337671652101038982171866289392716453801430138278001463431208631449947708075406063160557151309034859257765678754125594094490077316688193012469865098883719841297671999776586745249360889375995314279267891865581078867708199411590143224014980743194477031572258834029400968570974071773400049222036452329229310589938017607103613845075389820522964879307091240237721386541952574151990095831770419871804414989011791513596984683548879587245004669689891851042262250275656495873911552501733656935169528193184990037589341563463567759642480552566573470506100572731575417543704962058656747745523090119208979907499468352886010349026088156427348244075824282951302446930286635134191343585368110679958358037417283769872504963735802419332985957260024665638638727423843807804999430260530020337158834161722868352375465956289358577137075253666504718242713262021935686315999140557518361445356922938826644947228424475118882199805932327082554294336630456566351162369822029872924715616428147722974790787348700886519895029701681357442356537084983938698423823964899823391120307465600436627396688278664108606622202930590677374653733130635644749920922549508639757610495901672560478377524388818711347953328836759634315141318362462153164812761077498061200742695578719594600432842988431255821862294890974527857309272269522680671184965668121235719029726742850869793629179060172970655326669276966920250026823263936558803175034501219654243296431403060912012477518227029230610934932531025010541608452777647206279526365807666554496650114344933489224781589326076082697538486779997606173425877104989009332384234812757874471028713026405652337836812181191233481556850779137201767056642230050668554104311104481585629112220142227578612624060330298102470586985782611018817252388851993993450914440373050608602112694117919531713384067365987317575735783631575316201361178704223216476178809978029813616097121361476846143941287309397140356751667481083896963089462493750694096803854270375966446813029480743546781837767498722716817310390159333998753015413808720408932111604679686758227935439999103281117467088817442469485381924391197366077880937164441258356829788618909378790384493459577641940371596440924509362440884378440721763314609246223946944026653971396870243683949519124
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c64 : packedCheck codebook 256 z64 factors [(x63,y63,1460167)] x64 y64 131071 = true := by decide +kernel
private theorem k64 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x64 y64 131071 → False := by
  apply packed_sound C codebook 256 z64 factors [(x63,y63,1460167)] ?_ x64 y64 131071 c64
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k63 C
private def x65 : List ℕ := [617,127,103,43,37,23,19,13,11,7,5]
private def y65 : List ℕ := [443,383,367,257,191,137,73,47,17,3,31,61]
private def z65 : ℕ := 3191038604475639513407851415368399451717079668930222838506882104915434738064471148355840010960328821806644765754530971224997173413990303099404629782041713957319882114914983478420095601722664336193620259024597568417076447192115057643277310095626837927741669182284605170747322697831284787765119098544117663531402130390856069210618086753296750025430035733390174531672535751669206995441942217455712385577217426210060136188655152331630828493810248877925020826448880055036213542363379156798516888721809830194342826861080684185839810003741244593018279019802724173757611664890330005882135035532786685345933490912891993649720613824042833963578486174191500235354425442498371570655541056378721799084870462966615049305422193822771401143929781260992443798835908539961797961682820456963813834420855324926683129410796739030326073220244899318669323568284769415325549661350976556085773059489546453357787073605984031348939074013388094647949342134279464460859460340955849837072427914713887949509933950880614262700998156709038382535055999308241726232350456924774398824927033258450353845099197379913738600351135950133561191479926171757369339231571349680748358457501376495973973759433740036176868163763802028756066008437070573739808675583068318240527351831230032763270935807302418903031139335454514113880262149496554264092383612201489523978314991448531395588023443347555182487743590907128009415063128479819275048728786387910242763525358148471784770042244019751952209441354732480303295442188316093785151798791919103160051284872327880792131167229047941499719062081740449913433391691036438324936079607331102117043770122064041349633733263534515767174957520667262386713988658419745137673868173939564569175377718875713827628282415985362414958982415060320442472656739405521416065007387588493885527358422749361713850948401924863120402109622924211610008293026255861116583186044708062292192698485866362534543785214734272604400239143548286310935031886487667959480926371379623517652106716226338193289948626055262558086169873944808102969323606472855519303807287517610985281135167997572033426292105218740682427819729675977402094171278333921296834308157676765573690623994932072766182031511637134267074397248864861749369762901126528328397506340003168924873733294635142290270031342332175994539796944893315056729571244762355902369606758967436685325628244050945489919755501659513206591183179922296187583864914444178999084681138932829682414641910747183114110683860
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c65 : packedCheck codebook 256 z65 factors [(x64,y64,131071)] x65 y65 1471 = true := by decide +kernel
private theorem k65 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x65 y65 1471 → False := by
  apply packed_sound C codebook 256 z65 factors [(x64,y64,131071)] ?_ x65 y65 1471 c65
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k64 C
private def x66 : List ℕ := [823,127,103,43,37,23,19,13,11,7,5]
private def y66 : List ℕ := [887,761,617,443,383,367,257,191,137,73,47,17,3,31,61]
private def z66 : ℕ := 4750135155001798760039645064075446590104339759096427325904907962871654553980537606902864447486930051711862740394954529520478344452101804036870280333195997985891436276881276575241990512473551555267821116537493464646905405682417529496135920951635791640004295291537557290462336311559670382430628824119912340194702670912187680868794704013448465916875439356208140846388002138824977258319066527077788705087602464802510158356798549097799482200761088720577659482105105341901272173251937290860202019227569784414610906431427721362202731154245820445008181087430297139109301004656866686139653772098941410066404808324459368885910313408095499250997742654503963930228452972458040893088444533069899662971096085368987344379160305642512366897878781277916674480950221130684411458448212662507112371802877081431154345833841553079047473826835302956970230919690055171544778048310569271049594816154683921123537363920494120117749664281753502930429753252025374027766818158578386359668650143684378172956340817281542540293188845822328443956693005072823765992672692214511220612702323830006114552117196505373998560155347509511142816806641675866255554248707297612746244237484473511302347061343891740513597634432269575403598755988300679354288850308158433160740944958105710012499368142271485384481873276908776257164791465019242553025279569362502812092214224930301042872365326018016053732747645779747329037165960058804198276593308549518851424052345949868556322017889968101277610814201313015027698198066788166635176956424788285136234388855902086226882451327256511534736209249241008742106779389026567771521701858453770446102504293327406185654189711294321576974134298419982422758445785233527654261104762143888681932330529615242403205259683506660368127614941098230841467112849549529505915895824229193660758192681443601613373783142933498608906101552150778807962523907881064575487804131382869022780647618584502778223749583313350546098549347908444378322996548511930997403203641062679183047239934778427327316385346007720353440271433014572414951109830823897394263259774257708673778087020238086887359182714201246389898374132209741157596233928688460509276439640279498365439758217842822638388370776921502052616664161723281620301409315118659513359214953854540223501407369457607910093473014248714987769211066161548309421442588768202261427796181943412857235515098414842238072591467574627381876977796234842492215732199719544102596175479039661682583414827749639296655314451973079053835657629891775664963827387266360592130234365412533621129203282235916704892595097747428677000760290759887126753285406924153315616572840251687976987918363392320060693147478896020104446552503499449989360074043363366513255022967899594765152771952992876916632324700343771751048036152829066418433676593290587597729574444437082281007630730876442043398875190195154206836109281425622634525763216296334291268231719989148973077612117992613632680430462868561870363424167719003816279906535496232095602502816887109293785384242183566220626417138565639318862559246298791794286325435012301142891105461847677301632740715751275665449197915134807227147308294490992134241333306211274334374718120764259672926543940750977108094289892432543971332232398970509520712188323790594561471209082589222270016849397484922493466228564899554816361006736022675564276798821632038970144276014845761308962443961786127597131360320083270927227737695020498642303578566824554343065490153610910935193144023385905831081903190050881870882578369839522440835495799846775117098552027119801927969020379841375586917652372799653741479347889848203650037687754713698881974224054410168763267470362812627897251449607076632436655248372013767609638868262542959104389667633619534739247453547953341900826304085996463107032036546508718229286339460857377342652103110276825790550596344364968259924246985396220757425142602720317360049537863875141193187302590590237865148372596208497480261281407302185705010380307888455444206848157851457039678305714034480293970789066675665242437477823410701103283778182013851875677520274489932521444050303700041016958784910423899843108153067105166142488782973866278385465978351523090728868539521496122024505718441669826772
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c66 : packedCheck codebook 256 z66 factors [] x66 y66 1031 = true := by decide +kernel
private theorem k66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x66 y66 1031 → False := by
  apply packed_sound C codebook 256 z66 factors [] ?_ x66 y66 1031 c66
  intro X Y N hh
  simp at hh
private def x67 : List ℕ := [127,103,43,37,23,19,13,11,7,5]
private def y67 : List ℕ := [367,257,191,137,73,47,17,3,31,61]
private def z67 : ℕ := 289529254474846601023043712704134285642420806856729103664166550652946035711862207962271432394656395649155598049404470969811456722332047123168111596011047261107680030483261164129770962189397349933102609273228072318615258173483166259855173706153061602061985168475726038617266862423400792345028630953972697275221642714853553790097061312063684250038087830903899323910957918055554151329799312731787275901076302327676437965006755189581714779255813909269313256332542707126447440117182855649737855461629036710469999224956199371431641779522344712569665271640623110757952757879006275517726352913962336734838759484297180393939056212238866621191469555770512235759528817735531754353611866861261472803687453879177583768888598542265796977948241142467049945820255487292185856282684826080483601943109890579309025732498835288920236677755010795101031211094984956127342543375906727177717821253990173431123804004296267812052177137343343339655410649216093157405590300308780711704883269427480856890258874428109202345973751696366452566825502836375729638715170952695204619219548482019990345048095552568580028038531741788653690725811036623603184358542825825404861182709949860680370805060726304654559866504346253608631574644311856522953615249268502252051009294012429758170059855139743072993297938711456955343726076825447438018254366606161381978221116282809925061495430607333611451770118858367828930979584792461678787274557149792319702549166365282619297529987894282674634408010885055149564777993367353163134152232191927088567577813996962698897163810099383282549982824310328642779178859242703373878603013206929883220148618771831104894836543775285612180792083821607548591573757391489069437739814253163658545473994307896835079820052107185089170516047365491697091199587575116286861504178718561440054793364264115786792530936898852231749986267929889125481914983303409541461143917245506838286643328657022589235809403585721302847587840840145320466202784443483131757825088175934789409385002624195405427998254124047816577800439416592881356910933841107882602789600644939549963702558035445753434159679021210071237605520161125948865554923446707610543230033071749459147061502780796395715608549545707613162764279207113870096495901402490767954241438206395256901434231589312554577414338946045245343902368587187377180887224517143005738106681303780463863380704201012690921195764235571610098530891173578436038823464698483053472574432381028660441267467609040548729278819420671259891942265573467663166969886705441049747315538481647156803334606389636867151847819184879745873129376238279624426272616750277728149513420817770739597817789192291206385526544495480996573584758893103696234009687417003903850789002371744384058733879269341340901687171989588421784639400035043995281506078302305412135511778041219001152613638876114640673287298798210394157961533432269048781723598616467290698787234570004438811533595224776018121317478754202009658742797153544970209802017725867717252125126961668966932906704337655459571588937249338722896597148
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c67 : packedCheck codebook 256 z67 factors [(x62,y62,5503),(x65,y65,1471),(x66,y66,1031)] x67 y67 383 = true := by decide +kernel
private theorem k67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x67 y67 383 → False := by
  apply packed_sound C codebook 256 z67 factors [(x62,y62,5503),(x65,y65,1471),(x66,y66,1031)] ?_ x67 y67 383 c67
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k62 C
  · exact k65 C
  · exact k66 C
private def x68 : List ℕ := [43,37,23,19,13,11,7,5]
private def y68 : List ℕ := [47,17,3,31,61]
private def z68 : ℕ := 4294484456975657434132438539573277493022433047532619664381460034414616129588076996520983930087787139873033063617013357685698977238901142622966400275028194201565700423660424417198971644067308235086020225060772252685945284488649105781559201438175751949975595777211669975302639224232488919021760826670040697073749305654220109716993690430696134144243170109308243693777083844008653624169623344054859587436215072798718071024397112479860585880429661384922732095465728060140608195678228122812806690798011553384427080595989235080852560332697917881785448836311701603640881201982651683685223636016013950474139666329396532407409934127534921034112428566702268798209071381455229384896301024559442579954367466318535032017439976478300227802178556582635674577563044812781599365885556493041454479703894805615825991222381254941798625718979336843866068478457709489696452214385090771266181725184336074984387592712246786101783194210317702284047066406583048024073882408362345959294048465407231489002405743250351657414870807145363448125067699115253054753430268658352450631495770134591234752030075185275551269274657151989748366531986976119661309438814306448810503095488185027918805767378451532106023292242012477840895863634438800111628140915119910820423637259410902098869361402240051796474492379849040533298731061661553162533668940876065271524464923832557512818295721799936931959365285927667134319573476459207839555787473370804276241058107124824561618656182182724848564993013717507558335435878285369012145780803811785675226959161524919301075299117067482874573937434563348817454710631059166357171076037052003380508880836793381128834140104544180595152966164540682929212444183324500428521650151443810617757468408230440412210755432376022153904384784261207040754358804092834280522820054904129518998598813281962807123129430601062135730887878231858014754095918662156919734131228319813974081857960216599757573353619708196691593793560658229627474976284338091918794413856965919377028987795539274827754613604937278023573122415017141274624998487778708276235027701649903594371561406584671626652479236018654132746721424435061309555511384216427019661898372673999265903500750541198868559627500588864783183689655308131887158183305908493253795977812004404946094428342166198510358280788867081619368003320958435450309865666291339223793505657277089237984933511796004785463336287170206266474343805282100000134333606757493909924152014512379517891674781125014480262894819408018646636056917045548645371209225413376185590474360913245278716027187932852005663108609234277579378547550723208803371322717742586703144934595022737935100270117319354374563676038641323754740630997919963668765450637028345740405046070361539451363964024312515804777784897864428071865562898742419962206516482078996448496485894853365407134927082224767244228289793866225851187223709112573371325906499942355501223852820761356713678127448580360550498116205710008459528245423721807637650071778019756166809814753147495194326149642106906742747888070599738992635228098214514918402040742078449405885428906833567620192429666598622733801517564729577988118219480598538136056705962081383190454609740841966381220140641113457212991564976021359202604491912404113811548253134558750797164637250972868165108880056692161835424845342714702829144048453249698116948191277098768258631817033771967802690776957925002881846785693605100607464900247684216763355185529313490329907320460912476179089966645345384665956844265043191667018539304643581656841552012177056646200897111743764958999253703372419902555219154060770297019189491365903465844022158582562360781938913555691139159298814279126346686697442157285994529573232977611824021119273135108077310782160127047302644346669433368981100678306465651095086792835161416735396560207284593961265447779918001795632662355732034630925214509389758132303795044277055761635924028745597625608746868887848161346111331506661858538904979964129832627732332471371496654650168249808270739465055927740375425825379445262553906739895452009469483822866348914548032108330167620504089200188705678799881133272443213294056759221198925012
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c68 : packedCheck codebook 256 z68 factors [(x6,y6,4111),(x9,y9,6277),(x14,y14,1663),(x55,y55,3181),(x67,y67,383)] x68 y68 73 = true := by decide +kernel
private theorem k68 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x68 y68 73 → False := by
  apply packed_sound C codebook 256 z68 factors [(x6,y6,4111),(x9,y9,6277),(x14,y14,1663),(x55,y55,3181),(x67,y67,383)] ?_ x68 y68 73 c68
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k6 C
  · exact k9 C
  · exact k14 C
  · exact k55 C
  · exact k67 C
private def x69 : List ℕ := [16381,9151,8191,1471,127,73,47,37,23,19,13,11,7,5]
private def y69 : List ℕ := [13723,9343,7591,3301,2287,1663,1033,751,571,367,103,43,17,3,31,61]
private def z69 : ℕ := 552065717488970672827119056892143901027201429339875290565605928234514655899296341292696269279258520427780401339152953453788231616251143018610009085667528525186559952932773163780184183400591544669681920457058077967317924221351115452075668998344981097455797477051698807834683339109380724572828377538630198018722932447242248020247000729535040522940318242969158841971702254044560203183135012688364608009779163896597781193938712611868080378880971614965615636538196169673759988114916268046791525836487892084912278640978185109464603084388189370049503968567908154764372257112539186978814461316239948046479399452504839325100840685558686204534111646812802789116958185981789838224914119124400093225063908454944954341076053725153135621019909049230394993341909145417003100229160841890303413963886925754366068359372920916828021263334688775252833717453967304030384155748641212730576185395795171833017107325933885838492546276011217611929411707585523156164348071571180205605466257713282557997805472719761651655252604036640928040999071473442642780475364645957862998286351787490691301180275296999361554413643569117872352230920641164003021533189807480127834358093613427095180106553839029235374752010167136712379209418514096993073596786128563423272299499607344955698547997995994846775869465737419910431132835827191747820582335804994045042707823279667190494723089035835082251137532477922307068361467102894137805789863604305249054399552032226524479756031314135909013158500597390994355974854969602507026962841364030696216930991114313584214224305926229747931640324021549549867551018129978672344463989227236224262874800286088062788063351345141723090838321183338287374199031696130074857818120114532866126876962532111203742000453647261647675165394713760006023648146259269094536287342115223259428964432429931387629340987778895719798179715824397658921097103493714343520080781327154862024199073091623990184114329469760011343106064692046433021189446857432222645150986130832975301150755083951332697709796271110228653820456473608996785244406334947578416420546909101352144719613892224046361820273970634828725787343558378241041478822429961321861524100224143836865573421674184759874358040887822961353882094527822585671349578040907377637602558911608212330071247276963665576411974408066904075839867650926990012105087225694381187704586265629822799442952711294464037405491163124676706845257089295543245828514625172182633384141935986704109487041842352261229205506194721374474075159112053046131591287907831468154121970268039995562328947466495078702208183162903405921225757756750720977129325087536373649627441577011428510681611652140342764310273678976427824972999597175548811361488451715486159325304439025257695888537144563194577872485436720001047991564467422169487808310807461447931833429172045920015554747500627156
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c69 : packedCheck codebook 256 z69 factors [] x69 y69 18301 = true := by decide +kernel
private theorem k69 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x69 y69 18301 → False := by
  apply packed_sound C codebook 256 z69 factors [] ?_ x69 y69 18301 c69
  intro X Y N hh
  simp at hh
private def x70 : List ℕ := [131071,18541,18301,9151,8191,1471,127,73,47,37,23,19,13,11,7,5]
private def y70 : List ℕ := [16381,13723,9343,7591,3301,2287,1663,1033,751,571,367,103,43,17,3,31,61]
private def z70 : ℕ := 136240550367094159472684795844695324484284354013550225564389136279160814159663051346892715473660363239305620249384988546516524975651280785081216958591658249914912320334814495818281678334216445855340290053419485138841756709629987570968402137118430807329132876225316044265673648372127862125992035351855508811019698553257900782176871133922559952766815597327171125506143997060964153746457315250287122763178845670517254291262044491729492237813040388203209274558979398956663173761013903809705106418690931077622636854092176916159958530587686267153925573722163680645925863848610276131942135815207683753767591011378653573836101088423329549255774702650734258270524548071900613453486910620253142361100506246996957846168229979707028903619577835755677921374737075819779479602140695657958452829101809807149012904362032666154251167756110184391344522355983292228132182919142513890743027492381945690820419634423987834076880550358513689129098669234068405154590476066506373461560195252156167805865773867860995051425578577330237962914626891654508040954843646642600765242672569403386022233279518702404441677769967925134510212408778246393703485893896644286006512843727761522210304509162651816934979476153250198964141695210515145621912729763976049729439057429144716586232604510443694363650018357977092746922428654523468825145266587430857781902284258858405879285532041404980970942914608055080644681192397994639033031148964083762857176124718510681429998159894035289587318061161632148601023031760325667276277657184340086706616758999945301966330472187260208952691222034396678718527381462984827267506421083942203553025199982029377422690608302972014432578072161940889847919979468701969981234522153891882088296582615026783074488928037195423198404742956903419592743300052518760127801918280712052652266193569634427810816421428414479473225115897681589110267987479663177071624054943910716233398314734349258446611312665518477781819666230994216399005592378596595978676357522017917956573892354872973700517974592649361192298446106851020830329689244452407136006993460673490679925109523919947391776223490065690044109114774849265118572808030519359693359670828673168857697884302557951333915841754714258101509852264568510202687590472964136256893295099758371828699954649452436745947271949876996611048234724874413173533778576318013503954241780103211327377980257363776387282923604111156512577913757879336053456077685552267064967081841903896080022343896925375949540582488897353441158432533087026208894174117751739193086757377049740783339099777284195417993426300737709754715474845977316239667161426732919289073551253686582994098765047916153940
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c70 : packedCheck codebook 256 z70 factors [] x70 y70 146407 = true := by decide +kernel
private theorem k70 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x70 y70 146407 → False := by
  apply packed_sound C codebook 256 z70 factors [] ?_ x70 y70 146407 c70
  intro X Y N hh
  simp at hh
private def x71 : List ℕ := [1471,127,73,47,37,23,19,13,11,7,5]
private def y71 : List ℕ := [7591,3301,2287,1663,1033,751,571,367,103,43,17,3,31,61]
private def z71 : ℕ := 436193736942264751788787354860886246809741810632293385839908494674261815720995333759917014769728680828123875737414886501571428178932953208036482431682789941824168435593442625617217444222118679778031438627059333072033158725920852798271489029859316067414863990553408940157751333427125276574356586722328259720451977660918172535399846277663029768871680024311594840279201736452487717757899620511935918912003671177101457458689146460155324013136305077968473752956235474089461737774184101818731051668938442594957500002224087559118054858096026724562359851884433208358456335416053553597605477325522616009003020000949315194545921115035583240580423831284299575417045852953194234480841998123948857221275788892354550298583310140660895843443011439611795195269261579929577062770179656198016728176949732808932106807531294081781069258201947826119670152955087735290233318721111565857902521715020444562435895255228082656606618162366902251582342813454275285230057523164307477391545438100990099116066687114538244243360133899002298320050124964289408790886793628767454308245993366197502876132747862160457633705908119507342172743333142147306453401273627266162945034253533749509782811932240903133969174810504334482069485820221050471724887344778579277556287118073740708177972104517999046844633198610259303873021416570031881555449504935866633199486693084791485105777677680990436772517849175477882767159682367668272686575524496387132659041706274759675614915041545153813478096861358794810142371834355455249483994391821350252529016359971609764179399162669864815201393393089968728880365694905667163488553297325655496432650200540139397926009260566356669554439197155509671363595034342440027405756012730949429635738381619857893161526909444213896411410646339622020339041497027070664830040855099326606895489074161198468947100815623486648414057755033650905300417072859603376642617036706073043762548216389641891450370133614176070201128238005890059154288854157264270152461011295916930665078917406140659519735895510052551413721624618320636992159881741950961336398833699622469247225574349963388253615886103635949167510733810847356929889043859877404670040977370725271905295898090179739850859861344879062784580343299565313260115871364943456809432841170753182597754384454596695868616925765717280764060840073373722913374554373813886462756110994345068494914963323354588412479342197743334340328004170171302803738051232258663912949935213998073908978541726511124367674433466001749663983761801441466873931920212051084537647032309732731964980503892722855250037431829060684769487133227944986216838731734802154779936992811178946730152859639233281670706715932999526408339043922149368711205280267219694075720455989805373698824805359682037033283234922075951829290284704848384922870997555871219162861983513775029541537749189358250136178421294231783278531888474851043397407320948612700678334342293442213939884919863189955562685487820855851123176465751991531632615101672106959165811907705106889062877697699209062639087859882609162056385693153532571920995270296094457724662608533632984892916624533291765988919764
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c71 : packedCheck codebook 256 z71 factors [(x69,y69,18301),(x70,y70,146407)] x71 y71 8191 = true := by decide +kernel
private theorem k71 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x71 y71 8191 → False := by
  apply packed_sound C codebook 256 z71 factors [(x69,y69,18301),(x70,y70,146407)] ?_ x71 y71 8191 c71
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k69 C
  · exact k70 C
private def x72 : List ℕ := [2161,127,73,47,37,23,19,13,11,7,5]
private def y72 : List ℕ := [1663,1471,1033,751,571,367,103,43,17,3,31,61]
private def z72 : ℕ := 2539875475087396690184751252584440028667098293003690935707075660374884474839185983908676433324092470900591308272951888493263746535571954432287838467189522648585261711367555933833530802145061978200813711982692274264471263461210342532113243880130968561311497366067619325833886532091734328997554325564908571337075164272618669395189232704237362627168710167251671520247318180059464893999525911708144483247972135098639848725101800310197288504773932749224356989501592074099461092185130968392516412884124085273563086154596532037918699779020197165385936291958460554579341864326349645513021060728215185954803348212591730679728483084613681866093202831670684523852770708083959552346548638108916773677347413802239903808343854291518040893688991368951005734941883390476435020293868068444995607160005766838660009583159381004518670338646207529353041748175037838820963572046522634841636384142532131308693619197860697514252715669103484433337293237895211154616476520010199317500344578922319769983146662884545899493769685975102979624034143066113412601979059591321468252492088893121219557716710387565469239549391405021986029062871648077867119981052603721043476351830179919822766556852120181559863970201310257618495269402606629142210155545768477855755927488563136467014783237066201922394020961374833769376177388419296166008129989679332420711860985317948011332040871196477136074936341931542243526355948453066776951161643582276048487177917990088707492602074729561273205639484007188716977587412409840178633638707796212788029710990132040336342341124076079474136574597602144640379295259801718236349143808773022526888115344152659915707649870428751756577208830719193340807648845310885367973397203144768774337265470840381692301814829859365699607304714944817219387977209267758516643318636483639221577116495823371404359906193240412492016392366666009124340005844333905814411221905810667825185718856010553906793468741706129443746280813614695067807108547216021568760097048855686249262358192612660701564294678398178914175012765669309420386093804889241029249181417136840367614952565505162076477460093153441585910803850547103878414834199466204371097074199261532759760506963557242467493515240388774641205315666746074943759018354734289021053803691324485687601899275256875459780209164714849364489888738613650001343540766981852853076863113896413882291228776486032145298208300737841157203029962643484003431095092080751339529391115381335475967671789648475961105726198260664780347307157196762392164185229444018164435174623114274669398380955269512053137096949595825197636876254797880413610170564104662543229643360035806177073076347913048084394241155346296143190737164015405214154824407284961805831388671936516736557102458848892399789626749998750261073760823291299820654550227578367644
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c72 : packedCheck codebook 256 z72 factors [] x72 y72 2287 = true := by decide +kernel
private theorem k72 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x72 y72 2287 → False := by
  apply packed_sound C codebook 256 z72 factors [] ?_ x72 y72 2287 c72
  intro X Y N hh
  simp at hh
private def x73 : List ℕ := [127,73,47,37,23,19,13,11,7,5]
private def y73 : List ℕ := [751,571,367,103,43,17,3,31,61]
private def z73 : ℕ := 1210201246254080411022059270799078899077788772048499448027002372958173021081092254588679921403796960466640022508543161704380861810615540629176848300375761955731488314769073999368629535863830090245904303200728078885888352659942167307865705761416232483144019350583301545099000972173451347197757469016769209943469463499807269869006201195656071399186182011429914293148618603577065731106608700220235224271878158593481135868561429184881373943516479010443724439061486202940525471806171214668953303427398542820649284644451490232667204282159227140086018094022579986957988390179972927122894513488740620229991308480973055265465167941403574678957589137362031239966610538551743238130873548144419883643323403640077560219442671715872258814304733212542775542204502304659288951658101595347698335899652054527717839488333040638979072524925686370663601293828696556459885024433999622132667244397141426874532313091657731273918974059677775729839191304800550843040551543611554238264642545878094421249619333955373962630505765962005323062192365439406168250444219073276013575496292925030517901857387747274834928448557197528632264707413579946836250765910998358831065767726065099561178461650388731184158200373697881617614911794505420354030736196694609388630069836590502322965526033176402250928457511997202807235502213461457125311542382372973861410118377119369201581882166389262104620562446535074199223910268688266780905113644499039069260558274037198910330192858589568716291768188369646692341292762384972257995163212069027021828351312664897738557797918872161863364225515479028269573468477351646642688999605616360144032305338421525582104225304481941235900351711419651047662149972391259215474186464257816094345429733053539652665691832410244452660758489514466659161652260258406975746138785800983985580655399513954178388766013206475654530373457142694875410535550583569390073276306783487000007545130199221611107409357849017546469264334216078170517422996079746659809271773372994837005488453398821222701045598734334205857243972618218223921845398584744001533637025155871088394120149259558034093830314881021368189562714279534629085072852930841332377053037075921401541497288907062608971035981364349509448679933350924603832835222441649112858374496612093142875134866580780703168614368854510610991818054733794233674845026501382346035592508496914600318581610485671965309068055316718296707467669606610353217311820447550776207765530700234535546136633872020126073989661959824450230358195678600522126214200973251677613764123109520313939695826062431255319686340740002780827032929226397580907055536006575232554844620854141558382167657502282837944014073457452846707458166381943554512530478651236048083501223635667128936641607404538574895096982722386588872680686978109269543999186867541628046090204315088645126957042077104558704059898390981662983837451958364675284
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c73 : packedCheck codebook 256 z73 factors [(x71,y71,8191),(x72,y72,2287)] x73 y73 1033 = true := by decide +kernel
private theorem k73 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x73 y73 1033 → False := by
  apply packed_sound C codebook 256 z73 factors [(x71,y71,8191),(x72,y72,2287)] ?_ x73 y73 1033 c73
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k71 C
  · exact k72 C
private def x74 : List ℕ := [1627,751,367,127,103,47,37,23,19,13,11,7,5]
private def y74 : List ℕ := [823,733,73,43,17,3,31,61]
private def z74 : ℕ := 1660100630159961607079015342182691268176806065993977835531923307161019116494914787516105545589575172109036090618155382184004777326522979382225752791984439653195410857520461009426397437774151682577179744255101312007168714601047120536027884298576552732325300799838170914578271776702159554372356276261186623858797539169221379152326127125358372567044164913820044909312404310369467368907674284055880378312037724907228784582720780951147579264442741675823817785356655131258092126105208930855750368114679267501468352651637280561138172474338355407382946745857939497009682465779571584581362780361013866793516400854623334526422945990930434413754438002470174473789645332021805905164743995652522519842285055668303547067455623717122632062977455305434955560675560534614902637837446429078882086965182675362288559833449275314649619396917744133452849033941909103133836011830646044258587378589642077530864446034519467796983348437650825676974424562988578104548777352566636992963588443742526217135740840186056237229232940029515123797467681013271329788444918046545094561460350985280323941537439726187285324586731467397127230585728518144518202209805895017160725634066823949940979928318212290834962895786584506259103363448789895548965005989805832292885931570602600312390826913085480409005675875110574189218963105197236819808382296660987460471994992073602673601866684976102560386193513193799427854916835570609488325186987621450711666488714243356902499048914349364349540011362601291255069561920420859904022483216636425824769504677493002735882210365101598860452034750372501298928089086069306100156701901049267612038966018526594173667556270919590069801925248179279638768041320356376989832667567203040208013850733364921395120725752981296905074709280477985702960227858544541068685936077386349011476083560459748273371577161578437505497587097156421537766272781038178535002330948044740791741835411643561848807427084844716742734492835789191970207969695229431916451844733662969151114898804140677697553824432328534934028922748597538446096213557386691387135265802233562213489174410094879696081452589255878042400816723451349669416627999728500373040708305730689557102203888454922282999005972704849742402009464313926020609113963463988740087874373374787371964475408294095669735387823873418124222685407524319047720173025078742039055628940367196968497276450302314445161382540824249610232685358764738742976374626824178198524663010256759263897232096291124034816850918837768933521523980686499903849546388301566301860655723010558452082307187523247483981268673255518236417178798476241852363409616252132935188
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c74 : packedCheck codebook 256 z74 factors [] x74 y74 3253 = true := by decide +kernel
private theorem k74 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x74 y74 3253 → False := by
  apply packed_sound C codebook 256 z74 factors [] ?_ x74 y74 3253 c74
  intro X Y N hh
  simp at hh
private def x75 : List ℕ := [8191,523,367,131,127,103,73,37,23,19,13,11,7,5]
private def y75 : List ℕ := [16381,13183,11743,9343,823,733,47,43,17,3,31,61]
private def z75 : ℕ := 508184457901124898427469315948382350355332570743724645306962548238889948136972592510630740031501735939185134249739336524790727800419279051733226487811284700225987306479221322967605012844541141382206193087400363083177171125759952661080695970454910712214994931833787306837748125664722494325575012087716886469073332977084425668640052867790329075266345244613490025303622609881579658196559263871902256493682870380396574908342783391788372365536207842689899607906710130579901429925658370869390978231761824421460601967174386776376116195571611666321165996057266751491904725307747124110028232862971439946438524411010552333045330203745039813645330228107180690115664606701736810417812903870495900019389550679397531163629336234022297431114682241937974908183659646166425851918773859011659210703005939103087102951159824704700338849179749736474558346861311423966508485706443996507010159732964160208010986751339650601032557147545735389831352801319882178108100084643195836075141207352526123507737003962115300486014380300639179795022143175385687109954481756183160436593182121237868018992107461776380041216176116439651422128522926138123023605510852931420597763709373518081754746231864184875545995201036201969774896755561319350985336820312446449309076805246444951344509621820404128876425284902805172874555417545012295155726620446365557676474913408215769097635487324965763666680811868641101579566723375429333181836371914287592032442054244772655392703818332132298586262203474866619598510013087087092020958541829407765606358155377976465991438082749662826683421553872742707892344298333030838407157090848569660266643085643710183075950601276614708664108787436858818638760430531553992486795782227237190907766137345260762396688621910367025220557909075395652720191664389023454558765778524332997250974856668095064718186581138447518232489098632189900572147705848503704830002739054815822033878991041269850518775067731678791094978654881804189073673026994657296371966862469953718076362749821222800765176015833166457083879870823511339659192155308688364060787079005403469470891305626330115608329585210662285646956419081426292543152459078441549020001658454103242485795193532091769832403036414258978149025232920236392971104860036238777530262913239902174803397570950237952505439992019929115704287160937478531920768404554769401879698159753704755548427093390740762519718366793017756255804015673218594696811249206892464041226848789299398870228197408829478440087485245061399062059148908202588141178565553234332000314660095808527611143368936910408013567213873807266932127793202449137591048638821347600888947569207603389021886827407101705444970159410994475527198840687412768787820503561724558455069233525877491110406449600034724225987518087847587832396984107023889304584375542435661238247519569051775190822311261816665620005350316459320776099017407325509465512017162183219217458775797845283974589679992208651148768345724334009518852186436131470461916488282047523172291417168251964264811917959570795555828658734034751546064816776611527535740225655501535030725967676204584273615189352984816292827765352810840221215117992353952626369553872704748291303263987423262108036120860380106140658715038593771678260306662079325971485925716268268211209971787852832360391593533298975614131368286661010192121391471758789208659051489687669307794844015776121796352454694967947917208893199814657598026585578054942618879204609346374298955419928978524874283845547623867336432202646556596728388266293131585082337685967912219306017796245849136954998248883182430699148969875720612645542791843295247561008608007586108235761431836404666212032559407551988789083313416417667622919173690379955148822633738057393121662366635537167324656314409467858709548511081644162624315213690472299106543294461810522012513350570171376509367133717448776877989021115840058709151855925591821121216205189963877748313869036574233490754933305176492639993728505167492339321535708516226713665710508020508706816627318465120166292150339954371240478316879359449221168628146585061672168523483516886061884684206468732739136156
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c75 : packedCheck codebook 256 z75 factors [] x75 y75 18541 = true := by decide +kernel
private theorem k75 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x75 y75 18541 → False := by
  apply packed_sound C codebook 256 z75 factors [] ?_ x75 y75 18541 c75
  intro X Y N hh
  simp at hh
private def x76 : List ℕ := [8191,523,367,131,127,103,73,37,23,19,13,11,7,5]
private def y76 : List ℕ := [823,733,47,43,17,3,31,61]
private def z76 : ℕ := 1630660500916019203288713454476460692389340353489898030565175065141657747714670987201885713200273939251108392642448032853912604326375691532395350085974794727663202724635130860365695015830127989774115327184332826107714190833550379561615389908946519308149626694321461742661282438912314836058328795204788945352368942364696663202340930480054650436949788891217969027739814097894484688596524803850048505114498944729584060096471755405956373904431856795909801794819215703250068237175265178656108413554743145720803220759201452313542169975074927359788535428853268317215517986410346919942602725976158360237557958497314755250851037322486833121046484349592045301746389734547917382839871216237521006068807069419082150964887285783846070268520600357054125652297634173011087294529032969691903386453529226982745809303035099581300465121058766911392903890797079957430668661390816780707564773643016592098399046068195685479656874940164659395652569990441256498492843749581077539058798110480119336263632856133106494359700705291650326264182207357142487527802138819099145571773424912142732373615197076254292575858528434697310721526124943377554916288647435308743206851797295321148063717211653586263621426900958966708297003969158055672778926532572085120539213471961512352774296981256226473200949770142923210872362574651437572505633505304993752418529557543817075503751440395005704437338201479540920583217314894669029487316209882890215409647179245640830651622405541077072135453049797144090194861722673014818426483792844791825920254086235933901702349920506053035423449326260402917810618496133306834072485246908013252931326434726599268265686567295170440290494353224307445157931479805170200508769742477067338543686923505930083163014877114277123964363662591379928846107758025524556144501515734575829294292326523348602626213423791591642955322712728292126223093259018494348452562738904874766767427489579522516785000550335659472865527537216285194199956785333982390322231460711250635667221886845632106417161832472346637018139823901881616115706198442758854618410148602584517591748985452477687755868659489343985222749075675454567234635841816458638926987642078042655988953276866906582996711645021525007602098838343368357692051335964259525291300508921936630782572189137244304804409334231575270667438791100577947914018237584170103445797657362903300330768762073049601607220254013630586116320298077271177591035406988311793913960680065866057171220179711772242324468398966225101559673025007471041582268328318713145047993385943726500083069856183169636131009522513780937096015874771110041676800215525767282567615425708156392652090739096266673361572716385082
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c76 : packedCheck codebook 256 z76 factors [(x75,y75,18541)] x76 y76 8191 = true := by decide +kernel
private theorem k76 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x76 y76 8191 → False := by
  apply packed_sound C codebook 256 z76 factors [(x75,y75,18541)] ?_ x76 y76 8191 c76
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k75 C
private def x77 : List ℕ := [37,23,19,13,11,7,5]
private def y77 : List ℕ := [43,17,3,31,61]
private def z77 : ℕ := 17239948815883662363215298453588294567820557190816330920002778048452794637192681678610900238819697407028585256383635562663877104472632693574786787993016742198290898166710368724672030487385041193908535454482210515074797706364364037970800876927018712856861329321337282083513060677234660878666571100953053689489884124910488542205284792833493456114276707973778958190489121876608435453822757580637340806266256186630410244005277975236970139326388223690968218733024388636197964190972139543451091301145706422391670924485465575972593694656243900540338352143991612498293454031636508623465859720097770050463040080584499871633057524097363695455913476451582010507438622967037352824658860023932385590488264495070336184244506628246502060626028001679826082117728221641250179844305401084555788423754630741193086067876367230397823433720891149784006044338105735605201457474429614550073217333489685778554389611211403038961740244551834910824052088462448628000007119617030916872226546929156996289867013859716828539526580641106065044597726799444013639016543177315488622528870475498928376451829269554043645735849360569404734590737405895075018516840791787588292673132416647992965462653706504662120518034272582885987590418942857121727157726911672834050010060682584987553728092234768623738683682490331985847840439725459201945646747215424847565220601290335229086046430422053110115716832940086519981908575059471933685905242863145761194331612642978238196696858519634267830811786645190689618476282298325143283463661990848104881753838960182099502824490881590603084571760217066074140405209691850013845456905363616338979993496840542600559891508953600015179944216285218722742070801048118489370511853840737709408202233506300994050173374246170265454847515403789399547169244318071747070320385071038788863039957778056756799875638117817240934977992064702084412870919601170935875420290249386083931581218548274175835022067351930793539034915898150325812756543455672331605935044011274291275393930245414998871560199634685594008622944596571573960315873293364432935753089433179078286084258809808277448392557788859895985135643978697082238147488880675879768677483529322673717906055555129145701798737061585641253891636956715393996131329410388566608922124296827308634179577973704289744938530072607694389398975594914794355782535835311383810902499823653847616472771047844963955852721170429642598217095982337348529505929242406272546705811094757136436920365009913600990232406661143312036865653433387992454025285854276340595561726407040748271837446401443916575848036558666640881225322710627631445191202441708620047659735438890795525678010105632552847485699918837614696978058455804071736204516131785359046055989356911505858812134434271811783882616682656138888591795203877202450693782371447221181842609704950732419182273403652996716126524787559872569933902736408966545230764132662799964320776711907374947067204953787885174930991420014998075352086454596522918423390247832373303000533568656791963038931527679156413516361037823829008435315066372878218155689313912782152261264195226281383176953837064631742660257164977449267690375666183683121439238350548449033820215509812043743023876883857011966227117043096539813833680124890811885301221566855921695519065607819905921379181962127654468266057337192517228723256852630026792912709302886902261807186959217953582123905757533492587112362120943076074635307200591260158637172925432684622557939443116139865474084386893737583234429114036439466186454323254621587541914692985280663411422042637115917447669739748237372176071004449159367292953754058536773653601473575023867763188000531831054838787923719091332847817607071471090851058552136135155108098371323003801642228659173959203763718045651716463374616897434365181550750379623714445584890901096847956673113063237544376618580
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c77 : packedCheck codebook 256 z77 factors [(x73,y73,1033),(x74,y74,3253),(x76,y76,8191)] x77 y77 47 = true := by decide +kernel
private theorem k77 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x77 y77 47 → False := by
  apply packed_sound C codebook 256 z77 factors [(x73,y73,1033),(x74,y74,3253),(x76,y76,8191)] ?_ x77 y77 47 c77
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k73 C
  · exact k74 C
  · exact k76 C
private def x78 : List ℕ := [8191,6007,5503,4831,751,151,127,103,47,43,23,19,13,11,7,5]
private def y78 : List ℕ := [16381,13183,9661,1471,823,367,37,17,3,31,61]
private def z78 : ℕ := 145799821650590375222627967076934697527847589254416220245171181376726324778737547671250280804891798341084649850111556827866969517263599935126124730768935905977230659059507754119644261673001907667420249877583130343153185326418673072052299276860391622243911608740772765933482488030496328808938105765012371744417231155958094576732038439765429083633421152519830731043756864082637923869899407712956391250525863586105586572815188419233011982641113060849877737064310765095530326689621552113663908868129958948640977750369846485269748657370233025591302620279474005039500340792801973535151353961917927077629085739194433997910007390837065898401341765930649874709925392222862003357874749889862150634191914093069711531180161906016769469526720549413620877620397289794932811576415633461698359623441666098752276426480925735401856673437592191272751874973940585865670537809999134841182044683396980994101498400009488392880001297142182834292071981397818033396398083182888570098412010287084944019561208574732074952736405680473405335851495824275709349894289637711942507349144481410393365469923372380880879630084046984212824217252809920482095971478866812924903332775508131396473819446838081544005351907919441011044638667282073090962112549888391981930023681169428664819726117567794095457589888979452365872625797058368550970283154810019573607395551546491492992608807644961021920440532526863854167141314237197511438046949457296621905382459655395975587910510214119952350912209136209087910349433136868432965238638035769423475724474353184410182737067200171893760401898597602945025970465674349784195617781135291627260293392990285989710657850980105946944560942760531552518632891707928067282672369687400752522470533081091618504581087441749662986199215804399356872395676861413015807451801715052195097236851565989770070521587119209589774196475276342044031054774645261629490827701528249346854740961331897688214168171673598061714346557942016396711855470024614712732237869520217257945418096923854435114020468287968840359921488531133204576435354932307428194538888523301100059178674391582053821496190665098445638828866318733454856548922723682296488684724049470327300431026947945135876186739287436297243141493039863102212067728724760143971376102179333147349643153619031858065047026823176520872808279665667928338154785047307791596805867047338705858727391844143854377118902042259002493794007588430214292366690450166010298165374397171282158924033961729995482338432644438841197295603753525455265313153130780
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c78 : packedCheck codebook 256 z78 factors [] x78 y78 26161 = true := by decide +kernel
private theorem k78 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x78 y78 26161 → False := by
  apply packed_sound C codebook 256 z78 factors [] ?_ x78 y78 26161 c78
  intro X Y N hh
  simp at hh
private def x79 : List ℕ := [4831,751,151,127,103,47,43,23,19,13,11,7,5]
private def y79 : List ℕ := [1471,823,367,37,17,3,31,61]
private def z79 : ℕ := 2516217321247074978252517468576716836021137272538039951723396945319667371530538023958120162412174257906107556608251949357302360778296659971717618932047804660667011664657963293339107249711784801540109538882130298633099965016221750102660289434176301535759800877584847941981651221000744025970318285554497951606120625898529717421384337527107521865164471494337825095921127187767388090710949575722556040834514580325638660809736821667385543688110063462764858622448221008587349444826369350031702951125556171262095281831875523949866200384077782063164490441395230692615418274560249803725279540517740785910118830608772939134422717107919489972698502657134457669440052809295062996237289940860369064009410505442671015019487449686154573408292399094478399464299956424768030452504651407785646471287710349608825573412210330390267337463577931302868082532233170434634636922545595136997771610707576139070397557960623808612269484208754408771454741308103775273519832532799202564160658626548592525223697946379863308805724150341100487377633246059689142884647769454253284851819364349525500656081213643397954109976070673992664018803045834880836750048091921874028825853462644317172792104395033940943234651773447807976264299394371684157711121479150824879591454122566941183916747556860574405158215887113482539583122063922325509221764702004293331308931512183351642362139418878614036820734308721843219814691436436516410871007093471871167833345306858936301632908716681019273758234363455980833840773110589195031472113574975686529956460200034245809248870674003923231316257252560920837515007972835324208634317464366746574846434194846716258111020408839286596294149329070037284561397206974505410447346745342541092707930149904259137473693183858804510716279672494370681567887741543157074023703393376033325477510311712783073869972120407237050769755971889963088829639026158249862237032596086517540618219435284292467917752682668722754781531260041019506727012533385109686154275503160996463924470952083533113313010192991072741236743465926017414011289088690460363861925568330858403105043924383260300835940624251494068967398254262627839745235671707901197616399658266773003734439119496428641045972495221262666037076665473473012552485114747088461443883592654053065933149197738228762452370275266806221994841075733564988312324276738991248599185557672410544722961986744617098701375656907984600258007988462981201816283121585252363606371379219592261436768399692407436376730303760233751767806379736069481938866748462656034060321423879621084233232265675862660094890990824140213676609605503254201905971700527419068492486467411298246561689193276399625840231718643349537295656057127300194231475926182959467669286713544671327278274256347129813604515402659760386280386625825332793514000294706248488321908359557286030763093267517300672606278376212671435168985376627265164806700707509400414862905450472160827141327281903080285712125290233675956191141532699156
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c79 : packedCheck codebook 256 z79 factors [(x78,y78,26161)] x79 y79 5503 = true := by decide +kernel
private theorem k79 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x79 y79 5503 → False := by
  apply packed_sound C codebook 256 z79 factors [(x78,y78,26161)] ?_ x79 y79 5503 c79
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k78 C
private def x80 : List ℕ := [823,151,127,103,47,43,23,19,13,11,7,5]
private def y80 : List ℕ := [751,367,37,17,3,31,61]
private def z80 : ℕ := 1703097885051045702224216320419211020385279582516556503419595969006418143286771542964433600019886210128927664019698720423273260433929555743471188880302492300719494230559942974157212498536221643040522514846960201820956032232470558449409269154077200114251188950446204936268075932014121781235298190390256571371726584094009885669892185494579366160083266072929110288397067312010043387813114757015173168658153417012531036389363354358527753116576256294877360361481581618112489856228094006074433033942555012496876298795436261474526969233853686902873619854381678351548934243812246790442274612864651789067827109824773950519647858586081676252975355253972661237822314572003949446245342910604145225220960578188992378690149019403597900275144938787685594703699874051141045357767161455218971481266915059459535923577871538603084679840371221742755095222944429221977819860033358095808994611074084826742259440523610028950943986335324610787023371324181266110966469755871834670357833445835444101796922642048286470036364218935373329258273558190773654589529975538543828945087533969799519173666536027389702822187706141871305090745047094969312193098833039612339887750316705880636280374559755269125645883190100044950361959596837146960622465910328949419954240471491560208078260052275112939591118560744035507594770250958038780361823500373794624771417329488812578440590063453017977333551217592919681006309886328548781166816493515928348959593534332066550328316458032294954173441433276822484452469421299699825182345399100107282454048103923073436537430746265231522806095983926568443080171913527549281884150583366631657324983830518284604501049300971353870098318498652289261047443120385717381181339871578161465164814110050455366598713554643659430682322881283788868509920557145591139703326329428224513316893420559488768183227675663769943460792881243262511391167649976931616644698892667784196735160177554062530535330042853169544352142813953897369545086961114865189389271218967075268124075682376006181969835494155151045296316022293434655330693580035356380564319198983421270887325300458503594374561468985846802937826089706371801698823427948075141559957235354642840928804457522744517296998263093754116006871479580274927225340343735515724785201415189125330228516642174291435879172633532984631775587881153549108483981632303419775474547282352414369895364347463852842797504873741591244306082968038950648390276762477868894014330783311900233522014618759041886793224835241959001843912588622892397890427942753006042160425550883271983028990598272001059434893765774659333830301542652065220061242215870089847694312108560579551221721280099405920132095112839052310965331481911931134066554700211169537841188856215708962119866288873589618069490092838645796992102581491865705636594481475140514327135563547839488314289860500324508
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c80 : packedCheck codebook 256 z80 factors [] x80 y80 1471 = true := by decide +kernel
private theorem k80 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x80 y80 1471 → False := by
  apply packed_sound C codebook 256 z80 factors [] ?_ x80 y80 1471 c80
  intro X Y N hh
  simp at hh
private def x81 : List ℕ := [47,43,23,19,13,11,7,5]
private def y81 : List ℕ := [37,17,3,31,61]
private def z81 : ℕ := 99204493469888499220665781899097807108657545631679843384467768630963222150292131996305278322703458023630401677166648284519467110100569342299311531775219724458111117782146113775239265935855461570898157019762088556164457478822559457166635100710857357322984236146808182736307865441827428245709188218268952449593815143632493994736557533005240255266499148405046242363223498430480781323164731188057984217270656415429499183571956805935440866457215680978250841975176996170432234215955665012625733263475064300427422560334256312653340100194557168307824959256540534412147341056374211267014869601723033077312551640142585251147026384263809217388283577628665015058001655379388683715845477558024498789470025963688019852586239203783068188891250980880587792134564023237066923594132090622107054387891159536486731372017820867295535264275504610856790396114219286612706512987015065639579529464283805759014910969577714432210351231634589105067463506767714896486082964799679887372769230937568886438169632933970622128363342633089850405987820462560737814946041073170996635730928007377031877414027027429395372274151321888073897042229587002813830651439542568428427539250789175575450042385390416559428152816998547065500776590496211788198106995409331274870620099394198000012107014875867184809702741414153732897866371948577867358204867410719220100581124958261548149453007292765604222871143867635358924666852648248315638895938471503688344264336825515306813057479843612556960292874261429007731994022014754286252578507174955683550365717950017523946384085100220313788070944336990662182853321701604211075186529026507067142011586324252039014872644716459097033403560708688164659371744943614996713753243951015138470222566914265191950823732391814754258073393402610110229837201781677886434522605664929343078810542553252237690782128251180821191760421650541349956420411286197724615818256489939960019876327639412990597937666859309880110225997396089686304445047288067339178238954455189698122417563409857054595114260103220249151323301863508535403211934762665908397181206619778717268419664397384940248727475030662440440028582918159155345008275515123247796260848640636915204131360690904109320946980507552448202603556553690876529514679024747525494615236263571110998268730915159583956185381947534007883369917249457743337141141790164658489279316287041144442712676356027678663982312219528302328382841397795465795209709487799320413707501301839186536118148335530501136068677988575134066944216124155529111349136152605610615032107289527979506390577129767025821599771288283160224331346024157352923162511187117977294860961336418356036919025120012665185890086649183090188594134402512378570980021256540600308532691694935587079883077820005444854821903223073021905362438170114334760899090024177926252932038033773831732535159425227908927062785673425219000715118827119351545609310624925300569756088806138315459846935109182771965043574859687708340042495076570978035240263813101859552668454671876440400379193440811966616020077662028300921228972486181972803758683658377010592020864739937255893067556343684929862822688973073014314009066384390157143110805530267359920226469413808163677358370743246448328807000578319677264610104537882266221327965215061268
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c81 : packedCheck codebook 256 z81 factors [(x79,y79,5503),(x80,y80,1471)] x81 y81 103 = true := by decide +kernel
private theorem k81 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x81 y81 103 → False := by
  apply packed_sound C codebook 256 z81 factors [(x79,y79,5503),(x80,y80,1471)] ?_ x81 y81 103 c81
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k79 C
  · exact k80 C
private def x82 : List ℕ := [13,11,7,5]
private def y82 : List ℕ := [3,31,61]
private def z82 : ℕ := 8512561530299747867222623135050922912858743100358601466482586783131479046432861258721482169479392936828676608735970298915054889652914604478344727653238284792664705413155126661198370161443568471165024835480182194692080264778100705849485562623163480184026210495266120727864995535371284566580305511704882875172904369652631389802466482290234269727234359243153539683240974731706129459566521627886595007684224340020101825682944043884485706512080284032161089693465945451730056249683483951121833711010420025423632561365153975293019710973635336360540252367414907566793416108843547080157308135598625110537106469129993418343098997936657271887217963564410155596115242965182744845302486234283204339186605505496133730196670425533213206936382102330312100175436728315359989713468354014810688454801099930790524685924270258922227710805447658797634633755381272647123850141456658040037041383295610475601495941392497872453705716173526821902109194819091231087337044547124628359584220802466528599084106076028830056106429627783408938665656890743925869300854384875160802926135353311341425714397440410207276767415393946447072119972315499046614590290190076621704875398860925102794287977811072641543037030334240538050979621566690536155888997520960781319306512869846046299237603705228507682743842353025975733674558452973163843116290522237123518556324854006831297324908687194152698117974755165231121754894592707890330306614105949533004437989038792050888162983601649502867344634723273728069993028616819143901967583252263202028387777988768656979200218150495575569386556815564095467415713508908013916046029044414187494779035416368538183310133288710480143806873139485416884808513100093182658924127224183828862902195284005403585553707253823834123545913852884108973220965067262680458991750080200899421148363765561307820162640513711595250229816789492397154817272811010525408853334662930471925204941890020422905541190461293374361749411540807711231567545830698273039812298988318042691059595102021906073133460012788322832763704792409020862850818224436627683997972977197239008678833359470833146463587939492529969749478854452483080727623002312914198952546446165045057178042484194858852205323924982727804048294111892678751472560691340506586185397758988762531424973166469321513845634904427075313517006616738909359940611571516056321086096753826247664009743896215211714449088269957679632229320362306888019021473807467790417690108040059888776959956382788065751105772149467335393304716916099852046289152956862952038721756874074266804178077665736585747515924468855750578891636997568649235339922709047156409101609370586895814975916464472111326660315080747978140747785520713060549415517947229923728720774450294027300870756327557192602493276853341790278616099483961320105502720958908415664018231152910574768016874368830161594588848710199094536266737618434762253387888573557156586439927621581037828681700464416361722856515608466440580538081582198269497199727060537459573109027718969880663128346233954106799953206127935430242229481444093124240174478036410945818294626862878316351216517351378252923137816454785198071276243498690295924550039720972042851215073876262909835236876413521037692217306307025087717393556887088675684369573903068310340675386190506661635038397272801432923143637439483195377263831008458664446839525661126542329973389103387879008786579665587912282946627339468602862487765523693820313995637666465937981968878632271176491072364804061855686735599052729453624180779128572194647874383621546648783565525655703378025070173017978395340625975329049740740008228854750722900
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c82 : packedCheck codebook 256 z82 factors [(x4,y4,43),(x5,y5,5503),(x68,y68,73),(x77,y77,47),(x81,y81,103)] x82 y82 17 = true := by decide +kernel
private theorem k82 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x82 y82 17 → False := by
  apply packed_sound C codebook 256 z82 factors [(x4,y4,43),(x5,y5,5503),(x68,y68,73),(x77,y77,47),(x81,y81,103)] ?_ x82 y82 17 c82
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact k4 C
  · exact k5 C
  · exact k68 C
  · exact k77 C
  · exact k81 C
private def x83 : List ℕ := []
private def y83 : List ℕ := [3,31,61]
private def z83 : ℕ := 136769451390005353237722827758118820607380528907860757583095874773115858497748245550349221686344320933721795642591062361922485399032363554124336133872265939172615880071465357091747465232791078683042146095062778894654740470184997842062141913627615268248819963847052033585389842520103595040244023907063584760332015645699433164502391745813102128840621120765773688502410239187712289840350310900474090358450861389699762712363327667685266928711380541766584935912756501920695595781847228113189646133561717014080479733340404930415802937989935145643561834208512550722455332959857373682313514053539615824146930201193428273905261608495397089807047377116307051888700565264590131642852506679426496550764715239215816615966571375936261478318194220569676269799727314008733450816560533597547567560192919383979934492912501885372396345061658510148628227636795001974708686886566710015445407671457128265823359464615225345007620843183890027865872439690857871094741101487044857621539947293538260059843718698802635103907
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem c83 : packedCheck codebook 256 z83 factors [(x82,y82,17)] x83 y83 3 = true := by decide +kernel
private theorem k83 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x83 y83 3 → False := by
  apply packed_sound C codebook 256 z83 factors [(x82,y82,17)] ?_ x83 y83 3 c83
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact k82 C
theorem root_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P [] [3,31,61] 3 → False := k83 C
end Erdos1052GammaFastCoreEncoded4096

namespace Erdos1052Sole3FiveOddCertificate
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem forest_contradiction {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hExcluded : ∀ y ∈ ([3,31,61] : List ℕ), y ∉ P) : False := by
  apply Erdos1052GammaFastCoreEncoded4096.root_kill C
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
