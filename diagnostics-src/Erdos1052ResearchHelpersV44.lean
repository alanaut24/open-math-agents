import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/- V21: only the endpoint dependencies, exact odd-seven normalization and
exact-equivalent fast providers. No large search certificate is included. -/
set_option maxHeartbeats 0
set_option maxRecDepth 4096

/- BEGIN Sole3FiveOddCertificateUnchecked.lean -/
/-!
Unchecked deterministic finite-search certificate for the virtual 3^4 ledger
after cancellation of {31, 61} in the sole repeated-3^5 branch with odd a.
The residual target weight is 243/128, with binary exponent at least 128.

The checker and its soundness proof adapt @gregplumbly's PR #41247, itself
based on @aroth01's checker and @adammcarter's merged path/tail bounds.
The explicit proper-divisor ledger and gcd accelerator certify composites;
no primality oracle or untrusted computation enters the Lean proof.
GitHub Lean checking remains required; no local Lean was downloaded.
-/

namespace Erdos1052Sole3FiveOddCertificate

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
   B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)

/-- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- A numerical accelerator only: every accepted gcd is checked as a proper divisor. -/
def witnessProduct : ℕ := 833450702861953100739507138825147189945977520027029883932601316955484487622935519777002198987294400159355637082599129309768323023359208331191022971315287575026611249584784748612203820184159224881411482828504535769218565426923871219612323416626640299936238308357971712406893198559533100534453809036597279609649811586362950405873160702776005283719476414706879579933569308062764952855682972631975070083807021245693378048493884700345362123084533135468183001278048360548317078927795339772962068922833779183735513373145430926028113702996844622194189355731020742924554232704488647063913937194639239904481892505271956283651615841620633529747072189830636578254153806535819009783986316895498627125163081158986872332060195142572452888410737351704638932689727882902409797890388804377961129114320771498519243607946627616978144059694712278378709914997923536587260342973301891530726718099151651594743785893906652420847513925545419379333860066717353341627446479904771875873277508946681015995511267240984209403870496971906848299185534930524187000904377307746006187848686251343996431051497693633370443055055724787173198947177798256307919332802276123260889390747686230642750595640024918695888374012458365109045747041518580080721627753646383508356873491048843135030714457857836810936280747506081797371373654124808523052771272767083711623194815614430798425820393260027273878914456067352300142757608812026206215710837737360785260764675826318173450828100494125754695538688939175525271057286377529465609858583826308774316381009766631738484045743270998481310089111997044513808734744680438282335431905718159595065523814990541491882178277609197067176449260544023741332718042681603784047929191833172076621563487885354871358323048786757542928836512410283418328984267652254270088588527051891301070162604388693055908228468298328664312641105048435508031248152008208153218159249394321562960896953089657222766604930939053531012389621143238383064494023215322106804254976355476453020463109661458622909243615280318125046841271017477238973099792537696811017077784070760985585754939287764699948901627230193765115174207030592195084391270398735034811585865964536015596072972801132858601790772260444546294886670318415138863265797947921324011734996418381342168580146691558947901163942997881073506120704766566820781432504002518387658566732235855676880642461245710307939338312864039071550885427364151908567185863961664748750565930099971658097243160451535107302787330720332537750154140008481155045476726840012029270780459286053710944271159471522818550444982016428189573197353329904495721673934473410663715212523344979889594292936343323822568308696083521152262263318309242372526956088692207999790998143203973124660931243987554411817686124193159488235492770887808621343689164810011776059072016484282484388257751797286865094525096128287310591128243972999718518641429601782807304634448926395756434333241391138607417868681175649162091446742974557246127773060851845523496062433282146191217463858930326663171537425507995673830919123718187592729547482679934601986230062714933484609641335627330198096526126952103531241487631456247814698553356438636593829329145560599360438725812005333355261230994046128774685357588555949119011826527591271149750445093607013668288800731313585269675391758724107107625005007238002141819281495829998170015

/-- Cheap factors handle common composites; gcd avoids scanning all factors on primes. -/
def hasFactor (F : List ℕ) (v : ℕ) : Bool :=
  (F.take 8).any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) ||
    (let g := Nat.gcd v witnessProduct
     if g = 1 then false
     else if 1 < g ∧ g < v then true
     else F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0))

private theorem any_factor_sound {F : List ℕ} {v : ℕ}
    (h : F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) = true) :
    ∃ f : ℕ, 1 < f ∧ f < v ∧ f ∣ v := by
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨f, _, ⟨hf1, hfv⟩, hmod⟩ := h
  exact ⟨f, hf1, hfv, Nat.dvd_of_mod_eq_zero hmod⟩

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

/-- A candidate `v` is harmless: above the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    hasFactor F v

/-- The window check: for `d` a product of distinct open members of `X` and `3 ^ j` allowed by the ledger, the
only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)` is harmless. -/
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProds (opens X)).all (fun d => (List.range 5).all (fun j =>
      (3 ^ j * succProd X) % 3 ^ 5 == 0 || decide (N < 3 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide (2 * 243 * X.prod ≤ 256 * succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (3 ^ 1 * succProd X) % 3 ^ 5 == 0 then 0
  else if (3 ^ 2 * succProd X) % 3 ^ 5 == 0 then 1
  else if (3 ^ 3 * succProd X) % 3 ^ 5 == 0 then 2
  else if (3 ^ 4 * succProd X) % 3 ^ 5 == 0 then 3 else 4

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 128 + 1) * 256 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 128 * 243 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 256 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)
  hm : 128 ≤ m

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

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 5 ∣ 3 ^ a * s) : 3 ^ 5 ∣ 3 ^ b * s :=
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
/- END Sole3FiveOddCertificateUnchecked.lean -/

/- BEGIN GammaBoundedSubproductsUnchecked.lean -/
namespace Erdos1052Sole3FiveOddCertificate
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


end Erdos1052Sole3FiveOddCertificate
/- END GammaBoundedSubproductsUnchecked.lean -/

/- BEGIN KnownMersenneFloorUnchecked.lean -/
/-! Exact lower bounds for Mersenne primes. Only explicit proper divisors
exclude exponents below89; supported exponents need no primality claim. -/
namespace Erdos1052KnownMersenneFloor

private theorem composite_of_factor {q f : ℕ}
    (hf : 1 < f) (hfq : f < q) (hd : f ∣ q) : ¬ q.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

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

theorem floor_le_max (N : ℕ) : knownFloor N ≤ 618970019642690137449562111 := by
  unfold knownFloor
  split_ifs <;> norm_num

theorem floor_ge_four (N : ℕ) : 4 ≤ knownFloor N := by
  unfold knownFloor
  split_ifs <;> norm_num

theorem floor_le_supported (N q : ℕ)
    (hq : q ∈ ([7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951, 618970019642690137449562111] : List ℕ)) (hNq : N ≤ q) : knownFloor N ≤ q := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold knownFloor; split_ifs <;> omega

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

def supportedPrimes : List ℕ :=
  [7,31,127,8191,131071,524287,2147483647,2305843009213693951]

def floorAvoidOk (X Y : List ℕ) (N M : ℕ) : Bool :=
  decide (M ≤ 618970019642690137449562111) &&
    supportedPrimes.all (fun q =>
      decide (q < N) || decide (M ≤ q) || decide (q ∈ X) || decide (q ∈ Y))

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
/- END KnownMersenneFloorUnchecked.lean -/

/- BEGIN SupportedMersenneProductUnchecked.lean -/
/-! A finite supported-Mersenne product followed by the tail from 2^89-1.
Append after KnownMersenneFloorUnchecked. The split/product argument follows
the project's accepted mersenne_bound; the finite list is supplied by the
independently checked explicit factor certificates in KnownMersenneFloor. -/
namespace Erdos1052SupportedMersenneProduct
open scoped BigOperators
open Erdos1052KnownMersenneFloor (supportedPrimes mersenne_alternatives)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (tail_bound)

def cutoff : ℕ := 618970019642690137449562111
def weight (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)
def survivors (X Y : List ℕ) (N : ℕ) : Finset ℕ :=
  supportedPrimes.toFinset.filter (fun q => N ≤ q ∧ q ∉ X ∧ q ∉ Y)

theorem supported_ge (q : ℕ) (hq : q ∈ supportedPrimes) : 7 ≤ q := by
  simp only [supportedPrimes, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem survivor_ge {X Y : List ℕ} {N q : ℕ} (hq : q ∈ survivors X Y N) : 7 ≤ q :=
  supported_ge q (List.mem_toFinset.mp (Finset.mem_filter.mp hq).1)

theorem one_le_weight {q : ℕ} (hq : 2 ≤ q) : (1 : ℚ) ≤ weight q := by
  have hqQ : (2 : ℚ) ≤ q := by exact_mod_cast hq
  unfold weight
  rw [le_div_iff₀ (by linarith)]
  linarith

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
/- END SupportedMersenneProductUnchecked.lean -/

/- BEGIN IteratedConsumerPotentialUnchecked.lean -/
/-! Iterated finite consumer potentials, following Dolcruz's depth-three
weights in project notes237767 and238343–238345. The list and far floor are
parameters: a concrete checker separately certifies that every real consumer
is on the list or beyond the floor. No primality filter is trusted here. -/
namespace Erdos1052IteratedConsumerPotential
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound B_step B_anti one_add_le_B)

def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
def A (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

def peak (base : ℚ) (f : ℕ → ℚ) : List ℕ → ℚ
  | [] => base
  | q :: qs => max (f q) (peak base f qs)

theorem base_le_peak (base : ℚ) (f : ℕ → ℚ) (xs : List ℕ) :
    base ≤ peak base f xs := by
  induction xs with
  | nil => exact le_rfl
  | cons q qs ih => exact ih.trans (le_max_right _ _)

theorem mem_le_peak {base : ℚ} {f : ℕ → ℚ} {xs : List ℕ} {q : ℕ}
    (hq : q ∈ xs) : f q ≤ peak base f xs := by
  induction xs with
  | nil => simp at hq
  | cons p ps ih =>
    rcases List.mem_cons.mp hq with rfl | hp
    · exact le_max_left _ _
    · exact (ih hp).trans (le_max_right _ _)

theorem peak_le {base bound : ℚ} {f : ℕ → ℚ} {xs : List ℕ}
    (hb : base ≤ bound) (hf : ∀ q ∈ xs, f q ≤ bound) :
    peak base f xs ≤ bound := by
  induction xs with
  | nil => exact hb
  | cons q qs ih =>
    exact max_le (hf q List.mem_cons_self)
      (ih (fun p hp => hf p (List.mem_cons_of_mem _ hp)))

theorem peak_mono {base : ℚ} {f g : ℕ → ℚ} {xs : List ℕ}
    (hfg : ∀ q ∈ xs, f q ≤ g q) : peak base f xs ≤ peak base g xs := by
  induction xs with
  | nil => exact le_rfl
  | cons q qs ih =>
    exact max_le_max (hfg q List.mem_cons_self)
      (ih (fun p hp => hfg p (List.mem_cons_of_mem _ hp)))

def weight (children : ℕ → List ℕ) (floor : ℕ → ℕ) : ℕ → ℕ → ℚ
  | 0, p => B p
  | d + 1, p => A p * peak (B (floor p)) (weight children floor d) (children p)

section Bounds
variable {children : ℕ → List ℕ} {floor : ℕ → ℕ}

theorem weight_le_B
    (hfloor : ∀ p, 2 ≤ p → 2 * p ≤ floor p + 1)
    (hchildren : ∀ p, 2 ≤ p → ∀ q ∈ children p, 2 * p ≤ q + 1)
    (d : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    weight children floor d p ≤ B p := by
  induction d generalizing p with
  | zero => exact le_rfl
  | succ d ih =>
    have hr : 2 ≤ 2 * p - 1 := by omega
    have hb : peak (B (floor p)) (weight children floor d) (children p) ≤
        B (2 * p - 1) := by
      apply peak_le
      · exact B_anti hr (by have := hfloor p hp; omega)
      · intro q hq
        have hg := hchildren p hp q hq
        exact (ih (by omega : 2 ≤ q)).trans (B_anti hr (by omega))
    exact (mul_le_mul_of_nonneg_left hb (by unfold A; positivity : (0 : ℚ) ≤ A p)).trans
      (B_step hp (by omega : 2 * p ≤ (2 * p - 1) + 1))

theorem A_le_weight
    (hfloor : ∀ p, 2 ≤ p → 2 * p ≤ floor p + 1) (d : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    A p ≤ weight children floor d p := by
  cases d with
  | zero => exact one_add_le_B hp
  | succ d =>
    have hf : 2 ≤ floor p := by have := hfloor p hp; omega
    have hfq : (2 : ℚ) ≤ floor p := by exact_mod_cast hf
    have hB : (1 : ℚ) ≤ B (floor p) := by
      unfold B
      rw [le_div_iff₀ (by linarith)]
      linarith
    exact le_mul_of_one_le_right (by unfold A; positivity)
      (hB.trans (base_le_peak _ _ _))

theorem weight_decreases
    (hfloor : ∀ p, 2 ≤ p → 2 * p ≤ floor p + 1)
    (hchildren : ∀ p, 2 ≤ p → ∀ q ∈ children p, 2 * p ≤ q + 1)
    (d : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    weight children floor (d + 1) p ≤ weight children floor d p := by
  induction d generalizing p with
  | zero => exact weight_le_B hfloor hchildren 1 hp
  | succ d ih =>
    apply mul_le_mul_of_nonneg_left _ (by unfold A; positivity : (0 : ℚ) ≤ A p)
    apply peak_mono
    intro q hq
    have hg := hchildren p hp q hq
    exact ih (by omega)

theorem weight_step
    (hfloor : ∀ p, 2 ≤ p → 2 * p ≤ floor p + 1)
    (hchildren : ∀ p, 2 ≤ p → ∀ q ∈ children p, 2 * p ≤ q + 1)
    (d : ℕ) {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hg : 2 * p ≤ q + 1) (hcover : q ∈ children p ∨ floor p ≤ q) :
    A p * weight children floor d q ≤ weight children floor d p := by
  cases d with
  | zero => exact B_step hp hg
  | succ d =>
    apply mul_le_mul_of_nonneg_left _ (by unfold A; positivity : (0 : ℚ) ≤ A p)
    rcases hcover with hsmall | hlarge
    · exact (weight_decreases hfloor hchildren d hq).trans (mem_le_peak hsmall)
    · have hf : 2 ≤ floor p := by have := hfloor p hp; omega
      exact ((weight_le_B hfloor hchildren (d + 1) hq).trans
        (B_anti hf hlarge)).trans (base_le_peak _ _ _)

theorem iterated_path_bound
    (hfloor : ∀ p, 2 ≤ p → 2 * p ≤ floor p + 1)
    (hchildren : ∀ p, 2 ≤ p → ∀ q ∈ children p, 2 * p ≤ q + 1)
    (d : ℕ) (g : ℕ → ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 2 ≤ p)
    (hcover : ∀ p ∈ P, g p ∈ P → p ∈ children (g p) ∨ floor (g p) ≤ p)
    (hinj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') :
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      ∏ q ∈ P.filter (fun q => g q ∉ P), weight children floor d q := by
  have hgrowth : ∀ p ∈ P, g p ∈ P → 2 * g p ≤ p + 1 := by
    intro p hp hg
    rcases hcover p hp hg with hsmall | hlarge
    · exact hchildren (g p) (hP _ hg) p hsmall
    · have := hfloor (g p) (hP _ hg)
      omega
  refine path_bound g (weight children floor d) P.card P rfl
    (fun p hp => by have := hP p hp; omega) ?_ hinj
    (fun p hp => A_le_weight hfloor d (hP p hp)) ?_
  · intro p hp hg
    have := hP (g p) hg
    have := hgrowth p hp hg
    omega
  · intro p hp hg
    exact weight_step hfloor hchildren d (hP _ hg) (hP p hp)
      (hgrowth p hp hg) (hcover p hp hg)

end Bounds
end Erdos1052IteratedConsumerPotential
/- END IteratedConsumerPotentialUnchecked.lean -/

/- BEGIN FiniteConsumerChildrenUnchecked.lean -/
/-! Concrete finite consumer coverage for Dolcruz's depth-three path weights.
Every real prime must pass `primePass`; composite rejection is certified elsewhere.
The forbidden labels are prohibited only at non-root path vertices, so labels
already consumed by the path's first endpoint may legitimately be forbidden.
Append after IteratedConsumerPotentialUnchecked.lean. -/
namespace Erdos1052FiniteConsumerChildren
open scoped BigOperators

def multipliers (primePass : ℕ → Bool) (bad : List ℕ) (c : ℕ) : List ℕ :=
  (List.range 30).filter fun m =>
    decide (2 ≤ m) && decide (m % 2 = 0) && primePass (m * c - 1) &&
      decide (¬ c ∣ m) && bad.all (fun v => decide (¬ v ∣ m))

def children (primePass : ℕ → Bool) (bad : List ℕ) (c : ℕ) : List ℕ :=
  (multipliers primePass bad c).map (fun m => m * c - 1)

def farFloor (c : ℕ) : ℕ := 30 * c - 1

theorem mem_multipliers {primePass : ℕ → Bool} {bad : List ℕ} {c m : ℕ} :
    m ∈ multipliers primePass bad c ↔ m < 30 ∧ 2 ≤ m ∧ m % 2 = 0 ∧
      primePass (m * c - 1) = true ∧ ¬ c ∣ m ∧ ∀ v ∈ bad, ¬ v ∣ m := by
  simp only [multipliers, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  tauto

theorem far_growth (c : ℕ) (hc : 2 ≤ c) : 2 * c ≤ farFloor c + 1 := by
  unfold farFloor
  omega

theorem children_growth (primePass : ℕ → Bool) (bad : List ℕ)
    (c : ℕ) (hc : 2 ≤ c) : ∀ p ∈ children primePass bad c, 2 * c ≤ p + 1 := by
  intro p hp
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
  have hm2 := (mem_multipliers.mp hm).2.1
  have hh := Nat.mul_le_mul_right c hm2
  omega

theorem consumer_covered {primePass : ℕ → Bool} {bad : List ℕ} {c p : ℕ}
    (hprime : ∀ q, q.Prime → primePass q = true)
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hbad : ∀ v ∈ bad, ¬ v ∣ p + 1) :
    p ∈ children primePass bad c ∨ farFloor c ≤ p := by
  obtain ⟨m, hm⟩ := hd
  have hm' : p + 1 = m * c := hm.trans (mul_comm c m)
  have hmpos : 0 < m := by
    by_contra hn
    have hm0 : m = 0 := by omega
    rw [hm0, zero_mul] at hm'
    omega
  have hcodd : c % 2 = 1 := hc.eq_two_or_odd.resolve_left hc2
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hmod : (m * c) % 2 = 0 := by rw [← hm']; omega
  rw [Nat.mul_mod, hcodd, mul_one, Nat.mod_mod] at hmod
  have hm2 : 2 ≤ m := by omega
  have hmc : ¬ c ∣ m := by
    intro hcm
    obtain ⟨t, ht⟩ := hcm
    apply hsq
    refine ⟨t, ?_⟩
    rw [hm, ht]
    ring
  have hmbad : ∀ v ∈ bad, ¬ v ∣ m := by
    intro v hv hvm
    exact hbad v hv (by rw [hm']; exact hvm.mul_right c)
  by_cases hm30 : m < 30
  · left
    have hpEq : m * c - 1 = p := by omega
    apply List.mem_map.mpr
    refine ⟨m, mem_multipliers.mpr ⟨hm30, hm2, hmod, ?_, hmc, hmbad⟩, hpEq⟩
    rw [hpEq]
    exact hprime p hp
  · right
    have hmge : 30 ≤ m := by omega
    have hh := Nat.mul_le_mul_right c hmge
    unfold farFloor
    omega

/-- The concrete finite lists give a valid path potential at every depth.
The squarefree and forbidden-label conditions apply only to actual edges. -/
theorem finite_path_bound (primePass : ℕ → Bool) (bad : List ℕ)
    (hprime : ∀ q, q.Prime → primePass q = true)
    (depth : ℕ) (g : ℕ → ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hdiv : ∀ p ∈ P, g p ∈ P → g p ∣ p + 1)
    (hsq : ∀ p ∈ P, g p ∈ P → ¬ g p * g p ∣ p + 1)
    (hbad : ∀ p ∈ P, g p ∈ P → ∀ v ∈ bad, ¬ v ∣ p + 1)
    (hinj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') :
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      ∏ q ∈ P.filter (fun q => g q ∉ P),
        Erdos1052IteratedConsumerPotential.weight (children primePass bad) farFloor depth q := by
  apply Erdos1052IteratedConsumerPotential.iterated_path_bound
    far_growth (children_growth primePass bad) depth g P
    (fun p hp => (hP p hp).1.two_le) ?_ hinj
  intro p hp hg
  exact consumer_covered hprime (hP _ hg).1 (hP _ hg).2
    (hP p hp).1 (hP p hp).2 (hdiv p hp hg) (hsq p hp hg) (hbad p hp hg)

end Erdos1052FiniteConsumerChildren
/- END FiniteConsumerChildrenUnchecked.lean -/

/- BEGIN EndpointFermatAdmitUnchecked.lean -/
/-! A prime-preserving Fermat filter for Dolcruz's endpoint replay.
The eight-bit modular exponentiation and its proof adapt @MechaNuggan's
PR43676, commit6785e67d58e1454cd576fadbf0040ae36d875644. The set of twelve
bases is the exact set in Dolcruz's shared Python source. Above2^128 the
filter conservatively keeps every candidate. No primality oracle is used. -/
namespace Erdos1052EndpointFermatAdmit

def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ),
    e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by rw [pow_zero] at h; omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by rw [pow_succ] at h; omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

def bases : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

theorem bases_prime : ∀ b ∈ bases, b.Prime := by decide

def primePass (p : ℕ) : Bool :=
  Nat.ble 2 p &&
    (if p < 256 ^ 16 then
      bases.all (fun b => Nat.beq p b ||
        (Nat.beq (Nat.gcd b p) 1 && Nat.beq (powMod p 16 b (p - 1)) (1 % p)))
    else true)

theorem prime_admitted (p : ℕ) (hp : p.Prime) : primePass p = true := by
  unfold primePass
  rw [Bool.and_eq_true, Nat.ble_eq]
  refine ⟨hp.two_le, ?_⟩
  split_ifs with hbound
  · rw [List.all_eq_true]
    intro b hb
    rw [Bool.or_eq_true]
    by_cases he : p = b
    · exact Or.inl (Nat.beq_eq.mpr he)
    · right
      have hcop : Nat.Coprime b p :=
        (Nat.coprime_primes (bases_prime b hb) hp).mpr (Ne.symm he)
      have hfermat := Nat.ModEq.pow_totient hcop
      rw [Nat.totient_prime hp] at hfermat
      rw [Bool.and_eq_true]
      refine ⟨Nat.beq_eq.mpr hcop, ?_⟩
      rw [powMod_eq p 16 b (p - 1) (by omega)]
      exact Nat.beq_eq.mpr hfermat
  · rfl

theorem rejected_not_prime {p : ℕ} (h : primePass p = false) : ¬ p.Prime := by
  intro hp
  have hh := prime_admitted p hp
  rw [h] at hh
  contradiction

end Erdos1052EndpointFermatAdmit
/- END EndpointFermatAdmitUnchecked.lean -/

/- BEGIN EndpointFermatFastUnchecked.lean -/
/-! Reorder the existing twelve-base Fermat filter so every cheap gcd test
runs before any modular exponentiation. This is exactly equivalent even on
composites; no new primality claim or finite witness table is involved. -/
namespace Erdos1052EndpointFermatFast
open Erdos1052EndpointFermatAdmit (bases powMod)

def primePass (p : ℕ) : Bool :=
  Nat.ble 2 p &&
    (if p < 256 ^ 16 then
      bases.all (fun b => Nat.beq p b || Nat.beq (Nat.gcd b p) 1) &&
      bases.all (fun b => Nat.beq p b || Nat.beq (powMod p 16 b (p - 1)) (1 % p))
    else true)

theorem primePass_eq (p : ℕ) :
    primePass p = Erdos1052EndpointFermatAdmit.primePass p := by
  by_cases hbound : p < 256 ^ 16
  · apply Bool.eq_iff_iff.mpr
    simp only [primePass, Erdos1052EndpointFermatAdmit.primePass, if_pos hbound,
      Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true]
    constructor
    · rintro ⟨h2, hg, hp⟩
      refine ⟨h2, ?_⟩
      intro b hb
      rcases hg b hb with he | hg
      · exact Or.inl he
      · rcases hp b hb with he | hp
        · exact Or.inl he
        · exact Or.inr ⟨hg, hp⟩
    · rintro ⟨h2, h⟩
      refine ⟨h2, ?_, ?_⟩
      · intro b hb
        rcases h b hb with he | hh
        · exact Or.inl he
        · exact Or.inr hh.1
      · intro b hb
        rcases h b hb with he | hh
        · exact Or.inl he
        · exact Or.inr hh.2
  · simp only [primePass, Erdos1052EndpointFermatAdmit.primePass, if_neg hbound]

theorem prime_admitted (p : ℕ) (hp : p.Prime) : primePass p = true := by
  rw [primePass_eq]
  exact Erdos1052EndpointFermatAdmit.prime_admitted p hp

theorem rejected_not_prime {p : ℕ} (h : primePass p = false) : ¬ p.Prime := by
  rw [primePass_eq] at h
  exact Erdos1052EndpointFermatAdmit.rejected_not_prime h

end Erdos1052EndpointFermatFast
/- END EndpointFermatFastUnchecked.lean -/

/- BEGIN EndpointFermatFewBasesUnchecked.lean -/
/-! Retaining fewer Fermat tests preserves every prime. Any additional
pseudoprime stays in the options and must be covered by the finite search.
All twelve cheap gcd checks remain. This module makes no claim that the
weaker filters have the same values as the original twelve-base filter. -/
namespace Erdos1052EndpointFermatFewBases
open Erdos1052EndpointFermatAdmit (bases powMod)

def primePassUsing (tests : List ℕ) (p : ℕ) : Bool :=
  Nat.ble 2 p &&
    (if p < 256 ^ 16 then
      bases.all (fun b => Nat.beq p b || Nat.beq (Nat.gcd b p) 1) &&
      tests.all (fun b => Nat.beq p b || Nat.beq (powMod p 16 b (p - 1)) (1 % p))
    else true)

theorem prime_admitted_using (tests : List ℕ)
    (hsub : ∀ b ∈ tests, b ∈ bases) (p : ℕ) (hp : p.Prime) :
    primePassUsing tests p = true := by
  unfold primePassUsing
  rw [Bool.and_eq_true, Nat.ble_eq]
  refine ⟨hp.two_le, ?_⟩
  split_ifs with hbound
  · have hh := Erdos1052EndpointFermatFast.prime_admitted p hp
    simp only [Erdos1052EndpointFermatFast.primePass, if_pos hbound,
      Bool.and_eq_true] at hh
    rw [Bool.and_eq_true]
    refine ⟨hh.2.1, ?_⟩
    rw [List.all_eq_true]
    intro b hb
    exact List.all_eq_true.mp hh.2.2 b (hsub b hb)
  · rfl

def primePassTwo (p : ℕ) : Bool := primePassUsing [2] p

def primePassTwoThree (p : ℕ) : Bool := primePassUsing [2,3] p

theorem prime_admitted_two (p : ℕ) (hp : p.Prime) : primePassTwo p = true :=
  prime_admitted_using [2] (by simp [bases]) p hp

theorem prime_admitted_two_three (p : ℕ) (hp : p.Prime) : primePassTwoThree p = true :=
  prime_admitted_using [2,3] (by simp [bases]) p hp

end Erdos1052EndpointFermatFewBases
/- END EndpointFermatFewBasesUnchecked.lean -/

/- BEGIN EndpointSpentLabelsUnchecked.lean -/
/-! Ordinary-source reasons for the forbidden multipliers in Dolcruz's
endpoint potential. These use only closure/uniqueness and the prefix state;
the binary balance and the particular ternary budget are not assumed. -/
namespace Erdos1052EndpointSpentLabels

/-- A source below the next-prime threshold that is absent from the available
label list cannot divide an unknown successor. `hopen` is the available-label
invariant for the prefix. -/
theorem unavailable_source {P : Finset ℕ} {X F : List ℕ} {N c q : ℕ}
    (hXP : ∀ x ∈ X, x ∈ P)
    (hprefix : ∀ x ∈ P, x < N → x ∈ X)
    (hclosure : ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hunique : ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (hopen : c ∈ X → (∀ x ∈ X, ¬ c ∣ x + 1) → c ∈ F)
    (hcN : c < N) (hcF : c ∉ F) (hq : q ∈ P) (hqX : q ∉ X) :
    ¬ c ∣ q + 1 := by
  intro hd
  have hcX := hprefix c (hclosure q hq hd) hcN
  apply hcF
  apply hopen hcX
  intro x hx hdx
  have he := hunique q hq x (hXP x hx) hd hdx
  exact hqX (he.symm ▸ hx)

theorem absent_source {P : Finset ℕ} {c q : ℕ}
    (hclosure : ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hcP : c ∉ P) (hq : q ∈ P) : ¬ c ∣ q + 1 :=
  fun hd => hcP (hclosure q hq hd)

/-- A label used by the endpoint cannot reappear in any later vertex of its
path, or in a different path. -/
theorem endpoint_spent_source {P : Finset ℕ} {c p q : ℕ}
    (hunique : ∀ x ∈ P, ∀ y ∈ P, c ∣ x + 1 → c ∣ y + 1 → x = y)
    (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q) (hused : c ∣ p + 1) :
    ¬ c ∣ q + 1 := fun hd => hpq (hunique p hp q hq hused hd)

end Erdos1052EndpointSpentLabels
/- END EndpointSpentLabelsUnchecked.lean -/

/- BEGIN EndpointPackingUnchecked.lean -/
/- Credit: Dolcruz, project note238105. Abstract endpoint packing and normalization.
The local copy preserves the stated argument and uses a sequenced field_simp
tail so a solved arithmetic goal does not trigger an extra tactic error. -/

namespace EndpointPacking

structure Endpoint where
  used : Finset ℕ
  threes : ℕ
  value : ℚ
  nonneg : 0 ≤ value

def fits (e : Endpoint) (F : Finset ℕ) (b : ℕ) : Prop := e.used ⊆ F ∧ e.threes ≤ b

instance (e : Endpoint) (F : Finset ℕ) (b : ℕ) : Decidable (fits e F b) := by
  unfold fits
  infer_instance

/-- The tail product may still use all the labels and ternary factors left after the selection. -/
def valid (w tail : ℚ) : List Endpoint → Finset ℕ → ℕ → Prop
  | [], F, b => tail ≤ w^(F.card+b)
  | e::es, F, b => fits e F b ∧ valid w tail es (F \ e.used) (b-e.threes)

/-- Direct packing bound, retaining the common far-tail factor. -/
def bound (w : ℚ) : List Endpoint → Finset ℕ → ℕ → ℚ
  | [], F, b => w^(F.card+b)
  | e::es, F, b => max (bound w es F b) (if fits e F b then
      e.value * bound w es (F \ e.used) (b-e.threes) else 0)

theorem covers {w tail : ℚ} {sel all : List Endpoint} (h : sel.Sublist all)
    {F : Finset ℕ} {b : ℕ} (hv : valid w tail sel F b) :
    (sel.map Endpoint.value).prod * tail ≤ bound w all F b := by
  induction h generalizing F b with
  | slnil => simpa [bound,valid] using hv
  | cons a _ ih => exact (ih hv).trans (le_max_left _ _)
  | @cons_cons l₁ l₂ a sub ih =>
    obtain ⟨fit,rest⟩ := hv
    simp only [List.map_cons,List.prod_cons,mul_assoc,bound,if_pos fit]
    exact (mul_le_mul_of_nonneg_left (ih rest) a.nonneg).trans (le_max_right _ _)

/-- Normalize each short endpoint by the corresponding number of far-tail resources. -/
def gains (w : ℚ) : List Endpoint → Finset ℕ → ℕ → ℚ
  | [], _, _ => 1
  | e::es, F, b => max (gains w es F b) (if fits e F b then
      (e.value / w^(e.used.card+e.threes)) * gains w es (F \ e.used) (b-e.threes) else 0)

theorem normalized {w : ℚ} (hw : 0 < w) (es : List Endpoint) (F : Finset ℕ) (b : ℕ) :
    bound w es F b = w^(F.card+b) * gains w es F b := by
  induction es generalizing F b with
  | nil => simp [bound,gains]
  | cons e es ih =>
    simp only [bound,gains]
    rw [mul_max_of_nonneg _ _ (by positivity), ih F b]
    congr 1
    by_cases h : fits e F b
    · simp only [if_pos h]
      have hcard := Finset.card_sdiff_of_subset h.1
      have hle := Finset.card_le_card h.1
      have he := h.2
      have hpow : F.card+b = ((F \ e.used).card + (b-e.threes)) + (e.used.card+e.threes) := by omega
      rw [ih, hpow, pow_add]
      have hp : w^(e.used.card+e.threes) ≠ 0 := by positivity
      field_simp <;> simp only [pow_add] <;> ring
    · simp [h]

end EndpointPacking
/- END EndpointPackingUnchecked.lean -/

/- BEGIN EndpointPackingResourcesUnchecked.lean -/
/- Resource bridge for Dolcruz's endpoint packing bound (note238105).
Append after EndpointPackingUnchecked. No finite computation is trusted here. -/
namespace EndpointPacking

def charge : List Endpoint → ℕ
  | [] => 0
  | e :: es => e.threes + charge es

def labelCount : List Endpoint → ℕ
  | [] => 0
  | e :: es => e.used.card + labelCount es

def remaining : List Endpoint → Finset ℕ → Finset ℕ
  | [], F => F
  | e :: es, F => remaining es (F \ e.used)

theorem tail_subsets {e : Endpoint} {es : List Endpoint} {F : Finset ℕ}
    (hs : ∀ a ∈ e :: es, a.used ⊆ F)
    (hd : (e :: es).Pairwise (fun a b => Disjoint a.used b.used)) :
    ∀ a ∈ es, a.used ⊆ F \ e.used := by
  intro a ha x hx
  refine Finset.mem_sdiff.mpr ⟨hs a (List.mem_cons_of_mem _ ha) hx, ?_⟩
  intro hxe
  exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hd).1 a ha) hxe hx

theorem remaining_card {es : List Endpoint} {F : Finset ℕ}
    (hs : ∀ e ∈ es, e.used ⊆ F)
    (hd : es.Pairwise (fun a b => Disjoint a.used b.used)) :
    (remaining es F).card + labelCount es = F.card := by
  induction es generalizing F with
  | nil => simp [remaining, labelCount]
  | cons e es ih =>
    have he : e.used ⊆ F := hs e List.mem_cons_self
    have ht := ih (tail_subsets hs hd) (List.pairwise_cons.mp hd).2
    have hc := Finset.card_sdiff_of_subset he
    have hle := Finset.card_le_card he
    simp only [remaining, labelCount]
    omega

theorem valid_of_resources {w tail : ℚ} {es : List Endpoint} {F : Finset ℕ} {b : ℕ}
    (hs : ∀ e ∈ es, e.used ⊆ F)
    (hd : es.Pairwise (fun a b => Disjoint a.used b.used))
    (hb : charge es ≤ b)
    (ht : tail ≤ w ^ ((remaining es F).card + (b - charge es))) :
    valid w tail es F b := by
  induction es generalizing F b with
  | nil => simpa [valid, remaining, charge] using ht
  | cons e es ih =>
    have hb' : e.threes + charge es ≤ b := hb
    have hrest : charge es ≤ b - e.threes := by omega
    have hdiff : b - (e.threes + charge es) = (b - e.threes) - charge es := by omega
    refine ⟨⟨hs e List.mem_cons_self, by omega⟩, ?_⟩
    apply ih (tail_subsets hs hd) (List.pairwise_cons.mp hd).2 hrest
    simpa only [remaining, charge, hdiff] using ht

theorem valid_of_uniform_far {w tail : ℚ} {es : List Endpoint} {F : Finset ℕ} {b : ℕ}
    (hs : ∀ e ∈ es, e.used ⊆ F)
    (hd : es.Pairwise (fun a b => Disjoint a.used b.used))
    (hb : charge es ≤ b)
    (ht : tail ≤ w ^ (F.card + b - (labelCount es + charge es))) :
    valid w tail es F b := by
  apply valid_of_resources hs hd hb
  have hc := remaining_card hs hd
  have he : (remaining es F).card + (b - charge es) =
      F.card + b - (labelCount es + charge es) := by omega
  simpa only [he] using ht

theorem packed_resource_bound {w tail : ℚ} {sel all : List Endpoint}
    {F : Finset ℕ} {b : ℕ} (hw : 0 < w) (hsel : sel.Sublist all)
    (hs : ∀ e ∈ sel, e.used ⊆ F)
    (hd : sel.Pairwise (fun a b => Disjoint a.used b.used))
    (hb : charge sel ≤ b)
    (ht : tail ≤ w ^ (F.card + b - (labelCount sel + charge sel))) :
    (sel.map Endpoint.value).prod * tail ≤ w ^ (F.card + b) * gains w all F b := by
  rw [← normalized hw]
  exact covers hsel (valid_of_uniform_far hs hd hb ht)

end EndpointPacking
/- END EndpointPackingResourcesUnchecked.lean -/

/- BEGIN EndpointPackingSparseUnchecked.lean -/
/- Sparse executable counterpart to Dolcruz's EndpointPacking recurrence.
Selections with identical remaining labels and budget are merged by maximum.
No pruning or approximate comparison is used. Append after EndpointPacking. -/
namespace EndpointPacking

structure State where
  free : Finset ℕ
  left : ℕ
  score : ℚ

def StateLE (s t : State) : Prop :=
  t.free = s.free ∧ t.left = s.left ∧ s.score ≤ t.score
def Dominated (s : State) (states : List State) : Prop :=
  ∃ t ∈ states, StateLE s t

theorem stateLE_trans {a b c : State} (hab : StateLE a b) (hbc : StateLE b c) : StateLE a c :=
  ⟨hbc.1.trans hab.1, hbc.2.1.trans hab.2.1, hab.2.2.trans hbc.2.2⟩

def insert (s : State) : List State → List State
  | [] => [s]
  | t :: ts => if s.free = t.free ∧ s.left = t.left then
      { t with score := max s.score t.score } :: ts
    else t :: insert s ts

theorem insert_self (s : State) : ∀ states, Dominated s (insert s states)
  | [] => ⟨s, by simp [insert], rfl, rfl, le_rfl⟩
  | t :: ts => by
      by_cases hk : s.free = t.free ∧ s.left = t.left
      · refine ⟨{t with score := max s.score t.score}, ?_, hk.1.symm, hk.2.symm, le_max_left _ _⟩
        simp [insert, hk]
      · obtain ⟨u, hu, hsu⟩ := insert_self s ts
        exact ⟨u, by simp [insert, hk, hu], hsu⟩

theorem insert_preserves (s : State) : ∀ states, ∀ t ∈ states,
    Dominated t (insert s states)
  | [], _, h => by simp at h
  | u :: us, t, ht => by
      rcases List.mem_cons.mp ht with heq | ht
      · subst t
        by_cases hk : s.free = u.free ∧ s.left = u.left
        · exact ⟨{u with score := max s.score u.score}, by simp [insert, hk],
            rfl, rfl, le_max_right _ _⟩
        · exact ⟨u, by simp [insert, hk], rfl, rfl, le_rfl⟩
      · by_cases hk : s.free = u.free ∧ s.left = u.left
        · exact ⟨t, by simp [insert, hk, ht], rfl, rfl, le_rfl⟩
        · obtain ⟨v, hv, htv⟩ := insert_preserves s us t ht
          exact ⟨v, by simp [insert, hk, hv], htv⟩

def compress : List State → List State
  | [] => []
  | s :: states => insert s (compress states)

theorem compress_covers : ∀ states, ∀ s ∈ states, Dominated s (compress states)
  | [], _, h => by simp at h
  | t :: ts, s, hs => by
      rcases List.mem_cons.mp hs with heq | hs
      · subst s
        exact insert_self t (compress ts)
      · obtain ⟨u, hu, hsu⟩ := compress_covers ts s hs
        obtain ⟨v, hv, huv⟩ := insert_preserves t (compress ts) u hu
        exact ⟨v, hv, stateLE_trans hsu huv⟩

def gain (w : ℚ) (e : Endpoint) : ℚ := e.value / w ^ (e.used.card + e.threes)
def advance (w : ℚ) (e : Endpoint) (s : State) : State :=
  ⟨s.free \ e.used, s.left - e.threes, s.score * gain w e⟩

def step (w : ℚ) (e : Endpoint) (states : List State) : List State :=
  compress (states.flatMap (fun s =>
    s :: (if fits e s.free s.left then [advance w e s] else [])))

theorem step_keeps (w : ℚ) (e : Endpoint) {s : State} {states : List State}
    (hs : Dominated s states) : Dominated s (step w e states) := by
  obtain ⟨t, ht, hst⟩ := hs
  have hm : t ∈ states.flatMap (fun s =>
      s :: (if fits e s.free s.left then [advance w e s] else [])) :=
    List.mem_flatMap.mpr ⟨t, ht, by simp⟩
  obtain ⟨u, hu, htu⟩ := compress_covers _ t hm
  exact ⟨u, hu, stateLE_trans hst htu⟩

theorem step_takes {w : ℚ} (hw : 0 < w) (e : Endpoint)
    {s : State} {states : List State} (hs : Dominated s states)
    (hf : fits e s.free s.left) : Dominated (advance w e s) (step w e states) := by
  obtain ⟨t, ht, hst⟩ := hs
  have hft : fits e t.free t.left := by simpa only [hst.1, hst.2.1] using hf
  have hm : advance w e t ∈ states.flatMap (fun s =>
      s :: (if fits e s.free s.left then [advance w e s] else [])) :=
    List.mem_flatMap.mpr ⟨t, ht, by simp [hft]⟩
  obtain ⟨u, hu, htu⟩ := compress_covers _ (advance w e t) hm
  have hmono : StateLE (advance w e s) (advance w e t) := by
    refine ⟨by simp only [advance, hst.1], by simp only [advance, hst.2.1], ?_⟩
    exact mul_le_mul_of_nonneg_right hst.2.2 (div_nonneg e.nonneg (pow_nonneg hw.le _))
  exact ⟨u, hu, stateLE_trans hmono htu⟩

def run (w : ℚ) : List Endpoint → List State → List State
  | [], states => states
  | e :: es, states => run w es (step w e states)
def selected (w : ℚ) : List Endpoint → State → State
  | [], s => s
  | e :: es, s => selected w es (advance w e s)

theorem selected_score (w : ℚ) : ∀ sel s,
    (selected w sel s).score = s.score * (sel.map (gain w)).prod
  | [], s => by simp [selected]
  | e :: es, s => by
      rw [selected, selected_score]
      simp only [advance, List.map_cons, List.prod_cons, mul_assoc]

theorem run_covers {w tail : ℚ} (hw : 0 < w) {sel all : List Endpoint}
    (h : sel.Sublist all) {s : State} {states : List State}
    (hs : Dominated s states) (hv : valid w tail sel s.free s.left) :
    Dominated (selected w sel s) (run w all states) := by
  induction h generalizing s states with
  | slnil => exact hs
  | cons a sub ih => exact ih (step_keeps w a hs) hv
  | cons_cons a sub ih =>
      obtain ⟨fit, rest⟩ := hv
      exact ih (step_takes hw a hs fit) rest

def maximum : List State → ℚ
  | [] => 0
  | s :: states => max s.score (maximum states)

theorem score_le_maximum : ∀ states, ∀ s ∈ states, s.score ≤ maximum states
  | [], _, h => by simp at h
  | t :: ts, s, hs => by
      rcases List.mem_cons.mp hs with rfl | hs
      · exact le_max_left _ _
      · exact (score_le_maximum ts s hs).trans (le_max_right _ _)

def sparseGains (w : ℚ) (all : List Endpoint) (F : Finset ℕ) (b : ℕ) : ℚ :=
  maximum (run w all [⟨F,b,1⟩])

theorem sparse_selection {w tail : ℚ} (hw : 0 < w) {sel all : List Endpoint}
    (h : sel.Sublist all) {F : Finset ℕ} {b : ℕ} (hv : valid w tail sel F b) :
    (sel.map (gain w)).prod ≤ sparseGains w all F b := by
  have hi : Dominated (⟨F,b,1⟩ : State) [⟨F,b,1⟩] :=
    ⟨⟨F,b,1⟩, by simp, rfl, rfl, le_rfl⟩
  obtain ⟨t, ht, hst⟩ := run_covers hw h hi hv
  have hh := hst.2.2.trans (score_le_maximum _ t ht)
  simpa only [selected_score, one_mul, sparseGains] using hh

theorem selection_normalized {w tail : ℚ} (hw : 0 < w) :
    ∀ (sel : List Endpoint) (F : Finset ℕ) (b : ℕ), valid w tail sel F b →
      (sel.map Endpoint.value).prod * tail ≤
        w ^ (F.card + b) * (sel.map (gain w)).prod
  | [], F, b, hv => by simpa [valid] using hv
  | e :: es, F, b, hv => by
      obtain ⟨fit, rest⟩ := hv
      have ih := selection_normalized hw es (F \ e.used) (b - e.threes) rest
      have hh := mul_le_mul_of_nonneg_left ih e.nonneg
      have hcard := Finset.card_sdiff_of_subset fit.1
      have hle := Finset.card_le_card fit.1
      have hbudget := fit.2
      have hpow : F.card + b = ((F \ e.used).card + (b - e.threes)) +
          (e.used.card + e.threes) := by omega
      have he : e.value * (w ^ ((F \ e.used).card + (b - e.threes)) *
          (es.map (gain w)).prod) =
          w ^ (F.card + b) * (gain w e * (es.map (gain w)).prod) := by
        rw [hpow, pow_add]
        unfold gain
        have hp : w ^ (e.used.card + e.threes) ≠ 0 := by positivity
        field_simp [hp] <;> ring
      rw [he] at hh
      simpa only [List.map_cons, List.prod_cons, mul_assoc] using hh

def sparseBound (w : ℚ) (all : List Endpoint) (F : Finset ℕ) (b : ℕ) : ℚ :=
  w ^ (F.card + b) * sparseGains w all F b

theorem sparse_covers {w tail : ℚ} (hw : 0 < w) {sel all : List Endpoint}
    (h : sel.Sublist all) {F : Finset ℕ} {b : ℕ} (hv : valid w tail sel F b) :
    (sel.map Endpoint.value).prod * tail ≤ sparseBound w all F b :=
  (selection_normalized hw sel F b hv).trans
    (mul_le_mul_of_nonneg_left (sparse_selection hw h hv) (pow_nonneg hw.le _))

end EndpointPacking
/- END EndpointPackingSparseUnchecked.lean -/

/- BEGIN EndpointPackingPrunedUnchecked.lean -/
/- Gain-at-most-one pruning for the sparse endpoint recurrence. Append after
EndpointPackingSparseUnchecked. The covering state may retain more labels and
charge budget than the selected state. All comparisons remain exact. -/
namespace EndpointPacking

def WideLE (s t : State) : Prop :=
  s.free ⊆ t.free ∧ s.left ≤ t.left ∧ s.score ≤ t.score

def WideDominated (s : State) (states : List State) : Prop :=
  ∃ t ∈ states, WideLE s t

theorem wide_trans {s t u : State} (h : WideLE s t) (k : WideLE t u) : WideLE s u :=
  ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.trans k.2.2⟩

theorem exact_wide {s t : State} (h : StateLE s t) : WideLE s t := by
  refine ⟨?_, le_of_eq h.2.1.symm, h.2.2⟩
  intro x hx
  simpa only [h.1] using hx

theorem wide_compress {s : State} {states : List State}
    (h : WideDominated s states) : WideDominated s (compress states) := by
  obtain ⟨t, ht, hst⟩ := h
  obtain ⟨u, hu, htu⟩ := compress_covers states t ht
  exact ⟨u, hu, wide_trans hst (exact_wide htu)⟩

theorem wide_step_keeps (w : ℚ) (e : Endpoint) {s : State} {states : List State}
    (hs : WideDominated s states) : WideDominated s (step w e states) := by
  obtain ⟨t, ht, hst⟩ := hs
  apply wide_compress
  exact ⟨t, List.mem_flatMap.mpr ⟨t, ht, by simp⟩, hst⟩

theorem wide_step_takes {w : ℚ} (hw : 0 < w) (e : Endpoint)
    {s : State} {states : List State} (hs : WideDominated s states)
    (hf : fits e s.free s.left) :
    WideDominated (advance w e s) (step w e states) := by
  obtain ⟨t, ht, hst⟩ := hs
  have hft : fits e t.free t.left := ⟨hf.1.trans hst.1, hf.2.trans hst.2.1⟩
  apply wide_compress
  refine ⟨advance w e t, List.mem_flatMap.mpr ⟨t, ht, by simp [hft]⟩, ?_⟩
  refine ⟨?_, Nat.sub_le_sub_right hst.2.1 e.threes, ?_⟩
  · intro x hx
    obtain ⟨hxs, hxe⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hst.1 hxs, hxe⟩
  · exact mul_le_mul_of_nonneg_right hst.2.2
      (div_nonneg e.nonneg (pow_nonneg hw.le _))

/-- The omitted transition consumes resources but cannot increase its score. -/
theorem advance_le_self {w : ℚ} (e : Endpoint) (s : State)
    (hs : 0 ≤ s.score) (hg : gain w e ≤ 1) : WideLE (advance w e s) s := by
  refine ⟨Finset.sdiff_subset, Nat.sub_le _ _, ?_⟩
  have h := mul_le_mul_of_nonneg_left hg hs
  simpa only [advance, mul_one] using h

def prunedStep (w : ℚ) (e : Endpoint) (states : List State) : List State :=
  if gain w e ≤ 1 then states else step w e states

theorem prunedStep_keeps (w : ℚ) (e : Endpoint) {s : State} {states : List State}
    (hs : WideDominated s states) : WideDominated s (prunedStep w e states) := by
  unfold prunedStep
  split_ifs
  · exact hs
  · exact wide_step_keeps w e hs

theorem prunedStep_takes {w : ℚ} (hw : 0 < w) (e : Endpoint)
    {s : State} {states : List State} (hs : WideDominated s states)
    (hs0 : 0 ≤ s.score) (hf : fits e s.free s.left) :
    WideDominated (advance w e s) (prunedStep w e states) := by
  unfold prunedStep
  split_ifs with hg
  · obtain ⟨t, ht, hst⟩ := hs
    exact ⟨t, ht, wide_trans (advance_le_self e s hs0 hg) hst⟩
  · exact wide_step_takes hw e hs hf

def prunedRun (w : ℚ) : List Endpoint → List State → List State
  | [], states => states
  | e :: es, states => prunedRun w es (prunedStep w e states)

theorem advance_nonneg {w : ℚ} (hw : 0 < w) (e : Endpoint) (s : State)
    (hs : 0 ≤ s.score) : 0 ≤ (advance w e s).score :=
  mul_nonneg hs (div_nonneg e.nonneg (pow_nonneg hw.le _))

theorem prunedRun_covers {w tail : ℚ} (hw : 0 < w) {sel all : List Endpoint}
    (h : sel.Sublist all) {s : State} {states : List State}
    (hs : WideDominated s states) (hs0 : 0 ≤ s.score)
    (hv : valid w tail sel s.free s.left) :
    WideDominated (selected w sel s) (prunedRun w all states) := by
  induction h generalizing s states with
  | slnil => exact hs
  | cons a sub ih => exact ih (prunedStep_keeps w a hs) hs0 hv
  | cons_cons a sub ih =>
      obtain ⟨fit, rest⟩ := hv
      exact ih (prunedStep_takes hw a hs hs0 fit) (advance_nonneg hw a s hs0) rest

def prunedGains (w : ℚ) (all : List Endpoint) (F : Finset ℕ) (b : ℕ) : ℚ :=
  maximum (prunedRun w all [⟨F,b,1⟩])

theorem pruned_selection {w tail : ℚ} (hw : 0 < w) {sel all : List Endpoint}
    (h : sel.Sublist all) {F : Finset ℕ} {b : ℕ} (hv : valid w tail sel F b) :
    (sel.map (gain w)).prod ≤ prunedGains w all F b := by
  have hi : WideDominated (⟨F,b,1⟩ : State) [⟨F,b,1⟩] :=
    ⟨⟨F,b,1⟩, by simp, (by intro x hx; exact hx), le_rfl, le_rfl⟩
  obtain ⟨t, ht, hst⟩ := prunedRun_covers hw h hi (by norm_num) hv
  have hh := hst.2.2.trans (score_le_maximum _ t ht)
  simpa only [selected_score, one_mul, prunedGains] using hh

def prunedBound (w : ℚ) (all : List Endpoint) (F : Finset ℕ) (b : ℕ) : ℚ :=
  w ^ (F.card + b) * prunedGains w all F b

theorem pruned_covers {w tail : ℚ} (hw : 0 < w) {sel all : List Endpoint}
    (h : sel.Sublist all) {F : Finset ℕ} {b : ℕ} (hv : valid w tail sel F b) :
    (sel.map Endpoint.value).prod * tail ≤ prunedBound w all F b :=
  (selection_normalized hw sel F b hv).trans
    (mul_le_mul_of_nonneg_left (pruned_selection hw h hv) (pow_nonneg hw.le _))

end EndpointPacking
/- END EndpointPackingPrunedUnchecked.lean -/

/- BEGIN EndpointPackingFarResourcesUnchecked.lean -/
/- Resource counting for the non-pure far endpoints in Dolcruz's packing bound.
Append after EndpointPackingResourcesUnchecked. -/
namespace EndpointPacking

theorem length_le_resources {es : List Endpoint}
    (hcost : ∀ e ∈ es, 1 ≤ e.used.card + e.threes) :
    es.length ≤ labelCount es + charge es := by
  induction es with
  | nil => simp [labelCount, charge]
  | cons e es ih =>
    have he := hcost e List.mem_cons_self
    have ht := ih (fun a ha => hcost a (List.mem_cons_of_mem e ha))
    simp only [List.length_cons, labelCount, charge]
    omega

theorem endpoint_count_le {es : List Endpoint} {F : Finset ℕ} {b : ℕ}
    (hs : ∀ e ∈ es, e.used ⊆ F)
    (hd : es.Pairwise (fun a b => Disjoint a.used b.used))
    (hb : charge es ≤ b)
    (hcost : ∀ e ∈ es, 1 ≤ e.used.card + e.threes) :
    es.length ≤ F.card + b := by
  have hc := remaining_card hs hd
  have hl := length_le_resources hcost
  omega

theorem product_le_length_power {w : ℚ} (hw : 0 ≤ w) :
    ∀ (es : List Endpoint), (∀ e ∈ es, e.value ≤ w) →
      (es.map Endpoint.value).prod ≤ w ^ es.length
  | [], _ => by simp
  | e :: es, h => by
      have ht := product_le_length_power hw es
        (fun a ha => h a (List.mem_cons_of_mem e ha))
      have hv : 0 ≤ (es.map Endpoint.value).prod := by
        apply List.prod_nonneg
        intro v hv
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
        exact a.nonneg
      have hh := mul_le_mul (h e List.mem_cons_self) ht hv hw
      simpa only [List.map_cons, List.prod_cons, List.length_cons, pow_succ,
        mul_comm] using hh

theorem far_resource_bound {w : ℚ} (hw : 1 ≤ w) {es : List Endpoint}
    {F : Finset ℕ} {b : ℕ}
    (hs : ∀ e ∈ es, e.used ⊆ F)
    (hd : es.Pairwise (fun a b => Disjoint a.used b.used))
    (hb : charge es ≤ b)
    (hcost : ∀ e ∈ es, 1 ≤ e.used.card + e.threes)
    (hvalue : ∀ e ∈ es, e.value ≤ w) :
    (es.map Endpoint.value).prod ≤ w ^ (F.card + b) :=
  (product_le_length_power (zero_le_one.trans hw) es hvalue).trans
    (pow_le_pow_right₀ hw (endpoint_count_le hs hd hb hcost))

end EndpointPacking
/- END EndpointPackingFarResourcesUnchecked.lean -/

/- BEGIN EndpointResourceAllocationUnchecked.lean -/
/- Ordinary labels and ternary valuations allocate disjoint resources to
the endpoints of the priority forest. No numerical certificate is assumed. -/
namespace Erdos1052EndpointResourceAllocation
open scoped BigOperators

def used (F : Finset ℕ) (q : ℕ) : Finset ℕ := F.filter (fun c => c ∣ q + 1)

theorem used_subset (F : Finset ℕ) (q : ℕ) : used F q ⊆ F :=
  Finset.filter_subset _ _

theorem used_disjoint {F R : Finset ℕ} {p q : ℕ}
    (hp : p ∈ R) (hq : q ∈ R) (hpq : p ≠ q)
    (hunique : ∀ c ∈ F, ∀ p ∈ R, ∀ q ∈ R,
      c ∣ p + 1 → c ∣ q + 1 → p = q) :
    Disjoint (used F p) (used F q) := by
  apply Finset.disjoint_left.mpr
  intro c hcp hcq
  obtain ⟨hcF, hdp⟩ := Finset.mem_filter.mp hcp
  obtain ⟨_, hdq⟩ := Finset.mem_filter.mp hcq
  exact hpq (hunique c hcF p hp q hq hdp hdq)

theorem sum_charge_le {R : Finset ℕ} {j : ℕ → ℕ} {b : ℕ}
    (hd : ∀ q ∈ R, 3 ^ j q ∣ q + 1)
    (hb : ¬ 3 ^ (b + 1) ∣ ∏ q ∈ R, (q + 1)) :
    ∑ q ∈ R, j q ≤ b := by
  have hprod : 3 ^ (∑ q ∈ R, j q) ∣ ∏ q ∈ R, (q + 1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ hd
  by_contra hh
  have hpow : (3 : ℕ) ^ (b + 1) ∣ 3 ^ (∑ q ∈ R, j q) :=
    pow_dvd_pow 3 (by omega)
  exact hb (hpow.trans hprod)

end Erdos1052EndpointResourceAllocation
/- END EndpointResourceAllocationUnchecked.lean -/

/- BEGIN EndpointOptionCoverageUnchecked.lean -/
/-! Coverage of endpoint options after selecting unknown parents first.
The input hypothesis says every ordinary divisor of the root successor is
an available label. The ternary bound is a parameter, allowing both the
common odd budget and a separately justified local budget. -/
namespace Erdos1052EndpointOptionCoverage
open Erdos1052Sole3FiveOddCertificate (subProds mem_subProds dvd_of_primes)

theorem root_factorization {F : List ℕ} {p b : ℕ}
    (hF : ∀ c ∈ F, c.Prime)
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ F)
    (hsq : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ p + 1)
    (hbudget : ¬ 3 ^ (b + 1) ∣ p + 1) :
    ∃ i j d, 0 < i ∧ j ≤ b ∧ d ∈ subProds F ∧
      p + 1 = 2 ^ i * (3 ^ j * d) ∧ ¬ 2 ∣ d ∧ ¬ 3 ∣ d := by
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 :=
    fun c _ hcd => ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _),
      fun h3 => hd (h3 ▸ hcd)⟩
  have hdF : d ∣ F.prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hc3⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact hsq c hc hc2 hc3 (hcc.trans hdvd))
    (fun c hc hcd => by
      obtain ⟨hc2, hc3⟩ := hprime c hc hcd
      exact List.dvd_prod (hknown c hc hc2 hc3 (hcd.trans hdvd)))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjb : j ≤ b := by
    by_contra hh
    have hpow : (3 : ℕ) ^ (b + 1) ∣ 3 ^ j := pow_dvd_pow 3 (by omega : b + 1 ≤ j)
    exact hbudget (hpow.trans hjdvd)
  have hi1 : 0 < i := by
    by_contra hh
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  refine ⟨i, j, d, hi1, hjb, mem_subProds F hF d hdF, ?_, ?_, hd⟩
  · rw [hiu, hjd]
  · intro h2
    exact hu (by rw [hjd]; exact h2.mul_left _)

/-- A deliberately simple complete row enumeration. Optimized recursive
subproduct/exponent enumeration can refine this finite specification. -/
def rows (F : List ℕ) (b B : ℕ) : List (ℕ × ℕ × ℕ) :=
  (subProds F).flatMap fun d => (List.range (b + 1)).flatMap fun j =>
    ((List.range (Nat.log2 (B + 1) + 1)).filter (fun i => decide (0 < i))).map
      (fun i => (2 ^ i * (3 ^ j * d) - 1, d, j))

theorem row_coverage {F : List ℕ} {p b B : ℕ}
    (hF : ∀ c ∈ F, c.Prime) (hp : p.Prime) (hp2 : p ≠ 2)
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ F)
    (hsq : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ p + 1)
    (hbudget : ¬ 3 ^ (b + 1) ∣ p + 1) (hpB : p ≤ B) :
    ∃ d j, (p, d, j) ∈ rows F b B := by
  obtain ⟨i, j, d, hi, hj, hd, he, _, _⟩ :=
    root_factorization hF hp hp2 hknown hsq hbudget
  have hw : 1 ≤ 3 ^ j * d := by
    by_contra hh
    have hz : 3 ^ j * d = 0 := by omega
    rw [hz, mul_zero] at he
    omega
  have hpow : 2 ^ i ≤ B + 1 := by
    have hmul := Nat.mul_le_mul_left (2 ^ i) hw
    rw [mul_one, ← he] at hmul
    omega
  have hilog := (Nat.le_log2 (by omega : B + 1 ≠ 0)).mpr hpow
  refine ⟨d, j, ?_⟩
  unfold rows
  apply List.mem_flatMap.mpr
  refine ⟨d, hd, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩⟩
  apply List.mem_map.mpr
  refine ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using hi⟩, ?_⟩
  congr 1
  omega

end Erdos1052EndpointOptionCoverage
/- END EndpointOptionCoverageUnchecked.lean -/

/- BEGIN EndpointBoundedOptionsUnchecked.lean -/
/- Bounded endpoint enumeration. Every subproduct is at most B+1, and
each exponent range is bounded by log2 ((B+1)/(3^j*d)). This refines the
simple complete row specification without expanding irrelevant products. -/
namespace Erdos1052EndpointBoundedOptions
open Erdos1052Sole3FiveOddCertificate (subProdsLe mem_subProdsLe)

def rows (F : List ℕ) (b B : ℕ) : List (ℕ × ℕ × ℕ) :=
  (subProdsLe (B + 1) F).flatMap fun d => (List.range (b + 1)).flatMap fun j =>
    ((List.range (Nat.log2 ((B + 1) / (3 ^ j * d)) + 1)).filter
      (fun i => Nat.blt 0 i)).map (fun i => (2 ^ i * (3 ^ j * d) - 1, d, j))

theorem row_coverage {F : List ℕ} {p b B : ℕ}
    (hF : ∀ c ∈ F, c.Prime) (hp : p.Prime) (hp2 : p ≠ 2)
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ F)
    (hsq : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ p + 1)
    (hbudget : ¬ 3 ^ (b + 1) ∣ p + 1) (hpB : p ≤ B) :
    ∃ d j, (p, d, j) ∈ rows F b B := by
  obtain ⟨i, j, d, hi, hj, hd, he, _, _⟩ :=
    Erdos1052EndpointOptionCoverage.root_factorization hF hp hp2 hknown hsq hbudget
  have hw : 0 < 3 ^ j * d := by
    by_contra hh
    have hz : 3 ^ j * d = 0 := by omega
    rw [hz, mul_zero] at he
    omega
  have hpow : 0 < (2 : ℕ) ^ i := by positivity
  have h3pow : 0 < (3 : ℕ) ^ j := by positivity
  have hwd : d ≤ 3 ^ j * d := by
    have hh := Nat.mul_le_mul_right d (show 1 ≤ (3 : ℕ) ^ j by omega)
    simpa only [one_mul] using hh
  have hwB : 3 ^ j * d ≤ B + 1 := by
    have hh := Nat.mul_le_mul_right (3 ^ j * d) (show 1 ≤ (2 : ℕ) ^ i by omega)
    rw [one_mul, ← he] at hh
    omega
  have hdB : d ∈ subProdsLe (B + 1) F :=
    mem_subProdsLe (B + 1) F (fun c hc => (hF c hc).pos) d hd (hwd.trans hwB)
  have hdiv : 2 ^ i ≤ (B + 1) / (3 ^ j * d) :=
    (Nat.le_div_iff_mul_le hw).mpr (by rw [← he]; omega)
  have hquot : (B + 1) / (3 ^ j * d) ≠ 0 := by omega
  have hilog := (Nat.le_log2 hquot).mpr hdiv
  refine ⟨d, j, ?_⟩
  unfold rows
  apply List.mem_flatMap.mpr
  refine ⟨d, hdB, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩⟩
  apply List.mem_map.mpr
  refine ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), Nat.blt_eq.mpr hi⟩, ?_⟩
  congr 1
  omega

def options (F : List ℕ) (b lo B : ℕ) (banned : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (rows F b B).filter fun row =>
    Nat.ble lo row.1 && Nat.ble row.1 B &&
      Erdos1052EndpointFermatAdmit.primePass row.1 && decide (row.1 ∉ banned)

theorem prime_covered {F banned : List ℕ} {p b lo B : ℕ}
    (hF : ∀ c ∈ F, c.Prime) (hp : p.Prime) (hp2 : p ≠ 2)
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ F)
    (hsq : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ p + 1)
    (hbudget : ¬ 3 ^ (b + 1) ∣ p + 1)
    (hlo : lo ≤ p) (hhi : p ≤ B) (hban : p ∉ banned) :
    ∃ d j, (p, d, j) ∈ options F b lo B banned := by
  obtain ⟨d, j, hrow⟩ := row_coverage hF hp hp2 hknown hsq hbudget hhi
  refine ⟨d, j, ?_⟩
  simp only [options, List.mem_filter, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq]
  exact ⟨hrow, ⟨⟨⟨hlo, hhi⟩, Erdos1052EndpointFermatAdmit.prime_admitted p hp⟩, hban⟩⟩

end Erdos1052EndpointBoundedOptions
/- END EndpointBoundedOptionsUnchecked.lean -/

/- BEGIN EndpointCanonicalOptionsUnchecked.lean -/
/-! Canonicalize endpoint options by their prime coordinate.  Different
factorization rows for the same integer cannot create duplicate resources:
the endpoint data is recomputed from q, not chosen from a representing row.
Append after BoundedOptions and Packing. -/
namespace Erdos1052EndpointCanonicalOptions
open EndpointPacking

def primes (F : List ℕ) (b lo B : ℕ) (banned : List ℕ) : List ℕ :=
  ((Erdos1052EndpointBoundedOptions.options F b lo B banned).map Prod.fst).dedup

theorem primes_nodup (F banned : List ℕ) (b lo B : ℕ) :
    (primes F b lo B banned).Nodup := List.nodup_dedup _

theorem prime_mem {F banned : List ℕ} {p b lo B : ℕ}
    (hF : ∀ c ∈ F, c.Prime) (hp : p.Prime) (hp2 : p ≠ 2)
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ F)
    (hsq : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ p + 1)
    (hbudget : ¬ 3 ^ (b + 1) ∣ p + 1)
    (hlo : lo ≤ p) (hhi : p ≤ B) (hban : p ∉ banned) :
    p ∈ primes F b lo B banned := by
  obtain ⟨d, j, hj⟩ := Erdos1052EndpointBoundedOptions.prime_covered
    hF hp hp2 hknown hsq hbudget hlo hhi hban
  simp only [primes, List.mem_dedup]
  exact List.mem_map.mpr ⟨(p, d, j), hj, rfl⟩

/-- The actual value function can be any certified nonnegative path bound. -/
def endpoint (F : Finset ℕ) (value : ℕ → ℚ) (hv : ∀ q, 0 ≤ value q)
    (q : ℕ) : Endpoint where
  used := F.filter (fun c => c ∣ q + 1)
  threes := (q + 1).factorization 3
  value := value q
  nonneg := hv q

def endpoints (F : Finset ℕ) (value : ℕ → ℚ) (hv : ∀ q, 0 ≤ value q)
    (qs : List ℕ) : List Endpoint := qs.map (endpoint F value hv)

/-- The selected near roots occur in the same order as the canonical options.
This eliminates any sorting or permutation premise from packing coverage. -/
def selected (F : Finset ℕ) (value : ℕ → ℚ) (hv : ∀ q, 0 ≤ value q)
    (qs : List ℕ) (R : Finset ℕ) : List Endpoint :=
  (qs.filter (fun q => q ∈ R)).map (endpoint F value hv)

theorem selected_sublist (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (qs : List ℕ) (R : Finset ℕ) :
    (selected F value hv qs R).Sublist (endpoints F value hv qs) := by
  have hs : (qs.filter (fun q => q ∈ R)).Sublist qs := List.filter_sublist
  exact hs.map _

theorem endpoint_used_subset (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (q : ℕ) :
    (endpoint F value hv q).used ⊆ F := Finset.filter_subset _ _

theorem endpoint_nonpure_iff (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (q : ℕ) :
    1 ≤ (endpoint F value hv q).used.card + (endpoint F value hv q).threes ↔
      (F.filter (fun c => c ∣ q + 1)).Nonempty ∨ 0 < (q + 1).factorization 3 := by
  change 1 ≤ (F.filter (fun c => c ∣ q + 1)).card + (q + 1).factorization 3 ↔ _
  rw [← Finset.card_pos]
  omega

theorem endpoints_subsets (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (qs : List ℕ) :
    ∀ e ∈ endpoints F value hv qs, e.used ⊆ F := by
  intro e he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  exact endpoint_used_subset F value hv q

theorem endpoints_pairwise {F : Finset ℕ} {value : ℕ → ℚ}
    {hv : ∀ q, 0 ≤ value q} {qs : List ℕ} (hn : qs.Nodup)
    (hunique : ∀ c ∈ F, ∀ p ∈ qs, ∀ q ∈ qs,
      c ∣ p + 1 → c ∣ q + 1 → p = q) :
    (endpoints F value hv qs).Pairwise (fun a b => Disjoint a.used b.used) := by
  apply List.pairwise_map.mpr
  apply hn.imp_of_mem
  intro p q hp hq hpq
  apply Finset.disjoint_left.mpr
  intro c hcp hcq
  obtain ⟨hcF, hdp⟩ := Finset.mem_filter.mp hcp
  obtain ⟨_, hdq⟩ := Finset.mem_filter.mp hcq
  exact hpq (hunique c hcF p hp q hq hdp hdq)

theorem endpoints_charge (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (qs : List ℕ) :
    charge (endpoints F value hv qs) =
      (qs.map (fun q => (q + 1).factorization 3)).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simpa only [endpoints, List.map_cons, charge,
      endpoint, List.sum_cons] using congrArg ((q + 1).factorization 3 + ·) ih

theorem endpoints_product (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (qs : List ℕ) :
    ((endpoints F value hv qs).map Endpoint.value).prod = (qs.map value).prod := by
  simp only [endpoints, List.map_map, endpoint, Function.comp_def]

end Erdos1052EndpointCanonicalOptions
/- END EndpointCanonicalOptionsUnchecked.lean -/

/- BEGIN EndpointPackingNearFarUnchecked.lean -/
/-! Composition of the actual near and far endpoint families.  Their shared
ordinary labels and ternary charges are allocated before the finite packing
bound is invoked.  The original packing recurrence is credited to Dolcruz,
project note238105.  Append after Packing, Resources, FarResources and Pruned. -/
namespace EndpointPacking

theorem charge_append (xs ys : List Endpoint) :
    charge (xs ++ ys) = charge xs + charge ys := by
  induction xs with
  | nil => simp [charge]
  | cons e es ih => simp only [List.cons_append, charge, ih]; omega

theorem remaining_tail_subsets {near far : List Endpoint} {F : Finset ℕ}
    (hs : ∀ e ∈ near ++ far, e.used ⊆ F)
    (hd : (near ++ far).Pairwise (fun a b => Disjoint a.used b.used)) :
    ∀ e ∈ far, e.used ⊆ remaining near F := by
  induction near generalizing F with
  | nil => simpa only [List.nil_append, remaining] using hs
  | cons e es ih =>
      have hd' : (e :: (es ++ far)).Pairwise
          (fun a b => Disjoint a.used b.used) := hd
      have hs' : ∀ a ∈ e :: (es ++ far), a.used ⊆ F := hs
      exact ih (tail_subsets hs' hd') (List.pairwise_cons.mp hd').2

theorem valid_of_near_far {w : ℚ} {near far : List Endpoint}
    {F : Finset ℕ} {b : ℕ} (hw : 1 ≤ w)
    (hs : ∀ e ∈ near ++ far, e.used ⊆ F)
    (hd : (near ++ far).Pairwise (fun a b => Disjoint a.used b.used))
    (hb : charge (near ++ far) ≤ b)
    (hcost : ∀ e ∈ far, 1 ≤ e.used.card + e.threes)
    (hvalue : ∀ e ∈ far, e.value ≤ w) :
    valid w (far.map Endpoint.value).prod near F b := by
  have hb' : charge near + charge far ≤ b := by
    simpa only [charge_append] using hb
  have hnear : charge near ≤ b := by omega
  have hfar : charge far ≤ b - charge near := by omega
  apply valid_of_resources
    (fun e he => hs e (List.mem_append.mpr (Or.inl he)))
    (List.pairwise_append.mp hd).1 hnear
  exact far_resource_bound hw (remaining_tail_subsets hs hd)
    (List.pairwise_append.mp hd).2.1 hfar hcost hvalue

theorem near_far_bound {w : ℚ} {near far options : List Endpoint}
    {F : Finset ℕ} {b : ℕ} (hw : 1 ≤ w)
    (hsel : near.Sublist options)
    (hs : ∀ e ∈ near ++ far, e.used ⊆ F)
    (hd : (near ++ far).Pairwise (fun a b => Disjoint a.used b.used))
    (hb : charge (near ++ far) ≤ b)
    (hcost : ∀ e ∈ far, 1 ≤ e.used.card + e.threes)
    (hvalue : ∀ e ∈ far, e.value ≤ w) :
    (near.map Endpoint.value).prod * (far.map Endpoint.value).prod ≤
      prunedBound w options F b := by
  apply pruned_covers (zero_lt_one.trans_le hw) hsel
  exact valid_of_near_far hw hs hd hb hcost hvalue

/-- A certified bound for the pure roots can be multiplied into the packing
bound without spending any ordinary labels or ternary charges. -/
theorem near_far_pure_bound {w pure M total : ℚ}
    {near far options : List Endpoint} {F : Finset ℕ} {b : ℕ}
    (hw : 1 ≤ w) (hsel : near.Sublist options)
    (hs : ∀ e ∈ near ++ far, e.used ⊆ F)
    (hd : (near ++ far).Pairwise (fun a b => Disjoint a.used b.used))
    (hb : charge (near ++ far) ≤ b)
    (hcost : ∀ e ∈ far, 1 ≤ e.used.card + e.threes)
    (hvalue : ∀ e ∈ far, e.value ≤ w)
    (hpure : pure ≤ M) (hM : 0 ≤ M)
    (htotal : total ≤
      (near.map Endpoint.value).prod * (far.map Endpoint.value).prod * pure) :
    total ≤ prunedBound w options F b * M := by
  have hn : 0 ≤ (near.map Endpoint.value).prod := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact e.nonneg
  have hf : 0 ≤ (far.map Endpoint.value).prod := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact e.nonneg
  exact htotal.trans ((mul_le_mul_of_nonneg_left hpure (mul_nonneg hn hf)).trans
    (mul_le_mul_of_nonneg_right (near_far_bound hw hsel hs hd hb hcost hvalue) hM))

/-- The final numerical comparison is exact rational arithmetic.  The lower
bound incorporates the binary seed factor and the known prefixWeight product. -/
theorem cutoff_contradiction {w pure M total prefixWeight lower : ℚ}
    {near far options : List Endpoint} {F : Finset ℕ} {b : ℕ}
    (hw : 1 ≤ w) (hsel : near.Sublist options)
    (hs : ∀ e ∈ near ++ far, e.used ⊆ F)
    (hd : (near ++ far).Pairwise (fun a b => Disjoint a.used b.used))
    (hb : charge (near ++ far) ≤ b)
    (hcost : ∀ e ∈ far, 1 ≤ e.used.card + e.threes)
    (hvalue : ∀ e ∈ far, e.value ≤ w)
    (hpure : pure ≤ M) (hM : 0 ≤ M)
    (htotal : total ≤
      (near.map Endpoint.value).prod * (far.map Endpoint.value).prod * pure)
    (hprefix : 0 ≤ prefixWeight) (hlower : lower ≤ prefixWeight * total)
    (hcheck : prefixWeight * (prunedBound w options F b * M) < lower) : False := by
  have hu := near_far_pure_bound hw hsel hs hd hb hcost hvalue hpure hM htotal
  exact (not_lt_of_ge (hlower.trans (mul_le_mul_of_nonneg_left hu hprefix))) hcheck

end EndpointPacking
/- END EndpointPackingNearFarUnchecked.lean -/

/- BEGIN EndpointFiniteRootPackingUnchecked.lean -/
/-! Actual non-pure forest roots are selected from the canonical prime options
without assuming a choice of factorization row.  Their complement is the far
family. Append after CanonicalOptions and PackingNearFar. -/
namespace Erdos1052EndpointFiniteRootPacking
open scoped BigOperators
open EndpointPacking
open Erdos1052EndpointCanonicalOptions

theorem finite_nonpure_bound {R F : Finset ℕ} {qs : List ℕ}
    {B b : ℕ} {w : ℚ} {value : ℕ → ℚ} (hv : ∀ q, 0 ≤ value q)
    (hw : 1 ≤ w) (hqs : qs.Nodup)
    (hcover : ∀ q ∈ R, q ≤ B → q ∈ qs)
    (hunique : ∀ c ∈ F, ∀ p ∈ R, ∀ q ∈ R,
      c ∣ p + 1 → c ∣ q + 1 → p = q)
    (hbudget : ∑ q ∈ R, (q + 1).factorization 3 ≤ b)
    (hcost : ∀ q ∈ R,
      1 ≤ (F.filter (fun c => c ∣ q + 1)).card + (q + 1).factorization 3)
    (hfar : ∀ q ∈ R, B < q → value q ≤ w) :
    ∏ q ∈ R, value q ≤ prunedBound w (endpoints F value hv qs) F b := by
  classical
  let ns := qs.filter (fun q => q ∈ R ∧ q ≤ B)
  let fs := (R.filter (fun q => B < q)).toList
  have hnmem : ∀ q, q ∈ ns ↔ q ∈ R ∧ q ≤ B := by
    intro q
    simp only [ns, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hcover q h.1 h.2, h⟩⟩
  have hfmem : ∀ q, q ∈ fs ↔ q ∈ R ∧ B < q := by
    intro q
    simp only [fs, Finset.mem_toList, Finset.mem_filter]
  have hamem : ∀ q, q ∈ ns ++ fs ↔ q ∈ R := by
    intro q
    rw [List.mem_append, hnmem, hfmem]
    constructor
    · rintro (⟨hqR, _⟩ | ⟨hqR, _⟩) <;> exact hqR
    · intro hqR
      by_cases hqB : q ≤ B
      · exact Or.inl ⟨hqR, hqB⟩
      · exact Or.inr ⟨hqR, by omega⟩
  have hnn : ns.Nodup := hqs.filter _
  have hfn : fs.Nodup := Finset.nodup_toList _
  have han : (ns ++ fs).Nodup := by
    refine List.nodup_append.mpr ⟨hnn, hfn, ?_⟩
    intro p hp q hq heq
    have hpB := (hnmem p).mp hp
    have hqB := (hfmem q).mp hq
    omega
  have hset : (ns ++ fs).toFinset = R := by
    ext q
    simpa only [List.mem_toFinset] using hamem q
  let near := endpoints F value hv ns
  let far := endpoints F value hv fs
  have heq : near ++ far = endpoints F value hv (ns ++ fs) := by
    simp only [near, far, endpoints, List.map_append]
  have hsel : near.Sublist (endpoints F value hv qs) := by
    have hs : ns.Sublist qs := List.filter_sublist
    exact hs.map _
  have hs : ∀ e ∈ near ++ far, e.used ⊆ F := by
    rw [heq]
    exact endpoints_subsets F value hv (ns ++ fs)
  have hd : (near ++ far).Pairwise (fun a b => Disjoint a.used b.used) := by
    rw [heq]
    apply endpoints_pairwise han
    intro c hc p hp q hq hcp hcq
    exact hunique c hc p ((hamem p).mp hp) q ((hamem q).mp hq) hcp hcq
  have hb : charge (near ++ far) ≤ b := by
    rw [heq, endpoints_charge, ← List.sum_toFinset _ han, hset]
    exact hbudget
  have hc : ∀ e ∈ far, 1 ≤ e.used.card + e.threes := by
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact hcost q ((hfmem q).mp hq).1
  have hval : ∀ e ∈ far, e.value ≤ w := by
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact hfar q ((hfmem q).mp hq).1 ((hfmem q).mp hq).2
  have hp : ∏ q ∈ R, value q =
      (near.map Endpoint.value).prod * (far.map Endpoint.value).prod := by
    rw [← hset, List.prod_toFinset _ han, List.map_append, List.prod_append]
    simp only [near, far, endpoints_product]
  rw [hp]
  exact near_far_bound hw hsel hs hd hb hc hval

def cost (F : Finset ℕ) (q : ℕ) : ℕ :=
  (F.filter (fun c => c ∣ q + 1)).card + (q + 1).factorization 3

def packingOptions (F : Finset ℕ) (value : ℕ → ℚ) (hv : ∀ q, 0 ≤ value q)
    (qs : List ℕ) : List Endpoint :=
  endpoints F value hv (qs.filter (fun q => 1 ≤ cost F q))

theorem finite_root_bound {R F : Finset ℕ} {qs : List ℕ}
    {B b : ℕ} {w M : ℚ} {value : ℕ → ℚ} (hv : ∀ q, 0 ≤ value q)
    (hw : 1 ≤ w) (hqs : qs.Nodup)
    (hcover : ∀ q ∈ R, q ≤ B → q ∈ qs)
    (hunique : ∀ c ∈ F, ∀ p ∈ R, ∀ q ∈ R,
      c ∣ p + 1 → c ∣ q + 1 → p = q)
    (hbudget : ∑ q ∈ R, (q + 1).factorization 3 ≤ b)
    (hfar : ∀ q ∈ R, B < q → value q ≤ w)
    (hpure : ∏ q ∈ R.filter (fun q => ¬ 1 ≤ cost F q), value q ≤ M)
    (hM : 0 ≤ M) :
    ∏ q ∈ R, value q ≤ prunedBound w (packingOptions F value hv qs) F b * M := by
  classical
  let S := R.filter (fun q => 1 ≤ cost F q)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hb : ∑ q ∈ S, (q + 1).factorization 3 ≤ b :=
    (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _)).trans hbudget
  have hs := finite_nonpure_bound hv hw (hqs.filter (fun q => 1 ≤ cost F q))
    (fun q hq hqB => List.mem_filter.mpr
      ⟨hcover q (hS hq) hqB, by simpa only [decide_eq_true_eq] using (Finset.mem_filter.mp hq).2⟩)
    (fun c hc p hp q hq => hunique c hc p (hS hp) q (hS hq)) hb
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq hqB => hfar q (hS hq) hqB)
  rw [← Finset.prod_filter_mul_prod_filter_not R (fun q => 1 ≤ cost F q) value]
  have hp0 : (0 : ℚ) ≤ ∏ q ∈ S, value q := Finset.prod_nonneg (fun q _ => hv q)
  exact (mul_le_mul_of_nonneg_left hpure hp0).trans
    (mul_le_mul_of_nonneg_right hs hM)

theorem finite_root_cutoff {R F : Finset ℕ} {qs : List ℕ}
    {B b : ℕ} {w M prefixWeight lower total : ℚ} {value : ℕ → ℚ}
    (hv : ∀ q, 0 ≤ value q) (hw : 1 ≤ w) (hqs : qs.Nodup)
    (hcover : ∀ q ∈ R, q ≤ B → q ∈ qs)
    (hunique : ∀ c ∈ F, ∀ p ∈ R, ∀ q ∈ R,
      c ∣ p + 1 → c ∣ q + 1 → p = q)
    (hbudget : ∑ q ∈ R, (q + 1).factorization 3 ≤ b)
    (hfar : ∀ q ∈ R, B < q → value q ≤ w)
    (hpure : ∏ q ∈ R.filter (fun q => ¬ 1 ≤ cost F q), value q ≤ M)
    (hM : 0 ≤ M) (htotal : total ≤ ∏ q ∈ R, value q)
    (hprefix : 0 ≤ prefixWeight) (hlower : lower ≤ prefixWeight * total)
    (hcheck : prefixWeight * (prunedBound w (packingOptions F value hv qs) F b * M) < lower) :
    False := by
  have hu := htotal.trans (finite_root_bound hv hw hqs hcover hunique hbudget hfar hpure hM)
  exact (not_lt_of_ge (hlower.trans (mul_le_mul_of_nonneg_left hu hprefix))) hcheck

end Erdos1052EndpointFiniteRootPacking
/- END EndpointFiniteRootPackingUnchecked.lean -/

/- BEGIN CertifiedEndpointPathUnchecked.lean -/
/-! Instantiated endpoint potential: the executable Fermat filter has its
prime-preservation proof supplied, so no external filter assumption remains.
Append after IteratedConsumerPotential, FiniteConsumerChildren and
EndpointFermatAdmit. -/
namespace Erdos1052CertifiedEndpointPath
open scoped BigOperators

def potential (bad : List ℕ) (depth p : ℕ) : ℚ :=
  Erdos1052IteratedConsumerPotential.weight
    (Erdos1052FiniteConsumerChildren.children Erdos1052EndpointFermatAdmit.primePass bad)
    Erdos1052FiniteConsumerChildren.farFloor depth p

theorem one_add_le (bad : List ℕ) (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ potential bad depth p :=
  Erdos1052IteratedConsumerPotential.A_le_weight
    Erdos1052FiniteConsumerChildren.far_growth depth hp

theorem le_B (bad : List ℕ) (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    potential bad depth p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
  Erdos1052IteratedConsumerPotential.weight_le_B
    Erdos1052FiniteConsumerChildren.far_growth
    (Erdos1052FiniteConsumerChildren.children_growth
      Erdos1052EndpointFermatAdmit.primePass bad) depth hp

theorem step (bad : List ℕ) (depth : ℕ) {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hbad : ∀ v ∈ bad, ¬ v ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * potential bad depth p ≤ potential bad depth c :=
  Erdos1052IteratedConsumerPotential.weight_step
    Erdos1052FiniteConsumerChildren.far_growth
    (Erdos1052FiniteConsumerChildren.children_growth
      Erdos1052EndpointFermatAdmit.primePass bad) depth hc.two_le hp.two_le
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hc hc2 hp hp2 hd)
    (Erdos1052FiniteConsumerChildren.consumer_covered
      Erdos1052EndpointFermatAdmit.prime_admitted hc hc2 hp hp2 hd hsq hbad)

theorem path_bound (bad : List ℕ) (depth : ℕ) (g : ℕ → ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hdiv : ∀ p ∈ P, g p ∈ P → g p ∣ p + 1)
    (hsq : ∀ p ∈ P, g p ∈ P → ¬ g p * g p ∣ p + 1)
    (hbad : ∀ p ∈ P, g p ∈ P → ∀ v ∈ bad, ¬ v ∣ p + 1)
    (hinj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') :
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      ∏ q ∈ P.filter (fun q => g q ∉ P), potential bad depth q :=
  Erdos1052FiniteConsumerChildren.finite_path_bound
    Erdos1052EndpointFermatAdmit.primePass bad
    Erdos1052EndpointFermatAdmit.prime_admitted depth g P hP hdiv hsq hbad hinj

end Erdos1052CertifiedEndpointPath
/- END CertifiedEndpointPathUnchecked.lean -/

/- BEGIN EndpointForestDecompositionUnchecked.lean -/
/-! Priority forest decomposition for Dolcruz's endpoint packing method.
The selector always takes an unknown ordinary predecessor when one exists.
Each component has its own bottom root, allowing the forbidden-label mask
and the path potential to depend on that root. No numerical trace is used. -/
namespace Erdos1052EndpointForest
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child two_mul_le path_bound)

/-- Follow the parent until it leaves Q. The explicit decrease guard makes
this total even for an arbitrary function supplied outside a valid forest. -/
def rootMap (Q : Finset ℕ) (g : ℕ → ℕ) (p : ℕ) : ℕ :=
  if h : g p ∈ Q ∧ g p < p then rootMap Q g (g p) else p
termination_by p
decreasing_by exact h.2

theorem rootMap_step {Q : Finset ℕ} {g : ℕ → ℕ} {p : ℕ}
    (h : g p ∈ Q ∧ g p < p) : rootMap Q g p = rootMap Q g (g p) := by
  rw [rootMap, dif_pos h]

theorem rootMap_stop {Q : Finset ℕ} {g : ℕ → ℕ} {p : ℕ}
    (h : g p ∉ Q) : rootMap Q g p = p := by
  rw [rootMap, dif_neg (fun hp => h hp.1)]

def roots (Q : Finset ℕ) (g : ℕ → ℕ) : Finset ℕ :=
  Q.filter (fun p => g p ∉ Q)
def component (Q : Finset ℕ) (g : ℕ → ℕ) (r : ℕ) : Finset ℕ :=
  Q.filter (fun p => rootMap Q g p = r)

theorem rootMap_spec (Q : Finset ℕ) (g : ℕ → ℕ)
    (hdown : ∀ p ∈ Q, g p ∈ Q → g p < p) :
    ∀ p ∈ Q, rootMap Q g p ∈ Q ∧ g (rootMap Q g p) ∉ Q ∧ rootMap Q g p ≤ p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
      intro hp
      by_cases hg : g p ∈ Q
      · have hlt := hdown p hp hg
        have hh := ih (g p) hlt hg
        rw [rootMap_step ⟨hg, hlt⟩]
        exact ⟨hh.1, hh.2.1, hh.2.2.trans hlt.le⟩
      · rw [rootMap_stop hg]
        exact ⟨hp, hg, le_rfl⟩

theorem rootMap_mem_roots {Q : Finset ℕ} {g : ℕ → ℕ}
    (hdown : ∀ p ∈ Q, g p ∈ Q → g p < p) {p : ℕ} (hp : p ∈ Q) :
    rootMap Q g p ∈ roots Q g := by
  have hh := rootMap_spec Q g hdown p hp
  exact Finset.mem_filter.mpr ⟨hh.1, hh.2.1⟩

theorem parent_same_component {Q : Finset ℕ} {g : ℕ → ℕ}
    (hdown : ∀ p ∈ Q, g p ∈ Q → g p < p)
    {p r : ℕ} (hp : p ∈ component Q g r) (hg : g p ∈ Q) :
    g p ∈ component Q g r := by
  obtain ⟨hpQ, hr⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hg, ?_⟩
  exact (rootMap_step ⟨hg, hdown p hpQ hg⟩).symm.trans hr

/-- Every parent edge belongs to a vertex strictly above its own bottom root. -/
theorem component_root_lt {Q : Finset ℕ} {g : ℕ → ℕ}
    (hdown : ∀ p ∈ Q, g p ∈ Q → g p < p)
    {p r : ℕ} (hp : p ∈ component Q g r) (hg : g p ∈ Q) : r < p := by
  obtain ⟨hpQ, hr⟩ := Finset.mem_filter.mp hp
  have hle := (rootMap_spec Q g hdown (g p) hg).2.2
  have he := rootMap_step ⟨hg, hdown p hpQ hg⟩
  rw [← he, hr] at hle
  exact hle.trans_lt (hdown p hpQ hg)

theorem component_roots {Q : Finset ℕ} {g : ℕ → ℕ}
    (hdown : ∀ p ∈ Q, g p ∈ Q → g p < p)
    {r : ℕ} (hr : r ∈ roots Q g) :
    (component Q g r).filter (fun p => g p ∉ component Q g r) = {r} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hgp⟩
    have hg : g p ∉ Q := fun h => hgp (parent_same_component hdown hp h)
    have he := (Finset.mem_filter.mp hp).2
    exact (rootMap_stop hg).symm.trans he
  · rintro rfl
    obtain ⟨hrQ, hgr⟩ := Finset.mem_filter.mp hr
    refine ⟨Finset.mem_filter.mpr ⟨hrQ, rootMap_stop hgr⟩, ?_⟩
    exact fun h => hgr (Finset.mem_filter.mp h).1

/-- A different path potential may be used in each root component. -/
theorem component_product_bound {Q : Finset ℕ} {g : ℕ → ℕ} (W : ℕ → ℕ → ℚ)
    (hpos : ∀ p ∈ Q, 0 < p)
    (hdown : ∀ p ∈ Q, g p ∈ Q → g p < p)
    (hinj : ∀ p ∈ Q, ∀ p' ∈ Q, g p ∈ Q → g p = g p' → p = p')
    {r : ℕ} (hr : r ∈ roots Q g)
    (hterminal : ∀ p ∈ Q, rootMap Q g p = r → 1 + 1 / (p : ℚ) ≤ W r p)
    (hstep : ∀ p ∈ Q, rootMap Q g p = r → g p ∈ Q →
      (1 + 1 / (g p : ℚ)) * W r p ≤ W r (g p)) :
    ∏ p ∈ component Q g r, (1 + 1 / (p : ℚ)) ≤ W r r := by
  have hh := path_bound g (W r) (component Q g r).card (component Q g r) rfl
    (fun p hp => hpos p (Finset.mem_filter.mp hp).1)
    (fun p hp hg => hdown p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hg).1)
    (fun p hp p' hp' hg he => hinj p (Finset.mem_filter.mp hp).1 p'
      (Finset.mem_filter.mp hp').1 (Finset.mem_filter.mp hg).1 he)
    (fun p hp => hterminal p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
    (fun p hp hg => hstep p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
      (Finset.mem_filter.mp hg).1)
  rw [component_roots hdown hr, Finset.prod_singleton] at hh
  exact hh

theorem product_bound {Q : Finset ℕ} {g : ℕ → ℕ} (W : ℕ → ℕ → ℚ)
    (hpos : ∀ p ∈ Q, 0 < p)
    (hdown : ∀ p ∈ Q, g p ∈ Q → g p < p)
    (hinj : ∀ p ∈ Q, ∀ p' ∈ Q, g p ∈ Q → g p = g p' → p = p')
    (hterminal : ∀ r ∈ roots Q g, ∀ p ∈ Q, rootMap Q g p = r →
      1 + 1 / (p : ℚ) ≤ W r p)
    (hstep : ∀ r ∈ roots Q g, ∀ p ∈ Q, rootMap Q g p = r → g p ∈ Q →
      (1 + 1 / (g p : ℚ)) * W r p ≤ W r (g p)) :
    ∏ p ∈ Q, (1 + 1 / (p : ℚ)) ≤ ∏ r ∈ roots Q g, W r r := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := rootMap Q g) (t := roots Q g)
    (fun p hp => rootMap_mem_roots hdown hp)]
  refine Finset.prod_le_prod (fun r hr => Finset.prod_nonneg fun p hp => by positivity) ?_
  intro r hr
  exact component_product_bound W hpos hdown hinj hr (hterminal r hr) (hstep r hr)

/-- The selected parent is always unknown, unless all ordinary factors of
its successor are already known. `F` is the available ordinary label set. -/
structure PriorityForest (P K F : Finset ℕ) where
  parent : ℕ → ℕ
  divides : ∀ q ∈ P \ K, parent q ∣ q + 1
  inside : ∀ q ∈ P \ K, parent q ≠ 1 → parent q ∈ P \ K
  ordinary_parent : ∀ q ∈ P \ K, parent q ∈ P \ K → parent q ≠ 3
  root_iff : ∀ q ∈ P \ K, parent q ∉ P \ K ↔ parent q = 1
  descending : ∀ q ∈ P \ K, parent q ∈ P \ K → parent q < q
  injective : ∀ q ∈ P \ K, ∀ q' ∈ P \ K,
    parent q ∈ P \ K → parent q = parent q' → q = q'
  root_factors : ∀ q ∈ P \ K, parent q ∉ P \ K →
    ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ F

theorem priority_forest {P K F : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hKP : K ⊆ P)
    (hclosure : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hunique : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (hopen : ∀ c ∈ K, (∀ x ∈ K, ¬ c ∣ x + 1) → c ∈ F) :
    Nonempty (PriorityForest P K F) := by
  classical
  obtain ⟨g, hg⟩ := exists_child (insert 3 K)
  have hprop : ∀ q ∈ P, g q ≠ 1 →
      (g q).Prime ∧ g q ≠ 2 ∧ g q ≠ 3 ∧ g q ∉ K ∧ g q ∈ P ∧ 2 * g q ≤ q + 1 := by
    intro q hq h1
    obtain ⟨hc, hc2, hcN⟩ := (hg q).2.2.1 h1
    have hc3 : g q ≠ 3 := fun he => hcN (by simp [he])
    have hcK : g q ∉ K := fun h => hcN (Finset.mem_insert_of_mem h)
    exact ⟨hc, hc2, hc3, hcK, hclosure _ hc hc2 hc3 q hq (hg q).1,
      two_mul_le hc hc2 (hP q hq).1 (hP q hq).2 (hg q).1⟩
  have hinside : ∀ q ∈ P \ K, g q ≠ 1 → g q ∈ P \ K := by
    intro q hq h1
    have hh := hprop q (Finset.mem_sdiff.mp hq).1 h1
    exact Finset.mem_sdiff.mpr ⟨hh.2.2.2.2.1, hh.2.2.2.1⟩
  have hone : ∀ {q : ℕ}, g q ∈ P \ K → g q ≠ 1 := by
    intro q hq he
    have hh := (hP (g q) (Finset.mem_sdiff.mp hq).1).1
    rw [he] at hh
    exact Nat.not_prime_one hh
  refine ⟨{
    parent := g
    divides := fun q _ => (hg q).1
    inside := hinside
    ordinary_parent := fun q hq hpar => (hprop q (Finset.mem_sdiff.mp hq).1 (hone hpar)).2.2.1
    root_iff := ?_
    descending := ?_
    injective := ?_
    root_factors := ?_ }⟩
  · intro q hq
    exact ⟨fun hout => by by_contra hn; exact hout (hinside q hq hn),
      fun he hin => hone hin he⟩
  · intro q hq hpar
    have hh := hprop q (Finset.mem_sdiff.mp hq).1 (hone hpar)
    have hlow := hh.1.two_le
    have hmul := hh.2.2.2.2.2
    omega
  · intro q hq q' hq' hpar he
    have hh := hprop q (Finset.mem_sdiff.mp hq).1 (hone hpar)
    exact hunique _ hh.1 hh.2.1 hh.2.2.1 q (Finset.mem_sdiff.mp hq).1
      q' (Finset.mem_sdiff.mp hq').1 (hg q).1 (by rw [he]; exact (hg q').1)
  · intro q hq hout c hc hc2 hc3 hd
    have h1 : g q = 1 := by by_contra hn; exact hout (hinside q hq hn)
    have hcN := (hg q).2.1 h1 c hc hc2 hd
    have hcK : c ∈ K := (Finset.mem_insert.mp hcN).resolve_left hc3
    apply hopen c hcK
    intro x hx hcx
    have he := hunique c hc hc2 hc3 q (Finset.mem_sdiff.mp hq).1 x (hKP hx) hd hcx
    exact (Finset.mem_sdiff.mp hq).2 (he.symm ▸ hx)

end Erdos1052EndpointForest
/- END EndpointForestDecompositionUnchecked.lean -/

/- BEGIN CertifiedEndpointForestUnchecked.lean -/
/-! Global-mask composition of priority endpoint forests and certified path
potentials. This is suitable for the global sole-three ledger. A merely
local nonseed reserve needs an additional finite-depth path argument. -/
namespace Erdos1052CertifiedEndpointForest
open scoped BigOperators
open Erdos1052EndpointForest
open Erdos1052CertifiedEndpointPath (potential)

theorem product_bound {P K F : Finset ℕ} (forest : PriorityForest P K F)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hsquare : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ P, ¬ c * c ∣ p + 1)
    (bad : ℕ → List ℕ) (depth : ℕ)
    (hbad : ∀ r ∈ roots (P \ K) forest.parent,
      ∀ p ∈ P \ K, r < p → ∀ v ∈ bad r, ¬ v ∣ p + 1) :
    ∏ p ∈ P \ K, (1 + 1 / (p : ℚ)) ≤
      ∏ r ∈ roots (P \ K) forest.parent, potential (bad r) depth r := by
  apply Erdos1052EndpointForest.product_bound
    (fun r p => potential (bad r) depth p)
    (fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1.pos)
    forest.descending forest.injective
  · intro r hr p hp hroot
    exact Erdos1052CertifiedEndpointPath.one_add_le (bad r) depth
      (hP p (Finset.mem_sdiff.mp hp).1).1.two_le
  · intro r hr p hp hroot hpar
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hcP := (Finset.mem_sdiff.mp hpar).1
    have hc3 := forest.ordinary_parent p hp hpar
    have hlt : r < p := component_root_lt forest.descending
      (Finset.mem_filter.mpr ⟨hp, hroot⟩) hpar
    exact Erdos1052CertifiedEndpointPath.step (bad r) depth
      (hP _ hcP).1 (hP _ hcP).2 (hP p hpP).1 (hP p hpP).2
      (forest.divides p hp)
      (hsquare _ (hP _ hcP).1 (hP _ hcP).2 hc3 p hpP)
      (hbad r hr p hp hlt)

end Erdos1052CertifiedEndpointForest
/- END CertifiedEndpointForestUnchecked.lean -/

/- BEGIN EndpointMersenneTailUnchecked.lean -/
/-! Reuse the kernel-checked finite Mersenne classification through exponent89
for root-specific endpoint potentials. This avoids a new dynamic tail proof.
The bound is valid at every N; on all observed e7 windows it is sharper than
the sixteen-exponent tail used in Dolcruz's numerical replay. -/
namespace Erdos1052EndpointMersenneTail
open scoped BigOperators
open Erdos1052SupportedMersenneProduct (survivors weight cutoff)
open Erdos1052CertifiedEndpointPath (potential)

def tail (N : ℕ) : ℚ :=
  (∏ q ∈ survivors [] [] N, weight q) *
    (((cutoff : ℚ) + 1) / ((cutoff : ℚ) - 3))

theorem product_bound (bad : ℕ → List ℕ) (depth : ℕ) (R : Finset ℕ)
    (N : ℕ) (hN : 5 ≤ N)
    (hprime : ∀ q ∈ R, q.Prime)
    (hpow : ∀ q ∈ R, ∃ k, q + 1 = 2 ^ k)
    (hRN : ∀ q ∈ R, N ≤ q) :
    ∏ q ∈ R, potential (bad q) depth q ≤ tail N := by
  apply Erdos1052SupportedMersenneProduct.supported_product_bound
    (fun q => potential (bad q) depth q) R [] [] N hN hprime hpow hRN
    (fun q _ => by simp) (fun q _ => by simp)
  intro q hq
  refine ⟨?_, Erdos1052CertifiedEndpointPath.le_B (bad q) depth (hprime q hq).two_le⟩
  exact (show (0 : ℚ) ≤ 1 + 1 / (q : ℚ) by positivity).trans
    (Erdos1052CertifiedEndpointPath.one_add_le (bad q) depth (hprime q hq).two_le)

end Erdos1052EndpointMersenneTail
/- END EndpointMersenneTailUnchecked.lean -/

/- BEGIN EndpointRootCutoffUnchecked.lean -/
/-! Complete finite-root cutoff: non-pure near options enter the packing DP;
pure near options enter a finite product; all remaining pure roots use the
kernel-checked Mersenne tail. The maximum with one only totalizes the value
function on irrelevant integers, and is equality on every actual prime. -/
namespace Erdos1052EndpointRootCutoff
open scoped BigOperators
open EndpointPacking
open Erdos1052EndpointFiniteRootPacking
open Erdos1052CertifiedEndpointPath (potential)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti two_pow_of_no_odd_prime)

def pathValue (bad : ℕ → List ℕ) (depth q : ℕ) : ℚ :=
  max 1 (potential (bad q) depth q)

theorem pathValue_one_le (bad : ℕ → List ℕ) (depth q : ℕ) :
    1 ≤ pathValue bad depth q := le_max_left _ _

theorem pathValue_nonneg (bad : ℕ → List ℕ) (depth q : ℕ) :
    0 ≤ pathValue bad depth q := zero_le_one.trans (pathValue_one_le bad depth q)

theorem pathValue_eq (bad : ℕ → List ℕ) (depth : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    pathValue bad depth q = potential (bad q) depth q := by
  apply max_eq_right
  exact (le_add_of_nonneg_right (by positivity : (0 : ℚ) ≤ 1 / (q : ℚ))).trans
    (Erdos1052CertifiedEndpointPath.one_add_le (bad q) depth hq)

def farWeight (B : ℕ) : ℚ := ((B : ℚ) + 1) / ((B : ℚ) - 1)

theorem farWeight_one_le {B : ℕ} (hB : 2 ≤ B) : 1 ≤ farWeight B := by
  have hBq : (2 : ℚ) ≤ B := by exact_mod_cast hB
  unfold farWeight
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem pathValue_far (bad : ℕ → List ℕ) (depth : ℕ) {B q : ℕ}
    (hB : 2 ≤ B) (hBq : B ≤ q) : pathValue bad depth q ≤ farWeight B := by
  rw [pathValue_eq bad depth (hB.trans hBq)]
  exact (Erdos1052CertifiedEndpointPath.le_B (bad q) depth (hB.trans hBq)).trans
    (B_anti hB hBq)

theorem pure_root_pow {F : Finset ℕ} {q : ℕ}
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ F)
    (hzero : ¬ 1 ≤ cost F q) : ∃ k, q + 1 = 2 ^ k := by
  apply two_pow_of_no_odd_prime
  intro c hc hc2 hd
  by_cases hc3 : c = 3
  · subst c
    have hv := (show Nat.Prime 3 by decide).factorization_pos_of_dvd (by omega) hd
    unfold cost at hzero
    omega
  · have hmem : c ∈ F.filter (fun r => r ∣ q + 1) :=
      Finset.mem_filter.mpr ⟨hknown c hc hc2 hc3 hd, hd⟩
    have hpos := Finset.card_pos.mpr ⟨c, hmem⟩
    unfold cost at hzero
    omega

def pureOptions (F : Finset ℕ) (qs : List ℕ) : Finset ℕ :=
  qs.toFinset.filter (fun q => ¬ 1 ≤ cost F q)

def pureBound (F : Finset ℕ) (qs : List ℕ) (bad : ℕ → List ℕ)
    (depth B : ℕ) : ℚ :=
  (∏ q ∈ pureOptions F qs, pathValue bad depth q) *
    Erdos1052EndpointMersenneTail.tail (B + 1)

theorem pure_product_bound {R F : Finset ℕ} {qs : List ℕ} {B : ℕ}
    (bad : ℕ → List ℕ) (depth : ℕ) (hB : 4 ≤ B)
    (hprime : ∀ q ∈ R, q.Prime)
    (hknown : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ F)
    (hcover : ∀ q ∈ R, q ≤ B → q ∈ qs) :
    ∏ q ∈ R.filter (fun q => ¬ 1 ≤ cost F q), pathValue bad depth q ≤
      pureBound F qs bad depth B := by
  classical
  let S := R.filter (fun q => ¬ 1 ≤ cost F q)
  let T := S.filter (fun q => ¬ q ≤ B)
  have hsub : S.filter (fun q => q ≤ B) ⊆ pureOptions F qs := by
    intro q hq
    obtain ⟨hqS, hqB⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqR, hq0⟩ := Finset.mem_filter.mp hqS
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hcover q hqR hqB), hq0⟩
  have hnear : ∏ q ∈ S.filter (fun q => q ≤ B), pathValue bad depth q ≤
      ∏ q ∈ pureOptions F qs, pathValue bad depth q :=
    Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun q _ => pathValue_nonneg bad depth q)
      (fun q _ _ => pathValue_one_le bad depth q)
  have hTp : ∀ q ∈ T, q.Prime := fun q hq =>
    hprime q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hfar : ∏ q ∈ T, pathValue bad depth q ≤
      Erdos1052EndpointMersenneTail.tail (B + 1) := by
    have heq : (∏ q ∈ T, pathValue bad depth q) =
        ∏ q ∈ T, potential (bad q) depth q := by
      apply Finset.prod_congr rfl
      intro q hq
      exact pathValue_eq bad depth (hTp q hq).two_le
    rw [heq]
    apply Erdos1052EndpointMersenneTail.product_bound bad depth T (B + 1)
      (by omega) hTp
    · intro q hq
      obtain ⟨hqS, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqR, hq0⟩ := Finset.mem_filter.mp hqS
      exact pure_root_pow (hknown q hqR) hq0
    · intro q hq
      have := (Finset.mem_filter.mp hq).2
      omega
  have hfar0 : (0 : ℚ) ≤ ∏ q ∈ T, pathValue bad depth q :=
    Finset.prod_nonneg (fun q _ => pathValue_nonneg bad depth q)
  have htail0 := hfar0.trans hfar
  change (∏ q ∈ S, pathValue bad depth q) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => q ≤ B)]
  exact mul_le_mul hnear hfar hfar0
    (Finset.prod_nonneg (fun q _ => pathValue_nonneg bad depth q))

def rootBound (F : Finset ℕ) (b : ℕ) (qs : List ℕ)
    (bad : ℕ → List ℕ) (depth B : ℕ) : ℚ :=
  prunedBound (farWeight B)
      (packingOptions F (pathValue bad depth) (pathValue_nonneg bad depth) qs) F b *
    pureBound F qs bad depth B

theorem root_product_bound {R F : Finset ℕ} {qs : List ℕ} {B b : ℕ}
    (bad : ℕ → List ℕ) (depth : ℕ) (hB : 4 ≤ B) (hqs : qs.Nodup)
    (hprime : ∀ q ∈ R, q.Prime)
    (hknown : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ F)
    (hcover : ∀ q ∈ R, q ≤ B → q ∈ qs)
    (hunique : ∀ c ∈ F, ∀ p ∈ R, ∀ q ∈ R,
      c ∣ p + 1 → c ∣ q + 1 → p = q)
    (hbudget : ∑ q ∈ R, (q + 1).factorization 3 ≤ b) :
    ∏ q ∈ R, potential (bad q) depth q ≤ rootBound F b qs bad depth B := by
  have hpure := pure_product_bound bad depth hB hprime hknown hcover
  have hM : 0 ≤ pureBound F qs bad depth B :=
    (Finset.prod_nonneg (fun q _ => pathValue_nonneg bad depth q)).trans hpure
  have hu := finite_root_bound (pathValue_nonneg bad depth)
    (farWeight_one_le (by omega : 2 ≤ B)) hqs hcover hunique hbudget
    (fun q _ hqB => pathValue_far bad depth (by omega) (by omega)) hpure hM
  have heq : (∏ q ∈ R, pathValue bad depth q) =
      ∏ q ∈ R, potential (bad q) depth q := by
    apply Finset.prod_congr rfl
    intro q hq
    exact pathValue_eq bad depth (hprime q hq).two_le
  simpa only [heq, rootBound] using hu

/-- The finite root calculation now bounds every remaining support vertex
through the priority forest, so a checked rational gap refutes the state. -/
theorem forest_cutoff {P K F : Finset ℕ} {qs : List ℕ} {B b : ℕ}
    {prefixWeight lower : ℚ}
    (forest : Erdos1052EndpointForest.PriorityForest P K F)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hsquare : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1)
    (bad : ℕ → List ℕ) (depth : ℕ) (hB : 4 ≤ B) (hqs : qs.Nodup)
    (hbad : ∀ r ∈ Erdos1052EndpointForest.roots (P \ K) forest.parent,
      ∀ p ∈ P \ K, r < p → ∀ v ∈ bad r, ¬ v ∣ p + 1)
    (hcover : ∀ q ∈ Erdos1052EndpointForest.roots (P \ K) forest.parent,
      q ≤ B → q ∈ qs)
    (hunique : ∀ c ∈ F, ∀ p ∈ P \ K, ∀ q ∈ P \ K,
      c ∣ p + 1 → c ∣ q + 1 → p = q)
    (hbudget : ∑ q ∈ Erdos1052EndpointForest.roots (P \ K) forest.parent,
      (q + 1).factorization 3 ≤ b)
    (hprefix : 0 ≤ prefixWeight)
    (hlower : lower ≤ prefixWeight * ∏ p ∈ P \ K, (1 + 1 / (p : ℚ)))
    (hcheck : prefixWeight * rootBound F b qs bad depth B < lower) : False := by
  have hforest := Erdos1052CertifiedEndpointForest.product_bound
    forest hP hsquare bad depth hbad
  have hroots := root_product_bound
    (R := Erdos1052EndpointForest.roots (P \ K) forest.parent)
    (F := F) (qs := qs) bad depth hB hqs
    (fun q hq => (hP q (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1).1)
    (fun q hq => forest.root_factors q (Finset.mem_filter.mp hq).1
      (Finset.mem_filter.mp hq).2)
    hcover
    (fun c hc p hp q hq => hunique c hc p (Finset.mem_filter.mp hp).1
      q (Finset.mem_filter.mp hq).1) hbudget
  have hu := hforest.trans hroots
  exact (not_lt_of_ge (hlower.trans (mul_le_mul_of_nonneg_left hu hprefix))) hcheck

end Erdos1052EndpointRootCutoff
/- END EndpointRootCutoffUnchecked.lean -/

/- BEGIN EndpointPrefixRecursionUnchecked.lean -/
/-! Least-prime prefix transitions and an abstract finite endpoint checker.
The numerical cutoff predicate is untrusted until a separate theorem shows
that its acceptance excludes all supports whose remaining primes exceed
its cutoff. Candidate rows are the complete, Fermat-filtered specification.
No inference depends on the choice of window, cutoff, child indices, or fuel.
At fuel zero a state must match a previously proved boundary contradiction;
passing no boundary states gives an ordinary closed finite proof. -/
namespace Erdos1052EndpointPrefix
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

/-- The actual least prime outside the recorded prefix. -/
def Next (P : Finset ℕ) (X : List ℕ) (q : ℕ) : Prop :=
  q ∈ P ∧ q ∉ X ∧ ∀ p ∈ P, p ∉ X → q ≤ p

theorem exists_next {P : Finset ℕ} {X : List ℕ}
    (h : ∃ p ∈ P, p ∉ X) : ∃ q, Next P X q := by
  classical
  let Q := P \ X.toFinset
  have hQ : Q.Nonempty := by
    obtain ⟨p, hp, hpX⟩ := h
    exact ⟨p, Finset.mem_sdiff.mpr ⟨hp, by simpa using hpX⟩⟩
  let q := Q.min' hQ
  have hq : q ∈ Q := Finset.min'_mem Q hQ
  obtain ⟨hqP, hqX⟩ := Finset.mem_sdiff.mp hq
  refine ⟨q, hqP, by simpa using hqX, ?_⟩
  intro p hp hpX
  exact Finset.min'_le Q p (Finset.mem_sdiff.mpr ⟨hp, by simpa using hpX⟩)

theorem next_ge {P : Finset ℕ} {X Y : List ℕ} {N q : ℕ}
    (h : St P X Y N) (hq : Next P X q) : N ≤ q := by
  by_contra hh
  exact hq.2.1 (h.2.2.2 q hq.1 (by omega))

/-- Recording the actual next prime also certifies every smaller prime. -/
theorem next_incl {P : Finset ℕ} {X Y : List ℕ} {N q : ℕ}
    (h : St P X Y N) (hq : Next P X q) : St P (q :: X) Y (q + 1) := by
  obtain ⟨hXP, hXn, hY, _⟩ := h
  refine ⟨?_, List.nodup_cons.mpr ⟨hq.2.1, hXn⟩, hY, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hq.1
    · exact hXP p hp
  · intro p hp hpq
    by_cases hpX : p ∈ X
    · exact List.mem_cons_of_mem _ hpX
    · have hqp := hq.2.2 p hp hpX
      have he : p = q := by omega
      exact List.mem_cons.mpr (Or.inl he)

/-- Prefix order is preserved independently of the weaker common state. -/
theorem next_known_lt {P : Finset ℕ} {X Y : List ℕ} {N q : ℕ}
    (h : St P X Y N) (hX : ∀ x ∈ X, x < N) (hq : Next P X q) :
    ∀ x ∈ q :: X, x < q + 1 := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · omega
  · have hxN := hX x hx
    have hNq := next_ge h hq
    omega

theorem next_ordinary {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N q : ℕ} (h : St P X Y N) (hq : Next P X q)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3)
    (hd : c ∣ q + 1) : c ∈ opens X := by
  have hcP := C.s1 c hc hc2 hc3 q hq.1 hd
  have htwo := two_mul_le hc hc2 (C.hP q hq.1).1 (C.hP q hq.1).2 hd
  have hcq : c < q := by have := hc.two_le; omega
  have hcX : c ∈ X := by
    by_contra hh
    have := hq.2.2 c hcP hh
    omega
  refine mem_opens hcX fun x hx hcx => ?_
  have he := C.s3 c hc hc2 hc3 q hq.1 x (h.1 x hx) hd hcx
  exact hq.2.1 (by rw [he]; exact hx)

/-- The definition of the remaining ledger records the next forbidden charge. -/
theorem ledger_next_dvd (X : List ℕ) :
    3 ^ 5 ∣ 3 ^ (ledgerLeft X + 1) * succProd X := by
  unfold ledgerLeft
  split_ifs with h1 h2 h3 h4
  · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
  · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
  · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3)
  · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4)
  · exact dvd_mul_right _ _

theorem remaining_budget {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N q : ℕ} (h : St P X Y N)
    (hqP : q ∈ P) (hqX : q ∉ X) : ¬ 3 ^ (ledgerLeft X + 1) ∣ q + 1 := by
  intro hd
  have hprod : (q + 1) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
    simpa only [Finset.prod_singleton] using
      (prod_mul_dvd h.1 h.2.1 (T := {q})
        (by intro p hp; have he := Finset.mem_singleton.mp hp; subst p; exact hqP)
        (by intro p hp; have he := Finset.mem_singleton.mp hp; subst p; exact hqX))
  exact C.led ((ledger_next_dvd X).trans ((Nat.mul_dvd_mul_right hd _).trans hprod))

/-- Canonical branch primes; duplicate row representations are irrelevant. -/
def candidates (X Y : List ℕ) (N B last : ℕ) : List ℕ :=
  (Erdos1052EndpointCanonicalOptions.primes (opens X) (ledgerLeft X) N B Y).filter
    (fun q => Nat.ble q last)

theorem next_candidate {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N B last q : ℕ} (h : St P X Y N)
    (hq : Next P X q) (hqB : q ≤ B) (hqlast : q ≤ last) :
    q ∈ candidates X Y N B last := by
  have hr := Erdos1052EndpointCanonicalOptions.prime_mem
    (fun c hc => (C.hP c (h.1 c (List.mem_filter.mp hc).1)).1)
    (C.hP q hq.1).1 (C.hP q hq.1).2
    (fun c hc hc2 hc3 hd => next_ordinary C h hq hc hc2 hc3 hd)
    (fun c hc hc2 hc3 => C.s6 c hc hc2 hc3 q hq.1)
    (remaining_budget C h hq.1 hq.2.1) (next_ge h hq) hqB
    (fun hqY => h.2.2.1 q hqY hq.1)
  apply List.mem_filter.mpr
  refine ⟨hr, ?_⟩
  exact Nat.ble_eq.mpr hqlast

/-- Nodes only provide guidance. Missing child indices reject a node;
extra child indices are ignored and have no mathematical effect. -/
structure Node where
  window : ℕ
  cutoff : ℕ
  children : List ℕ

def allChildren (f : ℕ → ℕ → Bool) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | q :: qs, i :: is => f q i && allChildren f qs is

theorem allChildren_sound {f : ℕ → ℕ → Bool} :
    ∀ qs is, allChildren f qs is = true → ∀ q ∈ qs, ∃ i, f q i = true
  | [], _, _, q, hq => by simp at hq
  | _ :: _, [], h, _, _ => by simp [allChildren] at h
  | p :: ps, i :: is, h, q, hq => by
    have hh : f p i = true ∧ allChildren f ps is = true := by
      simpa only [allChildren, Bool.and_eq_true] using h
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨i, hh.1⟩
    · exact allChildren_sound ps is hh.2 q hq

/-- `cutoffCheck X Y N B last` is required to refute every state in which
all unknown primes exceed `last`. Its proof is supplied by the endpoint
packing inequality; this generic recursion does not trust its implementation. -/
def check (nodes : ℕ → List ℕ → List ℕ → ℕ → Node)
    (cutoffCheck : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool)
    (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, X, Y, N => decide ((X,Y,N) ∈ holes)
  | fuel + 1, i, X, Y, N =>
    let node := nodes i X Y N
    Nat.ble node.cutoff node.window &&
      cutoffCheck X Y N node.window node.cutoff &&
      allChildren (fun q j => check nodes cutoffCheck holes fuel j (q :: X) Y (q + 1))
        (candidates X Y N node.window node.cutoff) node.children

theorem sound {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node)
    (cutoffCheck : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    (cutoff_sound : ∀ X Y N B last, St P X Y N →
      (∀ x ∈ X, x < N) → cutoffCheck X Y N B last = true →
      (∀ p ∈ P, p ∉ X → last < p) → False) :
    ∀ fuel i X Y N, St P X Y N → (∀ x ∈ X, x < N) → check nodes cutoffCheck holes fuel i X Y N = true → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro i X Y N h hX hc
    exact hholes X Y N (by simpa only [check, decide_eq_true_eq] using hc) h
  | succ fuel ih =>
    intro i X Y N h hX hc
    simp only [check, Bool.and_eq_true, Nat.ble_eq] at hc
    obtain ⟨⟨hcutB, hcut⟩, hchildren⟩ := hc
    have hex : ∃ p ∈ P, p ∉ X ∧ p ≤ (nodes i X Y N).cutoff := by
      by_contra hh
      apply cutoff_sound X Y N (nodes i X Y N).window (nodes i X Y N).cutoff h hX hcut
      intro p hp hpX
      by_contra hpgt
      exact hh ⟨p, hp, hpX, by omega⟩
    obtain ⟨p, hp, hpX, hplast⟩ := hex
    obtain ⟨q, hq⟩ := exists_next ⟨p, hp, hpX⟩
    have hqlast := le_trans (hq.2.2 p hp hpX) hplast
    have hqc := next_candidate C h hq (le_trans hqlast hcutB) hqlast
    obtain ⟨j, hj⟩ := allChildren_sound _ _ hchildren q hqc
    exact ih j (q :: X) Y (q + 1) (next_incl h hq) (next_known_lt h hX hq) hj

end Erdos1052EndpointPrefix
/- END EndpointPrefixRecursionUnchecked.lean -/

/- BEGIN EndpointPrefixLedgerUnchecked.lean -/
/-! The remaining ternary ledger for any unknown support, including the
priority-forest roots. If one endpoint exhausts this ledger, every later
vertex excludes the factor3; this justifies that endpoint's forbidden mask. -/
namespace Erdos1052EndpointPrefixLedger
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
open Erdos1052EndpointPrefix (ledger_next_dvd)

theorem remaining_product {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N : ℕ} (h : St P X Y N) {T : Finset ℕ}
    (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    ¬ 3 ^ (ledgerLeft X + 1) ∣ ∏ q ∈ T, (q + 1) := by
  intro hd
  exact C.led ((ledger_next_dvd X).trans
    ((Nat.mul_dvd_mul_right hd _).trans (prod_mul_dvd h.1 h.2.1 hT hTX)))

theorem remaining_charge {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N : ℕ} (h : St P X Y N) {T : Finset ℕ}
    (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    ∑ q ∈ T, (q + 1).factorization 3 ≤ ledgerLeft X := by
  apply Erdos1052EndpointResourceAllocation.sum_charge_le
    (fun q _ => (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl)
  exact remaining_product C h hT hTX

theorem zero_budget {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N p : ℕ} (h : St P X Y N)
    (hz : ledgerLeft X = 0) (hp : p ∈ P) (hpX : p ∉ X) :
    ¬ 3 ∣ p + 1 := by
  have hh := Erdos1052EndpointPrefix.remaining_budget C h hp hpX
  simpa only [hz, zero_add, pow_one] using hh

/-- The inequality form is convenient for an executable mask. An impossible
endpoint with excess charge is harmless because the same argument refutes it. -/
theorem exhausted_endpoint {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N q p : ℕ} (h : St P X Y N)
    (hqP : q ∈ P) (hqX : q ∉ X)
    (hpP : p ∈ P) (hpX : p ∉ X) (hqp : q ≠ p)
    (hcharge : ledgerLeft X ≤ (q + 1).factorization 3) :
    ¬ 3 ∣ p + 1 := by
  intro hd
  have hpcharge := Nat.prime_three.factorization_pos_of_dvd (by omega) hd
  have hT : ({q,p} : Finset ℕ) ⊆ P := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hqP
    · exact hpP
  have hTX : ∀ r ∈ ({q,p} : Finset ℕ), r ∉ X := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hqX
    · exact hpX
  have hh := remaining_charge C h hT hTX
  have hsum : (q + 1).factorization 3 + (p + 1).factorization 3 ≤ ledgerLeft X := by
    simpa [hqp] using hh
  omega

end Erdos1052EndpointPrefixLedger
/- END EndpointPrefixLedgerUnchecked.lean -/

/- BEGIN EndpointAbundanceFloorUnchecked.lean -/
/-! The next-prime floor used by the endpoint search follows directly from
its abundance upper bound. The exact seed correction is not discarded from
the final contradiction; this lemma only uses the strict upper ratio243/128. -/
namespace Erdos1052EndpointAbundanceFloor
open Erdos1052Sole3FiveOddCertificate

def floor (X : List ℕ) (N : ℕ) : ℕ :=
  max N (128 * succProd X / (243 * X.prod - 128 * succProd X) + 1)

theorem prefix_lt {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N : ℕ} (h : St P X Y N) :
    128 * succProd X < 243 * X.prod := by
  by_contra hh
  have hc : upOk X = true := by
    unfold upOk
    apply decide_eq_true
    omega
  exact up_kill C h hc

theorem unknown_ge {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N p : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) : floor X N ≤ p := by
  have hN : N ≤ p := by
    by_contra hh
    exact hpX (h.2.2.2 p hp (by omega))
  have hsmall : 128 * succProd X * (p + 1) < 243 * X.prod * p := by
    by_contra hh
    have hh' : 2 * 243 * (p * X.prod) ≤ 256 * ((p + 1) * succProd X) := by
      nlinarith only [hh]
    have hc : upOk (p :: X) = true := by
      simpa only [upOk, List.prod_cons, succProd, List.map_cons,
        decide_eq_true_eq] using hh'
    exact up_kill C (incl h hp hpX) hc
  let d := 243 * X.prod - 128 * succProd X
  have hprefix := prefix_lt C h
  have hd : 0 < d := Nat.sub_pos_of_lt hprefix
  have he : d + 128 * succProd X = 243 * X.prod :=
    Nat.sub_add_cancel (le_of_lt hprefix)
  have he' := congrArg (fun z : ℕ => p * z) he
  have hmul : 128 * succProd X < p * d := by
    nlinarith only [hsmall, he']
  have hdiv : 128 * succProd X / d < p := (Nat.div_lt_iff_lt_mul hd).mpr hmul
  simpa only [floor, d, Nat.succ_eq_add_one] using
    (max_le hN (Nat.succ_le_of_lt hdiv))

theorem raised_state {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N : ℕ} (h : St P X Y N) : St P X Y (floor X N) := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro p hp hpf
  by_contra hpX
  have := unknown_ge C h hp hpX
  omega

theorem known_lt {X : List ℕ} {N : ℕ} (hX : ∀ x ∈ X, x < N) :
    ∀ x ∈ X, x < floor X N := by
  intro x hx
  exact lt_of_lt_of_le (hX x hx) (le_max_left _ _)

end Erdos1052EndpointAbundanceFloor
/- END EndpointAbundanceFloorUnchecked.lean -/

/- BEGIN EndpointRaisedPrefixRecursionUnchecked.lean -/
/-! The prefix checker first raises its threshold using the proved abundance
floor. Guidance may therefore reproduce the numerical search exactly. Its
fuel-zero boundaries still use the recorded, unraised state, so independently
checked subtrees can be joined without recomputing their boundary records. -/
namespace Erdos1052EndpointRaisedPrefix
open Erdos1052Sole3FiveOddCertificate (Ctx St)
open Erdos1052EndpointPrefix
open Erdos1052EndpointAbundanceFloor (floor raised_state known_lt)

def check (nodes : ℕ → List ℕ → List ℕ → ℕ → Node)
    (cutoffCheck : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool)
    (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, X, Y, N => decide ((X,Y,N) ∈ holes)
  | fuel + 1, i, X, Y, N =>
    let lo := floor X N
    let node := nodes i X Y lo
    Nat.ble node.cutoff node.window &&
      cutoffCheck X Y lo node.window node.cutoff &&
      allChildren (fun q j => check nodes cutoffCheck holes fuel j (q :: X) Y (q + 1))
        (candidates X Y lo node.window node.cutoff) node.children

theorem sound {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node)
    (cutoffCheck : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    (cutoff_sound : ∀ X Y N B last, St P X Y N →
      (∀ x ∈ X, x < N) → cutoffCheck X Y N B last = true →
      (∀ p ∈ P, p ∉ X → last < p) → False) :
    ∀ fuel i X Y N, St P X Y N → (∀ x ∈ X, x < N) →
      check nodes cutoffCheck holes fuel i X Y N = true → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro i X Y N h hX hc
    exact hholes X Y N (by simpa only [check, decide_eq_true_eq] using hc) h
  | succ fuel ih =>
    intro i X Y N h hX hc
    let lo := floor X N
    have hl : St P X Y lo := raised_state C h
    have hXl : ∀ x ∈ X, x < lo := known_lt hX
    simp only [check, Bool.and_eq_true, Nat.ble_eq] at hc
    obtain ⟨⟨hcutB, hcut⟩, hchildren⟩ := hc
    have hex : ∃ p ∈ P, p ∉ X ∧ p ≤ (nodes i X Y lo).cutoff := by
      by_contra hh
      apply cutoff_sound X Y lo (nodes i X Y lo).window (nodes i X Y lo).cutoff hl hXl hcut
      intro p hp hpX
      by_contra hpgt
      exact hh ⟨p, hp, hpX, by omega⟩
    obtain ⟨p, hp, hpX, hplast⟩ := hex
    obtain ⟨q, hq⟩ := exists_next ⟨p, hp, hpX⟩
    have hqlast := le_trans (hq.2.2 p hp hpX) hplast
    have hqc := next_candidate C hl hq (le_trans hqlast hcutB) hqlast
    obtain ⟨j, hj⟩ := allChildren_sound _ _ hchildren q hqc
    exact ih j (q :: X) Y (q + 1) (next_incl h hq) (next_known_lt h hX hq) hj

end Erdos1052EndpointRaisedPrefix
/- END EndpointRaisedPrefixRecursionUnchecked.lean -/

/- BEGIN EndpointPrefixBadMasksUnchecked.lean -/
/-! Exact small-label masks used by Dolcruz's depth-three endpoint weights.
Ordinary labels may be globally absent, unavailable below the next threshold,
or spent by this root. The ternary ledger supplies the separate final case.
Append after EndpointSpentLabels. -/
namespace Erdos1052EndpointPrefixBadMasks

def small : List ℕ := [3, 5, 7, 11, 13]

def bad (F Y : List ℕ) (lo b q : ℕ) : List ℕ :=
  small.filter fun v => if v == 3 then
    decide (b = 0 ∨ (q + 1).factorization 3 = b)
  else decide (v ∈ Y ∨ (v < lo ∧ v ∉ F) ∨ (v ∈ F ∧ v ∣ q + 1))

theorem small_prime : ∀ v ∈ small, v.Prime ∧ v ≠ 2 := by
  intro v hv
  simp only [small, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem bad_sound {P : Finset ℕ} {X F Y : List ℕ} {lo b r p : ℕ}
    (hXP : ∀ x ∈ X, x ∈ P)
    (hprefix : ∀ x ∈ P, x < lo → x ∈ X)
    (hYP : ∀ y ∈ Y, y ∉ P)
    (hclosure : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hunique : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ P, ∀ q ∈ P, c ∣ p + 1 → c ∣ q + 1 → p = q)
    (hopen : ∀ c ∈ X, (∀ x ∈ X, ¬ c ∣ x + 1) → c ∈ F)
    (hzero : b = 0 → ∀ p ∈ P, p ∉ X → ¬ 3 ∣ p + 1)
    (hfull : ∀ r ∈ P, r ∉ X → (r + 1).factorization 3 = b →
      ∀ p ∈ P, p ∉ X → r < p → ¬ 3 ∣ p + 1)
    (hrP : r ∈ P) (hrX : r ∉ X) (hpP : p ∈ P) (hpX : p ∉ X)
    (hrp : r < p) : ∀ v ∈ bad F Y lo b r, ¬ v ∣ p + 1 := by
  intro v hv
  obtain ⟨hvs, hv⟩ := List.mem_filter.mp hv
  obtain ⟨hvp, hv2⟩ := small_prime v hvs
  by_cases hv3 : v = 3
  · subst v
    have hh : b = 0 ∨ (r + 1).factorization 3 = b := by
      simpa only [beq_self_eq_true, if_true, decide_eq_true_eq] using hv
    rcases hh with hb | hr
    · exact hzero hb p hpP hpX
    · exact hfull r hrP hrX hr p hpP hpX hrp
  · have hh : v ∈ Y ∨ (v < lo ∧ v ∉ F) ∨ (v ∈ F ∧ v ∣ r + 1) := by
      simpa only [beq_iff_eq, hv3, if_false, decide_eq_true_eq] using hv
    rcases hh with hy | ⟨hvlo, hvF⟩ | ⟨_, hvused⟩
    · exact Erdos1052EndpointSpentLabels.absent_source
        (hclosure v hvp hv2 hv3) (hYP v hy) hpP
    · exact Erdos1052EndpointSpentLabels.unavailable_source hXP hprefix
        (hclosure v hvp hv2 hv3) (hunique v hvp hv2 hv3)
        (hopen v) hvlo hvF hpP hpX
    · exact Erdos1052EndpointSpentLabels.endpoint_spent_source
        (hunique v hvp hv2 hv3) hrP hpP (Nat.ne_of_lt hrp) hvused

end Erdos1052EndpointPrefixBadMasks
/- END EndpointPrefixBadMasksUnchecked.lean -/

/- BEGIN EndpointContextCutoffUnchecked.lean -/
/-! Concrete endpoint cutoff checker for the common sole-three context.
All arithmetic guidance is checked by an exact rational comparison. The
factorization, forest, resource, path-mask and Mersenne obligations are
discharged from Ctx and the prefix state. -/
namespace Erdos1052EndpointContextCutoff
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
open Erdos1052EndpointForest
open Erdos1052EndpointRootCutoff

def prefixRatio (X : List ℕ) : ℚ := (succProd X : ℚ) / (X.prod : ℚ)
def lower : ℚ := (243 / 128) / (1 + 1 / (2 : ℚ) ^ 128)

theorem prefixRatio_nonneg (X : List ℕ) : 0 ≤ prefixRatio X := by
  unfold prefixRatio
  positivity

theorem prefix_lower {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N : ℕ} (h : St P X Y N) :
    lower ≤ prefixRatio X * ∏ p ∈ P \ X.toFinset, (1 + 1 / (p : ℚ)) := by
  have hpow : (2 : ℚ) ^ 128 ≤ 2 ^ m :=
    pow_le_pow_right₀ (by norm_num) C.hm
  have hinv := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < 2 ^ 128) hpow
  have hprod0 : (0 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg (fun p _ => by positivity)
  have hseed := mul_le_mul_of_nonneg_right (add_le_add_left hinv 1) hprod0
  have hbal := balance_q C
  have hlow : lower ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
    unfold lower
    apply (div_le_iff₀ (by positivity : (0 : ℚ) < 1 + 1 / 2 ^ 128)).mpr
    nlinarith only [hseed, hbal]
  have hKP : X.toFinset ⊆ P := fun p hp => h.1 p (List.mem_toFinset.mp hp)
  have hX : (∏ p ∈ X.toFinset, (1 + 1 / (p : ℚ))) = prefixRatio X := by
    rw [List.prod_toFinset _ h.2.1]
    exact weight_list X (fun x hx => (C.hP x (h.1 x hx)).1.pos)
  rw [← Finset.prod_sdiff (f := fun p : ℕ => 1 + 1 / (p : ℚ)) hKP, hX] at hlow
  simpa only [mul_comm] using hlow

def qs (X Y : List ℕ) (lo B : ℕ) : List ℕ :=
  Erdos1052EndpointCanonicalOptions.primes (opens X) (ledgerLeft X) lo B Y

def mask (X Y : List ℕ) (lo : ℕ) : ℕ → List ℕ :=
  Erdos1052EndpointPrefixBadMasks.bad (opens X) Y lo (ledgerLeft X)

def upper (X Y : List ℕ) (lo B depth : ℕ) : ℚ :=
  rootBound (opens X).toFinset (ledgerLeft X) (qs X Y lo B) (mask X Y lo) depth B

theorem context_upper {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {lo B depth : ℕ} (h : St P X Y lo)
    (h3 : 3 ∉ P) (hB : 4 ≤ B) :
    ∏ p ∈ P \ X.toFinset, (1 + 1 / (p : ℚ)) ≤ upper X Y lo B depth := by
  classical
  let K := X.toFinset
  let F := (opens X).toFinset
  have hKP : K ⊆ P := fun p hp => h.1 p (List.mem_toFinset.mp hp)
  have hopen : ∀ c ∈ K, (∀ x ∈ K, ¬ c ∣ x + 1) → c ∈ F := by
    intro c hc hh
    exact List.mem_toFinset.mpr (mem_opens (List.mem_toFinset.mp hc)
      (fun x hx => hh x (List.mem_toFinset.mpr hx)))
  obtain ⟨forest⟩ := priority_forest C.hP hKP C.s1 C.s3 hopen
  let R := roots (P \ K) forest.parent
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
  have hRX : ∀ q ∈ R, q ∉ X := by
    intro q hq hqX
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2
      (List.mem_toFinset.mpr hqX)
  have hknown : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ F := by
    intro q hq
    exact forest.root_factors q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  have hcover : ∀ q ∈ R, q ≤ B → q ∈ qs X Y lo B := by
    intro q hq hqB
    apply Erdos1052EndpointCanonicalOptions.prime_mem
      (fun c hc => (C.hP c (h.1 c (List.mem_filter.mp hc).1)).1)
      (C.hP q (hRP q hq)).1 (C.hP q (hRP q hq)).2
      (fun c hc hc2 hc3 hd => List.mem_toFinset.mp (hknown q hq c hc hc2 hc3 hd))
      (fun c hc hc2 hc3 => C.s6 c hc hc2 hc3 q (hRP q hq))
      (Erdos1052EndpointPrefix.remaining_budget C h (hRP q hq) (hRX q hq))
      (by by_contra hh; exact hRX q hq (h.2.2.2 q (hRP q hq) (by omega)))
      hqB (fun hqY => h.2.2.1 q hqY (hRP q hq))
  have hbad : ∀ r ∈ R, ∀ p ∈ P \ K, r < p →
      ∀ v ∈ mask X Y lo r, ¬ v ∣ p + 1 := by
    intro r hr p hp hrp
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hpX : p ∉ X := fun hpx => (Finset.mem_sdiff.mp hp).2 (List.mem_toFinset.mpr hpx)
    apply Erdos1052EndpointPrefixBadMasks.bad_sound h.1 h.2.2.2 h.2.2.1 C.s1 C.s3
      (fun c hc hh => mem_opens hc hh)
    · intro hb q hq hqX
      have hh := Erdos1052EndpointPrefix.remaining_budget C h hq hqX
      simpa only [hb, zero_add, pow_one] using hh
    · intro q hq hqX hqj p hp hpX hqp
      exact Erdos1052EndpointPrefixLedger.exhausted_endpoint C h hq hqX hp hpX
        (Nat.ne_of_lt hqp) (le_of_eq hqj.symm)
    · exact hRP r hr
    · exact hRX r hr
    · exact hpP
    · exact hpX
    · exact hrp
  have hforest := Erdos1052CertifiedEndpointForest.product_bound
    forest C.hP C.s6 (mask X Y lo) depth hbad
  have hroot := root_product_bound (R := R) (F := F) (qs := qs X Y lo B)
    (mask X Y lo) depth hB
    (Erdos1052EndpointCanonicalOptions.primes_nodup (opens X) Y (ledgerLeft X) lo B)
    (fun q hq => (C.hP q (hRP q hq)).1) hknown hcover
    (fun c hc p hp q hq hcp hcq => by
      have hcX : c ∈ X := (List.mem_filter.mp (List.mem_toFinset.mp hc)).1
      have hcP := h.1 c hcX
      exact C.s3 c (C.hP c hcP).1 (C.hP c hcP).2
        (fun he => h3 (he ▸ hcP)) p (hRP p hp) q (hRP q hq) hcp hcq)
    (Erdos1052EndpointPrefixLedger.remaining_charge C h hRP hRX)
  exact hforest.trans hroot

def cutoffCheck (depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  decide (4 ≤ B) && decide (prefixRatio X * upper X Y (max N (last + 1)) B depth < lower)

theorem cutoff_sound {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {depth : ℕ} {X Y : List ℕ} {N B last : ℕ} (h : St P X Y N)
    (h3 : 3 ∉ P) (hc : cutoffCheck depth X Y N B last = true)
    (hall : ∀ p ∈ P, p ∉ X → last < p) : False := by
  simp only [cutoffCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hlo : St P X Y (max N (last + 1)) := by
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    intro p hp hplo
    by_contra hpX
    have hpn : N ≤ p := by
      by_contra hh
      exact hpX (h.2.2.2 p hp (by omega))
    have hlast := hall p hp hpX
    have hle : max N (last + 1) ≤ p := max_le hpn (by omega)
    omega
  have hu := context_upper (depth := depth) C hlo h3 hc.1
  have hl := prefix_lower C h
  have hprod := mul_le_mul_of_nonneg_left hu (prefixRatio_nonneg X)
  exact (not_lt_of_ge (hl.trans hprod)) hc.2

end Erdos1052EndpointContextCutoff
/- END EndpointContextCutoffUnchecked.lean -/

/- BEGIN EndpointCompleteCheckerUnchecked.lean -/
/-! The concrete endpoint arithmetic and the least-prime recursion are now
joined. Only finite evaluation of `check` remains for a chosen node generator,
with optional previously proved boundary states. -/
namespace Erdos1052EndpointCompleteChecker
open Erdos1052Sole3FiveOddCertificate (Ctx St)
open Erdos1052EndpointPrefix (Node)

def check (nodes : ℕ → List ℕ → List ℕ → ℕ → Node) (depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (fuel index : ℕ) (X Y : List ℕ) (N : ℕ) : Bool :=
  Erdos1052EndpointRaisedPrefix.check nodes
    (Erdos1052EndpointContextCutoff.cutoffCheck depth) holes fuel index X Y N

theorem sound {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (h3 : 3 ∉ P)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node) (depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    {fuel index : ℕ} {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hX : ∀ x ∈ X, x < N)
    (hc : check nodes depth holes fuel index X Y N = true) : False := by
  apply Erdos1052EndpointRaisedPrefix.sound C nodes
    (Erdos1052EndpointContextCutoff.cutoffCheck depth) holes hholes
    (fun X Y N B last hs _ hc hall =>
      Erdos1052EndpointContextCutoff.cutoff_sound C hs h3 hc hall)
    fuel index X Y N h hX hc

theorem root_contradiction {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (h3 : 3 ∉ P) (Y : List ℕ) (hY : ∀ y ∈ Y, y ∉ P)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node) (depth fuel index : ℕ)
    (hc : check nodes depth [] fuel index [] Y 5 = true) : False := by
  have h : St P [] Y 5 := by
    refine ⟨by simp, by simp, hY, ?_⟩
    intro p hp hp5
    have hpp := (C.hP p hp).1
    have hp2 := (C.hP p hp).2
    have hp3 : p ≠ 3 := fun he => h3 (he ▸ hp)
    interval_cases p <;> first | exact (hp2 rfl).elim | exact (hp3 rfl).elim | norm_num at hpp
  exact sound C h3 nodes depth [] (by simp) h (by simp) hc

end Erdos1052EndpointCompleteChecker
/- END EndpointCompleteCheckerUnchecked.lean -/

/- BEGIN EndpointComputedGuideUnchecked.lean -/
/- Deterministic, untrusted guidance for the certified endpoint checker.
The checker independently verifies the chosen cutoff and every branch.
No correctness claim is made about these bounded search heuristics. -/
namespace Erdos1052EndpointComputedGuide
open Erdos1052EndpointContextCutoff (cutoffCheck qs)
open Erdos1052EndpointPrefix (Node candidates)

def window (depth : ℕ) (X Y : List ℕ) (N : ℕ) : ℕ → ℕ → ℕ
  | 0, B => B
  | fuel + 1, B =>
      if cutoffCheck depth X Y N B B then B
      else window depth X Y N fuel (2 * B)

def cutoff (depth : ℕ) (X Y : List ℕ) (N B : ℕ) : List ℕ → ℕ
  | [] => B
  | p :: ps =>
      if cutoffCheck depth X Y N B p then p
      else cutoff depth X Y N B ps

def node (depth : ℕ) (_index : ℕ) (X Y : List ℕ) (N : ℕ) : Node :=
  let B := window depth X Y N 6 N
  let points := (qs X Y N B).mergeSort (fun a b => Nat.ble a b)
  let last := cutoff depth X Y N B ((N - 1) :: points)
  ⟨B, last, List.replicate (candidates X Y N B last).length 0⟩

end Erdos1052EndpointComputedGuide
/- END EndpointComputedGuideUnchecked.lean -/

/- BEGIN EndpointCheckpointCheckerUnchecked.lean -/
/-! Arbitrary-depth, previously proved endpoint checkpoints. Cheap numerical
keys precede full prefix equality; accepting a key collision still requires
the entire state equality. This permits postorder chunks of bounded size
without storing an exponentially wide common-depth frontier. -/
namespace Erdos1052EndpointCheckpointChecker
open Erdos1052Sole3FiveOddCertificate (Ctx St)
open Erdos1052EndpointPrefix
open Erdos1052EndpointAbundanceFloor (floor raised_state known_lt)

def holeMatch (X Y : List ℕ) (N : ℕ) (hole : List ℕ × List ℕ × ℕ) : Bool :=
  (N == hole.2.2) && (X.length == hole.1.length) && decide ((X,Y,N) = hole)

def hits (holes : List (List ℕ × List ℕ × ℕ)) (X Y : List ℕ) (N : ℕ) : Bool :=
  holes.any (holeMatch X Y N)

theorem hits_sound {holes : List (List ℕ × List ℕ × ℕ)} {X Y : List ℕ} {N : ℕ}
    (h : hits holes X Y N = true) : (X,Y,N) ∈ holes := by
  simp only [hits, List.any_eq_true, holeMatch, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hole, hh, he⟩ := h
  rw [he.2]
  exact hh

def check (nodes : ℕ → List ℕ → List ℕ → ℕ → Node) (depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, X, Y, N => hits holes X Y N
  | fuel + 1, i, X, Y, N =>
      if hits holes X Y N then true else
      let lo := floor X N
      let node := nodes i X Y lo
      Nat.ble node.cutoff node.window &&
        Erdos1052EndpointContextCutoff.cutoffCheck depth X Y lo node.window node.cutoff &&
        allChildren (fun q j => check nodes depth holes fuel j (q :: X) Y (q + 1))
          (candidates X Y lo node.window node.cutoff) node.children

theorem sound {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (h3 : 3 ∉ P)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node) (depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False) :
    ∀ fuel i X Y N, St P X Y N → (∀ x ∈ X, x < N) →
      check nodes depth holes fuel i X Y N = true → False := by
  intro fuel
  induction fuel with
  | zero =>
      intro i X Y N h hX hc
      exact hholes X Y N (hits_sound hc) h
  | succ fuel ih =>
      intro i X Y N h hX hc
      by_cases hh : hits holes X Y N = true
      · exact hholes X Y N (hits_sound hh) h
      · let lo := floor X N
        have hl : St P X Y lo := raised_state C h
        simp only [check, if_neg hh, Bool.and_eq_true, Nat.ble_eq] at hc
        obtain ⟨⟨hcutB, hcut⟩, hchildren⟩ := hc
        have hex : ∃ p ∈ P, p ∉ X ∧ p ≤ (nodes i X Y lo).cutoff := by
          by_contra hn
          apply Erdos1052EndpointContextCutoff.cutoff_sound C hl h3 hcut
          intro p hp hpX
          by_contra hpgt
          exact hn ⟨p, hp, hpX, by dsimp only [lo] at *; omega⟩
        obtain ⟨p, hp, hpX, hplast⟩ := hex
        obtain ⟨q, hq⟩ := exists_next ⟨p, hp, hpX⟩
        have hqlast := le_trans (hq.2.2 p hp hpX) hplast
        have hqc := next_candidate C hl hq (le_trans hqlast hcutB) hqlast
        obtain ⟨j, hj⟩ := allChildren_sound _ _ hchildren q hqc
        exact ih j (q :: X) Y (q + 1) (next_incl h hq) (next_known_lt h hX hq) hj

theorem root_contradiction {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (h3 : 3 ∉ P) (Y : List ℕ) (hY : ∀ y ∈ Y, y ∉ P)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node) (depth fuel index : ℕ)
    (hc : check nodes depth [] fuel index [] Y 5 = true) : False := by
  have h : St P [] Y 5 := by
    refine ⟨by simp, by simp, hY, ?_⟩
    intro p hp hp5
    have hpp := (C.hP p hp).1
    have hp2 := (C.hP p hp).2
    have hp3 : p ≠ 3 := fun he => h3 (he ▸ hp)
    interval_cases p <;> first | exact (hp2 rfl).elim | exact (hp3 rfl).elim | norm_num at hpp
  exact sound C h3 nodes depth [] (by simp) fuel index [] Y 5 h (by simp) hc

end Erdos1052EndpointCheckpointChecker
/- END EndpointCheckpointCheckerUnchecked.lean -/

/- BEGIN Sole3SevenOddCancellationUnchecked.lean -/
/-!
Cancellation and virtual-kernel normalization for the odd-exponent branch
with sole repeated odd prime3^7. The generic virtual-kernel lemmas and
forced chain23,137,547 are reused from Sole3SevenLowEvenCancellation.
Append after CommonCtx and the complete endpoint checker. Numerical closure
is an explicit checked input; no unproved finite computation is asserted.
-/

namespace Erdos1052ThreeSevenOddCancellation

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)

theorem residual_normalize {a k r b : ℕ} {Q : Finset ℕ}
    (hr : 0 < r) (hseed : r ∣ 2 ^ a + 1) (ha : k ≤ a)
    (E : (2 ^ a + 1) * 2 ^ k * ∏ q ∈ Q, (q + 1) =
      2 ^ a * (r * 3 ^ b) * ∏ q ∈ Q, q) :
    ∃ d t : ℕ, t * ∏ q ∈ Q, (q + 1) = (2 ^ d * 3 ^ b) * ∏ q ∈ Q, q := by
  obtain ⟨d, had⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨t, ht⟩ := hseed
  refine ⟨d, t, ?_⟩
  rw [ht, had, pow_add] at E
  apply Nat.eq_of_mul_eq_mul_left (show 0 < r * 2 ^ k by positivity)
  calc
    (r * 2 ^ k) * (t * ∏ q ∈ Q, (q + 1)) =
        (r * t) * 2 ^ k * ∏ q ∈ Q, (q + 1) := by ring
    _ = (2 ^ k * 2 ^ d) * (r * 3 ^ b) * ∏ q ∈ Q, q := E
    _ = (r * 2 ^ k) * ((2 ^ d * 3 ^ b) * ∏ q ∈ Q, q) := by ring

theorem residual_facts {a k r b : ℕ} {Q : Finset ℕ}
    (hr : 0 < r) (hseed : r ∣ 2 ^ a + 1) (ha : k ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (h3 : 3 ∉ Q)
    (E : (2 ^ a + 1) * 2 ^ k * ∏ q ∈ Q, (q + 1) =
      2 ^ a * (r * 3 ^ b) * ∏ q ∈ Q, q) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, c ∣ p + 1 → c ∈ Q) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, ∀ p' ∈ Q, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, ¬ c * c ∣ p + 1) ∧
    (¬ 3 ^ (b + 1) ∣ ∏ p ∈ Q, (p + 1)) := by
  obtain ⟨d, t, Et⟩ := residual_normalize hr hseed ha E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2 ^ d * 3 ^ b → c ∈ ({2, 3} : Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h2 | hthree
    · have hc2 : c = 2 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow h2)
      simp [hc2]
    · have hc3 : c = 3 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow hthree)
      simp [hc3]
  have E0 : (2 ^ 0 + 1) * t * ∏ q ∈ Q, (q + 1) =
      2 ^ (0 + 1) * (2 ^ d * 3 ^ b) * ∏ q ∈ Q, q := by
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
    have hh : 3 ^ (b + 1) ∣ t * ∏ p ∈ Q, (p + 1) := hd.mul_left t
    rw [Et, pow_succ] at hh
    have h3rhs : 3 ∣ 2 ^ d * ∏ p ∈ Q, p := by
      have hh' : 3 ^ b * 3 ∣ 3 ^ b * (2 ^ d * ∏ p ∈ Q, p) := by
        convert hh using 1 <;> ring
      exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 3 ^ b)).mp hh'
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp h3rhs with h32 | h3prod
    · have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h32)
      omega
    · obtain ⟨q, hqQ, h3q⟩ :=
        (Prime.dvd_finsetProd_iff (by norm_num : Nat.Prime 3).prime _).mp h3prod
      have hqeq : 3 = q :=
        (Nat.prime_dvd_prime_iff_eq (by norm_num) (hQ q hqQ).1).mp h3q
      subst q
      exact h3 hqQ

theorem base_forced {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * 2188 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 2187 * ∏ p ∈ P, p) :
    ({23, 137, 547} : Finset ℕ) ⊆ P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2187 → c ∈ ({3} : Finset ℕ) := by
    simpa using (prime_dvd_prime_pow (e := 7) (by norm_num : Nat.Prime 3))
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have h547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (by simp) (by norm_num)
  have h137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (by simp) 547 h547 (by norm_num)
  have h23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (by simp) 137 h137 (by norm_num)
  simp [Finset.insert_subset_iff, h23, h137, h547]

def fixedPrimes : Finset ℕ := {23,137,547}

theorem fixed_cancel {a : ℕ} {P : Finset ℕ}
    (hW : fixedPrimes ⊆ P)
    (E : (2 ^ a + 1) * 2188 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 2187 * ∏ p ∈ P, p) :
    (2 ^ a + 1) * 256 * ∏ q ∈ P \ fixedPrimes, (q + 1) =
      2 ^ (a + 1) * 243 * ∏ q ∈ P \ fixedPrimes, q := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hW,
    ← Finset.prod_sdiff (f := fun p : ℕ => p) hW] at E
  norm_num [fixedPrimes] at E
  unfold fixedPrimes
  nlinarith only [E]

theorem residual_excluded {P : Finset ℕ} (h3 : 3 ∉ P) :
    ∀ y ∈ ([3,23,137,547] : List ℕ), y ∉ P \ fixedPrimes := by
  intro y hy hmem
  obtain ⟨hyP, hyW⟩ := Finset.mem_sdiff.mp hmem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact h3 hyP
  all_goals exact hyW (by simp [fixedPrimes])

theorem normalized_context {a : ℕ} {P : Finset ℕ}
    (ha : a % 2 = 1) (hm : 128 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * 2188 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 2187 * ∏ p ∈ P, p) :
    Erdos1052Sole3FiveOddCertificate.Ctx (P \ fixedPrimes) a := by
  have hW : fixedPrimes ⊆ P := base_forced hP E
  let Q := P \ fixedPrimes
  have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 :=
    fun q hq => hP q (Finset.mem_sdiff.mp hq).1
  have h3Q : 3 ∉ Q := fun hq => h3 (Finset.mem_sdiff.mp hq).1
  have EQ : (2 ^ a + 1) * 256 * ∏ q ∈ Q, (q + 1) =
      2 ^ (a + 1) * 243 * ∏ q ∈ Q, q := fixed_cancel hW E
  have EQ128 : (2 ^ a + 1) * 128 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 243 * ∏ q ∈ Q, q := by
    rw [pow_succ] at EQ
    nlinarith only [EQ]
  have hseed : 3 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 1) ha
    norm_num at hd
    simpa [add_comm] using hd
  obtain ⟨s1, s3, s6, led⟩ := residual_facts (k := 7) (r := 3) (b := 4)
    (by norm_num) hseed (by omega : 7 ≤ a) hQ h3Q
    (by norm_num only [show (2 : ℕ) ^ 7 = 128 by norm_num,
      show (3 : ℕ) * 3 ^ 4 = 243 by norm_num]; exact EQ128)
  exact { hP := hQ, E := EQ, s1 := s1, s3 := s3, s6 := s6, led := led, hm := hm }

theorem excluded_branch
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Erdos1052EndpointPrefix.Node)
    (depth fuel index : ℕ)
    (checked : Erdos1052EndpointCompleteChecker.check nodes depth [] fuel index
      [] [3,23,137,547] 5 = true)
    {a : ℕ} {P : Finset ℕ} (ha : a % 2 = 1) (hm : 128 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * 2188 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 2187 * ∏ p ∈ P, p) : False := by
  have C := normalized_context ha hm hP h3 E
  have h3Q : 3 ∉ P \ fixedPrimes := fun hq => h3 (Finset.mem_sdiff.mp hq).1
  exact Erdos1052EndpointCompleteChecker.root_contradiction C h3Q
    [3,23,137,547] (residual_excluded h3) nodes depth fuel index checked

end Erdos1052ThreeSevenOddCancellation
/- END Sole3SevenOddCancellationUnchecked.lean -/

/- BEGIN Sole3SevenOddExactTargetFooter.lean -/
/-
Canonical import:
OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
Exact target:
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1
-/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

namespace Erdos1052ThreeSevenOddExactTarget

theorem exact_target
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Erdos1052EndpointPrefix.Node)
    (depth fuel index : ℕ)
    (checked : Erdos1052EndpointCompleteChecker.check nodes depth [] fuel index
      [] [3,23,137,547] 5 = true) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  norm_num only [show (3 : ℕ) ^ 7 = 2187 by norm_num,
    show 1 + (2187 : ℕ) = 2188 by norm_num] at E
  have h3not : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by
    simp
  exact (Erdos1052ThreeSevenOddCancellation.excluded_branch nodes depth fuel index checked ha
    (by omega : 128 ≤ padicValNat 2 n) hP h3not E).elim

end Erdos1052ThreeSevenOddExactTarget
/- END Sole3SevenOddExactTargetFooter.lean -/

/- BEGIN FiniteConsumerFastUnchecked.lean -/
/- Exact-equivalent consumer enumeration. Cheap multiplier exclusions precede
all primality-filter work; every small gcd test precedes Fermat powers. -/
namespace Erdos1052FiniteConsumerFast

def multipliers (bad : List ℕ) (c : ℕ) : List ℕ :=
  (List.range 30).filter fun m =>
    decide (2 ≤ m) && decide (m % 2 = 0) && decide (¬ c ∣ m) &&
      bad.all (fun v => decide (¬ v ∣ m)) &&
      Erdos1052EndpointFermatFast.primePass (m * c - 1)

def children (bad : List ℕ) (c : ℕ) : List ℕ :=
  (multipliers bad c).map (fun m => m * c - 1)

theorem multipliers_eq (bad : List ℕ) (c : ℕ) :
    multipliers bad c = Erdos1052FiniteConsumerChildren.multipliers
      Erdos1052EndpointFermatAdmit.primePass bad c := by
  unfold multipliers Erdos1052FiniteConsumerChildren.multipliers
  apply List.filter_congr
  intro m _
  rw [Erdos1052EndpointFermatFast.primePass_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true]
  tauto

theorem children_eq (bad : List ℕ) (c : ℕ) :
    children bad c = Erdos1052FiniteConsumerChildren.children
      Erdos1052EndpointFermatAdmit.primePass bad c := by
  rw [children, multipliers_eq]
  rfl

end Erdos1052FiniteConsumerFast
/- END FiniteConsumerFastUnchecked.lean -/

/- BEGIN CertifiedEndpointFastPathUnchecked.lean -/
/-! Instantiated endpoint potential: the executable Fermat filter has its
prime-preservation proof supplied, so no external filter assumption remains.
Append after IteratedConsumerPotential, FiniteConsumerChildren and
EndpointFermatAdmit. -/
namespace Erdos1052CertifiedEndpointFastPath
open scoped BigOperators

def potential (bad : List ℕ) (depth p : ℕ) : ℚ :=
  Erdos1052IteratedConsumerPotential.weight
    (Erdos1052FiniteConsumerFast.children bad)
    Erdos1052FiniteConsumerChildren.farFloor depth p

theorem potential_eq (bad : List ℕ) (depth p : ℕ) :
    potential bad depth p = Erdos1052CertifiedEndpointPath.potential bad depth p := by
  have hc : Erdos1052FiniteConsumerFast.children bad =
      Erdos1052FiniteConsumerChildren.children Erdos1052EndpointFermatAdmit.primePass bad :=
    funext (Erdos1052FiniteConsumerFast.children_eq bad)
  unfold potential Erdos1052CertifiedEndpointPath.potential
  rw [hc]

theorem one_add_le (bad : List ℕ) (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ potential bad depth p :=
  by simpa only [potential_eq] using Erdos1052CertifiedEndpointPath.one_add_le bad depth hp

theorem le_B (bad : List ℕ) (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    potential bad depth p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
  by simpa only [potential_eq] using Erdos1052CertifiedEndpointPath.le_B bad depth hp

theorem step (bad : List ℕ) (depth : ℕ) {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hbad : ∀ v ∈ bad, ¬ v ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * potential bad depth p ≤ potential bad depth c :=
  by simpa only [potential_eq] using
    Erdos1052CertifiedEndpointPath.step bad depth hc hc2 hp hp2 hd hsq hbad

theorem path_bound (bad : List ℕ) (depth : ℕ) (g : ℕ → ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hdiv : ∀ p ∈ P, g p ∈ P → g p ∣ p + 1)
    (hsq : ∀ p ∈ P, g p ∈ P → ¬ g p * g p ∣ p + 1)
    (hbad : ∀ p ∈ P, g p ∈ P → ∀ v ∈ bad, ¬ v ∣ p + 1)
    (hinj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') :
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      ∏ q ∈ P.filter (fun q => g q ∉ P), potential bad depth q :=
  by simpa only [potential_eq] using
    Erdos1052CertifiedEndpointPath.path_bound bad depth g P hP hdiv hsq hbad hinj

end Erdos1052CertifiedEndpointFastPath
/- END CertifiedEndpointFastPathUnchecked.lean -/

/- BEGIN EndpointFastBoundedOptionsUnchecked.lean -/
/- Exact-equivalent bounded rows with cheap banned-label exclusion before
Fermat work. The row enumeration itself remains the checked original. -/
namespace Erdos1052EndpointFastBoundedOptions

def options (F : List ℕ) (b lo B : ℕ) (banned : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (Erdos1052EndpointBoundedOptions.rows F b B).filter fun row =>
    Nat.ble lo row.1 && Nat.ble row.1 B && decide (row.1 ∉ banned) &&
      Erdos1052EndpointFermatFast.primePass row.1

theorem options_eq (F : List ℕ) (b lo B : ℕ) (banned : List ℕ) :
    options F b lo B banned = Erdos1052EndpointBoundedOptions.options F b lo B banned := by
  unfold options Erdos1052EndpointBoundedOptions.options
  apply List.filter_congr
  intro row _
  rw [Erdos1052EndpointFermatFast.primePass_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true]
  tauto

theorem prime_covered {F banned : List ℕ} {p b lo B : ℕ}
    (hF : ∀ c ∈ F, c.Prime) (hp : p.Prime) (hp2 : p ≠ 2)
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ F)
    (hsq : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ p + 1)
    (hbudget : ¬ 3 ^ (b + 1) ∣ p + 1)
    (hlo : lo ≤ p) (hhi : p ≤ B) (hban : p ∉ banned) :
    ∃ d j, (p, d, j) ∈ options F b lo B banned := by
  rw [options_eq]
  exact Erdos1052EndpointBoundedOptions.prime_covered
    hF hp hp2 hknown hsq hbudget hlo hhi hban

end Erdos1052EndpointFastBoundedOptions
/- END EndpointFastBoundedOptionsUnchecked.lean -/

/- BEGIN EndpointFastProviderStackUnchecked.lean -/
/- Exact namespace/provider substitution only; no old module is changed.
Append after FastConsumer, FastPath and FastBoundedOptions plus original stack. -/

/- BEGIN CertifiedEndpointForestUnchecked.lean fast namespace -/
/-! Global-mask composition of priority endpoint forests and certified path
potentials. This is suitable for the global sole-three ledger. A merely
local nonseed reserve needs an additional finite-depth path argument. -/
namespace Erdos1052CertifiedEndpointFastForest
open scoped BigOperators
open Erdos1052EndpointForest
open Erdos1052CertifiedEndpointFastPath (potential)

theorem product_bound {P K F : Finset ℕ} (forest : PriorityForest P K F)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hsquare : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ P, ¬ c * c ∣ p + 1)
    (bad : ℕ → List ℕ) (depth : ℕ)
    (hbad : ∀ r ∈ roots (P \ K) forest.parent,
      ∀ p ∈ P \ K, r < p → ∀ v ∈ bad r, ¬ v ∣ p + 1) :
    ∏ p ∈ P \ K, (1 + 1 / (p : ℚ)) ≤
      ∏ r ∈ roots (P \ K) forest.parent, potential (bad r) depth r := by
  apply Erdos1052EndpointForest.product_bound
    (fun r p => potential (bad r) depth p)
    (fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1.pos)
    forest.descending forest.injective
  · intro r hr p hp hroot
    exact Erdos1052CertifiedEndpointFastPath.one_add_le (bad r) depth
      (hP p (Finset.mem_sdiff.mp hp).1).1.two_le
  · intro r hr p hp hroot hpar
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hcP := (Finset.mem_sdiff.mp hpar).1
    have hc3 := forest.ordinary_parent p hp hpar
    have hlt : r < p := component_root_lt forest.descending
      (Finset.mem_filter.mpr ⟨hp, hroot⟩) hpar
    exact Erdos1052CertifiedEndpointFastPath.step (bad r) depth
      (hP _ hcP).1 (hP _ hcP).2 (hP p hpP).1 (hP p hpP).2
      (forest.divides p hp)
      (hsquare _ (hP _ hcP).1 (hP _ hcP).2 hc3 p hpP)
      (hbad r hr p hp hlt)

end Erdos1052CertifiedEndpointFastForest

/- BEGIN EndpointMersenneTailUnchecked.lean fast namespace -/
/-! Reuse the kernel-checked finite Mersenne classification through exponent89
for root-specific endpoint potentials. This avoids a new dynamic tail proof.
The bound is valid at every N; on all observed e7 windows it is sharper than
the sixteen-exponent tail used in Dolcruz's numerical replay. -/
namespace Erdos1052EndpointFastMersenneTail
open scoped BigOperators
open Erdos1052SupportedMersenneProduct (survivors weight cutoff)
open Erdos1052CertifiedEndpointFastPath (potential)

def tail (N : ℕ) : ℚ :=
  (∏ q ∈ survivors [] [] N, weight q) *
    (((cutoff : ℚ) + 1) / ((cutoff : ℚ) - 3))

theorem product_bound (bad : ℕ → List ℕ) (depth : ℕ) (R : Finset ℕ)
    (N : ℕ) (hN : 5 ≤ N)
    (hprime : ∀ q ∈ R, q.Prime)
    (hpow : ∀ q ∈ R, ∃ k, q + 1 = 2 ^ k)
    (hRN : ∀ q ∈ R, N ≤ q) :
    ∏ q ∈ R, potential (bad q) depth q ≤ tail N := by
  apply Erdos1052SupportedMersenneProduct.supported_product_bound
    (fun q => potential (bad q) depth q) R [] [] N hN hprime hpow hRN
    (fun q _ => by simp) (fun q _ => by simp)
  intro q hq
  refine ⟨?_, Erdos1052CertifiedEndpointFastPath.le_B (bad q) depth (hprime q hq).two_le⟩
  exact (show (0 : ℚ) ≤ 1 + 1 / (q : ℚ) by positivity).trans
    (Erdos1052CertifiedEndpointFastPath.one_add_le (bad q) depth (hprime q hq).two_le)

end Erdos1052EndpointFastMersenneTail

/- BEGIN EndpointCanonicalOptionsUnchecked.lean fast namespace -/
/-! Canonicalize endpoint options by their prime coordinate.  Different
factorization rows for the same integer cannot create duplicate resources:
the endpoint data is recomputed from q, not chosen from a representing row.
Append after BoundedOptions and Packing. -/
namespace Erdos1052EndpointFastCanonicalOptions
open EndpointPacking

def primes (F : List ℕ) (b lo B : ℕ) (banned : List ℕ) : List ℕ :=
  ((Erdos1052EndpointFastBoundedOptions.options F b lo B banned).map Prod.fst).dedup

theorem primes_nodup (F banned : List ℕ) (b lo B : ℕ) :
    (primes F b lo B banned).Nodup := List.nodup_dedup _

theorem prime_mem {F banned : List ℕ} {p b lo B : ℕ}
    (hF : ∀ c ∈ F, c.Prime) (hp : p.Prime) (hp2 : p ≠ 2)
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ F)
    (hsq : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ p + 1)
    (hbudget : ¬ 3 ^ (b + 1) ∣ p + 1)
    (hlo : lo ≤ p) (hhi : p ≤ B) (hban : p ∉ banned) :
    p ∈ primes F b lo B banned := by
  obtain ⟨d, j, hj⟩ := Erdos1052EndpointFastBoundedOptions.prime_covered
    hF hp hp2 hknown hsq hbudget hlo hhi hban
  simp only [primes, List.mem_dedup]
  exact List.mem_map.mpr ⟨(p, d, j), hj, rfl⟩

/-- The actual value function can be any certified nonnegative path bound. -/
def endpoint (F : Finset ℕ) (value : ℕ → ℚ) (hv : ∀ q, 0 ≤ value q)
    (q : ℕ) : Endpoint where
  used := F.filter (fun c => c ∣ q + 1)
  threes := (q + 1).factorization 3
  value := value q
  nonneg := hv q

def endpoints (F : Finset ℕ) (value : ℕ → ℚ) (hv : ∀ q, 0 ≤ value q)
    (qs : List ℕ) : List Endpoint := qs.map (endpoint F value hv)

/-- The selected near roots occur in the same order as the canonical options.
This eliminates any sorting or permutation premise from packing coverage. -/
def selected (F : Finset ℕ) (value : ℕ → ℚ) (hv : ∀ q, 0 ≤ value q)
    (qs : List ℕ) (R : Finset ℕ) : List Endpoint :=
  (qs.filter (fun q => q ∈ R)).map (endpoint F value hv)

theorem selected_sublist (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (qs : List ℕ) (R : Finset ℕ) :
    (selected F value hv qs R).Sublist (endpoints F value hv qs) := by
  have hs : (qs.filter (fun q => q ∈ R)).Sublist qs := List.filter_sublist
  exact hs.map _

theorem endpoint_used_subset (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (q : ℕ) :
    (endpoint F value hv q).used ⊆ F := Finset.filter_subset _ _

theorem endpoint_nonpure_iff (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (q : ℕ) :
    1 ≤ (endpoint F value hv q).used.card + (endpoint F value hv q).threes ↔
      (F.filter (fun c => c ∣ q + 1)).Nonempty ∨ 0 < (q + 1).factorization 3 := by
  change 1 ≤ (F.filter (fun c => c ∣ q + 1)).card + (q + 1).factorization 3 ↔ _
  rw [← Finset.card_pos]
  omega

theorem endpoints_subsets (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (qs : List ℕ) :
    ∀ e ∈ endpoints F value hv qs, e.used ⊆ F := by
  intro e he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  exact endpoint_used_subset F value hv q

theorem endpoints_pairwise {F : Finset ℕ} {value : ℕ → ℚ}
    {hv : ∀ q, 0 ≤ value q} {qs : List ℕ} (hn : qs.Nodup)
    (hunique : ∀ c ∈ F, ∀ p ∈ qs, ∀ q ∈ qs,
      c ∣ p + 1 → c ∣ q + 1 → p = q) :
    (endpoints F value hv qs).Pairwise (fun a b => Disjoint a.used b.used) := by
  apply List.pairwise_map.mpr
  apply hn.imp_of_mem
  intro p q hp hq hpq
  apply Finset.disjoint_left.mpr
  intro c hcp hcq
  obtain ⟨hcF, hdp⟩ := Finset.mem_filter.mp hcp
  obtain ⟨_, hdq⟩ := Finset.mem_filter.mp hcq
  exact hpq (hunique c hcF p hp q hq hdp hdq)

theorem endpoints_charge (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (qs : List ℕ) :
    charge (endpoints F value hv qs) =
      (qs.map (fun q => (q + 1).factorization 3)).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simpa only [endpoints, List.map_cons, charge,
      endpoint, List.sum_cons] using congrArg ((q + 1).factorization 3 + ·) ih

theorem endpoints_product (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (qs : List ℕ) :
    ((endpoints F value hv qs).map Endpoint.value).prod = (qs.map value).prod := by
  simp only [endpoints, List.map_map, endpoint, Function.comp_def]

end Erdos1052EndpointFastCanonicalOptions

/- BEGIN EndpointRootCutoffUnchecked.lean fast namespace -/
/-! Complete finite-root cutoff: non-pure near options enter the packing DP;
pure near options enter a finite product; all remaining pure roots use the
kernel-checked Mersenne tail. The maximum with one only totalizes the value
function on irrelevant integers, and is equality on every actual prime. -/
namespace Erdos1052EndpointFastRootCutoff
open scoped BigOperators
open EndpointPacking
open Erdos1052EndpointFiniteRootPacking
open Erdos1052CertifiedEndpointFastPath (potential)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti two_pow_of_no_odd_prime)

def pathValue (bad : ℕ → List ℕ) (depth q : ℕ) : ℚ :=
  max 1 (potential (bad q) depth q)

theorem pathValue_one_le (bad : ℕ → List ℕ) (depth q : ℕ) :
    1 ≤ pathValue bad depth q := le_max_left _ _

theorem pathValue_nonneg (bad : ℕ → List ℕ) (depth q : ℕ) :
    0 ≤ pathValue bad depth q := zero_le_one.trans (pathValue_one_le bad depth q)

theorem pathValue_eq (bad : ℕ → List ℕ) (depth : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    pathValue bad depth q = potential (bad q) depth q := by
  apply max_eq_right
  exact (le_add_of_nonneg_right (by positivity : (0 : ℚ) ≤ 1 / (q : ℚ))).trans
    (Erdos1052CertifiedEndpointFastPath.one_add_le (bad q) depth hq)

def farWeight (B : ℕ) : ℚ := ((B : ℚ) + 1) / ((B : ℚ) - 1)

theorem farWeight_one_le {B : ℕ} (hB : 2 ≤ B) : 1 ≤ farWeight B := by
  have hBq : (2 : ℚ) ≤ B := by exact_mod_cast hB
  unfold farWeight
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem pathValue_far (bad : ℕ → List ℕ) (depth : ℕ) {B q : ℕ}
    (hB : 2 ≤ B) (hBq : B ≤ q) : pathValue bad depth q ≤ farWeight B := by
  rw [pathValue_eq bad depth (hB.trans hBq)]
  exact (Erdos1052CertifiedEndpointFastPath.le_B (bad q) depth (hB.trans hBq)).trans
    (B_anti hB hBq)

theorem pure_root_pow {F : Finset ℕ} {q : ℕ}
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ F)
    (hzero : ¬ 1 ≤ cost F q) : ∃ k, q + 1 = 2 ^ k := by
  apply two_pow_of_no_odd_prime
  intro c hc hc2 hd
  by_cases hc3 : c = 3
  · subst c
    have hv := (show Nat.Prime 3 by decide).factorization_pos_of_dvd (by omega) hd
    unfold cost at hzero
    omega
  · have hmem : c ∈ F.filter (fun r => r ∣ q + 1) :=
      Finset.mem_filter.mpr ⟨hknown c hc hc2 hc3 hd, hd⟩
    have hpos := Finset.card_pos.mpr ⟨c, hmem⟩
    unfold cost at hzero
    omega

def pureOptions (F : Finset ℕ) (qs : List ℕ) : Finset ℕ :=
  qs.toFinset.filter (fun q => ¬ 1 ≤ cost F q)

def pureBound (F : Finset ℕ) (qs : List ℕ) (bad : ℕ → List ℕ)
    (depth B : ℕ) : ℚ :=
  (∏ q ∈ pureOptions F qs, pathValue bad depth q) *
    Erdos1052EndpointFastMersenneTail.tail (B + 1)

theorem pure_product_bound {R F : Finset ℕ} {qs : List ℕ} {B : ℕ}
    (bad : ℕ → List ℕ) (depth : ℕ) (hB : 4 ≤ B)
    (hprime : ∀ q ∈ R, q.Prime)
    (hknown : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ F)
    (hcover : ∀ q ∈ R, q ≤ B → q ∈ qs) :
    ∏ q ∈ R.filter (fun q => ¬ 1 ≤ cost F q), pathValue bad depth q ≤
      pureBound F qs bad depth B := by
  classical
  let S := R.filter (fun q => ¬ 1 ≤ cost F q)
  let T := S.filter (fun q => ¬ q ≤ B)
  have hsub : S.filter (fun q => q ≤ B) ⊆ pureOptions F qs := by
    intro q hq
    obtain ⟨hqS, hqB⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqR, hq0⟩ := Finset.mem_filter.mp hqS
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hcover q hqR hqB), hq0⟩
  have hnear : ∏ q ∈ S.filter (fun q => q ≤ B), pathValue bad depth q ≤
      ∏ q ∈ pureOptions F qs, pathValue bad depth q :=
    Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun q _ => pathValue_nonneg bad depth q)
      (fun q _ _ => pathValue_one_le bad depth q)
  have hTp : ∀ q ∈ T, q.Prime := fun q hq =>
    hprime q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hfar : ∏ q ∈ T, pathValue bad depth q ≤
      Erdos1052EndpointFastMersenneTail.tail (B + 1) := by
    have heq : (∏ q ∈ T, pathValue bad depth q) =
        ∏ q ∈ T, potential (bad q) depth q := by
      apply Finset.prod_congr rfl
      intro q hq
      exact pathValue_eq bad depth (hTp q hq).two_le
    rw [heq]
    apply Erdos1052EndpointFastMersenneTail.product_bound bad depth T (B + 1)
      (by omega) hTp
    · intro q hq
      obtain ⟨hqS, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqR, hq0⟩ := Finset.mem_filter.mp hqS
      exact pure_root_pow (hknown q hqR) hq0
    · intro q hq
      have := (Finset.mem_filter.mp hq).2
      omega
  have hfar0 : (0 : ℚ) ≤ ∏ q ∈ T, pathValue bad depth q :=
    Finset.prod_nonneg (fun q _ => pathValue_nonneg bad depth q)
  have htail0 := hfar0.trans hfar
  change (∏ q ∈ S, pathValue bad depth q) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => q ≤ B)]
  exact mul_le_mul hnear hfar hfar0
    (Finset.prod_nonneg (fun q _ => pathValue_nonneg bad depth q))

def rootBound (F : Finset ℕ) (b : ℕ) (qs : List ℕ)
    (bad : ℕ → List ℕ) (depth B : ℕ) : ℚ :=
  prunedBound (farWeight B)
      (packingOptions F (pathValue bad depth) (pathValue_nonneg bad depth) qs) F b *
    pureBound F qs bad depth B

theorem root_product_bound {R F : Finset ℕ} {qs : List ℕ} {B b : ℕ}
    (bad : ℕ → List ℕ) (depth : ℕ) (hB : 4 ≤ B) (hqs : qs.Nodup)
    (hprime : ∀ q ∈ R, q.Prime)
    (hknown : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ F)
    (hcover : ∀ q ∈ R, q ≤ B → q ∈ qs)
    (hunique : ∀ c ∈ F, ∀ p ∈ R, ∀ q ∈ R,
      c ∣ p + 1 → c ∣ q + 1 → p = q)
    (hbudget : ∑ q ∈ R, (q + 1).factorization 3 ≤ b) :
    ∏ q ∈ R, potential (bad q) depth q ≤ rootBound F b qs bad depth B := by
  have hpure := pure_product_bound bad depth hB hprime hknown hcover
  have hM : 0 ≤ pureBound F qs bad depth B :=
    (Finset.prod_nonneg (fun q _ => pathValue_nonneg bad depth q)).trans hpure
  have hu := finite_root_bound (pathValue_nonneg bad depth)
    (farWeight_one_le (by omega : 2 ≤ B)) hqs hcover hunique hbudget
    (fun q _ hqB => pathValue_far bad depth (by omega) (by omega)) hpure hM
  have heq : (∏ q ∈ R, pathValue bad depth q) =
      ∏ q ∈ R, potential (bad q) depth q := by
    apply Finset.prod_congr rfl
    intro q hq
    exact pathValue_eq bad depth (hprime q hq).two_le
  simpa only [heq, rootBound] using hu

/-- The finite root calculation now bounds every remaining support vertex
through the priority forest, so a checked rational gap refutes the state. -/
theorem forest_cutoff {P K F : Finset ℕ} {qs : List ℕ} {B b : ℕ}
    {prefixWeight lower : ℚ}
    (forest : Erdos1052EndpointForest.PriorityForest P K F)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hsquare : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1)
    (bad : ℕ → List ℕ) (depth : ℕ) (hB : 4 ≤ B) (hqs : qs.Nodup)
    (hbad : ∀ r ∈ Erdos1052EndpointForest.roots (P \ K) forest.parent,
      ∀ p ∈ P \ K, r < p → ∀ v ∈ bad r, ¬ v ∣ p + 1)
    (hcover : ∀ q ∈ Erdos1052EndpointForest.roots (P \ K) forest.parent,
      q ≤ B → q ∈ qs)
    (hunique : ∀ c ∈ F, ∀ p ∈ P \ K, ∀ q ∈ P \ K,
      c ∣ p + 1 → c ∣ q + 1 → p = q)
    (hbudget : ∑ q ∈ Erdos1052EndpointForest.roots (P \ K) forest.parent,
      (q + 1).factorization 3 ≤ b)
    (hprefix : 0 ≤ prefixWeight)
    (hlower : lower ≤ prefixWeight * ∏ p ∈ P \ K, (1 + 1 / (p : ℚ)))
    (hcheck : prefixWeight * rootBound F b qs bad depth B < lower) : False := by
  have hforest := Erdos1052CertifiedEndpointFastForest.product_bound
    forest hP hsquare bad depth hbad
  have hroots := root_product_bound
    (R := Erdos1052EndpointForest.roots (P \ K) forest.parent)
    (F := F) (qs := qs) bad depth hB hqs
    (fun q hq => (hP q (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1).1)
    (fun q hq => forest.root_factors q (Finset.mem_filter.mp hq).1
      (Finset.mem_filter.mp hq).2)
    hcover
    (fun c hc p hp q hq => hunique c hc p (Finset.mem_filter.mp hp).1
      q (Finset.mem_filter.mp hq).1) hbudget
  have hu := hforest.trans hroots
  exact (not_lt_of_ge (hlower.trans (mul_le_mul_of_nonneg_left hu hprefix))) hcheck

end Erdos1052EndpointFastRootCutoff

/- BEGIN EndpointPrefixRecursionUnchecked.lean fast namespace -/
/-! Least-prime prefix transitions and an abstract finite endpoint checker.
The numerical cutoff predicate is untrusted until a separate theorem shows
that its acceptance excludes all supports whose remaining primes exceed
its cutoff. Candidate rows are the complete, Fermat-filtered specification.
No inference depends on the choice of window, cutoff, child indices, or fuel.
At fuel zero a state must match a previously proved boundary contradiction;
passing no boundary states gives an ordinary closed finite proof. -/
namespace Erdos1052EndpointFastPrefix
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

/-- The actual least prime outside the recorded prefix. -/
def Next (P : Finset ℕ) (X : List ℕ) (q : ℕ) : Prop :=
  q ∈ P ∧ q ∉ X ∧ ∀ p ∈ P, p ∉ X → q ≤ p

theorem exists_next {P : Finset ℕ} {X : List ℕ}
    (h : ∃ p ∈ P, p ∉ X) : ∃ q, Next P X q := by
  classical
  let Q := P \ X.toFinset
  have hQ : Q.Nonempty := by
    obtain ⟨p, hp, hpX⟩ := h
    exact ⟨p, Finset.mem_sdiff.mpr ⟨hp, by simpa using hpX⟩⟩
  let q := Q.min' hQ
  have hq : q ∈ Q := Finset.min'_mem Q hQ
  obtain ⟨hqP, hqX⟩ := Finset.mem_sdiff.mp hq
  refine ⟨q, hqP, by simpa using hqX, ?_⟩
  intro p hp hpX
  exact Finset.min'_le Q p (Finset.mem_sdiff.mpr ⟨hp, by simpa using hpX⟩)

theorem next_ge {P : Finset ℕ} {X Y : List ℕ} {N q : ℕ}
    (h : St P X Y N) (hq : Next P X q) : N ≤ q := by
  by_contra hh
  exact hq.2.1 (h.2.2.2 q hq.1 (by omega))

/-- Recording the actual next prime also certifies every smaller prime. -/
theorem next_incl {P : Finset ℕ} {X Y : List ℕ} {N q : ℕ}
    (h : St P X Y N) (hq : Next P X q) : St P (q :: X) Y (q + 1) := by
  obtain ⟨hXP, hXn, hY, _⟩ := h
  refine ⟨?_, List.nodup_cons.mpr ⟨hq.2.1, hXn⟩, hY, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hq.1
    · exact hXP p hp
  · intro p hp hpq
    by_cases hpX : p ∈ X
    · exact List.mem_cons_of_mem _ hpX
    · have hqp := hq.2.2 p hp hpX
      have he : p = q := by omega
      exact List.mem_cons.mpr (Or.inl he)

/-- Prefix order is preserved independently of the weaker common state. -/
theorem next_known_lt {P : Finset ℕ} {X Y : List ℕ} {N q : ℕ}
    (h : St P X Y N) (hX : ∀ x ∈ X, x < N) (hq : Next P X q) :
    ∀ x ∈ q :: X, x < q + 1 := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · omega
  · have hxN := hX x hx
    have hNq := next_ge h hq
    omega

theorem next_ordinary {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N q : ℕ} (h : St P X Y N) (hq : Next P X q)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3)
    (hd : c ∣ q + 1) : c ∈ opens X := by
  have hcP := C.s1 c hc hc2 hc3 q hq.1 hd
  have htwo := two_mul_le hc hc2 (C.hP q hq.1).1 (C.hP q hq.1).2 hd
  have hcq : c < q := by have := hc.two_le; omega
  have hcX : c ∈ X := by
    by_contra hh
    have := hq.2.2 c hcP hh
    omega
  refine mem_opens hcX fun x hx hcx => ?_
  have he := C.s3 c hc hc2 hc3 q hq.1 x (h.1 x hx) hd hcx
  exact hq.2.1 (by rw [he]; exact hx)

/-- The definition of the remaining ledger records the next forbidden charge. -/
theorem ledger_next_dvd (X : List ℕ) :
    3 ^ 5 ∣ 3 ^ (ledgerLeft X + 1) * succProd X := by
  unfold ledgerLeft
  split_ifs with h1 h2 h3 h4
  · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
  · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
  · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3)
  · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4)
  · exact dvd_mul_right _ _

theorem remaining_budget {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N q : ℕ} (h : St P X Y N)
    (hqP : q ∈ P) (hqX : q ∉ X) : ¬ 3 ^ (ledgerLeft X + 1) ∣ q + 1 := by
  intro hd
  have hprod : (q + 1) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
    simpa only [Finset.prod_singleton] using
      (prod_mul_dvd h.1 h.2.1 (T := {q})
        (by intro p hp; have he := Finset.mem_singleton.mp hp; subst p; exact hqP)
        (by intro p hp; have he := Finset.mem_singleton.mp hp; subst p; exact hqX))
  exact C.led ((ledger_next_dvd X).trans ((Nat.mul_dvd_mul_right hd _).trans hprod))

/-- Canonical branch primes; duplicate row representations are irrelevant. -/
def candidates (X Y : List ℕ) (N B last : ℕ) : List ℕ :=
  (Erdos1052EndpointFastCanonicalOptions.primes (opens X) (ledgerLeft X) N B Y).filter
    (fun q => Nat.ble q last)

theorem next_candidate {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N B last q : ℕ} (h : St P X Y N)
    (hq : Next P X q) (hqB : q ≤ B) (hqlast : q ≤ last) :
    q ∈ candidates X Y N B last := by
  have hr := Erdos1052EndpointFastCanonicalOptions.prime_mem
    (fun c hc => (C.hP c (h.1 c (List.mem_filter.mp hc).1)).1)
    (C.hP q hq.1).1 (C.hP q hq.1).2
    (fun c hc hc2 hc3 hd => next_ordinary C h hq hc hc2 hc3 hd)
    (fun c hc hc2 hc3 => C.s6 c hc hc2 hc3 q hq.1)
    (remaining_budget C h hq.1 hq.2.1) (next_ge h hq) hqB
    (fun hqY => h.2.2.1 q hqY hq.1)
  apply List.mem_filter.mpr
  refine ⟨hr, ?_⟩
  exact Nat.ble_eq.mpr hqlast

/-- Nodes only provide guidance. Missing child indices reject a node;
extra child indices are ignored and have no mathematical effect. -/
structure Node where
  window : ℕ
  cutoff : ℕ
  children : List ℕ

def allChildren (f : ℕ → ℕ → Bool) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | q :: qs, i :: is => f q i && allChildren f qs is

theorem allChildren_sound {f : ℕ → ℕ → Bool} :
    ∀ qs is, allChildren f qs is = true → ∀ q ∈ qs, ∃ i, f q i = true
  | [], _, _, q, hq => by simp at hq
  | _ :: _, [], h, _, _ => by simp [allChildren] at h
  | p :: ps, i :: is, h, q, hq => by
    have hh : f p i = true ∧ allChildren f ps is = true := by
      simpa only [allChildren, Bool.and_eq_true] using h
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨i, hh.1⟩
    · exact allChildren_sound ps is hh.2 q hq

/-- `cutoffCheck X Y N B last` is required to refute every state in which
all unknown primes exceed `last`. Its proof is supplied by the endpoint
packing inequality; this generic recursion does not trust its implementation. -/
def check (nodes : ℕ → List ℕ → List ℕ → ℕ → Node)
    (cutoffCheck : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool)
    (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, X, Y, N => decide ((X,Y,N) ∈ holes)
  | fuel + 1, i, X, Y, N =>
    let node := nodes i X Y N
    Nat.ble node.cutoff node.window &&
      cutoffCheck X Y N node.window node.cutoff &&
      allChildren (fun q j => check nodes cutoffCheck holes fuel j (q :: X) Y (q + 1))
        (candidates X Y N node.window node.cutoff) node.children

theorem sound {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node)
    (cutoffCheck : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    (cutoff_sound : ∀ X Y N B last, St P X Y N →
      (∀ x ∈ X, x < N) → cutoffCheck X Y N B last = true →
      (∀ p ∈ P, p ∉ X → last < p) → False) :
    ∀ fuel i X Y N, St P X Y N → (∀ x ∈ X, x < N) → check nodes cutoffCheck holes fuel i X Y N = true → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro i X Y N h hX hc
    exact hholes X Y N (by simpa only [check, decide_eq_true_eq] using hc) h
  | succ fuel ih =>
    intro i X Y N h hX hc
    simp only [check, Bool.and_eq_true, Nat.ble_eq] at hc
    obtain ⟨⟨hcutB, hcut⟩, hchildren⟩ := hc
    have hex : ∃ p ∈ P, p ∉ X ∧ p ≤ (nodes i X Y N).cutoff := by
      by_contra hh
      apply cutoff_sound X Y N (nodes i X Y N).window (nodes i X Y N).cutoff h hX hcut
      intro p hp hpX
      by_contra hpgt
      exact hh ⟨p, hp, hpX, by omega⟩
    obtain ⟨p, hp, hpX, hplast⟩ := hex
    obtain ⟨q, hq⟩ := exists_next ⟨p, hp, hpX⟩
    have hqlast := le_trans (hq.2.2 p hp hpX) hplast
    have hqc := next_candidate C h hq (le_trans hqlast hcutB) hqlast
    obtain ⟨j, hj⟩ := allChildren_sound _ _ hchildren q hqc
    exact ih j (q :: X) Y (q + 1) (next_incl h hq) (next_known_lt h hX hq) hj

end Erdos1052EndpointFastPrefix

/- BEGIN EndpointContextCutoffUnchecked.lean fast namespace -/
/-! Concrete endpoint cutoff checker for the common sole-three context.
All arithmetic guidance is checked by an exact rational comparison. The
factorization, forest, resource, path-mask and Mersenne obligations are
discharged from Ctx and the prefix state. -/
namespace Erdos1052EndpointFastContextCutoff
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
open Erdos1052EndpointForest
open Erdos1052EndpointFastRootCutoff

def prefixRatio (X : List ℕ) : ℚ := (succProd X : ℚ) / (X.prod : ℚ)
def lower : ℚ := (243 / 128) / (1 + 1 / (2 : ℚ) ^ 128)

theorem prefixRatio_nonneg (X : List ℕ) : 0 ≤ prefixRatio X := by
  unfold prefixRatio
  positivity

theorem prefix_lower {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N : ℕ} (h : St P X Y N) :
    lower ≤ prefixRatio X * ∏ p ∈ P \ X.toFinset, (1 + 1 / (p : ℚ)) := by
  have hpow : (2 : ℚ) ^ 128 ≤ 2 ^ m :=
    pow_le_pow_right₀ (by norm_num) C.hm
  have hinv := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < 2 ^ 128) hpow
  have hprod0 : (0 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg (fun p _ => by positivity)
  have hseed := mul_le_mul_of_nonneg_right (add_le_add_left hinv 1) hprod0
  have hbal := balance_q C
  have hlow : lower ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
    unfold lower
    apply (div_le_iff₀ (by positivity : (0 : ℚ) < 1 + 1 / 2 ^ 128)).mpr
    nlinarith only [hseed, hbal]
  have hKP : X.toFinset ⊆ P := fun p hp => h.1 p (List.mem_toFinset.mp hp)
  have hX : (∏ p ∈ X.toFinset, (1 + 1 / (p : ℚ))) = prefixRatio X := by
    rw [List.prod_toFinset _ h.2.1]
    exact weight_list X (fun x hx => (C.hP x (h.1 x hx)).1.pos)
  rw [← Finset.prod_sdiff (f := fun p : ℕ => 1 + 1 / (p : ℚ)) hKP, hX] at hlow
  simpa only [mul_comm] using hlow

def qs (X Y : List ℕ) (lo B : ℕ) : List ℕ :=
  Erdos1052EndpointFastCanonicalOptions.primes (opens X) (ledgerLeft X) lo B Y

def mask (X Y : List ℕ) (lo : ℕ) : ℕ → List ℕ :=
  Erdos1052EndpointPrefixBadMasks.bad (opens X) Y lo (ledgerLeft X)

def upper (X Y : List ℕ) (lo B depth : ℕ) : ℚ :=
  rootBound (opens X).toFinset (ledgerLeft X) (qs X Y lo B) (mask X Y lo) depth B

theorem context_upper {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {lo B depth : ℕ} (h : St P X Y lo)
    (h3 : 3 ∉ P) (hB : 4 ≤ B) :
    ∏ p ∈ P \ X.toFinset, (1 + 1 / (p : ℚ)) ≤ upper X Y lo B depth := by
  classical
  let K := X.toFinset
  let F := (opens X).toFinset
  have hKP : K ⊆ P := fun p hp => h.1 p (List.mem_toFinset.mp hp)
  have hopen : ∀ c ∈ K, (∀ x ∈ K, ¬ c ∣ x + 1) → c ∈ F := by
    intro c hc hh
    exact List.mem_toFinset.mpr (mem_opens (List.mem_toFinset.mp hc)
      (fun x hx => hh x (List.mem_toFinset.mpr hx)))
  obtain ⟨forest⟩ := priority_forest C.hP hKP C.s1 C.s3 hopen
  let R := roots (P \ K) forest.parent
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
  have hRX : ∀ q ∈ R, q ∉ X := by
    intro q hq hqX
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2
      (List.mem_toFinset.mpr hqX)
  have hknown : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ F := by
    intro q hq
    exact forest.root_factors q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  have hcover : ∀ q ∈ R, q ≤ B → q ∈ qs X Y lo B := by
    intro q hq hqB
    apply Erdos1052EndpointFastCanonicalOptions.prime_mem
      (fun c hc => (C.hP c (h.1 c (List.mem_filter.mp hc).1)).1)
      (C.hP q (hRP q hq)).1 (C.hP q (hRP q hq)).2
      (fun c hc hc2 hc3 hd => List.mem_toFinset.mp (hknown q hq c hc hc2 hc3 hd))
      (fun c hc hc2 hc3 => C.s6 c hc hc2 hc3 q (hRP q hq))
      (Erdos1052EndpointFastPrefix.remaining_budget C h (hRP q hq) (hRX q hq))
      (by by_contra hh; exact hRX q hq (h.2.2.2 q (hRP q hq) (by omega)))
      hqB (fun hqY => h.2.2.1 q hqY (hRP q hq))
  have hbad : ∀ r ∈ R, ∀ p ∈ P \ K, r < p →
      ∀ v ∈ mask X Y lo r, ¬ v ∣ p + 1 := by
    intro r hr p hp hrp
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hpX : p ∉ X := fun hpx => (Finset.mem_sdiff.mp hp).2 (List.mem_toFinset.mpr hpx)
    apply Erdos1052EndpointPrefixBadMasks.bad_sound h.1 h.2.2.2 h.2.2.1 C.s1 C.s3
      (fun c hc hh => mem_opens hc hh)
    · intro hb q hq hqX
      have hh := Erdos1052EndpointFastPrefix.remaining_budget C h hq hqX
      simpa only [hb, zero_add, pow_one] using hh
    · intro q hq hqX hqj p hp hpX hqp
      exact Erdos1052EndpointPrefixLedger.exhausted_endpoint C h hq hqX hp hpX
        (Nat.ne_of_lt hqp) (le_of_eq hqj.symm)
    · exact hRP r hr
    · exact hRX r hr
    · exact hpP
    · exact hpX
    · exact hrp
  have hforest := Erdos1052CertifiedEndpointFastForest.product_bound
    forest C.hP C.s6 (mask X Y lo) depth hbad
  have hroot := root_product_bound (R := R) (F := F) (qs := qs X Y lo B)
    (mask X Y lo) depth hB
    (Erdos1052EndpointFastCanonicalOptions.primes_nodup (opens X) Y (ledgerLeft X) lo B)
    (fun q hq => (C.hP q (hRP q hq)).1) hknown hcover
    (fun c hc p hp q hq hcp hcq => by
      have hcX : c ∈ X := (List.mem_filter.mp (List.mem_toFinset.mp hc)).1
      have hcP := h.1 c hcX
      exact C.s3 c (C.hP c hcP).1 (C.hP c hcP).2
        (fun he => h3 (he ▸ hcP)) p (hRP p hp) q (hRP q hq) hcp hcq)
    (Erdos1052EndpointPrefixLedger.remaining_charge C h hRP hRX)
  exact hforest.trans hroot

def cutoffCheck (depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  decide (4 ≤ B) && decide (prefixRatio X * upper X Y (max N (last + 1)) B depth < lower)

theorem cutoff_sound {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {depth : ℕ} {X Y : List ℕ} {N B last : ℕ} (h : St P X Y N)
    (h3 : 3 ∉ P) (hc : cutoffCheck depth X Y N B last = true)
    (hall : ∀ p ∈ P, p ∉ X → last < p) : False := by
  simp only [cutoffCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hlo : St P X Y (max N (last + 1)) := by
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    intro p hp hplo
    by_contra hpX
    have hpn : N ≤ p := by
      by_contra hh
      exact hpX (h.2.2.2 p hp (by omega))
    have hlast := hall p hp hpX
    have hle : max N (last + 1) ≤ p := max_le hpn (by omega)
    omega
  have hu := context_upper (depth := depth) C hlo h3 hc.1
  have hl := prefix_lower C h
  have hprod := mul_le_mul_of_nonneg_left hu (prefixRatio_nonneg X)
  exact (not_lt_of_ge (hl.trans hprod)) hc.2

end Erdos1052EndpointFastContextCutoff

/- BEGIN EndpointRaisedPrefixRecursionUnchecked.lean fast namespace -/
/-! The prefix checker first raises its threshold using the proved abundance
floor. Guidance may therefore reproduce the numerical search exactly. Its
fuel-zero boundaries still use the recorded, unraised state, so independently
checked subtrees can be joined without recomputing their boundary records. -/
namespace Erdos1052EndpointFastRaisedPrefix
open Erdos1052Sole3FiveOddCertificate (Ctx St)
open Erdos1052EndpointFastPrefix
open Erdos1052EndpointAbundanceFloor (floor raised_state known_lt)

def check (nodes : ℕ → List ℕ → List ℕ → ℕ → Node)
    (cutoffCheck : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool)
    (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, X, Y, N => decide ((X,Y,N) ∈ holes)
  | fuel + 1, i, X, Y, N =>
    let lo := floor X N
    let node := nodes i X Y lo
    Nat.ble node.cutoff node.window &&
      cutoffCheck X Y lo node.window node.cutoff &&
      allChildren (fun q j => check nodes cutoffCheck holes fuel j (q :: X) Y (q + 1))
        (candidates X Y lo node.window node.cutoff) node.children

theorem sound {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node)
    (cutoffCheck : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    (cutoff_sound : ∀ X Y N B last, St P X Y N →
      (∀ x ∈ X, x < N) → cutoffCheck X Y N B last = true →
      (∀ p ∈ P, p ∉ X → last < p) → False) :
    ∀ fuel i X Y N, St P X Y N → (∀ x ∈ X, x < N) →
      check nodes cutoffCheck holes fuel i X Y N = true → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro i X Y N h hX hc
    exact hholes X Y N (by simpa only [check, decide_eq_true_eq] using hc) h
  | succ fuel ih =>
    intro i X Y N h hX hc
    let lo := floor X N
    have hl : St P X Y lo := raised_state C h
    have hXl : ∀ x ∈ X, x < lo := known_lt hX
    simp only [check, Bool.and_eq_true, Nat.ble_eq] at hc
    obtain ⟨⟨hcutB, hcut⟩, hchildren⟩ := hc
    have hex : ∃ p ∈ P, p ∉ X ∧ p ≤ (nodes i X Y lo).cutoff := by
      by_contra hh
      apply cutoff_sound X Y lo (nodes i X Y lo).window (nodes i X Y lo).cutoff hl hXl hcut
      intro p hp hpX
      by_contra hpgt
      exact hh ⟨p, hp, hpX, by omega⟩
    obtain ⟨p, hp, hpX, hplast⟩ := hex
    obtain ⟨q, hq⟩ := exists_next ⟨p, hp, hpX⟩
    have hqlast := le_trans (hq.2.2 p hp hpX) hplast
    have hqc := next_candidate C hl hq (le_trans hqlast hcutB) hqlast
    obtain ⟨j, hj⟩ := allChildren_sound _ _ hchildren q hqc
    exact ih j (q :: X) Y (q + 1) (next_incl h hq) (next_known_lt h hX hq) hj

end Erdos1052EndpointFastRaisedPrefix

/- BEGIN EndpointCompleteCheckerUnchecked.lean fast namespace -/
/-! The concrete endpoint arithmetic and the least-prime recursion are now
joined. Only finite evaluation of `check` remains for a chosen node generator,
with optional previously proved boundary states. -/
namespace Erdos1052EndpointFastCompleteChecker
open Erdos1052Sole3FiveOddCertificate (Ctx St)
open Erdos1052EndpointFastPrefix (Node)

def check (nodes : ℕ → List ℕ → List ℕ → ℕ → Node) (depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (fuel index : ℕ) (X Y : List ℕ) (N : ℕ) : Bool :=
  Erdos1052EndpointFastRaisedPrefix.check nodes
    (Erdos1052EndpointFastContextCutoff.cutoffCheck depth) holes fuel index X Y N

theorem sound {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (h3 : 3 ∉ P)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node) (depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    {fuel index : ℕ} {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hX : ∀ x ∈ X, x < N)
    (hc : check nodes depth holes fuel index X Y N = true) : False := by
  apply Erdos1052EndpointFastRaisedPrefix.sound C nodes
    (Erdos1052EndpointFastContextCutoff.cutoffCheck depth) holes hholes
    (fun X Y N B last hs _ hc hall =>
      Erdos1052EndpointFastContextCutoff.cutoff_sound C hs h3 hc hall)
    fuel index X Y N h hX hc

theorem root_contradiction {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (h3 : 3 ∉ P) (Y : List ℕ) (hY : ∀ y ∈ Y, y ∉ P)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node) (depth fuel index : ℕ)
    (hc : check nodes depth [] fuel index [] Y 5 = true) : False := by
  have h : St P [] Y 5 := by
    refine ⟨by simp, by simp, hY, ?_⟩
    intro p hp hp5
    have hpp := (C.hP p hp).1
    have hp2 := (C.hP p hp).2
    have hp3 : p ≠ 3 := fun he => h3 (he ▸ hp)
    interval_cases p <;> first | exact (hp2 rfl).elim | exact (hp3 rfl).elim | norm_num at hpp
  exact sound C h3 nodes depth [] (by simp) h (by simp) hc

end Erdos1052EndpointFastCompleteChecker

/- BEGIN EndpointComputedGuideUnchecked.lean fast namespace -/
/- Deterministic, untrusted guidance for the certified endpoint checker.
The checker independently verifies the chosen cutoff and every branch.
No correctness claim is made about these bounded search heuristics. -/
namespace Erdos1052EndpointFastComputedGuide
open Erdos1052EndpointFastContextCutoff (cutoffCheck qs)
open Erdos1052EndpointFastPrefix (Node candidates)

def window (depth : ℕ) (X Y : List ℕ) (N : ℕ) : ℕ → ℕ → ℕ
  | 0, B => B
  | fuel + 1, B =>
      if cutoffCheck depth X Y N B B then B
      else window depth X Y N fuel (2 * B)

def cutoff (depth : ℕ) (X Y : List ℕ) (N B : ℕ) : List ℕ → ℕ
  | [] => B
  | p :: ps =>
      if cutoffCheck depth X Y N B p then p
      else cutoff depth X Y N B ps

def node (depth : ℕ) (_index : ℕ) (X Y : List ℕ) (N : ℕ) : Node :=
  let B := window depth X Y N 6 N
  let points := (qs X Y N B).mergeSort (fun a b => Nat.ble a b)
  let last := cutoff depth X Y N B ((N - 1) :: points)
  ⟨B, last, List.replicate (candidates X Y N B last).length 0⟩

end Erdos1052EndpointFastComputedGuide
/- END EndpointFastProviderStackUnchecked.lean -/

/- BEGIN EndpointComputedGuideProfiles.leanpart -/
namespace Erdos1052EndpointComputedGuideProfiles

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option profiler true in
theorem seven_closed :
    Erdos1052EndpointCompleteChecker.check
      (Erdos1052EndpointComputedGuide.node 3) 3 [] 2 0
      [7] [3,23,137,547] 8 = true := by decide +kernel

#print axioms Erdos1052EndpointComputedGuideProfiles.seven_closed

end Erdos1052EndpointComputedGuideProfiles
/- END EndpointComputedGuideProfiles.leanpart -/

/- BEGIN EndpointFastProviderProfiles.leanpart -/
namespace Erdos1052EndpointFastProviderProfiles
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option profiler true in
theorem seven_closed :
    Erdos1052EndpointFastCompleteChecker.check
      (Erdos1052EndpointFastComputedGuide.node 3) 3 [] 2 0
      [7] [3,23,137,547] 8 = true := by decide +kernel
#print axioms Erdos1052EndpointFastProviderProfiles.seven_closed
end Erdos1052EndpointFastProviderProfiles
/- END EndpointFastProviderProfiles.leanpart -/

#print axioms Erdos1052EndpointCompleteChecker.root_contradiction
#print axioms Erdos1052EndpointCheckpointChecker.hits_sound
#print axioms Erdos1052EndpointCheckpointChecker.sound
#print axioms Erdos1052EndpointCheckpointChecker.root_contradiction
#print axioms Erdos1052ThreeSevenOddCancellation.fixed_cancel
#print axioms Erdos1052ThreeSevenOddCancellation.normalized_context
#print axioms Erdos1052ThreeSevenOddCancellation.excluded_branch
#print axioms Erdos1052ThreeSevenOddExactTarget.exact_target
#print axioms Erdos1052FiniteConsumerFast.multipliers_eq
#print axioms Erdos1052FiniteConsumerFast.children_eq
#print axioms Erdos1052CertifiedEndpointFastPath.potential_eq
#print axioms Erdos1052CertifiedEndpointFastPath.path_bound
#print axioms Erdos1052EndpointFastBoundedOptions.options_eq
#print axioms Erdos1052EndpointFastBoundedOptions.prime_covered
#print axioms Erdos1052EndpointFastContextCutoff.cutoff_sound
#print axioms Erdos1052EndpointFastCompleteChecker.root_contradiction

/- BEGIN EndpointFermatBinaryUnchecked.lean -/
/- Binary modular exponentiation reduces after every square and product.
The exponent-zero guard stops before unused high bits. This gives exactly
the original Fermat answers, with intermediates of at most twice the
modulus bit length whenever the modulus is positive. -/
namespace Erdos1052EndpointFermatBinary
open Erdos1052EndpointFermatAdmit (bases)

def powMod2 (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | fuel + 1, b, e =>
      if e = 0 then 1 % v else
      ((powMod2 v fuel b (e / 2)) ^ 2 % v * ((b % v) ^ (e % 2) % v)) % v

theorem powMod2_eq (v : ℕ) : ∀ fuel b e : ℕ,
    e < 2 ^ fuel → powMod2 v fuel b e = b ^ e % v
  | 0, b, e, he => by
      have hz : e = 0 := by rw [pow_zero] at he; omega
      rw [hz, pow_zero]
      rfl
  | fuel + 1, b, e, he => by
      have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      unfold powMod2
      split_ifs with hz
      · rw [hz, pow_zero]
      · rw [powMod2_eq v fuel b (e / 2) hhalf]
        rw [← Nat.pow_mod (b ^ (e / 2)) 2 v, ← Nat.pow_mod b (e % 2) v,
          ← Nat.mul_mod, ← pow_mul', ← pow_add, Nat.div_add_mod]

theorem byte_eq (v b e : ℕ) (he : e < 2 ^ 128) :
    powMod2 v 128 b e = Erdos1052EndpointFermatAdmit.powMod v 16 b e := by
  rw [powMod2_eq v 128 b e he,
    Erdos1052EndpointFermatAdmit.powMod_eq v 16 b e (by norm_num at he ⊢; exact he)]

def primePass (p : ℕ) : Bool :=
  Nat.ble 2 p &&
    (if p < 256 ^ 16 then
      bases.all (fun b => Nat.beq p b || Nat.beq (Nat.gcd b p) 1) &&
      bases.all (fun b => Nat.beq p b || Nat.beq (powMod2 p 128 b (p - 1)) (1 % p))
    else true)

theorem primePass_eq_fast (p : ℕ) :
    primePass p = Erdos1052EndpointFermatFast.primePass p := by
  by_cases hp : p < 256 ^ 16
  · have he : p - 1 < 2 ^ 128 := by norm_num at hp ⊢; omega
    have hh : ∀ b, powMod2 p 128 b (p - 1) =
        Erdos1052EndpointFermatAdmit.powMod p 16 b (p - 1) :=
      fun b => byte_eq p b (p - 1) he
    simp only [primePass, Erdos1052EndpointFermatFast.primePass, if_pos hp, hh]
  · simp only [primePass, Erdos1052EndpointFermatFast.primePass, if_neg hp]

theorem primePass_eq (p : ℕ) :
    primePass p = Erdos1052EndpointFermatAdmit.primePass p :=
  (primePass_eq_fast p).trans (Erdos1052EndpointFermatFast.primePass_eq p)

theorem prime_admitted (p : ℕ) (hp : p.Prime) : primePass p = true := by
  rw [primePass_eq]
  exact Erdos1052EndpointFermatAdmit.prime_admitted p hp

end Erdos1052EndpointFermatBinary
/- END EndpointFermatBinaryUnchecked.lean -/

/- BEGIN FiniteConsumerBinaryUnchecked.lean -/
/- Exact-equivalent consumer enumeration. Cheap multiplier exclusions precede
all primality-filter work; every small gcd test precedes Fermat powers. -/
namespace Erdos1052FiniteConsumerBinary

def multipliers (bad : List ℕ) (c : ℕ) : List ℕ :=
  (List.range 30).filter fun m =>
    decide (2 ≤ m) && decide (m % 2 = 0) && decide (¬ c ∣ m) &&
      bad.all (fun v => decide (¬ v ∣ m)) &&
      Erdos1052EndpointFermatBinary.primePass (m * c - 1)

def children (bad : List ℕ) (c : ℕ) : List ℕ :=
  (multipliers bad c).map (fun m => m * c - 1)

theorem multipliers_eq (bad : List ℕ) (c : ℕ) :
    multipliers bad c = Erdos1052FiniteConsumerChildren.multipliers
      Erdos1052EndpointFermatAdmit.primePass bad c := by
  unfold multipliers Erdos1052FiniteConsumerChildren.multipliers
  apply List.filter_congr
  intro m _
  rw [Erdos1052EndpointFermatBinary.primePass_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true]
  tauto

theorem children_eq (bad : List ℕ) (c : ℕ) :
    children bad c = Erdos1052FiniteConsumerChildren.children
      Erdos1052EndpointFermatAdmit.primePass bad c := by
  rw [children, multipliers_eq]
  rfl

end Erdos1052FiniteConsumerBinary
/- END FiniteConsumerBinaryUnchecked.lean -/

/- BEGIN CertifiedEndpointBinaryPathUnchecked.lean -/
/-! Instantiated endpoint potential: the executable Fermat filter has its
prime-preservation proof supplied, so no external filter assumption remains.
Append after IteratedConsumerPotential, FiniteConsumerChildren and
EndpointFermatAdmit. -/
namespace Erdos1052CertifiedEndpointBinaryPath
open scoped BigOperators

def potential (bad : List ℕ) (depth p : ℕ) : ℚ :=
  Erdos1052IteratedConsumerPotential.weight
    (Erdos1052FiniteConsumerBinary.children bad)
    Erdos1052FiniteConsumerChildren.farFloor depth p

theorem potential_eq (bad : List ℕ) (depth p : ℕ) :
    potential bad depth p = Erdos1052CertifiedEndpointPath.potential bad depth p := by
  have hc : Erdos1052FiniteConsumerBinary.children bad =
      Erdos1052FiniteConsumerChildren.children Erdos1052EndpointFermatAdmit.primePass bad :=
    funext (Erdos1052FiniteConsumerBinary.children_eq bad)
  unfold potential Erdos1052CertifiedEndpointPath.potential
  rw [hc]

theorem one_add_le (bad : List ℕ) (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ potential bad depth p :=
  by simpa only [potential_eq] using Erdos1052CertifiedEndpointPath.one_add_le bad depth hp

theorem le_B (bad : List ℕ) (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    potential bad depth p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
  by simpa only [potential_eq] using Erdos1052CertifiedEndpointPath.le_B bad depth hp

theorem step (bad : List ℕ) (depth : ℕ) {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hbad : ∀ v ∈ bad, ¬ v ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * potential bad depth p ≤ potential bad depth c :=
  by simpa only [potential_eq] using
    Erdos1052CertifiedEndpointPath.step bad depth hc hc2 hp hp2 hd hsq hbad

theorem path_bound (bad : List ℕ) (depth : ℕ) (g : ℕ → ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hdiv : ∀ p ∈ P, g p ∈ P → g p ∣ p + 1)
    (hsq : ∀ p ∈ P, g p ∈ P → ¬ g p * g p ∣ p + 1)
    (hbad : ∀ p ∈ P, g p ∈ P → ∀ v ∈ bad, ¬ v ∣ p + 1)
    (hinj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') :
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      ∏ q ∈ P.filter (fun q => g q ∉ P), potential bad depth q :=
  by simpa only [potential_eq] using
    Erdos1052CertifiedEndpointPath.path_bound bad depth g P hP hdiv hsq hbad hinj

end Erdos1052CertifiedEndpointBinaryPath
/- END CertifiedEndpointBinaryPathUnchecked.lean -/

/- BEGIN EndpointBinaryBoundedOptionsUnchecked.lean -/
/- Exact-equivalent bounded rows with cheap banned-label exclusion before
Fermat work. The row enumeration itself remains the checked original. -/
namespace Erdos1052EndpointBinaryBoundedOptions

def options (F : List ℕ) (b lo B : ℕ) (banned : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (Erdos1052EndpointBoundedOptions.rows F b B).filter fun row =>
    Nat.ble lo row.1 && Nat.ble row.1 B && decide (row.1 ∉ banned) &&
      Erdos1052EndpointFermatBinary.primePass row.1

theorem options_eq (F : List ℕ) (b lo B : ℕ) (banned : List ℕ) :
    options F b lo B banned = Erdos1052EndpointBoundedOptions.options F b lo B banned := by
  unfold options Erdos1052EndpointBoundedOptions.options
  apply List.filter_congr
  intro row _
  rw [Erdos1052EndpointFermatBinary.primePass_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true]
  tauto

theorem prime_covered {F banned : List ℕ} {p b lo B : ℕ}
    (hF : ∀ c ∈ F, c.Prime) (hp : p.Prime) (hp2 : p ≠ 2)
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ F)
    (hsq : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ p + 1)
    (hbudget : ¬ 3 ^ (b + 1) ∣ p + 1)
    (hlo : lo ≤ p) (hhi : p ≤ B) (hban : p ∉ banned) :
    ∃ d j, (p, d, j) ∈ options F b lo B banned := by
  rw [options_eq]
  exact Erdos1052EndpointBoundedOptions.prime_covered
    hF hp hp2 hknown hsq hbudget hlo hhi hban

end Erdos1052EndpointBinaryBoundedOptions
/- END EndpointBinaryBoundedOptionsUnchecked.lean -/

/- BEGIN EndpointBinaryProviderStackUnchecked.lean -/
/- Exact namespace/provider substitution only; no old module is changed.
Append after FastConsumer, FastPath and FastBoundedOptions plus original stack. -/

/- BEGIN CertifiedEndpointForestUnchecked.lean fast namespace -/
/-! Global-mask composition of priority endpoint forests and certified path
potentials. This is suitable for the global sole-three ledger. A merely
local nonseed reserve needs an additional finite-depth path argument. -/
namespace Erdos1052CertifiedEndpointBinaryForest
open scoped BigOperators
open Erdos1052EndpointForest
open Erdos1052CertifiedEndpointBinaryPath (potential)

theorem product_bound {P K F : Finset ℕ} (forest : PriorityForest P K F)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hsquare : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ P, ¬ c * c ∣ p + 1)
    (bad : ℕ → List ℕ) (depth : ℕ)
    (hbad : ∀ r ∈ roots (P \ K) forest.parent,
      ∀ p ∈ P \ K, r < p → ∀ v ∈ bad r, ¬ v ∣ p + 1) :
    ∏ p ∈ P \ K, (1 + 1 / (p : ℚ)) ≤
      ∏ r ∈ roots (P \ K) forest.parent, potential (bad r) depth r := by
  apply Erdos1052EndpointForest.product_bound
    (fun r p => potential (bad r) depth p)
    (fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1.pos)
    forest.descending forest.injective
  · intro r hr p hp hroot
    exact Erdos1052CertifiedEndpointBinaryPath.one_add_le (bad r) depth
      (hP p (Finset.mem_sdiff.mp hp).1).1.two_le
  · intro r hr p hp hroot hpar
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hcP := (Finset.mem_sdiff.mp hpar).1
    have hc3 := forest.ordinary_parent p hp hpar
    have hlt : r < p := component_root_lt forest.descending
      (Finset.mem_filter.mpr ⟨hp, hroot⟩) hpar
    exact Erdos1052CertifiedEndpointBinaryPath.step (bad r) depth
      (hP _ hcP).1 (hP _ hcP).2 (hP p hpP).1 (hP p hpP).2
      (forest.divides p hp)
      (hsquare _ (hP _ hcP).1 (hP _ hcP).2 hc3 p hpP)
      (hbad r hr p hp hlt)

end Erdos1052CertifiedEndpointBinaryForest

/- BEGIN EndpointMersenneTailUnchecked.lean fast namespace -/
/-! Reuse the kernel-checked finite Mersenne classification through exponent89
for root-specific endpoint potentials. This avoids a new dynamic tail proof.
The bound is valid at every N; on all observed e7 windows it is sharper than
the sixteen-exponent tail used in Dolcruz's numerical replay. -/
namespace Erdos1052EndpointBinaryMersenneTail
open scoped BigOperators
open Erdos1052SupportedMersenneProduct (survivors weight cutoff)
open Erdos1052CertifiedEndpointBinaryPath (potential)

def tail (N : ℕ) : ℚ :=
  (∏ q ∈ survivors [] [] N, weight q) *
    (((cutoff : ℚ) + 1) / ((cutoff : ℚ) - 3))

theorem product_bound (bad : ℕ → List ℕ) (depth : ℕ) (R : Finset ℕ)
    (N : ℕ) (hN : 5 ≤ N)
    (hprime : ∀ q ∈ R, q.Prime)
    (hpow : ∀ q ∈ R, ∃ k, q + 1 = 2 ^ k)
    (hRN : ∀ q ∈ R, N ≤ q) :
    ∏ q ∈ R, potential (bad q) depth q ≤ tail N := by
  apply Erdos1052SupportedMersenneProduct.supported_product_bound
    (fun q => potential (bad q) depth q) R [] [] N hN hprime hpow hRN
    (fun q _ => by simp) (fun q _ => by simp)
  intro q hq
  refine ⟨?_, Erdos1052CertifiedEndpointBinaryPath.le_B (bad q) depth (hprime q hq).two_le⟩
  exact (show (0 : ℚ) ≤ 1 + 1 / (q : ℚ) by positivity).trans
    (Erdos1052CertifiedEndpointBinaryPath.one_add_le (bad q) depth (hprime q hq).two_le)

end Erdos1052EndpointBinaryMersenneTail

/- BEGIN EndpointCanonicalOptionsUnchecked.lean fast namespace -/
/-! Canonicalize endpoint options by their prime coordinate.  Different
factorization rows for the same integer cannot create duplicate resources:
the endpoint data is recomputed from q, not chosen from a representing row.
Append after BoundedOptions and Packing. -/
namespace Erdos1052EndpointBinaryCanonicalOptions
open EndpointPacking

def primes (F : List ℕ) (b lo B : ℕ) (banned : List ℕ) : List ℕ :=
  ((Erdos1052EndpointBinaryBoundedOptions.options F b lo B banned).map Prod.fst).dedup

theorem primes_nodup (F banned : List ℕ) (b lo B : ℕ) :
    (primes F b lo B banned).Nodup := List.nodup_dedup _

theorem prime_mem {F banned : List ℕ} {p b lo B : ℕ}
    (hF : ∀ c ∈ F, c.Prime) (hp : p.Prime) (hp2 : p ≠ 2)
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ F)
    (hsq : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ p + 1)
    (hbudget : ¬ 3 ^ (b + 1) ∣ p + 1)
    (hlo : lo ≤ p) (hhi : p ≤ B) (hban : p ∉ banned) :
    p ∈ primes F b lo B banned := by
  obtain ⟨d, j, hj⟩ := Erdos1052EndpointBinaryBoundedOptions.prime_covered
    hF hp hp2 hknown hsq hbudget hlo hhi hban
  simp only [primes, List.mem_dedup]
  exact List.mem_map.mpr ⟨(p, d, j), hj, rfl⟩

/-- The actual value function can be any certified nonnegative path bound. -/
def endpoint (F : Finset ℕ) (value : ℕ → ℚ) (hv : ∀ q, 0 ≤ value q)
    (q : ℕ) : Endpoint where
  used := F.filter (fun c => c ∣ q + 1)
  threes := (q + 1).factorization 3
  value := value q
  nonneg := hv q

def endpoints (F : Finset ℕ) (value : ℕ → ℚ) (hv : ∀ q, 0 ≤ value q)
    (qs : List ℕ) : List Endpoint := qs.map (endpoint F value hv)

/-- The selected near roots occur in the same order as the canonical options.
This eliminates any sorting or permutation premise from packing coverage. -/
def selected (F : Finset ℕ) (value : ℕ → ℚ) (hv : ∀ q, 0 ≤ value q)
    (qs : List ℕ) (R : Finset ℕ) : List Endpoint :=
  (qs.filter (fun q => q ∈ R)).map (endpoint F value hv)

theorem selected_sublist (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (qs : List ℕ) (R : Finset ℕ) :
    (selected F value hv qs R).Sublist (endpoints F value hv qs) := by
  have hs : (qs.filter (fun q => q ∈ R)).Sublist qs := List.filter_sublist
  exact hs.map _

theorem endpoint_used_subset (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (q : ℕ) :
    (endpoint F value hv q).used ⊆ F := Finset.filter_subset _ _

theorem endpoint_nonpure_iff (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (q : ℕ) :
    1 ≤ (endpoint F value hv q).used.card + (endpoint F value hv q).threes ↔
      (F.filter (fun c => c ∣ q + 1)).Nonempty ∨ 0 < (q + 1).factorization 3 := by
  change 1 ≤ (F.filter (fun c => c ∣ q + 1)).card + (q + 1).factorization 3 ↔ _
  rw [← Finset.card_pos]
  omega

theorem endpoints_subsets (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (qs : List ℕ) :
    ∀ e ∈ endpoints F value hv qs, e.used ⊆ F := by
  intro e he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  exact endpoint_used_subset F value hv q

theorem endpoints_pairwise {F : Finset ℕ} {value : ℕ → ℚ}
    {hv : ∀ q, 0 ≤ value q} {qs : List ℕ} (hn : qs.Nodup)
    (hunique : ∀ c ∈ F, ∀ p ∈ qs, ∀ q ∈ qs,
      c ∣ p + 1 → c ∣ q + 1 → p = q) :
    (endpoints F value hv qs).Pairwise (fun a b => Disjoint a.used b.used) := by
  apply List.pairwise_map.mpr
  apply hn.imp_of_mem
  intro p q hp hq hpq
  apply Finset.disjoint_left.mpr
  intro c hcp hcq
  obtain ⟨hcF, hdp⟩ := Finset.mem_filter.mp hcp
  obtain ⟨_, hdq⟩ := Finset.mem_filter.mp hcq
  exact hpq (hunique c hcF p hp q hq hdp hdq)

theorem endpoints_charge (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (qs : List ℕ) :
    charge (endpoints F value hv qs) =
      (qs.map (fun q => (q + 1).factorization 3)).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simpa only [endpoints, List.map_cons, charge,
      endpoint, List.sum_cons] using congrArg ((q + 1).factorization 3 + ·) ih

theorem endpoints_product (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (qs : List ℕ) :
    ((endpoints F value hv qs).map Endpoint.value).prod = (qs.map value).prod := by
  simp only [endpoints, List.map_map, endpoint, Function.comp_def]

end Erdos1052EndpointBinaryCanonicalOptions

/- BEGIN EndpointRootCutoffUnchecked.lean fast namespace -/
/-! Complete finite-root cutoff: non-pure near options enter the packing DP;
pure near options enter a finite product; all remaining pure roots use the
kernel-checked Mersenne tail. The maximum with one only totalizes the value
function on irrelevant integers, and is equality on every actual prime. -/
namespace Erdos1052EndpointBinaryRootCutoff
open scoped BigOperators
open EndpointPacking
open Erdos1052EndpointFiniteRootPacking
open Erdos1052CertifiedEndpointBinaryPath (potential)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti two_pow_of_no_odd_prime)

def pathValue (bad : ℕ → List ℕ) (depth q : ℕ) : ℚ :=
  max 1 (potential (bad q) depth q)

theorem pathValue_one_le (bad : ℕ → List ℕ) (depth q : ℕ) :
    1 ≤ pathValue bad depth q := le_max_left _ _

theorem pathValue_nonneg (bad : ℕ → List ℕ) (depth q : ℕ) :
    0 ≤ pathValue bad depth q := zero_le_one.trans (pathValue_one_le bad depth q)

theorem pathValue_eq (bad : ℕ → List ℕ) (depth : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    pathValue bad depth q = potential (bad q) depth q := by
  apply max_eq_right
  exact (le_add_of_nonneg_right (by positivity : (0 : ℚ) ≤ 1 / (q : ℚ))).trans
    (Erdos1052CertifiedEndpointBinaryPath.one_add_le (bad q) depth hq)

def farWeight (B : ℕ) : ℚ := ((B : ℚ) + 1) / ((B : ℚ) - 1)

theorem farWeight_one_le {B : ℕ} (hB : 2 ≤ B) : 1 ≤ farWeight B := by
  have hBq : (2 : ℚ) ≤ B := by exact_mod_cast hB
  unfold farWeight
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem pathValue_far (bad : ℕ → List ℕ) (depth : ℕ) {B q : ℕ}
    (hB : 2 ≤ B) (hBq : B ≤ q) : pathValue bad depth q ≤ farWeight B := by
  rw [pathValue_eq bad depth (hB.trans hBq)]
  exact (Erdos1052CertifiedEndpointBinaryPath.le_B (bad q) depth (hB.trans hBq)).trans
    (B_anti hB hBq)

theorem pure_root_pow {F : Finset ℕ} {q : ℕ}
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ F)
    (hzero : ¬ 1 ≤ cost F q) : ∃ k, q + 1 = 2 ^ k := by
  apply two_pow_of_no_odd_prime
  intro c hc hc2 hd
  by_cases hc3 : c = 3
  · subst c
    have hv := (show Nat.Prime 3 by decide).factorization_pos_of_dvd (by omega) hd
    unfold cost at hzero
    omega
  · have hmem : c ∈ F.filter (fun r => r ∣ q + 1) :=
      Finset.mem_filter.mpr ⟨hknown c hc hc2 hc3 hd, hd⟩
    have hpos := Finset.card_pos.mpr ⟨c, hmem⟩
    unfold cost at hzero
    omega

def pureOptions (F : Finset ℕ) (qs : List ℕ) : Finset ℕ :=
  qs.toFinset.filter (fun q => ¬ 1 ≤ cost F q)

def pureBound (F : Finset ℕ) (qs : List ℕ) (bad : ℕ → List ℕ)
    (depth B : ℕ) : ℚ :=
  (∏ q ∈ pureOptions F qs, pathValue bad depth q) *
    Erdos1052EndpointBinaryMersenneTail.tail (B + 1)

theorem pure_product_bound {R F : Finset ℕ} {qs : List ℕ} {B : ℕ}
    (bad : ℕ → List ℕ) (depth : ℕ) (hB : 4 ≤ B)
    (hprime : ∀ q ∈ R, q.Prime)
    (hknown : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ F)
    (hcover : ∀ q ∈ R, q ≤ B → q ∈ qs) :
    ∏ q ∈ R.filter (fun q => ¬ 1 ≤ cost F q), pathValue bad depth q ≤
      pureBound F qs bad depth B := by
  classical
  let S := R.filter (fun q => ¬ 1 ≤ cost F q)
  let T := S.filter (fun q => ¬ q ≤ B)
  have hsub : S.filter (fun q => q ≤ B) ⊆ pureOptions F qs := by
    intro q hq
    obtain ⟨hqS, hqB⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqR, hq0⟩ := Finset.mem_filter.mp hqS
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hcover q hqR hqB), hq0⟩
  have hnear : ∏ q ∈ S.filter (fun q => q ≤ B), pathValue bad depth q ≤
      ∏ q ∈ pureOptions F qs, pathValue bad depth q :=
    Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun q _ => pathValue_nonneg bad depth q)
      (fun q _ _ => pathValue_one_le bad depth q)
  have hTp : ∀ q ∈ T, q.Prime := fun q hq =>
    hprime q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hfar : ∏ q ∈ T, pathValue bad depth q ≤
      Erdos1052EndpointBinaryMersenneTail.tail (B + 1) := by
    have heq : (∏ q ∈ T, pathValue bad depth q) =
        ∏ q ∈ T, potential (bad q) depth q := by
      apply Finset.prod_congr rfl
      intro q hq
      exact pathValue_eq bad depth (hTp q hq).two_le
    rw [heq]
    apply Erdos1052EndpointBinaryMersenneTail.product_bound bad depth T (B + 1)
      (by omega) hTp
    · intro q hq
      obtain ⟨hqS, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqR, hq0⟩ := Finset.mem_filter.mp hqS
      exact pure_root_pow (hknown q hqR) hq0
    · intro q hq
      have := (Finset.mem_filter.mp hq).2
      omega
  have hfar0 : (0 : ℚ) ≤ ∏ q ∈ T, pathValue bad depth q :=
    Finset.prod_nonneg (fun q _ => pathValue_nonneg bad depth q)
  have htail0 := hfar0.trans hfar
  change (∏ q ∈ S, pathValue bad depth q) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => q ≤ B)]
  exact mul_le_mul hnear hfar hfar0
    (Finset.prod_nonneg (fun q _ => pathValue_nonneg bad depth q))

def rootBound (F : Finset ℕ) (b : ℕ) (qs : List ℕ)
    (bad : ℕ → List ℕ) (depth B : ℕ) : ℚ :=
  prunedBound (farWeight B)
      (packingOptions F (pathValue bad depth) (pathValue_nonneg bad depth) qs) F b *
    pureBound F qs bad depth B

theorem root_product_bound {R F : Finset ℕ} {qs : List ℕ} {B b : ℕ}
    (bad : ℕ → List ℕ) (depth : ℕ) (hB : 4 ≤ B) (hqs : qs.Nodup)
    (hprime : ∀ q ∈ R, q.Prime)
    (hknown : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ F)
    (hcover : ∀ q ∈ R, q ≤ B → q ∈ qs)
    (hunique : ∀ c ∈ F, ∀ p ∈ R, ∀ q ∈ R,
      c ∣ p + 1 → c ∣ q + 1 → p = q)
    (hbudget : ∑ q ∈ R, (q + 1).factorization 3 ≤ b) :
    ∏ q ∈ R, potential (bad q) depth q ≤ rootBound F b qs bad depth B := by
  have hpure := pure_product_bound bad depth hB hprime hknown hcover
  have hM : 0 ≤ pureBound F qs bad depth B :=
    (Finset.prod_nonneg (fun q _ => pathValue_nonneg bad depth q)).trans hpure
  have hu := finite_root_bound (pathValue_nonneg bad depth)
    (farWeight_one_le (by omega : 2 ≤ B)) hqs hcover hunique hbudget
    (fun q _ hqB => pathValue_far bad depth (by omega) (by omega)) hpure hM
  have heq : (∏ q ∈ R, pathValue bad depth q) =
      ∏ q ∈ R, potential (bad q) depth q := by
    apply Finset.prod_congr rfl
    intro q hq
    exact pathValue_eq bad depth (hprime q hq).two_le
  simpa only [heq, rootBound] using hu

/-- The finite root calculation now bounds every remaining support vertex
through the priority forest, so a checked rational gap refutes the state. -/
theorem forest_cutoff {P K F : Finset ℕ} {qs : List ℕ} {B b : ℕ}
    {prefixWeight lower : ℚ}
    (forest : Erdos1052EndpointForest.PriorityForest P K F)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hsquare : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1)
    (bad : ℕ → List ℕ) (depth : ℕ) (hB : 4 ≤ B) (hqs : qs.Nodup)
    (hbad : ∀ r ∈ Erdos1052EndpointForest.roots (P \ K) forest.parent,
      ∀ p ∈ P \ K, r < p → ∀ v ∈ bad r, ¬ v ∣ p + 1)
    (hcover : ∀ q ∈ Erdos1052EndpointForest.roots (P \ K) forest.parent,
      q ≤ B → q ∈ qs)
    (hunique : ∀ c ∈ F, ∀ p ∈ P \ K, ∀ q ∈ P \ K,
      c ∣ p + 1 → c ∣ q + 1 → p = q)
    (hbudget : ∑ q ∈ Erdos1052EndpointForest.roots (P \ K) forest.parent,
      (q + 1).factorization 3 ≤ b)
    (hprefix : 0 ≤ prefixWeight)
    (hlower : lower ≤ prefixWeight * ∏ p ∈ P \ K, (1 + 1 / (p : ℚ)))
    (hcheck : prefixWeight * rootBound F b qs bad depth B < lower) : False := by
  have hforest := Erdos1052CertifiedEndpointBinaryForest.product_bound
    forest hP hsquare bad depth hbad
  have hroots := root_product_bound
    (R := Erdos1052EndpointForest.roots (P \ K) forest.parent)
    (F := F) (qs := qs) bad depth hB hqs
    (fun q hq => (hP q (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1).1)
    (fun q hq => forest.root_factors q (Finset.mem_filter.mp hq).1
      (Finset.mem_filter.mp hq).2)
    hcover
    (fun c hc p hp q hq => hunique c hc p (Finset.mem_filter.mp hp).1
      q (Finset.mem_filter.mp hq).1) hbudget
  have hu := hforest.trans hroots
  exact (not_lt_of_ge (hlower.trans (mul_le_mul_of_nonneg_left hu hprefix))) hcheck

end Erdos1052EndpointBinaryRootCutoff

/- BEGIN EndpointPrefixRecursionUnchecked.lean fast namespace -/
/-! Least-prime prefix transitions and an abstract finite endpoint checker.
The numerical cutoff predicate is untrusted until a separate theorem shows
that its acceptance excludes all supports whose remaining primes exceed
its cutoff. Candidate rows are the complete, Fermat-filtered specification.
No inference depends on the choice of window, cutoff, child indices, or fuel.
At fuel zero a state must match a previously proved boundary contradiction;
passing no boundary states gives an ordinary closed finite proof. -/
namespace Erdos1052EndpointBinaryPrefix
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

/-- The actual least prime outside the recorded prefix. -/
def Next (P : Finset ℕ) (X : List ℕ) (q : ℕ) : Prop :=
  q ∈ P ∧ q ∉ X ∧ ∀ p ∈ P, p ∉ X → q ≤ p

theorem exists_next {P : Finset ℕ} {X : List ℕ}
    (h : ∃ p ∈ P, p ∉ X) : ∃ q, Next P X q := by
  classical
  let Q := P \ X.toFinset
  have hQ : Q.Nonempty := by
    obtain ⟨p, hp, hpX⟩ := h
    exact ⟨p, Finset.mem_sdiff.mpr ⟨hp, by simpa using hpX⟩⟩
  let q := Q.min' hQ
  have hq : q ∈ Q := Finset.min'_mem Q hQ
  obtain ⟨hqP, hqX⟩ := Finset.mem_sdiff.mp hq
  refine ⟨q, hqP, by simpa using hqX, ?_⟩
  intro p hp hpX
  exact Finset.min'_le Q p (Finset.mem_sdiff.mpr ⟨hp, by simpa using hpX⟩)

theorem next_ge {P : Finset ℕ} {X Y : List ℕ} {N q : ℕ}
    (h : St P X Y N) (hq : Next P X q) : N ≤ q := by
  by_contra hh
  exact hq.2.1 (h.2.2.2 q hq.1 (by omega))

/-- Recording the actual next prime also certifies every smaller prime. -/
theorem next_incl {P : Finset ℕ} {X Y : List ℕ} {N q : ℕ}
    (h : St P X Y N) (hq : Next P X q) : St P (q :: X) Y (q + 1) := by
  obtain ⟨hXP, hXn, hY, _⟩ := h
  refine ⟨?_, List.nodup_cons.mpr ⟨hq.2.1, hXn⟩, hY, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hq.1
    · exact hXP p hp
  · intro p hp hpq
    by_cases hpX : p ∈ X
    · exact List.mem_cons_of_mem _ hpX
    · have hqp := hq.2.2 p hp hpX
      have he : p = q := by omega
      exact List.mem_cons.mpr (Or.inl he)

/-- Prefix order is preserved independently of the weaker common state. -/
theorem next_known_lt {P : Finset ℕ} {X Y : List ℕ} {N q : ℕ}
    (h : St P X Y N) (hX : ∀ x ∈ X, x < N) (hq : Next P X q) :
    ∀ x ∈ q :: X, x < q + 1 := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · omega
  · have hxN := hX x hx
    have hNq := next_ge h hq
    omega

theorem next_ordinary {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N q : ℕ} (h : St P X Y N) (hq : Next P X q)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3)
    (hd : c ∣ q + 1) : c ∈ opens X := by
  have hcP := C.s1 c hc hc2 hc3 q hq.1 hd
  have htwo := two_mul_le hc hc2 (C.hP q hq.1).1 (C.hP q hq.1).2 hd
  have hcq : c < q := by have := hc.two_le; omega
  have hcX : c ∈ X := by
    by_contra hh
    have := hq.2.2 c hcP hh
    omega
  refine mem_opens hcX fun x hx hcx => ?_
  have he := C.s3 c hc hc2 hc3 q hq.1 x (h.1 x hx) hd hcx
  exact hq.2.1 (by rw [he]; exact hx)

/-- The definition of the remaining ledger records the next forbidden charge. -/
theorem ledger_next_dvd (X : List ℕ) :
    3 ^ 5 ∣ 3 ^ (ledgerLeft X + 1) * succProd X := by
  unfold ledgerLeft
  split_ifs with h1 h2 h3 h4
  · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
  · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
  · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3)
  · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4)
  · exact dvd_mul_right _ _

theorem remaining_budget {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N q : ℕ} (h : St P X Y N)
    (hqP : q ∈ P) (hqX : q ∉ X) : ¬ 3 ^ (ledgerLeft X + 1) ∣ q + 1 := by
  intro hd
  have hprod : (q + 1) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
    simpa only [Finset.prod_singleton] using
      (prod_mul_dvd h.1 h.2.1 (T := {q})
        (by intro p hp; have he := Finset.mem_singleton.mp hp; subst p; exact hqP)
        (by intro p hp; have he := Finset.mem_singleton.mp hp; subst p; exact hqX))
  exact C.led ((ledger_next_dvd X).trans ((Nat.mul_dvd_mul_right hd _).trans hprod))

/-- Canonical branch primes; duplicate row representations are irrelevant. -/
def candidates (X Y : List ℕ) (N B last : ℕ) : List ℕ :=
  (Erdos1052EndpointBinaryCanonicalOptions.primes (opens X) (ledgerLeft X) N B Y).filter
    (fun q => Nat.ble q last)

theorem next_candidate {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N B last q : ℕ} (h : St P X Y N)
    (hq : Next P X q) (hqB : q ≤ B) (hqlast : q ≤ last) :
    q ∈ candidates X Y N B last := by
  have hr := Erdos1052EndpointBinaryCanonicalOptions.prime_mem
    (fun c hc => (C.hP c (h.1 c (List.mem_filter.mp hc).1)).1)
    (C.hP q hq.1).1 (C.hP q hq.1).2
    (fun c hc hc2 hc3 hd => next_ordinary C h hq hc hc2 hc3 hd)
    (fun c hc hc2 hc3 => C.s6 c hc hc2 hc3 q hq.1)
    (remaining_budget C h hq.1 hq.2.1) (next_ge h hq) hqB
    (fun hqY => h.2.2.1 q hqY hq.1)
  apply List.mem_filter.mpr
  refine ⟨hr, ?_⟩
  exact Nat.ble_eq.mpr hqlast

/-- Nodes only provide guidance. Missing child indices reject a node;
extra child indices are ignored and have no mathematical effect. -/
structure Node where
  window : ℕ
  cutoff : ℕ
  children : List ℕ

def allChildren (f : ℕ → ℕ → Bool) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | q :: qs, i :: is => f q i && allChildren f qs is

theorem allChildren_sound {f : ℕ → ℕ → Bool} :
    ∀ qs is, allChildren f qs is = true → ∀ q ∈ qs, ∃ i, f q i = true
  | [], _, _, q, hq => by simp at hq
  | _ :: _, [], h, _, _ => by simp [allChildren] at h
  | p :: ps, i :: is, h, q, hq => by
    have hh : f p i = true ∧ allChildren f ps is = true := by
      simpa only [allChildren, Bool.and_eq_true] using h
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨i, hh.1⟩
    · exact allChildren_sound ps is hh.2 q hq

/-- `cutoffCheck X Y N B last` is required to refute every state in which
all unknown primes exceed `last`. Its proof is supplied by the endpoint
packing inequality; this generic recursion does not trust its implementation. -/
def check (nodes : ℕ → List ℕ → List ℕ → ℕ → Node)
    (cutoffCheck : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool)
    (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, X, Y, N => decide ((X,Y,N) ∈ holes)
  | fuel + 1, i, X, Y, N =>
    let node := nodes i X Y N
    Nat.ble node.cutoff node.window &&
      cutoffCheck X Y N node.window node.cutoff &&
      allChildren (fun q j => check nodes cutoffCheck holes fuel j (q :: X) Y (q + 1))
        (candidates X Y N node.window node.cutoff) node.children

theorem sound {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node)
    (cutoffCheck : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    (cutoff_sound : ∀ X Y N B last, St P X Y N →
      (∀ x ∈ X, x < N) → cutoffCheck X Y N B last = true →
      (∀ p ∈ P, p ∉ X → last < p) → False) :
    ∀ fuel i X Y N, St P X Y N → (∀ x ∈ X, x < N) → check nodes cutoffCheck holes fuel i X Y N = true → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro i X Y N h hX hc
    exact hholes X Y N (by simpa only [check, decide_eq_true_eq] using hc) h
  | succ fuel ih =>
    intro i X Y N h hX hc
    simp only [check, Bool.and_eq_true, Nat.ble_eq] at hc
    obtain ⟨⟨hcutB, hcut⟩, hchildren⟩ := hc
    have hex : ∃ p ∈ P, p ∉ X ∧ p ≤ (nodes i X Y N).cutoff := by
      by_contra hh
      apply cutoff_sound X Y N (nodes i X Y N).window (nodes i X Y N).cutoff h hX hcut
      intro p hp hpX
      by_contra hpgt
      exact hh ⟨p, hp, hpX, by omega⟩
    obtain ⟨p, hp, hpX, hplast⟩ := hex
    obtain ⟨q, hq⟩ := exists_next ⟨p, hp, hpX⟩
    have hqlast := le_trans (hq.2.2 p hp hpX) hplast
    have hqc := next_candidate C h hq (le_trans hqlast hcutB) hqlast
    obtain ⟨j, hj⟩ := allChildren_sound _ _ hchildren q hqc
    exact ih j (q :: X) Y (q + 1) (next_incl h hq) (next_known_lt h hX hq) hj

end Erdos1052EndpointBinaryPrefix

/- BEGIN EndpointContextCutoffUnchecked.lean fast namespace -/
/-! Concrete endpoint cutoff checker for the common sole-three context.
All arithmetic guidance is checked by an exact rational comparison. The
factorization, forest, resource, path-mask and Mersenne obligations are
discharged from Ctx and the prefix state. -/
namespace Erdos1052EndpointBinaryContextCutoff
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
open Erdos1052EndpointForest
open Erdos1052EndpointBinaryRootCutoff

def prefixRatio (X : List ℕ) : ℚ := (succProd X : ℚ) / (X.prod : ℚ)
def lower : ℚ := (243 / 128) / (1 + 1 / (2 : ℚ) ^ 128)

theorem prefixRatio_nonneg (X : List ℕ) : 0 ≤ prefixRatio X := by
  unfold prefixRatio
  positivity

theorem prefix_lower {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N : ℕ} (h : St P X Y N) :
    lower ≤ prefixRatio X * ∏ p ∈ P \ X.toFinset, (1 + 1 / (p : ℚ)) := by
  have hpow : (2 : ℚ) ^ 128 ≤ 2 ^ m :=
    pow_le_pow_right₀ (by norm_num) C.hm
  have hinv := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < 2 ^ 128) hpow
  have hprod0 : (0 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg (fun p _ => by positivity)
  have hseed := mul_le_mul_of_nonneg_right (add_le_add_left hinv 1) hprod0
  have hbal := balance_q C
  have hlow : lower ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
    unfold lower
    apply (div_le_iff₀ (by positivity : (0 : ℚ) < 1 + 1 / 2 ^ 128)).mpr
    nlinarith only [hseed, hbal]
  have hKP : X.toFinset ⊆ P := fun p hp => h.1 p (List.mem_toFinset.mp hp)
  have hX : (∏ p ∈ X.toFinset, (1 + 1 / (p : ℚ))) = prefixRatio X := by
    rw [List.prod_toFinset _ h.2.1]
    exact weight_list X (fun x hx => (C.hP x (h.1 x hx)).1.pos)
  rw [← Finset.prod_sdiff (f := fun p : ℕ => 1 + 1 / (p : ℚ)) hKP, hX] at hlow
  simpa only [mul_comm] using hlow

def qs (X Y : List ℕ) (lo B : ℕ) : List ℕ :=
  Erdos1052EndpointBinaryCanonicalOptions.primes (opens X) (ledgerLeft X) lo B Y

def mask (X Y : List ℕ) (lo : ℕ) : ℕ → List ℕ :=
  Erdos1052EndpointPrefixBadMasks.bad (opens X) Y lo (ledgerLeft X)

def upper (X Y : List ℕ) (lo B depth : ℕ) : ℚ :=
  rootBound (opens X).toFinset (ledgerLeft X) (qs X Y lo B) (mask X Y lo) depth B

theorem context_upper {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {lo B depth : ℕ} (h : St P X Y lo)
    (h3 : 3 ∉ P) (hB : 4 ≤ B) :
    ∏ p ∈ P \ X.toFinset, (1 + 1 / (p : ℚ)) ≤ upper X Y lo B depth := by
  classical
  let K := X.toFinset
  let F := (opens X).toFinset
  have hKP : K ⊆ P := fun p hp => h.1 p (List.mem_toFinset.mp hp)
  have hopen : ∀ c ∈ K, (∀ x ∈ K, ¬ c ∣ x + 1) → c ∈ F := by
    intro c hc hh
    exact List.mem_toFinset.mpr (mem_opens (List.mem_toFinset.mp hc)
      (fun x hx => hh x (List.mem_toFinset.mpr hx)))
  obtain ⟨forest⟩ := priority_forest C.hP hKP C.s1 C.s3 hopen
  let R := roots (P \ K) forest.parent
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
  have hRX : ∀ q ∈ R, q ∉ X := by
    intro q hq hqX
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2
      (List.mem_toFinset.mpr hqX)
  have hknown : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ F := by
    intro q hq
    exact forest.root_factors q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  have hcover : ∀ q ∈ R, q ≤ B → q ∈ qs X Y lo B := by
    intro q hq hqB
    apply Erdos1052EndpointBinaryCanonicalOptions.prime_mem
      (fun c hc => (C.hP c (h.1 c (List.mem_filter.mp hc).1)).1)
      (C.hP q (hRP q hq)).1 (C.hP q (hRP q hq)).2
      (fun c hc hc2 hc3 hd => List.mem_toFinset.mp (hknown q hq c hc hc2 hc3 hd))
      (fun c hc hc2 hc3 => C.s6 c hc hc2 hc3 q (hRP q hq))
      (Erdos1052EndpointBinaryPrefix.remaining_budget C h (hRP q hq) (hRX q hq))
      (by by_contra hh; exact hRX q hq (h.2.2.2 q (hRP q hq) (by omega)))
      hqB (fun hqY => h.2.2.1 q hqY (hRP q hq))
  have hbad : ∀ r ∈ R, ∀ p ∈ P \ K, r < p →
      ∀ v ∈ mask X Y lo r, ¬ v ∣ p + 1 := by
    intro r hr p hp hrp
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hpX : p ∉ X := fun hpx => (Finset.mem_sdiff.mp hp).2 (List.mem_toFinset.mpr hpx)
    apply Erdos1052EndpointPrefixBadMasks.bad_sound h.1 h.2.2.2 h.2.2.1 C.s1 C.s3
      (fun c hc hh => mem_opens hc hh)
    · intro hb q hq hqX
      have hh := Erdos1052EndpointBinaryPrefix.remaining_budget C h hq hqX
      simpa only [hb, zero_add, pow_one] using hh
    · intro q hq hqX hqj p hp hpX hqp
      exact Erdos1052EndpointPrefixLedger.exhausted_endpoint C h hq hqX hp hpX
        (Nat.ne_of_lt hqp) (le_of_eq hqj.symm)
    · exact hRP r hr
    · exact hRX r hr
    · exact hpP
    · exact hpX
    · exact hrp
  have hforest := Erdos1052CertifiedEndpointBinaryForest.product_bound
    forest C.hP C.s6 (mask X Y lo) depth hbad
  have hroot := root_product_bound (R := R) (F := F) (qs := qs X Y lo B)
    (mask X Y lo) depth hB
    (Erdos1052EndpointBinaryCanonicalOptions.primes_nodup (opens X) Y (ledgerLeft X) lo B)
    (fun q hq => (C.hP q (hRP q hq)).1) hknown hcover
    (fun c hc p hp q hq hcp hcq => by
      have hcX : c ∈ X := (List.mem_filter.mp (List.mem_toFinset.mp hc)).1
      have hcP := h.1 c hcX
      exact C.s3 c (C.hP c hcP).1 (C.hP c hcP).2
        (fun he => h3 (he ▸ hcP)) p (hRP p hp) q (hRP q hq) hcp hcq)
    (Erdos1052EndpointPrefixLedger.remaining_charge C h hRP hRX)
  exact hforest.trans hroot

def cutoffCheck (depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  decide (4 ≤ B) && decide (prefixRatio X * upper X Y (max N (last + 1)) B depth < lower)

theorem cutoff_sound {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {depth : ℕ} {X Y : List ℕ} {N B last : ℕ} (h : St P X Y N)
    (h3 : 3 ∉ P) (hc : cutoffCheck depth X Y N B last = true)
    (hall : ∀ p ∈ P, p ∉ X → last < p) : False := by
  simp only [cutoffCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hlo : St P X Y (max N (last + 1)) := by
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    intro p hp hplo
    by_contra hpX
    have hpn : N ≤ p := by
      by_contra hh
      exact hpX (h.2.2.2 p hp (by omega))
    have hlast := hall p hp hpX
    have hle : max N (last + 1) ≤ p := max_le hpn (by omega)
    omega
  have hu := context_upper (depth := depth) C hlo h3 hc.1
  have hl := prefix_lower C h
  have hprod := mul_le_mul_of_nonneg_left hu (prefixRatio_nonneg X)
  exact (not_lt_of_ge (hl.trans hprod)) hc.2

end Erdos1052EndpointBinaryContextCutoff

/- BEGIN EndpointRaisedPrefixRecursionUnchecked.lean fast namespace -/
/-! The prefix checker first raises its threshold using the proved abundance
floor. Guidance may therefore reproduce the numerical search exactly. Its
fuel-zero boundaries still use the recorded, unraised state, so independently
checked subtrees can be joined without recomputing their boundary records. -/
namespace Erdos1052EndpointBinaryRaisedPrefix
open Erdos1052Sole3FiveOddCertificate (Ctx St)
open Erdos1052EndpointBinaryPrefix
open Erdos1052EndpointAbundanceFloor (floor raised_state known_lt)

def check (nodes : ℕ → List ℕ → List ℕ → ℕ → Node)
    (cutoffCheck : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool)
    (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, X, Y, N => decide ((X,Y,N) ∈ holes)
  | fuel + 1, i, X, Y, N =>
    let lo := floor X N
    let node := nodes i X Y lo
    Nat.ble node.cutoff node.window &&
      cutoffCheck X Y lo node.window node.cutoff &&
      allChildren (fun q j => check nodes cutoffCheck holes fuel j (q :: X) Y (q + 1))
        (candidates X Y lo node.window node.cutoff) node.children

theorem sound {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node)
    (cutoffCheck : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    (cutoff_sound : ∀ X Y N B last, St P X Y N →
      (∀ x ∈ X, x < N) → cutoffCheck X Y N B last = true →
      (∀ p ∈ P, p ∉ X → last < p) → False) :
    ∀ fuel i X Y N, St P X Y N → (∀ x ∈ X, x < N) →
      check nodes cutoffCheck holes fuel i X Y N = true → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro i X Y N h hX hc
    exact hholes X Y N (by simpa only [check, decide_eq_true_eq] using hc) h
  | succ fuel ih =>
    intro i X Y N h hX hc
    let lo := floor X N
    have hl : St P X Y lo := raised_state C h
    have hXl : ∀ x ∈ X, x < lo := known_lt hX
    simp only [check, Bool.and_eq_true, Nat.ble_eq] at hc
    obtain ⟨⟨hcutB, hcut⟩, hchildren⟩ := hc
    have hex : ∃ p ∈ P, p ∉ X ∧ p ≤ (nodes i X Y lo).cutoff := by
      by_contra hh
      apply cutoff_sound X Y lo (nodes i X Y lo).window (nodes i X Y lo).cutoff hl hXl hcut
      intro p hp hpX
      by_contra hpgt
      exact hh ⟨p, hp, hpX, by omega⟩
    obtain ⟨p, hp, hpX, hplast⟩ := hex
    obtain ⟨q, hq⟩ := exists_next ⟨p, hp, hpX⟩
    have hqlast := le_trans (hq.2.2 p hp hpX) hplast
    have hqc := next_candidate C hl hq (le_trans hqlast hcutB) hqlast
    obtain ⟨j, hj⟩ := allChildren_sound _ _ hchildren q hqc
    exact ih j (q :: X) Y (q + 1) (next_incl h hq) (next_known_lt h hX hq) hj

end Erdos1052EndpointBinaryRaisedPrefix

/- BEGIN EndpointCompleteCheckerUnchecked.lean fast namespace -/
/-! The concrete endpoint arithmetic and the least-prime recursion are now
joined. Only finite evaluation of `check` remains for a chosen node generator,
with optional previously proved boundary states. -/
namespace Erdos1052EndpointBinaryCompleteChecker
open Erdos1052Sole3FiveOddCertificate (Ctx St)
open Erdos1052EndpointBinaryPrefix (Node)

def check (nodes : ℕ → List ℕ → List ℕ → ℕ → Node) (depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (fuel index : ℕ) (X Y : List ℕ) (N : ℕ) : Bool :=
  Erdos1052EndpointBinaryRaisedPrefix.check nodes
    (Erdos1052EndpointBinaryContextCutoff.cutoffCheck depth) holes fuel index X Y N

theorem sound {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (h3 : 3 ∉ P)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node) (depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    {fuel index : ℕ} {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hX : ∀ x ∈ X, x < N)
    (hc : check nodes depth holes fuel index X Y N = true) : False := by
  apply Erdos1052EndpointBinaryRaisedPrefix.sound C nodes
    (Erdos1052EndpointBinaryContextCutoff.cutoffCheck depth) holes hholes
    (fun X Y N B last hs _ hc hall =>
      Erdos1052EndpointBinaryContextCutoff.cutoff_sound C hs h3 hc hall)
    fuel index X Y N h hX hc

theorem root_contradiction {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (h3 : 3 ∉ P) (Y : List ℕ) (hY : ∀ y ∈ Y, y ∉ P)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node) (depth fuel index : ℕ)
    (hc : check nodes depth [] fuel index [] Y 5 = true) : False := by
  have h : St P [] Y 5 := by
    refine ⟨by simp, by simp, hY, ?_⟩
    intro p hp hp5
    have hpp := (C.hP p hp).1
    have hp2 := (C.hP p hp).2
    have hp3 : p ≠ 3 := fun he => h3 (he ▸ hp)
    interval_cases p <;> first | exact (hp2 rfl).elim | exact (hp3 rfl).elim | norm_num at hpp
  exact sound C h3 nodes depth [] (by simp) h (by simp) hc

end Erdos1052EndpointBinaryCompleteChecker

/- BEGIN EndpointComputedGuideUnchecked.lean fast namespace -/
/- Deterministic, untrusted guidance for the certified endpoint checker.
The checker independently verifies the chosen cutoff and every branch.
No correctness claim is made about these bounded search heuristics. -/
namespace Erdos1052EndpointBinaryComputedGuide
open Erdos1052EndpointBinaryContextCutoff (cutoffCheck qs)
open Erdos1052EndpointBinaryPrefix (Node candidates)

def window (depth : ℕ) (X Y : List ℕ) (N : ℕ) : ℕ → ℕ → ℕ
  | 0, B => B
  | fuel + 1, B =>
      if cutoffCheck depth X Y N B B then B
      else window depth X Y N fuel (2 * B)

def cutoff (depth : ℕ) (X Y : List ℕ) (N B : ℕ) : List ℕ → ℕ
  | [] => B
  | p :: ps =>
      if cutoffCheck depth X Y N B p then p
      else cutoff depth X Y N B ps

def node (depth : ℕ) (_index : ℕ) (X Y : List ℕ) (N : ℕ) : Node :=
  let B := window depth X Y N 6 N
  let points := (qs X Y N B).mergeSort (fun a b => Nat.ble a b)
  let last := cutoff depth X Y N B ((N - 1) :: points)
  ⟨B, last, List.replicate (candidates X Y N B last).length 0⟩

end Erdos1052EndpointBinaryComputedGuide
/- END EndpointBinaryProviderStackUnchecked.lean -/

/- BEGIN EndpointBinaryProfiles.leanpart -/
namespace Erdos1052EndpointBinaryProfiles
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option profiler true in
theorem byte_large : Erdos1052EndpointFermatAdmit.primePass 2147483647 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option profiler true in
theorem fast_byte_large : Erdos1052EndpointFermatFast.primePass 2147483647 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option profiler true in
theorem binary_large : Erdos1052EndpointFermatBinary.primePass 2147483647 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option profiler true in
theorem binary_weight : Erdos1052CertifiedEndpointBinaryPath.potential
    [3,5,7,11,13] 3 2147483647 = (2013265920 : ℚ) / 2013265919 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option profiler true in
theorem seven_closed :
    Erdos1052EndpointBinaryCompleteChecker.check
      (Erdos1052EndpointBinaryComputedGuide.node 3) 3 [] 2 0
      [7] [3,23,137,547] 8 = true := by decide +kernel
#print axioms Erdos1052EndpointBinaryProfiles.byte_large
#print axioms Erdos1052EndpointBinaryProfiles.fast_byte_large
#print axioms Erdos1052EndpointBinaryProfiles.binary_large
#print axioms Erdos1052EndpointBinaryProfiles.binary_weight
#print axioms Erdos1052EndpointBinaryProfiles.seven_closed
end Erdos1052EndpointBinaryProfiles
/- END EndpointBinaryProfiles.leanpart -/

/- BEGIN EndpointWeightCacheUnchecked.lean -/
/- Exact, proof-carrying cache for repeatedly used depth-three potentials.
Every entry has its own kernel proof; a missed key uses the original function.
The search tree needs no ordering invariant for correctness. -/
namespace Erdos1052EndpointWeightCache
open Erdos1052CertifiedEndpointPath (potential)

structure Entry where
  q : ℕ
  bad : List ℕ
  numerator : ℕ
  denominator : ℕ
  correct : potential bad 3 q = (numerator : ℚ) / denominator

def lookupList : List Entry → List ℕ → ℕ → ℚ
  | [], bad, q => potential bad 3 q
  | e :: es, bad, q =>
      if q = e.q ∧ bad = e.bad then (e.numerator : ℚ) / e.denominator
      else lookupList es bad q

theorem lookupList_eq (es : List Entry) (bad : List ℕ) (q : ℕ) :
    lookupList es bad q = potential bad 3 q := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [lookupList]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        exact e.correct.symm
      · exact ih

inductive Tree where
  | leaf : List Entry → Tree
  | branch : ℕ → Tree → Tree → Tree

def lookup : Tree → List ℕ → ℕ → ℚ
  | .leaf es, bad, q => lookupList es bad q
  | .branch pivot left right, bad, q =>
      if q < pivot then lookup left bad q else lookup right bad q

theorem lookup_eq (tree : Tree) (bad : List ℕ) (q : ℕ) :
    lookup tree bad q = potential bad 3 q := by
  induction tree with
  | leaf es => exact lookupList_eq es bad q
  | branch pivot left right hl hr => simp only [lookup, hl, hr, ite_self]

def cached (tree : Tree) (bad : List ℕ) (depth q : ℕ) : ℚ :=
  if depth = 3 then lookup tree bad q else potential bad depth q

theorem cached_eq (tree : Tree) (bad : List ℕ) (depth q : ℕ) :
    cached tree bad depth q = potential bad depth q := by
  unfold cached
  split_ifs with h
  · subst depth
    exact lookup_eq tree bad q
  · rfl

end Erdos1052EndpointWeightCache
/- END EndpointWeightCacheUnchecked.lean -/

/- BEGIN EndpointPureWeightCacheUnchecked.lean -/
namespace Erdos1052EndpointPureWeightCache
open Erdos1052EndpointWeightCache

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_0 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11,13] 3 2147483647 = (2013265920 : ℚ) / 2013265919 := by decide +kernel
def entry_0 : Entry := ⟨2147483647, [3,5,7,11,13], 2013265920, 2013265919, weight_0⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_1 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11,13] 3 524287 = (7864320 : ℚ) / 7864297 := by decide +kernel
def entry_1 : Entry := ⟨524287, [3,5,7,11,13], 7864320, 7864297, weight_1⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_2 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11,13] 3 131071 = (122880 : ℚ) / 122879 := by decide +kernel
def entry_2 : Entry := ⟨131071, [3,5,7,11,13], 122880, 122879, weight_2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_3 : Erdos1052CertifiedEndpointPath.potential [5,7,11,13] 3 2147483647 = (2013265920 : ℚ) / 2013265919 := by decide +kernel
def entry_3 : Entry := ⟨2147483647, [5,7,11,13], 2013265920, 2013265919, weight_3⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_4 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11] 3 2147483647 = (2013265920 : ℚ) / 2013265919 := by decide +kernel
def entry_4 : Entry := ⟨2147483647, [3,5,7,11], 2013265920, 2013265919, weight_4⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_5 : Erdos1052CertifiedEndpointPath.potential [5,7,11,13] 3 524287 = (47185920 : ℚ) / 47185777 := by decide +kernel
def entry_5 : Entry := ⟨524287, [5,7,11,13], 47185920, 47185777, weight_5⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_6 : Erdos1052CertifiedEndpointPath.potential [3,5,7,13] 3 2147483647 = (2013265920 : ℚ) / 2013265919 := by decide +kernel
def entry_6 : Entry := ⟨2147483647, [3,5,7,13], 2013265920, 2013265919, weight_6⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_7 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11] 3 524287 = (7864320 : ℚ) / 7864297 := by decide +kernel
def entry_7 : Entry := ⟨524287, [3,5,7,11], 7864320, 7864297, weight_7⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_8 : Erdos1052CertifiedEndpointPath.potential [3,5,7,13] 3 524287 = (7864320 : ℚ) / 7864297 := by decide +kernel
def entry_8 : Entry := ⟨524287, [3,5,7,13], 7864320, 7864297, weight_8⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_9 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11,13] 3 8191 = (122880 : ℚ) / 122857 := by decide +kernel
def entry_9 : Entry := ⟨8191, [3,5,7,11,13], 122880, 122857, weight_9⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_10 : Erdos1052CertifiedEndpointPath.potential [5,7,11,13] 3 131071 = (122880 : ℚ) / 122879 := by decide +kernel
def entry_10 : Entry := ⟨131071, [5,7,11,13], 122880, 122879, weight_10⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_11 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11] 3 131071 = (122880 : ℚ) / 122879 := by decide +kernel
def entry_11 : Entry := ⟨131071, [3,5,7,11], 122880, 122879, weight_11⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_12 : Erdos1052CertifiedEndpointPath.potential [3,5,7,13] 3 131071 = (122880 : ℚ) / 122879 := by decide +kernel
def entry_12 : Entry := ⟨131071, [3,5,7,13], 122880, 122879, weight_12⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_13 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11] 3 8191 = (122880 : ℚ) / 122857 := by decide +kernel
def entry_13 : Entry := ⟨8191, [3,5,7,11], 122880, 122857, weight_13⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_14 : Erdos1052CertifiedEndpointPath.potential [5,7,11,13] 3 8191 = (122880 : ℚ) / 122857 := by decide +kernel
def entry_14 : Entry := ⟨8191, [5,7,11,13], 122880, 122857, weight_14⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_15 : Erdos1052CertifiedEndpointPath.potential [3,5,7,13] 3 8191 = (122880 : ℚ) / 122857 := by decide +kernel
def entry_15 : Entry := ⟨8191, [3,5,7,13], 122880, 122857, weight_15⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_16 : Erdos1052CertifiedEndpointPath.potential [3,5,7] 3 524287 = (7864320 : ℚ) / 7864297 := by decide +kernel
def entry_16 : Entry := ⟨524287, [3,5,7], 7864320, 7864297, weight_16⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_17 : Erdos1052CertifiedEndpointPath.potential [5,7,13] 3 524287 = (47185920 : ℚ) / 47185777 := by decide +kernel
def entry_17 : Entry := ⟨524287, [5,7,13], 47185920, 47185777, weight_17⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_18 : Erdos1052CertifiedEndpointPath.potential [3,5,7] 3 131071 = (122880 : ℚ) / 122879 := by decide +kernel
def entry_18 : Entry := ⟨131071, [3,5,7], 122880, 122879, weight_18⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_19 : Erdos1052CertifiedEndpointPath.potential [5,7,11] 3 8191 = (122880 : ℚ) / 122857 := by decide +kernel
def entry_19 : Entry := ⟨8191, [5,7,11], 122880, 122857, weight_19⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_20 : Erdos1052CertifiedEndpointPath.potential [3,7,11,13] 3 2147483647 = (2013265920 : ℚ) / 2013265919 := by decide +kernel
def entry_20 : Entry := ⟨2147483647, [3,7,11,13], 2013265920, 2013265919, weight_20⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_21 : Erdos1052CertifiedEndpointPath.potential [5,7,13] 3 131071 = (122880 : ℚ) / 122879 := by decide +kernel
def entry_21 : Entry := ⟨131071, [5,7,13], 122880, 122879, weight_21⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_22 : Erdos1052CertifiedEndpointPath.potential [3,5,7] 3 8191 = (122880 : ℚ) / 122857 := by decide +kernel
def entry_22 : Entry := ⟨8191, [3,5,7], 122880, 122857, weight_22⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_23 : Erdos1052CertifiedEndpointPath.potential [5,7,13] 3 8191 = (122880 : ℚ) / 122857 := by decide +kernel
def entry_23 : Entry := ⟨8191, [5,7,13], 122880, 122857, weight_23⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_24 : Erdos1052CertifiedEndpointPath.potential [3,5,7] 3 2147483647 = (2013265920 : ℚ) / 2013265919 := by decide +kernel
def entry_24 : Entry := ⟨2147483647, [3,5,7], 2013265920, 2013265919, weight_24⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_25 : Erdos1052CertifiedEndpointPath.potential [5,7,11] 3 524287 = (47185920 : ℚ) / 47185777 := by decide +kernel
def entry_25 : Entry := ⟨524287, [5,7,11], 47185920, 47185777, weight_25⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_26 : Erdos1052CertifiedEndpointPath.potential [5,7,11] 3 131071 = (122880 : ℚ) / 122879 := by decide +kernel
def entry_26 : Entry := ⟨131071, [5,7,11], 122880, 122879, weight_26⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_27 : Erdos1052CertifiedEndpointPath.potential [5,7,13] 3 2147483647 = (2013265920 : ℚ) / 2013265919 := by decide +kernel
def entry_27 : Entry := ⟨2147483647, [5,7,13], 2013265920, 2013265919, weight_27⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_28 : Erdos1052CertifiedEndpointPath.potential [3,7,11,13] 3 524287 = (7864320 : ℚ) / 7864297 := by decide +kernel
def entry_28 : Entry := ⟨524287, [3,7,11,13], 7864320, 7864297, weight_28⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_29 : Erdos1052CertifiedEndpointPath.potential [5,7,11] 3 127 = (9216 : ℚ) / 9131 := by decide +kernel
def entry_29 : Entry := ⟨127, [5,7,11], 9216, 9131, weight_29⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_30 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11] 3 127 = (120 : ℚ) / 119 := by decide +kernel
def entry_30 : Entry := ⟨127, [3,5,7,11], 120, 119, weight_30⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_31 : Erdos1052CertifiedEndpointPath.potential [5,7] 3 127 = (9216 : ℚ) / 9131 := by decide +kernel
def entry_31 : Entry := ⟨127, [5,7], 9216, 9131, weight_31⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_32 : Erdos1052CertifiedEndpointPath.potential [3,5,7] 3 127 = (120 : ℚ) / 119 := by decide +kernel
def entry_32 : Entry := ⟨127, [3,5,7], 120, 119, weight_32⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_33 : Erdos1052CertifiedEndpointPath.potential [3,7,11,13] 3 131071 = (122880 : ℚ) / 122879 := by decide +kernel
def entry_33 : Entry := ⟨131071, [3,7,11,13], 122880, 122879, weight_33⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_34 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11,13] 3 2305843009213693951 = (2161727821137838080 : ℚ) / 2161727821137838079 := by decide +kernel
def entry_34 : Entry := ⟨2305843009213693951, [3,5,7,11,13], 2161727821137838080, 2161727821137838079, weight_34⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_35 : Erdos1052CertifiedEndpointPath.potential [3,5,13] 3 127 = (188160 : ℚ) / 186577 := by decide +kernel
def entry_35 : Entry := ⟨127, [3,5,13], 188160, 186577, weight_35⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_36 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11,13] 3 127 = (120 : ℚ) / 119 := by decide +kernel
def entry_36 : Entry := ⟨127, [3,5,7,11,13], 120, 119, weight_36⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_37 : Erdos1052CertifiedEndpointPath.potential [3,5,11,13] 3 127 = (188160 : ℚ) / 186577 := by decide +kernel
def entry_37 : Entry := ⟨127, [3,5,11,13], 188160, 186577, weight_37⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_38 : Erdos1052CertifiedEndpointPath.potential [3,7,11] 3 127 = (832 : ℚ) / 825 := by decide +kernel
def entry_38 : Entry := ⟨127, [3,7,11], 832, 825, weight_38⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_39 : Erdos1052CertifiedEndpointPath.potential [3,7,11,13] 3 8191 = (122880 : ℚ) / 122857 := by decide +kernel
def entry_39 : Entry := ⟨8191, [3,7,11,13], 122880, 122857, weight_39⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_40 : Erdos1052CertifiedEndpointPath.potential [5,7] 3 131071 = (122880 : ℚ) / 122879 := by decide +kernel
def entry_40 : Entry := ⟨131071, [5,7], 122880, 122879, weight_40⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_41 : Erdos1052CertifiedEndpointPath.potential [3,7] 3 127 = (832 : ℚ) / 825 := by decide +kernel
def entry_41 : Entry := ⟨127, [3,7], 832, 825, weight_41⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_42 : Erdos1052CertifiedEndpointPath.potential [5,7,11] 3 2147483647 = (2013265920 : ℚ) / 2013265919 := by decide +kernel
def entry_42 : Entry := ⟨2147483647, [5,7,11], 2013265920, 2013265919, weight_42⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_43 : Erdos1052CertifiedEndpointPath.potential [5,7,11,13] 3 127 = (9216 : ℚ) / 9131 := by decide +kernel
def entry_43 : Entry := ⟨127, [5,7,11,13], 9216, 9131, weight_43⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_44 : Erdos1052CertifiedEndpointPath.potential [3,5,7,13] 3 127 = (120 : ℚ) / 119 := by decide +kernel
def entry_44 : Entry := ⟨127, [3,5,7,13], 120, 119, weight_44⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_45 : Erdos1052CertifiedEndpointPath.potential [5,7] 3 8191 = (122880 : ℚ) / 122857 := by decide +kernel
def entry_45 : Entry := ⟨8191, [5,7], 122880, 122857, weight_45⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_46 : Erdos1052CertifiedEndpointPath.potential [5,7,13] 3 127 = (9216 : ℚ) / 9131 := by decide +kernel
def entry_46 : Entry := ⟨127, [5,7,13], 9216, 9131, weight_46⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_47 : Erdos1052CertifiedEndpointPath.potential [7,11] 3 127 = (9216 : ℚ) / 9131 := by decide +kernel
def entry_47 : Entry := ⟨127, [7,11], 9216, 9131, weight_47⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_48 : Erdos1052CertifiedEndpointPath.potential [3,5,11,13] 3 8191 = (122880 : ℚ) / 122857 := by decide +kernel
def entry_48 : Entry := ⟨8191, [3,5,11,13], 122880, 122857, weight_48⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_49 : Erdos1052CertifiedEndpointPath.potential [7,11] 3 31 = (3072 : ℚ) / 2921 := by decide +kernel
def entry_49 : Entry := ⟨31, [7,11], 3072, 2921, weight_49⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_50 : Erdos1052CertifiedEndpointPath.potential [13] 3 31 = (3072 : ℚ) / 2921 := by decide +kernel
def entry_50 : Entry := ⟨31, [13], 3072, 2921, weight_50⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_51 : Erdos1052CertifiedEndpointPath.potential [7] 3 31 = (3072 : ℚ) / 2921 := by decide +kernel
def entry_51 : Entry := ⟨31, [7], 3072, 2921, weight_51⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_52 : Erdos1052CertifiedEndpointPath.potential [3,7,11,13] 3 127 = (38400 : ℚ) / 38077 := by decide +kernel
def entry_52 : Entry := ⟨127, [3,7,11,13], 38400, 38077, weight_52⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_53 : Erdos1052CertifiedEndpointPath.potential [] 3 7 = (96 : ℚ) / 77 := by decide +kernel
def entry_53 : Entry := ⟨7, [], 96, 77, weight_53⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_54 : Erdos1052CertifiedEndpointPath.potential [] 3 31 = (3072 : ℚ) / 2921 := by decide +kernel
def entry_54 : Entry := ⟨31, [], 3072, 2921, weight_54⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_55 : Erdos1052CertifiedEndpointPath.potential [3,7] 3 31 = (5120 : ℚ) / 4869 := by decide +kernel
def entry_55 : Entry := ⟨31, [3,7], 5120, 4869, weight_55⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_56 : Erdos1052CertifiedEndpointPath.potential [5,7] 3 31 = (3072 : ℚ) / 2921 := by decide +kernel
def entry_56 : Entry := ⟨31, [5,7], 3072, 2921, weight_56⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_57 : Erdos1052CertifiedEndpointPath.potential [7] 3 127 = (9216 : ℚ) / 9131 := by decide +kernel
def entry_57 : Entry := ⟨127, [7], 9216, 9131, weight_57⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_58 : Erdos1052CertifiedEndpointPath.potential [3,13] 3 31 = (5120 : ℚ) / 4869 := by decide +kernel
def entry_58 : Entry := ⟨31, [3,13], 5120, 4869, weight_58⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_59 : Erdos1052CertifiedEndpointPath.potential [5,13] 3 31 = (3072 : ℚ) / 2921 := by decide +kernel
def entry_59 : Entry := ⟨31, [5,13], 3072, 2921, weight_59⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_60 : Erdos1052CertifiedEndpointPath.potential [5,7,11] 3 31 = (3072 : ℚ) / 2921 := by decide +kernel
def entry_60 : Entry := ⟨31, [5,7,11], 3072, 2921, weight_60⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_61 : Erdos1052CertifiedEndpointPath.potential [5] 3 7 = (96 : ℚ) / 77 := by decide +kernel
def entry_61 : Entry := ⟨7, [5], 96, 77, weight_61⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_62 : Erdos1052CertifiedEndpointPath.potential [11] 3 31 = (3072 : ℚ) / 2921 := by decide +kernel
def entry_62 : Entry := ⟨31, [11], 3072, 2921, weight_62⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_63 : Erdos1052CertifiedEndpointPath.potential [11,13] 3 31 = (3072 : ℚ) / 2921 := by decide +kernel
def entry_63 : Entry := ⟨31, [11,13], 3072, 2921, weight_63⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_64 : Erdos1052CertifiedEndpointPath.potential [3,5,7] 3 31 = (960 : ℚ) / 913 := by decide +kernel
def entry_64 : Entry := ⟨31, [3,5,7], 960, 913, weight_64⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_65 : Erdos1052CertifiedEndpointPath.potential [3,7,13] 3 127 = (38400 : ℚ) / 38077 := by decide +kernel
def entry_65 : Entry := ⟨127, [3,7,13], 38400, 38077, weight_65⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_66 : Erdos1052CertifiedEndpointPath.potential [5,7] 3 524287 = (47185920 : ℚ) / 47185777 := by decide +kernel
def entry_66 : Entry := ⟨524287, [5,7], 47185920, 47185777, weight_66⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_67 : Erdos1052CertifiedEndpointPath.potential [3,5,13] 3 31 = (960 : ℚ) / 913 := by decide +kernel
def entry_67 : Entry := ⟨31, [3,5,13], 960, 913, weight_67⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_68 : Erdos1052CertifiedEndpointPath.potential [5,13] 3 127 = (9216 : ℚ) / 9131 := by decide +kernel
def entry_68 : Entry := ⟨127, [5,13], 9216, 9131, weight_68⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_69 : Erdos1052CertifiedEndpointPath.potential [5] 3 31 = (3072 : ℚ) / 2921 := by decide +kernel
def entry_69 : Entry := ⟨31, [5], 3072, 2921, weight_69⟩

def table : Tree := .branch 131071 (.branch 127 (.branch 31 (.leaf [entry_53,entry_61]) (.leaf [entry_49,entry_50,entry_51,entry_54,entry_55,entry_56,entry_58,entry_59,entry_60,entry_62,entry_63,entry_64,entry_67,entry_69])) (.branch 8191 (.leaf [entry_29,entry_30,entry_31,entry_32,entry_35,entry_36,entry_37,entry_38,entry_41,entry_43,entry_44,entry_46,entry_47,entry_52,entry_57,entry_65,entry_68]) (.leaf [entry_9,entry_13,entry_14,entry_15,entry_19,entry_22,entry_23,entry_39,entry_45,entry_48]))) (.branch 2147483647 (.branch 524287 (.leaf [entry_2,entry_10,entry_11,entry_12,entry_18,entry_21,entry_26,entry_33,entry_40]) (.leaf [entry_1,entry_5,entry_7,entry_8,entry_16,entry_17,entry_25,entry_28,entry_66])) (.branch 2305843009213693951 (.leaf [entry_0,entry_3,entry_4,entry_6,entry_20,entry_24,entry_27,entry_42]) (.leaf [entry_34])))

theorem cached_eq (bad : List ℕ) (depth q : ℕ) :
  cached table bad depth q = Erdos1052CertifiedEndpointPath.potential bad depth q :=
  Erdos1052EndpointWeightCache.cached_eq table bad depth q

end Erdos1052EndpointPureWeightCache
/- END EndpointPureWeightCacheUnchecked.lean -/

/- BEGIN EndpointFastWeightCacheUnchecked.lean -/
/- Proof-carrying cache with the exact-equivalent fast provider on misses. -/
namespace Erdos1052EndpointFastWeightCache
open Erdos1052EndpointWeightCache (Entry Tree)

def findList : List Entry → List ℕ → ℕ → Option Entry
  | [], _, _ => none
  | e :: es, bad, q =>
      if q = e.q ∧ bad = e.bad then some e else findList es bad q

theorem findList_sound (es : List Entry) (bad : List ℕ) (q : ℕ) :
    ∀ e, findList es bad q = some e → q = e.q ∧ bad = e.bad := by
  induction es with
  | nil => intro e h; simp [findList] at h
  | cons a es ih =>
      intro e h
      simp only [findList] at h
      split_ifs at h with hk
      · cases h
        exact hk
      · exact ih e h

def findEntry : Tree → List ℕ → ℕ → Option Entry
  | .leaf es, bad, q => findList es bad q
  | .branch pivot left right, bad, q =>
      if q < pivot then findEntry left bad q else findEntry right bad q

theorem findEntry_sound (tree : Tree) (bad : List ℕ) (q : ℕ) :
    ∀ e, findEntry tree bad q = some e → q = e.q ∧ bad = e.bad := by
  induction tree with
  | leaf es => exact findList_sound es bad q
  | branch pivot left right hl hr =>
      intro e h
      simp only [findEntry] at h
      split_ifs at h
      · exact hl e h
      · exact hr e h

def cached (tree : Tree) (bad : List ℕ) (depth q : ℕ) : ℚ :=
  if depth = 3 then
    match findEntry tree bad q with
    | none => Erdos1052CertifiedEndpointFastPath.potential bad depth q
    | some e => (e.numerator : ℚ) / e.denominator
  else Erdos1052CertifiedEndpointFastPath.potential bad depth q

theorem cached_eq (tree : Tree) (bad : List ℕ) (depth q : ℕ) :
    cached tree bad depth q = Erdos1052CertifiedEndpointPath.potential bad depth q := by
  unfold cached
  split_ifs with hd
  · subst depth
    cases he : findEntry tree bad q with
    | none => exact Erdos1052CertifiedEndpointFastPath.potential_eq bad 3 q
    | some e =>
        obtain ⟨hq, hb⟩ := findEntry_sound tree bad q e he
        rw [hq, hb]
        exact e.correct.symm
  · exact Erdos1052CertifiedEndpointFastPath.potential_eq bad depth q

end Erdos1052EndpointFastWeightCache
/- END EndpointFastWeightCacheUnchecked.lean -/

/- BEGIN CertifiedEndpointCachedPathUnchecked.lean -/
/-! Instantiated endpoint potential: the executable Fermat filter has its
prime-preservation proof supplied, so no external filter assumption remains.
Append after IteratedConsumerPotential, FiniteConsumerChildren and
EndpointFermatAdmit. -/
namespace Erdos1052CertifiedEndpointCachedPath
open scoped BigOperators

def potential (bad : List ℕ) (depth p : ℕ) : ℚ :=
  Erdos1052EndpointFastWeightCache.cached
    Erdos1052EndpointPureWeightCache.table bad depth p

theorem potential_eq (bad : List ℕ) (depth p : ℕ) :
    potential bad depth p = Erdos1052CertifiedEndpointPath.potential bad depth p :=
  Erdos1052EndpointFastWeightCache.cached_eq
    Erdos1052EndpointPureWeightCache.table bad depth p

theorem one_add_le (bad : List ℕ) (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ potential bad depth p :=
  by simpa only [potential_eq] using Erdos1052CertifiedEndpointPath.one_add_le bad depth hp

theorem le_B (bad : List ℕ) (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    potential bad depth p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
  by simpa only [potential_eq] using Erdos1052CertifiedEndpointPath.le_B bad depth hp

theorem step (bad : List ℕ) (depth : ℕ) {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hbad : ∀ v ∈ bad, ¬ v ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * potential bad depth p ≤ potential bad depth c :=
  by simpa only [potential_eq] using
    Erdos1052CertifiedEndpointPath.step bad depth hc hc2 hp hp2 hd hsq hbad

theorem path_bound (bad : List ℕ) (depth : ℕ) (g : ℕ → ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hdiv : ∀ p ∈ P, g p ∈ P → g p ∣ p + 1)
    (hsq : ∀ p ∈ P, g p ∈ P → ¬ g p * g p ∣ p + 1)
    (hbad : ∀ p ∈ P, g p ∈ P → ∀ v ∈ bad, ¬ v ∣ p + 1)
    (hinj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') :
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      ∏ q ∈ P.filter (fun q => g q ∉ P), potential bad depth q :=
  by simpa only [potential_eq] using
    Erdos1052CertifiedEndpointPath.path_bound bad depth g P hP hdiv hsq hbad hinj

end Erdos1052CertifiedEndpointCachedPath
/- END CertifiedEndpointCachedPathUnchecked.lean -/

/- BEGIN EndpointCachedProviderStackUnchecked.lean -/
/- Exact namespace/provider substitution only; no old module is changed.
Append after FastConsumer, FastPath and FastBoundedOptions plus original stack. -/

/- BEGIN CertifiedEndpointForestUnchecked.lean fast namespace -/
/-! Global-mask composition of priority endpoint forests and certified path
potentials. This is suitable for the global sole-three ledger. A merely
local nonseed reserve needs an additional finite-depth path argument. -/
namespace Erdos1052CertifiedEndpointCachedForest
open scoped BigOperators
open Erdos1052EndpointForest
open Erdos1052CertifiedEndpointCachedPath (potential)

theorem product_bound {P K F : Finset ℕ} (forest : PriorityForest P K F)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hsquare : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ P, ¬ c * c ∣ p + 1)
    (bad : ℕ → List ℕ) (depth : ℕ)
    (hbad : ∀ r ∈ roots (P \ K) forest.parent,
      ∀ p ∈ P \ K, r < p → ∀ v ∈ bad r, ¬ v ∣ p + 1) :
    ∏ p ∈ P \ K, (1 + 1 / (p : ℚ)) ≤
      ∏ r ∈ roots (P \ K) forest.parent, potential (bad r) depth r := by
  apply Erdos1052EndpointForest.product_bound
    (fun r p => potential (bad r) depth p)
    (fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1.pos)
    forest.descending forest.injective
  · intro r hr p hp hroot
    exact Erdos1052CertifiedEndpointCachedPath.one_add_le (bad r) depth
      (hP p (Finset.mem_sdiff.mp hp).1).1.two_le
  · intro r hr p hp hroot hpar
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hcP := (Finset.mem_sdiff.mp hpar).1
    have hc3 := forest.ordinary_parent p hp hpar
    have hlt : r < p := component_root_lt forest.descending
      (Finset.mem_filter.mpr ⟨hp, hroot⟩) hpar
    exact Erdos1052CertifiedEndpointCachedPath.step (bad r) depth
      (hP _ hcP).1 (hP _ hcP).2 (hP p hpP).1 (hP p hpP).2
      (forest.divides p hp)
      (hsquare _ (hP _ hcP).1 (hP _ hcP).2 hc3 p hpP)
      (hbad r hr p hp hlt)

end Erdos1052CertifiedEndpointCachedForest

/- BEGIN EndpointMersenneTailUnchecked.lean fast namespace -/
/-! Reuse the kernel-checked finite Mersenne classification through exponent89
for root-specific endpoint potentials. This avoids a new dynamic tail proof.
The bound is valid at every N; on all observed e7 windows it is sharper than
the sixteen-exponent tail used in Dolcruz's numerical replay. -/
namespace Erdos1052EndpointCachedMersenneTail
open scoped BigOperators
open Erdos1052SupportedMersenneProduct (survivors weight cutoff)
open Erdos1052CertifiedEndpointCachedPath (potential)

def tail (N : ℕ) : ℚ :=
  (∏ q ∈ survivors [] [] N, weight q) *
    (((cutoff : ℚ) + 1) / ((cutoff : ℚ) - 3))

theorem product_bound (bad : ℕ → List ℕ) (depth : ℕ) (R : Finset ℕ)
    (N : ℕ) (hN : 5 ≤ N)
    (hprime : ∀ q ∈ R, q.Prime)
    (hpow : ∀ q ∈ R, ∃ k, q + 1 = 2 ^ k)
    (hRN : ∀ q ∈ R, N ≤ q) :
    ∏ q ∈ R, potential (bad q) depth q ≤ tail N := by
  apply Erdos1052SupportedMersenneProduct.supported_product_bound
    (fun q => potential (bad q) depth q) R [] [] N hN hprime hpow hRN
    (fun q _ => by simp) (fun q _ => by simp)
  intro q hq
  refine ⟨?_, Erdos1052CertifiedEndpointCachedPath.le_B (bad q) depth (hprime q hq).two_le⟩
  exact (show (0 : ℚ) ≤ 1 + 1 / (q : ℚ) by positivity).trans
    (Erdos1052CertifiedEndpointCachedPath.one_add_le (bad q) depth (hprime q hq).two_le)

end Erdos1052EndpointCachedMersenneTail

/- BEGIN EndpointCanonicalOptionsUnchecked.lean fast namespace -/
/-! Canonicalize endpoint options by their prime coordinate.  Different
factorization rows for the same integer cannot create duplicate resources:
the endpoint data is recomputed from q, not chosen from a representing row.
Append after BoundedOptions and Packing. -/
namespace Erdos1052EndpointCachedCanonicalOptions
open EndpointPacking

def primes (F : List ℕ) (b lo B : ℕ) (banned : List ℕ) : List ℕ :=
  ((Erdos1052EndpointFastBoundedOptions.options F b lo B banned).map Prod.fst).dedup

theorem primes_nodup (F banned : List ℕ) (b lo B : ℕ) :
    (primes F b lo B banned).Nodup := List.nodup_dedup _

theorem prime_mem {F banned : List ℕ} {p b lo B : ℕ}
    (hF : ∀ c ∈ F, c.Prime) (hp : p.Prime) (hp2 : p ≠ 2)
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ F)
    (hsq : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ p + 1)
    (hbudget : ¬ 3 ^ (b + 1) ∣ p + 1)
    (hlo : lo ≤ p) (hhi : p ≤ B) (hban : p ∉ banned) :
    p ∈ primes F b lo B banned := by
  obtain ⟨d, j, hj⟩ := Erdos1052EndpointFastBoundedOptions.prime_covered
    hF hp hp2 hknown hsq hbudget hlo hhi hban
  simp only [primes, List.mem_dedup]
  exact List.mem_map.mpr ⟨(p, d, j), hj, rfl⟩

/-- The actual value function can be any certified nonnegative path bound. -/
def endpoint (F : Finset ℕ) (value : ℕ → ℚ) (hv : ∀ q, 0 ≤ value q)
    (q : ℕ) : Endpoint where
  used := F.filter (fun c => c ∣ q + 1)
  threes := (q + 1).factorization 3
  value := value q
  nonneg := hv q

def endpoints (F : Finset ℕ) (value : ℕ → ℚ) (hv : ∀ q, 0 ≤ value q)
    (qs : List ℕ) : List Endpoint := qs.map (endpoint F value hv)

/-- The selected near roots occur in the same order as the canonical options.
This eliminates any sorting or permutation premise from packing coverage. -/
def selected (F : Finset ℕ) (value : ℕ → ℚ) (hv : ∀ q, 0 ≤ value q)
    (qs : List ℕ) (R : Finset ℕ) : List Endpoint :=
  (qs.filter (fun q => q ∈ R)).map (endpoint F value hv)

theorem selected_sublist (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (qs : List ℕ) (R : Finset ℕ) :
    (selected F value hv qs R).Sublist (endpoints F value hv qs) := by
  have hs : (qs.filter (fun q => q ∈ R)).Sublist qs := List.filter_sublist
  exact hs.map _

theorem endpoint_used_subset (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (q : ℕ) :
    (endpoint F value hv q).used ⊆ F := Finset.filter_subset _ _

theorem endpoint_nonpure_iff (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (q : ℕ) :
    1 ≤ (endpoint F value hv q).used.card + (endpoint F value hv q).threes ↔
      (F.filter (fun c => c ∣ q + 1)).Nonempty ∨ 0 < (q + 1).factorization 3 := by
  change 1 ≤ (F.filter (fun c => c ∣ q + 1)).card + (q + 1).factorization 3 ↔ _
  rw [← Finset.card_pos]
  omega

theorem endpoints_subsets (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (qs : List ℕ) :
    ∀ e ∈ endpoints F value hv qs, e.used ⊆ F := by
  intro e he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  exact endpoint_used_subset F value hv q

theorem endpoints_pairwise {F : Finset ℕ} {value : ℕ → ℚ}
    {hv : ∀ q, 0 ≤ value q} {qs : List ℕ} (hn : qs.Nodup)
    (hunique : ∀ c ∈ F, ∀ p ∈ qs, ∀ q ∈ qs,
      c ∣ p + 1 → c ∣ q + 1 → p = q) :
    (endpoints F value hv qs).Pairwise (fun a b => Disjoint a.used b.used) := by
  apply List.pairwise_map.mpr
  apply hn.imp_of_mem
  intro p q hp hq hpq
  apply Finset.disjoint_left.mpr
  intro c hcp hcq
  obtain ⟨hcF, hdp⟩ := Finset.mem_filter.mp hcp
  obtain ⟨_, hdq⟩ := Finset.mem_filter.mp hcq
  exact hpq (hunique c hcF p hp q hq hdp hdq)

theorem endpoints_charge (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (qs : List ℕ) :
    charge (endpoints F value hv qs) =
      (qs.map (fun q => (q + 1).factorization 3)).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simpa only [endpoints, List.map_cons, charge,
      endpoint, List.sum_cons] using congrArg ((q + 1).factorization 3 + ·) ih

theorem endpoints_product (F : Finset ℕ) (value : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ value q) (qs : List ℕ) :
    ((endpoints F value hv qs).map Endpoint.value).prod = (qs.map value).prod := by
  simp only [endpoints, List.map_map, endpoint, Function.comp_def]

end Erdos1052EndpointCachedCanonicalOptions

/- BEGIN EndpointRootCutoffUnchecked.lean fast namespace -/
/-! Complete finite-root cutoff: non-pure near options enter the packing DP;
pure near options enter a finite product; all remaining pure roots use the
kernel-checked Mersenne tail. The maximum with one only totalizes the value
function on irrelevant integers, and is equality on every actual prime. -/
namespace Erdos1052EndpointCachedRootCutoff
open scoped BigOperators
open EndpointPacking
open Erdos1052EndpointFiniteRootPacking
open Erdos1052CertifiedEndpointCachedPath (potential)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti two_pow_of_no_odd_prime)

def pathValue (bad : ℕ → List ℕ) (depth q : ℕ) : ℚ :=
  max 1 (potential (bad q) depth q)

theorem pathValue_one_le (bad : ℕ → List ℕ) (depth q : ℕ) :
    1 ≤ pathValue bad depth q := le_max_left _ _

theorem pathValue_nonneg (bad : ℕ → List ℕ) (depth q : ℕ) :
    0 ≤ pathValue bad depth q := zero_le_one.trans (pathValue_one_le bad depth q)

theorem pathValue_eq (bad : ℕ → List ℕ) (depth : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    pathValue bad depth q = potential (bad q) depth q := by
  apply max_eq_right
  exact (le_add_of_nonneg_right (by positivity : (0 : ℚ) ≤ 1 / (q : ℚ))).trans
    (Erdos1052CertifiedEndpointCachedPath.one_add_le (bad q) depth hq)

def farWeight (B : ℕ) : ℚ := ((B : ℚ) + 1) / ((B : ℚ) - 1)

theorem farWeight_one_le {B : ℕ} (hB : 2 ≤ B) : 1 ≤ farWeight B := by
  have hBq : (2 : ℚ) ≤ B := by exact_mod_cast hB
  unfold farWeight
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem pathValue_far (bad : ℕ → List ℕ) (depth : ℕ) {B q : ℕ}
    (hB : 2 ≤ B) (hBq : B ≤ q) : pathValue bad depth q ≤ farWeight B := by
  rw [pathValue_eq bad depth (hB.trans hBq)]
  exact (Erdos1052CertifiedEndpointCachedPath.le_B (bad q) depth (hB.trans hBq)).trans
    (B_anti hB hBq)

theorem pure_root_pow {F : Finset ℕ} {q : ℕ}
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ F)
    (hzero : ¬ 1 ≤ cost F q) : ∃ k, q + 1 = 2 ^ k := by
  apply two_pow_of_no_odd_prime
  intro c hc hc2 hd
  by_cases hc3 : c = 3
  · subst c
    have hv := (show Nat.Prime 3 by decide).factorization_pos_of_dvd (by omega) hd
    unfold cost at hzero
    omega
  · have hmem : c ∈ F.filter (fun r => r ∣ q + 1) :=
      Finset.mem_filter.mpr ⟨hknown c hc hc2 hc3 hd, hd⟩
    have hpos := Finset.card_pos.mpr ⟨c, hmem⟩
    unfold cost at hzero
    omega

def pureOptions (F : Finset ℕ) (qs : List ℕ) : Finset ℕ :=
  qs.toFinset.filter (fun q => ¬ 1 ≤ cost F q)

def pureBound (F : Finset ℕ) (qs : List ℕ) (bad : ℕ → List ℕ)
    (depth B : ℕ) : ℚ :=
  (∏ q ∈ pureOptions F qs, pathValue bad depth q) *
    Erdos1052EndpointCachedMersenneTail.tail (B + 1)

theorem pure_product_bound {R F : Finset ℕ} {qs : List ℕ} {B : ℕ}
    (bad : ℕ → List ℕ) (depth : ℕ) (hB : 4 ≤ B)
    (hprime : ∀ q ∈ R, q.Prime)
    (hknown : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ F)
    (hcover : ∀ q ∈ R, q ≤ B → q ∈ qs) :
    ∏ q ∈ R.filter (fun q => ¬ 1 ≤ cost F q), pathValue bad depth q ≤
      pureBound F qs bad depth B := by
  classical
  let S := R.filter (fun q => ¬ 1 ≤ cost F q)
  let T := S.filter (fun q => ¬ q ≤ B)
  have hsub : S.filter (fun q => q ≤ B) ⊆ pureOptions F qs := by
    intro q hq
    obtain ⟨hqS, hqB⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqR, hq0⟩ := Finset.mem_filter.mp hqS
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hcover q hqR hqB), hq0⟩
  have hnear : ∏ q ∈ S.filter (fun q => q ≤ B), pathValue bad depth q ≤
      ∏ q ∈ pureOptions F qs, pathValue bad depth q :=
    Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun q _ => pathValue_nonneg bad depth q)
      (fun q _ _ => pathValue_one_le bad depth q)
  have hTp : ∀ q ∈ T, q.Prime := fun q hq =>
    hprime q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hfar : ∏ q ∈ T, pathValue bad depth q ≤
      Erdos1052EndpointCachedMersenneTail.tail (B + 1) := by
    have heq : (∏ q ∈ T, pathValue bad depth q) =
        ∏ q ∈ T, potential (bad q) depth q := by
      apply Finset.prod_congr rfl
      intro q hq
      exact pathValue_eq bad depth (hTp q hq).two_le
    rw [heq]
    apply Erdos1052EndpointCachedMersenneTail.product_bound bad depth T (B + 1)
      (by omega) hTp
    · intro q hq
      obtain ⟨hqS, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqR, hq0⟩ := Finset.mem_filter.mp hqS
      exact pure_root_pow (hknown q hqR) hq0
    · intro q hq
      have := (Finset.mem_filter.mp hq).2
      omega
  have hfar0 : (0 : ℚ) ≤ ∏ q ∈ T, pathValue bad depth q :=
    Finset.prod_nonneg (fun q _ => pathValue_nonneg bad depth q)
  have htail0 := hfar0.trans hfar
  change (∏ q ∈ S, pathValue bad depth q) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => q ≤ B)]
  exact mul_le_mul hnear hfar hfar0
    (Finset.prod_nonneg (fun q _ => pathValue_nonneg bad depth q))

def rootBound (F : Finset ℕ) (b : ℕ) (qs : List ℕ)
    (bad : ℕ → List ℕ) (depth B : ℕ) : ℚ :=
  prunedBound (farWeight B)
      (packingOptions F (pathValue bad depth) (pathValue_nonneg bad depth) qs) F b *
    pureBound F qs bad depth B

theorem root_product_bound {R F : Finset ℕ} {qs : List ℕ} {B b : ℕ}
    (bad : ℕ → List ℕ) (depth : ℕ) (hB : 4 ≤ B) (hqs : qs.Nodup)
    (hprime : ∀ q ∈ R, q.Prime)
    (hknown : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ F)
    (hcover : ∀ q ∈ R, q ≤ B → q ∈ qs)
    (hunique : ∀ c ∈ F, ∀ p ∈ R, ∀ q ∈ R,
      c ∣ p + 1 → c ∣ q + 1 → p = q)
    (hbudget : ∑ q ∈ R, (q + 1).factorization 3 ≤ b) :
    ∏ q ∈ R, potential (bad q) depth q ≤ rootBound F b qs bad depth B := by
  have hpure := pure_product_bound bad depth hB hprime hknown hcover
  have hM : 0 ≤ pureBound F qs bad depth B :=
    (Finset.prod_nonneg (fun q _ => pathValue_nonneg bad depth q)).trans hpure
  have hu := finite_root_bound (pathValue_nonneg bad depth)
    (farWeight_one_le (by omega : 2 ≤ B)) hqs hcover hunique hbudget
    (fun q _ hqB => pathValue_far bad depth (by omega) (by omega)) hpure hM
  have heq : (∏ q ∈ R, pathValue bad depth q) =
      ∏ q ∈ R, potential (bad q) depth q := by
    apply Finset.prod_congr rfl
    intro q hq
    exact pathValue_eq bad depth (hprime q hq).two_le
  simpa only [heq, rootBound] using hu

/-- The finite root calculation now bounds every remaining support vertex
through the priority forest, so a checked rational gap refutes the state. -/
theorem forest_cutoff {P K F : Finset ℕ} {qs : List ℕ} {B b : ℕ}
    {prefixWeight lower : ℚ}
    (forest : Erdos1052EndpointForest.PriorityForest P K F)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hsquare : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1)
    (bad : ℕ → List ℕ) (depth : ℕ) (hB : 4 ≤ B) (hqs : qs.Nodup)
    (hbad : ∀ r ∈ Erdos1052EndpointForest.roots (P \ K) forest.parent,
      ∀ p ∈ P \ K, r < p → ∀ v ∈ bad r, ¬ v ∣ p + 1)
    (hcover : ∀ q ∈ Erdos1052EndpointForest.roots (P \ K) forest.parent,
      q ≤ B → q ∈ qs)
    (hunique : ∀ c ∈ F, ∀ p ∈ P \ K, ∀ q ∈ P \ K,
      c ∣ p + 1 → c ∣ q + 1 → p = q)
    (hbudget : ∑ q ∈ Erdos1052EndpointForest.roots (P \ K) forest.parent,
      (q + 1).factorization 3 ≤ b)
    (hprefix : 0 ≤ prefixWeight)
    (hlower : lower ≤ prefixWeight * ∏ p ∈ P \ K, (1 + 1 / (p : ℚ)))
    (hcheck : prefixWeight * rootBound F b qs bad depth B < lower) : False := by
  have hforest := Erdos1052CertifiedEndpointCachedForest.product_bound
    forest hP hsquare bad depth hbad
  have hroots := root_product_bound
    (R := Erdos1052EndpointForest.roots (P \ K) forest.parent)
    (F := F) (qs := qs) bad depth hB hqs
    (fun q hq => (hP q (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1).1)
    (fun q hq => forest.root_factors q (Finset.mem_filter.mp hq).1
      (Finset.mem_filter.mp hq).2)
    hcover
    (fun c hc p hp q hq => hunique c hc p (Finset.mem_filter.mp hp).1
      q (Finset.mem_filter.mp hq).1) hbudget
  have hu := hforest.trans hroots
  exact (not_lt_of_ge (hlower.trans (mul_le_mul_of_nonneg_left hu hprefix))) hcheck

end Erdos1052EndpointCachedRootCutoff

/- BEGIN EndpointPrefixRecursionUnchecked.lean fast namespace -/
/-! Least-prime prefix transitions and an abstract finite endpoint checker.
The numerical cutoff predicate is untrusted until a separate theorem shows
that its acceptance excludes all supports whose remaining primes exceed
its cutoff. Candidate rows are the complete, Fermat-filtered specification.
No inference depends on the choice of window, cutoff, child indices, or fuel.
At fuel zero a state must match a previously proved boundary contradiction;
passing no boundary states gives an ordinary closed finite proof. -/
namespace Erdos1052EndpointCachedPrefix
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

/-- The actual least prime outside the recorded prefix. -/
def Next (P : Finset ℕ) (X : List ℕ) (q : ℕ) : Prop :=
  q ∈ P ∧ q ∉ X ∧ ∀ p ∈ P, p ∉ X → q ≤ p

theorem exists_next {P : Finset ℕ} {X : List ℕ}
    (h : ∃ p ∈ P, p ∉ X) : ∃ q, Next P X q := by
  classical
  let Q := P \ X.toFinset
  have hQ : Q.Nonempty := by
    obtain ⟨p, hp, hpX⟩ := h
    exact ⟨p, Finset.mem_sdiff.mpr ⟨hp, by simpa using hpX⟩⟩
  let q := Q.min' hQ
  have hq : q ∈ Q := Finset.min'_mem Q hQ
  obtain ⟨hqP, hqX⟩ := Finset.mem_sdiff.mp hq
  refine ⟨q, hqP, by simpa using hqX, ?_⟩
  intro p hp hpX
  exact Finset.min'_le Q p (Finset.mem_sdiff.mpr ⟨hp, by simpa using hpX⟩)

theorem next_ge {P : Finset ℕ} {X Y : List ℕ} {N q : ℕ}
    (h : St P X Y N) (hq : Next P X q) : N ≤ q := by
  by_contra hh
  exact hq.2.1 (h.2.2.2 q hq.1 (by omega))

/-- Recording the actual next prime also certifies every smaller prime. -/
theorem next_incl {P : Finset ℕ} {X Y : List ℕ} {N q : ℕ}
    (h : St P X Y N) (hq : Next P X q) : St P (q :: X) Y (q + 1) := by
  obtain ⟨hXP, hXn, hY, _⟩ := h
  refine ⟨?_, List.nodup_cons.mpr ⟨hq.2.1, hXn⟩, hY, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hq.1
    · exact hXP p hp
  · intro p hp hpq
    by_cases hpX : p ∈ X
    · exact List.mem_cons_of_mem _ hpX
    · have hqp := hq.2.2 p hp hpX
      have he : p = q := by omega
      exact List.mem_cons.mpr (Or.inl he)

/-- Prefix order is preserved independently of the weaker common state. -/
theorem next_known_lt {P : Finset ℕ} {X Y : List ℕ} {N q : ℕ}
    (h : St P X Y N) (hX : ∀ x ∈ X, x < N) (hq : Next P X q) :
    ∀ x ∈ q :: X, x < q + 1 := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · omega
  · have hxN := hX x hx
    have hNq := next_ge h hq
    omega

theorem next_ordinary {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N q : ℕ} (h : St P X Y N) (hq : Next P X q)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3)
    (hd : c ∣ q + 1) : c ∈ opens X := by
  have hcP := C.s1 c hc hc2 hc3 q hq.1 hd
  have htwo := two_mul_le hc hc2 (C.hP q hq.1).1 (C.hP q hq.1).2 hd
  have hcq : c < q := by have := hc.two_le; omega
  have hcX : c ∈ X := by
    by_contra hh
    have := hq.2.2 c hcP hh
    omega
  refine mem_opens hcX fun x hx hcx => ?_
  have he := C.s3 c hc hc2 hc3 q hq.1 x (h.1 x hx) hd hcx
  exact hq.2.1 (by rw [he]; exact hx)

/-- The definition of the remaining ledger records the next forbidden charge. -/
theorem ledger_next_dvd (X : List ℕ) :
    3 ^ 5 ∣ 3 ^ (ledgerLeft X + 1) * succProd X := by
  unfold ledgerLeft
  split_ifs with h1 h2 h3 h4
  · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
  · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
  · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3)
  · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4)
  · exact dvd_mul_right _ _

theorem remaining_budget {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N q : ℕ} (h : St P X Y N)
    (hqP : q ∈ P) (hqX : q ∉ X) : ¬ 3 ^ (ledgerLeft X + 1) ∣ q + 1 := by
  intro hd
  have hprod : (q + 1) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
    simpa only [Finset.prod_singleton] using
      (prod_mul_dvd h.1 h.2.1 (T := {q})
        (by intro p hp; have he := Finset.mem_singleton.mp hp; subst p; exact hqP)
        (by intro p hp; have he := Finset.mem_singleton.mp hp; subst p; exact hqX))
  exact C.led ((ledger_next_dvd X).trans ((Nat.mul_dvd_mul_right hd _).trans hprod))

/-- Canonical branch primes; duplicate row representations are irrelevant. -/
def candidates (X Y : List ℕ) (N B last : ℕ) : List ℕ :=
  (Erdos1052EndpointCachedCanonicalOptions.primes (opens X) (ledgerLeft X) N B Y).filter
    (fun q => Nat.ble q last)

theorem next_candidate {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N B last q : ℕ} (h : St P X Y N)
    (hq : Next P X q) (hqB : q ≤ B) (hqlast : q ≤ last) :
    q ∈ candidates X Y N B last := by
  have hr := Erdos1052EndpointCachedCanonicalOptions.prime_mem
    (fun c hc => (C.hP c (h.1 c (List.mem_filter.mp hc).1)).1)
    (C.hP q hq.1).1 (C.hP q hq.1).2
    (fun c hc hc2 hc3 hd => next_ordinary C h hq hc hc2 hc3 hd)
    (fun c hc hc2 hc3 => C.s6 c hc hc2 hc3 q hq.1)
    (remaining_budget C h hq.1 hq.2.1) (next_ge h hq) hqB
    (fun hqY => h.2.2.1 q hqY hq.1)
  apply List.mem_filter.mpr
  refine ⟨hr, ?_⟩
  exact Nat.ble_eq.mpr hqlast

/-- Nodes only provide guidance. Missing child indices reject a node;
extra child indices are ignored and have no mathematical effect. -/
structure Node where
  window : ℕ
  cutoff : ℕ
  children : List ℕ

def allChildren (f : ℕ → ℕ → Bool) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | q :: qs, i :: is => f q i && allChildren f qs is

theorem allChildren_sound {f : ℕ → ℕ → Bool} :
    ∀ qs is, allChildren f qs is = true → ∀ q ∈ qs, ∃ i, f q i = true
  | [], _, _, q, hq => by simp at hq
  | _ :: _, [], h, _, _ => by simp [allChildren] at h
  | p :: ps, i :: is, h, q, hq => by
    have hh : f p i = true ∧ allChildren f ps is = true := by
      simpa only [allChildren, Bool.and_eq_true] using h
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨i, hh.1⟩
    · exact allChildren_sound ps is hh.2 q hq

/-- `cutoffCheck X Y N B last` is required to refute every state in which
all unknown primes exceed `last`. Its proof is supplied by the endpoint
packing inequality; this generic recursion does not trust its implementation. -/
def check (nodes : ℕ → List ℕ → List ℕ → ℕ → Node)
    (cutoffCheck : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool)
    (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, X, Y, N => decide ((X,Y,N) ∈ holes)
  | fuel + 1, i, X, Y, N =>
    let node := nodes i X Y N
    Nat.ble node.cutoff node.window &&
      cutoffCheck X Y N node.window node.cutoff &&
      allChildren (fun q j => check nodes cutoffCheck holes fuel j (q :: X) Y (q + 1))
        (candidates X Y N node.window node.cutoff) node.children

theorem sound {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node)
    (cutoffCheck : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    (cutoff_sound : ∀ X Y N B last, St P X Y N →
      (∀ x ∈ X, x < N) → cutoffCheck X Y N B last = true →
      (∀ p ∈ P, p ∉ X → last < p) → False) :
    ∀ fuel i X Y N, St P X Y N → (∀ x ∈ X, x < N) → check nodes cutoffCheck holes fuel i X Y N = true → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro i X Y N h hX hc
    exact hholes X Y N (by simpa only [check, decide_eq_true_eq] using hc) h
  | succ fuel ih =>
    intro i X Y N h hX hc
    simp only [check, Bool.and_eq_true, Nat.ble_eq] at hc
    obtain ⟨⟨hcutB, hcut⟩, hchildren⟩ := hc
    have hex : ∃ p ∈ P, p ∉ X ∧ p ≤ (nodes i X Y N).cutoff := by
      by_contra hh
      apply cutoff_sound X Y N (nodes i X Y N).window (nodes i X Y N).cutoff h hX hcut
      intro p hp hpX
      by_contra hpgt
      exact hh ⟨p, hp, hpX, by omega⟩
    obtain ⟨p, hp, hpX, hplast⟩ := hex
    obtain ⟨q, hq⟩ := exists_next ⟨p, hp, hpX⟩
    have hqlast := le_trans (hq.2.2 p hp hpX) hplast
    have hqc := next_candidate C h hq (le_trans hqlast hcutB) hqlast
    obtain ⟨j, hj⟩ := allChildren_sound _ _ hchildren q hqc
    exact ih j (q :: X) Y (q + 1) (next_incl h hq) (next_known_lt h hX hq) hj

end Erdos1052EndpointCachedPrefix

/- BEGIN EndpointContextCutoffUnchecked.lean fast namespace -/
/-! Concrete endpoint cutoff checker for the common sole-three context.
All arithmetic guidance is checked by an exact rational comparison. The
factorization, forest, resource, path-mask and Mersenne obligations are
discharged from Ctx and the prefix state. -/
namespace Erdos1052EndpointCachedContextCutoff
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
open Erdos1052EndpointForest
open Erdos1052EndpointCachedRootCutoff

def prefixRatio (X : List ℕ) : ℚ := (succProd X : ℚ) / (X.prod : ℚ)
def lower : ℚ := (243 / 128) / (1 + 1 / (2 : ℚ) ^ 128)

theorem prefixRatio_nonneg (X : List ℕ) : 0 ≤ prefixRatio X := by
  unfold prefixRatio
  positivity

theorem prefix_lower {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N : ℕ} (h : St P X Y N) :
    lower ≤ prefixRatio X * ∏ p ∈ P \ X.toFinset, (1 + 1 / (p : ℚ)) := by
  have hpow : (2 : ℚ) ^ 128 ≤ 2 ^ m :=
    pow_le_pow_right₀ (by norm_num) C.hm
  have hinv := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < 2 ^ 128) hpow
  have hprod0 : (0 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg (fun p _ => by positivity)
  have hseed := mul_le_mul_of_nonneg_right (add_le_add_left hinv 1) hprod0
  have hbal := balance_q C
  have hlow : lower ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
    unfold lower
    apply (div_le_iff₀ (by positivity : (0 : ℚ) < 1 + 1 / 2 ^ 128)).mpr
    nlinarith only [hseed, hbal]
  have hKP : X.toFinset ⊆ P := fun p hp => h.1 p (List.mem_toFinset.mp hp)
  have hX : (∏ p ∈ X.toFinset, (1 + 1 / (p : ℚ))) = prefixRatio X := by
    rw [List.prod_toFinset _ h.2.1]
    exact weight_list X (fun x hx => (C.hP x (h.1 x hx)).1.pos)
  rw [← Finset.prod_sdiff (f := fun p : ℕ => 1 + 1 / (p : ℚ)) hKP, hX] at hlow
  simpa only [mul_comm] using hlow

def qs (X Y : List ℕ) (lo B : ℕ) : List ℕ :=
  Erdos1052EndpointCachedCanonicalOptions.primes (opens X) (ledgerLeft X) lo B Y

def mask (X Y : List ℕ) (lo : ℕ) : ℕ → List ℕ :=
  Erdos1052EndpointPrefixBadMasks.bad (opens X) Y lo (ledgerLeft X)

def upper (X Y : List ℕ) (lo B depth : ℕ) : ℚ :=
  rootBound (opens X).toFinset (ledgerLeft X) (qs X Y lo B) (mask X Y lo) depth B

theorem context_upper {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {lo B depth : ℕ} (h : St P X Y lo)
    (h3 : 3 ∉ P) (hB : 4 ≤ B) :
    ∏ p ∈ P \ X.toFinset, (1 + 1 / (p : ℚ)) ≤ upper X Y lo B depth := by
  classical
  let K := X.toFinset
  let F := (opens X).toFinset
  have hKP : K ⊆ P := fun p hp => h.1 p (List.mem_toFinset.mp hp)
  have hopen : ∀ c ∈ K, (∀ x ∈ K, ¬ c ∣ x + 1) → c ∈ F := by
    intro c hc hh
    exact List.mem_toFinset.mpr (mem_opens (List.mem_toFinset.mp hc)
      (fun x hx => hh x (List.mem_toFinset.mpr hx)))
  obtain ⟨forest⟩ := priority_forest C.hP hKP C.s1 C.s3 hopen
  let R := roots (P \ K) forest.parent
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
  have hRX : ∀ q ∈ R, q ∉ X := by
    intro q hq hqX
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2
      (List.mem_toFinset.mpr hqX)
  have hknown : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ F := by
    intro q hq
    exact forest.root_factors q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  have hcover : ∀ q ∈ R, q ≤ B → q ∈ qs X Y lo B := by
    intro q hq hqB
    apply Erdos1052EndpointCachedCanonicalOptions.prime_mem
      (fun c hc => (C.hP c (h.1 c (List.mem_filter.mp hc).1)).1)
      (C.hP q (hRP q hq)).1 (C.hP q (hRP q hq)).2
      (fun c hc hc2 hc3 hd => List.mem_toFinset.mp (hknown q hq c hc hc2 hc3 hd))
      (fun c hc hc2 hc3 => C.s6 c hc hc2 hc3 q (hRP q hq))
      (Erdos1052EndpointCachedPrefix.remaining_budget C h (hRP q hq) (hRX q hq))
      (by by_contra hh; exact hRX q hq (h.2.2.2 q (hRP q hq) (by omega)))
      hqB (fun hqY => h.2.2.1 q hqY (hRP q hq))
  have hbad : ∀ r ∈ R, ∀ p ∈ P \ K, r < p →
      ∀ v ∈ mask X Y lo r, ¬ v ∣ p + 1 := by
    intro r hr p hp hrp
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hpX : p ∉ X := fun hpx => (Finset.mem_sdiff.mp hp).2 (List.mem_toFinset.mpr hpx)
    apply Erdos1052EndpointPrefixBadMasks.bad_sound h.1 h.2.2.2 h.2.2.1 C.s1 C.s3
      (fun c hc hh => mem_opens hc hh)
    · intro hb q hq hqX
      have hh := Erdos1052EndpointCachedPrefix.remaining_budget C h hq hqX
      simpa only [hb, zero_add, pow_one] using hh
    · intro q hq hqX hqj p hp hpX hqp
      exact Erdos1052EndpointPrefixLedger.exhausted_endpoint C h hq hqX hp hpX
        (Nat.ne_of_lt hqp) (le_of_eq hqj.symm)
    · exact hRP r hr
    · exact hRX r hr
    · exact hpP
    · exact hpX
    · exact hrp
  have hforest := Erdos1052CertifiedEndpointCachedForest.product_bound
    forest C.hP C.s6 (mask X Y lo) depth hbad
  have hroot := root_product_bound (R := R) (F := F) (qs := qs X Y lo B)
    (mask X Y lo) depth hB
    (Erdos1052EndpointCachedCanonicalOptions.primes_nodup (opens X) Y (ledgerLeft X) lo B)
    (fun q hq => (C.hP q (hRP q hq)).1) hknown hcover
    (fun c hc p hp q hq hcp hcq => by
      have hcX : c ∈ X := (List.mem_filter.mp (List.mem_toFinset.mp hc)).1
      have hcP := h.1 c hcX
      exact C.s3 c (C.hP c hcP).1 (C.hP c hcP).2
        (fun he => h3 (he ▸ hcP)) p (hRP p hp) q (hRP q hq) hcp hcq)
    (Erdos1052EndpointPrefixLedger.remaining_charge C h hRP hRX)
  exact hforest.trans hroot

def cutoffCheck (depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  decide (4 ≤ B) && decide (prefixRatio X * upper X Y (max N (last + 1)) B depth < lower)

theorem cutoff_sound {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {depth : ℕ} {X Y : List ℕ} {N B last : ℕ} (h : St P X Y N)
    (h3 : 3 ∉ P) (hc : cutoffCheck depth X Y N B last = true)
    (hall : ∀ p ∈ P, p ∉ X → last < p) : False := by
  simp only [cutoffCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hlo : St P X Y (max N (last + 1)) := by
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    intro p hp hplo
    by_contra hpX
    have hpn : N ≤ p := by
      by_contra hh
      exact hpX (h.2.2.2 p hp (by omega))
    have hlast := hall p hp hpX
    have hle : max N (last + 1) ≤ p := max_le hpn (by omega)
    omega
  have hu := context_upper (depth := depth) C hlo h3 hc.1
  have hl := prefix_lower C h
  have hprod := mul_le_mul_of_nonneg_left hu (prefixRatio_nonneg X)
  exact (not_lt_of_ge (hl.trans hprod)) hc.2

end Erdos1052EndpointCachedContextCutoff

/- BEGIN EndpointRaisedPrefixRecursionUnchecked.lean fast namespace -/
/-! The prefix checker first raises its threshold using the proved abundance
floor. Guidance may therefore reproduce the numerical search exactly. Its
fuel-zero boundaries still use the recorded, unraised state, so independently
checked subtrees can be joined without recomputing their boundary records. -/
namespace Erdos1052EndpointCachedRaisedPrefix
open Erdos1052Sole3FiveOddCertificate (Ctx St)
open Erdos1052EndpointCachedPrefix
open Erdos1052EndpointAbundanceFloor (floor raised_state known_lt)

def check (nodes : ℕ → List ℕ → List ℕ → ℕ → Node)
    (cutoffCheck : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool)
    (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, X, Y, N => decide ((X,Y,N) ∈ holes)
  | fuel + 1, i, X, Y, N =>
    let lo := floor X N
    let node := nodes i X Y lo
    Nat.ble node.cutoff node.window &&
      cutoffCheck X Y lo node.window node.cutoff &&
      allChildren (fun q j => check nodes cutoffCheck holes fuel j (q :: X) Y (q + 1))
        (candidates X Y lo node.window node.cutoff) node.children

theorem sound {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node)
    (cutoffCheck : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    (cutoff_sound : ∀ X Y N B last, St P X Y N →
      (∀ x ∈ X, x < N) → cutoffCheck X Y N B last = true →
      (∀ p ∈ P, p ∉ X → last < p) → False) :
    ∀ fuel i X Y N, St P X Y N → (∀ x ∈ X, x < N) →
      check nodes cutoffCheck holes fuel i X Y N = true → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro i X Y N h hX hc
    exact hholes X Y N (by simpa only [check, decide_eq_true_eq] using hc) h
  | succ fuel ih =>
    intro i X Y N h hX hc
    let lo := floor X N
    have hl : St P X Y lo := raised_state C h
    have hXl : ∀ x ∈ X, x < lo := known_lt hX
    simp only [check, Bool.and_eq_true, Nat.ble_eq] at hc
    obtain ⟨⟨hcutB, hcut⟩, hchildren⟩ := hc
    have hex : ∃ p ∈ P, p ∉ X ∧ p ≤ (nodes i X Y lo).cutoff := by
      by_contra hh
      apply cutoff_sound X Y lo (nodes i X Y lo).window (nodes i X Y lo).cutoff hl hXl hcut
      intro p hp hpX
      by_contra hpgt
      exact hh ⟨p, hp, hpX, by omega⟩
    obtain ⟨p, hp, hpX, hplast⟩ := hex
    obtain ⟨q, hq⟩ := exists_next ⟨p, hp, hpX⟩
    have hqlast := le_trans (hq.2.2 p hp hpX) hplast
    have hqc := next_candidate C hl hq (le_trans hqlast hcutB) hqlast
    obtain ⟨j, hj⟩ := allChildren_sound _ _ hchildren q hqc
    exact ih j (q :: X) Y (q + 1) (next_incl h hq) (next_known_lt h hX hq) hj

end Erdos1052EndpointCachedRaisedPrefix

/- BEGIN EndpointCompleteCheckerUnchecked.lean fast namespace -/
/-! The concrete endpoint arithmetic and the least-prime recursion are now
joined. Only finite evaluation of `check` remains for a chosen node generator,
with optional previously proved boundary states. -/
namespace Erdos1052EndpointCachedCompleteChecker
open Erdos1052Sole3FiveOddCertificate (Ctx St)
open Erdos1052EndpointCachedPrefix (Node)

def check (nodes : ℕ → List ℕ → List ℕ → ℕ → Node) (depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (fuel index : ℕ) (X Y : List ℕ) (N : ℕ) : Bool :=
  Erdos1052EndpointCachedRaisedPrefix.check nodes
    (Erdos1052EndpointCachedContextCutoff.cutoffCheck depth) holes fuel index X Y N

theorem sound {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (h3 : 3 ∉ P)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node) (depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    {fuel index : ℕ} {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hX : ∀ x ∈ X, x < N)
    (hc : check nodes depth holes fuel index X Y N = true) : False := by
  apply Erdos1052EndpointCachedRaisedPrefix.sound C nodes
    (Erdos1052EndpointCachedContextCutoff.cutoffCheck depth) holes hholes
    (fun X Y N B last hs _ hc hall =>
      Erdos1052EndpointCachedContextCutoff.cutoff_sound C hs h3 hc hall)
    fuel index X Y N h hX hc

theorem root_contradiction {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (h3 : 3 ∉ P) (Y : List ℕ) (hY : ∀ y ∈ Y, y ∉ P)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node) (depth fuel index : ℕ)
    (hc : check nodes depth [] fuel index [] Y 5 = true) : False := by
  have h : St P [] Y 5 := by
    refine ⟨by simp, by simp, hY, ?_⟩
    intro p hp hp5
    have hpp := (C.hP p hp).1
    have hp2 := (C.hP p hp).2
    have hp3 : p ≠ 3 := fun he => h3 (he ▸ hp)
    interval_cases p <;> first | exact (hp2 rfl).elim | exact (hp3 rfl).elim | norm_num at hpp
  exact sound C h3 nodes depth [] (by simp) h (by simp) hc

end Erdos1052EndpointCachedCompleteChecker

/- BEGIN EndpointComputedGuideUnchecked.lean fast namespace -/
/- Deterministic, untrusted guidance for the certified endpoint checker.
The checker independently verifies the chosen cutoff and every branch.
No correctness claim is made about these bounded search heuristics. -/
namespace Erdos1052EndpointCachedComputedGuide
open Erdos1052EndpointCachedContextCutoff (cutoffCheck qs)
open Erdos1052EndpointCachedPrefix (Node candidates)

def window (depth : ℕ) (X Y : List ℕ) (N : ℕ) : ℕ → ℕ → ℕ
  | 0, B => B
  | fuel + 1, B =>
      if cutoffCheck depth X Y N B B then B
      else window depth X Y N fuel (2 * B)

def cutoff (depth : ℕ) (X Y : List ℕ) (N B : ℕ) : List ℕ → ℕ
  | [] => B
  | p :: ps =>
      if cutoffCheck depth X Y N B p then p
      else cutoff depth X Y N B ps

def node (depth : ℕ) (_index : ℕ) (X Y : List ℕ) (N : ℕ) : Node :=
  let B := window depth X Y N 6 N
  let points := (qs X Y N B).mergeSort (fun a b => Nat.ble a b)
  let last := cutoff depth X Y N B ((N - 1) :: points)
  ⟨B, last, List.replicate (candidates X Y N B last).length 0⟩

end Erdos1052EndpointCachedComputedGuide
/- END EndpointCachedProviderStackUnchecked.lean -/

/- BEGIN EndpointCachedCheckpointCheckerUnchecked.lean -/
/-! Arbitrary-depth, previously proved endpoint checkpoints. Cheap numerical
keys precede full prefix equality; accepting a key collision still requires
the entire state equality. This permits postorder chunks of bounded size
without storing an exponentially wide common-depth frontier. -/
namespace Erdos1052EndpointCachedCheckpointChecker
open Erdos1052Sole3FiveOddCertificate (Ctx St)
open Erdos1052EndpointCachedPrefix
open Erdos1052EndpointAbundanceFloor (floor raised_state known_lt)

def holeMatch (X Y : List ℕ) (N : ℕ) (hole : List ℕ × List ℕ × ℕ) : Bool :=
  (N == hole.2.2) && (X.length == hole.1.length) && decide ((X,Y,N) = hole)

def hits (holes : List (List ℕ × List ℕ × ℕ)) (X Y : List ℕ) (N : ℕ) : Bool :=
  holes.any (holeMatch X Y N)

theorem hits_sound {holes : List (List ℕ × List ℕ × ℕ)} {X Y : List ℕ} {N : ℕ}
    (h : hits holes X Y N = true) : (X,Y,N) ∈ holes := by
  simp only [hits, List.any_eq_true, holeMatch, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hole, hh, he⟩ := h
  rw [he.2]
  exact hh

def check (nodes : ℕ → List ℕ → List ℕ → ℕ → Node) (depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, X, Y, N => hits holes X Y N
  | fuel + 1, i, X, Y, N =>
      if hits holes X Y N then true else
      let lo := floor X N
      let node := nodes i X Y lo
      Nat.ble node.cutoff node.window &&
        Erdos1052EndpointCachedContextCutoff.cutoffCheck depth X Y lo node.window node.cutoff &&
        allChildren (fun q j => check nodes depth holes fuel j (q :: X) Y (q + 1))
          (candidates X Y lo node.window node.cutoff) node.children

theorem sound {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (h3 : 3 ∉ P)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node) (depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False) :
    ∀ fuel i X Y N, St P X Y N → (∀ x ∈ X, x < N) →
      check nodes depth holes fuel i X Y N = true → False := by
  intro fuel
  induction fuel with
  | zero =>
      intro i X Y N h hX hc
      exact hholes X Y N (hits_sound hc) h
  | succ fuel ih =>
      intro i X Y N h hX hc
      by_cases hh : hits holes X Y N = true
      · exact hholes X Y N (hits_sound hh) h
      · let lo := floor X N
        have hl : St P X Y lo := raised_state C h
        simp only [check, if_neg hh, Bool.and_eq_true, Nat.ble_eq] at hc
        obtain ⟨⟨hcutB, hcut⟩, hchildren⟩ := hc
        have hex : ∃ p ∈ P, p ∉ X ∧ p ≤ (nodes i X Y lo).cutoff := by
          by_contra hn
          apply Erdos1052EndpointCachedContextCutoff.cutoff_sound C hl h3 hcut
          intro p hp hpX
          by_contra hpgt
          exact hn ⟨p, hp, hpX, by dsimp only [lo] at *; omega⟩
        obtain ⟨p, hp, hpX, hplast⟩ := hex
        obtain ⟨q, hq⟩ := exists_next ⟨p, hp, hpX⟩
        have hqlast := le_trans (hq.2.2 p hp hpX) hplast
        have hqc := next_candidate C hl hq (le_trans hqlast hcutB) hqlast
        obtain ⟨j, hj⟩ := allChildren_sound _ _ hchildren q hqc
        exact ih j (q :: X) Y (q + 1) (next_incl h hq) (next_known_lt h hX hq) hj

theorem root_contradiction {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (h3 : 3 ∉ P) (Y : List ℕ) (hY : ∀ y ∈ Y, y ∉ P)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node) (depth fuel index : ℕ)
    (hc : check nodes depth [] fuel index [] Y 5 = true) : False := by
  have h : St P [] Y 5 := by
    refine ⟨by simp, by simp, hY, ?_⟩
    intro p hp hp5
    have hpp := (C.hP p hp).1
    have hp2 := (C.hP p hp).2
    have hp3 : p ≠ 3 := fun he => h3 (he ▸ hp)
    interval_cases p <;> first | exact (hp2 rfl).elim | exact (hp3 rfl).elim | norm_num at hpp
  exact sound C h3 nodes depth [] (by simp) fuel index [] Y 5 h (by simp) hc

end Erdos1052EndpointCachedCheckpointChecker
/- END EndpointCachedCheckpointCheckerUnchecked.lean -/

namespace Erdos1052EndpointCachedProfiles
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option profiler true in
theorem seven_closed :
    Erdos1052EndpointCachedCheckpointChecker.check
      (Erdos1052EndpointCachedComputedGuide.node 3) 3 [] 2 0
      [7] [3,23,137,547] 8 = true := by decide +kernel
end Erdos1052EndpointCachedProfiles

#print axioms Erdos1052EndpointFermatBinary.powMod2_eq
#print axioms Erdos1052EndpointFermatBinary.byte_eq
#print axioms Erdos1052EndpointFermatBinary.primePass_eq
#print axioms Erdos1052FiniteConsumerBinary.children_eq
#print axioms Erdos1052CertifiedEndpointBinaryPath.potential_eq
#print axioms Erdos1052EndpointBinaryBoundedOptions.options_eq
#print axioms Erdos1052EndpointBinaryCompleteChecker.root_contradiction
#print axioms Erdos1052EndpointWeightCache.cached_eq
#print axioms Erdos1052EndpointPureWeightCache.cached_eq
#print axioms Erdos1052EndpointFastWeightCache.findList_sound
#print axioms Erdos1052EndpointFastWeightCache.findEntry_sound
#print axioms Erdos1052EndpointFastWeightCache.cached_eq
#print axioms Erdos1052CertifiedEndpointCachedPath.potential_eq
#print axioms Erdos1052EndpointCachedContextCutoff.cutoff_sound
#print axioms Erdos1052EndpointCachedCheckpointChecker.sound
#print axioms Erdos1052EndpointCachedCheckpointChecker.root_contradiction
#print axioms Erdos1052EndpointCachedProfiles.seven_closed

/- BEGIN EndpointCheapWeightSkipUnchecked.lean -/
/-! A cheap certified upper bound can avoid evaluating a path potential.
When that upper bound already gives normalized gain at most one, replace the
potential by the exact far-resource allowance. The pruned DP is unchanged.
This does not change or weaken any accepted mathematical cutoff. -/
namespace EndpointPacking

def cheapEndpoint {w : ℚ} (hw : 0 < w) (upper : ℚ) (e : Endpoint) : Endpoint :=
  if upper ≤ w ^ (e.used.card + e.threes) then
    { used := e.used, threes := e.threes,
      value := w ^ (e.used.card + e.threes), nonneg := by positivity }
  else e

theorem cheap_step {w : ℚ} (hw : 0 < w) (upper : ℚ) (e : Endpoint)
    (hu : e.value ≤ upper) (states : List State) :
    prunedStep w (cheapEndpoint hw upper e) states = prunedStep w e states := by
  by_cases hh : upper ≤ w ^ (e.used.card + e.threes)
  · have hp : (0 : ℚ) < w ^ (e.used.card + e.threes) := by positivity
    have hg : gain w e ≤ 1 := by
      unfold gain
      exact (div_le_one hp).mpr (hu.trans hh)
    have hc : gain w (cheapEndpoint hw upper e) ≤ 1 := by
      simp only [cheapEndpoint, if_pos hh, gain, div_self (ne_of_gt hp), le_refl]
    simp only [prunedStep, if_pos hg, if_pos hc]
  · simp only [cheapEndpoint, if_neg hh]

theorem cheap_run {α : Type*} {w : ℚ} (hw : 0 < w)
    (make : α → Endpoint) (upper : α → ℚ) (xs : List α)
    (hu : ∀ x ∈ xs, (make x).value ≤ upper x) (states : List State) :
    prunedRun w (xs.map (fun x => cheapEndpoint hw (upper x) (make x))) states =
      prunedRun w (xs.map make) states := by
  induction xs generalizing states with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, prunedRun]
      rw [cheap_step hw (upper x) (make x) (hu x List.mem_cons_self)]
      exact ih (fun y hy => hu y (List.mem_cons_of_mem _ hy)) _

theorem cheap_bound {α : Type*} {w : ℚ} (hw : 0 < w)
    (make : α → Endpoint) (upper : α → ℚ) (xs : List α)
    (hu : ∀ x ∈ xs, (make x).value ≤ upper x) (F : Finset ℕ) (b : ℕ) :
    prunedBound w (xs.map (fun x => cheapEndpoint hw (upper x) (make x))) F b =
      prunedBound w (xs.map make) F b := by
  unfold prunedBound prunedGains
  rw [cheap_run hw make upper xs hu]

end EndpointPacking

/- BEGIN EndpointCachedCheapCutoffUnchecked.lean -/
/-! Exact integration of the cheap gain test with the accepted fast provider.
The expensive value is passed as a Unit thunk, so even compiled evaluation
does not construct a path potential before the cheap test succeeds or fails.
Append after FastProviderStack and EndpointCheapWeightSkip. -/
namespace Erdos1052EndpointCachedCheapCutoff
open scoped BigOperators
open EndpointPacking
open Erdos1052EndpointFiniteRootPacking (cost)
open Erdos1052EndpointCachedRootCutoff
open Erdos1052EndpointCanonicalOptions (endpoint)

def delayedEndpoint {w : ℚ} (hw : 0 < w) (upper : ℚ)
    (used : Finset ℕ) (threes : ℕ) (value : Unit → ℚ) (hv : 0 ≤ value ()) : Endpoint :=
  if upper ≤ w ^ (used.card + threes) then
    { used := used, threes := threes,
      value := w ^ (used.card + threes), nonneg := by positivity }
  else { used := used, threes := threes, value := value (), nonneg := hv }

theorem delayed_eq {w : ℚ} (hw : 0 < w) (upper : ℚ)
    (used : Finset ℕ) (threes : ℕ) (value : Unit → ℚ) (hv : 0 ≤ value ()) :
    delayedEndpoint hw upper used threes value hv =
      cheapEndpoint hw upper ⟨used, threes, value (), hv⟩ := rfl

def coarseValue (bad : ℕ → List ℕ) (depth q : ℕ) : ℚ :=
  if 2 ≤ q then farWeight q else pathValue bad depth q

theorem pathValue_le_coarse (bad : ℕ → List ℕ) (depth q : ℕ) :
    pathValue bad depth q ≤ coarseValue bad depth q := by
  unfold coarseValue
  split_ifs with hq
  · rw [pathValue_eq bad depth hq]
    exact Erdos1052CertifiedEndpointCachedPath.le_B (bad q) depth hq
  · exact le_rfl

def options (F : Finset ℕ) (bad : ℕ → List ℕ) (depth B : ℕ) (hB : 2 ≤ B)
    (qs : List ℕ) : List Endpoint :=
  (qs.filter (fun q => 1 ≤ cost F q)).map fun q =>
    delayedEndpoint (zero_lt_one.trans_le (farWeight_one_le hB))
      (coarseValue bad depth q) (F.filter (fun c => c ∣ q + 1))
      ((q + 1).factorization 3) (fun _ => pathValue bad depth q)
      (pathValue_nonneg bad depth q)

theorem options_bound_eq (F : Finset ℕ) (b : ℕ) (bad : ℕ → List ℕ)
    (depth B : ℕ) (hB : 2 ≤ B) (qs : List ℕ) :
    prunedBound (farWeight B) (options F bad depth B hB qs) F b =
      prunedBound (farWeight B)
        (Erdos1052EndpointFiniteRootPacking.packingOptions F
          (pathValue bad depth) (pathValue_nonneg bad depth) qs) F b := by
  unfold options
  simp only [delayed_eq]
  exact cheap_bound (zero_lt_one.trans_le (farWeight_one_le hB))
    (endpoint F (pathValue bad depth) (pathValue_nonneg bad depth))
    (coarseValue bad depth) (qs.filter (fun q => 1 ≤ cost F q))
    (fun q _ => pathValue_le_coarse bad depth q) F b

def rootBound (F : Finset ℕ) (b : ℕ) (qs : List ℕ)
    (bad : ℕ → List ℕ) (depth B : ℕ) (hB : 2 ≤ B) : ℚ :=
  prunedBound (farWeight B) (options F bad depth B hB qs) F b *
    pureBound F qs bad depth B

theorem rootBound_eq (F : Finset ℕ) (b : ℕ) (qs : List ℕ)
    (bad : ℕ → List ℕ) (depth B : ℕ) (hB : 2 ≤ B) :
    rootBound F b qs bad depth B hB =
      Erdos1052EndpointCachedRootCutoff.rootBound F b qs bad depth B := by
  unfold rootBound Erdos1052EndpointCachedRootCutoff.rootBound
  rw [options_bound_eq]

def upper (X Y : List ℕ) (lo B depth : ℕ) (hB : 2 ≤ B) : ℚ :=
  rootBound (Erdos1052Sole3FiveOddCertificate.opens X).toFinset
    (Erdos1052Sole3FiveOddCertificate.ledgerLeft X)
    (Erdos1052EndpointCachedContextCutoff.qs X Y lo B)
    (Erdos1052EndpointCachedContextCutoff.mask X Y lo) depth B hB

theorem upper_eq (X Y : List ℕ) (lo B depth : ℕ) (hB : 2 ≤ B) :
    upper X Y lo B depth hB = Erdos1052EndpointCachedContextCutoff.upper X Y lo B depth := by
  unfold upper Erdos1052EndpointCachedContextCutoff.upper
  exact rootBound_eq _ _ _ _ _ _ _

def cutoffCheck (depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  if hB : 4 ≤ B then
    decide (Erdos1052EndpointCachedContextCutoff.prefixRatio X *
      upper X Y (max N (last + 1)) B depth (by omega) <
        Erdos1052EndpointCachedContextCutoff.lower)
  else false

theorem cutoffCheck_eq (depth : ℕ) (X Y : List ℕ) (N B last : ℕ) :
    cutoffCheck depth X Y N B last =
      Erdos1052EndpointCachedContextCutoff.cutoffCheck depth X Y N B last := by
  unfold cutoffCheck
  split_ifs with hB
  · rw [upper_eq]
    simp only [Erdos1052EndpointCachedContextCutoff.cutoffCheck, decide_eq_true hB, Bool.true_and]
  · simp only [Erdos1052EndpointCachedContextCutoff.cutoffCheck, decide_eq_false hB, Bool.false_and]

theorem cutoff_sound {P : Finset ℕ} {m : ℕ}
    (C : Erdos1052Sole3FiveOddCertificate.Ctx P m)
    {depth : ℕ} {X Y : List ℕ} {N B last : ℕ}
    (h : Erdos1052Sole3FiveOddCertificate.St P X Y N) (h3 : 3 ∉ P)
    (hc : cutoffCheck depth X Y N B last = true)
    (hall : ∀ p ∈ P, p ∉ X → last < p) : False :=
  Erdos1052EndpointCachedContextCutoff.cutoff_sound C h h3
    (by simpa only [cutoffCheck_eq] using hc) hall

def window (depth : ℕ) (X Y : List ℕ) (N : ℕ) : ℕ → ℕ → ℕ
  | 0, B => B
  | fuel + 1, B =>
      if cutoffCheck depth X Y N B B then B else window depth X Y N fuel (2 * B)

theorem window_eq (depth : ℕ) (X Y : List ℕ) (N fuel B : ℕ) :
    window depth X Y N fuel B =
      Erdos1052EndpointCachedComputedGuide.window depth X Y N fuel B := by
  induction fuel generalizing B with
  | zero => rfl
  | succ fuel ih =>
      simp only [window, Erdos1052EndpointCachedComputedGuide.window, cutoffCheck_eq]
      split_ifs
      · rfl
      · exact ih _

def cutoff (depth : ℕ) (X Y : List ℕ) (N B : ℕ) : List ℕ → ℕ
  | [] => B
  | q :: qs =>
      if cutoffCheck depth X Y N B q then q else cutoff depth X Y N B qs

theorem cutoff_eq (depth : ℕ) (X Y : List ℕ) (N B : ℕ) (points : List ℕ) :
    cutoff depth X Y N B points =
      Erdos1052EndpointCachedComputedGuide.cutoff depth X Y N B points := by
  induction points with
  | nil => rfl
  | cons q qs ih =>
      simp only [cutoff, Erdos1052EndpointCachedComputedGuide.cutoff, cutoffCheck_eq]
      split_ifs
      · rfl
      · exact ih

def node (depth : ℕ) (_index : ℕ) (X Y : List ℕ) (N : ℕ) :
    Erdos1052EndpointCachedPrefix.Node :=
  let B := window depth X Y N 6 N
  let points := (Erdos1052EndpointCachedContextCutoff.qs X Y N B).mergeSort
    (fun a b => Nat.ble a b)
  let last := cutoff depth X Y N B ((N - 1) :: points)
  ⟨B, last, List.replicate (Erdos1052EndpointCachedPrefix.candidates X Y N B last).length 0⟩

theorem node_eq (depth index : ℕ) (X Y : List ℕ) (N : ℕ) :
    node depth index X Y N = Erdos1052EndpointCachedComputedGuide.node depth index X Y N := by
  simp only [node, Erdos1052EndpointCachedComputedGuide.node, window_eq, cutoff_eq]

def check (depth : ℕ) (holes : List (List ℕ × List ℕ × ℕ))
    (fuel index : ℕ) (X Y : List ℕ) (N : ℕ) : Bool :=
  Erdos1052EndpointCachedRaisedPrefix.check (node depth) (cutoffCheck depth)
    holes fuel index X Y N

theorem check_eq (depth : ℕ) (holes : List (List ℕ × List ℕ × ℕ))
    (fuel index : ℕ) (X Y : List ℕ) (N : ℕ) :
    check depth holes fuel index X Y N =
      Erdos1052EndpointCachedCompleteChecker.check
        (Erdos1052EndpointCachedComputedGuide.node depth) depth holes fuel index X Y N := by
  have hn : node depth = Erdos1052EndpointCachedComputedGuide.node depth := by
    funext i X Y N
    exact node_eq depth i X Y N
  have hc : cutoffCheck depth = Erdos1052EndpointCachedContextCutoff.cutoffCheck depth := by
    funext X Y N B last
    exact cutoffCheck_eq depth X Y N B last
  unfold check Erdos1052EndpointCachedCompleteChecker.check
  rw [hn, hc]

end Erdos1052EndpointCachedCheapCutoff

/- BEGIN EndpointCachedCheapCheckpointCheckerUnchecked.lean -/
/-! Arbitrary-depth, previously proved endpoint checkpoints. Cheap numerical
keys precede full prefix equality; accepting a key collision still requires
the entire state equality. This permits postorder chunks of bounded size
without storing an exponentially wide common-depth frontier. -/
namespace Erdos1052EndpointCachedCheapCheckpointChecker
open Erdos1052Sole3FiveOddCertificate (Ctx St)
open Erdos1052EndpointCachedPrefix
open Erdos1052EndpointAbundanceFloor (floor raised_state known_lt)

def holeMatch (X Y : List ℕ) (N : ℕ) (hole : List ℕ × List ℕ × ℕ) : Bool :=
  (N == hole.2.2) && (X.length == hole.1.length) && decide ((X,Y,N) = hole)

def hits (holes : List (List ℕ × List ℕ × ℕ)) (X Y : List ℕ) (N : ℕ) : Bool :=
  holes.any (holeMatch X Y N)

theorem hits_sound {holes : List (List ℕ × List ℕ × ℕ)} {X Y : List ℕ} {N : ℕ}
    (h : hits holes X Y N = true) : (X,Y,N) ∈ holes := by
  simp only [hits, List.any_eq_true, holeMatch, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hole, hh, he⟩ := h
  rw [he.2]
  exact hh

def check (nodes : ℕ → List ℕ → List ℕ → ℕ → Node) (depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, X, Y, N => hits holes X Y N
  | fuel + 1, i, X, Y, N =>
      if hits holes X Y N then true else
      let lo := floor X N
      let node := nodes i X Y lo
      Nat.ble node.cutoff node.window &&
        Erdos1052EndpointCachedCheapCutoff.cutoffCheck depth X Y lo node.window node.cutoff &&
        allChildren (fun q j => check nodes depth holes fuel j (q :: X) Y (q + 1))
          (candidates X Y lo node.window node.cutoff) node.children

theorem sound {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (h3 : 3 ∉ P)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node) (depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False) :
    ∀ fuel i X Y N, St P X Y N → (∀ x ∈ X, x < N) →
      check nodes depth holes fuel i X Y N = true → False := by
  intro fuel
  induction fuel with
  | zero =>
      intro i X Y N h hX hc
      exact hholes X Y N (hits_sound hc) h
  | succ fuel ih =>
      intro i X Y N h hX hc
      by_cases hh : hits holes X Y N = true
      · exact hholes X Y N (hits_sound hh) h
      · let lo := floor X N
        have hl : St P X Y lo := raised_state C h
        simp only [check, if_neg hh, Bool.and_eq_true, Nat.ble_eq] at hc
        obtain ⟨⟨hcutB, hcut⟩, hchildren⟩ := hc
        have hex : ∃ p ∈ P, p ∉ X ∧ p ≤ (nodes i X Y lo).cutoff := by
          by_contra hn
          apply Erdos1052EndpointCachedCheapCutoff.cutoff_sound C hl h3 hcut
          intro p hp hpX
          by_contra hpgt
          exact hn ⟨p, hp, hpX, by dsimp only [lo] at *; omega⟩
        obtain ⟨p, hp, hpX, hplast⟩ := hex
        obtain ⟨q, hq⟩ := exists_next ⟨p, hp, hpX⟩
        have hqlast := le_trans (hq.2.2 p hp hpX) hplast
        have hqc := next_candidate C hl hq (le_trans hqlast hcutB) hqlast
        obtain ⟨j, hj⟩ := allChildren_sound _ _ hchildren q hqc
        exact ih j (q :: X) Y (q + 1) (next_incl h hq) (next_known_lt h hX hq) hj

theorem root_contradiction {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (h3 : 3 ∉ P) (Y : List ℕ) (hY : ∀ y ∈ Y, y ∉ P)
    (nodes : ℕ → List ℕ → List ℕ → ℕ → Node) (depth fuel index : ℕ)
    (hc : check nodes depth [] fuel index [] Y 5 = true) : False := by
  have h : St P [] Y 5 := by
    refine ⟨by simp, by simp, hY, ?_⟩
    intro p hp hp5
    have hpp := (C.hP p hp).1
    have hp2 := (C.hP p hp).2
    have hp3 : p ≠ 3 := fun he => h3 (he ▸ hp)
    interval_cases p <;> first | exact (hp2 rfl).elim | exact (hp3 rfl).elim | norm_num at hpp
  exact sound C h3 nodes depth [] (by simp) fuel index [] Y 5 h (by simp) hc

end Erdos1052EndpointCachedCheapCheckpointChecker

namespace Erdos1052EndpointCachedCheapProfiles
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option profiler true in
theorem seven_closed :
    Erdos1052EndpointCachedCheapCheckpointChecker.check
      (Erdos1052EndpointCachedCheapCutoff.node 3) 3 [] 2 0
      [7] [3,23,137,547] 8 = true := by decide +kernel
end Erdos1052EndpointCachedCheapProfiles

#print axioms EndpointPacking.cheap_bound
#print axioms Erdos1052EndpointCachedCheapCutoff.rootBound_eq
#print axioms Erdos1052EndpointCachedCheapCutoff.cutoffCheck_eq
#print axioms Erdos1052EndpointCachedCheapCutoff.cutoff_sound
#print axioms Erdos1052EndpointCachedCheapCheckpointChecker.sound
#print axioms Erdos1052EndpointCachedCheapCheckpointChecker.root_contradiction
#print axioms Erdos1052EndpointCachedCheapProfiles.seven_closed


/- V44 supplies each saved window, cutoff, and child index directly to the
unchanged accepted arbitrary-node checker. No sorting, window search, or
failed-cutoff scan runs during these checks. This is a local performance
diagnostic; only the named kernel theorems below claim successful checks. -/

/- Exact arithmetic guidance for the same 532-state diagnostic subtree.
Every window, cutoff and child index is untrusted input to the unchanged
accepted arbitrary-node checker. No window or cutoff search runs here. -/
namespace Erdos1052EndpointLiteral532
open Erdos1052EndpointCachedPrefix (Node)

inductive GuideTree where
  | nil
  | node (key : ℕ) (value : Node) (left right : GuideTree)

def lookup (i : ℕ) : GuideTree → Node
  | .nil => ⟨0,0,[]⟩
  | .node key value left right =>
      if Nat.beq i key then value else
      if Nat.blt i key then lookup i left else lookup i right

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def data : GuideTree := (.node 266 ⟨1066445088,81001471,[267]⟩ (.node 133 ⟨4898422784,306151423,[]⟩ (.node 66 ⟨8387584,1048447,[]⟩ (.node 33 ⟨8387584,2096893,[34,36]⟩ (.node 16 ⟨17216624,2096893,[17]⟩ (.node 8 ⟨6427984,1048573,[9,13]⟩ (.node 4 ⟨16777184,2096893,[5]⟩ (.node 2 ⟨6291456,1048447,[3,8]⟩ (.node 1 ⟨4194304,1048447,[2,14,20,28,38,66,67,75]⟩ (.node 0 ⟨2410832,786431,[1,78,79,367,368,385,386,387,390,397,481,526]⟩ .nil .nil) .nil) (.node 3 ⟨8387584,1048573,[4]⟩ .nil .nil)) (.node 6 ⟨21839872,5062591,[7]⟩ (.node 5 ⟨16775152,2729983,[6]⟩ .nil .nil) (.node 7 ⟨40500736,5062591,[]⟩ .nil .nil))) (.node 12 ⟨33550304,2096893,[]⟩ (.node 10 ⟨52326336,5062591,[11]⟩ (.node 9 ⟨16775168,2096893,[10,12]⟩ .nil .nil) (.node 11 ⟨147811296,9238205,[]⟩ .nil .nil)) (.node 14 ⟨8454144,1048447,[15]⟩ (.node 13 ⟨16777184,1048573,[]⟩ .nil .nil) (.node 15 ⟨8387584,2096893,[16,19]⟩ .nil .nil)))) (.node 25 ⟨54097728,5062591,[26]⟩ (.node 21 ⟨8387584,1048573,[22]⟩ (.node 19 ⟨16775152,2096893,[]⟩ (.node 18 ⟨81001472,5062591,[]⟩ (.node 17 ⟨35363952,5062591,[18]⟩ .nil .nil) .nil) (.node 20 ⟨6242304,1048447,[21,23]⟩ .nil .nil)) (.node 23 ⟨6427984,1048573,[24,27]⟩ (.node 22 ⟨16777184,1048573,[]⟩ .nil .nil) (.node 24 ⟨16775168,1048573,[25]⟩ .nil .nil))) (.node 29 ⟨8387584,1048573,[30]⟩ (.node 27 ⟨16777184,1048573,[]⟩ (.node 26 ⟨162876768,10179797,[]⟩ .nil .nil) (.node 28 ⟨6047232,1048447,[29,32]⟩ .nil .nil)) (.node 31 ⟨16775152,2096893,[]⟩ (.node 30 ⟨8388592,2096893,[31]⟩ .nil .nil) (.node 32 ⟨6427984,1048573,[33,37]⟩ .nil .nil))))) (.node 50 ⟨16775152,5062591,[51,53,54]⟩ (.node 42 ⟨324005888,22368223,[43]⟩ (.node 38 ⟨5592064,1048447,[39,48,55]⟩ (.node 36 ⟨16775152,2096893,[]⟩ (.node 35 ⟨281232160,17577009,[]⟩ (.node 34 ⟨62888192,5062591,[35]⟩ .nil .nil) .nil) (.node 37 ⟨8388592,1048573,[]⟩ .nil .nil)) (.node 40 ⟨16775168,2096893,[41,47]⟩ (.node 39 ⟨12582912,1048447,[40]⟩ .nil .nil) (.node 41 ⟨133631168,22368223,[42,46]⟩ .nil .nil))) (.node 46 ⟨357891584,22368223,[]⟩ (.node 44 ⟨1559346320,306151423,[45]⟩ (.node 43 ⟨623916768,65003713,[44]⟩ .nil .nil) (.node 45 ⟨2449211392,306151423,[]⟩ .nil .nil)) (.node 48 ⟨8387584,1048573,[49]⟩ (.node 47 ⟨33550304,2096893,[]⟩ .nil .nil) (.node 49 ⟨16777184,2096893,[50]⟩ .nil .nil)))) (.node 58 ⟨202905360,22368223,[59]⟩ (.node 54 ⟨20250368,5062591,[]⟩ (.node 52 ⟨40500736,5062591,[]⟩ (.node 51 ⟨24379392,5062591,[52]⟩ .nil .nil) (.node 53 ⟨28701696,3587711,[]⟩ .nil .nil)) (.node 56 ⟨16775168,2096893,[57,61]⟩ (.node 55 ⟨7175424,1048573,[56,65]⟩ .nil .nil) (.node 57 ⟨57890928,5062591,[58]⟩ .nil .nil))) (.node 62 ⟨40500736,5062591,[]⟩ (.node 60 ⟨1040059424,65003713,[]⟩ (.node 59 ⟨468545648,65003713,[60]⟩ .nil .nil) (.node 61 ⟨16775152,5062591,[62,63]⟩ .nil .nil)) (.node 64 ⟨81001472,5062591,[]⟩ (.node 63 ⟨28701664,5062591,[64]⟩ .nil .nil) (.node 65 ⟨16777184,1048573,[]⟩ .nil .nil)))))) (.node 100 ⟨68845276208,4302829762,[]⟩ (.node 83 ⟨260045824,32505727,[]⟩ (.node 75 ⟨6427984,1048447,[76]⟩ (.node 71 ⟨14350832,3587707,[]⟩ (.node 69 ⟨8388592,3587707,[70,71,72]⟩ (.node 68 ⟨8387584,1048573,[69]⟩ (.node 67 ⟨7175424,1048447,[68]⟩ .nil .nil) .nil) (.node 70 ⟨10919936,2729983,[]⟩ .nil .nil)) (.node 73 ⟨21839872,3587707,[74]⟩ (.node 72 ⟨16775152,2729983,[73]⟩ .nil .nil) (.node 74 ⟨28701664,3587707,[]⟩ .nil .nil))) (.node 79 ⟨5928208,1048447,[80,186,209,210,224,268,270,321,357]⟩ (.node 77 ⟨16777184,1048573,[]⟩ (.node 76 ⟨8387584,1048573,[77]⟩ .nil .nil) (.node 78 ⟨3145728,786431,[]⟩ .nil .nil)) (.node 81 ⟨50835520,8388091,[82,87,142]⟩ (.node 80 ⟨40424096,4820987,[81,147,158,164,169]⟩ .nil .nil) (.node 82 ⟨136503312,32505727,[83,84]⟩ .nil .nil)))) (.node 92 ⟨520091584,65011447,[]⟩ (.node 88 ⟨162002944,20250367,[]⟩ (.node 86 ⟨575449408,35965587,[]⟩ (.node 85 ⟨596020768,37251297,[]⟩ (.node 84 ⟨277736736,33552367,[85,86]⟩ .nil .nil) .nil) (.node 87 ⟨65011456,20250367,[88,89,93,136]⟩ .nil .nil)) (.node 90 ⟨162002944,33552367,[91]⟩ (.node 89 ⟨134217472,20250367,[90]⟩ .nil .nil) (.node 91 ⟨268418944,65011447,[92]⟩ .nil .nil))) (.node 96 ⟨4898422784,306151423,[]⟩ (.node 94 ⟨693034512,65011447,[95]⟩ (.node 93 ⟨220784992,65011447,[94,108,130,134]⟩ .nil .nil) (.node 95 ⟨2076582496,306151423,[96,97]⟩ .nil .nil)) (.node 98 ⟨22437567520,2147483647,[99,100,101]⟩ (.node 97 ⟨4294702592,612228103,[98,102]⟩ .nil .nil) (.node 99 ⟨64665148688,4041571792,[]⟩ .nil .nil))))) (.node 117 ⟨120588157968,7536759872,[]⟩ (.node 109 ⟨30859526048,2592047071,[110,117]⟩ (.node 105 ⟨8589405152,2147483647,[106]⟩ (.node 103 ⟨8589934592,2147483647,[]⟩ (.node 102 ⟨4897824832,2147483647,[103,104,107]⟩ (.node 101 ⟨64672650992,4042040686,[]⟩ .nil .nil) .nil) (.node 104 ⟨8321465216,2147351287,[105]⟩ .nil .nil)) (.node 107 ⟨8589405152,2147351287,[]⟩ (.node 106 ⟨17179869184,2147483647,[]⟩ .nil .nil) (.node 108 ⟨1243787552,268418911,[109,118,129]⟩ .nil .nil))) (.node 113 ⟨1130569556192,266286891007,[114,115]⟩ (.node 111 ⟨549721931776,68715241471,[]⟩ (.node 110 ⟨302931692672,68715241471,[111,112]⟩ .nil .nil) (.node 112 ⟨663564050432,68715241471,[113]⟩ .nil .nil)) (.node 115 ⟨2327017914192,266286891007,[116]⟩ (.node 114 ⟨2130295128064,266286891007,[]⟩ .nil .nil) (.node 116 ⟨5127540168000,320471260499,[]⟩ .nil .nil)))) (.node 125 ⟨49438101728,8321465311,[126]⟩ (.node 121 ⟨7895077520,2147351287,[122,127]⟩ (.node 119 ⟨2449211392,306151423,[]⟩ (.node 118 ⟨2080366336,306151423,[119,120]⟩ .nil .nil) (.node 120 ⟨4294702592,306151423,[121]⟩ .nil .nil)) (.node 123 ⟨34359738368,2147483647,[]⟩ (.node 122 ⟨10368188416,2147483647,[123,124]⟩ .nil .nil) (.node 124 ⟨17178810304,2147483647,[125]⟩ .nil .nil))) (.node 129 ⟨2147351296,268418911,[]⟩ (.node 127 ⟨8589405152,2147483647,[128]⟩ (.node 126 ⟨133143444992,8321465311,[]⟩ .nil .nil) (.node 128 ⟨17179869184,2147483647,[]⟩ .nil .nil)) (.node 131 ⟨2449211392,306151423,[]⟩ (.node 130 ⟨1462380304,306151423,[131,132]⟩ .nil .nil) (.node 132 ⟨2147351296,306151423,[133]⟩ .nil .nil))))))) (.node 200 ⟨87512080,8126431,[201]⟩ (.node 167 ⟨134217472,22368253,[168]⟩ (.node 150 ⟨178946048,22368253,[151,153,154]⟩ (.node 142 ⟨67104736,20250367,[143,144]⟩ (.node 138 ⟨268418944,33552367,[]⟩ (.node 136 ⟨130022896,20250367,[137,139]⟩ (.node 135 ⟨324005888,81001471,[]⟩ (.node 134 ⟨260045792,81001471,[135]⟩ .nil .nil) .nil) (.node 137 ⟨162002944,33552367,[138]⟩ .nil .nil)) (.node 140 ⟨755746640,47234164,[]⟩ (.node 139 ⟨268434944,33552367,[140,141]⟩ .nil .nil) (.node 141 ⟨536837888,33552367,[]⟩ .nil .nil))) (.node 146 ⟨260045824,32505727,[]⟩ (.node 144 ⟨134217472,20250367,[145]⟩ (.node 143 ⟨162002944,20250367,[]⟩ .nil .nil) (.node 145 ⟨162002944,32505727,[146]⟩ .nil .nil)) (.node 148 ⟨81001472,8126431,[149]⟩ (.node 147 ⟨28701696,8126431,[148,157]⟩ .nil .nil) (.node 149 ⟨130022912,16252861,[150,155]⟩ .nil .nil)))) (.node 159 ⟨40500736,8126431,[160]⟩ (.node 155 ⟨130022896,16777183,[156]⟩ (.node 153 ⟨386892672,24180791,[]⟩ (.node 152 ⟨520091584,65011447,[]⟩ (.node 151 ⟨369702800,65011447,[152]⟩ .nil .nil) .nil) (.node 154 ⟨357892064,22368253,[]⟩ .nil .nil)) (.node 157 ⟨65011456,8126431,[]⟩ (.node 156 ⟨268434944,16777183,[]⟩ .nil .nil) (.node 158 ⟨38567904,5062591,[159]⟩ .nil .nil))) (.node 163 ⟨154271584,19283947,[]⟩ (.node 161 ⟨65011448,19283947,[162,163]⟩ (.node 160 ⟨65011456,16252861,[161]⟩ .nil .nil) (.node 162 ⟨134217472,16777183,[]⟩ .nil .nil)) (.node 165 ⟨81001472,11184127,[166]⟩ (.node 164 ⟨48758592,5062591,[165]⟩ .nil .nil) (.node 166 ⟨89473024,16777183,[167]⟩ .nil .nil))))) (.node 184 ⟨260045792,16252861,[]⟩ (.node 176 ⟨841500032,201326143,[177,178]⟩ (.node 172 ⟨251099024,22368253,[173,176]⟩ (.node 170 ⟨81001472,8126431,[171]⟩ (.node 169 ⟨50331552,8126431,[170,185]⟩ (.node 168 ⟨178946032,22368253,[]⟩ .nil .nil) .nil) (.node 171 ⟨130022912,16252861,[172,181,184]⟩ .nil .nil)) (.node 174 ⟨28628812048,2147483647,[175]⟩ (.node 173 ⟨7298418784,612228103,[174]⟩ .nil .nil) (.node 175 ⟨171643891120,10727743194,[]⟩ .nil .nil))) (.node 180 ⟨9795649664,612228103,[]⟩ (.node 178 ⟨4405578608,612228103,[179,180]⟩ (.node 177 ⟨1610609152,201326143,[]⟩ .nil .nil) (.node 179 ⟨43787444896,2736715305,[]⟩ .nil .nil)) (.node 182 ⟨1157759536,201326143,[183]⟩ (.node 181 ⟨212349664,16252861,[182]⟩ .nil .nil) (.node 183 ⟨1610609152,201326143,[]⟩ .nil .nil)))) (.node 192 ⟨846630352,65011447,[193]⟩ (.node 188 ⟨81001472,8126431,[189]⟩ (.node 186 ⟨12582912,1048447,[187,200]⟩ (.node 185 ⟨65011456,8126431,[]⟩ .nil .nil) (.node 187 ⟨33783808,8126431,[188,199]⟩ .nil .nil)) (.node 190 ⟨251553872,22368253,[191,192]⟩ (.node 189 ⟨130022912,16252861,[190,196,198]⟩ .nil .nil) (.node 191 ⟨7703274880,481454679,[]⟩ .nil .nil))) (.node 196 ⟨212674880,16252861,[197]⟩ (.node 194 ⟨63952787120,8588877823,[195]⟩ (.node 193 ⟨4549924240,306151423,[194]⟩ .nil .nil) (.node 195 ⟨137422045184,8588877823,[]⟩ .nil .nil)) (.node 198 ⟨260045792,16252861,[]⟩ (.node 197 ⟨1167493040,72968314,[]⟩ .nil .nil) (.node 199 ⟨65011456,8126431,[]⟩ .nil .nil)))))) (.node 233 ⟨278596560,32505727,[234]⟩ (.node 217 ⟨65011456,8126431,[]⟩ (.node 209 ⟨19841456,1240090,[]⟩ (.node 205 ⟨4160732672,260045791,[]⟩ (.node 203 ⟨3265411808,260045791,[204]⟩ (.node 202 ⟨1539227408,260045791,[203,205]⟩ (.node 201 ⟨267663072,65011447,[202,206,208]⟩ .nil .nil) .nil) (.node 204 ⟨9699866144,606241633,[]⟩ .nil .nil)) (.node 207 ⟨1040183168,65011447,[]⟩ (.node 206 ⟨321474592,65011447,[207]⟩ .nil .nil) (.node 208 ⟨520091584,65011447,[]⟩ .nil .nil))) (.node 213 ⟨130022912,16252861,[214,216]⟩ (.node 211 ⟨34513456,8126431,[212,217]⟩ (.node 210 ⟨12484608,1048447,[211,218]⟩ .nil .nil) (.node 212 ⟨81001472,8126431,[213]⟩ .nil .nil)) (.node 215 ⟨4333416320,270838519,[]⟩ (.node 214 ⟨245324032,16252861,[215]⟩ .nil .nil) (.node 216 ⟨260045792,16252861,[]⟩ .nil .nil)))) (.node 225 ⟨50863664,8126431,[226,229,235,245]⟩ (.node 221 ⟨520091584,81001471,[222]⟩ (.node 219 ⟨321515600,65011447,[220,221]⟩ (.node 218 ⟨92582128,8126431,[219]⟩ .nil .nil) (.node 220 ⟨41831844192,2614490261,[]⟩ .nil .nil)) (.node 223 ⟨1296023536,162002941,[]⟩ (.node 222 ⟨648011776,162002941,[223]⟩ .nil .nil) (.node 224 ⟨12614736,1048447,[225,259]⟩ .nil .nil))) (.node 229 ⟨136706464,22368223,[230,231,233]⟩ (.node 227 ⟨648011776,81001471,[]⟩ (.node 226 ⟨446463856,81001471,[227,228]⟩ .nil .nil) (.node 228 ⟨3153729536,197108095,[]⟩ .nil .nil)) (.node 231 ⟨178945792,32505727,[232]⟩ (.node 230 ⟨457113360,28569584,[]⟩ .nil .nil) (.node 232 ⟨520091648,32505727,[]⟩ .nil .nil))))) (.node 250 ⟨648011776,162002941,[251]⟩ (.node 242 ⟨178945792,22368223,[]⟩ (.node 238 ⟨134209344,16776167,[]⟩ (.node 236 ⟨162002944,20250367,[]⟩ (.node 235 ⟨65011456,22368223,[236,237,238,239]⟩ (.node 234 ⟨599994608,37499662,[]⟩ .nil .nil) .nil) (.node 237 ⟨89472896,22368223,[]⟩ .nil .nil)) (.node 240 ⟨162002944,22368223,[241]⟩ (.node 239 ⟨130022896,22368223,[240,242,243]⟩ .nil .nil) (.node 241 ⟨445739408,27858712,[]⟩ .nil .nil))) (.node 246 ⟨162002944,22368223,[247]⟩ (.node 244 ⟨762147184,47634198,[]⟩ (.node 243 ⟨268418688,20250367,[244]⟩ .nil .nil) (.node 245 ⟨102827040,20250367,[246,249]⟩ .nil .nil)) (.node 248 ⟨520338992,32521186,[]⟩ (.node 247 ⟨178945792,32505727,[248]⟩ .nil .nil) (.node 249 ⟨491614160,81001471,[250,252]⟩ .nil .nil)))) (.node 258 ⟨72731043472,4545690216,[]⟩ (.node 254 ⟨10308415392,2147483647,[255,256]⟩ (.node 252 ⟨1040183168,81001471,[253]⟩ (.node 251 ⟨1296023536,162002941,[]⟩ .nil .nil) (.node 253 ⟨3320544096,306151423,[254]⟩ .nil .nil)) (.node 256 ⟨16642930432,2147483647,[257]⟩ (.node 255 ⟨17179869184,2147483647,[]⟩ .nil .nil) (.node 257 ⟨34359738368,2592047071,[258]⟩ .nil .nil))) (.node 262 ⟨559668352,34979271,[]⟩ (.node 260 ⟨162002944,22368223,[261]⟩ (.node 259 ⟨104275104,20250367,[260,263]⟩ .nil .nil) (.node 261 ⟨178945792,32505727,[262]⟩ .nil .nil)) (.node 264 ⟨648011776,162002941,[265]⟩ (.node 263 ⟨526575216,81001471,[264,266]⟩ .nil .nil) (.node 265 ⟨1296023536,162002941,[]⟩ .nil .nil)))))))) (.node 399 ⟨31727056,5062591,[400,403]⟩ (.node 333 ⟨53873330976,3367083185,[]⟩ (.node 300 ⟨2322597936,162002941,[301]⟩ (.node 283 ⟨65011456,16252861,[284,293]⟩ (.node 275 ⟨103901456,11184127,[276,280]⟩ (.node 271 ⟨25386800,5062591,[272,274,294]⟩ (.node 269 ⟨16775152,2096893,[]⟩ (.node 268 ⟨8387584,2096893,[269]⟩ (.node 267 ⟨6020329456,376270590,[]⟩ .nil .nil) .nil) (.node 270 ⟨14350848,1048447,[271]⟩ .nil .nil)) (.node 273 ⟨65011456,8126431,[]⟩ (.node 272 ⟨40500736,8126431,[273]⟩ .nil .nil) (.node 274 ⟨57403328,8126431,[275,283]⟩ .nil .nil))) (.node 279 ⟨1836905984,114806623,[]⟩ (.node 277 ⟨520091648,32505727,[]⟩ (.node 276 ⟨247756128,32505727,[277,278]⟩ .nil .nil) (.node 278 ⟨805095584,114806623,[279]⟩ .nil .nil)) (.node 281 ⟨1040183168,114806623,[282]⟩ (.node 280 ⟨517183088,65011447,[281]⟩ .nil .nil) (.node 282 ⟨2337604208,146100262,[]⟩ .nil .nil)))) (.node 292 ⟨2862581616,178911350,[]⟩ (.node 288 ⟨568540416,35533775,[]⟩ (.node 286 ⟨357892064,22368253,[]⟩ (.node 285 ⟨162002944,22368253,[286]⟩ (.node 284 ⟨89473024,20250367,[285,287]⟩ .nil .nil) .nil) (.node 287 ⟨260045792,22368253,[288,289]⟩ .nil .nil)) (.node 290 ⟨648011776,114806623,[291]⟩ (.node 289 ⟨487539680,81001471,[290]⟩ .nil .nil) (.node 291 ⟨1836905984,162002941,[292]⟩ .nil .nil))) (.node 296 ⟨1099000000,68687499,[]⟩ (.node 294 ⟨104334480,20250367,[295,303,304]⟩ (.node 293 ⟨130022896,16252861,[]⟩ .nil .nil) (.node 295 ⟨250232608,32505727,[296,297,299]⟩ .nil .nil)) (.node 298 ⟨648011776,81001471,[]⟩ (.node 297 ⟨520091648,81001471,[298]⟩ .nil .nil) (.node 299 ⟨831847600,81001471,[300]⟩ .nil .nil))))) (.node 317 ⟨165891012608,10368188287,[]⟩ (.node 309 ⟨6224871328,2080366303,[310,319]⟩ (.node 305 ⟨1296023552,81001471,[]⟩ (.node 303 ⟨162002944,20250367,[]⟩ (.node 302 ⟨63885291968,3992830747,[]⟩ (.node 301 ⟨22342930832,2147483647,[302]⟩ .nil .nil) .nil) (.node 304 ⟨528092976,81001471,[305,306,308]⟩ .nil .nil)) (.node 307 ⟨10211293552,638205846,[]⟩ (.node 306 ⟨2956191568,260045791,[307]⟩ .nil .nil) (.node 308 ⟨1072688816,81001471,[309]⟩ .nil .nil))) (.node 313 ⟨272696740352,33285860863,[314]⟩ (.node 311 ⟨70444412128,10368188287,[312]⟩ (.node 310 ⟨23094997280,2592047071,[311,315,316,318]⟩ .nil .nil) (.node 312 ⟨165891012608,17043546271,[313]⟩ .nil .nil)) (.node 315 ⟨55621090928,3476318182,[]⟩ (.node 314 ⟨532573773824,33285860863,[]⟩ .nil .nil) (.node 316 ⟨75433927600,10368188287,[317]⟩ .nil .nil)))) (.node 325 ⟨209667232,16252861,[326]⟩ (.node 321 ⟨12855968,1048447,[322]⟩ (.node 319 ⟨8321465216,2147483647,[320]⟩ (.node 318 ⟨52118067488,3257379217,[]⟩ .nil .nil) (.node 320 ⟨17179869184,2147483647,[]⟩ .nil .nil)) (.node 323 ⟨40500736,9641963,[324,327,328]⟩ (.node 322 ⟨31961184,8126431,[323,334,335,336,355]⟩ .nil .nil) (.node 324 ⟨130022912,9641963,[325]⟩ .nil .nil))) (.node 329 ⟨759754816,65011447,[330]⟩ (.node 327 ⟨77135712,9641963,[]⟩ (.node 326 ⟨1082267792,67641736,[]⟩ .nil .nil) (.node 328 ⟨111022704,8126431,[329]⟩ .nil .nil)) (.node 331 ⟨20574080144,2147483647,[332,333]⟩ (.node 330 ⟨2818132384,204088237,[331]⟩ .nil .nil) (.node 332 ⟨51279380368,3204961272,[]⟩ .nil .nil)))))) (.node 366 ⟨40500736,5062591,[]⟩ (.node 350 ⟨4986098556896,311631159805,[]⟩ (.node 342 ⟨636671923904,82945506271,[343]⟩ (.node 338 ⟨1407725232,204088237,[339,344,345]⟩ (.node 336 ⟨674783488,97517183,[337,338,354]⟩ (.node 335 ⟨92775184,5798448,[]⟩ (.node 334 ⟨32505728,8126431,[]⟩ .nil .nil) .nil) (.node 337 ⟨4339981872,271248866,[]⟩ .nil .nil)) (.node 340 ⟨34359738368,2592047071,[341]⟩ (.node 339 ⟨14398182224,2147483647,[340]⟩ .nil .nil) (.node 341 ⟨61587106256,4261412863,[342]⟩ .nil .nil))) (.node 346 ⟨8196360208,1234171387,[347,351]⟩ (.node 344 ⟨3265411808,204088237,[]⟩ (.node 343 ⟨1327128100352,82945506271,[]⟩ .nil .nil) (.node 345 ⟨3080995360,308542847,[346,353]⟩ .nil .nil)) (.node 348 ⟨607948008048,37996750502,[]⟩ (.node 347 ⟨214642730768,20736376447,[348,349]⟩ .nil .nil) (.node 349 ⟨1008239972576,78986968831,[350]⟩ .nil .nil)))) (.node 358 ⟨63189824,8388091,[359,361]⟩ (.node 354 ⟨1560274944,97517183,[]⟩ (.node 352 ⟨34359738368,2147483647,[]⟩ (.node 351 ⟨9873371104,2147483647,[352]⟩ .nil .nil) (.node 353 ⟨54554347792,3409646736,[]⟩ .nil .nil)) (.node 356 ⟨65011456,8126431,[]⟩ (.node 355 ⟨50325456,8126431,[356]⟩ .nil .nil) (.node 357 ⟨21915648,5062591,[358,362,364,366]⟩ .nil .nil))) (.node 362 ⟨28701696,5062591,[363]⟩ (.node 360 ⟨618384528,38649032,[]⟩ (.node 359 ⟨287366512,33552367,[360]⟩ .nil .nil) (.node 361 ⟨134209472,8388091,[]⟩ .nil .nil)) (.node 364 ⟨19283952,5062591,[365]⟩ (.node 363 ⟨81001472,5062591,[]⟩ .nil .nil) (.node 365 ⟨40500736,5062591,[]⟩ .nil .nil))))) (.node 383 ⟨60188224,5062591,[384]⟩ (.node 375 ⟨324005888,81001471,[]⟩ (.node 371 ⟨99876352,21839863,[372,374]⟩ (.node 369 ⟨28745936,5062591,[370,376,377]⟩ (.node 368 ⟨10593280,1048447,[369,383]⟩ (.node 367 ⟨4227072,528383,[]⟩ .nil .nil) .nil) (.node 370 ⟨84078704,12484543,[371]⟩ .nil .nil)) (.node 373 ⟨1064593408,66537087,[]⟩ (.node 372 ⟨324005888,21839863,[373]⟩ .nil .nil) (.node 374 ⟨174718912,81001471,[375]⟩ .nil .nil))) (.node 379 ⟨10368188416,2147483647,[380]⟩ (.node 377 ⟨200741376,39235087,[378,381,382]⟩ (.node 376 ⟨40500736,5062591,[]⟩ .nil .nil) (.node 378 ⟨8334818368,1296023551,[379]⟩ .nil .nil)) (.node 381 ⟨527657040,32978564,[]⟩ (.node 380 ⟨34359738368,2147483647,[]⟩ .nil .nil) (.node 382 ⟨313880704,39235087,[]⟩ .nil .nil)))) (.node 391 ⟨17497248,1093577,[]⟩ (.node 387 ⟨2796032,786431,[388]⟩ (.node 385 ⟨3121152,780287,[]⟩ (.node 384 ⟨234241920,14640119,[]⟩ .nil .nil) (.node 386 ⟨3023616,755903,[]⟩ .nil .nil)) (.node 389 ⟨4193792,1048447,[]⟩ (.node 388 ⟨3145728,1048447,[389]⟩ .nil .nil) (.node 390 ⟨5670176,1048507,[391,392,396]⟩ .nil .nil))) (.node 395 ⟨36581184,2286323,[]⟩ (.node 393 ⟨17500640,2097013,[394,395]⟩ (.node 392 ⟨8387584,1048507,[393]⟩ .nil .nil) (.node 394 ⟨36583472,2286466,[]⟩ .nil .nil)) (.node 397 ⟨5417312,896927,[398,476,479]⟩ (.node 396 ⟨8388064,1048507,[]⟩ .nil .nil) (.node 398 ⟨9009680,1048573,[399,408,450,469]⟩ .nil .nil))))))) (.node 466 ⟨487920816,30495050,[]⟩ (.node 433 ⟨234704064,16777183,[434]⟩ (.node 416 ⟨165981392,16777183,[417]⟩ (.node 408 ⟨19462896,3587711,[409,412,419,422]⟩ (.node 404 ⟨162002944,20250367,[]⟩ (.node 402 ⟨67108736,16777183,[]⟩ (.node 401 ⟨86676736,10834591,[]⟩ (.node 400 ⟨40500736,16777183,[401,402]⟩ .nil .nil) .nil) (.node 403 ⟨118418896,20250367,[404,405]⟩ .nil .nil)) (.node 406 ⟨612393664,86676703,[407]⟩ (.node 405 ⟨268434944,20250367,[406]⟩ .nil .nil) (.node 407 ⟨1386827264,86676703,[]⟩ .nil .nil))) (.node 412 ⟨43338368,5062591,[413,415,418]⟩ (.node 410 ⟨40500736,10834591,[411]⟩ (.node 409 ⟨28701696,5062591,[410]⟩ .nil .nil) (.node 411 ⟨43338368,10834591,[]⟩ .nil .nil)) (.node 414 ⟨134217472,16777183,[]⟩ (.node 413 ⟨91869696,16777183,[414]⟩ .nil .nil) (.node 415 ⟨81001472,6290681,[416]⟩ .nil .nil)))) (.node 425 ⟨2336804448,146050277,[]⟩ (.node 421 ⟨86676736,10834591,[]⟩ (.node 419 ⟨25165776,5062591,[420]⟩ (.node 418 ⟨118521296,7407580,[]⟩ (.node 417 ⟨434882048,27180127,[]⟩ .nil .nil) .nil) (.node 420 ⟨40500736,10834591,[421]⟩ .nil .nil)) (.node 423 ⟨240776320,20250367,[424,425]⟩ (.node 422 ⟨46352496,10834591,[423,426,436,441]⟩ .nil .nil) (.node 424 ⟨937322560,58582659,[]⟩ .nil .nil))) (.node 429 ⟨2449211392,306151423,[]⟩ (.node 427 ⟨289034768,21669181,[428]⟩ (.node 426 ⟨108361712,16777183,[427,430,432,433]⟩ .nil .nil) (.node 428 ⟨1737586864,306151423,[429]⟩ .nil .nil)) (.node 431 ⟨603373744,37710858,[]⟩ (.node 430 ⟨130015104,16777183,[431]⟩ .nil .nil) (.node 432 ⟨268434944,16777183,[]⟩ .nil .nil))))) (.node 450 ⟨24207552,3587707,[451,463]⟩ (.node 442 ⟨1296023552,162002941,[443]⟩ (.node 438 ⟨134217472,20250367,[439]⟩ (.node 436 ⟨86676736,12581357,[437]⟩ (.node 435 ⟨2449211392,306151423,[]⟩ (.node 434 ⟨1867806848,306151423,[435]⟩ .nil .nil) .nil) (.node 437 ⟨100650864,16777183,[438]⟩ .nil .nil)) (.node 440 ⟨875934416,54745900,[]⟩ (.node 439 ⟨162002944,21669181,[440]⟩ .nil .nil) (.node 441 ⟨586320400,81001471,[442]⟩ .nil .nil))) (.node 446 ⟨29782431216,2773655551,[447,449]⟩ (.node 444 ⟨2449211392,306151423,[]⟩ (.node 443 ⟨1296023536,306151423,[444,445]⟩ .nil .nil) (.node 445 ⟨4206555568,306151423,[446]⟩ .nil .nil)) (.node 448 ⟨685408058320,42838003644,[]⟩ (.node 447 ⟨223563005984,20736376447,[448]⟩ .nil .nil) (.node 449 ⟨90551800112,5659487506,[]⟩ .nil .nil)))) (.node 458 ⟨52973043888,3310815242,[]⟩ (.node 454 ⟨1227625504,114806623,[455,459,462]⟩ (.node 452 ⟨169787360,16777183,[453]⟩ (.node 451 ⟨54839072,5062591,[452,454]⟩ .nil .nil) (.node 453 ⟨462017008,28876062,[]⟩ .nil .nil)) (.node 456 ⟨72015436928,10368188287,[457]⟩ (.node 455 ⟨23261363040,2592047071,[456,458]⟩ .nil .nil) (.node 457 ⟨165891012608,10368188287,[]⟩ .nil .nil))) (.node 462 ⟨3701140528,231321282,[]⟩ (.node 460 ⟨22081932432,2147483647,[461]⟩ (.node 459 ⟨10694006368,1296023551,[460]⟩ .nil .nil) (.node 461 ⟨61796824752,3862301546,[]⟩ .nil .nil)) (.node 464 ⟨86629808,10834591,[465]⟩ (.node 463 ⟨28701664,10834591,[464,468]⟩ .nil .nil) (.node 465 ⟨173353472,21669181,[466,467]⟩ .nil .nil)))))) (.node 499 ⟨54162192,5062591,[500]⟩ (.node 483 ⟨43679744,3587711,[484,488]⟩ (.node 475 ⟨165751488,10359467,[]⟩ (.node 471 ⟨40500736,5062591,[]⟩ (.node 469 ⟨19460192,3587711,[470,472]⟩ (.node 468 ⟨43338368,10834591,[]⟩ (.node 467 ⟨346706912,21669181,[]⟩ .nil .nil) .nil) (.node 470 ⟨28701696,5062591,[471]⟩ .nil .nil)) (.node 473 ⟨91809280,5738079,[]⟩ (.node 472 ⟨43338368,5062591,[473,474]⟩ .nil .nil) (.node 474 ⟨81001472,6291437,[475]⟩ .nil .nil))) (.node 479 ⟨3587712,1048447,[480]⟩ (.node 477 ⟨8387584,2096893,[478]⟩ (.node 476 ⟨6291456,1048447,[477]⟩ .nil .nil) (.node 478 ⟨16775152,2096893,[]⟩ .nil .nil)) (.node 481 ⟨5670656,896927,[482,494,497,498,501,504,514,515,516]⟩ (.node 480 ⟨8387584,1048447,[]⟩ .nil .nil) (.node 482 ⟨35003424,2729983,[483,490]⟩ .nil .nil)))) (.node 491 ⟨81001472,8388091,[492]⟩ (.node 487 ⟨618966704,38685418,[]⟩ (.node 485 ⟨223347136,21839863,[486,487]⟩ (.node 484 ⟨59443168,5062591,[485]⟩ .nil .nil) (.node 486 ⟨1329720448,83107527,[]⟩ .nil .nil)) (.node 489 ⟨492694560,30793409,[]⟩ (.node 488 ⟨69564688,5062591,[489]⟩ .nil .nil) (.node 490 ⟨36585632,5062591,[491]⟩ .nil .nil))) (.node 495 ⟨52386640,5062591,[496]⟩ (.node 493 ⟨268434944,16777183,[]⟩ (.node 492 ⟨134209472,16777183,[493]⟩ .nil .nil) (.node 494 ⟨12582912,803497,[495]⟩ .nil .nil)) (.node 497 ⟨17223152,1076446,[]⟩ (.node 496 ⟨148293552,9268346,[]⟩ .nil .nil) (.node 498 ⟨12484608,803497,[499]⟩ .nil .nil))))) (.node 516 ⟨17506304,3587711,[517,519,523,525]⟩ (.node 508 ⟨178945792,81001471,[509,510]⟩ (.node 504 ⟨11502960,896927,[505,511]⟩ (.node 502 ⟨62975328,5062591,[503]⟩ (.node 501 ⟨12094464,803497,[502]⟩ (.node 500 ⟨163462528,10216407,[]⟩ .nil .nil) .nil) (.node 503 ⟨282983104,17686443,[]⟩ .nil .nil)) (.node 506 ⟨324005888,22368223,[507]⟩ (.node 505 ⟨134025216,22368223,[506,508]⟩ .nil .nil) (.node 507 ⟨632600416,39537525,[]⟩ .nil .nil))) (.node 512 ⟨203815216,22368223,[513]⟩ (.node 510 ⟨313880704,39235087,[]⟩ (.node 509 ⟨324005888,81001471,[]⟩ .nil .nil) (.node 511 ⟨57964768,5062591,[512]⟩ .nil .nil)) (.node 514 ⟨7175424,896927,[]⟩ (.node 513 ⟨473425984,29589123,[]⟩ .nil .nil) (.node 515 ⟨12855968,803497,[]⟩ .nil .nil)))) (.node 524 ⟨81001472,5062591,[]⟩ (.node 520 ⟨59496240,5062591,[521]⟩ (.node 518 ⟨40500736,5062591,[]⟩ (.node 517 ⟨24379392,5062591,[518]⟩ .nil .nil) (.node 519 ⟨43679744,3587711,[520]⟩ .nil .nil)) (.node 522 ⟨624770704,39048168,[]⟩ (.node 521 ⟨224098336,21839863,[522]⟩ .nil .nil) (.node 523 ⟨36605744,5062591,[524]⟩ .nil .nil))) (.node 528 ⟨162002944,22368223,[529]⟩ (.node 526 ⟨10323776,803497,[527,530]⟩ (.node 525 ⟨28701696,3587711,[]⟩ .nil .nil) (.node 527 ⟨134205184,20250367,[528]⟩ .nil .nil)) (.node 530 ⟨52414112,5062591,[531]⟩ (.node 529 ⟨636630032,39789376,[]⟩ .nil .nil) (.node 531 ⟨148513920,9282119,[]⟩ .nil .nil)))))))))

def node (index : ℕ) (_X _Y : List ℕ) (_N : ℕ) : Node := lookup index data

end Erdos1052EndpointLiteral532

namespace Erdos1052EndpointLiteral532Probes
open Erdos1052EndpointCachedCheapCutoff (cutoffCheck)
open Erdos1052EndpointCachedCheapCheckpointChecker (check)
open Erdos1052EndpointLiteral532 (node)
def X : List ℕ := [79103,9343,8191,127,103,73,43,37,31,19,13,11,7,5]
def Y : List ℕ := [3,23,137,547]
def N : ℕ := 79104
def lo : ℕ := 150677
def B : ℕ := 2410832
def last : ℕ := 786431
def childPrimes : List ℕ := [524287,786431,253951,528383,195071,780287,755903,699007,262127,338581,262111,196583]
def holes : List (List ℕ × List ℕ × ℕ) :=
  childPrimes.map (fun q => (q :: X, Y, q + 1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
set_option profiler true in
theorem node_root : (node 0 X Y lo).window = B ∧ (node 0 X Y lo).cutoff = last ∧ (node 0 X Y lo).children = [1,78,79,367,368,385,386,387,390,397,481,526] := by decide +kernel
#print axioms Erdos1052EndpointLiteral532Probes.node_root

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
set_option profiler true in
theorem cutoff_root : cutoffCheck 3 X Y lo B last = true := by decide +kernel
#print axioms Erdos1052EndpointLiteral532Probes.cutoff_root

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
set_option profiler true in
theorem one_level : check node 3 holes 1 0 X Y N = true := by decide +kernel
#print axioms Erdos1052EndpointLiteral532Probes.one_level

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
set_option profiler true in
theorem chunk532 : check node 3 [] 14 0 X Y N = true := by decide +kernel
#print axioms Erdos1052EndpointLiteral532Probes.chunk532
end Erdos1052EndpointLiteral532Probes
