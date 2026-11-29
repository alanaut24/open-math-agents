import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2
import Mathlib

/-! Eighteenth fork-only validation of reviewed research helpers, including primitive Boolean windows, integer gap tests and depth-three potentials. No problem solution is asserted.
Large search traces are omitted; four terminal profiles and three bounded window profiles are included.
The manifest records exact included files, hashes, transformations and line offsets. -/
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

/- BEGIN SourceWindowUnchecked.lean -/
/-!
Source-specific windows beyond the common search cutoff. If c is already known
and c divides q+1, then q < 2*c*N forces every other odd factor of q+1 below N.
This permits finite candidate enumeration up to L < 2*c*N, while the common
state cutoff remains N. All composite exclusions use explicit proper divisors.
-/
namespace Erdos1052SourceWindow

open scoped BigOperators

theorem other_factor_below {N L c q r : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hcN : c < N)
    (hr : r.Prime) (hr2 : r ≠ 2) (hodd : 2 ∣ q + 1)
    (hcd : c ∣ q + 1) (hrd : r ∣ q + 1)
    (hroom : L < 2 * c * N) (hqL : q < L) : r < N := by
  by_cases hrc : r = c
  · simpa [hrc] using hcN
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

def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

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


def sourceWindowOk (O F : List ℕ) (N L : ℕ) : Bool :=
  (subProds O).all (fun d => (List.range (Nat.log2 L + 1)).all (fun i =>
    decide (i = 0) || decide (d = 1) || decide (2 ^ i * d - 1 < N) ||
      decide (L ≤ 2 ^ i * d - 1) ||
      F.any (fun f => decide (1 < f) && decide (f < 2 ^ i * d - 1) &&
        (2 ^ i * d - 1) % f == 0)))

theorem source_bound {P : Finset ℕ} {X F : List ℕ} {N L p c : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (s1 : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → ∀ q ∈ P, r ∣ q + 1 → r ∈ P)
    (s3 : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → ∀ q ∈ P, ∀ q' ∈ P,
      r ∣ q + 1 → r ∣ q' + 1 → q = q')
    (s6 : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → ∀ q ∈ P, ¬ r * r ∣ q + 1)
    (hXP : ∀ x ∈ X, x ∈ P)
    (hcl : ∀ q ∈ P, q < N → q ∈ X)
    (hp : p ∈ P) (hpX : p ∉ X) (hp3 : ¬ 3 ∣ p + 1)
    (hcO : c ∈ opens X) (hcd : c ∣ p + 1)
    (hroom : L < 2 * c * N)
    (hcheck : sourceWindowOk (opens X) F N L = true) : L ≤ p := by
  by_contra hpL
  have hpL' : p < L := by omega
  have hpN : N ≤ p := by
    by_contra hlt
    exact hpX (hcl p hp (by omega))
  have hcX : c ∈ X := (List.mem_filter.mp hcO).1
  have hc := (hP c (hXP c hcX)).1
  have hc2 := (hP c (hXP c hcX)).2
  have hpp := (hP p hp).1
  have hp2 := (hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  have htwo : 2 ∣ p + 1 := ⟨(p + 1) / 2, by omega⟩
  obtain ⟨i, d, hd2, hid⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (n := p + 1) (by omega) 2 (by norm_num)
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hid
    omega
  have hdvd : d ∣ p + 1 := ⟨2 ^ i, by rw [hid]; ring⟩
  have hprime : ∀ r, r.Prime → r ∣ d → r ≠ 2 ∧ r ≠ 3 := by
    intro r hr hrd
    exact ⟨fun h2 => hd2 (h2 ▸ hrd), fun h3 => hp3 ((h3 ▸ hrd).trans hdvd)⟩
  have hopen : ∀ r, r.Prime → r ∣ d → r ∈ opens X := by
    intro r hr hrd
    obtain ⟨hr2, hr3⟩ := hprime r hr hrd
    have hrp : r ∣ p + 1 := hrd.trans hdvd
    have hrP : r ∈ P := s1 r hr hr2 hr3 p hp hrp
    have hrX : r ∈ X := by
      by_cases hrc : r = c
      · simpa [hrc] using hcX
      · have hrN : r < N := other_factor_below_of_ne hc hc2 hrc
          hr hr2 htwo hcd hrp hroom hpL'
        exact hcl r hrP hrN
    refine mem_opens hrX fun x hx hrx => ?_
    have hpx := s3 r hr hr2 hr3 p hp x (hXP x hx) hrp hrx
    exact hpX (hpx.symm ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun r hr hrr => by
      obtain ⟨hr2, hr3⟩ := hprime r hr ((Dvd.intro r rfl : r ∣ r * r).trans hrr)
      exact s6 r hr hr2 hr3 p hp (hrr.trans hdvd))
    (fun r hr hrd => List.dvd_prod (hopen r hr hrd))
  have hdmem : d ∈ subProds (opens X) := mem_subProds _
    (fun r hr => (hP r (hXP r (List.mem_filter.mp hr).1)).1) d hdD
  have hcdiv : c ∣ d := by
    have hh : c ∣ 2 ^ i * d := by rw [← hid]; exact hcd
    rcases hc.dvd_mul.mp hh with hpow | hdd
    · have hc2eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp
        (hc.dvd_of_dvd_pow hpow)
      exact (hc2 hc2eq).elim
    · exact hdd
  have hd1 : d ≠ 1 := by
    intro he
    rw [he] at hcdiv
    exact hc.ne_one (Nat.dvd_one.mp hcdiv)
  have hi0 : i ≠ 0 := by
    intro he
    rw [he, pow_zero, one_mul] at hid
    exact hd2 (hid ▸ htwo)
  have hipow : 2 ^ i ≤ L := by
    have hle : 2 ^ i ≤ 2 ^ i * d := by
      simpa using Nat.mul_le_mul_left (2 ^ i) (show 1 ≤ d by omega)
    omega
  have hiRange : i < Nat.log2 L + 1 := by
    have := (Nat.le_log2 (by omega : L ≠ 0)).mpr hipow
    omega
  simp only [sourceWindowOk, List.all_eq_true] at hcheck
  have hval : 2 ^ i * d - 1 = p := by omega
  have hchk := hcheck d hdmem i (List.mem_range.mpr hiRange)
  rw [hval] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with (((hi | hd) | hlow) | hhigh) | hf
  · exact hi0 hi
  · exact hd1 hd
  · omega
  · omega
  · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    obtain ⟨f, _, ⟨hf1, hfp⟩, hmod⟩ := hf
    rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega


end Erdos1052SourceWindow
/- END SourceWindowUnchecked.lean -/

/- BEGIN MersenneGap64Unchecked.lean -/
/-! Exact Mersenne gap. The 25 exclusions use only proper divisors,
not primality evaluation of the large Mersenne numbers. Unchecked locally. -/
namespace Erdos1052MersenneGap64

private theorem composite_of_factor {q f : ℕ}
    (hf : 1 < f) (hfq : f < q) (hd : f ∣ q) : ¬ q.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

theorem composite_64_88 (k : ℕ) (h64 : 64 ≤ k) (h88 : k ≤ 88) :
    ¬ Nat.Prime (2 ^ k - 1) := by
  interval_cases k
  · exact composite_of_factor (f := 3) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 31) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 3) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 193707721) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 3) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 7) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 3) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 228479) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 3) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 439) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 3) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 7) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 3) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 127) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 3) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 2687) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 3) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 7) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 3) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 167) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 3) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 31) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 3) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 7) (by decide) (by decide) (by decide)
  · exact composite_of_factor (f := 3) (by decide) (by decide) (by decide)

theorem mersenne_floor_89 {q : ℕ} (hq : q.Prime)
    (hN : 2 ^ 64 - 1 ≤ q) (hpow : ∃ k, q + 1 = 2 ^ k) :
    2 ^ 89 - 1 ≤ q := by
  obtain ⟨k, hk⟩ := hpow
  have hk64 : 64 ≤ k := by
    by_contra hlt
    have hle : (2 : ℕ) ^ k ≤ 2 ^ 63 :=
      Nat.pow_le_pow_right (by norm_num) (show k ≤ 63 by omega)
    have hge : (2 : ℕ) ^ 64 ≤ q + 1 := by omega
    rw [hk] at hge
    have hh := hge.trans hle
    norm_num at hh
  have hk89 : 89 ≤ k := by
    by_contra hlt
    have hqeq : q = 2 ^ k - 1 := by omega
    exact composite_64_88 k hk64 (by omega) (hqeq ▸ hq)
  have hle : (2 : ℕ) ^ 89 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk89
  omega

end Erdos1052MersenneGap64
/- END MersenneGap64Unchecked.lean -/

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

/- BEGIN SourceWindowTailUnchecked.lean -/
/-! Append after the common normalized odd checker, SourceWindowUnchecked,
and MersenneGap64Unchecked. This uses no new search cutoff. -/
namespace Erdos1052SourceWindowTail
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd mem_opens prod_mul_dvd weight_list balance_q)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound tail_bound two_mul_le B_step B_anti B_nonneg
   one_add_le_B two_pow_of_no_odd_prime)

theorem unknown_no_three {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N q : ℕ} (h : St P X Y N)
    (hspent : 3 ^ 4 ∣ succProd X) (hq : q ∈ P) (hqX : q ∉ X) :
    ¬ 3 ∣ q + 1 := by
  intro h3
  have hp := prod_mul_dvd h.1 h.2.1 (T := {q})
    (Finset.singleton_subset_iff.mpr hq)
    (by intro z hz; have hzq := Finset.mem_singleton.mp hz; subst z; exact hqX)
  rw [Finset.prod_singleton] at hp
  exact C.led ((Nat.mul_dvd_mul h3 hspent).trans hp)

theorem sharpened_tail {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L M : ℕ} (h : St P X Y N)
    (hspent : 3 ^ 4 ∣ succProd X)
    (hL2 : 2 ≤ L) (hM4 : 4 ≤ M)
    (hroom : ∀ c ∈ opens X, L < 2 * c * N)
    (hcheck : Erdos1052SourceWindow.sourceWindowOk (opens X) F N L = true)
    (hfloor : ∀ q ∈ P, q ∉ X → (∃ k, q + 1 = 2 ^ k) → M ≤ q) :
    ∏ q ∈ P.filter (fun q => q ∉ X), (1 + 1 / (q : ℚ)) ≤
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ (opens X).length *
        (((M : ℚ) + 1) / ((M : ℚ) - 3)) := by
  have hthree : ∀ q ∈ P, q ∉ X → ¬ 3 ∣ q + 1 :=
    fun q hq hqX => unknown_no_three C h hspent hq hqX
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
    have hqx := C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx
    exact hQX q (hRQ q hq) (hqx.symm ▸ hx)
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
  have hLq : (2 : ℚ) ≤ L := by exact_mod_cast hL2
  have hMq : (4 : ℚ) ≤ M := by exact_mod_cast hM4
  have hBN1 : (1 : ℚ) ≤ ((L : ℚ) + 1) / ((L : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
    fun q hq => B_nonneg (C.hP q (hRP q hq)).1.pos
  have hsource : ∀ q ∈ R, g q ≠ 1 → L ≤ q := by
    intro q hq hgq
    have hqP := hRP q hq
    exact Erdos1052SourceWindow.source_bound C.hP C.s1 C.s3 C.s6
      hXP hcl hqP (hQX q (hRQ q hq))
      (hthree q hqP (hQX q (hRQ q hq)))
      (hA q hq hgq) (hg q).1 (hroom _ (hA q hq hgq)) hcheck
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1) ?_
    intro q hq
    obtain ⟨hqR, hgq⟩ := Finset.mem_filter.mp hq
    exact B_anti hL2 (hsource q hqR hgq)
  have hpow : ∀ q ∈ R.filter (fun q => ¬ g q ≠ 1), ∃ k, q + 1 = 2 ^ k := by
    intro q hq
    obtain ⟨hqR, hg1⟩ := Finset.mem_filter.mp hq
    refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
    have hz := (hg q).2.1 (not_not.mp hg1) c hc hc2 hcd
    rw [Finset.mem_singleton] at hz
    exact hthree q (hRP q hqR) (hQX q (hRQ q hqR)) (hz ▸ hcd)
  have hprodM : ∏ q ∈ R.filter (fun q => ¬ g q ≠ 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ((M : ℚ) + 1) / ((M : ℚ) - 3) := by
    refine tail_bound _ _ M rfl hM4 ?_ ?_
    · intro q hq
      have hqR := (Finset.mem_filter.mp hq).1
      exact hfloor q (hRP q hqR) (hQX q (hRQ q hqR)) (hpow q hq)
    · intro q hq q' hq' hlt
      obtain ⟨k, hk⟩ := hpow q hq
      obtain ⟨k', hk'⟩ := hpow q' hq'
      have hkk : k < k' := by
        by_contra hge
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
        omega
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
      rw [pow_succ] at this
      omega
  have hsplit := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle := pow_le_pow_right₀ hBN1 hcardA
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ (opens X).length *
        (((M : ℚ) + 1) / ((M : ℚ) - 3)) := by
    rw [← hsplit]
    exact mul_le_mul (hprodA.trans hpowle) hprodM
      (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (pow_nonneg (zero_le_one.trans hBN1) _)
  exact hpath.trans hRbound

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

theorem final_ineq_dual {S Pi L M E : ℕ} (hL : 2 ≤ L) (hM : 4 ≤ M)
    (hPi : 0 < Pi)
    (h : (2 ^ 128 + 1) * 256 * S * (L + 1) ^ E * (M + 1) <
      2 * 2 ^ 128 * 243 * Pi * (L - 1) ^ E * (M - 3)) :
    (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) * ((S : ℚ) / Pi) *
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ E *
      (((M : ℚ) + 1) / ((M : ℚ) - 3)) < 2 := by
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 3 := ⟨M - 3, by omega⟩
  have e1 : l + 1 - 1 = l := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hl : (0 : ℚ) < l := by exact_mod_cast (by omega : 0 < l)
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have e : (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) * ((S : ℚ) / Pi) *
      ((((l + 1 : ℕ) : ℚ) + 1) / (((l + 1 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 128 + 1) * 256 * S * ((l : ℚ) + 1 + 1) ^ E *
        ((k : ℚ) + 3 + 1)) /
      (2 ^ 128 * 243 * Pi * (l : ℚ) ^ E * k) := by
    push_cast
    have el : (l : ℚ) + 1 - 1 = l := by ring
    have ek : (k : ℚ) + 3 - 3 = k := by ring
    rw [el, ek, div_pow]
    field_simp [hl.ne', hk.ne', hPiq.ne'] <;> ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem checked_tail_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L M : ℕ} (h : St P X Y N)
    (hspent : 3 ^ 4 ∣ succProd X) (hL2 : 2 ≤ L) (hM4 : 4 ≤ M)
    (hroom : ∀ c ∈ opens X, L < 2 * c * N)
    (hcheck : Erdos1052SourceWindow.sourceWindowOk (opens X) F N L = true)
    (hfloor : ∀ q ∈ P, q ∉ X → (∃ k, q + 1 = 2 ^ k) → M ≤ q)
    (hnum : (2 ^ 128 + 1) * 256 * succProd X * (L + 1) ^ (opens X).length * (M + 1) <
      2 * 2 ^ 128 * 243 * X.prod * (L - 1) ^ (opens X).length * (M - 3)) : False := by
  have hTail := sharpened_tail C h hspent hL2 hM4 hroom hcheck hfloor
  have hPi : 0 < X.prod := List.prod_pos (fun x hx => (C.hP x (h.1 x hx)).1.pos)
  apply ratio_contradiction C h hTail
  simpa only [mul_assoc] using final_ineq_dual hL2 hM4 hPi hnum

end Erdos1052SourceWindowTail
/- END SourceWindowTailUnchecked.lean -/

/- BEGIN FullSourceWindowUnchecked.lean -/
/-! Generalized source windows, including the remaining powers of 3 and
known/excluded prime avoidance. Append after the odd certificate and source-window helpers. -/
namespace Erdos1052FullSourceWindow
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd subProds mem_subProds dvd_of_primes mem_opens prod_mul_dvd)

def rejected (X Y F : List ℕ) (N L p : ℕ) : Bool :=
  decide (p < N) || decide (L ≤ p) || decide (p ∈ X) || decide (p ∈ Y) ||
    F.any (fun f => decide (1 < f) && decide (f < p) && p % f == 0)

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

def openWindowOk (X Y F : List ℕ) (N L : ℕ) : Bool :=
  (subProds (opens X)).all (fun d => (List.range 5).all (fun j =>
    (List.range (Nat.log2 L + 1)).all (fun i =>
      decide (i = 0) || decide (d = 1) ||
        ((3 ^ j * succProd X) % 3 ^ 5 == 0) ||
        rejected X Y F N L (2 ^ i * (3 ^ j * d) - 1))))

def threeWindowOk (X Y F : List ℕ) (N L : ℕ) : Bool :=
  (List.range 5).all (fun j => (List.range (Nat.log2 L + 1)).all (fun i =>
    decide (i = 0) || decide (j = 0) ||
      ((3 ^ j * succProd X) % 3 ^ 5 == 0) ||
      rejected X Y F N L (2 ^ i * 3 ^ j - 1)))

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

def attachedWindowOk (X Y F : List ℕ) (N L c : ℕ) : Bool :=
  (subProds (opens X)).all (fun d => (List.range 5).all (fun j =>
    (List.range (Nat.log2 L + 1)).all (fun i =>
      decide (i = 0) || decide (d = 1) ||
        ((3 ^ j * succProd X) % 3 ^ 5 == 0) ||
        decide (¬ c ∣ 2 ^ i * (3 ^ j * d)) ||
        rejected X Y F N L (2 ^ i * (3 ^ j * d) - 1))))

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
/- END FullSourceWindowUnchecked.lean -/

/- BEGIN FullSourceTailUnchecked.lean -/
/-! Separate source, charged-root, and pure Mersenne tail bounds. -/
namespace Erdos1052FullSourceTail
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd mem_opens prod_mul_dvd pow_mul_dvd ledgerLeft)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound tail_bound two_mul_le B_step B_anti B_nonneg
   one_add_le_B two_pow_of_no_odd_prime)

theorem separate_tail {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N L J M : ℕ} (h : St P X Y N)
    (hL2 : 2 ≤ L) (hJ2 : 2 ≤ J) (hM4 : 4 ≤ M)
    (hsource : ∀ q ∈ P, q ∉ X → ∀ c ∈ opens X, c ≠ 3 → c ∣ q + 1 → L ≤ q)
    (hthree : ∀ q ∈ P, q ∉ X → 3 ∣ q + 1 →
      (∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) → J ≤ q)
    (hfloor : ∀ q ∈ P, q ∉ X → (∃ k, q + 1 = 2 ^ k) → M ≤ q) :
    ∏ q ∈ P.filter (fun q => q ∉ X), (1 + 1 / (q : ℚ)) ≤
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ (opens X).length *
      (((J : ℚ) + 1) / ((J : ℚ) - 1)) ^ ledgerLeft X *
      (((M : ℚ) + 1) / ((M : ℚ) - 3)) := by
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
    have hqx := C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx
    exact hQX q (hRQ q hq) (hqx.symm ▸ hx)
  have hL2q : (2 : ℚ) ≤ L := by exact_mod_cast hL2
  have hJ2q : (2 : ℚ) ≤ J := by exact_mod_cast hJ2
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBL1 : (1 : ℚ) ≤ ((L : ℚ) + 1) / ((L : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hBJ1 : (1 : ℚ) ≤ ((J : ℚ) + 1) / ((J : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hβA : ∀ q ∈ R, g q ≠ 1 →
      ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((L : ℚ) + 1) / ((L : ℚ) - 1) := by
    intro q hq hgq
    obtain ⟨hc, hc2, hc3, -, -⟩ := hgp q (hRP q hq) hgq
    exact B_anti hL2 (hsource q (hRP q hq) (hQX q (hRQ q hq))
      (g q) (hA q hq hgq) hc3 (hg q).1)
  have hβB : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((J : ℚ) + 1) / ((J : ℚ) - 1) := by
    intro q hq
    obtain ⟨hq1, hq3⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqR, hgq⟩ := Finset.mem_filter.mp hq1
    refine B_anti hJ2 (hthree q (hRP q hqR) (hQX q (hRQ q hqR)) hq3 ?_)
    intro c hc hc2 hcd
    have hz := (hg q).2.1 (not_not.mp hgq) c hc hc2 hcd
    simpa only [Finset.mem_singleton] using hz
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
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((M : ℚ) + 1) / ((M : ℚ) - 3) := by
    refine tail_bound _ _ M rfl hM4
      (fun q hq => hfloor q
        (hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (hQX q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
        (hpow q hq))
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
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβA q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((J : ℚ) + 1) / ((J : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβB q hq)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hAfinal := hprodA.trans (pow_le_pow_right₀ hBL1 hcardA)
  have hBfinal := hprodB.trans (pow_le_pow_right₀ hBJ1 hcardB)
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ (opens X).length *
      (((J : ℚ) + 1) / ((J : ℚ) - 1)) ^ ledgerLeft X *
      (((M : ℚ) + 1) / ((M : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (mul_le_mul hAfinal hBfinal ?_ ?_) hprodC ?_ ?_
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact pow_nonneg (zero_le_one.trans hBL1) _
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact mul_nonneg (pow_nonneg (zero_le_one.trans hBL1) _)
        (pow_nonneg (zero_le_one.trans hBJ1) _)
  exact hpath.trans hRbound

theorem final_ineq_triple {S Pi L J M E R : ℕ}
    (hL : 2 ≤ L) (hJ : 2 ≤ J) (hM : 4 ≤ M) (hPi : 0 < Pi)
    (h : (2 ^ 128 + 1) * 256 * S * (L + 1) ^ E * (J + 1) ^ R * (M + 1) <
      2 * 2 ^ 128 * 243 * Pi * (L - 1) ^ E * (J - 1) ^ R * (M - 3)) :
    (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) * ((S : ℚ) / Pi) *
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ E *
      (((J : ℚ) + 1) / ((J : ℚ) - 1)) ^ R *
      (((M : ℚ) + 1) / ((M : ℚ) - 3)) < 2 := by
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 3 := ⟨M - 3, by omega⟩
  have eln : l + 1 - 1 = l := by omega
  have ejn : j + 1 - 1 = j := by omega
  have ekn : k + 3 - 3 = k := by omega
  rw [eln, ejn, ekn] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hl : (0 : ℚ) < l := by exact_mod_cast (by omega : 0 < l)
  have hj : (0 : ℚ) < j := by exact_mod_cast (by omega : 0 < j)
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have e : (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) * ((S : ℚ) / Pi) *
      ((((l + 1 : ℕ) : ℚ) + 1) / (((l + 1 : ℕ) : ℚ) - 1)) ^ E *
      ((((j + 1 : ℕ) : ℚ) + 1) / (((j + 1 : ℕ) : ℚ) - 1)) ^ R *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 128 + 1) * 256 * S * ((l : ℚ) + 1 + 1) ^ E *
        ((j : ℚ) + 1 + 1) ^ R * ((k : ℚ) + 3 + 1)) /
      (2 ^ 128 * 243 * Pi * (l : ℚ) ^ E * (j : ℚ) ^ R * k) := by
    push_cast
    have el : (l : ℚ) + 1 - 1 = l := by ring
    have ej : (j : ℚ) + 1 - 1 = j := by ring
    have ek : (k : ℚ) + 3 - 3 = k := by ring
    rw [el, ej, ek, div_pow, div_pow]
    field_simp [hl.ne', hj.ne', hk.ne', hPiq.ne'] <;> ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem checked_tail_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F G : List ℕ} {N L J M : ℕ} (h : St P X Y N)
    (hN5 : 5 ≤ N) (hL2 : 2 ≤ L) (hJ2 : 2 ≤ J) (hM4 : 4 ≤ M)
    (hroom : ∀ c ∈ opens X, L < 2 * c * N)
    (hopen : Erdos1052FullSourceWindow.openWindowOk X Y F N L = true)
    (hthree : Erdos1052FullSourceWindow.threeWindowOk X Y G N J = true)
    (hfloor : Erdos1052KnownMersenneFloor.floorAvoidOk X Y N M = true)
    (hnum : (2 ^ 128 + 1) * 256 * succProd X * (L + 1) ^ (opens X).length *
        (J + 1) ^ ledgerLeft X * (M + 1) <
      2 * 2 ^ 128 * 243 * X.prod * (L - 1) ^ (opens X).length *
        (J - 1) ^ ledgerLeft X * (M - 3)) : False := by
  have hTail := separate_tail C h hL2 hJ2 hM4
    (fun q hq hqX c hc hc3 hcd =>
      Erdos1052FullSourceWindow.source_bound C h hq hqX hc hc3 hcd (hroom c hc) hopen)
    (fun q hq hqX hq3 hpure =>
      Erdos1052FullSourceWindow.three_bound C h hq hqX hq3 hpure hthree)
    (fun q hq hqX hpow => by
      have hNq : N ≤ q := by
        by_contra hlt
        exact hqX (h.2.2.2 q hq (by omega))
      exact Erdos1052KnownMersenneFloor.mersenne_floor_avoid (C.hP q hq).1
        hN5 hNq hqX (fun hqY => h.2.2.1 q hqY hq) hpow hfloor)
  have hPi : 0 < X.prod := List.prod_pos (fun x hx => (C.hP x (h.1 x hx)).1.pos)
  apply Erdos1052SourceWindowTail.ratio_contradiction C h hTail
  simpa only [mul_assoc] using final_ineq_triple hL2 hJ2 hM4 hPi hnum

end Erdos1052FullSourceTail
/- END FullSourceTailUnchecked.lean -/

/- BEGIN IndividualFullSourceTailUnchecked.lean -/
/-! Separate source, charged-root, and pure Mersenne tail bounds. -/
namespace Erdos1052IndividualFullSourceTail
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd mem_opens prod_mul_dvd pow_mul_dvd ledgerLeft)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound tail_bound two_mul_le B_step B_anti B_nonneg
   one_add_le_B two_pow_of_no_odd_prime)


/-- Forest weight at a lower bound. -/
def β (n : ℕ) : ℚ := ((n : ℚ) + 1) / ((n : ℚ) - 1)

theorem one_le_β {n : ℕ} (hn : 2 ≤ n) : 1 ≤ β n := by
  have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
  unfold β
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- Distinct source roots use distinct open sources; each source has its own lower bound. -/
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

theorem individual_tail {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N J M : ℕ} (f : ℕ → ℕ) (h : St P X Y N)
    (hF2 : ∀ c ∈ opens X, 2 ≤ f c) (hJ2 : 2 ≤ J) (hM4 : 4 ≤ M)
    (hsource : ∀ q ∈ P, q ∉ X → ∀ c ∈ opens X, c ≠ 3 → c ∣ q + 1 → f c ≤ q)
    (hthree : ∀ q ∈ P, q ∉ X → 3 ∣ q + 1 →
      (∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) → J ≤ q)
    (hfloor : ∀ q ∈ P, q ∉ X → (∃ k, q + 1 = 2 ^ k) → M ≤ q) :
    ∏ q ∈ P.filter (fun q => q ∉ X), (1 + 1 / (q : ℚ)) ≤
      (∏ c ∈ (opens X).toFinset, β (f c)) *
      (((J : ℚ) + 1) / ((J : ℚ) - 1)) ^ ledgerLeft X *
      (((M : ℚ) + 1) / ((M : ℚ) - 3)) := by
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
    have hqx := C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx
    exact hQX q (hRQ q hq) (hqx.symm ▸ hx)
  have hJ2q : (2 : ℚ) ≤ J := by exact_mod_cast hJ2
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBJ1 : (1 : ℚ) ≤ ((J : ℚ) + 1) / ((J : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hβB : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((J : ℚ) + 1) / ((J : ℚ) - 1) := by
    intro q hq
    obtain ⟨hq1, hq3⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqR, hgq⟩ := Finset.mem_filter.mp hq1
    refine B_anti hJ2 (hthree q (hRP q hqR) (hQX q (hRQ q hqR)) hq3 ?_)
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
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((M : ℚ) + 1) / ((M : ℚ) - 3) := by
    refine tail_bound _ _ M rfl hM4
      (fun q hq => hfloor q
        (hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (hQX q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
        (hpow q hq))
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
      ∏ c ∈ (opens X).toFinset, β (f c) := by
    refine individual_open_bound
      (fun c hc => hF2 c (List.mem_toFinset.mp hc)) ?_ ?_ hinjA
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, -, hc3, -, -⟩ := hgp q (hRP q hqR) h1
      exact hsource q (hRP q hqR) (hQX q (hRQ q hqR))
        (g q) (hA q hqR h1) hc3 (hg q).1
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
      exact List.mem_toFinset.mpr (hA q hqR h1)
  have hOpen0 : (0 : ℚ) ≤ ∏ c ∈ (opens X).toFinset, β (f c) :=
    Finset.prod_nonneg fun c hc => zero_le_one.trans (one_le_β (hF2 c (List.mem_toFinset.mp hc)))
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((J : ℚ) + 1) / ((J : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβB q hq)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hBfinal := hprodB.trans (pow_le_pow_right₀ hBJ1 hcardB)
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (∏ c ∈ (opens X).toFinset, β (f c)) *
      (((J : ℚ) + 1) / ((J : ℚ) - 1)) ^ ledgerLeft X *
      (((M : ℚ) + 1) / ((M : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (mul_le_mul hprodA hBfinal ?_ ?_) hprodC ?_ ?_
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact hOpen0
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact mul_nonneg hOpen0
        (pow_nonneg (zero_le_one.trans hBJ1) _)
  exact hpath.trans hRbound

end Erdos1052IndividualFullSourceTail
/- END IndividualFullSourceTailUnchecked.lean -/

/- BEGIN IndividualSourceTailCompositionUnchecked.lean -/
/-! Computable source-window composition for the individual-source forest bound. -/
namespace Erdos1052IndividualSourceTailComposition
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd ledgerLeft)
open Erdos1052IndividualFullSourceTail (β individual_tail)

theorem source_product_ratio (O : Finset ℕ) (f : ℕ → ℕ)
    (hF : ∀ c ∈ O, 2 ≤ f c) :
    (∏ c ∈ O, β (f c)) =
      ((∏ c ∈ O, (f c + 1) : ℕ) : ℚ) / ((∏ c ∈ O, (f c - 1) : ℕ) : ℚ) := by
  calc
    (∏ c ∈ O, β (f c)) =
        ∏ c ∈ O, ((((f c + 1 : ℕ) : ℚ)) / (((f c - 1 : ℕ) : ℚ))) := by
      refine Finset.prod_congr rfl fun c hc => ?_
      have h1 : 1 ≤ f c := by have := hF c hc; omega
      simp only [β, Nat.cast_add, Nat.cast_one, Nat.cast_sub h1]
    _ = _ := by simp only [Finset.prod_div_distrib, Nat.cast_prod]

theorem checked_tail_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F G : List ℕ} {N J M : ℕ} (f : ℕ → ℕ) (h : St P X Y N)
    (hN5 : 5 ≤ N) (hF2 : ∀ c ∈ opens X, 2 ≤ f c) (hJ2 : 2 ≤ J) (hM4 : 4 ≤ M)
    (hroom : ∀ c ∈ opens X, f c < 2 * c * N)
    (hopen : ∀ c ∈ opens X, Erdos1052FullSourceWindow.attachedWindowOk X Y F N (f c) c = true)
    (hthree : Erdos1052FullSourceWindow.threeWindowOk X Y G N J = true)
    (hfloor : Erdos1052KnownMersenneFloor.floorAvoidOk X Y N M = true)
    (hnum : (2 ^ 128 + 1) * 256 *
        (succProd X * ∏ c ∈ (opens X).toFinset, (f c + 1)) * (J + 1) ^ ledgerLeft X * (M + 1) <
      2 * 2 ^ 128 * 243 *
        (X.prod * ∏ c ∈ (opens X).toFinset, (f c - 1)) * (J - 1) ^ ledgerLeft X * (M - 3)) : False := by
  have hTail := individual_tail C f h hF2 hJ2 hM4
    (fun q hq hqX c hc hc3 hcd =>
      Erdos1052FullSourceWindow.attached_source_bound C h hq hqX hc hc3 hcd (hroom c hc) (hopen c hc))
    (fun q hq hqX hq3 hpure =>
      Erdos1052FullSourceWindow.three_bound C h hq hqX hq3 hpure hthree)
    (fun q hq hqX hpow => by
      have hNq : N ≤ q := by
        by_contra hlt
        exact hqX (h.2.2.2 q hq (by omega))
      exact Erdos1052KnownMersenneFloor.mersenne_floor_avoid (C.hP q hq).1
        hN5 hNq hqX (fun hqY => h.2.2.1 q hqY hq) hpow hfloor)
  have hPi : 0 < X.prod := List.prod_pos (fun x hx => (C.hP x (h.1 x hx)).1.pos)
  have hD : 0 < ∏ c ∈ (opens X).toFinset, (f c - 1) := by
    refine Finset.prod_pos fun c hc => ?_
    have := hF2 c (List.mem_toFinset.mp hc)
    omega
  have hfin := Erdos1052SourceWindowTail.final_ineq_dual hJ2 hM4 (Nat.mul_pos hPi hD) hnum
  have hprod := source_product_ratio (opens X).toFinset f
    (fun c hc => hF2 c (List.mem_toFinset.mp hc))
  apply Erdos1052SourceWindowTail.ratio_contradiction C h hTail
  rw [hprod]
  push_cast at hfin ⊢
  simpa only [mul_div_mul_comm, mul_assoc] using hfin

end Erdos1052IndividualSourceTailComposition
/- END IndividualSourceTailCompositionUnchecked.lean -/

/- BEGIN SourceCapacityOneUnchecked.lean -/
/-! A single low candidate can serve at most one distinct source root.
Append after IndividualFullSourceTailUnchecked. This draft is not kernel checked. -/
namespace Erdos1052SourceCapacityOne
open scoped BigOperators
open Erdos1052IndividualFullSourceTail (β one_le_β)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti)

theorem product_single_exception {α : Type*} {R : Finset α} {q₀ : α}
    {w : α → ℚ} {A B : ℚ} {n : ℕ}
    (hn : 1 ≤ n) (hcard : R.card ≤ n) (hB : 1 ≤ B) (hBA : B ≤ A)
    (hpos : ∀ q ∈ R, 0 ≤ w q) (hsmall : w q₀ ≤ A)
    (hother : ∀ q ∈ R, q ≠ q₀ → w q ≤ B) :
    ∏ q ∈ R, w q ≤ A * B ^ (n - 1) := by
  classical
  have hA0 : 0 ≤ A := (zero_le_one.trans hB).trans hBA
  by_cases hq₀ : q₀ ∈ R
  · have hrest : ∏ q ∈ R.erase q₀, w q ≤ B ^ (R.erase q₀).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod ?_ ?_
      · intro q hq
        exact hpos q (Finset.mem_erase.mp hq).2
      · intro q hq
        exact hother q (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1
    have hrestcard : (R.erase q₀).card ≤ n - 1 := by
      rw [Finset.card_erase_of_mem hq₀]
      exact Nat.sub_le_sub_right hcard 1
    have hrest' := hrest.trans (pow_le_pow_right₀ hB hrestcard)
    rw [← Finset.mul_prod_erase R w hq₀]
    exact mul_le_mul hsmall hrest'
      (Finset.prod_nonneg fun q hq => hpos q (Finset.mem_erase.mp hq).2) hA0
  · have hprod : ∏ q ∈ R, w q ≤ B ^ R.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod hpos ?_
      intro q hq
      exact hother q hq (fun he => hq₀ (he ▸ hq))
    have hpow : B ^ n = B * B ^ (n - 1) := by
      have he : n = (n - 1) + 1 := by omega
      conv_lhs => rw [he, pow_succ]
      exact mul_comm _ _
    calc
      ∏ q ∈ R, w q ≤ B ^ n := hprod.trans (pow_le_pow_right₀ hB hcard)
      _ = B * B ^ (n - 1) := hpow
      _ ≤ A * B ^ (n - 1) := mul_le_mul_of_nonneg_right hBA
        (pow_nonneg (zero_le_one.trans hB) _)

theorem source_bound {R : Finset ℕ} {q₀ L n : ℕ}
    (hn : 1 ≤ n) (hcard : R.card ≤ n) (hq₂ : 2 ≤ q₀) (hqL : q₀ ≤ L)
    (hroot : ∀ q ∈ R, q = q₀ ∨ L ≤ q) :
    ∏ q ∈ R, β q ≤ β q₀ * (β L) ^ (n - 1) := by
  have hL₂ := hq₂.trans hqL
  refine product_single_exception hn hcard (one_le_β hL₂)
    (B_anti hq₂ hqL) ?_ le_rfl ?_
  · intro q hq
    rcases hroot q hq with rfl | hLq
    · exact zero_le_one.trans (one_le_β hq₂)
    · exact zero_le_one.trans (one_le_β (hL₂.trans hLq))
  · intro q hq hne
    rcases hroot q hq with he | hLq
    · exact (hne he).elim
    · exact B_anti hL₂ hLq

end Erdos1052SourceCapacityOne
/- END SourceCapacityOneUnchecked.lean -/

/- BEGIN SourceCapacityListUnchecked.lean -/
/-! Distinct source roots have a finite candidate capacity.
Adapted from @adammcarter's accepted list_bound in
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1, replacing
the weight 1+1/q by the forest weight (q+1)/(q-1).
Append after IndividualFullSourceTailUnchecked; not yet kernel checked. -/
namespace Erdos1052SourceCapacityList
open scoped BigOperators
open Erdos1052IndividualFullSourceTail (β one_le_β)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti)

theorem one_le_list (l : List ℕ) (hl : ∀ h ∈ l, 2 ≤ h) :
    1 ≤ (l.map β).prod := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_β (hl x List.mem_cons_self))
      (ih fun h hh => hl h (List.mem_cons_of_mem x hh))

theorem take_mono (l : List ℕ) (hl : ∀ h ∈ l, 2 ≤ h)
    {k n : ℕ} (hkn : k ≤ n) :
    ((l.take k).map β).prod ≤ ((l.take n).map β).prod := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [List.take_add, List.map_append, List.prod_append]
  have h0 : (0 : ℚ) ≤ ((l.take k).map β).prod :=
    zero_le_one.trans (one_le_list _ fun h hh => hl h (List.mem_of_mem_take hh))
  have h1 := one_le_list ((l.drop k).take d)
    (fun h hh => hl h (List.mem_of_mem_drop (List.mem_of_mem_take hh)))
  exact le_mul_of_one_le_right h0 h1

theorem list_bound (L : ℕ) (hL : 2 ≤ L) (good : ℕ → Prop) :
    ∀ hs : List ℕ, hs.Pairwise (· < ·) →
    (∀ h ∈ hs, 2 ≤ h ∧ h < L) → ∀ lb : ℕ,
    (∀ u, good u → lb ≤ u → u < L → u ∈ hs) →
    ∀ R : Finset ℕ, (∀ q ∈ R, good q ∧ 2 ≤ q ∧ lb ≤ q) →
    ∏ q ∈ R, β q ≤ ((hs.take R.card).map β).prod * (β L) ^ (R.card - hs.length) := by
  intro hs
  induction hs with
  | nil =>
    intro _ _ lb hcover R hR
    simp only [List.take_nil, List.map_nil, List.prod_nil, one_mul, List.length_nil, Nat.sub_zero]
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod
      (fun q hq => zero_le_one.trans (one_le_β (hR q hq).2.1)) ?_
    intro q hq
    have hLq : L ≤ q := by
      by_contra hh
      have := hcover q (hR q hq).1 (hR q hq).2.2 (by omega)
      simp at this
    exact B_anti hL hLq
  | cons h t ih =>
    intro hpw hpos lb hcover R hR
    rcases R.eq_empty_or_nonempty with hR0 | hne
    · subst hR0
      simp
    · have hmR : R.min' hne ∈ R := R.min'_mem hne
      have hcard : R.card = (R.erase (R.min' hne)).card + 1 :=
        (Finset.card_erase_add_one hmR).symm
      rw [← Finset.mul_prod_erase R β hmR, hcard, List.take_succ_cons,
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
      exact mul_le_mul (B_anti hh.1 hhm) hih
        (Finset.prod_nonneg fun x hx => zero_le_one.trans
          (one_le_β (hR x (Finset.mem_of_mem_erase hx)).2.1))
        (zero_le_one.trans (one_le_β hh.1))

theorem capacity_bound {L lb n : ℕ} {hs : List ℕ} {good : ℕ → Prop}
    {R : Finset ℕ} (hL : 2 ≤ L) (hpw : hs.Pairwise (· < ·))
    (hpos : ∀ h ∈ hs, 2 ≤ h ∧ h < L)
    (hcover : ∀ q, good q → lb ≤ q → q < L → q ∈ hs)
    (hR : ∀ q ∈ R, good q ∧ 2 ≤ q ∧ lb ≤ q) (hcard : R.card ≤ n) :
    ∏ q ∈ R, β q ≤ ((hs.take n).map β).prod * (β L) ^ (n - hs.length) := by
  have h := list_bound L hL good hs hpw hpos lb hcover R hR
  have ht := take_mono hs (fun q hq => (hpos q hq).1) hcard
  have hp := pow_le_pow_right₀ (one_le_β hL)
    (Nat.sub_le_sub_right hcard hs.length)
  exact h.trans (mul_le_mul ht hp (pow_nonneg (zero_le_one.trans (one_le_β hL)) _)
    (zero_le_one.trans (one_le_list _ fun q hq => (hpos q (List.mem_of_mem_take hq)).1)))

end Erdos1052SourceCapacityList
/- END SourceCapacityListUnchecked.lean -/

/- BEGIN ChargedRootReserveUnchecked.lean -/
/-! A disjoint charged prime reserves one unit from the free-root count. -/
namespace Erdos1052ChargedRootReserve
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
  (Ctx St succProd prod_mul_dvd ledgerLeft pow_mul_dvd)

theorem charged_card_with_witness {m : ℕ} {P T : Finset ℕ}
    (C : Ctx P m) {X Y : List ℕ} {N r : ℕ} (h : St P X Y N)
    (hTP : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X)
    (hT3 : ∀ q ∈ T, 3 ∣ q + 1)
    (hr : r ∈ P) (hrX : r ∉ X) (hrT : r ∉ T) (hr3 : 3 ∣ r + 1) :
    T.card + 1 ≤ ledgerLeft X := by
  have hsub : insert r T ⊆ P := Finset.insert_subset_iff.mpr ⟨hr, hTP⟩
  have hdis : ∀ q ∈ insert r T, q ∉ X := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hrX
    · exact hTX q hq
  have hthree : ∀ q ∈ insert r T, 3 ∣ q + 1 := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hr3
    · exact hT3 q hq
  have hmul := prod_mul_dvd h.1 h.2.1 hsub hdis
  have hpow : 3 ^ (T.card + 1) ∣ ∏ q ∈ insert r T, (q + 1) := by
    rw [← Finset.card_insert_of_notMem hrT, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hthree
  have hled : ¬ 3 ^ 5 ∣ 3 ^ (T.card + 1) * succProd X := by
    intro hh
    exact C.led (hh.trans ((Nat.mul_dvd_mul_right hpow _).trans hmul))
  unfold ledgerLeft
  by_contra hlt
  apply hled
  split_ifs at hlt with h1 h2 h3 h4
  · exact pow_mul_dvd (by omega : 1 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
  · exact pow_mul_dvd (by omega : 2 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
  · exact pow_mul_dvd (by omega : 3 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
  · exact pow_mul_dvd (by omega : 4 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
  · exact pow_mul_dvd (by omega : 5 ≤ _) (Dvd.intro _ rfl)

end Erdos1052ChargedRootReserve
/- END ChargedRootReserveUnchecked.lean -/

/- BEGIN SeedReserveFiveModSixUnchecked.lean -/
/-! Seed witness for a≡5 modulo6. The residue exclusion is adapted from
@Mapika PR43790 (crediting PR41797), as in the e11 reserve proof. -/
namespace Erdos1052SeedReserveFiveModSix

theorem prime_two_mod_three (n : ℕ) (hn : n % 3 = 2) :
    ∃ q, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  revert hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    by_cases hp2 : p % 3 = 2
    · exact ⟨p, hp, hpd, hp2⟩
    obtain ⟨k, hk⟩ := hpd
    have hp0 : p % 3 ≠ 0 := by
      intro hh
      rw [hk, Nat.mul_mod, hh] at hn
      norm_num at hn
    have hp1 : p % 3 = 1 := by omega
    have hkmod : k % 3 = 2 := by
      rw [hk, Nat.mul_mod, hp1] at hn
      simpa using hn
    have hklt : k < n := by
      have hpge := hp.two_le
      have hkpos : 0 < k := by omega
      nlinarith
    obtain ⟨q, hq, hqk, hqm⟩ := ih k hklt hkmod
    exact ⟨q, hq, hqk.trans ⟨p, by rw [hk]; ring⟩, hqm⟩

theorem quotient_mod_three {a t : ℕ} (ha : a % 6 = 5)
    (ht : 2 ^ a + 1 = 3 * t) : t % 3 = 2 := by
  have he : a = 6 * (a / 6) + 5 := by omega
  have hmod : (2 ^ a + 1) % 9 = 6 := by
    rw [he, pow_add, pow_mul]
    norm_num [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  rw [ht] at hmod
  omega

theorem no_residue_seed {q m : ℕ} (hq : q.Prime)
    (hr : q % 24 = 5 ∨ q % 24 = 23) (hm : m % 2 = 1) :
    ¬ q ∣ 2 ^ m + 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  intro h
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  have he : (2 : ZMod q) ^ m = -1 := eq_neg_of_add_eq_zero_left hz
  have hp2 : q ≠ 2 := by omega
  rcases hr with h5 | h7
  · have hns : ¬ IsSquare (2 : ZMod q) := fun hs => by
      have := (ZMod.exists_sq_eq_two_iff hp2).mp hs
      omega
    have hms : IsSquare (-1 : ZMod q) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    have hχ := (quadraticChar_one_iff_isSquare
      (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod q) ≠ 0))).mpr hms
    rw [← he, map_pow, quadraticChar_neg_one_iff_not_isSquare.mpr hns,
      (Nat.odd_iff.mpr hm).neg_one_pow] at hχ
    omega
  · have hs : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff hp2).mpr (by omega)
    have ht := hs.pow m
    rw [he] at ht
    have := ZMod.exists_sq_eq_neg_one_iff.mp ht
    omega

theorem seed_witness {a t : ℕ} (ha : a % 6 = 5)
    (ht : 2 ^ a + 1 = 3 * t) :
    ∃ q, q.Prime ∧ q ∣ 2 ^ a + 1 ∧ q % 3 = 2 ∧
      (q % 24 = 11 ∨ q % 24 = 17) := by
  obtain ⟨q, hq, hqt, hq3⟩ := prime_two_mod_three t (quotient_mod_three ha ht)
  have hqd : q ∣ 2 ^ a + 1 := by rw [ht]; exact hqt.mul_left 3
  have haodd : a % 2 = 1 := by omega
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    have hp : 2 ∣ 2 ^ a := by
      obtain ⟨d, had⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a by omega)
      refine ⟨2 ^ d, ?_⟩
      rw [had, pow_add]
      norm_num
    have hmod := Nat.mod_eq_zero_of_dvd hqd
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hp] at hmod
    norm_num at hmod
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h2 | h2
    · exact (hq2 h2).elim
    · exact h2
  have hq5 : q % 24 ≠ 5 := fun h5 => no_residue_seed hq (Or.inl h5) haodd hqd
  have hq23 : q % 24 ≠ 23 := fun h23 => no_residue_seed hq (Or.inr h23) haodd hqd
  exact ⟨q, hq, hqd, hq3, by omega⟩

theorem smooth_root_nonseed {q a i j : ℕ} (hq : q.Prime)
    (ha : a % 2 = 1) (hbig : 324 ≤ q) (hq3 : 3 ∣ q + 1)
    (hj : j < 5) (he : q + 1 = 2 ^ i * 3 ^ j) : ¬ q ∣ 2 ^ a + 1 := by
  have hi : 3 ≤ i := by
    by_contra hlt
    have hi2 : 2 ^ i ≤ (4 : ℕ) := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show i ≤ 2 by omega)
      norm_num at this
      exact this
    have hj4 : 3 ^ j ≤ (81 : ℕ) := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 3) (show j ≤ 4 by omega)
      norm_num at this
      exact this
    nlinarith [Nat.mul_le_mul hi2 hj4]
  have h8 : 8 ∣ q + 1 := by
    rw [he]
    have hd : 8 ∣ 2 ^ i := by
      obtain ⟨d, hid⟩ := Nat.exists_eq_add_of_le hi
      refine ⟨2 ^ d, ?_⟩
      rw [hid, pow_add]
      norm_num
    exact hd.mul_right _
  have hres : q % 24 = 23 := by
    have := Nat.mod_eq_zero_of_dvd h8
    have := Nat.mod_eq_zero_of_dvd hq3
    omega
  exact no_residue_seed hq (Or.inr hres) ha

open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate (Ctx St ledgerLeft)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)

theorem seed_reserve_card {a : ℕ} {P T : Finset ℕ} (C : Ctx P a)
    {X Y : List ℕ} {N : ℕ} (ha : a % 6 = 5) (h : St P X Y N)
    (hknown : ∀ q ∈ X, (q % 24 = 11 ∨ q % 24 = 17) →
      ∃ x ∈ X, q ∣ x + 1)
    (hTP : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X)
    (hT3 : ∀ q ∈ T, 3 ∣ q + 1)
    (hTseed : ∀ q ∈ T, ¬ q ∣ 2 ^ a + 1) : T.card + 1 ≤ ledgerLeft X := by
  have haodd : a % 2 = 1 := by omega
  have h3seed : 3 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 1) haodd
    norm_num at hd
    simpa only [add_comm] using hd
  obtain ⟨t, ht⟩ := h3seed
  obtain ⟨q, hq, hqd, hq3, hqres⟩ := seed_witness ha ht
  have hq2 : q ≠ 2 := by rcases hqres with hh | hh <;> omega
  have hqne3 : q ≠ 3 := by omega
  have hK : ∀ c : ℕ, c.Prime → c ∣ 243 → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have hh : c ∣ 3 := hc.dvd_of_dvd_pow (show c ∣ 3 ^ 5 by simpa using hd)
    have he := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp hh
    simp only [Finset.mem_singleton]
    exact he
  obtain ⟨-, S2, -, S4, -, -, -, -⟩ := facts C.hP hK C.E
  have hqP : q ∈ P := S2 q hq hq2 (by simpa only [Finset.mem_singleton] using hqne3) hqd
  have hqX : q ∉ X := by
    intro hqx
    obtain ⟨x, hx, hdx⟩ := hknown q hqx hqres
    exact S4 q hq hq2 (by simpa only [Finset.mem_singleton] using hqne3) hqd x (h.1 x hx) hdx
  have hqT : q ∉ T := fun hqt => hTseed q hqt hqd
  have hqcharge : 3 ∣ q + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    omega
  exact Erdos1052ChargedRootReserve.charged_card_with_witness C h hTP hTX hT3 hqP hqX hqT hqcharge

end Erdos1052SeedReserveFiveModSix
/- END SeedReserveFiveModSixUnchecked.lean -/

/- BEGIN ChargedRootTailUnchecked.lean -/
/-! A sharper forest weight at primes congruent to 2 modulo 3.
Such a prime cannot have the successor 2c-1, because that number is divisible
by 3. The next possible odd-prime successor is at least 4c-1.
This reuses the project's accepted path_bound, B_step, and two_mul_le. -/
namespace Erdos1052ChargedRootTail
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound B_step B_anti one_add_le_B two_mul_le)

def gamma (c : ℕ) : ℚ := 2 * ((c : ℚ) + 1) / (2 * (c : ℚ) - 1)

def mixed (c : ℕ) : ℚ :=
  if c % 3 = 2 then gamma c else ((c : ℚ) + 1) / ((c : ℚ) - 1)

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

theorem gamma_one_le {c : ℕ} (hc : 2 ≤ c) : (1 : ℚ) ≤ gamma c := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  unfold gamma
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem gamma_nonneg {c : ℕ} (hc : 2 ≤ c) : (0 : ℚ) ≤ gamma c :=
  le_trans (by norm_num) (gamma_one_le hc)

theorem gamma_le_B {c : ℕ} (hc : 2 ≤ c) :
    gamma c ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  unfold gamma
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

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

theorem gamma_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    gamma b ≤ gamma a := by
  have haq : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have habq : (a : ℚ) ≤ b := by exact_mod_cast hab
  unfold gamma
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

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

theorem mixed_le_B {c : ℕ} (hc : 2 ≤ c) :
    mixed c ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  unfold mixed
  split_ifs
  · exact gamma_le_B hc
  · exact le_rfl

theorem one_add_le_mixed {c : ℕ} (hc : 2 ≤ c) :
    1 + 1 / (c : ℚ) ≤ mixed c := by
  unfold mixed
  split_ifs
  · exact one_add_le_gamma hc
  · exact one_add_le_B hc

theorem mixed_nonneg {c : ℕ} (hc : 2 ≤ c) : (0 : ℚ) ≤ mixed c := by
  have hweight : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
  exact hweight.trans (one_add_le_mixed hc)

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

theorem mixed_eq_gamma_of_three_dvd {q : ℕ} (hq : 3 ∣ q + 1) :
    mixed q = gamma q := by
  have hmod := Nat.mod_eq_zero_of_dvd hq
  have hq3 : q % 3 = 2 := by omega
  simp only [mixed, if_pos hq3]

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
/- END ChargedRootTailUnchecked.lean -/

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

/- BEGIN ConsumerFloorPotentialUnchecked.lean -/
/-! A forest potential from a verified lower bound on every successor.
This contains no numerical consumer table. Any concrete table must separately
prove both the baseline growth and the actual successor bound. -/
namespace Erdos1052ConsumerFloorPotential
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (path_bound B_step B_anti)

def potential (T : ℕ → ℕ) (c : ℕ) : ℚ :=
  (1 + 1 / (c : ℚ)) * (((T c : ℚ) + 1) / ((T c : ℚ) - 1))

theorem one_add_le_potential {T : ℕ → ℕ} {c : ℕ} (hT : 2 ≤ T c) :
    1 + 1 / (c : ℚ) ≤ potential T c := by
  have hTq : (2 : ℚ) ≤ T c := by exact_mod_cast hT
  have hB : (1 : ℚ) ≤ ((T c : ℚ) + 1) / ((T c : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  exact le_mul_of_one_le_right (by positivity) hB

theorem potential_nonneg {T : ℕ → ℕ} {c : ℕ} (hT : 2 ≤ T c) :
    (0 : ℚ) ≤ potential T c := by
  have hw : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
  exact hw.trans (one_add_le_potential hT)

theorem potential_le_B {T : ℕ → ℕ} {c : ℕ}
    (hc : 2 ≤ c) (hT : 2 * c ≤ T c + 1) :
    potential T c ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
  B_step hc hT

theorem potential_step {T : ℕ → ℕ} {c p : ℕ}
    (hp : 2 ≤ p) (hTp : 2 * p ≤ T p + 1)
    (hTc : 2 ≤ T c) (hsource : T c ≤ p) :
    (1 + 1 / (c : ℚ)) * potential T p ≤ potential T c := by
  exact mul_le_mul_of_nonneg_left
    ((potential_le_B hp hTp).trans (B_anti hTc hsource)) (by positivity)

theorem floor_path_bound (T g : ℕ → ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 2 ≤ p)
    (hT : ∀ p ∈ P, 2 * p ≤ T p + 1)
    (hsource : ∀ p ∈ P, g p ∈ P → T (g p) ≤ p)
    (hinj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') :
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      ∏ q ∈ P.filter (fun q => g q ∉ P), potential T q := by
  have hT2 : ∀ p ∈ P, 2 ≤ T p := fun p hp => by
    have := hP p hp
    have := hT p hp
    omega
  refine path_bound g (potential T) P.card P rfl
    (fun p hp => by have := hP p hp; omega) ?_ hinj
    (fun p hp => one_add_le_potential (hT2 p hp)) ?_
  · intro p hp hg
    have := hP (g p) hg
    have := hT (g p) hg
    have := hsource p hp hg
    omega
  · intro p hp hg
    exact potential_step (hP p hp) (hT p hp) (hT2 (g p) hg) (hsource p hp hg)

end Erdos1052ConsumerFloorPotential
/- END ConsumerFloorPotentialUnchecked.lean -/

/- BEGIN FiniteMersenneWeightsUnchecked.lean -/
/-! General finite weights; append after SupportedMersenneProductUnchecked.
The previously reviewed supported_product_bound remains unchanged. -/
namespace Erdos1052SupportedMersenneProduct
open scoped BigOperators
open Erdos1052KnownMersenneFloor (supportedPrimes mersenne_alternatives)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (tail_bound)

theorem finite_weight_product_bound (β φ : ℕ → ℚ) (R : Finset ℕ)
    (X Y : List ℕ) (N : ℕ) (hN : 5 ≤ N)
    (hprime : ∀ q ∈ R, q.Prime)
    (hpow : ∀ q ∈ R, ∃ k, q + 1 = 2 ^ k)
    (hRN : ∀ q ∈ R, N ≤ q)
    (hRX : ∀ q ∈ R, q ∉ X) (hRY : ∀ q ∈ R, q ∉ Y)
    (hβ : ∀ q ∈ R, 0 ≤ β q ∧ β q ≤ weight q)
    (hφ : ∀ q ∈ survivors X Y N, 1 ≤ φ q)
    (hβφ : ∀ q ∈ R, q < cutoff → β q ≤ φ q) :
    ∏ q ∈ R, β q ≤ (∏ q ∈ survivors X Y N, φ q) *
      (((cutoff : ℚ) + 1) / ((cutoff : ℚ) - 3)) := by
  classical
  have hsmall : ∏ q ∈ R.filter (fun q => q < cutoff), β q ≤
      ∏ q ∈ survivors X Y N, φ q := by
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
        ∏ q ∈ R.filter (fun q => q < cutoff), φ q :=
      Finset.prod_le_prod
        (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1)
        (fun q hq => hβφ q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
    refine hle.trans (Finset.prod_le_prod_of_subset_of_one_le hsub ?_ ?_)
    · intro q hq
      exact zero_le_one.trans (hφ q (hsub hq))
    · intro q hq _
      exact hφ q hq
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
    (Finset.prod_nonneg fun q hq => zero_le_one.trans (hφ q hq))

end Erdos1052SupportedMersenneProduct
/- END FiniteMersenneWeightsUnchecked.lean -/

/- BEGIN MixedSourceCapacityUnchecked.lean -/
/-! Append after ChargedRootTailUnchecked.  A source may have different
minimum consumers in the two nonzero residue classes modulo three. -/
namespace Erdos1052MixedSourceCapacity
open scoped BigOperators
open Erdos1052ChargedRootTail (mixed gamma gamma_anti gamma_one_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti)

def capacity (K J : ℕ) : ℚ :=
  max (((K : ℚ) + 1) / ((K : ℚ) - 1)) (gamma J)

theorem one_le_capacity {K J : ℕ} (hJ : 2 ≤ J) :
    (1 : ℚ) ≤ capacity K J :=
  (gamma_one_le hJ).trans (le_max_right _ _)

theorem mixed_le_capacity {q K J : ℕ} (hK : 2 ≤ K) (hJ : 2 ≤ J)
    (hplain : q % 3 ≠ 2 → K ≤ q) (hcharged : q % 3 = 2 → J ≤ q) :
    mixed q ≤ capacity K J := by
  by_cases hq : q % 3 = 2
  · simpa only [mixed, if_pos hq, capacity] using
      (gamma_anti hJ (hcharged hq)).trans (le_max_right _ _)
  · simpa only [mixed, if_neg hq, capacity] using
      (B_anti hK (hplain hq)).trans (le_max_left _ _)

/-- Injecting roots into distinct sources permits an arbitrary source capacity. -/
theorem individual_capacity_bound {R O : Finset ℕ} {g : ℕ → ℕ}
    {β κ : ℕ → ℚ} (hβ : ∀ q ∈ R, 0 ≤ β q)
    (hκ : ∀ c ∈ O, 1 ≤ κ c) (hcap : ∀ q ∈ R, β q ≤ κ (g q))
    (hgO : ∀ q ∈ R, g q ∈ O) (hinj : Set.InjOn g R) :
    ∏ q ∈ R, β q ≤ ∏ c ∈ O, κ c := by
  classical
  have hsub : R.image g ⊆ O := by
    intro c hc
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc
    exact hgO q hq
  have hfirst : ∏ q ∈ R, β q ≤ ∏ q ∈ R, κ (g q) :=
    Finset.prod_le_prod hβ hcap
  have hlast : ∏ c ∈ R.image g, κ c ≤ ∏ c ∈ O, κ c :=
    Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun c hc => zero_le_one.trans (hκ c (hsub hc)))
      (fun c hc _ => hκ c hc)
  rw [Finset.prod_image hinj] at hlast
  exact hfirst.trans hlast

end Erdos1052MixedSourceCapacity
/- END MixedSourceCapacityUnchecked.lean -/

/- BEGIN MonotoneCapacityListUnchecked.lean -/
/-! Finite candidate capacity for an arbitrary decreasing weight at least one.
Generalizes SourceCapacityListUnchecked, adapted from @adammcarter list_bound.
This supports both ordinary forest weights and the charged-root gamma weight.
Append as an independent helper; not yet kernel checked. -/
namespace Erdos1052MonotoneCapacityList
open scoped BigOperators
variable {w : ℕ → ℚ}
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
/- END MonotoneCapacityListUnchecked.lean -/

/- BEGIN OddSevenForcesFiveUnchecked.lean -/
/-!
A short analytic strengthening of @ChristFollower873461 PR45381.
The accepted reduction only forces one of5,11,17. The mixed forest potential
and a distinct-root ledger force5 itself. Append after the common256/243 Ctx,
ChargedRootTail, MonotoneCapacityList, KnownMersenneFloor, and
SupportedMersenneProduct. No finite search certificate is used here.
-/
namespace Erdos1052OddSevenForcesFive
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate (Ctx balance_q)
open Erdos1052ChargedRootTail
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child two_pow_of_no_odd_prime)

private theorem pow_dvd_nat {i j : ℕ} (hij : i ≤ j) : (3 : ℕ) ^ i ∣ 3 ^ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact ⟨3 ^ d, by rw [pow_add]⟩

/-- The only eligible free charged roots below47 are11 and17. -/
theorem small_charged_root {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hq5 : q ≠ 5) (hq23 : q ≠ 23) (h3 : 3 ∣ q + 1)
    (hfree : ∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) :
    q = 11 ∨ q = 17 ∨ 47 ≤ q := by
  by_cases hq47 : 47 ≤ q
  · exact Or.inr (Or.inr hq47)
  have h5 : ¬ 5 ∣ q + 1 := by
    intro hd
    have := hfree 5 (by norm_num) (by norm_num) hd
    norm_num at this
  have h7 : ¬ 7 ∣ q + 1 := by
    intro hd
    have := hfree 7 (by norm_num) (by norm_num) hd
    norm_num at this
  have hq46 : q ≤ 46 := by omega
  interval_cases q <;> first | omega | (norm_num at hq; done) | (norm_num at h3; done) | (norm_num at h5; done) | (norm_num at h7; done)

private theorem one_exception_capacity {R : Finset ℕ} {n : ℕ}
    (hR : ∀ q ∈ R, q = 11 ∨ 47 ≤ q) (hc : R.card ≤ n) :
    ∏ q ∈ R, gamma q ≤ (([11].take n).map gamma).prod * gamma 47 ^ (n - 1) := by
  apply Erdos1052MonotoneCapacityList.capacity_bound (fun _ h => gamma_one_le h) gamma_anti
    (L := 47) (lb := 2) (hs := [11]) (good := fun q => q = 11 ∨ 47 ≤ q)
    (by norm_num) (by simp) (by simp)
  · intro q hq _ hlt
    rcases hq with rfl | hq
    · simp
    · omega
  · intro q hq
    exact ⟨hR q hq, by rcases hR q hq with rfl | h; all_goals omega,
      by rcases hR q hq with rfl | h; all_goals omega⟩
  · exact hc

/--17 spends two factors of3, and11 can occur only once. -/
theorem charged_roots_bound {a : ℕ} {P R : Finset ℕ} (C : Ctx P a)
    (hRP : R ⊆ P) (h5 : 5 ∉ P) (h23 : 23 ∉ P)
    (h3 : ∀ q ∈ R, 3 ∣ q + 1)
    (hfree : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) :
    ∏ q ∈ R, gamma q ≤ (3072 / 2387 : ℚ) := by
  classical
  have hsmall : ∀ q ∈ R, q = 11 ∨ q = 17 ∨ 47 ≤ q := fun q hq =>
    small_charged_root (C.hP q (hRP hq)).1 (C.hP q (hRP hq)).2
      (fun he => h5 (he ▸ hRP hq)) (fun he => h23 (he ▸ hRP hq))
      (h3 q hq) (hfree q hq)
  have hproddiv : (∏ q ∈ R, (q + 1)) ∣ ∏ q ∈ P, (q + 1) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hRP
  have hd : 3 ^ R.card ∣ ∏ q ∈ R, (q + 1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ h3
  have hc4 : R.card ≤ 4 := by
    by_contra hh
    exact C.led ((pow_dvd_nat (by omega : 5 ≤ R.card)).trans (hd.trans hproddiv))
  by_cases h17 : 17 ∈ R
  · have hc2 : (R.erase 17).card ≤ 2 := by
      have hd' : 3 ^ (R.erase 17).card ∣ ∏ q ∈ R.erase 17, (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => h3 q (Finset.mem_of_mem_erase hq)
      have hd2 : 3 ^ ((R.erase 17).card + 2) ∣ ∏ q ∈ R, (q + 1) := by
        rw [← Finset.mul_prod_erase R (fun q : ℕ => q + 1) h17, pow_add]
        simpa only [mul_comm] using
          (Nat.mul_dvd_mul (by norm_num : 3 ^ 2 ∣ 17 + 1) hd')
      by_contra hh
      exact C.led ((pow_dvd_nat (by omega : 5 ≤ (R.erase 17).card + 2)).trans
        (hd2.trans hproddiv))
    have hb := one_exception_capacity (R := R.erase 17) (n := 2)
      (fun q hq => by
        rcases hsmall q (Finset.mem_of_mem_erase hq) with he | he | hge
        · exact Or.inl he
        · exact (Finset.ne_of_mem_erase hq he).elim
        · exact Or.inr hge) hc2
    have hb' : (∏ q ∈ R.erase 17, gamma q) ≤ (256 / 217 : ℚ) := by
      norm_num [gamma] at hb ⊢
      exact hb
    rw [← Finset.mul_prod_erase R gamma h17]
    have hh := mul_le_mul_of_nonneg_left hb' (gamma_nonneg (by norm_num : 2 ≤ 17))
    norm_num [gamma] at hh ⊢
    exact hh
  · have hb := one_exception_capacity (R := R) (n := 4)
      (fun q hq => by
        rcases hsmall q hq with he | he | hge
        · exact Or.inl he
        · exact (h17 (he ▸ hq)).elim
        · exact Or.inr hge) hc4
    have hb' : (∏ q ∈ R, gamma q) ≤ (262144 / 208537 : ℚ) := by
      norm_num [gamma] at hb ⊢
      exact hb
    linarith only [hb']

private theorem mersenne_numerical :
    (∏ q ∈ Erdos1052SupportedMersenneProduct.survivors [] [] 5,
      Erdos1052SupportedMersenneProduct.weight q) *
      (((Erdos1052SupportedMersenneProduct.cutoff : ℚ) + 1) /
        ((Erdos1052SupportedMersenneProduct.cutoff : ℚ) - 3)) ≤ (29 / 20 : ℚ) := by
  decide +kernel

/-- Every normalized odd e7 residual kernel with a>=128 contains5. -/
theorem five_mem {a : ℕ} {P : Finset ℕ} (C : Ctx P a)
    (h3 : 3 ∉ P) (h23 : 23 ∉ P) : 5 ∈ P := by
  classical
  by_contra h5
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hginfo : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P := by
    intro p hp h1
    obtain ⟨hc, hc2, hc3⟩ := (hg p).2.2.1 h1
    have hc3' : g p ≠ 3 := by simpa only [Finset.mem_singleton] using hc3
    exact ⟨hc, hc2, hc3', C.s1 _ hc hc2 hc3' p hp (hg p).1⟩
  have hginj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p' := by
    intro p hp p' hp' hgp he
    have h1 : g p ≠ 1 := by
      intro hbad
      have := (C.hP (g p) hgp).1
      rw [hbad] at this
      exact Nat.not_prime_one this
    obtain ⟨hc, hc2, hc3, _⟩ := hginfo p hp h1
    have hd' : g p ∣ p' + 1 := by rw [he]; exact (hg p').1
    exact C.s3 _ hc hc2 hc3 p hp p' hp' (hg p).1 hd' 
  let R := P.filter (fun q => g q ∉ P)
  have hRP : R ⊆ P := Finset.filter_subset _ _
  have hroot : ∀ q ∈ R, g q = 1 := by
    intro q hq
    by_contra h1
    exact (Finset.mem_filter.mp hq).2 (hginfo q (hRP hq) h1).2.2.2
  have hfree : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc hc2 hd
    have := (hg q).2.1 (hroot q hq) c hc hc2 hd
    simpa only [Finset.mem_singleton] using this
  have hge5 : ∀ q ∈ P, 5 ≤ q := by
    intro q hq
    have ho := (C.hP q hq).1.eq_two_or_odd.resolve_left (C.hP q hq).2
    have hp := (C.hP q hq).1.two_le
    have hn3 : q ≠ 3 := fun he => h3 (he ▸ hq)
    omega
  have hcharged : ∏ q ∈ R.filter (fun q => 3 ∣ q + 1), mixed q ≤ (3072 / 2387 : ℚ) := by
    calc
      (∏ q ∈ R.filter (fun q => 3 ∣ q + 1), mixed q) =
          ∏ q ∈ R.filter (fun q => 3 ∣ q + 1), gamma q := by
        apply Finset.prod_congr rfl
        intro q hq
        exact mixed_eq_gamma_of_three_dvd (Finset.mem_filter.mp hq).2
      _ ≤ _ := charged_roots_bound C
        (fun q hq => hRP (Finset.mem_filter.mp hq).1) h5 h23
        (fun q hq => (Finset.mem_filter.mp hq).2)
        (fun q hq => hfree q (Finset.mem_filter.mp hq).1)
  have hpure : ∀ q ∈ R.filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k := by
    intro q hq
    refine two_pow_of_no_odd_prime fun c hc hc2 hd => ?_
    have he := hfree q (Finset.mem_filter.mp hq).1 c hc hc2 hd
    exact (Finset.mem_filter.mp hq).2 (he ▸ hd)
  have hmers : ∏ q ∈ R.filter (fun q => ¬ 3 ∣ q + 1), mixed q ≤ (29 / 20 : ℚ) := by
    apply le_trans (Erdos1052SupportedMersenneProduct.supported_product_bound
      mixed (R.filter (fun q => ¬ 3 ∣ q + 1)) [] [] 5 (by omega)
      (fun q hq => (C.hP q (hRP (Finset.mem_filter.mp hq).1)).1) hpure
      (fun q hq => hge5 q (hRP (Finset.mem_filter.mp hq).1))
      (by simp) (by simp) ?_) mersenne_numerical
    intro q hq
    have hq2 := (C.hP q (hRP (Finset.mem_filter.mp hq).1)).1.two_le
    exact ⟨mixed_nonneg hq2, mixed_le_B hq2⟩
  have hpath : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ R, mixed q :=
    mixed_path_bound g P C.hP (fun p _ _ => (hg p).1) hginj
  have hupper : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ (22272 / 11935 : ℚ) := by
    apply hpath.trans
    rw [← Finset.prod_filter_mul_prod_filter_not R (fun q => 3 ∣ q + 1) mixed]
    have hh := mul_le_mul hcharged hmers
      (Finset.prod_nonneg fun q hq => mixed_nonneg
        (C.hP q (hRP (Finset.mem_filter.mp hq).1)).1.two_le)
      (by norm_num : (0 : ℚ) ≤ 3072 / 2387)
    norm_num at hh ⊢
    exact hh
  have hbal := balance_q C
  have hseed : (1 : ℚ) / 2 ^ a ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hcoef : (1 + 1 / (2 : ℚ) ^ a) * (256 / 243) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) := by
    exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  have hchain := mul_le_mul hcoef hupper
    (Finset.prod_nonneg fun q hq => by positivity)
    (by positivity : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243))
  have hgap : (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) * (22272 / 11935) < 2 := by norm_num
  nlinarith only [hbal, hchain, hgap]

/-- A fixed set of already present primes reserves its full3-adic charge. -/
theorem charged_budget_reserved {a k : ℕ} {P T K : Finset ℕ} (C : Ctx P a)
    (hTP : T ⊆ P) (hKP : K ⊆ P) (hdisj : Disjoint T K)
    (hK : 3 ^ k ∣ ∏ q ∈ K, (q + 1)) (hT : ∀ q ∈ T, 3 ∣ q + 1) :
    T.card + k ≤ 4 := by
  have hdT : 3 ^ T.card ∣ ∏ q ∈ T, (q + 1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hT
  have hd : 3 ^ (T.card + k) ∣ ∏ q ∈ T ∪ K, (q + 1) := by
    rw [pow_add, Finset.prod_union hdisj]
    exact Nat.mul_dvd_mul hdT hK
  have hsub : T ∪ K ⊆ P := Finset.union_subset hTP hKP
  have hfull := hd.trans (Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q + 1) hsub)
  by_contra hh
  exact C.led ((pow_dvd_nat (by omega : 5 ≤ T.card + k)).trans hfull)

/-- With5 already present, the remaining charged roots cost at mostgamma11*gamma17. -/
theorem charged_roots_bound_with_five {a : ℕ} {P R : Finset ℕ} (C : Ctx P a)
    (hRP : R ⊆ P) (h5 : 5 ∈ P) (h23 : 23 ∉ P)
    (h3 : ∀ q ∈ R, 3 ∣ q + 1)
    (hfree : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) :
    ∏ q ∈ R, gamma q ≤ (128 / 77 : ℚ) := by
  classical
  let T := R.erase 5
  have hTR : T ⊆ R := Finset.erase_subset _ _
  have hTP : T ⊆ P := hTR.trans hRP
  have hT5 : 5 ∉ T := Finset.notMem_erase _ _
  have hT3 : ∀ q ∈ T, 3 ∣ q + 1 := fun q hq => h3 q (hTR hq)
  have hsmall : ∀ q ∈ T, q = 11 ∨ q = 17 ∨ 47 ≤ q := fun q hq =>
    small_charged_root (C.hP q (hTP hq)).1 (C.hP q (hTP hq)).2
      (fun he => hT5 (he ▸ hq)) (fun he => h23 (he ▸ hTP hq))
      (hT3 q hq) (hfree q (hTR hq))
  have hdisj : Disjoint T ({5} : Finset ℕ) := by
    apply Finset.disjoint_left.mpr
    intro q hq hk
    have he := Finset.mem_singleton.mp hk
    exact hT5 (he ▸ hq)
  have hc3 : T.card ≤ 3 := by
    have hh := charged_budget_reserved C hTP
      (Finset.singleton_subset_iff.mpr h5) hdisj
      (by norm_num : 3 ^ 1 ∣ ∏ q ∈ ({5} : Finset ℕ), (q + 1)) hT3
    omega
  have hTbound : (∏ q ∈ T, gamma q) ≤ (96 / 77 : ℚ) := by
    by_cases h17 : 17 ∈ T
    · have hdisj' : Disjoint (T.erase 17) ({5, 17} : Finset ℕ) := by
        apply Finset.disjoint_left.mpr
        intro q hq hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact hT5 (Finset.mem_of_mem_erase hq)
        · exact Finset.notMem_erase _ _ hq
      have hc1 : (T.erase 17).card ≤ 1 := by
        have hh := charged_budget_reserved C ((Finset.erase_subset _ _).trans hTP)
          (show ({5, 17} : Finset ℕ) ⊆ P by
            simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨h5, hTP h17⟩) hdisj'
          (by norm_num : 3 ^ 3 ∣ ∏ q ∈ ({5, 17} : Finset ℕ), (q + 1))
          (fun q hq => hT3 q (Finset.mem_of_mem_erase hq))
        omega
      have hb := one_exception_capacity (R := T.erase 17) (n := 1)
        (fun q hq => by
          rcases hsmall q (Finset.mem_of_mem_erase hq) with he | he | hge
          · exact Or.inl he
          · exact (Finset.ne_of_mem_erase hq he).elim
          · exact Or.inr hge) hc1
      have hb' : (∏ q ∈ T.erase 17, gamma q) ≤ (8 / 7 : ℚ) := by
        norm_num [gamma] at hb ⊢
        exact hb
      rw [← Finset.mul_prod_erase T gamma h17]
      have hh := mul_le_mul_of_nonneg_left hb' (gamma_nonneg (by norm_num : 2 ≤ 17))
      norm_num [gamma] at hh ⊢
      exact hh
    · have hb := one_exception_capacity (R := T) (n := 3)
        (fun q hq => by
          rcases hsmall q hq with he | he | hge
          · exact Or.inl he
          · exact (h17 (he ▸ hq)).elim
          · exact Or.inr hge) hc3
      have hb' : (∏ q ∈ T, gamma q) ≤ (8192 / 6727 : ℚ) := by
        norm_num [gamma] at hb ⊢
        exact hb
      linarith only [hb']
  by_cases h5R : 5 ∈ R
  · rw [← Finset.mul_prod_erase R gamma h5R]
    have hh := mul_le_mul_of_nonneg_left hTbound (gamma_nonneg (by norm_num : 2 ≤ 5))
    norm_num [T, gamma] at hh ⊢
    exact hh
  · have hTR' : T = R := Finset.erase_eq_of_notMem h5R
    rw [hTR'] at hTbound
    linarith only [hTbound]

private theorem mersenne_without_seven_numerical :
    (∏ q ∈ Erdos1052SupportedMersenneProduct.survivors [] [7] 5,
      Erdos1052SupportedMersenneProduct.weight q) *
      (((Erdos1052SupportedMersenneProduct.cutoff : ℚ) + 1) /
        ((Erdos1052SupportedMersenneProduct.cutoff : ℚ) - 3)) ≤ (11 / 10 : ℚ) := by
  decide +kernel

/-- Once5 is present, every normalized odd e7 residual kernel also contains7. -/
theorem seven_mem {a : ℕ} {P : Finset ℕ} (C : Ctx P a)
    (h3 : 3 ∉ P) (h23 : 23 ∉ P) (h5 : 5 ∈ P) : 7 ∈ P := by
  classical
  by_contra h7
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hginfo : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P := by
    intro p hp h1
    obtain ⟨hc, hc2, hc3⟩ := (hg p).2.2.1 h1
    have hc3' : g p ≠ 3 := by simpa only [Finset.mem_singleton] using hc3
    exact ⟨hc, hc2, hc3', C.s1 _ hc hc2 hc3' p hp (hg p).1⟩
  have hginj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p' := by
    intro p hp p' hp' hgp he
    have h1 : g p ≠ 1 := by
      intro hbad
      have := (C.hP (g p) hgp).1
      rw [hbad] at this
      exact Nat.not_prime_one this
    obtain ⟨hc, hc2, hc3, _⟩ := hginfo p hp h1
    have hd' : g p ∣ p' + 1 := by rw [he]; exact (hg p').1
    exact C.s3 _ hc hc2 hc3 p hp p' hp' (hg p).1 hd' 
  let R := P.filter (fun q => g q ∉ P)
  have hRP : R ⊆ P := Finset.filter_subset _ _
  have hroot : ∀ q ∈ R, g q = 1 := by
    intro q hq
    by_contra h1
    exact (Finset.mem_filter.mp hq).2 (hginfo q (hRP hq) h1).2.2.2
  have hfree : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc hc2 hd
    have := (hg q).2.1 (hroot q hq) c hc hc2 hd
    simpa only [Finset.mem_singleton] using this
  have hge5 : ∀ q ∈ P, 5 ≤ q := by
    intro q hq
    have ho := (C.hP q hq).1.eq_two_or_odd.resolve_left (C.hP q hq).2
    have hp := (C.hP q hq).1.two_le
    have hn3 : q ≠ 3 := fun he => h3 (he ▸ hq)
    omega
  have hcharged : ∏ q ∈ R.filter (fun q => 3 ∣ q + 1), mixed q ≤ (128 / 77 : ℚ) := by
    calc
      (∏ q ∈ R.filter (fun q => 3 ∣ q + 1), mixed q) =
          ∏ q ∈ R.filter (fun q => 3 ∣ q + 1), gamma q := by
        apply Finset.prod_congr rfl
        intro q hq
        exact mixed_eq_gamma_of_three_dvd (Finset.mem_filter.mp hq).2
      _ ≤ _ := charged_roots_bound_with_five C
        (fun q hq => hRP (Finset.mem_filter.mp hq).1) h5 h23
        (fun q hq => (Finset.mem_filter.mp hq).2)
        (fun q hq => hfree q (Finset.mem_filter.mp hq).1)
  have hpure : ∀ q ∈ R.filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k := by
    intro q hq
    refine two_pow_of_no_odd_prime fun c hc hc2 hd => ?_
    have he := hfree q (Finset.mem_filter.mp hq).1 c hc hc2 hd
    exact (Finset.mem_filter.mp hq).2 (he ▸ hd)
  have hmers : ∏ q ∈ R.filter (fun q => ¬ 3 ∣ q + 1), mixed q ≤ (11 / 10 : ℚ) := by
    apply le_trans (Erdos1052SupportedMersenneProduct.supported_product_bound
      mixed (R.filter (fun q => ¬ 3 ∣ q + 1)) [] [7] 5 (by omega)
      (fun q hq => (C.hP q (hRP (Finset.mem_filter.mp hq).1)).1) hpure
      (fun q hq => hge5 q (hRP (Finset.mem_filter.mp hq).1))
      (by simp) (by
        intro q hq hh
        have he : q = 7 := by simpa using hh
        exact h7 (he ▸ hRP (Finset.mem_filter.mp hq).1)) ?_)
      mersenne_without_seven_numerical
    intro q hq
    have hq2 := (C.hP q (hRP (Finset.mem_filter.mp hq).1)).1.two_le
    exact ⟨mixed_nonneg hq2, mixed_le_B hq2⟩
  have hpath : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ R, mixed q :=
    mixed_path_bound g P C.hP (fun p _ _ => (hg p).1) hginj
  have hupper : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ (704 / 385 : ℚ) := by
    apply hpath.trans
    rw [← Finset.prod_filter_mul_prod_filter_not R (fun q => 3 ∣ q + 1) mixed]
    have hh := mul_le_mul hcharged hmers
      (Finset.prod_nonneg fun q hq => mixed_nonneg
        (C.hP q (hRP (Finset.mem_filter.mp hq).1)).1.two_le)
      (by norm_num : (0 : ℚ) ≤ 128 / 77)
    norm_num at hh ⊢
    exact hh
  have hbal := balance_q C
  have hseed : (1 : ℚ) / 2 ^ a ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hcoef : (1 + 1 / (2 : ℚ) ^ a) * (256 / 243) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) := by
    exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  have hchain := mul_le_mul hcoef hupper
    (Finset.prod_nonneg fun q hq => by positivity)
    (by positivity : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243))
  have hgap : (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) * (704 / 385) < 2 := by norm_num
  nlinarith only [hbal, hchain, hgap]
end Erdos1052OddSevenForcesFive
/- END OddSevenForcesFiveUnchecked.lean -/

/- BEGIN OddSevenForcesThirteenUnchecked.lean -/
/-! If5 is present but11 and17 are absent,13 is forced. The missing consumer13
raises the successor floor of7 to41. Append after OddSevenForcesFive and the
finite weighted-Mersenne helper. This file does not alter the locked V4 helpers. -/
namespace Erdos1052OddSevenForcesThirteen
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate (Ctx balance_q)
open Erdos1052ChargedRootTail
open Erdos1052OddSevenForcesFive (small_charged_root charged_budget_reserved)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child two_pow_of_no_odd_prime path_bound two_mul_le B_anti)

def beta (q : ℕ) : ℚ := if q = 7 then 6 / 5 else mixed q

def mersenneWeight (q : ℕ) : ℚ :=
  if q = 7 then 6 / 5 else Erdos1052SupportedMersenneProduct.weight q

theorem beta_le_mixed {q : ℕ} (hq : 2 ≤ q) : beta q ≤ mixed q := by
  by_cases he : q = 7
  · subst q
    norm_num [beta, mixed]
  · simp only [beta, if_neg he]
    exact le_rfl

theorem beta_le_B {q : ℕ} (hq : 2 ≤ q) :
    beta q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
  (beta_le_mixed hq).trans (mixed_le_B hq)

theorem one_add_le_beta {q : ℕ} (hq : 2 ≤ q) :
    1 + 1 / (q : ℚ) ≤ beta q := by
  by_cases he : q = 7
  · subst q
    norm_num [beta]
  · simpa only [beta, if_neg he] using one_add_le_mixed hq

theorem beta_nonneg {q : ℕ} (hq : 2 ≤ q) : (0 : ℚ) ≤ beta q :=
  (show (0 : ℚ) ≤ 1 + 1 / (q : ℚ) by positivity).trans (one_add_le_beta hq)

theorem consumer_seven {p : ℕ} (hp : p.Prime) (hp13 : p ≠ 13)
    (hd : 7 ∣ p + 1) : 41 ≤ p := by
  by_contra hh
  have hp40 : p ≤ 40 := by omega
  interval_cases p <;> first | omega | (norm_num at hp; done) | (norm_num at hd; done)

theorem beta_step {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp13 : p ≠ 13) (hd : c ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * beta p ≤ beta c := by
  by_cases hc7 : c = 7
  · subst c
    have hlarge := consumer_seven hp hp13 hd
    have hb := (beta_le_B hp.two_le).trans (B_anti (by norm_num : 2 ≤ 41) hlarge)
    have hh := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 1 + 1 / (7 : ℚ))
    norm_num [beta] at hh ⊢
    exact hh
  · have hh := mul_le_mul_of_nonneg_left (beta_le_mixed hp.two_le)
      (by positivity : (0 : ℚ) ≤ 1 + 1 / (c : ℚ))
    simpa only [beta, if_neg hc7] using hh.trans (mixed_step hc hc2 hp hp2 hd)

theorem beta_eq_gamma {q : ℕ} (hq : 3 ∣ q + 1) : beta q = gamma q := by
  have hn7 : q ≠ 7 := by intro he; subst q; norm_num at hq
  rw [beta, if_neg hn7, mixed_eq_gamma_of_three_dvd hq]

private theorem small_remaining_root {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hq5 : q ≠ 5) (hq11 : q ≠ 11) (hq17 : q ≠ 17) (hq23 : q ≠ 23)
    (h3 : 3 ∣ q + 1)
    (hfree : ∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) :
    q = 47 ∨ q = 53 ∨ 71 ≤ q := by
  have hge47 : 47 ≤ q := by
    rcases small_charged_root hq hq2 hq5 hq23 h3 hfree with h | h | h
    · exact (hq11 h).elim
    · exact (hq17 h).elim
    · exact h
  by_cases hge71 : 71 ≤ q
  · exact Or.inr (Or.inr hge71)
  have h5 : ¬ 5 ∣ q + 1 := by
    intro hd
    have := hfree 5 (by norm_num) (by norm_num) hd
    norm_num at this
  have hle70 : q ≤ 70 := by omega
  interval_cases q <;> first | omega | (norm_num at hq; done) | (norm_num at h3; done) | (norm_num at h5; done)

/-- After reserving the known5, at most three distinct free charged roots remain. -/
theorem charged_roots_bound {a : ℕ} {P R : Finset ℕ} (C : Ctx P a)
    (hRP : R ⊆ P) (h5 : 5 ∈ P) (h11 : 11 ∉ P) (h17 : 17 ∉ P) (h23 : 23 ∉ P)
    (h3 : ∀ q ∈ R, 3 ∣ q + 1)
    (hfree : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) :
    ∏ q ∈ R, gamma q ≤ (73728 / 50995 : ℚ) := by
  classical
  let T := R.erase 5
  have hTR : T ⊆ R := Finset.erase_subset _ _
  have hTP : T ⊆ P := hTR.trans hRP
  have hT5 : 5 ∉ T := Finset.notMem_erase _ _
  have hT3 : ∀ q ∈ T, 3 ∣ q + 1 := fun q hq => h3 q (hTR hq)
  have hsmall : ∀ q ∈ T, q = 47 ∨ q = 53 ∨ 71 ≤ q := fun q hq =>
    small_remaining_root (C.hP q (hTP hq)).1 (C.hP q (hTP hq)).2
      (fun he => hT5 (he ▸ hq)) (fun he => h11 (he ▸ hTP hq))
      (fun he => h17 (he ▸ hTP hq)) (fun he => h23 (he ▸ hTP hq))
      (hT3 q hq) (hfree q (hTR hq))
  have hdisj : Disjoint T ({5} : Finset ℕ) := by
    apply Finset.disjoint_left.mpr
    intro q hq hk
    have he := Finset.mem_singleton.mp hk
    exact hT5 (he ▸ hq)
  have hc3 : T.card ≤ 3 := by
    have hh := charged_budget_reserved C hTP
      (Finset.singleton_subset_iff.mpr h5) hdisj
      (by norm_num : 3 ^ 1 ∣ ∏ q ∈ ({5} : Finset ℕ), (q + 1)) hT3
    omega
  have hb := Erdos1052MonotoneCapacityList.capacity_bound
    (w := gamma) (fun _ h => gamma_one_le h) gamma_anti
    (L := 71) (lb := 2) (n := 3) (hs := [47, 53])
    (good := fun q => q = 47 ∨ q = 53 ∨ 71 ≤ q)
    (R := T) (by norm_num) (by decide) (by simp)
    (by
      intro q hq _ hlt
      rcases hq with rfl | rfl | hge
      · simp
      · simp
      · omega)
    (by
      intro q hq
      exact ⟨hsmall q hq, by rcases hsmall q hq with rfl | rfl | h; all_goals omega,
        by rcases hsmall q hq with rfl | rfl | h; all_goals omega⟩) hc3
  have hb' : (∏ q ∈ T, gamma q) ≤ (55296 / 50995 : ℚ) := by
    norm_num [gamma] at hb ⊢
    exact hb
  by_cases h5R : 5 ∈ R
  · rw [← Finset.mul_prod_erase R gamma h5R]
    have hh := mul_le_mul_of_nonneg_left hb' (gamma_nonneg (by norm_num : 2 ≤ 5))
    norm_num [T, gamma] at hh ⊢
    exact hh
  · have hTR' : T = R := Finset.erase_eq_of_notMem h5R
    rw [hTR'] at hb'
    linarith only [hb']

private theorem mersenne_numerical :
    (∏ q ∈ Erdos1052SupportedMersenneProduct.survivors [] [] 5, mersenneWeight q) *
      (((Erdos1052SupportedMersenneProduct.cutoff : ℚ) + 1) /
        ((Erdos1052SupportedMersenneProduct.cutoff : ℚ) - 3)) ≤ (327 / 250 : ℚ) := by
  decide +kernel

/-- If11 and17 are absent, the normalized kernel contains13. -/
theorem thirteen_mem {a : ℕ} {P : Finset ℕ} (C : Ctx P a)
    (h3 : 3 ∉ P) (h23 : 23 ∉ P) (h5 : 5 ∈ P)
    (h11 : 11 ∉ P) (h17 : 17 ∉ P) : 13 ∈ P := by
  classical
  by_contra h13
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hginfo : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P := by
    intro p hp h1
    obtain ⟨hc, hc2, hc3⟩ := (hg p).2.2.1 h1
    have hc3' : g p ≠ 3 := by simpa only [Finset.mem_singleton] using hc3
    exact ⟨hc, hc2, hc3', C.s1 _ hc hc2 hc3' p hp (hg p).1⟩
  have hginj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p' := by
    intro p hp p' hp' hgp he
    have h1 : g p ≠ 1 := by
      intro hbad
      have := (C.hP (g p) hgp).1
      rw [hbad] at this
      exact Nat.not_prime_one this
    obtain ⟨hc, hc2, hc3, _⟩ := hginfo p hp h1
    have hd' : g p ∣ p' + 1 := by rw [he]; exact (hg p').1
    exact C.s3 _ hc hc2 hc3 p hp p' hp' (hg p).1 hd' 
  let R := P.filter (fun q => g q ∉ P)
  have hRP : R ⊆ P := Finset.filter_subset _ _
  have hroot : ∀ q ∈ R, g q = 1 := by
    intro q hq
    by_contra h1
    exact (Finset.mem_filter.mp hq).2 (hginfo q (hRP hq) h1).2.2.2
  have hfree : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc hc2 hd
    have := (hg q).2.1 (hroot q hq) c hc hc2 hd
    simpa only [Finset.mem_singleton] using this
  have hge5 : ∀ q ∈ P, 5 ≤ q := by
    intro q hq
    have ho := (C.hP q hq).1.eq_two_or_odd.resolve_left (C.hP q hq).2
    have hp := (C.hP q hq).1.two_le
    have hn3 : q ≠ 3 := fun he => h3 (he ▸ hq)
    omega
  have hcharged : ∏ q ∈ R.filter (fun q => 3 ∣ q + 1), beta q ≤ (73728 / 50995 : ℚ) := by
    calc
      (∏ q ∈ R.filter (fun q => 3 ∣ q + 1), beta q) =
          ∏ q ∈ R.filter (fun q => 3 ∣ q + 1), gamma q := by
        apply Finset.prod_congr rfl
        intro q hq
        exact beta_eq_gamma (Finset.mem_filter.mp hq).2
      _ ≤ _ := charged_roots_bound C
        (fun q hq => hRP (Finset.mem_filter.mp hq).1) h5 h11 h17 h23
        (fun q hq => (Finset.mem_filter.mp hq).2)
        (fun q hq => hfree q (Finset.mem_filter.mp hq).1)
  have hpure : ∀ q ∈ R.filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k := by
    intro q hq
    refine two_pow_of_no_odd_prime fun c hc hc2 hd => ?_
    have he := hfree q (Finset.mem_filter.mp hq).1 c hc hc2 hd
    exact (Finset.mem_filter.mp hq).2 (he ▸ hd)
  have hmers : ∏ q ∈ R.filter (fun q => ¬ 3 ∣ q + 1), beta q ≤ (327 / 250 : ℚ) := by
    apply le_trans (Erdos1052SupportedMersenneProduct.finite_weight_product_bound
      beta mersenneWeight (R.filter (fun q => ¬ 3 ∣ q + 1)) [] [] 5 (by omega)
      (fun q hq => (C.hP q (hRP (Finset.mem_filter.mp hq).1)).1) hpure
      (fun q hq => hge5 q (hRP (Finset.mem_filter.mp hq).1))
      (by simp) (by simp) ?_ ?_ ?_) mersenne_numerical
    · intro q hq
      have hq2 := (C.hP q (hRP (Finset.mem_filter.mp hq).1)).1.two_le
      exact ⟨beta_nonneg hq2, beta_le_B hq2⟩
    · intro q hq
      by_cases he : q = 7
      · subst q
        norm_num [mersenneWeight]
      · have hge := Erdos1052SupportedMersenneProduct.survivor_ge hq
        simpa only [mersenneWeight, if_neg he] using
          Erdos1052SupportedMersenneProduct.one_le_weight (by omega : 2 ≤ q)
    · intro q hq _
      by_cases he : q = 7
      · subst q
        norm_num [beta, mersenneWeight]
      · have hq2 := (C.hP q (hRP (Finset.mem_filter.mp hq).1)).1.two_le
        simpa only [mersenneWeight, if_neg he, Erdos1052SupportedMersenneProduct.weight] using beta_le_B hq2
  have hpath : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ R, beta q := by
    refine path_bound g beta P.card P rfl (fun p hp => (C.hP p hp).1.pos)
      ?_ hginj (fun p hp => one_add_le_beta (C.hP p hp).1.two_le) ?_
    · intro p hp hgp
      have hh := two_mul_le (C.hP (g p) hgp).1 (C.hP (g p) hgp).2
        (C.hP p hp).1 (C.hP p hp).2 (hg p).1
      have := (C.hP (g p) hgp).1.two_le
      omega
    · intro p hp hgp
      exact beta_step (C.hP (g p) hgp).1 (C.hP (g p) hgp).2
        (C.hP p hp).1 (C.hP p hp).2 (fun he => h13 (he ▸ hp)) (hg p).1
  have hupper : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ (12054528 / 6374375 : ℚ) := by
    apply hpath.trans
    rw [← Finset.prod_filter_mul_prod_filter_not R (fun q => 3 ∣ q + 1) beta]
    have hh := mul_le_mul hcharged hmers
      (Finset.prod_nonneg fun q hq => beta_nonneg
        (C.hP q (hRP (Finset.mem_filter.mp hq).1)).1.two_le)
      (by norm_num : (0 : ℚ) ≤ 73728 / 50995)
    norm_num at hh ⊢
    exact hh
  have hbal := balance_q C
  have hseed : (1 : ℚ) / 2 ^ a ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hcoef : (1 + 1 / (2 : ℚ) ^ a) * (256 / 243) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) := by
    exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  have hchain := mul_le_mul hcoef hupper
    (Finset.prod_nonneg fun q hq => by positivity)
    (by positivity : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243))
  have hgap : (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) * (12054528 / 6374375) < 2 := by norm_num
  nlinarith only [hbal, hchain, hgap]

end Erdos1052OddSevenForcesThirteen
/- END OddSevenForcesThirteenUnchecked.lean -/

/- BEGIN ElevenComponentsNormalizationUnchecked.lean -/
/-! Component partition and normalization for the residual sole-3^11 balance.
Adapted from @drdedge, PR47497; eight-charge normalization and exceptional
charge-three/five cases are new. This file contains no finite certificates.
-/

namespace ElevenComponentTail
open Finset

theorem sum_excess_product (L : Finset ℕ) (w : ℕ → ℚ)
    (hw : ∀ q ∈ L, 1 ≤ w q) :
    (1 - ∑q ∈ L, (w q - 1)) * (∏q ∈ L,w q) ≤ 1 := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L hq ih =>
    have hq1 := hw q (Finset.mem_insert_self q L)
    have hL (j) (hj : j∈L) := hw j (Finset.mem_insert_of_mem hj)
    have hS : 0 ≤ ∑j∈L,(w j-1) := Finset.sum_nonneg (fun j hj => sub_nonneg.mpr (hL j hj))
    have hP : 0 ≤ ∏j∈L,w j := Finset.prod_nonneg (fun j hj => le_trans zero_le_one (hL j hj))
    have hD := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1)
       (add_nonneg (sub_nonneg.mpr hq1) hS)) hP
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    nlinarith only [ih hL,hD]

theorem gap_of_prod {L : Finset ℕ} {w : ℕ → ℚ} {x : ℚ}
    (hw : ∀ q ∈ L, 1 ≤ w q) (hx : 0 ≤ x)
    (h : 1 ≤ x*(∏q∈L,w q)) : 1-x ≤ ∑q∈L,(w q-1) := by
  let S : ℚ := ∑q∈L,(w q-1)
  let Z : ℚ := ∏q∈L,w q
  change 1-x ≤ S
  by_cases big : 1 ≤ S
  · linarith
  have hs : 0≤1-S := by linarith
  have hz : (1-S)*Z≤1 := sum_excess_product L w hw
  have z : 1-S ≤ x := calc
    1-S = (1-S)*1 := (mul_one _).symm
    _ ≤ (1-S)*(x*Z) := mul_le_mul_of_nonneg_left h hs
    _ = x*((1-S)*Z) := by ring
    _ ≤ x*1 := mul_le_mul_of_nonneg_left hz hx
    _ = x := mul_one _
  linarith

end ElevenComponentTail

namespace ElevenComponentTail
open Finset

set_option maxHeartbeats 1200000 in
private theorem sum_fourfold (f : ℕ → ℚ) : ∀ (n : ℕ) (T : Finset ℕ) (x : ℚ),
    T.card=n → 0<x → (∀q∈T,x≤f q) →
    (∀q∈T,∀r∈T,q<r → 4*f q≤f r) →
    (∑q∈T, 2/f q) ≤ 8/(3*x) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T x card hx _ _
    rw [Finset.card_eq_zero.mp card, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro T x card hx lo step
    have ne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q,hq,small⟩ : ∃q∈T,∀r∈T,q≤r :=
      ⟨T.min' ne, Finset.min'_mem T ne, fun r hr => Finset.min'_le T r hr⟩
    have fq : 0<f q := hx.trans_le (lo q hq)
    have rest := ih (T.erase q) (4*f q)
      (by rw [Finset.card_erase_of_mem hq, card]; rfl) (by positivity)
      (fun r hr => step q hq r (Finset.mem_of_mem_erase hr)
        (lt_of_le_of_ne (small r (Finset.mem_of_mem_erase hr))
          (Finset.ne_of_mem_erase hr).symm))
      (fun y hy z hz => step y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz))
    rw [← Finset.add_sum_erase T _ hq]
    calc
      2/f q + (∑r∈T.erase q,2/f r) ≤ 2/f q+8/(3*(4*f q)) := add_le_add_right rest _
      _ = 8/(3*f q) := by field_simp [ne_of_gt fq] <;> ring
      _ ≤ 8/(3*x) := by
        rw [div_le_div_iff₀ (by positivity : 0<3*f q) (by positivity : 0<3*x)]
        linarith [lo q hq]

theorem mersenne_excess_sum {M : Finset ℕ} {e : ℕ} (he : 2≤e)
    (hm : ∀ p∈M, ∃ k:ℕ, e≤k ∧ k%2=1 ∧ p+1=2^k) :
    (∑p∈M, 2/((p:ℚ)-1)) ≤ 8/(3*((2:ℚ)^e-2)) := by
  have cap : 4≤(2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<2) he
  have cap' : (4:ℚ)≤(2:ℚ)^e := by exact_mod_cast cap
  refine sum_fourfold (fun p:ℕ => (p:ℚ)-1) M.card M ((2:ℚ)^e-2) rfl (by linarith) ?_ ?_
  · intro p hp
    obtain ⟨k,hk,_,eq⟩ := hm p hp
    have h : (2:ℕ)^e≤p+1 := by rw [eq]; exact Nat.pow_le_pow_right (by decide : 0<2) hk
    have h' : (2:ℚ)^e≤(p:ℚ)+1 := by exact_mod_cast h
    linarith
  · intro p hp r hr pr
    obtain ⟨k,_,hk,eq⟩ := hm p hp
    obtain ⟨j,_,hj,er⟩ := hm r hr
    have lt : k<j := by
      by_contra! kj
      have zz := Nat.pow_le_pow_right (by decide : 0<2) kj
      omega
    have kj : k+2≤j := by omega
    have jump : (4:ℕ)*(p+1)≤r+1 := calc
      4*(p+1) = (2:ℕ)^(k+2) := by rw [eq,pow_add]; ring
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide : 0<2) kj
      _ = r+1 := er.symm
    have z : (4:ℚ)*((p:ℚ)+1)≤(r:ℚ)+1 := by exact_mod_cast jump
    linarith

end ElevenComponentTail

/-! Partition the prime successors according to two factors of the external source. -/
namespace ElevenComponents
open Finset

theorem partition_source (P : Finset ℕ) (F G M : ℕ)
    (pr : ∀p∈P,p.Prime ∧ 3<p)
    (eq : F*G*(∏p∈P,(p+1))=M*(∏p∈P,p)) :
    ∃ L R : Finset ℕ, Disjoint L R ∧ L∪R=P ∧ ∃ C D : ℕ, C*D=M ∧
      F*(∏p∈L,(p+1))=C*(∏p∈L,p) ∧ G*(∏p∈R,(p+1))=D*(∏p∈R,p) := by
  classical
  induction P using Finset.strongInduction generalizing F G with
  | H P ih =>
    by_cases ne : P.Nonempty
    · let p := P.max' ne
      have pm : p∈P := P.max'_mem _
      have prime := (pr p pm).1
      have positive := prime.pos
      have last (q) (hq:q∈P) := P.le_max' q hq
      have ndiv (q) (hq:q∈P) : ¬p∣q+1 := by
        intro d
        have le := Nat.le_of_dvd (Nat.succ_pos q) d
        have lq := last q hq
        by_cases same : p=q
        · subst q
          have un := (Nat.dvd_add_right (dvd_refl p)).mp d
          exact prime.not_dvd_one un
        · have qp : q+1=p := by omega
          have po := prime.odd_of_ne_two (by have := (pr p pm).2; omega)
          have qo := (pr q hq).1.odd_of_ne_two (by have := (pr q hq).2; omega)
          obtain ⟨_,py⟩ := po
          obtain ⟨_,qy⟩ := qo
          omega
      have rhs : p∣M*(∏q∈P,q) := (dvd_prod_of_mem (fun q : ℕ=>q) pm).trans (dvd_mul_left _ _)
      rw [←eq] at rhs
      have fg : p∣F ∨ p∣G := by
        rcases prime.dvd_mul.mp rhs with h|h
        · exact prime.dvd_mul.mp h
        · obtain ⟨q,hq,d⟩ := (prime.prime.dvd_finsetProd_iff _).mp h
          exact (ndiv q hq d).elim
      let T := P.erase p
      have smaller : T ⊂ P := erase_ssubset pm
      have sub (q) (hq:q∈T) := pr q (mem_of_mem_erase hq)
      rw [←mul_prod_erase P (fun q:ℕ=>q+1) pm,←mul_prod_erase P (fun q:ℕ=>q) pm] at eq
      rcases fg with ⟨f,hf⟩|⟨g,hg⟩
      · have next : (f*(p+1))*G*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hf] at eq
          linear_combination eq
        obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller (f*(p+1)) G sub next
        have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
        have l : p∉L := fun h=>outside (mem_union_left _ h)
        have r : p∉R := fun h=>outside (mem_union_right _ h)
        refine ⟨insert p L,R,Finset.disjoint_insert_left.mpr ⟨r,dis⟩,?_,C,D,cd,?_,right⟩
        · rw [insert_union,un,insert_erase pm]
        · rw [prod_insert l,prod_insert l,hf]
          linear_combination p*left
      · have next : F*(g*(p+1))*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hg] at eq
          linear_combination eq
        obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller F (g*(p+1)) sub next
        have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
        have l : p∉L := fun h=>outside (mem_union_left _ h)
        have r : p∉R := fun h=>outside (mem_union_right _ h)
        refine ⟨L,insert p R,Finset.disjoint_insert_right.mpr ⟨l,dis⟩,?_,C,D,cd,left,?_⟩
        · rw [union_insert,un,insert_erase pm]
        · rw [prod_insert r,prod_insert r,hg]
          linear_combination p*right
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      subst P
      exact ⟨∅,∅,by simp,by simp,F,G,by simpa using eq,by simp,by simp⟩

end ElevenComponents

/-! Identify the dyadic normalization of both source components. -/
namespace ElevenComponents
open Finset


theorem levels {h : ℕ} (hh:h≤8) :
    2^(((3^h:ℕ).log2))≤3^h ∧ 3^h<2^(((3^h:ℕ).log2)+1) := by
  interval_cases h <;> decide +kernel

theorem dyadic_split {C D a : ℕ} (eq : C*D=2^(a-12)*3^8) :
    ∃ u h : ℕ,u≤a-12 ∧ h≤8 ∧ C=2^u*3^h ∧ D=2^(a-12-u)*3^(8-h) := by
  have cd : C∣2^(a-12)*3^8 := eq ▸ dvd_mul_right C D
  obtain ⟨f,g,df,dg,fg⟩ := exists_dvd_and_dvd_of_dvd_mul cd
  obtain ⟨u,hu,fu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp df
  obtain ⟨h,hh,gh⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dg
  rw [fu,gh] at fg
  refine ⟨u,h,hu,hh,fg,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (n:=2^u*3^h) (by positivity)
  conv_lhs => rw [←fg,eq]
  have x : 2^(a-12)=2^u*2^(a-12-u) := by rw [←pow_add]; congr 1; omega
  have y : 3^8=3^h*3^(8-h) := by rw [←pow_add]; congr 1; omega
  rw [x,y]; ring

theorem source_le {F C : ℕ} {P : Finset ℕ} (pr : ∀p∈P,0<p)
    (eq : F*(∏q∈P,(q+1))=C*(∏q∈P,q)) : F≤C := by
  have inc : (∏q∈P,q)≤∏q∈P,(q+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left F inc).trans_eq eq) (prod_pos pr)

theorem normalized {T a G u h : ℕ} (hh:h≤8) (tbig : 100≤T) (ta:T≤a)
    (factor : (2^T+1)*G=2^a+1) (lo : 2^T+1≤2^u*3^h)
    (hi : (2^u*3^h)*G≤2^(a-12)*3^8) : u+((3^h:ℕ).log2)=T := by
  obtain ⟨low,high⟩:=levels hh
  have ga : 0<G := by
    by_contra! e
    have z:G=0 := by omega
    simp [z] at factor
  have pa : (4096:ℕ)*2^(a-12)=2^a := by
    calc 4096*2^(a-12) = 2^(12+(a-12)) := by rw [pow_add]; norm_num
         _ = 2^a := by congr 1; omega
  have up : 4096*(2^u*3^h)<6561*(2^T+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=G)
    have high' := Nat.mul_le_mul_left 4096 hi
    calc 4096*(2^u*3^h)*G ≤ 2^a*6561 := by
           calc _ = 4096*((2^u*3^h)*G) := by ring
                _ ≤ 4096*(2^(a-12)*3^8) := high'
                _ = 2^a*6561 := by rw [←pa]; ring
         _ < 6561*(2^T+1)*G := by nlinarith only [factor]
  apply Nat.le_antisymm
  · by_contra! more
    have lead : 2^(T+1)≤2^(u+((3^h:ℕ).log2)) := Nat.pow_le_pow_right (by decide) more
    have cmp := Nat.mul_le_mul_left (2^u) low
    rw [pow_add 2 u (((3^h:ℕ).log2))] at lead
    have zz : 32≤(2:ℕ)^T := (by decide : 32≤2^5).trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ] at lead
    omega
  · by_contra! less
    have lead : 2^(u+(((3^h:ℕ).log2)+1))≤2^T := Nat.pow_le_pow_right (by decide) (by omega)
    have cmp:=Nat.mul_lt_mul_of_pos_left high (by positivity : 0<2^u)
    rw [pow_add] at lead
    omega

theorem source_errors {T a G : ℕ} (big:100≤T) (le:T≤a)
    (factor : (2^T+1)*G=2^a+1) :
    0<G ∧ (2:ℚ)^T ≤ (1+1/(2:ℚ)^100)*((2:ℚ)^T+1) ∧
    (2:ℚ)^T+1 ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^T ∧
    (2:ℚ)^(a-T) ≤ (1+1/(2:ℚ)^100)*G ∧
    (G:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^(a-T) := by
  let Z : ℕ := 2^T
  let Y : ℕ := 2^(a-T)
  have za : Z*Y=2^a := by dsimp [Y,Z]; rw [←pow_add]; congr 1; omega
  rw [←za] at factor
  change (Z+1)*G=Z*Y+1 at factor
  have g : 0<G := by
    by_contra! bad
    have hg:G=0 := by omega
    simp [hg] at factor
  have yy : 0<Y := by dsimp [Y]; positivity
  have bound : (2:ℕ)^100≤Z := Nat.pow_le_pow_right (by decide) big
  have eq : ((Z:ℚ)+1)*G=Z*Y+1 := by exact_mod_cast factor
  have bnd : (2:ℚ)^100≤Z := by exact_mod_cast bound
  have zy : (0:ℚ)<Z := by dsimp [Z]; positivity
  have gy : G≤Y := by nlinarith only [factor,yy]
  have gyQ : (G:ℚ)≤Y := by exact_mod_cast gy
  have diff : 0≤(Y:ℚ)-G := sub_nonneg.mpr gyQ
  have diffZ:=mul_nonneg (sub_nonneg.mpr bnd) diff
  change 0<G ∧ (2:ℚ)^T≤_ ∧ _ ∧ _ ∧ _
  have zq : (Z:ℚ)=(2:ℚ)^T := by dsimp [Z]; push_cast; rfl
  have yq : (Y:ℚ)=(2:ℚ)^(a-T) := by dsimp [Y]; push_cast; rfl
  rw [←zq,←yq]
  refine ⟨g,?_,?_,?_,?_⟩
  · nlinarith only [zy]
  · linarith only [bnd]
  · nlinarith only [eq,diffZ]
  · linarith only [gyQ,show (0:ℚ)≤Y by positivity]

end ElevenComponents

/-! A complementary component with zero ternary charge. -/
namespace ElevenComponents
open Finset ElevenComponentTail
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem no_zero_complement {T G Y : ℕ} {P : Finset ℕ}
    (large : 6≤T) (composite : ¬(T+1).Prime)
    (big : 2^T≤Y) (factor : (2^T+1)*G=2^T*Y+1)
    (pr : ∀q∈P,q.Prime ∧ 3<q) (power : ∃v : ℕ, Y=2^v)
    (balance : G*(∏q∈P,(q+1))=Y*(∏q∈P,q)) : False := by
  let Z : ℕ := 2^T
  change (Z+1)*G=Z*Y+1 at factor
  change Z≤Y at big
  have z4 : 4≤Z := (by decide : 4≤2^6).trans (Nat.pow_le_pow_right (by decide) large)
  have yp : 0<Y := by omega
  have gy : G≤Y := by nlinarith only [factor,big,z4]
  have zy : Z*(Y-G)<G := by
    have diff : Y-G+G=Y := Nat.sub_add_cancel gy
    nlinarith only [factor,congrArg (Z*·) diff]
  have floorP (q) (hq:q∈P) : Z<q := by
    have product : 0<∏p∈P.erase q,p := prod_pos (fun p hp=>(pr p (mem_of_mem_erase hp)).1.pos)
    have inc : (∏p∈P.erase q,p)≤∏p∈P.erase q,(p+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
    have eq:=balance
    rw [←mul_prod_erase P (fun p=>p+1) hq,←mul_prod_erase P (fun p=>p) hq] at eq
    have qineq : (G*(q+1))*(∏p∈P.erase q,p)≤(Y*q)*(∏p∈P.erase q,p) := by
      have step:=Nat.mul_le_mul_left (G*(q+1)) inc
      simpa only [mul_assoc] using step.trans_eq (by simpa only [mul_assoc] using eq)
    have qb:=Nat.le_of_mul_le_mul_right qineq product
    by_contra! no
    have d : Y-G+G=Y := Nat.sub_add_cancel gy
    nlinarith only [zy,qb,congrArg (·*q) d,Nat.mul_le_mul_right (Y-G) no]
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1,by have := (pr q hq).2; omega⟩
  have only2 (q : ℕ) (pq:q.Prime) (d:q∣Y) : q∈({2}:Finset ℕ) := by
    obtain ⟨v,hv⟩:=power
    rw [hv] at d
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow d))
  have twice : (2^0+1)*G*(∏p∈P,(p+1))=2^(0+1)*Y*(∏p∈P,p) := by
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) balance
  let W:=fun q:ℕ=>((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨L,sub,leaf,low⟩:=master_gen (m:=0) pp only2 yp twice W
    (fun q h=>⟨one_add_le_B (pr q h).1.two_le,le_rfl⟩) (fun _ _ _ _ _ _ bad=>(bad rfl).elim)
  have allM (q) (hq:q∈L) : ∃k:ℕ,T+2≤k ∧ k%2=1 ∧ q+1=2^k := by
    have fac (p : ℕ) (hp:p.Prime) (d:p∣q+1) : p=2 := by
      by_contra no
      exact no (mem_singleton.mp (leaf q hq p hp no d))
    let k := (q+1).primeFactorsList.length
    have eq : q+1=2^k := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q) (fun hp hd=>fac _ hp hd)
    have qprime := (pr q (sub hq)).1
    have qbig := (pr q (sub hq)).2
    have pk := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by intro e; rw [e] at eq; norm_num at eq; omega) (by convert qprime using 1; omega)).2
    have kodd := pk.mod_two_eq_one_iff_ne_two.mpr (by intro e; rw [e] at eq; norm_num at eq; omega)
    have kt : T<k := by
      by_contra! no
      have le := Nat.pow_le_pow_right (by decide : 0<2) no
      have lt := floorP q (sub hq)
      change 2^T<q at lt; omega
    have ne : k≠T+1 := fun e=>composite (e ▸ pk)
    exact ⟨k,by omega,kodd,eq⟩
  have tail := mersenne_excess_sum (by omega : 2≤T+2) allM
  have wt (q) (hq:q∈L) : 1≤W q := by
    have := one_add_le_B (pr q (sub hq)).1.two_le
    dsimp [W]; linarith [show 0≤1/(q:ℚ) by positivity]
  have rhs : 1≤((G:ℚ)/Y)*(∏q∈L,W q) := by norm_num at low; linarith only [low]
  have gap:=gap_of_prod wt (show (0:ℚ)≤(G:ℚ)/Y by positivity) rhs
  have mass : (∑q∈L,(W q-1))=∑q∈L,2/((q:ℚ)-1) := by
    apply sum_congr rfl; intro q hq
    have gt : (3:ℚ)<q := by exact_mod_cast (pr q (sub hq)).2
    dsimp [W]; field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  rw [mass] at gap
  have zp : (0:ℚ)<Z := by exact_mod_cast (show 0<Z by omega)
  have lower : (4:ℚ)≤Z := by exact_mod_cast z4
  have yy : (0:ℚ)<Y := by exact_mod_cast yp
  have yz : (Z:ℚ)≤Y := by exact_mod_cast big
  have eqQ : ((Z:ℚ)+1)*G=Z*Y+1 := by exact_mod_cast factor
  have z8 : (8:ℚ)≤Z := by exact_mod_cast ((by decide : 8≤(2:ℕ)^6).trans (Nat.pow_le_pow_right (by decide) large))
  have identity : 1-(G:ℚ)/Y=(Y-1)/(((Z:ℚ)+1)*Y) := by
    field_simp [ne_of_gt yy,show (Z:ℚ)+1≠0 by linarith]; nlinarith only [eqQ]
  have strong : 3/(4*(Z:ℚ))<1-(G:ℚ)/Y := by
    rw [identity,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr yz) (show 0≤(Z:ℚ)-3 by linarith),
      mul_nonneg (sub_nonneg.mpr z8) (le_of_lt zp),zp]
  have denom : 0<3*(4*(Z:ℚ)-2) := by linarith
  have weak : (8:ℚ)/(3*(4*(Z:ℚ)-2))<3/(4*(Z:ℚ)) := by
    rw [div_lt_div_iff₀ denom (by positivity)]; linarith
  have zpwr : (2:ℚ)^(T+2)=4*(Z:ℚ) := by dsimp [Z]; push_cast; rw [pow_add]; ring
  rw [zpwr] at tail
  linarith only [gap,tail,strong,weak]

end ElevenComponents

namespace ElevenComponents
open Finset

theorem complementary_levels {h : ℕ} (hh : h ≤ 8) (h3 : h ≠ 3) (h5 : h ≠ 5) :
    (3 ^ h : ℕ).log2 + (3 ^ (8 - h) : ℕ).log2 = 12 := by
  interval_cases h <;> norm_num at * <;> decide +kernel

/-- The two exceptional logarithm carries force the complementary source
strictly below its elementary lower bound. -/
theorem exclude_log_carry {a T G D u h : ℕ}
    (large : 100 ≤ T) (long : 3 * T ≤ a) (hu : u ≤ a - 12)
    (norm : u + (3 ^ h : ℕ).log2 = T)
    (form : D = 2 ^ (a - 12 - u) * 3 ^ (8 - h))
    (factor : (2 ^ T + 1) * G = 2 ^ a + 1) (gd : G ≤ D)
    (charge : h = 3 ∨ h = 5) : False := by
  have scaled : 256 * D ≤ 243 * 2 ^ (a - T) := by
    rcases charge with rfl | rfl
    · rw [show (3 ^ 3 : ℕ).log2 = 4 by decide] at norm
      have pw : (2 : ℕ) ^ (a - T) = 256 * 2 ^ (a - 12 - u) := by
        rw [show a - T = 8 + (a - 12 - u) by omega, pow_add]
        norm_num
      rw [form, pw]
      norm_num <;> omega
    · rw [show (3 ^ 5 : ℕ).log2 = 7 by decide] at norm
      have pw : (2 : ℕ) ^ (a - T) = 32 * 2 ^ (a - 12 - u) := by
        rw [show a - T = 5 + (a - 12 - u) by omega, pow_add]
        norm_num
      rw [form, pw]
      norm_num <;> omega
  have gsmall := (Nat.mul_le_mul_left 256 gd).trans scaled
  have ff : (2 ^ T + 1) * G = 2 ^ T * 2 ^ (a - T) + 1 := by
    rw [← pow_add, show T + (a - T) = a by omega]
    exact factor
  have z32 : 32 ≤ (2 : ℕ) ^ T :=
    (by decide : 32 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have yp : 0 < (2 : ℕ) ^ (a - T) := by positivity
  have upper := Nat.mul_le_mul_left (2 ^ T + 1) gsmall
  have lower := Nat.mul_le_mul_right (2 ^ (a - T)) z32
  nlinarith only [ff, upper, lower, yp]

/-- An odd source factor at least 2^100+1 contradicts the normalized
eight-charge balance, conditional on the three finite component exclusions. -/
theorem source_split_excluded
    (small : ∀ (h m F : ℕ) (P : Finset ℕ), h = 1 ∨ h = 2 → 0 < F →
      (2 : ℚ) ^ m ≤ (1 + 1 / (2 : ℚ) ^ 100) * F →
      (F : ℚ) ≤ (1 + 2 / (2 : ℚ) ^ 100) * (2 : ℚ) ^ m →
      (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
      F * 2 ^ (3 ^ h).log2 * (∏ p ∈ P, (p + 1)) =
        2 ^ m * 3 ^ h * (∏ p ∈ P, p) → False)
    (four : ∀ (T : ℕ) (P : Finset ℕ), Odd T → 100 ≤ T →
      (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
      (2 ^ T + 1) * 64 * (∏ p ∈ P, (p + 1)) =
        2 ^ T * 81 * (∏ p ∈ P, p) → False)
    {a T G : ℕ} {P : Finset ℕ} (large : 100 ≤ T) (long : 3 * T ≤ a)
    (odd : Odd T)
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
    (factor : (2 ^ T + 1) * G = 2 ^ a + 1)
    (raw : (2 ^ a + 1) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a - 12) * 3 ^ 8 * (∏ p ∈ P, p)) : False := by
  classical
  have eqFG : (2 ^ T + 1) * G * (∏ p ∈ P, (p + 1)) =
      2 ^ (a - 12) * 3 ^ 8 * (∏ p ∈ P, p) := by rw [factor]; exact raw
  obtain ⟨L, R, _, un, C, D, cd, left, right⟩ :=
    partition_source P (2 ^ T + 1) G _ (fun p hp => ⟨(pr p hp).1, (pr p hp).2.1⟩) eqFG
  obtain ⟨u, h, hu, hh, cform, dform⟩ := dyadic_split cd
  have lp : L ⊆ P := un ▸ subset_union_left
  have rp : R ⊆ P := un ▸ subset_union_right
  have fl := source_le (fun p hp => (pr p (lp hp)).1.pos) left
  have gr := source_le (fun p hp => (pr p (rp hp)).1.pos) right
  rw [cform] at fl left
  rw [dform] at right
  have upper : (2 ^ u * 3 ^ h) * G ≤ 2 ^ (a - 12) * 3 ^ 8 :=
    (Nat.mul_le_mul_left _ gr).trans_eq (by simpa [cform] using cd)
  have norm := normalized hh large (by omega) factor fl upper
  have h3 : h ≠ 3 := fun he =>
    exclude_log_carry large long hu norm dform factor gr (Or.inl he)
  have h5 : h ≠ 5 := fun he =>
    exclude_log_carry large long hu norm dform factor gr (Or.inr he)
  have compnorm : a - 12 - u + (3 ^ (8 - h) : ℕ).log2 = a - T := by
    have := complementary_levels hh h3 h5
    omega
  obtain ⟨gp, fl, fu, gl, gu⟩ := source_errors large (by omega) factor
  have ex (h u t F : ℕ) (S : Finset ℕ) (choice : h = 1 ∨ h = 2)
      (norm : u + (3 ^ h : ℕ).log2 = t) (pos : 0 < F)
      (lo : (2 : ℚ) ^ t ≤ (1 + 1 / (2 : ℚ) ^ 100) * F)
      (hi : (F : ℚ) ≤ (1 + 2 / (2 : ℚ) ^ 100) * (2 : ℚ) ^ t)
      (sp : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
      (e : F * (∏ q ∈ S, (q + 1)) = 2 ^ u * 3 ^ h * (∏ q ∈ S, q)) : False := by
    apply small h t F S choice pos lo hi sp
    rw [← norm, pow_add]
    change F * 2 ^ (3 ^ h : ℕ).log2 * (∏ q ∈ S, (q + 1)) =
      2 ^ u * 2 ^ (3 ^ h : ℕ).log2 * 3 ^ h * (∏ q ∈ S, q)
    linear_combination 2 ^ (3 ^ h : ℕ).log2 * e
  have lf := fun ch => ex h u T (2 ^ T + 1) L ch norm (by positivity)
    (by exact_mod_cast fl) (by exact_mod_cast fu) (fun p hp => pr p (lp hp)) left
  have rf := fun ch => ex (8 - h) (a - 12 - u) (a - T) G R ch compnorm gp gl gu
    (fun p hp => pr p (rp hp)) right
  have hzero (hz : h = 0) : False := by
    subst h
    have ll : (3 ^ 0 : ℕ).log2 = 0 := by decide
    rw [ll, Nat.add_zero] at norm
    simp [norm] at left
    have impossible := source_le (fun p hp => (pr p (lp hp)).1.pos) left
    omega
  have height (hz : h = 8) : False := by
    subst h
    have l0 : (3 ^ (8 - 8) : ℕ).log2 = 0 := by decide
    rw [l0, Nat.add_zero] at compnorm
    simp only [Nat.sub_self, pow_zero, mul_one, compnorm] at right
    have ff : (2 ^ T + 1) * G = 2 ^ T * 2 ^ (a - T) + 1 := by
      rw [← pow_add, show T + (a - T) = a by omega]
      exact factor
    have composite : ¬ (T + 1).Prime := by
      intro hp
      have hm := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
      obtain ⟨k, hk⟩ := odd
      omega
    exact no_zero_complement (by omega) composite
      (Nat.pow_le_pow_right (by decide) (show T ≤ a - T by omega)) ff
      (fun p hp => ⟨(pr p (rp hp)).1, (pr p (rp hp)).2.1⟩) ⟨_, rfl⟩ right
  have hfour (hz : h = 4) : False := by
    subst h
    apply four T L odd large (fun p hp => pr p (lp hp))
    have ln : (3 ^ 4 : ℕ).log2 = 6 := by decide
    rw [ln] at norm
    have pw : (2 : ℕ) ^ T = 64 * 2 ^ u := by rw [← norm, pow_add]; norm_num; ring
    rw [pw] at left ⊢
    norm_num only [show (3 : ℕ) ^ 4 = 81 by decide] at left
    linear_combination 64 * left
  interval_cases h
  · exact hzero rfl
  · exact lf (by decide)
  · exact lf (by decide)
  · exact h3 rfl
  · exact hfour rfl
  · exact h5 rfl
  · exact rf (by decide)
  · exact rf (by decide)
  · exact height rfl

end ElevenComponents

namespace ElevenComponents
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

set_option maxHeartbeats 2000000 in
theorem stripped {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (eleven : n.factorization 3 = 11) :
    let a := padicValNat 2 n
    ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) ∧
      (2 ^ a + 1) * 4096 * (∏ p ∈ P, (p + 1)) =
        2 ^ a * 6561 * (∏ p ∈ P, p) := by
  classical
  dsimp only
  rw [← Nat.factorization_def n Nat.prime_two]
  let a := n.factorization 2
  have nn := perfect.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr r2 r3
    have p := Nat.prime_of_mem_primeFactors hr
    have positive := p.factorization_pos_of_dvd nn (Nat.dvd_of_mem_primeFactors hr)
    have less : ¬ 2 ≤ n.factorization r := fun g =>
      r3 ((kernel r).mp ⟨p, r2, (p.pow_dvd_iff_le_factorization nn).mpr g⟩)
    omega
  have h3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos (p := 3) (n := n) (by omega), nn⟩
  let Q := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  obtain ⟨hp, E⟩ := kernel_balance_one perfect h3 (by decide) simple
  rw [eleven] at E
  change (2 ^ a + 1) * (1 + 3 ^ 11) * (∏ p ∈ Q, (p + 1)) =
    2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ Q, p at E
  obtain ⟨S1, _, _, _, _, _, S7, _⟩ := facts hp (prime_dvd_three_pow (e := 11)) E
  have p67 : 67 ∈ Q := S7 67 (by norm_num) (by decide) (by decide) (by norm_num)
  have p661 : 661 ∈ Q := S7 661 (by norm_num) (by decide) (by decide) (by norm_num)
  have p17 : 17 ∈ Q := S1 17 (by norm_num) (by decide) (by decide) 67 p67 (by norm_num)
  have p331 : 331 ∈ Q := S1 331 (by norm_num) (by decide) (by decide) 661 p661 (by norm_num)
  have p83 : 83 ∈ Q := S1 83 (by norm_num) (by decide) (by decide) 331 p331 (by norm_num)
  have p7 : 7 ∈ Q := S1 7 (by norm_num) (by decide) (by decide) 83 p83 (by norm_num)
  let I : Finset ℕ := {7, 17, 67, 83, 331, 661}
  let P := Q \ I
  have sub : I ⊆ Q := by simp [I, insert_subset_iff, p7, p17, p67, p83, p331, p661]
  have balance : (2 ^ a + 1) * 4096 * (∏ q ∈ P, (q + 1)) =
      2 ^ a * 6561 * ∏ q ∈ P, q := by
    rw [← prod_sdiff (f := fun p : ℕ => p + 1) sub,
      ← prod_sdiff (f := fun p : ℕ => p) sub] at E
    change (2 ^ a + 1) * (1 + 3 ^ 11) *
      ((∏ q ∈ P, (q + 1)) * (∏ q ∈ I, (q + 1))) =
      2 ^ (a + 1) * 3 ^ 11 * ((∏ q ∈ P, q) * (∏ q ∈ I, q)) at E
    have va : (∏ q ∈ I, (q + 1)) = 180778493952 := by decide +kernel
    have vb : (∏ q ∈ I, q) = 144786913369 := by decide +kernel
    rw [va, vb, pow_succ (2 : ℕ) a] at E
    norm_num at E
    nlinarith only [E]
  refine ⟨P, ?_, balance⟩
  intro p h
  obtain ⟨hQ, hI⟩ := mem_sdiff.mp h
  have pr := hp p hQ
  have pg := pr.1.two_le
  have p3 : p ≠ 3 := by simpa using (mem_filter.mp hQ).2
  exact ⟨pr.1, by omega, hI⟩

theorem small_divisor_bound
    (small : ∀ (h m F : ℕ) (P : Finset ℕ), h = 1 ∨ h = 2 → 0 < F →
      (2 : ℚ) ^ m ≤ (1 + 1 / (2 : ℚ) ^ 100) * F →
      (F : ℚ) ≤ (1 + 2 / (2 : ℚ) ^ 100) * (2 : ℚ) ^ m →
      (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
      F * 2 ^ (3 ^ h).log2 * (∏ p ∈ P, (p + 1)) =
        2 ^ m * 3 ^ h * (∏ p ∈ P, p) → False)
    (four : ∀ (T : ℕ) (P : Finset ℕ), Odd T → 100 ≤ T →
      (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
      (2 ^ T + 1) * 64 * (∏ p ∈ P, (p + 1)) =
        2 ^ T * 81 * (∏ p ∈ P, p) → False)
    {n d : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (eleven : n.factorization 3 = 11) (odd : padicValNat 2 n % 2 = 1)
    (dlo : 3 ≤ d) (dhi : d ≤ 13) (div : d ∣ padicValNat 2 n) :
    padicValNat 2 n ≤ 10000 := by
  let a := padicValNat 2 n
  change a ≤ 10000
  by_contra! big
  change a % 2 = 1 at odd
  change d ∣ a at div
  obtain ⟨T, fact⟩ := div
  have tod : Odd T := (Nat.odd_iff.mpr odd).of_dvd_nat (by
    rw [fact]
    exact dvd_mul_left T d)
  have dod : Odd d := (Nat.odd_iff.mpr odd).of_dvd_nat (by
    rw [fact]
    exact dvd_mul_right d T)
  have large : 100 ≤ T := by
    by_contra! bad
    have bound := Nat.mul_le_mul dhi (show T ≤ 99 by omega)
    omega
  have long : 3 * T ≤ a := by rw [fact]; exact Nat.mul_le_mul_right T dlo
  obtain ⟨P, pr, balance⟩ := stripped perfect kernel eleven
  change (2 ^ a + 1) * 4096 * (∏ p ∈ P, (p + 1)) =
    2 ^ a * 6561 * (∏ p ∈ P, p) at balance
  have raw : (2 ^ a + 1) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a - 12) * 3 ^ 8 * (∏ p ∈ P, p) := by
    have pw : (2 : ℕ) ^ a = 4096 * 2 ^ (a - 12) := by
      calc 2 ^ a = 2 ^ (12 + (a - 12)) := by congr 1; omega
           _ = 4096 * 2 ^ (a - 12) := by rw [pow_add]; norm_num
    rw [pw] at balance ⊢
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4096)
    linear_combination balance
  have fdiv : 2 ^ T + 1 ∣ 2 ^ a + 1 := by
    have hh := dod.nat_add_dvd_pow_add_pow (2 ^ T) 1
    simpa only [one_pow, ← pow_mul, mul_comm T d, ← fact] using hh
  obtain ⟨G, gf⟩ := fdiv
  exact source_split_excluded small four large long tod pr gf.symm raw

end ElevenComponents
/- END ElevenComponentsNormalizationUnchecked.lean -/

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

/- BEGIN GammaFiniteSourceTailUnchecked.lean -/
/-! Sole-three mixed-weight forest tail. Append after Sole3FiveOddCertificate and the finite
supported-Mersenne helper. Source capacity is a proved parameter, allowing
either individual floors or distinct-candidate capacity without duplicating
the forest decomposition. Uncompiled. -/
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


/-- Forest weight at a lower bound. -/
def β (n : ℕ) : ℚ := ((n : ℚ) + 1) / ((n : ℚ) - 1)

theorem one_le_β {n : ℕ} (hn : 2 ≤ n) : 1 ≤ β n := by
  have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
  unfold β
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- Distinct source roots use distinct open sources; each source has its own lower bound. -/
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

def mersenneTail (X Y : List ℕ) (N : ℕ) : ℚ :=
  (∏ q ∈ Erdos1052SupportedMersenneProduct.survivors X Y N, β q) *
    (((Erdos1052SupportedMersenneProduct.cutoff : ℚ) + 1) /
      ((Erdos1052SupportedMersenneProduct.cutoff : ℚ) - 3))

/-- A sole-three mixed-weight forest tail with an arbitrary proved bound for source roots. -/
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



/-- The per-source-floor specialization of the common decomposition. -/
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

/-- The distinct-candidate source-capacity specialization. Append after
MonotoneCapacityListUnchecked. Candidate entries need not themselves be prime. -/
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
/- END GammaFiniteSourceTailUnchecked.lean -/

/- BEGIN OddSevenForcesElevenOrSeventeenUnchecked.lean -/
/-! A further analytic contraction:13 consumes7 uniquely, while the composite
first consumers of13,47,127 improve the forest potential. Together with the
exact3-costs of53,71,107, this excludes simultaneous absence of11 and17.
Append after the earlier odd-e7 forcing and finite-weighted Mersenne helpers. -/
namespace Erdos1052OddSevenForcesElevenOrSeventeen
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate (Ctx balance_q)
open Erdos1052ChargedRootTail
open Erdos1052OddSevenForcesFive (small_charged_root charged_budget_reserved)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child two_pow_of_no_odd_prime path_bound two_mul_le B_anti)

def beta (q : ℕ) : ℚ :=
  if q = 7 then 64 / 51 else if q = 13 then 56 / 51 else
  if q = 47 then 36 / 35 else if q = 127 then 96 / 95 else mixed q

def mersenneWeight (q : ℕ) : ℚ :=
  if q = 7 then 64 / 51 else if q = 13 then 56 / 51 else
  if q = 47 then 36 / 35 else if q = 127 then 96 / 95 else
  Erdos1052SupportedMersenneProduct.weight q

theorem beta_le_mixed {q : ℕ} (hq : 2 ≤ q) : beta q ≤ mixed q := by
  unfold beta
  split_ifs with h7 h13 h47 h127
  · subst q; norm_num [mixed]
  · subst q; norm_num [mixed]
  · subst q; norm_num [mixed, gamma]
  · subst q; norm_num [mixed]
  · exact le_rfl

theorem beta_le_B {q : ℕ} (hq : 2 ≤ q) :
    beta q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
  (beta_le_mixed hq).trans (mixed_le_B hq)

theorem one_add_le_beta {q : ℕ} (hq : 2 ≤ q) :
    1 + 1 / (q : ℚ) ≤ beta q := by
  unfold beta
  split_ifs with h7 h13 h47 h127
  · subst q; norm_num
  · subst q; norm_num
  · subst q; norm_num
  · subst q; norm_num
  · exact one_add_le_mixed hq

theorem beta_nonneg {q : ℕ} (hq : 2 ≤ q) : (0 : ℚ) ≤ beta q :=
  (show (0 : ℚ) ≤ 1 + 1 / (q : ℚ) by positivity).trans (one_add_le_beta hq)

theorem beta_le_gamma {q : ℕ} (hq : 2 ≤ q) (h3 : 3 ∣ q + 1) : beta q ≤ gamma q := by
  have hh := beta_le_mixed hq
  rw [mixed_eq_gamma_of_three_dvd h3] at hh
  exact hh

private theorem consumer13 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1) : 103 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkp : 1 ≤ k := by have := hp.pos; omega
  have hkb : k ≤ 7 := by omega
  have hcomp : ¬ (13 * k - 1).Prime := by interval_cases k <;> norm_num
  have he : p = 13 * k - 1 := by omega
  exact hcomp (he ▸ hp)

private theorem consumer47 {p : ℕ} (hp : p.Prime) (hd : 47 ∣ p + 1) : 281 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkp : 1 ≤ k := by have := hp.pos; omega
  have hkb : k ≤ 5 := by omega
  have hcomp : ¬ (47 * k - 1).Prime := by interval_cases k <;> norm_num
  have he : p = 47 * k - 1 := by omega
  exact hcomp (he ▸ hp)

private theorem consumer127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1) : 761 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkp : 1 ≤ k := by have := hp.pos; omega
  have hkb : k ≤ 5 := by omega
  have hcomp : ¬ (127 * k - 1).Prime := by interval_cases k <;> norm_num
  have he : p = 127 * k - 1 := by omega
  exact hcomp (he ▸ hp)

theorem beta_step {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2)
    (hp : p.Prime) (hp2 : p ≠ 2) (hseven : c = 7 → p = 13) (hd : c ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * beta p ≤ beta c := by
  by_cases h7 : c = 7
  · have hp13 := hseven h7
    subst c; subst p
    norm_num [beta]
  by_cases h13 : c = 13
  · subst c
    have hb := (beta_le_B hp.two_le).trans (B_anti (by norm_num : 2 ≤ 103) (consumer13 hp hd))
    have hh := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 1 + 1 / (13 : ℚ))
    norm_num [beta] at hh ⊢
    exact hh
  by_cases h47 : c = 47
  · subst c
    have hb := (beta_le_B hp.two_le).trans (B_anti (by norm_num : 2 ≤ 281) (consumer47 hp hd))
    have hh := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 1 + 1 / (47 : ℚ))
    norm_num [beta] at hh ⊢
    exact hh
  by_cases h127 : c = 127
  · subst c
    have hb := (beta_le_B hp.two_le).trans (B_anti (by norm_num : 2 ≤ 761) (consumer127 hp hd))
    have hh := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 1 + 1 / (127 : ℚ))
    norm_num [beta] at hh ⊢
    exact hh
  have hh := mul_le_mul_of_nonneg_left (beta_le_mixed hp.two_le)
    (by positivity : (0 : ℚ) ≤ 1 + 1 / (c : ℚ))
  simpa only [beta, if_neg h7, if_neg h13, if_neg h47, if_neg h127] using
    hh.trans (mixed_step hc hc2 hp hp2 hd)

private theorem small_remaining_root {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hq5 : q ≠ 5) (hq11 : q ≠ 11) (hq17 : q ≠ 17) (hq23 : q ≠ 23)
    (h3 : 3 ∣ q + 1)
    (hfree : ∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) :
    q = 47 ∨ q = 53 ∨ q = 71 ∨ q = 107 ∨ 191 ≤ q := by
  have hge47 : 47 ≤ q := by
    rcases small_charged_root hq hq2 hq5 hq23 h3 hfree with h | h | h
    · exact (hq11 h).elim
    · exact (hq17 h).elim
    · exact h
  by_cases hge191 : 191 ≤ q
  · exact Or.inr (Or.inr (Or.inr (Or.inr hge191)))
  have forbid (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3) : ¬ c ∣ q + 1 := by
    intro hd
    exact hc3 (hfree c hc hc2 hd)
  have h5f : ¬ 5 ∣ q + 1 := forbid 5 (by norm_num) (by norm_num) (by norm_num)
  have h7f : ¬ 7 ∣ q + 1 := forbid 7 (by norm_num) (by norm_num) (by norm_num)
  have h11f : ¬ 11 ∣ q + 1 := forbid 11 (by norm_num) (by norm_num) (by norm_num)
  have h17f : ¬ 17 ∣ q + 1 := forbid 17 (by norm_num) (by norm_num) (by norm_num)
  have h19f : ¬ 19 ∣ q + 1 := forbid 19 (by norm_num) (by norm_num) (by norm_num)
  have h23f : ¬ 23 ∣ q + 1 := forbid 23 (by norm_num) (by norm_num) (by norm_num)
  have h29f : ¬ 29 ∣ q + 1 := forbid 29 (by norm_num) (by norm_num) (by norm_num)
  have hle190 : q ≤ 190 := by omega
  interval_cases q <;> first | omega | (norm_num at hq; done) | (norm_num at h3; done) | (norm_num at h5f; done) | (norm_num at h7f; done) | (norm_num at h11f; done) | (norm_num at h17f; done) | (norm_num at h19f; done) | (norm_num at h23f; done) | (norm_num at h29f; done)

/-- The exact costs of53/107 (three each) and71 (two) sharpen the remaining budget. -/
theorem charged_roots_bound {a : ℕ} {P R : Finset ℕ} (C : Ctx P a)
    (hRP : R ⊆ P) (h5 : 5 ∈ P) (h11 : 11 ∉ P) (h17 : 17 ∉ P) (h23 : 23 ∉ P)
    (h3 : ∀ q ∈ R, 3 ∣ q + 1)
    (hfree : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) :
    ∏ q ∈ R, beta q ≤ (2304 / 1645 : ℚ) := by
  classical
  let T := R.erase 5
  have hTR : T ⊆ R := Finset.erase_subset _ _
  have hTP : T ⊆ P := hTR.trans hRP
  have hT5 : 5 ∉ T := Finset.notMem_erase _ _
  have hT3 : ∀ q ∈ T, 3 ∣ q + 1 := fun q hq => h3 q (hTR hq)
  have hsmall : ∀ q ∈ T, q = 47 ∨ q = 53 ∨ q = 71 ∨ q = 107 ∨ 191 ≤ q := fun q hq =>
    small_remaining_root (C.hP q (hTP hq)).1 (C.hP q (hTP hq)).2
      (fun he => hT5 (he ▸ hq)) (fun he => h11 (he ▸ hTP hq))
      (fun he => h17 (he ▸ hTP hq)) (fun he => h23 (he ▸ hTP hq))
      (hT3 q hq) (hfree q (hTR hq))
  have hdisj : Disjoint T ({5} : Finset ℕ) := by
    apply Finset.disjoint_left.mpr
    intro q hq hk
    exact hT5 ((Finset.mem_singleton.mp hk) ▸ hq)
  have hc3 : T.card ≤ 3 := by
    have hh := charged_budget_reserved C hTP
      (Finset.singleton_subset_iff.mpr h5) hdisj
      (by norm_num : 3 ^ 1 ∣ ∏ q ∈ ({5} : Finset ℕ), (q + 1)) hT3
    omega
  have disj_erase (c : ℕ) : Disjoint (T.erase c) ({5, c} : Finset ℕ) := by
    apply Finset.disjoint_left.mpr
    intro q hq hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hT5 (Finset.mem_of_mem_erase hq)
    · exact Finset.notMem_erase _ _ hq
  have cheap_erase (c : ℕ) (hc : c = 53 ∨ c = 107) (hcT : c ∈ T) : T.erase c = ∅ := by
    have hcost : 3 ^ 4 ∣ ∏ q ∈ ({5, c} : Finset ℕ), (q + 1) := by
      rcases hc with rfl | rfl <;> norm_num
    have hh := charged_budget_reserved C ((Finset.erase_subset _ _).trans hTP)
      (show ({5, c} : Finset ℕ) ⊆ P by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨h5, hTP hcT⟩) (disj_erase c) hcost
      (fun q hq => hT3 q (Finset.mem_of_mem_erase hq))
    exact Finset.card_eq_zero.mp (by omega)
  have hTbound : (∏ q ∈ T, beta q) ≤ (1728 / 1645 : ℚ) := by
    by_cases hcheap : 53 ∈ T ∨ 107 ∈ T
    · obtain ⟨c, hc, hcT⟩ : ∃ c, (c = 53 ∨ c = 107) ∧ c ∈ T := by
        rcases hcheap with h | h
        · exact ⟨53, Or.inl rfl, h⟩
        · exact ⟨107, Or.inr rfl, h⟩
      rw [← Finset.mul_prod_erase T beta hcT, cheap_erase c hc hcT, Finset.prod_empty, mul_one]
      rcases hc with rfl | rfl <;> norm_num [beta, mixed, gamma]
    push_neg at hcheap
    by_cases h71 : 71 ∈ T
    · have hc1 : (T.erase 71).card ≤ 1 := by
        have hh := charged_budget_reserved C ((Finset.erase_subset _ _).trans hTP)
          (show ({5, 71} : Finset ℕ) ⊆ P by
            simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨h5, hTP h71⟩) (disj_erase 71)
          (by norm_num : 3 ^ 3 ∣ ∏ q ∈ ({5, 71} : Finset ℕ), (q + 1))
          (fun q hq => hT3 q (Finset.mem_of_mem_erase hq))
        omega
      have huniform : ∀ q ∈ T.erase 71, beta q ≤ (36 / 35 : ℚ) := by
        intro q hq
        by_cases he : q = 47
        · subst q
          norm_num [beta]
        · have hq53 : 53 ≤ q := by
            rcases hsmall q (Finset.mem_of_mem_erase hq) with h | h | h | h | h
            all_goals omega
          have hh := (beta_le_gamma (C.hP q (hTP (Finset.mem_of_mem_erase hq))).1.two_le
            (hT3 q (Finset.mem_of_mem_erase hq))).trans
              (gamma_anti (by norm_num : 2 ≤ 53) hq53)
          norm_num [gamma] at hh
          exact hh
      have hb : (∏ q ∈ T.erase 71, beta q) ≤ (36 / 35 : ℚ) := by
        calc
          (∏ q ∈ T.erase 71, beta q) ≤ ∏ _q ∈ T.erase 71, (36 / 35 : ℚ) :=
            Finset.prod_le_prod
              (fun q hq => beta_nonneg (C.hP q (hTP (Finset.mem_of_mem_erase hq))).1.two_le) huniform
          _ = (36 / 35 : ℚ) ^ (T.erase 71).card := by rw [Finset.prod_const]
          _ ≤ (36 / 35 : ℚ) ^ 1 := pow_le_pow_right₀ (by norm_num) hc1
          _ = _ := by norm_num
      rw [← Finset.mul_prod_erase T beta h71]
      have hh := mul_le_mul_of_nonneg_left hb (beta_nonneg (by norm_num : 2 ≤ 71))
      norm_num [beta, mixed, gamma] at hh ⊢
      exact hh
    · have hlarge : ∀ q ∈ T, q = 47 ∨ 191 ≤ q := by
        intro q hq
        rcases hsmall q hq with he | he | he | he | hge
        · exact Or.inl he
        · exact (hcheap.1 (he ▸ hq)).elim
        · exact (h71 (he ▸ hq)).elim
        · exact (hcheap.2 (he ▸ hq)).elim
        · exact Or.inr hge
      have hb := Erdos1052MonotoneCapacityList.capacity_bound
        (w := gamma) (fun _ h => gamma_one_le h) gamma_anti
        (L := 191) (lb := 2) (n := 3) (hs := [47])
        (good := fun q => q = 47 ∨ 191 ≤ q) (R := T)
        (by norm_num) (by simp) (by simp)
        (by
          intro q hq _ hlt
          rcases hq with rfl | hq
          · simp
          · omega)
        (by
          intro q hq
          exact ⟨hlarge q hq, by rcases hlarge q hq with rfl | h; all_goals omega,
            by rcases hlarge q hq with rfl | h; all_goals omega⟩) hc3
      have hcap : (∏ q ∈ T, gamma q) ≤ (1728 / 1645 : ℚ) := by
        norm_num [gamma] at hb ⊢
        linarith only [hb]
      have hle : (∏ q ∈ T, beta q) ≤ ∏ q ∈ T, gamma q :=
        Finset.prod_le_prod
          (fun q hq => beta_nonneg (C.hP q (hTP hq)).1.two_le)
          (fun q hq => beta_le_gamma (C.hP q (hTP hq)).1.two_le (hT3 q hq))
      exact hle.trans hcap
  by_cases h5R : 5 ∈ R
  · rw [← Finset.mul_prod_erase R beta h5R]
    have hh := mul_le_mul_of_nonneg_left hTbound (beta_nonneg (by norm_num : 2 ≤ 5))
    norm_num [T, beta, mixed, gamma] at hh ⊢
    exact hh
  · have hTR' : T = R := Finset.erase_eq_of_notMem h5R
    rw [hTR'] at hTbound
    linarith only [hTbound]

private theorem mersenne_numerical :
    (∏ q ∈ Erdos1052SupportedMersenneProduct.survivors [] [] 5, mersenneWeight q) *
      (((Erdos1052SupportedMersenneProduct.cutoff : ℚ) + 1) /
        ((Erdos1052SupportedMersenneProduct.cutoff : ℚ) - 3)) ≤ (13531 / 10000 : ℚ) := by
  decide +kernel

/-- The13-containing alternative with11 and17 absent is impossible. -/
theorem excluded {a : ℕ} {P : Finset ℕ} (C : Ctx P a)
    (h3 : 3 ∉ P) (h23 : 23 ∉ P) (h5 : 5 ∈ P) (h13 : 13 ∈ P)
    (h11 : 11 ∉ P) (h17 : 17 ∉ P) : False := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hginfo : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P := by
    intro p hp h1
    obtain ⟨hc, hc2, hc3⟩ := (hg p).2.2.1 h1
    have hc3' : g p ≠ 3 := by simpa only [Finset.mem_singleton] using hc3
    exact ⟨hc, hc2, hc3', C.s1 _ hc hc2 hc3' p hp (hg p).1⟩
  have hginj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p' := by
    intro p hp p' hp' hgp he
    have h1 : g p ≠ 1 := by
      intro hbad
      have := (C.hP (g p) hgp).1
      rw [hbad] at this
      exact Nat.not_prime_one this
    obtain ⟨hc, hc2, hc3, _⟩ := hginfo p hp h1
    have hd' : g p ∣ p' + 1 := by rw [he]; exact (hg p').1
    exact C.s3 _ hc hc2 hc3 p hp p' hp' (hg p).1 hd' 
  let R := P.filter (fun q => g q ∉ P)
  have hRP : R ⊆ P := Finset.filter_subset _ _
  have hroot : ∀ q ∈ R, g q = 1 := by
    intro q hq
    by_contra h1
    exact (Finset.mem_filter.mp hq).2 (hginfo q (hRP hq) h1).2.2.2
  have hfree : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc hc2 hd
    have := (hg q).2.1 (hroot q hq) c hc hc2 hd
    simpa only [Finset.mem_singleton] using this
  have hge5 : ∀ q ∈ P, 5 ≤ q := by
    intro q hq
    have ho := (C.hP q hq).1.eq_two_or_odd.resolve_left (C.hP q hq).2
    have hp := (C.hP q hq).1.two_le
    have hn3 : q ≠ 3 := fun he => h3 (he ▸ hq)
    omega
  have hcharged : ∏ q ∈ R.filter (fun q => 3 ∣ q + 1), beta q ≤ (2304 / 1645 : ℚ) :=
    charged_roots_bound C
      (fun q hq => hRP (Finset.mem_filter.mp hq).1) h5 h11 h17 h23
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => hfree q (Finset.mem_filter.mp hq).1)
  have hpure : ∀ q ∈ R.filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k := by
    intro q hq
    refine two_pow_of_no_odd_prime fun c hc hc2 hd => ?_
    have he := hfree q (Finset.mem_filter.mp hq).1 c hc hc2 hd
    exact (Finset.mem_filter.mp hq).2 (he ▸ hd)
  have hmers : ∏ q ∈ R.filter (fun q => ¬ 3 ∣ q + 1), beta q ≤ (13531 / 10000 : ℚ) := by
    apply le_trans (Erdos1052SupportedMersenneProduct.finite_weight_product_bound
      beta mersenneWeight (R.filter (fun q => ¬ 3 ∣ q + 1)) [] [] 5 (by omega)
      (fun q hq => (C.hP q (hRP (Finset.mem_filter.mp hq).1)).1) hpure
      (fun q hq => hge5 q (hRP (Finset.mem_filter.mp hq).1))
      (by simp) (by simp) ?_ ?_ ?_) mersenne_numerical
    · intro q hq
      have hq2 := (C.hP q (hRP (Finset.mem_filter.mp hq).1)).1.two_le
      exact ⟨beta_nonneg hq2, beta_le_B hq2⟩
    · intro q hq
      unfold mersenneWeight
      split_ifs
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · have hge := Erdos1052SupportedMersenneProduct.survivor_ge hq
        exact Erdos1052SupportedMersenneProduct.one_le_weight (by omega)
    · intro q hq _
      have hq2 := (C.hP q (hRP (Finset.mem_filter.mp hq).1)).1.two_le
      unfold beta mersenneWeight Erdos1052SupportedMersenneProduct.weight
      split_ifs <;> first | exact le_rfl | exact mixed_le_B hq2
  have hpath : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ R, beta q := by
    refine path_bound g beta P.card P rfl (fun p hp => (C.hP p hp).1.pos)
      ?_ hginj (fun p hp => one_add_le_beta (C.hP p hp).1.two_le) ?_
    · intro p hp hgp
      have hh := two_mul_le (C.hP (g p) hgp).1 (C.hP (g p) hgp).2
        (C.hP p hp).1 (C.hP p hp).2 (hg p).1
      have := (C.hP (g p) hgp).1.two_le
      omega
    · intro p hp hgp
      apply beta_step (C.hP (g p) hgp).1 (C.hP (g p) hgp).2
        (C.hP p hp).1 (C.hP p hp).2 ?_ (hg p).1
      intro he
      have hd7 : 7 ∣ p + 1 := by rw [← he]; exact (hg p).1
      exact C.s3 7 (by norm_num) (by norm_num) (by norm_num) p hp 13 h13 hd7 (by norm_num)
  have hupper : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ (278352 / 146875 : ℚ) := by
    apply hpath.trans
    rw [← Finset.prod_filter_mul_prod_filter_not R (fun q => 3 ∣ q + 1) beta]
    have hh := mul_le_mul hcharged hmers
      (Finset.prod_nonneg fun q hq => beta_nonneg
        (C.hP q (hRP (Finset.mem_filter.mp hq).1)).1.two_le)
      (by norm_num : (0 : ℚ) ≤ 2304 / 1645)
    norm_num at hh ⊢
    exact hh
  have hbal := balance_q C
  have hseed : (1 : ℚ) / 2 ^ a ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hcoef : (1 + 1 / (2 : ℚ) ^ a) * (256 / 243) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) := by
    exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  have hchain := mul_le_mul hcoef hupper
    (Finset.prod_nonneg fun q hq => by positivity)
    (by positivity : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243))
  have hgap : (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) * (278352 / 146875) < 2 := by norm_num
  nlinarith only [hbal, hchain, hgap]


/-- The odd e7 residual kernel always contains11 or17. -/
theorem eleven_or_seventeen {a : ℕ} {P : Finset ℕ} (C : Ctx P a)
    (h3 : 3 ∉ P) (h23 : 23 ∉ P) : 11 ∈ P ∨ 17 ∈ P := by
  classical
  by_contra hh
  push_neg at hh
  have h5 := Erdos1052OddSevenForcesFive.five_mem C h3 h23
  have h13 := Erdos1052OddSevenForcesThirteen.thirteen_mem C h3 h23 h5 hh.1 hh.2
  exact excluded C h3 h23 h5 h13 hh.1 hh.2

end Erdos1052OddSevenForcesElevenOrSeventeen
/- END OddSevenForcesElevenOrSeventeenUnchecked.lean -/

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

/- BEGIN GammaSharedSourceWindowUnchecked.lean -/
/-! A shared executable source-window check. Each candidate is enumerated once,
then compared with all attached-source floors. The subproduct cutoff is sound
because every actual candidate below L has its odd squarefree part at most L.
Append after Wall6SourceWindowUnchecked. Not yet kernel compiled. -/
namespace Erdos1052FullSourceWindow
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd subProdsLe mem_subProdsLe)

def sharedSourceWindowOk (X Y F : List ℕ) (N L : ℕ) (f : ℕ → ℕ) : Bool :=
  let O := opens X
  let S := succProd X
  (subProdsLe L O).all (fun d => decide (d = 1) ||
    (List.range 5).all (fun j => ((3 ^ j * S) % 3 ^ 5 == 0) ||
      (List.range (Nat.log2 L + 1)).all (fun i => decide (i = 0) ||
        (O.all (fun c => decide (¬ c ∣ 2 ^ i * (3 ^ j * d) ∨
          f c ≤ 2 ^ i * (3 ^ j * d) - 1))) ||
        rejected X Y F N L (2 ^ i * (3 ^ j * d) - 1))))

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
/- END GammaSharedSourceWindowUnchecked.lean -/

/- BEGIN GammaCapacityWindowUnchecked.lean -/
/-! Finite candidate capacity for sole-three source roots.
Append after Wall6SourceWindowUnchecked. The list hs may contain unproved
or composite candidates; completeness, not primality, is the obligation. -/
namespace Erdos1052FullSourceWindow
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd subProds)

def capacityWindowOk (X Y F hs : List ℕ) (N L : ℕ) : Bool :=
  (subProds (opens X)).all (fun d => (List.range 5).all (fun j =>
    (List.range (Nat.log2 L + 1)).all (fun i =>
      decide (i = 0) || decide (d = 1) ||
        ((3 ^ j * succProd X) % 3 ^ 5 == 0) ||
        decide ((2 ^ i * (3 ^ j * d) - 1) ∈ hs) ||
        rejected X Y F N L (2 ^ i * (3 ^ j * d) - 1))))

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
/- END GammaCapacityWindowUnchecked.lean -/

/- BEGIN GammaCheckedTailUnchecked.lean -/
/-! Compose sole-three checked source windows with the common forest tail and
its exact normalized balance. Append after Wall6FiniteSourceTailUnchecked,
Wall6SourceWindowUnchecked, and Wall6CapacityWindowUnchecked. Uncompiled. -/
namespace Erdos1052GammaCheckedTail
open scoped BigOperators
open Erdos1052ChargedRootTail (gamma)
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd ledgerLeft weight_list balance_q)
open Erdos1052GammaFiniteSourceTail (β mersenneTail individual_tail capacity_tail)
open Erdos1052FullSourceWindow
  (attachedWindowOk attached_source_bound threeWindowOk three_bound capacityWindowOk capacity_cover)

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


/-- A fully checked individual-source terminal state, apart from the explicit
rational gap supplied by the computational certificate. -/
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

/-- A fully checked distinct-source-capacity terminal state. -/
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
/- END GammaCheckedTailUnchecked.lean -/

/- BEGIN GammaGuided4096CheckerUnchecked.lean -/
/-! Proof-guided sole-three checker. Numeric guidance is untrusted: every chosen
source floor, candidate list, proper divisor, and final rational gap is checked.
Wide checks execute only at terminal t/c nodes. No certificate data is included. -/
namespace Erdos1052GammaGuided4096
open scoped BigOperators
open Erdos1052ChargedRootTail (gamma)
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd ledgerLeft upOk lowOk winOk up_kill low_kill extend incl excl)
open Erdos1052GammaFiniteSourceTail (β mersenneTail individual_tail)
open Erdos1052FullSourceWindow
  (sharedSourceWindowOk shared_source_bound threeWindowOk three_bound capacityWindowOk)

def chargedFloor (N code : ℕ) : ℕ :=
  if code = 0 then 4096 * N else N + code - 1

def sourceFloor (X : List ℕ) (N : ℕ) (codes : List ℕ) (c : ℕ) : ℕ :=
  let code := codes.getD ((opens X).idxOf c) 0
  if code = 0 then min (4096 * N) (2 * c * N - 1) else N + code - 1

def sourceLimit (X : List ℕ) (N : ℕ) (codes : List ℕ) : ℕ :=
  ((opens X).map (sourceFloor X N codes)).foldl max 2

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

theorem capacityOk_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F offsets : List ℕ} {N ldelta jcode : ℕ} (h : St P X Y N)
    (hcheck : capacityOk X Y F N offsets ldelta jcode = true) : False := by
  simp only [capacityOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hN, hJ⟩, hL⟩, hpw⟩, hpos⟩, hroom⟩, hcap⟩, hfive⟩, hgap⟩ := hcheck
  exact Erdos1052GammaCheckedTail.capacity_kill C h hN hJ hL hpw hpos hroom hcap hfive hgap

inductive Certificate where
  | u
  | l
  | w : ℕ → Certificate → Certificate
  | d : Certificate → Certificate
  | b : Certificate → Certificate → Certificate
  | t : List ℕ → ℕ → Certificate
  | c : List ℕ → ℕ → ℕ → Certificate

open Certificate

def check (F : List ℕ) : Certificate → List ℕ → List ℕ → ℕ → Bool
  | u, X, _, _ => upOk X
  | l, X, _, N => lowOk X N
  | w delta child, X, Y, N => winOk X Y F N (N + delta) && check F child X Y (N + delta)
  | d child, X, Y, N => winOk X Y F N (2 * N - 1) && check F child X Y (2 * N - 1)
  | b t1 t2, X, Y, N => decide (N ∉ X) && check F t1 (N :: X) Y N && check F t2 X (N :: Y) N
  | t codes jcode, X, Y, N => individualOk X Y F N codes jcode
  | c offsets ldelta jcode, X, Y, N => capacityOk X Y F N offsets ldelta jcode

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
/- END GammaGuided4096CheckerUnchecked.lean -/

/- BEGIN OddSevenForcesElevenOrSeventeenDirectUnchecked.lean -/
/-! A direct analytic contraction:7 has consumer13 or a prime at least41; the composite
first consumers of13,47,127 improve the forest potential. Together with the
exact3-costs of53,71,107, this excludes simultaneous absence of11 and17.
Append after the five/seven forcing and finite-weighted Mersenne helpers; no thirteen_mem dependency. -/
namespace Erdos1052OddSevenForcesElevenOrSeventeenDirect
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate (Ctx balance_q)
open Erdos1052ChargedRootTail
open Erdos1052OddSevenForcesFive (small_charged_root charged_budget_reserved)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child two_pow_of_no_odd_prime path_bound two_mul_le B_anti)

def beta (q : ℕ) : ℚ :=
  if q = 7 then 64 / 51 else if q = 13 then 56 / 51 else
  if q = 47 then 36 / 35 else if q = 127 then 96 / 95 else mixed q

def mersenneWeight (q : ℕ) : ℚ :=
  if q = 7 then 64 / 51 else if q = 13 then 56 / 51 else
  if q = 47 then 36 / 35 else if q = 127 then 96 / 95 else
  Erdos1052SupportedMersenneProduct.weight q

theorem beta_le_mixed {q : ℕ} (hq : 2 ≤ q) : beta q ≤ mixed q := by
  unfold beta
  split_ifs with h7 h13 h47 h127
  · subst q; norm_num [mixed]
  · subst q; norm_num [mixed]
  · subst q; norm_num [mixed, gamma]
  · subst q; norm_num [mixed]
  · exact le_rfl

theorem beta_le_B {q : ℕ} (hq : 2 ≤ q) :
    beta q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
  (beta_le_mixed hq).trans (mixed_le_B hq)

theorem one_add_le_beta {q : ℕ} (hq : 2 ≤ q) :
    1 + 1 / (q : ℚ) ≤ beta q := by
  unfold beta
  split_ifs with h7 h13 h47 h127
  · subst q; norm_num
  · subst q; norm_num
  · subst q; norm_num
  · subst q; norm_num
  · exact one_add_le_mixed hq

theorem beta_nonneg {q : ℕ} (hq : 2 ≤ q) : (0 : ℚ) ≤ beta q :=
  (show (0 : ℚ) ≤ 1 + 1 / (q : ℚ) by positivity).trans (one_add_le_beta hq)

theorem beta_le_gamma {q : ℕ} (hq : 2 ≤ q) (h3 : 3 ∣ q + 1) : beta q ≤ gamma q := by
  have hh := beta_le_mixed hq
  rw [mixed_eq_gamma_of_three_dvd h3] at hh
  exact hh

private theorem consumer7 {p : ℕ} (hp : p.Prime) (hp13 : p ≠ 13)
    (hd : 7 ∣ p + 1) : 41 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkp : 1 ≤ k := by have := hp.pos; omega
  have hkb : k ≤ 5 := by omega
  have hk2 : k ≠ 2 := by intro he; subst k; omega
  have hcomp : ¬ (7 * k - 1).Prime := by interval_cases k <;> first | omega | norm_num
  have he : p = 7 * k - 1 := by omega
  exact hcomp (he ▸ hp)

private theorem consumer13 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1) : 103 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkp : 1 ≤ k := by have := hp.pos; omega
  have hkb : k ≤ 7 := by omega
  have hcomp : ¬ (13 * k - 1).Prime := by interval_cases k <;> norm_num
  have he : p = 13 * k - 1 := by omega
  exact hcomp (he ▸ hp)

private theorem consumer47 {p : ℕ} (hp : p.Prime) (hd : 47 ∣ p + 1) : 281 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkp : 1 ≤ k := by have := hp.pos; omega
  have hkb : k ≤ 5 := by omega
  have hcomp : ¬ (47 * k - 1).Prime := by interval_cases k <;> norm_num
  have he : p = 47 * k - 1 := by omega
  exact hcomp (he ▸ hp)

private theorem consumer127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1) : 761 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkp : 1 ≤ k := by have := hp.pos; omega
  have hkb : k ≤ 5 := by omega
  have hcomp : ¬ (127 * k - 1).Prime := by interval_cases k <;> norm_num
  have he : p = 127 * k - 1 := by omega
  exact hcomp (he ▸ hp)

theorem beta_step {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : c ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * beta p ≤ beta c := by
  by_cases h7 : c = 7
  · subst c
    by_cases hp13 : p = 13
    · subst p
      norm_num [beta]
    · have hb := (beta_le_B hp.two_le).trans
        (B_anti (by norm_num : 2 ≤ 41) (consumer7 hp hp13 hd))
      have hh := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 1 + 1 / (7 : ℚ))
      norm_num [beta] at hh ⊢
      linarith only [hh]
  by_cases h13 : c = 13
  · subst c
    have hb := (beta_le_B hp.two_le).trans (B_anti (by norm_num : 2 ≤ 103) (consumer13 hp hd))
    have hh := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 1 + 1 / (13 : ℚ))
    norm_num [beta] at hh ⊢
    exact hh
  by_cases h47 : c = 47
  · subst c
    have hb := (beta_le_B hp.two_le).trans (B_anti (by norm_num : 2 ≤ 281) (consumer47 hp hd))
    have hh := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 1 + 1 / (47 : ℚ))
    norm_num [beta] at hh ⊢
    exact hh
  by_cases h127 : c = 127
  · subst c
    have hb := (beta_le_B hp.two_le).trans (B_anti (by norm_num : 2 ≤ 761) (consumer127 hp hd))
    have hh := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 1 + 1 / (127 : ℚ))
    norm_num [beta] at hh ⊢
    exact hh
  have hh := mul_le_mul_of_nonneg_left (beta_le_mixed hp.two_le)
    (by positivity : (0 : ℚ) ≤ 1 + 1 / (c : ℚ))
  simpa only [beta, if_neg h7, if_neg h13, if_neg h47, if_neg h127] using
    hh.trans (mixed_step hc hc2 hp hp2 hd)

private theorem small_remaining_root {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hq5 : q ≠ 5) (hq11 : q ≠ 11) (hq17 : q ≠ 17) (hq23 : q ≠ 23)
    (h3 : 3 ∣ q + 1)
    (hfree : ∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) :
    q = 47 ∨ q = 53 ∨ q = 71 ∨ q = 107 ∨ 191 ≤ q := by
  have hge47 : 47 ≤ q := by
    rcases small_charged_root hq hq2 hq5 hq23 h3 hfree with h | h | h
    · exact (hq11 h).elim
    · exact (hq17 h).elim
    · exact h
  by_cases hge191 : 191 ≤ q
  · exact Or.inr (Or.inr (Or.inr (Or.inr hge191)))
  have forbid (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3) : ¬ c ∣ q + 1 := by
    intro hd
    exact hc3 (hfree c hc hc2 hd)
  have h5f : ¬ 5 ∣ q + 1 := forbid 5 (by norm_num) (by norm_num) (by norm_num)
  have h7f : ¬ 7 ∣ q + 1 := forbid 7 (by norm_num) (by norm_num) (by norm_num)
  have h11f : ¬ 11 ∣ q + 1 := forbid 11 (by norm_num) (by norm_num) (by norm_num)
  have h17f : ¬ 17 ∣ q + 1 := forbid 17 (by norm_num) (by norm_num) (by norm_num)
  have h19f : ¬ 19 ∣ q + 1 := forbid 19 (by norm_num) (by norm_num) (by norm_num)
  have h23f : ¬ 23 ∣ q + 1 := forbid 23 (by norm_num) (by norm_num) (by norm_num)
  have h29f : ¬ 29 ∣ q + 1 := forbid 29 (by norm_num) (by norm_num) (by norm_num)
  have hle190 : q ≤ 190 := by omega
  interval_cases q <;> first | omega | (norm_num at hq; done) | (norm_num at h3; done) | (norm_num at h5f; done) | (norm_num at h7f; done) | (norm_num at h11f; done) | (norm_num at h17f; done) | (norm_num at h19f; done) | (norm_num at h23f; done) | (norm_num at h29f; done)

/-- The exact costs of53/107 (three each) and71 (two) sharpen the remaining budget. -/
theorem charged_roots_bound {a : ℕ} {P R : Finset ℕ} (C : Ctx P a)
    (hRP : R ⊆ P) (h5 : 5 ∈ P) (h11 : 11 ∉ P) (h17 : 17 ∉ P) (h23 : 23 ∉ P)
    (h3 : ∀ q ∈ R, 3 ∣ q + 1)
    (hfree : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) :
    ∏ q ∈ R, beta q ≤ (2304 / 1645 : ℚ) := by
  classical
  let T := R.erase 5
  have hTR : T ⊆ R := Finset.erase_subset _ _
  have hTP : T ⊆ P := hTR.trans hRP
  have hT5 : 5 ∉ T := Finset.notMem_erase _ _
  have hT3 : ∀ q ∈ T, 3 ∣ q + 1 := fun q hq => h3 q (hTR hq)
  have hsmall : ∀ q ∈ T, q = 47 ∨ q = 53 ∨ q = 71 ∨ q = 107 ∨ 191 ≤ q := fun q hq =>
    small_remaining_root (C.hP q (hTP hq)).1 (C.hP q (hTP hq)).2
      (fun he => hT5 (he ▸ hq)) (fun he => h11 (he ▸ hTP hq))
      (fun he => h17 (he ▸ hTP hq)) (fun he => h23 (he ▸ hTP hq))
      (hT3 q hq) (hfree q (hTR hq))
  have hdisj : Disjoint T ({5} : Finset ℕ) := by
    apply Finset.disjoint_left.mpr
    intro q hq hk
    exact hT5 ((Finset.mem_singleton.mp hk) ▸ hq)
  have hc3 : T.card ≤ 3 := by
    have hh := charged_budget_reserved C hTP
      (Finset.singleton_subset_iff.mpr h5) hdisj
      (by norm_num : 3 ^ 1 ∣ ∏ q ∈ ({5} : Finset ℕ), (q + 1)) hT3
    omega
  have disj_erase (c : ℕ) : Disjoint (T.erase c) ({5, c} : Finset ℕ) := by
    apply Finset.disjoint_left.mpr
    intro q hq hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hT5 (Finset.mem_of_mem_erase hq)
    · exact Finset.notMem_erase _ _ hq
  have cheap_erase (c : ℕ) (hc : c = 53 ∨ c = 107) (hcT : c ∈ T) : T.erase c = ∅ := by
    have hcost : 3 ^ 4 ∣ ∏ q ∈ ({5, c} : Finset ℕ), (q + 1) := by
      rcases hc with rfl | rfl <;> norm_num
    have hh := charged_budget_reserved C ((Finset.erase_subset _ _).trans hTP)
      (show ({5, c} : Finset ℕ) ⊆ P by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨h5, hTP hcT⟩) (disj_erase c) hcost
      (fun q hq => hT3 q (Finset.mem_of_mem_erase hq))
    exact Finset.card_eq_zero.mp (by omega)
  have hTbound : (∏ q ∈ T, beta q) ≤ (1728 / 1645 : ℚ) := by
    by_cases hcheap : 53 ∈ T ∨ 107 ∈ T
    · obtain ⟨c, hc, hcT⟩ : ∃ c, (c = 53 ∨ c = 107) ∧ c ∈ T := by
        rcases hcheap with h | h
        · exact ⟨53, Or.inl rfl, h⟩
        · exact ⟨107, Or.inr rfl, h⟩
      rw [← Finset.mul_prod_erase T beta hcT, cheap_erase c hc hcT, Finset.prod_empty, mul_one]
      rcases hc with rfl | rfl <;> norm_num [beta, mixed, gamma]
    push_neg at hcheap
    by_cases h71 : 71 ∈ T
    · have hc1 : (T.erase 71).card ≤ 1 := by
        have hh := charged_budget_reserved C ((Finset.erase_subset _ _).trans hTP)
          (show ({5, 71} : Finset ℕ) ⊆ P by
            simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨h5, hTP h71⟩) (disj_erase 71)
          (by norm_num : 3 ^ 3 ∣ ∏ q ∈ ({5, 71} : Finset ℕ), (q + 1))
          (fun q hq => hT3 q (Finset.mem_of_mem_erase hq))
        omega
      have huniform : ∀ q ∈ T.erase 71, beta q ≤ (36 / 35 : ℚ) := by
        intro q hq
        by_cases he : q = 47
        · subst q
          norm_num [beta]
        · have hq53 : 53 ≤ q := by
            rcases hsmall q (Finset.mem_of_mem_erase hq) with h | h | h | h | h
            all_goals omega
          have hh := (beta_le_gamma (C.hP q (hTP (Finset.mem_of_mem_erase hq))).1.two_le
            (hT3 q (Finset.mem_of_mem_erase hq))).trans
              (gamma_anti (by norm_num : 2 ≤ 53) hq53)
          norm_num [gamma] at hh
          exact hh
      have hb : (∏ q ∈ T.erase 71, beta q) ≤ (36 / 35 : ℚ) := by
        calc
          (∏ q ∈ T.erase 71, beta q) ≤ ∏ _q ∈ T.erase 71, (36 / 35 : ℚ) :=
            Finset.prod_le_prod
              (fun q hq => beta_nonneg (C.hP q (hTP (Finset.mem_of_mem_erase hq))).1.two_le) huniform
          _ = (36 / 35 : ℚ) ^ (T.erase 71).card := by rw [Finset.prod_const]
          _ ≤ (36 / 35 : ℚ) ^ 1 := pow_le_pow_right₀ (by norm_num) hc1
          _ = _ := by norm_num
      rw [← Finset.mul_prod_erase T beta h71]
      have hh := mul_le_mul_of_nonneg_left hb (beta_nonneg (by norm_num : 2 ≤ 71))
      norm_num [beta, mixed, gamma] at hh ⊢
      exact hh
    · have hlarge : ∀ q ∈ T, q = 47 ∨ 191 ≤ q := by
        intro q hq
        rcases hsmall q hq with he | he | he | he | hge
        · exact Or.inl he
        · exact (hcheap.1 (he ▸ hq)).elim
        · exact (h71 (he ▸ hq)).elim
        · exact (hcheap.2 (he ▸ hq)).elim
        · exact Or.inr hge
      have hb := Erdos1052MonotoneCapacityList.capacity_bound
        (w := gamma) (fun _ h => gamma_one_le h) gamma_anti
        (L := 191) (lb := 2) (n := 3) (hs := [47])
        (good := fun q => q = 47 ∨ 191 ≤ q) (R := T)
        (by norm_num) (by simp) (by simp)
        (by
          intro q hq _ hlt
          rcases hq with rfl | hq
          · simp
          · omega)
        (by
          intro q hq
          exact ⟨hlarge q hq, by rcases hlarge q hq with rfl | h; all_goals omega,
            by rcases hlarge q hq with rfl | h; all_goals omega⟩) hc3
      have hcap : (∏ q ∈ T, gamma q) ≤ (1728 / 1645 : ℚ) := by
        norm_num [gamma] at hb ⊢
        linarith only [hb]
      have hle : (∏ q ∈ T, beta q) ≤ ∏ q ∈ T, gamma q :=
        Finset.prod_le_prod
          (fun q hq => beta_nonneg (C.hP q (hTP hq)).1.two_le)
          (fun q hq => beta_le_gamma (C.hP q (hTP hq)).1.two_le (hT3 q hq))
      exact hle.trans hcap
  by_cases h5R : 5 ∈ R
  · rw [← Finset.mul_prod_erase R beta h5R]
    have hh := mul_le_mul_of_nonneg_left hTbound (beta_nonneg (by norm_num : 2 ≤ 5))
    norm_num [T, beta, mixed, gamma] at hh ⊢
    exact hh
  · have hTR' : T = R := Finset.erase_eq_of_notMem h5R
    rw [hTR'] at hTbound
    linarith only [hTbound]

private theorem mersenne_numerical :
    (∏ q ∈ Erdos1052SupportedMersenneProduct.survivors [] [] 5, mersenneWeight q) *
      (((Erdos1052SupportedMersenneProduct.cutoff : ℚ) + 1) /
        ((Erdos1052SupportedMersenneProduct.cutoff : ℚ) - 3)) ≤ (13531 / 10000 : ℚ) := by
  decide +kernel

/-- Simultaneous absence of11 and17 is impossible once5 is present. -/
theorem excluded {a : ℕ} {P : Finset ℕ} (C : Ctx P a)
    (h3 : 3 ∉ P) (h23 : 23 ∉ P) (h5 : 5 ∈ P)
    (h11 : 11 ∉ P) (h17 : 17 ∉ P) : False := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hginfo : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P := by
    intro p hp h1
    obtain ⟨hc, hc2, hc3⟩ := (hg p).2.2.1 h1
    have hc3' : g p ≠ 3 := by simpa only [Finset.mem_singleton] using hc3
    exact ⟨hc, hc2, hc3', C.s1 _ hc hc2 hc3' p hp (hg p).1⟩
  have hginj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p' := by
    intro p hp p' hp' hgp he
    have h1 : g p ≠ 1 := by
      intro hbad
      have := (C.hP (g p) hgp).1
      rw [hbad] at this
      exact Nat.not_prime_one this
    obtain ⟨hc, hc2, hc3, _⟩ := hginfo p hp h1
    have hd' : g p ∣ p' + 1 := by rw [he]; exact (hg p').1
    exact C.s3 _ hc hc2 hc3 p hp p' hp' (hg p).1 hd' 
  let R := P.filter (fun q => g q ∉ P)
  have hRP : R ⊆ P := Finset.filter_subset _ _
  have hroot : ∀ q ∈ R, g q = 1 := by
    intro q hq
    by_contra h1
    exact (Finset.mem_filter.mp hq).2 (hginfo q (hRP hq) h1).2.2.2
  have hfree : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc hc2 hd
    have := (hg q).2.1 (hroot q hq) c hc hc2 hd
    simpa only [Finset.mem_singleton] using this
  have hge5 : ∀ q ∈ P, 5 ≤ q := by
    intro q hq
    have ho := (C.hP q hq).1.eq_two_or_odd.resolve_left (C.hP q hq).2
    have hp := (C.hP q hq).1.two_le
    have hn3 : q ≠ 3 := fun he => h3 (he ▸ hq)
    omega
  have hcharged : ∏ q ∈ R.filter (fun q => 3 ∣ q + 1), beta q ≤ (2304 / 1645 : ℚ) :=
    charged_roots_bound C
      (fun q hq => hRP (Finset.mem_filter.mp hq).1) h5 h11 h17 h23
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => hfree q (Finset.mem_filter.mp hq).1)
  have hpure : ∀ q ∈ R.filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k := by
    intro q hq
    refine two_pow_of_no_odd_prime fun c hc hc2 hd => ?_
    have he := hfree q (Finset.mem_filter.mp hq).1 c hc hc2 hd
    exact (Finset.mem_filter.mp hq).2 (he ▸ hd)
  have hmers : ∏ q ∈ R.filter (fun q => ¬ 3 ∣ q + 1), beta q ≤ (13531 / 10000 : ℚ) := by
    apply le_trans (Erdos1052SupportedMersenneProduct.finite_weight_product_bound
      beta mersenneWeight (R.filter (fun q => ¬ 3 ∣ q + 1)) [] [] 5 (by omega)
      (fun q hq => (C.hP q (hRP (Finset.mem_filter.mp hq).1)).1) hpure
      (fun q hq => hge5 q (hRP (Finset.mem_filter.mp hq).1))
      (by simp) (by simp) ?_ ?_ ?_) mersenne_numerical
    · intro q hq
      have hq2 := (C.hP q (hRP (Finset.mem_filter.mp hq).1)).1.two_le
      exact ⟨beta_nonneg hq2, beta_le_B hq2⟩
    · intro q hq
      unfold mersenneWeight
      split_ifs
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · have hge := Erdos1052SupportedMersenneProduct.survivor_ge hq
        exact Erdos1052SupportedMersenneProduct.one_le_weight (by omega)
    · intro q hq _
      have hq2 := (C.hP q (hRP (Finset.mem_filter.mp hq).1)).1.two_le
      unfold beta mersenneWeight Erdos1052SupportedMersenneProduct.weight
      split_ifs <;> first | exact le_rfl | exact mixed_le_B hq2
  have hpath : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ R, beta q := by
    refine path_bound g beta P.card P rfl (fun p hp => (C.hP p hp).1.pos)
      ?_ hginj (fun p hp => one_add_le_beta (C.hP p hp).1.two_le) ?_
    · intro p hp hgp
      have hh := two_mul_le (C.hP (g p) hgp).1 (C.hP (g p) hgp).2
        (C.hP p hp).1 (C.hP p hp).2 (hg p).1
      have := (C.hP (g p) hgp).1.two_le
      omega
    · intro p hp hgp
      exact beta_step (C.hP (g p) hgp).1 (C.hP (g p) hgp).2
        (C.hP p hp).1 (C.hP p hp).2 (hg p).1
  have hupper : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ (278352 / 146875 : ℚ) := by
    apply hpath.trans
    rw [← Finset.prod_filter_mul_prod_filter_not R (fun q => 3 ∣ q + 1) beta]
    have hh := mul_le_mul hcharged hmers
      (Finset.prod_nonneg fun q hq => beta_nonneg
        (C.hP q (hRP (Finset.mem_filter.mp hq).1)).1.two_le)
      (by norm_num : (0 : ℚ) ≤ 2304 / 1645)
    norm_num at hh ⊢
    exact hh
  have hbal := balance_q C
  have hseed : (1 : ℚ) / 2 ^ a ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hcoef : (1 + 1 / (2 : ℚ) ^ a) * (256 / 243) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) := by
    exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  have hchain := mul_le_mul hcoef hupper
    (Finset.prod_nonneg fun q hq => by positivity)
    (by positivity : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243))
  have hgap : (1 + 1 / (2 : ℚ) ^ 128) * (256 / 243) * (278352 / 146875) < 2 := by norm_num
  nlinarith only [hbal, hchain, hgap]


/-- The odd e7 residual kernel always contains11 or17. -/
theorem eleven_or_seventeen {a : ℕ} {P : Finset ℕ} (C : Ctx P a)
    (h3 : 3 ∉ P) (h23 : 23 ∉ P) : 11 ∈ P ∨ 17 ∈ P := by
  classical
  by_contra hh
  push_neg at hh
  have h5 := Erdos1052OddSevenForcesFive.five_mem C h3 h23
  exact excluded C h3 h23 h5 hh.1 hh.2

end Erdos1052OddSevenForcesElevenOrSeventeenDirect
/- END OddSevenForcesElevenOrSeventeenDirectUnchecked.lean -/

/- BEGIN GammaEncoded4096CheckerUnchecked.lean -/
/-! Encoded proof-guided sole-three checker. Numeric guidance is untrusted: every chosen
source floor, candidate list, proper divisor, and final rational gap is checked.
Wide checks execute only at terminal t/c nodes. No certificate data is included. -/
namespace Erdos1052GammaEncoded4096
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd ledgerLeft upOk lowOk winOk up_kill low_kill extend incl excl)
open Erdos1052GammaGuided4096 (individualOk_false capacityOk_false)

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
  Erdos1052GammaGuided4096.individualOk X Y F N
    (codes.map (floorOffset X N)) (floorOffset X N jcode)

def capacityOk (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (jcode : ℕ) : Bool :=
  let hs := codes.map (candidate X)
  Erdos1052GammaGuided4096.capacityOk X Y F N (hs.map (fun q => q - N))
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
/- END GammaEncoded4096CheckerUnchecked.lean -/

/- BEGIN GammaPacked4096CheckerUnchecked.lean -/
/- A bounded syntax decoder for proof guidance. The decoded certificate is still
checked by the sound encoded checker. The codebook, bits, and all numerical
instructions are untrusted data. -/
namespace Erdos1052GammaEncoded4096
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

end Erdos1052GammaEncoded4096
/- END GammaPacked4096CheckerUnchecked.lean -/

/- BEGIN GammaNatGapUnchecked.lean -/
/- Integer reflection of rational terminal inequalities. The executable
numerators and denominators avoid repeated rational normalization; these
identities retain exactly the same mathematical gap. Append after the
checked Gamma finite-tail and charged-root helpers. -/
namespace Erdos1052GammaNatGap
open scoped BigOperators
open Erdos1052GammaFiniteSourceTail (β)
open Erdos1052ChargedRootTail (gamma)

theorem beta_cast {n : ℕ} (hn : 2 ≤ n) :
    β n = ((n + 1 : ℕ) : ℚ) / ((n - 1 : ℕ) : ℚ) := by
  simp only [β, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ n)]

theorem gamma_cast {n : ℕ} (hn : 2 ≤ n) :
    gamma n = ((2 * (n + 1) : ℕ) : ℚ) / ((2 * n - 1 : ℕ) : ℚ) := by
  simp only [gamma, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    Nat.cast_sub (by omega : 1 ≤ 2 * n)]

theorem beta_prod {ι : Type*} (F : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ F, 2 ≤ f i) :
    (∏ i ∈ F, β (f i)) =
      ((∏ i ∈ F, (f i + 1) : ℕ) : ℚ) /
      ((∏ i ∈ F, (f i - 1) : ℕ) : ℚ) := by
  simp only [Nat.cast_prod]
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i hi => beta_cast (hf i hi)

theorem beta_list : ∀ (L : List ℕ), (∀ n ∈ L, 2 ≤ n) →
    (L.map β).prod = (((L.map (fun n => n + 1)).prod : ℕ) : ℚ) /
      (((L.map (fun n => n - 1)).prod : ℕ) : ℚ)
  | [], _ => by simp
  | n :: L, h => by
      simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
      rw [beta_cast (h n List.mem_cons_self),
        beta_list L (fun q hq => h q (List.mem_cons_of_mem n hq)), div_mul_div_comm]

theorem positive_beta_den {ι : Type*} (F : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ F, 2 ≤ f i) : 0 < ∏ i ∈ F, (f i - 1) :=
  Finset.prod_pos fun i hi => by have := hf i hi; omega

/-- Any positive integer ratio bounding the remaining forest can be checked
with a single natural-number comparison. No numerical approximation occurs. -/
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
/- END GammaNatGapUnchecked.lean -/

/- BEGIN GammaFastWindowsUnchecked.lean -/
/- Kernel-primitive versions of the already checked Gamma windows.
The recursive membership/factor loops follow @kleinebossie's accepted Wall6
checker (commit7f2f7139a9c67a6f2d4cd24764b2a34c8f65607e). Capacity also drops
subproducts above L; their candidates are necessarily outside the window. -/
namespace Erdos1052GammaFastWindows
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd subProdsLe mem_subProdsLe)

def memL (v : ℕ) : List ℕ → Bool
  | [] => false
  | a :: t => Nat.beq a v || memL v t

theorem memL_true (v : ℕ) : ∀ l : List ℕ, memL v l = true ↔ v ∈ l
  | [] => by simp [memL]
  | a :: t => by
      simp only [memL, Bool.or_eq_true, Nat.beq_eq, List.mem_cons, memL_true v t]
      exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩

def hasFactor (v : ℕ) : List ℕ → Bool
  | [] => false
  | f :: t => (Nat.blt 1 f && Nat.blt f v && Nat.beq (v % f) 0) || hasFactor v t

theorem hasFactor_true (v : ℕ) : ∀ F : List ℕ,
    hasFactor v F = true ↔ ∃ f ∈ F, 1 < f ∧ f < v ∧ v % f = 0
  | [] => by simp [hasFactor]
  | a :: t => by
      simp only [hasFactor, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq,
        Nat.beq_eq, hasFactor_true v t, List.mem_cons]
      aesop

def rejected (X Y F : List ℕ) (N L q : ℕ) : Bool :=
  Nat.blt q N || Nat.ble L q || memL q X || memL q Y || hasFactor q F

theorem rejected_true_iff (X Y F : List ℕ) (N L q : ℕ) :
    rejected X Y F N L q = true ↔ Erdos1052FullSourceWindow.rejected X Y F N L q = true := by
  simp only [rejected, Erdos1052FullSourceWindow.rejected, Bool.or_eq_true,
    Nat.blt_eq, Nat.ble_eq, memL_true, hasFactor_true, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  aesop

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

def sharedWindow (X Y F : List ℕ) (N L : ℕ) (f : ℕ → ℕ) : Bool :=
  let O := opens X
  let S := succProd X
  (subProdsLe L O).all (fun d => Nat.beq d 1 ||
    (List.range 5).all (fun j => Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 ||
      (List.range (Nat.log2 L + 1)).all (fun i => Nat.beq i 0 ||
        (O.all (fun c => !(Nat.beq ((2 ^ i * (3 ^ j * d)) % c) 0) ||
          Nat.ble (f c) (2 ^ i * (3 ^ j * d) - 1))) ||
        rejected X Y F N L (2 ^ i * (3 ^ j * d) - 1))))

theorem shared_true_iff (X Y F : List ℕ) (N L : ℕ) (f : ℕ → ℕ) :
    sharedWindow X Y F N L f = true ↔
      Erdos1052FullSourceWindow.sharedSourceWindowOk X Y F N L f = true := by
  simp only [sharedWindow, Erdos1052FullSourceWindow.sharedSourceWindowOk,
    List.all_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq,
    Bool.not_eq_true', beq_false_iff, decide_eq_true_eq, beq_iff_eq, Nat.dvd_iff_mod_eq_zero,
    rejected_true_iff]

def threeWindow (X Y F : List ℕ) (N L : ℕ) : Bool :=
  let S := succProd X
  (List.range 5).all (fun j => (List.range (Nat.log2 L + 1)).all (fun i =>
    Nat.beq i 0 || Nat.beq j 0 || Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 ||
      rejected X Y F N L (2 ^ i * 3 ^ j - 1)))

theorem three_true_iff (X Y F : List ℕ) (N L : ℕ) :
    threeWindow X Y F N L = true ↔
      Erdos1052FullSourceWindow.threeWindowOk X Y F N L = true := by
  simp only [threeWindow, Erdos1052FullSourceWindow.threeWindowOk,
    List.all_eq_true, Bool.or_eq_true, Nat.beq_eq, decide_eq_true_eq,
    beq_iff_eq, rejected_true_iff]

def capacityWindow (X Y F hs : List ℕ) (N L : ℕ) : Bool :=
  let S := succProd X
  (subProdsLe L (opens X)).all (fun d => (List.range 5).all (fun j =>
    (List.range (Nat.log2 L + 1)).all (fun i =>
      Nat.beq i 0 || Nat.beq d 1 || Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 ||
        memL (2 ^ i * (3 ^ j * d) - 1) hs ||
        rejected X Y F N L (2 ^ i * (3 ^ j * d) - 1))))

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

theorem shared_source_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p c : ℕ} (f : ℕ → ℕ) (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hc : c ∈ opens X) (hc3 : c ≠ 3)
    (hd : c ∣ p + 1) (hr : f c < 2 * c * N) (hu : f c ≤ L)
    (hcheck : sharedWindow X Y F N L f = true) : f c ≤ p :=
  Erdos1052FullSourceWindow.shared_source_bound C f h hp hpX hc hc3 hd hr hu
    ((shared_true_iff X Y F N L f).mp hcheck)

theorem three_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hp3 : 3 ∣ p + 1)
    (hpure : ∀ c, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3)
    (hcheck : threeWindow X Y F N L = true) : L ≤ p :=
  Erdos1052FullSourceWindow.three_bound C h hp hpX hp3 hpure
    ((three_true_iff X Y F N L).mp hcheck)

theorem capacity_cover {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F hs : List ℕ} {N L p c : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hc : c ∈ opens X) (hc3 : c ≠ 3)
    (hd : c ∣ p + 1) (hr : L < 2 * c * N) (hpL : p < L)
    (hcheck : capacityWindow X Y F hs N L = true) : p ∈ hs :=
  Erdos1052FullSourceWindow.capacity_cover C h hp hpX hc hc3 hd hr hpL
    (capacity_old_of_fast X Y F hs N L
      (fun c hc => (C.hP c (h.1 c (List.mem_filter.mp hc).1)).1.pos) hcheck)

end Erdos1052GammaFastWindows
/- END GammaFastWindowsUnchecked.lean -/

/- BEGIN GammaFastTailUnchecked.lean -/
/- Primitive Boolean source windows and one integer comparison per terminal.
All rational identities are proved once, outside the numerical certificate. -/
namespace Erdos1052GammaFastTail
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate (Ctx St opens succProd ledgerLeft)
open Erdos1052GammaFiniteSourceTail (β mersenneTail individual_tail capacity_tail)
open Erdos1052ChargedRootTail (gamma)
open Erdos1052GammaNatGap
open Erdos1052SupportedMersenneProduct (survivors cutoff survivor_ge)
open Erdos1052GammaFastWindows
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
      (hrooms c hc).1.2 (hrooms c hc).2 hshared
  · intro q hq hqX hq3 hpure
    exact three_bound C h hq hqX hq3 hpure hthree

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
    exact capacity_cover C h hq hqX hc hc3 hd (hroom c hc) hqL hcap
  · intro q hq hqX hq3 hpure
    exact three_bound C h hq hqX hq3 hpure hthree

end Erdos1052GammaFastTail
/- END GammaFastTailUnchecked.lean -/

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

/- BEGIN GammaFastLeafProfiles.leanpart -/
/-! Four identical-state primitive Boolean/integer terminal profiles.
Append after GammaFastWindows, GammaNatGap, and GammaFastTail. These are not a whole search trace.
The arithmetic guard replay and guidance expansion independently verified each state. -/
namespace Erdos1052GammaFastLeafProfiles
open Erdos1052Sole3FiveOddCertificate (Ctx St)
open Erdos1052GammaFastTail (individualOk capacityOk individualOk_false capacityOk_false)
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def factors : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,53,47,59,79,61,97,73,67,83,71,113,107,131,89,151,101,103,167,109,127,157,173,163,139,149,181,211,283,137,197,313,269,223,233,179,191,281,229,227,271,563,199,251,277,239,193,307,379,317,241,293,373,311,331,257,367,347,349,409,821,419,337,509,449,401,389,677,383,647,557,541,443,709,263,457,467,421,479,569,941,397,487,353,491,359,653,673,503,829,577,761,619,431,839,1013,641,751,683,463,1187,461,1877,631,743,439,1129,433,739,1289,719,997,1123,1571,887,1063,857,991,1681,1033,547,983,2153,607,661,659,3529,523,1153,2633,521,499,919,593,1201,643,617,1777,1171,1151,937,1447,1607,1109,3149,1091,1237,1051,1021,1493,859,1823,773,1367,1319,2543,1307,1223,1103,1381,1867,947,3571,571,1087,1499,811,1733,971,883,877,1277,10909,1009,3361,787,1321,587,809,733,769,613,853,967,1543,1019,2099,863,2551,1931,1531,2137,5669,1987,2609,4603,3779,1511,7949,1031,1283,701,1451,1423,2011,2053,4591,11071,2683,827,3391,599,3137,2531,2503,1097,4889,1567,3557,1811,1789,4241,5051,7817,2969,2017,727,1723,1399,1217,1213,5969,3673,4507,881,1721,7247,6101,3023,7829,9403,6199,3299,5059,2207,3931,1483,3079,1627,3869,2251,11183,1453,2111,2113,1409,1487,2579,2389,2887,2351,911,2339,3109,1889,1093,1609,2803,1429,1901,2789,13841,2287,2663,601,2357,1373,1693,2341,3389,929,1873,1291,1847,2213,1667,7741,1747,2267,2081,2293,10357,8321,4253,7213,1783,1549,3067,3623,823,2953,6571,3271,1663,1061,5003,3163,2677,1621,5197,953,46141,3569,4271,3019,1601,1699,6089,2069,3517,6091,9007,2699,1999,2767,2437,2939,37831,1933,4219,2243,5693,1117,10993,4987,2971,5371,8629,5879,4217,2617,3889,4999,6229,17957,104347,1583,6689,16381,6971,12899,10331,1973,4243,14639,5237,6113,797,3313,2273,8123,2749,1039,9263,1361,1669,1951,6803,1759,2027,20333,10513,2129,4817,1523,3727,3127,29959,12619,6599,10939,2269,2879,3259,9857,757,9901,12241,5623,6197,3461,2063,1279,17359,2963,14387,9173,12659,5527,5671,2707,7193,3701,7349,12433,11251,4723,977,8297,1801,2477,3631,17291,3037,3929,7129,2447,3217,10159,2689,7879,8737,2801,7681,2161,3089,1697,5923,3511,6827,5737,19801,8627,72313,2473,106397,1439,9377,77863,2659,15083,6361,10867,15131,32233,1259,12809,2837,19991,4289,70901,2237,14327,691,1249,3767,1297,5779,7237,110023,6247,1597,11887,2309,3181,10691,2671,6563,4423,4099,1741,22577,12907,22739,3671,1753,6133,3257,4871,3677,6427,1303,8467,2687,6421,8233,5987,2621,7559,39503,4993,3301,1979,3119,6869,8501,9167,3541,3307,11701,4937,5351,4049,3911,15661,1997,907,2777,7591,3011,3499,1301,6451,3659,3547,13381,1181,9001,3877,9949,16693,1163,15349,6131,1229,4307,8923,6397,1613,1831,3329,4327,40591,3919,9293,3539,1553,8941,33601,23879,21407,36857,2297,13043,12347,3583,31883,1709,12757,6221,2039,20323,1879,102061,2029,3373,20897,3469,14447,40993,64811,16649,25799,5113,4451,93179,28627,439063,9241,71719,1427,3167,725723,241807,958289,513053,13291,326449,90703,196579,1027003,197341,18041,20921,24169,8221,40357,255847,80513,468371,17729,519427,65437,58439,258443,24109,18583,857419,92369,75937,33773,127033,66587,2861,42821,6277,210437,3719,5483,50459,11633,596707,43661,159407,23227,58741,107881,2372141,36979,2851,212671,3821,2393,25097,9967,13729,114769,72053,194309,194989,27617,5701,9619,11351,421559,12449,402559,10243,32203,18719,577007,559201,716173,122011,107057,22073,35107,9479,9133,4691,3457,4001,50423,8831,8363,21841,149867,66499,28867,53173,8237,4159,303529,28961,13217,5023,7013,99497,5399,172969,4597,4877,5179,55813,7481,7057,60737,27103,5647,85037,48341,45659,13199,58549,97973,7151,8677,27239,39779,41687,125743,213589,8669,6163,1433,30829,7937,26849,700751,44843,2311333,31013,1389587,16349,14633,1657,16139,386303,172259,7187,196171,195281,9719,47387,145687,6343,113089,287801,4127,598487,1579051,390211,76283,6389,59567,4261,114901,267727,1871447,1861,117353,8107219,11621,13093,77617,16223,16883,4673,23917,4153,16069,4951,10139,11813,18427,12437,76387,11003,21227,4991303,13187,3041,5147,3559,82699,101483,287219,472541,17837,32423,2557,66697,3169,11321,752299,704303,25939,8017,3463,22147,236507,227569,2719,3881,12697,4909,78191,348731,9791,280373,7867,38639,3229,24337,184879,21997,5119,96289,51839,1801913,135617,2203,30097,141443,28031,16067,16799,24413,12823,6521,9811,20359,234463,15443,1212121,46489,18379,63391,15551,188273,230353,20879,2927,7669,51349,104119,24181,2239,3851,4621,28771,382253,9461,13963,29851,24821,12037,88747,19571,3413,13619,28591,26489,36709,9199,50817757,8009,7811,3643,38651,39181,6733,77471,10333,8821,2087,55243,65269,1185697,14891,19301,446123,2833,2684611,10133,28597,75917,73061,79159,4561,426193,11347909,93893,15991,18401,12868027,18947,6761,1913,17609,2198003,675187,127597,523793,55163,22613,182803,80527,99089,145177,11393,4457,24023,42643,74887,6011,1076297,72221,544171,177091,4643,2417,73523,70667,173267,11437,80447,13171,49739,147229,332467,13789,288853,42509,47857,182239,7333,38327,78203,2207017,9029,14009,3251,25469,80683,6607,198571,9721,26561,10009,2347,15601,7351,21157,7759,16603,2549,10663,8219,23537,21023,72953,6857,38047,4363,3923,5309,158017,80909,1742249,1457419,56671,378823,2539,4441,245899,35797,11119,2819,180751,96527,3433,623221,27793,122131,64717,29423,16451,117731,38449,42461,11959,182027,5107,10837,2383,7877,4549,47293,170123,36319,43013,20549,89491,3761,41243,27917,5087,3847,3833,13553,94613,24419,3798107,208213,224131,134339,387853,3331,13177,606311,118799,2741,6313,47148307,4463,8329,29153,8089,11471,3527,35879,73277,19717,16561,892439,156371,32839,6203,1430279,119653,284413,89273,3337777,4337,9103,4073,7019,15173,26189,11069,207497,5749,11597,4733,207811,8273,10937,89527,44101,27138301,19458107,2617067,18713,3175591,13367,3623821,13331,244753,4177,81071,537001,99793,12683863,21304891,40801,6299,1279661,2467,15277,1312093,816401,24671,10321,361223,40093,8263,153269,78157,201491,14281,16763,11681,12917,10949,60337,30011,8707,18517,28069,12301,9277,303469,6961,17231,10979,11987,292661,17387,84463,2441,59729,37783,453571,22201,9497,7253,376793,372943,923453,32141,58271,6959,3061,7069,13997,225263,1029481,32299,1811683,26227,191071,254489,211969,1192417,31469,13261,370571,15331,1049,211663,5813,1238771,1457891,11467,8191,195479,41947,23563,51169,400739,4447,13691,245591,100769,20399,4481,6997057,15731,125107,150779,317197,9349,16703,4229,38279,8039,12539,54979,81343,554923,2481851,27449,5689,16273,1619,54101,9281,24077,58733,9551,9623,94837,37699,9109,116969,5233,65899,7181,11093,35747,12997,30029,2600453,3863,40063,5939,4013,158129,27647,68389,10099,7517,44917,39241,2131,146743,4799,43711,9817,36793,109537,19379,34883,18587,3359,2141,11047,22699,36307,1559,18131,14411,4021,24421,17539,13207,14057,199877,18223,9787,196663,49789,3739,13921,19813,57571,108803,41759,354479,104311,13667,194101,1833157,4099517,172517,4679,81841,20509,2843,19501,26177,15451,41357,597187,93103,38377,31387,102533,16453,1074299,192601,34231,3491,2784871,77659,3253,29311,7331,3449,115259,4651,5639,79433,66467,426311,6529,1564363,21613,69557,6151,44273,2377,245527,49787,155377,28979,10501,130469,19237,186859,17093,36973,30431,2658203,34651,3733,2647,4057,18371,8563,8927,7703,9907,111871,14533,6493,95189,2472227,8311,92683,50441,3917,2371,3386857,1238921,14549,4903,56210591,2116651,38611,198277,22367,4259,36877,8389,42043,38543,426077,25747,49363,31019,21323,1090613,2065429,152791,30931,7873,2423,24229,33127,26021,3607,5867,63421,12979,55667,136739,26683,13613,242483,40693,26017,10667,53693,21937,21433,142591,111577,40177,33391,100361,14081,6047,2143,29297,10337,32309,188983,4339,22937,75781,220543,16937,86263,22973,3691,19997,10223,4201,29759,13931,9851,1489,83857,58099,109609,9689,305593,143999,39341,357083,888157,142433,101627,434459,10643483,12479,62539,58073,524047,19427,245983,42403,3209,7951,12161,15347,553193,30089,4397,1143193,16447,36947,44179,379087,44089,46811,148303,9431,473953,76949,118163,1471,57367,52009,25147,14983,26893,14369,6547,6271,93239,12713,10589,59671,5591,14759,53549,5081,19609,25573,59159,181943,39239,747463,29287,7477,273181,6841,28123,139267,35363,12373,66089,580529,62299,6791,100999,136751,58189,37139,1671437,2209853,1481,7121,21193,2711,2221,50129,6793,273929,64927,23869,3343,597781,139949,22093,585551,47059,43133,172607,8779,109819,3581,56053,107981,3637,24989,70373,9397,21821,5171,443867,3221,35023,67189,723263,317771,22921,1396819,14879,6577,727241,8623,21061,4973,89519,12959,173431,3518413,495589,26627,7757,12022303,5416303,2441809,543637,304961,14946797,5347,224633,160639,629143,94021,165367,5857,25943,12391,1993,16103,12263,14767,11131,188677,100343,6691,26993,4513,4297,159779,113279,757291,8243,5839,504677,10079,94151,27739,92639,17431,8269,12071,9437,55949,9283,6217,36017,12473,12569,51353,16477,5413,188311,5431,15439,4027,17389,12547,4493,95723,421501,33721,39521,24767,2399,6121,40699,6553,7541,37379,5437,4919,79697,4129,6863,89293,6673,22159,7027,24517,72481,36313,13469,12583,48299,2797,9539,267199,114599,126547,112691,6373,18553,23081,8819,2521,26879,116141,109097,17191,14713,34513,14813,31271,290141,5333,158663,2601817,264553,816691,2083,169843,5573471,13241,19447,54181,8807,17317,7699,5717,37199,2729,6269,64279,64499,14071,1025029,440651,420191,342569,130769,38851,12781,189353,21871,334861,11927,7657613,560137,32801,5827,10889,51203,71261,162709,927541,7547,12853,857431,1104119,22079,389927,175811,600239,55889,134047,1700269,37633,6581,41491,54367,5303,8641,53149,104971,27953,129527,67559,20231,15541,8069,1949,49823,53197,3203,7489,69539,22109,9209,115553,64301,24907,3001,163811,68743,121351,36187,1069,25037,35753,2731,5507,1871,4091,102539,28547,401839,41941,987809,235747,39047,5323,28409,406037,223759,665747,2167519,3467,6829,5903,1046849,9679,23549,140831,18217,29429,28163,594899,11833,74959,22441,219649,6653,8429,43499,22247,5443,10487,18521,40361,5279,12829,8377,784313,5227,193811,3943,225629,6737,81749,224629,15497,44483,167329,42293,281033,373777,10399,4759,181609,17747,3947,2713,8837,43607,58693,134867,8521,20357,1459,2179,6659,618757,3769,632447,29473,98143,250673,14783,33613,8419,5189,2693]

/-- Profile 0: smallest individual; 12 elementary rows. -/
def X0 : List ℕ := []
def Y0 : List ℕ := [3,5,7,31,61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked0 : individualOk X0 Y0 factors 7 [] 5 = true := by
  decide +kernel
theorem kills0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h : St P X0 Y0 7) : False := individualOk_false C h checked0
#print axioms Erdos1052GammaFastLeafProfiles.kills0

/-- Profile 1: largest individual enumeration; 3111 elementary rows. -/
def X1 : List ℕ := [67108351,16777183,524287,262111,210943,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
def Y1 : List ℕ := [3,17,31,47,61,73,137,191,257,383,443,617,733,761,823,887,1031,1523,2063,3181,4127,4943,6143,7103,7621,8807,9397,9887,11743,13183,14207,16381,26161,37591,39551,48767,79103,91463,108631,121951,132071,156971,162947,182927,195071,196583,372871,407221,451103,524221,780287,786431,1048573,1265657,1397761,2607167,3145721,4194271,4886663,8386571,14435327,19396213,33292033,33810431,36077567,39093311,41388791,49938431,57741311,62439127,64627231,100650623,100663097]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked1 : individualOk X1 Y1 factors 100663097 [436203711,19763521575,209676327,1881779217,1330645191,42519751,14819527,14819527] 51438944455 = true := by
  decide +kernel
theorem kills1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h : St P X1 Y1 100663097) : False := individualOk_false C h checked1
#print axioms Erdos1052GammaFastLeafProfiles.kills1

/-- Profile 2: largest capacity enumeration; 19409 elementary rows. -/
def X2 : List ℕ := [2885156863,2147483647,16777183,2405791,524287,131071,98047,94207,75181,37591,16381,8191,5503,383,127,103,43,37,23,19,13,11,7,5]
def Y2 : List ℕ := [3,17,31,47,61,73,137,191,257,367,823,1471,1531,3181,7621,9397,13183,26161,210943,1048573,4194271,4534471,4811581,18137887,33548287,54001663,67108351,310506271,1036842241,1231764991,4294148101]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked2 : capacityOk X2 Y2 factors 4294148101 [14179279356,15414091770,23354492922,47101304922,50993430522,64424804346,310979950866,313606054500,365005930362] 365005930363 0 = true := by
  decide +kernel
theorem kills2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h : St P X2 Y2 4294148101) : False := capacityOk_false C h checked2
#print axioms Erdos1052GammaFastLeafProfiles.kills2

/-- Profile 3: largest individual divisor cost; 1412 elementary rows. -/
def X3 : List ℕ := [151887871,26922241,524287,131071,18541,16381,9151,8191,1471,127,73,47,37,23,19,13,11,7,5]
def Y3 : List ℕ := [3,17,31,43,61,103,367,571,751,1033,1663,2287,3301,7591,9343,13723,18301,770047,1048573,2373247,3079627,4194271,4424767,6881551,9492991,12050431,16777183,33548287,67108351,197096191,303775741,861511711,1577046271,2147483647,3153539071,3446046847,4294148101,12614156287,20245525231,50456625151]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked3 : individualOk X3 Y3 factors 50456625151 [79582531485697,82860030581197,35133579919873,18262327297,756849377281,756849377281] 0 = true := by
  decide +kernel
theorem kills3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h : St P X3 Y3 50456625151) : False := individualOk_false C h checked3
#print axioms Erdos1052GammaFastLeafProfiles.kills3
end Erdos1052GammaFastLeafProfiles
/- END GammaFastLeafProfiles.leanpart -/

/- BEGIN GammaFastEncoded4096CheckerUnchecked.lean -/
/-! Encoded proof-guided sole-three checker. Numeric guidance is untrusted: every chosen
source floor, candidate list, proper divisor, and final rational gap is checked.
Wide checks execute only at terminal t/c nodes. No certificate data is included. -/
namespace Erdos1052GammaFastEncoded4096
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd ledgerLeft upOk lowOk winOk up_kill low_kill extend incl excl)
open Erdos1052GammaFastTail (individualOk_false capacityOk_false)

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
  Erdos1052GammaFastTail.individualOk X Y F N
    (codes.map (floorOffset X N)) (floorOffset X N jcode)

def capacityOk (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (jcode : ℕ) : Bool :=
  let hs := codes.map (candidate X)
  Erdos1052GammaFastTail.capacityOk X Y F N (hs.map (fun q => q - N))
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

end Erdos1052GammaFastEncoded4096
/- END GammaFastEncoded4096CheckerUnchecked.lean -/

/- BEGIN GammaFastPacked4096CheckerUnchecked.lean -/
/- A bounded syntax decoder for proof guidance. The decoded certificate is still
checked by the sound encoded checker. The codebook, bits, and all numerical
instructions are untrusted data. -/
namespace Erdos1052GammaFastEncoded4096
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

end Erdos1052GammaFastEncoded4096
/- END GammaFastPacked4096CheckerUnchecked.lean -/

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

/- BEGIN ElevenHighWIntegrationDiagnostic.lean -/
/- Integration-only checks for the four official high-w submission errors.
No finite arithmetic certificate is evaluated in this file. -/
namespace Erdos1052ElevenHighWIntegrationDiagnostic
open scoped BigOperators

/- Exact H2 type copied from merged PR43790; its newer import is unavailable
at the helper workflow pin1d213f09. The official submission keeps the real import. -/
def Target : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let w := (a.primeFactorsList.filter (fun p => p%3=0)).length + (a.primeFactorsList.filter (fun p => p%3=2)).length
    let S := n.primeFactors.filter (fun q => q ≠ 5 ∧ (q%24=5 ∨ q%24=23))
    Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    n.factorization 3=11 →
    (∀ d∈({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ), a%(2*d)≠d) →
    (∀ d∈({4,16} : Finset ℕ), a%(2*d)≠d) →
    (∀ d∈({6,15,17,19,21,41,107,113,159,166,173,178,194,200,202,206,213,214,218,226,227,232,233,237,239,241,248,253,254,263,267,274,278,279,283,293,296,298,299,301,305,309,326,327,329,331,337,341,344,365,367,373,381,382,386,394,395,397,398} : Finset ℕ), a%(2*d)≠d) →
    (∀ d∈({419,421,446,454,458,461,466,499,502,509,526,536,538,541,542,554,557,562,569,577,586,607,614,617,622,626,641,659,661,662,674,683,698,712,718,727,746,751,758,766,769,773,776,778,787,794,797,807,808,809,813,818,821,823,824,838,856,862,866,877,878,881,883,887,898,904,911,914,922,933,934,937,941,947,967,971,974,977,997,998} : Finset ℕ), a%(2*d)≠d) →
    5∣n → 1000^6<a → a%2=1 →
    (¬∀p∈a.primeFactors, p≤1000 ∧ p%3≠1) →
    w + (if 11∣n ∧ ¬5∣a then 1 else 0) + (∑ q ∈ S, (q+1).factorization 3) ≤ 6 →
    5≤w → S.card≤1 → (∀q∈S, ¬9∣q+1) → a≤A


private def rootX : List ℕ := [5]
private def rootY : List ℕ := [3, 7, 17, 67, 83, 331, 661]
private def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem initial {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h5 : 5 ∈ P)
    (hExcluded : ∀ y ∈ ([3, 7, 17, 67, 83, 331, 661] : List ℕ), y ∉ P) :
    St P rootX rootY 3 := by
  change St P [5] [3, 7, 17, 67, 83, 331, 661] 3
  refine ⟨by simpa using h5, by simp, hExcluded, ?_⟩
  intro p hp hp3
  have hpp := (hP p hp).1
  have hp2 := (hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

set_option maxHeartbeats 0 in
theorem final_adapter (excluded : ∀ {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (ha : padicValNat 2 n % 2 = 1)
    (hm : 262 ≤ padicValNat 2 n) (h5 : 5 ∣ n)
    (hw : 5 ≤ ((padicValNat 2 n).primeFactorsList.filter (fun p => p % 3 = 0)).length +
      ((padicValNat 2 n).primeFactorsList.filter (fun p => p % 3 = 2)).length), False) :
    Target := by
  refine ⟨0, ?_⟩
  intro n
  dsimp only
  intro h hiff he sieve1 sieve2 sieve3 sieve4 h5 hm ha nonsmooth weighted hw card nine
  exact (excluded h hiff he ha (by norm_num at hm ⊢; omega) h5 hw).elim

end Erdos1052ElevenHighWIntegrationDiagnostic

#print axioms Erdos1052ElevenHighWIntegrationDiagnostic.initial
#print axioms Erdos1052ElevenHighWIntegrationDiagnostic.final_adapter
/- END ElevenHighWIntegrationDiagnostic.lean -/

/- BEGIN ElevenFourInitialIntegrationDiagnostic.lean -/
namespace Erdos1052ElevenFourInitialIntegrationDiagnostic
private def rootX : List ℕ := []
private def rootY : List ℕ := [3, 7, 17, 67, 83, 331, 661]
private def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem initial {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hExcluded : ∀ y ∈ ([3, 7, 17, 67, 83, 331, 661] : List ℕ), y ∉ P) :
    St P rootX rootY 3 := by
  change St P [] [3, 7, 17, 67, 83, 331, 661] 3
  refine ⟨by simp, by simp, hExcluded, ?_⟩
  intro p hp hp3
  have hpp := (hP p hp).1
  have hp2 := (hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)
end Erdos1052ElevenFourInitialIntegrationDiagnostic
#print axioms Erdos1052ElevenFourInitialIntegrationDiagnostic.initial
/- END ElevenFourInitialIntegrationDiagnostic.lean -/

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

/- BEGIN EndpointRowResourcesUnchecked.lean -/
/-! Identify the exact ternary charge and ordinary-label mask of an endpoint
row q+1=2^i·3^j·d. These are purely arithmetic and independent of the forest. -/
namespace Erdos1052EndpointRowResources

theorem ternary_charge {p i j d : ℕ}
    (he : p + 1 = 2 ^ i * (3 ^ j * d)) (hd : ¬ 3 ∣ d) :
    (p + 1).factorization 3 = j := by
  have hd0 : d ≠ 0 := by
    intro hz
    exact hd (by rw [hz]; exact dvd_zero 3)
  rw [he, Nat.factorization_mul (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))
    (mul_ne_zero (pow_ne_zero _ (by norm_num : (3 : ℕ) ≠ 0)) hd0),
    Finsupp.add_apply,
    Nat.factorization_mul (pow_ne_zero _ (by norm_num : (3 : ℕ) ≠ 0)) hd0,
    Finsupp.add_apply, Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
  simp [Nat.factorization_eq_zero_of_not_dvd hd]

theorem ordinary_divisor_iff {p i j d c : ℕ}
    (he : p + 1 = 2 ^ i * (3 ^ j * d))
    (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3) :
    c ∣ p + 1 ↔ c ∣ d := by
  rw [he]
  constructor
  · intro h
    rcases hc.dvd_mul.mp h with h2 | h3d
    · have heq : c = 2 := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp
        (hc.dvd_of_dvd_pow h2)
      exact (hc2 heq).elim
    · rcases hc.dvd_mul.mp h3d with h3 | hd
      · have heq : c = 3 := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp
          (hc.dvd_of_dvd_pow h3)
        exact (hc3 heq).elim
      · exact hd
  · intro hd
    exact (hd.mul_left (3 ^ j)).mul_left (2 ^ i)

theorem ordinary_mask_eq {F : Finset ℕ} {p i j d : ℕ}
    (he : p + 1 = 2 ^ i * (3 ^ j * d))
    (hF : ∀ c ∈ F, c.Prime ∧ c ≠ 2 ∧ c ≠ 3) :
    F.filter (fun c => c ∣ p + 1) = F.filter (fun c => c ∣ d) := by
  apply Finset.filter_congr
  intro c hc
  exact ordinary_divisor_iff he (hF c hc).1 (hF c hc).2.1 (hF c hc).2.2

end Erdos1052EndpointRowResources
/- END EndpointRowResourcesUnchecked.lean -/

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

/- BEGIN GammaFastCoreUnchecked.lean -/
/- Primitive bounded ordinary windows, adapting the accepted source argument.
The hint function is arbitrary and untrusted. Every positive factor test proves
a strict proper divisor; no primality assumption is attached to the hint data. -/
namespace Erdos1052GammaFastCore
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate
  (Ctx St opens succProd subProds subProdsLe mem_subProds mem_subProdsLe
   mem_opens dvd_of_primes prod_mul_dvd pow_window)
open Erdos1052GammaFastWindows (memL memL_true hasFactor_true)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

def factor (hint : ℕ → ℕ) (F : List ℕ) (v : ℕ) : Bool :=
  Erdos1052GammaFastWindows.hasFactor v (F.take 16) ||
    (let g := Nat.gcd v (hint v)
     (Nat.blt 1 g && Nat.blt g v) || Erdos1052GammaFastWindows.hasFactor v F)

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

def candOk (hint : ℕ → ℕ) (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  Nat.ble N' v || memL v X || memL v Y || factor hint F v

def winOk (hint : ℕ → ℕ) (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  let S := succProd X
  let O := opens X
  Nat.blt N' (2 * N) &&
    (subProdsLe N O).all (fun d => (List.range 5).all (fun j =>
      Nat.beq ((3 ^ j * S) % 3 ^ 5) 0 || Nat.blt N (3 ^ j * d) ||
        candOk hint X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))

def upOk (X : List ℕ) : Bool := Nat.ble (2 * 243 * X.prod) (256 * succProd X)

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hc : upOk X = true) : False :=
  Erdos1052Sole3FiveOddCertificate.up_kill C h
    (by simpa only [upOk, Erdos1052Sole3FiveOddCertificate.upOk, Nat.ble_eq,
      decide_eq_true_eq] using hc)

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
/- END GammaFastCoreUnchecked.lean -/

/- BEGIN GammaFastCoreBucketsUnchecked.lean -/
/- Untrusted W-only proper-divisor product hints. Every use checks the gcd
strictly between1 and the candidate; the table needs no correctness theorem. -/
namespace Erdos1052GammaFastCore
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
def bucket (k : ℕ) : ℕ := (if Nat.blt k 128 then (if Nat.blt k 64 then (if Nat.blt k 32 then (if Nat.blt k 16 then (if Nat.blt k 8 then (if Nat.blt k 4 then (if Nat.blt k 2 then (if Nat.blt k 1 then 15677 else 10670059) else (if Nat.blt k 3 then 125017110010555930763 else 1690112241544211)) else (if Nat.blt k 6 then (if Nat.blt k 5 then 348203205348851 else 435568843) else (if Nat.blt k 7 then 2682907265778098687 else 20668650684646309))) else (if Nat.blt k 12 then (if Nat.blt k 10 then (if Nat.blt k 9 then 5274430018214198032549536403 else 166305538427263) else (if Nat.blt k 11 then 1 else 183668454187)) else (if Nat.blt k 14 then (if Nat.blt k 13 then 49929580896023 else 4016506932995371) else (if Nat.blt k 15 then 7769142912607 else 492120047870735708001577)))) else (if Nat.blt k 24 then (if Nat.blt k 20 then (if Nat.blt k 18 then (if Nat.blt k 17 then 25011218604299 else 36888625857287) else (if Nat.blt k 19 then 2184847528333 else 11682401)) else (if Nat.blt k 22 then (if Nat.blt k 21 then 2807026441 else 1) else (if Nat.blt k 23 then 19684036661 else 2756900677))) else (if Nat.blt k 28 then (if Nat.blt k 26 then (if Nat.blt k 25 then 15448276445694183924158147 else 12373074763748553431) else (if Nat.blt k 27 then 260150359669415607752819 else 46010593957)) else (if Nat.blt k 30 then (if Nat.blt k 29 then 3466456117 else 141550927915231) else (if Nat.blt k 31 then 3315022783 else 1768918418369969))))) else (if Nat.blt k 48 then (if Nat.blt k 40 then (if Nat.blt k 36 then (if Nat.blt k 34 then (if Nat.blt k 33 then 59110757315087 else 17231) else (if Nat.blt k 35 then 25358442757 else 25011174060685244798131882411)) else (if Nat.blt k 38 then (if Nat.blt k 37 then 122605495709 else 37547199811369095739) else (if Nat.blt k 39 then 1449481203277894657136171 else 2233333007537))) else (if Nat.blt k 44 then (if Nat.blt k 42 then (if Nat.blt k 41 then 369671578189724883421 else 197108304749450683) else (if Nat.blt k 43 then 52993 else 19914698759124339323)) else (if Nat.blt k 46 then (if Nat.blt k 45 then 37052447560301 else 125857492365932762363) else (if Nat.blt k 47 then 50698375143234995540449 else 38044688062134080279)))) else (if Nat.blt k 56 then (if Nat.blt k 52 then (if Nat.blt k 50 then (if Nat.blt k 49 then 4652819 else 67301504541493) else (if Nat.blt k 51 then 24785326261099 else 76217930427796151609)) else (if Nat.blt k 54 then (if Nat.blt k 53 then 10200409 else 100512430126266947) else (if Nat.blt k 55 then 157 else 119403458940713559743))) else (if Nat.blt k 60 then (if Nat.blt k 58 then (if Nat.blt k 57 then 22507 else 24917931139061789) else (if Nat.blt k 59 then 7156192730202889 else 143658795925961)) else (if Nat.blt k 62 then (if Nat.blt k 61 then 515549 else 479084423) else (if Nat.blt k 63 then 17697343 else 1836452458663)))))) else (if Nat.blt k 96 then (if Nat.blt k 80 then (if Nat.blt k 72 then (if Nat.blt k 68 then (if Nat.blt k 66 then (if Nat.blt k 65 then 4158220333 else 653) else (if Nat.blt k 67 then 100286657 else 2255419974497)) else (if Nat.blt k 70 then (if Nat.blt k 69 then 1141972463 else 14906686583) else (if Nat.blt k 71 then 28591 else 44942973212367379))) else (if Nat.blt k 76 then (if Nat.blt k 74 then (if Nat.blt k 73 then 6726469 else 794272017106227689) else (if Nat.blt k 75 then 228128777 else 3938735153)) else (if Nat.blt k 78 then (if Nat.blt k 77 then 489752106605381 else 254094193) else (if Nat.blt k 79 then 800449983701 else 10142020949)))) else (if Nat.blt k 88 then (if Nat.blt k 84 then (if Nat.blt k 82 then (if Nat.blt k 81 then 30074854541863 else 211650756802740793661) else (if Nat.blt k 83 then 26149 else 31379693657640131)) else (if Nat.blt k 86 then (if Nat.blt k 85 then 1499 else 428257) else (if Nat.blt k 87 then 15924847453 else 486531905479))) else (if Nat.blt k 92 then (if Nat.blt k 90 then (if Nat.blt k 89 then 6113 else 1216673659907) else (if Nat.blt k 91 then 857 else 2340986987)) else (if Nat.blt k 94 then (if Nat.blt k 93 then 1825695138201575206997 else 5307284423606396369) else (if Nat.blt k 95 then 4248119 else 14122230919673718823))))) else (if Nat.blt k 112 then (if Nat.blt k 104 then (if Nat.blt k 100 then (if Nat.blt k 98 then (if Nat.blt k 97 then 6285858188608619 else 577312127976637) else (if Nat.blt k 99 then 3234400983743 else 2612994511119259)) else (if Nat.blt k 102 then (if Nat.blt k 101 then 91287379 else 414053903737249) else (if Nat.blt k 103 then 7274320127 else 13831038071))) else (if Nat.blt k 108 then (if Nat.blt k 106 then (if Nat.blt k 105 then 15827541733 else 109547401) else (if Nat.blt k 107 then 6030308150481447706958233 else 1346414234547397)) else (if Nat.blt k 110 then (if Nat.blt k 109 then 8986331 else 95821018829) else (if Nat.blt k 111 then 762462616300396681387 else 280493)))) else (if Nat.blt k 120 then (if Nat.blt k 116 then (if Nat.blt k 114 then (if Nat.blt k 113 then 24988849 else 1259913963653) else (if Nat.blt k 115 then 789469611388948463933 else 45385537)) else (if Nat.blt k 118 then (if Nat.blt k 117 then 39848586139 else 67752894683529116115881) else (if Nat.blt k 119 then 66007307 else 1121326800227))) else (if Nat.blt k 124 then (if Nat.blt k 122 then (if Nat.blt k 121 then 4843932246899 else 10868794031) else (if Nat.blt k 123 then 830271388966603583 else 120629)) else (if Nat.blt k 126 then (if Nat.blt k 125 then 9012089 else 27879314793745082539) else (if Nat.blt k 127 then 457365264420787 else 619028998465724295089))))))) else (if Nat.blt k 192 then (if Nat.blt k 160 then (if Nat.blt k 144 then (if Nat.blt k 136 then (if Nat.blt k 132 then (if Nat.blt k 130 then (if Nat.blt k 129 then 632633260620949139 else 807283441842435893) else (if Nat.blt k 131 then 47734108759564379 else 48507843149)) else (if Nat.blt k 134 then (if Nat.blt k 133 then 3382635701 else 214410181) else (if Nat.blt k 135 then 29012273 else 67737811))) else (if Nat.blt k 140 then (if Nat.blt k 138 then (if Nat.blt k 137 then 829 else 131531) else (if Nat.blt k 139 then 627422371 else 62628143)) else (if Nat.blt k 142 then (if Nat.blt k 141 then 30762435479 else 4215095039088771030293) else (if Nat.blt k 143 then 270032895301149816581368979581 else 18002245455301)))) else (if Nat.blt k 152 then (if Nat.blt k 148 then (if Nat.blt k 146 then (if Nat.blt k 145 then 88409 else 407993167) else (if Nat.blt k 147 then 14168263 else 411415037067598511)) else (if Nat.blt k 150 then (if Nat.blt k 149 then 27638053549047297638592977 else 467282861) else (if Nat.blt k 151 then 128006657018761 else 31723639))) else (if Nat.blt k 156 then (if Nat.blt k 154 then (if Nat.blt k 153 then 18091 else 1868369) else (if Nat.blt k 155 then 9203155272629 else 32575604085958815991)) else (if Nat.blt k 158 then (if Nat.blt k 157 then 1028330738873033 else 48230197209211) else (if Nat.blt k 159 then 2807093 else 4075450073280479))))) else (if Nat.blt k 176 then (if Nat.blt k 168 then (if Nat.blt k 164 then (if Nat.blt k 162 then (if Nat.blt k 161 then 7619604739057 else 241635679) else (if Nat.blt k 163 then 774270252787 else 74690588105017)) else (if Nat.blt k 166 then (if Nat.blt k 165 then 1449867641 else 2140886099069771) else (if Nat.blt k 167 then 26297473 else 7830125329189013))) else (if Nat.blt k 172 then (if Nat.blt k 170 then (if Nat.blt k 169 then 746961921661477 else 760243620187) else (if Nat.blt k 171 then 3241880227 else 89)) else (if Nat.blt k 174 then (if Nat.blt k 173 then 3888018259 else 1) else (if Nat.blt k 175 then 108308131 else 157)))) else (if Nat.blt k 184 then (if Nat.blt k 180 then (if Nat.blt k 178 then (if Nat.blt k 177 then 179 else 341637066710750021226581) else (if Nat.blt k 179 then 1108193311 else 328136971)) else (if Nat.blt k 182 then (if Nat.blt k 181 then 11049943 else 84107) else (if Nat.blt k 183 then 11937413 else 547846091645426089))) else (if Nat.blt k 188 then (if Nat.blt k 186 then (if Nat.blt k 185 then 8023 else 1570625573723513) else (if Nat.blt k 187 then 3707560317940261 else 2243862683)) else (if Nat.blt k 190 then (if Nat.blt k 189 then 3840833 else 530000897483) else (if Nat.blt k 191 then 5213133817953553 else 15611)))))) else (if Nat.blt k 224 then (if Nat.blt k 208 then (if Nat.blt k 200 then (if Nat.blt k 196 then (if Nat.blt k 194 then (if Nat.blt k 193 then 1968612416737 else 21930941446573818961) else (if Nat.blt k 195 then 205085148520998718986328157 else 54205130131)) else (if Nat.blt k 198 then (if Nat.blt k 197 then 20109361 else 631) else (if Nat.blt k 199 then 5869713619942289071 else 1076321459866280161))) else (if Nat.blt k 204 then (if Nat.blt k 202 then (if Nat.blt k 201 then 26329 else 436539879731) else (if Nat.blt k 203 then 1454233340028496873 else 390208851010101377233849)) else (if Nat.blt k 206 then (if Nat.blt k 205 then 12091 else 1) else (if Nat.blt k 207 then 710613787353089 else 109201529)))) else (if Nat.blt k 216 then (if Nat.blt k 212 then (if Nat.blt k 210 then (if Nat.blt k 209 then 12695084405707149119 else 123579360938323) else (if Nat.blt k 211 then 373 else 1236415570331)) else (if Nat.blt k 214 then (if Nat.blt k 213 then 215009 else 187942008647764497133387) else (if Nat.blt k 215 then 26978917673 else 120139476357361543))) else (if Nat.blt k 220 then (if Nat.blt k 218 then (if Nat.blt k 217 then 817120464943 else 104409835757) else (if Nat.blt k 219 then 580924511602493 else 7022483355676784688061)) else (if Nat.blt k 222 then (if Nat.blt k 221 then 390906575341338059 else 137154942037) else (if Nat.blt k 223 then 79 else 719436525409187))))) else (if Nat.blt k 240 then (if Nat.blt k 232 then (if Nat.blt k 228 then (if Nat.blt k 226 then (if Nat.blt k 225 then 3928805179218417223028131 else 143332651093128617) else (if Nat.blt k 227 then 3572507 else 826725721211209)) else (if Nat.blt k 230 then (if Nat.blt k 229 then 2306932794533089 else 412111108322773) else (if Nat.blt k 231 then 528481 else 20039545797875503))) else (if Nat.blt k 236 then (if Nat.blt k 234 then (if Nat.blt k 233 then 1836878758540471 else 65234503974305137) else (if Nat.blt k 235 then 96414542374306948469 else 11157361099)) else (if Nat.blt k 238 then (if Nat.blt k 237 then 3040619 else 22683434338990677127) else (if Nat.blt k 239 then 2899879 else 14173720544681)))) else (if Nat.blt k 248 then (if Nat.blt k 244 then (if Nat.blt k 242 then (if Nat.blt k 241 then 157450303 else 5776247696773) else (if Nat.blt k 243 then 254311661996731 else 171924860923)) else (if Nat.blt k 246 then (if Nat.blt k 245 then 745703459 else 375073) else (if Nat.blt k 247 then 21501929945439989 else 127280303946431))) else (if Nat.blt k 252 then (if Nat.blt k 250 then (if Nat.blt k 249 then 978521078276761 else 166442519899) else (if Nat.blt k 251 then 62916277736012621 else 6101)) else (if Nat.blt k 254 then (if Nat.blt k 253 then 3086197217 else 709925622185821373) else (if Nat.blt k 255 then 651054157993 else (if Nat.blt k 256 then 189412777 else 1)))))))))
def windowWitness (q : ℕ) : ℕ := bucket (q % 257)
end Erdos1052GammaFastCore
/- END GammaFastCoreBucketsUnchecked.lean -/

/- BEGIN GammaFastCoreWindowProfiles.leanpart -/
/- Three ordinary-window profiles: largest old subproduct list, most factor
queries, and most residual gcd calls. Inputs copied from the audited full tree. -/
namespace Erdos1052GammaFastCoreProfiles
open Erdos1052Sole3FiveOddCertificate (Ctx St)
open Erdos1052GammaFastCore
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private def factors : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 47, 59, 79, 61, 97, 73, 67, 83, 71, 113, 107, 131, 89, 151, 101, 103, 167, 109, 127, 157, 173, 163, 139, 149, 181, 211, 283, 137, 197, 313, 269, 223, 233, 179, 191, 281, 229, 227, 271, 563, 199, 251, 277, 239, 193, 307, 379, 317, 241, 293, 373, 311, 331, 257, 367, 347, 349, 409, 821, 419, 337, 509, 449, 401, 389, 677, 383, 647, 557, 541, 443, 709, 263, 457, 467, 421, 479, 569, 941, 397, 487, 353, 491, 359, 653, 673, 503, 829, 577, 761, 619, 431, 839, 1013, 641, 751, 683, 463, 1187, 461, 1877, 631, 743, 439, 1129, 433, 739, 1289, 719, 997, 1123, 1571, 887, 1063, 857, 991, 1681, 1033, 547, 983, 2153, 607, 661, 659, 3529, 523, 1153, 2633, 521, 499, 919, 593, 1201, 643, 617, 1777, 1171, 1151, 937, 1447, 1607, 1109, 3149, 1091, 1237, 1051, 1021, 1493, 859, 1823, 773, 1367, 1319, 2543, 1307, 1223, 1103, 1381, 1867, 947, 3571, 571, 1087, 1499, 811, 1733, 971, 883, 877, 1277, 10909, 1009, 3361, 787, 1321, 587, 809, 733, 769, 613, 853, 967, 1543, 1019, 2099, 863, 2551, 1931, 1531, 2137, 5669, 1987, 2609, 4603, 3779, 1511, 7949, 1031, 1283, 701, 1451, 1423, 2011, 2053, 4591, 11071, 2683, 827, 3391, 599, 3137, 2531, 2503, 1097, 4889, 1567, 3557, 1811, 1789, 4241, 5051, 7817, 2969, 2017, 727, 1723, 1399, 1217, 1213, 5969, 3673, 4507, 881, 1721, 7247, 6101, 3023, 7829, 9403, 6199, 3299, 5059, 2207, 3931, 1483, 3079, 1627, 3869, 2251, 11183, 1453, 2111, 2113, 1409, 1487, 2579, 2389, 2887, 2351, 911, 2339, 3109, 1889, 1093, 1609, 2803, 1429, 1901, 2789, 13841, 2287, 2663, 601, 2357, 1373, 1693, 2341, 3389, 929, 1873, 1291, 1847, 2213, 1667, 7741, 1747, 2267, 2081, 2293, 10357, 8321, 4253, 7213, 1783, 1549, 3067, 3623, 823, 2953, 6571, 3271, 1663, 1061, 5003, 3163, 2677, 1621, 5197, 953, 46141, 3569, 4271, 3019, 1601, 1699, 6089, 2069, 3517, 6091, 9007, 2699, 1999, 2767, 2437, 2939, 37831, 1933, 4219, 2243, 5693, 1117, 10993, 4987, 2971, 5371, 8629, 5879, 4217, 2617, 3889, 4999, 6229, 17957, 104347, 1583, 6689, 16381, 6971, 12899, 10331, 1973, 4243, 14639, 5237, 6113, 797, 3313, 2273, 8123, 2749, 1039, 9263, 1361, 1669, 1951, 6803, 1759, 2027, 20333, 10513, 2129, 4817, 1523, 3727, 3127, 29959, 12619, 6599, 10939, 2269, 2879, 3259, 9857, 757, 9901, 12241, 5623, 6197, 3461, 2063, 1279, 17359, 2963, 14387, 9173, 12659, 5527, 5671, 2707, 7193, 3701, 7349, 12433, 11251, 4723, 977, 8297, 1801, 2477, 3631, 17291, 3037, 3929, 7129, 2447, 3217, 10159, 2689, 7879, 8737, 2801, 7681, 2161, 3089, 1697, 5923, 3511, 6827, 5737, 19801, 8627, 72313, 2473, 106397, 1439, 9377, 77863, 2659, 15083, 6361, 10867, 15131, 32233, 1259, 12809, 2837, 19991, 4289, 70901, 2237, 14327, 691, 1249, 3767, 1297, 5779, 7237, 110023, 6247, 1597, 11887, 2309, 3181, 10691, 2671, 6563, 4423, 4099, 1741, 22577, 12907, 22739, 3671, 1753, 6133, 3257, 4871, 3677, 6427, 1303, 8467, 2687, 6421, 8233, 5987, 2621, 7559, 39503, 4993, 3301, 1979, 3119, 6869, 8501, 9167, 3541, 3307, 11701, 4937, 5351, 4049, 3911, 15661, 1997, 907, 2777, 7591, 3011, 3499, 1301, 6451, 3659, 3547, 13381, 1181, 9001, 3877, 9949, 16693, 1163, 15349, 6131, 1229, 4307, 8923, 6397, 1613, 1831, 3329, 4327, 40591, 3919, 9293, 3539, 1553, 8941, 33601, 23879, 21407, 36857, 2297, 13043, 12347, 3583, 31883, 1709, 12757, 6221, 2039, 20323, 1879, 102061, 2029, 3373, 20897, 3469, 14447, 40993, 64811, 16649, 25799, 5113, 4451, 93179, 28627, 439063, 9241, 71719, 1427, 3167, 725723, 241807, 958289, 513053, 13291, 326449, 90703, 196579, 1027003, 197341, 18041, 20921, 24169, 8221, 40357, 255847, 80513, 468371, 17729, 519427, 65437, 58439, 258443, 24109, 18583, 857419, 92369, 75937, 33773, 127033, 66587, 2861, 42821, 6277, 210437, 3719, 5483, 50459, 11633, 596707, 43661, 159407, 23227, 58741, 107881, 2372141, 36979, 2851, 212671, 3821, 2393, 25097, 9967, 13729, 114769, 72053, 194309, 194989, 27617, 5701, 9619, 11351, 421559, 12449, 402559, 10243, 32203, 18719, 577007, 559201, 716173, 122011, 107057, 22073, 35107, 9479, 9133, 4691, 3457, 4001, 50423, 8831, 8363, 21841, 149867, 66499, 28867, 53173, 8237, 4159, 303529, 28961, 13217, 5023, 7013, 99497, 5399, 172969, 4597, 4877, 5179, 55813, 7481, 7057, 60737, 27103, 5647, 85037, 48341, 45659, 13199, 58549, 97973, 7151, 8677, 27239, 39779, 41687, 125743, 213589, 8669, 6163, 1433, 30829, 7937, 26849, 700751, 44843, 2311333, 31013, 1389587, 16349, 14633, 1657, 16139, 386303, 172259, 7187, 196171, 195281, 9719, 47387, 145687, 6343, 113089, 287801, 4127, 598487, 1579051, 390211, 76283, 6389, 59567, 4261, 114901, 267727, 1871447, 1861, 117353, 8107219, 11621, 13093, 77617, 16223, 16883, 4673, 23917, 4153, 16069, 4951, 10139, 11813, 18427, 12437, 76387, 11003, 21227, 4991303, 13187, 3041, 5147, 3559, 82699, 101483, 287219, 472541, 17837, 32423, 2557, 66697, 3169, 11321, 752299, 704303, 25939, 8017, 3463, 22147, 236507, 227569, 2719, 3881, 12697, 4909, 78191, 348731, 9791, 280373, 7867, 38639, 3229, 24337, 184879, 21997, 5119, 96289, 51839, 1801913, 135617, 2203, 30097, 141443, 28031, 16067, 16799, 24413, 12823, 6521, 9811, 20359, 234463, 15443, 1212121, 46489, 18379, 63391, 15551, 188273, 230353, 20879, 2927, 7669, 51349, 104119, 24181, 2239, 3851, 4621, 28771, 382253, 9461, 13963, 29851, 24821, 12037, 88747, 19571, 3413, 13619, 28591, 26489, 36709, 9199, 50817757, 8009, 7811, 3643, 38651, 39181, 6733, 77471, 10333, 8821, 2087, 55243, 65269, 1185697, 14891, 19301, 446123, 2833, 2684611, 10133, 28597, 75917, 73061, 79159, 4561, 426193, 11347909, 93893, 15991, 18401, 12868027, 18947, 6761, 1913, 17609, 2198003, 675187, 127597, 523793, 55163, 22613, 182803, 80527, 99089, 145177, 11393, 4457, 24023, 42643, 74887, 6011, 1076297, 72221, 544171, 177091, 4643, 2417, 73523, 70667, 173267, 11437, 80447, 13171, 49739, 147229, 332467, 13789, 288853, 42509, 47857, 182239, 7333, 38327, 78203, 2207017, 9029, 14009, 3251, 25469, 80683, 6607, 198571, 9721, 26561, 10009, 2347, 15601, 7351, 21157, 7759, 16603, 2549, 10663, 8219, 23537, 21023, 72953, 6857, 38047, 4363, 3923, 5309, 158017, 80909, 1742249, 1457419, 56671, 378823, 2539, 4441, 245899, 35797, 11119, 2819, 180751, 96527, 3433, 623221, 27793, 122131, 64717, 29423, 16451, 117731, 38449, 42461, 11959, 182027, 5107, 10837, 2383, 7877, 4549, 47293, 170123, 36319, 43013, 20549, 89491, 3761, 41243, 27917, 5087, 3847, 3833, 13553, 94613, 24419, 3798107, 208213, 224131, 134339, 387853, 3331, 13177, 606311, 118799, 2741, 6313, 47148307, 4463, 8329, 29153, 8089, 11471, 3527, 35879, 73277, 19717, 16561, 892439, 156371, 32839, 6203, 1430279, 119653, 284413, 89273, 3337777, 4337, 9103, 4073, 7019, 15173, 26189, 11069, 207497, 5749, 11597, 4733, 207811, 8273, 10937, 89527, 44101, 27138301, 19458107, 2617067, 18713, 3175591, 13367, 3623821, 13331, 244753, 4177, 81071, 537001, 99793, 12683863, 21304891, 40801, 6299, 1279661, 2467, 15277, 1312093, 816401, 24671, 10321, 361223, 40093, 8263, 153269, 78157, 201491, 14281, 16763, 11681, 12917, 10949, 60337, 30011, 8707, 18517, 28069, 12301, 9277, 303469, 6961, 17231, 10979, 11987, 292661, 17387, 84463, 2441, 59729, 37783, 453571, 22201, 9497, 7253, 376793, 372943, 923453, 32141, 58271, 6959, 3061, 7069, 13997, 225263, 1029481, 32299, 1811683, 26227, 191071, 254489, 211969, 1192417, 31469, 13261, 370571, 15331, 1049, 211663, 5813, 1238771, 1457891, 11467, 8191, 195479, 41947, 23563, 51169, 400739, 4447, 13691, 245591, 100769, 20399, 4481, 6997057, 15731, 125107, 150779, 317197, 9349, 16703, 4229, 38279, 8039, 12539, 54979, 81343, 554923, 2481851, 27449, 5689, 16273, 1619, 54101, 9281, 24077, 58733, 9551, 9623, 94837, 37699, 9109, 116969, 5233, 65899, 7181, 11093, 35747, 12997, 30029, 2600453, 3863, 40063, 5939, 4013, 158129, 27647, 68389, 10099, 7517, 44917, 39241, 2131, 146743, 4799, 43711, 9817, 36793, 109537, 19379, 34883, 18587, 3359, 2141, 11047, 22699, 36307, 1559, 18131, 14411, 4021, 24421, 17539, 13207, 14057, 199877, 18223, 9787, 196663, 49789, 3739, 13921, 19813, 57571, 108803, 41759, 354479, 104311, 13667, 194101, 1833157, 4099517, 172517, 4679, 81841, 20509, 2843, 19501, 26177, 15451, 41357, 597187, 93103, 38377, 31387, 102533, 16453, 1074299, 192601, 34231, 3491, 2784871, 77659, 3253, 29311, 7331, 3449, 115259, 4651, 5639, 79433, 66467, 426311, 6529, 1564363, 21613, 69557, 6151, 44273, 2377, 245527, 49787, 155377, 28979, 10501, 130469, 19237, 186859, 17093, 36973, 30431, 2658203, 34651, 3733, 2647, 4057, 18371, 8563, 8927, 7703, 9907, 111871, 14533, 6493, 95189, 2472227, 8311, 92683, 50441, 3917, 2371, 3386857, 1238921, 14549, 4903, 56210591, 2116651, 38611, 198277, 22367, 4259, 36877, 8389, 42043, 38543, 426077, 25747, 49363, 31019, 21323, 1090613, 2065429, 152791, 30931, 7873, 2423, 24229, 33127, 26021, 3607, 5867, 63421, 12979, 55667, 136739, 26683, 13613, 242483, 40693, 26017, 10667, 53693, 21937, 21433, 142591, 111577, 40177, 33391, 100361, 14081, 6047, 2143, 29297, 10337, 32309, 188983, 4339, 22937, 75781, 220543, 16937, 86263, 22973, 3691, 19997, 10223, 4201, 29759, 13931, 9851, 1489, 83857, 58099, 109609, 9689, 305593, 143999, 39341, 357083, 888157, 142433, 101627, 434459, 10643483, 12479, 62539, 58073, 524047, 19427, 245983, 42403, 3209, 7951, 12161, 15347, 553193, 30089, 4397, 1143193, 16447, 36947, 44179, 379087, 44089, 46811, 148303, 9431, 473953, 76949, 118163, 1471, 57367, 52009, 25147, 14983, 26893, 14369, 6547, 6271, 93239, 12713, 10589, 59671, 5591, 14759, 53549, 5081, 19609, 25573, 59159, 181943, 39239, 747463, 29287, 7477, 273181, 6841, 28123, 139267, 35363, 12373, 66089, 580529, 62299, 6791, 100999, 136751, 58189, 37139, 1671437, 2209853, 1481, 7121, 21193, 2711, 2221, 50129, 6793, 273929, 64927, 23869, 3343, 597781, 139949, 22093, 585551, 47059, 43133, 172607, 8779, 109819, 3581, 56053, 107981, 3637, 24989, 70373, 9397, 21821, 5171, 443867, 3221, 35023, 67189, 723263, 317771, 22921, 1396819, 14879, 6577, 727241, 8623, 21061, 4973, 89519, 12959, 173431, 3518413, 495589, 26627, 7757, 12022303, 5416303, 2441809, 543637, 304961, 14946797, 5347, 224633, 160639, 629143, 94021, 165367, 5857, 25943, 12391, 1993, 16103, 12263, 14767, 11131, 188677, 100343, 6691, 26993, 4513, 4297, 159779, 113279, 757291, 8243, 5839, 504677, 10079, 94151, 27739, 92639, 17431, 8269, 12071, 9437, 55949, 9283, 6217, 36017, 12473, 12569, 51353, 16477, 5413, 188311, 5431, 15439, 4027, 17389, 12547, 4493, 95723, 421501, 33721, 39521, 24767, 2399, 6121, 40699, 6553, 7541, 37379, 5437, 4919, 79697, 4129, 6863, 89293, 6673, 22159, 7027, 24517, 72481, 36313, 13469, 12583, 48299, 2797, 9539, 267199, 114599, 126547, 112691, 6373, 18553, 23081, 8819, 2521, 26879, 116141, 109097, 17191, 14713, 34513, 14813, 31271, 290141, 5333, 158663, 2601817, 264553, 816691, 2083, 169843, 5573471, 13241, 19447, 54181, 8807, 17317, 7699, 5717, 37199, 2729, 6269, 64279, 64499, 14071, 1025029, 440651, 420191, 342569, 130769, 38851, 12781, 189353, 21871, 334861, 11927, 7657613, 560137, 32801, 5827, 10889, 51203, 71261, 162709, 927541, 7547, 12853, 857431, 1104119, 22079, 389927, 175811, 600239, 55889, 134047, 1700269, 37633, 6581, 41491, 54367, 5303, 8641, 53149, 104971, 27953, 129527, 67559, 20231, 15541, 8069, 1949, 49823, 53197, 3203, 7489, 69539, 22109, 9209, 115553, 64301, 24907, 3001, 163811, 68743, 121351, 36187, 1069, 25037, 35753, 2731, 5507, 1871, 4091, 102539, 28547, 401839, 41941, 987809, 235747, 39047, 5323, 28409, 406037, 223759, 665747, 2167519, 3467, 6829, 5903, 1046849, 9679, 23549, 140831, 18217, 29429, 28163, 594899, 11833, 74959, 22441, 219649, 6653, 8429, 43499, 22247, 5443, 10487, 18521, 40361, 5279, 12829, 8377, 784313, 5227, 193811, 3943, 225629, 6737, 81749, 224629, 15497, 44483, 167329, 42293, 281033, 373777, 10399, 4759, 181609, 17747, 3947, 2713, 8837, 43607, 58693, 134867, 8521, 20357, 1459, 2179, 6659, 618757, 3769, 632447, 29473, 98143, 250673, 14783, 33613, 8419, 5189, 2693]
private def X0 : List ℕ := [2147483647, 306151423, 16777183, 4194271, 2096893, 1048447, 524287, 131071, 98047, 9343, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5]
private def Y0 : List ℕ := [1744827031, 1032814591, 539650687, 436204183, 384303103, 312246271, 219149407, 205695487, 134912671, 109051903, 73269247, 33554167, 12855967, 10196887, 4579327, 1048573, 1008607, 851863, 819493, 803497, 262111, 252151, 76231, 71551, 16381, 7591, 6277, 5503, 1663, 1531, 1117, 311, 257, 191, 137, 127, 103, 47, 17, 3, 31, 61]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
set_option profiler true in
private theorem checked0 : winOk windowWitness X0 Y0 factors 2147483647 2344326373 = true := by
  decide +kernel

theorem extends0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h : St P X0 Y0 2147483647) : St P X0 Y0 2344326373 :=
  extend windowWitness C h checked0

private def X1 : List ℕ := [16777183, 1048447, 524287, 131071, 13183, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]
private def Y1 : List ℕ := [290236927, 224190991, 153976831, 77585077, 67108351, 33292033, 13393927, 11184127, 9018367, 4534951, 4194271, 3902167, 3348481, 2096893, 1048573, 699007, 404113, 262111, 37591, 35227, 16381, 9397, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3, 31, 61]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
set_option profiler true in
private theorem checked1 : winOk windowWitness X1 Y1 factors 290236927 580473853 = true := by
  decide +kernel

theorem extends1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h : St P X1 Y1 290236927) : St P X1 Y1 580473853 :=
  extend windowWitness C h checked1

private def X2 : List ℕ := [4194271, 1935781, 131071, 11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]
private def Y2 : List ℕ := [499431497, 371669951, 135249791, 45083263, 33554167, 16906223, 16158367, 8454143, 1048447, 786431, 566911, 563663, 528383, 524287, 262111, 225527, 210943, 196583, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 18793, 16381, 13183, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3, 31, 61]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
set_option profiler true in
private theorem checked2 : winOk windowWitness X2 Y2 factors 499431497 998862993 = true := by
  decide +kernel

theorem extends2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h : St P X2 Y2 499431497) : St P X2 Y2 998862993 :=
  extend windowWitness C h checked2

end Erdos1052GammaFastCoreProfiles
#print axioms Erdos1052GammaFastCoreProfiles.extends0
#print axioms Erdos1052GammaFastCoreProfiles.extends1
#print axioms Erdos1052GammaFastCoreProfiles.extends2
/- END GammaFastCoreWindowProfiles.leanpart -/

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

/- BEGIN EndpointFilteredOptionsUnchecked.lean -/
/-! Concrete filtered endpoint options. The full row specification supplies
coverage, and the certified Fermat predicate cannot remove any real prime.
An optimized enumeration only needs to refine this finite specification. -/
namespace Erdos1052EndpointFilteredOptions

def options (F : List ℕ) (b lo B : ℕ) (banned : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (Erdos1052EndpointOptionCoverage.rows F b B).filter fun row =>
    Nat.ble lo row.1 && Nat.ble row.1 B &&
      Erdos1052EndpointFermatAdmit.primePass row.1 && decide (row.1 ∉ banned)

theorem prime_covered {F banned : List ℕ} {p b lo B : ℕ}
    (hF : ∀ c ∈ F, c.Prime) (hp : p.Prime) (hp2 : p ≠ 2)
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ F)
    (hsq : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ p + 1)
    (hbudget : ¬ 3 ^ (b + 1) ∣ p + 1)
    (hlo : lo ≤ p) (hhi : p ≤ B) (hban : p ∉ banned) :
    ∃ d j, (p, d, j) ∈ options F b lo B banned := by
  obtain ⟨d, j, hrow⟩ := Erdos1052EndpointOptionCoverage.row_coverage
    hF hp hp2 hknown hsq hbudget hhi
  refine ⟨d, j, ?_⟩
  simp only [options, List.mem_filter, Bool.and_eq_true, Nat.ble_eq,
    decide_eq_true_eq]
  exact ⟨hrow, ⟨⟨⟨hlo, hhi⟩, Erdos1052EndpointFermatAdmit.prime_admitted p hp⟩, hban⟩⟩

end Erdos1052EndpointFilteredOptions
/- END EndpointFilteredOptionsUnchecked.lean -/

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

/- The direct Lean log includes the axiom dependency checks for public helpers. -/
#print axioms Erdos1052GammaNatGap.beta_list
#print axioms Erdos1052GammaNatGap.gap_of_nat
#print axioms Erdos1052GammaFastWindows.shared_source_bound
#print axioms Erdos1052GammaFastWindows.capacity_cover
#print axioms Erdos1052GammaFastTail.individualOk_false
#print axioms Erdos1052GammaFastTail.capacityOk_false
#print axioms Erdos1052IteratedConsumerPotential.weight_le_B
#print axioms Erdos1052IteratedConsumerPotential.weight_decreases
#print axioms Erdos1052IteratedConsumerPotential.weight_step
#print axioms Erdos1052IteratedConsumerPotential.iterated_path_bound
#print axioms Erdos1052GammaFastEncoded4096.sound
#print axioms Erdos1052GammaFastEncoded4096.packed_sound
#print axioms Erdos1052FiniteConsumerChildren.consumer_covered
#print axioms Erdos1052FiniteConsumerChildren.finite_path_bound
#print axioms Erdos1052EndpointFermatAdmit.prime_admitted
#print axioms Erdos1052EndpointSpentLabels.unavailable_source
#print axioms Erdos1052EndpointSpentLabels.endpoint_spent_source
#print axioms EndpointPacking.covers
#print axioms EndpointPacking.normalized
#print axioms EndpointPacking.remaining_card
#print axioms EndpointPacking.valid_of_resources
#print axioms EndpointPacking.packed_resource_bound
#print axioms EndpointPacking.sparse_covers
#print axioms EndpointPacking.pruned_covers
#print axioms EndpointPacking.far_resource_bound
#print axioms Erdos1052EndpointResourceAllocation.used_disjoint
#print axioms Erdos1052EndpointResourceAllocation.sum_charge_le
#print axioms Erdos1052EndpointOptionCoverage.root_factorization
#print axioms Erdos1052EndpointOptionCoverage.row_coverage
#print axioms Erdos1052CertifiedEndpointPath.path_bound
#print axioms Erdos1052CertifiedEndpointPath.step
#print axioms Erdos1052EndpointRowResources.ternary_charge
#print axioms Erdos1052EndpointRowResources.ordinary_mask_eq
#print axioms Erdos1052EndpointForest.priority_forest
#print axioms Erdos1052EndpointForest.product_bound
#print axioms Erdos1052CertifiedEndpointForest.product_bound
#print axioms Erdos1052GammaFastCore.factor_sound
#print axioms Erdos1052GammaFastCore.up_kill
#print axioms Erdos1052GammaFastCore.extend
#print axioms Erdos1052EndpointMersenneTail.product_bound
#print axioms Erdos1052EndpointFilteredOptions.prime_covered
#print axioms EndpointPacking.cutoff_contradiction
#print axioms Erdos1052EndpointBoundedOptions.row_coverage
#print axioms Erdos1052EndpointBoundedOptions.prime_covered
#print axioms Erdos1052EndpointCanonicalOptions.prime_mem
#print axioms Erdos1052EndpointRootCutoff.forest_cutoff
#print axioms Erdos1052EndpointPrefix.next_candidate
#print axioms Erdos1052EndpointPrefix.sound
#print axioms Erdos1052EndpointPrefixLedger.remaining_charge
#print axioms Erdos1052EndpointPrefixLedger.exhausted_endpoint
#print axioms Erdos1052EndpointAbundanceFloor.raised_state
#print axioms Erdos1052EndpointRaisedPrefix.sound
#print axioms Erdos1052EndpointPrefixBadMasks.bad_sound
#print axioms Erdos1052EndpointContextCutoff.context_upper
#print axioms Erdos1052EndpointContextCutoff.cutoff_sound
#print axioms Erdos1052EndpointCompleteChecker.sound
#print axioms Erdos1052EndpointCompleteChecker.root_contradiction
#print axioms Erdos1052EndpointFermatFast.primePass_eq
#print axioms Erdos1052EndpointFermatFast.prime_admitted
#print axioms Erdos1052EndpointFermatFewBases.prime_admitted_using
#print axioms Erdos1052EndpointFermatFewBases.prime_admitted_two
#print axioms Erdos1052EndpointFermatFewBases.prime_admitted_two_three

/- ONE SMALL COMPLETE ENDPOINT BRANCH -/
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

/- V20: exact odd-seven normalization and registered-target adapter.
The finite root check remains an explicit premise, never an asserted fact. -/

/- BEGIN ElevenFourCachedSoundDiagnosticUnchecked.lean -/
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
      by_cases hw : N < advance X Y N
      · have hstep : winOk X Y factors N (advance X Y N) = true ∧
            cachedChunkSearch holes fuel X Y (advance X Y N) (opens X) (succProd X) X.prod = true := by
          simpa only [cachedChunkSearch, cachedUpOk_eq, cachedLowOk_eq, cachedAdvance_eq, cachedWinOk_eq,
            if_neg hhole, if_neg hu, if_neg hl, if_pos hw, Bool.and_eq_true] using h
        exact cached_chunk_sound C holes hh fuel X Y (advance X Y N) _ _ _ rfl rfl rfl
          hstep.2 (extend C hs hstep.1)
      · have hstep : (N ∉ X ∧
            cachedChunkSearch holes fuel (N :: X) Y N (opens (N :: X)) ((N + 1) * succProd X) (N * X.prod) = true) ∧
            cachedChunkSearch holes fuel X (N :: Y) N (opens X) (succProd X) X.prod = true := by
          simpa only [cachedChunkSearch, cachedUpOk_eq, cachedLowOk_eq, cachedAdvance_eq, cachedWinOk_eq,
            if_neg hhole, if_neg hu, if_neg hl, if_neg hw, Bool.and_eq_true, decide_eq_true_eq] using h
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
/- END ElevenFourCachedSoundDiagnosticUnchecked.lean -/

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

#print axioms Erdos1052ElevenFourComponentCertificate.cached_chunk_sound
#print axioms Erdos1052ElevenFourComponentCertificate.cached_sound
#print axioms Erdos1052ThreeSevenOddCancellation.fixed_cancel
#print axioms Erdos1052ThreeSevenOddCancellation.normalized_context
#print axioms Erdos1052ThreeSevenOddCancellation.excluded_branch
#print axioms Erdos1052ThreeSevenOddExactTarget.exact_target
