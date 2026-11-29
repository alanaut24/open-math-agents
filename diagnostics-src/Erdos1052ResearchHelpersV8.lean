import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib

/-! Eighth fork-only validation of reviewed research helpers, including virtual25 source windows. No problem solution is asserted.
Large search traces are omitted; two tiny33/755-state interval certificates and four audited terminal profiles are included.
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

/- BEGIN Wall6MicroChunkedUnchecked.lean -/
namespace Erdos1052Wall6Certificate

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

/-- A candidate `v` is harmless: above the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0)

/-- The window check: for `d` a product of distinct open members of `X` and `5 ^ j` allowed by the ledger, the
only number `2 ^ i * 5 ^ j * d - 1` in `[N, 2 * N)` is harmless. -/
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProdsLe N (opens X)).all (fun d => (List.range 3).all (fun j =>
      (5 ^ j * succProd X) % 5 ^ 3 == 0 || decide (N < 5 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1)))

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide (2 * 1625 * X.prod ≤ 2048 * succProd X)

/-- How many more simple primes `q` can have `5 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (5 ^ 1 * succProd X) % 5 ^ 3 == 0 then 0
  else if (5 ^ 2 * succProd X) % 5 ^ 3 == 0 then 1 else 2

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 128 + 1) * 2048 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 128 * 1625 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 2048 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 1625 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 5 ^ 3 ∣ ∏ p ∈ P, (p + 1)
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

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 5 ^ 3 ∣ 5 ^ a * s) : 5 ^ 3 ∣ 5 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 5 hab) s)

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
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 5 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 5 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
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
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 3 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 5 (by omega : 3 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 5 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (5 ^ j * d) := by rw [hiu, hjd]
  have hwN : 5 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (5 ^ j * d) ≤ 2 ^ i * (5 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hdN : d ≤ N := by
    have hdw : d ≤ 5 ^ j * d := by
      simpa only [one_mul] using Nat.mul_le_mul_right d (show 1 ≤ 5 ^ j from Nat.one_le_pow _ _ (by norm_num))
    exact hdw.trans hwN
  have hmemBound : d ∈ subProdsLe N (opens X) := mem_subProdsLe N _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1.one_le) d hmem hdN
  have h1 := hall d hmemBound j (List.mem_range.mpr hjL)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · have h2 : 5 ^ 3 ∣ 5 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
    have h3 : 5 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  · exact absurd (of_decide_eq_true h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ((h1 | h1) | h1) | ⟨f, -, ⟨hf1, hfp⟩, hmod⟩
    · omega
    · exact hpX h1
    · exact hY p h1 hp
    · rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

-- Section 5. The two contradictions.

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
  have key : 2 ^ (m + 1) * 1625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2048 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 1625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 1625 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2048 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2048 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2048 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (2048 / 1625) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2048 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 1625 * ∏ p ∈ P, (p : ℚ) := by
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
    (h : (2 ^ 128 + 1) * 2048 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 128 * 1625 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 128) * (2048 / 1625) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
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
  have e : (1 + 1 / (2 : ℚ) ^ 128) * (2048 / 1625) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 128 + 1) * 2048 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 128 * 1625 * Pi * ((k : ℚ) + 2) ^ E * k) := by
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
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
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
  have hledB : ¬ 5 ^ 3 ∣ 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2
    · exact pow_mul_dvd (by omega : 1 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega : 2 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega : 3 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1),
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
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤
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
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (2048 / 1625) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (2048 / 1625) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (2048 / 1625) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (2048 / 1625) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (2048 / 1625) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 128) * (2048 / 1625) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith


end Erdos1052Wall6Certificate
/- END Wall6MicroChunkedUnchecked.lean -/

/- BEGIN Wall6SourceWindowUnchecked.lean -/
/-! Virtual25 W6 source windows: exceptional prime5, strict successor ledger5^3.
Append after the generic W6 certificate and SourceWindow helper.
This is a role-audited specialization of FullSourceWindowUnchecked; ordinary
odd-prime thresholds are retained, and no Mersenne tail denominator occurs here. -/
namespace Erdos1052Wall6SourceWindow
open scoped BigOperators
open Erdos1052Wall6Certificate
  (Ctx St opens succProd subProds mem_subProds dvd_of_primes mem_opens prod_mul_dvd)

private theorem prime_five : Nat.Prime 5 := by norm_num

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
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ p + 1 → c ∈ X) :
    ∃ i j d, 0 < i ∧ j < 3 ∧ d ∈ subProds (opens X) ∧
      p + 1 = 2 ^ i * (5 ^ j * d) ∧ ¬ 5 ^ 3 ∣ 5 ^ j * succProd X ∧
      ¬ 2 ∣ d ∧ ¬ 5 ∣ d := by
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
    (n := u) hu0 5 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 5 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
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
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 3 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 5 (by omega : 3 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 0 < i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hled : ¬ 5 ^ 3 ∣ 5 ^ j * succProd X := by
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
  (subProds (opens X)).all (fun d => (List.range 3).all (fun j =>
    (List.range (Nat.log2 L + 1)).all (fun i =>
      decide (i = 0) || decide (d = 1) ||
        ((5 ^ j * succProd X) % 5 ^ 3 == 0) ||
        rejected X Y F N L (2 ^ i * (5 ^ j * d) - 1))))

def fiveWindowOk (X Y F : List ℕ) (N L : ℕ) : Bool :=
  (List.range 3).all (fun j => (List.range (Nat.log2 L + 1)).all (fun i =>
    decide (i = 0) || decide (j = 0) ||
      ((5 ^ j * succProd X) % 5 ^ 3 == 0) ||
      rejected X Y F N L (2 ^ i * 5 ^ j - 1)))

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
    (hp : p ∈ P) (hpX : p ∉ X) (hcO : c ∈ opens X) (hc5 : c ≠ 5)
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
  have hknown : ∀ r, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ p + 1 → r ∈ X := by
    intro r hr hr2 hr5 hrp
    by_cases hrc : r = c
    · simpa [hrc] using hcX
    · have hrN := Erdos1052SourceWindow.other_factor_below_of_ne hc hc2 hrc
        hr hr2 htwo hcd hrp hroom hpL'
      exact h.2.2.2 r (C.s1 r hr hr2 hr5 p hp hrp) hrN
  obtain ⟨i, j, d, hi, hj, hd, hval, hled, -, -⟩ := factorization C h hp hpX hknown
  have hcdiv : c ∣ d := by
    have hh : c ∣ 2 ^ i * (5 ^ j * d) := hval ▸ hcd
    rcases hc.dvd_mul.mp hh with h2 | h5d
    · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2))).elim
    · rcases hc.dvd_mul.mp h5d with h3 | hdd
      · exact (hc5 ((Nat.prime_dvd_prime_iff_eq hc prime_five).mp (hc.dvd_of_dvd_pow h3))).elim
      · exact hdd
  have hd1 : d ≠ 1 := by
    intro he
    rw [he] at hcdiv
    exact hc.ne_one (Nat.dvd_one.mp hcdiv)
  have hiRange := exponent_in_window hpL' hval
  simp only [openWindowOk, List.all_eq_true] at hcheck
  have hchk := hcheck d hd j (List.mem_range.mpr hj) i (List.mem_range.mpr hiRange)
  have hv : 2 ^ i * (5 ^ j * d) - 1 = p := by omega
  rw [hv] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ((h0 | h1) | hbudget) | hrejected
  · omega
  · exact hd1 h1
  · exact hled (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hbudget))
  · exact rejected_false (fun q hq => (C.hP q hq).1) h hp hpX hpL' hrejected

theorem five_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hp5 : 5 ∣ p + 1)
    (hpure : ∀ r, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 5)
    (hcheck : fiveWindowOk X Y F N L = true) : L ≤ p := by
  by_contra hpL
  have hpL' : p < L := by omega
  have hknown : ∀ r, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ p + 1 → r ∈ X :=
    fun r hr hr2 hr5 hrp => (hr5 (hpure r hr hr2 hrp)).elim
  obtain ⟨i, j, d, hi, hj, hdmem, hval, hled, hd2, hd5⟩ := factorization C h hp hpX hknown
  have hd1 : d = 1 := by
    by_contra hh
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hh
    have hrp : r ∣ p + 1 := hrd.trans ⟨2 ^ i * 5 ^ j, by rw [hval]; ring⟩
    have hr2 : r ≠ 2 := fun he => hd2 (he ▸ hrd)
    exact hd5 ((hpure r hr hr2 hrp) ▸ hrd)
  subst d
  simp only [mul_one] at hval
  have hj0 : j ≠ 0 := by
    intro he
    rw [he, pow_zero, mul_one] at hval
    have h5pow : 5 ∣ 2 ^ i := hval ▸ hp5
    exact (by decide : ¬ (5 : ℕ) ∣ 2) (prime_five.dvd_of_dvd_pow h5pow)
  have hiRange := exponent_in_window hpL' hval
  simp only [fiveWindowOk, List.all_eq_true] at hcheck
  have hchk := hcheck j (List.mem_range.mpr hj) i (List.mem_range.mpr hiRange)
  have hv : 2 ^ i * 5 ^ j - 1 = p := by omega
  rw [hv] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ((h0 | h1) | hbudget) | hrejected
  · omega
  · exact hj0 h1
  · exact hled (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hbudget))
  · exact rejected_false (fun q hq => (C.hP q hq).1) h hp hpX hpL' hrejected

def attachedWindowOk (X Y F : List ℕ) (N L c : ℕ) : Bool :=
  (subProds (opens X)).all (fun d => (List.range 3).all (fun j =>
    (List.range (Nat.log2 L + 1)).all (fun i =>
      decide (i = 0) || decide (d = 1) ||
        ((5 ^ j * succProd X) % 5 ^ 3 == 0) ||
        decide (¬ c ∣ 2 ^ i * (5 ^ j * d)) ||
        rejected X Y F N L (2 ^ i * (5 ^ j * d) - 1))))

theorem attached_source_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p c : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hcO : c ∈ opens X) (hc5 : c ≠ 5)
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
  have hknown : ∀ r, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ p + 1 → r ∈ X := by
    intro r hr hr2 hr5 hrp
    by_cases hrc : r = c
    · simpa [hrc] using hcX
    · have hrN := Erdos1052SourceWindow.other_factor_below_of_ne hc hc2 hrc
        hr hr2 htwo hcd hrp hroom hpL'
      exact h.2.2.2 r (C.s1 r hr hr2 hr5 p hp hrp) hrN
  obtain ⟨i, j, d, hi, hj, hd, hval, hled, -, -⟩ := factorization C h hp hpX hknown
  have hcdiv : c ∣ d := by
    have hh : c ∣ 2 ^ i * (5 ^ j * d) := hval ▸ hcd
    rcases hc.dvd_mul.mp hh with h2 | h5d
    · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2))).elim
    · rcases hc.dvd_mul.mp h5d with h3 | hdd
      · exact (hc5 ((Nat.prime_dvd_prime_iff_eq hc prime_five).mp (hc.dvd_of_dvd_pow h3))).elim
      · exact hdd
  have hd1 : d ≠ 1 := by
    intro he
    rw [he] at hcdiv
    exact hc.ne_one (Nat.dvd_one.mp hcdiv)
  have hiRange := exponent_in_window hpL' hval
  simp only [attachedWindowOk, List.all_eq_true] at hcheck
  have hchk := hcheck d hd j (List.mem_range.mpr hj) i (List.mem_range.mpr hiRange)
  have hv : 2 ^ i * (5 ^ j * d) - 1 = p := by omega
  have hcdval : c ∣ 2 ^ i * (5 ^ j * d) := hval ▸ hcd
  rw [hv] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with (((h0 | h1) | hbudget) | hnotdiv) | hrejected
  · omega
  · exact hd1 h1
  · exact hled (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hbudget))
  · exact hnotdiv hcdval
  · exact rejected_false (fun q hq => (C.hP q hq).1) h hp hpX hpL' hrejected

end Erdos1052Wall6SourceWindow
/- END Wall6SourceWindowUnchecked.lean -/

/- BEGIN Wall6CapacityWindowUnchecked.lean -/
/-! Finite candidate capacity for virtual25 source roots.
Append after Wall6SourceWindowUnchecked. The list hs may contain unproved
or composite candidates; completeness, not primality, is the obligation. -/
namespace Erdos1052Wall6SourceWindow
open scoped BigOperators
open Erdos1052Wall6Certificate (Ctx St opens succProd subProds)

def capacityWindowOk (X Y F hs : List ℕ) (N L : ℕ) : Bool :=
  (subProds (opens X)).all (fun d => (List.range 3).all (fun j =>
    (List.range (Nat.log2 L + 1)).all (fun i =>
      decide (i = 0) || decide (d = 1) ||
        ((5 ^ j * succProd X) % 5 ^ 3 == 0) ||
        decide ((2 ^ i * (5 ^ j * d) - 1) ∈ hs) ||
        rejected X Y F N L (2 ^ i * (5 ^ j * d) - 1))))

theorem capacity_cover {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F hs : List ℕ} {N L p c : ℕ} (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hcO : c ∈ opens X) (hc5 : c ≠ 5)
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
  have hknown : ∀ r, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ p + 1 → r ∈ X := by
    intro r hr hr2 hr5 hrp
    by_cases hrc : r = c
    · simpa [hrc] using hcX
    · have hrN := Erdos1052SourceWindow.other_factor_below_of_ne hc hc2 hrc
        hr hr2 htwo hcd hrp hroom hpL'
      exact h.2.2.2 r (C.s1 r hr hr2 hr5 p hp hrp) hrN
  obtain ⟨i, j, d, hi, hj, hd, hval, hled, -, -⟩ := factorization C h hp hpX hknown
  have hcdiv : c ∣ d := by
    have hh : c ∣ 2 ^ i * (5 ^ j * d) := hval ▸ hcd
    rcases hc.dvd_mul.mp hh with h2 | h5d
    · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2))).elim
    · rcases hc.dvd_mul.mp h5d with h3 | hdd
      · exact (hc5 ((Nat.prime_dvd_prime_iff_eq hc (show Nat.Prime 5 by norm_num)).mp (hc.dvd_of_dvd_pow h3))).elim
      · exact hdd
  have hd1 : d ≠ 1 := by
    intro he
    rw [he] at hcdiv
    exact hc.ne_one (Nat.dvd_one.mp hcdiv)
  have hiRange := exponent_in_window hpL' hval
  simp only [capacityWindowOk, List.all_eq_true] at hcheck
  have hchk := hcheck d hd j (List.mem_range.mpr hj) i (List.mem_range.mpr hiRange)
  have hv : 2 ^ i * (5 ^ j * d) - 1 = p := by omega
  rw [hv] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with (((h0 | h1) | hbudget) | hmember) | hrejected
  · omega
  · exact hd1 h1
  · exact hled (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hbudget))
  · exact hpHs hmember
  · exact rejected_false (fun q hq => (C.hP q hq).1) h hp hpX hpL' hrejected

end Erdos1052Wall6SourceWindow
/- END Wall6CapacityWindowUnchecked.lean -/

/- BEGIN Wall6FiniteSourceTailUnchecked.lean -/
/-! Virtual25 forest tail. Append after Wall6Certificate and the finite
supported-Mersenne helper. Source capacity is a proved parameter, allowing
either individual floors or distinct-candidate capacity without duplicating
the forest decomposition. Uncompiled. -/
namespace Erdos1052Wall6FiniteSourceTail
open scoped BigOperators
open Erdos1052Wall6Certificate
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

/-- A virtual25 forest tail with an arbitrary proved bound for source roots. -/
theorem finite_tail {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N J : ℕ} {A : ℚ} (h : St P X Y N)
    (hN : 5 ≤ N) (hJ2 : 2 ≤ J) (hA0 : 0 ≤ A)
    (hsourceProduct : ∀ (R : Finset ℕ) (g : ℕ → ℕ),
      (∀ q ∈ R, q ∈ P ∧ q ∉ X) →
      (∀ q ∈ R, g q ∈ opens X) →
      (∀ q ∈ R, g q ≠ 5 ∧ g q ∣ q + 1) → Set.InjOn g R →
      ∏ q ∈ R, β q ≤ A)
    (hfive : ∀ q ∈ P, q ∉ X → 5 ∣ q + 1 →
      (∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5) → J ≤ q) :
    ∏ q ∈ P.filter (fun q => q ∉ X), (1 + 1 / (q : ℚ)) ≤
      A * (β J) ^ ledgerLeft X * mersenneTail X Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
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
  have hβB : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
      ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((J : ℚ) + 1) / ((J : ℚ) - 1) := by
    intro q hq
    obtain ⟨hq1, hq3⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqR, hgq⟩ := Finset.mem_filter.mp hq1
    refine B_anti hJ2 (hfive q (hRP q hqR) (hQX q (hRQ q hqR)) hq3 ?_)
    intro c hc hc2 hcd
    have hz := (hg q).2.1 (not_not.mp hgq) c hc hc2 hcd
    simpa only [Finset.mem_singleton] using hz
  have hinjA : Set.InjOn g (R.filter (fun q => g q ≠ 1)) := by
    intro q hq q' hq' he
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
    exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 5 ^ 3 ∣ 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2
    · exact pow_mul_dvd (by omega : 1 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega : 2 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega : 3 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1),
      β q ≤ mersenneTail X Y N := by
    let T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1)
    have hTR : ∀ q ∈ T, q ∈ R := fun q hq =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    refine Erdos1052SupportedMersenneProduct.supported_product_bound β T X Y N hN
      (fun q hq => (C.hP q (hRP q (hTR q hq))).1) hpow
      (fun q hq => hQN q (hRQ q (hTR q hq)))
      (fun q hq => hQX q (hRQ q (hTR q hq)))
      (fun q hq hqY => hY q hqY (hRP q (hTR q hq))) ?_
    intro q hq
    exact ⟨hβ0 q (hTR q hq), le_rfl⟩
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), β q ≤ A := by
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
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((J : ℚ) + 1) / ((J : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβB q hq)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hBfinal := hprodB.trans (pow_le_pow_right₀ hBJ1 hcardB)
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      A * (β J) ^ ledgerLeft X * mersenneTail X Y N := by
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
    (hsource : ∀ q ∈ P, q ∉ X → ∀ c ∈ opens X, c ≠ 5 → c ∣ q + 1 → f c ≤ q)
    (hfive : ∀ q ∈ P, q ∉ X → 5 ∣ q + 1 →
      (∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5) → J ≤ q) :
    ∏ q ∈ P.filter (fun q => q ∉ X), (1 + 1 / (q : ℚ)) ≤
      (∏ c ∈ (opens X).toFinset, β (f c)) *
      (β J) ^ ledgerLeft X * mersenneTail X Y N := by
  classical
  refine finite_tail C h hN hJ2 ?_ ?_ hfive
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
      (∃ c ∈ opens X, c ≠ 5 ∧ c ∣ q + 1) → q ∈ hs)
    (hfive : ∀ q ∈ P, q ∉ X → 5 ∣ q + 1 →
      (∀ c, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5) → J ≤ q) :
    ∏ q ∈ P.filter (fun q => q ∉ X), (1 + 1 / (q : ℚ)) ≤
      (((hs.take (opens X).length).map β).prod *
        (β L) ^ ((opens X).length - hs.length)) *
      (β J) ^ ledgerLeft X * mersenneTail X Y N := by
  classical
  refine finite_tail C h hN hJ2 ?_ ?_ hfive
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
      (good := fun q => q ∈ P ∧ q ∉ X ∧ ∃ c ∈ opens X, c ≠ 5 ∧ c ∣ q + 1)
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

end Erdos1052Wall6FiniteSourceTail
/- END Wall6FiniteSourceTailUnchecked.lean -/

/- BEGIN Wall6CheckedTailUnchecked.lean -/
/-! Compose virtual25 checked source windows with the common forest tail and
its exact normalized balance. Append after Wall6FiniteSourceTailUnchecked,
Wall6SourceWindowUnchecked, and Wall6CapacityWindowUnchecked. Uncompiled. -/
namespace Erdos1052Wall6CheckedTail
open scoped BigOperators
open Erdos1052Wall6Certificate (Ctx St opens succProd ledgerLeft weight_list balance_q)
open Erdos1052Wall6FiniteSourceTail (β mersenneTail individual_tail capacity_tail)
open Erdos1052Wall6SourceWindow
  (attachedWindowOk attached_source_bound fiveWindowOk five_bound capacityWindowOk capacity_cover)

theorem ratio_contradiction {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N : ℕ} {T : ℚ} (h : St P X Y N)
    (hTail : ∏ q ∈ P.filter (fun q => q ∉ X), (1 + 1 / (q : ℚ)) ≤ T)
    (hgap : (1 + 1 / (2 : ℚ) ^ 128) * (2048 / 1625) *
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
  have hcoef : (1 + 1 / (2 : ℚ) ^ m) * (2048 / 1625) *
      ((succProd X : ℚ) / (X.prod : ℚ)) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (2048 / 1625) *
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
    (hfive : fiveWindowOk X Y F N J = true)
    (hgap : (1 + 1 / (2 : ℚ) ^ 128) * (2048 / 1625) *
      ((succProd X : ℚ) / (X.prod : ℚ)) *
      ((∏ c ∈ (opens X).toFinset, β (f c)) *
        (β J) ^ ledgerLeft X * mersenneTail X Y N) < 2) : False := by
  refine ratio_contradiction C h ?_ hgap
  refine individual_tail C f h hN hJ hF ?_ ?_
  · intro q hq hqX c hc hc5 hcd
    exact attached_source_bound C h hq hqX hc hc5 hcd (hroom c hc) (hcheck c hc)
  · intro q hq hqX hq5 hpure
    exact five_bound C h hq hqX hq5 hpure hfive

/-- A fully checked distinct-source-capacity terminal state. -/
theorem capacity_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F hs : List ℕ} {N J L : ℕ} (h : St P X Y N)
    (hN : 5 ≤ N) (hJ : 2 ≤ J) (hL : 2 ≤ L)
    (hpw : hs.Pairwise (· < ·)) (hpos : ∀ q ∈ hs, 2 ≤ q ∧ q < L)
    (hroom : ∀ c ∈ opens X, L < 2 * c * N)
    (hcheck : capacityWindowOk X Y F hs N L = true)
    (hfive : fiveWindowOk X Y F N J = true)
    (hgap : (1 + 1 / (2 : ℚ) ^ 128) * (2048 / 1625) *
      ((succProd X : ℚ) / (X.prod : ℚ)) *
      ((((hs.take (opens X).length).map β).prod *
        (β L) ^ ((opens X).length - hs.length)) *
        (β J) ^ ledgerLeft X * mersenneTail X Y N) < 2) : False := by
  refine ratio_contradiction C h ?_ hgap
  refine capacity_tail C h hN hJ hL hpw hpos ?_ ?_
  · intro q hq hqX _ hqL hsource
    obtain ⟨c, hc, hc5, hcd⟩ := hsource
    exact capacity_cover C h hq hqX hc hc5 hcd (hroom c hc) hqL hcheck
  · intro q hq hqX hq5 hpure
    exact five_bound C h hq hqX hq5 hpure hfive

end Erdos1052Wall6CheckedTail
/- END Wall6CheckedTailUnchecked.lean -/

/- BEGIN Wall6SharedSourceWindowUnchecked.lean -/
/-! A shared executable source-window check. Each candidate is enumerated once,
then compared with all attached-source floors. The subproduct cutoff is sound
because every actual candidate below L has its odd squarefree part at most L.
Append after Wall6SourceWindowUnchecked. Not yet kernel compiled. -/
namespace Erdos1052Wall6SourceWindow
open scoped BigOperators
open Erdos1052Wall6Certificate
  (Ctx St opens succProd subProdsLe mem_subProdsLe)

def sharedSourceWindowOk (X Y F : List ℕ) (N L : ℕ) (f : ℕ → ℕ) : Bool :=
  let O := opens X
  let S := succProd X
  (subProdsLe L O).all (fun d => decide (d = 1) ||
    (List.range 3).all (fun j => ((5 ^ j * S) % 5 ^ 3 == 0) ||
      (List.range (Nat.log2 L + 1)).all (fun i => decide (i = 0) ||
        (O.all (fun c => decide (¬ c ∣ 2 ^ i * (5 ^ j * d) ∨
          f c ≤ 2 ^ i * (5 ^ j * d) - 1))) ||
        rejected X Y F N L (2 ^ i * (5 ^ j * d) - 1))))

theorem shared_source_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F : List ℕ} {N L p c : ℕ} (f : ℕ → ℕ) (h : St P X Y N)
    (hp : p ∈ P) (hpX : p ∉ X) (hcO : c ∈ opens X) (hc5 : c ≠ 5)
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
  have hknown : ∀ r, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ p + 1 → r ∈ X := by
    intro r hr hr2 hr5 hrp
    by_cases hrc : r = c
    · simpa [hrc] using hcX
    · have hrN := Erdos1052SourceWindow.other_factor_below_of_ne hc hc2 hrc
        hr hr2 htwo hcd hrp hroom hpF'
      exact h.2.2.2 r (C.s1 r hr hr2 hr5 p hp hrp) hrN
  obtain ⟨i, j, d, hi, hj, hd, hval, hled, -, -⟩ := factorization C h hp hpX hknown
  have hcdiv : c ∣ d := by
    have hh : c ∣ 2 ^ i * (5 ^ j * d) := hval ▸ hcd
    rcases hc.dvd_mul.mp hh with h2 | h5d
    · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp
        (hc.dvd_of_dvd_pow h2))).elim
    · rcases hc.dvd_mul.mp h5d with h5 | hdd
      · exact (hc5 ((Nat.prime_dvd_prime_iff_eq hc (show Nat.Prime 5 by norm_num)).mp
          (hc.dvd_of_dvd_pow h5))).elim
      · exact hdd
  have hd1 : d ≠ 1 := by
    intro he
    rw [he] at hcdiv
    exact hc.ne_one (Nat.dvd_one.mp hcdiv)
  have hdL : d ≤ L := by
    have hmul : d ≤ (2 ^ i * 5 ^ j) * d := by
      simpa only [one_mul] using
        Nat.mul_le_mul_right d (show 1 ≤ 2 ^ i * 5 ^ j by
          have hpos : 0 < 2 ^ i * 5 ^ j := by positivity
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
  have hv : 2 ^ i * (5 ^ j * d) - 1 = p := by omega
  rcases hic with (h0 | hall) | hrejected
  · omega
  · rcases hall c hcO with hnot | hle
    · exact hnot (hval ▸ hcd)
    · omega
  · rw [hv] at hrejected
    exact rejected_false (fun q hq => (C.hP q hq).1) h hp hpX hpL hrejected

end Erdos1052Wall6SourceWindow
/- END Wall6SharedSourceWindowUnchecked.lean -/

/- BEGIN Wall6Guided64CheckerUnchecked.lean -/
/-! Proof-guided virtual25 checker. Numeric guidance is untrusted: every chosen
source floor, candidate list, proper divisor, and final rational gap is checked.
Wide checks execute only at terminal t/c nodes. No certificate data is included. -/
namespace Erdos1052Wall6Guided64
open scoped BigOperators
open Erdos1052Wall6Certificate
  (Ctx St opens succProd ledgerLeft upOk lowOk winOk up_kill low_kill extend incl excl)
open Erdos1052Wall6FiniteSourceTail (β mersenneTail individual_tail)
open Erdos1052Wall6SourceWindow
  (sharedSourceWindowOk shared_source_bound fiveWindowOk five_bound capacityWindowOk)

def chargedFloor (N code : ℕ) : ℕ :=
  if code = 0 then 64 * N else N + code - 1

def sourceFloor (X : List ℕ) (N : ℕ) (codes : List ℕ) (c : ℕ) : ℕ :=
  let code := codes.getD ((opens X).idxOf c) 0
  if code = 0 then min (64 * N) (2 * c * N - 1) else N + code - 1

def sourceLimit (X : List ℕ) (N : ℕ) (codes : List ℕ) : ℕ :=
  ((opens X).map (sourceFloor X N codes)).foldl max 2

def individualOk (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (jcode : ℕ) : Bool :=
  let f := sourceFloor X N codes
  let L := sourceLimit X N codes
  let J := chargedFloor N jcode
  decide (5 ≤ N) && decide (2 ≤ J) &&
    (opens X).all (fun c => decide (2 ≤ f c) && decide (f c < 2 * c * N) && decide (f c ≤ L)) &&
    sharedSourceWindowOk X Y F N L f && fiveWindowOk X Y F N J &&
    decide ((1 + 1 / (2 : ℚ) ^ 128) * (2048 / 1625) *
      ((succProd X : ℚ) / (X.prod : ℚ)) *
      ((∏ c ∈ (opens X).toFinset, β (f c)) *
        (β J) ^ ledgerLeft X * mersenneTail X Y N) < 2)

theorem individualOk_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F codes : List ℕ} {N jcode : ℕ} (h : St P X Y N)
    (hcheck : individualOk X Y F N codes jcode = true) : False := by
  let f := sourceFloor X N codes
  let L := sourceLimit X N codes
  let J := chargedFloor N jcode
  simp only [individualOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨hN, hJ⟩, hrooms⟩, hshared⟩, hfive⟩, hgap⟩ := hcheck
  refine Erdos1052Wall6CheckedTail.ratio_contradiction C h ?_ hgap
  refine individual_tail C f h hN hJ (fun c hc => (hrooms c hc).1.1) ?_ ?_
  · intro q hq hqX c hc hc5 hcd
    exact shared_source_bound C f h hq hqX hc hc5 hcd
      (hrooms c hc).1.2 (hrooms c hc).2 hshared
  · intro q hq hqX hq5 hpure
    exact five_bound C h hq hqX hq5 hpure hfive

def capacityOk (X Y F : List ℕ) (N : ℕ) (offsets : List ℕ) (ldelta jcode : ℕ) : Bool :=
  let hs := offsets.map (N + ·)
  let L := N + ldelta
  let J := chargedFloor N jcode
  decide (5 ≤ N) && decide (2 ≤ J) && decide (2 ≤ L) &&
    decide (hs.Pairwise (· < ·)) && hs.all (fun q => decide (2 ≤ q ∧ q < L)) &&
    (opens X).all (fun c => decide (L < 2 * c * N)) &&
    capacityWindowOk X Y F hs N L && fiveWindowOk X Y F N J &&
    decide ((1 + 1 / (2 : ℚ) ^ 128) * (2048 / 1625) *
      ((succProd X : ℚ) / (X.prod : ℚ)) *
      ((((hs.take (opens X).length).map β).prod *
        (β L) ^ ((opens X).length - hs.length)) *
        (β J) ^ ledgerLeft X * mersenneTail X Y N) < 2)

theorem capacityOk_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F offsets : List ℕ} {N ldelta jcode : ℕ} (h : St P X Y N)
    (hcheck : capacityOk X Y F N offsets ldelta jcode = true) : False := by
  simp only [capacityOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hN, hJ⟩, hL⟩, hpw⟩, hpos⟩, hroom⟩, hcap⟩, hfive⟩, hgap⟩ := hcheck
  exact Erdos1052Wall6CheckedTail.capacity_kill C h hN hJ hL hpw hpos hroom hcap hfive hgap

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

end Erdos1052Wall6Guided64
/- END Wall6Guided64CheckerUnchecked.lean -/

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

/- BEGIN ElevenSmallComponentsCombinedUnchecked.lean -/
/-! Tiny interval forest cores. Adapted from the accepted @adammcarter forest
bounds and @aroth01/@gregplumbly finite ledger checker. Every lower/upper
interval inequality is an explicit hypothesis. No local Lean compilation. -/
namespace Erdos1052ElevenSmallComponents.One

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

/-- A candidate `v` is harmless: above the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0)

/-- The window check: for `d` a product of distinct open members of `X` and `3 ^ j` allowed by the ledger, the
only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)` is harmless. -/
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProdsLe N (opens X)).all (fun d => (List.range 2).all (fun j =>
      (3 ^ j * succProd X) % 3 ^ 2 == 0 || decide (N < 3 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide ((2 ^ 100 + 1) * 3 * X.prod < 2 ^ 100 * 2 * succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (3 ^ 1 * succProd X) % 3 ^ 2 == 0 then 0 else 1

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 100 + 2) * 2 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 ^ 100 * 3 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hi : 2 ^ 100 * 2 * ∏ p ∈ P, (p + 1) ≤ (2 ^ 100 + 1) * 3 * ∏ p ∈ P, p
  lo : (2 : ℚ) ^ 100 * 3 ≤ ((2 : ℚ) ^ 100 + 2) * 2 * ∏ p ∈ P, (1 + 1 / (p : ℚ))
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 3 ^ 2 ∣ ∏ p ∈ P, (p + 1)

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

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 2 ∣ 3 ^ a * s) : 3 ^ 2 ∣ 3 ^ b * s :=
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
  have hjL : j < 2 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 2 ≤ j)).trans hjdvd).trans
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
  · have h2 : 3 ^ 2 ∣ 3 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  · exact absurd (of_decide_eq_true h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ((h1 | h1) | h1) | ⟨f, -, ⟨hf1, hfp⟩, hmod⟩
    · omega
    · exact hpX h1
    · exact hY p h1 hp
    · rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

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
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_pos fun p _ => Nat.succ_pos p
  have hupper := C.hi
  rw [← h1, ← h2] at hupper
  have hstrict := Nat.mul_lt_mul_of_pos_left hchk hpos
  have hle := Nat.mul_le_mul_left ((2 ^ 100 + 1) * 3 * X.prod) hQ
  nlinarith only [hupper, hstrict, hle]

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
    (h : (2 ^ 100 + 2) * 2 * S * (N + 1) ^ (E + 1) <
      2 ^ 100 * 3 * Pi * (N - 1) ^ E * (N - 3)) :
    ((2 : ℚ) ^ 100 + 2) * 2 * ((S : ℚ) / Pi) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < (2 : ℚ) ^ 100 * 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : ((2 : ℚ) ^ 100 + 2) * 2 * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 100 + 2) * 2 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp [hk.ne', hPiq.ne', hk2.ne'] <;> ring
  rw [e, div_lt_iff₀ (by positivity)]
  nlinarith only [hq]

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
  have hledB : ¬ 3 ^ 2 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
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
    split_ifs at hlt with h1
    · exact pow_mul_dvd (by omega : 1 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega : 2 ≤ _) (Dvd.intro _ rfl)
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
  have hbal := C.lo
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hchain := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hQle hSq)
    (show (0 : ℚ) ≤ ((2 : ℚ) ^ 100 + 2) * 2 by positivity)
  nlinarith only [hbal, hchain, hfin]

end Erdos1052ElevenSmallComponents.One


namespace Erdos1052ElevenSmallComponents.One

inductive Cert where
  | u
  | l
  | w : ℕ → Cert → Cert
  | b : Cert → Cert → Cert
open Cert
def check (F : List ℕ) : Cert → List ℕ → List ℕ → ℕ → Bool
  | u, X, _, _ => upOk X
  | l, X, _, N => lowOk X N
  | w NN child, X, Y, N => winOk X Y F N NN && check F child X Y NN
  | b left right, X, Y, N => decide (N ∉ X) &&
      check F left (N :: X) Y N && check F right X (N :: Y) N
theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (F : List ℕ) :
    ∀ (cert : Cert) (X Y : List ℕ) (N : ℕ), check F cert X Y N = true → St P X Y N → False
  | u, _, _, _, h, hs => up_kill C hs (by simpa only [check] using h)
  | l, _, _, _, h, hs => low_kill C hs (by simpa only [check] using h)
  | w NN child, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true] at h
    exact sound C F child X Y NN h.2 (extend C hs h.1)
  | b left right, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hy : N ∈ P
    · exact sound C F left (N :: X) Y N h.1.2 (incl hs hy h.1.1)
    · exact sound C F right X (N :: Y) N h.2 (excl hs hy)

def factors : List ℕ := [3,11]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def certificate : Cert := (w 5 (b (w 9 (w 17 (w 19 (b (w 31 (b (w 37 (b (w 61 (b (w 73 (b (w 127 l) (w 127 l))) (w 73 l))) (w 61 l))) (w 37 l))) (w 31 l))))) (w 9 (w 11 (b (w 21 l) (w 21 l))))))


set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem certificate_checked : check factors certificate [] [3,7,17,67,83,331,661] 3 = true := by
  decide +kernel
theorem excluded {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hY : ∀ y ∈ ([3,7,17,67,83,331,661] : List ℕ), y ∉ P) : False := by
  apply sound C factors certificate [] [3,7,17,67,83,331,661] 3 certificate_checked
  refine ⟨by simp, by simp, hY, ?_⟩
  intro p hp hp3
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end Erdos1052ElevenSmallComponents.One

/-! Tiny interval forest cores. Adapted from the accepted @adammcarter forest
bounds and @aroth01/@gregplumbly finite ledger checker. Every lower/upper
interval inequality is an explicit hypothesis. No local Lean compilation. -/
namespace Erdos1052ElevenSmallComponents.Two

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

/-- A candidate `v` is harmless: above the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0)

/-- The window check: for `d` a product of distinct open members of `X` and `3 ^ j` allowed by the ledger, the
only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)` is harmless. -/
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProdsLe N (opens X)).all (fun d => (List.range 3).all (fun j =>
      (3 ^ j * succProd X) % 3 ^ 3 == 0 || decide (N < 3 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1)))

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide ((2 ^ 100 + 1) * 9 * X.prod < 2 ^ 100 * 8 * succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (3 ^ 1 * succProd X) % 3 ^ 3 == 0 then 0
  else if (3 ^ 2 * succProd X) % 3 ^ 3 == 0 then 1 else 2

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 100 + 2) * 8 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 ^ 100 * 9 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hi : 2 ^ 100 * 8 * ∏ p ∈ P, (p + 1) ≤ (2 ^ 100 + 1) * 9 * ∏ p ∈ P, p
  lo : (2 : ℚ) ^ 100 * 9 ≤ ((2 : ℚ) ^ 100 + 2) * 8 * ∏ p ∈ P, (1 + 1 / (p : ℚ))
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 3 ^ 3 ∣ ∏ p ∈ P, (p + 1)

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

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 3 ∣ 3 ^ a * s) : 3 ^ 3 ∣ 3 ^ b * s :=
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
  have hjL : j < 3 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 3 ≤ j)).trans hjdvd).trans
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
  · have h2 : 3 ^ 3 ∣ 3 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  · exact absurd (of_decide_eq_true h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ((h1 | h1) | h1) | ⟨f, -, ⟨hf1, hfp⟩, hmod⟩
    · omega
    · exact hpX h1
    · exact hY p h1 hp
    · rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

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
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_pos fun p _ => Nat.succ_pos p
  have hupper := C.hi
  rw [← h1, ← h2] at hupper
  have hstrict := Nat.mul_lt_mul_of_pos_left hchk hpos
  have hle := Nat.mul_le_mul_left ((2 ^ 100 + 1) * 9 * X.prod) hQ
  nlinarith only [hupper, hstrict, hle]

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
    (h : (2 ^ 100 + 2) * 8 * S * (N + 1) ^ (E + 1) <
      2 ^ 100 * 9 * Pi * (N - 1) ^ E * (N - 3)) :
    ((2 : ℚ) ^ 100 + 2) * 8 * ((S : ℚ) / Pi) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < (2 : ℚ) ^ 100 * 9 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : ((2 : ℚ) ^ 100 + 2) * 8 * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 100 + 2) * 8 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp [hk.ne', hPiq.ne', hk2.ne'] <;> ring
  rw [e, div_lt_iff₀ (by positivity)]
  nlinarith only [hq]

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
  have hledB : ¬ 3 ^ 3 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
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
    split_ifs at hlt with h1 h2
    · exact pow_mul_dvd (by omega : 1 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega : 2 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega : 3 ≤ _) (Dvd.intro _ rfl)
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
  have hbal := C.lo
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hchain := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hQle hSq)
    (show (0 : ℚ) ≤ ((2 : ℚ) ^ 100 + 2) * 8 by positivity)
  nlinarith only [hbal, hchain, hfin]

end Erdos1052ElevenSmallComponents.Two


namespace Erdos1052ElevenSmallComponents.Two

inductive Cert where
  | u
  | l
  | w : ℕ → Cert → Cert
  | b : Cert → Cert → Cert
open Cert
def check (F : List ℕ) : Cert → List ℕ → List ℕ → ℕ → Bool
  | u, X, _, _ => upOk X
  | l, X, _, N => lowOk X N
  | w NN child, X, Y, N => winOk X Y F N NN && check F child X Y NN
  | b left right, X, Y, N => decide (N ∉ X) &&
      check F left (N :: X) Y N && check F right X (N :: Y) N
theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (F : List ℕ) :
    ∀ (cert : Cert) (X Y : List ℕ) (N : ℕ), check F cert X Y N = true → St P X Y N → False
  | u, _, _, _, h, hs => up_kill C hs (by simpa only [check] using h)
  | l, _, _, _, h, hs => low_kill C hs (by simpa only [check] using h)
  | w NN child, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true] at h
    exact sound C F child X Y NN h.2 (extend C hs h.1)
  | b left right, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hy : N ∈ P
    · exact sound C F left (N :: X) Y N h.1.2 (incl hs hy h.1.1)
    · exact sound C F right X (N :: Y) N h.2 (excl hs hy)

def factors : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,47,53,83,97,107,167,173,181,419,1361]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def certificate : Cert := (w 5 (b u (w 9 (w 11 (b (w 21 (w 23 (b u (w 31 (b u (w 43 (b (w 47 (b u (w 93 (w 127 (b u (w 191 (b (w 381 (w 761 (w 1521 (w 3041 (w 5503 l))))) (w 257 (b (w 513 (w 1025 (w 2049 l))) (w 383 (b (w 765 (w 1529 (w 1531 (b (w 3061 l) (w 3061 l))))) (w 765 (w 1031 l))))))))))))) (w 47 (b (w 93 (w 127 (b (w 253 (w 505 (w 751 (b (w 1501 (w 3001 (w 6001 (w 6007 (b (w 8191 (b (w 16381 (b (w 32761 (w 65521 l)) (w 32761 (w 65521 l)))) (w 16381 (w 32761 l)))) (w 8191 (b (w 16381 (b (w 32761 (w 65521 l)) (w 32761 l))) (w 16381 (w 32761 l))))))))) (w 1033 (b (w 2065 (w 4129 (w 8191 (b (w 8263 (b (w 16381 l) (w 16381 l))) (w 8263 (b (w 16525 l) (w 16525 l))))))) (w 2065 (w 4129 (w 8191 l))))))))) (w 253 (w 505 (w 751 (b (w 1501 l) (w 1033 l)))))))) (w 93 (w 127 (b (w 131 (b (w 261 (w 521 (w 523 l))) (w 191 (b (w 381 (w 761 l)) (w 263 (b (w 525 l) (w 383 (b (w 765 l) (w 761 l))))))))) (w 131 (b (w 261 l) (w 191 (b (w 381 l) (w 263 l))))))))))))))))) (w 21 (w 23 (b (w 31 (b (w 47 (b (w 61 (b (w 121 (w 127 (b u (w 253 (w 367 (b (w 487 (b (w 733 (b (w 751 (b u (w 1501 (w 3001 (w 6001 (w 8191 (b u (w 15583 (b u (w 31165 (w 62329 (w 124657 (w 131071 (b (w 137803 (b (w 275605 (w 524287 (b (w 1048573 (b (w 2097145 l) (w 2097145 l))) (w 1048573 l)))) (w 275605 (w 524287 (b (w 713941 (b (w 770047 (b (w 1048573 l) (w 1048573 l))) (w 770047 (b (w 1048573 l) (w 1048573 l))))) (w 713941 l)))))) (w 137803 (b (w 275605 (w 524287 l)) (w 275605 (w 524287 l)))))))))))))))))) (w 751 (b (w 1501 (w 3001 (w 6001 (w 6007 (b u (w 8191 (b u (w 11743 (b u (w 15583 (b u (w 31165 (w 62329 (w 124657 (w 131071 (b (w 262141 l) (w 262141 l))))))))))))))))) (w 1501 (w 3001 (w 6001 (w 8191 l)))))))) (w 733 (b (w 751 (b (w 1501 (w 1951 (b (w 3901 (w 6007 (b (w 8191 (b u (w 15607 (b (w 31213 (w 62425 (w 124849 (w 131071 (b u (w 262141 (w 499423 (b (w 524287 (b u (w 1048573 (w 2097145 (w 4194289 (w 8388577 (w 8806261 (b (w 17612521 l) (w 17612521 l))))))))) (w 524287 (b (w 1048573 (b u (w 2097145 (w 4194289 (w 8388577 (w 8806261 (b (w 16777183 l) (w 16777183 l)))))))) (w 1048573 (w 2097145 (w 4194289 l))))))))))))) (w 31213 (w 62425 (w 124849 (w 131071 (b (w 249727 l) (w 249727 l)))))))))) (w 8191 (b (w 15607 (b (w 16381 (b u (w 32761 (w 65521 (w 131041 (w 131071 (b (w 262111 (b (w 499423 l) (w 499423 l))) (w 262111 l)))))))) (w 16381 (b (w 32761 (w 65521 (w 131041 (w 131071 (b (w 249727 (b (w 499453 l) (w 499453 l))) (w 249727 l)))))) (w 32761 (w 65521 (w 131041 l))))))) (w 15607 (b (w 31213 (w 62425 l)) (w 31213 (w 62425 l))))))))) (w 3901 (w 6007 (b (w 8191 (b (w 16381 (b (w 31231 l) (w 31231 l))) (w 16381 (w 31231 l)))) (w 8191 (b (w 16381 (b (w 31231 l) (w 31231 l))) (w 16381 l))))))))) (w 1501 (w 1951 (b (w 3901 (w 7801 l)) (w 3901 (w 7801 l))))))) (w 751 (b (w 1501 (w 1951 (b (w 3901 (w 6007 (b (w 8191 l) (w 8191 l)))) (w 3901 (w 6007 l))))) (w 1501 (w 1951 (b (w 3901 l) (w 3901 l)))))))))) (w 487 (b (w 751 (b (w 1471 (b (w 2941 (w 5881 l)) (w 2941 (w 5881 l)))) (w 1471 (b (w 2941 l) (w 2161 (b (w 4321 l) (w 4321 l))))))) (w 751 (b (w 1471 (b (w 1951 (b (w 3901 l) (w 3901 l))) (w 1951 (b (w 3901 l) (w 3901 l))))) (w 1471 (b (w 1951 l) (w 1951 l))))))))))))) (w 121 (w 127 (b (w 253 (w 367 (b (w 733 (b (w 751 (b (w 991 (b (w 1981 l) (w 1981 l))) (w 991 (b (w 1981 l) (w 1981 l))))) (w 751 (b (w 991 (b (w 1981 l) (w 1981 l))) (w 991 (b (w 1981 l) (w 1981 l))))))) (w 733 (w 751 (b (w 991 l) (w 991 l))))))) (w 253 (w 367 (b (w 733 l) (w 733 l))))))))) (w 61 (b (w 121 (w 127 (b (w 137 (b (w 273 (w 487 (b (w 547 (b (w 1093 (b (w 2185 l) (w 2185 l))) (w 1093 l))) (w 547 (b (w 1093 l) (w 1093 l)))))) (w 191 (b (w 367 (b (w 487 (b (w 733 (b (w 1465 (w 2929 l)) (w 1465 l))) (w 733 (b (w 1465 l) (w 1465 l))))) (w 487 (b (w 973 (w 1471 l)) (w 973 l))))) (w 367 (b (w 383 (b (w 487 (b (w 733 (b (w 1465 l) (w 1465 l))) (w 733 (b (w 1465 l) (w 1465 l))))) (w 487 (b (w 733 (b (w 761 (b (w 1521 l) (w 1521 l))) (w 761 (b l (w 1521 l))))) (w 733 l))))) (w 383 (b (w 487 (b (w 973 l) (w 973 l))) (w 487 (b (w 761 l) (w 761 l))))))))))) (w 137 (b (w 273 (w 487 l)) (w 191 (b (w 367 (b (w 487 (b (w 733 l) (w 733 l))) (w 487 l))) (w 367 (b (w 383 (b (w 487 l) (w 487 l))) (w 383 l)))))))))) (w 121 (w 127 (b (w 137 (b (w 273 (w 545 l)) (w 191 (b (w 367 (b (w 733 l) (w 733 l))) (w 367 l))))) (w 137 (b (w 273 l) (w 191 (b (w 367 l) (w 367 l)))))))))))) (w 47 (b (w 93 (w 127 (b (w 253 l) (w 253 l)))) (w 93 (w 127 l)))))) (w 31 (b (w 47 (b (w 61 (b (w 121 (w 127 (b (w 191 (b (w 381 l) (w 281 (b l (w 383 l))))) (w 191 (b (w 381 l) (w 281 l)))))) (w 121 (w 127 (b (w 191 (b (w 381 l) (w 281 l))) (w 191 l)))))) (w 61 (b (w 71 (b (w 127 (b (w 253 l) (w 253 l))) (w 127 (b (w 191 (b (w 381 l) (w 381 l))) (w 191 l))))) (w 71 (b (w 127 l) (w 127 l))))))) (w 47 (b (w 93 l) (w 71 l)))))))))))))


set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem certificate_checked : check factors certificate [] [3,7,17,67,83,331,661] 3 = true := by
  decide +kernel
theorem excluded {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hY : ∀ y ∈ ([3,7,17,67,83,331,661] : List ℕ), y ∉ P) : False := by
  apply sound C factors certificate [] [3,7,17,67,83,331,661] 3 certificate_checked
  refine ⟨by simp, by simp, hY, ?_⟩
  intro p hp hp3
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end Erdos1052ElevenSmallComponents.Two

namespace Erdos1052ElevenSmallComponents
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

theorem component_facts {m F D b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : F * D * ∏ p ∈ P, (p + 1) = 2 ^ m * 3 ^ b * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P,
      c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (¬ 3 ^ (b + 1) ∣ ∏ p ∈ P, (p + 1)) := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2 ^ m * 3 ^ b → c ∈ ({2,3} : Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h2 | h3
    · have he : c = 2 := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp
        (hc.dvd_of_dvd_pow h2)
      simp [he]
    · have he : c = 3 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow h3)
      simp [he]
  have E0 : (2 ^ 0 + 1) * (F * D) * ∏ p ∈ P, (p + 1) =
      2 ^ (0 + 1) * (2 ^ m * 3 ^ b) * ∏ p ∈ P, p := by
    norm_num
    nlinarith only [E]
  obtain ⟨s1, -, s3, -, -, s6, -, -⟩ := facts hP hK E0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hc3 p hp hd
    exact s1 c hc hc2 (by simp [hc2,hc3]) p hp hd
  · intro c hc hc2 hc3 p hp p' hp' hd hd'
    exact s3 c hc hc2 (by simp [hc2,hc3]) p hp p' hp' hd hd'
  · intro c hc hc2 hc3 p hp
    exact s6 c hc hc2 (by simp [hc2,hc3]) p hp
  · intro hd
    have hh : 3 ^ (b + 1) ∣ F * D * ∏ p ∈ P, (p + 1) := hd.mul_left (F * D)
    rw [E, pow_succ] at hh
    have h3rhs : 3 ∣ 2 ^ m * ∏ p ∈ P, p := by
      have hh' : 3 ^ b * 3 ∣ 3 ^ b * (2 ^ m * ∏ p ∈ P, p) := by
        convert hh using 1 <;> ring
      exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < (3 : ℕ) ^ b)).mp hh'
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp h3rhs with h2 | hprod
    · have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h2)
      omega
    · obtain ⟨p,hp,h3p⟩ :=
        (Prime.dvd_finsetProd_iff (by norm_num : Nat.Prime 3).prime _).mp hprod
      have he : 3 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp h3p
      subst p
      exact h3 hp

theorem interval_bounds {m F num den : ℕ} {P : Finset ℕ}
    (hF : 0 < F) (hP : ∀ p ∈ P, 0 < p)
    (hlo : (2 : ℚ) ^ m ≤ (1 + 1 / (2 : ℚ) ^ 100) * F)
    (hhi : (F : ℚ) ≤ (1 + 2 / (2 : ℚ) ^ 100) * (2 : ℚ) ^ m)
    (E : F * den * ∏ p ∈ P, (p + 1) = 2 ^ m * num * ∏ p ∈ P, p) :
    (2 ^ 100 * den * ∏ p ∈ P, (p + 1) ≤ (2 ^ 100 + 1) * num * ∏ p ∈ P, p) ∧
    ((2 : ℚ) ^ 100 * num ≤ ((2 : ℚ) ^ 100 + 2) * den *
      ∏ p ∈ P, (1 + 1 / (p : ℚ))) := by
  have hloN : 2 ^ 100 * 2 ^ m ≤ (2 ^ 100 + 1) * F := by
    apply (Nat.cast_le (α := ℚ)).mp
    push_cast
    nlinarith only [hlo]
  have hhiN : 2 ^ 100 * F ≤ (2 ^ 100 + 2) * 2 ^ m := by
    apply (Nat.cast_le (α := ℚ)).mp
    push_cast
    nlinarith only [hhi]
  have hu : 2 ^ 100 * den * ∏ p ∈ P, (p + 1) ≤
      (2 ^ 100 + 1) * num * ∏ p ∈ P, p := by
    have hh := Nat.mul_le_mul_right (num * ∏ p ∈ P, p) hloN
    have hmul : F * (2 ^ 100 * den * ∏ p ∈ P, (p + 1)) ≤
        F * ((2 ^ 100 + 1) * num * ∏ p ∈ P, p) := by
      nlinarith only [hh,E]
    exact Nat.le_of_mul_le_mul_left hmul hF
  have hl : 2 ^ 100 * num * ∏ p ∈ P, p ≤
      (2 ^ 100 + 2) * den * ∏ p ∈ P, (p + 1) := by
    have hh := Nat.mul_le_mul_right (den * ∏ p ∈ P, (p + 1)) hhiN
    have hmul : 2 ^ m * (2 ^ 100 * num * ∏ p ∈ P, p) ≤
        2 ^ m * ((2 ^ 100 + 2) * den * ∏ p ∈ P, (p + 1)) := by
      nlinarith only [hh,E]
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  refine ⟨hu, ?_⟩
  have hPi : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hP p hp
  have hratio : (∏ p ∈ P, (1 + 1 / (p : ℚ))) =
      (∏ p ∈ P, ((p : ℚ) + 1)) / (∏ p ∈ P, (p : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpos : (0 : ℚ) < p := by exact_mod_cast hP p hp
    field_simp [hpos.ne']
  have hc : (2 : ℚ) ^ 100 * num * (∏ p ∈ P, (p : ℚ)) ≤
      ((2 : ℚ) ^ 100 + 2) * den * ∏ p ∈ P, ((p : ℚ) + 1) := by
    have hc := (Nat.cast_le (α := ℚ)).mpr hl
    push_cast at hc
    norm_num at hc ⊢
    exact hc
  rw [hratio, ← mul_div_assoc, le_div_iff₀ hPi]
  exact hc

end Erdos1052ElevenSmallComponents


namespace Erdos1052ElevenSmallComponents
open scoped BigOperators


theorem one_excluded {m F : ℕ} {P : Finset ℕ}
    (hF : 0 < F)
    (hlo : (2 : ℚ) ^ m ≤ (1 + 1 / (2 : ℚ) ^ 100) * F)
    (hhi : (F : ℚ) ≤ (1 + 2 / (2 : ℚ) ^ 100) * (2 : ℚ) ^ m)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hY : ∀ y ∈ ([7,17,67,83,331,661] : List ℕ), y ∉ P)
    (E : F * 2 * ∏ p ∈ P, (p + 1) = 2 ^ m * 3 * ∏ p ∈ P, p) : False := by
  have hP' : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(hP p hp).1, by have := (hP p hp).2; omega⟩
  have h3 : 3 ∉ P := by intro hp; have := (hP 3 hp).2; omega
  obtain ⟨s1,s3,s6,led⟩ := component_facts (b := 1) hP' h3
    (by simpa only [show (3 : ℕ) ^ 1 = 3 by norm_num] using E)
  obtain ⟨hi,lo⟩ := interval_bounds hF (fun p hp => (hP p hp).1.pos) hlo hhi E
  apply One.excluded (m := m) ⟨hP',hi,lo,s1,s3,s6,led⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h3
  · exact hY y hy


theorem two_excluded {m F : ℕ} {P : Finset ℕ}
    (hF : 0 < F)
    (hlo : (2 : ℚ) ^ m ≤ (1 + 1 / (2 : ℚ) ^ 100) * F)
    (hhi : (F : ℚ) ≤ (1 + 2 / (2 : ℚ) ^ 100) * (2 : ℚ) ^ m)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hY : ∀ y ∈ ([7,17,67,83,331,661] : List ℕ), y ∉ P)
    (E : F * 8 * ∏ p ∈ P, (p + 1) = 2 ^ m * 9 * ∏ p ∈ P, p) : False := by
  have hP' : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(hP p hp).1, by have := (hP p hp).2; omega⟩
  have h3 : 3 ∉ P := by intro hp; have := (hP 3 hp).2; omega
  obtain ⟨s1,s3,s6,led⟩ := component_facts (b := 2) hP' h3
    (by simpa only [show (3 : ℕ) ^ 2 = 9 by norm_num] using E)
  obtain ⟨hi,lo⟩ := interval_bounds hF (fun p hp => (hP p hp).1.pos) hlo hhi E
  apply Two.excluded (m := m) ⟨hP',hi,lo,s1,s3,s6,led⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h3
  · exact hY y hy

end Erdos1052ElevenSmallComponents
/- END ElevenSmallComponentsCombinedUnchecked.lean -/

/- BEGIN ElevenSmallCasesAdapterUnchecked.leanpart -/
namespace Erdos1052ElevenSmallComponents
open scoped BigOperators

/-- The exact small-component interface used by the source partition argument. -/
theorem small_excluded (h m F : ℕ) (P : Finset ℕ) (hh : h = 1 ∨ h = 2)
    (hF : 0 < F)
    (hlo : (2 : ℚ) ^ m ≤ (1 + 1 / (2 : ℚ) ^ 100) * F)
    (hhi : (F : ℚ) ≤ (1 + 2 / (2 : ℚ) ^ 100) * (2 : ℚ) ^ m)
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p ∧
      p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
    (E : F * 2 ^ (3 ^ h).log2 * (∏ p ∈ P, (p + 1)) =
      2 ^ m * 3 ^ h * (∏ p ∈ P, p)) : False := by
  have hP : ∀ p ∈ P, p.Prime ∧ 3 < p := fun p hp =>
    ⟨(pr p hp).1, (pr p hp).2.1⟩
  have hY : ∀ y ∈ ([7,17,67,83,331,661] : List ℕ), y ∉ P := by
    intro y hy hp
    apply (pr y hp).2.2
    simpa only [List.mem_cons, List.mem_nil_iff, or_false,
      Finset.mem_insert, Finset.mem_singleton] using hy
  rcases hh with rfl | rfl
  · have hc : 2 ^ (3 ^ 1).log2 = (2 : ℕ) := by decide +kernel
    rw [hc] at E
    simp only [pow_one] at E
    exact one_excluded hF hlo hhi hP hY E
  · have hc : 2 ^ (3 ^ 2).log2 = (8 : ℕ) := by decide +kernel
    rw [hc, show (3 : ℕ) ^ 2 = 9 by norm_num] at E
    exact two_excluded hF hlo hhi hP hY E

end Erdos1052ElevenSmallComponents
/- END ElevenSmallCasesAdapterUnchecked.leanpart -/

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

/- BEGIN Wall6Guided64ChunkedCheckerUnchecked.lean -/
/-! Proof-guided virtual25 checker. Numeric guidance is untrusted: every chosen
source floor, candidate list, proper divisor, and final rational gap is checked.
Wide checks execute only at terminal t/c nodes. No certificate data is included. -/
namespace Erdos1052Wall6Guided64Chunked
open scoped BigOperators
open Erdos1052Wall6Certificate
  (Ctx St opens succProd ledgerLeft upOk lowOk winOk up_kill low_kill extend incl excl)
open Erdos1052Wall6FiniteSourceTail (β mersenneTail individual_tail)
open Erdos1052Wall6SourceWindow
  (sharedSourceWindowOk shared_source_bound fiveWindowOk five_bound capacityWindowOk)

def chargedFloor (N code : ℕ) : ℕ :=
  if code = 0 then 64 * N else N + code - 1

def sourceFloor (X : List ℕ) (N : ℕ) (codes : List ℕ) (c : ℕ) : ℕ :=
  let code := codes.getD ((opens X).idxOf c) 0
  if code = 0 then min (64 * N) (2 * c * N - 1) else N + code - 1

def sourceLimit (X : List ℕ) (N : ℕ) (codes : List ℕ) : ℕ :=
  ((opens X).map (sourceFloor X N codes)).foldl max 2

def individualOk (X Y F : List ℕ) (N : ℕ) (codes : List ℕ) (jcode : ℕ) : Bool :=
  let f := sourceFloor X N codes
  let L := sourceLimit X N codes
  let J := chargedFloor N jcode
  decide (5 ≤ N) && decide (2 ≤ J) &&
    (opens X).all (fun c => decide (2 ≤ f c) && decide (f c < 2 * c * N) && decide (f c ≤ L)) &&
    sharedSourceWindowOk X Y F N L f && fiveWindowOk X Y F N J &&
    decide ((1 + 1 / (2 : ℚ) ^ 128) * (2048 / 1625) *
      ((succProd X : ℚ) / (X.prod : ℚ)) *
      ((∏ c ∈ (opens X).toFinset, β (f c)) *
        (β J) ^ ledgerLeft X * mersenneTail X Y N) < 2)

theorem individualOk_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F codes : List ℕ} {N jcode : ℕ} (h : St P X Y N)
    (hcheck : individualOk X Y F N codes jcode = true) : False := by
  let f := sourceFloor X N codes
  let L := sourceLimit X N codes
  let J := chargedFloor N jcode
  simp only [individualOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨hN, hJ⟩, hrooms⟩, hshared⟩, hfive⟩, hgap⟩ := hcheck
  refine Erdos1052Wall6CheckedTail.ratio_contradiction C h ?_ hgap
  refine individual_tail C f h hN hJ (fun c hc => (hrooms c hc).1.1) ?_ ?_
  · intro q hq hqX c hc hc5 hcd
    exact shared_source_bound C f h hq hqX hc hc5 hcd
      (hrooms c hc).1.2 (hrooms c hc).2 hshared
  · intro q hq hqX hq5 hpure
    exact five_bound C h hq hqX hq5 hpure hfive

def capacityOk (X Y F : List ℕ) (N : ℕ) (offsets : List ℕ) (ldelta jcode : ℕ) : Bool :=
  let hs := offsets.map (N + ·)
  let L := N + ldelta
  let J := chargedFloor N jcode
  decide (5 ≤ N) && decide (2 ≤ J) && decide (2 ≤ L) &&
    decide (hs.Pairwise (· < ·)) && hs.all (fun q => decide (2 ≤ q ∧ q < L)) &&
    (opens X).all (fun c => decide (L < 2 * c * N)) &&
    capacityWindowOk X Y F hs N L && fiveWindowOk X Y F N J &&
    decide ((1 + 1 / (2 : ℚ) ^ 128) * (2048 / 1625) *
      ((succProd X : ℚ) / (X.prod : ℚ)) *
      ((((hs.take (opens X).length).map β).prod *
        (β L) ^ ((opens X).length - hs.length)) *
        (β J) ^ ledgerLeft X * mersenneTail X Y N) < 2)

theorem capacityOk_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y F offsets : List ℕ} {N ldelta jcode : ℕ} (h : St P X Y N)
    (hcheck : capacityOk X Y F N offsets ldelta jcode = true) : False := by
  simp only [capacityOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hN, hJ⟩, hL⟩, hpw⟩, hpos⟩, hroom⟩, hcap⟩, hfive⟩, hgap⟩ := hcheck
  exact Erdos1052Wall6CheckedTail.capacity_kill C h hN hJ hL hpw hpos hroom hcap hfive hgap

inductive Certificate where
  | hole
  | u
  | l
  | w : ℕ → Certificate → Certificate
  | d : Certificate → Certificate
  | b : Certificate → Certificate → Certificate
  | t : List ℕ → ℕ → Certificate
  | c : List ℕ → ℕ → ℕ → Certificate

open Certificate

def check (F : List ℕ) (holes : List (List ℕ × List ℕ × ℕ)) : Certificate → List ℕ → List ℕ → ℕ → Bool
  | hole, X, Y, N => decide ((X,Y,N) ∈ holes)
  | u, X, _, _ => upOk X
  | l, X, _, N => lowOk X N
  | w delta child, X, Y, N => winOk X Y F N (N + delta) && check F holes child X Y (N + delta)
  | d child, X, Y, N => winOk X Y F N (2 * N - 1) && check F holes child X Y (2 * N - 1)
  | b t1 t2, X, Y, N => decide (N ∉ X) && check F holes t1 (N :: X) Y N && check F holes t2 X (N :: Y) N
  | t codes jcode, X, Y, N => individualOk X Y F N codes jcode
  | c offsets ldelta jcode, X, Y, N => capacityOk X Y F N offsets ldelta jcode

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (F : List ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False) :
    ∀ (cert : Certificate) (X Y : List ℕ) (N : ℕ),
      check F holes cert X Y N = true → St P X Y N → False
  | hole, X, Y, N, h, hs => by
    exact hholes X Y N (by simpa only [check, decide_eq_true_eq] using h) hs
  | u, _, _, _, h, hs => up_kill C hs (by simpa only [check] using h)
  | l, _, _, _, h, hs => low_kill C hs (by simpa only [check] using h)
  | w delta child, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true] at h
    exact sound C F holes hholes child X Y (N + delta) h.2 (extend C hs h.1)
  | d child, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true] at h
    exact sound C F holes hholes child X Y (2 * N - 1) h.2 (extend C hs h.1)
  | b t1 t2, X, Y, N, h, hs => by
    rw [check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hy : N ∈ P
    · exact sound C F holes hholes t1 (N :: X) Y N h.1.2 (incl hs hy h.1.1)
    · exact sound C F holes hholes t2 X (N :: Y) N h.2 (excl hs hy)
  | t _ _, _, _, _, h, hs => individualOk_false C hs (by simpa only [check] using h)
  | c _ _ _, _, _, _, h, hs => capacityOk_false C hs (by simpa only [check] using h)

end Erdos1052Wall6Guided64Chunked
/- END Wall6Guided64ChunkedCheckerUnchecked.lean -/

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

/- BEGIN Wall6Guided64LeafProfiles.leanpart -/
/-! Four independent numerical terminal profiles for the guided64 checker.
Append after the V4 generic helper bundle. These are not a whole search trace.
The arithmetic guard replay and guidance expansion independently verified each state. -/
namespace Erdos1052Wall6LeafProfiles
open Erdos1052Wall6Certificate (Ctx St)
open Erdos1052Wall6Guided64 (individualOk capacityOk individualOk_false capacityOk_false)
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def factors : List ℕ := [3,5,7,11,13,19,17,29,31,41,23,71,113,83,37,43,47,103,61,67,367,59,181,233,137,167,761,263,53,79,163,109,1447,97,1531,1681,73,211,157,523,641,139,1879,89,7477,857,107,419,131,5197,151,613,8941,101,1381,331,127,17989,257,353,2593,619,173,1789,241,449,149,839,347,8429,1163,1483,3079,6079,571,1013,277,193,313,4987,769,2131,577,683,887,569,6313,20897,3673,293,197,317,431,541,467,33773,1361,9241,3461,479,421,397,21407,7247,647,1487,1291,1609,1109,373,311,251,1553,33601,239,401,5009,487,191,281,701,223,283,3907,16927,12703,1187,743,1283,3931,229,1033,2473,2063,337,2017,1051,7349,1321,6199,601,14591,383,2239,6661,997,271,4507,54979,4447,1873,100999,2917,105319,13261,28627,1217,3467,2341,3307,587,1489,1129,16141,11783,677,1117,14447,439,25463,643,2039,269,823,13861,229469,3767,1021,1171,179,127033,1667,599,18617,1511,2767,74887,1009,66089,907,2203,1549,463,859,1637,28031,1597,3391,57773,1289,5261,1259,3547,1193,5323,3919,883,1031,1451,7811,2267,44753,991,20183,3109,27791,9497,227,9323,34919,3637,4021,2089,499,24337,3187,9689,3271,26597,42197,22669,659,941,1307,457,164531,3251,5147,4363,210437,2719,188159,55381,6899,5059,50047,3541,5821,10259,349,16381,379,443,4483,290141,43867,4159,9851,593,7151,6427,389,14543,4253,2503,1433,1039,182803,2579,1213,3877,6871,5749,1699,809,9013,739,6277,3019,2819,27191,827,5879,3209,491,3733,7949,42461,7559,5557,24109,7229,797,673,4943,7823,11161,1303,1319,15601,2801,150889,18301,73939,11959,1249,1301,4271,1583,5623,2447,24317,1453,199,607,11827,811,69383,7237,5371,195731,5399,60397,82219,773,3917,3061,971,80909,1087,565109,3469,1693,7417,1783,500777,20333,758617,1759,1327,503,8753,10531,31567,4759,6217,14867,2153,2372141,3571,12539,6121,4421,6481,12671,7333,16661,1663,7577,47297,1867,96043,7817,2927,877,50129,62869,14083,4831,1951,4409,307,3149,4787,2143,4129,11491,19927,4861,4337,821,38833,14813,29501,4093,1987,2371,14411,3089,13451,27689,3067,20771,102061,19549,631,8081,617,3463,1399,2209853,1788229,182773,47521,563,48443,89519,109819,1567,18643,2609,12997,17737,7789,26969,3137,2969,3433,50599,3259,5297,2207,2683,6229,68699,751,169019,25579,1801,3499,947,2971,2011,19727,937,7583,12923,1407611,2777,983,5969,7759,2879,13147,3947,31013,2126149,2423,10247,76831,2797,461,3761,10789,204143,25453,7411,2861,15973,17257,186877,3769,26627,4591,10891,17191,588509,3803,247073,919,16553,2789,653,14633,409,6131,6763,12101,1721,98017,4639,571399,1373,171427,757,3299,6637,26497,17669,3793,9439,195781,13411,36469,92641,719,863,51197,1063,2053,1723,4111,7589,3569]

/-- Profile 0: smallest individual; 8 elementary rows. -/
def X0 : List ℕ := []
def Y0 : List ℕ := [3,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked0 : individualOk X0 Y0 factors 5 [] 15 = true := by
  decide +kernel
theorem kills0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h : St P X0 Y0 5) : False := individualOk_false C h checked0
#print axioms Erdos1052Wall6LeafProfiles.kills0

/-- Profile 1: largest individual enumeration; 2127 elementary rows. -/
def X1 : List ℕ := [16777183,524287,149503,131071,8191,3967,127,73,37,31,23,19,3]
def Y1 : List ℕ := [5,7,11,13,61,79,157,229,313,367,619,919,991,1279,1459,1471,2539,2851,5119,5839,7933,9343,10159,16381,18541,20479,26863,29209,40639,74167,81919,94207,126943,163819,235519,262111,912409,942079,1048447,1048573,1310719,2031103,2621119,2990059,2991103,4194271,5077759,10076179,10403839,11960239,12058531,14598559,16121887,29911039,30146329,33292033,41937919,46350427]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked1 : individualOk X1 Y1 factors 46350427 [0,105544621,20757925,121401253,473612197,105544621,13942693] 0 = true := by
  decide +kernel
theorem kills1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h : St P X1 Y1 46350427) : False := individualOk_false C h checked1
#print axioms Erdos1052Wall6LeafProfiles.kills1

/-- Profile 2: largest capacity enumeration; 9688 elementary rows. -/
def X2 : List ℕ := [2147483647,536866807,260045791,67108351,8126431,2620927,2373247,1048573,524287,262111,253951,131071,18541,8191,5119,127,73,37,31,23,19,3]
def Y2 : List ℕ := [5,7,11,13,61,79,157,229,313,367,619,919,991,1279,1459,1471,2539,2851,3967,7873,9343,16381,45631,63487,94207,470947,507901,524221,4194271,4746493,12058531,16252861,65011447,2147477503,8321465311]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked2 : capacityOk X2 Y2 factors 8321465311 [15602747460,124821979680] 374465938994 0 = true := by
  decide +kernel
theorem kills2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h : St P X2 Y2 8321465311) : False := capacityOk_false C h checked2
#print axioms Erdos1052Wall6LeafProfiles.kills2

/-- Profile 3: largest individual divisor cost; 1880 elementary rows. -/
def X3 : List ℕ := [2147483647,48228331,33554167,10485751,4194271,1310719,524287,524221,262111,131071,8191,3967,127,73,37,31,23,19,3]
def Y3 : List ℕ := [5,7,11,13,61,79,157,229,313,367,619,919,991,1279,1459,1471,2539,2851,5119,5839,7933,9343,10159,16381,18541,20479,26863,29209,40639,74167,81919,94207,126943,149503,163819,235519,429823,741679,912409,942079,1048573,1074559,2031103,2991103,16121887,16777183,37067647,38273023,46350427,73556113,303792127,519962623,1073733343,1224734431,4261412863,4898908381,4898937727,8522758417,85899272191]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked3 : individualOk X3 Y3 factors 85899272191 [227633340271,12872349697,0,12079585153,1168228786177,0,691807907977,12079585153] 0 = true := by
  decide +kernel
theorem kills3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h : St P X3 Y3 85899272191) : False := individualOk_false C h checked3
#print axioms Erdos1052Wall6LeafProfiles.kills3
end Erdos1052Wall6LeafProfiles
/- END Wall6Guided64LeafProfiles.leanpart -/

/- BEGIN ElevenPrimeResearchDiagnostic.lean -/
set_option maxHeartbeats 0
set_option maxRecDepth 4096



/-! Elementary order bound for the remaining prime-exponent branch.
The exact-order pattern follows the prime-power source argument in PR40529.
This source is not locally Lean checked. -/

namespace Erdos1052ElevenPrimeSeed

theorem floor {a q : ℕ} (ha : a.Prime) (hao : a % 2 = 1)
    (hq : q.Prime) (hq3 : q ≠ 3) (hd : q ∣ 2 ^ a + 1) :
    2 * a + 1 ≤ q := by
  letI : Fact a.Prime := ⟨ha⟩
  letI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    have ht : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne_zero
    omega
  have hao' := Nat.odd_iff.mpr hao
  have hf := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hf
  have hF : (-(2 : ZMod q)) ^ a ^ (0 + 1) = 1 := by
    simp only [Nat.zero_add, pow_one]
    rw [hao'.neg_pow]
    exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left hf)
  have hB : ¬ (-(2 : ZMod q)) ^ a ^ 0 = 1 := by
    intro he
    have he' : -(2 : ZMod q) = 1 := by simpa using he
    have hz : (2 : ZMod q) + 1 = 0 := by rw [← he']; ring
    have hz3 : ((3 : ℕ) : ZMod q) = 0 := by norm_num at hz ⊢; exact hz
    have hqdiv : q ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp hz3
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hqdiv)
  have hnz : -(2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (pow_ne_zero _ ha.ne_zero)] at hF
    exact zero_ne_one hF
  have ho : orderOf (-(2 : ZMod q)) = a ^ (0 + 1) := orderOf_eq_prime_pow hB hF
  have hdq : a ∣ q - 1 := by simpa only [ho, Nat.zero_add, pow_one] using
    ZMod.orderOf_dvd_card_sub_one hnz
  obtain ⟨k, hk⟩ := hdq
  have hqo : q % 2 = 1 := hq.mod_two_eq_one_iff_ne_two.mpr hq2
  have hk2 : 2 ≤ k := by
    have hm := congrArg (fun n : ℕ => n % 2) hk
    rw [Nat.mul_mod, hao] at hm
    have hqt := hq.two_le
    by_contra! hh
    interval_cases k <;> norm_num at hk hm <;> omega
  have hlarge := Nat.mul_le_mul_left a hk2
  omega

theorem small_nonseed {a q : ℕ} (ha : a.Prime) (hao : a % 2 = 1)
    (hbig : 10000 < a) (hq : q.Prime) (hq3 : q ≠ 3) (hsmall : q < 20000) :
    ¬ q ∣ 2 ^ a + 1 := by
  intro hd
  have := floor ha hao hq hq3 hd
  omega

end Erdos1052ElevenPrimeSeed


/- Elementary bridge from the component exclusion to the entire composite
odd-exponent case. No finite certificate is assumed or asserted here. -/
namespace Erdos1052ElevenComposite

theorem large_factor {a : ℕ} (ha : Odd a) (hbig : 10000 < a)
    (hcomp : ¬ a.Prime) :
    ∃ d T : ℕ, Odd d ∧ Odd T ∧ 3 ≤ d ∧ 100 ≤ T ∧ a = d * T := by
  let d := a.minFac
  let T := a / d
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hdT : d ≤ T := Nat.minFac_le_div (by omega) hcomp
  have hprod : d * T = a := Nat.mul_div_cancel' (Nat.minFac_dvd a)
  have hdo : Odd d := ha.of_dvd_nat (Nat.minFac_dvd a)
  have hTo : Odd T := ha.of_dvd_nat ⟨d, by simpa only [mul_comm] using hprod.symm⟩
  have hd3 : 3 ≤ d := by
    have hp := hd.two_le
    have ho := Nat.odd_iff.mp hdo
    omega
  have hT100 : 100 ≤ T := by
    by_contra! small
    have hb := Nat.mul_le_mul hdT (show T ≤ 99 by omega)
    nlinarith only [hprod, hb, small, hbig]
  exact ⟨d, T, hdo, hTo, hd3, hT100, hprod.symm⟩

end Erdos1052ElevenComposite


#print axioms Erdos1052ElevenPrimeSeed.floor
#print axioms Erdos1052ElevenPrimeSeed.small_nonseed
#print axioms Erdos1052ElevenComposite.large_factor
/- END ElevenPrimeResearchDiagnostic.lean -/

/- BEGIN OddSeedCutsUnchecked.lean -/
/-! Exact small-seed/source cuts. A seed prime is present in the residual kernel
but cannot divide any successor. Conversely, residue tests exclude cheap open
sources as seed endpoints. No finite forest search is used. -/
namespace Erdos1052OddSeedCuts
open scoped BigOperators
open Erdos1052Sole3FiveOddCertificate (Ctx)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

theorem pow_mod_period (a q k : ℕ) (hk : (2 : ℕ) ^ k % q = 1) :
    (2 : ℕ) ^ a % q = 2 ^ (a % k) % q := by
  calc
    (2 : ℕ) ^ a % q = (2 ^ (a % k) * (2 ^ k) ^ (a / k)) % q := by
      congr 1
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ = ((2 ^ (a % k) % q) * (((2 ^ k) % q) ^ (a / k) % q)) % q := by
      rw [Nat.mul_mod, Nat.pow_mod (2 ^ k)]
    _ = 2 ^ (a % k) % q := by
      rw [hk, one_pow, ← Nat.mul_mod]
      simp

theorem eleven_seed_iff (a : ℕ) : 11 ∣ 2 ^ a + 1 ↔ a % 10 = 5 := by
  have he := pow_mod_period a 11 10 (by decide)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, he]
  have hr : a % 10 < 10 := Nat.mod_lt _ (by norm_num)
  generalize hrem : a % 10 = r at hr ⊢
  interval_cases r <;> norm_num

theorem nineteen_seed_iff (a : ℕ) : 19 ∣ 2 ^ a + 1 ↔ a % 18 = 9 := by
  have he := pow_mod_period a 19 18 (by decide)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, he]
  have hr : a % 18 < 18 := Nat.mod_lt _ (by norm_num)
  generalize hrem : a % 18 = r at hr ⊢
  interval_cases r <;> norm_num

theorem fortythree_seed_iff (a : ℕ) : 43 ∣ 2 ^ a + 1 ↔ a % 14 = 7 := by
  have he := pow_mod_period a 43 14 (by decide)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, he]
  have hr : a % 14 < 14 := Nat.mod_lt _ (by norm_num)
  generalize hrem : a % 14 = r at hr ⊢
  interval_cases r <;> norm_num

theorem eleven_seed_of_five {a : ℕ} (ha : a % 2 = 1) (hd : 5 ∣ a) :
    11 ∣ 2 ^ a + 1 := by
  apply (eleven_seed_iff a).mpr
  have := Nat.mod_eq_zero_of_dvd hd
  omega

theorem fortythree_seed_of_seven {a : ℕ} (ha : a % 2 = 1) (hd : 7 ∣ a) :
    43 ∣ 2 ^ a + 1 := by
  apply (fortythree_seed_iff a).mpr
  have := Nat.mod_eq_zero_of_dvd hd
  omega

theorem nineteen_not_seed {a : ℕ} (ha : ¬ 3 ∣ a) : ¬ 19 ∣ 2 ^ a + 1 := by
  intro hd
  have hh := (nineteen_seed_iff a).mp hd
  apply ha
  apply Nat.dvd_of_mod_eq_zero
  omega

theorem fortythree_not_seed {a : ℕ} (ha : ¬ 7 ∣ a) : ¬ 43 ∣ 2 ^ a + 1 := by
  intro hd
  have hh := (fortythree_seed_iff a).mp hd
  apply ha
  apply Nat.dvd_of_mod_eq_zero
  omega

theorem eleven_not_seed {a : ℕ} (ha : ¬ 5 ∣ a) : ¬ 11 ∣ 2 ^ a + 1 := by
  intro hd
  have hh := (eleven_seed_iff a).mp hd
  apply ha
  apply Nat.dvd_of_mod_eq_zero
  omega

theorem seed_member_and_blocked {a q : ℕ} {P : Finset ℕ} (C : Ctx P a)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hseed : q ∣ 2 ^ a + 1) :
    q ∈ P ∧ ∀ p ∈ P, ¬ q ∣ p + 1 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 243 → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have hh : c ∣ 3 := hc.dvd_of_dvd_pow (show c ∣ 3 ^ 5 by simpa using hd)
    have he := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp hh
    simpa only [Finset.mem_singleton] using he
  obtain ⟨_, S2, _, S4, _, _, _, _⟩ := facts C.hP hK C.E
  have hn : q ∉ ({3} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hq3
  exact ⟨S2 q hq hq2 hn hseed, fun p hp hd => S4 q hq hq2 hn hseed p hp hd⟩

theorem five_divisor_cut {a : ℕ} {P : Finset ℕ} (C : Ctx P a)
    (ha : a % 2 = 1) (hd : 5 ∣ a) : 11 ∈ P ∧ ∀ p ∈ P, ¬ 11 ∣ p + 1 :=
  seed_member_and_blocked C (by norm_num) (by norm_num) (by norm_num)
    (eleven_seed_of_five ha hd)

theorem seven_divisor_cut {a : ℕ} {P : Finset ℕ} (C : Ctx P a)
    (ha : a % 2 = 1) (hd : 7 ∣ a) : 43 ∈ P ∧ ∀ p ∈ P, ¬ 43 ∣ p + 1 :=
  seed_member_and_blocked C (by norm_num) (by norm_num) (by norm_num)
    (fortythree_seed_of_seven ha hd)
end Erdos1052OddSeedCuts
/- END OddSeedCutsUnchecked.lean -/

/- BEGIN GammaGuided4096LeafProfiles.leanpart -/
/-! Four independent numerical terminal profiles for the guided64 checker.
Append after the V4 generic helper bundle. These are not a whole search trace.
The arithmetic guard replay and guidance expansion independently verified each state. -/
namespace Erdos1052GammaLeafProfiles
open Erdos1052Sole3FiveOddCertificate (Ctx St)
open Erdos1052GammaGuided4096 (individualOk capacityOk individualOk_false capacityOk_false)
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
#print axioms Erdos1052GammaLeafProfiles.kills0

/-- Profile 1: largest individual enumeration; 3111 elementary rows. -/
def X1 : List ℕ := [67108351,16777183,524287,262111,210943,131071,8191,5503,367,127,103,43,37,23,19,13,11,7,5]
def Y1 : List ℕ := [3,17,31,47,61,73,137,191,257,383,443,617,733,761,823,887,1031,1523,2063,3181,4127,4943,6143,7103,7621,8807,9397,9887,11743,13183,14207,16381,26161,37591,39551,48767,79103,91463,108631,121951,132071,156971,162947,182927,195071,196583,372871,407221,451103,524221,780287,786431,1048573,1265657,1397761,2607167,3145721,4194271,4886663,8386571,14435327,19396213,33292033,33810431,36077567,39093311,41388791,49938431,57741311,62439127,64627231,100650623,100663097]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked1 : individualOk X1 Y1 factors 100663097 [436203711,19763521575,209676327,1881779217,1330645191,42519751,14819527,14819527] 51438944455 = true := by
  decide +kernel
theorem kills1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h : St P X1 Y1 100663097) : False := individualOk_false C h checked1
#print axioms Erdos1052GammaLeafProfiles.kills1

/-- Profile 2: largest capacity enumeration; 19409 elementary rows. -/
def X2 : List ℕ := [2885156863,2147483647,16777183,2405791,524287,131071,98047,94207,75181,37591,16381,8191,5503,383,127,103,43,37,23,19,13,11,7,5]
def Y2 : List ℕ := [3,17,31,47,61,73,137,191,257,367,823,1471,1531,3181,7621,9397,13183,26161,210943,1048573,4194271,4534471,4811581,18137887,33548287,54001663,67108351,310506271,1036842241,1231764991,4294148101]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked2 : capacityOk X2 Y2 factors 4294148101 [14179279356,15414091770,23354492922,47101304922,50993430522,64424804346,310979950866,313606054500,365005930362] 365005930363 0 = true := by
  decide +kernel
theorem kills2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h : St P X2 Y2 4294148101) : False := capacityOk_false C h checked2
#print axioms Erdos1052GammaLeafProfiles.kills2

/-- Profile 3: largest individual divisor cost; 1412 elementary rows. -/
def X3 : List ℕ := [151887871,26922241,524287,131071,18541,16381,9151,8191,1471,127,73,47,37,23,19,13,11,7,5]
def Y3 : List ℕ := [3,17,31,43,61,103,367,571,751,1033,1663,2287,3301,7591,9343,13723,18301,770047,1048573,2373247,3079627,4194271,4424767,6881551,9492991,12050431,16777183,33548287,67108351,197096191,303775741,861511711,1577046271,2147483647,3153539071,3446046847,4294148101,12614156287,20245525231,50456625151]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked3 : individualOk X3 Y3 factors 50456625151 [79582531485697,82860030581197,35133579919873,18262327297,756849377281,756849377281] 0 = true := by
  decide +kernel
theorem kills3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h : St P X3 Y3 50456625151) : False := individualOk_false C h checked3
#print axioms Erdos1052GammaLeafProfiles.kills3
end Erdos1052GammaLeafProfiles
/- END GammaGuided4096LeafProfiles.leanpart -/

/- The direct Lean log includes the axiom dependency checks for public helpers. -/
#print axioms Erdos1052OddSeedCuts.five_divisor_cut
#print axioms Erdos1052OddSeedCuts.seven_divisor_cut
#print axioms Erdos1052OddSeedCuts.nineteen_not_seed
#print axioms Erdos1052OddSeedCuts.fortythree_not_seed
#print axioms Erdos1052OddSeedCuts.eleven_not_seed
#print axioms Erdos1052ElevenPrimeSeed.floor
#print axioms Erdos1052ElevenPrimeSeed.small_nonseed
#print axioms Erdos1052ElevenComposite.large_factor
#print axioms Erdos1052ElevenSmallComponents.small_excluded
#print axioms Erdos1052Wall6Guided64Chunked.sound
#print axioms Erdos1052FullSourceWindow.shared_source_bound
#print axioms Erdos1052FullSourceWindow.capacity_cover
#print axioms Erdos1052GammaCheckedTail.capacity_kill
#print axioms Erdos1052GammaGuided4096.sound
#print axioms Erdos1052OddSevenForcesElevenOrSeventeenDirect.eleven_or_seventeen
#print axioms Erdos1052ElevenSmallComponents.one_excluded
#print axioms Erdos1052ElevenSmallComponents.two_excluded
#print axioms Erdos1052ElevenFourComponent.excluded_conditional
#print axioms Erdos1052GammaFiniteSourceTail.finite_tail
#print axioms Erdos1052GammaFiniteSourceTail.capacity_tail
#print axioms Erdos1052OddSevenForcesElevenOrSeventeen.eleven_or_seventeen
#print axioms Erdos1052OddSevenForcesThirteen.thirteen_mem
#print axioms ElevenComponents.source_split_excluded
#print axioms ElevenComponents.stripped
#print axioms ElevenComponents.small_divisor_bound
#print axioms Erdos1052Wall6SourceWindow.shared_source_bound
#print axioms Erdos1052Wall6Guided64.sound
#print axioms Erdos1052OddSevenForcesFive.five_mem
#print axioms Erdos1052OddSevenForcesFive.seven_mem
#print axioms Erdos1052ConsumerFloorPotential.floor_path_bound
#print axioms Erdos1052SupportedMersenneProduct.finite_weight_product_bound
#print axioms Erdos1052MixedSourceCapacity.individual_capacity_bound
#print axioms Erdos1052MonotoneCapacityList.capacity_bound
#print axioms Erdos1052Wall6SourceWindow.attached_source_bound
#print axioms Erdos1052Wall6SourceWindow.capacity_cover
#print axioms Erdos1052Wall6FiniteSourceTail.capacity_tail
#print axioms Erdos1052Wall6CheckedTail.individual_kill
#print axioms Erdos1052Wall6CheckedTail.capacity_kill
#print axioms Erdos1052SourceWindow.source_bound
#print axioms Erdos1052FullSourceWindow.attached_source_bound
#print axioms Erdos1052FullSourceTail.checked_tail_kill
#print axioms Erdos1052IndividualSourceTailComposition.checked_tail_kill
#print axioms Erdos1052SourceCapacityOne.source_bound
#print axioms Erdos1052SourceCapacityList.capacity_bound
#print axioms Erdos1052SeedReserveFiveModSix.seed_reserve_card
#print axioms Erdos1052ChargedRootTail.mixed_path_bound
#print axioms Erdos1052ChargedRootTail.charged_product_bound
#print axioms Erdos1052SupportedMersenneProduct.supported_product_bound
