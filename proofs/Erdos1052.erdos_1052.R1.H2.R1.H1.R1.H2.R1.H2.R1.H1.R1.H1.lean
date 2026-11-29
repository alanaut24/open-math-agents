import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @alanaut24
/-! Complete virtual25 forest certificate after cancellation of the Wall6 fixed set.
The finite search follows @gregplumbly's PR #41247 spent-ledger checker, based on
@aroth01's search and @adammcarter's merged path and tail bounds. The new terminal
checks combine per-source floors, distinct-candidate capacity, and a supported
finite Mersenne product. Every candidate exclusion has a checked proper divisor.
All 15,295 literal states were independently replayed with exact rational arithmetic;
the state-relative guidance was separately parsed and expanded against that tree.
No local Lean download was used. Remote kernel validation remains required.
-/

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

/- BEGIN SourceWindowUnchecked.lean -/
namespace Erdos1052SourceWindow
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
/- END SourceWindowUnchecked.lean -/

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

/- BEGIN Wall6Guided64Chunks80Unchecked.leanpart -/
namespace Erdos1052Wall6Guided64Chunked
open Certificate
open Erdos1052Wall6Certificate (Ctx St)
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def factors : List ℕ := [3,5,7,11,13,19,17,29,31,41,23,71,113,83,37,43,47,103,61,67,367,59,181,233,137,167,761,263,53,79,163,109,1447,97,1531,1681,73,211,157,523,641,139,1879,89,7477,857,107,419,131,5197,151,613,8941,101,1381,331,127,17989,257,353,2593,619,173,1789,241,449,149,839,347,8429,1163,1483,3079,6079,571,1013,277,193,313,4987,769,2131,577,683,887,569,6313,20897,3673,293,197,317,431,541,467,33773,1361,9241,3461,479,421,397,21407,7247,647,1487,1291,1609,1109,373,311,251,1553,33601,239,401,5009,487,191,281,701,223,283,3907,16927,12703,1187,743,1283,3931,229,1033,2473,2063,337,2017,1051,7349,1321,6199,601,14591,383,2239,6661,997,271,4507,54979,4447,1873,100999,2917,105319,13261,28627,1217,3467,2341,3307,587,1489,1129,16141,11783,677,1117,14447,439,25463,643,2039,269,823,13861,229469,3767,1021,1171,179,127033,1667,599,18617,1511,2767,74887,1009,66089,907,2203,1549,463,859,1637,28031,1597,3391,57773,1289,5261,1259,3547,1193,5323,3919,883,1031,1451,7811,2267,44753,991,20183,3109,27791,9497,227,9323,34919,3637,4021,2089,499,24337,3187,9689,3271,26597,42197,22669,659,941,1307,457,164531,3251,5147,4363,210437,2719,188159,55381,6899,5059,50047,3541,5821,10259,349,16381,379,443,4483,290141,43867,4159,9851,593,7151,6427,389,14543,4253,2503,1433,1039,182803,2579,1213,3877,6871,5749,1699,809,9013,739,6277,3019,2819,27191,827,5879,3209,491,3733,7949,42461,7559,5557,24109,7229,797,673,4943,7823,11161,1303,1319,15601,2801,150889,18301,73939,11959,1249,1301,4271,1583,5623,2447,24317,1453,199,607,11827,811,69383,7237,5371,195731,5399,60397,82219,773,3917,3061,971,80909,1087,565109,3469,1693,7417,1783,500777,20333,758617,1759,1327,503,8753,10531,31567,4759,6217,14867,2153,2372141,3571,12539,6121,4421,6481,12671,7333,16661,1663,7577,47297,1867,96043,7817,2927,877,50129,62869,14083,4831,1951,4409,307,3149,4787,2143,4129,11491,19927,4861,4337,821,38833,14813,29501,4093,1987,2371,14411,3089,13451,27689,3067,20771,102061,19549,631,8081,617,3463,1399,2209853,1788229,182773,47521,563,48443,89519,109819,1567,18643,2609,12997,17737,7789,26969,3137,2969,3433,50599,3259,5297,2207,2683,6229,68699,751,169019,25579,1801,3499,947,2971,2011,19727,937,7583,12923,1407611,2777,983,5969,7759,2879,13147,3947,31013,2126149,2423,10247,76831,2797,461,3761,10789,204143,25453,7411,2861,15973,17257,186877,3769,26627,4591,10891,17191,588509,3803,247073,919,16553,2789,653,14633,409,6131,6763,12101,1721,98017,4639,571399,1373,171427,757,3299,6637,26497,17669,3793,9439,195781,13411,36469,92641,719,863,51197,1063,2053,1723,4111,7589,3569]

private def chunkX0 : List ℕ := [4194271,3596287,253951,131071,8191,607,439,31,19,11,3]
private def chunkY0 : List ℕ := [1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert0 : Certificate := (b (w 933858 (b (w 1817442 (b u (w 6308988 (b u (d (w 1048446 (b u (w 23986416 (b (w 7470864 (b u (d (d (w 6 (b u (d (d (w 232788102 (b (w 874512384 (b (t [0,0,0,0,135290388481] 0) (t [0,0,0,135290388481] 0))) (w 874512384 (b (t [0,0,0,2944361347,38582624257,2944361347] 0) (t [0,0,2944361347,38582624257,2944361347] 0))))))))))))) (w 7470864 (b (d (d (d (d (w 232788126 (b (t [0,807395041,13457418241] 0) (t [807395041,13457418241,3818873731,39457136641,3818873731] 0))))))) (t [195034345,0,0,0,1207959817] 0)))))))))))) (w 1817442 (b (d (w 12617982 (b (w 1048440 (b u (w 23986416 (b u (t [0,1215275161] 0))))) (w 1048440 (b (w 23986416 (b u (t [1016192761,1215275161] 0))) (t [1239261577,23986417] 0)))))) (d (w 12617982 (b (t [0,25034857,1048441,0,1240465537] 0) (t [25034857,1048441,0,0,1240465537] 0)))))))) (w 933858 (b (w 1817442 (b (w 6308988 (b u (d (w 1048446 (b (w 31457280 (b (t [2015354857,1008721897,1207804297] 0) (t [1008721897,1207804297,195034345] 0))) (t [1239261577,31457281] 0)))))) (w 6308988 (b (t [0,17301307] 0) (t [48758587,17301307] 0))))) (w 1817442 (b (t [0,23610295,0,22561855] 0) (t [23610295,0,22561855] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked0 :
    check factors [] chunkCert0 chunkX0 chunkY0 7192573 = true := by
  decide +kernel
private theorem chunkKill0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX0 chunkY0 7192573 → False := by
  apply sound C factors [] ?_ chunkCert0 chunkX0 chunkY0 7192573 chunkChecked0
  intro X Y N hh
  simp at hh

private def chunkX1 : List ℕ := [524287,131071,8191,607,439,31,19,11,3]
private def chunkY1 : List ℕ := [262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert1 : Certificate := (b (w 446304 (b (w 126 (b u (w 1048320 (b u (w 1499394 (b u (w 597984 (b u (t [0,0,12582913,62914081,110886067] 0))))))))) (w 126 (b (d (w 1499142 (b u (w 597984 (b u (t [0,0,62914081,0,110886067] 0)))))) (d (w 1499142 (b (w 597984 (b (t [29359897,2998303,0,12582913] 0) (t [2998303,0,12582913,62914081] 0))) (t [0,13180897,597985,0,111484051] 0)))))))) (w 446304 (b (w 126 (b (w 1048320 (b (w 1499394 (b (w 597984 (b u (w 2998302 (b (w 933828 (b u (d (d (w 25034982 (b (w 9567768 (b u (d (w 125830146 (b (t [0,0,0,1887430657,2285876257,1012924417] 0) (c [259982616,1012924416,1887430656,2285876256] 15862857666 0)))))) (w 9567768 (b (d (w 125830146 (b (d (t [0,16773115,14210295811,0,1627383811,752877571] 0)) (w 259982616 (b (t [0,16837345,14210360041,1627448041,752941801] 0) (t [16837345,1263728641,0,1627448041,752941801,1263728641] 0)))))) (t [1716649753,452921113,2080369153,2478814753,1205862913,192938497] 0))))))))) (w 933828 (b (d (b u (t [] 0))) (t [0,511903063,0,58981951,0,251920447] 0))))))) (w 597984 (b (c [23676960,29359896,61891032] 255850530 0) (c [3932130,23676960,61891032,62914080,110886066] 255850530 0))))) (w 1499394 (b (w 597984 (b (c [2998302,29359896,60809442] 255850530 0) (c [2998302,3932130,60809442,62914080] 255850530 0))) (t [0,61407427,597985,62489017,24274945,4530115] 0))))) (w 1048320 (b (w 1499394 (b (w 597984 (b (t [29359897,2998303,0,12582913,0,28311523] 0) (t [2998303,0,12582913,3932131,0,3932131] 0))) (t [0,13180897,597985,62489017,24274945,4530115] 0))) (t [62906821,14680291,2097379,63988411,1499395,6029509] 0))))) (w 126 (b (t [0,3145699,8895301,8895301,2547715,7077829] 0) (t [15728611,3145699,8895301,8895301,2547715,7077829] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked1 :
    check factors [] chunkCert1 chunkX1 chunkY1 602143 = true := by
  decide +kernel
private theorem chunkKill1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX1 chunkY1 602143 → False := by
  apply sound C factors [] ?_ chunkCert1 chunkX1 chunkY1 602143 chunkChecked1
  intro X Y N hh
  simp at hh

private def chunkX2 : List ℕ := [8191,607,439,31,19,11,3]
private def chunkY2 : List ℕ := [63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert2 : Certificate := (b (w 122880 (b (w 8160 (b u (w 245790 (b u (w 16386 (b u (w 524160 (b u (d (w 1499394 (b (w 597984 (b (w 2998302 hole) (w 2998302 (b (w 933858 (b (w 1817442 (b (w 6308988 (b (t [0,0,41287723,50855491] 0) (t [0,48758587,41287723,50855491] 0))) (t [6308989,47596711,57164479] 0))) (c [1817442,24379296,49414152,58981920] 511965153 0))) (w 933858 (b (c [1817442,8126430,56885016,58981920,251919360] 251919361 0) (t [0,24379297,58981921,1817443,1817443] 0))))))) (w 597984 (b (w 3932160 (b (c [1817442,8126430,25427736,56885016,251919360] 251919361 0) (t [25427737,24379297,1817443,1817443,452142241] 0))) (t [3932161,62914081,5749603,5749603,110886067] 0)))))))))))))) (w 8160 (b (d (b u (w 66 (b u (w 77856 (b u (d (d (w 1187718 (b (w 597984 (b (t [29359897,2998303] 0) (c [2998302,3932130,62914080] 255850530 0))) (t [0,597985,62489017,24274945,4530115] 0))))))))))) (d (w 66 (b (w 77856 hole) (w 77856 (b (t [0,3592129,446305,2994145] 0) (t [3592129,446305,9341731,2994145,7524259] 0)))))))))) (w 122880 (b (w 8160 (b (w 245790 (b (w 16320 (b (w 66 (b u (d (t [0,0,0,2547715] 0)))) (w 66 (b (d (b u (d (t [14680039,0,0,0,1499143] 0)))) (t [0,0,0,3072001] 0))))) (w 16320 (b (w 66 (b (d (b u (d (w 1499142 (b (d (b (w 933858 (b (d (b (t [0,41287723,524323,0,620231557] 0) (t [48758587,41287723,524323,0,620231557] 0))) (t [49414153,8650753,0,24379297] 0))) (t [0,9584611,0,933859] 0))) (t [13180897,0,4530145] 0)))))) (t [0,7602145,0,3072001] 0))) (w 66 (b (d (b (t [0,0,7077859,0,2547715] 0) (t [15728611,0,7077859,0,2547715] 0))) (t [0,7602145,0,3072001] 0))))))) (w 245790 (b (w 16386 (b (w 524160 (b (t [1048447,127,0,0,2547841] 0) (t [127,0,8895427,8895427,2547841] 0))) (t [0,524161,9419587,3072001] 0))) (t [7618531,540547,9435973,3088387] 0))))) (w 8160 (b (d (b (w 66 (b (w 77856 (b (t [0,446431,0,2994145] 0) (t [446431,0,0,2994145,27269089] 0))) (c [77856,3072000,27346944] 31981506 0))) (c [77922,3072066,27347010] 31977480 0))) (c [340032,786336,3334176,9681762] 9681763 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked2 :
    check factors [(chunkX0,chunkY0,7192573),(chunkX1,chunkY1,602143)] chunkCert2 chunkX2 chunkY2 131071 = true := by
  decide +kernel
private theorem chunkKill2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX2 chunkY2 131071 → False := by
  apply sound C factors [(chunkX0,chunkY0,7192573),(chunkX1,chunkY1,602143)] ?_ chunkCert2 chunkX2 chunkY2 131071 chunkChecked2
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill0 C
  · exact chunkKill1 C

private def chunkX3 : List ℕ := [439,31,19,11,3]
private def chunkY3 : List ℕ := [379,151,127,109,61,43,37,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert3 : Certificate := (b (w 270 (b u (w 114 (b u (w 222 (b u (d (w 1086 (b u (w 456 (b u (d (w 258 (b (d (b u (w 3042 (b u (w 18210 (b u (w 25854 (b u (d (w 4098 hole)))))))))) (d (w 3042 (b (t [135961,0,44065] 0) (t [18211,0,18211] 0)))))))))))))))))) (w 270 (b (w 114 (b u (w 762 (b (d (w 462 (b u (d (w 258 (b u (d (d (w 30726 (b (t [0,3526657] 0) (c [11904,190464,371256] 371257 0))))))))))) (d (w 462 (b (d (b (w 258 (b (d (b (c [47082,116922] 606096 0) (t [245731,47083,116923,116923] 0))) (t [55273,125113,125113] 0))) (t [119011,125371,125371] 0))) (t [129337,59521,71425] 0)))))))) (w 114 (b (d (w 1530 (b (d (w 906 (b (t [0,20161,125491] 0) (t [20161,29731,29731] 0)))) (t [4417,0,34147] 0)))) (t [2521,2977] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked3 :
    check factors [(chunkX2,chunkY2,131071)] chunkCert3 chunkX3 chunkY3 607 = true := by
  decide +kernel
private theorem chunkKill3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX3 chunkY3 607 → False := by
  apply sound C factors [(chunkX2,chunkY2,131071)] ?_ chunkCert3 chunkX3 chunkY3 607 chunkChecked3
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill2 C

private def chunkX4 : List ℕ := [1213,991,607,31,19,11,3]
private def chunkY4 : List ℕ := [1279,619,439,379,151,127,109,61,43,37,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert4 : Certificate := (b (d (b u (d (w 894 (b u (w 264 (b u (w 5880 (b u (d (d (d (w 18510 (b (d (d (w 6 (b u (w 376320 (b (d (b u (w 228354 (b u (d (w 135138 (b u (d (d (w 12042342 (b (d (w 9469506 (b u (d (w 19649922 (b u (d (d (w 20494854 (b (t [] 0) (t [] 0))))))))))) (d (w 9469506 (b (c [86758272,469758456,568852992,2117764230] 2117764231 0) (t [2117764231,0,86758273,86758273] 0))))))))))))))) (d (w 228354 (b (t [62916577,2164705] 0) (c [1456770,2164704,65078784] 127862721 0)))))))))) (t [769537,0,1898497] 0))))))))))))))) (d (w 1602 (b (w 2808 (b (w 264 (b (d (b (t [704383] 0) (t [245731] 0))) (t [] 0))) (t [] 0))) (w 1920 (b (w 888 (b (t [0,48385] 0) (t [48385] 0))) (w 888 (b (t [0,89113] 12553) (t [89113,11893] 12553)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked4 :
    check factors [] chunkCert4 chunkX4 chunkY4 1759 = true := by
  decide +kernel
private theorem chunkKill4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX4 chunkY4 1759 → False := by
  apply sound C factors [] ?_ chunkCert4 chunkX4 chunkY4 1759 chunkChecked4
  intro X Y N hh
  simp at hh

private def chunkX5 : List ℕ := [2557,1279,991,607,31,19,11,3]
private def chunkY5 : List ℕ := [1213,619,439,379,151,127,109,61,43,37,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert5 : Certificate := (b (w 2814 (b u (w 264 (b u (d (w 3042 (b u (d (w 2058 (b (d (w 49266 (b (d (w 165186 (b u (w 96960 (b u (d (w 751158 (b (w 229836 (b u (d (w 135138 (b (t [29359897,226171297] 0) (t [226171297,62914081] 0)))))) (w 229836 (b (d (w 135138 (b (t [29359897,60751873,0,23154721,23154721] 0) (t [60751873,62914081,0,23154721,23154721] 0)))) (t [2164705,0,103840945,25319425,25319425] 0))))))))))) (d (w 165186 (b (t [0,0,1602241] 0) (t [1372405,1602241,0,1372405] 0))))))) (t [0,1988665,386425,386425] 0))))))))))) (w 2814 (b (w 264 (b u (d (w 3042 (b (d (d (w 34818 (b (t [0,42877] 0) (t [42877] 0))))) (t [0,93085,407905,93085] 0)))))) (w 264 (b (d (b (w 3042 (b u (d (d (w 34818 (b (t [0,0,1917061] 0) (t [608257,2991691,1917061,314821,314821] 0))))))) (w 3042 (b (d (d (w 34818 (b (t [0,42877,149605,1917061] 0) (t [42877,149605,0,1917061] 0))))) (t [242689,93085,0,407905,93085] 0))))) (t [104317,0,11233,104317] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked5 :
    check factors [] chunkCert5 chunkX5 chunkY5 5113 = true := by
  decide +kernel
private theorem chunkKill5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX5 chunkY5 5113 → False := by
  apply sound C factors [] ?_ chunkCert5 chunkX5 chunkY5 5113 chunkChecked5
  intro X Y N hh
  simp at hh

private def chunkX6 : List ℕ := [4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,11,3]
private def chunkY6 : List ℕ := [5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert6 : Certificate := (b (d (w 3540930 (b (w 16771104 (b u (w 5880 (b u (t [] 0))))) (w 16771104 (b (w 5880 (b (t [1040179177] 0) (t [] 0))) (t [0,5881] 0)))))) (d (w 426978 (b (w 2586720 (b (w 527232 (b (w 16776984 (b (d (d (d (d (d (w 30 (b (d (w 16962 (b u (d (w 4025007618 (b (t [257919222241] 0) (t [0,0,24959924737] 0))))))) (d (w 16962 (b (t [0,0,0,6172491265] 0) (t [0,0,6172491265] 0))))))))))) (t [] 0))) (t [0,0,16776985] 0))) (w 527232 (b (w 16771104 (b (w 5880 (b (t [1040179177,0,0,813566155,128748937,128748937] 0) (t [0,0,813566155,0,128748937,128748937] 0))) (t [0,813572035,5881,128754817,0,128754817] 0))) (w 15728610 (b (w 1042494 (b (t [0,0,0,5881] 0) (t [0,0,5881] 0))) (t [814614529,1048375,0,129797311,1042495,129797311] 0))))))) (w 2586720 (b (w 527232 (b (t [721418869,0,16776985,0,619184161] 0) (t [0,16776985,0,0,619184161] 0))) (w 527232 (b (w 16771104 (b (w 5880 (b (c [22237524,55836936,72335880,128748936,226492680,602407176] 704637506 0) (t [0,704641885,0,22237525,72335881,22237525,22237525] 0))) (c [5880,22243404,55842816,72341760,128754816,226498560,602413056] 602413057 0))) (w 15728610 (b (t [0,1048375,0,1042495,603455551] 0) (c [1042494,1048374,23285898,56885310,73384254,129797310,227541054] 227541055 0)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked6 :
    check factors [] chunkCert6 chunkX6 chunkY6 6618127 = true := by
  decide +kernel
private theorem chunkKill6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX6 chunkY6 6618127 → False := by
  apply sound C factors [] ?_ chunkCert6 chunkX6 chunkY6 6618127 chunkChecked6
  intro X Y N hh
  simp at hh

private def chunkX7 : List ℕ := [131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,11,3]
private def chunkY7 : List ℕ := [349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert7 : Certificate := (b (w 196476 (b u (w 327810 (b u (w 605958 (b u (w 145200 (b u (d (w 594810 (b (w 618912 (b (d (w 7150818 (b u (w 16771104 (b u (w 5880 (b u (w 4951296 (b u (t [0,0,1437886729,0,0,699692041] 0)))))))))) (w 773760 (b (d (w 5603298 (b u (w 16771104 (b (w 5880 (b u (t [0,0,0,0,0,602407177] 0))) (w 5880 (b (t [1040179177,0,0,0,0,602407177] 0) (t [0,0,0,0,0,602407177] 0)))))))) (w 1031184 hole))))) (w 618912 (b (d (w 7150818 (b (t [721418869,21728281,50331169,0,16771105] 0) (t [21728281,0,50331169,0,16771105] 0)))) (w 773760 (b (t [0,11190241,61521409,0,27961345] 0) (w 1031184 (b (t [0,10159057,60490225,0,26930161] 0) (w 1508274 (b (w 5536830 (b (w 2589570 (b (t [0,0,524383,0,17295487] 0) (t [0,0,524383,0,17295487] 0))) (t [2589571,3113953,0,19885057,622298113] 0))) (w 5536830 (b (w 2586720 (b (t [0,0,527233,50858401] 0) (t [830870371,527233,50858401,146053153,17298337,16255843] 0))) (c [2586720,3113952,18842562,19885056,42128460,53445120,75727872] 75727873 0)))))))))))))))))))))) (w 196476 (b (d (d (w 1311222 (b (c [618912,29359896,158108832] 255850530 0) (c [618912,3932130,62914080,158108832] 255850530 0))))) (d (w 213006 (b (t [0,2539741,0,31893757] 0) (w 145200 (b (t [0,2394541,14450221,3013453,3013453] 0) (t [2394541,53991961,14450221,3013453,3013453,3787213] 0)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked7 :
    check factors [(chunkX6,chunkY6,6618127)] chunkCert7 chunkX7 chunkY7 524287 = true := by
  decide +kernel
private theorem chunkKill7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX7 chunkY7 524287 → False := by
  apply sound C factors [(chunkX6,chunkY6,6618127)] ?_ chunkCert7 chunkX7 chunkY7 524287 chunkChecked7
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill6 C

private def chunkX8 : List ℕ := [8191,5113,2557,1279,1213,607,31,19,11,3]
private def chunkY8 : List ℕ := [3967,991,619,439,379,151,127,109,61,43,37,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert8 : Certificate := (b (d (w 8142 (b (w 22584 (b u (d (w 4098 (b (w 122880 (b u (w 46872 (b u (w 48360 (b u (w 175104 hole))))))) (w 122880 (b (d (b (w 16386 (b (w 196476 (b (w 327810 (b u (t [0,15728611] 0))) (w 327810 (b (w 751158 (b (t [0,0,0,31748557] 0) (t [44337481,0,0,31748557,11863501,11863501] 0))) (c [751158,12614658,15728610] 22020032 0))))) (w 196476 (b (t [] 0) (t [0,1078969,32827525,12942469,1078969] 0))))) (w 16386 (b (w 196476 (b (t [0,327811,7405669] 0) (c [327810,1078968,7405668,12942468] 15136022 0))) (c [196476,1275444,7602144] 11010026 0))))) (w 46872 (b (w 223464 (b (w 196476 (b (t [0,327811,1685821] 0) (c [327810,1078968,1685820] 15136022 0))) (c [196476,1275444,1882296] 11010026 0))) (w 48360 (b (t [] 0) (c [371580,1305348,1450548,4464000,5237760] 5237761 0)))))))))))) (w 22584 (b (d (w 4098 (b (t [4063201,0,589693,0,0,589693] 0) (t [0,589693,0,0,589693] 0)))) (d (w 4098 (b (w 122880 (b (t [253951,3940321,466813,10217473,13409281,466813] 0) (t [3940321,466813,10217473,46873,46873,95233] 0))) (t [589693,0,169753,122881,218113] 0))))))))) (d (w 8142 (b (w 22584 (b (t [0,1736245,198625] 0) (t [1736245,198625,237337,190465,285697] 0))) (t [221209,0,259921,22585,308281] 0)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked8 :
    check factors [(chunkX7,chunkY7,524287)] chunkCert8 chunkX8 chunkY8 16381 = true := by
  decide +kernel
private theorem chunkKill8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX8 chunkY8 16381 → False := by
  apply sound C factors [(chunkX7,chunkY7,524287)] ?_ chunkCert8 chunkX8 chunkY8 16381 chunkChecked8
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill7 C

private def chunkX9 : List ℕ := [1213,607,31,19,11,3]
private def chunkY9 : List ℕ := [991,619,439,379,151,127,109,61,43,37,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert9 : Certificate := (b (d (b (w 1410 (b (w 1146 (b u (w 2820 (b (w 258 (b u (d (d (w 30702 (b (w 49044 (b (w 18564 (b (d (d (w 6 (b (d (b u (t [15728611,3145699] 0))) (t [3669985] 0))))) (t [] 0))) (w 18564 (b (t [4063201,0,7069441] 0) (t [0,7069441] 0))))) (w 49044 (b (t [0,902917] 0) (t [236545,0,0,236545] 0))))))))) (w 258 (b (d (b u (d (d (w 46986 (b (w 14436 (b (w 4128 (b (t [4063201,0,0,131041] 0) (t [0,0,131041] 0))) (t [0,135169,1904161] 0))) (w 14436 (b (t [0,135169,7073569] 0) (t [135169,1904161,7073569] 0))))))))) (t [118753,104317,0,104317] 0))))))) (w 1146 (b (w 3078 (b (d hole) (t [32713,292633,55297] 0))) (t [107395,295711,58375] 0))))) (w 1410 (b (d (b (t [55531,32995] 0) (t [119011,32995] 0))) (t [36961,0,59521] 0))))) (w 480 (b (d (b (w 450 (b (d (b (t [55531,104611] 0) (t [119011,104611] 0))) (t [108577,0,59521] 0))) (t [10555,0,451] 0))) (t [95281,2209,5281] 3361))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked9 :
    check factors [(chunkX8,chunkY8,16381)] chunkCert9 chunkX9 chunkY9 1279 = true := by
  decide +kernel
private theorem chunkKill9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX9 chunkY9 1279 → False := by
  apply sound C factors [(chunkX8,chunkY8,16381)] ?_ chunkCert9 chunkX9 chunkY9 1279 chunkChecked9
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill8 C

private def chunkX10 : List ℕ := [31,19,11,3]
private def chunkY10 : List ℕ := [379,151,127,109,61,43,37,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert10 : Certificate := (b (w 168 hole) (w 168 (b (w 12 (b (w 594 (b u (w 24 (b u (d (d (t [7,14479] 0))))))) (w 372 (b (w 222 (b (w 66 (b u (w 480 hole))) (w 66 (b (d (b (d hole) (d (w 2814 (b (t [0,33001,11497] 0) (t [33001,0,11497] 0)))))) (w 480 (b (d (b (d (w 894 (b (t [0,104617,11497] 0) (t [104617,0,11497] 0)))) (t [10555,4411,15907] 0))) (t [6169,17665,5281] 3361))))))) (w 222 (b (w 66 hole) (w 66 (b (d (b (w 1410 (b (w 1146 (b (t [35791,2821,14311] 0) (t [2821,107395,14311] 0))) (t [1147,15457,33667] 0))) (t [38371,16867,1411] 0))) (t [18145,2689,481] 3841))))))))) (w 12 (b (d (b (d (b (c [870,51030] 51932 0) (t [0,871,871] 0))) (t [3715,2107,2107] 0))) (w 372 (b (w 288 (b (c [1278,2064,6648] 26858 0) (t [6649,811,481] 3841))) (w 288 (b (t [1279,2689,2065,2065] 0) (t [2689,811,481] 3841))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked10 :
    check factors [(chunkX3,chunkY3,607),(chunkX4,chunkY4,1759),(chunkX5,chunkY5,5113),(chunkX9,chunkY9,1279)] chunkCert10 chunkX10 chunkY10 439 = true := by
  decide +kernel
private theorem chunkKill10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX10 chunkY10 439 → False := by
  apply sound C factors [(chunkX3,chunkY3,607),(chunkX4,chunkY4,1759),(chunkX5,chunkY5,5113),(chunkX9,chunkY9,1279)] ?_ chunkCert10 chunkX10 chunkY10 439 chunkChecked10
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill3 C
  · exact chunkKill4 C
  · exact chunkKill5 C
  · exact chunkKill9 C

private def chunkX11 : List ℕ := [127,37,19,11,3]
private def chunkY11 : List ℕ := [739,439,109,73,43,31,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert11 : Certificate := (b (w 348 (b u (w 930 (b (d (b u (w 3078 (b u (w 1206 (b (d (b u (d (d (w 37338 (b (w 18564 (b u (t [0,4680193] 0))) (w 18564 (b (t [4063201,4680193,7069441] 0) (t [4680193,7069441] 0))))))))) (c [28194,103110] 197336 0))))))) (d (w 3078 (b (w 1206 (b (w 6984 (b (t [704383,2413,24547] 0) (t [2413,245731,24547] 0))) (t [6985,31531,28195,28195] 0))) (t [32737,1207,1207] 0)))))))) (w 348 (b (w 912 (b (w 714 (b u (w 1824 (b (w 3114 (b u (t [] 0))) (t [] 0))))) (w 714 (b (w 1866 (b (w 3072 (b (d (b u (t [245731] 0))) (t [] 0))) (w 3072 (b (w 1968 (b (t [0,6223] 0) (w 6222 (b (t [311239,1024579,24259] 4099) (t [147439,1024579,24259] 4099))))) (t [0,1969] 12289))))) (w 1866 (b (t [] 0) (t [0,5041] 15361))))))) (w 132 (b (d (b (d (w 1158 (b (w 1206 (b (w 6984 (b (t [0,2413,96163] 0) (t [2413,245731,96163] 0))) (t [6985,103147,28195,28195] 0))) (c [1206,29400,104352] 104353 0)))) (c [5880,10554,34074] 34075 0))) (w 780 (b (t [2539] 0) (d (w 42 (b (t [0,4279,4279] 0) (t [4279,4279,1921] 15361)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked11 :
    check factors [] chunkCert11 chunkX11 chunkY11 1279 = true := by
  decide +kernel
private theorem chunkKill11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX11 chunkY11 1279 → False := by
  apply sound C factors [] ?_ chunkCert11 chunkX11 chunkY11 1279 chunkChecked11
  intro X Y N hh
  simp at hh

private def chunkX12 : List ℕ := [19,11,3]
private def chunkY12 : List ℕ := [31,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert12 : Certificate := (b (w 6 (b u (w 30 (b u (w 36 (b (w 18 (b u (d (d (d (d (d (d (w 126 (b u (d (d (w 23046 (b u (d (w 19458 (b u (d (w 254082 (b (w 8064 (b u (t [] 0))) (w 8064 (b (d (b (t [] 0) (t [15728611] 0))) (t [] 0))))))))))))))))))))))) (w 18 (b (d (w 186 (b u (w 300 (b u (w 540 hole)))))) (t [613,313] 1153))))))))) (w 6 (b (d (w 42 (b (w 24 (b u (d (w 78 (b (d (b (t [23467,0,4747] 0) (t [0,0,4747] 0))) (w 228 (b (w 252 (b (w 354 (b (t [0,5659] 0) (t [5659,18211] 0))) (w 354 (b (w 66 (b (t [1279,0,0,4225] 0) (t [0,1261,4225] 3841))) (t [18211,1327,4291] 67))))) (w 252 (b (t [6013] 0) (t [1681,4645,5221] 421)))))))))) (w 24 (b (t [2869,709] 1129) (t [709,229] 1129)))))) (d (w 24 (b (w 18 (b (t [0,0,25] 0) (t [0,25] 0))) (t [43,331] 1171)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked12 :
    check factors [(chunkX11,chunkY11,1279)] chunkCert12 chunkX12 chunkY12 37 = true := by
  decide +kernel
private theorem chunkKill12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX12 chunkY12 37 → False := by
  apply sound C factors [(chunkX11,chunkY11,1279)] ?_ chunkCert12 chunkX12 chunkY12 37 chunkChecked12
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill11 C

private def chunkX13 : List ℕ := [262111,131071,12703,8191,1951,397,199,127,61,43,31,11,3]
private def chunkY13 : List ℕ := [249727,16381,15607,5503,487,19,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert13 : Certificate := (b (w 66 (b u (w 174720 (b u (d (d (w 1199622 (b (w 198624 (b (t [29359897,0,0,13285057,6989857,6989857] 0) (t [0,0,29097763,13285057,6989857,6989857] 0))) (w 198624 (b (c [3734592,6544032,6989856,13285056,29359896,202305696] 202305697 0) (t [0,29097763,13285057,3734593,3734593,6544033] 0))))))))))) (w 66 (b (w 174720 (b u (w 349566 (b (d (w 1898502 (b u (w 198624 (b u (w 3734592 (b (d (w 1621602 (b u (d (w 32149698 (b u (w 23057832 (b u (c [2057311320,2637362688] 5680469529 0))))))))) (w 2809440 (b (d (w 11815428 (b (t [] 0) (d (w 524286 (b (c [139391616,469758456,2080369152,2660420610,4194304512] 4227826113 0) (t [2660420611,2080369153,0,0,139391617,139391617] 0))))))) (w 445824 (b (d (b u (d (w 22371846 (b (t [469758457,0,2080369153,955648771,0,188613121] 0) (t [0,2080369153,955648771,0,0,188613121] 0)))))) (w 6295200 (b (w 15812706 (b (t [0,0,0,989465089,222429439] 0) (t [0,0,989465089,33816319,222429439] 0))) (w 15812706 (b (t [0,0,56874151,0,222429439,56874151] 0) (t [0,56874151,33816319,173207935,222429439,173207935,56874151] 0)))))))))))))))) (d (w 1898502 (b (w 198624 (b (c [6989856,12582912,13285056,29359896,85971912,202305696] 264239073 0) (t [0,12582913,85971913,29097763,13285057,6989857,6989857] 0))) (w 198624 (b (w 3734592 (b (t [0,25625305,8848321,82237321,9550465,9550465] 0) (c [2809440,3255264,8848320,9550464,25625304,82237320,198571104] 198571105 0))) (t [12582913,85971913,29097763,13285057,3734593,3734593,6544033] 0)))))))))) (w 174720 (b (t [21669217,0,3495265,0,3296641] 0) (t [0,3495265,16780321,3296641,7229857,10039297] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked13 :
    check factors [] chunkCert13 chunkX13 chunkY13 524221 = true := by
  decide +kernel
private theorem chunkKill13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX13 chunkY13 524221 → False := by
  apply sound C factors [] ?_ chunkCert13 chunkX13 chunkY13 524221 chunkChecked13
  intro X Y N hh
  simp at hh

private def chunkX14 : List ℕ := [12703,8191,1951,397,199,127,61,43,31,11,3]
private def chunkY14 : List ℕ := [16381,15607,5503,487,19,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert14 : Certificate := (b (w 118656 (b (w 12384 (b u (d (w 66 (b (w 174720 (b u (w 349440 (b u (w 126 (b u (d (w 2097126 (b (c [6989856,12582912,13285056,29359896,40888992,123665952,202305696] 202305697 0) (t [12582913,123665953,29097763,13285057,40888993,6989857,6989857] 0)))))))))) (w 174720 (b (w 349440 (b (d (b u (d (w 486 (b (d (t [25165627,0,13979683,119471683] 0)) (t [0,18173953,123665953,62914081] 0)))))) (t [21319777,0,3145825] 0))) (c [349440,3495264,10485120,16780320,32593026] 44037441 0)))))))) (w 12384 (b (d hole) (d (w 66 (b (w 174720 (b (w 349440 (b (w 126 (b (w 1048320 (b (w 1898754 (b (t [0,0,0,18372577,198625] 0) (t [0,0,18372577,198625] 0))) (t [0,0,20271331,2097379,0,1898755] 0))) (t [1048321,21319651,15728611,3145699,0,2947075] 0))) (t [21319777,127,3145825,0,0,2947201] 0))) (w 349440 (b (w 126 (b (t [0,1048321,3145699,16430755,2947075,6880291,9689731] 0) (t [1048321,15728611,3145699,16430755,2947075,6880291,9689731] 0))) (t [127,3145825,16430881,44034817,2947201,6880417,9689857] 0))))) (c [174720,524160,3471360,3669984,7404576,10214016] 10214017 0)))))))) (w 118656 (b (w 12384 (b (d (b (w 66 (b (w 174720 (b (w 349566 (b (t [0,21319651] 0) (t [21319651,15728611] 0))) (t [349567,0,0,16780321,10485121,10485121] 0))) (c [174720,10659840,16955040] 33030081 0))) (w 66 (b (w 174720 (b (t [21669217,349567] 0) (t [349567,0,0,16780321,10485121,10485121] 0))) (t [0,0,16955041,174721,174721] 0))))) (c [436896,786336,10922016] 16512993 0))) (w 12384 (b (d (b (c [174786,3471426,7404642,10214082,10659906] 10659907 0) (t [0,16955107,3471427,174787,174787] 0))) (t [0,786337,3733537,436897,436897] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked14 :
    check factors [(chunkX13,chunkY13,524221)] chunkCert14 chunkX14 chunkY14 131071 = true := by
  decide +kernel
private theorem chunkKill14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX14 chunkY14 131071 → False := by
  apply sound C factors [(chunkX13,chunkY13,524221)] ?_ chunkCert14 chunkX14 chunkY14 131071 chunkChecked14
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill13 C

private def chunkX15 : List ℕ := [1951,397,199,127,61,43,31,11,3]
private def chunkY15 : List ℕ := [5503,487,19,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert15 : Certificate := (w 2688 (b (w 4512 (b (w 2904 (b u (w 774 (b u (d (d (d (w 30 hole)))))))) (w 2904 (b (w 774 (b u (d (w 1380 (b u (d (w 62790 (b (w 131040 (b (c [237312,262110,436896,1351296,3932160,10922016] 10922017 0) (t [3932161,237313,786337,1351297,436897,436897] 0))) (t [368353,131041,1482337,567937,567937] 0))))))))) (w 774 (b (d (w 1380 (b (d (b u (w 62790 (b u (w 118656 (b u (w 23400 (b u (w 251160 (b (d (b u (d (w 1898502 (b (t [0,12781537,13484545,29552641,62576737] 0) (t [12781537,13484545,29552641,3933217,3933217] 0)))))) (t [16955905,33024001,3471361,7404577] 0))))))))))) (d (w 62790 (c [118656,567936,1482336,3864576,7797792] 7797793 0)))))) (d (w 1380 (b (d (b (t [2116711,193831,181447] 0) (t [204847,193831,181447] 0))) (t [227971,215587,1579267,664867,664867] 0)))))))))) (w 4512 (b (w 2904 (b (t [483817,0,683401,683401] 0) (t [0,234121,683401,683401] 0))) (w 2904 (b (t [483817,18535,683401,18535] 0) (t [234121,18535,683401,18535] 0)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked15 :
    check factors [(chunkX14,chunkY14,131071)] chunkCert15 chunkX15 chunkY15 5503 = true := by
  decide +kernel
private theorem chunkKill15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX15 chunkY15 5503 → False := by
  apply sound C factors [(chunkX14,chunkY14,131071)] ?_ chunkCert15 chunkX15 chunkY15 5503 chunkChecked15
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill14 C

private def chunkX16 : List ℕ := [31,11,3]
private def chunkY16 : List ℕ := [19,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert16 : Certificate := (b (w 18 (b (d (w 6 (b (w 72 (b (d (b (w 90 (b u (d (d (w 6 (b (d (w 1602 (b (w 2688 (b u (w 4512 (b u (w 2904 (b u (t [0,234121] 0))))))) hole))) (d (w 1602 (b (w 2688 (b (w 4512 (b (w 2790 (b (t [0,0,889] 0) (t [0,889,0,0,15739] 0))) (t [3679,0,0,2791,2791] 0))) (t [0,4513,7303,7303] 0))) (c [7200,9990,15480,25728] 25729 0)))))))))) (w 90 (b (t [15097,5881,0,5017] 0) (t [5881,15007,1465,5017] 0))))) (d (w 90 (b (w 372 (b (t [6013,8881,1681] 421) (t [8881,1681,4645] 421))) (t [2053,1465,373] 793)))))) (w 72 (b (t [199,289,5305] 0) (t [289,661] 1081)))))) (d (w 6 (b (w 72 (b (t [199,7675,5305,793] 0) (t [2341,661,421] 1081))) (t [733,493] 73)))))) (w 18 (b (w 48 (b (t [2071,379] 1171) (w 18 (b (t [2413,361,313] 73) (t [361,313] 73))))) (w 48 (b (t [2071,511] 1171) (t [511,331] 91))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked16 :
    check factors [(chunkX15,chunkY15,5503)] chunkCert16 chunkX16 chunkY16 43 = true := by
  decide +kernel
private theorem chunkKill16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX16 chunkY16 43 → False := by
  apply sound C factors [(chunkX15,chunkY15,5503)] ?_ chunkCert16 chunkX16 chunkY16 43 chunkChecked16
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill15 C

private def chunkX17 : List ℕ := [216967,131071,15607,8191,1951,1279,733,367,61,37,31,23,19,3]
private def chunkY17 : List ℕ := [262111,40927,16381,2557,739,487,229,127,73,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert17 : Certificate := (b (w 24864 (b u (w 524160 (b u (d (w 522498 (b u (w 1574880 (b u (d (w 2089026 (b u (w 10475010 (b (d (w 22020990 (b u (w 3182208 (b u (t [0,0,1710285313] 0)))))) (d (w 22020990 (b (w 3182208 (b (t [469758457,0,1710285313] 0) (t [0,1710285313,268171267,2080096771,268171267] 0))) (t [0,1713467521,3182209,2083278979,271353475] 0)))))))))))))))))) (w 24864 (b (w 524160 (b u (w 126 (b u (d (w 522246 (b u (w 1574880 (b u (d (w 2089026 (b (w 6299616 (b u (w 4177950 (b (d (w 25198086 (b u (d (t [0,0,1643176963,2012988421,0,2012988421] 0))))) (t [0,0,0,46153219] 0))))) (w 6299616 (b (w 4175394 (b (t [0,0,0,46155775] 0) (t [0,0,46155775,0,0,314327041] 0))) (c [4175394,50331168,318502434] 1056962529 0))))))))))))))) (w 524160 (b (d (b (w 522498 (b (w 1574880 (b (d (d (d (w 6 (b u (d (w 16712178 (b u (t [0,0,0,1693573153] 0))))))))) (t [79626241,0,0,62914081] 0))) (w 1574880 (b (t [29359897,0,0,0,6283297] 0) (t [0,0,62914081,0,6283297] 0))))) (w 522498 (b (t [81201121,0,0,1574881] 0) (t [0,0,1574881,0,7858177] 0))))) (t [0,3145825,0,19904131,1570945] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked17 :
    check factors [] chunkCert17 chunkX17 chunkY17 499423 = true := by
  decide +kernel
private theorem chunkKill17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX17 chunkY17 499423 → False := by
  apply sound C factors [] ?_ chunkCert17 chunkX17 chunkY17 499423 chunkChecked17
  intro X Y N hh
  simp at hh

private def chunkX18 : List ℕ := [262111,131071,15607,8191,1951,1279,733,367,61,37,31,23,19,3]
private def chunkY18 : List ℕ := [499423,378583,216967,40927,16381,2557,739,487,229,127,73,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert18 : Certificate := (b (w 66 (b u (w 343584 (b u (d (w 883650 (b (w 852096 (b (w 722784 (b (d (d (d (w 6 (b (d (w 16712178 (b u (w 27267072 (b u (d (d (d (w 185032686 (b (t [0,703668001] 0) (t [0,703668001] 0))))))))))) (d (w 16712178 (b (t [2598435841,0,27267073] 0) (t [0,27267073] 0))))))))) (t [106893313,79626241,0,62914081] 0))) (t [80349025,0,722785,0,0,190363447] 0))) (w 852096 (b (w 722784 (b (t [29359897,106893313,0,0,6283297] 0) (t [106893313,0,62914081,0,6283297] 0))) (w 722784 (b (c [1863072,6283296,29359896] 264239073 0) (t [0,62914081,0,1863073,0,1863073] 0)))))))))))) (w 66 (b (w 343584 (b u (w 180702 (b u (d (w 522246 (b (w 852096 (b (w 722784 (b (d (d (w 102 (b u (w 16776984 (b (d (w 16712178 (b u (w 27267072 (b u (d (d (d (w 185032686 (b (t [0,703668001] 0) (t [0,703668001] 0))))))))))) (d (w 16712178 (b (t [2598435841,0,27267073] 0) (t [0,27267073] 0)))))))))) (t [106893313,79626241,12582913,0,62914081] 0))) (w 722784 (b (d (d (w 102 (b (c [2619030,16776984,67043328,177057750,293562240,367525920] 1056962529 0) (t [16776985,67043329,0,2619031,0,367525921,2619031] 0))))) (t [79626241,12582913,15201943,62914081,0,0,15201943] 0))))) (w 852096 (b (w 722784 (b (t [29359897,106893313,12582913,0,0,6283297] 0) (t [106893313,12582913,0,62914081,0,6283297] 0))) (w 722784 (b (w 1863072 (b (t [0,27496825,10719841,0,0,378245761] 0) (t [27496825,10719841,13338871,0,4420225,378245761,13338871] 0))) (t [12582913,15201943,62914081,0,1863073,0,1863073] 0)))))))))))) (w 343584 (b (t [6075097,0,3326401,0,1751521] 0) (t [18528343,3326401,0,1751521,2603617,2603617] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked18 :
    check factors [] chunkCert18 chunkX18 chunkY18 524221 = true := by
  decide +kernel
private theorem chunkKill18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX18 chunkY18 524221 → False := by
  apply sound C factors [] ?_ chunkCert18 chunkX18 chunkY18 524221 chunkChecked18
  intro X Y N hh
  simp at hh

private def chunkX19 : List ℕ := [2096893,1048447,867871,524287,499423,131071,15607,8191,1951,1279,733,367,61,37,31,23,19,3]
private def chunkY19 : List ℕ := [2619391,1048573,378583,262111,216967,40927,16381,2557,739,487,229,127,73,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert19 : Certificate := (b u (w 2748696 (b (w 3534600 (b u (w 6299616 (b u (d (w 30371778 (b (w 3182208 (b u (c [268171266] 4227826113 0))) (w 3182208 (b (t [469758457] 0) (t [0,0,0,0,268171267,268171267] 0)))))))))) (w 3534600 (b (w 6299616 (b (w 4177950 (b u (d (w 22015878 (b (w 3182208 (b u (d (d (d (d (w 703666206 (b (w 370083840 (b u (d (t [0,3887579011,0,0,0,64423985155] 0)))) (w 370083840 (b (t [0,6035062657,0,0,0,0,66571468801] 0) (t [6035062657,0,0,0,0,66571468801] 0))))))))))) (w 3182208 (b (d (d (d (w 6 (b u (d (w 703666194 (b (t [] 0) (t [] 0))))))))) (t [0,0,0,1710291457] 0)))))))) (w 4177950 (b (d (w 22015878 (b (w 3182208 (b u (t [0,0,0,1710291457] 0))) (w 3182208 (b (t [469758457,0,0,1710291457] 0) (t [0,0,1710291457] 0)))))) (t [0,0,0,0,42971011,46153219] 0))))) (w 6299616 (b (t [0,0,0,47148961,50331169,318502435] 0) (t [0,0,0,47148961,50331169,318502435] 0))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked19 :
    check factors [] chunkCert19 chunkX19 chunkY19 4194271 = true := by
  decide +kernel
private theorem chunkKill19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX19 chunkY19 4194271 → False := by
  apply sound C factors [] ?_ chunkCert19 chunkX19 chunkY19 4194271 chunkChecked19
  intro X Y N hh
  simp at hh

private def chunkX20 : List ℕ := [83820511,63926143,4194271,2619391,1048447,867871,524287,499423,131071,15607,8191,1951,1279,733,367,61,37,31,23,19,3]
private def chunkY20 : List ℕ := [33554167,16777183,6942967,2096893,1048573,378583,262111,216967,40927,16381,2557,739,487,229,127,73,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert20 : Certificate := (b (w 370083840 (b u (w 534772704 (b u (d (w 2818033602 (b (w 406331520 (b u (w 2140147584 (b u (d (d (d (w 51589841934 (b (w 15826944 (b (t [0,961938489337,0,0,549219753985] 0) (t [961938489337,0,0,549219753985] 0))) (t [0,0,549235580929,15826945,961952219395,961952219395] 0)))))))))) (w 406331520 (b (w 2140147584 (b u (d (t [0,0,665199575299,0,115979821315] 0)))) (w 2140147584 (b (t [0,0,0,126708846721,126693019777] 0) (t [0,0,0,126708846721,126693019777] 0)))))))))))) (w 370083840 (b (w 534772704 (b u (d (w 2818033602 (b (w 406331520 (b (w 2140147584 (b u (d (d (d (w 51605668878 (b u (d (d (w 136906137606 (b (t [0,0,0,0,0,13873773829153,13873773829153] 0) (t [0,0,0,0,0,13873773829153,13873773829153] 0)))))))))))) (w 2140147584 (b (d (d (d (w 51589841934 (b (t [961954316281,0,0,0,15826945] 0) (t [0,0,0,15826945,961952219395,0,961952219395] 0)))))) (t [0,0,0,126708846721,126693019777] 0))))) (w 406331520 (b (w 2140147584 (b (d (t [0,0,0,0,115979821315] 0)) (t [0,0,0,0,126708846721] 0))) (t [0,2140147585,0,128848994305,128833167361] 0)))))))) (w 534772704 (b (d (w 2818033602 (b (w 406331520 (b (d (w 4280295162 (b (t [0,0,0,115979821321] 0) (t [0,0,0,115979821321] 0)))) (t [0,12869172985,128848994305,128833167361] 0))) (w 406331520 (b (t [0,12869172985,0,128848994305] 0) (t [12869172985,0,128848994305,128833167361] 0)))))) (t [8046769057,5500289953,134755615777,5906621473] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked20 :
    check factors [] chunkCert20 chunkX20 chunkY20 1777399807 = true := by
  decide +kernel
private theorem chunkKill20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX20 chunkY20 1777399807 → False := by
  apply sound C factors [] ?_ chunkCert20 chunkX20 chunkY20 1777399807 chunkChecked20
  intro X Y N hh
  simp at hh

private def chunkX21 : List ℕ := [1048573,867871,524287,499423,131071,15607,8191,1951,1279,733,367,61,37,31,23,19,3]
private def chunkY21 : List ℕ := [1048447,378583,262111,216967,40927,16381,2557,739,487,229,127,73,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert21 : Certificate := (b (w 1574880 (b (w 2748696 (b u (d (d (w 5782302 (b u (w 30371976 (b (w 19894368 (b (d (d (d (d (w 436271646 (b (w 370077696 (b u (w 6144 (b u (w 534772704 (b u (d (w 2818033602 (b (w 2546479104 (b (t [0,0,0,126708846721] 0) (t [0,0,0,126708846721] 0))) (t [0,2546479105,0,129255325825] 0)))))))))) (w 370077696 (b (w 6144 (b u (w 534772704 (b u (d (w 2818033602 (b (t [0,0,2546479105,129255325825] 0) (t [0,2546479105,0,129255325825] 0)))))))) (w 6144 (b (w 534772704 (b u (d (w 2818033602 (b (t [0,0,2546479105,129255325825] 0) (t [0,2546479105,0,129255325825] 0)))))) (w 534772704 (b (t [18775794457,5500289953,134755615777] 0) (t [8046769057,5500289953,134755615777] 0))))))))))))) (t [0,0,0,2063656993,1693579297] 0))) (t [0,19894369,2083551361,1713473665] 0))))))))) (w 2748696 (b (t [0,76877545,0,56983177,60165385] 0) (t [76877545,0,0,56983177,60165385] 0))))) (w 1574880 (b (w 2748696 (b (w 3534600 (b (d (b (t [0,0,12599035,0,42971011] 0) (t [0,0,12599035,0,42971011] 0))) (c [10475010,23076600,53448576] 660086721 0))) (t [26611201,0,0,56983177,14009611,3534601] 0))) (t [0,2748697,59731873,62914081,16758307,6283297] 0))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked21 :
    check factors [] chunkCert21 chunkX21 chunkY21 2619391 = true := by
  decide +kernel
private theorem chunkKill21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX21 chunkY21 2619391 → False := by
  apply sound C factors [] ?_ chunkCert21 chunkX21 chunkY21 2619391 chunkChecked21
  intro X Y N hh
  simp at hh

private def chunkX22 : List ℕ := [867871,524287,499423,131071,15607,8191,1951,1279,733,367,61,37,31,23,19,3]
private def chunkY22 : List ℕ := [378583,262111,216967,40927,16381,2557,739,487,229,127,73,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert22 : Certificate := (b (w 126 (b u (w 1048320 (b (w 522498 (b u (w 1574880 hole))) (w 522498 (b (w 1574880 (b (w 2748696 (b u (d (w 2891250 (b u (w 16776984 (b u (w 30371976 (b (w 19894368 (b (d (d (d (d (w 436271646 hole))))) (t [0,0,0,0,1693579297] 0))) (t [0,19894369,0,1713473665] 0)))))))))) (w 2748696 (b (d (w 2891250 (b (d (w 30371778 (b (w 3182208 (b (t [469758457,0,0,0,16712161] 0) (t [0,0,0,16712161] 0))) (t [0,0,19894369,0,0,3182209] 0)))) (t [0,67043329,0,0,47148961,50331169] 0)))) (t [76877545,0,0,9834217,56983177,60165385] 0))))) (w 1574880 (b (w 2748696 (b (w 3534600 (b (w 6299616 (b (w 4177950 (b (w 12599034 (b (w 30371976 (b (t [0,1009807201] 0) (t [1009807201] 0))) (t [0,0,0,0,0,30371977] 0))) (t [0,0,0,12599035,0,42971011] 0))) (w 4177950 (b (t [0,0,12599035,0,0,42971011] 0) (t [0,0,12599035,0,0,42971011] 0))))) (t [0,23076601,0,6299617,53448577] 0))) (w 3534600 (t [23076601,0,0,6299617,53448577,1] 0)))) (w 2748696 (b (t [0,0,9834217,56983177,60165385,3534601] 0) (t [0,0,9834217,56983177,60165385,3534601] 0))))))))))) (w 126 (b (d (w 522246 hole)) (d (w 522246 (b (t [81201121,4323577,14157793,61306753,1574881] 0) (t [4323577,14157793,61306753,1574881,18333187,7858177] 0)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked22 :
    check factors [(chunkX19,chunkY19,4194271),(chunkX20,chunkY20,1777399807),(chunkX21,chunkY21,2619391)] chunkCert22 chunkX22 chunkY22 1048447 = true := by
  decide +kernel
private theorem chunkKill22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX22 chunkY22 1048447 → False := by
  apply sound C factors [(chunkX19,chunkY19,4194271),(chunkX20,chunkY20,1777399807),(chunkX21,chunkY21,2619391)] ?_ chunkCert22 chunkX22 chunkY22 1048447 chunkChecked22
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill19 C
  · exact chunkKill20 C
  · exact chunkKill21 C

private def chunkX23 : List ℕ := [2096893,1048573,1048447,524287,499423,131071,15607,8191,1951,1279,733,367,61,37,31,23,19,3]
private def chunkY23 : List ℕ := [867871,378583,262111,216967,40927,16381,2557,739,487,229,127,73,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert23 : Certificate := (b u (w 852096 (b (w 722784 (b u (d (w 2089026 (b u (d (d (w 22015878 (b (t [0,47161441,0,2083551361,3182209,271353475] 0) (t [47161441,0,2083551361,0,3182209,271353475] 0)))))))))) (w 722784 (b (w 1863072 (b u (w 4420224 (b (d (b u (w 12599034 (b (w 30371976 (b u (d (w 19976922 (b u (d (w 14719194 (b (w 73925496 (b (d (w 305127138 (b u (d (w 16962 (b (t [] 0) (t [] 0))))))) (w 347851014 (b (w 341579226 (b (d (w 16962 (b (t [] 0) (t [] 0)))) (t [] 0))) (t [0,341579227,0,11564026435,0,11564026435] 0))))) (w 73925496 (b (d (w 305127138 (b (t [0,0,0,38649807649,1073744161,8387335969,3892308385] 0) (t [0,0,0,38649807649,1073744161,8387335969,3892308385] 0)))) (w 347851014 (b (t [0,341579227,0,38991386875,1415323387,4233887611] 0) (t [341579227,0,11564026435,1415323387,8728915195,2822649595,2822649595] 0))))))))))))) (w 30371976 (b (c [246451464,320376960,2083551360,3490877568] 4027347009 0) (c [83903064,246451464,320376960,668227974,2083551360,3490877568] 4027347009 0))))))) (t [23076601,0,299900041,53448577,0,373825537,137351641] 0))))) (w 1863072 (b (t [0,0,0,57868801,61051009,378245761] 0) (t [0,304320265,57868801,61051009,4420225,378245761,141771865] 0))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked23 :
    check factors [] chunkCert23 chunkX23 chunkY23 2619391 = true := by
  decide +kernel
private theorem chunkKill23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX23 chunkY23 2619391 → False := by
  apply sound C factors [] ?_ chunkCert23 chunkX23 chunkY23 2619391 chunkChecked23
  intro X Y N hh
  simp at hh

private def chunkX24 : List ℕ := [131071,15607,8191,1951,1279,733,367,61,37,31,23,19,3]
private def chunkY24 : List ℕ := [378583,262111,216967,40927,16381,2557,739,487,229,127,73,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert24 : Certificate := (b (w 24864 (b (w 343584 (b (w 180576 hole) (w 180576 (b (w 126 (b (w 1048320 (b (w 522498 hole) (w 522498 (b (w 852096 (b (w 722784 (b u (t [106893313,79626241,0,0,59731873,62914081] 0))) (w 722784 (b (t [29359897,79626241,0,73390807,59731873,0,73390807] 0) (t [79626241,0,73390807,59731873,62914081,0,73390807] 0))))) (w 852096 (b (w 722784 (b (t [29359897,106893313,0,0,59731873,6283297] 0) (t [106893313,0,0,59731873,62914081,6283297] 0))) (w 722784 (b (w 1863072 (b (t [0,27496825,0,0,57868801,378245761] 0) (t [27496825,304320265,71527735,57868801,4420225,378245761,71527735] 0))) (t [0,73390807,59731873,62914081,1863073,0,1863073] 0))))))))) (w 1048320 (b (w 522498 (b (w 852096 (b (w 722784 (b (t [29359897,106893313,79626241,0,12582913,59731873] 0) (t [106893313,79626241,0,12582913,59731873,62914081] 0))) (t [80349025,0,13305697,60454657,722785,0,144357721] 0))) (w 852096 (b (t [107616097,0,13305697,60454657,722785,7006081] 0) (t [0,13305697,60454657,722785,2585857,0,2585857] 0))))) (w 522498 (b (c [852096,1574880,14157792,61306752,64488960,74965686,81201120] 81201121 0) (c [852096,1574880,3437952,7858176,14157792,61306752,64488960] 64488961 0))))))) (w 126 (b (d (w 522246 (b (c [852096,1574880,61306752,64488960,81201120,145209816,152550912] 152550913 0) (c [852096,1574880,3437952,7858176,18333186,61306752,64488960] 64488961 0)))) (t [15728611,62877571,3145699,19904005,1570819,2422915,2422915] 0))))))) (w 343584 (b (t [6075097,0,3326401,180577,1751521] 0) (t [0,3326401,180577,1751521,2603617,2603617] 0))))) (w 24864 (b (w 343584 (b (w 180576 (b (w 126 (b (w 1048320 (b (w 522498 (b (t [81201121,0,0,4323577,1574881] 0) (t [0,0,4323577,1574881,0,7858177] 0))) (t [0,0,4846075,2097379,0,522499] 0))) (t [1048321,5894395,15728611,3145699,0,1570819] 0))) (t [5894521,127,3145825,0,19904131,1570945] 0))) (w 180576 (b (w 126 (b (w 1048320 (b (w 522498 (b (t [81201121,0,0,1574881,0,852097,852097] 0) (t [0,0,1574881,0,3437953,852097,852097] 0))) (t [0,75488185,2097379,0,522499,1374595,1374595] 0))) (t [1048321,15728611,3145699,0,1570819,2422915,2422915] 0))) (t [127,3145825,0,19904131,1570945,2423041,2423041] 0))))) (c [343584,524160,2095104,2947200,3669984,5533056] 5533057 0))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked24 :
    check factors [(chunkX22,chunkY22,1048447),(chunkX23,chunkY23,2619391)] chunkCert24 chunkX24 chunkY24 499423 = true := by
  decide +kernel
private theorem chunkKill24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX24 chunkY24 499423 → False := by
  apply sound C factors [(chunkX22,chunkY22,1048447),(chunkX23,chunkY23,2619391)] ?_ chunkCert24 chunkX24 chunkY24 499423 chunkChecked24
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill22 C
  · exact chunkKill23 C

private def chunkX25 : List ℕ := [131071,15607,8191,1951,1279,733,367,61,37,31,23,19,3]
private def chunkY25 : List ℕ := [216967,40927,16381,2557,739,487,229,127,73,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert25 : Certificate := (b (w 116472 (b (w 120840 (b u (w 24798 (b u (w 66 (b u (d (d (w 2097126 (b u (t [0,0,62914081] 0))))))))))) (w 120840 (b (w 24798 (b u (w 66 (b u (w 343584 (b u (d (w 883650 (b (w 852096 (b (w 722784 (b u (t [106893313,79626241,59731873,0,62914081] 0))) (w 722784 (b (d (d (w 2619132 (b (t [0,14157955,64424299,44529931,364906891] 0) (t [14157955,64424299,44529931,290943211,364906891,128432995] 0))))) (t [79626241,59731873,15201943,62914081,0,15201943] 0))))) (w 852096 (b (w 722784 (b (t [29359897,106893313,59731873,0,6283297] 0) (t [106893313,59731873,0,62914081,6283297] 0))) (w 722784 (b (w 1863072 (b (t [0,27496825,57868801,0,378245761] 0) (t [27496825,57868801,13338871,4420225,378245761,13338871] 0))) (t [59731873,15201943,62914081,1863073,0,1863073] 0)))))))))))))) (w 24798 hole))))) (w 116472 (b (w 120840 (b (w 24864 (b (w 524160 (b u (w 126 (b u (d (w 2097126 (b u (d (d (w 102 (b (d (w 30371778 (b (w 3182208 (b (t [469758457,0,0,0,0,317194753] 0) (t [0,0,0,2080096771,2080096771,317194753] 0))) (t [0,668227975,0,3182209,2083278979,320376961] 0)))) (t [0,47148961,0,50331169,0,367525921] 0)))))))))))) (w 524160 (b (d (b (t [0,61829251,0,2097379] 0) (t [0,61829251,0,2097379] 0))) (t [62877697,0,3145825] 0))))) (w 24864 (b (w 524160 (b (w 126 (b (w 1048320 (b u (d (w 486 (b u (t [0,0,0,62914081] 0)))))) (w 1048320 (b (t [0,14680291,0,2097379] 0) (t [0,14680291,0,2097379] 0))))) (w 126 (b (t [0,0,3145699] 0) (t [15728611,0,3145699] 0))))) (t [0,3669985,0,524161] 0))))) (w 120840 hole))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked25 :
    check factors [(chunkX18,chunkY18,524221),(chunkX24,chunkY24,499423)] chunkCert25 chunkX25 chunkY25 262111 = true := by
  decide +kernel
private theorem chunkKill25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX25 chunkY25 262111 → False := by
  apply sound C factors [(chunkX18,chunkY18,524221),(chunkX24,chunkY24,499423)] ?_ chunkCert25 chunkX25 chunkY25 262111 chunkChecked25
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill18 C
  · exact chunkKill24 C

private def chunkX26 : List ℕ := [15607,8191,1951,1279,733,367,61,37,31,23,19,3]
private def chunkY26 : List ℕ := [131071,40927,16381,2557,739,487,229,127,73,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert26 : Certificate := (b (w 45144 (b (w 237312 (b (w 24798 (b (w 66 (b (d (b u (d (w 522246 (b u (d (d (w 6 (b u (w 6299616 (b u (t [0,0,47148961] 0)))))))))))) (t [0,0,0,2095105] 0))) (w 66 (b (d (b (t [0,62877571,0,0,1570819] 0) (t [15728611,62877571,0,0,1570819] 0))) (t [0,0,0,2095105] 0))))) (w 24798 (b (w 66 (b (d (b (t [0,0,0,0,1570819] 0) (t [15728611,0,0,0,1570819] 0))) (t [0,0,0,2095105] 0))) (t [0,0,0,2095171] 0))))) (w 237312 (b (t [0,0,549025,2119969] 0) (t [0,0,549025,2119969] 0))))) (w 45144 (b (w 116472 (b (w 120840 (b (w 24798 (b (w 66 (b (d (b (t [0,0,62877571] 0) (t [15728611,0,62877571] 0))) (t [] 0))) (t [] 0))) (t [0,24799] 0))) (w 120840 (b (w 24798 (b (w 66 (b (w 343584 (b (t [6075097,180703,0,0,1751521] 0) (t [180703,0,0,1751521,2603617,2603617] 0))) (t [0,0,2095105,343585,343585] 0))) (c [343650,2095170,2947266,5533122,9953346] 9953347 0))) (w 24798 (b (c [343650,2095170,2947266,5533122,9953346] 9953347 0) (t [18871993,0,2095171,343651,343651] 0))))))) (w 116472 (b (t [0,120841,669865] 0) (c [120840,489288,669864,2240808,3092904] 3092905 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked26 :
    check factors [] chunkCert26 chunkX26 chunkY26 216967 = true := by
  decide +kernel
private theorem chunkKill26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX26 chunkY26 216967 → False := by
  apply sound C factors [] ?_ chunkCert26 chunkX26 chunkY26 216967 chunkChecked26
  intro X Y N hh
  simp at hh

private def chunkX27 : List ℕ := [8191,1951,1279,733,367,61,37,31,23,19,3]
private def chunkY27 : List ℕ := [15607,2557,739,487,229,127,73,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert27 : Certificate := (b (d (w 8166 (b u (d (w 49218 (b (w 85896 (b (w 32760 (b (d (w 24834 (b u (d (d (w 522246 (b (t [81201121,125240833,0,1574881,30928897] 0) (t [125240833,0,1574881,30928897,7858177] 0)))))))) (d (w 24834 (b (d (b (t [0,0,3145699,32499715,2947075,1570819] 0) (t [15728611,0,3145699,32499715,2947075,1570819] 0))) (t [0,3669985,33024001,3471361,2095105] 0)))))) (w 32760 (b (w 128856 (b (w 145704 (b (d (b (d (w 2097126 (b u (t [0,0,123665953,62914081,29354017] 0)))) (t [15728611,0,0,3145699,32499715] 0))) (t [0,0,3669985,33024001] 0))) (w 145704 (b (w 343584 (b (w 180702 (b (t [0,5894395,0,3145699,32499715,1570819] 0) (t [5894395,15728611,0,3145699,32499715,1570819] 0))) (w 180702 (b (t [0,0,3145699,32499715,1570819,2422915,2422915] 0) (t [15728611,0,3145699,32499715,1570819,2422915,2422915] 0))))) (c [343584,2095104,2947200,3669984,5533056,9953280] 9953281 0))))) (w 128856 (b (t [0,3815689,0,3617065] 0) (c [489288,2240808,3092904,3617064,3815688,5678760] 5678761 0))))))) (w 85896 (b (w 32760 (b (t [0,0,0,2369665] 0) (t [0,0,3745921,2369665] 0))) (w 32760 (b (c [128856,618144,2369664,3221760,5807616] 5807617 0) (t [0,3745921,128857,618145,128857] 0))))))))))) (d (w 8166 (b (d (b (w 49218 (b (c [85896,118656,131040,736800,917376,3340416] 3340417 0) (t [0,131041,118657,85897,85897] 0))) (t [0,180259,167875,135115,135115] 0))) (t [221185,208801,337657,176041,176041] 0)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked27 :
    check factors [] chunkCert27 chunkX27 chunkY27 16381 = true := by
  decide +kernel
private theorem chunkKill27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX27 chunkY27 16381 → False := by
  apply sound C factors [] ?_ chunkCert27 chunkX27 chunkY27 16381 chunkChecked27
  intro X Y N hh
  simp at hh

private def chunkX28 : List ℕ := [499711,8191,5113,2557,1279,733,367,61,37,31,23,19,3]
private def chunkY28 : List ℕ := [378361,357703,262111,216967,131071,72223,40903,31231,16381,4513,1951,739,487,229,127,73,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert28 : Certificate := (w 24576 (b (w 343584 (b u (w 180576 (b u (w 126 (b u (d (w 1374342 (b (d (w 3528450 (b u (w 6305760 (b u (d (w 30408642 (b (w 47124576 (b (w 16838430 (b u (d (t [0,1790964199] 0)))) (w 16838430 (b (t [0,1649475331] 0) (t [1918890211,1649475331] 0))))) (t [47124577] 0))))))))) (d (w 3528450 (b (t [73299961,6305761,53491585,144698881,373831681,144698881] 0) (t [6305761,53491585,144698881,86389249,373831681,86389249] 0))))))))))))) (w 343584 (b (w 180576 (b (d (b u (d (w 2749182 (b u (w 3528456 (b (d (d (w 22077318 (b (w 19808376 (b u (w 44154630 (b u (t [1918890211,0,0,1649473795] 0))))) (w 19808376 (b (t [0,0,1693628425] 0) (t [0,0,1693628425] 0))))))) (t [0,0,53491585] 0)))))))) (t [5894521,62914561,0,9422977] 0))) (w 180576 (b (d (b (w 1374594 (b (t [107616097,0,60491521,6999937] 0) (t [0,60491521,6999937,0,93389185] 0))) (c [1374594,8374530,61866114,75488184,94763778] 94763779 0))) (t [62914561,0,9422977,2423041,2423041] 0)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked28 :
    check factors [] chunkCert28 chunkX28 chunkY28 499711 = true := by
  decide +kernel
private theorem chunkKill28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX28 chunkY28 499711 → False := by
  apply sound C factors [] ?_ chunkCert28 chunkX28 chunkY28 499711 chunkChecked28
  intro X Y N hh
  simp at hh

private def chunkX29 : List ℕ := [867871,524287,8191,5113,2557,1279,733,367,61,37,31,23,19,3]
private def chunkY29 : List ℕ := [499711,378361,357703,262111,216967,131071,72223,40903,31231,16381,4513,1951,739,487,229,127,73,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert29 : Certificate := (b (w 126 (b u (w 1048320 (b u (d (w 2749182 (b (w 1052424 (b u (w 2476032 (b u (w 6305760 (b (w 15204384 (b u (t [] 0))) (w 15204384 (b (t [] 0) (t [0,0,991426657,0,991426657] 0))))))))) (w 1052424 (b (w 2476032 (b u (w 5519358 (b (w 786402 (b u (t [] 0))) (w 786402 (b (t [0,239075329] 0) (t [239075329] 0))))))) (w 2476032 (b (w 6305760 (b (w 15204384 (b (d (w 19808250 (b (t [0,0,0,0,1693628425] 0) (t [0,0,0,0,1693628425] 0)))) (t [0,51789817,0,391539481,391539481] 0))) (t [66994201,0,406743865,1006631041,15204385] 0))) (t [0,413049625,6305761,0,21510145] 0)))))))))))) (w 126 (b (d (d (w 2748678 (b (w 1052424 (b u (w 2476032 (b u (d (w 11038722 (b (t [] 0) (t [0,479722057,0,0,479722057] 0)))))))) (w 1052424 (b (w 2476032 (b u (w 5519358 (b (t [] 0) (t [239861731] 0))))) (w 2476032 (b (t [73299961,501232201,413049625,0,21510145] 0) (t [501232201,413049625,0,0,21510145] 0))))))))) (t [5894395,15728611,0,9422851,6946819] 0))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked29 :
    check factors [] chunkCert29 chunkX29 chunkY29 1048447 = true := by
  decide +kernel
private theorem chunkKill29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX29 chunkY29 1048447 → False := by
  apply sound C factors [] ?_ chunkCert29 chunkX29 chunkY29 1048447 chunkChecked29
  intro X Y N hh
  simp at hh

private def chunkX30 : List ℕ := [8191,5113,2557,1279,733,367,61,37,31,23,19,3]
private def chunkY30 : List ℕ := [357703,262111,216967,131071,72223,40903,31231,16381,4513,1951,739,487,229,127,73,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert30 : Certificate := (b (w 121350 (b u (w 24576 (b u (w 524160 (b (d (b (d (w 3801606 (b (w 4112160 (b u (w 3883230 (b u (t [239861731,0,0,368312323] 0))))) (w 4112160 (b (d (w 7766466 (b (t [0,0,0,352321537] 0) (t [0,0,352321537] 0)))) (t [0,0,372195553,19874017] 0)))))) (t [0,10010659,0,5898499] 0))) (t [11059105,0,0,6946945] 0))))))) (w 121350 (b hole (w 24576 (b (w 343584 (b (w 180576 hole) (w 180576 (b (w 126 (b (w 1048320 (b u (w 1374594 (b (d (w 1052418 (b u (w 2476032 (b (d (w 11038722 (b u (d (w 19808250 (b (w 27316200 (b (d (d (w 67353294 (b (t [0,0,0,8077174201] 0) (t [0,0,1635773881,8077174201,1535116729] 0))))) (t [0,1666313761,400616041,0,400616041] 0))) (w 27316200 (b (t [0,0,400616041,0,400616041] 0) (t [0,1666313761,400616041,0,400616041] 0))))))))) (t [100616161,501232201,0,0,21510145] 0)))))) (d (w 1052418 (b (w 2476032 (b (w 5519358 (b (t [0,67780603,294386827,61594297,368312323,61594297] 0) (t [67780603,239861731,294386827,61594297,368312323,61594297] 0))) (t [5519359,299906185,67113655,86389249,373831681,67113655] 0))) (t [302382217,69589687,2476033,376307713,23986177,69589687] 0)))))))) (w 1048320 (b (w 1374594 (b (t [107616097,0,13305697,6999937,4523905] 0) (t [0,13305697,6999937,0,4523905,93389185] 0))) (c [1374594,5898498,8374530,14680290,29884674,75488184] 75488185 0))))) (w 126 (b (c [2422914,6946818,9422850,30932994] 66060099 0) (t [15728611,0,9422851,2422915,6946819,2422915] 0))))))) (w 343584 (b (t [6075097,180577,9603553,7127521] 0) (t [180577,9603553,2603617,7127521,2603617] 0))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked30 :
    check factors [(chunkX28,chunkY28,499711),(chunkX29,chunkY29,1048447)] chunkCert30 chunkX30 chunkY30 378361 = true := by
  decide +kernel
private theorem chunkKill30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX30 chunkY30 378361 → False := by
  apply sound C factors [(chunkX28,chunkY28,499711),(chunkX29,chunkY29,1048447)] ?_ chunkCert30 chunkX30 chunkY30 378361 chunkChecked30
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill28 C
  · exact chunkKill29 C

private def chunkX31 : List ℕ := [8191,5113,2557,1279,733,367,61,37,31,23,19,3]
private def chunkY31 : List ℕ := [216967,131071,72223,40903,31231,16381,4513,1951,739,487,229,127,73,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert31 : Certificate := (b (w 95592 (b u (w 20658 (b u (w 121350 (b u (w 24510 (b u (w 66 (b u (w 343584 (b u (d (d (w 6 (b (d (w 1052418 (b u (w 2476032 (b (d (w 11038722 (b u (d (w 19808250 (b (w 27316200 (b (t [0,0,0,1935732769] 0) (t [0,1666313761,0,1935732769] 0))) (t [0,27316201,0,1963048969] 0))))))) (t [100616161,0,0,21510145] 0)))))) (d (w 1052418 (b (w 2476032 (b (w 5519358 (b (w 3405432 (b (t [0,0,64375171,364906891] 0) (t [0,64375171,290943211,364906891,290943211] 0))) (c [3405432,67780602,239861730,294348642,368312322] 368312323 0))) (c [5519358,8924790,86389248,245381088,299868000] 299868001 0))) (c [2476032,11400822,23986176,88865280,302344032] 302344033 0)))))))))))))))))))) (w 95592 (b (w 20658 (b u (w 145926 (b u (w 524160 (b (d (b u (w 764730 (b (d (w 4748178 (b (d (w 1950138 (b u (d (w 31799112 (b (w 6186306 (b (t [] 0) (t [] 0))) (t [6186307] 0))))))) (d (w 1950138 (b (t [0,54692095,73967689,54692095] 0) (t [0,54692095,73967689,54692095] 0))))))) (t [74723455,0,7609801,74723455] 0))))) (t [1813177,0,9422977] 0))))))) (w 20658 hole))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked31 :
    check factors [(chunkX30,chunkY30,378361)] chunkCert31 chunkX31 chunkY31 262111 = true := by
  decide +kernel
private theorem chunkKill31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX31 chunkY31 262111 → False := by
  apply sound C factors [(chunkX30,chunkY30,378361)] ?_ chunkCert31 chunkX31 chunkY31 262111 chunkChecked31
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill30 C

private def chunkX32 : List ℕ := [1279,733,367,61,37,31,23,19,3]
private def chunkY32 : List ℕ := [739,487,229,127,73,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert32 : Certificate := (b (w 606 (b u (d (w 3078 (b (w 7416 (b (w 774 (b u (d (w 8166 (b u (d (w 49218 (b (w 85896 (b (w 45144 (b u (w 237312 hole))) (w 45144 hole))) (w 85896 hole))))))))) (w 774 hole))) (w 7416 (b (t [483817,25321,201361,201361] 0) (t [234121,25321,201361,201361] 0)))))))) (w 606 (b (w 1956 (b (w 600 (b u (w 3078 (b u (t [] 0))))) (w 600 (b (w 3078 (b (d (b u (w 14850 (b u (w 9672 (b u (w 31320 (b u (w 58848 (b u (w 85896 (b u (w 45144 hole))))))))))))) (d (w 14850 (b (t [0,9673,185737,185737] 0) (c [9672,40992,185736,326472] 326473 0)))))) (w 3078 (b (d (b (t [0,0,200587,14851,55843] 0) (t [245731,0,200587,14851,55843] 0))) (t [0,208777,23041,64033] 0))))))) (w 1956 (b (t [0,36415] 0) (t [36415,212455,26719,67711] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked32 :
    check factors [(chunkX17,chunkY17,499423),(chunkX25,chunkY25,262111),(chunkX26,chunkY26,216967),(chunkX27,chunkY27,16381),(chunkX31,chunkY31,262111)] chunkCert32 chunkX32 chunkY32 1951 = true := by
  decide +kernel
private theorem chunkKill32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX32 chunkY32 1951 → False := by
  apply sound C factors [(chunkX17,chunkY17,499423),(chunkX25,chunkY25,262111),(chunkX26,chunkY26,216967),(chunkX27,chunkY27,16381),(chunkX31,chunkY31,262111)] ?_ chunkCert32 chunkX32 chunkY32 1951 chunkChecked32
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill17 C
  · exact chunkKill25 C
  · exact chunkKill26 C
  · exact chunkKill27 C
  · exact chunkKill31 C

private def chunkX33 : List ℕ := [367,61,37,31,23,19,3]
private def chunkY33 : List ℕ := [229,127,73,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert33 : Certificate := (b (w 246 (b u (w 6 (b u (w 540 (b (d (b u (d (w 3078 (b u (w 3552 (b u (w 3840 (b u (d (w 4872 (b u (w 4890 (b (d (b u (w 26778 (b u (w 22440 (b u (d (d (w 6 (b u (t [] 0))))))))))) (d (w 26778 (b (w 22440 (b (t [4063201,0,2488321] 0) (t [0,2488321] 0))) (w 22440 (b (t [4063201,247513,0,0,247513] 0) (t [247513,0,0,247513] 0)))))))))))))))))))) (d (d (w 6 (b (w 3072 (b (w 3552 (b (t [0,4639,0,3841,24295] 0) (t [4639,0,3841,96889,24295] 0))) (t [0,7393,3553,27847] 0))) (w 3072 (b (w 1548 (b (t [9739,6643,2005,98893] 0) (w 2004 (b (t [0,4639,3841,97] 8737) (t [4639,3841,96889,97] 8737))))) (t [1549,3553,3649] 12289))))))))))))) (w 246 (b (w 6 (b (d (w 474 (b u (d (d (w 390 (b (d (b u (w 14850 (b u (d (d (w 6150 (b (w 131040 (b (w 95592 (b (w 166518 (b (w 66 (b (d (b (d (w 764478 (b (t [20031361,0,0,1332649] 0) (t [0,0,0,1332649] 0)))) (t [15728611,0,1813051,3145699] 0))) (t [0,2337337,3669985] 0))) (t [2337403,0,3670051] 0))) (w 142008 (b (w 24510 (b (t [0,0,3670051] 0) (t [0,0,3670051] 0))) (w 24510 (b (c [918306,3670050,5245890,7471170,31457346] 31457347 0) (t [0,3670051,918307,0,918307] 0))))))) (w 95592 (b (t [2503921,3836569,690745] 0) (t [3836569,690745,1084825,0,142009] 0))))) (w 131040 (b (w 95592 (b (t [2503921,166519] 0) (t [166519,1084825,0,142009] 0))) (t [786337,1180417,95593,95593] 0))))))))))) (t [0,349513,23041] 0)))))))) (w 540 (b (w 672 hole) (w 672 (b (t [13657,0,9889] 3169) (c [2562,9888,29280] 29281 3169))))))) (w 6 (b (t [0,11005,1213] 0) (w 540 (b (w 672 (b (t [13657,607,9793,106681] 0) (c [606,2562,9792,29280] 29281 0))) (t [10465,673,3235] 3841))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked33 :
    check factors [(chunkX32,chunkY32,1951)] chunkCert33 chunkX33 chunkY33 487 = true := by
  decide +kernel
private theorem chunkKill33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX33 chunkY33 487 → False := by
  apply sound C factors [(chunkX32,chunkY32,1951)] ?_ chunkCert33 chunkX33 chunkY33 487 chunkChecked33
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill32 C

private def chunkX34 : List ℕ := [429823,131071,7933,3967,127,73,37,31,23,19,3]
private def chunkY34 : List ℕ := [235519,149503,94207,81919,74167,63463,40639,29209,26863,20479,18541,10159,9343,8191,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert34 : Certificate := (b (w 491136 (b u (w 33150 (b u (w 262146 (b u (d (w 817146 (b (w 755688 (b (d (w 2015298 (b u (w 6373344 (b u (w 16776984 (b (w 7062792 (b u (d (w 47724930 (b (w 38812992 (b (d (d (w 402645990 (b (d (w 16962 (b u (w 1979199456 (b (t [] 0) (t [] 0)))))) (d (w 16962 (b (t [0,0,1979199457] 0) (t [0,1979199457] 0)))))))) (t [3958911265,503311501] 0))) (w 38812992 (b (t [0,905961505,0,0,4093641025] 0) (t [503311501,0,5158984081,0,498073921] 0)))))))) (w 7062792 (b (t [1259125729] 0) (c [88341888,127154880,625228800] 2558868417 0)))))))))) (d (w 2015298 (b (t [72826873,0,6373345,56704513] 0) (c [6373344,22888194,30213120,56704512,118555008] 118555009 0)))))) (w 755688 (b (d (w 207918 (b (t [266490229,24957709,8180725,120362389,120362389] 0) (w 1807380 (b (t [72826873,23150329,6373345] 0) (t [23150329,6373345,0,30213121,118555009] 0)))))) (d (w 207918 (b (t [266490229,8180725,24695575,120362389,24695575] 0) (t [8180725,0,24695575,32020501,1807381] 0))))))))))))))) (w 491136 (b (w 295296 (b (d (w 817146 (b (w 755688 (b (w 3929112 (b (w 2362368 (b u (t [0,23068417] 0))) (w 2362368 (b (t [0,23068417,0,247431691,247431691] 0) (t [23068417,0,0,247431691,247431691] 0))))) (w 3929112 (b (t [0,0,2362369,25168651,25168651] 0) (t [0,2362369,249794059,25168651,25168651] 0))))) (w 755688 (b (w 3929112 (b (t [0,25430785,2362369] 0) (t [25430785,2362369,249794059,0,249794059] 0))) (t [6291481,3929113,0,29097763,29097763] 0)))))) (d (w 817146 (b (t [0,4684801,755689,6965257] 0) (t [4684801,5157877,755689,6965257] 0)))))) (w 295296 (b (t [9175033,2127865,2883553,0,31981315] 0) (t [2127865,2883553,39306241,9093121] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked34 :
    check factors [] chunkCert34 chunkX34 chunkY34 524287 = true := by
  decide +kernel
private theorem chunkKill34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX34 chunkY34 524287 → False := by
  apply sound C factors [] ?_ chunkCert34 chunkX34 chunkY34 524287 chunkChecked34
  intro X Y N hh
  simp at hh

private def chunkX35 : List ℕ := [1048573,1015423,524287,131071,7933,3967,127,73,37,31,23,19,3]
private def chunkY35 : List ℕ := [942079,741679,429823,235519,149503,94207,81919,74167,63463,40639,29209,26863,20479,18541,10159,9343,8191,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert35 : Certificate := (b (d (b u (w 2045154 (b u (w 3929112 (b u (d (d (w 798504 (b (w 1093854 (b u (d (d (w 6 (b u (d (d (d (w 1047129102 (b (w 6144 (b (t [] 0) (t [] 0))) (t [] 0)))))))))))) (w 1093854 (b (w 32722464 (b u (d (w 123700740 (b u (d (d (d (w 84137982 (b (w 6144 (b (t [0,0,0,1979195425,6375277057,1979195425] 0) (t [0,0,1979195425,6375277057,1979195425] 0))) (t [0,0,1979201569,6375283201,1979201569] 0))))))))))) (w 32722464 (b (d (w 3326850 (b (w 120373890 (b (d (w 21031926 (b (t [0,0,0,1610610697] 0) (t [0,0,0,1610610697] 0)))) (t [0,278949367,1889560063,3868761631,3868761631] 0))) (c [120373890,399323256,2009933952,3989135520,4123869312] 4123869313 0)))) (c [70435200,190809090,2080369152,4059570720,4194304512] 4194304513 0))))))))))))))) (w 236160 (b (d (w 369666 (b u (w 1203168 (b u (w 3929112 (b (w 2362368 (b u (w 1572780 (b u (d (w 9174972 (b (w 4980990 (b (t [0,0,0,0,2109204481] 0) (t [0,0,0,574093609,574093609] 0))) (w 4980990 (b (t [0,2025066259,0,2109204481,28835329,2025066259] 0) (t [2025066259,0,574093609,28835329,265519105,265519105] 0)))))))))) (w 2362368 (b (w 1572780 (b (d (w 14155962 (b u (d (d (w 104825352 (b (t [0,0,0,354449191,354449191] 0) (c [45874686,335089590,354449190,1889560062,3868761630,4003495422] 4003495423 0)))))))) (d (w 9174972 (b (t [0,0,579074599,559714999,4980991] 0) (w 4980990 (t [0,574093609,219644419,28835329,219644419,1] 0))))))) (w 1572780 (b (t [0,0,600308101,245858911,245858911,26214493] 0) (t [0,600308101,245858911,21233503,21233503,26214493] 0)))))))))))) (d (w 369666 (b (w 1203168 (b (w 3929112 (b (t [0,25430785,15805441,75762457,30149641] 0) (t [25430785,15805441,75762457,0,30149641] 0))) (t [19734553,79691569,3929113,62914081,34078753] 0))) (w 1203168 (b (t [29359897,79691569,3929113,6209569,34078753,25716769] 0) (t [79691569,3929113,7864261,6209569,34078753,7864261] 0)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked35 :
    check factors [] chunkCert35 chunkX35 chunkY35 1074559 = true := by
  decide +kernel
private theorem chunkKill35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX35 chunkY35 1074559 → False := by
  apply sound C factors [] ?_ chunkCert35 chunkX35 chunkY35 1074559 chunkChecked35
  intro X Y N hh
  simp at hh

private def chunkX36 : List ℕ := [524287,131071,7933,3967,127,73,37,31,23,19,3]
private def chunkY36 : List ℕ := [1015423,942079,741679,429823,235519,149503,94207,81919,74167,63463,40639,29209,26863,20479,18541,10159,9343,8191,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert36 : Certificate := (b (w 25986 (b (d (b (w 2045154 (b (w 103962 (b (d (d (w 16361238 (c [0,95404680] 2113912521 0)))) (t [29255935,64473511,0,124660615,124660615] 0))) (w 103962 (b (t [0,0,28993801,124660615,28993801] 0) (t [64473511,0,28993801,124660615,28993801] 0))))) (t [32236771,0,2045155,126809731,31142917] 0))) (w 83658 (b (w 152502 (b (d (w 369666 (b u (w 1203168 (b (d (w 2097210 (b u (d (w 12582666 (b (t [1040179177,0,73001797,0,0,73001797] 0) (t [0,0,73001797,0,0,73001797] 0))))))) (d (w 2097210 (b (w 1572780 (b (t [] 0) (t [0,94497433,0,21233503,21233503,94497433] 0))) (c [1572780,22806282,56622600,96070212] 471858794 0))))))))) (d (w 369666 (b (t [20937721,89666257,80894737,1203169] 0) (t [89666257,80894737,1203169,7412737,9067429] 0)))))) (w 152502 (b (d (w 369666 (b (w 1203168 (b (w 438600 (b (d (b (w 1220010 (b (t [0,63640177,23068417,13443073] 0) (t [63640177,23068417,13443073] 0))) (t [27797227,24288427,14663083,1220011] 0))) (t [28921297,19295953,5852881,0,0,33640153] 0))) (c [438600,6291480,19734552,34078752,62914080] 264239073 0))) (w 1203168 (b (c [438600,6291480,29359896,34078752,124764576] 188742194 0) (c [438600,6291480,7864260,29097762,34078752,62914080,124764576] 124764577 0)))))) (d (w 369666 (b (t [20937721,80894737,1203169,1641769,1641769] 0) (t [80894737,1203169,1641769,7412737,1641769,9067429] 0)))))))))) (w 25986 (b (t [1074559,15702625,3119713,0,32217475] 0) (w 83658 (b (w 152502 (b (d (w 369666 (b (t [20937721,7494649,0,13786081,1203169] 0) (t [7494649,103564861,13786081,1203169,30300931,9067429] 0)))) (t [0,15466465,2883553,1680385,1680385] 0))) (w 152502 (b (c [1680384,2883552,3322152,9175032,10747812,15466464,31981314] 31981315 0) (t [15466465,2883553,3322153,1680385,3322153,1680385] 0))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked36 :
    check factors [] chunkCert36 chunkX36 chunkY36 1048573 = true := by
  decide +kernel
private theorem chunkKill36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX36 chunkY36 1048573 → False := by
  apply sound C factors [] ?_ chunkCert36 chunkX36 chunkY36 1048573 chunkChecked36
  intro X Y N hh
  simp at hh

private def chunkX37 : List ℕ := [524287,131071,7933,3967,127,73,37,31,23,19,3]
private def chunkY37 : List ℕ := [741679,429823,235519,149503,94207,81919,74167,63463,40639,29209,26863,20479,18541,10159,9343,8191,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert37 : Certificate := (b (w 73344 (b (w 33150 (b u (d (w 2097126 (b (t [29359897,3929113,0,12582913,253723171,34078753] 0) (t [3929113,0,12582913,29097763,29097763,34078753] 0)))))) (w 33150 (b (w 109644 (b (d (w 1877838 (b u (d (d (w 16514952 (b u (d (w 524286 (b (t [469758457,0,2080369153,0,4194304513] 0) (t [0,2080369153,0,0,4194304513] 0))))))))))) (d (w 1877838 (b (c [438600,29359896,34078752,124764576] 264239073 0) (c [438600,29097762,34078752,62914080,124764576] 264239073 0)))))) (w 109644 (b (t [0,0,15618967,3036055,32133817] 0) (t [0,15618967,3036055,3474655,32133817,3474655] 0))))))) (w 73344 (b (w 33150 (b (w 25986 hole) (w 25986 (b (d (b (w 2045154 (b (w 103962 (b (w 3825150 (b u (d (w 530418 (b u (w 16776984 (b (c [224363274,1040179176] 2113912521 0) (t [0,0,224363275,0,224363275] 0)))))))) (w 3825150 (b (d (w 530418 (b (t [0,0,16776985,51994561] 0) (t [0,16776985,51994561] 0)))) (t [25430785,60648361,249794059,8653801,249794059] 0))))) (w 103962 (b (w 3825150 (b (d (w 530418 (b (c [16514850,50331168] 1056962529 0) (t [0,0,0,16514851,16514851] 0)))) (t [0,249794059,8653801,25168651,25168651] 0))) (t [64473511,3825151,12478951,28993801,28993801] 0))))) (t [32236771,5974267,14628067,2045155,31142917] 0))) (w 236160 (b (d (w 369666 (b (w 1203168 (b (w 3929112 (b (w 2362368 (b (t [0,0,23068417,13443073,6291433,27787273] 0) (t [0,23068417,13443073,0,6291433,27787273] 0))) (t [25430785,15805441,2362369,0,8653801,30149641] 0))) (t [19734553,6291481,3929113,12582913,62914081,34078753] 0))) (w 1203168 (b (t [29359897,6291481,3929113,12582913,253723171,34078753] 0) (t [6291481,3929113,12582913,7864261,29097763,34078753,7864261] 0)))))) (c [1680384,2883552,6812664,9093120,10747812,15466464] 15466465 0))))))) (w 33150 hole))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked37 :
    check factors [(chunkX35,chunkY35,1074559),(chunkX36,chunkY36,1048573)] chunkCert37 chunkX37 chunkY37 942079 = true := by
  decide +kernel
private theorem chunkKill37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX37 chunkY37 942079 → False := by
  apply sound C factors [(chunkX35,chunkY35,1074559),(chunkX36,chunkY36,1048573)] ?_ chunkCert37 chunkX37 chunkY37 942079 chunkChecked37
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill35 C
  · exact chunkKill36 C

private def chunkX38 : List ℕ := [131071,7933,3967,127,73,37,31,23,19,3]
private def chunkY38 : List ℕ := [149503,94207,81919,74167,63463,40639,29209,26863,20479,18541,10159,9343,8191,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert38 : Certificate := (b (d (w 53250 (b u (w 491136 (b u (w 142794 (b u (d (w 1877838 (b (w 438600 (b (d (b u (d (w 15022686 (b (t [1040179177,3508801] 0) (t [3508801] 0)))))) (t [28921297,0,124325977,124325977,33640153] 0))) (w 438600 (b (t [4632871,0,28659163,28659163] 0) (t [0,28659163,124325977,28659163,33640153] 0))))))))))))) (w 194304 (b (w 94464 hole) (w 94464 (b (w 217392 (b (w 273744 (b (w 33150 (b u (w 434784 (b u (d (w 1227558 (b (w 3929112 (b (t [0,25430785,264814489,8653801,264814489] 0) (t [25430785,0,264814489,8653801,264814489] 0))) (w 3929112 (b (c [3935148,8653800,58984968,264814488] 365552234 0) (t [0,264814489,8653801,3935149,3935149] 0)))))))))) (w 33150 (b (w 434784 (b u (d (w 1227558 (b (t [29359897] 0) (t [0,0,7864261,0,7864261] 0)))))) (w 434784 (b (d (b (w 1227558 (b (t [29359897,0,12582913] 0) (t [0,12582913,7864261,0,7864261] 0))) (t [0,13810471,1227559,0,9091819] 0))) (t [0,15293827,2710915,0,10575175] 0))))))) (w 200400 hole))) (w 217392 (b (w 273744 (b (t [7107961,467935,3178849,11043109] 0) (t [467935,3178849,0,11043109] 0))) (w 200400 (b (w 73344 (b (t [7107961,0,3178849,32276611,37257601] 0) (c [142794,3178848,3617448,32276610,37257600] 37257601 0))) (w 73344 (b (w 59136 (b (t [1074559,7048825,3119713,32217475] 0) (t [7048825,3119713,1916545,37198465,1916545] 236161))) (w 59136 (b (t [1074559,3119713,0,32217475] 0) (w 83658 (b (t [0,3036055,1832887,1832887] 152503) (t [3036055,3474655,1832887,3474655,1832887] 152503))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked38 :
    check factors [(chunkX34,chunkY34,524287),(chunkX37,chunkY37,942079)] chunkCert38 chunkX38 chunkY38 235519 = true := by
  decide +kernel
private theorem chunkKill38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX38 chunkY38 235519 → False := by
  apply sound C factors [(chunkX34,chunkY34,524287),(chunkX37,chunkY37,942079)] ?_ chunkCert38 chunkX38 chunkY38 235519 chunkChecked38
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill34 C
  · exact chunkKill37 C

private def chunkX39 : List ℕ := [7933,3967,127,73,37,31,23,19,3]
private def chunkY39 : List ℕ := [81919,74167,63463,40639,29209,26863,20479,18541,10159,9343,8191,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert39 : Certificate := (b (w 36864 (b u (w 18432 (b u (d (w 225282 (b u (w 217392 (b (w 273744 (b u (w 467934 (b u (t [] 0))))) (w 273744 (b (w 295296 (b (d (d (w 2880510 (b u (w 2362368 (b u (d (w 2957076 (b (w 14344446 (b (w 9584130 (b u (t [0,0,2636495359] 0))) (w 9584130 (b (t [0,2636495359,545149879,545149879] 0) (t [0,2636495359,545149879,545149879] 0))))) (w 14344446 (b (t [0,0,219644419,1493155969,219644419] 0) (c [16743864,219644418,265519104,554734008,1493155968] 1493155969 0)))))))))))) (t [6812665,22617859,9093121,36962305] 0))) (w 142794 (b (w 152502 (b (d (d (d (w 6 (b (c [13442826] 660602313 0) (t [0,0,13442827,13442827] 0)))))) (t [0,22617859,9093121] 0))) (w 152502 (b (c [3322152,9175032,22617858,36962304,53706168] 53706169 0) (t [22617859,3322153,9093121,3322153] 0)))))))))))))))) (w 36864 (b (w 18432 (b u (w 86016 hole))) (w 18432 (b (w 86016 (b (d (w 53250 (b u (w 491136 (b (t [7107961] 0) (t [] 0)))))) (d (w 53250 (b (w 417792 (b (w 73344 (b (w 33150 (b (t [0,7074811] 0) (t [7074811,0,15728611] 0))) (t [0,33151] 0))) (w 73344 (b (w 33150 (b (w 262146 (b (d (w 369666 (b (t [20937721,7494649,0,5132281] 0) (t [7494649,0,5132281,148903945,148903945] 0)))) (d (w 368622 (b (c [1044,5133324,20930412] 134552654 0) (t [80895781,5133325,8970181,1045,1045] 0)))))) (w 262146 (b (t [9175033,6812665,15466465,0,1680385,1680385] 0) (t [6812665,15466465,1679341,1680385,1680385] 0))))) (w 33150 (b (w 262146 (b (t [9175033,0,0,0,1680385,1680385] 0) (t [82575121,1679341,39306241,1680385,1680385] 0))) (t [15728611,1941487,39568387,1942531,1942531] 262147))))))) (w 417792 (b (t [0,0,73345] 0) (t [2047981,73345,2049025,2049025] 368641)))))))) (w 86016 (b (t [0,779905,0,922699] 0) (w 194304 (b (t [3008761,585601,9974017] 880897) (w 94464 (b (w 217392 (b (t [741679,306895,273745] 0) (t [306895,273745,2249425,332881,200401] 569041))) (t [491137,217393,217393,417793] 786433))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked39 :
    check factors [(chunkX38,chunkY38,235519)] chunkCert39 chunkX39 chunkY39 94207 = true := by
  decide +kernel
private theorem chunkKill39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX39 chunkY39 94207 → False := by
  apply sound C factors [(chunkX38,chunkY38,235519)] ?_ chunkCert39 chunkX39 chunkY39 94207 chunkChecked39
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill38 C

private def chunkX40 : List ℕ := [7933,3967,127,73,37,31,23,19,3]
private def chunkY40 : List ℕ := [8191,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert40 : Certificate := (b u (w 816 (b u (w 8382 (b u (w 1938 (b u (w 6384 (b u (w 2346 (b u (w 11430 (b u (w 22824 (b u (w 10704 (b u (w 7752 (b (w 12288 (b u (w 36864 (b u (w 18432 (b u (d (w 130818 (b u (w 94464 (b u (w 131064 (b u (w 360072 (b u (w 142794 (b u (d (w 674670 (b u (w 1641768 (b (d (b u (d (w 11614710 (b u (w 6916776 (b u (d (d (w 19518246 (b (t [5200873441,0,4093642753] 0) (t [0,314568961,3660796273,314568961] 0)))))))))))) (d (w 2694432 (b (t [0,116998675,116998675] 0) (t [18186019,116998675,116998675,26312851,18186019] 0)))))))))))))))))))))))))) (w 12288 hole))))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked40 :
    check factors [(chunkX39,chunkY39,94207)] chunkCert40 chunkX40 chunkY40 9343 = true := by
  decide +kernel
private theorem chunkKill40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX40 chunkY40 9343 → False := by
  apply sound C factors [(chunkX39,chunkY39,94207)] ?_ chunkCert40 chunkX40 chunkY40 9343 chunkChecked40
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill39 C

private def chunkX41 : List ℕ := [16777183,1048447,524287,74167,8191,3967,127,73,37,31,23,19,3]
private def chunkY41 : List ℕ := [379735039,272934559,241172479,60293119,14598559,5077759,2096893,2031103,1310719,1048573,942079,912409,262111,235519,163819,131071,126943,94207,81919,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert41 : Certificate := (b (w 87613440 (b (d (w 126860034 (b u (w 805471488 (b u (w 1710801312 (b u (w 301416024 (b u (w 700907520 (b u (w 3728269320 (b u (w 1810374636 (b u (d (w 676331562 (b u (d (d (w 51522699270 (b (w 53924200080 (b (t [0,908030116201,2919443197297] 0) (t [908030116201,2919443197297,873537206641,0,55614374257] 0))) (t [2973367397377,53924200081,0,0,53924200081] 0))))))))))))))))))))))) (d (w 126860034 (b (w 805471488 (b (w 2012217336 (b (t [0,0,0,0,23788797961,23788797961] 0) (t [0,0,187186544281,0,23788797961,23788797961] 0))) (t [0,2012217337,0,25801015297,25801015297] 0))) (w 805471488 (b (w 1710801312 (b (t [0,0,301416025,0,151681187425] 0) (t [0,301416025,0,4730592865,24090213985,24090213985] 17616551521))) (c [1710801312,2012217336,6441394176,8251768812,25801015296] 25801015297 19327352833)))))))) (w 87613440 (b (w 326731776 (b (d (w 278867970 (b (d (w 565641210 (b (w 3728269320 (b (t [] 0) (t [0,0,0,0,128833167361] 0))) (t [0,0,0,0,3728269321] 0)))) (t [0,2713124857,0,6441394177] 0)))) (w 407704320 (b (w 805471488 (b (t [0,0,2713124857] 0) (t [0,2713124857] 0))) (w 805471488 (b (c [1710801312,2713124856,6441394176,57648218112] 96636764114 19327352833) (t [2713124857,0,1710801313,57648218113,1710801313] 19327352833))))))) (w 326731776 (b (t [0,0,7654569985] 0) (w 407704320 (b (t [0,0,26606486785,0,26606486785] 0) (t [0,2516272801,4542397621,4542397621,2516272801] 20132824321))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked41 :
    check factors [] chunkCert41 chunkX41 chunkY41 519962623 = true := by
  decide +kernel
private theorem chunkKill41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX41 chunkY41 519962623 → False := by
  apply sound C factors [] ?_ chunkCert41 chunkX41 chunkY41 519962623 chunkChecked41
  intro X Y N hh
  simp at hh

private def chunkX42 : List ℕ := [524287,74167,8191,3967,127,73,37,31,23,19,3]
private def chunkY42 : List ℕ := [942079,912409,262111,235519,163819,131071,126943,94207,81919,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert42 : Certificate := (b (w 126 (b u (w 262146 (b u (w 720384 (b u (w 65790 (b u (d (w 883974 (b u (d (w 4443042 (b u (w 2178624 (b (d (w 26738754 (b u (d (d (w 6 (b u (w 31762080 (b u (w 106800480 (b (w 140227584 (b u (d (d (w 67633158 (b (w 890396664 (b (d (w 2513117202 (b (t [0,270896110789,0,0,0,270896110789] 0) (t [270896110789,0,0,128833167361,0,270896110789] 0)))) (t [0,0,0,5550997513] 0))) (t [890396665,0,6441394177] 0))))))) (w 140227584 hole)))))))))))) (d (w 26738754 (b (t [1869086689,0,0,547282945,459669505] 0) (t [1281719041,60292891,212641441,459669505,60292891] 0)))))))))))))))))))) (w 126 (b (w 262146 (b u (w 720384 (b u (w 590016 (b u (w 2456640 (b u (d (w 4443042 (b u (d (w 12740802 (b (t [0,2105539585,565638145,478024705] 0) (w 18355200 (b (t [1869086689,2087184385,547282945,0,459669505] 0) (t [23592721,212641441,107458561,459669505,180879361] 0))))))))))))))))) (w 262146 (b (w 720384 (b u (d (d (w 2361342 (b (t [0,6291433,597090313,0,509476873] 0) (t [0,6291433,597090313,0,509476873] 0))))))) (w 720384 (b (w 590016 (b (d (d (w 5764350 (b (w 528360 (b (t [0,0,0,590798881] 0) (t [0,0,0,590798881] 0))) (t [0,0,528361,591327241] 0))))) (t [13627705,14156065,0,39316801,57672001] 0))) (w 590016 (b (t [0,14156065] 0) (t [14156065,0,39316801,2456641,11977441] 0))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked42 :
    check factors [(chunkX41,chunkY41,519962623)] chunkCert42 chunkX42 chunkY42 1048447 = true := by
  decide +kernel
private theorem chunkKill42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX42 chunkY42 1048447 → False := by
  apply sound C factors [(chunkX41,chunkY41,519962623)] ?_ chunkCert42 chunkX42 chunkY42 1048447 chunkChecked42
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill41 C

private def chunkX43 : List ℕ := [262111,81919,8191,3967,127,73,37,31,23,19,3]
private def chunkY43 : List ℕ := [524287,524221,429823,149503,131071,126943,94207,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert43 : Certificate := (b u (d (w 720402 (b u (w 960000 (b (d (w 5977968 (b u (d (w 8478 (b (w 13138824 (b u (w 1205376 (b u (d (d (w 14678022 (b (d (w 184422402 (b (d (d (w 67633158 (b (w 301681536 (b (w 1710535800 (b u (w 1208942568 (b (d (d (d (d (d (t [0,0,0,893086858303] 0)))))) (t [] 0))))) (w 1710535800 (b (w 1208942568 (b (t [0,0,308163968911,0,0,308163968911] 0) (t [0,308163968911,0,0,0,308163968911] 0))) (t [0,0,1208942569] 0))))) (w 301681536 (b (w 1710535800 (b (t [0,0,1208942569] 0) (t [0,0,1208942569] 0))) (t [1710535801,2919478369] 0))))))) (c [1929202560,4848680928] 32757645249 0)))) (t [0,2281395073,0,352192513,2281395073] 0))))))))) (w 13138824 (b (d (b (d (w 19499526 (b (t [5200873441,0,5958008833] 0) (t [0,5958008833] 0)))) (t [0,0,0,93634819] 0))) (w 1205376 (b (t [0,0,0,129497089,481689601] 0) (t [398428015,2410892161,129497089,481689601,398428015] 0))))))))))) (d (w 5977968 (b (t [0,0,4161715,4161715,34390255] 0) (c [4161714,18186018,25107474,26312850,34390254,61595940] 61595941 0))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked43 :
    check factors [] chunkCert43 chunkX43 chunkY43 655351 = true := by
  decide +kernel
private theorem chunkKill43 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX43 chunkY43 655351 → False := by
  apply sound C factors [] ?_ chunkCert43 chunkX43 chunkY43 655351 chunkChecked43
  intro X Y N hh
  simp at hh

private def chunkX44 : List ℕ := [655351,524287,81919,8191,3967,127,73,37,31,23,19,3]
private def chunkY44 : List ℕ := [1048447,429823,262111,149503,131071,126943,94207,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert44 : Certificate := (b u (w 982530 (b (w 960000 (b u (w 2251704 (b (d (b u (w 5763210 (b (w 528360 (b u (d (w 4718658 (b u (t [2334055135,0,1186461409,0,265519105,265519105] 0)))))) (w 528360 (b (d (w 4718658 (b u (t [0,0,0,0,265519105,265519105] 0)))) (t [0,0,0,0,287014945,21495841] 0))))))) (d (w 5763210 (b (t [0,0,528361,0,287543305,22024201] 0) (t [0,0,528361,0,287543305,22024201] 0)))))))) (w 960000 (b (w 2251704 (b (d (b (w 6291570 (b (w 7151640 (b (w 13138824 (b (d (b (t [] 0) (t [] 0))) (w 1205376 (b (t [0,0,0,0,0,481689601] 0) (t [0,0,1492626475,0,481689601,1492626475] 0))))) (w 13138824 (b (t [37067647] 0) (t [0,1493831851,399633391,0,482894977,1205377] 0))))) (w 7151640 (b (w 13138824 (b (t [37067647] 0) (t [0,1493831851,1187666785,0,482894977,1205377] 0))) (t [1506970675,412772215,1200805609,0,13138825,13138825] 0))))) (w 6291570 (b (w 7151640 (b (t [0,0,0,0,13138825,13138825] 0) (t [0,0,412772215,0,13138825,13138825] 0))) (t [0,7151641,0,0,20290465,20290465] 0))))) (t [18686017,0,11534377,0,31824841,31824841] 0))) (w 2251704 (b (d (b (t [0,6291571,0,5636275,5636275,26582035,35864815] 0) (t [0,6291571,0,5636275,5636275,26582035,35864815] 0))) (t [0,11534377,0,10879081,10879081,31824841,41107621] 0))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked44 :
    check factors [] chunkCert44 chunkX44 chunkY44 1048573 = true := by
  decide +kernel
private theorem chunkKill44 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX44 chunkY44 1048573 → False := by
  apply sound C factors [] ?_ chunkCert44 chunkX44 chunkY44 1048573 chunkChecked44
  intro X Y N hh
  simp at hh

private def chunkX45 : List ℕ := [2991103,1048573,1048447,524287,81919,8191,3967,127,73,37,31,23,19,3]
private def chunkY45 : List ℕ := [11960173,2096893,2031103,655351,429823,262111,149503,131071,126943,94207,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert45 : Certificate := (w 8478 (b (w 13138824 (b u (w 1205376 (b u (d (d (w 14678022 (b (d (w 184422402 (b (w 92404008 (b u (d (w 922744242 (b (w 6144 (b (w 2012217336 (b (w 1208942568 (b (w 3220234272 (b u (d (d (w 4831243782 (b (t [] 0) (t [0,2390078619001,274345857391,0,0,98235290113,274345857391] 0))))))) (w 3220234272 (b (t [0,0,304943734639,0,0,0,304943734639] 0) (t [0,304943734639,0,0,0,30597877249,30597877249] 0))))) (w 1208942568 (b (w 3220234272 (b (t [0,0,304943734639,0,0,0,304943734639] 0) (t [0,304943734639,0,0,0,30597877249,30597877249] 0))) (t [308163968911,0,0,0,0,3220234273,33818111521] 0))))) (w 2012217336 (b (t [0,0,1208942569,0,4429176841,35027054089] 0) (t [0,0,1208942569,0,4429176841,35027054089] 0))))) (w 6144 (b (w 2012217336 (b (t [0,0,1208942569,0,0,4429176841,35027054089] 0) (t [0,0,1208942569,0,0,4429176841,35027054089] 0))) (t [2012217337,3221159905,0,0,6441394177,37039271425] 0)))))))) (w 92404008 (b (t [0,4756276921,0,7976511193] 0) (t [4756276921,0,1535110873,7976511193,0,38574388441] 0)))))) (d (w 184422402 (b (c [92404008,1627514880,3639738360,8068915200] 32757645249 0) (t [0,92404009,8068915201,0,0,92404009] 0)))))))))))) (w 13138824 (b (d (b (d (w 19499526 (b (t [5200873441,0,5958008833,1979707393,8421107713] 0) (t [0,5958008833,1979707393,8421107713] 0)))) (t [0,0,2073342211,0,93634819] 0))) (w 1205376 (b (t [0,0,2109204481,0,129497089,481689601] 0) (t [398428015,574093609,0,129497089,481689601,398428015] 0)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked45 :
    check factors [] chunkCert45 chunkX45 chunkY45 23920345 = true := by
  decide +kernel
private theorem chunkKill45 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX45 chunkY45 23920345 → False := by
  apply sound C factors [] ?_ chunkCert45 chunkX45 chunkY45 23920345 chunkChecked45
  intro X Y N hh
  simp at hh

private def chunkX46 : List ℕ := [524287,81919,8191,3967,127,73,37,31,23,19,3]
private def chunkY46 : List ℕ := [655351,429823,262111,149503,131071,126943,94207,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert46 : Certificate := (b (w 126 (b (w 982530 (b u (w 65790 (b u (w 894210 (b (d (w 5977968 (b u (d hole)))) (d (w 5977968 (b (t [0,0,0,4161715,4161715,34390255] 0) (w 4161714 (b (t [16121887,596244745,0,14024305,22151137,14024305] 0) (t [596244745,0,14024305,20945761,30228541,20945761,14024305] 0)))))))))))) (w 982530 (b (w 65790 (b (w 894210 (b (d (w 5977968 (b u (w 4288650 (b u (w 528360 (b u (w 7151640 (b u (w 14344200 (b (d (d (w 14678022 (b (t [5200873441,0,5958008833] 0) (t [0,5958008833] 0))))) (t [398428015,0,0,1186461409,129497089,398428015] 0)))))))))))) (d (w 5977968 (b (t [0,520650649,4288651,4817011,520650649] 0) (w 4288650 (b (c [528360,13897368,22024200,151521288,287543304,466090248,516361998] 516361999 0) (t [516361999,0,528361,13897369,287543305,22024201,13897369] 0)))))))) (w 894210 (b (d (w 5977968 (b (t [0,11968651,4288651,0,4817011] 0) (t [11968651,4288651,0,4817011,155809939,26312851] 0)))) (t [13257721,0,13786081,8969071,0,8969071,27155089] 0))))) (w 65790 (b (w 894210 (b (c [8969070,13786080,20937720,34076544,35281920,164779008] 164779009 0) (t [0,13786081,8969071,13130785,13130785,8969071,27155089] 0))) (c [894210,9863280,14024994,14680290,28049298,34970754,36176130] 36176131 0))))))) (w 126 (b (w 982530 (b (w 960000 (b (c [8969070,13257720,20937720,35281920,164779008] 188439489 0) (t [13257721,0,8969071,0,0,8969071,27155089] 0))) (c [960000,9929070,14090784,28115088,35036544,36241920,44319324] 44319325 0))) (c [982530,1942530,10911600,15073314,15728610,29097618,36019074] 36019075 0))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked46 :
    check factors [(chunkX45,chunkY45,23920345)] chunkCert46 chunkX46 chunkY46 1048447 = true := by
  decide +kernel
private theorem chunkKill46 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX46 chunkY46 1048447 → False := by
  apply sound C factors [(chunkX45,chunkY45,23920345)] ?_ chunkCert46 chunkX46 chunkY46 1048447 chunkChecked46
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill45 C

private def chunkX47 : List ℕ := [81919,8191,3967,127,73,37,31,23,19,3]
private def chunkY47 : List ℕ := [262111,149503,131071,126943,94207,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert47 : Certificate := (b (w 94464 (b u (w 131064 (b (w 393096 (b u (w 982656 (b u (w 1407480 (b (w 1804224 (b u (d (w 5636274 (b u (t [0,0,0,503840737] 0)))))) (w 1804224 (b (d (b (w 5636274 (b u (t [0,0,0,503840737] 0))) (c [5636274,509477010] 660593619 0))) (t [0,0,0,10879081,10879081] 0))))))))) (w 393096 (b (w 982656 (b (w 65790 (b u (w 1341690 (b (d (d (w 2494494 (b (t [0,0,0,151521289] 0) (t [0,0,0,151521289] 0))))) (t [12810241,0,0,164331529] 0))))) (w 65790 (b (w 1341690 (b (d (c [9244722,160892946] 433261395 0)) (t [0,0,164331529,12683305,12683305] 0))) (t [0,1341691,0,14024995,14024995] 0))))) (t [2390137,0,0,982657,15073441] 0))))))) (w 94464 (b (w 131064 (b (w 393096 (b u (w 126 hole))) (w 393096 hole))) (w 131064 (b (w 393096 (b (w 982656 (b (w 65790 (b (w 894210 (b (w 2251704 (b (d (b (w 5763210 (b (w 7680000 (b (w 14344200 (b (d (d (d (d (t [] 0))))) (t [0,2334055135,1492626475,0,1492626475] 0))) (t [0,1506970675,412772215,0,14344201] 0))) (w 7680000 (b (t [0,1506970675,0,0,14344201] 0) (t [1506970675,412772215,0,0,14344201] 0))))) (w 5763210 (b (t [0,0,7680001,0,22024201] 0) (t [0,7680001,0,0,22024201] 0))))) (t [18686017,0,11006017,0,33030217] 0))) (t [0,13257721,2251705,0,35281921] 0))) (w 894210 (b (t [20937721,13257721,0,2251705,35281921] 0) (t [13257721,0,2251705,0,35281921] 0))))) (w 65790 (b (w 894210 (b (t [20937721,0,2251705,34076545,34076545] 0) (t [0,2251705,13130785,13130785,34076545,43359325] 0))) (c [894210,3145914,14024994,34970754,36176130,44253534] 44253535 0))))) (c [982656,1942656,4194360,15073440,36019200,37224576] 37224577 0))) (c [393096,1375752,2335752,11304822,15466536] 29490794 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked47 :
    check factors [(chunkX44,chunkY44,1048573),(chunkX46,chunkY46,1048447)] chunkCert47 chunkX47 chunkY47 429823 = true := by
  decide +kernel
private theorem chunkKill47 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX47 chunkY47 429823 → False := by
  apply sound C factors [(chunkX44,chunkY44,1048573),(chunkX46,chunkY46,1048447)] ?_ chunkCert47 chunkX47 chunkY47 429823 chunkChecked47
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill44 C
  · exact chunkKill46 C

private def chunkX48 : List ℕ := [524221,262111,94207,8191,3967,127,73,37,31,23,19,3]
private def chunkY48 : List ℕ := [10403839,10076179,5077759,2031103,1310719,741679,524287,163819,149503,131071,126943,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert48 : Certificate := (b (d (b u (w 6029250 (b u (w 16743864 (b u (d (d (w 162662694 (b (t [0,7871675905] 0) (t [7871675905,0,99609601,3138350593] 21092106241))))))))))) (w 7806690 (b (w 13139070 (b (w 10789506 (b u (w 26278140 (b u (d (d (d (d (w 961318974 (b (t [0,0,5509660993] 19327352833) (t [0,5509660993] 19327352833))))))))))) (w 1205376 (b (w 9584130 (b u (d (d (d (w 137105406 (b u (w 245497836 (b (d (w 616562730 (b (d (d (d (w 7314865518 (b u (d (t [0,0,147033433411,225853310275] 0))))))) (t [22347251041] 0)))) (t [0,6891684181] 20709376021)))))))))) (w 9584130 (b (d (d (w 191301630 (b (w 137232384 (b (t [3639738361] 0) (t [] 0))) (t [0,0,137232385] 21092106241))))) (t [0,0,472105471,334873087] 0))))))) (w 13139070 (b (t [37067647,1294453693,445272193,628778113] 0) (w 1205376 (b (t [727187437,1293248317,444066817,481689601,627572737] 0) (w 16743864 (b (t [0,1276504453,464945737,610828873] 0) (c [18539226,248775240,327713352,427322952,464945736] 464945737 0))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked48 :
    check factors [] chunkCert48 chunkX48 chunkY48 16121887 = true := by
  decide +kernel
private theorem chunkKill48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX48 chunkY48 16121887 → False := by
  apply sound C factors [] ?_ chunkCert48 chunkX48 chunkY48 16121887 chunkChecked48
  intro X Y N hh
  simp at hh

private def chunkX49 : List ℕ := [23928577,524287,262111,94207,8191,3967,127,73,37,31,23,19,3]
private def chunkY49 : List ℕ := [37067647,20968879,16777183,16121887,10403839,10076179,5077759,2031103,1310719,1048573,741679,524221,163819,149503,131071,126943,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert49 : Certificate := (b (w 9584130 (b u (d (w 72057534 (b u (d (w 184418946 (b (w 245497836 (b u (d (w 616562730 (b u (w 2012217336 (b u (w 3497443656 (b u (w 2742107820 (b (d (d (d (d (w 29634863454 (b (w 78819876930 (b (t [] 0) (t [0,0,0,0,274843828159] 0))) (c [78819876930,353663705088] 12349442875329 0))))))) (d (w 676331562 (b (t [0,1043408615425,0,174548066305,253367943235,253367943235] 0) (t [1043408615425,762356674561,174548066305,253367943235,253367943235] 0))))))))))))))) (w 245497836 (b (d (w 616562730 (b (t [0,22347251041] 0) (t [22347251041] 0)))) (t [0,6891684181] 20709376021))))))))))) (w 9584130 (b (d (w 72057534 (b (d (w 184418946 (b u (d (d (w 67633158 (b (w 301681536 (b (t [] 0) (t [] 0))) (c [301681536] 135291469761 0)))))))) (d (w 47186562 (b (w 137232384 (b (t [3639738361] 0) (t [] 0))) (w 137232384 (b (d (w 184809186 (b (t [0,2934966553] 20250102049) (t [2934966553,68646708949,3674203297,305993809,305993809] 20250102049)))) (t [0,704771809,1010765617,0,704771809] 20954873857))))))))) (t [0,119914687,1482871087,472105471,334873087] 0))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked49 :
    check factors [] chunkCert49 chunkX49 chunkY49 38273023 = true := by
  decide +kernel
private theorem chunkKill49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX49 chunkY49 38273023 → False := by
  apply sound C factors [] ?_ chunkCert49 chunkX49 chunkY49 38273023 chunkChecked49
  intro X Y N hh
  simp at hh

private def chunkX50 : List ℕ := [524287,262111,94207,8191,3967,127,73,37,31,23,19,3]
private def chunkY50 : List ℕ := [16121887,10403839,10076179,5077759,2031103,1310719,1048573,741679,524221,163819,149503,131071,126943,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert50 : Certificate := (b (w 4191696 (b u (w 2959698 (b u (w 13139070 (b u (w 1205376 (b u (w 16743864 (b u (w 18539226 (b u (d (d (w 9567678 (b (w 178547712 (b (w 37622784 (b (t [3639738361] 0) (t [] 0))) (t [23821030321,0,0,6992043541,37622785] 20992496641))) (w 78938112 (b (t [0,0,0,1148698753,137232385,1148698753] 0) (w 99609600 (b (t [0,0,1966825345,37622785,3779073025,1966825345] 0) (w 37622784 (b (w 145883136 (b (t [0,3493855225,0,1783319425,2855235073,1783319425] 0) (t [3493855225,0,864882481,865583233,865583233,864882481] 20808990721))) (t [0,1010765617,1011466369,2422281937,145883137,1010765617] 20954873857))))))))))))))))))))))) (w 4191696 (b (w 2959698 (b u (w 13139070 (b u (w 1205376 (b u (w 16743864 (b (d (d (d (w 79827534 (b (t [3639738361,13454326675,0,0,3741450241] 0) (t [13454326675,0,0,0,3741450241] 0)))))) (w 18539226 (b (t [] 0) (t [0,1151178319,1457872879,446406511,230236015,230236015] 0))))))))))) (w 2959698 (b (w 13139070 (b (w 10789506 (b u (w 26278140 (b u (d (w 19501254 (b u (d (d (d (w 805308942 (b (t [0,0,5509660993] 19327352833) (t [0,5509660993] 19327352833))))))))))))) (w 1205376 hole))) (w 13139070 (b (d (b (t [0,93636547,2588912467,408204547,591710467] 0) (t [0,93636547,2588912467,408204547,591710467] 0))) (w 1205376 (b (t [727187437,129498817,0,444066817,481689601,627572737] 0) (w 16743864 (b (t [0,112754953,2608030873,464945737,610828873] 0) (c [18539226,112754952,248775240,327713352,427322952,464945736] 464945737 0))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked50 :
    check factors [(chunkX49,chunkY49,38273023)] chunkCert50 chunkX50 chunkY50 16777183 = true := by
  decide +kernel
private theorem chunkKill50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX50 chunkY50 16777183 → False := by
  apply sound C factors [(chunkX49,chunkY49,38273023)] ?_ chunkCert50 chunkX50 chunkY50 16777183 chunkChecked50
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill49 C

private def chunkX51 : List ℕ := [262111,94207,8191,3967,127,73,37,31,23,19,3]
private def chunkY51 : List ℕ := [524221,163819,149503,131071,126943,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert51 : Certificate := (b (w 217392 (b u (w 306894 (b u (w 262146 (b u (w 720384 (b u (d (w 1015554 (b u (w 4998420 (b u (w 327660 (b u (w 5718048 (b (w 655296 (b u (w 4191696 (b u (w 11274894 (b u (w 6029250 (b u (w 16743864 (b u (d (w 57738066 (b (d (d (d (w 805308942 (b (w 301681536 (b (t [0,0,0,5805240961] 0) (t [0,0,5805240961,0,1071915649,1071915649] 0))) (c [301681536,1373597184,6106922496,129923014656] 135291469761 0)))))) (d (w 47186562 (b (t [0,7871675905] 0) (w 99609600 (b (t [0,7772066305,742394593,1966825345,742394593] 0) (t [7772066305,742394593,1048388401,3038740993,742394593] 20992496641))))))))))))))))))) (w 655296 hole)))))))))))))))))) (w 217392 (b (d (b u (w 547746 (b (d (d (t [8124415] 0))) (t [] 0))))) (w 569040 (b (w 720384 (b (t [14217721,8454649,0,21897475,21897475,36241921] 0) (t [8454649,0,21897475,14090785,14090785,35036545] 0))) (t [19658161,22617859,720385,8765461,35756929] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked51 :
    check factors [(chunkX50,chunkY50,16777183)] chunkCert51 chunkX51 chunkY51 524287 = true := by
  decide +kernel
private theorem chunkKill51 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX51 chunkY51 524287 → False := by
  apply sound C factors [(chunkX50,chunkY50,16777183)] ?_ chunkCert51 chunkX51 chunkY51 524287 chunkChecked51
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill50 C

private def chunkX52 : List ℕ := [524287,94207,8191,3967,127,73,37,31,23,19,3]
private def chunkY52 : List ℕ := [262111,163819,149503,131071,126943,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert52 : Certificate := (b (w 306768 (b (w 126 (b (w 434784 (b u (w 547746 (b (w 65790 (b u (d (d (w 7861254 (t [1] 0)))))) (w 65790 (b (t [] 0) (t [] 0))))))) (w 434784 (b (w 547746 (b (w 65790 (b u (w 869820 (b (d (d (w 4381974 (b (w 528360 (b u (t [] 0))) (w 528360 (b (t [] 0) (t [] 0))))))) (t [13282111,0,0,13810471] 0))))) (w 65790 (b (w 869820 (b (d (d (w 4910334 (b (t [0,0,0,0,503185441] 0) (t [0,0,0,0,503185441] 0))))) (t [0,0,13810471] 0))) (t [869821,0,14680291] 0))))) (w 547746 (b (w 65790 (b (t [0,14151931,0,14680291] 0) (t [14151931,0,0,14680291] 0))) (t [65791,0,14746081] 0))))))) (w 126 (b (w 434784 (b (w 547746 (b (w 935610 (b (d (d (w 4381974 (b (t [] 0) (t [] 0))))) (t [13282111] 0))) (t [935611] 0))) (t [0,0,0,0,547747] 0))) (t [434785,15728611,0,0,982531] 0))))) (w 306768 (b (w 126 (b (w 262146 (b (w 720384 (b (w 65790 (b (d (d (w 2098182 (b (w 5763072 (b (w 7679754 (b (w 14344446 (b (w 9584130 (b u (t [0,0,0,0,0,2099620351] 0))) (w 9584130 (b (t [0,2324471005,0,0,564509479,564509479] 0) (t [0,2324471005,0,0,564509479,564509479] 0))))) (w 14344446 (b (t [0,0,0,494337799,2109204481,1493155969,494337799] 0) (c [16743864,265519104,494337798,574093608,1493155968,2109204480,2334055134] 2334055135 0))))) (w 7679754 (b (t [23928577,0,0,0,588438055,14344447] 0) (t [0,508682245,0,588438055,31088311,279863551,14344447] 0))))) (w 5763072 (b (w 7679754 (b (t [23928577,0,0,0,588438055,14344447] 0) (t [0,508682245,0,588438055,31088311,279863551,14344447] 0))) (t [516361999,0,0,596117809,7679755,7679755,22024201] 0))))))) (t [14151931,8388859,0,0,21831685,21831685,36176131] 0))) (w 65790 (b (t [0,8388859,0,21831685,14024995,14024995,34970755] 0) (t [8388859,0,0,21831685,14024995,14024995,34970755] 0))))) (w 720384 (b (t [14217721,81854737,65791,21897475,8372737,36241921] 0) (t [81854737,65791,21897475,3046657,8045077,35036545] 0))))) (w 262146 (b (w 720384 (b (t [14217721,8454649,65791,14746081,21897475,21897475,36241921] 0) (t [8454649,65791,14746081,21897475,14090785,14090785,35036545] 0))) (t [786175,15466465,22617859,720385,8765461,35756929] 0))))) (w 126 (b (w 262146 (b (t [9175033,0,22617859,0,720385,14811169,35756929] 0) (t [82575121,22617859,1310401,720385,8765461,35756929] 0))) (t [15728611,22880005,1572547,982531,9027607,36019075] 262147))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked52 :
    check factors [] chunkCert52 chunkX52 chunkY52 741679 = true := by
  decide +kernel
private theorem chunkKill52 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX52 chunkY52 741679 → False := by
  apply sound C factors [] ?_ chunkCert52 chunkX52 chunkY52 741679 chunkChecked52
  intro X Y N hh
  simp at hh

private def chunkX53 : List ℕ := [1310719,131071,126943,8191,3967,127,73,37,31,23,19,3]
private def chunkY53 : List ℕ := [4194271,2991103,1074559,1048447,942079,741679,524287,429823,262111,235519,163819,149503,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert53 : Certificate := (b (w 1572780 (b u (w 4190172 (b u (d (w 794628 (b (w 4980990 (b u (d (d (w 106887174 (b (t [0,11991488881,0,0,1500579841,1500579841] 0) (t [11991488881,0,487461121,0,926176129,487461121] 0))))))) (w 4980990 (b (w 28835328 (b (d (w 125762562 (b u (d (w 16908282 (b u (w 210573576 (b u (d (w 652602882 (b (w 2012184576 (b (w 101744640 (b (d (t [0,0,0,90260666947,0,53217276163,0,53217276163] 0)) (t [0,0,94522079809,0,57478689025,132087152641,132087152641,57478689025] 0))) (w 101744640 (b (t [0,0,94522079809,0,57478689025,0,0,57478689025] 0) (c [3992928768,19469819328,57478689024,81637859328,90663515904,94522079808,132087152640] 191763578834 0))))) (w 2012184576 (b (t [0,94623824449,0,57580433665,132188897281,101744641,57580433665] 0) (t [94623824449,0,57580433665,4094673409,132188897281,101744641,19571563969] 0)))))))))))))) (t [0,0,2080096771,192870913,2080096771,4194304513,680332033] 0))) (w 28835328 (b (c [192870912,236683776,469758456,680332032,1119047040,1693450752] 3019875794 0) (t [0,2080096771,192870913,2080096771,236683777,236683777,680332033] 0)))))))))))) (w 1572780 (b (w 4190172 (b u (d (w 5775618 (b (t [0,0,0,221706241] 0) (t [0,0,221706241,0,265519105,265519105] 0)))))) (w 4190172 (b (d (w 794628 (b (w 4980990 (b (t [0,0,2041560961] 0) (t [0,2041560961,0,0,1722286081] 0))) (w 4980990 (b (t [0,2041560961,0,28835329,2108932099] 0) (t [2041560961,0,28835329,2108932099,265519105,265519105] 0)))))) (d (w 794628 (b (t [0,0,226687231,0,4980991,714148351] 0) (t [0,33816319,226687231,0,270500095,4980991,714148351] 0)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked53 :
    check factors [] chunkCert53 chunkX53 chunkY53 10485751 = true := by
  decide +kernel
private theorem chunkKill53 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX53 chunkY53 10485751 → False := by
  apply sound C factors [] ?_ chunkCert53 chunkX53 chunkY53 10485751 chunkChecked53
  intro X Y N hh
  simp at hh

private def chunkX54 : List ℕ := [1048447,149503,126943,8191,3967,127,73,37,31,23,19,3]
private def chunkY54 : List ℕ := [942079,524287,262111,235519,163819,131071,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert54 : Certificate := (b (w 786174 (b u (w 894210 (b u (d (w 4503546 (b (w 5762952 (b u (d (d (c [86900238,194984454,682445574,815278854] 2924766404 0))))) (w 5762952 (b (t [0,0,0,135646345,135646345] 0) (t [0,0,135646345,243730561,135646345] 0)))))))))) (w 786174 (b (w 893166 (b (w 1044 (b u (d (d (w 4284294 (b (w 7671768 (b u (d (d (d (w 83721666 (b (t [0,1804748557,257525395,257525395] 0) (t [1804748557,1255824781,257525395,257525395] 0)))))))) (w 7671768 (b (t [0,508690351,236058793,508690351,723519913] 0) (t [251164957,508690351,236058793,508690351,251164957] 0))))))))) (w 1044 (b (d (w 5978034 (b u (w 4288464 (b (w 7680120 (b u (d (d (d (w 47857662 (b (t [7417935409,1840545745] 0) (t [85685821,5886490705,2444734801] 0)))))))) (w 7680120 (b (w 16692936 (b (t [] 0) (t [1873684081,0,0,219357505] 0))) (t [215359417,0,0,16692937] 0)))))))) (d (w 4421634 (b (t [72826873,0,0,5844865] 0) (w 1556400 (b (t [0,520650583,4288465,520650583] 0) (t [470325151,139934809,4288465,17950801,17950801] 0)))))))))) (w 893166 (b (w 1044 (b (d (d (w 4284294 (b (w 7671768 (b (t [0,0,8353] 0) (t [0,8353] 0))) (t [7680121,7671769,0,243730561] 0))))) (t [20929369,0,13257601] 0))) (w 1044 (b (t [20937721,0,8969137,13257601] 0) (t [0,8969137,13257601,7412737,26919937] 0))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked54 :
    check factors [] chunkCert54 chunkX54 chunkY54 1310719 = true := by
  decide +kernel
private theorem chunkKill54 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX54 chunkY54 1310719 → False := by
  apply sound C factors [] ?_ chunkCert54 chunkX54 chunkY54 1310719 chunkChecked54
  intro X Y N hh
  simp at hh

private def chunkX55 : List ℕ := [429823,262111,126943,8191,3967,127,73,37,31,23,19,3]
private def chunkY55 : List ℕ := [235519,163819,149503,131071,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert55 : Certificate := (w 94398 (b (w 66 (b u (d (w 262146 (b u (d (w 817146 (b (d (w 3526674 (b (w 5844864 (b (t [0,66982009] 0) (t [66982009,0,0,243730561] 0))) (t [0,0,5844865] 0)))) (d (w 1719294 (b (t [266490229,0,7652245] 0) (t [0,0,7652245,1807381] 0)))))))))))) (w 66 (b (d (b u (w 262146 (b u (d (w 817146 (b (d (w 3526674 (b (w 5844864 (b (w 528480 (b u (d (t [2046279619,49676347] 0)))) (w 528480 (b (d (d (t [0,16121983,0,0,192870535] 0))) (t [66453529,0,0,0,243202081] 0))))) (w 5844864 (b (w 528480 (b (w 4191696 (b (t [] 0) (t [0,304005181,0,0,644876881] 0))) (t [308196877,0,150994657,4191697,649068577] 0))) (w 528480 (b (w 4191696 (b (t [0,0,0,239010385] 0) (t [0,0,0,19652881,644876881] 0))) (t [0,150994657,4191697,23844577,649068577] 0)))))))) (d (w 1719294 (b (t [266490229,8180725,0,7652245] 0) (w 1807380 (b (t [72826873,6373345,0,0,5844865] 0) (t [6373345,0,10565041,5844865] 0))))))))))))) (d (w 262146 (b (t [9175033,2127865,0,14937985] 0) (t [2127865,19658161,14937985,9093121] 0))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked55 :
    check factors [] chunkCert55 chunkX55 chunkY55 429823 = true := by
  decide +kernel
private theorem chunkKill55 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX55 chunkY55 429823 → False := by
  apply sound C factors [] ?_ chunkCert55 chunkX55 chunkY55 429823 chunkChecked55
  intro X Y N hh
  simp at hh

private def chunkX56 : List ℕ := [524221,262111,126943,8191,3967,127,73,37,31,23,19,3]
private def chunkY56 : List ℕ := [429823,235519,163819,149503,131071,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert56 : Certificate := (b (w 217392 (b u (w 200400 (b u (w 106494 (b u (w 25986 (b u (w 236160 (b (d (w 369666 (b u (d (w 4503546 (b (w 5762952 (b u (w 528480 (b u (d (w 4718658 (b (w 9955308 (b u (t [0,0,0,2082205813,211750933,2082205813,699212053] 0))) (w 9955308 (b (c [211750932,255563796,1137927060,1176506100] 3038384853 0) (t [0,1176506101,2082205813,211750933,255563797,255563797,699212053] 0)))))))))) (w 5762952 (b (w 528480 (b (d (w 4718658 (b u (w 9955308 (b u (c [255563796,1712330772,2031605652,2082205812] 2170274894 0)))))) (d (w 4718658 (b (w 9955308 (c [0,2031605652,2082205812] 2170274894 0)) (c [9955308,265519104,1186461408] 1722286034 0)))))) (w 528480 (b (d (w 4718658 (b (w 9955308 (b (t [0,0,0,2636124181,211750933] 0) (t [0,0,2636124181,2082205813,211750933,2082205813,699212053] 0))) (c [9955308,221706240,265519104,709167360,1147882368] 1722286034 0)))) (c [21495840,31451148,243202080,287014944,730663200] 754973234 0))))))))))) (d (w 369666 (b (t [20937721,13786081,0,13257601,35281921] 0) (t [13786081,45237229,13257601,7412737,35281921,26919937] 0)))))))))))))) (w 217392 (b (d (b (d (b (t [0,45261619,13281991,45261619] 0) (t [0,45261619,13281991,45261619] 0))) (t [0,46744975,14765347,46744975] 0))) (w 200400 (b (t [0,0,15306625,0,37330945] 0) (w 132480 (b (t [1074559,0,15174145] 0) (c [1916544,9329280,15174144,28836480,37198464] 37198465 236161))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked56 :
    check factors [] chunkCert56 chunkX56 chunkY56 524287 = true := by
  decide +kernel
private theorem chunkKill56 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX56 chunkY56 524287 → False := by
  apply sound C factors [] ?_ chunkCert56 chunkX56 chunkY56 524287 chunkChecked56
  intro X Y N hh
  simp at hh

private def chunkX57 : List ℕ := [126943,8191,3967,127,73,37,31,23,19,3]
private def chunkY57 : List ℕ := [235519,163819,149503,131071,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert57 : Certificate := (b (w 167712 (b hole (w 94398 (b (w 66 hole) (w 66 (b (w 217392 (b (w 306894 (b (w 434784 (b u (t [0,0,0,14765347] 0))) (w 434784 (b (d (b (t [0,13810471,0,13281991] 0) (t [0,13810471,0,13281991] 0))) (t [0,15293827,0,14765347] 0))))) (w 200400 (b (w 106494 (b (t [0,0,0,15200131,0,37224451] 0) (t [0,15728611,0,15200131,0,37224451] 0))) (w 106494 (b (w 25986 (b (d (b (d (b (t [0,0,0,11950471] 0) (t [64473511,0,0,11950471] 0))) (t [32236771,0,0,14099587] 0))) (w 236160 (b (d (c [369666,7864314,13627266,35651586] 117964664 0)) (t [82575121,19658161,14937985,1680385,36962305,1680385] 0))))) (w 25986 (b (t [1074559,15702625,0,15174145] 0) (c [1916544,9329280,15174144,15702624,19894320,28836480] 28836481 236161))))))))) (w 217392 (b (t [741679,0,15507025] 0) (w 200400 (b (t [0,0,15306625,0,37330945] 0) (c [132480,2049024,9461760,15306624,20026800] 20026801 368641))))))))))) (w 167712 (b (w 94464 (b (w 524160 (b (w 126 (b (w 262146 (b (w 786174 (b (t [0,8388859,0,1341691,14151811] 0) (t [8388859,0,0,1341691,14151811] 0))) (t [82575121,786175,2127865,14937985,9093121] 0))) (w 262146 (b (t [9175033,786175,15466465,2127865,14937985] 0) (t [786175,15466465,2127865,14937985,9093121] 0))))) (w 126 (b (t [0,2390011,15200131,1572547,9355267] 262147) (t [15728611,2390011,15200131,1572547,9355267] 262147))))) (t [2914297,15724417,524161,9879553] 786433))) (w 94464 (b (w 217392 (b (w 306768 (b (w 126 (b (t [0,1048321,434785,15200131] 0) (t [1048321,434785,15728611,15200131] 0))) (t [434911,127,15200257] 0))) (w 200400 (b (t [0,106495,15306625,106369,0,37330945] 0) (w 106368 (b (w 126 (b (w 25986 (b (t [1074559,0,1022335,15174145] 0) (t [0,1022335,15174145,1916545,37198465,1916545] 236161))) (c [25986,1048320,1942530,9355266,15200130,15728610] 15728611 262147))) (w 126 (b (c [25986,1572546,1942530,9355266,15200130,28862466] 28862467 262147) (c [25986,1572546,1942530,9355266,15200130,15728610] 15728611 262147))))))))) (w 217392 (b (t [741679,15507025,306769] 0) (t [15507025,306769,2249425,332881,200401] 569041))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked57 :
    check factors [(chunkX55,chunkY55,429823),(chunkX56,chunkY56,524287)] chunkCert57 chunkX57 chunkY57 262111 = true := by
  decide +kernel
private theorem chunkKill57 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX57 chunkY57 262111 → False := by
  apply sound C factors [(chunkX55,chunkY55,429823),(chunkX56,chunkY56,524287)] ?_ chunkCert57 chunkX57 chunkY57 262111 chunkChecked57
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill55 C
  · exact chunkKill56 C

private def chunkX58 : List ℕ := [126943,8191,3967,127,73,37,31,23,19,3]
private def chunkY58 : List ℕ := [149503,131071,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert58 : Certificate := (b (d (w 102186 (b (w 94464 (b u (d (d (w 1341438 (b u (d (d (w 2494374 (b (t [] 0) (t [0,0,243730561] 0))))))))))) (w 94464 (b (d (b u (d (w 893958 (b (d (d (w 4284294 (b (w 528480 (b (w 7151640 (b (w 14344200 (b u (t [0,0,2041560961,344408161,344408161] 0))) (w 14344200 (b (t [0,0,2041560961] 0) (t [0,2041560961,398428015,344408161,344408161] 0))))) (w 7151640 (b (t [0,0,1200805609,358752361,14344201] 0) (t [0,412772215,1200805609,358752361,14344201] 0))))) (w 528480 (b (w 7151640 (b (t [0,0,358752361,236050441,14344201] 0) (t [0,412772215,358752361,236050441,14344201] 0))) (t [7151641,0,365904001,243202081,21495841] 0))))))) (t [13786081,0,13257601,0,35281921] 0)))))) (t [0,15724417,2466817,0,2466817] 0)))))) (w 71700 (b (w 26592 (b (d (b u (w 66 (b u (t [0,0,15724417] 0))))) (d (w 66 (b (w 524160 (b (w 126 (b (w 1048320 (b u (t [0,0,0,14151811,0,36176131] 0))) (t [1048321,15728611,0,15200131,0,37224451] 0))) (t [127,0,15200257,0,0,37224577] 0))) (t [0,15724417,524161] 0)))))) (w 26592 hole))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked58 :
    check factors [(chunkX57,chunkY57,262111)] chunkCert58 chunkX58 chunkY58 163819 = true := by
  decide +kernel
private theorem chunkKill58 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX58 chunkY58 163819 → False := by
  apply sound C factors [(chunkX57,chunkY57,262111)] ?_ chunkCert58 chunkX58 chunkY58 163819 chunkChecked58
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill57 C

private def chunkX59 : List ℕ := [126943,8191,3967,127,73,37,31,23,19,3]
private def chunkY59 : List ℕ := [94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert59 : Certificate := (b (w 18432 (b u (w 14316 (b u (w 71700 (b u (w 26592 (b u (w 167712 (b u (w 94464 (b u (w 217392 (b u (w 200400 (b u (w 106368 (b u (w 26112 (b u (w 236160 (b (d (w 369666 (b u (w 1203168 (b u (d (w 2097210 hole))))))) (w 1310400 (b (w 369984 (b (w 1203168 (b u (d (w 7860162 (b (w 7680120 (b (w 14344200 (b (t [0,0,2041560961,0,28835329] 0) (t [0,2041560961,0,28835329] 0))) (t [0,412772215,0,43179529,14344201] 0))) (t [7680121,0,50859649,243730561,22024321] 0)))))) (w 1203168 (b (t [29359897,0,12054433,0,34078753] 0) (c [7864260,12054432,29097762,34078752,62914080] 188742194 0))))) (w 369984 (b (w 1203168 (b (d (w 7860162 (b (t [308725357,17305465,7680121,25689217,22024321] 0) (t [17305465,7680121,24373057,25689217,22024321] 0)))) (t [19734553,62914081,12054433,37743649,34078753] 0))) (w 1203168 (b (t [29359897,12054433,37743649,6209569,34078753,25716769] 0) (t [7864261,12054433,37743649,6209569,34078753,7864261] 0))))))))))))))))))))))))))))) (w 18432 (b (w 14316 (b u (w 71700 (b u (w 26592 (b u (d (w 66 (b u (w 417792 (b (w 106368 (b u (t [0,0,15200257] 0))) (w 106368 (b (w 262272 hole) (w 262272 (b (d (c [369666,7864314,13627266] 117964664 0)) (w 1310400 (b (c [369984,13627584] 117950354 0) (c [368940,369984,7782720,9339120,13627584] 13627585 0)))))))))))))))))) (w 14316 hole))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked59 :
    check factors [(chunkX53,chunkY53,10485751),(chunkX54,chunkY54,1310719),(chunkX58,chunkY58,163819)] chunkCert59 chunkX59 chunkY59 131071 = true := by
  decide +kernel
private theorem chunkKill59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX59 chunkY59 131071 → False := by
  apply sound C factors [(chunkX53,chunkY53,10485751),(chunkX54,chunkY54,1310719),(chunkX58,chunkY58,163819)] ?_ chunkCert59 chunkX59 chunkY59 131071 chunkChecked59
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill53 C
  · exact chunkKill54 C
  · exact chunkKill58 C

private def chunkX60 : List ℕ := [524287,149503,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY60 : List ℕ := [14598559,12058531,11960239,10403839,10076179,5077759,4194271,2991103,2990059,2621119,2031103,1310719,1048573,1048447,942079,912409,262111,235519,163819,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert60 : Certificate := (b (w 655296 (b (w 13369146 (b (w 2097444 (b u (t [] 0))) (w 2097444 (b (w 9694146 (b (w 25170432 (b u (d (d (c [611840262,2818550790,3589855146,3858769542] 12079503044 0))))) (w 18355200 (b (w 6815232 (b u (t [1862271457,4060094593,0,0,2080096771,2080096771] 0))) (w 6815232 (b (d (w 33534978 (b (c [369115128,712521984,3959451264] 7548825554 0) (w 73420800 (b (t [241172479,295694329,3886030465,0,9555460105,9555460105] 0) (t [295694329,3886030465,0,639101185,429834241,639101185] 0)))))) (t [4060094593,0,813165313,2080096771,100643329,174064129] 0))))))) (w 9694146 (b (w 25170432 (c [0,813165312] 3019875794 0)) (w 18355200 (b (t [1869086689,0,0,0,6815233,2086912003] 0) (t [0,0,819980545,6815233,107458561,180879361] 0))))))))) (w 13369146 (b (t [0,2097445] 0) (w 2097444 (b (w 9694146 (b (t [0,0,0,838335745,25170433,838335745] 0) (w 18355200 (b (t [1869086689,0,0,0,6815233,2086912003] 0) (t [0,60292891,819980545,6815233,107458561,60292891] 0))))) (w 9694146 (b (t [0,0,0,838335745,25170433,838335745] 0) (t [0,78648091,838335745,25170433,125813761,18355201] 0))))))))) (w 655296 (b (w 13133856 (b (t [927242209,0,0,37197313,0,490051585] 0) (w 235290 (b (t [0,0,121748719,0,489816295,121748719] 0) (w 3145704 (b (t [0,0,846981631,8645887,486670591,27001087] 0) (w 8645886 (b (c [4412508,25170432,109957128,478024704,699668928,838335744,997979394] 997979395 0) (w 4412508 (b (t [0,0,0,20757925,121401253] 0) (t [0,105544621,20757925,121401253,473612197,105544621,13942693] 0))))))))))) (w 13133856 (b (t [927242209,0,0,37197313,0,490051585] 0) (w 235290 (b (t [0,0,121748719,0,489816295,121748719] 0) (w 3145704 (b (t [0,87293977,846981631,8645887,486670591,27001087] 0) (w 8645886 (b (c [4412508,25170432,109957128,478024704,699668928,838335744,997979394] 997979395 0) (c [4412508,18355200,25170432,78648090,109957128,125813760,125833920] 125833921 0))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked60 :
    check factors [] chunkCert60 chunkX60 chunkY60 16121887 = true := by
  decide +kernel
private theorem chunkKill60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX60 chunkY60 16121887 → False := by
  apply sound C factors [] ?_ chunkCert60 chunkX60 chunkY60 16121887 chunkChecked60
  intro X Y N hh
  simp at hh

private def chunkX61 : List ℕ := [524287,149503,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY61 : List ℕ := [10403839,10076179,5077759,4194271,2991103,2990059,2621119,2031103,1310719,1048573,1048447,942079,912409,262111,235519,163819,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert61 : Certificate := (b (w 98292 (b (w 4063356 (b u (w 655296 (b u (t [0,0,0,0,503185441] 0))))) (w 4063356 (b (w 655296 (b u (w 15466590 (b (d (w 2620806 (b u (t [4060094593,0,0,2080096771,2080096771] 0)))) (t [0,0,0,34864579] 0))))) (w 655296 (b (w 16514850 (b (d (t [0,0,0,2922836059,453378559,2922836059] 0)) (w 13058394 (b (w 20757924 (b (d (d (d (w 6 (b (d (d (w 16422 (b u (d (w 1828675074 (b (d (b u (t [] 0))) (t [0,0,0,18370927105] 0)))))))) (t [0,0,0,5586775561] 0)))))) (t [0,0,0,2080096771,2080096771] 0))) (w 20757924 (b (t [469758457,0,0,2922311773,452854273,674498497,674498497] 0) (t [0,0,972808963,2080096771,452854273,674498497,674498497] 0))))))) (w 16514850 (b (t [0,0,0,0,486670591] 0) (c [13058394,33816318,486670590,708314814,1006625280] 1498141484 0))))))))) (w 98292 (b (w 4063356 (b (w 655296 (b u (w 15466590 (b (w 9694146 (b u (d (d (w 6 (b u (w 20160 (b u (t [3959431105,0,0,9628860745,503234881] 0))))))))) (w 9694146 (b (t [] 0) (t [0,0,125833921,0,125813761] 0))))))) (w 655296 (b (d (w 8383554 (b (d (w 68019210 (b (t [0,0,0,0,368067577] 0) (t [0,0,0,0,368067577,4109517817] 0)))) (c [109957128,125813760,478024704,623907840,629068800] 2642088897 0)))) (t [0,150994657,135117865,25160737,503185441,135117865] 0))))) (w 2540028 (b (w 2178624 (b (w 16514850 (b (t [] 0) (c [33816318,118603014] 2097398079 0))) (c [16514850,50331168,135117864] 1056962529 0))) (w 1523328 hole))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked61 :
    check factors [(chunkX60,chunkY60,16121887)] chunkCert61 chunkX61 chunkY61 11960239 = true := by
  decide +kernel
private theorem chunkKill61 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX61 chunkY61 11960239 → False := by
  apply sound C factors [(chunkX60,chunkY60,16121887)] ?_ chunkCert61 chunkX61 chunkY61 11960239 chunkChecked61
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill60 C

private def chunkX62 : List ℕ := [524287,149503,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY62 : List ℕ := [2031103,1310719,1048573,1048447,942079,912409,262111,235519,163819,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert62 : Certificate := (w 590016 (b u (w 368940 (b u (w 1044 (b u (w 1203168 (b u (w 883488 (b u (w 4998420 (b (w 1982352 (b u (w 4718652 (b (d (w 33553986 (b (d (d (c [268433406,611840262,3439600470,9528199182] 12079503044 0))) (t [0,3640925521,813165313,2080096771,2080096771,813165313] 0)))) (t [0,0,863496481,50331169] 0))))) (w 327660 (b (w 1654692 (b (w 4718652 (b u (d (d (w 16121982 (b u (d (d (w 187039782 (b (d (d (w 67633158 (b (w 2012217336 (b (d (w 1477230618 (b u (t [0,0,385337311225,331116363769] 0)))) (c [5636931600] 262061161929 0))) (c [2012217336,7649148936] 135291469761 0))))) (t [0,0,0,9276669961,9276669961,16116810241] 0))))))))))) (w 4718652 (b (d (w 33553986 (b (w 16122360 (b u (d (d (w 187039782 (b (c [16904184,360311040,3308650128,3639738360,9276669960] 23398318034 0) (t [16904185,0,3308650129,360311041,2469457501,2469457501,360311041] 0))))))) (w 16122360 (b (t [2580152041,0,797042953,956686603,2063974411,436731913,797042953] 0) (t [0,3745382041,797042953,956686603,2063974411,436731913,797042953] 0)))))) (t [66453529,0,863496481,50331169,0,503185441] 0))))) (w 1556400 hole)))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked62 :
    check factors [(chunkX61,chunkY61,11960239)] chunkCert62 chunkX62 chunkY62 2031103 = true := by
  decide +kernel
private theorem chunkKill62 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX62 chunkY62 2031103 → False := by
  apply sound C factors [(chunkX61,chunkY61,11960239)] ?_ chunkCert62 chunkX62 chunkY62 2031103 chunkChecked62
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill61 C

private def chunkX63 : List ℕ := [4194271,1310719,1048447,149503,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY63 : List ℕ := [2991103,2096893,2031103,942079,912409,524287,262111,235519,163819,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert63 : Certificate := (d (w 2097210 (b (w 5636136 (b u (d (w 1310394 (b (w 12796260 (b u (d (w 59194194 (b (d (w 216172530 (b (d (w 33808098 (b u (d (w 16962 (b u (w 939499716 (b u (w 1072717620 (b (d (w 269475858 (b u (d (d (w 27384590598 (b (t [0,0,0,0,75681943297] 0) (w 24159170304 (t [0,3491532874753,0,1,51522772993,3491532874753] 0))))))))) (d (w 269475858 (b (t [0,182757367441,0,0,53151224065,53151224065] 0) (t [182757367441,0,0,53151224065,128833167361,53151224065] 0)))))))))))))) (d (w 33808098 (b (d (w 16962 (b (t [0,0,0,59592618241,6441394177,0,59592618241] 0) (t [0,0,59592618241,6441394177,0,59592618241] 0)))) (c [2013250020,7515144480] 48318000434 0))))))) (d (w 216172530 (b (w 360311040 (b (t [6161915641,3279427321,193459681,0,3380614945,3380614945] 0) (t [3279427321,193459681,0,3380614945,0,3380614945,2206709701] 0))) (w 221644224 (b (t [0,332126497,0,7847270977] 0) (t [332126497,0,3519281761,138666817,11124102721,3519281761,138666817] 0))))))))))) (w 12796260 (b (t [] 0) (t [0,0,0,105544621,473612197,105544621,695256421] 0)))))))) (w 5636136 (b (d (b (w 1310394 (b (t [1040179177,0,0,0,846719497,846719497] 0) (t [0,0,0,0,846719497,846719497] 0))) (t [0,1310395,0,0,848029891,848029891] 0))) (c [17432280,30228540,135773160,503840736] 725484914 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked63 :
    check factors [] chunkCert63 chunkX63 chunkY63 4194271 = true := by
  decide +kernel
private theorem chunkKill63 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX63 chunkY63 4194271 → False := by
  apply sound C factors [] ?_ chunkCert63 chunkX63 chunkY63 4194271 chunkChecked63
  intro X Y N hh
  simp at hh

private def chunkX64 : List ℕ := [2096893,2031103,1048447,149503,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY64 : List ℕ := [2991103,2990059,1310719,942079,912409,524287,262111,235519,163819,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert64 : Certificate := (w 1203168 (b u (d (w 2015298 (b (w 1654692 (b u (w 4190292 (b (d (d (w 2113062 (b u (w 16122360 (b u (t [0,3745382041,0,797042953,3003753481,797042953] 0))))))) (t [66981889,0,0,864024841,50859529] 0))))) (w 1556400 (b (w 98292 (b u (w 4190292 (b (d (w 794388 (b u (d (w 524286 (b (d (d (w 264177420 (b (w 4255986 (b (t [0,16506679465,5442700057,5586775561,5442700057] 0) (t [16506679465,0,5442700057,5586775561,5442700057] 0))) (c [4255986,3728802042,5446956042,5591031546,23961958650] 23967486944 0))))) (t [0,0,465502471,3019875841,465502471] 0))))))) (d (w 794388 (b (t [] 0) (t [0,499318789,0,33816319,499318789] 0)))))))) (w 98292 (b (w 4190292 (b (d (d (d (w 21904470 (b (t [0,1148010793,0,2532127993] 0) (t [1148010793,0,380715775,0,380715775] 0)))))) (t [0,516361999,0,135646225,135646225] 0))) (w 4190292 (b (w 13662216 (b (t [927242209,0,0,0,37197313] 0) (w 235290 (b (t [0,0,502464493,121748719,121748719] 0) (w 3145704 (b (t [0,1266613807,448993357,846981631,27001087] 0) (t [1266613807,448993357,118603015,33816319,118603015,27001087] 0))))))) (w 13662216 (b (t [927242209,0,0,0,37197313] 0) (w 235290 (b (t [0,502464493,0,121748719,121748719] 0) (c [3145704,30146790,36962022,121748718,211026150,452139060] 452139061 0))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked64 :
    check factors [] chunkCert64 chunkX64 chunkY64 2991103 = true := by
  decide +kernel
private theorem chunkKill64 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX64 chunkY64 2991103 → False := by
  apply sound C factors [] ?_ chunkCert64 chunkX64 chunkY64 2991103 chunkChecked64
  intro X Y N hh
  simp at hh

private def chunkX65 : List ℕ := [2031103,1048447,149503,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY65 : List ℕ := [2096893,1310719,942079,912409,524287,262111,235519,163819,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert65 : Certificate := (b (w 1044 (b u (w 1203168 (b (d (w 7860282 (b (w 7671648 (b u (w 9633696 (b u (d (d (d (w 6652098 (b (t [0,0,0,3985803181,3985803181] 0) (t [5704481437,0,1255824781,3985803181,3985803181,5704481437] 0)))))))))) (w 7671648 (b (w 9633696 (b u (t [] 0))) (w 9633696 (b (t [1040179177,241531261,0,0,0,241531261] 0) (t [0,241531261,0,0,0,241531261] 0)))))))) (d (w 3669990 (b (t [0,11861941,4190293] 0) (c [4190292,11861940,21233502,55049820,263026896] 542633894 0)))))))) (w 1044 (b (w 1203168 (b (d (w 3571698 (b u (w 4288584 (b (w 7680000 (b u (w 9625344 (b u (d (d (w 105071574 (b (t [7417935409,0,0,8349589585] 0) (t [1060617601,0,5886490705,1102723921] 0))))))))) (w 7680000 (b (w 9625344 (b u (t [1880751673,0,0,1308457993] 0))) (w 9625344 (b (t [637529173,205734073,0,1308457993] 0) (t [0,205734073,0,1308457993] 0)))))))))) (d (w 3571698 (b (w 4288584 (b (t [0,0,7680001,0,50859529] 0) (t [0,7680001,0,0,50859529] 0))) (t [11968585,4288585,0,0,55148113] 0)))))) (w 1203168 (b (d (w 2015298 (b (t [72826873,23150329,5844985] 0) (w 1556400 (b (t [0,21593929,4288585] 0) (t [21593929,4288585,0,139934809,17950801,17950801] 0)))))) (d (w 2015298 (b (t [72826873,5844985,0,0,1654693,1654693] 0) (w 1556400 (b (t [0,4288585,0,98293,21331795,98293] 0) (t [4288585,0,139934809,98293,17950801,98293] 0)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked65 :
    check factors [] chunkCert65 chunkX65 chunkY65 2990059 = true := by
  decide +kernel
private theorem chunkKill65 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX65 chunkY65 2990059 → False := by
  apply sound C factors [] ?_ chunkCert65 chunkX65 chunkY65 2990059 chunkChecked65
  intro X Y N hh
  simp at hh

private def chunkX66 : List ℕ := [2096893,1048447,149503,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY66 : List ℕ := [2990059,2031103,1310719,942079,912409,524287,262111,235519,163819,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert66 : Certificate := (b (w 1203168 (b (w 883488 (b u (d (w 1804722 (b (d (w 8346 (b u (w 9625344 (b u (d (d (d (w 251529294 (b (d (d (w 67633158 (b u (w 2012217336 (b u (w 1963941384 (b u (w 2136576 (b u (t [0,18368790529,131312093185] 0))))))))))) (t [5603679745,0,5605816321,16116786439,16116786439] 0))))))))))) (d (w 8346 (b (w 9625344 (b (t [637529173,1880751673,0,0,486408457] 0) (t [1880751673,0,0,0,486408457] 0))) (t [9625345,215359417,0,0,496033801] 0))))))))) (w 883488 (b (d (b (d (w 3617790 (b u (d (w 19250706 (b (t [469758457] 0) (t [] 0))))))) (t [0,13773307,0,0,56952835] 0))) (t [18851065,0,6882481,62030593] 0))))) (w 1203168 (b (w 883488 (b (d (b (t [0,23398651,522455305,141739531,141739531] 0) (t [0,23398651,522455305,141739531,141739531] 0))) (w 4998420 (b (t [0,23477989] 0) (w 327660 (b (t [72826873,23150329,0,0,509558785] 0) (w 1556400 (b (c [4161648,21593928,34390188,508002384,520650582] 538210754 0) (w 2638320 (b (t [0,18955609,518012263,137296489,137296489] 0) (t [18955609,467686831,137296489,1523329,1523329,15312481] 0))))))))))) (w 883488 (b (d (b (c [1903014,23136516,56952834,141739530] 456998264 0) (t [0,522455305,141739531,1903015,23136517,1903015] 0))) (w 4998420 (b (t [0,0,0,1982353,1982353] 0) (w 327660 (b (t [72826873,0,0,1654693,509558785,1654693] 0) (w 1556400 (b (c [98292,4161648,21331794,34390188,55148112,508002384] 508002385 0) (t [470325151,139934809,98293,2638321,4161649,98293] 0))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked66 :
    check factors [] chunkCert66 chunkX66 chunkY66 2991103 = true := by
  decide +kernel
private theorem chunkKill66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX66 chunkY66 2991103 → False := by
  apply sound C factors [] ?_ chunkCert66 chunkX66 chunkY66 2991103 chunkChecked66
  intro X Y N hh
  simp at hh

private def chunkX67 : List ℕ := [1048447,149503,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY67 : List ℕ := [2031103,1310719,942079,912409,524287,262111,235519,163819,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert67 : Certificate := (b (w 893166 (b (w 1044 (b u (w 1203168 (b (d (w 7733346 (b (w 7798584 (b u (w 8323302 (b u (w 1310394 (b u (t [0,0,241531261,0,241531261] 0))))))) (w 7798584 (b (w 9633696 (b (w 12796260 (b u (d (d (d (w 149159214 (b (t [3639738361,553770721,5555837011,12648199,12648199,2567020741] 0) (c [12648198,221644224,553770720,2567020740,3741450240,5555837010] 5555837011 0)))))))) (w 12796260 (b (t [] 0) (t [0,0,486260395,473612197,486260395,695256421] 0))))) (w 9633696 (b (w 12796260 (b (t [0,1027382917,1484559781] 0) (t [1027382917,228735001,486260395,473612197,486260395,228735001] 0))) (c [12796260,241531260,486408456,499056654,708052680,1497356040] 1497356041 0)))))))) (d (w 3669990 (b (c [4063356,11861940,507904092,520552290] 759687453 0) (w 4063356 (b (t [16121887,7798585,0,50986465,258963541] 0) (t [7798585,516488935,17170147,30228541,17170147,30228541] 0)))))))))) (w 1044 hole))) (w 893166 (b (w 1044 (b (w 1203168 (b (d (d (w 7143390 (b (t [0,9633697,8353,0,496042153] 0) (t [9633697,8353,0,0,496042153] 0))))) (t [19734553,19726201,0,62914081] 0))) (w 1203168 (b (t [29359897,19726201,0,11927617,11927617,42156157] 0) (t [19726201,0,7864261,11927617,11927617,7864261] 0))))) (w 1044 (b (w 1203168 (b (w 883488 (b (t [5077759,28476409,18851065] 0) (t [28476409,18851065,0,6882481] 0))) (t [19734553,0,7765969,62914081,883489] 0))) (w 1203168 (b (w 883488 (b (t [5077759,28476409,0,146817289,146817289] 0) (t [28476409,0,6882481,4998421,4998421,9520801] 0))) (t [0,7765969,7864261,883489,5881909,7864261] 0))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked67 :
    check factors [(chunkX66,chunkY66,2991103)] chunkCert67 chunkX67 chunkY67 2096893 = true := by
  decide +kernel
private theorem chunkKill67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX67 chunkY67 2096893 → False := by
  apply sound C factors [(chunkX66,chunkY66,2991103)] ?_ chunkCert67 chunkX67 chunkY67 2096893 chunkChecked67
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill66 C

private def chunkX68 : List ℕ := [149503,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY68 : List ℕ := [942079,912409,524287,262111,235519,163819,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert68 : Certificate := (b (w 262272 (b (w 720384 (b u (w 65790 (b u (w 894210 (b (w 1203168 (b u (d (w 2097210 (b u (d (w 2957322 (b u (d (t [0,2636494867,0,0,19250707,472104979] 0)))))))))) (w 1203168 (b hole (d (w 2097210 (b (w 1572780 (b (c [4063356,139836516,507904092] 759687453 0) (w 4063356 (b (t [16121887,0,0,864151777,50986465] 0) (t [0,0,135773161,17170147,30228541,17170147,30228541] 0))))) (w 1572780 (b (t [0,0,0,139836517,4063357,4063357] 0) (t [0,0,139836517,21233503,4063357,4063357,34291897] 0)))))))))))))) (w 720384 (b (w 65790 (b (w 893166 (b u (w 1044 (b u hole)))) (w 893166 hole))) (w 65790 hole))))) (w 262272 (b (w 720384 (b (w 960000 (b (w 1203168 (b (d (w 2097210 (b (w 5763072 (b (w 7680000 (b (w 9625344 (b (t [1040179177] 0) (t [] 0))) (t [0,0,9625345] 0))) (t [0,17305345,7680001] 0))) (w 5763072 (b (t [0,17305345,7680001] 0) (t [17305345,7680001] 0)))))) (t [19734553,12054553,6291481,0,62914081] 0))) (w 1203168 (b (t [29359897,12054553,6291481,147700777,0,147700777] 0) (t [12054553,6291481,147700777,7864261,0,29097763,7864261] 0))))) (w 960000 (b (t [20937721,7494649,0,1203169] 0) (t [7494649,148903945,1203169,0,13130785,13130785,9067429] 0))))) (w 720384 (b (w 590016 (b (w 369984 (b (t [20937721,0,13257721,0,1203169] 0) (t [0,13257721,148903945,1203169,30300931,9067429] 0))) (w 368940 (b (w 1044 (b (t [20937721,20929369,13257721,1203169] 0) (t [20929369,13257721,1203169,0,30300931,9067429] 0))) (w 1044 (b (t [20937721,13257721,8969137,1203169,38946817] 0) (t [13257721,8969137,1203169,38946817,7412737,9067429] 0))))))) (w 590016 (b (c [369984,1573152,9437412,13500768,30670914,43729308] 43729309 0) (w 368940 (b (c [1044,1204212,9068472,13131828,20930412,30301974] 30301975 0) (w 1044 (b (t [20937721,8969137,1203169,38946817,2086657] 0) (t [8969137,1203169,38946817,2086657,7085077,9067429] 0))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked68 :
    check factors [(chunkX63,chunkY63,4194271),(chunkX64,chunkY64,2991103),(chunkX65,chunkY65,2990059),(chunkX67,chunkY67,2096893)] chunkCert68 chunkX68 chunkY68 1048447 = true := by
  decide +kernel
private theorem chunkKill68 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX68 chunkY68 1048447 → False := by
  apply sound C factors [(chunkX63,chunkY63,4194271),(chunkX64,chunkY64,2991103),(chunkX65,chunkY65,2990059),(chunkX67,chunkY67,2096893)] ?_ chunkCert68 chunkX68 chunkY68 1048447 chunkChecked68
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill63 C
  · exact chunkKill64 C
  · exact chunkKill65 C
  · exact chunkKill67 C

private def chunkX69 : List ℕ := [149503,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY69 : List ℕ := [262111,235519,163819,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert69 : Certificate := (b (w 388122 (b u (w 29670 (b u (w 106368 (b u (w 126 (b u (w 262146 (b u (w 720384 (b u hole)))))))))))) (w 388122 (b (w 136038 (b (d (b u (d (w 486 (b u (d (d (w 12420006 (b (w 4094946 (b u (d (w 524286 (b u (d (w 17678346 (b u (t [782411737,4108993561,0,8370865657,4108993561] 0))))))))) (w 4094946 (b (t [] 0) (d (w 524286 (b (c [84786696,469758456,4193780256,4194304512] 4227826113 0) (t [4193780257,0,84786697,0,84786697] 0))))))))))))))) (t [28148641,0,3145825,0,32243587] 0))) (w 29670 (b (w 106368 (b (w 982656 (b u (w 65790 (b u (d (w 486 (b u (d (w 7733346 (b (d (b u (d (w 2620806 (b u (t [] 0)))))) (d (w 1048260 (b (t [0,0,0,0,486670591] 0) (t [0,0,118603015,33816319,486670591,118603015] 0)))))))))))))) (w 982656 (b (d (w 132066 (b (t [29359897,12054553,0,147700777,0,147700777] 0) (t [12054553,0,147700777,29097763,0,29097763] 0)))) (t [0,0,2163169,0,14090785,14090785] 0))))) (w 106368 hole))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked69 :
    check factors [(chunkX62,chunkY62,2031103),(chunkX68,chunkY68,1048447)] chunkCert69 chunkX69 chunkY69 524287 = true := by
  decide +kernel
private theorem chunkKill69 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX69 chunkY69 524287 → False := by
  apply sound C factors [(chunkX62,chunkY62,2031103),(chunkX68,chunkY68,1048447)] ?_ chunkCert69 chunkX69 chunkY69 524287 chunkChecked69
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill62 C
  · exact chunkKill68 C

private def chunkX70 : List ℕ := [4194271,2031103,524287,163819,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY70 : List ℕ := [16777183,16248823,2991103,1048573,429823,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert70 : Certificate := (b (w 4718856 (b u (d (d (w 88049478 (b (w 62650560 (b u (d (w 466149090 (b (w 151001088 (b u (w 922749216 (b (w 2113929216 (b u (w 637524864 (b u (t [] 0))))) (w 2113929216 (b (w 637524864 (b (t [] 0) (t [] 0))) (c [637524864] 268469010369 0))))))) (w 151001088 (b (w 922749216 (b (w 2113929216 (b (t [] 0) (c [4261345554] 268469010369 0))) (t [0,0,6375274771,0,2113929217] 0))) (w 922749216 (b (w 2113929216 (b (c [637495518,637524864] 268469010369 0) (c [637495518,637524864,4261345554] 268469010369 0))) (c [2113929216,2751424734,2751454080,6375274770] 135291469761 0)))))))))) (w 62650560 (b (d (w 466149090 (b (t [] 0) (t [0,2013250021,0,0,0,2013250021] 0)))) (w 78889056 (b (d (w 308370978 (b (t [0,47909458081,0,23429343889,3187679521,23429343889] 0) (t [47909458081,2013250021,0,23429343889,3187679521,2013250021] 0)))) (d (w 308370978 (b (w 151001088 (b (t [0,0,0,0,3036678433] 0) (t [0,0,3674203297,0,3036678433,535824673,535824673] 0))) (w 151001088 (b (t [0,1862248933,0,0,3036678433,1862248933] 0) (t [1862248933,0,3674203297,0,3036678433,535824673,535824673] 0)))))))))))))))) (w 4718856 (b (d (d (w 88049478 (b (t [0,0,0,0,0,4020271297] 0) (t [0,0,0,0,0,4020271297] 0))))) (t [0,0,1186461409,202868545,265519105,265519105,202868545] 0))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked70 :
    check factors [] chunkCert70 chunkX70 chunkY70 33554167 = true := by
  decide +kernel
private theorem chunkKill70 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX70 chunkY70 33554167 → False := by
  apply sound C factors [] ?_ chunkCert70 chunkX70 chunkY70 33554167 chunkChecked70
  intro X Y N hh
  simp at hh

private def chunkX71 : List ℕ := [524287,163819,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY71 : List ℕ := [1048573,429823,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert71 : Certificate := (b (w 960000 (b u (w 1203168 (b (d (w 7860282 (b u (w 528360 (b u (w 16776984 hole)))))) (d (w 3669990 (b (w 4190292 (b (w 528360 (b (d (t [0,0,0,349126819,270237763,4718659] 0)) (t [0,0,0,365904001,287014945,21495841] 0))) (t [0,0,528361,366432361,287543305,22024201] 0))) (w 4190292 (b (w 528360 (b (w 16514850 (b (t [0,0,0,207849535,4980991,207849535] 0) (t [0,0,207849535,33816319,270500095,4980991,207849535] 0))) (t [0,0,224364385,16514851,16514851,21495841,224364385] 0))) (w 528360 (b (t [0,0,224364385,16514851,16514851,21495841,224364385] 0) (t [0,0,224364385,16514851,16514851,21495841,224364385] 0)))))))))))) (w 960000 (b (w 1203168 (b (d (d (w 102 (b (w 7151640 (b (w 9625344 (b (w 3513480 (b (t [37067647,1036665697] 0) (w 1205376 (b (t [0,1035460321,0,0,0,481689601] 0) (t [1035460321,0,0,344408161,481689601,344408161] 0))))) (w 3513480 (b (t [37067647] 0) (t [0,0,0,345613537,482894977,1205377] 0))))) (w 9625344 (b (w 3513480 (b (t [37067647,1036665697] 0) (t [1036665697,0,399633391,345613537,482894977,1205377] 0))) (t [0,0,403146871,349127017,3513481,3513481] 0))))) (w 7151640 (b (w 9625344 (b (t [1040179177,0,1191180265,349127017,3513481,3513481] 0) (t [0,0,1191180265,349127017,3513481,3513481] 0))) (t [9625345,412772215,1200805609,358752361,13138825,13138825] 0))))))) (t [19734553,12582913,0,62914081,32873377,32873377] 0))) (w 1203168 (b (c [11927616,12582912,29359896,32873376,34078752,42156156,69361842] 69361843 0) (t [12582913,236947297,7864261,11927617,11927617,32873377,7864261] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked71 :
    check factors [(chunkX70,chunkY70,33554167)] chunkCert71 chunkX71 chunkY71 2031103 = true := by
  decide +kernel
private theorem chunkKill71 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX71 chunkY71 2031103 → False := by
  apply sound C factors [(chunkX70,chunkY70,33554167)] ?_ chunkCert71 chunkX71 chunkY71 2031103 chunkChecked71
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill70 C

private def chunkX72 : List ℕ := [1048573,1048447,524287,235519,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY72 : List ℕ := [2031103,262111,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert72 : Certificate := (b (d (w 486 (b (d (w 7733346 (b u (d (w 1310394 (b u (w 3513480 (b u (w 1205376 (b u (w 35283090 (b u (d (d (w 9567678 (b u (w 216170496 (b u (w 12648198 (b u (w 79755810 (b (d (w 922750386 (b u (w 2113929216 (b u (w 3456073728 (b (d (w 1201775880 (b (d (w 28466394606 (b (d (w 13958086674 (b (d (c [3950858517240,8243139774978] 17317171887939 0)) (t [0,4088296389367,0,0,4088296389367] 0)))) (t [0,0,0,75697979401] 0)))) (t [45103143667,0,120801123067,249551235931,249551235931] 0)))) (c [8919262470,129720385536,258470498400] 486201655233 0)))))))) (d (w 922744242 (b (w 6144 (b (w 2113929216 (b (w 636929184 (b (t [0,0,0,0,132539530081,2819144545] 0) (t [0,0,0,132539530081,11738407015,2819144545,11738407015] 0))) (c [636929184,3456073728,12375336198,65610479904,133176459264,261926572128] 268469010369 0))) (c [2113929216,2750858400,5570002944,14489265414,67724409120,135290388480] 135291469761 0))) (w 6144 (b (c [2113929216,2750858400,5570002944,14489265414,67724409120,130962567264,135290388480] 135291469761 0) (t [135290388481,2750858401,130962567265,5570002945,14489265415,2113929217,2750858401] 0)))))))))))))))))))))))))))) (d (w 7733346 (b (t [16121887,0,596244745,0,50986465,22151137] 0) (t [516488935,596244745,0,17170147,20945761,17170147,20945761] 0))))))) (d (w 486 (b (t [29359897,0,0,0,11927617,11927617,32873377] 0) (t [0,0,0,29097763,11927617,11927617,32873377] 0)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked72 :
    check factors [] chunkCert72 chunkX72 chunkY72 2096893 = true := by
  decide +kernel
private theorem chunkKill72 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX72 chunkY72 2096893 → False := by
  apply sound C factors [] ?_ chunkCert72 chunkX72 chunkY72 2096893 chunkChecked72
  intro X Y N hh
  simp at hh

private def chunkX73 : List ℕ := [524221,429823,262111,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY73 : List ℕ := [235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert73 : Certificate := (b u (d (w 262146 (b u (w 720384 (b (w 1407480 (b u (w 755688 (b u (d (w 207918 (b (w 7652364 (b (d (w 794388 (b (t [0,0,241794655] 0) (t [0,241794655,2097142111,33816319,2097142111] 0)))) (c [17043210,50859528,258837864] 1023675849 0))) (w 1807380 (b (w 5844984 (b (t [0,66981889,0,0,50859529] 0) (t [66981889,0,0,0,50859529] 0))) (c [5844984,22888194,56704512] 655441857 0)))))))))) (w 1407480 (b (w 755688 (b (w 883488 (b (d (b u (d (w 13243134 (b u (d (d (d (d (d (c [1056700830,3187679550] 67645198719 0))))))))))) (w 4998420 (b (t [0,23477989] 0) (w 327660 (b (t [72826873,23150329,0,0,509558785] 0) (c [5718048,23150328,509558784] 655441857 0))))))) (w 883488 (b (d (b (t [0,0,0,23136517,23136517] 0) (t [0,0,0,23136517,23136517] 0))) (w 4998420 (b (t [0,0,0,57032173] 0) (t [0,0,23215855,6045709,327661] 0))))))) (w 755688 (b (w 883488 (b (t [5077759,28476409] 0) (w 3518700 (b (t [266490229,24957709,0,7525429,7525429] 0) (t [24957709,0,0,1479721,1479721] 0))))) (w 883488 (b (t [5077759,0,0,28214275,28214275] 0) (t [0,3518701,28214275,4998421,4998421] 0)))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked73 :
    check factors [] chunkCert73 chunkX73 chunkY73 524287 = true := by
  decide +kernel
private theorem chunkKill73 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX73 chunkY73 524287 → False := by
  apply sound C factors [] ?_ chunkCert73 chunkX73 chunkY73 524287 chunkChecked73
  intro X Y N hh
  simp at hh

private def chunkX74 : List ℕ := [4194271,3438583,524287,429823,262111,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY74 : List ℕ := [10076179,5077759,2031103,1310719,1048573,524221,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert74 : Certificate := (b (w 6373344 (b (w 16776984 (b (d (w 16122378 (b (d (d (w 187039782 (b (d (w 33808098 (b u (d (w 16962 (b u (w 515899104 (b u (w 1496318232 (b u (t [] 0))))))))))) (d (w 33808098 (b (d (w 16962 (b (w 515899104 (b (t [0,0,0,0,106463487337,0,106463487337] 0) (t [0,0,0,0,106463487337,0,106463487337] 0))) (t [0,515899105,0,106979386441,0,106979386441] 0)))) (t [1589649409] 0)))))))) (t [990502633,0,0,0,0,436731913] 0)))) (t [0,49676545,0,0,0,486408457] 0))) (t [66453529,16776985,0,0,0,503185441] 0))) (w 5718048 (b (w 655296 (b (w 4191696 (b (w 11274894 (b u (w 1310394 (b (d (d (d (d (d (w 30 (b u (d (w 16962 (b (d (w 3959438850 (b u (d (t [0,0,0,0,115561686019] 0))))) (t [0,0,0,6106922497] 0))))))))))) (t [] 0))))) (w 11274894 (b (w 1310394 (b (t [637529173] 0) (t [] 0))) (t [0,0,1310395] 0))))) (w 4191696 (b (w 11274894 (b (w 1310394 (b (t [1040179177] 0) (t [] 0))) (t [0,0,1310395] 0))) (w 11274894 (t [1,1310395,0,135528067] 0)))))) (w 655296 (b (w 4191696 (b (t [0,0,12585289,0,498993745] 0) (t [0,12585289,0,0,498993745,644876881] 0))) (t [16776985,0,150994657,4191697,503185441,649068577] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked74 :
    check factors [] chunkCert74 chunkX74 chunkY74 10403839 = true := by
  decide +kernel
private theorem chunkKill74 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX74 chunkY74 10403839 → False := by
  apply sound C factors [] ?_ chunkCert74 chunkX74 chunkY74 10403839 chunkChecked74
  intro X Y N hh
  simp at hh

private def chunkX75 : List ℕ := [524287,429823,262111,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY75 : List ℕ := [1310719,1048573,524221,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert75 : Certificate := (b (w 1407480 (b u (w 755688 (b u (d (w 207918 (b (w 7652364 (b (w 528360 (b u (w 16514850 (b (t [0,0,241794655] 0) (t [0,241794655,0,0,33816319] 0))))) (w 528360 (b (w 16514850 (b (t [0,0,241794655] 0) (t [0,241794655,0,0,33816319] 0))) (c [16514850,50331168,258309504] 1056962529 0))))) (w 1807380 (b (w 5844984 (b (w 528360 (b (d (w 33553986 (b (w 16122360 (b u (d (d (w 203943966 (b (t [] 0) (t [] 0))))))) (w 16122360 (b (t [2580152041] 0) (t [] 0)))))) (t [0,66453529,0,0,0,50331169] 0))) (w 528360 (b (t [0,66453529,0,0,0,50331169] 0) (t [66453529,0,0,0,0,50331169] 0))))) (w 5844984 (b (w 528360 (b (w 4191696 (b (w 12323154 (b (t [] 0) (t [0,0,0,0,33816319] 0))) (c [12323154,46139472,644876880,1278936960,1310712480] 1321039377 0))) (w 4191696 (b (t [0,0,0,0,12323155,12323155] 0) (t [1278936961,146802961,0,0,12323155,12323155] 0))))) (w 528360 (b (w 4191696 (b (t [0,0,0,0,12323155,12323155] 0) (t [0,0,0,0,12323155,12323155] 0))) (t [0,150994657,0,4191697,16514851,16514851] 0)))))))))))))) (w 1407480 (b (w 755688 (b (w 883488 (b (d (b u (w 6621666 (b u (w 16776984 (b u (d (d (t [0,0,0,0,0,4127196199] 0))))))))) (w 4998420 (b (w 6701004 (b (w 16776984 (b (t [1040179177] 0) (t [] 0))) (t [0,16776985] 0))) (w 327660 hole))))) (w 883488 (b (d (b (w 6621666 (b (w 16514850 (b (t [] 0) (t [0,0,0,0,33816319] 0))) (t [0,0,0,0,16514851,16514851] 0))) (c [6621666,23136516,56952834] 639797571 0))) (w 4998420 (b (t [0,0,6701005,0,57032173] 0) (w 327660 (b (t [72826873,0,6373345,0,56704513,509558785] 0) (w 5718048 (b (t [16121887,0,655297,4846993,50986465] 0) (t [0,655297,4846993,17170147,503840737,17170147] 0))))))))))) (w 755688 (b (w 883488 (b (d (b (t [0,23398651,6621667] 0) (t [0,23398651,6621667] 0))) (w 3518700 (b (c [7525428,8180724,24957708,266490228,511366164] 541576917 0) (w 1479720 (b (t [0,23477989,6701005] 0) (w 327660 (b (t [72826873,23150329,6373345,0,0,509558785] 0) (c [5718048,6373344,10565040,23150328,157368000,509558784] 509558785 0))))))))) (w 883488 (b (t [5077759,11699425,0,0,28214275,28214275] 0) (w 3518700 (b (t [266490229,8180725,0,24695575,7525429,7525429] 0) (t [8180725,0,12372421,24695575,1479721,1479721] 0))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked75 :
    check factors [(chunkX74,chunkY74,10403839)] chunkCert75 chunkX75 chunkY75 2031103 = true := by
  decide +kernel
private theorem chunkKill75 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX75 chunkY75 2031103 → False := by
  apply sound C factors [(chunkX74,chunkY74,10403839)] ?_ chunkCert75 chunkX75 chunkY75 2031103 chunkChecked75
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill74 C

private def chunkX76 : List ℕ := [29197087,912409,524287,524221,262111,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY76 : List ℕ := [33292033,16777183,4194271,1048573,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert76 : Certificate := (b u (w 28835328 (b (d (d (w 35358726 (b u (w 233074680 (b (w 397439976 (b u (w 290427648 (b u (w 905699712 (b (w 17049504 (b u (d (w 603970434 (b (t [] 0) (t [] 0)))))) (w 17049504 (b (w 2113929216 (b (w 637524864 (b u (t [0,0,0,0,0,269943841921] 0))) (w 637524864 (b (c [24765302664,269943841920] 308633076801 0) (t [0,0,24765302665,0,269943841921,24765302665] 0))))) (w 2113929216 (b (c [637524864] 268469010369 0) (c [637524864,25402827528] 268469010369 0))))))))))) (w 397439976 (b (w 290427648 (b (w 905699712 (b (w 17049504 (b u (t [] 0))) (w 17049504 (b (w 2113929216 (b (t [] 0) (t [] 0))) (t [0,0,0,0,2113929217] 0))))) (w 905699712 (b (w 17049504 (b (c [2751454080] 135291469761 0) (t [0,0,0,2751454081,2751454081] 0))) (w 17049504 (b (c [2113929216,2751454080] 135291469761 0) (t [0,0,2751454081,0,2113929217,2751454081] 0))))))) (w 290427648 (b (w 905699712 (b (t [] 0) (t [0,0,27533806249,0,2130978721] 0))) (w 905699712 (b (t [0,0,0,2768503585,2768503585] 0) (t [0,27533806249,2768503585,0,2130978721,2768503585] 0))))))))))))) (c [236683776,867198432,1157626080,2063325792,4194304512] 4227826113 0))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked76 :
    check factors [] chunkCert76 chunkX76 chunkY76 38273023 = true := by
  decide +kernel
private theorem chunkKill76 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX76 chunkY76 38273023 → False := by
  apply sound C factors [] ?_ chunkCert76 chunkX76 chunkY76 38273023 chunkChecked76
  intro X Y N hh
  simp at hh

private def chunkX77 : List ℕ := [942079,524287,524221,262111,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY77 : List ℕ := [16121887,4194271,2031103,1048573,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert77 : Certificate := (b (w 16514850 (b u (w 3775614 (b u (w 1205376 (b (w 28835328 (b u (d (d (w 251529222 (b u (w 519954690 (b u (d (w 50599518 (b (w 17049504 (b u (t [0,0,0,0,66571468801] 0))) (w 17049504 (b (w 2113929216 (b u (w 4261347840 (b (d (d (d (d (d (w 2114437182 (b (t [0,0,0,0,1854919939105,7627888656385,1854919939105] 0) (t [0,0,0,1854919939105,7627888656385,0,1854919939105] 0)))))))) (t [0,0,0,0,266320018945,60196191745] 0))))) (w 2113929216 (b (t [0,0,0,0,0,64457539585] 0) (t [0,0,0,0,4261347841,0,4261347841] 0)))))))))))))))) (w 28835328 (b (w 6447762 (b u (d (d (w 9567678 (b (w 216170496 (b (t [3639738361,0,16904185] 0) (t [0,16904185] 0))) (c [216170496,233074680,1826642016,1896904416,3957620736] 19138904001 0))))))) (w 6447762 (b (t [] 0) (t [0,2127140431,2056878031,966361201,446406511,230236015,230236015] 0))))))))))) (w 16514850 (b (w 3775614 (b (d (b (t [] 0) (t [] 0))) (w 1205376 (b (t [0,0,0,0,0,481689601] 0) (t [0,2162423521,1186461409,0,481689601,1186461409] 0))))) (w 3775614 (b (w 30040704 (b (t [469758457,7026943,0,0,2063325793,2063325793] 0) (t [7026943,0,0,2063325793,0,2063325793] 0))) (w 1205376 (b (t [0,0,0,2092161121,28835329,481689601,2092161121] 0) (c [28835328,35283090,265519104,481689600,1001644290,1186461408,2092161120] 2092161121 0))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked77 :
    check factors [] chunkCert77 chunkX77 chunkY77 16777183 = true := by
  decide +kernel
private theorem chunkKill77 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX77 chunkY77 16777183 → False := by
  apply sound C factors [] ?_ chunkCert77 chunkX77 chunkY77 16777183 chunkChecked77
  intro X Y N hh
  simp at hh

private def chunkX78 : List ℕ := [10403839,1048573,524287,524221,262111,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY78 : List ℕ := [10076179,5077759,4194271,2991103,2031103,1310719,1074559,942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert78 : Certificate := (b (d (w 12950586 (b u (w 1205376 (b u (d (w 6684666 (b (d (d (w 187039782 (b (w 92404008 (b u (d (w 922744242 (b (w 6144 (b (w 515899104 (b u (w 1496318232 (b u (t [] 0))))) (w 515899104 (b (w 1496318232 (b (t [] 0) (t [] 0))) (t [0,1496318233] 0))))) (w 6144 (b (w 515899104 (b (w 1496318232 (b (t [] 0) (t [] 0))) (t [0,1496318233] 0))) (w 515899104 (b (t [0,1496318233] 0) (t [1496318233] 0)))))))))) (w 92404008 (b (d (w 922750386 (b (t [0,0,515899105] 0) (t [0,515899105] 0)))) (t [2051016121,0,1535110873] 0))))))) (t [0,1435729783,529135921,0,436731913,529135921] 0))))))))) (d (w 12950586 (b (w 11160684 (b (w 18880020 (b (w 7026942 (b (w 9095418 (b (t [2580152041,0,453636097,0,2064246793] 0) (t [0,453636097,0,0,2064246793] 0))) (t [462731515,0,0,9095419,2073342211] 0))) (w 7026942 (b (t [0,0,9095419,2073342211] 0) (t [0,0,9095419,2073342211] 0))))) (w 18880020 (b (w 7026942 (b (t [0,462731515,9095419,2073342211] 0) (t [462731515,0,9095419,2073342211] 0))) (t [7026943,16122361,2080369153,0,3019875841] 0))))) (w 1205376 (b (w 9955308 (b (w 18880020 (b (t [469758457,0,0,16122361,2080369153,452854273] 0) (t [0,0,16122361,2080369153,972808963,452854273] 0))) (t [0,35002381,2099249173,0,18880021,471734293] 0))) (w 9955308 (b (t [0,35002381,564138301,18880021,471734293,564138301] 0) (c [18880020,35002380,58341156,471734292,564138300,991688982,1470732162] 1470732163 0)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked78 :
    check factors [] chunkCert78 chunkX78 chunkY78 12058531 = true := by
  decide +kernel
private theorem chunkKill78 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX78 chunkY78 12058531 → False := by
  apply sound C factors [] ?_ chunkCert78 chunkX78 chunkY78 12058531 chunkChecked78
  intro X Y N hh
  simp at hh

private def chunkX79 : List ℕ := [1048573,524287,524221,262111,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY79 : List ℕ := [10403839,10076179,5077759,4194271,2991103,2031103,1310719,1074559,942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert79 : Certificate := (b (w 4063356 (b (d (b (w 6029250 (b u (d (w 7339794 (b (d (b (d (d (d (w 805310238 (b u (w 1979719296 (b (d (d (w 7985853072 (b u (t [0,0,370639278967,250348114807] 0))))) (t [20367461899,0,0,0,20367461899] 0)))))))) (t [0,3959431267] 0))) (t [4043317105,0,528480793,0,298844401] 0)))))) (w 6029250 (b (d (w 7339794 (b (d (b (t [0,0,8086634467] 0) (t [0,0,8086634467] 0))) (t [681574621,0,0,2063591665] 0)))) (t [0,0,45612817,0,344457217] 0))))) (d (w 4823874 (b (t [37067647,0,46818193,1294453693,628778113] 0) (w 1205376 (b (t [727187437,0,45612817,1293248317,481689601,627572737] 0) (t [0,45612817,1293248317,35283091,35283091,35283091] 0)))))))) (w 2540028 (b (d (w 4094916 (b (t [0,0,579074599,0,4980991] 0) (t [0,579074599,2097142111,33816319,270500095,4980991] 0)))) (w 1523328 (b (w 14024442 (b (w 2097444 (b (t [0,0,580122859,0,6029251] 0) (t [0,0,580122859,0,6029251] 0))) (w 2097444 (b (w 6029250 (b (w 9955308 (b (w 18880020 (b (t [469758457,897458269,698352109,4060094593,16777489] 0) (t [897458269,698352109,4060094593,16777489] 0))) (w 12064788 (b (t [1869086689,0,0,2087184385,0,6815233] 0) (t [705167341,0,23592721,0,6815233,180879361] 0))))) (w 9955308 (b (t [916338289,0,35657509,18880021,334501909] 0) (t [0,35657509,0,18880021,334501909,12064789] 0))))) (w 6029250 (b (w 9955308 (b (t [916338289,717232129,0,35657509,18880021] 0) (t [717232129,0,35657509,0,18880021,12064789] 0))) (w 9955308 (b (t [916338289,0,35657509,18880021,334501909] 0) (t [0,35657509,0,18880021,334501909,12064789] 0))))))))) (w 13789152 (b (t [927242209,582455593,0,37197313,7156609,7156609] 0) (w 235290 (b (t [0,582220303,0,6921319,43409785,6921319] 0) (w 3145704 (b (w 3775614 (b (t [37067647,0,46818193,11160685,11160685] 0) (w 1205376 (b (t [727187437,0,45612817,9955309,481689601,9955309] 0) (t [0,45612817,9955309,68296465,68296465,9955309] 0))))) (w 3775614 (b (c [11160684,23225472,30040704,37067646,46818192,204104832] 204104833 0) (w 1205376 (b (w 8077404 (b (t [0,719110033,37535413,0,20757925] 0) (t [719110033,37535413,1877905,20757925,473612197,619495333,1877905] 0))) (w 8077404 (b (t [0,37535413,0,20757925,336379813] 0) (c [1877904,13942692,20757924,27205686,37535412,60219060,194822052] 194822053 0))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked79 :
    check factors [] chunkCert79 chunkX79 chunkY79 12058531 = true := by
  decide +kernel
private theorem chunkKill79 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX79 chunkY79 12058531 → False := by
  apply sound C factors [] ?_ chunkCert79 chunkX79 chunkY79 12058531 chunkChecked79
  intro X Y N hh
  simp at hh

private def chunkX80 : List ℕ := [10485751,4194271,1310719,524287,524221,262111,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY80 : List ℕ := [16777183,16121887,2991103,2031103,1074559,1048573,942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert80 : Certificate := (b (w 3513480 (b u (w 1205376 (b u (w 8077404 (b u (w 1877904 (b (w 25327782 (b u (d (d (w 9567678 (b u (w 216170496 (b u (d (w 33808098 (b u (w 151001088 (b u (w 922749216 (b (w 2113929216 (b u (w 637495518 (b u (w 29346 (b u (w 3623820690 (b u (d (d (d (w 17717204862 (b (t [2662877437921,227633340271,12872349697,0,1168228786177,0,0,227633340271] 0) (t [227633340271,12872349697,0,12079585153,1168228786177,0,691807907977,12079585153] 0)))))))))))))) (w 2113929216 (b (w 637495518 (b (t [151866159811,0,93872713507,81000363811] 0) (w 29346 (b (t [0,0,93872684161,0,81000334465] 0) (t [0,93872684161,0,81000334465,0,0,93079919617] 0))))) (w 637495518 (b (t [151866159811,93872713507,81000363811] 0) (w 29346 (b (c [3623820690,81000334464,93872684160] 308633076801 0) (c [3623820690,81000334464,93079919616,93872684160] 308633076801 0)))))))))))))))))))))) (w 25327782 (b (t [0,1000177231,0,0,0,3013427251] 0) (w 33013374 (b (t [0,967163857,0,0,2023864657,2023864657] 0) (c [197222640,413393136,635037360,967163856,1118164944,1653989616,2023864656,2980413876] 2980413877 0))))))))))))) (w 3513480 (b (w 11160684 (b (w 25906962 (b u (d (t [0,0,0,0,0,4113142279] 0)))) (w 25906962 (b (t [0,0,0,0,2056298851,2056298851] 0) (t [0,0,0,0,2056298851,2056298851] 0))))) (w 1205376 (b (w 8077404 (b (d (t [] 0)) (w 1877904 (b (d (d (d (w 134135982 (b (t [3639738361,0,0,0,0,0,3741450241] 0) (t [0,0,0,0,0,0,3741450241] 0)))))) (t [0,0,0,0,2082205813,471734293,693378517,693378517] 0))))) (w 8077404 (b (t [0,0,0,1178384005,0,1178384005] 0) (w 1877904 (b (w 25327782 (b (t [] 0) (t [0,0,0,1151178319,446406511,230236015,230236015] 0))) (w 25327782 (b (t [] 0) (c [33013374,230236014,446406510,668050734,1151178318,1687002990,2056878030] 3310025084 0))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked80 :
    check factors [] chunkCert80 chunkX80 chunkY80 33554167 = true := by
  decide +kernel
private theorem chunkKill80 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX80 chunkY80 33554167 → False := by
  apply sound C factors [] ?_ chunkCert80 chunkX80 chunkY80 33554167 chunkChecked80
  intro X Y N hh
  simp at hh

private def chunkX81 : List ℕ := [16121887,4194271,1310719,524287,524221,262111,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY81 : List ℕ := [10485751,2991103,2031103,1074559,1048573,942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert81 : Certificate := (b (w 15466590 (b u (w 1310394 (b u (w 4718856 (b u (w 9955308 (b (d (t [0,0,0,0,2587895851] 0)) (t [0,0,0,2636124181,0,1712330773,1712330773] 0))))))))) (w 15466590 (b (w 1310394 (b (w 4718856 (b u (w 9955308 (b (d (d (d (d (w 302080062 (b (w 151001088 (b (w 922749216 (b (w 536868864 (b (w 1442850432 (b (d (d (d (d (w 19864033278 (b (w 12872341536 (b (t [0,73026938815] 0) (t [73026938815] 0))) (t [0,0,0,0,0,12872341537] 0))))))) (t [81772077409,0,0,0,94644418945] 0))) (t [0,0,0,96087269377,1442850433] 0))) (w 536868864 (b (t [83214927841,0,0,96087269377,1442850433] 0) (t [0,0,96087269377,1442850433] 0))))) (w 922749216 (b (w 536868864 (b (c [1442850432,2214585216,83214927840,96087269376] 169114208193 0) (t [0,0,96087269377,1442850433,0,2214585217,2214585217] 0))) (c [536868864,1979719296,2751454080,96624138240] 135291469761 0))))) (w 151001088 (b (w 922749216 (b (t [0,0,96624138241,0,1979719297,536868865] 0) (t [0,96624138241,0,1979719297,536868865] 0))) (w 922749216 (b (c [536868864,1979719296,2751424734,2751454080,96624138240] 135291469761 0) (t [96624138241,2751424735,1979719297,536868865,2751454081,2751424735] 0))))))))))) (t [1025505013,0,2636124181,1176506101,0,1176506101,1712330773] 0))))) (w 4718856 (b (w 9955308 (b (t [0,0,0,0,2636124181] 0) (t [0,0,0,2636124181] 0))) (c [9955308,1186461408] 1722286034 0))))) (w 1310394 (b (w 4718856 (b (w 9955308 (b (t [0,0,1025505013,0,2636124181] 0) (t [0,1025505013,0,2636124181] 0))) (c [9955308,1035460320,1186461408] 1722286034 0))) (w 4718856 (b (c [9955308] 1722286034 0) (c [9955308,1186461408] 1722286034 0))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked81 :
    check factors [] chunkCert81 chunkX81 chunkY81 16777183 = true := by
  decide +kernel
private theorem chunkKill81 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX81 chunkY81 16777183 → False := by
  apply sound C factors [] ?_ chunkCert81 chunkX81 chunkY81 16777183 chunkChecked81
  intro X Y N hh
  simp at hh

private def chunkX82 : List ℕ := [4194271,1310719,524287,524221,262111,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY82 : List ℕ := [10485751,2991103,2031103,1074559,1048573,942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert82 : Certificate := (b (w 655296 hole) (w 655296 (b (w 16776984 (b (w 3513480 (b (w 11160684 (b (w 25906962 (b u (t [0,0,999598051,0,2610217219,4187277571] 0))) (w 25906962 (b (t [0,999598051,0,2610217219,2056298851,2056298851,3012848071] 0) (t [0,999598051,0,2610217219,2056298851,2056298851,3012848071] 0))))) (w 1205376 (b (w 8077404 (b (t [0,0,1027382917,0,2638002085] 0) (w 1877904 (b (t [0,0,1025505013,0,2636124181,471734293] 0) (t [0,1025505013,0,2636124181,2082205813,471734293,693378517,693378517] 0))))) (w 8077404 (b (t [0,1027382917,0,2638002085] 0) (w 1877904 (b (w 25327782 (b (t [0,0,1000177231,0,2610796399] 0) (t [0,1000177231,0,2610796399,446406511,230236015,230236015] 0))) (w 25327782 (b (t [0,1000177231,0,2610796399,0,3013427251] 0) (c [33013374,230236014,446406510,668050734,1000177230,1687002990,2056878030,2610796398] 2610796399 0))))))))))) (w 3513480 (b (w 11160684 (b (t [0,25906963,0,0,2636124181] 0) (t [25906963,0,0,2636124181,2082205813,2082205813] 0))) (w 1205376 (b (w 8077404 (b (t [0,0,0,0,2638002085] 0) (c [1877904,473612196,695256420,2084083716] 2085769214 0))) (w 8077404 (b (t [0,0,0,2638002085] 0) (w 1877904 (b (c [25327782,255563796,471734292,2636124180] 3038384853 0) (c [25327782,58341156,255563796,471734292,693378516,1712330772,2082205812] 2170274894 0))))))))))) (w 16776984 (b (w 3513480 (b (c [11160684,37067646,1036665696] 1668044114 0) (w 1205376 (b (w 8077404 (b (t [0,0,1027382917,2638002085] 0) (c [1877904,473612196,695256420,1027382916,2084083716] 2085769214 0))) (w 8077404 (b (t [0,1027382917,2638002085,1178384005,0,1178384005] 0) (c [1877904,27205686,60219060,257441700,473612196,695256420,1027382916,1178384004] 1178384005 0))))))) (w 3513480 (b (t [37067647,0,0,0,11160685,2093366497,11160685] 0) (w 1205376 (b (c [8077404,9955308,481689600,703333824] 1722286034 0) (c [8077404,9955308,35283090,68296464,265519104,481689600,703333824,1186461408] 1186461409 0))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked82 :
    check factors [(chunkX81,chunkY81,16777183)] chunkCert82 chunkX82 chunkY82 16121887 = true := by
  decide +kernel
private theorem chunkKill82 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX82 chunkY82 16121887 → False := by
  apply sound C factors [(chunkX81,chunkY81,16777183)] ?_ chunkCert82 chunkX82 chunkY82 16121887 chunkChecked82
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill81 C

private def chunkX83 : List ℕ := [1310719,524287,524221,262111,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY83 : List ℕ := [2031103,1074559,1048573,942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert83 : Certificate := (b (w 1203168 (b u (d (w 2097210 (b u (w 6291432 (b u (w 7151640 (b (w 13138824 (b u (w 1205376 (b u (w 28835328 (b u (d (d (w 251529222 (b (t [3639738361,0,2164389889,704771809,0,0,704771809] 0) (c [519954690,704771808,2164389888,4378975104] 32757645249 0))))))))))) (w 13138824 (b (w 30040704 (b (w 7026942 (b u (t [462731515,0,0,2610217219] 0))) (w 7026942 (b (t [0,0,2610217219] 0) (t [0,0,2610217219] 0))))) (w 1205376 (b (w 28835328 (b (d (d (w 251529222 (b (t [3639738361,16904185,0,5605816321,2164389889] 0) (t [16904185,0,5605816321,2164389889] 0))))) (t [0,0,2617244161,0,0,972808963,452854273] 0))) (t [398428015,0,1186461409,0,28835329,481689601,398428015] 0)))))))))))))) (w 1203168 (b (d (w 2097210 (b (w 5636136 (b u (w 655296 (b u (w 16776984 hole))))) (w 5636136 hole)))) (d (w 2097210 (b (w 1572780 (b (w 4063356 (b (w 655296 (b (w 15466590 (b (w 6029250 (b (t [] 0) (t [] 0))) (t [0,0,0,0,0,6029251] 0))) (t [15466591,0,0,0,0,21495841] 0))) (w 655296 (b (t [0,0,0,0,20290465,56778931,20290465] 0) (t [0,0,0,0,20290465,56778931,20290465] 0))))) (w 4063356 (b (w 655296 (b (w 15466590 (b (c [6029250,15984558,34864578] 1450969784 0) (c [6029250,15984558,34864578] 1450969784 0))) (c [15466590,21495840,31451148,50331168] 754973234 0))) (w 655296 (b (w 16514850 (b (t [0,0,0,14936299,3775615,3775615,14936299] 0) (w 3775614 (b (t [37067647,0,0,11160685,30040705,2093366497,11160685] 0) (c [1205376,9282780,11160684,30040704,36488466,69501840,266724480,482894976] 482894977 0))))) (w 16514850 (b (t [0,0,1191442399,14936299,3775615,3775615,14936299] 0) (t [0,1191442399,14936299,33816319,3775615,13058395,3775615,13058395] 0))))))))) (w 1572780 (b (w 4063356 (b (w 655296 (b (t [0,15466591,0,0,0,21495841] 0) (t [15466591,0,0,0,0,21495841] 0))) (t [0,0,655297,0,20945761,57434227,20945761] 0))) (w 4063356 (b (c [655296,16121886,22151136,32106444,50986464] 725484914 0) (w 655296 (b (t [0,0,31451149,16514851,20290465,16514851,20290465,29573245] 0) (t [0,0,31451149,16514851,20290465,16514851,20290465,29573245] 0)))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked83 :
    check factors [(chunkX80,chunkY80,33554167),(chunkX82,chunkY82,16121887)] chunkCert83 chunkX83 chunkY83 2991103 = true := by
  decide +kernel
private theorem chunkKill83 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX83 chunkY83 2991103 → False := by
  apply sound C factors [(chunkX80,chunkY80,33554167),(chunkX82,chunkY82,16121887)] ?_ chunkCert83 chunkX83 chunkY83 2991103 chunkChecked83
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill80 C
  · exact chunkKill82 C

private def chunkX84 : List ℕ := [2991103,2031103,524287,524221,262111,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY84 : List ℕ := [1310719,1074559,1048573,942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert84 : Certificate := (w 1203168 (b (d (w 7860282 (b (w 528360 (b u (w 7151640 (b u (w 9625344 (b u (w 4718856 (b u (d (d (w 14679750 (b (t [0,2204556319,0,268929199,0,268929199] 0) (t [1132134001,0,71516401,1056962593,0,214958401] 0))))))))))))) (w 528360 (b (w 7151640 (b u (w 9625344 (b u (w 4718856 (b u (t [0,0,201015217,0,0,344457217] 0))))))) (w 7151640 (b (w 9625344 (b (w 4718856 (b u (d (d (w 14679750 (b (t [0,905961505,0,0,0,4731136543] 0) (d (w 47186562 (b (t [0,691003105] 0) (t [288353101,1531575601,2217081601,842004193,0,842004193] 21092106241)))))))))) (w 4718856 (b (d (d (w 14679750 (b (t [] 0) (t [597688621,1746534001,0,2432040001] 0))))) (t [1876032817,0,0,129498817,0,344457217] 0))))) (w 9625344 (b (w 4718856 (b (d (d (w 14679750 (b (t [0,0,905961505,5958007105] 0) (t [597688621,503311501,71516401,2432040001] 0))))) (t [632810317,201015217,0,129498817,0,344457217] 0))) (t [0,205734073,0,134217673,0,4718857] 0)))))))))) (d (w 7860282 (b (w 528360 (b (t [0,0,7151641,0,50331169,21495841] 0) (t [0,7151641,150994657,0,50331169,21495841] 0))) (t [7680001,0,528361,0,50859529,22024201] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked84 :
    check factors [] chunkCert84 chunkX84 chunkY84 2991103 = true := by
  decide +kernel
private theorem chunkKill84 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX84 chunkY84 2991103 → False := by
  apply sound C factors [] ?_ chunkCert84 chunkX84 chunkY84 2991103 chunkChecked84
  intro X Y N hh
  simp at hh

private def chunkX85 : List ℕ := [524287,524221,262111,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY85 : List ℕ := [1048573,942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert85 : Certificate := (b (w 956544 (b u (w 118014 (b u (w 2045154 (b u (d (w 7733346 (b (w 655296 (b (w 15466590 (b (w 2142114 (b (t [0,0,0,0,32722465] 0) (t [0,0,103157665,0,32722465] 0))) (t [0,0,2142115,0,34864579] 0))) (t [15466591,17608705,0,0,50331169] 0))) (w 655296 (b (w 16514850 (b (t [0,0,1093855,0,486670591] 0) (t [0,1093855,2097142111,33816319,486670591,2097142111] 0))) (t [17608705,0,0,16514851,503185441,16514851] 0)))))))))))) (w 236160 (b (w 720384 (b u (w 960000 hole))) (w 720384 (b (w 960000 (b hole (w 1203168 (b (d (w 2015298 (b (w 5844984 (b (w 528360 (b (c [16776984,21495840,31451148,66453528] 754973234 0) (t [0,66453529,16776985,0,31451149,21495841,31451149] 0))) (c [528360,17305344,22024200,31979508,66981888] 731197034 0))) (w 5844984 (b (w 528360 (b (t [0,0,16776985,31451149,13133857,21495841,13133857] 0) (t [0,16776985,103808827,31451149,13133857,21495841,13133857] 0))) (t [17305345,0,528361,31979509,13662217,22024201,13662217] 0)))))) (d (w 2015298 (b (c [1654692,5844984,6373344,27869184,37824492,56704512,72826872] 72826873 0) (w 1654692 (b (t [0,4190293,4718653,0,291733597,26214493] 0) (t [4190293,4718653,36169801,18087799,17852509,26214493,17852509] 0)))))))))) (w 960000 (b (w 1203168 (b (w 883488 (b (d (b (w 6621666 (b (t [0,0,16776985,7151641,0,21495841] 0) (t [0,16776985,7151641,0,0,21495841] 0))) (t [0,23398651,13773307,6621667,0,28117507] 0))) (t [28476409,18851065,11699425,0,31989889,31989889] 0))) (t [19734553,12582913,0,62914081,883489,32873377] 0))) (w 1203168 (b (w 883488 (b (t [5077759,28476409,11699425,43150573,298714369,33195265,43150573] 0) (t [28476409,11699425,43150573,4998421,4998421,31989889,9520801] 0))) (t [12582913,44034061,7864261,883489,5881909,32873377,7864261] 0))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked85 :
    check factors [(chunkX83,chunkY83,2991103),(chunkX84,chunkY84,2991103)] chunkCert85 chunkX85 chunkY85 1074559 = true := by
  decide +kernel
private theorem chunkKill85 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX85 chunkY85 1074559 → False := by
  apply sound C factors [(chunkX83,chunkY83,2991103),(chunkX84,chunkY84,2991103)] ?_ chunkCert85 chunkX85 chunkY85 1074559 chunkChecked85
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill83 C
  · exact chunkKill84 C

private def chunkX86 : List ℕ := [524287,524221,262111,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY86 : List ℕ := [741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert86 : Certificate := (b (w 136164 (b u (d (w 2097126 (b u (d (d (w 102 (b u (w 12419904 (b (w 4094946 (b u (w 4980990 hole))) (w 4094946 (b (w 4980990 (b u (c [94938690,1186461408] 2411200449 0))) (w 4980990 (b (w 28835328 (b (t [469758457,0,0,0,2063325793,2063325793] 0) (t [0,0,0,2063325793,0,2063325793] 0))) (w 28835328 (b (c [66103362,236683776,469758456,1157626080,2063325792,4194304512] 4194304513 0) (t [66103363,1157626081,2063325793,0,236683777,66103363] 0)))))))))))))))))) (w 29670 (b (w 106494 (b u (w 982530 (b u (d (w 132066 (b u (d (w 7733346 (b (w 655296 (b u (w 15466590 (b u (w 6029250 (b u (w 28835328 (b (c [469758456,1157626080,2133588192] 4227826113 0) (t [0,2133588193,1157626081,0,0,1157626081] 0))))))))) (w 655296 hole))))))))))) (w 106494 (b (w 25986 (b u (w 236160 (b u (w 720384 (b u (w 960000 (b u (w 1203168 (b u (w 883488 (b u (w 4998420 (b (w 1982352 (b (d (w 14155962 (b u (t [0,0,574093609,0,574093609] 0)))) (d (w 14155962 (b (w 9955308 (b (t [0,0,0,2099249173,18880021] 0) (t [0,0,2099249173,0,18880021] 0))) (c [9955308,28835328,574093608] 1722286034 0)))))) (w 327660 (b (w 1654692 hole) (w 1654692 hole))))))))))))))))) (w 25986 hole))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked86 :
    check factors [(chunkX76,chunkY76,38273023),(chunkX77,chunkY77,16777183),(chunkX78,chunkY78,12058531),(chunkX79,chunkY79,12058531),(chunkX85,chunkY85,1074559)] chunkCert86 chunkX86 chunkY86 912409 = true := by
  decide +kernel
private theorem chunkKill86 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX86 chunkY86 912409 → False := by
  apply sound C factors [(chunkX76,chunkY76,38273023),(chunkX77,chunkY77,16777183),(chunkX78,chunkY78,12058531),(chunkX79,chunkY79,12058531),(chunkX85,chunkY85,1074559)] ?_ chunkCert86 chunkX86 chunkY86 912409 chunkChecked86
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill76 C
  · exact chunkKill77 C
  · exact chunkKill78 C
  · exact chunkKill79 C
  · exact chunkKill85 C

private def chunkX87 : List ℕ := [741679,524287,262111,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY87 : List ℕ := [524221,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert87 : Certificate := (b (w 434784 (b (w 547746 (b u (w 935610 (b u (w 1227558 (b u (d (w 3669990 (b u (t [0,0,0,55049821,507904093] 0)))))))))) (w 547746 (b (d (w 132066 (b (d (w 7860282 (b u (d (w 1056522 (b u (t [0,0,0,239383705,0,239383705] 0))))))) (d (w 3669990 (b (t [0,4190293] 0) (t [4190293,0,260879341,0,55049821,260879341] 0))))))) (t [0,0,0,2163169,0,10027429] 0))))) (w 434784 (b (w 547746 (b (w 935610 (b (w 1227558 (b u (d (w 3669990 (b (w 4190292 (b (w 528360 (b u (t [] 0))) (w 528360 (b (t [] 0) (t [] 0))))) (w 4190292 (b (w 528360 (b (t [0,0,0,0,50331169] 0) (t [0,0,0,0,50331169] 0))) (t [0,0,528361,0,50859529] 0)))))))) (w 1227558 (b (d (w 7860282 (b (t [0,17305345,0,528361] 0) (t [17305345,0,0,528361] 0)))) (c [7864260,12054552,12582912,62914080] 188742194 0))))) (w 935610 (b (w 1227558 (b (t [29359897,0,12582913] 0) (t [0,12582913,0,7864261,0,7864261] 0))) (t [0,13810471,0,1227559,0,9091819] 0))))) (w 547746 (b (t [14217721,0,14746081,0,2163169,10027429] 0) (t [0,14746081,0,2163169,0,10027429] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked87 :
    check factors [] chunkCert87 chunkX87 chunkY87 1048573 = true := by
  decide +kernel
private theorem chunkKill87 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX87 chunkY87 1048573 → False := by
  apply sound C factors [] ?_ chunkCert87 chunkX87 chunkY87 1048573 chunkChecked87
  intro X Y N hh
  simp at hh

private def chunkX88 : List ℕ := [1048573,524287,262111,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY88 : List ℕ := [942079,912409,741679,524221,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert88 : Certificate := (b (w 956544 (b (w 118014 (b (w 2045154 (b u (w 103962 (b u (d (w 7652358 (b (c [17043210,50859528,52522920] 1023675849 0) (t [52522921,0,0,0,17043211,17043211] 0)))))))) (w 2045154 (b (t [29359897,12054553,30191617] 0) (t [12054553,30191617,0,0,29097763,29097763] 0))))) (w 118014 (b (w 2045154 (b (w 103962 (b (c [11823654,29255934] 270788679 0) (t [29255935,64473511,0,0,11823655,11823655] 0))) (w 103962 (b (t [0,0,0,28993801,11823655,11823655] 0) (t [64473511,0,0,28993801,11823655,11823655] 0))))) (t [32236771,0,0,2045155,13972771,13972771] 0))))) (w 236160 (b (w 720384 (b (w 960000 (b (w 1203168 (b (d (w 2097210 (b (w 5763072 (b (w 7680000 (b (w 9625344 (b (w 4718856 (b (t [0,1035460321,0,0,0,2109204481] 0) (t [1035460321,0,2334055135,0,574093609,2410892161,574093609] 0))) (t [0,0,0,0,578812465,0,4718857] 0))) (w 9625344 (b (t [1040179177,0,0,403146871,578812465,0,4718857] 0) (t [0,0,0,403146871,578812465,0,4718857] 0))))) (w 7680000 (b (t [0,0,9625345,0,588437809,0,14344201] 0) (t [0,9625345,412772215,0,588437809,0,14344201] 0))))) (w 5763072 (b (t [0,17305345,7680001,0,596117809,0,22024201] 0) (t [17305345,7680001,0,0,596117809,0,22024201] 0)))))) (t [19734553,12054553,6291481,0,0,62914081,34078753] 0))) (w 1203168 (b (t [29359897,12054553,6291481,0,0,0,34078753] 0) (t [12054553,6291481,0,0,7864261,29097763,34078753,7864261] 0))))) (w 960000 (b (t [20937721,7494649,0,0,1203169,34076545,34076545] 0) (t [7494649,0,0,1203169,13130785,13130785,34076545,9067429] 0))))) (w 720384 (b (w 960000 (b (t [20937721,13257721,80894737,17977777,1203169,35281921] 0) (t [13257721,80894737,17977777,1203169,7412737,35281921,9067429] 0))) (w 960000 (b (t [20937721,80894737,17977777,1203169,2086657,34076545] 0) (t [80894737,17977777,1203169,2086657,7085077,34076545,9067429] 0))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked88 :
    check factors [] chunkCert88 chunkX88 chunkY88 1074559 = true := by
  decide +kernel
private theorem chunkKill88 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX88 chunkY88 1074559 → False := by
  apply sound C factors [] ?_ chunkCert88 chunkX88 chunkY88 1074559 chunkChecked88
  intro X Y N hh
  simp at hh

private def chunkX89 : List ℕ := [262111,131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY89 : List ℕ := [429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert89 : Certificate := (b (w 66 (b (w 217392 (b u (w 170730 hole))) (w 217392 (b (d (b (w 547746 (b (w 935610 (b (w 1227558 (b u (d (w 3669990 (b (w 4190292 (b (t [] 0) (t [] 0))) (c [4190292,36169800,55049820] 542633894 0)))))) (w 1227558 (b (t [29359897,12054553,0,44034061,44034061] 0) (t [12054553,0,44034061,7864261,7864261] 0))))) (w 935610 (b (w 1227558 (b (t [29359897,0,44034061,0,44034061] 0) (t [0,44034061,7864261,0,7864261] 0))) (t [0,45261619,1227559,0,9091819] 0))))) (t [0,46744975,2710915,547747,10575175] 0))) (w 170730 (b (t [28284679,0,3281863,32379625,37360615] 0) (w 29670 (b (t [0,0,3252193,1089025,15179809,36125569] 0) (w 132480 (b (w 956544 (b (t [14217721,118015,0,2163169,31260931] 0) (t [118015,0,2163169,14090785,14090785] 0))) (w 236160 (b (w 720384 (b (c [960000,2163168,8454648,10027428,14217720,31260930,36241920] 36241921 0) (t [8454649,46197229,2163169,14090785,960001,35036545,960001] 0))) (t [46917613,2883553,720385,1680385,35756929,1680385] 0))))))))))))) (w 66 (b (w 217392 (b (w 306894 hole) (w 170730 (b (w 136164 (b (t [0,28148515,0,3145699,32243461,37224451] 0) (t [28148515,15728611,0,3145699,32243461,37224451] 0))) (w 29670 (b (w 106494 (b (w 982530 (b (d (w 132066 (b (t [29359897,12054553,0,0,0,0,34078753] 0) (t [12054553,0,0,0,29097763,29097763,34078753] 0)))) (t [0,0,0,2163169,14090785,14090785,35036545] 0))) (t [0,15728611,0,3145699,982531,15073315,36019075] 0))) (w 106494 (b (w 25986 hole) (w 25986 (b (w 956544 (b (w 118014 (b (w 2045154 (b (t [29359897,103963,12054553,12582913] 0) (t [103963,12054553,12582913,0,29097763,29097763] 0))) (t [14099707,32236771,14628067,0,2045155,31142917] 0))) (t [118015,14746081,0,2163169,14090785,14090785] 0))) (w 236160 (b (w 720384 (b (w 960000 (b (t [20937721,13257721,7494649,13786081,0,1203169,35281921] 0) (t [13257721,7494649,13786081,0,1203169,30300931,35281921,9067429] 0))) (c [960000,2163168,8454648,10027428,14090784,14746080,31260930,35036544] 35036545 0))) (w 720384 (b (t [14217721,14746081,18937777,2163169,960001,36241921,960001] 0) (t [14746081,18937777,2163169,3046657,960001,35036545,960001] 0))))))))))))))) (w 217392 (b (t [741679,0,3452593,1289425,11316853] 0) (w 170730 (b (t [28284679,0,3281863,32379625,37360615] 0) (w 29670 (b (t [0,0,3252193,1089025,15179809,36125569] 0) (w 132480 (b (t [1074559,0,3119713,956545,15047329] 0) (t [19894321,3119713,956545,1916545,35993089,1916545] 236161))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked89 :
    check factors [(chunkX86,chunkY86,912409),(chunkX87,chunkY87,1048573),(chunkX88,chunkY88,1074559)] chunkCert89 chunkX89 chunkY89 524221 = true := by
  decide +kernel
private theorem chunkKill89 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX89 chunkY89 524221 → False := by
  apply sound C factors [(chunkX86,chunkY86,912409),(chunkX87,chunkY87,1048573),(chunkX88,chunkY88,1074559)] ?_ chunkCert89 chunkX89 chunkY89 524221 chunkChecked89
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill86 C
  · exact chunkKill87 C
  · exact chunkKill88 C

private def chunkX90 : List ℕ := [131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY90 : List ℕ := [262111,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert90 : Certificate := (b (w 94464 (b (w 524160 (b (w 126 (b (w 262146 (b (w 720384 (b (w 65790 (b (w 1341690 (b (w 755688 (b (d (w 2097210 (b (t [0,23068417,0,522125071,5763073,0,522125071] 0) (t [23068417,0,522125071,5763073,0,0,522125071] 0)))) (t [0,0,12054553,6291481,0,29097763,29097763] 0))) (t [0,12810241,7047169,0,0,755689,29853451] 0))) (w 1341690 (b (t [0,12810241,7047169,0,0,755689,29853451] 0) (t [12810241,7047169,0,0,0,755689,29853451] 0))))) (w 65790 (b (w 1341690 (b (t [0,0,7047169,0,755689,12683305,12683305] 0) (t [0,7047169,0,0,755689,12683305,12683305] 0))) (t [8388859,0,0,1341691,2097379,14024995,14024995] 0))))) (w 720384 (b (w 65790 (b (t [0,14151931,81788947,1341691,2097379,8306947] 0) (t [14151931,81788947,0,1341691,2097379,8306947] 0))) (w 65790 (b (t [0,81788947,1341691,2097379,2980867,7979287] 0) (t [81788947,0,1341691,2097379,2980867,7979287] 0))))))) (w 262146 (b (w 720384 (b (w 65790 (b (t [0,14151931,8388859,14680291,1341691,2097379,31195141] 0) (t [14151931,8388859,0,14680291,1341691,2097379,31195141] 0))) (t [8454649,65791,14746081,1407481,2163169,14090785,14090785] 0))) (t [786175,15466465,2127865,2883553,720385,8765461] 0))))) (w 126 (b (w 262146 (b (t [9175033,0,2127865,2883553,0,720385,14811169] 0) (t [82575121,2127865,2883553,1310401,720385,8765461] 0))) (w 262146 (b (t [9175033,15466465,2127865,2883553,0,720385,14811169] 0) (t [15466465,2127865,2883553,1310401,720385,8765461] 0))))))) (t [2914297,3669985,524161,1506817,9551893] 786433))) (w 94464 (b (w 217392 (b (w 306768 (b (w 126 (b (w 434784 (b (w 547746 (b (t [14217721,935611,0,65791,2163169,10027429] 0) (t [935611,0,65791,2163169,0,10027429] 0))) (t [0,613537,0,2710915,547747,10575175] 0))) (t [1048321,434785,15728611,3145699,982531,11009959] 0))) (t [434911,127,3145825,0,982657,11010085] 0))) (w 170730 (b (t [28284679,136165,3281863,136039,32379625,37360615] 0) (w 29670 (b (t [0,106495,3252193,106369,1089025,15179809,36125569] 0) (w 106368 (b (w 126 (b (w 25986 (b (t [1074559,0,1022335,3119713,956545,15047329] 0) (w 236160 (b (t [9175033,0,786175,2883553,720385,1680385,35756929,1680385] 0) (t [82575121,786175,2883553,720385,1680385,35756929,1680385] 0))))) (w 25986 (b (t [1074559,1022335,15702625,3119713,956545,15047329] 0) (t [1022335,15702625,3119713,956545,1916545,35993089,1916545] 236161))))) (w 126 (b (w 25986 (b (t [1074559,0,3119713,0,956545,15047329] 0) (t [0,3119713,1546561,956545,1916545,35993089,1916545] 236161))) (w 25986 (b (t [1074559,15702625,3119713,0,956545,15047329] 0) (t [15702625,3119713,1546561,956545,1916545,35993089,1916545] 236161))))))))))))) (w 217392 (b (t [741679,3452593,306769,1289425,11316853] 0) (w 170730 (b (t [28284679,3281863,136039,32379625,37360615] 0) (w 29670 (b (t [0,3252193,106369,1089025,15179809,36125569] 0) (c [106368,132480,1089024,1679040,2049024,3252192] 3252193 368641))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked90 :
    check factors [] chunkCert90 chunkX90 chunkY90 429823 = true := by
  decide +kernel
private theorem chunkKill90 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX90 chunkY90 429823 → False := by
  apply sound C factors [] ?_ chunkCert90 chunkX90 chunkY90 429823 chunkChecked90
  intro X Y N hh
  simp at hh

private def chunkX91 : List ℕ := [131071,8191,3967,127,73,37,31,23,19,3]
private def chunkY91 : List ℕ := [163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert91 : Certificate := (b (w 26592 (b (d (b u (w 66 (b u (d (w 982530 (b (d (w 132066 (b u (d (w 7860282 (b (c [17043210,22024200,50859528,287543304] 1023675849 0) (t [0,0,0,17043211,17043211,22024201] 0))))))) (d (w 132066 (b (t [29359897,0,0,11927617,11927617,32873377] 0) (t [0,0,29097763,11927617,11927617,32873377] 0))))))))))) (d (w 66 (b (w 524160 (b (w 126 (b (w 982530 (b (w 65790 (b u (d (w 486 (b u (d (w 7860282 (b (c [17043210,22024200,50859528,287543304,596117808] 1023675849 0) (t [0,596117809,0,0,17043211,17043211,22024201] 0))))))))) (w 65790 hole))) (w 982530 (b (w 65790 (b (d (w 486 (b (t [29359897,0,12054553,12582913,0,0,34078753] 0) (t [0,12054553,12582913,0,29097763,29097763,34078753] 0)))) (t [14151931,0,14680291,0,2097379,31195141,36176131] 0))) (w 65790 (b (t [0,14680291,0,2097379,14024995,14024995,34970755] 0) (t [0,14680291,0,2097379,14024995,14024995,34970755] 0))))))) (w 126 (b (w 982530 (b (t [14217721,0,0,2163169,0,31260931,36241921] 0) (t [0,0,2163169,0,14090785,14090785,35036545] 0))) (t [15728611,0,3145699,0,982531,15073315,36019075] 0))))) (t [0,3669985,524161,1506817,15597601] 0)))))) (w 26592 (b (w 167712 (b (w 94398 (b (w 66 hole) (w 66 (b (d (b u (w 262146 (b u (w 720384 hole))))) (d (w 262146 (b (w 720384 (b (w 1407480 (b (t [0,12810241,7047169,0,755689,29853451] 0) (t [12810241,7047169,0,0,755689,29853451] 0))) (t [8454649,1407481,0,2163169,14090785,14090785] 0))) (t [2127865,19658161,2883553,720385,8765461] 0)))))))) (w 94398 hole))) (w 167712 hole))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked91 :
    check factors [(chunkX72,chunkY72,2096893),(chunkX73,chunkY73,524287),(chunkX75,chunkY75,2031103),(chunkX89,chunkY89,524221),(chunkX90,chunkY90,429823)] chunkCert91 chunkX91 chunkY91 235519 = true := by
  decide +kernel
private theorem chunkKill91 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX91 chunkY91 235519 → False := by
  apply sound C factors [(chunkX72,chunkY72,2096893),(chunkX73,chunkY73,524287),(chunkX75,chunkY75,2031103),(chunkX89,chunkY89,524221),(chunkX90,chunkY90,429823)] ?_ chunkCert91 chunkX91 chunkY91 235519 chunkChecked91
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill72 C
  · exact chunkKill73 C
  · exact chunkKill75 C
  · exact chunkKill89 C
  · exact chunkKill90 C

private def chunkX92 : List ℕ := [524287,524221,262111,149503,8191,3967,127,73,37,31,23,19,3]
private def chunkY92 : List ℕ := [912409,235519,163819,131071,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert92 : Certificate := (b (w 106494 (b (w 982530 (b u (d (d (w 7997478 (b (d (b u (t [] 0))) (t [0,0,0,135773161,503840737,135773161] 0))))))) (w 982530 (b (t [14217721,0,14746081] 0) (t [0,14746081,0,0,14090785,14090785] 0))))) (w 106494 (b (w 262146 (b (w 720384 (b u (w 960000 (b (d (w 4503546 (b u (d (w 2957322 (b u (t [0,0,0,0,0,496033801] 0))))))) (d (w 4503546 (b (c [5636136,35864676,37742580,141409296] 471858794 0) (t [0,0,37742581,141409297,5636137,5636137,35864677] 0)))))))) (w 720384 (b (w 958956 (b (w 1044 (b u (c [13257720,20929368,45237228] 134599634 0))) (w 1044 (b (d (w 5978034 (b (t [0,11968585,4288585] 0) (t [11968585,4288585,71925601] 0)))) (t [13257721,80894737,45237229,8969137,7412737,26919937] 0))))) (w 958956 (b (w 1044 (b (t [20937721,20929369] 0) (t [20929369,0,45237229,13130785,13130785,43359325] 0))) (w 1044 (b (t [20937721,80894737,0,8969137,2086657] 0) (t [80894737,45237229,8969137,2086657,7085077,11607457] 0))))))))) (w 262146 (b (w 720384 (b (w 960000 (b (d (w 4503546 (b (t [0,13443073,5763073,6291433] 0) (t [13443073,5763073,0,6291433] 0)))) (t [13257721,7494649,13786081,45237229,148903945,148903945,45237229] 0))) (c [960000,8454648,14090784,14746080,44319324,46197228] 91399634 0))) (w 720384 (b (w 958956 (b (c [1044,13258764,13787124,20930412,45238272] 134552654 0) (c [1044,7413780,8970180,13258764,13787124,26920980] 26920981 0))) (w 958956 (b (t [20930413,13787125,45238273,13131829,1045,1045] 0) (t [13787125,45238273,8970181,2087701,1045,1045] 0))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked92 :
    check factors [] chunkCert92 chunkX92 chunkY92 942079 = true := by
  decide +kernel
private theorem chunkKill92 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX92 chunkY92 942079 → False := by
  apply sound C factors [] ?_ chunkCert92 chunkX92 chunkY92 942079 chunkChecked92
  intro X Y N hh
  simp at hh

private def chunkX93 : List ℕ := [149503,8191,3967,127,73,37,31,23,19,3]
private def chunkY93 : List ℕ := [235519,163819,131071,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert93 : Certificate := (b (d (b (w 66 (b (w 388122 (b (w 136164 (b (d (d (d (d (w 12419934 (b (d (d (w 35106702 (b u (d (d (w 326726598 (b (c [1196127360,1213170720,3327106080] 58861327329 0) (t [28729933609,1213170721,1196127361,0,1196127361] 0))))))))) (t [0,0,0,122697961,122697961] 0))))))) (t [28148515,15728611] 0))) (w 29670 hole))) (w 388122 (b (t [28284679] 0) (w 29670 (b (t [0,0,0,1089025,15179809] 0) (w 368640 (b (t [9175033,46917613,0,720385,1680385,1680385] 0) (t [46917613,1679341,720385,1680385,1680385] 0))))))))) (w 66 (b (w 388122 (b (t [28284679,136165] 0) (w 29670 (b (w 106494 (b (t [0,0,0,0,982531,15073315] 0) (t [0,15728611,0,0,982531,15073315] 0))) (w 106494 (b (w 262146 (b (c [720384,1680384,9175032,14811168,45039708] 58982354 0) (w 720384 (b (t [14217721,81854737,18937777,958957,960001,960001] 0) (t [81854737,18937777,958957,3046657,960001,960001] 0))))) (w 262146 (b (t [9175033,15466465,0,0,720385,1680385,1680385] 0) (t [15466465,19658161,1679341,720385,1680385,1680385] 0))))))))) (w 388122 (b (t [28284679] 0) (w 29670 (b (t [0,0,0,1089025,15179809] 0) (t [20026801,2047981,1089025,2049025,2049025] 368641))))))))) (d (w 66 (b (w 388122 (b (t [28284679,136165,0,136039] 0) (w 29670 (b (t [0,106495,0,106369,1089025,15179809] 0) (w 106368 (b (w 126 (b (t [0,1048321,1941487,982531,1942531,1942531] 262147) (t [1048321,15728611,1941487,982531,1942531,1942531] 262147))) (t [127,1941613,1572673,982657,1942657,1942657] 262273))))))) (t [2465773,524161,388123,2466817,388123] 786433)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked93 :
    check factors [(chunkX92,chunkY92,942079)] chunkCert93 chunkX93 chunkY93 262111 = true := by
  decide +kernel
private theorem chunkKill93 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX93 chunkY93 262111 → False := by
  apply sound C factors [(chunkX92,chunkY92,942079)] ?_ chunkCert93 chunkX93 chunkY93 262111 chunkChecked93
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill92 C

private def chunkX94 : List ℕ := [8191,3967,127,73,37,31,23,19,3]
private def chunkY94 : List ℕ := [131071,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert94 : Certificate := (b (w 14316 (b (d (w 196650 (b (d (b (w 982530 (b (w 960000 (b u (t [13257721,0,0,148903945,148903945] 0))) (w 960000 (b (t [20937721] 0) (t [0,0,148903945,13130785,13130785,43359325] 0))))) (w 982530 (b (c [960000,14217720,14746080] 91399634 0) (t [14746081,0,0,14090785,960001,960001] 0))))) (t [0,0,1506817,2466817,2466817] 0)))) (w 71700 (b (w 26592 (b (d (b u (w 66 (b u (t [0,0,0,1506817,15597601] 0))))) (d (w 66 (b (w 524160 (b (w 126 (b (w 982530 (b (t [14217721,0,65791] 0) (t [0,65791,0,0,14090785,14090785] 0))) (t [1048321,15728611,0,0,982531,15073315] 0))) (t [127,0,0,0,982657,15073441] 0))) (t [0,0,524161,1506817,15597601] 0)))))) (w 26592 hole))))) (w 14316 (b (d (w 102186 (b (t [3008761,0,1601281,15692065] 0) (t [0,1601281,2561281,0,2561281] 0)))) (w 71700 (b (w 26592 (b (d (b (t [0,0,1506883,15597667] 0) (t [0,0,1506883,15597667] 0))) (t [0,786337,1768993,15859777] 0))) (w 26592 (b (w 167712 (b (w 94398 (b (t [0,2914363,1506883,9551959] 786499) (t [2914363,20444659,1506883,9551959] 786499))) (w 94398 (b (w 66 (b (w 217392 (b (t [741679,306895,0,1289425] 0) (w 170730 (b (t [28284679,136165,0,0,37360615] 0) (w 29670 (b (t [0,106495,0,1089025,15179809,36125569] 0) (c [106494,132480,1089024,2049024,4135680,9134100] 9134101 368641))))))) (w 217392 (b (t [741679,0,1289425] 0) (t [0,170731,2249425,332881,170731] 569041))))) (w 66 (b (w 217392 (b (t [741679,306895,0,1289425] 0) (t [306895,20227201,170731,2249425,332881,170731] 569041))) (t [20444593,388123,217393,217393,388123] 786433))))))) (w 167712 (b (t [3008761,618625,1601281,9646357] 880897) (c [311856,482586,512256,618624,644736] 644737 880897))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked94 :
    check factors [(chunkX93,chunkY93,262111)] chunkCert94 chunkX94 chunkY94 149503 = true := by
  decide +kernel
private theorem chunkKill94 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX94 chunkY94 149503 → False := by
  apply sound C factors [(chunkX93,chunkY93,262111)] ?_ chunkCert94 chunkX94 chunkY94 149503 chunkChecked94
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill93 C

private def chunkX95 : List ℕ := [8191,3967,127,73,37,31,23,19,3]
private def chunkY95 : List ℕ := [81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert95 : Certificate := (b (w 32736 (b u (w 4128 (b u (w 18432 (b u (w 14316 (b u (w 98292 (b (d (b (w 66 (b u (w 217392 (b u (w 569040 (b u (w 720384 (b u (d (w 1015554 (b u (w 4998420 (b u (w 327660 (b u (w 5718048 hole)))))))))))))))) (w 66 hole))) (d (w 66 (b (w 217392 hole) (w 217392 (b (t [741679,0,306769,1289425] 0) (t [23186899,306769,1289425,9334501,36325969] 569041)))))))))))))))) (w 32736 (b (w 4128 hole) (w 4128 (b (w 18432 (b (w 14316 (b u (w 71700 (b u (w 26592 (b u (d (w 66 hole)))))))) (w 14316 (b (d (w 102186 (b (w 94464 (b u (d (w 982530 (b u (w 1407480 (b (w 755688 (b u (d (w 7733346 (b u (d (w 1048260 (b (t [0,0,0,486670591] 0) (t [0,0,33816319,486670591] 0))))))))) (w 755688 (b (d (w 7733346 (b (d (b (w 1310394 (b u (t [] 0))) (w 1310394 (b (t [1040179177] 0) (t [] 0))))) (t [17432281,0,0,503840737] 0)))) (t [0,0,29097763,11927617,11927617] 0)))))))))) (w 94464 (b (d (b u (w 982530 hole))) (c [1506816,2466816,3669984,11534244,15597600] 23592914 0)))))) (w 71700 hole))))) (w 18432 hole))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked95 :
    check factors [(chunkX48,chunkY48,16121887),(chunkX51,chunkY51,524287),(chunkX52,chunkY52,741679),(chunkX59,chunkY59,131071),(chunkX69,chunkY69,524287),(chunkX71,chunkY71,2031103),(chunkX91,chunkY91,235519),(chunkX94,chunkY94,149503)] chunkCert95 chunkX95 chunkY95 94207 = true := by
  decide +kernel
private theorem chunkKill95 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX95 chunkY95 94207 → False := by
  apply sound C factors [(chunkX48,chunkY48,16121887),(chunkX51,chunkY51,524287),(chunkX52,chunkY52,741679),(chunkX59,chunkY59,131071),(chunkX69,chunkY69,524287),(chunkX71,chunkY71,2031103),(chunkX91,chunkY91,235519),(chunkX94,chunkY94,149503)] ?_ chunkCert95 chunkX95 chunkY95 94207 chunkChecked95
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill48 C
  · exact chunkKill51 C
  · exact chunkKill52 C
  · exact chunkKill59 C
  · exact chunkKill69 C
  · exact chunkKill71 C
  · exact chunkKill91 C
  · exact chunkKill94 C

private def chunkX96 : List ℕ := [8191,3967,127,73,37,31,23,19,3]
private def chunkY96 : List ℕ := [40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert96 : Certificate := (b (w 7752 (b u (w 12288 (b u (w 32736 (b u (w 4128 (b u (w 32748 (b u (w 71700 (b u (w 26592 (b u (d (w 66 (b (w 388122 (b u (w 29670 (b u (w 106368 hole))))) (w 388122 (b (w 136038 (b (d (b (t [0,27100195] 0) (t [0,27100195] 0))) (t [28148641] 0))) (w 29670 (b (w 106368 (b (w 982656 (b (w 65790 (b u (t [14151931] 0))) (w 65790 (b (t [] 0) (t [] 0))))) (t [0,0,0,982657] 0))) (w 106368 (b (w 262272 (b (w 720384 (b (w 65790 (b (d (d (w 2098182 (b (t [0,0,5763073,597090313] 0) (t [0,5763073,0,597090313] 0))))) (t [14151931,8388859] 0))) (t [8454649,65791] 0))) (w 720384 (b (t [14217721,65791,0,58262017] 0) (t [65791,0,3046657,12567457] 0))))) (w 262272 (b (t [9175033,0,0,720385] 0) (t [0,1310401,720385,13287841] 0)))))))))))))))))))))))))) (w 7752 (b (w 12288 (b u (w 32736 (b u (w 4128 (b u (w 18432 (b u (w 112608 (b (w 167712 (b u (w 94398 (b u (w 66 (b u (w 131064 hole))))))) (w 167712 hole))))))))))) (w 12288 hole))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked96 :
    check factors [(chunkX42,chunkY42,1048447),(chunkX43,chunkY43,655351),(chunkX47,chunkY47,429823),(chunkX95,chunkY95,94207)] chunkCert96 chunkX96 chunkY96 74167 = true := by
  decide +kernel
private theorem chunkKill96 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX96 chunkY96 74167 → False := by
  apply sound C factors [(chunkX42,chunkY42,1048447),(chunkX43,chunkY43,655351),(chunkX47,chunkY47,429823),(chunkX95,chunkY95,94207)] ?_ chunkCert96 chunkX96 chunkY96 74167 chunkChecked96
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill42 C
  · exact chunkKill43 C
  · exact chunkKill47 C
  · exact chunkKill95 C

private def chunkX97 : List ℕ := [4194271,655351,524287,131071,126943,81919,9343,3967,127,73,37,31,23,19,3]
private def chunkY97 : List ℕ := [5242807,3438223,2991103,1048573,94207,40639,29209,20479,10159,8191,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert97 : Certificate := (b (w 528480 (b u (w 16776984 (b u (d (w 42055278 (b (d (d (d (w 468849966 (b (w 737675136 (b (t [0,40869249121,53811934849] 0) (t [40869249121,53811934849] 0))) (t [54549609985,737675137] 0)))))) (d (w 87824202 (b (t [0,1773682561,0,1036007425,0,3821019139] 0) (t [1773682561,0,1036007425,0,574033921,3821019139,574033921] 0))))))))))) (w 528480 (b (w 16776984 (b u (d (w 42055278 (b (d (w 41652042 (b (d (d (w 302241798 (b u (w 805324800 (b (d (d (d (w 16097476494 (b (w 22614423168 (b u (w 30006397440 (b u (w 51539705856 (b u (d (d (t [] 0))))))))) (w 22614423168 (b (w 30006397440 (b (w 25885371390 (b u (w 25654334466 (b u (d (t [10720089538435] 0)))))) (w 25885371390 (b (w 25654334466 (b u (t [] 0))) (w 25654334466 (b (t [] 0) (t [] 0))))))) (w 30006397440 (b (t [0,0,0,0,0,51539705857] 0) (t [0,0,0,0,51539705857] 0)))))))))) (t [31129862017,53744285185,0,135290388481,83750682625] 0))))))) (t [0,0,0,1082179585,3899688961] 0)))) (d (w 41652042 (b (w 46172160 (b (t [0,0,0,0,1036007425,3955261441] 0) (t [0,0,0,1036007425,574033921,3955261441,574033921] 0))) (w 46172160 (b (t [0,0,0,1036007425,441288961,3955261441,441288961] 0) (t [0,0,1036007425,441288961,574033921,3955261441,441288961] 0))))))))))) (w 16776984 (b (c [75609444,226425096,272597256,713886216,846631176,1040179176,1308604680] 1308604681 0) (t [0,1308604681,0,226425097,75609445,75609445,75609445] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked97 :
    check factors [] chunkCert97 chunkX97 chunkY97 16248703 = true := by
  decide +kernel
private theorem chunkKill97 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX97 chunkY97 16248703 → False := by
  apply sound C factors [] ?_ chunkCert97 chunkX97 chunkY97 16248703 chunkChecked97
  intro X Y N hh
  simp at hh

private def chunkX98 : List ℕ := [5242807,655351,524287,131071,126943,81919,9343,3967,127,73,37,31,23,19,3]
private def chunkY98 : List ℕ := [4194271,3438223,2991103,1048573,94207,40639,29209,20479,10159,8191,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert98 : Certificate := (b (w 1572918 (b u (w 4190172 (b u (w 528480 (b u (w 16514850 (b u (d (w 524286 (b (w 42055260 (b (d (w 41652042 (b u (d (w 16908282 (b u (d (d (w 16422 (b (t [0,53744285185,0,0,0,2012184577] 0) (t [53744285185,0,0,0,2012184577] 0))))))))))) (d (w 41652042 (b (w 46172160 (b (w 230715384 (b (d (d (w 16422 (b (t [0,0,0,31129862017,40466047585,22355593585,2113929217,22355593585] 0) (t [0,0,31129862017,40466047585,22355593585,2113929217,22355593585] 0))))) (t [0,32740478857,0,0,23966210425,3724546057,23966210425] 0))) (w 230715384 (b (c [343318536,3724546056,9183440904,23966210424] 24159006314 0) (t [32740478857,0,0,23966210425,343318537,3724546057,343318537] 0))))) (w 46172160 (b (w 230715384 (b (c [210573576,3622801416,3724546056,7717474824,23194365384,23966210424] 24159006314 0) (t [0,0,0,23966210425,210573577,3724546057,210573577] 0))) (w 230715384 (b (c [210573576,343318536,3622801416,3724546056,7717474824,9183440904,23194365384] 23194365385 0) (t [0,0,23966210425,210573577,343318537,3724546057,210573577] 0)))))))))) (w 42055260 (b (t [0,0,0,0,150815653] 0) (t [0,0,2977820581,150815653,196987813,4152249253,638276773] 0)))))))))))))) (w 1572918 (b (w 4190172 (b u (w 528480 (b u (t [0,0,0,243202081,289374241] 0))))) (w 4190172 (b (w 528480 (b u (w 16514850 (b (t [0,2046541951,0,0,272859391,846893311] 0) (d (w 524286 (b (c [42055260,239043072,469758456,813076992,2012725632] 3019875794 0) (t [2012725633,0,0,3019875841,42055261,42055261,42055261] 0)))))))) (w 528480 (b (w 16514850 (b (t [0,0,0,226687231,272859391,714148351] 0) (d (w 524286 (b (c [42055260,192870912,239043072,469758456,680332032,813076992] 3019875794 0) (c [42055260,192870912,239043072,680332032,813076992] 3019875794 0)))))) (w 16514850 (b (t [0,0,0,226687231,272859391,714148351] 0) (t [0,0,33816319,226687231,75871579,75871579,75871579] 0))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked98 :
    check factors [] chunkCert98 chunkX98 chunkY98 10485613 = true := by
  decide +kernel
private theorem chunkKill98 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX98 chunkY98 10485613 → False := by
  apply sound C factors [] ?_ chunkCert98 chunkX98 chunkY98 10485613 chunkChecked98
  intro X Y N hh
  simp at hh

private def chunkX99 : List ℕ := [655351,524287,131071,126943,81919,9343,3967,127,73,37,31,23,19,3]
private def chunkY99 : List ℕ := [2991103,1048573,94207,40639,29209,20479,10159,8191,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert99 : Certificate := (b (w 756048 (b u (w 1048536 (b u (d (w 5763090 (b u (w 528480 (b u (w 16514850 (b u (d (w 524286 (b (d (w 125762562 (b (d (w 16908282 (b (d (w 268425234 (b u (w 805324800 (b u (w 2113929216 (b u (w 2780067840 (b u (d (d (w 5111422854 (b (t [0,0,860990703745,52620820609,0,860990703745] 0) (t [0,0,860990703745,52620820609,0,860990703745] 0)))))))))))))) (d (w 268425234 (b (w 805324800 (b (w 2113929216 (b (t [0,0,38687670241,29015932801,0,2780067841] 0) (t [0,38687670241,29015932801,0,2780067841] 0))) (t [40801599457,31129862017,0,4893997057,0,2113929217] 0))) (t [31935186817,0,5699321857,0,0,2919254017] 0))))))) (d (w 16908282 (b (t [0,6504613897,805292041,0,3622801417,3724546057] 0) (t [0,6504613897,805292041,0,3622801417,3724546057] 0))))))) (t [0,1275050497,0,0,192870913,4194304513] 0))))))))))))))) (w 756048 (b (w 1048536 (b u (d (w 5763090 hole)))) (w 1048536 (b (d hole) (d (w 1572918 (b (w 4190172 (b (t [0,0,0,528481,289902721] 0) (t [0,0,528481,243730561,289902721] 0))) (w 4190172 (b (c [528480,17043330,50859648,92914908,289902720] 731191634 0) (t [0,528481,17043331,243730561,92914909,17043331,92914909] 0)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked99 :
    check factors [(chunkX97,chunkY97,16248703),(chunkX98,chunkY98,10485613)] chunkCert99 chunkX99 chunkY99 3438223 = true := by
  decide +kernel
private theorem chunkKill99 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX99 chunkY99 3438223 → False := by
  apply sound C factors [(chunkX97,chunkY97,16248703),(chunkX98,chunkY98,10485613)] ?_ chunkCert99 chunkX99 chunkY99 3438223 chunkChecked99
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill97 C
  · exact chunkKill98 C

private def chunkX100 : List ℕ := [81919,9343,3967,127,73,37,31,23,19,3]
private def chunkY100 : List ℕ := [40639,29209,20479,10159,8191,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert100 : Certificate := (b (w 32736 (b (w 4128 (b u (d (d (w 6 (b u (w 131064 (b u (t [15593353,23273227,0,0,23273227] 0))))))))) (w 4128 (b (d (d (w 6 (b u (w 131064 (b u (d (w 720402 (b (d (w 132066 (b (d (w 7860282 (b (c [7679754,17305344,151521288,289902600] 1023675849 0) (t [17305345,0,7679755,151521289,289902601,7679755] 0)))) (t [12054553,29097763,19734307,163575841,0,19734307] 0)))) (t [2163169,21897475,0,0,14090785,14090785] 0)))))))))) (t [0,524281,0,1900033] 0))))) (w 32736 (b (w 4128 (b (d (d (w 6 (b (w 131064 (b (w 393222 (b u (d (w 893958 (b u (w 447120 hole)))))) (w 393222 (b (d (w 893958 (b (w 1203168 (b (t [29359897,19734553,0,12054433,163575841] 0) (t [19734553,0,62914081,12054433,163575841] 0))) (w 447120 (b (w 756048 (b (t [29359897,0,0,12054433,163575841] 0) (t [0,0,29097763,12054433,163575841,29097763] 0))) (w 756048 (b (t [29359897,0,12054433,25951921,104969341,104969341,25951921] 0) (t [0,7864261,12054433,25951921,104969341,29097763,7864261] 0)))))))) (d (w 893958 (b (t [20937721,13786081,1203169,13257601,164779009] 0) (c [447120,1203168,9067428,13257600,13786080,27155088,30300930] 30300931 0)))))))) (w 131064 (b (d (d (w 369702 (b (t [20937721,2251705,1203169,13257601] 0) (t [2251705,1203169,13257601,447121,30300931,447121] 0))))) (t [3538921,15593353,29490841,2782873,2335753,2335753] 0))))))) (t [0,524281,3307153,2860033,2860033] 0))) (w 4128 (b (t [4063201,524281,3307153,1900033,2860033,2860033] 0) (t [524281,3307153,1900033,2860033,2860033] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked100 :
    check factors [(chunkX99,chunkY99,3438223)] chunkCert100 chunkX100 chunkY100 94207 = true := by
  decide +kernel
private theorem chunkKill100 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX100 chunkY100 94207 → False := by
  apply sound C factors [(chunkX99,chunkY99,3438223)] ?_ chunkCert100 chunkX100 chunkY100 94207 chunkChecked100
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill99 C

private def chunkX101 : List ℕ := [9343,3967,127,73,37,31,23,19,3]
private def chunkY101 : List ℕ := [29209,20479,10159,8191,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert101 : Certificate := (b (d (w 12930 (b u (w 32736 (b u (w 4128 (b u (t [0,3307153,1900033,3307153] 0)))))))) (d (w 642 (b (w 12288 hole) (w 12288 (b (w 32736 (b (w 4128 (b (w 55788 (b u (d (w 150570 (b (d (b (w 262146 (b (t [9175033,0,2883553,14937985,22617859,0,22617859] 0) (t [82575121,2883553,14937985,22617859,1679041,9093121] 0))) (t [15728611,3145699,15200131,22880005,1941187,9355267] 262147))) (t [3669985,15724417,23404291,2465473,9879553] 786433)))))) (w 55788 (b (d (b (t [11585227,15874987] 0) (t [0,15874987] 0))) (t [0,0,2802901,10216981] 1123861))))) (w 4128 (b (w 55788 (b (d (b (w 150570 (b (d (b (t [0,10910371,3145699,22880005,982531,15073315] 0) (t [15728611,10910371,3145699,22880005,982531,15073315] 0))) (t [11434657,3669985,23404291,1506817,15597601] 0))) (t [0,3820555,0,1657387,15748171] 0))) (t [4007413,0,2802901,1844245,9889321] 1123861))) (t [0,55789,1900033] 1179649))))) (w 32736 (b (w 4128 (b (w 55788 (b (d (b (t [11585227,3820555,15874987,2617387,2617387] 0) (t [0,3820555,15874987,2617387,2617387] 0))) (t [4007413,0,2802901,2804245,48661] 1123861))) (w 55788 (b (t [186859,0,2804245,2804245] 0) (t [0,2802901,2804245,48661] 1123861))))) (w 4128 (b (w 55788 (b (t [186859,4007413,1844245,2804245,2804245] 0) (t [4007413,2802901,725551,2804245,48661] 1123861))) (t [55789,781339,2860033,104449] 1179649)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked101 :
    check factors [(chunkX100,chunkY100,94207)] chunkCert101 chunkX101 chunkY101 40639 = true := by
  decide +kernel
private theorem chunkKill101 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX101 chunkY101 40639 → False := by
  apply sound C factors [(chunkX100,chunkY100,94207)] ?_ chunkCert101 chunkX101 chunkY101 40639 chunkChecked101
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill100 C

private def chunkX102 : List ℕ := [3967,127,73,37,31,23,19,3]
private def chunkY102 : List ℕ := [9343,8191,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert102 : Certificate := (b (d (w 6546 (b (d (d (w 19494 (b u (w 4128 (b u (d (d (w 6 (b (d (b u (w 982530 (b (t [14217721,14746081,52984321] 0) (t [14746081,52984321] 0))))) (t [0,0,1506817] 0))))))))))) (d (w 40482 (b (w 32736 (b (w 4128 (b (w 18432 (b (t [0,4044769] 0) (t [4044769] 0))) (t [0,0,0,18433] 0))) (w 4128 (b (t [4063201,0,0,1900033,18433] 0) (t [0,0,1900033,18433] 0))))) (w 32736 (b (w 4128 (b (t [4063201,0,0,18433,298753] 0) (t [0,0,18433,298753] 0))) (t [0,1904161,22561,302881] 0))))))))) (w 8382 (b (w 1938 (b (d (d (w 12294 (b (w 32736 (b (w 4128 (b (t [4063201,0,0,0,2242177] 0) (t [0,0,0,2242177] 0))) (t [0,0,2246305,1904161] 0))) (w 32736 (b (t [0,0,2246305] 0) (t [0,2246305,1904161] 0))))))) (t [0,106465,73729] 61441))) (w 1938 (b (w 6384 (b (t [0,0,100081] 0) (d (w 20442 (b (t [0,0,52777,20041] 0) (t [0,52777,2916937,75337,20041] 0)))))) (w 6384 (b (w 13776 (b (t [0,0,86305] 0) (t [2108401,86305] 41281))) (w 2346 (b (t [29209,97735,120295] 0) (w 11430 (b (t [0,86305,108865,53569] 0) (t [86305,33529,33529,53569] 41281))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked102 :
    check factors [] chunkCert102 chunkX102 chunkY102 10159 = true := by
  decide +kernel
private theorem chunkKill102 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX102 chunkY102 10159 → False := by
  apply sound C factors [] ?_ chunkCert102 chunkX102 chunkY102 10159 chunkChecked102
  intro X Y N hh
  simp at hh

private def chunkX103 : List ℕ := [153064063,8126431,2620927,253951,131071,16381,8191,5119,127,73,37,31,23,19,3]
private def chunkY103 : List ℕ := [260045791,67108351,66572383,65011447,38273023,33548287,33292033,16252861,12058531,4194271,2991103,524287,507901,470947,429823,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert103 : Certificate := (b (w 839600970 (b u (w 83370174 (b u (w 939500544 (b u (w 1174428672 (b u (w 4261347840 (b u (d (w 7457415618 (b (d (d (d (w 6 (b (w 70263394824 (b u (t [0,0,798860673025] 0))) (t [0,0,70263394825] 0)))))) (w 23345488704 (b (w 20870526720 (b (t [] 0) (t [0,0,0,1030784286721] 0))) (w 20870526720 (b (c [26230267356,197567938560,696855859200,996428611584] 3092352860114 0) (c [26230267356,197567938560,696855859200,996428611584,1030784286720] 3092352860114 0)))))))))))))))))) (w 839600970 (b (w 83370174 (b u (w 939500544 (b (d (d (w 7244263302 (b (t [] 0) (t [0,0,293883000961] 0))))) (t [0,16505215873,0,65631968257] 0))))) (w 83370174 (b (w 939500544 (b (w 1174428672 (b u (d (d (w 2546548614 (b (t [0,0,0,246694690945] 0) (t [0,0,293883000961,246694690945] 0))))))) (w 1174428672 (b (d (d (w 2546548614 (b (c [28256225664,49126752384,246694690944,745982611584] 881649002834 0) (t [0,0,293883000961,28256225665,0,49126752385,28256225665] 0))))) (w 4261347840 (b (t [0,0,11069439361,39325665025,0,39325665025] 0) (t [0,11069439361,39325665025,0,15980176321,15980176321,15980176321] 0))))))) (w 939500544 (b (w 1174428672 (b (t [0,0,15330787201,262025478145] 0) (t [0,15330787201,262025478145] 0))) (w 1174428672 (b (t [0,15330787201,43587012865,0,64457539585,43587012865] 0) (t [15330787201,43587012865,0,4261347841,4261347841,20241524161] 0))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked103 :
    check factors [] chunkCert103 chunkX103 chunkY103 1224512503 = true := by
  decide +kernel
private theorem chunkKill103 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX103 chunkY103 1224512503 → False := by
  apply sound C factors [] ?_ chunkCert103 chunkX103 chunkY103 1224512503 chunkChecked103
  intro X Y N hh
  simp at hh

private def chunkX104 : List ℕ := [8126431,2620927,253951,131071,16381,8191,5119,127,73,37,31,23,19,3]
private def chunkY104 : List ℕ := [16252861,12058531,4194271,2991103,524287,507901,470947,429823,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert104 : Certificate := (w 786312 (b u (w 256254 (b u (w 4724736 (b u (w 26738424 (b u (w 1560936 (b u (w 535968 (b u (d (w 18847362 (b (w 106981728 (b u (d (d (w 184329342 hole))))) (w 106981728 (b (w 43746336 (b (d (d (w 328052742 (b u (w 604262400 (b u (w 939500544 (b u (w 1207163910 (b (w 4027317210 (b u (d (w 7281282150 (b u (d (d (w 37446593910 (b (t [0,4269294241] 0) (t [4269294241,0,399430334977,0,1398006172417] 0)))))))))) (w 4027317210 (b (d (b (t [0,0,0,52076021827,180887882071,180887882071] 0) (t [49928791867,0,0,52076021827,180887882071,180887882071] 0))) (t [0,15602747461,0,60397487137,189209347381,15602747461] 0))))))))))))) (d (d (w 328052742 (b (c [1543221246,2718191616,4579264224,6778244064,6979539456,67175731200] 67175731201 0) (w 217337856 (b (t [0,6560906209,0,2533588999,2533588999,2500853761] 0) (w 386924544 (b (c [939500544,2113929216,2146664454,3975001824,4893463296,6173981664,6375277056,11826954240] 11826954241 0) (t [6173981665,3975001825,939500545,2146664455,2113929217,3975001825,939500545] 0))))))))))) (w 43746336 (b (c [1239429120,2783192064,3990355974] 13670645714 0) (c [1239429120,1456766976,1760321346,2783192064,3957620736,3990355974,5818693344] 5818693345 0))))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked104 :
    check factors [(chunkX103,chunkY103,1224512503)] chunkCert104 chunkX104 chunkY104 32505721 = true := by
  decide +kernel
private theorem chunkKill104 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX104 chunkY104 32505721 → False := by
  apply sound C factors [(chunkX103,chunkY103,1224512503)] ?_ chunkCert104 chunkX104 chunkY104 32505721 chunkChecked104
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill103 C

private def chunkX105 : List ℕ := [2620927,253951,131071,16381,8191,5119,127,73,37,31,23,19,3]
private def chunkY105 : List ℕ := [4194271,2991103,524287,507901,470947,429823,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert105 : Certificate := (b (w 3932100 (b u (w 4194330 (b u (d hole))))) (w 3932100 (b (d (w 8388666 (b (w 1042560 (b u (w 4724736 (b u (w 28299360 (b (d (d (c [5856195942] 16776240327 0))) (d (w 19919298 (b (t [1071448441,0,0,0,4108348801] 0) (t [0,0,5969421409,0,150728065,150728065] 0)))))))))) (w 1042560 (b (w 4724736 (b u (t [0,0,0,2334645121,265519105,265519105] 0))) (w 4724736 (b (w 28299360 (b (t [] 0) (t [] 0))) (w 28299360 (b (t [0,0,0,2306345761,2306345761] 0) (t [0,0,2306345761,86491681,237219745,86491681] 0)))))))))) (d (w 8388666 (b (w 786306 (b (w 256254 (b (w 4724736 (b (t [] 0) (t [0,0,0,0,1722286081] 0))) (w 4724736 (b (t [0,0,0,0,1504948225,1504948225] 0) (t [0,0,0,114791041,114791041,1504948225] 0))))) (w 256254 (b (w 4724736 (b (t [0,0,0,0,28835329] 0) (t [0,0,0,28835329,265519105,265519105] 0))) (w 4724736 (b (c [28299360,28835328,1504948224] 1722286034 0) (c [28299360,28835328,114791040,265519104,1504948224] 1722286034 0))))))) (w 786306 (b (w 256254 (b (t [0,0,0,1461715201,4724737,1461715201] 0) (t [0,0,1461715201,119515777,4724737,1461715201] 0))) (w 256254 (b (t [0,0,1461715201,33560065,270243841,4724737,1461715201] 0) (w 4724736 (b (t [0,0,1456990465,28835329,28299361,28299361,1456990465] 0) (t [0,1456990465,28835329,28299361,28299361,114791041,1456990465] 0)))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked105 :
    check factors [(chunkX104,chunkY104,32505721)] chunkCert105 chunkX105 chunkY105 8126431 = true := by
  decide +kernel
private theorem chunkKill105 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX105 chunkY105 8126431 → False := by
  apply sound C factors [(chunkX104,chunkY104,32505721)] ?_ chunkCert105 chunkX105 chunkY105 8126431 chunkChecked105
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill104 C

private def chunkX106 : List ℕ := [8126431,2991103,253951,131071,16381,8191,5119,127,73,37,31,23,19,3]
private def chunkY106 : List ℕ := [16252861,4194271,2620927,524287,507901,470947,429823,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert106 : Certificate := (b (w 9619464 (b u (w 4724736 (b u (w 26738424 (b u (w 2096904 (b u (d (w 18847362 (b (w 106981728 (b (d (d (w 184329342 (b (w 117392394 (b (w 805578750 (b (t [0,40793473057,0,6173981665] 0) (t [40793473057,0,6173981665] 0))) (t [0,6979560415,0,67377047551] 0))) (w 117392394 (b (t [41599051807,6979560415,18250295167] 0) (t [6979560415,18250295167,0,67377047551] 0))))))) (t [964466713,0,0,1081859107,1081859107] 0))) (t [0,106981729,1188840835,4141084039,1188840835] 0)))))))))))) (w 9619464 (b (w 4724736 (b u (w 26738424 (b (w 2096904 (b u (c [369592686,1274796546,2013257952] 4227826113 0))) (w 2096904 (b (d (w 125829090 (b (w 176655246 (b (w 100165770 (b (w 336535266 (b (d (w 400679502 (b (d (t [0,0,0,4026498019] 0)) (t [0,0,6173981665] 0)))) (t [0,13101031111,7448063239] 0))) (t [336535267,7784598505] 0))) (c [100165770,4461348864,5689077906,7884764274] 27512165331 0))) (w 176655246 (b (t [436701037,100165771] 0) (t [100165771,4461348865,0,5689077907,0,4461348865] 0)))))) (t [0,192937441,369592687,1274796547,1274796547,369592687] 0))))))) (w 4724736 (b (w 26738424 (b (w 2096904 (b u (t [2013257953,0,0,1274796547,4227039751,1274796547] 0))) (w 2096904 (b (d (t [402650107,0,125829091,5991562243] 0)) (t [0,192937441,0,1274796547,4227039751,1274796547] 0))))) (w 26738424 (b (w 2096904 (b (c [85955712,369592686,469758456,2013257952] 4227826113 0) (t [2013257953,369592687,1274796547,85955713,1274796547,85955713] 0))) (w 2096904 (b (c [85955712,192937440,369592686,469758456] 4227826113 0) (t [192937441,369592687,1274796547,85955713,1274796547,85955713] 0))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked106 :
    check factors [] chunkCert106 chunkX106 chunkY106 23928823 = true := by
  decide +kernel
private theorem chunkKill106 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX106 chunkY106 23928823 → False := by
  apply sound C factors [] ?_ chunkCert106 chunkX106 chunkY106 23928823 chunkChecked106
  intro X Y N hh
  simp at hh

private def chunkX107 : List ℕ := [7535167,4194271,253951,131071,16381,8191,5119,127,73,37,31,23,19,3]
private def chunkY107 : List ℕ := [8126431,5200903,2991103,2620927,524287,507901,470947,429823,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert107 : Certificate := (b (d (w 2365062 (b (w 1042560 (b (w 5880 (b u (w 4718856 (b u (c [265519104] 2411200449 0))))) (w 5880 (b (w 4718856 (b u (w 28299360 (b u (d (w 19919298 (b (t [1071448441,920669281,0,0,4108348801] 0) (c [150728064,920669280,4108348800,4745844318,8369694354] 9643035969 0)))))))) (w 4718856 (b (w 28299360 (b (d (t [] 0)) (t [] 0))) (w 28299360 (b (t [] 0) (t [0,0,0,86491681,237219745,86491681] 0))))))))) (w 1042560 (b (w 5880 (b (w 4718856 (b u (c [265519104,1035460320,2334645120] 2411200449 0))) (w 4718856 (b (t [] 0) (t [0,0,0,2334645121,265519105,265519105] 0))))) (w 5880 (b (w 4718856 (b (w 28299360 (b (d (d (t [0,0,807443815] 0))) (t [0,1007160961] 0))) (w 28299360 (b (t [0,1007160961,0,2306345761,2306345761] 0) (t [1007160961,0,2306345761,86491681,237219745,86491681] 0))))) (w 4718856 (b (c [28299360] 2411200449 0) (c [28299360,114791040,265519104,2334645120] 2411200449 0)))))))))) (d (w 2365062 (b (w 1042560 (b (w 5880 (b (w 4718856 (b (t [0,1035460321] 0) (t [1035460321,0,0,0,265519105,265519105] 0))) (t [0,0,0,0,270237961,4718857] 0))) (w 5880 (b (w 4718856 (b (c [28299360,1035460320] 2411200449 0) (t [1035460321,0,0,28299361,28299361,114791041] 0))) (c [4718856,33018216,119509896,270237960] 2113912521 0))))) (w 1042560 (b (w 5880 (b (t [1040179177,0,0,0,270237961,4718857] 0) (t [0,0,0,0,270237961,4718857] 0))) (w 5880 (b (c [4718856,33018216,119509896,270237960,1040179176] 2113912521 0) (t [0,0,0,33018217,33018217,4718857] 0)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked107 :
    check factors [] chunkCert107 chunkX107 chunkY107 15070333 = true := by
  decide +kernel
private theorem chunkKill107 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX107 chunkY107 15070333 → False := by
  apply sound C factors [] ?_ chunkCert107 chunkX107 chunkY107 15070333 chunkChecked107
  intro X Y N hh
  simp at hh

private def chunkX108 : List ℕ := [8126431,4194271,253951,131071,16381,8191,5119,127,73,37,31,23,19,3]
private def chunkY108 : List ℕ := [7535167,5200903,2991103,2620927,524287,507901,470947,429823,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert108 : Certificate := (b (d (w 1042566 (b (w 5880 (b (w 825036 (b (d (d (d (d (w 523666110 (b u (d (w 16962 (b u (w 2113929216 (b (t [] 0) (c [4261345554] 268469010369 0)))))))))))) (w 3893820 (b (d (d (d (d (w 461364990 (b (w 855269664 (b (w 218480640 (b (t [0,1710522367,0,0,0,0,2113929217] 0) (t [1710522367,0,0,0,0,2113929217] 0))) (t [0,0,0,0,0,2332409857] 0))) (w 855269664 (b (t [1929003007,0,6593755411,0,0,2332409857] 0) (t [0,1157980357,0,0,0,2332409857,1157980357] 0))))))))) (t [1035460321,0,0,1890729985,265519105,265519105] 0))))) (w 825036 (b (t [] 0) (w 3893820 (b (t [0,0,0,0,1890729985] 0) (t [0,0,0,1890729985,265519105,265519105] 0))))))) (w 5880 (b (w 825036 (b (w 32193180 (b (t [0,0,1007160961] 0) (t [0,1007160961] 0))) (w 3893820 (b (w 28299360 (b (t [0,0,1007160961,0,1862430625,1862430625] 0) (t [0,1007160961,0,1476648865,1862430625,0,1476648865] 0))) (c [28299360,114791040,265519104,1035460320,1504948224] 1722286034 0))))) (w 825036 (b (c [32193180] 2165889789 0) (w 3893820 (b (c [28299360,1504948224] 1722286034 0) (t [0,0,28299361,1890729985,28299361,114791041,1504948225] 0)))))))))) (d (w 1042566 (b (w 5880 (b (w 825036 (b (t [0,1039354141,0,30632245,2029734271] 0) (w 3893820 (b (t [0,1035460321,0,26738425,1890729985,2025840451] 0) (t [1035460321,0,26738425,1890729985,265519105,265519105] 0))))) (w 825036 (b (t [0,0,30632245,0,2029734271] 0) (t [0,30632245,0,1894623805,269412925,3893821] 0))))) (w 5880 (b (w 825036 (b (c [30632244,32193180,225666588,1039354140,2029734270] 2029734271 0) (w 3893820 (b (c [26738424,28299360,221772768,1035460320,1504948224] 1722286034 0) (t [1035460321,26738425,28299361,1890729985,28299361,114791041,1504948225] 0))))) (w 825036 (b (t [0,30632245,0,32193181,32193181] 0) (t [30632245,0,32193181,1894623805,32193181,3893821,1508842045] 0)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked108 :
    check factors [] chunkCert108 chunkX108 chunkY108 16252861 = true := by
  decide +kernel
private theorem chunkKill108 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX108 chunkY108 16252861 → False := by
  apply sound C factors [] ?_ chunkCert108 chunkX108 chunkY108 16252861 chunkChecked108
  intro X Y N hh
  simp at hh

private def chunkX109 : List ℕ := [4194271,253951,131071,16381,8191,5119,127,73,37,31,23,19,3]
private def chunkY109 : List ℕ := [2991103,2620927,524287,507901,470947,429823,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert109 : Certificate := (b (w 2925528 (b u (d (d (w 6 (b (w 1042560 (b (w 5880 (b u (w 4718856 (b u (t [0,0,0,0,1722286081] 0))))) (w 5880 (b (w 4718856 (b u (c [114791040,1035460320,1504948224] 1722286034 0))) (w 4718856 (b (t [0,0,0,0,1504948225,1504948225] 0) (t [0,0,0,114791041,114791041,1504948225] 0))))))) (w 1042560 (b (w 5880 (b (w 4718856 (b u (t [1035460321,0,0,1456990465,1722286081,1456990465] 0))) (w 4718856 (b (t [0,0,0,0,1456990465,1456990465] 0) (t [0,0,0,1456990465,1722286081,1456990465] 0))))) (w 5880 (b (w 4718856 (b (t [0,1035460321,0,1456990465,1504948225,1456990465] 0) (t [1035460321,0,1456990465,114791041,114791041,1456990465] 0))) (t [0,0,1461709321,119509897,4718857,1461709321] 0))))))))))) (w 2334264 (b (w 591264 (b (w 6943902 (b u (w 1182528 (b u (d (w 1042566 (b u (w 5880 (b u (w 4718856 (b u (w 26738424 (b (w 1560936 (b u (d (w 19919298 (b u (w 150728064 (b u (d (d (w 865197798 (b (t [0,0,0,14962164001,2181046561] 0) (t [31205494561,0,0,14962164001,2181046561] 0)))))))))))) (w 1560936 (b (d (w 126901026 (b u (t [] 0)))) (d (w 19919298 (b (w 106981728 (b (t [8061419521,964466713,0,0,4001367073] 0) (t [964466713,1804067683,0,0,1804067683] 0))) (c [106981728,150728064,1911049410,4108348800] 9643035969 0))))))))))))))))))) (w 6943902 hole))) (w 591264 (b (d hole) (d (d (w 6 (b (w 1042560 (b (c [5880,830916,4724736,270243840] 1509672914 0) (c [5880,830916,4724736,33024096,119515776,270243840] 1509672914 0))) (w 1042560 (b (c [5880,830916,4724736,270243840,1461715200] 1509672914 0) (c [5880,830916,4724736,33024096,119515776,270243840,1461715200] 1461715201 0))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked109 :
    check factors [(chunkX107,chunkY107,15070333),(chunkX108,chunkY108,16252861)] chunkCert109 chunkX109 chunkY109 5200903 = true := by
  decide +kernel
private theorem chunkKill109 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX109 chunkY109 5200903 → False := by
  apply sound C factors [(chunkX107,chunkY107,15070333),(chunkX108,chunkY108,16252861)] ?_ chunkCert109 chunkX109 chunkY109 5200903 chunkChecked109
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill107 C
  · exact chunkKill108 C

private def chunkX110 : List ℕ := [253951,131071,16381,8191,5119,127,73,37,31,23,19,3]
private def chunkY110 : List ℕ := [4194271,2991103,2620927,524287,507901,470947,429823,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert110 : Certificate := (b (w 2925528 (b (w 3932100 (b (w 4194330 (b (d (w 1042566 (b (w 4724736 (b u (t [] 0))) (w 4724736 (b (t [] 0) (t [0,0,0,114791041,114791041] 0)))))) (d (w 1042566 (b (w 4724736 (b (t [0,0,0,26738425] 0) (t [0,0,26738425] 0))) (t [0,31463161,0,119515777,4724737] 0)))))) (w 4194330 (b (d (w 1042566 (b (t [0,0,0,33560065,4724737] 0) (t [0,0,33560065,119515777,4724737] 0)))) (t [48758587,0,50855491,17295427,22020163] 0))))) (w 3932100 (b (t [0,0,20447197,21489757,26214493] 0) (t [0,20447197,55049821,21489757,26214493] 0))))) (w 2334264 (b (w 591264 (b (w 6943902 (b (w 1182528 (b (d (w 786312 (b (w 256254 (b (t [0,0,0,0,4724737] 0) (t [0,0,0,119515777,4724737] 0))) (w 256254 (b (t [0,0,0,33560065,270243841,4724737] 0) (w 4724736 (b (t [0,0,0,28835329,28299361,28299361] 0) (t [0,0,28835329,28299361,28299361,114791041] 0)))))))) (d (w 786312 (b (t [0,0,31719415,256255,4980991] 0) (w 256254 (b (t [0,0,31463161,33560065,270243841,4724737] 0) (t [0,31463161,33560065,33024097,33024097,4724737] 0)))))))) (w 1182528 (b (d (w 786312 (b (t [0,0,0,256255,4980991] 0) (t [0,0,33816319,256255,33280351,4980991] 0)))) (d (w 786312 (b (t [0,31719415,0,256255,4980991] 0) (t [31719415,0,33816319,256255,33280351,4980991] 0)))))))) (w 6943902 (b (t [0,17435395,18221701,18477955,18221701,23202691] 0) (t [0,17435395,18221701,18477955,18221701,23202691] 0))))) (w 591264 (b (w 3932100 (b (t [0,4194331,21489757,0,54513853,26214493] 0) (w 4194330 (b (c [17039172,17295426,18126342,22020162,50319522,50855490,136811202] 136811203 0) (t [48758587,17039173,17295427,18126343,17039173,18126343,18126343] 0))))) (c [3932100,24379296,25165602,25421856,26252772,30146592,58445952] 58445953 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked110 :
    check factors [] chunkCert110 chunkX110 chunkY110 5200903 = true := by
  decide +kernel
private theorem chunkKill110 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX110 chunkY110 5200903 → False := by
  apply sound C factors [] ?_ chunkCert110 chunkX110 chunkY110 5200903 chunkChecked110
  intro X Y N hh
  simp at hh

private def chunkX111 : List ℕ := [524287,429823,131071,16381,8191,5119,127,73,37,31,23,19,3]
private def chunkY111 : List ℕ := [4194271,3438583,2620927,1048573,362203,253951,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert111 : Certificate := (b (w 2925498 (b u (w 8123550 (b u (w 527232 (b u (w 15728610 (b u (w 1042494 (b u (d (w 11778 (b (d (w 125830146 (b (d (w 16773114 (b (t [] 0) (t [] 0)))) (t [276819961,1029777097,0,0,0,1029777097] 0)))) (t [1222715593,0,0,4227039751,4227039751,192938497] 0)))))))))))))) (w 2925498 (b (d (b (w 524382 (b u (w 16771104 (b (d (d (d (d (d (d (w 393342 (b (t [0,0,0,0,4839719041,0,2113929217] 0) (t [0,0,0,4839719041,0,2113929217] 0))))))))) (w 33024096 (b (t [] 0) (t [] 0))))))) (w 524382 (b (w 16771104 (b (d (d (c [1929912708,4127219718,6853009542] 8454168135 0))) (w 33024096 (b (t [] 0) (t [0,1997533471,0,0,0,1997533471] 0))))) (w 16771104 (b (t [0,2030557567,0,0,0,2030557567] 0) (t [2030557567,0,0,33024097,0,33024097] 0))))))) (w 8123550 (b (w 527232 (b (w 16514850 (b (t [] 0) (t [0,0,0,33816319,1308612865] 0))) (t [0,0,0,16514851,0,16514851] 0))) (w 527232 (b (w 3535008 (b (w 12979842 (b (t [0,616698079,0,0,256255] 0) (w 256254 (b (t [0,616441825,0,0,33560065] 0) (t [616441825,0,0,33560065,33024097,33024097] 0))))) (w 11939712 (b (t [0,0,0,34856449,1296385,1309652995] 0) (w 1040130 (b (t [0,0,0,256255,0,226754815] 0) (t [0,0,33816319,256255,1308612865,33280351,226754815] 0))))))) (w 3535008 (b (w 12979842 (b (t [0,616698079,0,0,256255] 0) (t [616698079,0,0,33816319,256255,33280351] 0))) (w 11939712 (b (t [0,0,0,34856449,1296385,1309652995] 0) (w 253890 (b (t [0,0,786241,1042495,1309399105,786241] 0) (t [0,0,786241,1042495,1309399105,786241,227541055] 0))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked111 :
    check factors [] chunkCert111 chunkX111 chunkY111 5200903 = true := by
  decide +kernel
private theorem chunkKill111 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX111 chunkY111 5200903 → False := by
  apply sound C factors [] ?_ chunkCert111 chunkX111 chunkY111 5200903 chunkChecked111
  intro X Y N hh
  simp at hh

private def chunkX112 : List ℕ := [16777183,4194271,524287,470947,131071,16381,8191,5119,127,73,37,31,23,19,3]
private def chunkY112 : List ℕ := [16249951,1048573,574801,429823,362203,253951,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert112 : Certificate := (b (w 4349574 (b (w 5880 (b (w 4718856 (b (d (d (d (d (w 461364990 (b (d (w 16962 (b u (w 1589951616 (b u (w 523977600 (b u (t [0,0,0,114402156769,0,114402156769] 0)))))))) (d (w 16962 (b (w 1589951616 (b (w 523977600 (b (d (t [] 0)) (c [4261345554] 268469010369 0))) (w 523977600 (b (t [] 0) (t [0,0,4261345555,0,114402156769,0,4261345555] 0))))) (w 1589951616 (b (t [0,0,4785323155,0,0,523977601] 0) (t [0,4785323155,0,114926134369,0,523977601] 0)))))))))))) (t [1035460321,0,0,0,265519105,265519105] 0))) (w 4718856 (b (t [] 0) (t [0,0,0,0,265519105,265519105] 0))))) (w 5880 (b (w 4718856 (b (w 28299360 (b (t [0,0,1007160961,3670862881] 0) (t [0,1007160961,3670862881] 0))) (c [28299360,114791040,265519104,1035460320] 2411200449 0))) (w 4718856 (b (c [28299360] 2411200449 0) (t [0,0,0,28299361,28299361,114791041] 0))))))) (w 3053190 (b (w 1296384 (b (w 5880 (b (w 4718856 (b (d (d (t [0,920641255] 0))) (t [1035460321,0,0,0,236760025,236760025] 0))) (w 4718856 (b (t [] 0) (t [0,0,0,0,236760025,236760025] 0))))) (w 5880 (b (w 4718856 (b (t [0,1035460321] 0) (t [1035460321,0,0,236760025,114791041,114791041] 0))) (t [0,0,0,241478881,119509897,4718857] 0))))) (w 1296384 (b (w 5880 (b (w 4718856 (b (t [0,1035460321,0,0,1875655585,1875655585,221773825] 0) (t [1035460321,0,0,236760025,265519105,236760025,221773825] 0))) (t [0,0,0,241478881,270237961,4718857,226492681] 0))) (w 5880 (b (w 4718856 (b (c [28299360,221773824,1035460320,1875655584] 2334654402 0) (c [28299360,114791040,221773824,236760024,265519104,1035460320,1061859168] 1061859169 0))) (c [4718856,33018216,119509896,226492680,241478880,270237960,1066578024] 1066578025 0))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked112 :
    check factors [] chunkCert112 chunkX112 chunkY112 29198713 = true := by
  decide +kernel
private theorem chunkKill112 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX112 chunkY112 29198713 → False := by
  apply sound C factors [] ?_ chunkCert112 chunkX112 chunkY112 29198713 chunkChecked112
  intro X Y N hh
  simp at hh

private def chunkX113 : List ℕ := [524287,470947,131071,16381,8191,5119,127,73,37,31,23,19,3]
private def chunkY113 : List ℕ := [1048573,574801,429823,362203,253951,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert113 : Certificate := (b (d (w 7861410 (b (w 527232 (b (w 16776984 (b (w 4718856 (b (d (d (d (d (w 461364990 (b (w 840195264 (b (t [59331786817,0,0,0,6406046305] 0) (t [0,0,0,6406046305,0,2347484257] 0))) (c [840195264,3187679520,7246241568,7449025074,32206166304] 67645200609 0))))))) (t [1035460321,0,0,236760025,265519105,236760025] 0))) (w 4718856 (b (t [0,0,0,0,1875655585,1875655585] 0) (t [0,0,0,236760025,265519105,236760025] 0))))) (w 16776984 (b (t [1040179177,0,1191180265,241478881,270237961,4718857] 0) (t [0,0,1191180265,241478881,270237961,4718857] 0))))) (w 527232 (b (w 12421530 hole) (w 12421530 (b (w 4349574 (b (w 5880 (b (t [1040179177,0,0,1191180265,270237961,4718857] 0) (t [0,0,0,1191180265,270237961,4718857] 0))) (w 5880 (b (c [4718856,33018216,119509896,270237960,1040179176,1191180264] 1191180265 0) (t [0,0,1191180265,33018217,33018217,4718857] 0))))) (w 3053190 (b (w 1296384 (b (w 5880 (b (t [1040179177,0,0,1191180265,241478881,4718857] 0) (t [0,0,0,1191180265,241478881,4718857] 0))) (t [0,5881,1191186145,241484761,119515777,4724737] 0))) (w 253890 (b (w 1042494 (b (w 5880 (b (t [1040179177,0,0,241478881,270237961,4718857] 0) (t [0,0,0,241478881,270237961,4718857] 0))) (w 5880 (b (c [4718856,33018216,119509896,241478880,270237960,1040179176] 1040179177 0) (t [0,0,241478881,33018217,33018217,4718857] 0))))) (w 1042494 (b (t [0,5881,1191186145,241484761,270243841,4724737,226498561] 0) (c [5880,4724736,33024096,119515776,226498560,241484760,270243840] 270243841 0)))))))))))))) (w 3932130 (b (d (b (w 524382 (b (t [0,0,258255865,16771105,49795201,21495841] 0) (t [0,0,258255865,16771105,49795201,21495841] 0))) (t [0,524383,258780247,17295487,50319583,22020223] 0))) (w 8123550 (b (t [0,527233,258783097,17042083,17042083,22023073] 0) (w 527232 (b (w 12421530 (b (t [0,0,4093321,4349575,4093321,9074311] 0) (t [0,245834335,4093321,4349575,3053191,9074311,3053191] 0))) (c [12421530,15474720,15728610,16514850,16771104,21495840,49795200] 49795201 0))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked113 :
    check factors [(chunkX112,chunkY112,29198713)] chunkCert113 chunkX113 chunkY113 4194271 = true := by
  decide +kernel
private theorem chunkKill113 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX113 chunkY113 4194271 → False := by
  apply sound C factors [(chunkX112,chunkY112,29198713)] ?_ chunkCert113 chunkX113 chunkY113 4194271 chunkChecked113
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill112 C

private def chunkX114 : List ℕ := [5200903,1048573,730111,524287,131071,16381,8191,5119,127,73,37,31,23,19,3]
private def chunkY114 : List ℕ := [33548287,23363551,4194271,2620927,574801,470947,429823,362203,253951,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert114 : Certificate := (b (w 28835328 (b u (d (d (w 105383430 (b u (d (d (w 652210182 (b (w 6144 (b u (w 2146664454 (b u (t [0,0,0,187098609661,64424804347] 0))))) (w 6144 (b (w 2146664454 (b u (t [0,0,0,0,187098609661,64424804347] 0))) (c [2146664454,66571468800] 135291469761 0))))))))))))) (w 28835328 (b (d (w 18847362 (b (d (w 67688706 (b (w 163049976 (b (d (w 150778890 (b (w 922965000 (b u (w 6144 (b u (d (d (d (t [] 0)))))))) (w 922965000 (b (w 6144 (b u (t [0,0,0,17444716417] 0))) (w 6144 (b (t [0,0,0,17444716417] 0) (t [0,0,17444716417] 0)))))))) (d (w 150778890 (b (w 922965000 (b (t [] 0) (t [] 0))) (t [0,18367687561,0,0,922965001] 0)))))) (w 163049976 (b (d (w 150778890 (b (t [0,0,0,922965001] 0) (t [0,18367687561,0,922965001] 0)))) (t [687645697,0,0,1610610697] 0)))))) (d (w 67688706 (b (c [163049976,238549800,1773660672,11775492576] 23550460353 0) (w 52567992 (b (t [0,110481985,0,1721092681] 0) (t [110481985,11722924585,185981809,6395772361,0,185981809] 0))))))))) (d (w 18847362 (b (t [1071448441,0,1994413441,220752769] 0) (t [0,459302569,220752769,4141084039,4141084039,273320761] 0)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked114 :
    check factors [] chunkCert114 chunkX114 chunkY114 38273023 = true := by
  decide +kernel
private theorem chunkKill114 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX114 chunkY114 38273023 → False := by
  apply sound C factors [] ?_ chunkCert114 chunkX114 chunkY114 38273023 chunkChecked114
  intro X Y N hh
  simp at hh

private def chunkX115 : List ℕ := [524287,131071,16381,8191,5119,127,73,37,31,23,19,3]
private def chunkY115 : List ℕ := [574801,470947,429823,362203,253951,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert115 : Certificate := (b (w 318462 (b (d (w 523782 (b u (w 1573344 (b u (w 1006632 (b (d (d (w 2559942 (b u (w 10184736 (b u (w 4724736 hole))))))) (d (d (w 2559942 (b (w 9928482 (b (t [0,714341599,579074599,256255,0,4980991] 0) (w 256254 (b (t [0,714085345,578818345,33560065,1308356611,270243841,4724737] 0) (t [714085345,578818345,33560065,33024097,1308356611,33024097,4724737] 0))))) (w 9928482 (b (t [0,579074599,340524799,256255,0,4980991] 0) (t [579074599,340524799,33816319,256255,1308612865,33280351,4980991] 0)))))))))))))) (d (w 523782 (b (w 1573344 (b (t [29359897,0,19169281,12582913,29354017,62378113,34078753] 0) (t [0,19169281,12582913,29097763,29354017,29097763,34078753] 0))) (w 1573344 (b (c [1006632,12582912,19169280,29354016,29359896,34078752,62378112] 62378113 0) (t [19169281,12582913,29097763,29354017,1006633,1006633,34078753] 0)))))))) (w 318462 (b (d (w 523782 (b (w 370176 (b (w 1203168 (b (t [29359897,19734553,0,0,12055681,34078753,12055681] 0) (t [19734553,0,0,3932131,12055681,34078753,3932131] 0))) (w 1203168 (b (c [1600992,12055680,28057632,29354016,29359896,34078752,62378112,148869792] 148869793 0) (c [1600992,3932130,7864260,12055680,28057632,29097762,29354016,34078752] 34078753 0))))) (w 370176 (b (t [20937721,0,1203169,13258849,17321089,35281921,5135299] 0) (w 1203168 (b (w 1006632 (b (t [0,28353265,0,11049049,33072121,11049049,181707769] 0) (c [594360,2334264,11049048,15111288,27051000,28347384,28353264,29178300] 29178301 0))) (w 1006632 (b (t [0,0,2925499,11049049,33072121,2925499,6857629] 0) (c [594360,2334264,2925498,6857628,11049048,15111288,27051000,28091130] 28091131 0)))))))))) (d (w 523782 (b (w 370176 (b (t [20937721,0,13786081,1203169,13258849,35281921,5135299] 0) (t [0,13786081,1203169,13258849,2804161,35281921,2804161,2804161] 0))) (w 370176 (b (t [20937721,13786081,1203169,13258849,17321089,35281921,5135299] 0) (t [13786081,1203169,13258849,2209801,2209801,31388101,2804161,2804161] 0)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked115 :
    check factors [(chunkX114,chunkY114,38273023)] chunkCert115 chunkX115 chunkY115 730111 = true := by
  decide +kernel
private theorem chunkKill115 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX115 chunkY115 730111 → False := by
  apply sound C factors [(chunkX114,chunkY114,38273023)] ?_ chunkCert115 chunkX115 chunkY115 730111 chunkChecked115
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill114 C

private def chunkX116 : List ℕ := [131071,16381,8191,5119,127,73,37,31,23,19,3]
private def chunkY116 : List ℕ := [362203,253951,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert116 : Certificate := (b (w 94464 (b (d (b u (d (w 523782 (b u (w 817656 (b u (w 755688 (b u (w 1006632 hole)))))))))) (d (d (w 523782 (b (t [0,817657,1573345,13629025,29630977,5505475] 0) (c [817656,1573344,2579976,5505474,13629024,17691264] 17691265 0))))))) (w 41124 (b (w 53340 (b (w 50514 (b u (w 473772 (b u (d (w 2097126 hole)))))) (w 50514 (b (d (b u (d (t [0,0,1895071,31249087] 0)))) (t [28623913,3619471,15675151,31677103,0,7551601] 0))))) (w 53340 (b (w 50514 (b (w 473772 (b u (w 101028 (b u (d (w 321726 (b (w 1573344 (b (d (d (w 102 (b (w 16771104 (b (t [0,0,5881] 0) (t [0,5881,0,0,1509672961] 0))) (t [16776985,0,0,0,16771105] 0))))) (c [7864260,12582912,29354016,62914080] 188742194 0))) (w 1573344 (b (c [3340896,12582912,29354016,29359896] 188742194 0) (c [3340896,7864260,12582912,29354016,62914080] 188742194 0)))))))))) (w 155310 hole))) (w 50514 (b (d (b (t [8047207,3044671,32398687,1471327,6385567] 0) (t [0,3044671,32398687,1471327,6385567] 0))) (w 155310 (b (t [22633441,3464161,32818177,1890817,4470793,37542913] 0) (t [3464161,15519841,1890817,2260993,33649093,5065153,2260993] 0))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked116 :
    check factors [(chunkX111,chunkY111,5200903),(chunkX113,chunkY113,4194271),(chunkX115,chunkY115,730111)] chunkCert116 chunkX116 chunkY116 429823 = true := by
  decide +kernel
private theorem chunkKill116 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX116 chunkY116 429823 → False := by
  apply sound C factors [(chunkX111,chunkY111,5200903),(chunkX113,chunkY113,4194271),(chunkX115,chunkY115,730111)] ?_ chunkCert116 chunkX116 chunkY116 429823 chunkChecked116
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill111 C
  · exact chunkKill113 C
  · exact chunkKill115 C

private def chunkX117 : List ℕ := [16381,8191,5119,127,73,37,31,23,19,3]
private def chunkY117 : List ℕ := [131071,94207,74167,63487,45631,26863,18541,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert117 : Certificate := (b (w 104448 (b (w 216996 (b u (w 36954 (b u (w 16386 (b u (d (d (w 523782 (b (w 370176 (b (t [20937721,0,5135329,0,30557185] 0) (t [0,5135329,148903945,30557185,63581281] 0))) (w 370176 (b (t [20937721,5135329,0,30557185] 0) (t [5135329,148903945,30557185,2209801,2209801,4544065] 0))))))))))))) (w 108252 (b (w 162084 (b (d (b u (d (w 523782 (b (t [0,14156257,0,0,30927361] 0) (t [14156257,0,0,30927361] 0)))))) (t [0,0,33024001,2096641] 0))) (w 108744 (b (w 53340 (b (d (b (c [15201378,28150140,31203330,32499714] 63962952 0) (t [15728611,28150141,0,15201379,31203331,15201379] 0))) (t [28674427,0,15725665,31727617,15725665] 0))) (w 53340 (b (w 205824 (b (w 318462 (b (d (w 523782 (b (t [0,0,20742625,149274121,30927361,63951457] 0) (t [0,20742625,149274121,30927361,2579977,2579977] 0)))) (t [22314979,15728611,0,32499715,1572355,4152331] 0))) (w 318462 (b (d (w 523782 (b (t [0,0,149274121,13629025,370177,3174337,370177] 0) (t [0,149274121,13629025,2579977,370177,3174337,370177] 0)))) (t [15728611,0,15201379,1572355,1942531,4746691,1942531] 0))))) (c [205824,2096640,2466816,4676616,5270976,7010880] 7010881 0))))))))) (w 104448 (b (w 175872 (b (w 78078 (b (w 16386 (b (d (b (d (w 523782 (b (w 817656 (b (t [0,0,0,125568271,30109705,63133801] 0) (t [0,0,125568271,0,30109705,63133801] 0))) (w 817656 (b (c [1762320,30109704,63133800,125568270] 216630729 0) (t [0,125568271,0,30109705,1762321,1762321] 0)))))) (d (t [14680039,126909709,1341439,31451143,523783,3103759] 0)))) (t [0,2914297,33024001,2096641,4676617] 0))) (w 16386 (b (d (b (t [0,2390011,7077859,32499715,1572355,4152331] 0) (t [15728611,2390011,7077859,32499715,1572355,4152331] 0))) (t [2914297,7602145,33024001,2096641,4676617] 0))))) (w 41124 (b (w 36954 (b (w 16386 (b (d (t [1,0,0,32499715,65523811,37224451] 0)) (t [0,0,33024001] 0))) (t [0,7618531] 0))) (w 36954 (b (t [0,0,2113027,2483203,0,2483203] 0) (t [7618531,0,2113027,2483203,0,2483203] 0))))))) (w 108252 (b (t [0,0,2258725] 0) (w 67620 (b (t [3008761,15820129,2191105,4771081,15820129] 0) (w 41124 (b (c [103854,15779004] 28727766 0) (w 53340 (b (w 50514 (b (t [574801,473773,32973487,2046127,6960367] 0) (t [473773,15675151,2046127,2416303,33804403,155311,155311] 0))) (c [50514,205824,2096640,2466816,4676616,5270976] 5270977 0))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked117 :
    check factors [] chunkCert117 chunkX117 chunkY117 149503 = true := by
  decide +kernel
private theorem chunkKill117 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX117 chunkY117 149503 → False := by
  apply sound C factors [] ?_ chunkCert117 chunkX117 chunkY117 149503 chunkChecked117
  intro X Y N hh
  simp at hh

private def chunkX118 : List ℕ := [16381,8191,5119,127,73,37,31,23,19,3]
private def chunkY118 : List ℕ := [94207,74167,63487,45631,26863,18541,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert118 : Certificate := (b (w 18432 (b u (w 104448 (b (w 175872 (b u (w 41124 (b u (w 36954 (b u (w 16386 (b u (d (d (w 523782 (b (w 370176 (b u (w 1203168 (b u (w 3932160 hole))))) (w 370176 (b (w 1203168 (b u (w 3932160 (b (d (b u (w 7675962 hole))) (d (w 7675962 (b (w 8576904 (b (w 1042560 (b (w 4724736 (b (t [0,0,0,0,28835329,1303631875] 0) (t [0,0,0,28835329,1303631875] 0))) (t [0,0,33560065,119515777,1308356611,4724737] 0))) (w 1042560 (b (t [0,0,0,33560065,1308356611,4724737] 0) (t [0,0,33560065,119515777,1308356611,4724737] 0))))) (w 8576904 (b (w 1042560 (b (t [0,0,403152751,33560065,1308356611,4724737] 0) (t [0,403152751,33560065,119515777,1308356611,4724737] 0))) (t [404195311,0,34602625,1042561,1309399171,5767297] 0)))))))))) (w 1203168 (b (w 1006632 hole) (w 1006632 hole))))))))))))))))) (w 108252 (b (w 162084 (b u (t [0,3669985,33024001,2096641] 0))) (w 67620 hole))))))) (w 18432 hole))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked118 :
    check factors [(chunkX105,chunkY105,8126431),(chunkX106,chunkY106,23928823),(chunkX109,chunkY109,5200903),(chunkX110,chunkY110,5200903),(chunkX116,chunkY116,429823),(chunkX117,chunkY117,149503)] chunkCert118 chunkX118 chunkY118 131071 = true := by
  decide +kernel
private theorem chunkKill118 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX118 chunkY118 131071 → False := by
  apply sound C factors [(chunkX105,chunkY105,8126431),(chunkX106,chunkY106,23928823),(chunkX109,chunkY109,5200903),(chunkX110,chunkY110,5200903),(chunkX116,chunkY116,429823),(chunkX117,chunkY117,149503)] ?_ chunkCert118 chunkX118 chunkY118 131071 chunkChecked118
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill105 C
  · exact chunkKill106 C
  · exact chunkKill109 C
  · exact chunkKill110 C
  · exact chunkKill116 C
  · exact chunkKill117 C

private def chunkX119 : List ℕ := [524287,63487,18541,8191,5119,127,73,37,31,23,19,3]
private def chunkY119 : List ℕ := [470947,262111,131071,94207,45631,16381,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert119 : Certificate := (b (w 126 (b u (w 1048320 (b (w 276354 (b u (w 247680 (b u (d (w 2293314 (b u (w 1957824 (b u (w 7284192 (b (t [0,0,0,135110689] 0) (t [0,0,0,135110689] 0)))))))))))) (w 276354 (b (w 247680 (b u (w 2125566 (b u (w 2788674 (b (d (b u (w 1706850 (b u (t [] 0))))) (t [0,0,9242017] 0))))))) (w 247680 (b (d (w 4251138 (b (w 7284192 (b (t [] 0) (t [] 0))) (t [0,0,7284193,0,142394881] 0)))) (d (w 2293314 (b (w 1957824 (b (t [0,5577343,0,7284193] 0) (t [5577343,0,7284193,0,142394881] 0))) (t [0,9242017,0,1957825] 0)))))))))))) (w 126 (b (d (w 276102 (b (w 247680 (b u (w 2125566 (b u (w 2788674 (b (d (b u (t [] 0))) (t [] 0))))))) (w 247680 (b (d (w 4251138 (b (t [] 0) (t [0,0,0,142394881] 0)))) (c [4914240,6872064] 117941714 0)))))) (d (w 276102 (b (w 247680 (b (t [0,2125567,14156257] 0) (t [2125567,14156257,0,0,4914241,4914241] 0))) (t [14403937,0,7119745,0,247681,5161921] 0)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked119 :
    check factors [] chunkCert119 chunkX119 chunkY119 1048447 = true := by
  decide +kernel
private theorem chunkKill119 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX119 chunkY119 1048447 → False := by
  apply sound C factors [] ?_ chunkCert119 chunkX119 chunkY119 1048447 chunkChecked119
  intro X Y N hh
  simp at hh

private def chunkX120 : List ℕ := [1048447,524287,253951,94207,18541,8191,5119,127,73,37,31,23,19,3]
private def chunkY120 : List ℕ := [507901,262111,131071,63487,45631,16381,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert120 : Certificate := (b (w 1048320 (b (w 276354 (b u (w 247680 (b u (d (w 2884578 (b (w 1366560 (b (w 6759870 (b (t [] 0) (t [0,48758587] 0))) (t [6759871,0,0,0,142394881] 0))) (t [0,0,24379297,0,1366561] 0)))))))) (w 276354 (b (w 247680 (b (w 2125566 (b u (w 3379938 (b u (d (d (w 6 (b u (t [] 0))))))))) (w 2125566 (b (w 3379938 (b (d (b (d (d (d (t [0,477528223,2017454623] 0)))) (t [48758587,591298243] 0))) (t [0,0,0,24379297] 0))) (t [0,0,0,3379939] 0))))) (w 247680 (b (d (w 2884578 (b (w 1366560 (b (t [0,6759871] 0) (t [6759871,0,0,0,0,142394881] 0))) (t [0,0,0,24379297,0,1366561] 0)))) (t [0,0,5505505,0,6872065] 0))))))) (w 1048320 (b (w 276354 (b (w 247680 (b (w 2125566 (b (w 3379938 (b (d (b (w 524322 (b (t [0,0,590773921] 0) (t [0,590773921] 0))) (t [48758587,591298243,0,0,524323] 0))) (t [0,0,0,8650753,24379297] 0))) (t [0,0,0,12030691,3379939] 0))) (t [2125567,0,14156257,5505505] 0))) (w 247680 (b (t [0,0,14156257,5505505,0,6872065] 0) (t [0,14156257,5505505,0,6872065] 0))))) (w 276354 (b (w 247680 (b (t [0,2125567,0,14156257,5505505] 0) (t [2125567,0,14156257,5505505] 0))) (t [0,14403937,5753185,0,7119745,247681] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked120 :
    check factors [] chunkCert120 chunkX120 chunkY120 1048573 = true := by
  decide +kernel
private theorem chunkKill120 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX120 chunkY120 1048573 → False := by
  apply sound C factors [] ?_ chunkCert120 chunkX120 chunkY120 1048573 chunkChecked120
  intro X Y N hh
  simp at hh

private def chunkX121 : List ℕ := [253951,94207,18541,8191,5119,127,73,37,31,23,19,3]
private def chunkY121 : List ℕ := [131071,63487,45631,16381,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert121 : Certificate := (b (w 245790 (b u (w 16320 (b u (w 66 (b u (d (d (w 276102 (b (w 247680 (b (w 2125566 (b u (w 3379938 (b u (d (d (w 6 (b u (t [] 0))))))))) (w 2125566 (b (w 3379938 (b (d (b (d (d (t [0,542539663] 0))) (t [48758587,591298243] 0))) (t [0,0,24379297] 0))) (t [0,0,3379939] 0))))) (w 247680 (b (d (w 2884578 (b (w 1366560 (b (t [0,6759871] 0) (t [6759871,0,0,0,142394881] 0))) (t [0,0,24379297,0,1366561] 0)))) (t [0,5505505,0,6872065] 0))))))))))))) (w 245790 (b (w 16386 (b (w 524160 (b u (w 126 (b u (d (w 276102 (b (w 247680 (b u (w 2125566 (b (d (w 7284198 (b (t [0,590773921] 0) (t [590773921] 0)))) (t [0,12030691] 0))))) (w 247680 (b (t [0,14156257,0,0,6872065] 0) (t [14156257,0,0,6872065] 0)))))))))) (w 524160 (b (d (b (w 276354 (b (w 247680 (b (w 2125566 (b (t [] 0) (t [] 0))) (t [2125567] 0))) (t [0,0,0,7119745,247681] 0))) (t [0,0,0,276355,524035] 0))) (t [0,0,1324801,0,1572481] 0))))) (w 16386 (b (w 524160 (b (w 126 hole) (w 126 (b (d (w 276102 (b (w 247680 (b (t [0,2125567,0,5505505] 0) (t [2125567,0,5505505] 0))) (t [0,5753185,0,7119745,0,247681] 0)))) (t [15728611,7077859,0,1324675,0,1572355] 0))))) (t [7602145,0,1848961,524161,2096641] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked121 :
    check factors [(chunkX120,chunkY120,1048573)] chunkCert121 chunkX121 chunkY121 262111 = true := by
  decide +kernel
private theorem chunkKill121 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX121 chunkY121 262111 → False := by
  apply sound C factors [(chunkX120,chunkY120,1048573)] ?_ chunkCert121 chunkX121 chunkY121 262111 chunkChecked121
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill120 C

private def chunkX122 : List ℕ := [94207,18541,8191,5119,127,73,37,31,23,19,3]
private def chunkY122 : List ℕ := [63487,45631,16381,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert122 : Certificate := (b (w 122880 (b u (w 8160 (b u (d (w 66 (b u (w 524160 (b u (d (w 276354 (b (w 247680 (b (w 1573344 (b u (w 552222 (b u (w 3379908 (b (d (b u (t [] 0))) (t [0,0,58981951,0,0,251920447] 0))))))) (w 1573344 (b (w 552222 (b (d (d (w 1326222 (b (w 13241976 (b u (t [616435945,573996937] 0))) (w 13241976 (t [573996937,1,0,0,0,226492681] 0)))))) (t [28807675,0,0,0,15565699,15565699] 0))) (w 552222 (b (w 3379908 (b (t [8126401] 0) (t [0,58981951,0,0,12185791,12185791] 0))) (c [3379908,15565698,62361858,255300354] 289536072 0))))))) (w 247680 (b (w 1573344 (b (t [29359897,0,0,5298721] 0) (c [3932130,5298720,62914080,147693600] 255850530 0))) (w 1573344 (b (t [29359897,0,5298721,0,16117921,16117921] 0) (t [3932131,0,5298721,0,16117921,3932131] 0))))))))))))))))) (w 122880 (b (w 8160 hole) (w 8160 (b (d (b (w 66 (b (d (b u (d (w 276102 (b (w 247680 (b (w 2125566 (b u (d (w 7284198 (b (t [0,0,0,0,0,243269665] 0) (t [0,0,15728611,0,0,15728611] 0)))))) (w 2125566 (b (c [12030690,15565698,27759300,255300354] 289536072 0) (t [0,12030691,0,0,15565699,15565699] 0))))) (w 247680 (b (t [0,14156257,0,0,6872065,29884867] 0) (t [14156257,0,0,6872065,17691265,17691265] 0)))))))) (t [0,0,1848961,2096641,19787905] 0))) (w 66 (b (d (b (t [0,0,0,1324675,1572355,19263619] 0) (t [15728611,0,0,1324675,1572355,19263619] 0))) (t [0,0,1848961,2096641,19787905] 0))))) (t [0,2111137,786337,2358817] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked122 :
    check factors [(chunkX121,chunkY121,262111)] chunkCert122 chunkX122 chunkY122 131071 = true := by
  decide +kernel
private theorem chunkKill122 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX122 chunkY122 131071 → False := by
  apply sound C factors [(chunkX121,chunkY121,262111)] ?_ chunkCert122 chunkX122 chunkY122 131071 chunkChecked122
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill121 C

private def chunkX123 : List ℕ := [2373247,1048573,524287,262111,253951,131071,18541,8191,5119,127,73,37,31,23,19,3]
private def chunkY123 : List ℕ := [2620927,524221,507901,470947,94207,63487,45631,16381,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert123 : Certificate := (b (w 552222 (b (w 2788674 (b u (w 591264 (b u (d (d (w 6 (b (w 1048440 (b (t [1040179177,0,573996937,0,0,1895448841] 0) (t [0,573996937,0,0,0,1895448841] 0))) (t [575045377,1048441,0,0,1462757761,1896497281] 0))))))))) (w 2788674 (b (w 591264 (b (w 6943902 (b u (w 1182528 (b u (d (w 1048446 (b (w 31457280 (b u (d (d (w 6 (b u (d (d (w 33550182 (b (d (w 10818 (b (w 6144 (b u (t [] 0))) (w 6144 (b (t [] 0) (t [] 0)))))) (d (w 10818 (b (t [] 0) (t [] 0)))))))))))))) (w 31457280 (b (t [2015354857,0,0,0,2082466057] 0) (t [195034345,0,0,0,2082466057] 0)))))))))) (w 6943902 (b (d (w 2365062 (b (w 1048440 (b (t [1040179177] 0) (t [] 0))) (t [0,1048441] 0)))) (t [0,18483835,0,0,0,17435395] 0))))) (w 591264 (b (d (b (t [0,17301307] 0) (t [48758587,17301307] 0))) (t [25427737,0,0,0,24379297] 0))))))) (w 552222 (b (w 2788674 (b (w 591264 (b (w 6943902 (b u (w 1182528 (b u (d (d (w 6 (b (t [2015354857,0,542539657,2082466057,0,2096905] 0) (t [195034345,0,542539657,2082466057,0,2096905] 0))))))))) (w 6943902 (b (t [0,592480771,0,0,17435395,52038019] 0) (t [0,592480771,0,0,17435395,52038019] 0))))) (w 591264 (b (w 3932100 (b (w 4194330 (b (t [0,0,591298243] 0) (t [0,48758587,591298243] 0))) (t [4194331,595492573,0,0,55049821] 0))) (c [3932100,24379296,58981920] 365689394 0))))) (w 2788674 (b (w 591264 (b (w 6943902 (b (t [0,1182529,0,0,0,52038019] 0) (t [1182529,0,0,0,0,52038019] 0))) (t [6943903,0,0,0,24379297,58981921] 0))) (c [591264,4523364,24970560,59573184] 339082514 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked123 :
    check factors [] chunkCert123 chunkX123 chunkY123 4194271 = true := by
  decide +kernel
private theorem chunkKill123 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX123 chunkY123 4194271 → False := by
  apply sound C factors [] ?_ chunkCert123 chunkX123 chunkY123 4194271 chunkChecked123
  intro X Y N hh
  simp at hh

private def chunkX124 : List ℕ := [1048573,524287,262111,253951,131071,18541,8191,5119,127,73,37,31,23,19,3]
private def chunkY124 : List ℕ := [524221,507901,470947,94207,63487,45631,16381,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert124 : Certificate := (b (w 247680 (b (w 1573344 (b u (w 552222 (b u (w 3379938 (b (w 3932100 (b u (w 4194330 (b u (d (d (w 6 (b (w 2096904 (b u (t [2013257953,0,0,2080369153,0,3019875841] 0))) (w 2096904 (b (d (w 125829090 (b (d (w 16775226 (b (d (d (w 10278 (b (w 6144 (b u (d (w 4026498018 (b (d (b u (t [49928791867,0,0,0,877672482883,533043677251] 0))) (c [15602747460,124821979680] 374465938994 0)))))) (w 6144 (b (d (w 4026498018 (b (d (b u (d (t [33285861247,0,0,1340661732553,861029552263,0,516400746631,732288947371] 0)))) (c [15602747460,124821979680] 374465938994 0)))) (t [0,6173981665,0,0,0,0,21776729125] 0))))))) (t [7784598505,0,0,0,1610610697,0,23387345965] 0)))) (t [276821017,0,0,0,1887431713] 0)))) (t [192937441,0,0,2080369153,0,3019875841] 0))))))))))) (w 3932100 (b (d (w 8388666 (b (t [] 0) (t [] 0)))) (t [0,0,0,0,20447197,55049821] 0))))))))) (w 1573344 hole))) (w 247680 (b (w 1573344 (b (w 3932160 (b (w 1366560 (b (w 6759870 (b (d (w 1048446 (b (d (t [1006625011,0,3426312355,0,2080369171] 0)) (t [] 0)))) (d (t [0,32505727,1048447] 0)))) (w 6759870 (b (t [0,17301307,0,0,0,135635011] 0) (t [48758587,17301307,0,0,0,135635011] 0))))) (w 1366560 (b (t [0,24061177,0,0,0,23012737] 0) (t [24061177,0,0,0,23012737,142394881] 0))))) (w 3932160 (b (w 1366560 (b (w 2565540 (b (t [0,0,4194331] 0) (t [0,4194331,0,0,0,55049821] 0))) (c [2565540,6759870,55518456,57615360,142394880,250552800] 427184594 0))) (c [1366560,3932100,24379296,58981920,143761440] 365689394 0))))) (w 1573344 (b (w 3340896 (b (w 591264 (b (w 1366560 (b (t [0,6759871,5577343,24061177] 0) (t [6759871,5577343,24061177,0,0,142394881] 0))) (t [6943903,25427737,0,0,24379297,1366561] 0))) (t [26019001,0,0,591265,1957825] 0))) (w 3340896 (b (t [7535167,0,0,591265,59573185,1957825] 0) (t [0,0,591265,4523365,1957825,0,4523365] 0))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked124 :
    check factors [(chunkX123,chunkY123,4194271)] chunkCert124 chunkX124 chunkY124 2373247 = true := by
  decide +kernel
private theorem chunkKill124 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX124 chunkY124 2373247 → False := by
  apply sound C factors [(chunkX123,chunkY123,4194271)] ?_ chunkCert124 chunkX124 chunkY124 2373247 chunkChecked124
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill123 C

private def chunkX125 : List ℕ := [262111,253951,131071,18541,8191,5119,127,73,37,31,23,19,3]
private def chunkY125 : List ℕ := [94207,63487,45631,16381,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert125 : Certificate := (b (w 36954 (b u (w 16320 (b u (w 66 (b u (d (t [0,0,7077859,3145699,1324675] 0)))))))) (w 36954 (b (w 16320 (b u (w 66 (b u (d (d (w 276102 (b (w 247680 (b (w 1573344 (b (t [29359897,0,552223] 0) (t [0,552223,0,0,7864261,7864261] 0))) (c [1573344,2125566,4914240,9437604,64487424] 117941714 0))) (t [0,0,1821025,7119745,247681,5161921] 0))))))))) (w 16320 (b (w 66 (b u (d (d (w 276102 (b (w 247680 (b (w 1573344 (b (t [29359897,0,552223,44034061,3932161,44034061] 0) (t [0,552223,44034061,3932161,7864261,7864261] 0))) (w 1573344 (b (c [552222,3340896,3932160,28311456,29359896,44034060] 44034061 0) (t [552223,44034061,3932161,7864261,3340897,3340897] 0))))) (w 247680 (b (t [0,45607405,5505505,1573345,6872065,9437605] 0) (t [45607405,5505505,1573345,6872065,4914241,4914241] 0))))))))) (w 66 (b (d (b (d (w 276102 hole)) (d (w 276102 (b (w 247680 (b (w 1573344 (b (w 552222 (b (t [0,28807675,0,12030691,0,3379939] 0) (t [28807675,0,0,12030691,0,3379939] 0))) (c [552222,3932160,7864260,12582912,28311456,62914080] 188742194 0))) (w 1573344 (b (c [552222,3340896,3932160,12582912,28311456,29359896] 188742194 0) (c [552222,3340896,3932160,7864260,12582912,28311456,62914080] 62914081 0))))) (w 247680 (b (t [0,14156257,0,5505505,1573345,6872065,9437605] 0) (t [14156257,0,5505505,1573345,6872065,4914241,4914241] 0)))))))) (t [0,7602145,3669985,1848961,2096641,7010881] 0))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked125 :
    check factors [(chunkX124,chunkY124,2373247)] chunkCert125 chunkX125 chunkY125 470947 = true := by
  decide +kernel
private theorem chunkKill125 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX125 chunkY125 470947 → False := by
  apply sound C factors [(chunkX124,chunkY124,2373247)] ?_ chunkCert125 chunkX125 chunkY125 470947 chunkChecked125
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill124 C

private def chunkX126 : List ℕ := [524287,507901,470947,253951,131071,18541,8191,5119,127,73,37,31,23,19,3]
private def chunkY126 : List ℕ := [262111,94207,63487,45631,16381,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert126 : Certificate := (w 524160 (b (w 126 (b u (w 1048320 (b (w 276354 (b u (w 1821024 (b u (d (w 1104450 (b (w 7284192 (b (d (w 33553986 (b (t [469758457] 0) (t [] 0)))) (t [0,0,0,0,0,50331169] 0))) (t [0,7284193,0,0,57615361,142394881] 0)))))))) (w 276354 (b (w 1821024 (b (w 552222 (b u (d (w 7284198 (b u (w 16776984 (b u (t [] 0)))))))) (w 552222 (b (d (w 7284198 (b u (d (t [573996739,0,0,0,0,33553987] 0))))) (t [0,0,12030691,0,0,62361859] 0))))) (w 1821024 (b (t [29359897,0,12582913,0,0,5298721] 0) (t [0,12582913,0,0,62914081,5298721] 0))))))))) (w 126 (b (d (w 276102 (b (w 1821024 (b (w 552222 (b u (d (d (w 14568198 (b u (t [] 0))))))) (w 552222 (b (d (d (d (t [569579167,2109505567,0,0,29136415,2109233185] 0)))) (t [0,0,0,0,62361859] 0))))) (w 1821024 (b (t [29359897,0,0,0,5298721] 0) (t [0,0,0,62914081,5298721] 0)))))) (t [15728611,0,0,3145699,1324675] 0)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked126 :
    check factors [] chunkCert126 chunkX126 chunkY126 524287 = true := by
  decide +kernel
private theorem chunkKill126 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX126 chunkY126 524287 → False := by
  apply sound C factors [] ?_ chunkCert126 chunkX126 chunkY126 524287 chunkChecked126
  intro X Y N hh
  simp at hh

private def chunkX127 : List ℕ := [253951,131071,18541,8191,5119,127,73,37,31,23,19,3]
private def chunkY127 : List ℕ := [262111,94207,63487,45631,16381,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert127 : Certificate := (b (w 36954 (b (w 16386 (b hole (t [0,0,3669985,1848961,524161] 0))) (w 16386 (b (w 524160 (b (w 126 (b (w 1048320 (b (w 276354 (b (w 1821024 (b (w 552222 (b (t [0,28807675,0,0,0,3379939] 0) (t [28807675,0,0,0,0,3379939] 0))) (t [552223,0,0,0,3932161,62914081] 0))) (t [0,0,0,5753185,1821025,7119745] 0))) (t [0,0,0,6029539,2097379,276355] 0))) (w 1048320 (b (t [0,14680291,0,6029539,2097379,276355] 0) (t [0,14680291,0,6029539,2097379,276355] 0))))) (t [127,0,7077985,3145825,1324801] 0))) (t [0,7602145,3669985,1848961,524161] 0))))) (w 36954 (b (w 16386 (b (w 524160 (b (w 126 (b (w 1048320 (b (w 276354 (b (w 247680 (b (w 1573344 (b (w 552222 (b (t [0,28807675] 0) (t [28807675] 0))) (w 552222 (b (c [7312038,62361858] 213592184 0) (t [0,0,0,0,0,7312039,7312039] 0))))) (w 1573344 (b (w 552222 (b (c [2788674,28807674] 213592184 0) (t [28807675,0,0,0,0,2788675,2788675] 0))) (c [552222,3340896,7864260,62914080] 188742194 0))))) (w 247680 (b (t [0,0,0,0,1573345,6872065,9437605] 0) (t [0,0,0,1573345,6872065,4914241,4914241] 0))))) (w 276354 (b (w 247680 (b (w 1573344 (b (t [29359897,0,552223] 0) (t [0,552223,0,0,0,7864261,7864261] 0))) (c [1573344,2125566,4914240,9437604,64487424] 117941714 0))) (t [0,0,0,1821025,7119745,247681,5161921] 0))))) (w 1048320 (b (w 276354 (b (w 247680 (b (t [0,2125567,0,14156257,0,1573345,9437605] 0) (t [2125567,0,14156257,0,1573345,4914241,4914241] 0))) (t [0,14403937,0,1821025,7119745,247681,5161921] 0))) (t [0,14680291,0,2097379,276355,524035,5438275] 0))))) (w 126 (b (t [0,0,3145699,1324675,0,1572355,6486595] 0) (t [15728611,0,3145699,1324675,0,1572355,6486595] 0))))) (t [0,3669985,1848961,524161,2096641,7010881] 0))) (w 16386 (b (w 524160 (b (w 126 (b (t [0,1048321,7077859,3145699,1324675,1572355,6486595] 0) (t [1048321,15728611,7077859,3145699,1324675,1572355,6486595] 0))) (t [127,7077985,3145825,1324801,0,1572481,6486721] 0))) (t [7602145,3669985,1848961,524161,2096641,7010881] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked127 :
    check factors [(chunkX126,chunkY126,524287)] chunkCert127 chunkX127 chunkY127 470947 = true := by
  decide +kernel
private theorem chunkKill127 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX127 chunkY127 470947 → False := by
  apply sound C factors [(chunkX126,chunkY126,524287)] ?_ chunkCert127 chunkX127 chunkY127 470947 chunkChecked127
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill126 C

private def chunkX128 : List ℕ := [131071,18541,8191,5119,127,73,37,31,23,19,3]
private def chunkY128 : List ℕ := [94207,63487,45631,16381,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert128 : Certificate := (b (w 8160 (b (w 208836 hole) (w 208836 hole))) (w 8160 (b (w 208836 (b (w 53274 (b (w 66 (b (d (b (d (w 276102 (b (w 1821024 (b (w 552222 (b u (c [24452220,28807674,255300354] 289536072 0))) (w 552222 (b (w 3379908 (b (d (b (t [0,591298303] 0) (t [0,591298303] 0))) (t [0,0,0,21072313,58981951,21072313] 0))) (c [3379908,24452220,62361858,255300354] 289536072 0))))) (w 1821024 (b (t [29359897,0,0,25004443,5298721,25004443] 0) (t [0,0,25004443,3932131,5298721,3932131] 0)))))) (t [15728611,0,28150141,3145699,1324675,7077829] 0))) (t [0,28674427,3669985,1848961,7602115] 0))) (t [28674493,0,3670051,1849027,7602181] 0))) (w 53274 (b (w 66 (b (w 205824 (b (w 318462 (b (d (w 276102 (b (w 247680 (b (w 1573344 (b (w 552222 (b (t [0,28807675,0,0,18617059] 0) (t [28807675,0,0,0,18617059] 0))) (t [0,552223,0,19169281,0,62914081] 0))) (t [2125567,0,20742625,0,1573345] 0))) (t [0,20990305,0,1821025,7119745,247681] 0)))) (t [22314979,15728611,0,3145699,1324675,1572355] 0))) (w 318462 (b (t [0,47179759,3145699,1324675,1572355,7077829,6486595] 0) (t [15728611,47179759,3145699,1324675,1572355,7077829,6486595] 0))))) (c [205824,1848960,2096640,3669984,7010880,7602114] 7602115 0))) (w 66 (b (w 205824 (b (t [22633441,318463,0,3464161,1643137,1890817] 0) (t [318463,0,3464161,1643137,1890817,7396291,6805057] 0))) (t [0,3669985,1848961,2096641,205825,205825] 0))))))) (w 208836 (b (t [28727767,3723325,1902301,577501,7655455] 0) (c [259164,577500,1902300,2149980,3723324,7064220] 7064221 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked128 :
    check factors [(chunkX125,chunkY125,470947),(chunkX127,chunkY127,470947)] chunkCert128 chunkX128 chunkY128 253951 = true := by
  decide +kernel
private theorem chunkKill128 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX128 chunkY128 253951 → False := by
  apply sound C factors [(chunkX125,chunkY125,470947),(chunkX127,chunkY127,470947)] ?_ chunkCert128 chunkX128 chunkY128 253951 chunkChecked128
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill125 C
  · exact chunkKill127 C

private def chunkX129 : List ℕ := [8191,5119,127,73,37,31,23,19,3]
private def chunkY129 : List ℕ := [16381,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert129 : Certificate := (b (d (w 8550 (b u (w 17856 (b (w 30720 (b u (w 36864 (b u (w 131040 (b u (w 208836 (b (w 53340 (b u (w 524160 (b (d (b u (w 276354 (b u (t [0,0,0,7119745] 0))))) (t [0,0,1324801] 0))))) (w 53340 (b (w 524160 hole) (w 524160 (b (d (b (t [0,0,276355,524035,5438275] 0) (t [0,0,276355,524035,5438275] 0))) (t [0,1324801,0,1572481,6486721] 0))))))))))))) (w 30720 (b (w 36864 hole) (w 36864 (b (w 122880 hole) (w 122880 (b (w 8160 (b (w 208836 (b (w 36954 (b (w 16320 (b (t [0,0,0,1849027] 0) (t [0,0,0,1849027] 0))) (t [0,16321,7618531,1865347] 0))) (w 36954 (b (w 16320 (b (t [0,0,1849027,2096707,7010947] 0) (t [0,0,1849027,2096707,7010947] 0))) (t [16321,7618531,1865347,2113027,7027267] 0))))) (w 208836 (b (t [0,36955,1902301,577501] 0) (t [36955,1902301,577501,2149981,7064221] 0))))) (w 8160 (b (w 208836 (b (t [28727767,53275,1902301] 0) (t [53275,1902301,2149981,259165,259165] 0))) (t [2111137,786337,208837,468001,208837] 0)))))))))))))) (w 8322 (b (d (w 9762 (b (d (w 4098 (b (w 131040 (b (d (b (t [0,3670051,0,0,2096707,4676683] 0) (t [0,3670051,0,0,2096707,4676683] 0))) (t [3932161,0,0,786337,2358817,4938793] 0))) (t [0,0,131041,2489857,5069833] 0)))) (d (w 4098 (b (t [4063201,0,131041,2489857,5069833,122881] 0) (t [0,131041,2489857,5069833,122881] 0))))))) (w 18768 (b (w 28536 (b (t [0,0,187945,2546761] 0) (t [0,187945,2546761,0,75337] 0))) (w 17856 (b (w 10680 (b (w 20040 (b (t [0,0,0,167905,2526721] 0) (t [0,0,167905,376741,376741] 0))) (w 20040 (b (t [0,0,167905,2526721,5106697,55297] 0) (t [0,167905,376741,2896897,55297,335617] 0))))) (w 10680 (b (w 20040 (b (t [0,0,167905,2526721,159745] 0) (t [0,167905,376741,159745,376741] 0))) (w 20040 (b (t [0,167905,2526721,480595,55297,159745] 0) (t [167905,376741,267997,55297,159745,267997] 0))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked129 :
    check factors [(chunkX119,chunkY119,1048447),(chunkX122,chunkY122,131071),(chunkX128,chunkY128,253951)] chunkCert129 chunkX129 chunkY129 18541 = true := by
  decide +kernel
private theorem chunkKill129 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX129 chunkY129 18541 → False := by
  apply sound C factors [(chunkX119,chunkY119,1048447),(chunkX122,chunkY122,131071),(chunkX128,chunkY128,253951)] ?_ chunkCert129 chunkX129 chunkY129 18541 chunkChecked129
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill119 C
  · exact chunkKill122 C
  · exact chunkKill128 C

private def chunkX130 : List ℕ := [5119,127,73,37,31,23,19,3]
private def chunkY130 : List ℕ := [3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert130 : Certificate := (b (w 318 (b u (w 1152 (b u (d (w 8178 (b (d (w 9258 (b (d (w 5106 (b (t [4063201,0,0,2489857] 0) (t [0,0,2489857] 0)))) (t [0,0,2557945] 0)))) (d (w 9258 (b (w 31224 (b (t [0,0,2526721,55297] 0) (t [0,376741,55297,335617] 0))) (t [1086475,407965,86521,31225] 0))))))))))) (w 318 (b (w 1152 (b u (w 7038 (b (w 2160 (b u (w 8322 (b u (w 18768 (b u (w 17856 (b u (w 10680 (b u (w 20040 (b (w 36864 (b u (w 18432 (b u (w 104448 (b u (d (w 16386 (b u (w 50514 (b u (d (d (w 321726 (b (t [0,21307651,13629025,21307651,35652097,13629025] 0) (t [21307651,13629025,2579977,2579977,35652097,13629025] 0)))))))))))))))) (w 36864 hole))))))))))))) (w 2160 hole))))) (w 1152 (b (d (d (w 8262 (b (t [0,0,2575297] 0) (t [0,425317,316573,17857,48577] 0))))) (w 9198 (b (t [0,452407,27091,27091] 0) (w 8322 (b (t [0,0,0,36625] 0) (t [444085,47305,47305,18769,18769] 0))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked130 :
    check factors [(chunkX118,chunkY118,131071),(chunkX129,chunkY129,18541)] chunkCert130 chunkX130 chunkY130 7873 = true := by
  decide +kernel
private theorem chunkKill130 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX130 chunkY130 7873 → False := by
  apply sound C factors [(chunkX118,chunkY118,131071),(chunkX129,chunkY129,18541)] ?_ chunkCert130 chunkX130 chunkY130 7873 chunkChecked130
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill118 C
  · exact chunkKill129 C

private def chunkX131 : List ℕ := [4194271,2991103,2096893,1048447,524287,131071,11677,8191,5839,127,73,37,31,23,19,3]
private def chunkY131 : List ℕ := [23928823,16777183,1048573,730111,723973,362203,262111,253951,94207,63487,45631,16381,7873,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert131 : Certificate := (b (w 1048374 (b u (d (w 28549650 (b u (d (d (d (d (w 30 (b (w 616955904 (b (t [0,10096738297,0,135290388481,3978295297] 0) (t [10096738297,0,135290388481,3978295297] 0))) (t [0,0,4595251201,47440311379,47440311379] 0)))))))))))) (w 1048374 (b (d (w 28549650 (b u (d (w 68730882 (b u (w 259982616 (b (d (w 33674418 (b (w 456794400 (b u (w 616955904 (b u (d (w 1830811650 (b u (t [] 0)))))))) (w 456794400 (b (w 616955904 (b u (d (w 1830811650 (b (w 6118443000 (t [0,1] 0)) (t [6118443001] 0)))))) (w 616955904 (b (t [0,0,0,3978295297] 0) (t [0,0,3978295297] 0)))))))) (d (w 33674418 (b (w 456794400 (b (w 616955904 (b (t [0,10096738297,0,3978295297,0,0,9721213057] 0) (t [10096738297,0,3978295297,0,0,9721213057] 0))) (w 616955904 (b (c [817913856,3978295296,9721213056,46823355474] 130996502466 0) (t [0,3978295297,46823355475,0,817913857,817913857] 0))))) (w 456794400 (b (t [10713694201,0,4595251201,0,0,10338168961] 0) (t [0,4595251201,47440311379,0,1434869761,1434869761] 0)))))))))))))) (d (w 28549650 (b (t [0,4065058849,0,424371481,0,164388865] 0) (t [4065058849,0,424371481,0,1434869761,164388865] 0)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked131 :
    check factors [] chunkCert131 chunkX131 chunkY131 32505793 = true := by
  decide +kernel
private theorem chunkKill131 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX131 chunkY131 32505793 → False := by
  apply sound C factors [] ?_ chunkCert131 chunkX131 chunkY131 32505793 chunkChecked131
  intro X Y N hh
  simp at hh

private def chunkX132 : List ℕ := [1048447,524287,131071,11677,8191,5839,127,73,37,31,23,19,3]
private def chunkY132 : List ℕ := [730111,723973,362203,262111,253951,94207,63487,45631,16381,7873,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert132 : Certificate := (b (w 1048320 (b u (w 894210 (b u (w 1203168 (b u (w 1600992 (b u (w 2331138 (b (d (b u (d (d (w 30646782 (b u (d (d (w 163104342 (b (t [0,0,1601741233,8043141553] 0) (d (w 439055202 (b (t [10713694201,533578111,616949761,2730360865,533578111,10431534529] 0) (c [533578110,616949760,652417344,2730360864,2730885120,7058350080] 7058350081 0)))))))))))))) (w 3932130 (b (d (w 8134842 (b (d (w 31154178 (b (t [0,0,0,2051819521] 0) (t [0,0,2051819521,0,1434869761] 0)))) (d (w 499908 (b (t [0,0,2082473791,30654271] 0) (t [0,2082473791,0,30654271,0,195043135] 0))))))) (d (w 8134842 (b (t [0,0,0,34856449,63406081] 0) (w 1040130 (b (w 10770 (b (t [233119621] 0) (t [0,0,31700911,62355181,31700911,153605869] 0))) (w 10770 (b (t [233119621,0,0,33805549] 0) (t [0,31700911,33805549,62355181,512433469,31700911,153605869] 0)))))))))))))))))))) (w 1048320 (b (w 894210 (b (w 1203168 (b (d (d (w 102 (b u (w 7151640 (b u (w 8576970 hole))))))) (w 3932130 (b (d (b (w 524382 (b (w 7151640 (b u (d (t [0,0,0,0,47800339] 0)))) (w 7151640 (b (t [0,0,0,0,71729161] 0) (t [0,0,0,0,71729161] 0))))) (w 524382 (b (w 7151640 (b (t [0,0,0,0,71729161] 0) (t [0,0,0,0,71729161] 0))) (t [0,7151641,0,0,78880801] 0))))) (d (w 524382 (b (t [0,7151641,503252281,50331169,78880801,243269665] 0) (t [7151641,503252281,15728611,50331169,78880801,15728611] 0)))))))) (w 1203168 (b (w 1600992 (b (d (w 5186658 (b (t [0,0,16776985,0,78880801] 0) (t [0,16776985,0,0,78880801] 0)))) (d (w 5186658 (b (c [15474720,16525620,16776984,78880800,170131488,243269664,503252280] 503252281 0) (c [15474720,15728610,16525620,16776984,78880800,170131488,243269664] 243269665 0)))))) (w 1600992 (b (t [0,0,10981921,61313089,89862721] 0) (w 2331138 (b (t [8126401,0,8650783,87531583] 0) (c [3932130,8650782,24125502,24379392,25165632,25176402,58981950] 58981951 0))))))))) (w 894210 (b (w 1203168 (b (t [29359897,19734553,60809443,12582913,91463713,28311523] 0) (t [19734553,60809443,12582913,3932131,91463713,3932131] 0))) (w 1203168 (b (c [1600992,12582912,28057632,28311522,29108532,29359896,60809442] 60809443 0) (c [1600992,3932130,7864260,12582912,28057632,28311522,29097762] 29097763 0))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked132 :
    check factors [(chunkX131,chunkY131,32505793)] chunkCert132 chunkX132 chunkY132 1048573 = true := by
  decide +kernel
private theorem chunkKill132 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX132 chunkY132 1048573 → False := by
  apply sound C factors [(chunkX131,chunkY131,32505793)] ?_ chunkCert132 chunkX132 chunkY132 1048573 chunkChecked132
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill131 C

private def chunkX133 : List ℕ := [131071,11677,8191,5839,127,73,37,31,23,19,3]
private def chunkY133 : List ℕ := [362203,262111,253951,94207,63487,45631,16381,7873,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert133 : Certificate := (b (w 199686 (b (w 324474 (b u (w 126 (b u (d (w 893958 (b (w 1203168 (b (d (d (w 102 (b (w 7151640 (b u (w 9625344 (b u (t [] 0))))) (w 7151640 (b (w 9625344 (b (t [1040179177] 0) (t [] 0))) (t [9625345] 0))))))) (t [19734553,0,12582913,62914081] 0))) (w 1203168 (b (t [29359897,0,12582913] 0) (t [0,12582913,7864261,0,29097763,7864261] 0)))))))))) (w 6138 (b (w 318336 (b u (w 126 (b u (d (w 2097126 (b (t [29359897,19169281,12582913,91463713] 0) (t [19169281,12582913,29097763,91463713,0,29097763] 0)))))))) (w 318336 (b (w 126 hole) (w 126 (b (d (w 893958 (b (w 1203168 (b (t [29359897,19734553,0,91463713] 0) (t [19734553,0,3932131,91463713,0,3932131] 0))) (w 1203168 (b (c [1600992,19166460,28057632,29108532,29359896,89248656,91463712] 91463713 0) (c [1600992,3932130,7864260,19166460,28057632,29097762,29108532] 29108533 0)))))) (d (w 893958 (b (t [20937721,13786081,1203169,92666881,0,5135299] 0) (t [13786081,1203169,30311701,20369629,2804161,2804161,2804161] 0)))))))))))) (w 199686 (b (w 324474 (b (d (b (w 894210 (b (t [20937721,0,0,1203169] 0) (t [0,0,1203169,30300931,9067429] 0))) (c [894210,2097378,9961638,31195140,65011458] 65011459 0))) (t [0,3145825,0,1942657,1942657] 0))) (w 6138 (b (t [22633441,3464161,0,318337,32561923] 0) (c [318336,2260992,3464160,5065152,7396290,11328420] 11328421 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked133 :
    check factors [(chunkX132,chunkY132,1048573)] chunkCert133 chunkX133 chunkY133 524287 = true := by
  decide +kernel
private theorem chunkKill133 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX133 chunkY133 524287 → False := by
  apply sound C factors [(chunkX132,chunkY132,1048573)] ?_ chunkCert133 chunkX133 chunkY133 524287 chunkChecked133
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill132 C

private def chunkX134 : List ℕ := [131071,11677,8191,5839,127,73,37,31,23,19,3]
private def chunkY134 : List ℕ := [253951,94207,63487,45631,16381,7873,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert134 : Certificate := (b (w 100092 (b u (w 162018 (b u (w 66 (b u (w 199686 (b u (w 6138 (b u (d (d (w 70662 (b u (w 1203168 (b u (w 1600992 (b u (w 2331138 (b (d (b u (d (d (w 30646782 (b u (d (d (w 163104342 (b (t [] 0) (c [984791472,1518369582,1637208816,2516768652,3715676592] 3715676593 0))))))))))) (w 3932130 (b (d (w 8134842 (b (d (w 31154178 (b (t [] 0) (t [0,0,0,1434869761] 0)))) (t [0,0,63406081,0,227794945] 0)))) (d (w 8134842 (b (t [0,0,34856449,63406081] 0) (w 1040130 (b (w 10770 (b (t [233119621] 0) (t [0,0,62355181,153605869,153605869] 0))) (w 10770 (b (t [233119621,0,33805549] 0) (t [0,33805549,62355181,512433469,153605869,153605869] 0)))))))))))))))))))))))))))))) (w 100092 (b (w 162084 (b u (w 524160 (b (d (b u (d (w 486 (b u (t [0,0,62914081,91463713] 0)))))) (t [0,3145825] 0))))) (w 162084 hole))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked134 :
    check factors [(chunkX133,chunkY133,524287)] chunkCert134 chunkX134 chunkY134 262111 = true := by
  decide +kernel
private theorem chunkKill134 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX134 chunkY134 262111 → False := by
  apply sound C factors [(chunkX133,chunkY133,524287)] ?_ chunkCert134 chunkX134 chunkY134 262111 chunkChecked134
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill133 C

private def chunkX135 : List ℕ := [11677,8191,5839,127,73,37,31,23,19,3]
private def chunkY135 : List ℕ := [131071,94207,63487,45631,16381,7873,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert135 : Certificate := (b (w 8160 (b (w 245790 (b (w 16320 (b u (w 66 (b u (t [0,0,0,2466817,2466817] 0))))) (w 16320 (b (w 66 (b (d (b u (d (w 893958 (b u (d (w 2144226 (b u (d (w 524322 (b u (w 15728544 (b u (w 15722604 (b u (w 47429652 (b u (d (d (w 163104342 (b (t [0,0,0,32740129201] 0) (d (w 403790946 (b (t [0,0,635170657,35264257,635170657] 0) (w 35264256 (b (c [599906400,1436635740,2730885120,4594470420,10713694200,10815925248] 10815925249 0) (c [599906400,652417344,1436635740,2730885120,4400243910,4594470420] 4594470421 0))))))))))))))))))))))))))) (t [0,7602145,0,2466817,2466817] 0))) (w 66 (b (d (b (d (w 893958 (b (t [20937721,0,0,5135329,92666881] 0) (t [0,0,5135329,92666881] 0)))) (t [15728611,0,7077859,0,1942531,1942531] 0))) (t [0,7602145,0,2466817,2466817] 0))))))) (w 245790 (b (w 16386 (b (w 524160 (b (w 126 (b (c [1048320,1942530] 47185784 0) (t [1048321,15728611,0,0,1942531,1942531] 0))) (t [127,0,0,0,1942657,1942657] 0))) (t [0,0,524161,2466817,2466817] 0))) (t [7618531,0,540547,2483203,2483203] 0))))) (w 8160 (b (w 100092 (b (w 162018 (b (w 66 (b (d (b (t [] 0) (t [15728611] 0))) (t [] 0))) (t [] 0))) (w 162018 (b (w 66 (b (w 199686 (b (w 324600 (b (t [0,0,47179759,1942531,1942531] 0) (t [0,15728611,47179759,1942531,1942531] 0))) (w 6138 (b (t [22633441,318463] 0) (t [318463,0,32572693,2260993,5065153,2260993] 0))))) (w 199686 (b (t [0,0,2267131,2267131] 0) (c [6138,2267130,5071290,31527930] 32578784 0))))) (w 66 (b (w 199686 (b (t [0,324601,0,2267131,2267131] 0) (c [6138,324600,2267130,5071290,16053210,31527930] 31527931 0))) (c [199686,205824,2466816,5270976] 23592914 0))))))) (w 100092 (b (t [0,0,686245] 0) (w 162084 (b (w 199686 (b (t [0,324601,324475,2267131,2267131] 0) (c [6138,324474,324600,2267130,5071290,16053210] 16053211 0))) (t [199687,524161,2466817,199687,205825] 0))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked135 :
    check factors [] chunkCert135 chunkX135 chunkY135 253951 = true := by
  decide +kernel
private theorem chunkKill135 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX135 chunkY135 253951 → False := by
  apply sound C factors [] ?_ chunkCert135 chunkX135 chunkY135 253951 chunkChecked135
  intro X Y N hh
  simp at hh

private def chunkX136 : List ℕ := [11677,8191,5839,127,73,37,31,23,19,3]
private def chunkY136 : List ℕ := [63487,45631,16381,7873,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert136 : Certificate := (b (w 36864 (b u (w 122880 (b u (w 8160 (b u (d (w 66 (b u (w 199686 (b u (w 324474 (b (d (b u (d (d (d (w 7153440 (b u (w 8323326 (b u (d (w 499908 (b u (w 30654270 (b u (d (w 68730882 (b (d (d (w 490340358 (b u (w 901248 (b u (w 616054656 (b u (w 2113404960 (b (t [] 0) (w 524256 (b (d (w 66052098 (b (t [] 0) (t [0,0,128833167361] 0)))) (t [0,4327464961,0,0,268435458049] 0))))))))))))) (d (w 221692224 (b (d (b (w 46955910 (b (t [10713694201,0,7058350081] 0) (t [0,7058350081] 0))) (t [0,7105305991,46955911] 0))) (d (w 46955910 (b (c [901248,2730360864,2730885120,7058350080,10338046944] 10338046945 0) (c [901248,1434869760,2730360864,2730885120,7058350080] 7058350081 0)))))))))))))))))))))))) (t [22880131,0,0,22880131,31203457] 0)))))))))))))) (w 36864 (b (w 122880 (b (w 8160 (b u (w 245790 (b u (w 16386 (b u (w 524160 (b u (d (w 894210 (b u (w 1203168 (b u (w 3932160 (b u (w 3932100 (b u (d (w 8388666 (b u (w 786306 (b u (d (w 524286 (b u (w 28549632 (b u (d (d (w 163104342 (b (t [0,16095164857,1601468851,1601468851] 0) (d (w 403790946 (b (t [0,651941635,35264257,651941635,2766149377] 0) (w 35264256 (b (t [10713694201,1436635741,616677379,616677379,1436635741,1436635741] 0) (c [616677378,652417344,1436635740,1556456448,2730885120,4400243910] 4400243911 0))))))))))))))))))))))))))))))))))))) (w 8160 hole))) (w 122880 hole))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked136 :
    check factors [(chunkX134,chunkY134,262111),(chunkX135,chunkY135,253951)] chunkCert136 chunkX136 chunkY136 94207 = true := by
  decide +kernel
private theorem chunkKill136 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX136 chunkY136 94207 → False := by
  apply sound C factors [(chunkX134,chunkY134,262111),(chunkX135,chunkY135,253951)] ?_ chunkCert136 chunkX136 chunkY136 94207 chunkChecked136
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill134 C
  · exact chunkKill135 C

private def chunkX137 : List ℕ := [131071,94207,63487,16381,8191,5839,127,73,37,31,23,19,3]
private def chunkY137 : List ℕ := [45631,11677,7873,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert137 : Certificate := (b (w 223104 (b u (w 301182 (b u (d (w 2097126 (b (d (d (w 102 (b u (w 7151394 (b u (w 9619710 (b u (w 5880 (b u (w 30948624 (b (d (w 62291736 (b (d (d (t [] 0))) (t [0,0,0,0,2869459771,2869459771] 0)))) (w 2069592 (b (t [] 0) (w 28346400 (b (t [] 0) (c [96378534,1423781760,1436510208,2965838304,4033259904,4166494080] 5979883329 0))))))))))))))))) (d (d (w 102 (b (w 7151394 (b (t [23928577,0,43179775,0,9619711,167368741] 0) (w 9363456 (b (t [0,0,0,0,256255,158005285] 0) (t [0,33816319,1498136959,31210759,256255,61626751,31210759] 0))))) (w 7151394 (b (t [23928577,0,43179775,0,9619711,167368741] 0) (t [0,9363457,0,40574215,9619711,70990207,9363457] 0)))))))))))))) (w 223104 (b (d (b (d (w 1204710 (b u (d (d (w 7151496 (b (w 9619710 (b (w 14284704 (b (w 24162 (b (t [0,0,0,19251199] 0) (t [0,0,0,19251199] 0))) (t [0,24163,0,19275361] 0))) (t [14308867,14284705,33560065] 0))) (w 9363456 (b (t [0,14540959,0,0,256255] 0) (w 256254 (b (c [14284704,30954504,33560064,1497880704] 2113542081 0) (c [14284704,30954504,33024096,33560064,1497880704] 2113542081 0)))))))))))) (t [22421731,2699491,22433797,63008011,32053507,22433797] 0))) (t [3446881,23181187,0,32800897,0,23181187] 0))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked137 :
    check factors [] chunkCert137 chunkX137 chunkY137 524287 = true := by
  decide +kernel
private theorem chunkKill137 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX137 chunkY137 524287 → False := by
  apply sound C factors [] ?_ chunkCert137 chunkX137 chunkY137 524287 chunkChecked137
  intro X Y N hh
  simp at hh

private def chunkX138 : List ℕ := [5839,127,73,37,31,23,19,3]
private def chunkY138 : List ℕ := [5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert138 : Certificate := (b (w 318 (b u (w 3486 (b (d (d (w 16278 (b u (w 31224 (b u (w 36864 (b u (t [0,2766193,2766193] 0))))))))) (t [51307,0,82531] 0))))) (w 318 (b (w 3486 (b (w 4704 (b u (d (w 12870 (b u (w 17856 (b u (w 30720 hole)))))))) (w 4704 (b (d (w 12870 (b (d (w 39810 (b (d (d (w 6 (b (w 223104 (b (w 301182 (b (t [0,446209,3145699,4792195,32499715,32243461] 0) (t [446209,15728611,3145699,4792195,32499715,32243461] 0))) (t [301183,3446881,5093377,32800897,0,32544643] 0))) (t [3669985,5316481,33024001,223105,32767747] 0))))) (t [5709697,0,616321] 0)))) (w 17856 (b (w 30720 (b (w 36864 (b (d (d (w 6 hole))) (t [0,0,0,616321] 0))) (w 36864 (b (t [4063201,0,0,616321,2860033,2860033] 0) (t [0,0,616321,2860033,2860033] 0))))) (w 30720 (b (w 36864 (b (t [4063201,0,0,616321,0,122881] 0) (t [0,0,616321,0,122881] 0))) (w 36864 (b (t [4063201,0,616321,231133,122881,231133] 0) (t [0,616321,231133,122881,231133] 0)))))))))) (d (w 12870 (b (t [0,216481,701761] 0) (t [216481,701761,316573,17857,48577] 0)))))))) (w 3486 (b (t [712297,350527,33955,33955] 0) (t [0,350527,33955,33955] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked138 :
    check factors [(chunkX136,chunkY136,94207),(chunkX137,chunkY137,524287)] chunkCert138 chunkX138 chunkY138 7873 = true := by
  decide +kernel
private theorem chunkKill138 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX138 chunkY138 7873 → False := by
  apply sound C factors [(chunkX136,chunkY136,94207),(chunkX137,chunkY137,524287)] ?_ chunkCert138 chunkX138 chunkY138 7873 chunkChecked138
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill136 C
  · exact chunkKill137 C

private def chunkX139 : List ℕ := [8191,7129,127,73,37,31,23,19,3]
private def chunkY139 : List ℕ := [5839,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert139 : Certificate := (b (w 7038 (b u (d (d (d (w 30 (b (w 97056 (b (w 33984 (b (d (b (w 66 (b (d (b (d (w 2097126 (t [0,0,0,1,0,29097763] 0))) (t [15728611,0,0,3145699,0,32243461] 0))) (t [0,0,3669985,0,32767747] 0))) (t [0,0,3670051,0,32767813] 0))) (t [0,3932161,0,786337] 0))) (w 33984 (b (d (b (t [0,3670051,0,388291,32767813] 0) (t [0,3670051,0,388291,32767813] 0))) (t [3932161,0,786337,650401] 0))))) (t [0,131041,97057] 0)))))))) (w 7038 (b (w 2160 (b (d (d (w 56910 (b (w 97056 (b (d (w 68034 (b u (d (d (w 276102 (b (w 1821024 (b (w 552222 (b (t [0,28807675,0,28801795] 0) (t [28807675,0,0,28801795] 0))) (t [552223,0,62914081,29354017] 0))) (t [0,1821025,7119745,31175041] 0)))))))) (d (w 68034 (b (w 388224 (b (w 136062 (b (t [0,28151779,3145699,1324675,32499715] 0) (t [28151779,15728611,3145699,1324675,32499715] 0))) (t [136063,3281761,1460737,32635777] 0))) (t [3669985,1848961,33024001,388225] 0)))))) (w 97056 (b (t [0,2145121] 0) (t [2145121,0,684385] 0))))))) (d (d (w 6 (b (t [0,0,153961] 0) (t [0,153961,0,75337] 0))))))) (w 2160 (b (t [0,243571,209587] 0) (t [243571,209587,55627,55627] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked139 :
    check factors [] chunkCert139 chunkX139 chunkY139 9343 = true := by
  decide +kernel
private theorem chunkKill139 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX139 chunkY139 9343 → False := by
  apply sound C factors [] ?_ chunkCert139 chunkX139 chunkY139 9343 chunkChecked139
  intro X Y N hh
  simp at hh

private def chunkX140 : List ℕ := [81919,62983,9343,8191,7873,127,73,37,31,23,19,3]
private def chunkY140 : List ℕ := [94207,20479,16381,7129,5839,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert140 : Certificate := (b u (w 131040 (b (d (b (w 66 (b u (w 131064 (b u (d (d (w 816822 (b (t [0,0,164331889] 0) (t [44790109,26707969,0,0,26707969] 0))))))))) (w 66 (b (w 131064 (b u (w 393222 (b u (d (w 1341078 (b (t [0,13338961,0,164331889] 0) (t [13338961,0,26707969,0,0,26707969] 0)))))))) (w 131064 (b (d (d (w 816822 (b (t [0,1804585] 0) (t [1804585] 0))))) (t [0,29490841,0,2782873,2782873] 0))))))) (d (w 66 (b (w 131064 (b (w 393096 (b (w 126 (b (w 1048320 (b (w 1341330 (b (w 1804584 (b (d (b u (t [] 0))) (t [] 0))) (t [0,0,1804585] 0))) (w 1341330 (b (t [0,0,0,1804585] 0) (t [0,0,1804585] 0))))) (w 1048320 (b (c [1341330,3145914,14680290] 94360184 0) (t [0,3145915,14680291,0,1341331,1341331] 0))))) (w 126 (b (t [0,4194235,0,2389651,0,2389651] 0) (t [4194235,15728611,0,2389651,0,2389651] 0))))) (w 393096 (b (w 126 (b (t [0,1048321,29097619,0,2389651,2389651] 0) (t [1048321,15728611,29097619,0,2389651,2389651] 0))) (t [127,29097745,0,2389777,0,2389777] 0))))) (t [131065,0,2913937,524161,2913937] 0)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked140 :
    check factors [] chunkCert140 chunkX140 chunkY140 131071 = true := by
  decide +kernel
private theorem chunkKill140 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX140 chunkY140 131071 → False := by
  apply sound C factors [] ?_ chunkCert140 chunkX140 chunkY140 131071 chunkChecked140
  intro X Y N hh
  simp at hh

private def chunkX141 : List ℕ := [94207,62983,9343,8191,7873,127,73,37,31,23,19,3]
private def chunkY141 : List ℕ := [163819,131071,81919,20479,16381,7129,5839,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert141 : Certificate := (b (w 75252 (b u (w 111606 (b u (w 150570 (b (w 524160 (b u (w 126 (b u (t [15728611] 0))))) (t [0,0,0,524161] 0))))))) (w 75252 (b (d (b (w 66 (b (d (b u (w 211086 (b u (w 51060 (b u (d (w 368322 (b u (d (d (w 6 (b (t [370730209,4818145] 0) (t [4818145,0,470380801,0,294192385] 0)))))))))))))) (d (w 211086 (b (t [] 0) (w 51060 (b (t [9175033] 0) (t [0,0,0,1679041] 0)))))))) (w 66 (b (d (b (w 211086 (b (t [] 0) (w 51060 (b (t [9175033] 0) (t [82575121,19658161,0,0,1679041] 0))))) (w 211086 (b (t [0,15517525] 0) (w 51060 (b (t [9175033,15466465] 0) (t [15466465,19658161,0,0,1679041] 0))))))) (t [20444593,0,735373,2465473] 786433))))) (d (w 66 (b (w 524160 (b (w 126 (b (w 211086 (b (t [0,0,837235] 0) (t [0,837235,0,0,1730101] 51061))) (t [1048321,15728611,0,211087,1941187] 262147))) (w 126 (b (t [0,0,211087,1941187,1572547] 262147) (t [15728611,0,211087,1941187,1572547] 262147))))) (t [0,735373,2465473,524161] 786433)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked141 :
    check factors [] chunkCert141 chunkX141 chunkY141 186859 = true := by
  decide +kernel
private theorem chunkKill141 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX141 chunkY141 186859 → False := by
  apply sound C factors [] ?_ chunkCert141 chunkX141 chunkY141 186859 chunkChecked141
  intro X Y N hh
  simp at hh

private def chunkX142 : List ℕ := [131071,62983,9343,8191,7873,127,73,37,31,23,19,3]
private def chunkY142 : List ℕ := [163819,94207,81919,20479,16381,7129,5839,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert142 : Certificate := (b (w 75252 (b (w 111606 (b u (w 150504 (b u (w 66 (b u (t [0,0,3669985,0,11534245] 0))))))) (w 111606 (b (w 150570 (b (w 524160 (b (w 126 (b u (w 1048320 (b u (d (w 486 (b u (d (w 3570402 (b u (w 99588 (b u (w 4718652 (b u (d (w 33553986 (b (t [469758457] 0) (t [0,0,0,3019875841] 0)))))))))))))))))) (w 126 (b (d (w 2097126 (b u (d (w 3570402 (b u (w 99588 (b u (d (d (w 18874230 (b (t [469758457,2080369153] 0) (t [2080369153,0,2080096771,0,2080096771] 0))))))))))))) (d (t [14680039,9861799,2097127,0,0,9961387] 0)))))) (t [11434657,3669985,0,524161,11534245] 0))) (w 150570 (b (w 524160 (b (w 126 (b (t [0,1048321,0,3145699,0,11009959] 0) (t [1048321,15728611,0,3145699,0,11009959] 0))) (t [127,0,3145825,0,0,11010085] 0))) (t [0,3669985,0,524161,11534245] 0))))))) (w 48660 (b (w 26592 (b (d (b (w 66 (b u (t [0,0,3669985] 0))) (w 66 (b (d (b u (t [15728611,0,0,3145699] 0))) (t [0,0,3669985] 0))))) (t [0,3932161,0,0,786337] 0))) (w 26592 (b (d (b (w 66 (b (w 417792 (b (w 106494 (b (t [0,0,0,3145699] 0) (t [0,15728611,0,3145699] 0))) (w 106494 (b (w 211086 (b (c [2178564,2934612,10798872,46968672] 56684654 0) (w 51060 (b (c [2127504,2883552,9175032,10747812,46917612] 58982354 0) (t [82575121,46917613,2883553,13175371,1679041,2127505] 0))))) (w 211086 (b (t [0,15517525,46968673,2934613,2178565,2178565] 0) (w 51060 (b (t [9175033,15466465,46917613,2883553,0,2127505,2127505] 0) (t [15466465,46917613,2883553,13175371,1679041,2127505] 0))))))))) (w 417792 (b (t [0,0,3252193] 0) (t [47286253,3252193,317581,2047681,2496145] 368641))))) (w 66 (b (w 417792 (b (t [0,106495,0,3252193] 0) (w 106494 (b (w 211086 (b (t [0,0,0,2934613,2178565,2178565] 0) (t [0,19709221,2934613,13226431,1730101,2178565] 51061))) (t [15728611,19920307,3145699,211087,1941187,2389651] 262147))))) (t [20444593,3669985,735373,2465473,417793] 786433))))) (d (w 66 (b (w 417792 (b (t [0,106495,3252193,0,0,106369] 0) (t [106495,3252193,317581,2047681,106369,2496145] 368641))) (t [3669985,735373,2465473,524161,417793] 786433)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked142 :
    check factors [] chunkCert142 chunkX142 chunkY142 186859 = true := by
  decide +kernel
private theorem chunkKill142 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX142 chunkY142 186859 → False := by
  apply sound C factors [] ?_ chunkCert142 chunkX142 chunkY142 186859 chunkChecked142
  intro X Y N hh
  simp at hh

private def chunkX143 : List ℕ := [62983,9343,8191,7873,127,73,37,31,23,19,3]
private def chunkY143 : List ℕ := [81919,20479,16381,7129,5839,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert143 : Certificate := (b (w 36864 (b (w 32748 (b u (w 23040 (b u (w 75252 (b u (d (w 66 (b u (w 524160 (b u (w 211212 (b u (w 51060 (b u (w 1310400 (b u (w 368640 (b u (w 1204512 (b (d (w 3570498 (b u (d (w 9636090 (b (w 8383752 (b (d (d (w 138399750 (b (t [0,0,767581921] 0) (t [0,767581921,1454200579,0,1454200579] 0))))) (t [629145421,440401921,0,264213505,125813761] 0))) (w 8383752 (b (t [0,0,1718414083,0,264213505] 0) (t [0,440401921,0,264213505,125813761] 0))))))))) (t [62914081,0,0,7764769,37743649] 0)))))))))))))))))))))) (w 32748 (b (d (w 196650 (b u (t [] 0)))) (w 23040 hole))))) (w 36864 (b (w 32748 (b (d (w 196650 (b (d (b (t [0,0,3145699,0,2389651,2389651] 0) (t [15728611,0,3145699,0,2389651,2389651] 0))) (t [0,3669985,0,2913937,2913937] 0)))) (w 23040 hole))) (w 32748 (b (t [0,0,3274405,3274405] 0) (w 23040 (b (w 75252 (b (w 111606 (b (w 150504 (b (t [0,11434723] 0) (t [11434723] 0))) (t [150505] 0))) (t [111607,0,786337] 0))) (w 48660 (b (t [0,0,0,26593] 0) (t [1024141,2754241,26593,706561] 1075201))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked143 :
    check factors [(chunkX141,chunkY141,186859),(chunkX142,chunkY142,186859)] chunkCert143 chunkX143 chunkY143 94207 = true := by
  decide +kernel
private theorem chunkKill143 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX143 chunkY143 94207 → False := by
  apply sound C factors [(chunkX141,chunkY141,186859),(chunkX142,chunkY142,186859)] ?_ chunkCert143 chunkX143 chunkY143 94207 chunkChecked143
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill141 C
  · exact chunkKill142 C

private def chunkX144 : List ℕ := [524287,131071,94207,81919,9343,8191,7873,127,73,37,31,23,19,3]
private def chunkY144 : List ℕ := [262111,62983,20479,16381,7129,5839,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert144 : Certificate := (b (w 393096 (b u (w 126 (b u (d (w 2097126 (b (w 1048536 (b (d (b (w 5638290 (b u (w 653280 (b u (w 16776984 (b u (d (d (d (w 37718094 (b (t [] 0) (t [0,0,0,1454200579,306076681,306076681] 0)))))))))))) (w 5638290 (b (w 653280 (b u (w 16776984 (b (d (d (t [939516679,0,0,0,1626135337,171934759,478011439] 0))) (t [0,0,0,0,1726797835,272597257,578673937] 0))))) (w 653280 (b (w 16776984 (b (t [1040179177,0,0,1726797835,272597257,578673937] 0) (t [0,0,0,1726797835,272597257,578673937] 0))) (t [0,16776985,0,0,289374241,595450921] 0))))))) (d (w 5638290 (b (t [0,17430265,0,653281,0,290027521,596104201] 0) (t [17430265,0,653281,0,290027521,596104201] 0)))))) (w 1048536 (b (d (b (w 5638290 (b (t [0,0,653281,50984449,0,290027521,596104201] 0) (t [0,653281,50984449,0,290027521,596104201] 0))) (t [0,6291571,56622739,0,295665811,601742491,5638291] 0))) (t [0,11534377,61865545,0,300908617,0,10881097] 0)))))))))) (w 393096 (b (w 126 (b (w 1048320 (b u (d (w 486 (b u (d (w 7735362 (b (t [0,0,0,50984449,0,151646209,290027521] 0) (t [0,0,50984449,0,151646209,290027521] 0))))))))) (w 1048320 (b (d (w 486 (b (t [29359897,0,12582913,0,163575841,0,11929633] 0) (t [0,12582913,62914081,0,163575841,0,11929633] 0)))) (t [0,14680291,2097379,0,0,0,14027011] 0))))) (w 126 (b (t [0,3145699,0,0,0,0,15075331] 0) (t [15728611,3145699,0,0,0,0,15075331] 0))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked144 :
    check factors [] chunkCert144 chunkX144 chunkY144 655351 = true := by
  decide +kernel
private theorem chunkKill144 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX144 chunkY144 655351 → False := by
  apply sound C factors [] ?_ chunkCert144 chunkX144 chunkY144 655351 chunkChecked144
  intro X Y N hh
  simp at hh

private def chunkX145 : List ℕ := [9343,8191,7873,127,73,37,31,23,19,3]
private def chunkY145 : List ℕ := [62983,20479,16381,7129,5839,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert145 : Certificate := (b (w 12288 (b (w 36864 (b (w 131040 (b (d (b u (w 66 (b u (w 131064 (b u (d (d (w 1572870 (b u (d (w 7735362 (b (t [0,0,50984449,0,151646209,290027521] 0) (t [0,50984449,0,151646209,290027521] 0)))))))))))))) (d (w 66 (b (w 131064 hole) (w 131064 (b (w 393096 (b (d (b (d (t [0,1049023,487,0,0,11930119] 0)) (t [0,3145915,2097379,0,0,14027011] 0))) (t [4194361,3145825,0,0,0,15075457] 0))) (t [3538921,0,0,0,393097,15468553] 0)))))))) (w 131040 (b (d (b (w 66 (b (w 131064 (b (w 393222 (b (t [0,4194235,0,0,0,15075331] 0) (t [4194235,15728611,0,0,0,15075331] 0))) (t [393223,0,0,0,0,15468553] 0))) (t [0,0,131065,0,15599617] 0))) (t [0,0,131131,0,15599683] 0))) (t [0,393241,0,786337,15861793] 0))))) (w 36864 (b (w 131040 (b (d (b (w 66 (b (w 131064 (b (t [4587457,393223,0,3538921,2782873,2241913,2241913] 0) (t [393223,0,3538921,29490841,2782873,2241913,2241913] 0))) (t [0,3669985,131065,2913937,2372977,2372977] 0))) (t [0,3670051,131131,2914003,2373043,2373043] 0))) (t [3932161,393241,3176113,786337,2635153,2635153] 0))) (t [524281,3307153,131041,2766193,2766193] 0))))) (w 12288 (b (w 36864 (b (w 32748 (b (t [0,4030453] 0) (w 23040 (b (w 75252 (b (w 111606 (b (w 150504 (b (w 66 (b (d (b u (d (w 2097126 (b (d (w 3570402 (b (w 4164960 (b (w 653280 (b (t [0,0,0,16776985] 0) (t [0,0,16776985] 0))) (t [0,17430265,653281] 0))) (w 4164960 (b (t [0,17430265,653281] 0) (t [17430265,653281] 0)))))) (t [12582913,0,7764673,62914081,0,11929633] 0)))))) (t [0,11434657,3669985,0,15599617] 0))) (w 66 (b (d (b (t [0,10910371,0,3145699,0,15075331] 0) (t [15728611,10910371,0,3145699,0,15075331] 0))) (t [11434657,0,3669985,0,15599617] 0))))) (w 150504 (b (t [0,0,3670051,0,15599683] 0) (t [0,0,3670051,0,15599683] 0))))) (w 111606 (b (t [11585227,3820555,0,674731,15750187] 0) (t [0,3820555,0,674731,15750187] 0))))) (t [4007413,0,2802901,75253,9890581] 1123861))))) (w 32748 (b (t [] 0) (w 23040 (b (t [186859,0,75253] 0) (t [0,2802901,75253,9890581] 1123861))))))) (w 36864 (b (w 32748 (b (t [0,4030453,3274405,2733445,2733445] 0) (w 23040 (b (t [186859,4007413,75253,2710405,2710405] 0) (t [4007413,2802901,75253,2710405,48661] 1123861))))) (w 32748 (b (t [0,3274405,2733445,2733445] 0) (t [23041,98293,2733445,71701] 1146901))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked145 :
    check factors [(chunkX144,chunkY144,655351)] chunkCert145 chunkX145 chunkY145 81919 = true := by
  decide +kernel
private theorem chunkKill145 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX145 chunkY145 81919 → False := by
  apply sound C factors [(chunkX144,chunkY144,655351)] ?_ chunkCert145 chunkX145 chunkY145 81919 chunkChecked145
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill144 C

private def chunkX146 : List ℕ := [16381,8191,7873,127,73,37,31,23,19,3]
private def chunkY146 : List ℕ := [9343,7129,5839,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert146 : Certificate := (b (w 6384 (b u (d (w 9258 (b (w 31224 (b (w 36864 (b u (w 18432 (b u (t [0,9046015,0,0,9046015] 0))))) (w 36864 (b (w 18432 (b (d (w 225282 (b u (t [0,3669985,0,0,33024001,11534245] 0)))) (d (w 130818 (b (t [3008761,3764449] 0) (t [3764449,8765695,0,0,8765695,11628709] 0)))))) (w 18432 (b (t [] 0) (t [9046015,0,0,280321,280321] 0))))))) (w 31224 (b (w 36864 (b (w 18432 (b (t [0,4044769] 0) (t [4044769,0,0,0,999955,999955] 0))) (t [0,0,0,1018387,18433] 0))) (w 36864 (b (w 18432 (b (t [0,4044769,0,0,2747761,2747761] 0) (t [4044769,0,0,999955,280321,280321] 0))) (t [0,0,1018387,18433,298753] 0)))))))))) (w 6384 (b (d (w 9258 (b (w 18936 (b (w 49152 (b (d (d (w 6 (b (w 131064 (b (t [4587457,393223,3538921,0,0,32892937] 0) (t [393223,3538921,0,0,0,32892937] 0))) (t [3669985,131065,0,0,33024001] 0))))) (t [524281] 0))) (w 49152 (b (t [4063201,1128589,2017969,196549] 1179649) (t [1128589,2017969,196549] 1179649))))) (w 18936 (b (t [573433] 0) (t [2067121,245701] 1228801)))))) (d (w 9258 (b (w 18936 (b (w 12288 (b (t [0,561145,0,0,55297] 0) (t [561145,0,0,55297,335617] 0))) (t [1177741,245701,67585,12289] 1228801))) (w 18936 (b (t [573433,0,1067539,67585,12289] 0) (t [245701,1067539,67585,12289] 1228801)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked146 :
    check factors [] chunkCert146 chunkX146 chunkY146 20479 = true := by
  decide +kernel
private theorem chunkKill146 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX146 chunkY146 20479 → False := by
  apply sound C factors [] ?_ chunkCert146 chunkX146 chunkY146 20479 chunkChecked146
  intro X Y N hh
  simp at hh

private def chunkX147 : List ℕ := [16381,10159,9343,8191,127,73,37,31,23,19,3]
private def chunkY147 : List ℕ := [45631,7873,7129,5839,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert147 : Certificate := (b u (w 30720 (b u (w 36864 (b u (w 122880 (b u (d (w 16386 (b (w 105570 (b u (w 100254 (b u (w 318462 (b u (d (w 1341078 (b u (d (d (w 2497062 (b u (w 527232 (b u (w 15728610 (b (w 1042494 (b u (t [0,1509672961,0,272603137,846637057] 0))) (w 1042494 (b (d (w 39488370 (b (t [] 0) (w 9308928 (b (t [0,0,0,190257553] 0) (w 45349776 (b (t [0,0,0,144907777,718941697] 0) (w 25665024 (b (t [0,0,0,0,119242753] 0) (w 73138176 (b (t [0,0,0,0,46104577,620138497] 0) (c [46104576,384927744,620138496,1235219676,5624716446] 11702108114 0)))))))))))) (d (w 39488370 (b (t [] 0) (w 9308928 (b (t [0,0,0,190257553] 0) (t [1379372653,1427327377,45349777,190257553,45349777,71014801] 0))))))))))))))))))))))))) (w 105570 (b (d (d (w 918798 (b (d (t [0,0,26671843] 0)) (t [0,30110065] 0))))) (w 100254 (b (t [22633441,32818177] 0) (t [15519841,0,2708113,15519841,2708113] 0)))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked147 :
    check factors [] chunkCert147 chunkX147 chunkY147 63487 = true := by
  decide +kernel
private theorem chunkKill147 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX147 chunkY147 63487 → False := by
  apply sound C factors [] ?_ chunkCert147 chunkX147 chunkY147 63487 chunkChecked147
  intro X Y N hh
  simp at hh

private def chunkX148 : List ℕ := [9343,8191,127,73,37,31,23,19,3]
private def chunkY148 : List ℕ := [7873,7129,5839,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert148 : Certificate := (b (w 6222 (b (d (w 12870 (b u (w 17856 hole)))) (d (w 12870 (b (t [0,0,0,216481] 0) (w 17856 (b (w 30720 (b (t [0,0,0,0,167905] 0) (t [0,0,3344017,167905,3344017] 0))) (t [566371,3374737,198625,190465,30721] 0)))))))) (w 6222 (b (w 4098 (b (d (w 4674 (b (t [] 0) (w 17856 (b (w 30720 (b (t [] 0) (t [0,0,0,3344017,2896897,2896897] 0))) (w 30720 (b (t [0,0,0,0,0,159745] 0) (t [0,0,3344017,267997,159745,267997] 0)))))))) (w 8730 (b (d (b (w 5070 (b (w 53346 (b (t [] 0) (t [] 0))) (t [53347,0,0,190465] 0))) (t [0,0,0,5071] 0))) (w 10470 (b (t [39679,0,0,0,54529] 0) (w 960 (b (w 4992 (b (t [] 0) (t [0,0,0,17857,48577] 0))) (w 4992 (b (t [0,281989,141229] 36289) (w 17856 (b (t [0,264133,123373,2927617,30721] 18433) (t [264133,123373,298717,190465,30721] 18433))))))))))))) (w 4098 (b (d (w 4674 (b (t [0,0,0,216481] 0) (t [0,0,216481,316573,17857,48577] 0)))) (w 8730 (b (t [29209,0,232903,34279] 0) (w 10470 (b (t [39679,0,222433,0,54529] 0) (w 960 (b (t [0,0,221473,4993,4993] 0) (t [146221,123181,321565,4993,4993] 41281))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked148 :
    check factors [(chunkX147,chunkY147,63487)] chunkCert148 chunkX148 chunkY148 10159 = true := by
  decide +kernel
private theorem chunkKill148 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX148 chunkY148 10159 → False := by
  apply sound C factors [(chunkX147,chunkY147,63487)] ?_ chunkCert148 chunkX148 chunkY148 10159 chunkChecked148
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill147 C

private def chunkX149 : List ℕ := [127,73,37,31,23,19,3]
private def chunkY149 : List ℕ := [7873,7129,5839,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert149 : Certificate := (b (w 1152 (b (w 816 hole) (w 816 (b (w 6222 (b (w 10482 (b (t [0,0,602995,36625] 0) (w 18768 (b (t [0,0,0,103873] 0) (t [0,584227,103873,17857,48577] 0))))) (w 10482 (b (t [0,602995,235249,36625] 0) (t [602995,235249,122641,18769,18769] 0))))) (w 6222 (b (w 2160 (b (w 1938 (b (d (w 4674 (b (t [0,0,2327617] 0) (t [0,2327617,0,17857,48577] 0)))) (t [0,307141,19201,25153] 61441))) (w 1938 (b (w 6384 (b (t [0,0,0,0,36625] 0) (w 18768 (b (t [0,0,0,28537,28537] 0) (t [0,0,28537,28537,17857,48577] 0))))) (w 6384 (b (t [0,300757,13777,12817] 55057) (w 2346 (b (t [29209,0,120295,34279] 0) (w 10470 (b (t [39679,0,34489,34489,54529] 0) (w 960 (b (t [0,0,108865,4993,4993] 0) (w 4620 (b (t [0,0,0,48949] 0) (t [282361,28909,28909,373,373] 36661))))))))))))))) (w 2160 (b (w 1938 (b (t [0,0,241633,25153,25153] 0) (t [0,143341,19201,25153] 61441))) (w 1938 (b (w 6384 (b (t [0,0,235249,0,36625] 0) (t [0,235249,47305,47305,18769,18769] 0))) (w 6384 (b (t [0,136957,13777,12817] 55057) (w 2346 (b (t [29209,232903,120295,34279] 0) (t [134611,11431,16051,10471,16423] 52711))))))))))))))) (w 1152 (b (w 816 (b (t [619699,0,35473,35473] 0) (d (w 162 (b (t [0,0,341725,25153,25153] 0) (t [166381,8731,19201,8731] 61441)))))) (w 816 (b (t [619699,16705,35473,16705] 0) (w 8382 (b (t [0,21139,27091] 1939) (t [10669,8323,21139,8323] 1939))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked149 :
    check factors [(chunkX148,chunkY148,10159)] chunkCert149 chunkX149 chunkY149 8191 = true := by
  decide +kernel
private theorem chunkKill149 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX149 chunkY149 8191 → False := by
  apply sound C factors [(chunkX148,chunkY148,10159)] ?_ chunkCert149 chunkX149 chunkY149 8191 chunkChecked149
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill148 C

private def chunkX150 : List ℕ := [127,73,37,31,23,19,3]
private def chunkY150 : List ℕ := [2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert150 : Certificate := (b (w 1152 (b u (w 720 (b u (w 2094 (b (w 258 (b u (w 1152 hole))) (w 258 (b (w 1152 (b u (w 816 (b u (w 6222 (b u (w 2160 (b u (w 1938 (b u (w 6384 (b u (w 2346 (b u (w 11430 (b u (w 33528 hole))))))))))))))))) (w 1152 (b (w 816 (b u (d (w 162 (b u (w 8730 (b u (w 11430 hole)))))))) (w 816 hole))))))))))) (w 1152 (b (w 2754 hole) (w 720 (b (w 2034 hole) (w 1290 (b (w 1062 (b (w 1152 hole) (w 1152 (b (t [0,218785] 0) (t [218785,9199,9199] 0))))) (w 744 (b (w 318 (b (w 1152 (b (w 7038 (b u (w 4098 (b u (d (w 22026 (b (w 18936 (b (w 12288 (b u (w 36864 hole))) (w 12288 hole))) (w 18936 hole)))))))) (w 7038 (b (w 4098 hole) (w 4098 (b (w 6384 (b (d (w 9258 (b (t [0,0,0,199129] 0) (t [0,0,199129] 0)))) (d (w 9258 (b (t [0,0,199129,86521,31225] 0) (t [0,199129,1086475,86521,31225] 0)))))) (w 6384 (b (t [0,136957,36121] 55057) (t [136957,36121,122641,67345] 55057))))))))) (w 1152 (b (d (w 1794 (b (t [0,0,42505,73729] 0) (t [166381,42505,73729] 61441)))) (c [17520,53640,84864] 84865 11137))))) (w 318 hole))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked150 :
    check factors [(chunkX40,chunkY40,9343),(chunkX96,chunkY96,74167),(chunkX101,chunkY101,40639),(chunkX102,chunkY102,10159),(chunkX130,chunkY130,7873),(chunkX138,chunkY138,7873),(chunkX139,chunkY139,9343),(chunkX140,chunkY140,131071),(chunkX143,chunkY143,94207),(chunkX145,chunkY145,81919),(chunkX146,chunkY146,20479),(chunkX149,chunkY149,8191)] chunkCert150 chunkX150 chunkY150 3967 = true := by
  decide +kernel
private theorem chunkKill150 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX150 chunkY150 3967 → False := by
  apply sound C factors [(chunkX40,chunkY40,9343),(chunkX96,chunkY96,74167),(chunkX101,chunkY101,40639),(chunkX102,chunkY102,10159),(chunkX130,chunkY130,7873),(chunkX138,chunkY138,7873),(chunkX139,chunkY139,9343),(chunkX140,chunkY140,131071),(chunkX143,chunkY143,94207),(chunkX145,chunkY145,81919),(chunkX146,chunkY146,20479),(chunkX149,chunkY149,8191)] ?_ chunkCert150 chunkX150 chunkY150 3967 chunkChecked150
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill40 C
  · exact chunkKill96 C
  · exact chunkKill101 C
  · exact chunkKill102 C
  · exact chunkKill130 C
  · exact chunkKill138 C
  · exact chunkKill139 C
  · exact chunkKill140 C
  · exact chunkKill143 C
  · exact chunkKill145 C
  · exact chunkKill146 C
  · exact chunkKill149 C

private def chunkX151 : List ℕ := [127,73,37,31,23,19,3]
private def chunkY151 : List ℕ := [1459,1279,991,919,619,367,229,61,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert151 : Certificate := (w 12 (b u (w 1068 (b u (w 312 (b (w 2268 (b u (w 582 (b u (w 138 (b u (w 2352 (b u (w 1152 (b u (w 816 (b u (w 8382 (b u (w 1938 (b u (w 2328 (b u (w 17832 (b (d (w 49794 (b (w 18432 (b (d (w 225282 (b u (t [0,3669985] 0)))) (t [4044769] 0))) (w 18432 (b (t [] 0) (t [] 0)))))) (w 33528 (b (w 7752 (b (w 49152 (b (d (d (w 6 (b (w 131064 (b (t [4587457,393223,3538921] 0) (t [393223,3538921] 0))) (t [3669985,131065] 0))))) (t [524281] 0))) (t [] 1228801))) (w 7752 (b (w 49152 (b (w 18432 (b (t [0,4044769,505849,574651,574651] 0) (t [4044769,505849,574651,574651] 0))) (t [524281,593083,593083,18433] 0))) (t [642235,642235,67585] 1228801))))))))))))))))))))))))) (w 1116 hole)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked151 :
    check factors [(chunkX150,chunkY150,3967)] chunkCert151 chunkX151 chunkY151 1459 = true := by
  decide +kernel
private theorem chunkKill151 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX151 chunkY151 1459 → False := by
  apply sound C factors [(chunkX150,chunkY150,3967)] ?_ chunkCert151 chunkX151 chunkY151 1459 chunkChecked151
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill150 C

private def chunkX152 : List ℕ := [37,31,23,19,3]
private def chunkY152 : List ℕ := [11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert152 : Certificate := (b (w 12 (b u (w 54 (b u (w 102 (b (d (b u (w 30 (b u (d (w 858 (b (w 120 (b (d (d (w 390 (b (w 7416 (b u (w 774 (b u (t [245731,233347] 0))))) (t [7417] 0))))) (d (w 612 (b (t [] 0) (t [218869,26719,67711] 0)))))) (w 120 (b (t [13657,27361,65833] 0) (t [27361,2563,2563] 0)))))))))) (w 138 (b (w 120 hole) (w 120 (b (w 252 (b (t [0,14845,733] 0) (w 180 (b (t [6433,14665,35119] 0) (w 360 (b (t [1279,14305,34759,193] 0) (t [8461,10561,193] 3841))))))) (w 252 (b (t [0,1213,733] 0) (t [1213,3775,181] 541))))))))))))) (w 12 (b (w 54 (b (w 102 (b u (w 138 (b u (w 252 (b u (w 300 (b u (w 72 (b u (w 288 (b u (w 180 (b u hole)))))))))))))) (w 102 (b (d (b (d (w 78 (b (d (d (d (w 6 (b (t [0,58795,1417] 0) (t [0,58795,1417] 0)))))) (t [0,8353,2977] 0)))) (t [1375,8887,535] 0))) (w 138 (b (w 252 (b (w 114 (b (t [0,505,8611] 0) (t [505,11011,8611] 0))) (w 114 (b (w 258 (b (w 288 (b (t [1279,6649,0,8065] 0) (t [6649,0,181] 3841))) (t [0,469,2977] 289))) (t [11011,727,259] 547))))) (w 252 (b (t [619,8725,853] 0) (t [841,373,301] 661))))))))) (w 54 (b (w 102 (b (t [229,7645,2065,763] 0) (w 138 (b (w 252 (b (t [619,115,8779,8779] 0) (t [115,1921,121,373] 661))) (t [2173,373,253,553] 913))))) (t [613,493,103] 1153))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked152 :
    check factors [(chunkX33,chunkY33,487),(chunkX151,chunkY151,1459)] chunkCert152 chunkX152 chunkY152 61 = true := by
  decide +kernel
private theorem chunkKill152 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX152 chunkY152 61 → False := by
  apply sound C factors [(chunkX33,chunkY33,487),(chunkX151,chunkY151,1459)] ?_ chunkCert152 chunkX152 chunkY152 61 chunkChecked152
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill33 C
  · exact chunkKill151 C

private def chunkX153 : List ℕ := [1951,73,61,37,31,29,19,3]
private def chunkY153 : List ℕ := [8467,8191,487,463,127,23,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert153 : Certificate := (b (w 6264 (b u (d (d (d (w 6222 (b (w 118656 (b (d (w 24834 (b u (d (w 851970 (b u (d (w 393186 (b u (w 140880 (b u (d (d (w 6 (b (t [0,110519617,49767745] 0) (t [110519617,49767745,288810817] 0)))))))))))))))) (d (w 24834 (b (d (b (w 851970 (b (d (w 194562 (b (t [0,0,0,198625] 0) (t [0,0,198625] 0)))) (d (w 194562 (b (w 198624 (b (c [140880,13146336,29359896,117440196] 239073446 0) (t [0,117440197,62914081,140881,140881] 0))) (c [198624,339504,13344960,63112704,117638820] 117638821 0)))))) (w 851970 (b (t [0,14876641,2293729,0,2095105] 0) (t [14876641,2293729,2434609,2095105,2434609] 0))))) (t [3669985,3810865,3471361,1376257] 0)))))) (w 118656 (b (t [0,4085425,1650817] 0) (t [4085425,3745921,1650817] 0)))))))))) (w 6264 (b (d (w 2658 (b (d (b (w 63330 (b (d (w 237282 (b (w 24864 (b u (w 17640 (b u (t [0,3652345] 0))))) (w 24864 (b (w 17640 (b u (w 506646 (b u (t [15728611,3145699] 0))))) (w 17640 (b (t [0,3652345] 0) (t [3652345] 0)))))))) (d (w 237282 (b (t [0,42505] 0) (t [42505] 0)))))) (w 63330 (b (t [4063201,139897,368353] 0) (t [139897,368353] 0))))) (t [465553,115633,508081] 0)))) (c [18264,133896,234120] 234121 0))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked153 :
    check factors [] chunkCert153 chunkX153 chunkY153 9343 = true := by
  decide +kernel
private theorem chunkKill153 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX153 chunkY153 9343 → False := by
  apply sound C factors [] ?_ chunkCert153 chunkX153 chunkY153 9343 chunkChecked153
  intro X Y N hh
  simp at hh

private def chunkX154 : List ℕ := [31,29,19,3]
private def chunkY154 : List ℕ := [23,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert154 : Certificate := (b (w 24 (b (w 12 (b (w 54 (b u (d (w 210 (b u (w 24 (b u (d (d (w 6 (b (d (d (w 390 (b u (w 276 (b (w 7140 (b u (d (d (d (w 6222 (b u (w 118656 (b u (d (w 24834 (b u (d (d (w 1898502 (b (t [0,339457] 0) (t [339457] 0))))))))))))))))) (w 876 hole))))))) (d (d (w 390 (b (w 276 (b (t [0,7915,22765] 0) (t [7915,877,22765,25405] 0))) (t [277,23041,277] 0)))))))))))))))) (w 54 (b (d (w 210 (b (w 24 (b (t [15097,0,8911,8911] 0) (t [0,8911,1465,4027] 0))) (t [8935,25,4051,14269] 0)))) (t [361,4387,337] 0))))) (w 12 (b (w 54 (b (t [7747,0,865,337] 0) (t [0,865,337] 0))) (t [2221,919,391] 0))))) (w 24 (b (t [427,403,91] 0) (t [931,403,91] 0))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked154 :
    check factors [(chunkX153,chunkY153,9343)] chunkCert154 chunkX154 chunkY154 37 = true := by
  decide +kernel
private theorem chunkKill154 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX154 chunkY154 37 → False := by
  apply sound C factors [(chunkX153,chunkY153,9343)] ?_ chunkCert154 chunkX154 chunkY154 37 chunkChecked154
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill153 C

private def chunkX155 : List ℕ := [31,19,3]
private def chunkY155 : List ℕ := [29,23,11,5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert155 : Certificate := (b (w 10 (b (w 14 (b (w 12 (b (w 54 (b (d (w 234 (b (w 264 (b (w 528 (b (d (b (d (b (w 894 (b (w 2184 (b (w 1152 (b (t [0,7039,0,31561,6241] 0) (t [7039,0,31561,6241,9199,9199] 0))) (t [0,32713,7393,10351,1153] 0))) (t [34897,184747,9577,12535,3337] 0))) (t [0,895,10471,13429,4231] 0))) (t [38371,3451,13027,15985,6787] 0))) (w 180 (b (t [1459,4549,14125] 0) (w 1080 (b (t [2539,3469,13045,6805] 0) (t [3469,7201,7621,3301] 2581))))))) (w 528 (b (t [1279,14305,17263,8065,12445] 0) (w 180 (b (t [1459,14125] 0) (t [8281,1081,4381,421] 3661))))))) (w 264 (b (w 528 (b (t [1279,4729,14215,8065,673] 0) (t [4729,1261,181,673] 3841))) (w 528 (b (t [1279,14215,8065,673,10189] 0) (t [1261,181,673,601] 3841)))))))) (t [1333,361,625] 1153))) (t [415,679,667] 1207))) (w 12 (b (t [1387,679,547] 1207) (t [679,667,547] 1207))))) (w 12 (b (w 2 (b (w 12 (b (w 54 (b (t [0,0,361] 0) (t [0,361] 0))) (t [415,0,4441] 0))) (t [0,13,931] 0))) (w 2 (b (w 12 (b (t [1387,415,119] 1207) (t [415,371,119] 1207))) (t [13,559,131] 1219))))))) (w 10 (b (t [705,15,105] 1233) (w 12 (b (t [0,3,93] 0) (t [3,55,55] 1221))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked155 :
    check factors [] chunkCert155 chunkX155 chunkY155 37 = true := by
  decide +kernel
private theorem chunkKill155 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX155 chunkY155 37 → False := by
  apply sound C factors [] ?_ chunkCert155 chunkX155 chunkY155 37 chunkChecked155
  intro X Y N hh
  simp at hh

private def chunkX156 : List ℕ := [3]
private def chunkY156 : List ℕ := [5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert156 : Certificate := (b (w 8 (b (w 12 (b (w 6 (b u (w 6 (b u (w 18 (b u (w 48 (b u (w 18 (b u (w 24 (b u (d (w 78 (b (d (b (w 234 (b u (d (d (w 6 (b u (d (w 258 (b u (d (w 7842 (b (t [0,39265,324961] 0) (w 22710 (b (t [] 0) (t [704011,16555,302251] 0))))))))))))))) (w 234 (b (d (d (d (w 6 (b (t [] 0) (t [] 0)))))) (t [22507,2977] 0))))) (w 60 hole)))))))))))))))) (w 6 hole))) (w 12 (b (w 12 hole) (t [13] 169))))) (w 8 (b (w 4 (b (w 8 (b (w 6 (b (w 24 hole) (w 24 (b (d (w 6 (b (w 24 (b (t [2869,2389,337,79] 1129) (t [2389,337,79,229] 1129))) (t [361,103,25] 1153)))) (t [559,169,91] 1219))))) (w 6 (b (d (b (t [1387,157] 1207) (t [667,157] 1207))) (t [193,115] 1243))))) (w 6 (b (w 2 (b (w 6 hole) (t [433,7] 0))) (w 2 (b (w 6 hole) (t [7,17] 1249))))))) (w 4 (b (t [207] 177) (t [7] 177))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked156 :
    check factors [(chunkX10,chunkY10,439),(chunkX12,chunkY12,37),(chunkX16,chunkY16,43),(chunkX152,chunkY152,61),(chunkX154,chunkY154,37),(chunkX155,chunkY155,37)] chunkCert156 chunkX156 chunkY156 11 = true := by
  decide +kernel
private theorem chunkKill156 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX156 chunkY156 11 → False := by
  apply sound C factors [(chunkX10,chunkY10,439),(chunkX12,chunkY12,37),(chunkX16,chunkY16,43),(chunkX152,chunkY152,61),(chunkX154,chunkY154,37),(chunkX155,chunkY155,37)] ?_ chunkCert156 chunkX156 chunkY156 11 chunkChecked156
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact chunkKill10 C
  · exact chunkKill12 C
  · exact chunkKill16 C
  · exact chunkKill152 C
  · exact chunkKill154 C
  · exact chunkKill155 C

private def chunkX157 : List ℕ := []
private def chunkY157 : List ℕ := [5,7,13,79,157,313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def chunkCert157 : Certificate := (b (d (d (w 2 hole))) (d (t [] 15)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunkChecked157 :
    check factors [(chunkX156,chunkY156,11)] chunkCert157 chunkX157 chunkY157 3 = true := by
  decide +kernel
private theorem chunkKill157 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX157 chunkY157 3 → False := by
  apply sound C factors [(chunkX156,chunkY156,11)] ?_ chunkCert157 chunkX157 chunkY157 3 chunkChecked157
  intro X Y N hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  · exact chunkKill156 C
theorem root_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P [] [5,7,13,79,157,313] 3 → False := chunkKill157 C
end Erdos1052Wall6Guided64Chunked
/- END Wall6Guided64Chunks80Unchecked.leanpart -/

namespace Erdos1052Wall6Certificate
 theorem forest_contradiction {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hExcluded : ∀ y ∈ ([5,7,13,79,157,313] : List ℕ), y ∉ P) : False := by
  apply Erdos1052Wall6Guided64Chunked.root_kill C
  refine ⟨by simp, by simp, hExcluded, ?_⟩
  intro p hp hp3
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)
end Erdos1052Wall6Certificate


/-!
Unchecked cancellation/context wrapper for sole repeated odd prime 5^4 and
a = 6 modulo 12. Separate from the submitted Wall18 proof.
The five forced primes consume two factors of 5, leaving successor budget two.
-/

namespace Erdos1052W6Cancellation

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)

def fixedPrimes : Finset ℕ := {7, 13, 79, 157, 313}

theorem fixed_forced {a : ℕ} {P : Finset ℕ}
    (ha : a % 12 = 6)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * 626 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 625 * ∏ p ∈ P, p) :
    fixedPrimes ⊆ P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 625 → c ∈ ({5} : Finset ℕ) := by
    simpa using (prime_dvd_prime_pow (e := 4) (by norm_num : Nat.Prime 5))
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hseed : 65 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6) ha
    norm_num at hd
    simpa [add_comm] using hd
  have h313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (by simp) (by norm_num)
  have h157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (by simp) 313 h313 (by norm_num)
  have h79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (by simp) 157 h157 (by norm_num)
  have h13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (by simp)
    ((by norm_num : 13 ∣ 65).trans hseed)
  have h7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (by simp) 13 h13 (by norm_num)
  simp [fixedPrimes, Finset.insert_subset_iff, h7, h13, h79, h157, h313]

theorem fixed_cancel {a : ℕ} {P : Finset ℕ}
    (hW : fixedPrimes ⊆ P)
    (E : (2 ^ a + 1) * 626 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 625 * ∏ p ∈ P, p) :
    (2 ^ a + 1) * 1024 * ∏ p ∈ P \ fixedPrimes, (p + 1) =
      2 ^ a * 1625 * ∏ p ∈ P \ fixedPrimes, p := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hW,
    ← Finset.prod_sdiff (f := fun p : ℕ => p) hW] at E
  have hnum : (∏ p ∈ fixedPrimes, (p + 1)) = 444523520 := by decide
  have hden : (∏ p ∈ fixedPrimes, p) = 353274649 := by decide
  rw [hnum, hden, pow_succ] at E
  nlinarith only [E]

theorem residual_normalize {a : ℕ} {Q : Finset ℕ}
    (ha : a % 12 = 6) (ha10 : 10 ≤ a)
    (E : (2 ^ a + 1) * 1024 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 1625 * ∏ q ∈ Q, q) :
    ∃ d t : ℕ, a = 10 + d ∧ 2 ^ a + 1 = 65 * t ∧
      t * ∏ q ∈ Q, (q + 1) = (2 ^ d * 25) * ∏ q ∈ Q, q := by
  obtain ⟨d, had⟩ := Nat.exists_eq_add_of_le ha10
  have hseed : 65 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6) ha
    norm_num at hd
    simpa [add_comm] using hd
  obtain ⟨t, ht⟩ := hseed
  refine ⟨d, t, had, ht, ?_⟩
  rw [ht, had, pow_add] at E
  norm_num only [show (2 : ℕ) ^ 10 = 1024 by norm_num] at E
  nlinarith only [E]

theorem residual_facts {a : ℕ} {Q : Finset ℕ}
    (ha : a % 12 = 6) (ha10 : 10 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (h5 : 5 ∉ Q)
    (E : (2 ^ a + 1) * 1024 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 1625 * ∏ q ∈ Q, q) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 →
      ∀ p ∈ Q, c ∣ p + 1 → c ∈ Q) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 →
      ∀ p ∈ Q, ∀ p' ∈ Q, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 →
      ∀ p ∈ Q, ¬ c * c ∣ p + 1) ∧
    (¬ 5 ^ 3 ∣ ∏ p ∈ Q, (p + 1)) := by
  obtain ⟨d, t, had, ht, Et⟩ := residual_normalize ha ha10 E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2 ^ d * 25 → c ∈ ({2, 5} : Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h2 | h5
    · have hc2 : c = 2 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow h2)
      simp [hc2]
    · have hc5 : c = 5 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow (show c ∣ 5 ^ 2 by simpa using h5))
      simp [hc5]
  have E0 : (2 ^ 0 + 1) * t * ∏ q ∈ Q, (q + 1) =
      2 ^ (0 + 1) * (2 ^ d * 25) * ∏ q ∈ Q, q := by
    norm_num
    nlinarith only [Et]
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hQ hK E0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hc5 p hp hd
    exact S1 c hc hc2 (by simp [hc2, hc5]) p hp hd
  · intro c hc hc2 hc5 p hp p' hp' hd hd'
    exact S3 c hc hc2 (by simp [hc2, hc5]) p hp p' hp' hd hd'
  · intro c hc hc2 hc5 p hp
    exact S6 c hc hc2 (by simp [hc2, hc5]) p hp
  · intro hd
    have hh : 5 ^ 3 ∣ t * ∏ p ∈ Q, (p + 1) := hd.mul_left t
    rw [Et] at hh
    have h5rhs : 5 ∣ 2 ^ d * ∏ p ∈ Q, p := by
      have hh' : 5 ^ 2 * 5 ∣ 5 ^ 2 * (2 ^ d * ∏ p ∈ Q, p) := by
        convert hh using 1 <;> ring
      exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 5 ^ 2)).mp hh'
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp h5rhs with h52 | h5prod
    · have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h52)
      omega
    · obtain ⟨q, hqQ, h5q⟩ :=
        (Prime.dvd_finsetProd_iff (by norm_num : Nat.Prime 5).prime _).mp h5prod
      have hqeq : 5 = q :=
        (Nat.prime_dvd_prime_iff_eq (by norm_num) (hQ q hqQ).1).mp h5q
      subst q
      exact h5 hqQ

theorem residual_excluded {P : Finset ℕ} (h5 : 5 ∉ P) :
    ∀ y ∈ ([5, 7, 13, 79, 157, 313] : List ℕ), y ∉ P \ fixedPrimes := by
  intro y hy hmem
  obtain ⟨hyP, hyW⟩ := Finset.mem_sdiff.mp hmem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h5 hyP
  all_goals exact hyW (by simp [fixedPrimes])

/-- Context wrapper for the complete finite certificate. Concatenate this file
after Wall6CertificateUnchecked.lean for checking. -/
theorem excluded_branch {a : ℕ} {P : Finset ℕ}
    (ha : a % 12 = 6) (hm : 128 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ a + 1) * 626 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 625 * ∏ p ∈ P, p) : False := by
  have hW := fixed_forced ha hP E
  let Q := P \ fixedPrimes
  have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 :=
    fun q hq => hP q (Finset.mem_sdiff.mp hq).1
  have h5Q : 5 ∉ Q := fun hq => h5 (Finset.mem_sdiff.mp hq).1
  have EQ : (2 ^ a + 1) * 1024 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 1625 * ∏ q ∈ Q, q := fixed_cancel hW E
  obtain ⟨s1, s3, s6, led⟩ := residual_facts ha (by omega : 10 ≤ a) hQ h5Q EQ
  have E2048 : (2 ^ a + 1) * 2048 * ∏ q ∈ Q, (q + 1) =
      2 ^ (a + 1) * 1625 * ∏ q ∈ Q, q := by
    rw [pow_succ]
    nlinarith only [EQ]
  have C : Erdos1052Wall6Certificate.Ctx Q a :=
    { hP := hQ, E := E2048, s1 := s1, s3 := s3, s6 := s6, led := led, hm := hm }
  exact Erdos1052Wall6Certificate.forest_contradiction C (residual_excluded h5)

end Erdos1052W6Cancellation

/-!
The following five-divisibility exclusion is copied, with only a namespace rename,
from @AlfredMelson, PR #39927, head 486991d44d0aa2a447eafa369b5b768c0442a483.
https://github.com/lefttosolve2/open-math-agents/pull/39927
It uses @adammcarter's merged source/forest lemmas and the path argument credited
in that PR to @aroth01's PR #35099. The pending reduction's unresolved H1/H2 and
its main theorem are omitted; only its unconditional exclusion is reused.
-/

namespace Erdos1052FiveDividesExclusion

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem source_rules {P : Finset ℕ} {m : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+5^4)*∏ p ∈ P,(p+1) = 2^(m+1)*5^4*∏ p ∈ P,p)
    (h4 : m%4=2) (h5 : 5 ∣ m) :
    ∀ p ∈ P, ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q ∣ p+1 →
      q ∈ P ∧ ((q = 3 → p = 41) ∧ (q = 7 → p = 41) ∧ q ≠ 41 ∧ (q = 79 → p = 157) ∧ (q = 157 → p = 313) ∧ q ≠ 313) ∧ ¬q*q ∣ p+1 := by
  have hns : ∀ {q : ℕ}, q ≠ 5 → q ∉ ({5} : Finset ℕ) := fun h x => h (Finset.mem_singleton.mp x)
  obtain ⟨s1,s2,s3,s4,_,s6,s7,s8⟩ := facts hP (prime_dvd_prime_pow (z:=5) (e:=4) (by norm_num)) E
  have h20 : m % (2*10) = 10 := by omega
  have hpow := one_add_pow_dvd_of_odd_mul (z:=2) h20
  have h41 : 41 ∣ 2^m+1 :=
    (show 41 ∣ 1+2^10 by decide).trans (by simpa only [add_comm 1] using hpow)
  have a41 := s2 41 (by norm_num) (by decide) (by decide) h41
  have a313 := s7 313 (by norm_num) (by decide) (by decide) (by decide)
  have a157 := s1 157 (by norm_num) (by decide) (by decide) 313 a313 (by decide)
  intro p hp q hq hq2 hq5 hd
  refine ⟨s1 q hq hq2 (hns hq5) p hp hd, ?_, s6 q hq hq2 (hns hq5) p hp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact s3 _ hq hq2 (hns hq5) p hp 41 a41 hd (by decide)
  · rintro rfl; exact s3 _ hq hq2 (hns hq5) p hp 41 a41 hd (by decide)
  · rintro rfl; exact s4 41 hq hq2 (hns hq5) h41 p hp hd
  · rintro rfl; exact s3 _ hq hq2 (hns hq5) p hp 157 a157 hd (by decide)
  · rintro rfl; exact s3 _ hq hq2 (hns hq5) p hp 313 a313 hd (by decide)
  · rintro rfl; exact s8 313 hq hq2 (hns hq5) (by decide) p hp hd

theorem witnessed_prefix {P : Finset ℕ} (U W : List ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no5 : 5 ∉ P)
    (rules : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q ∣ p+1 →
      q ∈ P ∧ ((q = 3 → p = 41) ∧ (q = 7 → p = 41) ∧ q ≠ 41 ∧ (q = 79 → p = 157) ∧ (q = 157 → p = 313) ∧ q ≠ 313) ∧ ¬q*q ∣ p+1)
    (cert : W.zipIdx.all (fun t : ℕ × ℕ => let q := t.1; let p := t.2; decide ((1 < q ∧ q < p ∧ q ∣ p) ∨ (p ≤ 2 ∨ p = 5 ∨ p ∈ U) ∨
        (q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q < p ∧ q ∣ p+1 ∧ (q ∉ U ∨ ¬ ((q = 3 → p = 41) ∧ (q = 7 → p = 41) ∧ q ≠ 41 ∧ (q = 79 → p = 157) ∧ (q = 157 → p = 313) ∧ q ≠ 313) ∨ q*q ∣ p+1)))) = true) :
    ∀ p : ℕ, p ∈ P → p < W.length → p ∈ U := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hlt
    have hlen : p < (W.zipIdx).length := by simpa using hlt
    have row := List.all_eq_true.mp cert _ (List.getElem_mem (l:=W.zipIdx) (n:=p) hlen)
    rw [List.getElem_zipIdx] at row
    simp only [Nat.zero_add, decide_eq_true_eq] at row
    obtain ⟨hpp,hp2⟩ := hP p hp
    rcases row with ⟨hlo,hhi,hd⟩ | (hlow | h5 | hr) | ⟨hq,h2,h5,hltq,hd,fail⟩
    · rcases (Nat.dvd_prime hpp).mp hd with he | he <;> omega
    · have := hpp.two_le; omega
    · exact (no5 (h5 ▸ hp)).elim
    · exact hr
    · obtain ⟨hqP,ho,hsq⟩ := rules p hp _ hq h2 h5 hd
      rcases fail with hu | bad | sq
      · exact (hu (ih _ hltq hqP (by omega))).elim
      · exact (bad ho).elim
      · exact (hsq sq).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem small_candidates {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no5 : 5 ∉ P)
    (rules : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q ∣ p+1 →
      q ∈ P ∧ ((q = 3 → p = 41) ∧ (q = 7 → p = 41) ∧ q ≠ 41 ∧ (q = 79 → p = 157) ∧ (q = 157 → p = 313) ∧ q ≠ 313) ∧ ¬q*q ∣ p+1) :
    ∀ p : ℕ, p ∈ P → p < 1999 → p ∈ ([3, 7, 19, 31, 37, 41, 61, 73, 79, 127, 151, 157, 199, 313, 379, 397, 487, 499, 607, 619, 739, 757, 991, 997, 1213, 1237, 1249, 1279, 1459, 1549, 1951, 1993] : List ℕ) := by
  let U : List ℕ := [3, 7, 19, 31, 37, 41, 61, 73, 79, 127, 151, 157, 199, 313, 379, 397, 487, 499, 607, 619, 739, 757, 991, 997, 1213, 1237, 1249, 1279, 1459, 1549, 1951, 1993]
  let W : List ℕ := [
  [0, 0, 0, 0, 2, 0, 2, 0, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 0, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 3, 2, 7],
  [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 0, 2, 3, 2, 5, 2, 17, 2, 3, 2, 3, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 7, 2, 3],
  [2, 3, 2, 13, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 3],
  [2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 41, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 97, 2, 3, 2, 3, 2, 0],
  [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 53, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 7, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3],
  [2, 3, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 5, 2, 139, 2, 3, 2, 3, 2, 71, 2, 3, 2, 7, 2, 17, 2, 3, 2, 3, 2, 5, 2, 3, 2, 13],
  [2, 7, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 0, 2, 3, 2, 3, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 83, 2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 7, 2, 3, 2, 3, 2, 7],
  [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 19, 2, 3, 2, 5, 2, 23, 2, 3, 2, 7, 2, 11, 2, 3, 2, 13, 2, 0, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 5, 2, 0, 2, 3],
  [2, 3, 2, 13, 2, 3, 2, 11, 2, 41, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 211, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 19, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3],
  [2, 11, 2, 3, 2, 5, 2, 229, 2, 3, 2, 3, 2, 29, 2, 3, 2, 3, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 3, 2, 17, 2, 3, 2, 7, 2, 0],
  [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 131, 2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 271, 2, 3, 2, 5, 2, 137, 2, 3],
  [2, 19, 2, 7, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 11, 2, 3, 2, 3, 2, 19, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3],
  [2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 13, 2, 307, 2, 3, 2, 3, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 79, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 11],
  [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 331, 2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2, 337, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 13, 2, 173, 2, 3, 2, 5, 2, 17, 2, 3],
  [2, 3, 2, 19, 2, 3, 2, 7, 2, 71, 2, 3, 2, 23, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2, 367, 2, 3, 2, 11, 2, 0, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7],
  [2, 47, 2, 3, 2, 5, 2, 0, 2, 3, 2, 3, 2, 7, 2, 3, 2, 13, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 197, 2, 3, 2, 7, 2, 13, 2, 3, 2, 3, 2, 17],
  [2, 3, 2, 11, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 3, 2, 103, 2, 3, 2, 3, 2, 83, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3],
  [2, 23, 2, 7, 2, 3, 2, 3, 2, 43, 2, 3, 2, 3, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, 439, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29],
  [2, 17, 2, 3, 2, 5, 2, 227, 2, 3, 2, 3, 2, 11, 2, 3, 2, 7, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 13],
  [2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 23, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3],
  [2, 7, 2, 17, 2, 3, 2, 19, 2, 101, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 3, 2, 11, 2, 3, 2, 17, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3],
  [2, 263, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 11, 2, 107, 2, 3, 2, 29, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2, 17, 2, 3, 2, 3, 2, 547, 2, 3, 2, 3, 2, 7],
  [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2, 19, 2, 281, 2, 3, 2, 7, 2, 113, 2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3],
  [2, 3, 2, 577, 2, 3, 2, 13, 2, 19, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 293, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 29, 2, 3, 2, 3, 2, 5, 2, 3, 2, 11],
  [2, 601, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 0, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 17, 2, 11, 2, 3, 2, 29, 2, 0],
  [2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2, 3, 2, 0, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 5, 2, 11, 2, 3],
  [2, 3, 2, 163, 2, 3, 2, 3, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 3, 2, 661, 2, 3, 2, 5, 2, 83, 2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19],
  [2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 3, 2, 29, 2, 3, 2, 3, 2, 37, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 691, 2, 3, 2, 5, 2, 19, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2, 7],
  [2, 3, 2, 23, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 89, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 5, 2, 181, 2, 3],
  [2, 3, 2, 727, 2, 3, 2, 31, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 149, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3],
  [2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 17, 2, 3, 2, 37, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 11, 2, 383, 2, 3, 2, 5, 2, 29, 2, 3, 2, 23, 2, 193, 2, 3, 2, 7, 2, 0],
  [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 19, 2, 79, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2, 17, 2, 3],
  [2, 3, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 811, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 23, 2, 3, 2, 3, 2, 11, 2, 3, 2, 31, 2, 5, 2, 3, 2, 17],
  [2, 13, 2, 3, 2, 5, 2, 829, 2, 3, 2, 11, 2, 13, 2, 3, 2, 3, 2, 167, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 7, 2, 3, 2, 3, 2, 17],
  [2, 3, 2, 13, 2, 5, 2, 3, 2, 3, 2, 29, 2, 3, 2, 5, 2, 17, 2, 3, 2, 3, 2, 431, 2, 3, 2, 11, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 37, 2, 13, 2, 3, 2, 5, 2, 23, 2, 3],
  [2, 17, 2, 877, 2, 3, 2, 7, 2, 11, 2, 3, 2, 41, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 223, 2, 3, 2, 3, 2, 179, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7],
  [2, 17, 2, 3, 2, 5, 2, 13, 2, 3, 2, 3, 2, 7, 2, 3, 2, 23, 2, 17, 2, 3, 2, 3, 2, 5, 2, 3, 2, 31, 2, 229, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2, 3, 2, 43],
  [2, 3, 2, 17, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 467, 2, 3, 2, 3, 2, 937, 2, 3, 2, 3, 2, 47, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2, 31, 2, 3, 2, 5, 2, 7, 2, 3],
  [2, 3, 2, 11, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 5, 2, 3, 2, 19, 2, 17, 2, 3, 2, 5, 2, 41, 2, 3, 2, 3, 2, 967, 2, 3, 2, 13, 2, 7, 2, 3, 2, 29, 2, 5, 2, 3, 2, 3],
  [2, 0, 2, 3, 2, 5, 2, 19, 2, 3, 2, 37, 2, 13, 2, 3, 2, 7, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 0, 2, 3, 2, 3, 2]
].flatten
  have hn : W.length = 1999 := by decide +kernel
  have cert : W.zipIdx.all (fun t : ℕ × ℕ => let q := t.1; let p := t.2; decide ((1 < q ∧ q < p ∧ q ∣ p) ∨ (p ≤ 2 ∨ p = 5 ∨ p ∈ U) ∨
        (q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q < p ∧ q ∣ p+1 ∧ (q ∉ U ∨ ¬ ((q = 3 → p = 41) ∧ (q = 7 → p = 41) ∧ q ≠ 41 ∧ (q = 79 → p = 157) ∧ (q = 157 → p = 313) ∧ q ≠ 313) ∨ q*q ∣ p+1)))) = true := by decide +kernel
  simpa only [hn] using witnessed_prefix U W hP no5 rules cert
-- Disjoint-path estimates adapted from aroth01's proof in PR #35099.
theorem balance_q {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*626*∏ p ∈ P,(p+1) = 2^(m+1)*625*∏ p ∈ P,p) :
    (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 626 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith


theorem upper_tail {P : Finset ℕ} {X : List ℕ} {N : ℕ} (hN5 : 5 ≤ N)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (led : ¬ 5^5 ∣ ∏ p ∈ P, (p+1))
    (hcl : ∀ p ∈ P, p < N → p ∈ X) :
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1/(p:ℚ)) ≤
    (((N : ℚ)+1) / ((N:ℚ)-1)) ^ (X.length+4) * (((N:ℚ)+1)/((N:ℚ)-3)) := by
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
      exact ⟨hc, hc2, hnz hcN, s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (hP q (hQP q hq)).1.two_le)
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
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    exact hcX
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ X.length := by
    refine (Finset.card_le_card_of_injOn g (t := X.toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)

  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤ 4 := by
    by_contra h
    apply led
    let T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q+1)
    have hT : T ⊆ P := fun q hq => hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have h1 : 5^T.card ∣ ∏ q ∈ T,(q+1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
    exact (pow_dvd_pow 5 (show 5 ≤ T.card by change ¬ T.card ≤ 4 at h; omega)).trans (h1.trans (Finset.prod_dvd_prod_of_subset _ _ _ hT))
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
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (X.length + 4) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (X.length + 4) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  exact hpath.trans hRbound

theorem five_ledger {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no5 : 5 ∉ P)
    (E : (2^m+1)*626*∏ p ∈ P,(p+1) = 2^(m+1)*625*∏ p ∈ P,p) :
    ¬5^5 ∣ ∏ p ∈ P,(p+1) := by
  intro hd
  have h1 := hd.trans (dvd_mul_left (∏ p ∈ P,(p+1)) ((2^m+1)*626))
  rw [E] at h1
  have h2 : 625 * 5 ∣ 625 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
    simpa only [mul_left_comm, mul_assoc] using (show 625*5 ∣ 2^(m+1)*625*∏ p ∈ P,p from h1)
  have h3 : 5 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
  rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
  · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
      (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
    omega
  · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
    have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
    exact no5 (h5 ▸ hp)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem numeric :
    (1+1/(2:ℚ)^64)*(626/625) * (∏ p ∈ ([3, 7, 19, 31, 37, 41, 61, 73, 79, 127, 151, 157, 199, 313, 379, 397, 487, 499, 607, 619, 739, 757, 991, 997, 1213, 1237, 1249, 1279, 1459, 1549, 1951, 1993] : List ℕ).toFinset, (1+1/(p:ℚ))) *
      ((2000:ℚ)/1998)^(([3, 7, 19, 31, 37, 41, 61, 73, 79, 127, 151, 157, 199, 313, 379, 397, 487, 499, 607, 619, 739, 757, 991, 997, 1213, 1237, 1249, 1279, 1459, 1549, 1951, 1993] : List ℕ).length+4) * (2000/1996) < 2 := by
  decide +kernel

theorem exclusion {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : n.factorization 5=4)
    (h4 : padicValNat 2 n % 4=2) (hm : 64 ≤ padicValNat 2 n) : ¬5 ∣ padicValNat 2 n := by
  classical
  intro h5
  let possible : List ℕ := [3, 7, 19, 31, 37, 41, 61, 73, 79, 127, 151, 157, 199, 313, 379, 397, 487, 499, 607, 619, 739, 757, 991, 997, 1213, 1237, 1249, 1279, 1459, 1549, 1951, 1993]
  let m := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5}:Finset ℕ))
  have hzn : 5 ∣ n := (dvd_pow_self 5 two_ne_zero).trans ((hS 5).mpr rfl).2.2
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 5 → n.factorization r = 1 := by
    intro r hr hr2 hr5
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    have hsq : r^2 ∣ n := (hrp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)
    exact hr5 ((hS r).mp ⟨hrp,hr2,hsq⟩)
  have hzpf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hzn,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two,he] at E
  change (2^m+1)*(1+5^4)*∏ p ∈ P,(p+1) = 2^(m+1)*5^4*∏ p ∈ P,p at E
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  have no5 : 5 ∉ P := fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self _)
  have hcl := small_candidates hP no5 (source_rules hP E h4 h5)
  obtain ⟨s1,_,s3,_⟩ := facts hP (prime_dvd_prime_pow (z:=5) (e:=4) (by norm_num)) E
  have hns : ∀ {q : ℕ}, q ≠ 5 → q ∉ ({5} : Finset ℕ) := fun h x => h (Finset.mem_singleton.mp x)
  have htail := upper_tail (X:=possible) (N:=1999) (by decide) hP
    (fun c hc hc2 hc5 => s1 c hc hc2 (hns hc5))
    (fun c hc hc2 hc5 => s3 c hc hc2 (hns hc5)) (five_ledger hP no5 E) hcl
  let W := fun p : ℕ => 1+1/(p:ℚ)
  have hsmall : ∏ p ∈ P.filter (fun p => p ∈ possible), W p ≤ ∏ p ∈ possible.toFinset, W p :=
    Finset.prod_le_prod_of_subset_of_one_le
      (fun p hp => List.mem_toFinset.mpr (Finset.mem_filter.mp hp).2)
      (fun p _ => by dsimp [W]; positivity)
      (fun p _ _ => by dsimp [W]; exact le_add_of_nonneg_right (by positivity))
  have hbal := balance_q hP E
  change (1+1/(2:ℚ)^m)*(626/625)*(∏ p ∈ P, W p)=2 at hbal
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ possible) W] at hbal
  have hm64 : (1:ℚ)/2^m ≤ 1/2^64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have ht : ∏ p ∈ P.filter (fun p => p ∉ possible), W p ≤
      ((2000:ℚ)/1998)^(possible.length+4) * (2000/1996) := by
    convert htail using 1 <;> norm_num
  have hlow : (1+1/(2:ℚ)^m)*(626/625) ≤ (1+1/(2:ℚ)^64)*(626/625) :=
    mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  have hnonneg : ∀ p : ℕ, 0 ≤ W p := fun p => by dsimp [W]; positivity
  have hle := mul_le_mul hlow (mul_le_mul hsmall ht (Finset.prod_nonneg fun p _ => hnonneg p)
      (Finset.prod_nonneg fun p _ => hnonneg p))
      (mul_nonneg (Finset.prod_nonneg fun p _ => hnonneg p) (Finset.prod_nonneg fun p _ => hnonneg p))
      (by norm_num)
  rw [hbal] at hle
  exact (not_lt_of_ge hle) (by simpa only [W,possible,mul_assoc] using numeric)


end Erdos1052FiveDividesExclusion

/-!
Exact registered target: the 3-or-5-divides branch of the merged sieve reduction
by @adammcarter (PR #36612). Both cases are now excluded above exponent 128.
This footer follows the Wall6 certificate, W6 cancellation, and credited
FiveDividesExclusionCopied components in the assembled proof.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hS he h4 ha _ _ _ _ _ hsm
  exfalso
  rcases hsm with h3 | h5
  · obtain ⟨hP, h5P, E⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup h hS
    rw [he] at E
    norm_num only [show (5 : ℕ) ^ 4 = 625 by norm_num,
      show (1 : ℕ) + 625 = 626 by norm_num] at E
    have h12 : padicValNat 2 n % 12 = 6 := by
      simpa using
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.mod_of_dvd_two_mod_four
          h3 (by norm_num : (3 : ℕ) % 2 = 1) h4
    exact Erdos1052W6Cancellation.excluded_branch h12 ha hP h5P E
  · exact Erdos1052FiveDividesExclusion.exclusion h hS he h4 (by omega) h5
