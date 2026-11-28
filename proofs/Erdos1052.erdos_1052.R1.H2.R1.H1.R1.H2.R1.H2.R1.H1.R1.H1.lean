import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @alanaut24
-- Complete a = 6 (mod 12), a >= 128 exclusion for sole repeated 5^4.
-- Reused proofs are attributed where their corresponding sections begin.

/-!
Unchecked deterministic finite-search certificate for the virtual 5^2 ledger after cancellation of
{7,13,79,157,313} in the sole repeated-5^4 branch a = 6 modulo 12.

The checker and its soundness proof adapt the spent-ledger certificate from
@gregplumbly's PR #41247, itself based on @aroth01's checker and @adammcarter's
merged path/tail bounds. This instance changes the balance to 2048/1625,
allows all unused simple targets, and removes the small-3-source exclusion.
A separate independent exact-integer checker verified all 75,051 nodes.
GitHub Lean checking remains required; no local Lean was downloaded.
-/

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


/-- Proper-divisor witnesses, in frequency order. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def factors : List ℕ := [3, 5, 7, 31, 11, 13, 19, 17, 47, 29, 23, 41, 233, 71, 37, 83, 113, 103, 9241, 59, 761, 137, 181, 61, 367, 43, 167, 67, 163, 211, 53, 1681, 109, 1447, 1531, 397, 641, 173, 97, 331, 79, 263, 523, 1381, 857, 151, 157, 223, 7477, 613, 1879, 89, 139, 2593, 127, 73, 101, 257, 1789, 1873, 353, 277, 421, 107, 1361, 347, 1163, 419, 241, 197, 131, 5197, 619, 1483, 4987, 313, 3673, 149, 577, 431, 449, 3461, 21407, 839, 8429, 467, 769, 3079, 191, 401, 1013, 317, 541, 6313, 293, 6079, 1553, 2719, 569, 887, 8941, 2239, 647, 4271, 33601, 193, 3019, 1051, 383, 14867, 5009, 1033, 239, 2131, 997, 251, 281, 743, 701, 7559, 683, 3467, 311, 229, 439, 20897, 337, 7349, 6661, 1291, 16927, 1129, 33773, 1609, 7247, 100999, 17989, 229469, 271, 2017, 179, 12703, 13261, 643, 16141, 283, 50047, 1109, 2579, 1487, 1321, 1187, 43867, 487, 26597, 3767, 373, 1307, 3907, 5261, 7823, 13367, 601, 269, 479, 571, 2473, 2767, 3541, 2683, 3391, 2063, 677, 4447, 379, 227, 1021, 2341, 25463, 1217, 3137, 3931, 57773, 14591, 1549, 3271, 4021, 62869, 6637, 13861, 66089, 2917, 3919, 2039, 5059, 659, 941, 599, 1117, 1597, 1451, 587, 42197, 13411, 2267, 457, 5969, 5323, 6199, 823, 10259, 1433, 15601, 499, 105319, 1489, 5147, 6871, 38833, 1171, 1193, 1249, 28627, 1301, 199, 1637, 1039, 4507, 1289, 12671, 1667, 20183, 2207, 4363, 1031, 4483, 739, 2609, 1259, 1283, 55381, 3251, 54979, 1009, 14447, 5371, 2203, 42461, 859, 24337, 9497, 3089, 809, 3307, 34919, 82219, 883, 27191, 11783, 907, 127033, 6427, 188159, 73939, 3733, 7811, 593, 773, 1511, 74887, 44753, 565109, 3187, 2927, 22669, 9323, 3109, 349, 4409, 4111, 2053, 17737, 6481, 11827, 3469, 18617, 673, 14411, 20333, 4421, 463, 1453, 7229, 4093, 4159, 1087, 14543, 28031, 290141, 22961, 171427, 5623, 21379, 9689, 9013, 7151, 2819, 3209, 1783, 6899, 991, 827, 821, 389, 1699, 547, 27791, 60397, 164531, 2447, 2503, 24317, 3547, 811, 5821, 1327, 20771, 16381, 1303, 1951, 12997, 11161, 607, 4831, 5749, 51197, 6277, 4943, 17191, 14083, 5563, 1583, 91771, 24109, 5399, 11959, 182803, 4253, 18301, 2209853, 2089, 19009, 7949, 25453, 307, 10531, 2801, 461, 500777, 102061, 3637, 3583, 3259, 3061, 1213, 1471, 5879, 9851, 7417, 1723, 14633, 2789, 18643, 16553, 36979, 210437, 10891, 89519, 17257, 186877, 2371, 797, 92641, 31013, 563, 2372141, 47521, 1788229, 3571, 12539, 7817, 10993, 96043, 1373, 2153, 7237, 31567, 617, 10789, 4337, 8753, 69383, 491, 47297, 7577, 758617, 3947, 1319, 4787, 3067]

/-- The least candidate not already certified harmless, capped by the window. -/
def advance (X Y : List ℕ) (N : ℕ) : ℕ :=
  let S := succProd X
  (subProdsLe N (opens X)).foldl (fun b d =>
    (List.range 3).foldl (fun b j =>
      if (5 ^ j * S) % 5 ^ 3 == 0 || decide (N < 5 ^ j * d) then b
      else
        let v := 2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1
        if candOk X Y factors b v then b else v) b) (2 * N - 1)

/-! Bounded proof chunks with explicit previously proved state boundaries.
The holes pattern follows @aroth01 #42246 and the credited submission #43638. -/
/-- Bounded exhaustive search; every accepting leaf is an exact contradiction. -/
def chunkSearch (holes : List (List ℕ × List ℕ × ℕ)) : ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, X, Y, N =>
      if (X, Y, N) ∈ holes then true
      else if upOk X = true then true
      else if lowOk X N = true then true
      else
        let N' := advance X Y N
        if N < N' then winOk X Y factors N N' && chunkSearch holes fuel X Y N'
        else decide (N ∉ X) && chunkSearch holes fuel (N :: X) Y N && chunkSearch holes fuel X (N :: Y) N

theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ A B k, (A, B, k) ∈ holes → St P A B k → False) :
    ∀ (fuel : ℕ) (X Y : List ℕ) (N : ℕ),
      chunkSearch holes fuel X Y N = true → St P X Y N → False
  | 0, _, _, _, h, _ => by simp [chunkSearch] at h
  | fuel + 1, X, Y, N, h, hs => by
      by_cases hhole : (X, Y, N) ∈ holes
      · exact hh X Y N hhole hs
      by_cases hu : upOk X = true
      · exact up_kill C hs hu
      by_cases hl : lowOk X N = true
      · exact low_kill C hs hl
      by_cases hw : N < advance X Y N
      · have hstep : winOk X Y factors N (advance X Y N) = true ∧
            chunkSearch holes fuel X Y (advance X Y N) = true := by
          simpa only [chunkSearch, if_neg hhole, if_neg hu, if_neg hl, if_pos hw, Bool.and_eq_true] using h
        exact chunk_sound C holes hh fuel X Y (advance X Y N) hstep.2 (extend C hs hstep.1)
      · have hstep : (N ∉ X ∧ chunkSearch holes fuel (N :: X) Y N = true) ∧
            chunkSearch holes fuel X (N :: Y) N = true := by
          simpa only [chunkSearch, if_neg hhole, if_neg hu, if_neg hl, if_neg hw, Bool.and_eq_true,
            decide_eq_true_eq] using h
        by_cases hy : N ∈ P
        · exact chunk_sound C holes hh fuel (N :: X) Y N hstep.1.2 (incl hs hy hstep.1.1)
        · exact chunk_sound C holes hh fuel X (N :: Y) N hstep.2 (excl hs hy)


-- Chunk 0: 5001 search states, depth 96.
private def chunkX0 : List ℕ := [31, 19, 11, 3]
private def chunkY0 : List ℕ := [37, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked0 : chunkSearch [] 192 chunkX0 chunkY0 43 = true := by
  decide +kernel
private theorem chunkKill0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX0 chunkY0 43 → False := by
  apply chunk_sound C [] ?_ 192 chunkX0 chunkY0 43 chunkChecked0
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 1: 5509 search states, depth 76.
private def chunkX1 : List ℕ := [8191, 1951, 1279, 733, 367, 61, 37, 31, 23, 19, 3]
private def chunkY1 : List ℕ := [2557, 739, 487, 229, 127, 73, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked1 : chunkSearch [] 192 chunkX1 chunkY1 15607 = true := by
  decide +kernel
private theorem chunkKill1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX1 chunkY1 15607 → False := by
  apply chunk_sound C [] ?_ 192 chunkX1 chunkY1 15607 chunkChecked1
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 2: 5162 search states, depth 67.
private def chunkX2 : List ℕ := [524287, 524221, 262111, 131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY2 : List ℕ := [912409, 741679, 429823, 235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked2 : chunkSearch [] 192 chunkX2 chunkY2 942079 = true := by
  decide +kernel
private theorem chunkKill2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX2 chunkY2 942079 → False := by
  apply chunk_sound C [] ?_ 192 chunkX2 chunkY2 942079 chunkChecked2
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 3: 5592 search states, depth 56.
private def chunkX3 : List ℕ := [131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY3 : List ℕ := [235519, 163819, 149503, 126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked3 : chunkSearch [(chunkX2, chunkY2, 942079)] 192 chunkX3 chunkY3 262111 = true := by
  decide +kernel
private theorem chunkKill3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX3 chunkY3 262111 → False := by
  apply chunk_sound C [(chunkX2, chunkY2, 942079)] ?_ 192 chunkX3 chunkY3 262111 chunkChecked3
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill2 C

-- Chunk 4: 5626 search states, depth 72.
private def chunkX4 : List ℕ := [131071, 8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY4 : List ℕ := [126943, 94207, 81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked4 : chunkSearch [(chunkX3, chunkY3, 262111)] 192 chunkX4 chunkY4 149503 = true := by
  decide +kernel
private theorem chunkKill4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX4 chunkY4 149503 → False := by
  apply chunk_sound C [(chunkX3, chunkY3, 262111)] ?_ 192 chunkX4 chunkY4 149503 chunkChecked4
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill3 C

-- Chunk 5: 6470 search states, depth 76.
private def chunkX5 : List ℕ := [8191, 3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY5 : List ℕ := [81919, 74167, 40639, 29209, 26863, 20479, 18541, 16381, 10159, 9343, 7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked5 : chunkSearch [(chunkX4, chunkY4, 149503)] 192 chunkX5 chunkY5 94207 = true := by
  decide +kernel
private theorem chunkKill5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX5 chunkY5 94207 → False := by
  apply chunk_sound C [(chunkX4, chunkY4, 149503)] ?_ 192 chunkX5 chunkY5 94207 chunkChecked5
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill4 C

-- Chunk 6: 5507 search states, depth 102.
private def chunkX6 : List ℕ := [3967, 127, 73, 37, 31, 23, 19, 3]
private def chunkY6 : List ℕ := [7933, 5839, 5119, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked6 : chunkSearch [(chunkX5, chunkY5, 94207)] 192 chunkX6 chunkY6 8191 = true := by
  decide +kernel
private theorem chunkKill6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX6 chunkY6 8191 → False := by
  apply chunk_sound C [(chunkX5, chunkY5, 94207)] ?_ 192 chunkX6 chunkY6 8191 chunkChecked6
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact chunkKill5 C

-- Chunk 7: 6531 search states, depth 73.
private def chunkX7 : List ℕ := [131071, 16381, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY7 : List ℕ := [149503, 94207, 74167, 63487, 45631, 26863, 18541, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked7 : chunkSearch [] 192 chunkX7 chunkY7 253951 = true := by
  decide +kernel
private theorem chunkKill7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX7 chunkY7 253951 → False := by
  apply chunk_sound C [] ?_ 192 chunkX7 chunkY7 253951 chunkChecked7
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 8: 6584 search states, depth 66.
private def chunkX8 : List ℕ := [18541, 8191, 5119, 127, 73, 37, 31, 23, 19, 3]
private def chunkY8 : List ℕ := [63487, 45631, 16381, 9343, 7873, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked8 : chunkSearch [] 192 chunkX8 chunkY8 94207 = true := by
  decide +kernel
private theorem chunkKill8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX8 chunkY8 94207 → False := by
  apply chunk_sound C [] ?_ 192 chunkX8 chunkY8 94207 chunkChecked8
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 9: 5585 search states, depth 62.
private def chunkX9 : List ℕ := [127, 73, 37, 31, 23, 19, 3]
private def chunkY9 : List ℕ := [7129, 5839, 5119, 3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked9 : chunkSearch [] 192 chunkX9 chunkY9 7873 = true := by
  decide +kernel
private theorem chunkKill9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX9 chunkY9 7873 → False := by
  apply chunk_sound C [] ?_ 192 chunkX9 chunkY9 7873 chunkChecked9
  exact fun _ _ _ h => (List.not_mem_nil h).elim

-- Chunk 10: 6056 search states, depth 77.
private def chunkX10 : List ℕ := [127, 73, 37, 31, 23, 19, 3]
private def chunkY10 : List ℕ := [3967, 2851, 2539, 1471, 1459, 1279, 991, 919, 619, 367, 229, 61, 11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked10 : chunkSearch [(chunkX7, chunkY7, 253951), (chunkX8, chunkY8, 94207), (chunkX9, chunkY9, 7873)] 192 chunkX10 chunkY10 5119 = true := by
  decide +kernel
private theorem chunkKill10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX10 chunkY10 5119 → False := by
  apply chunk_sound C [(chunkX7, chunkY7, 253951), (chunkX8, chunkY8, 94207), (chunkX9, chunkY9, 7873)] ?_ 192 chunkX10 chunkY10 5119 chunkChecked10
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill7 C
  · exact chunkKill8 C
  · exact chunkKill9 C

-- Chunk 11: 6927 search states, depth 109.
private def chunkX11 : List ℕ := [37, 31, 23, 19, 3]
private def chunkY11 : List ℕ := [11, 5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked11 : chunkSearch [(chunkX1, chunkY1, 15607), (chunkX6, chunkY6, 8191), (chunkX10, chunkY10, 5119)] 192 chunkX11 chunkY11 61 = true := by
  decide +kernel
private theorem chunkKill11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX11 chunkY11 61 → False := by
  apply chunk_sound C [(chunkX1, chunkY1, 15607), (chunkX6, chunkY6, 8191), (chunkX10, chunkY10, 5119)] ?_ 192 chunkX11 chunkY11 61 chunkChecked11
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill1 C
  · exact chunkKill6 C
  · exact chunkKill10 C

-- Chunk 12: 4513 search states, depth 82.
private def chunkX12 : List ℕ := []
private def chunkY12 : List ℕ := [5, 7, 13, 79, 157, 313]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem chunkChecked12 : chunkSearch [(chunkX0, chunkY0, 43), (chunkX11, chunkY11, 61)] 192 chunkX12 chunkY12 3 = true := by
  decide +kernel
private theorem chunkKill12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    St P chunkX12 chunkY12 3 → False := by
  apply chunk_sound C [(chunkX0, chunkY0, 43), (chunkX11, chunkY11, 61)] ?_ 192 chunkX12 chunkY12 3 chunkChecked12
  intro X Y N h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact chunkKill0 C
  · exact chunkKill11 C
/-- Complete finite search with no remaining arithmetic branch. -/
theorem forest_contradiction {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hExcluded : ∀ y ∈ ([5, 7, 13, 79, 157, 313] : List ℕ), y ∉ P) : False := by
  apply chunkKill12 C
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
