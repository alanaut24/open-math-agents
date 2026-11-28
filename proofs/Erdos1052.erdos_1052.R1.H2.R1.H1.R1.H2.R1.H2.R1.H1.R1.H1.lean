import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @alanaut24
-- New: the complete a = 6 (mod 12), a >= 128 exclusion for sole repeated5^4.
-- Reused contributions are attributed where their corresponding proofs begin.

/-!
Unchecked finite certificate for the virtual 5^2 ledger after cancellation of
{7,13,79,157,313} in the sole repeated-5^4 branch a = 6 modulo12.

The checker and its soundness proof adapt the spent-ledger certificate from
@gregplumbly's PR41247, itself based on @aroth01's checker and @adammcarter's
merged path/tail bounds. This instance changes the balance to2048/1625,
allows all unused simple targets, and removes the small-3-source exclusion.
A separate independent exact-integer checker verified all75051 nodes.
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
    (subProds (opens X)).all (fun d => (List.range 3).all (fun j =>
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
  have h1 := hall d hmem j (List.mem_range.mpr hjL)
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


/-- Fixed proper-divisor witnesses, ordered by frequency to shorten checking. -/
def factors : List ℕ := [3, 5, 7, 31, 11, 13, 19, 17, 47, 29, 23, 41, 233, 71, 37, 83, 113, 103, 9241, 59, 761, 137, 181, 61, 367, 43, 167, 67, 163, 211, 53, 1681, 109, 1447, 1531, 397, 641, 173, 97, 331, 79, 263, 523, 1381, 857, 151, 157, 223, 7477, 613, 1879, 89, 139, 2593, 127, 73, 101, 257, 1789, 1873, 353, 277, 421, 107, 1361, 347, 1163, 419, 241, 197, 131, 5197, 619, 1483, 4987, 313, 3673, 149, 577, 431, 449, 3461, 21407, 839, 8429, 467, 769, 3079, 191, 401, 1013, 317, 541, 6313, 293, 6079, 1553, 2719, 569, 887, 8941, 2239, 647, 4271, 33601, 193, 3019, 1051, 383, 14867, 5009, 1033, 239, 2131, 997, 251, 281, 743, 701, 7559, 683, 3467, 311, 229, 439, 20897, 337, 7349, 6661, 1291, 16927, 1129, 33773, 1609, 7247, 100999, 17989, 229469, 271, 2017, 179, 12703, 13261, 643, 16141, 283, 50047, 1109, 2579, 1487, 1321, 1187, 43867, 487, 26597, 3767, 373, 1307, 3907, 5261, 7823, 13367, 601, 269, 479, 571, 2473, 2767, 3541, 2683, 3391, 2063, 677, 4447, 379, 227, 1021, 2341, 25463, 1217, 3137, 3931, 57773, 14591, 1549, 3271, 4021, 62869, 6637, 13861, 66089, 2917, 3919, 2039, 5059, 659, 941, 599, 1117, 1597, 1451, 587, 42197, 13411, 2267, 457, 5969, 5323, 6199, 823, 10259, 1433, 15601, 499, 105319, 1489, 5147, 6871, 38833, 1171, 1193, 1249, 28627, 1301, 199, 1637, 1039, 4507, 1289, 12671, 1667, 20183, 2207, 4363, 1031, 4483, 739, 2609, 1259, 1283, 55381, 3251, 54979, 1009, 14447, 5371, 2203, 42461, 859, 24337, 9497, 3089, 809, 3307, 34919, 82219, 883, 27191, 11783, 907, 127033, 6427, 188159, 73939, 3733, 7811, 593, 773, 1511, 74887, 44753, 565109, 3187, 2927, 22669, 9323, 3109, 349, 4409, 4111, 2053, 17737, 6481, 11827, 3469, 18617, 673, 14411, 20333, 4421, 463, 1453, 7229, 4093, 4159, 1087, 14543, 28031, 290141, 22961, 171427, 5623, 21379, 9689, 9013, 7151, 2819, 3209, 1783, 6899, 991, 827, 821, 389, 1699, 547, 27791, 60397, 164531, 2447, 2503, 24317, 3547, 811, 5821, 1327, 20771, 16381, 1303, 1951, 12997, 11161, 607, 4831, 5749, 51197, 6277, 4943, 17191, 14083, 5563, 1583, 91771, 24109, 5399, 11959, 182803, 4253, 18301, 2209853, 2089, 19009, 7949, 25453, 307, 10531, 2801, 461, 500777, 102061, 3637, 3583, 3259, 3061, 1213, 1471, 5879, 9851, 7417, 1723, 14633, 2789, 18643, 16553, 36979, 210437, 10891, 89519, 17257, 186877, 2371, 797, 92641, 31013, 563, 2372141, 47521, 1788229, 3571, 12539, 7817, 10993, 96043, 1373, 2153, 7237, 31567, 617, 10789, 4337, 8753, 69383, 491, 47297, 7577, 758617, 3947, 1319, 4787, 3067]

/-- Compact constructors: `d` doubles the window and `b` branches at its lower endpoint. -/
inductive T where
  | u : T
  | l : T
  | w : ℕ → T → T
  | d : T → T
  | b : T → T → T

open T

def chk : T → List ℕ → List ℕ → ℕ → Bool
  | u, X, _, _ => upOk X
  | l, X, _, N => lowOk X N
  | w N' t, X, Y, N => winOk X Y factors N N' && chk t X Y N'
  | d t, X, Y, N => winOk X Y factors N (2 * N - 1) && chk t X Y (2 * N - 1)
  | b t1 t2, X, Y, N => decide (N ∉ X) && chk t1 (N :: X) Y N && chk t2 X (N :: Y) N

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ (t : T) (X Y : List ℕ) (N : ℕ), chk t X Y N = true → St P X Y N → False
  | u, _, _, _, h, hs => up_kill C hs h
  | l, _, _, _, h, hs => low_kill C hs h
  | w N' t, X, Y, N, h, hs => by
    rw [chk, Bool.and_eq_true] at h
    exact sound C t X Y N' h.2 (extend C hs h.1)
  | d t, X, Y, N, h, hs => by
    rw [chk, Bool.and_eq_true] at h
    exact sound C t X Y (2 * N - 1) h.2 (extend C hs h.1)
  | b t1 t2, X, Y, N, h, hs => by
    rw [chk, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hy : N ∈ P
    · exact sound C t1 (N :: X) Y N h.1.2 (incl hs hy h.1.1)
    · exact sound C t2 X (N :: Y) N h.2 (excl hs hy)

set_option maxRecDepth 1000000 in
def certificate : T :=
(b (d (d (w 11 (b (w 19 (b (w 31 (b (w 37 (b u (w 43 (b u (w 61 (b u (w 109 (b u (w 127 (b u (w 151 (b u (d (w 379 (b (d (b (w 991 (b u (d (d (w 3967 (b u (d (w 8191 (b u (d (w
24223 (b (d (w 63487 (b (d (w 131071 (b (d (d l)) (d l)))) (d (w 131071 (b (w 253951 l) (w 253951 l))))))) (w 46933 (b (d (w 131071 l)) (w 63487 (b (d l) (d l))))))))))))))))) (w
991 (b (d (d (d (w 7927 (b (w 8191 (b (d (b (d (d (d l))) (d (d (d l))))) (d (d (d l))))) (w 8191 (b (d (b (d (d l)) (d (d l)))) (d (d l))))))))) (d (d (w 3967 (b (d (b (w 8191 (b
(d l) (d l))) (w 8191 (b (d l) (d l))))) (d l))))))))) (w 439 (b (w 607 (b (w 877 (b u (w 991 (b u (w 1213 (b u (d (w 3511 (b u (w 3967 (b u (d (w 8191 (b (d (b u (w 19423 (b u (w
37633 (b u (w 63487 (b u (d (w 131071 (b (w 253951 (b (w 262111 (b u (w 507901 (b u (w 524287 (b u (w 1048447 (b u (d (w 3596287 (b (w 4194271 (b (w 7192573 (b (w 8126431 (b (w
9943873 (b u (w 16252861 (b u (d (w 33554167 (b u (w 57540583 (b (w 65011447 (b u (d (d (w 260045791 (b u (d (d (w 1272971263 (b (w 2147483647 (b (d (d (d (d (d (w 137437872127
l)))))) (d (d (d (d l)))))) (w 2147483647 (b (d (w 5091844993 (b (d (d l)) (d (d l))))) (d (w 5091844993 (b (d l) (d l)))))))))))))))) (w 65011447 (b (d (d (d (d (w 1272971263 (b
(w 2080366303 (b (w 2147483647 (b (d (d (w 14730389503 l))) (d (d l)))) (w 2147483647 (b (d (d l)) (d (d l)))))) (w 2080366303 (b (w 2147483647 (b (d (w 5091844993 (b (d l) (d
l)))) (d (w 5091844993 l)))) (w 2147483647 (b (d (w 5091844993 (b (d l) (d l)))) (d l))))))))))) (d (d (w 260045791 (b (d (d l)) (d (d l))))))))))))))))) (w 9943873 (b (d (w
32505727 (b (w 33554167 (b u (w 57540583 (b u (d (d (d (d (w 1272815743 l))))))))) (w 33554167 (b (w 57540583 (b u (d (d (d (d (w 1073733343 l))))))) (w 57540583 (b (d (d (d (d
l)))) (d (d (d l)))))))))) (d (w 32505727 (b (w 33554167 (b (w 57540583 (b (d (d l)) (d (d l)))) (w 57540583 (b (d (d l)) (d (d l)))))) (w 33554167 (b (w 57540583 (b (d (d l)) (d
(d l)))) (w 57540583 (b (d l) (d l)))))))))))) (w 8126431 (b (w 9943873 (b (w 16252861 (b u (d (w 33554167 (b (w 65011447 (b (d (d (d (d l)))) (d (d (w 260045791 (b (d l) (d
l))))))) (w 65011447 (b (d (d (d l))) (d (d l))))))))) (w 16252861 (b (d (w 33554167 (b (d (d (d l))) (d (d (d l)))))) (d (w 33554167 (b (w 65011447 (b (d l) (d l))) (w 65011447 (b
(d l) (d l)))))))))) (w 9943873 (b (d (w 32505727 (b (w 33554167 (b (d (d l)) (d (d l)))) (w 33554167 (b (d (d l)) (d l)))))) (d (w 32505727 (b (w 33554167 (b (d l) (d l))) (w
33554167 (b (d l) (d l)))))))))))) (w 7192573 (b (w 8126431 (b (w 9943873 (b (w 16252861 (b (d (w 57540583 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (d (d l)) (d
l)))))) (d (w 57540583 (b (w 65011447 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))) (w 65011447 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))))))))
(w 16252861 (b (d (w 57540583 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l)))))) (d (w 57540583 l)))))) (w 9943873 (b (d (w 32505727 (b (w 57540583 l) (w 57540583
l)))) (d (w 32505727 (b (w 57540583 l) (w 57540583 l)))))))) (w 8126431 (b (w 9943873 (b (w 16252861 (b (d (d l)) (d (d l)))) (w 16252861 (b (d (d l)) (d (d l)))))) (w 9943873 (b
(d (w 32505727 l)) (d (w 32505727 l)))))))))) (w 4194271 (b (w 8126431 (b (w 9943873 (b (w 16252861 (b (d (w 33554167 (b (d l) (d l)))) (d (w 33554167 (b (w 65011447 l) (w 65011447
l)))))) (w 16252861 (b (d (w 33554167 (b (d l) (d l)))) (d l))))) (w 9943873 (b (d (w 32505727 l)) (d (w 32505727 l)))))) (w 8126431 (b (w 9943873 (b (w 16252861 (b (d l) (d l)))
(w 16252861 (b (d l) (d l))))) (w 9943873 (b (d l) (d l)))))))))))))))))) (w 262111 (b (d (b u (w 524287 (b u (w 602143 (b u (d (d (w 3596287 (b (w 4194271 (b (w 7192573 (b (d (d
(w 33554167 (b (w 57540583 (b (d l) (d l))) (w 57540583 l))))) (d (d (w 33554167 (b (d l) (d l))))))) (w 7192573 (b (w 8126401 (b (d (b (d (w 57540583 l)) (d l))) (d (d l)))) (w
8126401 (b (d (b (d l) (d l))) (d (d l)))))))) (w 4194271 (b (d (d (w 27871231 l))) (w 8126401 (b (d l) (d l))))))))))))))) (d (w 524287 (b (w 602143 (b (w 1048447 (b (w 1048573 (b
u (w 2096893 (b u (w 3596287 (b u (w 4194271 (b u (d (d (w 16777183 (b (d (w 67108351 (b (d l) (w 115080337 l)))) (d (w 67108351 l)))))))))))))) (w 1048573 (b (d (w 3596287 (b u (w
4194271 (b u (d (d (d (d l))))))))) (d (w 3596287 (b (w 4194271 (b (w 7192573 (b (d (w 16777183 (b (w 33554167 l) (w 33554167 l)))) (d (w 16777183 (b (w 33554167 l) (w 33554167
l)))))) (w 7192573 (b (d (w 16777183 (b (d l) (d l)))) (d (w 16777183 l)))))) (w 4194271 (b (d (d l)) (d (d l))))))))))) (w 1048447 (b (w 1048573 (b (w 2096893 (b (w 3596287 (b (w
4194271 (b u (w 7192573 (b (w 8126401 (b u (d (d (w 57540583 (b (w 67108351 (b u (d (w 260046847 (b (d (d (w 1272971263 (b (w 2147477503 (b (w 2147483647 (b (d (d l)) (d l))) (w
2147483647 (b (d (d l)) (d l))))) (w 2147477503 (b (w 2147483647 (b (w 2545923103 (b (d l) (d l))) (w 2545923103 (b (d l) (d l))))) (w 2147483647 (b (w 2545923103 (b (d l) (d l)))
(w 2545923103 (b (d l) (d l))))))))))) (w 520029463 (b (d (w 1272971263 (b (w 2147477503 (b (w 2147483647 (b (d l) (d l))) (w 2147483647 (b (d l) (d l))))) (w 2147477503 l)))) (d
(w 1272971263 (b (w 2147477503 l) (w 2147477503 l))))))))))) (w 67108351 (b (d (w 260046847 (b (d (w 536866807 (b (d (w 1272971263 (b (w 2147477503 (b (w 2147483647 (b (d (d l)) (d
l))) (w 2147483647 (b (d l) (d l))))) (w 2147477503 (b (w 2147483647 (b (d l) (d l))) (w 2147483647 (b (d l) (d l)))))))) (d (w 1272971263 (b (w 2147477503 (b (w 2147483647 (b (d
l) (d l))) (w 2147483647 (b (d l) (d l))))) (w 2147477503 l))))))) (w 520029463 (b (w 536866807 (b (d (w 1272971263 (b (w 2147477503 l) (w 2147477503 l)))) (d (w 1272971263 (b (w
2147477503 l) (w 2147477503 l)))))) (w 536866807 (b (d (w 1272971263 (b (w 1783758103 (b l (w 2147477503 l))) (w 1783758103 l)))) (d (w 1272971263 (b (w 1783758103 l) (w 1783758103
l))))))))))) (d (w 260046847 (b (d (d l)) (w 520029463 (b (d l) (d l)))))))))))))) (w 8126401 (b (d (b u (d (d (d (d (d l))))))) (d (d (d (w 67108351 (b (d l) (d l)))))))))))) (w
4194271 (b (d (d (w 27871231 (b (w 33554167 (b (d (d l)) (d (d l)))) (w 33554167 (b (w 66085303 (b (d l) (d l))) (w 66085303 (b l (d l))))))))) (w 8126401 (b (d (b (d (d l)) (d (d
l)))) (d (w 27871231 (b (d l) (d l)))))))))) (w 3596287 (b (w 4194271 (b (w 7192573 (b (d (d (w 33554167 (b (w 57540583 (b (w 65003713 (b (d l) (d l))) (w 65003713 (b l (d l)))))
(w 57540583 (b (w 65003713 l) (w 65003713 l))))))) (d (d (w 33554167 (b (w 65003713 l) (w 65003713 l))))))) (w 7192573 (b (w 8126401 (b (d (b (d (w 57540583 l)) (d (w 57540583
l)))) (d (d l)))) (w 8126401 (b (d (b (d l) (d l))) (d (d l)))))))) (w 4194271 (b (d (d (w 27871231 l))) (w 8126401 (b (d (b (d l) (d l))) (d (w 27871231 l)))))))))) (w 2096893 (b
(w 3596287 (b (w 4194271 (b (w 7192573 (b (d (w 16777183 (b (w 33554167 l) (w 32505793 l)))) (d (w 16777183 (b (w 33554167 l) (w 32505793 l)))))) (w 7192573 (b (w 8126401 (b (d (b
(w 16777183 (b (d l) (d l))) (w 16777183 l))) (d (w 16777183 l)))) (w 8126401 (b (d l) (d l))))))) (w 4194271 (b (d (d l)) (w 8126401 (b (d l) (d l))))))) (w 3596287 (b (w 4194271
(b (w 7192573 (b (d l) (d l))) (w 7192573 (b (w 8126401 (b (d l) (d l))) (w 8126401 (b (d l) (d l))))))) (w 4194271 (b (d (d l)) (w 8126401 (b l (d l))))))))))) (w 1048573 (b (d (w
3596287 (b (w 4194271 (b (w 7192573 (b (w 9943873 (b (d l) (d l))) (w 9943873 (b (d l) (d l))))) (w 7192573 (b (w 8126401 (b (w 9943873 (b l (w 16252801 l))) (w 9943873 (b (d l) (d
l))))) (w 8126401 (b (w 9943873 l) (w 9943873 (b l (d l))))))))) (w 4194271 (b (d (w 9943873 l)) (w 8126401 (b l (w 9943873 l)))))))) (d (w 3596287 (b (w 4194271 (b (w 7192573 l)
(w 7192573 l))) (w 4194271 (b (d l) (w 8126401 l)))))))))))) (w 602143 (b (w 1048447 (b (d (b (w 3596287 (b (w 4194271 (b (w 7192573 (b (d l) (d l))) (w 7192573 (b (d l) (d l)))))
(w 4194271 (b (d (d l)) (d l))))) (w 3596287 (b (w 4194271 (b (w 7192573 (b (d l) (d l))) (w 7192573 l))) (w 4194271 (b (d l) (d l))))))) (d (w 3596287 (b (w 4194271 (b (w 7192573
l) (w 7192573 l))) (w 4194271 l)))))) (w 1048447 (b (d (b (w 3596287 (b (w 4194271 (b (w 7192573 l) (w 7192573 l))) (w 4194271 (b (d l) (w 8126401 l))))) (w 3596287 (b (w 4194271
l) (w 4194271 l))))) (d (w 3596287 l))))))))))))) (w 253951 (b (w 262111 (b (w 507901 (b (w 524221 (b (w 524287 (b u (d (d (w 3596287 (b (d (b (d (d (d l))) (d (d l)))) (d (d (d
l))))))))) (w 524287 (b (d (b u (d (w 3596287 (b (d (b (d (w 16777183 (b (d (w 57540583 l)) (d (w 57540583 l))))) (d (w 16777183 (b (d (d l)) (d l)))))) (d (d (w 16777183 (b (d l)
(d l)))))))))) (d (d (w 3596287 (b (d l) (d l))))))))) (w 524221 (b (w 524287 (b (d (b u (d (w 3596287 (b (d (b (w 8126431 (b (d (b (w 16777183 (b (d (w 57540583 (b (d (d l)) (d
l)))) (d (w 57540583 (b (d l) (d l)))))) (w 16777183 (b (d (w 57540583 (b (w 65011447 (b (d l) (d l))) (w 65011447 (b (d l) (d l)))))) (d (w 57540583 l)))))) (d (w 16777183 (b (w
32505727 (b (w 57540583 l) (w 57540583 l))) (w 32505727 (b (w 57540583 l) (w 57540583 l)))))))) (w 8126431 (b (d (b (w 16777183 (b (d (d l)) (d (d l)))) (w 16777183 (b (d (w
65011447 l)) (d (w 65011447 l)))))) (d (w 16777183 (b (w 32505727 l) (w 32505727 l)))))))) (d (w 8126431 (b (d (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l))))) (d (w
16777183 (b (w 32505727 l) (w 32505727 l)))))))))))) (d (d (w 3596287 (b (d l) (d l))))))) (w 524287 (b (d (b (d (w 3596287 (b (d (b (w 8126431 (b (d l) (d l))) (w 8126431 (b (d l)
(d l))))) (d (w 8126431 l))))) (d (w 3596287 (b (d l) (d l)))))) (d (d (w 3596287 l))))))))) (w 507901 (b (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (w 3596287 (b (d (b
(d l) (d l))) (d l))) (w 3596287 (b (d l) (d l))))) (w 2096893 (b (w 3596287 (b (d l) (d l))) (w 3596287 (b (d l) (d l))))))) (w 1048573 (b (d (w 3596287 (b (d l) (d l)))) (d (w
3596287 l)))))) (w 1048447 (b (d (b (w 3596287 l) (w 3596287 l))) (d l))))) (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (w 3596287 l) (w 3596287 l))) (w 2096893 (b (w
3596287 l) (w 3596287 l))))) (w 1048573 (b (d (w 3596287 l)) (d (w 3596287 l)))))) (w 1048447 (b (d l) (d l))))))))) (w 262111 (b (d (b (w 524287 (b (w 602143 (b (w 1048573 (b (d
(w 3596287 (b (d l) (d l)))) (d (w 3596287 (b (d l) (d l)))))) (w 1048573 (b (d (w 3596287 (b (d l) (d l)))) (d (w 3596287 l)))))) (w 602143 (b (d (d l)) (d (d l)))))) (w 524287 (b
(w 602143 (b (w 1048573 (b (d (w 3596287 l)) (d (w 3596287 l)))) (w 1048573 (b (d (w 3596287 l)) (d (w 3596287 l)))))) (w 602143 (b (d (d l)) (d (d l)))))))) (d (w 524287 (b (w
602143 (b (w 1048447 (b (w 1048573 (b (w 2096893 l) (w 2096893 l))) (w 1048573 (b (d l) (d l))))) (w 1048447 (b (w 1048573 (b (w 2096893 l) (w 2096893 l))) (w 1048573 (b (d l) (d
l))))))) (w 602143 (b (w 1048447 l) (w 1048447 l))))))))))))))))))))) (d (w 19423 (b (d (w 63487 (b (d (w 131071 (b (w 155383 (b (d l) (d l))) (w 155383 l)))) (d l)))) (w 37633 (b
(d l) (w 63487 (b (d l) (d l)))))))))))))))))))))) (w 877 (b (w 991 (b u (w 1753 (b (d (w 3967 (b u (d (w 8191 (b u (d (d (w 63487 (b (d (w 131071 (b (d l) (d l)))) (w 75391 (b (w
131071 (b (d l) (d l))) (w 131071 (b (w 253951 l) (w 253951 l))))))))))))))) (d (w 3967 (b (d (b (w 8191 (b (d (b (d (w 63463 (b (d (w 131071 (b (w 133303 (b (d l) (d l))) (w
133303 (b (d l) (d l)))))) (d (w 131071 (b (w 133303 (b (d l) (d l))) (w 133303 (b (d l) (d l))))))))) (d (w 63463 (b (d l) (d l)))))) (d (d (w 63463 l))))) (w 8191 (b (d (b (d (d
l)) (d (d l)))) (d (d l)))))) (d (w 8191 (b (d (b (d l) (d l))) (d l))))))))))) (w 991 (b (d (w 3511 (b (d (w 7927 (b (w 8191 (b (d (b (w 28087 (b (d (d l)) (d (d l)))) (w 28087 (b
(d (d l)) (d l))))) (d (w 28087 l)))) (w 8191 (b (d (b (w 28087 (b (w 37657 (b (d l) (d l))) (w 37657 (b l (d l))))) (w 28087 (b (w 37657 l) (w 37657 l))))) (d (w 28087 l))))))) (d
(w 7927 (b (w 8191 (b (d (b (d l) (d l))) (d l))) (w 8191 (b (d (b (d l) (d l))) (d l))))))))) (d (w 3511 (b (w 3967 (b (d (b (w 8191 (b (d l) (d l))) (w 8191 l))) (d l))) (w 3967
(b (d l) (d l)))))))))))) (w 607 (b (w 619 (b (w 1213 (b u (w 1237 (b u (d (d (w 4951 (b (w 8191 (b (w 9901 (b (w 16381 (b (w 19423 (b (w 19801 (b (d (d l)) (d (d l)))) (w 19801 (b
(d (d l)) (d l))))) (w 19423 (b (w 19801 (b (d (d l)) (d l))) (w 19801 (b (d l) (d l))))))) (w 16381 (b (w 19423 (b (d l) (d l))) (w 19423 (b (d l) (d l))))))) (w 9901 (b (w 19423
(b (w 19801 (b (d l) (d l))) (w 19801 (b (d l) (d l))))) (w 19423 l))))) (w 8191 (b (d (b (w 19423 (b (d l) (d l))) (w 19423 l))) (d l))))))))))) (w 991 (b (w 1213 (b (w 1279 (b u
(w 1759 (b (d (b u (d (w 7927 (b u (w 8191 (b u (w 14071 (b u (d (d (d (w 131071 (b (d (d (w 524287 (b u (w 900607 (b (d (b u (w 2029567 (b u (d (w 4194271 (b u (d (d (w 28819423
(b (d (w 67108351 (b u (d (w 153866623 (b u (d (d (w 635961343 (b (d (w 2147483647 (b (d (d (d (d l)))) (d (d (d l)))))) (d (w 2147483647 (b (d (d l)) (d (d l))))))))))))))) (d (w
67108351 (b (d (w 153866623 (b (d (w 536866807 (b (d l) (d l)))) (d (w 536866807 l))))) (d (w 153866623 (b (d (d l)) (d (d l))))))))))))))))))) (d (w 2029567 (b (d (w 4194271 (b (d
(d (d l))) (d (d (d l)))))) (w 3486337 (b (w 4194271 (b (d (d l)) (d (d l)))) (w 4194271 (b (d (d l)) (d (d l))))))))))))))) (d (d (w 524287 (b (w 900607 (b (w 1048573 (b (w
1801213 (b (w 2029567 (b (d l) (d l))) (w 2029567 (b (d l) (d l))))) (w 1801213 (b (w 2029567 (b (d l) (d l))) (w 2029567 (b (d l) (d l))))))) (w 1048573 (b (w 2029567 l) (w
2029567 l))))) (w 900607 (b (d l) (d l))))))))))))))))))))) (d (w 5119 (b (w 7927 (b (w 8191 (b (d (b (d (d (d (w 131071 (b (d l) (d l)))))) (d (d (d l))))) (d (d (d l))))) (w 8191
(b (d (b (d (d (d l))) (d (d l)))) (d (d l)))))) (w 7039 (b (w 7927 (b (w 8191 (b (d (b (d (w 56311 (b (d l) (d l)))) (d (w 56311 (b (d l) (d l)))))) (d (d l)))) (w 8191 (b (d (b
(d (w 56311 l)) (d (w 56311 l)))) (d (d l)))))) (w 7927 (b (w 8191 (b (d (b (w 20479 (b (d (d l)) (d (d l)))) (w 20479 (b (d (d l)) (d (d l)))))) (d (w 20479 (b (d l) (d l)))))) (w
8191 (b (d (b (w 19819 (b (d l) (w 20479 (b (d l) (d l))))) (w 19819 (b (d l) (w 20479 (b (d l) (d l))))))) (d (w 19819 (b l (w 20479 (b (d l) (d l))))))))))))))))))) (w 1279 (b (d
(b (d (b (w 7927 (b u (w 8191 (b u (d (w 19423 (b u (d (w 40903 (b (d (w 131071 (b (d (w 427327 (b u (w 524287 (b u (d (w 1799731 (b (w 2029567 (b u (d (w 4194271 (b (d (d (d (w
33554167 (b (d (d l)) (d l)))))) (d (d (d l)))))))) (w 2029567 (b (d (w 4194271 (b (d (d (w 27348991 (b (w 33554167 (b (w 64946143 l) (w 64946143 l))) (w 33554167 (b (w 64946143 l)
(w 64946143 l))))))) (d (d (w 27348991 (b l (d l)))))))) (d (w 4194271 (b (d (d (w 27348991 l))) (d (d l))))))))))))))) (d (w 427327 (b (w 524287 (b (d (b (w 2029567 (b (d (d l))
(d l))) (w 2029567 (b (d l) (d l))))) (d (w 2029567 l)))) (w 524287 (b (d (b (w 1799731 (b (w 2029567 (b (d l) (d l))) (w 2029567 (b (d l) (d l))))) (w 1799731 (b (w 2029567 l) (w
2029567 (b (d l) (d l))))))) (d (w 1799731 l)))))))))) (d (w 131071 (b (d (w 427327 (b (w 524287 l) (w 524287 (b (d l) (d l)))))) (d (w 427327 l))))))))))))))) (w 7927 (b (w 8191
(b u (d (w 19423 (b (d (d (w 112507 (b (w 131071 (b (w 155383 (b (d (w 524287 l)) (d (w 524287 l)))) (w 155383 (b (d l) (d l))))) (w 131071 (b (w 155383 (b (d (w 524287 l)) (d (w
524287 l)))) (w 155383 (b (d l) (d l))))))))) (d (d (w 112507 (b l (w 131071 l)))))))))) (w 8191 (b (d (b (w 19423 (b u (d (d (w 112507 (b (w 131071 (b (d (d l)) (d (d l)))) (w
131071 (b (d (w 427327 l)) (d (w 427327 l)))))))))) (w 19423 (b (d (d (w 112507 (b (w 131071 (b (w 155383 (b (w 262111 (b (d l) (d l))) (w 262111 (b (d l) (d l))))) (w 155383 (b (w
262111 (b (d l) (d l))) (w 262111 l))))) (w 131071 (b (w 155383 (b (w 262111 (b (d l) (d l))) (w 262111 (b (d l) (d l))))) (w 155383 (b (w 262111 (b (d l) (d l))) (w 262111
l))))))))) (d (d (w 112507 (b (w 131071 l) (w 131071 (b (w 262111 l) (w 262111 l))))))))))) (d (w 19423 (b (d (d l)) (d (d l))))))))))) (d (w 7927 (b (w 8191 (b (d (b (w 19423 (b
(d (w 40927 (b (d l) (d l)))) (d (w 40927 (b (d l) (d l)))))) (w 19423 (b (d (w 40927 (b (d l) (d l)))) (d l))))) (d (w 19423 (b (d l) (d l)))))) (w 8191 (b (d (b (w 19423 (b (d l)
(d l))) (w 19423 (b (d l) (d l))))) (d (w 19423 l))))))))) (w 1759 (b (d (b (d (w 7927 (b (w 8191 (b (d (b (w 19423 (b (d (d l)) (d (d l)))) (w 19423 (b (d (d l)) (d (d l)))))) (d
(w 19423 (b (d l) (d l)))))) (w 8191 (b (d (b (w 19423 (b (d l) (d l))) (w 19423 (b (d l) (d l))))) (d (w 19423 l))))))) (d (w 7927 (b (w 8191 (b (w 14071 (b (w 16381 (b (w 19423
(b (d l) (d l))) (w 19423 (b (d l) (d l))))) (w 16381 (b (w 19423 (b (d l) (d l))) (w 19423 (b (d l) (d l))))))) (w 14071 (b (w 19423 l) (w 19423 l))))) (w 8191 (b (w 14071 (b (w
16381 (b (w 19423 (b (d l) (d l))) (w 19423 l))) (w 16381 (b (w 19423 l) (w 19423 l))))) (w 14071 l)))))))) (d (w 5119 (b (w 7927 (b (w 8191 (b (d l) (d l))) (w 8191 (b (d l) (d
l))))) (w 7039 (b (w 7927 (b (w 8191 (b (d l) (d l))) (w 8191 l))) (w 7927 (b (w 8191 (b (d l) (d l))) (w 8191 (b (d l) (d l)))))))))))))))) (w 1213 (b (w 1279 (b (d (b (w 3967 (b
(w 5113 (b u (w 7933 (b (w 8191 (b u (d (d (w 63463 (b (w 112507 (b (w 131071 (b (d (d (w 524287 (b (d (b u (d (w 4194271 (b (d (d (w 16777183 (b (w 33554167 l) (w 33554167 l)))))
(d (d l))))))) (d (d (w 4194271 (b (d l) (d l))))))))) (d (d (w 524287 (b (d (b (d l) (d l))) (d l))))))) (w 131071 (b (d (d (w 524287 (b (d (b (d l) (d l))) (d (d l)))))) (d (d (w
524287 (b (d l) (d l))))))))) (w 112507 (b (w 131071 (b (d (d (w 524287 (b (w 1015423 l) (w 1015423 l))))) (d (d l)))) (w 131071 (b (d (w 349051 (b (w 524287 l) (w 524287 l)))) (d
(w 349051 l)))))))))))) (w 8191 (b (d (b u (d (d (w 112507 (b (w 126943 (b (w 131071 (b (w 262111 (b (d (b (w 524287 (b (d (b (d (w 4194271 l)) (d (w 4194271 l)))) (d (d l)))) (w
524287 (b (d (b (d l) (d l))) (d (d l)))))) (d (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 l) (w 2096893 l))) (w 1048573 (b (d l) (d l))))) (w 1048447 l)))))) (w 262111 (b
(d (b (w 524287 (b (d l) (d l))) (w 524287 (b (d l) (d l))))) (d (w 524287 (b (w 1048447 l) (w 1048447 l)))))))) (w 131071 (b (w 262111 (b (d (b (w 524287 (b (d (b (w 2031103 l) (w
2031103 l))) (d l))) (w 524287 (b (d l) (d l))))) (d (w 524287 (b (w 1048447 l) (w 1048447 l)))))) (w 262111 (b (d l) (d l))))))) (w 126943 (b (w 131071 (b (w 262111 (b (d (b (w
524287 (b (d (b (d l) (d l))) (d l))) (w 524287 (b (d l) (d l))))) (d (w 524287 (b (w 1048447 l) (w 1048447 l)))))) (w 262111 (b (d l) (d l))))) (w 131071 (b (w 262111 (b (d (b (w
524287 (b (d l) (d l))) (w 524287 (b (d l) (d l))))) (d l))) (w 262111 (b (d l) (d l))))))))))))) (d (d (d (w 112507 l)))))))))) (w 5113 (b (w 8191 (b (d (b (d (w 40903 (b (w 63487
(b u (d (w 131071 (b (w 253951 (b u (w 300823 (b u (w 349183 (b u (w 524287 (b (w 720763 (b u (w 1048573 (b u (w 1654531 (b u (w 1799731 (b u (d (w 4194271 (b (w 4813183 (b (d (w
16777183 (b u (w 33548287 (b u (w 33554167 (b u (w 38505463 (b u (d (d (d (d (w 738197503 (b (d l) (w 1476392191 l)))))))))))))))) (w 5586943 (b (d (w 16777183 (b u (w 33548287 (b
(w 33554167 (b u (d (d (d (d (w 635961343 (b (d l) (d l))))))))) (w 33554167 (b (d (d (d (d (w 635961343 (b (w 1073733343 l) (w 1073733343 l))))))) (d (d (d (d l))))))))))) (w
6618127 (b (d (w 16777183 (b (w 33548287 (b u (w 33554167 (b u (d (d (d (d (d l))))))))) (w 33548287 (b (w 33554167 (b (d (d (d (d (d l))))) (d (d (d (d l)))))) (w 33554167 (b (d
(d (d (d l)))) (d (d (d l)))))))))) (d (w 13663231 (b (w 16249951 (b (w 16777183 (b (w 33554167 (b (d (d (d (d (d (w 1073733343 (b (d (w 2147483647 (b u (d (w 8319974911 (b (d (d
(d (d (d l))))) (d (d (w 33279899647 (b (d (d l)) (d (d l)))))))))))) (d (w 2147483647 (b (d (w 8319974911 (b (d (d l)) (d (d l))))) (d (w 8319974911 (b (d l) (d l)))))))))))))) (d
(d (d (d l)))))) (w 33554167 (b (d (d (d l))) (d (d (d l))))))) (w 16777183 (b (w 33548287 (b (w 33554167 (b (d (d (w 162303103 (b (d (d l)) (w 260046847 (b (d (d l)) (d l)))))))
(d (d (w 162303103 (b (d l) (w 260046847 l))))))) (w 33554167 (b (d (d (w 162303103 (b (d l) (w 260046847 l))))) (d (d (w 162303103 (b l (w 260046847 l))))))))) (w 32505793 (b (w
33548287 (b (w 33554167 (b (d (d (d l))) (d (d (d l))))) (w 33554167 (b (d (d (d l))) (d (d l)))))) (w 33548287 (b (w 33554167 (b (d (d (w 162303103 (b l (w 260046847 l))))) (d (d
l)))) (w 33554167 (b (d (d l)) (d (d l)))))))))))) (w 16249951 (b (w 16777183 (b (w 33554167 (b (d (d (d l))) (d (d (d l))))) (w 33554167 (b (d (d l)) (d (d l)))))) (w 16777183 (b
(w 33548287 (b (w 33554167 (b (w 55791691 (b (d (d l)) (w 89391103 (b (d l) (w 105890047 (b (d l) (w 162303103 (b l (w 260046847 l))))))))) (w 55791691 (b (d (d l)) (w 89391103 (b
(d l) (w 105890047 (b (d l) (w 162303103 l))))))))) (w 33554167 (b (w 55791691 (b (d (d l)) (w 89391103 (b (d l) (w 105890047 (b (d l) (w 162303103 l))))))) (w 55791691 (b (d l) (w
89391103 (b (d l) (w 105890047 (b l (w 162303103 l))))))))))) (w 32505793 (b (w 33548287 (b (w 33554167 (b (d (d l)) (d (d l)))) (w 33554167 (b (d (d l)) (d (d l)))))) (w 33548287
(b (w 33554167 (b (w 55791691 (b (d l) (w 89391103 (b (d l) (w 105890047 (b l (w 162303103 l))))))) (w 55791691 (b (d l) (w 89391103 (b l (w 105890047 l))))))) (w 33554167 (b (w
55791691 (b (d l) (w 89391103 (b l (w 105890047 l))))) (w 55791691 (b (d l) (w 89391103 l)))))))))))))))))))))) (w 4813183 (b (d (w 16777183 (b (w 33548287 (b (w 38505463 (b (w
67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))) (w 38505463 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))))) (w 33548287 (b (w 38505463 (b (w 67108351 (b
(d l) (d l))) (w 67108351 (b (d l) (d l))))) (w 38505463 (b (w 67108351 (b (d l) (d l))) (w 67108351 l)))))))) (w 5586943 (b (d (w 16777183 (b (w 33548287 (b (d (w 67108351 (b (d
l) (d l)))) (d (w 67108351 (b (d l) (d l)))))) (w 33548287 (b (d l) (d l)))))) (w 6618127 (b (d (w 16777183 (b (w 33548287 (b (d l) (d l))) (w 33548287 (b (d l) (d l)))))) (w
8126401 (b (w 13663231 (b (w 16252801 (b (w 16777183 (b (w 33548287 (b (d (d l)) (d (d l)))) (w 33548287 (b (d (d l)) (d (d l)))))) (w 16777183 (b (w 33548287 (b (d (d l)) (d (d
l)))) (w 33548287 (b (d l) (d l))))))) (w 16252801 (b (w 16777183 (b (w 33548287 (b (d (d l)) (d (d l)))) (w 33548287 (b (d l) (d l))))) (w 16777183 (b (w 33548287 (b (d l) (d l)))
(w 33548287 (b (d l) (d l))))))))) (w 13663231 (b (w 16249951 (b (w 16777183 (b (d (w 67108351 l)) (d (w 67108351 l)))) (w 16777183 (b (w 33548287 (b (d l) (d l))) (w 32505793 (b
(w 33548287 (b (d l) (d l))) (w 33548287 (b (d l) (d l))))))))) (w 16249951 (b (w 16777183 (b (d (w 67108351 l)) (d (w 67108351 l)))) (w 16777183 (b (w 33548287 (b (w 55791691 l)
(w 55791691 l))) (w 32505793 (b (w 33548287 (b (d l) (d l))) (w 33548287 (b (w 55791691 l) (w 55791691 l)))))))))))))))))))))))))))))) (w 720763 (b (d (d (w 4194271 (b (w 4813183
(b (d (d (w 33554167 l))) (d (d l)))) (w 4813183 (b (d (d l)) (w 8126401 (b (d l) (d l))))))))) (d (w 1654531 (b (d (w 4194271 (b (d l) (d l)))) (w 1799731 (b (d (w 4194271 (b (w
4813183 (b (d l) (d l))) (w 4813183 (b (d l) (w 8126401 l)))))) (d (w 4194271 (b (w 4813183 (b (d l) (w 5586943 (b (d l) (w 6618127 (b l (d l))))))) (w 4813183 (b (d l) (w 5586943
(b (d l) (w 6618127 (b l (w 8126401 l))))))))))))))))))))))))) (w 253951 (b (d (b (w 524287 (b (w 720763 (b (w 1048573 (b u (d (d (d (d (w 16777183 (b (d l) (d l))))))))) (w
1048573 (b (w 1799731 (b (d (d (d (d l)))) (d (d (w 13663231 l))))) (w 1799731 (b (d (d (d l))) (d (d (w 13663231 l))))))))) (w 720763 (b (d (d (d l))) (d (w 1799731 (b (d l) (d
l)))))))) (w 524287 (b (w 720763 (b (w 1048573 (b (d (d (w 8126431 l))) (d (d (w 8126431 l))))) (w 1048573 (b (w 1799731 (b (d (d l)) (d (d l)))) (w 1799731 (b (d (d l)) (d (d
l)))))))) (w 720763 (b (d (d l)) (d (w 1799731 (b (d l) (d l)))))))))) (w 300823 (b (w 524287 (b (w 720763 (b (w 1048573 (b (d (w 2406583 (b (d (d l)) (d (d l))))) (d (w 2406583 (b
(d l) (d l)))))) (w 1048573 (b (w 1799731 (b (w 2406583 (b (d l) (d l))) (w 2406583 (b (d l) (d l))))) (w 1799731 (b (w 2406583 (b (d l) (d l))) (w 2406583 (b (d l) (d l)))))))))
(w 720763 (b (d (w 2406583 l)) (d (w 1799731 l)))))) (w 349183 (b (w 524287 (b (d (b (d (d l)) (d (d l)))) (d (d l)))) (w 524287 (b (w 720763 (b (w 1048573 (b (d (d l)) (d l))) (w
1048573 (b (w 1654531 (b (d l) (w 1799731 (b (d l) (d l))))) (w 1654531 (b l (w 1799731 (b (d l) (d l))))))))) (w 720763 (b (d l) (d l)))))))))))))))) (w 63487 (b (d (w 131071 (b
(d (d (w 524287 (b (w 720763 (b (w 1048573 (b (d (w 4194271 l)) (d l))) (w 1048573 (b (d (w 4194271 l)) (d l))))) (w 720763 (b (d (d l)) (d (d l)))))))) (d (d (w 524287 (b (w
720763 (b (w 1048573 l) (w 1048573 l))) (w 720763 (b l (d l)))))))))) (d (w 131071 (b (w 253951 (b (d (b (w 524287 (b (w 720763 (b (w 1048573 l) (w 1048573 l))) (w 720763 (b l (d
l))))) (w 524287 (b (w 720763 (b (w 1048573 l) (w 1048573 l))) (w 720763 l))))) (w 300823 (b (w 524287 (b (w 720763 (b l (w 1048573 l))) (w 720763 l))) (w 349183 (b (w 524287 (b (d
l) (d l))) (w 524287 (b (w 720763 (b l (w 1048573 l))) (w 720763 l))))))))) (w 253951 (b (d l) (w 300823 (b (w 524287 l) (w 349183 (b (w 524287 l) (w 524287 l))))))))))))))) (d (w
40903 (b (w 63487 (b (d (w 131071 (b (w 262111 (b (d l) (d l))) (w 262111 l)))) (d (w 131071 (b (w 253951 l) (w 253951 l)))))) (w 63487 (b (d (w 131071 (b (w 262111 l) (w 262111
l)))) (d (w 131071 (b (w 253951 l) (w 253951 l))))))))))) (d (d (w 40903 (b (w 63487 l) (w 63487 l))))))) (w 8191 (b (d (b (d (w 63487 l)) (d (w 63487 l)))) (d (d l)))))))) (w 3967
(b (d (b (w 8191 (b (d (b (d (w 40927 (b (w 63463 (b (w 81853 l) (w 81853 l))) (w 63463 l)))) (d (w 40927 (b (w 63463 l) (w 63463 l)))))) (d (d l)))) (w 8191 (b (d (b (d (w 40927
l)) (d l))) (d (d l)))))) (d (w 8191 (b (d (b (d l) (d l))) (d l)))))))) (w 1759 (b (d (b (w 3967 (b (d (b (w 8191 (b (d (b (d (w 63463 (b (w 112543 l) (w 112543 l)))) (d (w 63463
l)))) (d (d l)))) (w 8191 (b (d (b (d (d l)) (d (d l)))) (d (d l)))))) (d (w 8191 (b (d (b (d l) (d l))) (d l)))))) (w 3967 (b (d (b (w 8191 (b (w 14071 (b (w 16381 (b (d l) (d
l))) (w 16381 (b (d l) (d l))))) (w 14071 (b (d l) (d l))))) (w 8191 (b (w 14071 (b (w 16381 (b (d l) (d l))) (w 16381 (b (d l) (d l))))) (w 14071 l))))) (d (w 8191 (b (w 14071 l)
(w 14071 l)))))))) (d (w 3967 (b (w 5119 (b (w 7933 (b (w 8191 (b (d l) (d l))) (w 8191 (b (d l) (d l))))) (w 7039 (b (w 7933 (b (w 8191 (b (d l) (d l))) (w 8191 (b (d l) (d l)))))
(w 7933 (b (w 8191 (b (d l) (d l))) (w 8191 (b (d l) (d l))))))))) (w 5119 (b (w 8191 (b (d l) (d l))) (w 7039 (b l (w 8191 l)))))))))))) (w 1279 (b (d (b (w 3967 (b (w 5113 (b (w
7933 (b (w 8191 (b (d (b (w 19423 (b (d l) (d l))) (w 19423 (b (d l) (d l))))) (d (w 19423 l)))) (w 8191 (b (d (b (w 19423 (b (d l) (d l))) (w 19423 (b (d l) (d l))))) (d l))))) (w
7933 (b (w 8191 (b (d (b (w 19423 (b (d l) (d l))) (w 19423 l))) (d l))) (w 8191 (b (d l) (d l))))))) (w 5113 (b (w 8191 (b (d l) (d l))) (w 8191 (b (d l) (d l))))))) (w 3967 (b (d
(b (w 8191 (b (d l) (d l))) (w 8191 (b (d l) (d l))))) (d l))))) (w 1759 (b (d (b (w 3967 (b (d l) (d l))) (w 3967 (b (d l) (d l))))) (d (w 3967 (b (w 5119 (b (w 7933 l) (w 7039
l))) (w 5119 l)))))))))))))) (w 619 (b (d (b (d (b (w 3343 (b (d (w 8191 (b (d l) (d l)))) (d (w 8191 l)))) (w 3343 (b (d l) (d l))))) (d (w 3343 (b (w 4951 l) (w 4951 l)))))) (w
991 (b (w 1279 (b (d (b (w 3343 (b (w 5113 (b (w 7927 l) (w 7927 l))) (w 5113 (b (w 7927 l) (w 7927 l))))) (w 3343 (b (d l) (d l))))) (w 1759 (b (d (b (d l) (d l))) (w 2089 (b (d
l) (w 3343 (b (w 5119 l) (w 5119 l))))))))) (w 1279 (b (d (b (w 3343 (b (w 3967 l) (w 3967 (b (w 5113 l) (w 5113 l))))) (w 3343 (b (w 3967 l) (w 3967 l))))) (w 1759 (b (d l) (w
2089 (b (w 3967 l) (w 3343 l)))))))))))))))))))))))))))))) (w 37 (b (w 43 (b u (w 73 (b u (w 109 (b (w 127 (b u (d (d (d (d (d (d (w 8191 (b u (d (d (w 55807 (b u (d (w 131071 (b u
(d (w 516223 (b (w 524287 (b u (d (d (d l))))) (w 524287 (b (d (b (d (d (d (d l)))) (d (d (d l))))) (d (d (d l))))))))))))))))))))))))) (w 127 (b (d (w 439 (b u (w 739 (b u (w 1279
(b (w 1627 (b u (w 2557 (b (d (b u (w 8191 (b u (w 9397 (b (d (b u (d (d (w 112507 (b (w 131071 (b u (d (d (w 524287 (b (d (b (d (d l)) (d (d l)))) (d (d l)))))))) (w 131071 (b (d
(d (w 524287 (b (d (b (d (w 4194271 l)) (d (w 4194271 l)))) (d (d l)))))) (d (d (w 524287 (b (d l) (d l))))))))))))) (d (d (w 37591 (b (d (b (w 112507 (b l (w 131071 l))) (w 112507
l))) (d (w 112507 l)))))))))))) (d (w 8191 (b (w 9397 (b (w 16381 (b (w 18793 (b (d (w 40927 (b (d (b (w 131071 l) (w 131071 l))) (d l)))) (d (w 40927 (b (d l) (d l)))))) (w 18793
(b (d (w 40927 (b (d l) (d l)))) (d (w 40927 (b (d l) (d l)))))))) (w 16381 (b (d (w 37591 (b (w 40927 l) (w 40927 (b (d l) (d l)))))) (d (w 37591 l)))))) (w 9397 (b (d (b (d l) (d
l))) (d (d l))))))))))) (w 1627 (b (w 2539 (b (w 3253 (b u (w 5077 (b (w 8191 (b u (d (d (d (d l)))))) (w 8191 (b (d (b (d (d (d l))) (d (d l)))) (d (d l)))))))) (w 3253 (b (w 5119
(b (w 8191 (b (d (b u (d (d (d (w 131071 (b (w 262111 (b (d l) (d l))) (w 262111 l)))))))) (d (d (d l))))) (w 8191 (b (w 10159 (b (w 16381 (b (d (d (d l))) (d (d (d l))))) (w 16381
(b (w 20479 (b (d (d (w 131071 l))) (w 40639 (b (d l) (d l))))) (w 20479 (b (d (d l)) (w 40639 (b (d l) (d l))))))))) (w 10159 (b (d (d l)) (d (w 20479 (b (d l) (w 40639
l)))))))))) (w 5119 (b (w 8191 (b (d (b (d (d l)) (d (d l)))) (d (d l)))) (w 8191 (b (w 10159 (b (w 16381 (b (d l) (d l))) (w 16381 (b (w 20479 (b (d l) (w 40639 l))) (w 20479 (b
(d l) (w 40639 l))))))) (w 10159 (b (d l) (d l))))))))))) (w 1759 (b (d (b (d (w 8191 (b (w 9397 (b (w 16381 (b (w 18793 (b (d (d (w 112543 l))) (d (d l)))) (w 18793 (b (d (d l))
(d (d l)))))) (w 16381 (b (d (w 37591 (b (d l) (d l)))) (d (w 37591 (b l (d l)))))))) (w 9397 (b (d (b (d l) (d l))) (d (d l))))))) (d (w 8191 (b (w 9397 (b (w 14071 (b (w 16381 (b
(w 18793 (b (d l) (d l))) (w 18793 (b (d l) (d l))))) (w 16381 (b (w 18793 (b (d l) (d l))) (w 18793 (b (d l) (d l))))))) (w 14071 (b (w 16381 (b (d l) (d l))) (w 16381 (b (d l) (d
l))))))) (w 9397 (b (w 14071 l) (w 14071 l)))))))) (w 2539 (b (d (b (w 8191 (b (d (b (d l) (d l))) (d l))) (w 8191 (b (d l) (d l))))) (d (w 5119 (b (w 8191 (b (w 9397 (b (w 16381
l) (w 16381 l))) (w 9397 (b (d l) (d l))))) (w 7039 (b (w 8191 (b (w 9397 (b (w 16381 l) (w 16381 l))) (w 9397 l))) (w 8191 (b (w 9397 (b (w 16381 l) (w 10159 (b (w 16381 l) (w
11839 (b l (w 16381 l))))))) (w 9397 l))))))))))))))))))))) (d (w 439 (b (d (b (d l) (d l))) (w 739 (b (d l) (w 1279 l)))))))))))))) (w 43 (b (d (w 127 (b (w 151 (b u (d (w 379 (b
(d (b (d (d (w 5503 (b (w 8191 (b (d (b (w 24223 l) (w 24223 l))) (d l))) (w 8191 (b (d l) (d l))))))) (d (d (w 5503 l))))) (w 607 (b (w 859 (b (w 1213 (b (d (d (w 6871 (b (w 8191
(b (d l) (d l))) (w 8191 l))))) (d (d l)))) (w 1213 (b (w 1279 (b (d (b (d (b (w 5503 (b (w 8191 (b (d (b (d l) (d l))) (d l))) (w 8191 (b (d l) (d l))))) (w 5503 (b (w 8191 (b (d
l) (d l))) (w 8191 (b (d l) (d l))))))) (d (w 5503 (b (w 8191 l) (w 8191 l)))))) (w 2539 (b (d l) (d l))))) (w 1279 (b (d (b (d (b (w 5503 (b (w 8191 l) (w 8191 l))) (w 5503 (b (w
8191 l) (w 8191 l))))) (d l))) (w 2539 (b (d l) (d l))))))))) (w 859 (b (d (d l)) (w 1279 (b (d (b (d l) (d l))) (w 2539 l)))))))))))) (w 151 (b (d (d (w 859 (b (d l) (w 1279 (b (d
l) (d l))))))) (d (w 379 (b (d (b (d l) (d l))) (w 607 (b (w 859 (b l (w 1213 l))) (w 859 l))))))))))) (d (w 109 (b (w 127 (b (w 151 (b (d (d (d l))) (d (d l)))) (w 151 (b (d (d
l)) (d l))))) (w 127 (b (w 151 (b (d (w 439 (b (d l) (d l)))) (d (w 379 (b (d l) (w 439 l)))))) (w 151 (b (d (w 439 l)) (d l)))))))))))))) (w 31 (b (w 43 (b (w 61 (b (d (w 127 (b
(w 199 (b (d (b (w 487 (b u (d (d (w 1951 (b (d (w 5503 (b (w 8191 (b u (w 12703 (b u (w 15607 (b u (d (d (d (w 131071 (b (w 249727 (b (d (w 524287 (b (d l) (d l)))) (d (w 524287
(b (d l) (d l)))))) (w 249727 (b (d l) (d l)))))))))))))) (w 8191 (b (w 12703 (b (w 15607 (b u (w 16381 (b u (d (d (d (w 131071 (b (w 249727 (b (w 262111 (b u (d (w 524287 (b (w
699007 (b u (w 1048447 (b u (w 1048573 (b u (d (w 4194271 (b (d (w 11184127 (b (w 16777183 (b (w 22368253 (b (w 33554167 (b (d l) (d l))) (w 33554167 l))) (w 22368253 (b (w
33554167 l) (w 33554167 l))))) (w 16777183 (b (w 17479327 (b (w 33554167 l) (w 33554167 l))) (w 17479327 (b (w 33554167 l) (w 33554167 l)))))))) (d (w 11184127 (b (w 16777183 (b (w
22368253 l) (w 22368253 l))) (w 16777183 (b (w 17479327 (b (w 33292033 l) (w 33292033 l))) (w 17479327 (b (w 33292033 l) (w 33292033 l))))))))))))))))) (w 699007 (b (w 1048447 (b
(d (b u (d (w 4194271 (b (d (d (w 22368223 (b (w 33554167 (b (d (w 127860223 (b (d l) (d l)))) (d (w 127860223 l)))) (w 33554167 (b (d (w 127860223 l)) (d (w 127860223 l)))))))) (d
(d (w 22368223 (b (d l) (d l)))))))))) (d (d (w 4194271 (b (d (d l)) (d (d l)))))))) (w 1048447 (b (d (b (d (w 4194271 (b (d (w 11184127 (b (d l) (w 17479327 l)))) (d (w 11184127
(b l (w 17479327 l))))))) (d (w 4194271 (b (d (w 11184127 l)) (d (w 11184127 l))))))) (d (d (w 4194271 (b (d l) (d l)))))))))))))) (w 262111 (b (d (b (w 524287 (b u (w 699007 (b u
(d (d (w 3995647 (b (w 4194271 (b (d (w 11184127 (b (d (b (w 33554167 l) (w 33554167 l))) (w 17479327 (b (w 33554167 l) (w 33554167 l)))))) (d (w 11184127 (b (d l) (w 17479327 (b
(w 33292033 l) (w 33292033 l)))))))) (w 4194271 (b (w 7928863 (b (d (w 17479327 (b (w 33554167 l) (w 33554167 l)))) (w 10738303 (b (d l) (w 11184127 (b (d l) (w 17479327 (b (w
33554167 l) (w 33554167 l))))))))) (w 7928863 (b (d l) (w 10738303 (b (d l) (w 11184127 (b (d l) (w 17479327 l))))))))))))))))) (w 524287 (b (w 699007 (b u (w 1048573 (b (d (w
3995647 (b u (w 4194271 (b u (w 7928863 (b (d (w 17479327 (b u (d (w 67108351 (b u (w 90166183 (b u (d (d (d (d (w 2147477503 (b (w 2147483647 (b (w 2727528871 (b (d (d l)) (d (d
l)))) (w 2727528871 (b (d l) (d l))))) (w 2147483647 (b (w 2727528871 (b (d l) (d l))) (w 2727528871 (b (d l) (d l))))))))))))))))))) (w 10738303 (b (d (w 33292033 (b (d (d (d (d
(d (d l)))))) (d (w 67108351 (b (d (w 206499967 (b (d (w 536866807 (b (d l) (d l)))) (d (w 536866807 (b (d l) (d l))))))) (d (w 206499967 (b (d (d l)) (d (d l))))))))))) (w
11184127 (b (d (b u (d (w 67108351 (b (d (w 255721471 (b (d (b (w 536866807 (b (d l) (d l))) (w 536866807 (b (d l) (d l))))) (d (w 536866807 (b (w 1022757121 l) (w 1022757121
l))))))) (d (w 255721471 (b (d l) (d l))))))))) (w 17479327 (b (w 33292033 (b (d (d (w 255721471 (b (d l) (d l))))) (d (w 67108351 (b (d (w 255721471 (b (d l) (d l)))) (d (w
255721471 l))))))) (w 33292033 (b (d (w 90166183 (b (d l) (d l)))) (d (w 67108351 (b (w 90166183 (b (d l) (d l))) (w 90166183 (b (d l) (d l))))))))))))))))))))) (d (w 3995647 (b (w
4194271 (b (d (w 11184127 (b (w 16777183 (b (w 22368253 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))) (w 22368253 (b (w 33554167 (b (d l) (d l))) (w 33554167
l))))) (w 16777183 (b (w 17479327 (b (w 33554167 l) (w 33554167 (b (d l) (d l))))) (w 17479327 (b (w 33554167 l) (w 33554167 l)))))))) (d (w 11184127 (b (w 16777183 (b (w 22368253
(b (d l) (d l))) (w 22368253 l))) (w 16777183 (b (w 17479327 (b (w 33292033 l) (w 33292033 l))) (w 17479327 (b (w 33292033 l) (w 33292033 l)))))))))) (w 4194271 (b (w 7928863 (b (d
(w 16777183 (b (w 17479327 (b (w 33554167 l) (w 33554167 l))) (w 17479327 (b (w 33554167 l) (w 33554167 l)))))) (w 10738303 (b (w 16777183 (b (w 33554167 l) (w 33554167 l))) (w
11184127 (b (w 16777183 (b (w 22368253 (b (w 33554167 l) (w 33554167 l))) (w 22368253 l))) (w 16777183 (b (w 17479327 (b (w 33554167 l) (w 33554167 l))) (w 17479327 (b (w 33554167
l) (w 33554167 l))))))))))) (w 7928863 (b (d (w 16777183 l)) (w 10738303 (b (w 16777183 l) (w 11184127 (b (w 16777183 l) (w 16777183 l)))))))))))))))) (w 699007 (b (d (d (w 3995647
(b (w 4194271 (b (d (d l)) (d (d l)))) (w 4194271 (b (d (d l)) (d (d l)))))))) (d (d (w 3995647 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (w 7928863 l) (w 7928863 l)))))))))))))
(d (w 524287 (b (w 699007 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (w 3995647 (b (w 4194271 (b (d (d (w 22368223 (b (w 33554167 l) (w 33554167 l))))) (d (d (w 22368223 l)))))
(w 4194271 (b (d (d (w 22368223 l))) (d (d l)))))) (w 3995647 (b (w 4194271 (b (d (d l)) (d (d l)))) (w 4194271 (b (d (d l)) (d (d l)))))))) (w 2096893 (b (w 3995647 (b (w 4194271
(b (d (d l)) (d (d l)))) (w 4194271 (b (d (d l)) (d l))))) (w 3995647 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))))))) (w 1048573 (b (d (w 3995647 (b (w 4194271 (b
(d l) (d l))) (w 4194271 (b (d l) (d l)))))) (d (w 3995647 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l)))))))))) (w 1048447 (b (w 1048573 (b (w 2096893 (b (w 3995647 (b
(w 4194271 (b (d (w 11184127 l)) (d l))) (w 4194271 (b (w 7928863 l) (w 7928863 l))))) (w 3995647 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (w 7928863 l) (w 7928863 l))))))) (w
2096893 (b (w 3995647 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (w 7928863 l) (w 7928863 l))))) (w 3995647 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (w 7928863 l) (w 7928863
l))))))))) (w 1048573 (b (d (w 3995647 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (w 7928863 l) (w 7928863 l)))))) (d (w 3995647 l)))))))) (w 699007 (b (w 1048447 (b (d (b (w
3995647 l) (w 3995647 l))) (d (w 3995647 l)))) (w 1048447 (b (d (b (w 3995647 l) (w 3995647 l))) (d (w 3995647 l))))))))))))) (w 249727 (b (w 262111 (b (d (b (w 524287 (b (w 699007
(b (w 1048573 (b (d (d (d (d (w 22368223 (b (d l) (d l))))))) (d (d (d (d l)))))) (w 1048573 (b (d (d (d (w 11184127 l)))) (d (d (d l))))))) (w 699007 (b (d (d (d l))) (d (d (d
l))))))) (w 524287 (b (w 699007 (b (w 1048573 (b (d (d (d l))) (d (d (d l))))) (w 1048573 (b (d (d (d l))) (d (d l)))))) (w 699007 (b (d (d l)) (d (d l)))))))) (d (w 524287 (b (w
699007 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (d l) (d l))) (w 2096893 (b (d l) (d l))))) (w 1048573 (b (d (d l)) (d l))))) (w 1048447 (b (w 1048573 (b (w 2096893 (b (d l) (d
l))) (w 2096893 (b (d l) (d l))))) (w 1048573 (b (d (d l)) (d l))))))) (w 699007 (b (w 1048447 (b (d l) (d l))) (w 1048447 (b (d l) (d l)))))))))) (w 262111 (b (d (b (w 524287 (b
(w 699007 (b (w 1048573 (b (d (w 3995647 l)) (d (w 3995647 l)))) (w 1048573 (b (d (w 3995647 l)) (d (w 3995647 l)))))) (w 699007 (b (d (d l)) (d (d l)))))) (w 524287 (b (w 699007
(b (w 1048573 (b (d (w 3995647 l)) (d l))) (w 1048573 (b (d l) (d l))))) (w 699007 (b (d l) (d l))))))) (d (w 524287 (b (w 699007 (b (w 1048447 (b (w 1048573 (b (w 2096893 l) (w
2096893 l))) (w 1048573 (b (d l) (d l))))) (w 1048447 (b (w 1048573 (b (w 2096893 l) (w 2096893 l))) (w 1048573 (b (d l) (d l))))))) (w 699007 (b (w 1048447 l) (w 1048447
l))))))))))))))))))) (w 15607 (b (w 16381 (b u (d (w 34141 (b u (d (w 131071 (b (w 262111 (b (w 499423 (b (w 524221 (b (w 524287 (b (w 699007 (b (w 1048573 (b (d l) (d l))) (w
1048573 (b (w 1613407 (b l (d l))) (w 1613407 l))))) (w 699007 (b (d l) (d l))))) (w 524287 (b (w 699007 (b (w 1048573 (b (d l) (d l))) (w 1048573 (b (w 1613407 l) (w 1613407
l))))) (w 699007 (b (d l) (d l))))))) (w 524221 (b (w 524287 (b (w 699007 (b (w 1048573 (b (d l) (d l))) (w 1048573 (b (w 1613407 l) (w 1613407 l))))) (w 699007 (b (d l) (d l)))))
(w 524287 (b (w 699007 (b (w 1048573 (b (d l) (d l))) (w 1048573 (b (w 1613407 l) (w 1613407 l))))) (w 699007 (b (d l) (d l))))))))) (w 499423 (b (w 524287 (b (w 699007 (b (w
1048447 l) (w 1048447 l))) (w 699007 (b (w 1048447 l) (w 1048447 l))))) (w 524287 (b (w 699007 (b (w 1048447 l) (w 1048447 l))) (w 699007 (b (w 1048447 l) (w 1048447 l))))))))) (w
262111 (b (w 499423 (b (w 524221 (b (w 524287 (b (w 699007 (b (w 1048573 l) (w 1048573 l))) (w 699007 l))) (w 524287 (b (w 699007 (b (w 1048573 l) (w 1048573 l))) (w 699007 l)))))
(w 524221 (b (w 524287 (b (w 699007 (b (w 1048573 l) (w 1048573 l))) (w 699007 l))) (w 524287 (b (w 699007 l) (w 699007 l))))))) (w 499423 l))))))))))) (w 16381 (b (d (w 34141 (b
(d (b u (w 131071 (b u (w 249727 (b u (w 273127 (b u (w 524287 (b (d (b u (d (w 3995647 (b (d (d (w 16777183 (b (w 17480191 (b (w 33548287 l) (w 33548287 l))) (w 17480191 (b (w
33548287 l) (w 33548287 l))))))) (w 7928863 (b (d l) (d l)))))))) (d (d (w 3995647 (b (d l) (w 7928863 l))))))))))))))) (d (w 131071 (b (w 249727 (b (d (w 524287 (b (w 699007 (b (w
1048573 l) (w 1048573 l))) (w 699007 (b (d l) (d l)))))) (d (w 524287 (b (w 699007 (b (w 1048573 l) (w 1048573 l))) (w 699007 l)))))) (w 249727 (b (d l) (d l))))))))) (d (w 34141
(b (d (b (w 131071 (b (w 249727 (b (w 262111 (b (d l) (d l))) (w 262111 (b (d l) (d l))))) (w 249727 l))) (w 131071 (b (w 249727 l) (w 249727 l))))) (d (w 131071 (b (w 249727 l) (w
249727 l))))))))))))) (w 12703 (b (w 15607 (b (d (d (d (w 131071 (b (d l) (d l)))))) (d (d (d l))))) (w 15607 (b (d (w 34141 (b (d (b (w 131071 l) (w 131071 l))) (d (w 131071
l))))) (d (w 34141 (b (d l) (d l))))))))))))) (d (w 5503 (b (w 8191 (b (w 12703 (b (w 15493 (b (w 16381 (b (d (d l)) (d (d l)))) (w 16381 (b (w 31231 (b (d l) (d l))) (w 31231 (b
(d l) (d l))))))) (w 15493 (b (w 16381 (b (d (d l)) (d (d l)))) (w 16381 (b (w 31231 (b (d l) (d l))) (w 31231 (b (d l) (d l))))))))) (w 12703 (b (w 15493 (b (d l) (d l))) (w 15493
(b (d l) (d l))))))) (w 8191 (b (w 12703 (b (w 15493 (b (w 16381 (b (d l) (d l))) (w 16381 (b (w 20983 (b (d l) (w 31231 l))) (w 20983 (b (d l) (w 31231 l))))))) (w 15493 (b (w
16381 (b (d l) (d l))) (w 16381 (b (w 20983 (b (d l) (w 31231 l))) (w 20983 (b (d l) (w 31231 l))))))))) (w 12703 (b (w 15493 (b (d l) (w 20983 l))) (w 15493 (b l (w 20983
l)))))))))))))))) (w 487 (b (d (d (d (w 5503 (b (w 6367 (b (w 8191 (b (w 15583 (b (w 16381 (b (d l) (d l))) (w 16381 (b (d l) (d l))))) (w 15583 l))) (w 8191 (b (w 15583 (b (w
16381 (b (w 25471 l) (w 25471 l))) (w 16381 l))) (w 15583 l))))) (w 6367 (b (w 8191 (b (w 15583 l) (w 15583 l))) (w 8191 (b (w 15583 l) (w 15583 l)))))))))) (d (d (w 1951 (b (d (w
5503 l)) (d l))))))))) (d (w 487 (b (w 859 (b (w 1279 (b (d (b (d l) (d l))) (w 2539 l))) (w 1279 (b (w 2539 (b l (w 2557 (b (d l) (d l))))) (w 2539 l))))) (w 859 (b (w 1279 (b (w
1951 l) (w 1951 l))) (w 1279 (b (w 1951 l) (w 1951 l)))))))))) (w 199 (b (d (b (w 487 (b (d (d l)) (d (d l)))) (w 487 (b (d (d l)) (d l))))) (d (w 487 (b (w 859 l) (w 859
l))))))))) (d (w 127 (b (w 199 (b (d (b (d l) (d l))) (d (w 619 l)))) (w 199 (b (d l) (d l)))))))) (w 61 (b (w 109 (b (w 127 (b (d (w 487 (b (d l) (d l)))) (d (w 487 l)))) (w 127
(b (w 199 (b (d (b (w 487 (b (d l) (d l))) (w 487 l))) (d (w 439 (b l (w 487 l)))))) (w 199 (b (d l) (d l))))))) (w 109 (b (w 127 (b (d (d l)) (d l))) (w 127 (b (w 199 (b (d l) (d
l))) (w 199 (b (d l) (d l))))))))))) (w 43 (b (d (w 127 (b (w 199 (b l (d l))) (w 199 l)))) (d (w 109 (b l (w 127 l)))))))))) (w 19 (b (w 23 (b (w 31 (b (w 37 (b (w 61 (b (w 73 (b
u (w 127 (b u (w 229 (b (d (b u (w 487 (b u (d (w 1831 (b (w 1951 (b (d (d (w 8191 (b (w 15607 (b u (w 16381 (b u (d (d (d (w 131071 (b (w 249727 (b (w 262111 (b (d (b (w 524287 (b
(d l) (d l))) (w 524287 (b (d l) (d l))))) (d l))) (w 262111 (b (d l) (d l))))) (w 249727 (b (w 262111 (b (d l) (d l))) (w 262111 (b (d l) (d l)))))))))))))) (w 15607 (b (d (d (d
l))) (d (d l)))))))) (d (w 4513 (b (w 8191 (b (d (b (d (d l)) (d l))) (d (d l)))) (w 8191 (b (d (b (w 31231 l) (w 31231 l))) (d l)))))))) (w 1951 (b (d (d (w 8191 (b (w 15607 (b (w
16381 (b (w 29311 l) (w 29311 l))) (w 16381 (b (w 29311 l) (w 29311 l))))) (w 15607 l))))) (d (w 4513 (b (w 8191 l) (w 8191 l))))))))))))) (w 367 (b (w 487 (b (w 733 (b u (w 739 (b
u (w 1279 (b (d (b u (d (w 8191 (b u (w 11743 (b u (w 15583 (b u (d (w 36037 (b u (w 40927 (b (d (b u (w 108631 (b u (w 131071 (b u (d (d (w 524287 (b u (d (d (d (d (d (d
l)))))))))))))))) (d (w 108631 (b (w 131071 (b (d (d (w 524287 (b (d (b (d (w 2619391 (b (w 4194271 l) (w 4194271 l)))) (d (w 2619391 l)))) (d (d l)))))) (d (d (w 524287 (b (d l)
(d l))))))) (w 131071 (b (d (w 378583 (b (w 524287 (b (d (b (d l) (d l))) (d l))) (w 524287 (b (d l) (d l)))))) (d (w 378583 (b (w 524287 l) (w 524287 l))))))))))))))))))))))) (d
(d (w 5119 (b (w 8191 (b (w 11743 (b (w 15583 (b (w 16381 (b (d (d l)) (d (d l)))) (w 16381 (b (d (w 36037 (b (d l) (d l)))) (d (w 36037 l)))))) (w 15583 (b (w 16381 (b (d (d l))
(d (d l)))) (w 16381 (b (d l) (d l))))))) (w 11743 (b (w 15583 (b (d l) (d l))) (w 15583 (b (d l) (d l))))))) (w 8191 (b (w 9739 (b (w 11743 (b (w 16381 (b (w 19477 (b (d l) (d
l))) (w 19477 (b (d l) (d l))))) (w 16381 (b (w 19477 (b (d l) (d l))) (w 19477 (b (d l) (d l))))))) (w 11743 (b (w 11839 (b (w 15583 (b (w 16381 (b (w 23677 (b (d l) (d l))) (w
23677 (b (d l) (d l))))) (w 16381 (b (w 23677 (b (d l) (d l))) (w 23677 l))))) (w 15583 (b (w 16381 (b (w 20479 (b (d l) (d l))) (w 20479 (b (d l) (d l))))) (w 16381 (b (w 20479 (b
(w 36037 l) (w 36037 l))) (w 20479 (b (w 36037 l) (w 36037 l))))))))) (w 11839 (b (w 15583 (b (w 16381 (b (w 23677 (b (d l) (d l))) (w 23677 l))) (w 16381 (b (w 23677 l) (w 23677
l))))) (w 15583 (b (w 16381 (b (w 20479 (b (d l) (d l))) (w 20479 (b (d l) (d l))))) (w 16381 (b (w 20479 (b (w 36037 l) (w 36037 l))) (w 20479 l))))))))))) (w 9739 (b (w 11743 (b
(w 19477 l) (w 19477 l))) (w 11743 (b (w 11839 (b (w 15583 (b (w 23677 l) (w 23677 l))) (w 15583 (b (w 20479 l) (w 20479 l))))) (w 11839 (b (w 15583 l) (w 15583
l))))))))))))))))))) (w 733 (b (w 739 (b (d (w 1951 (b u (d (d (w 8191 (b (d (b u (w 31231 (b u (d (d (w 131071 (b (w 262111 (b (w 357703 (b (w 524221 (b (w 524287 (b (d (b (d (w
2861623 (b (w 4194271 (b (d (d (w 22892983 (b (w 33554167 l) (w 33554167 l))))) (d (d (w 22892983 l))))) (w 4194271 (b (d (d l)) (d (d l))))))) (d (w 2861623 (b (w 4194271 (b (d (d
l)) (d l))) (w 4194271 (b (d l) (d l)))))))) (d (d (w 2861623 (b (w 4194271 l) (w 4194271 l))))))) (w 524287 (b (d (b (d (w 2861623 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d
l) (d l)))))) (d (w 2861623 (b (w 4194271 l) (w 4194271 l)))))) (d (d l)))))) (w 499711 (b (w 524221 (b (w 524287 (b (d (b (d (w 4194271 (b (d (d l)) (d (d l))))) (d (w 4194271 (b
(d l) (d l)))))) (d (d (w 4194271 l))))) (w 524287 (b (d (b (d (w 4194271 (b (d l) (d l)))) (d (w 4194271 l)))) (d (d (w 4194271 l))))))) (w 524221 (b (w 524287 (b (d (b (w 1442527
(b (d (w 4194271 (b (d l) (d l)))) (d (w 4194271 l)))) (w 1442527 (b (d (w 4194271 l)) (d (w 4194271 l)))))) (d (w 1442527 (b (d l) (d l)))))) (w 524287 (b (d (b (w 1442527 (b (d
l) (d l))) (w 1442527 (b (d l) (d l))))) (d (w 1442527 (b (d l) (d l)))))))))))) (w 357703 (b (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (w 2861623 l) (w 2861623 l)))
(w 2096893 l))) (w 1048573 (b (d l) (d l))))) (w 1048447 (b (d l) (d l))))) (w 499711 (b (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (d l) (d l))) (w 2096893 (b (d l) (d
l))))) (w 1048573 (b (d (w 4194271 l)) (d l))))) (w 1048447 (b (d l) (d l))))) (w 524287 (b (w 1048447 (b (w 1048573 (b (w 1442527 (b (w 2096893 l) (w 2096893 l))) (w 1442527 (b (w
2096893 l) (w 2096893 l))))) (w 1048573 (b (w 1442527 (b (d l) (d l))) (w 1442527 (b l (d l))))))) (w 1048447 (b (w 1442527 l) (w 1442527 l))))))))))) (w 262111 (b (w 357703 (b (w
524221 (b (w 524287 (b (d (b (d l) (d l))) (d l))) (w 524287 (b (d l) (d l))))) (w 499711 (b (w 524221 (b (w 524287 (b (d (b (d l) (d l))) (d l))) (w 524287 (b (d (b (d l) (d l)))
(d l))))) (w 524221 (b (w 524287 (b (d (b (w 1442527 l) (w 1442527 l))) (d l))) (w 524287 (b (d l) (d l))))))))) (w 357703 (b (w 524287 (b (w 1048447 l) (w 1048447 l))) (w 499711
(b (w 524287 (b (w 1048447 l) (w 1048447 l))) (w 524287 (b (w 1048447 l) (w 1048447 l))))))))))))))))) (d (w 31231 (b (d (d l)) (d (d l)))))))))))) (w 1279 (b (w 1951 (b (w 2557 (b
u (d (w 8191 (b (w 15607 (b (w 16381 (b u (d (w 40927 (b u (d (w 131071 (b (w 216967 (b (w 262111 (b u (w 499423 (b (w 524287 (b u (w 1048447 (b u (d (w 2619391 (b u (w 4194271 (b
u (d (w 10477567 (b u (w 20952577 (b (d (w 63926143 (b u (w 67108351 (b u (d (d (d (d (w 1777393663 (b (w 2147483647 (b (d l) (d l))) (w 2147483647 (b (d l) (d l)))))))))))))) (d
(w 63926143 (b (w 67108351 (b (d (d (d (w 536866807 (b (d l) (d l)))))) (d (d (w 335279617 (b (d l) (d l))))))) (w 67108351 (b (d (d (d l))) (d (d l))))))))))))))))))))) (w 524287
(b (w 1048447 (b u (w 1048573 (b u (d (w 2619391 (b u (w 4194271 (b u (d (w 10477567 (b (w 16777183 (b u (w 20955133 (b (d (w 67108351 (b u (d (d (d (d (w 1777393663 (b (w
2147205121 (b (w 2147483647 (b (d (d l)) (d l))) (w 2147483647 (b (d (d l)) (d l))))) (w 2147205121 (b (w 2147483647 (b (d l) (d l))) (w 2147483647 (b (d l) (d l)))))))))))))) (d
(w 67108351 (b (d (d (d l))) (d (d (d l)))))))))) (w 16777183 (b (w 20952577 (b (d (w 67108351 (b (d (d (d (w 536866807 (b (d l) (d l)))))) (d (d (d l)))))) (d (w 67108351 (b (d (d
l)) (d (d l))))))) (w 20952577 (b (d (w 67108351 (b (d (d l)) (d (d l))))) (d (w 67108351 (b (d l) (d l)))))))))))))))))))) (w 1048447 (b (d (b (w 2619391 (b (w 4194271 (b (d (d (d
(w 33554167 (b u (d (w 83820511 (b u (d (d (d (d (w 1777393663 (b (w 2147483647 (b (d (d l)) (d l))) (w 2147483647 (b (d l) (d l))))))))))))))))) (d (d (d (d l)))))) (w 4194271 (b
(d (w 10477567 (b (d (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))) (d (w 33554167 (b (d l) (d l))))))) (d (w 10477567 (b (d (b (d l) (d l))) (d (d l))))))))) (w
2619391 (b (w 4194271 (b (d (d (d l))) (d (d (d l))))) (w 4194271 (b (d (w 10477567 (b (d l) (d l)))) (d (w 10477567 (b (d l) (d l)))))))))) (d (w 2619391 (b (w 4194271 (b (d (d
l)) (d l))) (w 4194271 (b (d l) (d l)))))))))))))) (w 262111 (b (w 378583 (b (w 499423 (b u (w 524221 (b u (w 524287 (b u (d (d (w 4194271 (b u (d (d (d (d (w 67108351 (b (d l) (d
l))))))))))))))))) (w 499423 (b (w 524221 (b u (w 524287 (b u (w 867871 (b u (d (w 2619391 (b (w 3471487 (b (w 4194271 (b u (d (d (d (w 63926143 (b (w 67108351 (b (w 83820511 (b (w
111087583 l) (w 111087583 l))) (w 83820511 (b (w 111087583 l) (w 111087583 l))))) (w 67108351 (b (w 83820511 (b (w 111087583 l) (w 111087583 l))) (w 83820511 l)))))))))) (w 4194271
(b (d (d (w 19396213 (b (w 33554167 (b (w 63926143 (b (w 83820511 (b (d l) (d l))) (w 83820511 (b (d l) (d l))))) (w 63926143 (b (w 83820511 (b (d l) (d l))) (w 83820511 l))))) (w
33554167 (b (w 63926143 (b (w 83820511 (b (d l) (d l))) (w 83820511 l))) (w 63926143 (b (w 83820511 l) (w 83820511 l))))))))) (d (d (w 19396213 (b (d l) (d l))))))))) (w 3471487 (b
(w 4194271 (b (d (w 10477567 (b (d (b (w 33554167 (b (w 63926143 (b (w 111087583 l) (w 111087583 l))) (w 63926143 (b (w 111087583 l) (w 111087583 l))))) (w 33554167 (b (w 63926143
(b (w 111087583 l) (w 111087583 l))) (w 63926143 l))))) (d (w 33554167 (b (w 63926143 l) (w 63926143 l))))))) (d (w 10477567 (b (d (b (d l) (d l))) (d (d l))))))) (w 4194271 (b (w
6057343 (b (d (d (w 33554167 l))) (w 10477567 (b (w 19396213 (b (w 20955133 (b (w 33554167 (b (w 63926143 l) (w 63926143 l))) (w 33554167 l))) (w 20955133 (b (w 33554167 (b (w
63926143 l) (w 63926143 l))) (w 33554167 l))))) (w 19396213 (b (w 33554167 l) (w 33554167 l))))))) (w 6057343 (b (d (d l)) (w 10477567 (b (w 19396213 (b (w 20955133 l) (w 20955133
(b (d l) (d l))))) (w 19396213 l)))))))))))))))))) (w 524221 (b (w 524287 (b u (w 867871 (b u (d (w 2619391 (b (w 3471487 (b (w 4194271 (b (d (d (d (w 33554167 (b (d (w 83820511 (b
u (w 111087583 (b u (d (d (d (w 1073733343 (b (w 1777401343 (b (w 2147483647 (b (d (d (d l))) (d (d l)))) (w 2147483647 (b (d (d l)) (d (d l)))))) (w 1777401343 (b (w 2147483647 (b
(d (d l)) (d (d l)))) (w 2147483647 (b (d (d l)) (d l))))))))))))))) (d (w 83820511 (b (w 111087583 (b (d (d (d (d l)))) (d (d (d l))))) (w 111087583 (b (d (d (d l))) (d (d
l)))))))))))) (d (d (d (d l)))))) (w 4194271 (b (d (d (d (w 33554167 (b (d l) (d l)))))) (d (d (d l))))))) (w 3471487 (b (w 4194271 (b (d (w 10477567 (b (d (b (w 33554167 (b (d l)
(d l))) (w 33554167 (b (d l) (d l))))) (d (w 33554167 (b (d l) (d l))))))) (d (w 10477567 (b (d (b (d l) (d l))) (d (d l))))))) (w 4194271 (b (w 6057343 (b (d (d (w 33554167 l)))
(w 10477567 (b (d (b (w 33554167 l) (w 33554167 l))) (d (w 33554167 l)))))) (w 6057343 (b (d (d l)) (w 10477567 (b (d l) (d l)))))))))))))))) (w 524287 (b (w 867871 (b u (w 1048573
(b u (d (w 2619391 (b (w 3471487 (b (w 4194271 (b (d (d (w 16777183 (b u (w 33554167 (b (d (w 83820511 (b u (w 111087583 (b u (d (d (d (w 1073733343 (b (w 1777401343 (b (w
2147483647 (b (d (d (d l))) (d (d l)))) (w 2147483647 (b (d (d l)) (d (d l)))))) (w 1777401343 (b (w 2147483647 (b (d (d l)) (d (d l)))) (w 2147483647 (b (d (d l)) (d (d
l)))))))))))))))) (d (w 83820511 (b (w 111087583 (b (d (d (d (d l)))) (d (d (d l))))) (w 111087583 (b (d (d (d l))) (d (d (d l)))))))))))))) (d (d (w 16777183 (b (d (w 67108351 (b
(w 83820511 l) (w 83820511 l)))) (d (w 67108351 l)))))))) (w 4194271 (b (d (d (w 16777183 (b (w 19396213 (b (w 33554167 (b (d (w 83820511 (b (d l) (d l)))) (d (w 83820511 l)))) (w
33554167 (b (d (w 83820511 l)) (d (w 83820511 l)))))) (w 19396213 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))))))) (d (d (w 16777183 (b (w 19396213 (b (d l) (d
l))) (w 19396213 (b (d l) (d l))))))))))) (w 3471487 (b (w 4194271 (b (d (w 10477567 (b (w 16777183 (b (w 20955133 (b (w 33554167 (b (d (w 111087583 l)) (d (w 111087583 l)))) (w
33554167 (b (d (w 111087583 l)) (d l))))) (w 20955133 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))))) (w 16777183 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d
l) (d l)))))))) (d (w 10477567 (b (w 16777183 (b (w 20955133 (b (d l) (d l))) (w 20955133 (b (d l) (d l))))) (w 16777183 (b (d l) (d l)))))))) (w 4194271 (b (w 6057343 (b (d (w
16777183 (b (w 33554167 l) (w 33554167 l)))) (w 10477567 (b (w 16777183 (b (w 19396213 (b (w 20955133 (b (w 33554167 (b (d l) (d l))) (w 33554167 l))) (w 20955133 (b (w 33554167 (b
(d l) (d l))) (w 33554167 l))))) (w 19396213 (b (w 20955133 (b (w 33554167 l) (w 33554167 l))) (w 20955133 (b (w 33554167 l) (w 33554167 l))))))) (w 16777183 (b (w 19396213 (b (w
33554167 l) (w 33554167 l))) (w 19396213 (b (w 33554167 l) (w 33554167 l))))))))) (w 6057343 (b (d (w 16777183 (b (d l) (d l)))) (w 10477567 (b (w 16777183 (b (w 19396213 (b (w
20955133 (b (d l) (d l))) (w 20955133 (b (d l) (d l))))) (w 19396213 (b (w 20955133 l) (w 20955133 (b (d l) (d l))))))) (w 16777183 (b (w 19396213 (b l (d l))) (w 19396213
l)))))))))))))))))) (w 867871 (b (d (w 2619391 (b (w 4194271 (b (w 6942967 (b (d (d l)) (d l))) (w 6942967 (b (d l) (d l))))) (w 4194271 (b (w 6942967 (b (w 10477567 (b (d l) (d
l))) (w 10477567 l))) (w 6942967 (b (w 10477567 l) (w 10477567 l)))))))) (d (w 2619391 (b (w 3471487 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))) (w 3471487 (b (w
4194271 (b (d l) (d l))) (w 4194271 (b (w 6057343 (b l (w 10477567 l))) (w 6057343 l)))))))))))))))))) (w 378583 (b (w 499423 (b (w 524287 (b (w 1048447 (b u (w 1048573 (b u (d (w
4194271 (b u (d (d (w 16777183 (b (d (w 63926143 (b (w 67108351 (b (d (d (w 384303103 (b (w 536866807 (b (d l) (d l))) (w 536866807 (b (d l) (d l))))))) (d (d (w 384303103 (b (d l)
(d l))))))) (w 67108351 (b (d (d (w 384303103 (b (w 536866807 l) (w 536866807 l))))) (d (d (w 384303103 l)))))))) (d (w 63926143 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351
(b (d (d l)) (d (d l)))))))))))))))))) (w 1048447 (b (d (b (d (w 4194271 (b (d (d (d (w 33554167 (b (w 63926143 l) (w 63926143 l)))))) (d (d (d l)))))) (d (w 4194271 (b (d (d (d
l))) (d (d l))))))) (d (d (w 4194271 (b (d l) (d l))))))))) (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b u (d (w 4194271 (b u (d (d (d (d (w 67108351 (b (d l) (d
l)))))))))))) (w 2096893 (b (d (w 4194271 (b (d (d (w 16777183 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))))) (d (d (w 16777183 (b (d l) (d l)))))))) (d (w
4194271 (b (d (d (w 16777183 (b (w 33554167 l) (w 33554167 l))))) (d (d l))))))))) (w 1048573 (b (d (w 4194271 (b (d (d (d l))) (d (d l))))) (d (w 4194271 (b (d (d l)) (d l))))))))
(w 1048447 (b (d (b (d (w 4194271 (b (d l) (d l)))) (d (w 4194271 (b (d l) (d l)))))) (d (d l)))))))) (w 499423 (b (w 524287 (b (w 867871 (b (w 1048447 (b (w 1048573 (b u (w
2096893 (b (w 2619391 (b u (w 4194271 (b u (w 6942967 (b (w 10477567 (b u (w 16777183 (b u (d (w 63926143 (b (w 67108351 (b u (d (d (w 335279617 (b (d (d (w 2147483647 l))) (d (d
(w 2147483647 l))))))))) (w 67108351 (b (d (d (d (w 536866807 (b (d (d l)) (d (d l))))))) (d (d (w 335279617 (b (d l) (d l)))))))))))))) (w 10477567 (b (w 16777183 (b (w 20955133
(b u (d (w 63926143 (b (w 67108351 (b u (d (d (d (d (w 1777399807 (b (w 2147483647 (b u (d (w 8182546303 (b (d (d (d (w 68718952447 (b (d l) (d l)))))) (d (d (d l)))))))) (w
2147483647 (b (d (w 8182546303 (b (d (d (d l))) (d (d (d l)))))) (d (w 8182546303 (b (d (d l)) (d (d l))))))))))))))) (w 67108351 (b (d (d (d (w 536866807 (b u (d (w 1777399807 (b
(w 2147483647 (b (d (d (d (d l)))) (d (d (d l))))) (w 2147483647 (b (d (d (d l))) (d (d (d l))))))))))))) (d (d (d (d l))))))))))) (w 20955133 (b (d (w 63926143 (b (w 67108351 (b u
(d (d (d (d (w 1777399807 l))))))) (w 67108351 (b (d (d (d (w 536866807 (b (d (w 1777399807 l)) (d (w 1777399807 l))))))) (d (d (d (d l))))))))) (d (w 63926143 (b (w 67108351 (b (d
(d (d l))) (d (d l)))) (w 67108351 (b (d (d l)) (d (d l))))))))))) (w 16777183 (b (d (w 63926143 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (d (d l)) (d (d l))))))) (d
(w 63926143 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l)))))))))))))))) (w 2619391 (b (w 4194271 (b (w 6942967 (b u (d (w 16777183 (b u (w 33554167 (b u (w 63926143
(b (w 83820511 (b (d (d (d (d (w 1777399807 (b (w 2147483647 (b u (w 2682256351 (b u (d (w 8182546303 (b (w 8588877823 (b u (w 10729025407 (b u (d (d (d (w 137422045183 (b (w
137437872127 (b (d (d (w 686657626111 (b (w 1099376361463 (b (d (d l)) (d (d l)))) (w 1099376361463 (b (d (d l)) (d (d l)))))))) (d (d (w 686657626111 (b (w 1099376361463 (b (d l)
(d l))) (w 1099376361463 (b (d l) (d l))))))))) (w 137437872127 (b (d (d (w 686657626111 (b (w 1099374264577 (b (d l) (d l))) (w 1099374264577 (b l (d l))))))) (d (d (w
686657626111 (b (w 1099374264577 l) (w 1099374264577 l)))))))))))))))) (w 8588877823 (b (w 10729025407 (b u (d (d (d (w 137437872127 (b (d (d (w 686657626111 (b (d l) (d l))))) (d
(d (w 686657626111 l)))))))))) (w 10729025407 (b (d (d (d (w 137422045183 (b (w 137437872127 (b (d (d l)) (d (d l)))) (w 137437872127 (b (d (d l)) (d (d l))))))))) (d (d (d (w
137422045183 l))))))))))))))) (w 2147483647 (b (w 2682256351 (b u (d (w 8182546303 (b (w 8588877823 (b (w 10729025407 (b u (d (d (d (w 137437872127 (b u (d (d (w 686657626111 (b (d
(d (d (d (w 14560431455263 (b (d l) (d l))))))) (d (d (d (d l))))))))))))))) (w 10729025407 (b (d (d (d (w 137422045183 (b (w 137437872127 (b (d (d (w 1099376361463 (b (d l) (d
l))))) (d (d (w 1099376361463 l))))) (w 137437872127 (b (d (d (w 1099374264577 l))) (d (d (w 1099374264577 l)))))))))) (d (d (d (w 137422045183 (b (w 137437872127 (b (d l) (d l)))
(w 137437872127 (b (d l) (d l)))))))))))) (w 8588877823 (b (w 10729025407 (b (d (d (d (w 137437872127 (b (d (d (d l))) (d (d (d l)))))))) (d (d (d (w 137437872127 (b (d l) (d
l)))))))) (w 10729025407 (b (d (d (d (w 137422045183 l)))) (d (d (d l)))))))))))) (w 2682256351 (b (d (w 8182546303 (b (w 8588877823 (b (d (w 21458050807 (b (d (d (w 137437872127
(b (d (d l)) (d (d l)))))) (d (d (w 137437872127 (b (d l) (d l)))))))) (d (w 21458050807 (b (d (d (w 137422045183 l))) (d (d l))))))) (w 8588877823 (b (d (w 21458050807 (b (d (d (w
137437872127 l))) (d (d l))))) (d (w 21458050807 (b (d (d l)) (d (d l)))))))))) (d (w 8182546303 (b (w 8588877823 (b (w 10729025407 (b (d (d l)) (d (d l)))) (w 10729025407 (b (d (d
l)) (d (d l)))))) (w 8588877823 (b (w 10729025407 (b (d (d l)) (d (d l)))) (w 10729025407 (b (d (d l)) (d (d l))))))))))))))))))) (d (d (d (d l)))))) (w 83820511 (b (d (d (d (d
l)))) (d (d (d l)))))))))))))) (w 6942967 (b (d (w 16777183 (b (d (w 63926143 (b (w 67108351 (b (w 83820511 (b (d (d (w 536866807 (b (d l) (d l))))) (d (d (w 536866807 l))))) (w
83820511 (b (d (d (d l))) (d (d (d l))))))) (w 67108351 (b (w 83820511 (b (d (d (w 536866807 l))) (d (d l)))) (w 83820511 (b (d (d l)) (d (d l))))))))) (d (w 63926143 (b (w
67108351 (b (w 83820511 (b (d (d l)) (d (d l)))) (w 83820511 (b (d (d l)) (d l))))) (w 67108351 (b (w 83820511 (b (d l) (d l))) (w 83820511 (b (d l) (d l))))))))))) (d (w 16777183
(b (d (w 63926143 (b (w 67108351 (b (w 83820511 (b (d l) (d l))) (w 83820511 l))) (w 67108351 (b (w 83820511 l) (w 83820511 l)))))) (d (w 63926143 l))))))))) (w 4194271 (b (w
6942967 (b (w 10477567 (b (w 16777183 (b (w 20955133 (b (w 33554167 (b (w 63926143 (b (d (d (d (d l)))) (d (d (d l))))) (w 63926143 (b (d (d (d l))) (d (d l)))))) (w 33554167 (b (w
63926143 (b (d (d l)) (d (d l)))) (w 63926143 (b (d (d l)) (d (d l)))))))) (w 20955133 (b (w 33554167 (b (w 63926143 (b (d (d l)) (d (d l)))) (w 63926143 (b (d (d l)) (d (d l))))))
(w 33554167 (b (w 63926143 (b (d (d l)) (d l))) (w 63926143 (b (d l) (d l))))))))) (w 16777183 (b (w 33554167 (b (w 63926143 (b (d l) (d l))) (w 63926143 (b (d l) (d l))))) (w
33554167 (b (w 63926143 (b (d l) (d l))) (w 63926143 l))))))) (w 10477567 (b (w 16777183 (b (w 20955133 (b (w 33554167 (b (w 63926143 (b (d l) (d l))) (w 63926143 (b (d l) (d
l))))) (w 33554167 (b (w 63926143 (b (d l) (d l))) (w 63926143 l))))) (w 20955133 (b (w 33554167 (b (w 63926143 (b (d l) (d l))) (w 63926143 l))) (w 33554167 (b (w 63926143 l) (w
63926143 l))))))) (w 16777183 (b (w 33554167 (b (w 63926143 l) (w 63926143 l))) (w 33554167 (b (w 63926143 l) (w 63926143 l))))))))) (w 6942967 (b (w 10477567 (b (w 16777183 (b (w
20955133 (b (d (w 63926143 l)) (d (w 63926143 l)))) (w 20955133 (b (d (w 63926143 l)) (d l))))) (w 16777183 (b (d (w 63926143 l)) (d l))))) (w 10477567 (b (w 16777183 (b (w
20955133 (b (d l) (d l))) (w 20955133 (b (d l) (d l))))) (w 16777183 (b (d l) (d l))))))))))))))) (w 1048573 (b (d (w 2619391 (b (w 4194271 (b (w 6942967 (b u (d (d (w 33554167 (b
u (w 63926143 (b (w 83820511 (b (d (d (d (d (w 1777399807 (b (w 2147477503 (b u (w 2147483647 (b u (w 2682256351 (b u (d (w 8182546303 (b (w 10729025407 (b (d (d (d (w 137437872127
(b (d (d l)) (d (d l))))))) (d (d (d (w 137437872127 l)))))) (w 10729025407 (b (d (d (d (w 137437872127 l)))) (d (d (d l)))))))))))))) (w 2147477503 (b (w 2147483647 (b u (w
2682256351 (b u (d (w 8182546303 (b (w 10729025407 (b (d (d (d (w 137437872127 l)))) (d (d (d l))))) (w 10729025407 (b (d (d (d l))) (d (d (d l)))))))))))) (w 2147483647 (b (w
2682256351 (b u (d (w 8182546303 (b (w 10729025407 (b (d (d (d (w 137437872127 l)))) (d (d (d l))))) (w 10729025407 (b (d (d (d l))) (d (d (d l)))))))))) (w 2682256351 (b (d (w
8182546303 (b (d (w 21458050807 (b (d (d l)) (d (d l))))) (d (w 21458050807 (b (d l) (d l))))))) (d (w 8182546303 (b (w 10729025407 (b (d (d l)) (d (d l)))) (w 10729025407 (b (d (d
l)) (d l)))))))))))))))))) (d (d (d (d l)))))) (w 83820511 (b (d (d (d (d l)))) (d (d (d l))))))))))))) (w 6942967 (b (d (d (d (w 63926143 (b (w 67108351 (b (w 83820511 (b (d (d
l)) (d (d l)))) (w 83820511 (b (d (d l)) (d l))))) (w 67108351 (b (w 83820511 (b (d l) (d l))) (w 83820511 (b (d l) (d l)))))))))) (d (d (d (w 63926143 l)))))))) (w 4194271 (b (w
6942967 (b (w 10477567 (b (d (b (w 33554167 (b (w 63926143 (b (d (d l)) (d (d l)))) (w 63926143 (b (d (d l)) (d (d l)))))) (w 33554167 (b (w 63926143 (b (d l) (d l))) (w 63926143
(b (d l) (d l))))))) (w 20952577 (b (w 33554167 (b (w 63926143 (b (d l) (d l))) (w 63926143 (b (d l) (d l))))) (w 33554167 (b (w 63926143 (b (d l) (d l))) (w 63926143 l))))))) (w
10477567 (b (d (b (w 33554167 (b (w 63926143 (b (d l) (d l))) (w 63926143 l))) (w 33554167 (b (w 63926143 l) (w 63926143 l))))) (w 20952577 (b (w 33554167 (b (w 63926143 l) (w
63926143 l))) (w 33554167 (b (w 63926143 l) (w 63926143 l))))))))) (w 6942967 (b (w 10477567 (b (d (b (d (w 63926143 l)) (d l))) (w 20952577 (b (d l) (d l))))) (w 10477567 (b (d (b
(d l) (d l))) (w 20952577 (b (d l) (d l)))))))))))) (d (w 2619391 (b (w 4194271 (b (w 6942967 (b (d (w 16777183 (b (w 33554167 l) (w 33554167 l)))) (d (w 16777183 l)))) (w 6942967
(b (d (w 16777183 l)) (d l))))) (w 4194271 (b (w 6942967 (b (w 10477567 (b (w 16777183 l) (w 16777183 l))) (w 10477567 (b (w 16777183 l) (w 16777183 l))))) (w 6942967 (b (w
10477567 (b (w 16777183 l) (w 16777183 l))) (w 10477567 l)))))))))))) (w 1048447 (b (w 1048573 (b (w 2096893 (b (w 2619391 (b u (w 3471487 (b (w 4194271 (b u (d (w 10477567 (b u (d
(d (w 63926143 (b (w 67108351 (b (w 111087583 (b (d (d l)) (d (d l)))) (w 111087583 (b (d (w 335279617 l)) (d (w 335279617 l)))))) (w 67108351 (b (w 111087583 (b (d (d l)) (d (d
l)))) (w 111087583 (b (d l) (d l)))))))))))))) (w 4194271 (b (w 6057343 (b u (w 10477567 (b (d (b u (w 33554167 (b (w 63926143 (b u (d (w 147829207 (b u (d (w 310377607 (b (w
384303103 (b (d (w 1073733343 (b u (d (w 2147483647 (b (d (d (d (d (d (d l)))))) (d (d (d (d l)))))))))) (w 732154117 (b (w 1073733343 (b (d (w 2147483647 (b (d (d (d (d l)))) (d
(d (d l)))))) (d (w 2147483647 (b (d (d (d l))) (d (d l))))))) (w 1073733343 (b (d (w 2147483647 (b (d (d (w 12296180551 l))) (d (d l))))) (d (w 2147483647 (b (d (d l)) (d (d
l))))))))))) (w 384303103 (b (d (w 1073733343 (b (d (w 2147477503 (b (w 2147483647 (b (d (d (w 9461069311 (b l (d l))))) (d (d l)))) (w 2147483647 (b (d (w 4966041727 (b (d l) (w
9461069311 l)))) (d (w 4966041727 (b (d l) (w 9461069311 l))))))))) (d (w 2147477503 (b (w 2147483647 (b (d (d l)) (d (d l)))) (w 2147483647 (b (d (w 4966041727 (b (d l) (w
9461069311 l)))) (d (w 4966041727 l)))))))))) (w 732154117 (b (w 1073733343 (b (d (w 2147477503 (b (w 2147483647 (b (d (d l)) (d (d l)))) (w 2147483647 (b (d (w 4966041727 l)) (d
l)))))) (d (w 2147477503 (b (w 2147483647 (b (d (d l)) (d l))) (w 2147483647 (b (d l) (d l)))))))) (w 1073733343 (b (d (w 2147477503 (b (w 2147483647 (b (w 3554803711 (b (d l) (d
l))) (w 3554803711 l))) (w 2147483647 (b (w 3554803711 (b (d l) (w 4966041727 l))) (w 3554803711 l)))))) (d (w 2147477503 (b (w 2147483647 (b (w 3554803711 (b l (d l))) (w
3554803711 l))) (w 2147483647 (b (w 3554803711 l) (w 3554803711 l)))))))))))))))))))) (w 63926143 (b (d (d (w 310377607 (b (w 384303103 (b (d (d l)) (d (d l)))) (w 384303103 (b (d
(d l)) (d (d l)))))))) (d (w 147829207 (b (d (w 384303103 (b (d l) (d l)))) (d (w 310377607 (b (w 384303103 (b (d l) (w 732154117 l))) (w 384303103 (b (d l) (w 732154117
l))))))))))))))) (d (w 33554167 (b (w 63926143 (b (d (d l)) (d (w 147829207 (b (d l) (d l)))))) (w 63926143 (b (d (d l)) (d (w 147829207 l))))))))))) (w 6057343 (b (d (d (d (w
63926143 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l)))))))) (w 10477567 (b (d (b (d (w 63926143 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l)))))) (d (w
63926143 (b (w 67108351 (b (d l) (d l))) (w 67108351 l)))))) (d (d (w 63926143 l))))))))))))) (w 2619391 (b (w 3471487 (b (w 4194271 (b u (d (d (d (w 63926143 (b (w 67108351 (b (w
83820511 (b (w 111087583 (b (d l) (d l))) (w 111087583 l))) (w 83820511 (b (w 111087583 l) (w 111087583 l))))) (w 67108351 (b (w 83820511 (b (w 111087583 l) (w 111087583 l))) (w
83820511 (b (w 111087583 l) (w 111087583 l)))))))))))) (w 4194271 (b (d (d (d (w 33554167 (b (w 63926143 (b (w 77585077 (b (w 83820511 (b (d l) (d l))) (w 83820511 (b (d l) (d
l))))) (w 77585077 (b (w 83820511 (b (d l) (d l))) (w 83820511 (b (w 147829207 l) (w 147829207 l))))))) (w 63926143 (b (w 77585077 (b (w 83820511 l) (w 83820511 (b (d l) (d l)))))
(w 77585077 (b l (w 83820511 l)))))))))) (d (d (d (w 63926143 l)))))))) (w 3471487 (b (w 4194271 (b (d (w 10477567 (b (d (b (w 33554167 (b (w 63926143 (b (w 111087583 (b (d l) (d
l))) (w 111087583 l))) (w 63926143 (b (w 111087583 l) (w 111087583 l))))) (w 33554167 (b (w 63926143 (b (w 111087583 l) (w 111087583 l))) (w 63926143 (b (w 111087583 l) (w
111087583 l))))))) (d (w 33554167 (b (w 63926143 l) (w 63926143 l))))))) (d (w 10477567 (b (d (b (d l) (d l))) (d (d l))))))) (w 4194271 (b (w 6057343 (b (d (d (w 33554167 (b (w
63926143 l) (w 63926143 l))))) (w 10477567 (b (d (b (w 33554167 (b (w 63926143 l) (w 63926143 l))) (w 33554167 (b (w 63926143 l) (w 63926143 l))))) (d (w 33554167 l)))))) (w
6057343 (b (d (d l)) (w 10477567 (b (d (b (d l) (d l))) (d (d l)))))))))))))) (w 2096893 (b (w 2619391 (b (w 3471487 (b (w 4194271 (b (d (d (w 16777183 (b (w 33554167 (b (w
63926143 l) (w 63926143 l))) (w 33554167 (b (w 63926143 l) (w 63926143 l))))))) (d (d (w 16777183 (b (d l) (d l))))))) (w 4194271 (b (d (d (w 16777183 (b (w 33554167 l) (w 33554167
l))))) (d (d (w 16777183 (b (d l) (d l))))))))) (w 3471487 (b (w 4194271 (b (d (w 10477567 (b (w 16777183 (b (w 20955133 (b (w 33554167 l) (w 33554167 l))) (w 20955133 (b (w
33554167 l) (w 33554167 l))))) (w 16777183 (b (w 33554167 l) (w 33554167 l)))))) (d (w 10477567 (b (w 16777183 (b (w 20955133 l) (w 20955133 l))) (w 16777183 l)))))) (w 4194271 (b
(w 6057343 (b (d (w 16777183 (b (w 33554167 l) (w 33554167 l)))) (w 10477567 (b (w 16777183 (b (w 20955133 l) (w 20955133 l))) (w 16777183 l))))) (w 6057343 (b (d (w 16777183 l))
(w 10477567 (b (w 16777183 l) (w 16777183 l))))))))))) (w 2619391 (b (w 3471487 (b (w 4194271 (b (d (d (w 16777183 (b (w 33554167 l) (w 33554167 l))))) (d (d l)))) (w 4194271 (b (d
(d l)) (d (d l)))))) (w 3471487 (b (w 4194271 (b (d (w 10477567 (b (w 16777183 l) (w 16777183 l)))) (d (w 10477567 (b (w 16777183 l) (w 16777183 l)))))) (w 4194271 (b (w 6057343 (b
(d l) (w 10477567 (b (w 16777183 l) (w 16777183 l))))) (w 6057343 (b (d l) (w 10477567 l))))))))))))) (w 1048573 (b (d (w 2619391 (b (w 3471487 (b (w 4194271 (b (d (d (d l))) (d (d
l)))) (w 4194271 (b (d (d l)) (d (d l)))))) (w 3471487 (b (w 4194271 (b (d (w 10477567 (b (d l) (w 20952577 l)))) (d (w 10477567 (b (d l) (w 20952577 l)))))) (w 4194271 (b (w
6057343 (b (d l) (w 10477567 (b (d l) (w 20952577 l))))) (w 6057343 (b (d l) (w 10477567 l)))))))))) (d (w 2619391 (b (w 3471487 (b (w 4194271 (b (d (d l)) (d l))) (w 4194271 (b (d
(d l)) (d l))))) (w 3471487 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (w 6057343 (b (d l) (w 10477567 l))) (w 6057343 (b (d l) (w 10477567 l)))))))))))))))) (w 867871 (b (w
1048447 (b (d (b (w 2619391 (b (w 4194271 (b (w 6942967 (b (d l) (d l))) (w 6942967 (b (d l) (d l))))) (w 4194271 (b (w 6942967 (b (w 10477567 l) (w 10477567 l))) (w 6942967 l)))))
(w 2619391 (b (w 4194271 (b (w 6942967 (b (d l) (d l))) (w 6942967 l))) (w 4194271 (b (w 6942967 l) (w 6942967 l))))))) (d (w 2619391 (b (w 4194271 (b (w 6942967 l) (w 6942967 l)))
(w 4194271 l)))))) (w 1048447 (b (d (b (w 2619391 (b (w 3471487 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))) (w 3471487 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b
(w 6057343 l) (w 6057343 l))))))) (w 2619391 (b (w 3471487 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))) (w 3471487 (b (w 4194271 l) (w 4194271 (b (w 6057343 l) (w
6057343 l))))))))) (d (w 2619391 (b (w 3471487 (b (w 4194271 l) (w 4194271 l))) (w 3471487 l)))))))))) (w 524287 (b (w 867871 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (w
2619391 (b (w 4194271 (b (w 6942967 (b (d (d (w 33554167 (b (d l) (d l))))) (d (d l)))) (w 6942967 (b (d (d l)) (d (d l)))))) (w 4194271 (b (w 6942967 (b (w 10477567 (b (d (b (w
33554167 l) (w 33554167 l))) (d l))) (w 10477567 (b (d l) (d l))))) (w 6942967 (b (w 10477567 (b (d l) (d l))) (w 10477567 (b (d l) (d l))))))))) (w 2619391 (b (w 4194271 (b (w
6942967 (b (d (d l)) (d (d l)))) (w 6942967 (b (d l) (d l))))) (w 4194271 (b (w 6942967 (b (w 10477567 (b (d l) (d l))) (w 10477567 (b (d l) (d l))))) (w 6942967 (b (w 10477567 l)
(w 10477567 l))))))))) (w 2096893 (b (w 2619391 (b (w 4194271 (b (w 6942967 (b (d l) (d l))) (w 6942967 (b (d l) (d l))))) (w 4194271 (b (w 6942967 (b (w 10477567 l) (w 10477567
l))) (w 6942967 (b (w 10477567 l) (w 10477567 l))))))) (w 2619391 (b (w 4194271 (b (w 6942967 (b (d l) (d l))) (w 6942967 (b (d l) (d l))))) (w 4194271 (b (w 6942967 l) (w 6942967
l))))))))) (w 1048573 (b (d (w 2619391 (b (w 4194271 (b (w 6942967 (b (d l) (d l))) (w 6942967 (b (d l) (d l))))) (w 4194271 (b (w 6942967 l) (w 6942967 l)))))) (d (w 2619391 (b (w
4194271 (b (w 6942967 l) (w 6942967 l))) (w 4194271 (b (w 6942967 l) (w 6942967 l)))))))))) (w 1048447 (b (w 1048573 (b (w 2096893 (b (w 2619391 (b (w 3471487 (b (w 4194271 (b (d
(d l)) (d (d l)))) (w 4194271 (b (d (d l)) (d (d l)))))) (w 3471487 (b (w 4194271 (b (d (w 10477567 l)) (d l))) (w 4194271 (b (w 6057343 (b (d l) (w 10477567 l))) (w 6057343 (b (d
l) (w 10477567 l))))))))) (w 2619391 (b (w 3471487 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))) (w 3471487 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (w 6057343
(b (d l) (w 10477567 l))) (w 6057343 (b l (w 10477567 l))))))))))) (w 2096893 (b (w 2619391 (b (w 3471487 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))) (w 3471487 (b
(w 4194271 (b (d l) (d l))) (w 4194271 (b (w 6057343 l) (w 6057343 l))))))) (w 2619391 (b (w 3471487 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))) (w 3471487 (b (w
4194271 (b (d l) (d l))) (w 4194271 (b (w 6057343 l) (w 6057343 l))))))))))) (w 1048573 (b (d (w 2619391 (b (w 3471487 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l)))))
(w 3471487 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (w 6057343 l) (w 6057343 l)))))))) (d (w 2619391 (b (w 3471487 (b (w 4194271 l) (w 4194271 l))) (w 3471487 (b (w 4194271 l)
(w 4194271 l)))))))))))) (w 867871 (b (w 1048447 (b (d (b (w 2619391 (b (w 4194271 l) (w 4194271 l))) (w 2619391 (b (w 4194271 l) (w 4194271 l))))) (d (w 2619391 l)))) (w 1048447
(b (d (b (w 2619391 (b (w 3471487 l) (w 3471487 l))) (w 2619391 (b (w 3471487 l) (w 3471487 l))))) (d (w 2619391 l)))))))))))))))) (w 216967 (b (w 262111 (b (w 499423 (b (w 524221
(b (w 524287 (b (d (b u (d (w 2619391 (b u (d (d (w 10477567 (b u (w 16777183 (b u (d (w 63926143 (b (d (d (d l))) (d (d (d l))))))))))))))))) (d (d (w 2619391 (b (d (d l)) (d (d
l)))))))) (w 524287 (b (d (b (d (w 2619391 (b (d (d (d (d l)))) (d (d (w 10477567 (b (d l) (d l)))))))) (d (w 2619391 (b (d (d l)) (d (d l))))))) (d (d (w 2619391 (b (d l) (d
l))))))))) (w 524221 (b (w 524287 (b (d (b (d (w 2619391 (b (d (d (d l))) (d (d (w 10477567 (b (d l) (d l)))))))) (d (w 2619391 (b (d (d l)) (d (d l))))))) (d (d (w 2619391 (b (d
l) (d l))))))) (w 524287 (b (d (b (d (w 2619391 (b (d (d l)) (d l)))) (d (w 2619391 (b (d l) (d l)))))) (d (d l)))))))) (w 499423 (b (w 524287 (b (w 1048447 (b (w 1048573 (b (w
2096893 (b (w 2619391 (b (d l) (d l))) (w 2619391 (b (d l) (d l))))) (w 2096893 (b (w 2619391 (b (d l) (d l))) (w 2619391 (b (d l) (d l))))))) (w 1048573 (b (d (w 2619391 (b (d l)
(d l)))) (d (w 2619391 l)))))) (w 1048447 (b (d l) (d l))))) (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (w 2619391 l) (w 2619391 l))) (w 2096893 l))) (w 1048573 (b (d
l) (d l))))) (w 1048447 (b (d l) (d l))))))))) (w 262111 (b (w 378583 (b (w 499423 (b (w 524221 (b (w 524287 (b (d (b (d (d (d (d l)))) (d (d (d l))))) (d (d (d l))))) (w 524287 (b
(d (b (d (d (d l))) (d (d l)))) (d (d l)))))) (w 524221 (b (w 524287 (b (d (b (d (d (d l))) (d (d l)))) (d (d l)))) (w 524287 (b (d (b (d (d l)) (d (d l)))) (d (d l)))))))) (w
499423 (b (w 524221 (b (w 524287 (b (w 867871 (b (w 1048573 (b (d (w 2619391 (b (d (w 6942967 l)) (d (w 6942967 l))))) (d (w 2619391 (b (d l) (d l)))))) (w 1048573 (b (d (w 2619391
(b (w 3471487 (b (d l) (d l))) (w 3471487 (b (d l) (w 6057343 l)))))) (d (w 2619391 (b (w 3471487 (b (d l) (d l))) (w 3471487 l)))))))) (w 867871 (b (d (w 2619391 l)) (d (w 2619391
l)))))) (w 524287 (b (w 867871 (b (w 1048573 (b (d (w 2619391 (b (d l) (d l)))) (d (w 2619391 l)))) (w 1048573 (b (d (w 2619391 (b (w 3471487 l) (w 3471487 l)))) (d (w 2619391
l)))))) (w 867871 (b (d l) (d l))))))) (w 524221 (b (w 524287 (b (w 867871 (b (w 1048573 (b (d (w 2619391 (b (d l) (d l)))) (d (w 2619391 l)))) (w 1048573 (b (d (w 2619391 (b (w
3471487 l) (w 3471487 l)))) (d (w 2619391 l)))))) (w 867871 (b (d l) (d l))))) (w 524287 (b (w 867871 (b (w 1048573 (b (d (w 2619391 l)) (d l))) (w 1048573 (b (d (w 2619391 l)) (d
l))))) (w 867871 (b (d l) (d l))))))))))) (w 378583 (b (w 499423 (b (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (d l) (d l))) (w 2096893 l))) (w 1048573 (b (d l) (d
l))))) (w 1048447 (b (d l) (d l))))) (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 l) (w 2096893 l))) (w 1048573 (b (d l) (d l))))) (w 1048447 l))))) (w 499423 (b (w 524287
(b (w 867871 (b (w 1048447 (b (w 1048573 (b (w 2096893 l) (w 2096893 l))) (w 1048573 (b (d l) (d l))))) (w 1048447 (b (w 1048573 (b (w 2096893 l) (w 2096893 l))) (w 1048573 (b (d
l) (d l))))))) (w 867871 (b (w 1048447 (b (d l) (d l))) (w 1048447 (b (d l) (d l))))))) (w 524287 (b (w 867871 (b (w 1048447 (b (w 1048573 (b (w 2096893 l) (w 2096893 l))) (w
1048573 (b (d l) (d l))))) (w 1048447 (b (w 1048573 (b (w 2096893 l) (w 2096893 l))) (w 1048573 (b (d l) (d l))))))) (w 867871 (b (w 1048447 l) (w 1048447 l))))))))))))))))))))) (w
16381 (b (d (w 40927 (b u (d (w 131071 (b (w 216967 (b (w 249727 (b (d (w 524287 (b u (d (d (w 2619391 (b (w 4194271 (b (d (d (w 33548287 l))) (d (d (w 33548287 l))))) (w 4194271
(b (d (w 10477567 (b (d l) (d l)))) (d (w 10477567 (b (d l) (d l))))))))))))) (d (w 524287 (b (d (b (d (w 2619391 (b (w 3995647 (b (w 4194271 (b (d (d l)) (d (d l)))) (w 4194271 (b
(d (d l)) (d (d l)))))) (w 3995647 (b (w 4194271 (b (d (w 10477567 l)) (d l))) (w 4194271 (b (d l) (d l)))))))) (d (w 2619391 (b (w 3995647 (b (w 4194271 (b (d l) (d l))) (w
4194271 (b (d l) (d l))))) (w 3995647 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l)))))))))) (d (d (w 2619391 (b (w 3995647 l) (w 3995647 l)))))))))) (w 249727 (b (w
378583 (b (w 524287 (b (d (b (d (w 4194271 (b u (d (d (w 33548287 (b (d (w 67108351 (b (w 127860223 l) (w 127860223 l)))) (d (w 67108351 (b (w 127860223 l) (w 127860223
l))))))))))) (d (w 4194271 (b (d (d (w 16777183 (b (w 33548287 l) (w 33548287 l))))) (d (d l))))))) (d (d (w 4194271 (b (d l) (d l))))))) (w 524287 (b (w 867871 (b (w 1048573 (b (d
(w 2619391 (b (w 4194271 (b (w 6942967 (b (d (d l)) (d (d l)))) (w 6942967 (b (d (d l)) (d l))))) (w 4194271 (b (w 6942967 (b (w 10477567 (b (d l) (d l))) (w 10477567 (b (d l) (d
l))))) (w 6942967 (b (w 10477567 l) (w 10477567 l)))))))) (d (w 2619391 (b (w 4194271 (b (w 6942967 (b (d l) (d l))) (w 6942967 (b (d l) (d l))))) (w 4194271 (b (w 6942967 l) (w
6942967 l)))))))) (w 1048573 (b (d (w 2619391 (b (w 3471487 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))) (w 3471487 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (w
6057343 (b (d l) (w 10477567 l))) (w 6057343 (b l (w 10477567 l)))))))))) (d (w 2619391 (b (w 3471487 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))) (w 3471487 (b (w
4194271 (b (d l) (d l))) (w 4194271 (b (w 6057343 l) (w 6057343 l)))))))))))) (w 867871 (b (d (w 2619391 (b (w 4194271 l) (w 4194271 l)))) (d (w 2619391 (b (w 3471487 l) (w 3471487
l)))))))))) (w 378583 (b (w 524287 (b (d (b (d (w 3995647 l)) (d (w 3995647 l)))) (d (d l)))) (w 524287 (b (w 867871 (b (w 1048573 (b (d (w 2619391 (b (w 3995647 l) (w 3995647
l)))) (d (w 2619391 l)))) (w 1048573 (b (d (w 2619391 (b (w 3471487 l) (w 3471487 l)))) (d (w 2619391 l)))))) (w 867871 (b (d l) (d l))))))))))) (w 216967 (b (w 249727 (b (d (w
524287 (b (d (b (d (w 2619391 l)) (d l))) (d (d l))))) (d (w 524287 (b (d (b (d l) (d l))) (d l)))))) (w 249727 (b (w 378583 (b (w 524287 (b (d (b (d l) (d l))) (d (d l)))) (w
524287 (b (w 867871 (b (w 1048573 (b (d l) (d l))) (w 1048573 (b (d l) (d l))))) (w 867871 (b (d l) (d l))))))) (w 378583 (b (w 524287 (b (d (b (d l) (d l))) (d l))) (w 524287 (b
(w 867871 (b (w 1048573 l) (w 1048573 l))) (w 867871 l))))))))))))))) (d (w 40927 (b (d (b (w 131071 (b (w 216967 (b (w 249727 (b (w 262111 (b (d (b (w 524287 (b (d l) (d l))) (w
524287 (b (d l) (d l))))) (d (w 524287 (b (w 1048447 l) (w 1048447 l)))))) (w 262111 (b (d (b (w 524287 (b (d l) (d l))) (w 524287 (b (d l) (d l))))) (d l))))) (w 249727 (b (w
262111 (b (d (b (w 524287 (b (w 867871 l) (w 867871 l))) (w 524287 (b (w 867871 l) (w 867871 l))))) (d (w 524287 (b (w 867871 l) (w 867871 l)))))) (w 262111 (b (d (b (w 524287 (b
(w 867871 l) (w 867871 l))) (w 524287 (b (w 867871 l) (w 867871 l))))) (d l))))))) (w 216967 (b (w 249727 (b (w 262111 (b (d l) (d l))) (w 262111 (b (d l) (d l))))) (w 249727 (b (w
262111 (b (d l) (d l))) (w 262111 (b (d l) (d l))))))))) (w 131071 (b (w 216967 (b (w 249727 (b (w 262111 (b (d l) (d l))) (w 262111 (b (d l) (d l))))) (w 249727 (b (w 262111 (b (d
l) (d l))) (w 262111 (b (d l) (d l))))))) (w 216967 (b (w 249727 l) (w 249727 (b (w 262111 (b (d l) (d l))) (w 262111 l))))))))) (d (w 131071 (b (w 216967 (b l (w 249727 l))) (w
216967 l))))))))))) (w 15607 (b (d (w 40927 (b (d (b (w 131071 l) (w 131071 l))) (d (w 131071 l))))) (d (w 40927 (b (d l) (d l))))))))))) (w 2557 (b (w 4513 (b (w 5113 (b u (w 8191
(b u (d (d (d (d l)))))))) (w 5113 (b (w 8191 (b (d (b u (w 31231 (b u (w 40903 (b u (w 72223 (b u (w 131071 (b u (w 216967 (b u (w 262111 (b (w 357703 (b u (w 378361 (b u (w
499711 (b u (w 524221 (b u (w 524287 (b u (w 867871 (b u (d (d (w 3471487 (b (d (w 7995391 (b u (w 10471423 (b (d (w 31981567 (b u (d (w 83771383 (b (w 111087583 (b (d (d (d (d (w
2046820351 (b (w 2147483647 (b (d l) (d l))) (w 2147483647 (b (d l) (d l))))))))) (d (d (d (d l)))))) (w 111087583 (b (d (d (d l))) (d (d (d l))))))))))) (d (w 31981567 (b (d (w
111087583 (b (d l) (d l)))) (d (w 111087583 l)))))))))) (d (w 7995391 (b (w 10471423 (b (w 15990781 (b (w 19396213 (b (d (d (w 83771383 (b (d (d l)) (d l))))) (d (d (w 83771383 (b
(d l) (d l))))))) (w 19396213 (b (d (d (w 83771383 (b (d l) (d l))))) (d (d l)))))) (w 15990781 (b (w 19396213 (b (d (d l)) (d (d l)))) (w 19396213 (b (d (d l)) (d (d l)))))))) (w
10471423 (b (w 19396213 (b (w 31981567 (b (d l) (d l))) (w 31981567 (b (d l) (d l))))) (w 19396213 (b (w 31981567 (b (d l) (d l))) (w 31981567 (b (d l) (d
l)))))))))))))))))))))))))) (w 357703 (b (w 378361 (b u (w 524287 (b u (w 1048447 (b (d (b u (w 2861623 (b (d (w 10471423 (b (d (w 22892983 (b u (d (w 77585077 (b (w 83771383 (b (d
(d (d (d (w 2147483647 l))))) (d (d (d l))))) (w 83771383 (b (d (d (d (d l)))) (d (d (d l))))))))))) (d (w 22892983 (b (d (w 77585077 (b (d l) (w 96860671 (b (d l) (d l)))))) (d (w
77585077 (b (d l) (w 96860671 l)))))))))) (d (w 10471423 (b (d (d l)) (d (d l))))))))) (d (w 2861623 (b (d (w 10471423 (b (d l) (d l)))) (d (w 10471423 l))))))))))) (w 378361 (b (w
499711 (b u (w 524287 (b u (w 1048447 (b (d (b (d (w 7995391 (b (w 12107551 (b u (w 15990781 (b u (d (d (d (d (w 255852511 (b (w 384303103 (b (w 511705021 (b (d l) (d l))) (w
511705021 (b (d l) (d l))))) (w 384303103 (b (d l) (d l))))))))))))) (w 12107551 (b (d (w 31981567 (b (d (d (d (w 384303103 l)))) (d (d (d l)))))) (d (w 31981567 (b (d (d l)) (d (d
l)))))))))) (d (w 7995391 (b (w 12107551 (b (w 15990781 (b (d (d l)) (d l))) (w 15990781 (b (d l) (d l))))) (w 12107551 (b (d l) (d l)))))))) (d (d (w 7995391 l))))))))) (w 499711
(b (w 524287 (b (w 867871 (b u (w 1048447 (b u (w 1048573 (b u (d (w 3471487 (b (d (w 10471423 (b u (w 16777183 (b u (d (w 63963007 (b (w 111087583 (b (w 127926013 (b u (d (d (d (d
(w 2046816223 (b (w 2147483647 (b (d (d l)) (d (d l)))) (w 2147483647 (b (d (d l)) (d (d l)))))))))))) (w 127926013 (b (d (d (d (w 1777401343 (b (w 2147483647 (b (d (d l)) (d l)))
(w 2147483647 (b (d (d l)) (d l)))))))) (d (d (d (w 1777401343 l)))))))) (w 111087583 (b (d (d (d l))) (d (d (d l))))))))))))) (d (w 10471423 (b (w 16777183 (b (d (w 63963007 (b (w
83771383 (b (w 127926013 l) (w 127926013 l))) (w 83771383 (b (w 155170303 l) (w 155170303 l)))))) (d (w 63963007 (b (w 83771383 l) (w 83771383 l)))))) (w 16777183 (b (d (w 63963007
l)) (d (w 63963007 l)))))))))))))))) (w 867871 (b (w 1048447 (b (d (b u (d (w 6942967 (b u (w 10471423 (b (d (d (w 63963007 (b (w 83771383 (b u (w 127926013 (b u (d (d (d (w
1777399807 (b (w 2046816223 (b (w 2147483647 (b (d l) (d l))) (w 2147483647 (b (d l) (d l))))) (w 2046816223 (b (w 2147483647 (b (d l) (d l))) (w 2147483647 l)))))))))))) (w
83771383 (b (d (d (d (d l)))) (d (d (d l))))))))) (d (d (w 63963007 (b (d l) (d l)))))))))))) (d (d (w 6942967 (b (w 10471423 (b (d l) (d l))) (w 10471423 (b (d l) (d l))))))))) (w
1048447 (b (d (b (w 3471487 (b (d (w 10471423 (b (d (d l)) (d (d l))))) (d (w 10471423 (b (d l) (d l)))))) (w 3471487 (b (d (w 10471423 (b (d l) (d l)))) (d (w 10471423 (b (d l) (d
l)))))))) (d (w 3471487 (b (d l) (d l)))))))))) (w 524287 (b (w 867871 (b (w 1048447 (b (w 1048573 (b u (w 2096893 (b u (d (w 6942967 (b (w 7995391 (b u (w 10471423 (b u (w
16777183 (b (w 31981567 (b u (d (d (d (d (d (d l)))))))) (w 31981567 (b (d (d (d (d l)))) (d (d (d l))))))))))) (w 7995391 (b (w 10471423 (b u (w 15990781 (b (w 16777183 (b u (d (d
(d (d (d (d l)))))))) (w 16777183 (b (d (d (d (w 255852511 (b (d (b (d l) (d l))) (d (d l))))))) (d (d (d (w 255852511 l)))))))))) (w 10471423 (b (w 16777183 (b (w 31981567 (b (d
(w 83771383 (b (d (d (d (d l)))) (d (d (d l)))))) (d (w 83771383 (b (d (d l)) (d (d l))))))) (w 31981567 (b (d (w 83771383 (b (d (d l)) (d l)))) (d (w 83771383 (b (d l) (d
l)))))))) (w 16777183 (b (w 31981567 (b (d (d l)) (d (d l)))) (w 31981567 (b (d (d l)) (d (d l))))))))))))))))) (w 1048573 (b (d (d (w 6942967 (b (w 7995391 (b u (w 10471423 (b u
(d (w 31981567 (b (d (d (d (d l)))) (d (d (d l)))))))))) (w 7995391 (b (w 10471423 (b u (w 15990781 (b (d (d (d (d (d (d l)))))) (d (d (d (d l)))))))) (w 10471423 (b (d (w 31981567
(b (d (w 83771383 (b (d (d l)) (d l)))) (d (w 83771383 (b (d l) (d l))))))) (d (w 31981567 (b (d (d l)) (d (d l))))))))))))) (d (d (w 6942967 (b (w 7995391 (b (w 10471423 (b (w
15990781 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l))))) (w 15990781 l))) (w 10471423 (b (w 16777183 l) (w 16777183 l))))) (w 7995391 (b (w 10471423 (b (w 15990781
l) (w 15990781 l))) (w 10471423 (b (w 16777183 l) (w 16777183 l))))))))))))) (w 1048447 (b (w 1048573 (b (w 2096893 (b u (w 3471487 (b (d (w 7995391 (b u (w 10471423 (b (d (w
31981567 (b u (d (w 83771383 (b (w 111087583 (b (d (d (w 511703623 (b (d (d (w 2147483647 (b (d (w 8588877823 l)) (d l))))) (d (d (w 2046820351 (b (w 2147477503 (b (w 2147483647 (b
(d (w 8588877823 l)) (d l))) (w 2147483647 (b (d l) (d l))))) (w 2147477503 (b (w 2147483647 (b (d l) (d l))) (w 2147483647 (b (d l) (d l))))))))))))) (d (d (w 511703623 (b (d l)
(d l))))))) (w 111087583 (b (d (d (w 511703623 (b (d l) (d l))))) (d (d (w 511703623 (b l (d l))))))))))))) (d (w 31981567 (b (d (w 111087583 (b (d l) (d l)))) (d (w 111087583 (b
(d l) (d l)))))))))))) (d (w 7995391 (b (w 10471423 (b (w 15990781 (b (d (d (w 77585077 (b (w 83771383 (b (d l) (d l))) (w 83771383 (b (d l) (d l))))))) (d (d (w 77585077 (b (w
83771383 l) (w 83771383 (b (d l) (d l))))))))) (w 15990781 (b (d (d (w 77585077 l))) (d (d l)))))) (w 10471423 (b (d (w 31981567 (b (d l) (d l)))) (d (w 31981567 (b (d l) (d
l))))))))))))) (w 2096893 (b (w 3471487 (b (d (w 7995391 (b (w 10471423 (b (w 15990781 (b (w 16777183 (b (d (d l)) (d (d l)))) (w 16777183 (b (d (d l)) (d (d l)))))) (w 15990781 (b
(w 16777183 (b (d (d l)) (d (d l)))) (w 16777183 (b (d (d l)) (d l))))))) (w 10471423 (b (w 16777183 (b (w 31981567 l) (w 31981567 l))) (w 16777183 (b (w 31981567 l) (w 31981567
l)))))))) (d (w 7995391 (b (w 10471423 (b (w 15990781 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l))))) (w 15990781 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d
l) (d l))))))) (w 10471423 (b (w 16777183 (b (w 31981567 l) (w 31981567 l))) (w 16777183 (b (w 31981567 l) (w 31981567 l)))))))))) (w 3471487 (b (d (w 7995391 (b (w 10471423 (b (w
15990781 (b (w 16777183 (b (d l) (d l))) (w 16777183 l))) (w 15990781 l))) (w 10471423 (b (w 16777183 l) (w 16777183 l)))))) (d (w 7995391 (b (w 10471423 (b (w 15990781 l) (w
15990781 l))) (w 10471423 (b (w 16777183 l) (w 16777183 l)))))))))))) (w 1048573 (b (d (w 3471487 (b (d (w 7995391 (b (w 10471423 (b (w 15990781 (b (d l) (d l))) (w 15990781 l)))
(w 10471423 (b (d l) (d l)))))) (d (w 7995391 (b (w 10471423 (b (w 15990781 l) (w 15990781 l))) (w 10471423 (b (d l) (d l))))))))) (d (w 3471487 (b (d l) (d l)))))))))) (w 867871
(b (w 1048447 (b (d (b (d (w 6942967 (b (w 7995391 (b (w 10471423 l) (w 10471423 l))) (w 7995391 l)))) (d (w 6942967 l)))) (d (d l)))) (w 1048447 (b (d (b (w 3471487 (b (d l) (d
l))) (w 3471487 (b (d l) (d l))))) (d (w 3471487 l)))))))))))))))))))))))))))) (d (w 31231 (b (w 40903 (b (d (w 131071 (b (w 216967 (b l (d l))) (w 216967 l)))) (d (w 131071 l))))
(w 40903 (b (w 72223 (b (w 131071 l) (w 131071 l))) (w 72223 (b (w 131071 l) (w 131071 l)))))))))) (w 8191 (b (d (b (w 31231 (b (d (d (w 131071 (b (w 216967 l) (w 216967 l))))) (d
(w 72223 (b (w 131071 l) (w 131071 l)))))) (w 31231 (b (d (d l)) (d (w 72223 l)))))) (d (w 31231 (b (d l) (d l)))))))))) (w 4513 (b (w 8191 (b (d (b (d (w 40927 l)) (d l))) (d (d
l)))) (w 8191 (b (d (b (w 31231 l) (w 31231 l))) (d (w 31231 l)))))))))) (w 1951 (b (d (w 5119 (b (w 8191 (b (w 15607 (b (w 16381 (b (d l) (d l))) (w 16381 (b (d l) (d l))))) (w
15607 l))) (w 8191 (b (w 11839 (b (w 15607 l) (w 15607 (b (w 16381 (b (w 20479 l) (w 20479 l))) (w 16381 l))))) (w 11839 (b l (w 15607 l)))))))) (d (w 4513 (b (w 5119 (b (w 8191 (b
(d l) (d l))) (w 8191 l))) (w 5119 (b (w 8191 (b (d l) (d l))) (w 8191 l)))))))))))) (w 739 (b (d (w 1951 (b (d (d (w 8191 (b (w 11743 (b (w 15607 l) (w 15607 l))) (w 11743 l)))))
(d (d l))))) (w 1279 (b (w 1951 (b (w 2557 (b (d (b (w 8191 (b (w 11743 (b (w 15607 (b (w 16381 (b (d l) (d l))) (w 16381 (b (d l) (d l))))) (w 15607 (b (w 16381 (b (d l) (d l)))
(w 16381 l))))) (w 11743 (b (w 15607 l) (w 15607 l))))) (w 8191 (b (w 11743 (b (w 15607 l) (w 15607 l))) (w 11743 l))))) (d (w 8191 l)))) (w 2557 (b (w 4513 (b (w 5113 (b (w 8191
l) (w 8191 l))) (w 5113 (b (w 8191 l) (w 8191 l))))) (w 4513 (b (w 8191 l) (w 8191 l))))))) (w 1951 (b (d (w 5119 l)) (d (w 4513 l)))))))))))) (w 487 (b (w 739 (b (w 1471 (b (d (d
(w 8191 l))) (d (d l)))) (w 919 (b (d (d (d l))) (w 1279 (b (w 1471 (b (w 2557 (b (d (b (w 8191 l) (w 8191 l))) (d (w 8191 l)))) (w 2557 (b (d l) (d l))))) (w 1471 (b (d (w 5119
l)) (d (w 5119 l)))))))))) (w 739 (b (w 1471 (b (w 1951 (b (d l) (d l))) (w 1951 (b (d l) (d l))))) (w 919 (b (d (w 1951 (b (d l) (d l)))) (w 1279 (b (w 1471 (b (w 1951 (b (w 2557
(b (d l) (d l))) (w 2557 (b (w 4513 l) (w 4513 l))))) (w 1951 (b (w 2557 (b (d l) (d l))) (w 2557 l))))) (w 1471 (b (w 1951 (b (d l) (d l))) (w 1951 (b (d l) (d
l))))))))))))))))))))) (w 73 (b (w 127 (b (w 229 (b u (w 367 (b u (w 619 (b u (w 919 (b u (w 991 (b u (w 1279 (b u (w 1459 (b u (w 1471 (b u (w 2539 (b u (w 2851 (b (w 5119 (b u (w
5701 (b u (w 5839 (b u (w 8191 (b u (w 9343 (b u (w 10159 (b u (w 18541 (b u (w 20479 (b u (w 22807 (b u (w 40639 (b (d (w 131071 (b (w 149503 (b (d (w 524287 (b u (d (d (w 4194271
(b (d (d (d l))) (d (d l))))))))) (d (w 524287 (b (d (b (d (w 4194271 l)) (d (w 4194271 l)))) (d (d l))))))) (w 149503 (b (d (w 524287 (b (d (b (d (d l)) (d l))) (d (d l))))) (d (w
524287 (b (d l) (d l))))))))) (w 74167 (b (w 81919 (b (w 131071 (b (d (d (w 524287 (b (w 655351 (b (w 1048573 (b (d (w 4194271 (b (w 5242807 (b (d l) (d l))) (w 5242807 (b (d l) (d
l)))))) (d (w 4194271 (b (w 5242807 l) (w 5242807 l)))))) (w 1048573 (b (d (w 4194271 l)) (d (w 4194271 l)))))) (w 655351 (b (d (d l)) (d (d l)))))))) (d (d (w 524287 (b (w 655351
(b (w 1048573 (b (d l) (d l))) (w 1048573 l))) (w 655351 (b (d l) (d l))))))))) (w 131071 (b (d (d (w 524287 (b (d l) (d l))))) (d (d l)))))) (w 81919 (b (w 131071 (b (w 149503 (b
(d (w 524287 (b (w 655351 (b (w 724153 (b (w 1048573 (b (d l) (d l))) (w 1048573 (b (d l) (d l))))) (w 724153 (b (w 1048573 (b (d l) (d l))) (w 1048573 (b (d l) (d l))))))) (w
655351 (b (w 724153 (b (d l) (d l))) (w 724153 (b (d l) (d l)))))))) (d (w 524287 (b (w 655351 (b (w 724153 (b (w 1048573 l) (w 1048573 l))) (w 724153 (b (w 1048573 l) (w 1048573
l))))) (w 655351 (b (w 724153 (b l (d l))) (w 724153 l)))))))) (w 149503 (b (d (w 524287 (b (w 655351 (b (w 724153 (b (w 1048573 l) (w 1048573 l))) (w 724153 (b l (w 1048573 l)))))
(w 655351 l)))) (d (w 524287 l)))))) (w 131071 (b (w 149503 (b (d (w 524287 (b (w 724153 l) (w 724153 l)))) (d (w 524287 l)))) (w 149503 (b (d (w 524287 l)) (d (w 524287
l)))))))))))))))))))))))))))))) (w 3967 (b (w 5119 (b u (w 5839 (b u (w 7933 (b (w 8191 (b u (w 9343 (b u (w 10159 (b u (w 18541 (b u (w 20479 (b u (w 26863 (b u (w 29209 (b u (w
40639 (b u (w 63463 (b u (w 74167 (b u (w 81919 (b (w 94207 (b u (w 131071 (b u (w 149503 (b u (d (w 429823 (b u (w 524287 (b u (w 655351 (b u (w 1015423 (b u (w 1158217 (b u (d (w
2991103 (b u (w 4632871 (b (d (b u (d (w 30146191 (b u (w 37062967 (b u (d (d (w 167770111 (b (d (d (d (w 2147483647 l)))) (d (w 482339071 (b (d l) (d l))))))))))))))) (d (w
11960173 (b (d (d (d l))) (d (w 30146191 (b (w 38273023 (b (w 60292381 (b (d l) (d l))) (w 60292381 (b (d l) (d l))))) (w 38273023 (b (d l) (d l))))))))))))))))))))))))))))))) (w
94207 (b (w 131071 (b u (w 149503 (b u (d (w 524287 (b u (w 741679 (b (w 1015423 (b u (w 1483357 (b u (d (d (d (d l)))))))) (w 1015423 (b (w 1310719 (b (d (d (w 8123383 (b u (w
10485751 (b u (d (w 23928577 (b (w 38273023 (b (w 47857153 (b u (d (d (d (d (d (w 2147483647 l)))))))) (w 47857153 (b (d (d (d (w 593007031 (b (d l) (d l)))))) (d (d (d l))))))) (w
38273023 (b (d (d (w 257917441 (b (d l) (d l))))) (w 55016887 (b (d (d l)) (d (d l))))))))))))))) (d (d (w 8123383 (b (w 10403839 (b (d l) (d l))) (w 10403839 (b (d l) (d
l))))))))) (w 1158217 (b (w 1310719 (b (d (d (d (w 10485751 (b (d (w 23928577 (b (d (b (d (d (d l))) (d (d l)))) (d (d (d l)))))) (d (w 23928577 (b (d (b (d l) (d l))) (d (d
l)))))))))) (d (d (w 10403839 (b (d l) (d l))))))) (w 1310719 (b (d (w 4632871 (b (d (b (w 10485751 (b (d l) (d l))) (w 10485751 (b (d l) (d l))))) (d (w 10485751 (b (d l) (d
l))))))) (d (w 4632871 (b (d l) (d l))))))))))))))))))) (w 131071 (b (w 149503 (b u (w 235519 (b (d (w 524287 (b u (w 1015423 (b u (w 1158217 (b u (d (w 4194271 (b (w 4632871 (b (d
(b u (d (w 33554167 (b (w 37062967 (b (d (d (d l))) (d (d (d l))))) (w 37062967 (b (d (d (d l))) (d (d l))))))))) (d (d (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b
(d l) (d l))))))))) (w 4632871 (b (d (b (d (w 33292033 (b (d l) (d l)))) (d (w 33292033 (b l (w 37062967 l)))))) (d (d (w 33292033 l))))))))))))))) (w 429823 (b (w 524287 (b (w
1015423 (b u (w 1048573 (b u (w 1310719 (b u (d (w 3438583 (b (w 4194271 (b (d (w 10403839 (b u (w 16777183 (b u (w 33554167 (b (w 40616959 (b u (d (w 128958847 (b (w 167771839 (b
(d (d (w 1073733343 (b (d (w 2147483647 (b u (w 4126683103 (b (d (d (d (d (d (d l)))))) (d (d (d (d l))))))))) (d (w 2147483647 (b (w 4126683103 (b (d (d (d l))) (d (d (d l))))) (w
4126683103 (b (d (d l)) (d (d l))))))))))) (d (w 671083339 (b (d (w 2147483647 l)) (w 1073733343 (b (d (w 2147483647 (b (w 4126683103 l) (w 4126683103 l)))) (d l)))))))) (w
167771839 (b (d (d (w 1073733343 (b (d l) (d l))))) (d (w 665845759 (b (w 1073733343 l) (w 671083339 (b (d l) (w 1073733343 l))))))))))))) (w 40616959 (b (d (d (d (d (d l))))) (d
(w 128958847 (b (w 167771839 (b (d (d l)) (d (d l)))) (w 167771839 (b (d (d l)) (d (w 665845759 l)))))))))))))))) (d (w 10403839 (b (w 16777183 (b (d (w 67108351 (b (w 83230711 (b
(d l) (d l))) (w 83230711 (b (d l) (d l)))))) (d (w 67108351 (b (w 83230711 l) (w 83230711 l)))))) (w 16777183 (b (w 33292033 (b (w 40616959 (b (d l) (d l))) (w 40616959 (b (w
67108351 (b (d l) (d l))) (w 67108351 (b (w 128958847 l) (w 128958847 l))))))) (w 33292033 (b (w 40616959 (b (d l) (d l))) (w 40616959 (b (w 67108351 l) (w 67108351 l))))))))))))
(w 4194271 (b (d (w 8596459 (b (w 16777183 (b (w 33554167 (b (d (w 128958847 l)) (d (w 128958847 l)))) (w 33554167 (b (d (w 128958847 l)) (d l))))) (w 10403839 (b (w 16777183 (b (w
33554167 (b (d (w 83230711 (b (d l) (d l)))) (d (w 83230711 l)))) (w 33554167 (b (d l) (d l))))) (w 16777183 (b (w 33554167 (b (w 40616959 (b (d l) (d l))) (w 40616959 (b (d l) (d
l))))) (w 33554167 (b (w 40616959 (b (d l) (d l))) (w 40616959 (b (d l) (d l)))))))))))) (d (w 8596459 (b (w 16777183 (b (w 33292033 (b l (d l))) (w 33292033 l))) (w 10403839 (b (w
16777183 (b (d l) (d l))) (w 16777183 (b (w 33292033 l) (w 33292033 l))))))))))))))))))) (w 1015423 (b (w 1310719 (b (d (w 3438583 (b (w 4194271 (b (w 8123383 (b (w 10485751 (b u
(d (w 33554167 (b (d (d (d (d l)))) (d (d (d l)))))))) (w 10485751 (b (d (w 33554167 (b (d (d (w 257917441 l))) (d (d l))))) (d (w 33554167 (b (d (d l)) (d (d l))))))))) (w 8123383
(b (w 10485751 (b (d (w 33292033 (b (d l) (d l)))) (d (w 33292033 (b (d l) (d l)))))) (w 10485751 (b (d (w 33292033 (b (d l) (d l)))) (d (w 33292033 l)))))))) (w 4194271 (b (w
8123383 (b (w 10485751 (b (d (w 33554167 (b (d l) (d l)))) (d (w 33554167 (b (d l) (d l)))))) (w 10485751 (b (d (w 33554167 (b (d l) (d l)))) (d (w 33554167 l)))))) (w 8123383 (b
(w 10485751 (b (d (w 33292033 l)) (d (w 33292033 l)))) (w 10485751 (b (d (w 33292033 l)) (d l)))))))))) (d (w 3438583 (b (w 4194271 (b (w 8123383 (b (w 10403839 (b (d l) (d l))) (w
10403839 (b (d l) (d l))))) (w 8123383 (b (w 10403839 (b (d l) (d l))) (w 10403839 (b (d l) (d l))))))) (w 4194271 (b (w 8123383 (b (w 8596459 (b (d l) (w 10403839 (b (d l) (d
l))))) (w 8596459 (b (d l) (w 10403839 (b l (d l))))))) (w 8123383 (b (w 8596459 (b (d l) (w 10403839 l))) (w 8596459 (b (d l) (w 10403839 l)))))))))))) (w 1310719 (b (d (w 3438583
(b (w 4194271 (b (d (w 10485751 (b (d l) (d l)))) (d (w 10485751 l)))) (w 4194271 (b (d (w 10485751 l)) (d l)))))) (d (w 3438583 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l)
(d l)))))))))))) (w 524287 (b (w 741679 (b (w 1015423 (b (w 1048573 (b u (w 1483357 (b u (d (w 4194271 (b (w 8123383 (b (d (w 16777183 (b (w 33554167 (b (d (d l)) (d (d l)))) (w
33554167 (b (d (d l)) (d (d l))))))) (d (w 16777183 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l)))))))) (w 8123383 (b (w 12058531 (b (w 16777183 (b (d (d l)) (d l)))
(w 16777183 (b (d (w 67108351 l)) (d l))))) (w 12058531 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l)))))))))))))) (w 1048573 (b (w 1483357 (b u (d (w 4194271 (b (d (d
(d (w 33554167 (b (d l) (d l)))))) (d (w 12058531 (b (d l) (d l))))))))) (w 1483357 (b (d (b (w 4194271 (b (d (d (w 16777183 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d
l))))))) (d (w 12058531 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l)))))))) (w 4194271 (b (d (d (w 16777183 (b (w 33554167 l) (w 33554167 l))))) (d (w 12058531 (b (w
16777183 l) (w 16777183 l)))))))) (d (w 4194271 (b (d (d l)) (d (w 12058531 l))))))))))) (w 942079 (b (w 1015423 (b (w 1048573 (b u (d (w 4194271 (b (w 8123383 (b (d (w 16777183 (b
(w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 l))) (w 33554167 l)))) (d (w 16777183 (b (w 33554167 l) (w 33554167 l)))))) (w 8123383 (b (d (w 16777183 (b (w 33292033 l)
(w 33292033 l)))) (d (w 16777183 (b (w 33292033 l) (w 33292033 l))))))))))) (w 1048573 (b (w 1158217 (b (d (w 4194271 (b u (d (d (w 33292033 (b u (d (w 67108351 (b (d (d (d (w
536866807 (b (d (d (w 2147477503 (b (w 2147483647 (b (w 4261412863 l) (w 4261412863 l))) (w 2147483647 (b (w 4261412863 l) (w 4261412863 l))))))) (d (d l))))))) (d (d (d (d
l)))))))))))))) (d (w 4194271 (b (w 4632871 (b (d (b (d (w 33554167 (b (d l) (d l)))) (d (w 33554167 l)))) (d (d (w 33554167 l))))) (w 4632871 (b (d (b (d (w 33292033 l)) (d (w
33292033 l)))) (d (d l))))))))) (w 1158217 (b (d (w 4194271 (b (d (d (w 16777183 (b (w 33554167 l) (w 33554167 l))))) (d (d l))))) (d (w 4194271 (b (w 4632871 (b (d (b (w 16777183
l) (w 16777183 l))) (d (w 16777183 l)))) (w 4632871 (b (d l) (d l)))))))))))) (w 1015423 (b (w 1048573 (b (w 1074559 (b (d (b u (w 4194271 (b u (w 8123383 (b u (d (d (w 33292033 (b
(w 34385887 (b u (d (d (w 137543551 (b u (d (d (d (w 2147477503 (b (w 2147483647 (b (d (d (d (d l)))) (d (d (d l))))) (w 2147483647 (b (d (d (d l))) (d (d l))))))))))))))) (w
34385887 (b (w 67108351 (b u (d (w 257917441 (b u (d (d (d (w 2147477503 (b (w 2147483647 (b (w 4126679071 (b (d (d l)) (w 4261412863 (b (d (d l)) (w 8522760703 (b (d l) (d
l))))))) (w 4126679071 (b (d l) (w 4261412863 (b (d l) (w 8522760703 l))))))) (w 2147483647 (b (w 4126679071 (b (d (d l)) (w 4261412863 (b (d (d l)) (w 8522760703 l))))) (w
4126679071 (b (d l) (w 4261412863 (b (d l) (w 8522760703 l))))))))))))))))) (w 67108351 (b (d (w 137543551 (b (w 257917441 (b (d (w 536866807 (b (d (d (w 2147477503 (b (w
2147483647 (b (d (d l)) (d l))) (w 2147483647 (b (d (d l)) (d l))))))) (d (d (w 2147477503 (b (w 2147483647 (b (d l) (d l))) (w 2147483647 (b (d l) (d l)))))))))) (d (w 536866807
(b (d (d l)) (d (d l))))))) (w 257917441 (b (d (w 536866807 (b (d (d l)) (d l)))) (d (w 536866807 (b (d l) (d l))))))))) (d (w 137543551 (b (w 257917441 (b (d (d l)) (d (d l)))) (w
257917441 (b (d l) (d l)))))))))))))))))))) (w 1310719 (b (d (w 2991103 (b u (w 4194271 (b u (w 8123383 (b (w 10485751 (b u (w 12058531 (b u (d (w 33292033 (b (w 38273023 (b (d (d
(d (d (d l))))) (d (d (d (w 612366631 l)))))) (w 38273023 (b (w 67108351 (b (d (d (d l))) (d (d (d l))))) (w 67108351 (b (d (d (w 303792127 l))) (d (d l))))))))))))) (w 10485751 (b
(w 12058531 (b (d (w 38273023 (b u (d (d (w 257917441 (b (d (w 612366631 (b (d l) (d l)))) (w 303792127 (b (d (d l)) (w 593007031 (b (d l) (w 612366631 (b (d l) (d l))))))))))))))
(d (w 33292033 (b (w 38273023 (b (d (d (d (d l)))) (d (d (d l))))) (w 38273023 (b (w 67108351 (b (d (w 257917441 (b (d l) (d l)))) (d (w 257917441 l)))) (w 67108351 (b (d (w
257917441 l)) (d (w 257917441 l))))))))))) (w 12058531 (b (d (w 38273023 (b (d (d (w 257917441 l))) (d (d l))))) (d (w 33292033 (b (w 38273023 (b (d (d l)) (d (d l)))) (w 38273023
(b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))))))))))))))))) (d (w 2991103 (b (w 4194271 (b (w 8123383 (b (d (w 23928823 (b (w 33554167 (b (w 38273023 (b (d (w
83885839 (b (d l) (d l)))) (d (w 83885839 l)))) (w 38273023 (b (d (w 83885839 l)) (d l))))) (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l)))))))) (d (w
23928823 (b (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l)))))))))) (w 8123383 (b
(d (w 23928823 (b (w 38273023 l) (w 38273023 l)))) (d (w 23928823 (b (w 38273023 l) (w 38273023 l)))))))) (w 4194271 (b (w 8123383 (b (w 10403839 (b (d (w 33554167 l)) (d (w
29911039 (b l (w 33554167 l)))))) (w 10403839 (b (d (w 33554167 l)) (d (w 29911039 l)))))) (w 8123383 (b (w 10403839 (b (w 12058531 (b (d l) (d l))) (w 12058531 (b (d l) (d l)))))
(w 10403839 (b (w 12058531 (b (d l) (d l))) (w 12058531 (b (d l) (d l)))))))))))))))) (w 1074559 (b (d (b (w 4194271 (b (w 4298233 (b (w 8123383 (b u (d (w 16777183 (b u (w
33554167 (b (d (d (w 257917441 (b (d (d l)) (d (d l)))))) (d (d (w 257917441 (b (d l) (d l)))))))))))) (w 8123383 (b (d (w 16777183 (b (w 33554167 (b (d (w 68771743 (b (d (d l)) (d
(d l))))) (d (w 68771743 (b (d (d l)) (d (d l))))))) (w 33554167 (b (d (w 68771743 (b (d l) (d l)))) (d (w 68771743 (b (d l) (d l))))))))) (d (w 16777183 (b (w 33554167 (b (d (w
68771743 (b (d l) (d l)))) (d l))) (w 33554167 (b (d l) (d l)))))))))) (w 4298233 (b (w 8123383 (b (d (w 16777183 (b (w 33292033 (b (d (d (d l))) (d (w 67108351 (b (d (d l)) (d
l)))))) (w 33292033 (b (d (d l)) (d (w 67108351 (b (d l) (d l))))))))) (d (w 16777183 (b (w 33292033 (b (d l) (d l))) (w 33292033 (b (d l) (d l)))))))) (w 8123383 (b (d (w 16777183
(b (w 33292033 (b (d l) (d l))) (w 33292033 (b l (d l)))))) (d (w 16777183 (b (w 33292033 l) (w 33292033 l)))))))))) (w 4194271 (b (w 8123383 (b (d (w 16777183 (b (w 33554167 l) (w
33554167 l)))) (d (w 16777183 (b (w 33554167 l) (w 33554167 l)))))) (w 8123383 (b (d l) (d l))))))) (w 1310719 (b (d (w 2991103 (b (w 4194271 (b (w 8123383 (b (w 10485751 (b (w
16777183 (b (w 23928823 (b (w 33554167 (b (w 38273023 (b (d (d l)) (d l))) (w 38273023 (b (d l) (d l))))) (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d
l))))))) (w 23928823 (b (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))))))) (w
16777183 (b (w 23928823 (b (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l)))))))
(w 23928823 (b (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 33554167 (b (w 38273023 l) (w 38273023 l))))))))) (w 10485751 (b (w 16777183 (b (w
23928823 (b (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 l))))) (w 23928823 (b (w 33554167 (b
(w 38273023 (b (d l) (d l))) (w 38273023 l))) (w 33554167 l))))) (w 16777183 (b (w 23928823 (b (w 33554167 l) (w 33554167 l))) (w 23928823 (b (w 33554167 l) (w 33554167 l)))))))))
(w 8123383 (b (w 10485751 (b (w 16777183 (b (w 23928823 (b (w 38273023 l) (w 38273023 l))) (w 23928823 (b (w 38273023 l) (w 38273023 l))))) (w 16777183 (b (w 23928823 (b (w
38273023 l) (w 38273023 l))) (w 23928823 l))))) (w 10485751 (b (w 16777183 (b (w 23928823 (b (w 38273023 l) (w 38273023 l))) (w 23928823 l))) (w 16777183 (b (w 23928823 l) (w
23928823 l))))))))) (w 4194271 (b (w 8123383 (b (w 10485751 (b (w 16777183 (b (w 33554167 l) (w 33554167 l))) (w 16777183 (b (w 33554167 l) (w 33554167 l))))) (w 10485751 (b (w
16777183 (b (w 33554167 l) (w 33554167 l))) (w 16777183 (b (w 33554167 l) (w 33554167 l))))))) (w 8123383 (b (w 10485751 (b (w 12058531 (b (w 16777183 (b (d l) (d l))) (w 16777183
(b (w 33292033 l) (w 33292033 l))))) (w 12058531 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (w 33292033 l) (w 33292033 l))))))) (w 10485751 (b (w 12058531 (b (w 16777183 l) (w
16777183 (b (w 33292033 l) (w 33292033 l))))) (w 12058531 (b (w 16777183 l) (w 16777183 l)))))))))))) (d (w 2991103 (b (w 4194271 (b (w 8123383 (b (d l) (d l))) (w 8123383 (b (d l)
(d l))))) (w 4194271 (b (w 8123383 (b (w 10403839 (b (w 16777183 l) (w 16777183 l))) (w 10403839 (b l (w 16777183 l))))) (w 8123383 (b (w 10403839 l) (w 10403839 l)))))))))))))) (w
1048573 (b (w 1074559 (b (d (b (w 4194271 (b (w 4298233 (b (d (d (w 33554167 (b (d (w 128958847 (b (d (d l)) (d (d l))))) (d (w 128958847 (b (d l) (d l)))))))) (d (d (w 33554167 (b
(d l) (d l))))))) (w 4298233 (b (d (d (w 33292033 (b (d l) (d l))))) (d (d (w 33292033 l))))))) (w 4194271 (b (d (d (d l))) (d (d l)))))) (w 1158217 (b (w 1310719 (b (d (w 2991103
(b u (w 4194271 (b (d (w 10485751 (b u (d (w 33554167 (b (d (w 106555963 (b (d (d l)) (d (d l))))) (d (w 106555963 (b (d l) (d l)))))))))) (d (w 10485751 (b (w 12058531 (b (d (d (d
(d l)))) (d (w 33292033 (b (d (w 106555963 l)) (d (w 67108351 (b (w 106555963 l) (w 106555963 l))))))))) (w 12058531 (b (d (d (d l))) (d (w 33292033 (b (d l) (d l)))))))))))))) (d
(w 2991103 (b (w 4194271 (b (d (d (w 23928823 (b (w 33554167 l) (w 33554167 l))))) (d (d (w 23928823 l))))) (w 4194271 (b (d (w 10403839 (b (d l) (d l)))) (d (w 10403839 (b (w
12058531 (b (d l) (d l))) (w 12058531 (b (d l) (d l))))))))))))) (w 1310719 (b (d (w 2991103 (b (w 4194271 (b (w 4632871 (b (d (b (w 10485751 (b (d (w 23928823 (b (w 33554167 (b (d
(w 74125927 (b (d l) (d l)))) (d (w 74125927 (b (d l) (d l)))))) (w 33554167 (b (d (w 74125927 (b (d l) (d l)))) (d (w 74125927 l))))))) (d (w 23928823 (b (w 33554167 (b (d l) (d
l))) (w 33554167 (b (d l) (d l)))))))) (w 10485751 (b (d (w 23928823 (b (w 33554167 (b (w 37062967 (b (d l) (d l))) (w 37062967 (b (d l) (d l))))) (w 33554167 (b (w 37062967 (b (d
l) (d l))) (w 37062967 (b (d l) (d l)))))))) (d (w 23928823 (b (w 33554167 (b (w 37062967 (b (d l) (d l))) (w 37062967 (b (d l) (d l))))) (w 33554167 (b (w 37062967 (b (d l) (d
l))) (w 37062967 l)))))))))) (d (w 10485751 (b (d (w 23928823 (b (w 33554167 (b (w 38273023 l) (w 38273023 l))) (w 33554167 l)))) (d (w 23928823 (b (w 33554167 l) (w 33554167
l))))))))) (w 4632871 (b (d (b (w 10485751 (b (d (w 23928823 (b (d l) (d l)))) (d (w 23928823 (b (d l) (d l)))))) (w 10485751 (b (d (w 23928823 (b (w 37062967 l) (w 37062967 l))))
(d (w 23928823 l)))))) (d (w 10485751 (b (d (w 23928823 l)) (d l)))))))) (w 4194271 (b (w 4632871 (b (d (b (w 10485751 (b (d (w 33554167 l)) (d (w 33554167 l)))) (w 10485751 (b (d
(w 33554167 l)) (d (w 33554167 l)))))) (d (w 10485751 (b (d (w 33554167 l)) (d l)))))) (w 4632871 (b (d (b (w 10485751 (b (w 12058531 (b (d l) (d l))) (w 12058531 (b (d l) (d
l))))) (w 10485751 (b (w 12058531 (b (d l) (d l))) (w 12058531 (b (d l) (d l))))))) (d (w 10485751 (b (w 12058531 (b (d l) (d l))) (w 12058531 (b (d l) (d l))))))))))))) (d (w
2991103 (b (w 4194271 (b (w 4632871 (b (d (b (d l) (d l))) (d (d l)))) (w 4632871 (b (d (b (d l) (d l))) (d (d l)))))) (w 4194271 (b (w 4632871 (b (d (b (w 10403839 (b (d l) (d
l))) (w 10403839 (b l (d l))))) (d (w 10403839 (b l (d l)))))) (w 4632871 (b (d l) (d l)))))))))))))) (w 1074559 (b (d (b (w 4194271 (b (w 4298233 (b (d (w 16777183 l)) (d (w
16777183 l)))) (w 4298233 (b (d (w 16777183 l)) (d (w 16777183 l)))))) (w 4194271 (b (d l) (d l))))) (w 1158217 (b (w 1310719 (b (d (w 2991103 (b (w 4194271 (b (d (w 10485751 (b (w
16777183 (b (w 23928823 (b (w 33554167 l) (w 33554167 l))) (w 23928823 l))) (w 16777183 (b (w 23928823 l) (w 23928823 l)))))) (d (w 10485751 (b (w 16777183 l) (w 16777183 l))))))
(w 4194271 (b (d (w 10485751 (b (w 16777183 (b (w 33554167 l) (w 33554167 l))) (w 16777183 l)))) (d (w 10485751 (b (w 12058531 (b (w 16777183 l) (w 16777183 l))) (w 12058531 (b l
(w 16777183 l))))))))))) (d (w 2991103 (b (w 4194271 (b (d (d l)) (d l))) (w 4194271 (b (d (w 10403839 l)) (d l)))))))) (w 1310719 (b (d (w 2991103 (b (w 4194271 (b (w 4632871 (b
(d (b (w 10485751 (b (w 16777183 l) (w 16777183 l))) (w 10485751 l))) (d (w 10485751 l)))) (w 4632871 (b (d l) (d l))))) (w 4194271 (b (w 4632871 (b (d (b (w 10485751 l) (w
10485751 l))) (d (w 10485751 l)))) (w 4632871 (b (d l) (d l)))))))) (d (w 2991103 (b (w 4194271 (b (w 4632871 (b (d l) (d l))) (w 4632871 (b (d l) (d l))))) (w 4194271 (b (w
4632871 (b (d l) (d l))) (w 4632871 (b (d l) (d l)))))))))))))))))))))) (w 741679 (b (w 1015423 (b (w 1483357 (b (d (b (w 4194271 (b (w 8123383 (b (d l) (d l))) (w 8123383 (b (w
12058531 l) (w 12058531 l))))) (w 4194271 (b (w 8123383 l) (w 8123383 l))))) (d (w 4194271 (b (w 8123383 l) (w 8123383 l)))))) (w 1483357 (b (d (b (w 4194271 (b (d l) (d l))) (w
4194271 (b (d l) (d l))))) (d (w 4194271 l)))))) (w 942079 (b (w 1015423 (b (d (d (w 4194271 (b (w 8123383 l) (w 8123383 l))))) (w 1158217 (b (d (w 4194271 l)) (d (w 4194271
l)))))) (w 1015423 (b (w 1074559 (b (d (b (w 4194271 (b (w 4298233 (b (w 8123383 l) (w 8123383 l))) (w 4298233 (b (w 8123383 l) (w 8123383 l))))) (w 4194271 l))) (w 1310719 (b (d
(w 2991103 (b (w 4194271 (b (w 8123383 l) (w 8123383 l))) (w 4194271 (b (w 8123383 l) (w 8123383 l)))))) (d (w 2991103 (b (w 4194271 l) (w 4194271 l)))))))) (w 1074559 (b (d (b (w
4194271 l) (w 4194271 l))) (w 1158217 (b (w 1310719 (b (d (w 2991103 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l)))))) (d (w 2991103 (b (w 4194271 l) (w 4194271 l))))))
(w 1310719 (b (d (w 2991103 (b (w 4194271 l) (w 4194271 l)))) (d (w 2991103 (b (w 4194271 l) (w 4194271 l)))))))))))))))))))))))) (w 149503 (b (w 235519 (b (d (w 524287 (b u (w
1015423 (b (d (d (d (w 8123383 (b (d (d l)) (d (d l))))))) (d (d (d l)))))))) (d (w 524287 (b (w 942079 (b (w 1015423 (b (w 1048573 (b (d (d (w 8123383 (b (d (d l)) (d (d l))))))
(d (d (w 8123383 l))))) (w 1048573 (b (d (d (d l))) (d (d (d l))))))) (w 1015423 (b (w 1048573 (b (w 1310719 (b (d (w 2991103 (b (d (w 8123383 (b (w 10485751 (b (d (w 23928823 l))
(d l))) (w 10485751 (b (d l) (d l)))))) (d (w 8123383 (b (w 10485751 (b (d l) (d l))) (w 10485751 (b (d l) (d l))))))))) (d (w 2990059 (b (w 2991103 (b (d (w 8123383 (b (d l) (d
l)))) (d (w 8123383 (b (d l) (d l)))))) (w 2991103 (b (d (w 8123383 (b (w 11960239 l) (w 11960239 l)))) (d (w 8123383 (b (w 10403839 l) (w 10403839 l))))))))))) (w 1310719 (b (d (w
2991103 (b (d (w 8123383 l)) (d (w 8123383 l))))) (d (w 2990059 (b (w 2991103 (b (d l) (d l))) (w 2991103 (b (d l) (d l)))))))))) (w 1048573 (b (w 1310719 (b (d (w 2991103 (b (d (w
10485751 l)) (d (w 10485751 l))))) (d (w 2990059 (b (w 2991103 (b (d l) (d l))) (w 2991103 (b (d l) (d l)))))))) (w 1310719 (b (d (w 2991103 (b (d l) (d l)))) (d (w 2990059 (b (w
2991103 (b (d l) (d l))) (w 2991103 (b (d l) (d l)))))))))))))) (w 942079 (b (w 1015423 (b (d (d l)) (d (d l)))) (w 1015423 (b (w 1310719 (b (d (w 2991103 (b (d l) (d l)))) (d (w
2990059 l)))) (w 1310719 (b (d (w 2991103 l)) (d l)))))))))))) (w 235519 (b (d (w 524287 (b (w 1015423 (b (w 1048573 (b (d (d l)) (d (d l)))) (w 1048573 (b (w 1158217 (b (d (d l))
(d (d l)))) (w 1158217 (b (d l) (d l))))))) (w 1015423 (b (d l) (w 1158217 (b (d l) (d l)))))))) (w 429823 (b (w 524287 (b (w 1015423 (b (w 1048573 (b (w 1310719 (b (d l) (d l)))
(w 1310719 (b (d l) (d l))))) (w 1048573 (b (w 1310719 (b (d l) (d l))) (w 1310719 (b (d l) (d l))))))) (w 1015423 (b (w 1310719 (b (d l) (d l))) (w 1310719 l))))) (w 524287 (b (w
741679 (b (w 1015423 (b (w 1048573 (b (w 1483357 (b (d l) (d l))) (w 1483357 l))) (w 1048573 (b (w 1483357 l) (w 1483357 l))))) (w 942079 (b (w 1015423 (b (w 1048573 (b (d l) (d
l))) (w 1048573 (b (w 1158217 (b (d l) (d l))) (w 1158217 (b (d l) (d l))))))) (w 1015423 (b (w 1048573 (b (w 1074559 (b (d l) (w 1310719 (b (d l) (d l))))) (w 1074559 (b (d l) (w
1310719 (b (d l) (d l))))))) (w 1048573 (b (w 1074559 (b (d l) (w 1158217 (b (w 1310719 (b (d l) (d l))) (w 1310719 (b (d l) (d l))))))) (w 1074559 (b (d l) (w 1158217 (b (w
1310719 (b (d l) (d l))) (w 1310719 (b (d l) (d l))))))))))))))) (w 741679 (b (w 1015423 l) (w 942079 (b (w 1015423 (b (d l) (w 1158217 l))) (w 1015423 (b (w 1074559 (b l (w
1310719 l))) (w 1074559 (b l (w 1158217 l))))))))))))))))))))))))))))))))))))))))))) (w 8191 (b (w 9343 (b u (w 10159 (b u (w 16381 (b u (w 18541 (b u (w 20479 (b u (w 26863 (b u
(w 29209 (b u (w 40639 (b u (w 74167 (b (w 81919 (b u (w 94207 (b u (w 126943 (b u (w 131071 (b u (w 163819 (b u (w 235519 (b u (w 262111 (b u (d (w 524287 (b (w 912409 (b u (w
942079 (b u (w 1048447 (b (w 1048573 (b u (w 1310719 (b u (w 2031103 (b u (w 2096893 (b u (d (w 5077759 (b u (d (w 14598559 (b u (w 16777183 (b (d (w 60293119 (b u (d (d (w
241172479 (b u (w 272934559 (b u (w 379735039 (b (w 519962623 (b u (d (d (w 2147483647 (b (w 3037880311 (b (d (w 8588877823 (b (d (d (d (d (d (w 279484988611 (b (d l) (d l))))))))
(d (d (d (d l))))))) (d (w 8588877823 (b (d (d (d l))) (d (d l))))))) (w 3037880311 (b (d (w 8588877823 (b (d (d l)) (d (d l))))) (d (w 8588877823 (b (d l) (d l)))))))))))) (w
519962623 (b (w 607576063 (b (d (w 1342012159 (b u (w 2147483647 (b u (w 3858284959 (b u (w 4159700983 (b u (w 4860608503 (b u (w 8588877823 (b u (w 10399252459 (b u (d (w
21474836479 (b u (d (d (w 137422045183 (b (w 191346245263 (b (d (d (w 1099376361463 l))) (w 246960619519 (b (d (d l)) (d (d l)))))) (w 191346245263 (b (d (d l)) (w 246960619519 (b
(d (d l)) (d (d l)))))))))))))))))))))))))))) (d (w 1342012159 (b (w 2147483647 (b (w 4159700983 (b (d (d (w 27948498943 (b (d (d l)) (d (d l)))))) (d (d (w 27948498943 (b (d l) (d
l))))))) (w 4159700983 (b (d (d (w 27948498943 l))) (d (d l)))))) (w 2147483647 (b (w 3858284959 (b (w 4159700983 (b (d (d (d l))) (d (d l)))) (w 4159700983 (b (d (w 8588877823 (b
(d (w 21474836479 l)) (d (w 21474836479 l))))) (d (w 8588877823 (b (w 10399252459 (b (d l) (d l))) (w 10399252459 (b (d l) (d l)))))))))) (w 3858284959 (b (w 4159700983 (b (d (d
l)) (d (d l)))) (w 4159700983 (b (d (w 8588877823 (b (d l) (d l)))) (d (w 8588877823 (b (w 10399252459 l) (w 10399252459 l))))))))))))))) (w 607576063 (b (w 934307839 (b (d (w
2147483647 (b (d (w 4860608503 (b (w 8588877823 (b (d (d (d (d (d l))))) (d (d (d l))))) (w 8588877823 (b (d (d (d l))) (d (d l))))))) (d (w 4860608503 (b (w 8588877823 (b (d (d
l)) (d (d l)))) (w 8588877823 (b (d l) (d l))))))))) (w 1342012159 (b (w 2147483647 (b (d (w 4860608503 (b (d (d (d l))) (d (d (d l)))))) (d (w 4860608503 (b (d (d l)) (d (d
l))))))) (w 2147483647 (b (w 3858284959 (b (w 4860608503 (b (d (d l)) (d (d l)))) (w 4860608503 (b (w 8588877823 (b (d l) (d l))) (w 8588877823 (b (d l) (d l))))))) (w 3858284959
(b (w 4860608503 (b (d l) (d l))) (w 4860608503 (b (w 8588877823 (b (d l) (d l))) (w 8588877823 l))))))))))) (w 934307839 (b (d (w 2147483647 (b (d (w 8588877823 l)) (d (w
8588877823 l))))) (w 1342012159 (b (w 2147483647 (b (d (d l)) (d (d l)))) (w 2147483647 (b (w 3858284959 (b (d l) (w 5884409779 l))) (w 3858284959 (b l (w 5884409779
l)))))))))))))))))))))))) (d (w 60293119 (b (d (d (d l))) (w 120586009 (b (d l) (w 167771839 (b (d l) (w 241172479 (b l (w 272934559 l)))))))))))))))))))))))))) (w 1048573 (b (w
1310719 (b u (w 2031103 (b u (w 2621119 (b u (w 5077759 (b u (d (w 14598559 (b u (d (w 41937919 (b (d (d (d (w 519962623 l)))) (w 60293119 (b (d (d (d l))) (w 83885839 (b (d (b (d
l) (d l))) (w 167751679 (b (d l) (w 241172479 (b l (w 272934559 l))))))))))))))))))))))) (w 1310719 (b (w 2031103 (b u (d (d (w 10485751 (b (w 16777183 (b (d (d (d (d l)))) (d (d
(d l))))) (w 16777183 (b (d (d (d l))) (d (d l)))))))))) (w 2031103 (b (w 2621119 (b (d (d (w 16248823 (b (w 16777183 (b (d (d (d (d (d (w 607576063 (b (d l) (d l)))))))) (d (d (d
(d l)))))) (w 16777183 (b (d (d (d (d l)))) (d (d (d l))))))))) (d (d (w 16248823 (b (w 16777183 (b (d (w 41937919 l)) (d (w 41937919 l)))) (w 16777183 (b (d (w 41937919 l)) (d
l))))))))) (w 2621119 (b (d (d (w 16777183 (b (d l) (d l))))) (w 5077759 (b (d (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l))))) (d (w 14598559 (b l (w 16777183
l)))))))))))))))))))) (w 912409 (b (w 1048447 (b (d (b (d (d (d (w 29197087 l)))) (d (d (d l))))) (d (d (d l))))) (w 942079 (b (w 1048447 (b (w 2031103 (b (w 2096893 (b u (d (d (w
16248823 (b (d (d l)) (d l))))))) (w 2096893 (b (d (d (d (d l)))) (d (d (d l))))))) (w 2031103 (b (d (d (d l))) (d (d l)))))) (w 1048447 (b (w 1310719 (b (w 2031103 (b (w 2096893
(b (d (d (w 10485751 (b (w 16248823 (b (d (d (d (d l)))) (d (d (d l))))) (w 16248823 (b (d (d (d l))) (d (d l)))))))) (d (d (w 10485751 (b (w 16248823 (b (d l) (d l))) (w 16248823
(b (d l) (d l))))))))) (w 2096893 (b (d (d (w 10485751 (b (d (d l)) (d l))))) (d (d (w 10485751 (b (d l) (d l))))))))) (w 2031103 (b (w 2096893 (b (d (d (w 16248823 l))) (d (d (w
16248823 l))))) (w 2096893 (b (d (w 5077759 (b (d l) (d l)))) (d (w 5077759 (b (d l) (d l)))))))))) (w 1310719 (b (w 2031103 (b (d (d (w 10485751 l))) (d (d l)))) (w 2031103 (b (w
2621119 (b (d (d l)) (d (d l)))) (w 2621119 (b (d l) (w 5077759 l)))))))))))))))))))))))))))))) (w 81919 (b (w 94207 (b u (w 126943 (b u (w 131071 (b u (w 149503 (b u (w 262111 (b
(w 429823 (b u (w 524221 (b u (w 524287 (b u (w 655351 (b u (d (w 2031103 (b u (w 2991103 (b (d (w 11960173 (b u (d (w 23928823 (b (w 37067647 (b u (w 38273023 (b u (d (d (w
167770111 (b (d (w 519962623 (b (d (d (w 2147483647 (b (w 2449165183 (b (w 4159700983 (b u (w 5368643551 (b (d (d (d (d (d (d (d (w 1064883451903 (b (d (d (d l))) (d (d (d
l)))))))))))) (d (d (d (d l)))))))) (w 4159700983 (b (w 5368643551 (b (d (d (d (d (d l))))) (d (d (d (d l)))))) (w 5368643551 (b (d (d (d l))) (d (d (d l))))))))) (w 2449165183 (b
(w 4159700983 (b (w 5368643551 (b (d (d (d (d l)))) (d (d (d l))))) (w 5368643551 (b (d (d (d l))) (d (d l)))))) (w 4159700983 (b (w 5368643551 (b (d (d (d l))) (d (d l)))) (w
5368643551 (b (d (d l)) (d (d l)))))))))))) (d (d (w 2147483647 (b (w 2449165183 (b (d (w 5368643551 (b (d l) (d l)))) (d (w 5368643551 (b (d l) (d l)))))) (w 2449165183 (b (d l)
(d l)))))))))) (d (w 519962623 (b (d (d l)) (d (d l))))))))))))) (w 37067647 (b (d (b (d (w 167770111 (b (d (d (d (w 2147483647 (b (d l) (d l)))))) (d (d (d l)))))) (d (w 167770111
(b (d (d (d l))) (d (d l))))))) (w 38273023 (b (d (d (w 167770111 (b (d (w 519962623 (b (d l) (d l)))) (d (w 519962623 (b (d l) (d l)))))))) (d (d (w 167770111 (b (d l) (d
l))))))))))))))) (d (w 11960173 (b (w 16121887 (b (d (b (d l) (d l))) (d (w 46350427 (b l (d l)))))) (w 16121887 (b (w 30146191 (b (w 32243773 (b (w 38273023 (b (w 60292381 l) (w
60292381 l))) (w 38273023 (b (w 60292381 l) (w 60292381 l))))) (w 32243773 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))))) (w 30146191 (b (w 37067647 (b l (w
38273023 (b (w 60292381 l) (w 60292381 l))))) (w 37067647 (b (d l) (w 38273023 (b (w 46350427 l) (w 46350427 l))))))))))))))))))))))))) (w 429823 (b (w 524287 (b u (w 655351 (b (w
1048447 (b u (w 2031103 (b u (w 3438583 (b (w 5242807 (b u (d (w 16121887 (b u (d (d (d (d l))))))))) (w 5242807 (b (d (b (w 16121887 (b u (d (d (d (d l)))))) (w 16121887 (b (d (b
(d (d (d l))) (d (d l)))) (d (d (d l))))))) (d (w 16121887 (b (d (b (d l) (d l))) (d (d l))))))))))))) (w 1048447 (b (w 2031103 (b (w 2096893 (b u (w 3438583 (b (d (d (w 16248823
(b (d (d (d (w 167770111 (b (d l) (d l)))))) (d (d (d l))))))) (d (d (w 16248823 (b (d (d l)) (d (d l)))))))))) (w 2096893 (b (w 3438583 (b (d (d (w 16121887 (b (d (b (d (d (w
167770111 (b (d l) (d l))))) (d (d (w 167770111 l))))) (d (d (d l))))))) (d (d (w 16121887 (b (d l) (d l))))))) (w 3438583 (b (d (d (w 16121887 (b (d l) (d l))))) (d (d (w 16121887
l))))))))) (w 2031103 (b (w 3438583 (b (d (d l)) (d (d l)))) (w 3438583 (b (d (d l)) (d (d l)))))))))))) (w 524287 (b (w 655351 (b (w 1048447 (b u (w 1048573 (b u (w 2031103 (b (w
2991103 (b u (w 5242807 (b (d (b u (w 16248823 (b (w 16777183 (b u (d (w 38273023 (b u (d (d (w 303792127 (b (d (d l)) (d (d l))))))))))) (w 16777183 (b (d (w 38273023 (b u (d (d
(w 303792127 (b (d (d l)) (d (d l))))))))) (d (w 38273023 (b (d (d (d (d l)))) (d (d (w 303792127 l)))))))))))) (d (w 16248823 (b (w 16777183 (b (d (w 38273023 (b (d (d l)) (d (d
l))))) (d (w 38273023 (b (d (d l)) (d (d l))))))) (w 16777183 (b (d (w 38273023 (b (d (d l)) (d (d l))))) (d (w 38273023 (b (d l) (d l))))))))))))) (w 2991103 (b (w 5242807 (b (d
(b (w 16777183 (b (w 23928823 (b (w 37067647 (b (d (b (d (d (d (d (w 2147483647 (b (d l) (d l))))))) (d (d (d (d l)))))) (w 38273023 (b (d (d (d (w 519962623 (b (d l) (d l)))))) (d
(d (d (w 519962623 l)))))))) (w 37067647 (b (d (b (d (d (d l))) (d (d l)))) (w 38273023 (b (d (d (d l))) (d (d (d l))))))))) (w 23928823 (b (w 37067647 (b (d (b (d (d l)) (d (d
l)))) (w 38273023 (b (d (d (d l))) (d (d l)))))) (w 37067647 (b (d (b (d l) (d l))) (w 38273023 (b (d (d l)) (d (d l)))))))))) (w 16777183 (b (w 23928823 (b (w 37067647 (b (d (b (d
l) (d l))) (w 38273023 (b (d (d l)) (d (d l)))))) (w 37067647 (b (d (b (d l) (d l))) (w 38273023 (b (d (d l)) (d (d l)))))))) (w 23928823 (b (w 37067647 (b (d (b (d l) (d l))) (w
38273023 (b (d (d l)) (d (d l)))))) (w 37067647 (b (d l) (w 38273023 (b (d l) (d l))))))))))) (d (w 16777183 (b (w 23928823 (b (w 37067647 (b (d l) (w 38273023 (b (d l) (d l)))))
(w 37067647 (b (d l) (w 38273023 (b (d l) (d l))))))) (w 23928823 (b (w 37067647 (b (d l) (w 38273023 (b (d l) (d l))))) (w 37067647 l)))))))) (w 5242807 (b (d (b (w 16121887 (b (w
16777183 (b (w 32243773 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 32243773 (b (w 38273023 (b (d l) (d l))) (w 38273023 l))))) (w 16777183 (b (d (w 37067647
(b (d l) (w 38273023 (b (w 46350427 l) (w 46350427 l)))))) (d (w 37067647 (b l (w 38273023 l)))))))) (w 16121887 (b (w 16777183 (b (w 32243773 (b (w 38273023 l) (w 38273023 l))) (w
32243773 l))) (w 16777183 (b (d (w 37067647 l)) (d l))))))) (d (w 16121887 (b (w 16777183 (b (w 32243773 l) (w 32243773 l))) (w 16777183 (b (d l) (d l)))))))))))))))) (w 1048447 (b
(w 1048573 (b (w 2031103 (b u (w 2096893 (b u (w 2991103 (b (d (w 11960173 (b u (d (w 23928823 (b (w 37067647 (b u (w 38273023 (b u (d (d (w 167770111 (b (d (w 519962623 (b (w
612366631 (b u (d (w 2147477503 (b (w 2147483647 (b (w 4159700983 (b (w 5368643551 (b (w 8588877823 (b u (d (d (w 39186755071 (b (d (d (d (d l)))) (d (w 137422045183 (b (d (w
313532612461 (b (d l) (d l)))) (d (w 313532612461 l))))))))))) (w 8588877823 (b (d (d (d (d (d l))))) (d (d (w 39186755071 (b (d l) (d l))))))))) (w 5368643551 (b (w 8588877823 (b
(d (d (d (d l)))) (d (d (w 39186755071 (b (d l) (d l))))))) (w 8588877823 (b (d (d (d l))) (d (d (w 39186755071 l))))))))) (w 4159700983 (b (w 5368643551 (b (w 8588877823 (b (d (d
(d l))) (d (d l)))) (w 8588877823 (b (d (d l)) (d (d l)))))) (w 5368643551 (b (w 8588877823 (b (d (d l)) (d (d l)))) (w 8588877823 (b (d (d l)) (d l))))))))) (w 2147483647 (b (w
4159700983 (b (w 5368643551 (b (w 8588877823 (b (d (d (d l))) (d (d (w 39186755071 l))))) (w 8588877823 (b (d (d l)) (d (d l)))))) (w 5368643551 (b (w 8588877823 (b (d (d l)) (d (d
l)))) (w 8588877823 (b (d (d l)) (d (d l)))))))) (w 4159700983 (b (w 5368643551 (b (w 8588877823 (b (d (d l)) (d l))) (w 8588877823 (b (d l) (d l))))) (w 5368643551 (b (w
8588877823 (b (d l) (d l))) (w 8588877823 (b (d l) (d l)))))))))))))) (w 612366631 (b (d (w 2147483647 (b (d (w 5368643551 (b (w 8588877823 (b (d l) (d l))) (w 8588877823 (b (d l)
(d l)))))) (d (w 5368643551 (b (w 8588877823 (b (d l) (d l))) (w 8588877823 l))))))) (d (w 2147477503 (b (w 2147483647 (b (d (w 5368643551 (b (w 8588877823 l) (w 8588877823 l))))
(d (w 5368643551 (b (w 8588877823 l) (w 8588877823 l)))))) (w 2147483647 (b (d (w 5368643551 (b (w 8588877823 l) (w 8588877823 l)))) (d (w 5368643551 l)))))))))))) (d (w 519962623
(b (w 612366631 (b (d (w 2147483647 (b (w 4159700983 l) (w 4159700983 l)))) (d (w 2147477503 (b (w 2147483647 (b (w 4159700983 l) (w 4159700983 l))) (w 2147483647 (b (w 4159700983
l) (w 4159700983 l)))))))) (w 612366631 (b (d (w 2147483647 l)) (d (w 2147477503 l))))))))))))))) (w 37067647 (b (d (b (d (w 167770111 (b (d (d (d (w 2147477503 (b (w 2147483647 (b
(d l) (d l))) (w 2147483647 (b (d l) (d l)))))))) (d (d (d l)))))) (d (w 167770111 (b (d (d (d l))) (d (d l))))))) (w 38273023 (b (d (d (w 167770111 (b (d (w 519962623 (b (d l) (d
l)))) (d (w 519962623 (b (d l) (d l)))))))) (d (d (w 167770111 (b (d (w 436701037 l)) (d l))))))))))))))) (d (w 11960173 (b (w 16121887 (b (d (b (d (d l)) (d l))) (d (w 46350427 (b
l (d l)))))) (w 16121887 (b (w 30146191 (b (w 32243773 (b (w 38273023 (b (w 60292381 l) (w 60292381 l))) (w 38273023 (b (w 60292381 l) (w 60292381 l))))) (w 32243773 (b (w 38273023
(b (d l) (d l))) (w 38273023 (b (d l) (d l))))))) (w 30146191 (b (w 37067647 (b (w 60292381 l) (w 38273023 (b (w 60292381 l) (w 60292381 l))))) (w 37067647 (b (d l) (w 38273023 (b
(w 46350427 (b l (d l))) (w 46350427 (b l (w 73556113 l)))))))))))))))))))) (w 2031103 (b (w 2096893 (b (w 2991103 (b (d (w 11960173 (b u (w 16248823 (b u (w 16777183 (b u (w
23928823 (b u (w 38273023 (b (d (d (w 167770111 (b (d (d (d (w 2147483647 (b (d (w 5368643551 (b (w 6125778943 (b (d l) (d l))) (w 6125778943 l)))) (d (w 5368643551 l))))))) (d (d
(d (w 2147483647 l)))))))) (d (d (w 167770111 (b (d (w 436701037 (b (d l) (d l)))) (d (w 436701037 (b l (d l))))))))))))))))))) (d (w 11960173 (b (w 16248823 (b (w 16777183 (b (d
(d (d l))) (d (d (d l))))) (w 16777183 (b (d (d (d l))) (d (d l)))))) (w 16248823 (b (w 16777183 (b (w 30146191 (b (w 38273023 (b (w 60292381 (b (d l) (d l))) (w 60292381 (b (d l)
(d l))))) (w 38273023 (b (d (d l)) (d l))))) (w 30146191 (b (w 38273023 (b (w 60292381 (b (d l) (d l))) (w 60292381 l))) (w 38273023 (b (d l) (d l))))))) (w 16777183 (b (w 30146191
(b (w 38273023 (b (w 60292381 (b (d l) (d l))) (w 60292381 l))) (w 38273023 (b (d l) (d l))))) (w 30146191 (b (w 38273023 (b (w 60292381 l) (w 60292381 l))) (w 38273023 (b (d l) (d
l)))))))))))))) (w 2991103 (b (d (w 11960173 (b (w 16248823 (b (w 16777183 (b (w 23928823 (b (d (d l)) (d l))) (w 23928823 (b (d l) (d l))))) (w 16777183 (b (w 23928823 (b (d l) (d
l))) (w 23928823 (b (d l) (d l))))))) (w 16248823 (b (w 16777183 (b (w 23928823 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 23928823 (b (w 38273023 (b (d l)
(d l))) (w 38273023 l))))) (w 16777183 (b (w 23928823 (b (w 38273023 (b (d l) (d l))) (w 38273023 l))) (w 23928823 (b (w 38273023 l) (w 38273023 l)))))))))) (d (w 11960173 (b (w
16248823 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l))))) (w 16248823 (b (w 16777183 (b (w 30146191 l) (w 30146191 l))) (w 16777183 (b (w 30146191 l) (w 30146191
l)))))))))))) (w 2096893 (b (w 2991103 (b (d (w 11960173 (b (w 16777183 (b (w 23928823 (b (d l) (d l))) (w 23928823 (b (d l) (d l))))) (w 16777183 (b (w 23928823 (b (w 37067647 (b
l (w 38273023 l))) (w 37067647 l))) (w 23928823 (b (w 37067647 l) (w 37067647 l)))))))) (d (w 11960173 (b (w 16121887 (b (w 16777183 (b (w 32243773 l) (w 32243773 l))) (w 16777183
(b (d l) (d l))))) (w 16121887 (b (w 16777183 (b (w 30146191 l) (w 30146191 l))) (w 16777183 (b (w 30146191 l) (w 30146191 l)))))))))) (w 2991103 (b (d (w 11960173 (b (w 16777183
l) (w 16777183 l)))) (d (w 11960173 (b (w 16121887 l) (w 16121887 l)))))))))))) (w 1048573 (b (w 2031103 (b (w 2991103 (b (d (w 11960173 (b (w 16248823 (b (w 23928823 (b (d l) (d
l))) (w 23928823 (b (d l) (d l))))) (w 16248823 (b (w 23928823 (b (w 38273023 (b (d l) (d l))) (w 38273023 l))) (w 23928823 (b (w 38273023 l) (w 38273023 l)))))))) (d (w 11960173
(b (w 16248823 (b (d l) (d l))) (w 16248823 (b (w 30146191 l) (w 30146191 l)))))))) (w 2991103 (b (d (w 11960173 (b (d l) (d l)))) (d (w 11960173 (b (w 16121887 l) (w 16121887
l)))))))) (w 2031103 (b (w 2991103 (b (d (w 11960173 l)) (d (w 11960173 l)))) (w 2991103 (b (d (w 11960173 l)) (d (w 11960173 l)))))))))))) (w 655351 (b (w 1048447 (b (w 2031103 (b
(w 2096893 (b (w 2991103 (b (w 5242807 (b (d (b (w 16248823 (b (w 23928823 (b (w 38273023 (b (d (d (d (d (d (w 2147483647 (b (d (d (d l))) (d (d (d l)))))))))) (d (d (d (d l))))))
(w 38273023 (b (d (d (d (d l)))) (d (d (d l))))))) (w 23928823 (b (w 38273023 (b (d (d (d l))) (d (d (d l))))) (w 38273023 (b (d (d l)) (d (d l)))))))) (w 16248823 (b (w 23928823
(b (w 38273023 (b (d (d l)) (d (d l)))) (w 38273023 (b (d (d l)) (d (d l)))))) (w 23928823 (b (w 38273023 (b (d (d l)) (d l))) (w 38273023 (b (d l) (d l))))))))) (d (w 16248823 (b
(w 23928823 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 23928823 (b (w 38273023 l) (w 38273023 l)))))))) (w 5242807 (b (d (b (w 16248823 (b (d (w 38273023 (b
(d l) (d l)))) (d (w 38273023 l)))) (w 16248823 (b (d l) (d l))))) (d (w 16248823 (b (d l) (d l)))))))) (w 2991103 (b (w 5242807 (b (d (b (w 16248823 (b (w 23928823 (b (w 38273023
l) (w 38273023 l))) (w 23928823 l))) (w 16248823 (b (w 23928823 l) (w 23928823 l))))) (d (w 16248823 l)))) (w 5242807 (b (d (b (w 16248823 (b (d l) (d l))) (w 16248823 l))) (d (w
16248823 l)))))))) (w 2096893 (b (w 2991103 (b (w 5242807 (b (d (b (d (w 23928823 l)) (d l))) (d (d l)))) (w 5242807 (b (d (b (w 16121887 (b l (d l))) (w 16121887 l))) (d (w
16121887 l)))))) (w 2991103 (b (w 5242807 (b (d (b (d l) (d l))) (d l))) (w 5242807 (b (d l) (d l))))))))) (w 2031103 (b (w 2991103 (b (w 5242807 (b (d l) (d l))) (w 5242807 (b (d
l) (d l))))) (w 2991103 (b (w 5242807 (b (d l) (d l))) (w 5242807 (b (d l) (d l))))))))) (w 1048447 (b (w 2031103 (b (w 2096893 (b (w 2991103 (b (d (w 11960173 l)) (d (w 11960173
l)))) (w 2991103 (b (d l) (d l))))) (w 2096893 (b (w 2991103 (b (d l) (d l))) (w 2991103 (b (d l) (d l))))))) (w 2031103 (b (w 2991103 (b (d l) (d l))) (w 2991103 (b (d l) (d
l))))))))))))))))))))))) (w 94207 (b (w 126943 (b u (w 131071 (b u (w 149503 (b u (w 163819 (b u (w 262111 (b (d (b (w 524287 (b u (w 741679 (b u (w 1310719 (b u (w 2031103 (b u (d
(w 5077759 (b u (w 10076179 (b u (w 10403839 (b u (w 16121887 (b (d (b u (w 38273023 (b u (w 55016887 (b u (d (d (w 382730239 (b (d (d (w 2147483647 (b (d l) (d l))))) (w 482339839
(b (d (d (w 2147483647 l))) (d (d l)))))))))))))) (w 23928577 (b (w 37067647 (b (w 47857153 (b u (w 74135293 (b u (d (d (d (d (w 2147483647 (b (d (w 7657144639 (b (d (d (d l))) (d
(w 21474836479 (b (d l) (d l))))))) (d (w 7657144639 (b (d l) (d l)))))))))))))) (w 38273023 (b (w 47857153 (b u (d (d (d (w 519962623 (b u (w 765460459 (b (d (w 2147483647 (b (d
(d (d (w 24494734687 (b u (d (d (d (w 196022902783 (b (w 274842779647 (b (d (d (d l))) (d (d l)))) (w 274842779647 (b (d (d l)) (d (d l)))))))))))))) (d (d (d (w 24494734687 (b (d
l) (d l))))))))) (d (w 2147483647 (b (d (w 7657144639 (b (d l) (d l)))) (d (w 7657144639 (b l (d l)))))))))))))))) (w 47857153 (b (d (d (w 382730239 (b (w 519962623 (b (d (d (w
2147483647 (b (w 4159700983 (b (d l) (d l))) (w 4159700983 (b (d l) (d l))))))) (d (d (w 2147483647 (b (d l) (d l))))))) (w 519962623 (b (d (d (w 2147483647 (b (w 4159700983 l) (w
4159700983 l))))) (d (d l)))))))) (d (d (w 382730239 (b (w 519962623 l) (w 519962623 l))))))))))) (w 37067647 (b (d (b (d (d (w 482339839 l))) (d (d (w 482339839 l))))) (w 38273023
(b (d (d (d (w 482339839 l)))) (w 55016887 (b (d (d (d l))) (w 73556113 (b (d (d l)) (d (d l))))))))))))))))))))))))))))) (w 524287 (b (w 741679 (b u (w 1048573 (b u (w 1310719 (b
u (w 2031103 (b u (d (w 5077759 (b u (w 10076179 (b u (w 10403839 (b u (w 16121887 (b (w 16777183 (b u (w 20968879 (b u (w 32243773 (b u (w 38273023 (b u (w 55016887 (b u (d (w
167771839 (b (d (d (d (w 2147483647 (b (w 2449165183 (b (d (w 8254406143 (b (d l) (d l)))) (w 3521080831 (b (d (w 8254406143 (b (d l) (d l)))) (d (w 8254406143 (b (d l) (d
l)))))))) (w 2449165183 (b (d (w 8254406143 l)) (w 3521080831 (b (d (w 8254406143 l)) (d (w 8254406143 l))))))))))) (d (w 382730239 (b (d (d (w 2147483647 (b (d l) (d l))))) (w
482339839 (b (d (w 1224734431 (b (w 2147483647 (b (d l) (d l))) (w 2147483647 (b (w 2449165183 (b (d l) (d l))) (w 2449165183 l)))))) (d (w 1224734431 (b (w 2147483647 l) (w
1530728239 (b (w 2147483647 l) (w 2147483647 l)))))))))))))))))))))))) (w 16777183 (b (w 20968879 (b u (w 23928577 (b u (w 37067647 (b u (w 38273023 (b u (w 55016887 (b u (w
73556113 (b u (d (d (w 303792127 (b (w 482339839 (b (w 519962623 (b (d (d (w 2147483647 (b (w 4159700983 (b (d l) (d l))) (w 4159700983 (b (d l) (d l))))))) (d (d (w 2147483647 (b
(d l) (d l))))))) (w 519962623 (b (d (d (w 2147483647 (b (w 4159700983 l) (w 4159700983 l))))) (d (d (w 2147483647 (b (d l) (d l))))))))) (w 382730239 (b (w 519962623 (b (d (w
1531428991 (b (w 2147483647 (b (w 3062857981 (b (w 4159700983 l) (w 4159700983 l))) (w 3062857981 l))) (w 2147483647 (b (w 4159700983 l) (w 4159700983 l)))))) (d (w 1531428991 (b
(w 2147483647 l) (w 2147483647 l)))))) (w 482339839 (b (w 519962623 (b (d (d (w 2147483647 (b (w 2449165183 (b (w 4159700983 l) (w 4159700983 l))) (w 2449165183 (b l (w 4159700983
l))))))) (d (d l)))) (w 519962623 (b (w 665845759 (b (d (w 2147483647 (b (w 2449165183 (b (w 4159700983 l) (w 3521080831 l))) (w 2449165183 l)))) (d (w 1530728239 (b (w 1531428991
(b (w 2147483647 l) (w 2147483647 l))) (w 1531428991 (b (w 2147483647 l) (w 2147483647 l)))))))) (w 665845759 (b (d (w 2147483647 l)) (d (w 1530728239 (b l (w 1531428991 (b (w
2147483647 l) (w 2147483647 l)))))))))))))))))))))))))))))) (w 20968879 (b (w 23928577 (b u (w 37067647 (b u (w 38273023 (b u (w 55016887 (b (d (d (d (w 519962623 (b (d (d (w
2147483647 (b (w 4159700983 (b (w 4261412863 (b (d (d l)) (d (w 13974289297 l)))) (w 4261412863 (b (d (d l)) (d (w 13974289297 l)))))) (w 4159700983 (b (w 4261412863 (b (d l) (d
l))) (w 4261412863 (b (d l) (d l))))))))) (d (d (w 2147483647 (b (w 4261412863 (b (d l) (d l))) (w 4261412863 l)))))))))) (w 73556113 (b (d (d (d (d (w 2147483647 l))))) (d (d (w
303792127 (b (w 519962623 (b (d l) (d l))) (w 519962623 (b (d l) (d l))))))))))))))))) (w 23928577 (b (w 37067647 (b (w 47857153 (b u (w 74135293 (b u (d (w 167771839 (b u (d (d (d
(w 2147483647 (b (d (w 7657144639 (b (d (d l)) (d (w 21474836479 (b (d l) (d l))))))) (d (w 7657144639 (b (d l) (d l)))))))))))))))) (w 38273023 (b (w 47857153 (b u (d (w 167771839
(b u (d (w 519962623 (b (w 765460459 (b u (d (w 2147483647 (b u (w 4159700983 (b u (w 7657144639 (b u (w 10399252459 (b (d (d (d (d (w 196022902783 (b (w 274842779713 (b (d (d (d
(d l)))) (d (w 549686607871 (b (d (d (d l))) (d (d l))))))) (w 274842779713 (b (d (d (d l))) (d (w 549686607871 (b (d (d l)) (d l)))))))))))) (d (w 21474836479 (b (d (d (d (w
196022902783 (b (w 274842779713 (b l (d l))) (w 274842779713 l)))))) (d (d (d l))))))))))))))))) (w 765460459 (b (d (w 2147483647 (b (d (d (d (w 24494734687 (b (d (d l)) (d (d
l))))))) (d (d (d (w 24494734687 l))))))) (d (w 2147483647 (b (d (w 7657144639 (b (d l) (d l)))) (d (w 7657144639 (b l (d l))))))))))))))))) (w 47857153 (b (d (w 167771839 (b (d (w
519962623 (b u (d (d (w 2147483647 (b (w 2449165183 (b (d (d (d (d l)))) (d (d (d l))))) (w 2449165183 (b (d (d (d l))) (d (d (d l)))))))))))) (d (w 382730239 (b (w 519962623 (b (d
(d (w 2147483647 (b (w 4159700983 (b (d l) (d l))) (w 4159700983 (b (d l) (d l))))))) (d (d (w 2147483647 (b (d l) (d l))))))) (w 519962623 (b (d (w 1224734431 (b (w 2147483647 (b
(w 4159700983 l) (w 4159700983 l))) (w 1530728239 (b (w 2147483647 (b (w 4159700983 l) (w 4159700983 l))) (w 2147483647 (b (w 2449165183 (b (w 4159700983 l) (w 4159700983 l))) (w
2449165183 (b (w 4159700983 l) (w 4159700983 l)))))))))) (d (w 1224734431 (b (w 2147483647 (b (d l) (d l))) (w 1530728239 (b (w 2147483647 l) (w 2147483647 (b (w 2449165183 (b (d
l) (d l))) (w 2449165183 l)))))))))))))))) (d (w 167771839 (b (d (w 519962623 (b (d l) (d l)))) (d (w 382730239 (b (w 519962623 (b (d l) (d l))) (w 519962623 (b (d l) (d
l))))))))))))))) (w 37067647 (b (d (b (d (w 167771839 (b (d (d l)) (d (w 482339839 (b (d l) (w 665845759 l))))))) (d (w 167771839 (b (d (d l)) (d (w 482339839 l))))))) (w 38273023
(b (d (d (w 167771839 (b (d (w 519962623 l)) (d (w 482339839 l)))))) (w 55016887 (b (d (w 167771839 (b (d l) (d l)))) (w 73556113 (b (d (w 167771839 (b (d l) (d l)))) (d (w
167771839 (b (w 303792127 l) (w 303792127 l))))))))))))))))))))))))))))))))))) (w 741679 (b (d (b u (w 2031103 (b (d (d (d (w 16248823 (b (d (d (d (d l)))) (d (d (d l)))))))) (d (d
(d (d l)))))))) (w 1310719 (b (w 2031103 (b (d (d (w 10485751 (b (w 16248823 (b (w 23928577 (b (w 38273023 l) (w 38273023 l))) (w 23928577 (b (w 38273023 l) (w 38273023 l))))) (w
16248823 (b (w 23928577 (b l (w 38273023 l))) (w 23928577 l))))))) (d (d (w 10485751 (b (w 16121887 l) (w 16121887 l))))))) (w 2031103 (b (d (d (w 10403839 (b l (w 16248823 l)))))
(d (w 5077759 (b (d l) (w 10076179 l)))))))))))))) (d (w 524287 (b (w 741679 (b (w 1048447 (b (w 1048573 (b (w 1483357 (b u (w 2031103 (b (w 2096893 (b u (d (d (w 16248823 (b (d (d
(d (d l)))) (d (d (d l))))))))) (w 2096893 (b (d (d (d (d (d (d l)))))) (d (d (d (d l)))))))))) (w 1483357 (b (w 2031103 (b (w 2096893 (b u (w 2966713 (b (d (d (w 16248823 (b (w
16777183 (b u (d (d (d (d (d (d l)))))))) (w 16777183 (b (d (d (d (d (d (d l)))))) (d (d (d (d l)))))))))) (d (d (w 16248823 (b (w 16777183 (b (d (d l)) (d (d l)))) (w 16777183 (b
(d (d l)) (d (d l)))))))))))) (w 2096893 (b (w 2966713 (b (d (d (w 16777183 (b (d (d (d (d (w 519962623 l))))) (d (d (d (d l)))))))) (d (d (w 16777183 (b (d (d l)) (d l))))))) (w
2966713 (b (d (d (w 16777183 (b (d l) (d l))))) (d (d (w 16777183 l))))))))) (w 2031103 (b (w 2096893 (b (d (d (w 16248823 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d
l))))))) (d (d (w 16248823 l))))) (w 2096893 (b (d (d (d l))) (d (d (d l))))))))))) (w 1048573 (b (w 1483357 (b (w 2031103 (b (w 2966713 (b (d (d (w 16248823 (b (d (d (d (d (d (d
l)))))) (d (d (d (d l)))))))) (d (d (w 16248823 (b (d (d l)) (d (d l)))))))) (w 2966713 (b (d (d (d (d l)))) (d (d (d l))))))) (w 2031103 (b (d (d (d l))) (d (d (d l))))))) (w
1483357 (b (w 2031103 (b (w 2966713 (b (d (d (w 16248823 l))) (d (d l)))) (w 2966713 (b (d (d l)) (d (d l)))))) (w 2031103 (b (d (d l)) (d (d l)))))))))) (w 1048447 (b (w 1048573
(b (w 1310719 (b (w 2031103 (b (w 2096893 (b (d (d (w 10485751 (b (w 16248823 (b (w 23928577 (b (w 38273023 (b (w 47857153 (b u (d (d (d (d (d l))))))) (w 47857153 (b (d (d (d (w
612366631 (b l (d l)))))) (d (d (d l))))))) (w 38273023 (b (d (d (d l))) (w 55016887 (b (d (d (d l))) (d (d l)))))))) (w 23928577 (b (w 38273023 (b (w 47857153 (b (d (d (d l))) (d
(d (d l))))) (w 47857153 (b (d (d l)) (d (d l)))))) (w 38273023 (b (d (d l)) (w 55016887 (b (d (d l)) (d (d l)))))))))) (w 16248823 (b (w 23928577 (b (w 38273023 (b (w 47857153 (b
(d (d l)) (d (d l)))) (w 47857153 (b (d (d l)) (d (d l)))))) (w 38273023 (b (d (d l)) (w 55016887 (b (d l) (d l))))))) (w 23928577 (b (w 38273023 (b (w 47857153 (b (d (d l)) (d
l))) (w 47857153 (b (d l) (d l))))) (w 38273023 (b (d (d l)) (w 55016887 (b (d l) (d l))))))))))))) (d (d (w 10485751 (b (w 16248823 (b (w 23928577 (b (w 38273023 l) (w 38273023
l))) (w 23928577 (b (w 38273023 l) (w 38273023 l))))) (w 16248823 (b (w 23928577 (b (w 38273023 l) (w 38273023 l))) (w 23928577 (b l (w 38273023 l))))))))))) (w 2096893 (b (d (d (w
10485751 (b (w 16121887 (b (d l) (w 23928577 (b (w 37067647 l) (w 37067647 l))))) (w 16121887 (b (d l) (w 23928577 (b l (w 37067647 l))))))))) (d (d (w 10485751 (b (w 16121887 l)
(w 16121887 l))))))))) (w 2031103 (b (w 2096893 (b (d (d (w 10403839 (b (w 16248823 (b (d l) (d l))) (w 16248823 (b (w 23928577 l) (w 23928577 l))))))) (d (d (w 10403839 (b (w
16248823 l) (w 16248823 l))))))) (w 2096893 (b (d (w 5077759 (b (d (b (d l) (d l))) (w 10076179 (b l (w 10403839 (b (d l) (w 16121887 l)))))))) (d (w 5077759 (b (d l) (w 10076179
l)))))))))) (w 1310719 (b (w 2031103 (b (w 2096893 (b (d (d (w 10485751 (b (w 16248823 (b (w 16777183 (b (w 23928577 l) (w 23928577 l))) (w 16777183 l))) (w 16248823 l))))) (d (d
(w 10485751 (b (w 16248823 l) (w 16248823 l))))))) (w 2096893 (b (d (d (w 10485751 (b (w 16121887 l) (w 16121887 l))))) (d (d l)))))) (w 2031103 (b (w 2096893 (b (d (d (w 10403839
l))) (d (d l)))) (w 2096893 (b (d (w 5077759 (b (d l) (w 10076179 l)))) (d (w 5077759 (b (d l) (w 10076179 l)))))))))))) (w 1048573 (b (w 1310719 (b (w 2031103 (b (d (d (w 10485751
(b (w 16248823 l) (w 16248823 l))))) (d (d (w 10485751 l))))) (w 2031103 (b (w 2621119 (b (d (d l)) (d (w 10403839 l)))) (w 2621119 (b (d (d l)) (w 5077759 (b (d l) (w 10076179
l))))))))) (w 1310719 (b (w 2031103 (b (d (d l)) (d (d l)))) (w 2031103 (b (w 2621119 (b (d (d l)) (d (w 10403839 l)))) (w 2621119 (b (d l) (w 5077759 l))))))))))))) (w 741679 (b
(w 1048447 (b (w 1483357 (b (w 2031103 (b (w 2096893 (b (w 2966713 (b (d (d l)) (d (d l)))) (w 2966713 (b (d (d l)) (d l))))) (w 2096893 (b (w 2966713 (b (d (d l)) (d l))) (w
2966713 (b (d l) (d l))))))) (w 2031103 (b (w 2096893 (b (d (d l)) (d l))) (w 2096893 (b (d l) (d l))))))) (w 1483357 (b (w 2031103 (b (w 2966713 (b (d l) (d l))) (w 2966713 (b (d
l) (d l))))) (w 2031103 (b (d l) (d l))))))) (w 1048447 (b (w 1310719 (b (w 2031103 (b (w 2096893 (b (d (d l)) (d (d l)))) (w 2096893 (b (d (d l)) (d l))))) (w 2031103 (b (w
2096893 (b (d l) (d l))) (w 2096893 (b (d l) (d l))))))) (w 1310719 (b (w 2031103 (b (d l) (d l))) (w 2031103 (b (w 2621119 (b (d l) (d l))) (w 2621119 (b l (w 5077759
l)))))))))))))))))))))))) (w 126943 (b (w 131071 (b (w 149503 (b u (w 163819 (b u (w 235519 (b u (w 262111 (b u (w 429823 (b u (w 524287 (b u (w 741679 (b u (w 942079 (b u (w
1048447 (b u (w 1074559 (b u (w 1310719 (b (d (w 2991103 (b u (w 4194271 (b u (d (w 10485751 (b (w 12058531 (b u (w 16248703 (b u (d (w 33292033 (b (w 38273023 (b u (d (d (w
259979263 (b (d (d (w 1760559103 (b (w 2147483647 l) (w 2147483647 l))))) (d (w 747440383 (b (d l) (w 1186155391 (b (w 2147483647 l) (w 1760559103 l)))))))))))) (w 38273023 (b (w
67108351 (b (d (w 259979263 (b u (d (w 536866807 (b u (w 747440383 (b u (d (w 2147483647 (b (w 4159668223 (b (w 4261412863 (b (d (d (d (w 61740101887 (b (d (d l)) (w 85899272191 (b
(w 98783492671 (b (d l) (d l))) (w 98783492671 (b (d l) (d l)))))))))) (d (d (d (w 61740101887 l)))))) (w 4261412863 (b (d (d (d (w 61740101887 l)))) (w 8254341631 (b (d (d (w
61740101887 l))) (d (w 23731232191 (b (d l) (d l)))))))))) (w 4159668223 (b (w 4261412863 (b (d (d (d l))) (d (d (d l))))) (w 4261412863 (b (d (d (d l))) (w 8254341631 (b (d (d l))
(d (w 23731232191 l))))))))))))))))))) (d (w 259979263 (b (d (d (d l))) (d (w 747440383 (b (d l) (d l))))))))) (w 67108351 (b (d (w 259979263 (b (w 303792127 (b (w 536866807 (b (d
l) (d l))) (w 536866807 (b (d l) (d l))))) (w 303792127 (b (w 536866807 (b (w 747440383 l) (w 747440383 l))) (w 536866807 (b (w 747440383 l) (w 747440383 l)))))))) (d (w 259979263
(b (w 303792127 (b (d l) (d l))) (w 303792127 (b (d l) (d l))))))))))))))))) (w 12058531 (b (w 16248703 (b u (d (w 38273023 (b (d (d (w 259979263 (b (d (d l)) (d (d l)))))) (d (d
(w 259979263 (b (w 303792127 (b l (d l))) (w 303792127 l)))))))))) (w 16248703 (b (d (w 33292033 (b (w 38273023 (b (d (d (d (d (d l))))) (d (d (d (d l)))))) (w 38273023 (b (w
67108351 (b (d (d (d l))) (d (d (d l))))) (w 67108351 (b (d (d (w 303792127 l))) (d (d l))))))))) (d (w 33292033 (b (w 38273023 (b (d (d (w 259979263 l))) (d (d l)))) (w 38273023
(b (w 67108351 (b (d (w 259979263 l)) (d (w 259979263 l)))) (w 67108351 (b (d (w 259979263 l)) (d l)))))))))))))))))))) (w 2621119 (b (w 2991103 (b (w 4194271 (b u (d (w 16248703
(b (w 23928823 (b (w 38273023 (b (w 67108351 (b (d (d (d l))) (d (d l)))) (w 67108351 (b (d (d l)) (d (d l)))))) (w 38273023 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b
(d l) (d l))))))) (w 23928823 (b (w 38273023 (b (w 67108351 (b (d (w 259979263 l)) (d l))) (w 67108351 (b (d l) (d l))))) (w 38273023 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b
(d l) (d l)))))))))))) (w 4194271 (b (d (w 16248703 (b (d (w 33554167 (b (w 38273023 (b (d (d l)) (d (d l)))) (w 38273023 (b (d (d l)) (d l)))))) (d (w 33554167 (b (w 38273023 (b
(d l) (d l))) (w 38273023 (b (d l) (d l))))))))) (d (w 12058531 (b (w 16248703 (b (d (w 38273023 l)) (d l))) (w 16248703 (b (d (w 33292033 (b l (w 38273023 l)))) (d l)))))))))) (w
2991103 (b (w 4194271 (b (d (w 16248703 (b (w 23928823 (b (w 33554167 (b (w 38273023 (b (w 41937919 (b (d (d l)) (d (d l)))) (w 41937919 (b (d l) (d l))))) (w 38273023 (b (w
41937919 (b (d l) (d l))) (w 41937919 (b (d l) (d l))))))) (w 33554167 (b (w 38273023 (b (w 41937919 (b (d l) (d l))) (w 41937919 (b (d l) (d l))))) (w 38273023 (b (w 41937919 (b
(d l) (d l))) (w 41937919 (b (d l) (d l))))))))) (w 23928823 (b (w 33554167 (b (w 38273023 (b (w 40621759 (b (d l) (w 41937919 (b (d l) (d l))))) (w 40621759 (b (d l) (w 41937919
(b (d l) (d l))))))) (w 38273023 (b (w 40621759 (b (d l) (w 41937919 (b (d l) (d l))))) (w 40621759 (b (d l) (w 41937919 (b (d l) (d l))))))))) (w 33554167 (b (w 38273023 (b (w
40621759 (b (d l) (w 41937919 (b (d l) (d l))))) (w 40621759 (b (d l) (w 41937919 (b (d l) (d l))))))) (w 38273023 (b (w 40621759 (b (d l) (w 41937919 (b (d l) (d l))))) (w
40621759 (b (d l) (w 41937919 (b (d l) (d l)))))))))))))) (d (w 16248703 (b (w 23928823 (b (w 38273023 l) (w 38273023 l))) (w 23928823 (b (w 38273023 l) (w 38273023 l)))))))) (w
4194271 (b (d (w 10403839 (b (w 16248703 (b (d l) (d l))) (w 16248703 (b (w 29911039 (b l (w 33554167 l))) (w 29911039 l)))))) (d (w 10403839 (b (w 12058531 (b (w 16248703 (b (d l)
(d l))) (w 16248703 (b (d l) (d l))))) (w 12058531 (b (w 16248703 (b (d l) (d l))) (w 16248703 (b (w 29911039 l) (w 29911039 l)))))))))))))))))))))))))))))))))))) (w 149503 (b (w
163819 (b u (w 235519 (b u (w 262111 (b u (d (w 524287 (b u (w 942079 (b (w 1048447 (b u (d (d (d (w 16248703 (b (d l) (d l)))))))) (w 1048447 (b (w 1310719 (b (w 2096893 (b u (w
2991103 (b u (d (w 10485751 (b (w 16248703 (b u (d (d (d (w 151895047 (b (w 259979263 (b (d (d l)) (d (w 747440383 l)))) (w 259979263 (b (d (w 880273663 l)) (d (w 747440383
l))))))))))) (w 16248703 (b (d (d (d (w 151895047 (b (d l) (d l)))))) (d (d (d l)))))))))))) (w 2096893 (b (w 2990059 (b (w 2991103 (b u (d (d (w 16248703 (b (w 23920471 (b u (d (d
(d (w 275085427 (b (w 532610821 (b (d (w 2079833983 l)) (d (w 2079833983 l)))) (w 532610821 (b (d l) (d l)))))))))) (w 23920471 (b (d (d (d (w 259979263 (b (d l) (d l)))))) (d (d
(d l))))))))))) (w 2991103 (b (d (w 11960239 (b u (w 16248703 (b (w 23928823 (b u (d (d (d (w 239288239 (b (d (d (d l))) (w 324974059 (b (d (d l)) (d (d l))))))))))) (w 23928823 (b
(w 40621759 (b (d (d (d (d (d l))))) (d (d (w 259979263 (b (d l) (d l))))))) (w 40621759 (b (d (d (d l))) (d (d (w 239288239 l)))))))))))) (d (w 10403839 (b (w 16248703 (b (d (d
l)) (d (d l)))) (w 11960239 (b (w 16248703 (b (d (d l)) (d (d l)))) (w 16248703 (b (w 29911039 (b (d l) (d l))) (w 29911039 (b (d l) (w 40621759 l)))))))))))))) (w 2990059 (b (w
2991103 (b (d (d (w 16248703 (b (w 23920471 (b (w 23928823 (b (d (d (d l))) (d (d (d l))))) (w 23928823 (b (d (d (d l))) (d (d l)))))) (w 23920471 (b (w 23928823 (b (d (d l)) (d (d
l)))) (w 23928823 (b (d (d l)) (d (d l)))))))))) (d (d (w 16248703 (b (w 23920471 (b (d l) (d l))) (w 23920471 (b (d l) (d l))))))))) (w 2991103 (b (d (w 11960239 (b (w 16248703 (b
(w 23928823 (b (d l) (d l))) (w 23928823 (b (d l) (d l))))) (w 16248703 (b (w 23928823 (b (d l) (d l))) (w 23928823 (b (w 40621759 l) (w 40621759 l)))))))) (d (w 10403839 (b (w
16248703 (b (d l) (d l))) (w 11960239 (b (w 16248703 (b (d l) (d l))) (w 16248703 (b (w 29911039 l) (w 29911039 l)))))))))))))))) (w 1310719 (b (d (w 2991103 (b (d (w 10485751 (b
(w 16248703 (b (w 23928823 l) (w 23928823 l))) (w 16248703 (b (w 23928823 l) (w 23928823 l)))))) (d (w 10485751 (b (w 16248703 (b (d l) (d l))) (w 16248703 l))))))) (w 2621119 (b
(w 2991103 (b (d (d l)) (d (d l)))) (w 2990059 (b (w 2991103 (b (d (d l)) (d (d l)))) (w 2991103 (b (d (w 11960239 l)) (d (w 10403839 l))))))))))))))))))))))) (w 163819 (b (d (w
429823 (b (w 524287 (b u (d (d (w 3438583 (b u (d (d (w 16248703 (b (d (d (d (d (d l))))) (d (d (d l))))))))))))) (w 524287 (b (d (b u (d (w 2991103 (b (d (d (w 16248703 (b (w
16777183 (b (w 23928823 (b (w 38273023 (b u (d (d (d (w 382681183 (b (d l) (d l)))))))) (w 38273023 (b (d (d (d (d l)))) (d (d (d l))))))) (w 23928823 (b (w 38273023 (b (d (d (d
l))) (d (d (d l))))) (w 38273023 (b (d (d l)) (d (d l)))))))) (w 16777183 (b (w 23928823 (b (w 38273023 (b (d (d (w 259979263 l))) (d (d (w 259979263 l))))) (w 38273023 (b (d (d
l)) (d (d l)))))) (w 23928823 (b (w 38273023 (b (d (d l)) (d (d l)))) (w 38273023 (b (d (d l)) (d l))))))))))) (d (d (w 16248703 (b (w 16777183 (b (d (w 38273023 (b (d l) (d l))))
(d (w 38273023 l)))) (w 16777183 (b (d (w 38273023 l)) (d l)))))))))))) (d (d (w 2991103 (b (d l) (d l)))))))))) (w 235519 (b (w 262111 (b (d (b u (w 524287 (b u (d (d (d (d (w
16248703 (b (d (w 38273023 l)) (d l))))))))))) (d (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b u (d (d (w 16248703 (b (d (w 38273023 (b (d l) (d l)))) (d (w 38273023
l)))))))) (w 2096893 (b (d (d (w 16248703 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l))))))) (d (d (w 16248703 l))))))) (w 1048573 (b (d (d (d (w 16248703 l)))) (d (d
(d l))))))) (w 1048447 (b (d (b (d (d l)) (d (d l)))) (d (d l))))))))) (w 262111 (b (w 429823 (b (w 524221 (b (w 524287 (b u (d (w 1310719 (b u (d (w 3438583 (b (d (w 10403839 (b
(w 16248703 (b (d (d (w 83230711 (b (d (d (d l))) (d (d (d l))))))) (d (d (w 83230711 (b (d l) (d l))))))) (w 16248703 (b (d (d (d l))) (d (w 40621759 (b (d l) (d l))))))))) (d (w
8596459 (b (w 16248703 (b (d (d l)) (d (d l)))) (w 10403839 (b (w 16248703 (b (d (d l)) (d l))) (w 16248703 (b (d (d l)) (d l)))))))))))))))) (w 524287 (b (d (b u (w 1310719 (b u
(d (w 3438583 (b (d (w 10403839 (b (w 16248703 (b (w 16777183 (b u (d (d (w 83230711 (b (d (d (d (d l)))) (d (d (d l))))))))) (w 16777183 (b (d (d (w 83230711 (b (d (w 259979263 (b
(d (d l)) (d (d l))))) (d (w 259979263 (b (d l) (d l)))))))) (d (d (w 83230711 (b (d (w 259979263 l)) (d l))))))))) (w 16248703 (b (w 16777183 (b (w 20968879 (b (d (d (d (d (d
l))))) (d (d (d (w 324974059 l)))))) (w 20968879 (b (d (d (d (d l)))) (d (d (d l))))))) (w 16777183 (b (w 20968879 (b (d (d (d (w 259979263 l)))) (w 40621759 (b (d (d l)) (d (d
l)))))) (w 20968879 (b (d (d (d l))) (w 40621759 (b (d (d l)) (d (d l))))))))))))) (d (w 8596459 (b (w 16248703 (b (w 16777183 (b (d (d l)) (d (d l)))) (w 16777183 (b (d (d l)) (d
(d l)))))) (w 10403839 (b (w 16248703 (b (w 16777183 (b (d (d l)) (d (d l)))) (w 16777183 (b (d (d l)) (d (d l)))))) (w 16248703 (b (w 16777183 (b (w 20968879 (b (d (d l)) (d (d
l)))) (w 20968879 (b (d l) (d l))))) (w 16777183 (b (w 20968879 (b (d l) (w 40621759 l))) (w 20968879 (b (d l) (w 40621759 l))))))))))))))))))) (d (w 1310719 (b (d (w 3438583 (b (d
(w 10485751 (b (w 16248703 l) (w 16248703 l)))) (d (w 10485751 l))))) (d (w 3438583 (b (d l) (d l))))))))))) (w 524221 (b (w 524287 (b (w 741679 (b u (w 942079 (b u (w 1048573 (b u
(w 1074559 (b u (w 1310719 (b (d (w 2991103 (b u (d (w 10485751 (b (w 16248703 (b u (w 16777183 (b u (d (w 38273023 (b (w 48228331 (b u (d (d (w 259979263 (b (d (d (d l))) (d (w
747440383 (b (d l) (d l)))))))))) (w 48228331 (b (d (d (w 259979263 (b (w 303792127 (b (d (d l)) (d (d l)))) (w 303792127 (b (d (d l)) (d (w 1186155391 l)))))))) (d (d (w 259979263
(b (w 303792127 (b (d l) (d l))) (w 303792127 (b (d l) (d l)))))))))))))))) (w 16248703 (b (w 16777183 (b (d (w 38273023 (b u (w 48228331 (b u (d (d (w 303792127 (b (d (d (w
2079833983 l))) (d (d l))))))))))) (d (w 38273023 (b (w 48228331 (b (d (d (d (d l)))) (d (d (d l))))) (w 48228331 (b (d (d (w 303792127 l))) (d (d (w 303792127 l)))))))))) (w
16777183 (b (d (w 38273023 (b (w 48228331 (b (d (d (w 259979263 (b (d (d l)) (d (d l)))))) (d (d (w 259979263 (b (d l) (d l))))))) (w 48228331 (b (d (d (w 259979263 (b (w 303792127
(b l (d l))) (w 303792127 l))))) (d (d (w 259979263 l)))))))) (d (w 38273023 (b (w 48228331 (b (d (d l)) (d (d l)))) (w 48228331 (b (d (d l)) (d (d l))))))))))))))))) (d (w 2991103
(b (d (d (w 16248703 (b (w 16777183 (b (w 23928823 (b (w 38273023 (b (d l) (d l))) (w 38273023 l))) (w 23928823 (b (w 38273023 l) (w 38273023 l))))) (w 16777183 (b (w 23928823 (b
(w 38273023 l) (w 38273023 l))) (w 23928823 (b (w 38273023 l) (w 38273023 l))))))))) (d (w 10403839 (b (w 16248703 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l))))) (w
16248703 (b (w 16777183 (b (w 29911039 l) (w 29911039 l))) (w 16777183 (b (w 29911039 l) (w 29911039 l))))))))))))))))))))) (w 741679 (b (d (b (d (b (d (d (w 16248703 (b (d l) (d
l))))) (d (d (w 16248703 l))))) (d (d (d l))))) (w 942079 (b (d (d (d (d l)))) (w 1074559 (b (d (b (d (b (d (w 16248703 l)) (d l))) (d (d l)))) (w 1310719 (b (d (w 2991103 (b (d (w
10485751 l)) (d (w 10485751 l))))) (d (w 2991103 (b (d l) (d l)))))))))))))) (w 524287 (b (w 741679 (b (w 1048573 (b (w 1483357 (b u (d (d (d (w 16248703 (b (d l) (d l)))))))) (w
1483357 (b (d (b (d (d (w 16248703 (b (w 16777183 (b (d (d l)) (d (d l)))) (w 16777183 (b (d (d l)) (d l))))))) (d (d (w 16248703 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d
l) (d l))))))))) (d (d (d l))))))) (w 942079 (b (w 1048573 (b (d (d (d (w 16248703 (b (d l) (d l)))))) (d (d (d (w 16248703 l)))))) (w 1048573 (b (w 1074559 (b (d (b (d (b (d (w
16248703 (b (d (d (d l))) (d (d l))))) (d (w 16248703 (b (d (d l)) (d l)))))) (d (d (w 16248703 l))))) (w 1310719 (b (d (w 2991103 (b (d (w 10485751 (b (w 16248703 (b (w 23928823
(b (w 38273023 l) (w 38273023 l))) (w 23928823 (b (w 38273023 l) (w 38273023 l))))) (w 16248703 (b (w 23928823 l) (w 23928823 l)))))) (d (w 10485751 (b (w 16248703 (b (d l) (d l)))
(w 16248703 (b (d l) (d l))))))))) (d (w 2991103 (b (d (d l)) (d (w 10403839 l))))))))) (w 1074559 (b (d (b (d (b (d (w 16248703 l)) (d (w 16248703 l)))) (d (d l)))) (w 1310719 (b
(d (w 2991103 (b (d (w 10485751 l)) (d (w 10485751 l))))) (d (w 2991103 (b (d (d l)) (d (w 10403839 l))))))))))))))) (w 741679 (b (d (b (d (b (d l) (d l))) (d (d l)))) (w 942079 (b
(d (d (d l))) (w 1074559 (b (d (b (d l) (d l))) (w 1310719 (b (d (w 2991103 (b (d l) (d l)))) (d (w 2991103 (b (d l) (d l)))))))))))))))))) (w 429823 (b (w 524287 (b (w 1048447 (b
(w 1048573 (b (w 1310719 (b (w 2096893 (b (w 3438583 (b (d (w 10485751 (b (w 16248703 (b (d l) (d l))) (w 16248703 (b (d l) (d l)))))) (d (w 10485751 (b (w 16248703 l) (w 16248703
l)))))) (w 3438583 (b (d (w 10485751 (b (w 16248703 l) (w 16248703 l)))) (d (w 10485751 l)))))) (w 2096893 (b (w 3438583 (b (d (w 10403839 l)) (d (w 8596459 l)))) (w 3438583 (b (d
(w 10403839 l)) (d l))))))) (w 1310719 (b (w 2096893 (b (w 3438583 (b (d (w 10485751 l)) (d (w 10485751 l)))) (w 3438583 (b (d (w 10485751 l)) (d l))))) (w 2096893 (b (w 3438583 (b
(d l) (d l))) (w 3438583 (b (d l) (d l))))))))) (w 1048573 (b (w 1310719 (b (d (w 3438583 (b (d (w 10485751 l)) (d l)))) (w 2621119 (b (w 3438583 (b (d l) (d l))) (w 3438583 (b (d
l) (d l))))))) (w 1310719 (b (d (w 3438583 (b (d l) (d l)))) (w 2621119 (b (w 3438583 (b (d l) (d l))) (w 3438583 (b (d l) (d l))))))))))) (w 1048447 (b (w 1310719 (b (w 2096893 (b
(w 3438583 (b (d l) (d l))) (w 3438583 l))) (w 2096893 (b (w 3438583 l) (w 3438583 l))))) (w 1310719 (b (d l) (w 2621119 l))))))) (w 524287 (b (w 741679 (b (w 1048447 (b (w 1048573
(b (w 1483357 (b (w 2096893 (b (w 2966713 (b (d (d l)) (d (d l)))) (w 2966713 (b (d (d l)) (d l))))) (w 2096893 (b (d (d l)) (d l))))) (w 1483357 (b (w 2096893 (b (w 2966713 (b (d
l) (d l))) (w 2966713 (b (d l) (d l))))) (w 2096893 (b (d l) (d l))))))) (w 1048573 (b (w 1483357 (b (d (b (d l) (d l))) (d (d l)))) (w 1483357 (b (d (b (d l) (d l))) (d l)))))))
(w 942079 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (d (d l)) (d (d l)))) (w 2096893 (b (d l) (d l))))) (w 1048573 (b (d (d l)) (d (d l)))))) (w 1048447 (b (w 1048573 (b (w
1074559 (b (w 2096893 (b (w 2149117 (b (d (b (d l) (d l))) (d l))) (w 2149117 (b (d l) (d l))))) (w 1310719 (b (w 2096893 (b (w 2991103 (b (d l) (d l))) (w 2991103 (b (d l) (d
l))))) (w 2096893 (b (w 2991103 (b (d l) (d l))) (w 2991103 (b (d l) (d l))))))))) (w 1074559 (b (w 2096893 (b (w 2149117 (b (d l) (d l))) (w 2149117 (b (d l) (d l))))) (w 1310719
(b (w 2096893 (b (w 2991103 (b (d l) (d l))) (w 2991103 (b (d l) (d l))))) (w 2096893 (b (w 2991103 (b (d l) (d l))) (w 2991103 (b (d l) (d l))))))))))) (w 1048573 (b (w 1074559 (b
(d (b (d l) (d l))) (w 1310719 (b (d (w 2991103 (b (d l) (d l)))) (w 2621119 (b (w 2991103 (b l (d l))) (w 2991103 (b (d l) (d l))))))))) (w 1074559 (b (d (b (d l) (d l))) (w
1310719 (b (d (w 2991103 (b l (d l)))) (w 2621119 (b l (w 2991103 l))))))))))))))) (w 741679 (b (w 1048447 (b (w 1483357 (b (w 2096893 (b (w 2966713 l) (w 2966713 l))) (w 2096893
l))) (w 1483357 (b (d l) (d l))))) (w 942079 (b (w 1048447 (b (d (b (d l) (d l))) (d l))) (w 1048447 (b (w 1074559 (b (w 2096893 l) (w 1310719 (b (w 2096893 (b (w 2991103 l) (w
2991103 l))) (w 2096893 (b (w 2991103 l) (w 2991103 l))))))) (w 1074559 (b (d l) (w 1310719 (b (d l) (w 2621119 l))))))))))))))))))))))))) (w 131071 (b (w 149503 (b (w 163819 (b u
(w 235519 (b u (w 262111 (b u (d (w 524287 (b (w 912409 (b u (w 942079 (b u (w 1048447 (b u (w 1048573 (b u (w 1310719 (b u (w 2031103 (b u (w 2621119 (b u (w 2990059 (b u (w
2991103 (b u (w 4194271 (b u (w 5077759 (b u (w 10076179 (b (w 12058531 (b u (w 16777183 (b (d (w 67108351 (b (d (d (d (w 536866807 (b (w 880273663 (b (d (w 2147483647 (b (d l) (d
l)))) (d (w 2147483647 (b (w 3708033871 l) (w 3708033871 l)))))) (w 880273663 (b (d (w 2147483647 l)) (d (w 2147483647 l))))))))) (d (d (d (w 880273663 l))))))) (d (w 67108351 (b
(d (d l)) (d (d l))))))))) (w 10403839 (b (w 12058531 (b (w 16777183 (b u (d (d (w 83230711 (b u (d (d (w 519962623 (b (d (d (w 2147483647 (b (w 4159700983 (b (d (w 9796632583 (b u
(d (d (d (d (d l)))))))) (d (w 9796632583 (b (d (d (d l))) (d (d (d l)))))))) (w 4159700983 (b (d (w 9796632583 (b (d (d l)) (d (d l))))) (d (w 9796632583 (b (d (d l)) (d (d
l))))))))))) (d (d (w 2147483647 (b (d (d l)) (d (d l)))))))))))))))) (w 16777183 (b (d (w 67108351 (b (w 83230711 (b u (d (d (w 519962623 (b (w 536866807 (b (w 880273663 (b (d (w
2147483647 (b (w 4159700983 l) (w 4159700983 l)))) (d (w 2147483647 (b (w 3828612751 l) (w 3828612751 l)))))) (w 880273663 (b (d (w 2147483647 l)) (d (w 2147483647 l)))))) (w
536866807 (b (w 880273663 (b (d (w 2147483647 l)) (d (w 2147483647 l)))) (w 880273663 (b (d l) (d l))))))))))) (w 83230711 (b (d (d (w 519962623 (b (w 880273663 (b (d l) (d l))) (w
880273663 (b (w 1039917313 (b (d l) (d l))) (w 1039917313 (b (d l) (d l))))))))) (d (d (w 519962623 (b (w 880273663 l) (w 880273663 l)))))))))) (d (w 67108351 (b (w 83230711 (b (d
(d l)) (d (d l)))) (w 83230711 (b (d (d l)) (d (d l))))))))))) (w 11960239 (b (w 12058531 (b (w 16121887 (b u (w 16777183 (b u (d (d (d (d (w 519962623 (b (d (d l)) (d (d
l)))))))))))) (w 16121887 (b (w 16777183 (b u (w 32243773 (b (d (w 67108351 (b u (d (d (d (d (w 2147205121 (b (w 2147483647 (b (w 4127202943 l) (w 4127202943 l))) (w 2147483647 (b
(w 3086984191 (b (w 4127202943 l) (w 4127202943 l))) (w 3086984191 (b l (w 4127202943 l)))))))))))))) (d (w 67108351 (b (d (d (d (w 536866807 (b (d l) (d l)))))) (d (d (d
l)))))))))) (w 16777183 (b (w 33292033 (b (d (d (d (w 519962623 (b (d (d (w 2147483647 (b (w 4159700983 l) (w 4159700983 l))))) (d (d l))))))) (w 46350427 (b (w 67108351 (b (d (d
(d (w 536866807 (b (d (d (w 2147483647 (b u (d (w 6123642367 (b (d (b u (d (d (d (d (d l))))))) (d (d (w 24494569471 (b (d (b (d (d l)) (d l))) (d (d l))))))))))))) (d (d (w
2147483647 (b (d (w 6123642367 (b (d l) (d l)))) (d (w 6123642367 (b (d l) (d l))))))))))))) (d (d (d (d l)))))) (w 67108351 (b (d (d (w 519962623 (b (w 536866807 (b (d l) (d l)))
(w 536866807 (b (w 741606847 (b l (d l))) (w 741606847 (b l (d l))))))))) (d (d (w 519962623 l))))))))) (w 33292033 (b (d (d (d l))) (w 46350427 (b (w 67108351 (b (d (d l)) (d (d
l)))) (w 67108351 (b (d (d l)) (d (d l)))))))))))))) (w 12058531 (b (w 16121887 (b (w 16777183 (b u (w 32243773 (b (w 41937919 (b u (d (d (w 167751679 (b u (w 167771839 (b u (d (w
671006719 (b (d (b (w 2147483647 (b (w 4127202943 (b (d l) (d l))) (w 4127202943 l))) (w 2147483647 (b (w 4127202943 (b (w 5368053751 l) (w 5368053751 l))) (w 4127202943 l))))) (d
(w 2147483647 (b (w 4127202943 l) (w 4127202943 l))))))))))))))) (w 41937919 (b (d (d (d (d (d l))))) (d (d (w 167751679 (b (d (d l)) (w 167771839 (b (d (d l)) (d (w 671006719
l)))))))))))))) (w 16777183 (b (d (w 41937919 (b (d (w 151895047 (b (d (w 519962623 (b (d (d l)) (d (d l))))) (d (w 519962623 (b (d (d l)) (d (d l)))))))) (d (w 151895047 (b (w
167751679 (b (d (w 519962623 (b (d l) (d l)))) (d (w 519962623 l)))) (w 167751679 (b (d (w 519962623 l)) (d (w 519962623 l)))))))))) (d (w 41937919 (b (d (w 151895047 (b (d l) (d
l)))) (d (w 151895047 (b (w 167751679 (b l (w 167771839 (b l (d l))))) (w 167751679 (b (d l) (w 167771839 (b (d l) (d l))))))))))))))) (w 14598559 (b (w 16777183 (b (w 33292033 (b
(d (d (d (d (d l))))) (d (w 67108351 (b (d (w 151895047 (b (d (w 536866807 l)) (d (w 536866807 l))))) (d (w 151895047 (b (d l) (d l))))))))) (w 33292033 (b (d (d (d l))) (d (w
67108351 (b (d (w 151895047 (b (d l) (d l)))) (d (w 151895047 l))))))))) (w 16121887 (b (w 16777183 (b (w 30146329 (b (w 32243773 (b u (d (d (d (d (d l))))))) (w 32243773 (b (w
41937919 (b (w 67108351 (b u (d (d (d (w 880273663 (b (d (w 2147483647 (b (w 4127202943 (b (w 7042189303 l) (w 7042189303 l))) (w 4127202943 l)))) (d (w 2147483647 (b (w 3086984191
(b (w 4127202943 l) (w 3858288547 l))) (w 3086984191 l))))))))))) (w 60293119 (b (w 67108351 (b u (d (d (d (d (w 1929379807 l))))))) (w 67108351 (b (d (w 167751679 (b (d (w
536866807 (b (w 880273663 (b (d (w 2147483647 (b (w 4127202943 l) (w 4127202943 l)))) (d (w 2147483647 (b (w 4127202943 l) (w 4127202943 l)))))) (w 880273663 (b (d (w 2147483647
l)) (d (w 2147483647 l))))))) (w 241172479 (b (d (b (w 536866807 (b (d (d (w 2147483647 (b (w 4127202943 l) (w 4127202943 l))))) (d (d l)))) (w 536866807 (b (d (d l)) (d (d l))))))
(d (w 536866807 (b (w 671006719 (b (w 880273663 (b (w 1342013437 (b (w 2147483647 l) (w 2147483647 l))) (w 1342013437 (b (w 2147483647 l) (w 2147483647 l))))) (w 880273663 (b (d l)
(d l))))) (w 671006719 (b (w 880273663 (b (w 1342013437 l) (w 1342013437 l))) (w 880273663 (b (d l) (d l))))))))))))) (d (w 167751679 (b (d (d (w 880273663 l))) (w 241172479 (b (d
(b (d l) (d l))) (d (w 671006719 l))))))))))))) (w 41937919 (b (w 67108351 (b (d (d (d (w 536866807 (b (w 880273663 l) (w 880273663 l)))))) (d (d (d l))))) (w 60293119 (b (w
67108351 (b (d (d (d (w 536866807 (b (d l) (d l)))))) (d (d (d l))))) (w 67108351 (b (d (w 167751679 (b (d (w 536866807 l)) (w 241172479 (b (d l) (d l)))))) (d (w 167751679 (b (d
l) (w 241172479 (b (d l) (d l)))))))))))))))) (w 30146329 (b (w 32243773 (b (d (d (d l))) (d (d (d l))))) (w 32243773 (b (w 41937919 (b (w 67108351 (b (d (d (d l))) (d (d l)))) (w
60293119 (b (w 67108351 (b (d (d (d l))) (d (d l)))) (w 67108351 (b (w 120586009 (b (d l) (w 167751679 (b (d l) (w 167771839 (b (d l) (w 241172479 (b l (d l))))))))) (w 120586009
(b (d l) (w 167751679 (b (d l) (w 167771839 (b (d l) (w 241172479 l))))))))))))) (w 41937919 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 60293119 (b (w 67108351 (b (d (d l)) (d (d
l)))) (w 67108351 (b (w 120586009 (b (d l) (w 167751679 (b l (w 167771839 (b l (w 241172479 l))))))) (w 120586009 (b (d l) (w 167751679 l))))))))))))))) (w 16777183 (b (w 29911039
(b (d (w 67108351 (b (d (d l)) (d (d l))))) (w 30146329 (b (d (d (w 151895047 (b (d l) (d l))))) (w 33292033 (b (w 41937919 (b (d (d (d l))) (w 60293119 (b (d (d l)) (d (w
167751679 (b (d l) (w 241172479 l)))))))) (w 41937919 (b (w 46350427 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (d (w 151895047 (b (d l) (d l)))) (d (w 151895047 (b (d
l) (d l)))))))) (w 46350427 (b (w 67108351 (b (d (w 167751679 (b (d l) (d l)))) (d (w 167751679 l)))) (w 60293119 (b (w 67108351 (b (d (w 151895047 (b (d l) (d l)))) (d (w
151895047 (b (d l) (d l)))))) (w 67108351 (b (d (w 151895047 (b (w 167751679 (b (d l) (w 241172479 l))) (w 167751679 (b (d l) (w 239259109 l)))))) (d (w 151895047 (b (w 167751679
l) (w 167751679 l)))))))))))))))))) (w 29911039 (b (d (w 67108351 (b (d l) (d l)))) (w 30146329 (b (d (d l)) (w 33292033 (b (w 41937919 (b (d (d l)) (w 60293119 (b (d l) (w
120586009 l))))) (w 41937919 (b (w 46350427 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))) (w 46350427 (b (w 67108351 (b (d l) (d l))) (w 60293119 (b (w 67108351 (b
(d l) (d l))) (w 67108351 (b (w 120586009 l) (w 120586009 l))))))))))))))))))))))))))))))))))))))))))))))))))) (w 912409 (b (w 1048447 (b (d (b u (d (w 4194271 (b u (d (d (w
29197087 (b (w 33292033 (b u (d (w 67108351 (b u (d (w 151895047 (b u (d (d (w 934306783 (b (d (w 2147483647 (b (w 4260888607 (b l (w 4261412863 (b (d l) (w 8522760703 l))))) (w
4260888607 l)))) (d (w 2147483647 (b (w 4260888607 l) (w 4260888607 l)))))))))))))))) (w 33292033 (b (d (d (d (d (d (d l)))))) (d (w 67108351 (b (d (w 151895047 (b (d (w 536866807
(b (d l) (d l)))) (d (w 536866807 (b (d l) (d l))))))) (d (w 151895047 (b (d (d l)) (d (d l))))))))))))))))))) (d (d (w 4194271 (b (d (d (w 29197087 l))) (d (d l)))))))) (w 942079
(b (w 1048447 (b (w 2031103 (b u (w 2096893 (b u (d (w 4194271 (b u (d (w 16121887 (b (d (b u (d (w 67108351 (b u (d (d (d (d (d l)))))))))) (d (w 33292033 (b (d (d (d (w 519962623
l)))) (d (w 67108351 (b (d (w 151895047 (b (d l) (d l)))) (d (w 151895047 (b (d l) (d l)))))))))))))))))))) (w 2031103 (b (d (w 4194271 (b (d (w 16248823 (b (d (w 33554167 (b (d (d
l)) (d (d l))))) (d (w 33554167 (b (d l) (d l))))))) (d (w 16248823 (b (d (w 33292033 (b l (d l)))) (d l))))))) (d (w 4194271 (b (d (w 16121887 (b (d l) (d l)))) (d (w 16121887
l))))))))) (w 1048447 (b (w 1310719 (b (w 2031103 (b u (w 2096893 (b u (w 2991103 (b (w 4194271 (b u (d (w 10485751 (b u (d (w 23928823 (b u (d (w 67108351 (b (d (d (w 519962623 (b
(w 536866807 (b (d l) (d l))) (w 536866807 (b (d l) (d l))))))) (d (d (w 519962623 l)))))))))))))) (w 4194271 (b (d (w 10485751 (b (w 16121887 (b u (d (w 33554167 (b (w 46350427 (b
u (d (w 151895047 (b (d (w 519962623 (b (d (w 1073733343 (b u (d (w 2147483647 (b u (w 3086983363 (b u (w 4159700983 (b (d (w 8588877823 (b u (d (d (w 61740101887 (b (d (w
137422045183 (b (d (d (d l))) (d (d (d l)))))) (w 85899272191 (b (w 137422045183 (b (d (d (d l))) (d (d (d l))))) (w 137422045183 (b (d (d l)) (d (d l))))))))))))) (d (w 8588877823
(b (d (d (w 61740101887 (b (d l) (w 85899272191 (b (d l) (d l))))))) (d (d (w 61740101887 l)))))))))))))))) (d (w 1073733343 (b (d (w 2147483647 (b (d (w 8588877823 (b (d (d l)) (d
(d l))))) (d (w 8588877823 (b (d l) (d l))))))) (d (w 2147483647 (b (w 3086983363 (b (d (w 8588877823 (b (d l) (d l)))) (d (w 8588877823 (b (d l) (d l)))))) (w 3086983363 (b (d (w
8588877823 l)) (d (w 8588877823 l))))))))))))) (d (w 519962623 (b (w 880273663 (b (w 1073733343 (b (d (w 2147483647 (b (w 4159700983 l) (w 4159700983 l)))) (d (w 2147483647 (b (w
4159700983 l) (w 4159700983 l)))))) (w 1073733343 (b (d (w 2147483647 (b (w 4159700983 l) (w 4159700983 l)))) (d (w 2147483647 (b (w 3086983363 (b l (w 4159700983 l))) (w
3086983363 l)))))))) (w 741606847 (b (w 1073733343 (b (d (w 2147483647 (b (d l) (d l)))) (d l))) (w 880273663 (b (w 1073733343 (b (d (w 2147483647 (b (w 4260888607 l) (w 4260888607
l)))) (d l))) (w 1073733343 (b (d (w 2147483647 (b (w 4260888607 l) (w 4260888607 l)))) (d l))))))))))))))) (w 46350427 (b (d (d (d (d (d l))))) (d (w 151895047 (b (d (w 519962623
l)) (d (w 519962623 l)))))))))))) (w 16121887 (b (d (b (w 33554167 (b (d (d (d (d (w 880273663 (b (w 1073733343 (b (d l) (d l))) (w 1073733343 (b (d l) (d l))))))))) (d (d (d (d
l)))))) (w 33554167 (b (d (d (d (d l)))) (d (d (d l))))))) (d (w 33554167 (b (w 46350427 (b (d (d l)) (d (w 151895047 (b (d l) (d l)))))) (w 46350427 (b (d (d l)) (d (w 151895047
l)))))))))))) (d (w 10485751 (b (w 12058531 (b (w 16121887 (b (d (b (d (d (d l))) (d (d l)))) (d (d (d l))))) (w 16121887 (b (d (b (d (w 67108351 (b (d l) (d l)))) (d (w 67108351
(b (d l) (d l)))))) (d (w 33292033 (b (d l) (w 46350427 (b (w 67108351 l) (w 67108351 l)))))))))) (w 12058531 (b (w 16121887 (b (d (b (d (d l)) (d l))) (d (d l)))) (w 16121887 (b
(d (b (d l) (d l))) (d (w 33292033 (b (d l) (w 46350427 (b l (w 67108351 l))))))))))))))))))))) (w 2031103 (b (w 2096893 (b (w 2990059 (b u (w 2991103 (b u (w 4194271 (b u (d (w
10403839 (b (w 12058531 (b u (w 16248823 (b (d (d (w 67108351 (b u (w 83230711 (b u (d (d (d (w 880273663 (b (d (w 2147483647 l)) (d (w 2147483647 l))))))))))))) (d (d (w 67108351
(b (w 83230711 (b (d (d (w 536866807 l))) (d (d l)))) (w 83230711 (b (d (d l)) (d (d l)))))))))))) (w 11960239 (b (w 12058531 (b u (w 16248823 (b (d (w 33292033 (b u (d (w 67108351
(b (d (d (w 532610821 (b (w 536866807 (b (d (d (w 2147483647 (b (d (w 5979566863 (b (w 6123642367 (b (d l) (d l))) (w 6123642367 (b (d l) (d l)))))) (d (w 5979566863 (b l (w
6123642367 (b (d l) (d l)))))))))) (d (d (w 2147483647 (b (d (w 5979566863 l)) (d l))))))) (w 536866807 (b (d (d (w 2147483647 (b (w 4261412863 (b (w 5979566863 l) (w 5979566863
l))) (w 4261412863 l))))) (d (d (w 2147483647 (b (w 4261412863 l) (w 4261412863 l))))))))))) (d (d (w 532610821 (b (d l) (d l))))))))))) (d (w 33292033 (b (d (d (d (d l)))) (d (w
67108351 (b (d (d l)) (d (d l)))))))))))) (w 12058531 (b (w 16248823 (b (d (d (d (w 151895047 (b (d (d (d l))) (d (w 532610821 (b (d l) (w 665845759 (b (d l) (w 1299905839
l))))))))))) (d (d (d (w 151895047 (b (d l) (d l)))))))) (w 16248823 (b (w 29911039 (b (d (w 67108351 (b (d (d l)) (d (d l))))) (w 30146329 (b (d (d (w 151895047 (b (d l) (d l)))))
(w 33292033 (b (w 60293119 (b (d (d (d l))) (d (d l)))) (w 60293119 (b (w 67108351 (b (d (w 151895047 (b (d l) (d l)))) (d (w 151895047 (b (d l) (d l)))))) (w 67108351 (b (d (w
151895047 (b (w 241172479 l) (w 241172479 l)))) (d (w 151895047 (b (w 241172479 l) (w 241172479 l)))))))))))))) (w 29911039 (b (d (w 67108351 (b (d l) (d l)))) (w 30146329 (b (d (d
l)) (w 33292033 (b (w 60293119 (b (d l) (d l))) (w 60293119 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l)))))))))))))))))))))))))) (w 2990059 (b (w 2991103 (b u (w
4194271 (b (d (w 16248823 (b (w 23920471 (b u (w 33554167 (b u (d (d (d (w 275085427 (b (d (d (w 2147483647 (b (w 4260888607 l) (w 4260888607 l))))) (d (d (w 1530910207 (b (w
2147483647 l) (w 2147483647 l)))))))))))))) (w 23920471 (b (w 33554167 (b u (d (d (d (d (d l))))))) (w 33554167 (b (d (d (d (w 275085427 (b (d l) (d l)))))) (d (d (d l)))))))))) (d
(w 12058531 (b (w 16248823 (b (w 23920471 (b (d (d (d l))) (d (d l)))) (w 23920471 (b (d (d l)) (d (d l)))))) (w 16248823 (b (w 23920471 (b (w 33292033 (b (d (d l)) (d (w 67108351
(b (d l) (d l)))))) (w 33292033 (b (d l) (d l))))) (w 23920471 (b (w 33292033 (b (d l) (d l))) (w 33292033 (b (d l) (d l)))))))))))))) (w 2991103 (b (w 4194271 (b (d (w 11960239 (b
u (w 16248823 (b (w 23928823 (b u (w 33554167 (b u (d (d (w 239288239 (b (d (d (d (w 2147483647 (b (d l) (d l)))))) (d (d (w 1299905839 (b (w 2147483647 l) (w 1342012159 (b (w
2147483647 l) (w 2147483647 l))))))))))))))) (w 23928823 (b (w 33554167 (b u (d (d (d (d (d l))))))) (w 33554167 (b (d (d (w 239288239 (b (d l) (d l))))) (d (d (w 239288239
l)))))))))))) (d (w 11960239 (b (w 16248823 (b (w 23928823 (b (d (w 67108351 (b (d l) (d l)))) (d (w 67108351 (b (d l) (d l)))))) (w 23928823 (b (d (w 67108351 (b (d l) (d l)))) (d
(w 67108351 l)))))) (w 16248823 (b (w 23928823 (b (d (w 67108351 (b (d l) (d l)))) (d (w 67108351 l)))) (w 23928823 (b (d (w 67108351 l)) (d (w 67108351 l))))))))))) (w 4194271 (b
(d (w 10403839 (b (w 16248823 (b (d (w 33554167 (b (d (w 83230711 l)) (d l)))) (d (w 33554167 (b (d l) (d l)))))) (w 11960239 (b (w 16248823 (b (d (w 33554167 (b (d (d l)) (d l))))
(d (w 33554167 (b (d l) (d l)))))) (w 16248823 (b (w 29911039 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (w 60293119 l) (w 60293119 l))))) (w 29911039 (b (w 33554167 (b (d l)
(d l))) (w 33554167 (b (w 60293119 l) (w 60293119 l)))))))))))) (d (w 10403839 (b (w 12058531 (b (w 16248823 (b (d (d l)) (d l))) (w 16248823 (b (d (d l)) (d l))))) (w 11960239 (b
(w 12058531 (b (w 16248823 (b (d (d l)) (d l))) (w 16248823 (b (d l) (d l))))) (w 12058531 (b (w 16248823 (b (d l) (d l))) (w 16248823 (b (w 29911039 (b l (w 30146329 (b l (w
33292033 l))))) (w 29911039 l)))))))))))))))))) (w 2096893 (b (w 2990059 (b (w 2991103 (b u (w 4194271 (b (d (w 16121887 (b (w 23920471 (b u (w 32243773 (b u (w 33554167 (b u (d (d
(d (w 275085427 (b (d (d l)) (d (d l))))))))))))) (w 23920471 (b (w 33554167 (b (w 46350427 (b u (d (d (d (w 519962623 (b (w 532610821 (b (d (w 1073733343 (b (d l) (d l)))) (d (w
1073733343 (b (d l) (d l)))))) (w 532610821 (b (d (w 1073733343 (b (d l) (d l)))) (w 741606847 (b (w 1073733343 l) (w 1073733343 (b (d l) (d l)))))))))))))) (w 46350427 (b (d (d (d
(d l)))) (d (d (d l))))))) (w 33554167 (b (w 46350427 (b (d (d (d l))) (d (d (w 275085427 (b l (w 519962623 l))))))) (w 46350427 (b (d (d (d l))) (d (d (w 275085427 l))))))))))))
(d (w 12058531 (b (w 16121887 (b (w 23920471 (b (w 32243773 (b (d (d l)) (d (d l)))) (w 32243773 (b (d (d l)) (d (d l)))))) (w 23920471 (b (d (d l)) (d (d l)))))) (w 16121887 (b (w
23920471 (b (w 32243773 (b (d (w 67108351 (b (d l) (d l)))) (d l))) (w 32243773 (b (d l) (d l))))) (w 23920471 (b (w 33292033 (b (d l) (w 46350427 (b l (w 67108351 l))))) (w
33292033 (b (d l) (w 46350427 (b l (w 67108351 l)))))))))))))))) (w 2991103 (b (w 4194271 (b (w 5077759 (b u (d (w 11960239 (b (d (w 23928823 (b u (w 33554167 (b u (d (d (d (w
519962623 (b (d (d (w 2147483647 (b u (w 4159700983 (b u (w 6123642367 (b u (w 6125778943 (b u (d (w 24494569471 (b (d (b (d (w 137437872127 (b (d l) (d l)))) (d (w 137437872127 (b
(d l) (d l)))))) (d (d (w 137437872127 l)))))))))))))))) (d (d (w 2147483647 (b (d (w 6123642367 (b (w 6125778943 (b (w 12247284733 (b (w 16636749061 l) (w 16636749061 l))) (w
12247284733 l))) (w 6125778943 (b (d l) (d l)))))) (d (w 6123642367 (b (w 6125778943 (b (w 12247284733 l) (w 12247284733 l))) (w 6125778943 (b (d l) (d l)))))))))))))))))))) (d (w
23928823 (b (w 33554167 (b (d (d (d (w 519962623 (b (w 671083339 (b (d l) (w 1073733343 (b (w 1914305839 l) (w 1914305839 l))))) (w 671083339 (b (d l) (w 1073733343 (b (w
1914305839 l) (w 1914305839 l)))))))))) (d (d (d (w 519962623 l)))))) (w 33554167 (b (d (d (w 239288239 (b (d l) (d l))))) (d (d (w 239288239 l))))))))))))) (w 5077759 (b (d (b (d
(w 23928823 (b u (d (w 67108351 (b (d (d (d (w 536866807 (b (d (d l)) (d l)))))) (d (d (d l))))))))) (d (w 23928823 (b (d (w 67108351 (b (d (d l)) (d (d l))))) (d (w 67108351 (b (d
l) (d l))))))))) (d (w 11960239 (b (d (w 23928823 (b (d (w 67108351 (b (d l) (d l)))) (d (w 67108351 l))))) (d (w 23928823 (b (d (w 67108351 l)) (d (w 67108351 l)))))))))))) (w
4194271 (b (w 5077759 (b (d (b (d (w 33554167 (b (d (d (w 151895047 (b (d l) (d l))))) (d (d l))))) (d (w 33554167 (b (d (d l)) (d (d l))))))) (w 10076179 (b (d (w 33554167 (b (d
l) (d l)))) (w 10403839 (b (d (w 33554167 (b (d l) (d l)))) (w 11960239 (b (w 16121887 (b (d (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))) (d (w 33554167 (b (w
46350427 (b l (d l))) (w 46350427 (b l (d l)))))))) (w 14598559 (b (d (w 33554167 (b (d l) (d l)))) (w 16121887 (b (d (b (w 33554167 (b (w 60293119 l) (w 60293119 l))) (w 33554167
(b (w 60293119 l) (w 60293119 l))))) (w 29911039 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (w 46350427 l) (w 46350427 l))))))))))))))))) (w 5077759 (b (d (b (w 12058531 (b (d
(d (d l))) (d (w 33292033 (b (d l) (d l)))))) (w 12058531 (b (d (d l)) (d (w 33292033 (b l (d l)))))))) (w 10076179 (b (w 12058531 (b (d (d l)) (d (d l)))) (w 10403839 (b (w
12058531 (b (d (d l)) (d (d l)))) (w 11960239 (b (w 12058531 (b (w 16121887 (b (d l) (d l))) (w 16121887 (b (d l) (d l))))) (w 12058531 (b (w 16121887 (b (d l) (d l))) (w 14598559
(b (d l) (w 16121887 (b (w 30146329 l) (w 29911039 l))))))))))))))))))))) (w 2990059 (b (w 2991103 (b (w 4194271 (b (d (d (w 23920471 (b (w 23928823 (b (w 33554167 (b (d (d l)) (d
(d l)))) (w 33554167 (b (d (d l)) (d (d l)))))) (w 23928823 (b (w 33554167 (b (d (d l)) (d (d l)))) (w 33554167 (b (d (d l)) (d l))))))))) (d (d (w 23920471 (b (w 23928823 (b (d l)
(d l))) (w 23928823 (b (d l) (d l))))))))) (w 4194271 (b (d (w 16121887 (b (w 23920471 (b (w 32243773 l) (w 32243773 l))) (w 23920471 (b (w 33554167 l) (w 33554167 l)))))) (d (w
12058531 (b (w 16121887 (b (w 23920471 l) (w 23920471 l))) (w 16121887 (b (w 23920471 l) (w 23920471 l)))))))))) (w 2991103 (b (w 4194271 (b (w 5077759 (b (d (b (d (w 23928823 (b
(w 33554167 (b (d (d l)) (d l))) (w 33554167 (b (d l) (d l)))))) (d (w 23928823 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l)))))))) (d (w 11960239 (b (d (w 23928823
(b (w 33554167 l) (w 33554167 l)))) (d (w 23928823 (b (w 33554167 l) (w 33554167 l))))))))) (w 5077759 (b (d (b (d (w 23928823 (b (d l) (d l)))) (d (w 23928823 l)))) (d (w 11960239
(b (d l) (d l)))))))) (w 4194271 (b (w 5077759 (b (d (b (d (w 33554167 l)) (d (w 33554167 l)))) (w 10076179 (b (d l) (w 10403839 (b (d l) (w 11960239 (b (w 16121887 (b (d l) (d
l))) (w 14598559 (b (d l) (w 16121887 (b (d l) (w 29911039 l))))))))))))) (w 5077759 (b (d (b (w 12058531 (b (d l) (d l))) (w 12058531 (b (d l) (d l))))) (w 10076179 (b (w 12058531
(b (d l) (d l))) (w 10403839 (b (w 12058531 (b (d l) (d l))) (w 11960239 (b (w 12058531 (b (w 16121887 l) (w 16121887 l))) (w 12058531 (b (w 16121887 l) (w 14598559 (b l (w
16121887 l))))))))))))))))))))))))) (w 1310719 (b (w 2031103 (b (w 2991103 (b (w 4194271 (b (d (w 10485751 (b (w 16248823 (b (w 23928823 (b (w 33554167 (b (d (d (d (d l)))) (d (d
(d l))))) (w 33554167 (b (d (d (d l))) (d (d (d l))))))) (w 23928823 (b (w 33554167 (b (d (d (d l))) (d (d l)))) (w 33554167 (b (d (d l)) (d (d l)))))))) (w 16248823 (b (w 23928823
(b (w 33554167 (b (d (d l)) (d (d l)))) (w 33554167 (b (d (d l)) (d (d l)))))) (w 23928823 (b (w 33554167 (b (d (d l)) (d (d l)))) (w 33554167 (b (d (d l)) (d l)))))))))) (d (w
10485751 (b (w 16248823 (b (w 23928823 (b (d (w 67108351 l)) (d l))) (w 23928823 (b (d l) (d l))))) (w 16248823 (b (w 23928823 (b (d l) (d l))) (w 23928823 (b (d l) (d l))))))))))
(w 4194271 (b (d (w 10485751 (b (w 16248823 (b (d (w 33554167 (b (d l) (d l)))) (d (w 33554167 (b (d l) (d l)))))) (w 16248823 (b (d (w 33554167 (b (d l) (d l)))) (d l)))))) (d (w
10485751 (b (w 12058531 (b (w 16248823 (b (d l) (d l))) (w 16248823 (b (d l) (d l))))) (w 12058531 (b (w 16248823 (b (d l) (d l))) (w 16248823 (b (d l) (d l)))))))))))) (w 2991103
(b (w 4194271 (b (d (w 10485751 (b (d (w 23928823 (b (w 33554167 l) (w 33554167 l)))) (d (w 23928823 l))))) (d (w 10485751 (b (d l) (d l)))))) (w 4194271 (b (d (w 10485751 (b (w
16121887 (b (d l) (d l))) (w 16121887 (b l (d l)))))) (d (w 10485751 (b (w 12058531 (b (w 16121887 l) (w 16121887 l))) (w 12058531 (b (w 16121887 l) (w 16121887 l)))))))))))) (w
2031103 (b (w 2621119 (b (w 2991103 (b (w 4194271 (b (d (w 16248823 (b (w 23928823 (b (w 33554167 l) (w 33554167 l))) (w 23928823 l)))) (d (w 16248823 l)))) (w 4194271 (b (d (w
16248823 (b (d l) (d l)))) (d (w 12058531 (b (w 16248823 l) (w 16248823 l)))))))) (w 2990059 (b (w 2991103 (b (w 4194271 (b (d (w 16248823 (b (w 23920471 l) (w 23920471 l)))) (d (w
16248823 l)))) (w 4194271 (b (d (w 16248823 l)) (d (w 12058531 (b l (w 16248823 l)))))))) (w 2991103 (b (w 4194271 (b (d (w 11960239 (b (w 16248823 l) (w 16248823 l)))) (d (w
11960239 (b l (w 16248823 l)))))) (w 4194271 (b (d (w 10403839 (b (w 16248823 l) (w 11960239 (b (w 16248823 l) (w 16248823 l)))))) (d (w 10403839 (b (w 12058531 l) (w 11960239
l)))))))))))) (w 2621119 (b (w 2991103 (b (w 4194271 (b (d (d l)) (d (d l)))) (w 4194271 (b (d (w 16121887 l)) (d (w 12058531 l)))))) (w 2990059 (b (w 2991103 (b (w 4194271 (b (d
(d l)) (d (d l)))) (w 4194271 (b (d (w 16121887 l)) (d (w 12058531 l)))))) (w 2991103 (b (w 4194271 (b (w 5077759 (b (d (b (d l) (d l))) (d (w 11960239 l)))) (w 5077759 (b (d l) (d
l))))) (w 4194271 (b (w 5077759 (b (d l) (w 10076179 l))) (w 5077759 (b (d l) (w 10076179 l)))))))))))))))))))))))))))))) (w 163819 (b (d (w 429823 (b (w 524287 (b u (d (w 2031103
(b u (w 3438583 (b (w 4194271 (b u (d (w 16121887 (b u (d (w 33292033 (b (d (d (d (w 519962623 l)))) (d (w 67108351 (b (d (d (w 519962623 l))) (d (d l))))))))))))) (w 4194271 (b (d
(w 16121887 (b (d (b (w 33554167 (b u (d (d (d (d (d l))))))) (w 33554167 (b (d (d (d (d (d l))))) (d (d (d l))))))) (d (w 33554167 (b (d (d (d l))) (d (d l)))))))) (d (w 16121887
(b (d (b (d l) (d l))) (d (w 33292033 (b (d l) (d l)))))))))))))))) (w 524287 (b (d (b u (w 2031103 (b (w 2991103 (b u (w 4194271 (b (d (w 16248823 (b u (w 16777183 (b u (w
33554167 (b (w 38273023 (b u (d (d (w 241141567 (b (w 303792127 (b u (d (w 1073733343 (b (w 1224734431 (b u (w 2147483647 (b (w 4261412863 (b u (w 4898937727 (b u (d (d (d (d (d
l))))))))) (w 4261412863 (b (w 4898937727 (b (d (d (d (d l)))) (d (d (d (d l)))))) (w 4898937727 (b (d (d (d l))) (d (d (d l))))))))))) (w 1224734431 (b (w 2147483647 (b (w
4261412863 (b (d (d (d (d (d (d (d l))))))) (w 8522758417 (b (d (d (d (d l)))) (d (d (d l))))))) (w 4261412863 (b (d (d (d l))) (w 8522758417 (b (d (d l)) (d (d l)))))))) (w
2147483647 (b (w 4261412863 (b (w 4898908381 (b (d (d (d l))) (w 4898937727 (b (d (d (d l))) (d (d (d l))))))) (w 4898908381 (b (d (d l)) (w 4898937727 (b (w 8522758417 (b (d (d
l)) (d (d l)))) (w 8522758417 (b (d l) (d l))))))))) (w 4261412863 (b (w 4898908381 (b (d (d l)) (w 4898937727 (b (d (d l)) (d (d l)))))) (w 4898908381 (b (d (d l)) (w 4898937727
(b (w 8522758417 (b (d l) (d l))) (w 8522758417 (b (d l) (d l)))))))))))))))))) (w 303792127 (b (d (w 1073733343 (b (d (w 2147483647 (b (d (d (d (d l)))) (d (d (d l)))))) (d (w
2147483647 (b (w 3086983363 (b (d (d l)) (d (d l)))) (w 3086983363 (b (d (d l)) (d (d l)))))))))) (w 382681183 (b (d (w 1073733343 (b (d (w 2147483647 (b (w 4261412863 (b (d (d l))
(d (d l)))) (w 4261412863 (b (d l) (d l)))))) (d (w 2147483647 (b (w 3086983363 (b (w 4261412863 (b (d l) (d l))) (w 4261412863 (b (d l) (w 8522758417 l))))) (w 3086983363 (b (w
4261412863 (b (d l) (d l))) (w 4261412863 (b (d l) (w 8522758417 l))))))))))) (d (w 1073733343 (b (w 1224734431 (b (w 2147483647 (b (w 4261412863 (b (d l) (d l))) (w 4261412863
l))) (w 1760559103 (b (w 2147483647 (b (w 4261412863 (b (d l) (d l))) (w 4261412863 l))) (w 2147483647 (b (w 4261412863 (b (w 4898937727 l) (w 4898937727 l))) (w 4261412863
l))))))) (w 1224734431 (b (w 2147483647 (b (w 3086983363 (b (w 4261412863 l) (w 4261412863 l))) (w 3086983363 (b l (w 4261412863 l))))) (w 1760559103 (b (w 2147483647 (b (w
4261412863 l) (w 4261412863 l))) (w 2147483647 (b (w 3086983363 (b (w 4261412863 l) (w 4261412863 l))) (w 3086983363 (b l (w 4261412863 l)))))))))))))))))))))) (w 38273023 (b (d (d
(w 241141567 (b (d (d (d (w 2147483647 (b (w 4261412863 l) (w 4261412863 l)))))) (d (d (d l))))))) (d (d (w 241141567 (b (w 303792127 (b (d l) (d l))) (w 303792127 (b (d l) (w
382681183 (b (d l) (d l)))))))))))))))))) (d (w 12058531 (b (w 16248823 (b (w 16777183 (b (d (w 38273023 (b (d (d (d (d l)))) (d (d (w 303792127 l)))))) (d (w 38273023 (b (d (d (d
l))) (d (d l))))))) (w 16777183 (b (d (w 38273023 (b (d (d l)) (d (d l))))) (d (w 38273023 (b (d (d l)) (d (d l))))))))) (w 16248823 (b (w 16777183 (b (w 33292033 (b (w 38273023 (b
(d (d (w 241141567 l))) (d (d l)))) (w 38273023 (b (w 67108351 (b (d (w 241141567 l)) (d (w 241141567 l)))) (w 67108351 (b (d l) (d l))))))) (w 33292033 (b (w 38273023 (b (d (d l))
(d (d l)))) (w 38273023 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))))))) (w 16777183 (b (w 33292033 (b (w 38273023 (b (d (d l)) (d (d l)))) (w 38273023 (b (w
67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))))) (w 33292033 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (w 67108351 (b (d l) (d l))) (w 67108351 l)))))))))))))))) (w
2991103 (b (w 4194271 (b (d (d (w 16777183 (b (w 23928823 (b (w 33554167 (b (w 37067647 (b (d (b (d (d (d (w 1073733343 l)))) (d (d (d l))))) (w 38273023 (b (d (d (d (w 519962623
l)))) (d (d (d l))))))) (w 37067647 (b (d (b (d (d l)) (d (d l)))) (w 38273023 (b (d (d (d l))) (d (d (d l))))))))) (w 33554167 (b (w 37067647 (b (d (b (d (d l)) (d (d l)))) (w
38273023 (b (d (d (d l))) (d (d (d l))))))) (w 37067647 (b (d (b (d (d l)) (d l))) (w 38273023 (b (d (d l)) (d (d l)))))))))) (w 23928823 (b (w 33554167 (b (w 37067647 (b (d (b (d
(d l)) (d l))) (w 38273023 (b (d (d (d l))) (d (d l)))))) (w 37067647 (b (d (b (d l) (d l))) (w 38273023 (b (d (d l)) (d (d l)))))))) (w 33554167 (b (w 37067647 (b (d (b (d l) (d
l))) (w 38273023 (b (d (d l)) (d (d l)))))) (w 37067647 (b (d (b (d l) (d l))) (w 38273023 (b (d (d l)) (d (d l)))))))))))))) (d (d (w 16777183 (b (w 23928823 (b (w 37067647 (b (w
67108351 l) (w 38273023 (b (w 67108351 l) (w 67108351 l))))) (w 37067647 (b (w 67108351 l) (w 38273023 (b (w 67108351 l) (w 67108351 l))))))) (w 23928823 (b (w 37067647 (b (w
67108351 l) (w 38273023 (b (w 67108351 l) (w 67108351 l))))) (w 37067647 l))))))))) (w 4194271 (b (d (w 16121887 (b (w 16777183 (b (w 32243773 (b (w 33554167 (b (w 38273023 (b (d
l) (d l))) (w 38273023 (b (d l) (d l))))) (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))))) (w 32243773 (b (w 33554167 (b (w 38273023 (b (d l) (d l))) (w
38273023 l))) (w 33554167 (b (w 38273023 l) (w 38273023 l))))))) (w 16777183 (b (w 33554167 (b (w 37067647 (b (d l) (w 38273023 (b (w 46350427 l) (w 46350427 l))))) (w 37067647 (b
l (w 38273023 (b (w 46350427 l) (w 46350427 l))))))) (w 33554167 (b (w 37067647 l) (w 37067647 l)))))))) (d (w 12058531 (b (w 16121887 (b (w 16777183 (b (w 32243773 l) (w 32243773
l))) (w 16777183 (b (d l) (d l))))) (w 16121887 (b (w 16777183 (b (w 32243773 l) (w 32243773 l))) (w 16777183 (b (w 33292033 l) (w 33292033 l)))))))))))))))) (d (w 2031103 (b (w
2991103 (b (w 4194271 (b (d (w 16248823 l)) (d l))) (w 4194271 (b (d l) (d l))))) (w 2991103 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))))))))))) (w 235519 (b (w
262111 (b (d (b u (w 524287 (b u (d (w 2031103 (b (d (w 4194271 (b u (d (w 16248823 (b (d (w 33292033 (b (w 38273023 (b (d (d l)) (d (d l)))) (w 38273023 (b (w 67108351 (b (d l) (d
l))) (w 67108351 (b (d l) (d l)))))))) (d (w 33292033 (b (w 38273023 (b (d (d l)) (d l))) (w 38273023 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l)))))))))))))) (d (w
4194271 (b (d (w 16121887 (b (d (b (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 l))) (w 33554167 (b (w 38273023 l) (w 38273023 l))))) (d (w 33554167 l))))) (d (w
16121887 (b (d l) (d l)))))))))))))) (d (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2031103 (b (w 2096893 (b u (d (w 4194271 (b u (d (w 16248823 (b (d (w 33292033 (b (w 38273023 (b
(d (d l)) (d (d l)))) (w 38273023 (b (w 67108351 (b (d (d l)) (d l))) (w 67108351 (b (d l) (d l)))))))) (d (w 33292033 (b (w 38273023 (b (d (d l)) (d (d l)))) (w 38273023 (b (w
67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l)))))))))))))))) (w 2096893 (b (d (w 4194271 (b (d (w 16121887 (b u (d (w 33554167 (b u (w 37067647 (b u (w 38273023 (b u (w
73556113 (b u (d (d (w 303792127 (b u (w 519962623 (b u (w 532610821 (b u (w 612366631 (b (d (w 2147483647 (b u (w 4261412863 (b u (w 7717486591 (b (d (w 16636749061 (b (d (w
61739892727 (b (d (w 137437872127 (b (d (d (d (d (w 4225734261493 (b (d (d l)) (d (w 8518015519231 (b (d l) (d l)))))))))) (d (d (d (d l))))))) (d (w 137437872127 (b (d (d (d l)))
(d (d (d l))))))))) (d (w 61739892727 (b (d (w 137437872127 (b (w 266187984991 l) (w 266187984991 l)))) (d (w 137437872127 (b (w 266187984991 l) (w 266187984991 l)))))))))) (d (w
16636749061 (b (d (d (d l))) (d (d (d l))))))))))))) (d (w 2147477503 (b (w 2147483647 (b (w 4261412863 (b (w 4898342047 (b (w 7717486591 (b (d (d (d l))) (d (d (d l))))) (w
7717486591 (b (d (w 16636749061 (b (d (w 61739892727 l)) (d (w 61739892727 l))))) (d (w 16636749061 (b (d l) (d l)))))))) (w 4898342047 (b (w 7717486591 (b (d (d (d l))) (d (d
l)))) (w 7717486591 (b (d (w 16636749061 (b (d l) (d l)))) (d (w 16636749061 (b (d l) (d l)))))))))) (w 4261412863 (b (w 4898342047 (b (w 7717486591 (b (d (d l)) (d (d l)))) (w
7717486591 (b (d (w 16636749061 (b (d l) (d l)))) (d (w 16636749061 l)))))) (w 4898342047 (b (w 7717486591 (b (d l) (d l))) (w 7717486591 (b (d l) (d l))))))))) (w 2147483647 (b (w
4261412863 (b (w 4898342047 (b (w 7717486591 (b (d (d l)) (d (d l)))) (w 7717486591 (b (d (w 16636749061 (b (d l) (d l)))) (d (w 16636749061 (b l (d l)))))))) (w 4898342047 (b (w
7717486591 (b (d (d l)) (d l))) (w 7717486591 (b (d (w 16636749061 l)) (d l))))))) (w 4261412863 (b (w 4898342047 (b (w 7717486591 (b (d l) (d l))) (w 7717486591 (b (d l) (d l)))))
(w 4898342047 (b (w 7717486591 (b (d l) (d l))) (w 7717486591 (b (d l) (d l)))))))))))))))))))))))))))))))))) (d (w 16121887 (b (d (b (w 38273023 (b (w 67108351 (b (d (d l)) (d
l))) (w 67108351 (b (d l) (d l))))) (w 38273023 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))))) (d (w 33292033 (b (w 37067647 (b (d (b (d l) (d l))) (w 38273023 (b
(d (d l)) (d l))))) (w 37067647 (b (w 67108351 (b (w 74135293 (b (d l) (d l))) (w 74135293 (b (d l) (d l))))) (w 38273023 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (w 73556113
(b l (d l))) (w 73556113 (b l (d l)))))))))))))))))) (d (w 4194271 (b (d (w 16121887 (b (d (b (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 33554167
(b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))))) (d (w 33554167 (b (w 37067647 (b (d l) (w 38273023 (b (d l) (w 73556113 l))))) (w 37067647 (b l (w 38273023
l))))))))) (d (w 16121887 (b (d l) (d l))))))))))) (w 2031103 (b (w 2096893 (b (d (w 4194271 (b (d (w 16248823 (b (w 16777183 (b (w 33554167 (b (w 38273023 (b (d l) (d l))) (w
38273023 (b (d l) (d l))))) (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))))) (w 16777183 (b (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b
(d l) (d l))))) (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l)))))))))) (d (w 16248823 (b (w 16777183 (b (w 33292033 l) (w 33292033 l))) (w 16777183 (b (w
33292033 l) (w 33292033 l))))))))) (d (w 4194271 (b (d (w 16248823 (b (w 16777183 (b (w 33554167 l) (w 33554167 l))) (w 16777183 (b (w 33554167 l) (w 33554167 l)))))) (d (w
16248823 l))))))) (w 2096893 (b (d (w 4194271 (b (d (w 16121887 (b (w 16777183 (b (w 32243773 l) (w 32243773 l))) (w 16777183 (b (w 33554167 l) (w 33554167 l)))))) (d (w 16121887
l))))) (d (w 4194271 (b (d (w 16121887 l)) (d (w 16121887 l))))))))))) (w 1048573 (b (w 2031103 (b (d (w 4194271 (b (d (w 16248823 (b (d l) (d l)))) (d (w 16248823 l))))) (d (w
4194271 (b (d (w 16121887 l)) (d (w 16121887 l))))))) (w 2031103 (b (d (w 4194271 (b (d (w 16248823 l)) (d (w 16248823 l))))) (d (w 4194271 (b (d l) (d l)))))))))) (w 1048447 (b (w
2031103 (b (w 2096893 (b (d (w 4194271 (b (d l) (d l)))) (d (w 4194271 (b (d l) (d l)))))) (w 2096893 (b (d (w 4194271 (b (d l) (d l)))) (d (w 4194271 (b (d l) (d l)))))))) (w
2031103 (b (d l) (d l)))))))))) (w 262111 (b (w 429823 (b (w 524221 (b (w 524287 (b u (d (w 1310719 (b u (w 2031103 (b (w 3438583 (b u (w 4194271 (b u (d (w 8596459 (b (w 16248823
(b (d (w 33292033 (b (d (d (d (w 275086687 (b (d l) (d l)))))) (d (w 67108351 (b (d (d (w 275086687 (b (w 536866807 l) (w 536866807 l))))) (d (d l)))))))) (d (w 33292033 (b (d (d
(d l))) (d (w 67108351 (b (d l) (d l))))))))) (w 10403839 (b (w 16248823 (b (d (d (w 67108351 (b (w 83230711 (b (d (d l)) (d (d l)))) (w 83230711 (b (d (d l)) (d (d l)))))))) (d (d
(w 67108351 (b (w 83230711 (b (d l) (d l))) (w 83230711 (b (d l) (d l))))))))) (w 16248823 (b (d (w 33292033 (b (d (d l)) (d (w 67108351 (b (d l) (d l))))))) (d (w 33292033 (b (d
(d l)) (d (w 67108351 (b (d l) (d l)))))))))))))))))) (w 3438583 (b (w 4194271 (b (w 5077759 (b (d (b u (d (w 33554167 (b u (d (d (d (d (d (w 2130434143 (b (w 2147483647 (b (d (d
(d l))) (d (d l)))) (w 2147483647 (b (w 4261412863 (b (d (d l)) (d l))) (w 4261412863 (b (d l) (d l))))))))))))))))) (w 10076179 (b (d (w 33554167 (b (d (d (d l))) (d (d l))))) (w
10403839 (b (d (w 33554167 (b (d (w 83230711 (b (d (d l)) (d (d l))))) (d (w 83230711 (b (d l) (d l))))))) (w 16121887 (b (d (b (w 33554167 (b (d (d (d l))) (d (d l)))) (w 33554167
(b (d (d l)) (d (d l)))))) (d (w 33554167 (b (d (d l)) (d (d l))))))))))))) (w 5077759 (b (d (b (d (w 33292033 (b (d (d l)) (d (w 67108351 (b (d l) (d l))))))) (d (w 33292033 (b (d
l) (d l)))))) (w 10076179 (b (d (d l)) (w 10403839 (b (d (d l)) (w 16121887 (b (d (b (d l) (d l))) (d (w 33292033 (b (d l) (d l)))))))))))))) (w 4194271 (b (w 5077759 (b (d (b (d
(w 33554167 (b (d (d l)) (d (d l))))) (d (w 33554167 (b (d l) (d l)))))) (w 8596459 (b (w 16121887 (b (d (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))) (d (w
33554167 (b (d l) (d l)))))) (w 10076179 (b (d (w 33554167 l)) (w 10403839 (b (d (w 33554167 (b (d l) (d l)))) (w 16121887 (b (d (b (w 33554167 (b (d l) (d l))) (w 33554167 l))) (d
(w 33554167 l)))))))))))) (w 5077759 (b (d (b (d (w 33292033 l)) (d (w 33292033 l)))) (w 8596459 (b (w 16121887 (b (d l) (d l))) (w 10076179 (b (d l) (w 10403839 (b (d (d l)) (w
16121887 (b (d l) (d l)))))))))))))))))))))) (w 524287 (b (d (b u (w 1310719 (b u (w 2031103 (b (w 3438583 (b u (w 4194271 (b u (d (w 8596459 (b (w 16248823 (b (w 16777183 (b u (w
33292033 (b (d (d (d (w 275086687 (b (d (d l)) (d l)))))) (d (w 67108351 (b (d (d (w 275086687 (b (w 536866807 l) (w 536866807 l))))) (d (d (w 275086687 l)))))))))) (w 16777183 (b
(w 33292033 (b (d (d (d (w 275086687 (b (d l) (d l)))))) (d (w 67108351 (b (d (d (w 275086687 (b (w 536866807 l) (w 536866807 l))))) (d (d l))))))) (w 33292033 (b (d (d (d l))) (d
(w 67108351 (b (d (d l)) (d l)))))))))) (w 10403839 (b (w 16248823 (b (w 16777183 (b (d (w 67108351 (b (w 83230711 (b u (d (d (w 536866807 (b (d (d (w 2147483647 (b (d (d (d l)))
(d (d l)))))) (d (d (w 2147483647 (b (d (d l)) (d l))))))))))) (w 83230711 (b (d (d (d (d (w 2147483647 (b (w 2663382751 l) (w 2663382751 l))))))) (d (d (d (d l))))))))) (d (w
67108351 (b (w 83230711 (b (d (d l)) (d (d l)))) (w 83230711 (b (d (d l)) (d (d l))))))))) (w 16777183 (b (d (w 67108351 (b (w 83230711 (b (d (d l)) (d (d l)))) (w 83230711 (b (d
(d l)) (d (d l))))))) (d (w 67108351 (b (w 83230711 (b (d l) (d l))) (w 83230711 (b (d l) (d l)))))))))) (w 16248823 (b (w 16777183 (b (w 20968879 (b (w 33292033 (b (d (d (d (d
l)))) (d (w 67108351 (b (d (d (d l))) (d (d l))))))) (w 33292033 (b (d (d (d l))) (d (w 67108351 (b (d (d l)) (d (d l))))))))) (w 20968879 (b (w 33292033 (b (d (d (d l))) (d (w
67108351 (b (d (d l)) (d l)))))) (w 33292033 (b (d (d l)) (d (w 67108351 (b (d l) (d l)))))))))) (w 16777183 (b (w 20968879 (b (w 33292033 (b (d (d (d l))) (d (w 67108351 (b (d (d
l)) (d l)))))) (w 33292033 (b (d (d l)) (d (w 67108351 (b (d l) (d l)))))))) (w 20968879 (b (w 33292033 (b (d (d l)) (d (w 67108351 (b (d l) (d l)))))) (w 33292033 (b (d (d l)) (d
(w 67108351 (b (d l) (d l))))))))))))))))))))) (w 3438583 (b (w 4194271 (b (w 5077759 (b (d (b u (w 16777183 (b u (w 33554167 (b u (d (d (d (d (d (d (w 2147483647 (b (w 4261412863
(b (d (d l)) (d l))) (w 4261412863 (b (d l) (d l))))))))))))))))) (w 10076179 (b (w 16777183 (b (w 33554167 (b (d (d (d (d (d (w 1073733343 (b (d l) (d l)))))))) (d (d (d (d
l)))))) (w 33554167 (b (d (d (d l))) (d (d (d l))))))) (w 10403839 (b (w 16777183 (b (w 33554167 (b (d (w 83230711 (b (d (d (w 519962623 (b (d (w 1073733343 (b u (d (w 2147483647
(b u (w 2663382751 (b u (w 4159700983 (b u (d (d (d (d (d l))))))))))))))) (d (w 1073733343 (b (d (w 2147483647 (b (w 2663382751 (b (d (d (d (d (d l))))) (d (d (d (d l)))))) (w
2663382751 (b (d (d (d l))) (d (d (d l)))))))) (d (w 2147483647 (b (w 2663382751 (b (d (d (d l))) (d (d (d l))))) (w 2663382751 (b (d (d l)) (d (d l)))))))))))))) (d (d (w
519962623 (b (d (w 1073733343 (b (d l) (d l)))) (d (w 1073733343 (b (d l) (d l))))))))))) (d (w 83230711 (b (d (d (w 519962623 l))) (d (d (w 519962623 l)))))))) (w 33554167 (b (d
(w 83230711 (b (d (d l)) (d (d l))))) (d (w 83230711 (b (d (d l)) (d l)))))))) (w 16121887 (b (w 16777183 (b (w 20968879 (b (w 32243773 (b u (w 33554167 (b (d (d (d (d (d (w
1073733343 (b u (d (w 2147483647 (b (d (w 8254406143 (b u (d (d (d (d (w 132070498303 (b (d (d (d l))) (d (d (d l)))))))))))) (d (w 8254406143 (b (d (d (d l))) (d (d
l))))))))))))))) (d (d (d (d l)))))))) (w 32243773 (b (w 33554167 (b (d (d (d (d (w 671083339 (b (d l) (w 1073733343 l))))))) (d (d (d (d l)))))) (w 33554167 (b (d (d (d (d l))))
(d (d (d l))))))))) (w 20968879 (b (w 32243773 (b (w 33554167 (b (d (d (d (d l)))) (d (d (d l))))) (w 33554167 (b (d (d (d l))) (d (d (d l))))))) (w 32243773 (b (w 33554167 (b (d
(d (w 167771839 (b (d l) (d l))))) (d (d (w 167771839 l))))) (w 33554167 (b (d (d (w 167771839 l))) (d (d l)))))))))) (w 16777183 (b (w 20968879 (b (w 33554167 (b (d (d (d l))) (d
(d (d l))))) (w 33554167 (b (d (d (d l))) (d (d l)))))) (w 20968879 (b (w 33554167 (b (d (d l)) (d (d l)))) (w 33554167 (b (d (d l)) (d (d l)))))))))))))))) (w 5077759 (b (d (b (w
16777183 (b (w 33292033 (b (d (d (d l))) (d (w 67108351 (b (d (d l)) (d (d l))))))) (w 33292033 (b (d (d l)) (d (w 67108351 (b (d l) (d l)))))))) (w 16777183 (b (w 33292033 (b (d
(d l)) (d (w 67108351 (b (d l) (d l)))))) (w 33292033 (b (d l) (d l))))))) (w 10076179 (b (w 16777183 (b (d (w 67108351 l)) (d (w 67108351 l)))) (w 10403839 (b (w 16777183 (b (d (w
67108351 l)) (d (w 67108351 l)))) (w 16121887 (b (w 16777183 (b (w 20968879 (b (w 32243773 (b (d l) (d l))) (w 32243773 (b (d l) (d l))))) (w 20968879 (b (w 32243773 (b (d l) (d
l))) (w 32243773 (b (d l) (d l))))))) (w 16777183 (b (w 20968879 (b (w 33292033 (b (d l) (d l))) (w 33292033 (b (d l) (d l))))) (w 20968879 (b (w 33292033 (b (d l) (d l))) (w
33292033 (b (d l) (d l))))))))))))))))) (w 4194271 (b (w 5077759 (b (d (b (w 16777183 (b (w 33554167 (b (d (d (d l))) (d (d l)))) (w 33554167 (b (d (d l)) (d (d l)))))) (w 16777183
(b (w 33554167 (b (d (d l)) (d (d l)))) (w 33554167 (b (d l) (d l))))))) (w 8596459 (b (w 16121887 (b (w 16777183 (b (w 32243773 (b (w 33554167 (b (d (d l)) (d l))) (w 33554167 (b
(d l) (d l))))) (w 32243773 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))))) (w 16777183 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))))) (w
10076179 (b (w 16777183 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))) (w 10403839 (b (w 16777183 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))) (w
16121887 (b (w 16777183 (b (w 20968879 (b (w 32243773 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))) (w 32243773 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d
l) (d l))))))) (w 20968879 (b (w 32243773 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))) (w 32243773 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d
l))))))))) (w 16777183 (b (w 20968879 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))) (w 20968879 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d
l))))))))))))))))) (w 5077759 (b (d (b (w 16777183 (b (w 33292033 (b (d l) (d l))) (w 33292033 (b (d l) (d l))))) (w 16777183 (b (w 33292033 (b l (d l))) (w 33292033 l))))) (w
8596459 (b (w 16121887 (b (w 16777183 (b (w 32243773 l) (w 32243773 l))) (w 16777183 (b (w 33292033 l) (w 33292033 l))))) (w 10076179 (b (w 16777183 (b (d l) (d l))) (w 10403839 (b
(w 16777183 (b (d l) (d l))) (w 16121887 (b (w 16777183 (b (w 20968879 (b (w 32243773 l) (w 32243773 l))) (w 20968879 (b (w 32243773 l) (w 32243773 l))))) (w 16777183 (b (w
20968879 (b (w 33292033 l) (w 33292033 l))) (w 20968879 (b (w 33292033 l) (w 33292033 l))))))))))))))))))))))))) (d (w 1310719 (b (w 2031103 (b (w 3438583 (b (w 4194271 (b (d (w
10485751 (b (w 16248823 (b (d l) (d l))) (w 16248823 (b (d l) (d l)))))) (d (w 10485751 (b (w 16248823 l) (w 16248823 l)))))) (w 4194271 (b (d (w 10485751 (b (w 16248823 l) (w
16248823 l)))) (d (w 10485751 (b (w 16248823 l) (w 16248823 l)))))))) (w 3438583 (b (w 4194271 (b (d (w 10485751 (b (w 16121887 l) (w 16121887 l)))) (d (w 10485751 l)))) (w 4194271
(b (d (w 10485751 l)) (d (w 10485751 l)))))))) (w 2031103 (b (w 3438583 (b (w 4194271 (b (d (w 10403839 l)) (d (w 10403839 l)))) (w 4194271 (b (d (w 8596459 l)) (d l))))) (w
3438583 (b (w 4194271 (b (w 5077759 (b (d l) (w 10076179 l))) (w 5077759 (b (d l) (w 10076179 l))))) (w 4194271 (b (w 5077759 (b (d l) (w 8596459 l))) (w 5077759 (b (d l) (w
8596459 l)))))))))))))))) (w 524221 (b (w 524287 (b (w 741679 (b u (w 912409 (b (w 1048573 (b u (d (w 4194271 (b u (d (d (w 16777183 (b u (w 29197087 (b (w 33292033 (b u (w
38273023 (b u (w 67108351 (b (d (d (w 303792127 (b u (w 536866807 (b (w 934306783 (b u (w 1224734431 (b u (w 2130434143 (b (w 2147483647 (b u (d (w 4898937727 (b (d (d (d (d (d
l))))) (d (d (d (d l))))))))) (w 2147483647 (b (w 4261412863 (b (w 4898937727 (b u (d (d (d (d (d (w 274842779647 l)))))))) (w 4898937727 (b (d (d (w 29664240391 (b (d (d (d l)))
(d (d (d l))))))) (d (d (w 29664240391 (b (d l) (d l))))))))) (w 4261412863 (b (w 4898937727 (b (d (d (d (d l)))) (d (d (d l))))) (w 4898937727 (b (d (d (w 29664240391 l))) (d (d
(w 29664240391 l))))))))))))))) (w 934306783 (b (w 1224734431 (b (w 2130434143 (b (w 2147483647 (b u (d (d (d (d (d l))))))) (w 2147483647 (b (w 4261412863 (b (d (d (d (d (d (d
l)))))) (d (d (d (d l)))))) (w 4261412863 (b (d (d (d l))) (d (d (d l))))))))) (w 2130434143 (b (w 2147483647 (b (d (w 4898937727 (b (d (d (d l))) (d (d (d l)))))) (d (w 4898937727
(b (d (d l)) (d (d l))))))) (w 2147483647 (b (w 4261412863 (b (w 4898937727 (b (d (d (d l))) (d (d (d l))))) (w 4898937727 (b (d (d l)) (d (d l)))))) (w 4261412863 (b (w 4898937727
(b (d (d l)) (d (d l)))) (w 4898937727 (b (d (d l)) (d (d l)))))))))))) (w 1224734431 (b (w 2130434143 (b (w 2147483647 (b (d (d (d l))) (d (d (d l))))) (w 2147483647 (b (w
4261412863 (b (d (d l)) (d (d l)))) (w 4261412863 (b (d (d l)) (d l))))))) (w 2130434143 (b (w 2147483647 (b (d (w 4898937727 (b (d l) (d l)))) (d (w 4898937727 (b (d l) (d l))))))
(w 2147483647 (b (w 4261412863 (b (w 4898937727 (b (d l) (d l))) (w 4898937727 (b (d l) (d l))))) (w 4261412863 (b (w 4898937727 (b (d l) (d l))) (w 4898937727 (b (d l) (d
l))))))))))))))))))) (d (d (w 303792127 (b (d (w 934306783 (b (d l) (d l)))) (d (w 934306783 l)))))))))))) (w 33292033 (b (w 38273023 (b u (d (w 133211713 (b (d (d (d l))) (d (d (d
l)))))))) (w 38273023 (b (w 67108351 (b (d (d (d (w 536866807 (b (d (w 2130434143 l)) (d (w 2130434143 l))))))) (d (d (d (d l)))))) (w 67108351 (b (w 133211713 (b (d (d l)) (d (w
303792127 (b (w 536866807 l) (w 536866807 l)))))) (w 133211713 (b (d (d l)) (d (w 303792127 (b l (d l))))))))))))))))))))))) (w 942079 (b (w 1048573 (b u (w 2031103 (b u (d (w
4194271 (b u (d (w 16121887 (b (w 16777183 (b u (w 32243773 (b u (w 38273023 (b u (w 67108351 (b (d (d (d (w 536866807 (b (d (w 1224734431 (b (w 2147483647 l) (w 2147483647 l))))
(d (w 1224734431 (b (w 2147483647 l) (w 2147483647 l))))))))) (d (d (d (d l)))))))))))) (w 16777183 (b (w 33292033 (b u (w 37067647 (b u (w 38273023 (b (w 67108351 (b u (d (d (w
519962623 (b u (w 1039917313 (b u (d (w 2130434143 (b (w 2147483647 (b u (d (d (d (d (w 68718952447 (b (d (d l)) (d l))))))))) (w 2147483647 (b (w 4261412863 (b u (w 8522760703 (b
(d (d (d (d (d (w 274842779647 (b (d (d (w 2129762718751 (b (d (w 7902731436031 l)) (d (w 7902731436031 l)))))) (d (d (w 2129762718751 (b (d l) (d l)))))))))))) (d (d (d (w
68718952447 (b (d (w 274842779647 l)) (d (w 274842779647 l))))))))))) (w 4261412863 (b (d (d (d (d l)))) (w 8522760703 (b (d (d l)) (d (d l))))))))))))))))))) (w 67108351 (b (w
73556113 (b u (d (d (w 303792127 (b (w 519962623 (b (w 536866807 (b (d (d (w 2147483647 (b (w 4159700983 (b (d l) (d l))) (w 4159700983 l))))) (d (d (w 2147483647 (b (w 4159700983
l) (w 4159700983 l))))))) (w 536866807 (b (d (d (w 2147483647 (b (d l) (d l))))) (d (d l)))))) (w 519962623 (b (w 536866807 (b (d (w 2130434143 (b l (w 2147483647 (b (w 2200696543
(b (w 4159700983 l) (w 4159700983 l))) (w 2200696543 (b l (w 4159700983 l)))))))) (d (w 2130434143 l)))) (w 536866807 (b (d (w 2130434143 l)) (d (w 2130434143 l)))))))))))) (w
73556113 (b (d (d (d (d l)))) (d (d (w 303792127 (b (w 519962623 (b (d l) (w 1039917313 l))) (w 519962623 (b (d l) (w 1039917313 l))))))))))))))))) (w 33292033 (b (w 37067647 (b (d
(b (d (d (d (d l)))) (d (d (d l))))) (w 38273023 (b (d (d (d (w 519962623 (b (d l) (d l)))))) (d (d (d l))))))) (w 37067647 (b (w 67108351 (b (w 74135293 (b (d (d (w 536866807 l)))
(d (d (w 536866807 l))))) (w 74135293 (b (d (d (d l))) (d (d l)))))) (w 38273023 (b (w 67108351 (b (d (d (w 519962623 l))) (d (d (w 519962623 l))))) (w 67108351 (b (w 73556113 (b
(d (d l)) (d (d l)))) (w 73556113 (b (d (d l)) (d (d l)))))))))))))))))))))))) (w 1048573 (b (w 1074559 (b u (w 1310719 (b u (w 2031103 (b u (w 2991103 (b u (w 4194271 (b u (w
5077759 (b u (w 10076179 (b (w 12058531 (b (d (w 38273023 (b u (d (d (d (w 612366631 (b (d l) (d l))))))))) (d (w 38273023 (b (w 48228331 (b (w 67108351 (b (d (d (d l))) (d (d (d
l))))) (w 67108351 (b (d (d (d l))) (d (d l)))))) (w 48228331 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (d (d l)) (d (d l))))))))))) (w 10403839 (b (w 12058531 (b (d
(w 37067647 (b u (w 38273023 (b u (d (w 83230711 (b (d (d (w 519962623 (b (w 612366631 (b u (d (w 2147477503 (b (w 2147483647 (b (w 2663382751 (b u (w 4159700983 (b u (d (d (d (d
(d l))))))))) (w 2663382751 (b (w 4159700983 (b (d (d (d (d (d (d l)))))) (d (d (d (d l)))))) (w 4159700983 (b (d (d (d (d l)))) (d (d (d l))))))))) (w 2147483647 (b (w 2663382751
(b (w 4159700983 (b (d (d (d (d (d (d (w 274842779647 (b (w 313532612461 (b l (w 395133943807 l))) (w 313532612461 l))))))))) (d (d (d (d l)))))) (w 4159700983 (b (d (d (d (d l))))
(d (d (d l))))))) (w 2663382751 (b (w 4159700983 (b (d (d (d l))) (d (d (d l))))) (w 4159700983 (b (d (d (d l))) (d (d l))))))))))))) (w 612366631 (b (d (w 2147483647 (b (w
2663382751 (b (d (d (d (d l)))) (d (d (d l))))) (w 2663382751 (b (d (d (d l))) (d (d l))))))) (d (w 2147477503 (b (w 2147483647 (b (w 2663382751 (b (d (d l)) (d (d l)))) (w
2663382751 (b (d (d l)) (d (d l)))))) (w 2147483647 (b (w 2663382751 (b (d (d l)) (d (d l)))) (w 2663382751 (b (d (d l)) (d l)))))))))))))) (d (d (w 519962623 (b (w 612366631 (b (d
l) (d l))) (w 612366631 (b (d l) (d l))))))))))))))) (d (w 37067647 (b (w 48228331 (b (w 67108351 (b (w 74135293 (b (w 83230711 (b (d (d (w 536866807 (b (d (d l)) (d (d l)))))) (d
(d (w 536866807 (b (d l) (d l))))))) (w 83230711 (b (d (d (w 536866807 (b (d l) (d l))))) (d (d (w 536866807 l))))))) (w 74135293 (b (w 83230711 (b (d (d (d l))) (d (d (d l))))) (w
83230711 (b (d (d (d l))) (d (d l)))))))) (w 67108351 (b (w 74135293 (b (w 83230711 (b (d (d (w 536866807 l))) (d (d (w 536866807 l))))) (w 83230711 (b (d (d (w 536866807 l))) (d
(d l)))))) (w 74135293 (b (w 83230711 (b (d (d (d l))) (d (d l)))) (w 83230711 (b (d (d l)) (d (d l)))))))))) (w 38273023 (b (w 48228331 (b (w 67108351 (b (w 83230711 (b (d (d (w
519962623 (b (w 536866807 (b (d l) (d l))) (w 536866807 (b (d l) (d l))))))) (d (d (w 519962623 l))))) (w 83230711 (b (d (d (w 519962623 l))) (d (d l)))))) (w 67108351 (b (w
83230711 (b (d (d (w 519962623 l))) (d (d l)))) (w 83230711 (b (d (d l)) (d (d l)))))))) (w 48228331 (b (w 67108351 (b (w 83230711 (b (d (d l)) (d (d l)))) (w 83230711 (b (d (d l))
(d (d l)))))) (w 67108351 (b (w 83230711 (b (w 106569487 (b (d (d l)) (d (d l)))) (w 106569487 (b (d l) (d (d l)))))) (w 83230711 (b (w 106569487 (b (d l) (d l))) (w 106569487 (b
(d l) (d l)))))))))))))))) (w 12058531 (b (w 16121887 (b (d (b (w 38273023 (b u (d (w 83885839 (b (d (b (d (d (d (w 2147483647 (b u (w 4127202943 (b (d (d (w 24494664841 (b u (d (d
(d (w 274842779647 (b (w 395133943807 (b (d l) (d l))) (w 395133943807 (b (d l) (d l)))))))))))) (d (d (w 24494664841 (b (d (b (d l) (d l))) (d (d l))))))))))))) (d (d (d (w
2147483647 (b (w 4127202943 l) (w 4127202943 l)))))))) (d (d (w 382730239 (b (d (d l)) (w 612366631 (b (d l) (d l)))))))))))) (w 38273023 (b (d (w 83885839 (b (d (b (d (d (d (w
2147483647 (b (d l) (d l)))))) (d (d (d l))))) (d (d (d (w 765460459 l))))))) (d (w 83885839 (b (d (b (d (d l)) (d (d l)))) (d (d l))))))))) (d (w 37067647 (b (d (b (w 83885839 (b
(d (b (d l) (d l))) (d (d l)))) (w 83885839 (b (d (b (d l) (d l))) (d (d l)))))) (w 38273023 (b (d (w 83885839 (b (d (b (d l) (d l))) (d (d l))))) (w 73556113 (b (w 83885839 (b (d
l) (d l))) (w 83885839 (b (d l) (d l)))))))))))) (w 14598559 (b (d (w 33292033 (b (w 38273023 (b (d (d (d l))) (d (d l)))) (w 38273023 (b (w 67108351 (b (d (d l)) (d (d l)))) (w
67108351 (b (d (d l)) (d l)))))))) (w 16121887 (b (w 30146329 (b (w 32243773 (b (w 38273023 (b (d (d (d (d l)))) (d (d (d l))))) (w 38273023 (b (d (d (d l))) (d (d l)))))) (w
32243773 (b (w 38273023 (b (w 48228331 (b (w 67108351 (b (w 83885839 (b (d (b (d (w 536866807 (b (d l) (d l)))) (d (w 536866807 l)))) (d (d (w 536866807 l))))) (w 83885839 (b (d (b
(d (d l)) (d l))) (d (d l)))))) (w 60293119 (b (w 67108351 (b (d (d (d l))) (d (d (d l))))) (w 67108351 (b (w 83885839 (b (d (b (d (w 536866807 l)) (d l))) (d (w 241172479 (b (d l)
(d l)))))) (w 83885839 (b (d (b (d l) (d l))) (d (w 241172479 l)))))))))) (w 48228331 (b (w 67108351 (b (w 83885839 (b (d (b (d l) (d l))) (d (d l)))) (w 83885839 (b (d (b (d l) (d
l))) (d (d l)))))) (w 60293119 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (w 83885839 (b (d (b (d l) (d l))) (d (w 241172479 l)))) (w 83885839 (b (d (b (d l) (d l))) (d
(w 241172479 l)))))))))))) (w 38273023 (b (w 48228331 (b (w 67108351 (b (w 83885839 (b (d (b (d l) (d l))) (d (d l)))) (w 83885839 (b (d (b (d l) (d l))) (d (d l)))))) (w 60293119
(b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (w 83885839 (b (d (b (d l) (d l))) (d (w 241172479 l)))) (w 83885839 (b (d (b (d l) (d l))) (d (w 241172479 l)))))))))) (w
48228331 (b (w 67108351 (b (w 83885839 (b (d l) (d l))) (w 83885839 (b (d l) (d l))))) (w 60293119 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (w 83885839 (b (d l) (d
l))) (w 83885839 (b (d l) (d l))))))))))))))) (w 29911039 (b (w 37067647 (b (w 67108351 (b (w 74135293 (b (d l) (d l))) (w 74135293 (b (d l) (d l))))) (w 38273023 (b (w 67108351 (b
(d l) (d l))) (w 67108351 (b (d l) (d l))))))) (w 30146329 (b (w 37067647 (b (d (b (d l) (d l))) (w 38273023 (b (d (d l)) (w 73556113 (b (d l) (d l))))))) (w 33292033 (b (w
37067647 (b (w 48228331 (b (w 74135293 (b (w 83885839 (b (d l) (d l))) (w 83885839 (b (d l) (d l))))) (w 60293119 (b (w 74135293 (b (d l) (d l))) (w 74135293 (b (w 83885839 (b (d
l) (d l))) (w 83885839 (b (d l) (d l))))))))) (w 38273023 (b (w 48228331 (b (w 83885839 (b (d l) (d l))) (w 60293119 (b (d (d l)) (w 83885839 (b (d l) (d l))))))) (w 48228331 (b (w
83885839 (b (d l) (d l))) (w 60293119 (b (d l) (w 83885839 (b (w 106569487 l) (w 106569487 (b l (d l))))))))))))) (w 37067647 (b (w 48228331 (b (w 67108351 (b (w 74135293 (b (w
83885839 (b (d l) (d l))) (w 83885839 (b (d l) (d l))))) (w 74135293 (b (w 83885839 (b (d l) (d l))) (w 83885839 (b (d l) (d l))))))) (w 60293119 (b (w 67108351 (b (w 74135293 (b
(d l) (d l))) (w 74135293 (b (d l) (d l))))) (w 67108351 (b (w 74135293 (b (w 83885839 (b (d l) (d l))) (w 83885839 (b (d l) (d l))))) (w 74135293 (b (w 83885839 (b (d l) (d l)))
(w 83885839 (b (d l) (d l))))))))))) (w 38273023 (b (w 46350427 (b (w 67108351 (b (w 83885839 (b (d l) (d l))) (w 83885839 (b (d l) (d l))))) (w 48228331 (b (w 67108351 (b (w
83885839 (b (d l) (d l))) (w 83885839 (b (d l) (d l))))) (w 60293119 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (w 83885839 (b (d l) (d l))) (w 83885839 (b (d l) (d
l))))))))))) (w 46350427 (b (w 67108351 (b (w 83885839 (b (d l) (d l))) (w 83885839 (b (d l) (d l))))) (w 48228331 (b (w 67108351 (b (w 73556113 (b (w 83885839 (b (d l) (d l))) (w
83885839 (b (d l) (d l))))) (w 73556113 (b (w 83885839 (b l (d l))) (w 83885839 (b (d l) (d l))))))) (w 60293119 (b (w 67108351 (b (w 73556113 (b (d l) (d l))) (w 73556113 (b (d l)
(d l))))) (w 67108351 (b (w 73556113 (b (w 83885839 (b (d l) (d l))) (w 83885839 (b (w 106569487 (b l (w 167771677 l))) (w 106569487 (b l (d l))))))) (w 73556113 (b (w 83885839 (b
l (d l))) (w 83885839 (b (w 106569487 l) (w 106569487 l))))))))))))))))))))))))))))))))))))))))))))) (w 1074559 (b (w 2031103 (b u (w 2149117 (b u (w 4194271 (b u (d (w 16121887 (b
(w 16777183 (b (w 32243773 (b (w 34385887 (b (w 67108351 (b (d (d (d (w 536866807 (b (d l) (d l)))))) (d (d (d l))))) (w 67108351 (b (d (w 137543551 (b (d (w 536866807 l)) (d (w
536866807 l))))) (d (w 137543551 (b (d l) (d l)))))))) (w 34385887 (b (w 67108351 (b (d (d (d l))) (d (d l)))) (w 67108351 (b (d (w 137543551 (b (d l) (d l)))) (d (w 137543551 (b
(d l) (d l)))))))))) (w 32243773 (b (w 34385887 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (d l) (d l))))) (w 34385887 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d
l) (d l))))))))) (w 16777183 (b (w 33292033 (b (w 34385887 (b (d (d (d l))) (d (d l)))) (w 34385887 (b (w 67108351 (b (d (d l)) (d l))) (w 67108351 (b (d l) (d l))))))) (w 33292033
(b (w 34385887 (b (d (d l)) (d (d l)))) (w 34385887 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l)))))))))))))))))) (w 1310719 (b (w 2031103 (b u (w 2991103 (b (w
4194271 (b u (d (w 10485751 (b u (w 16777183 (b u (w 23928823 (b (w 37067647 (b u (w 38273023 (b u (w 67108351 (b u (d (d (w 519962623 (b (d (w 1224734431 (b (w 2147483647 (b (w
2684352511 (b (w 4159700983 l) (w 4159700983 l))) (w 2684352511 l))) (w 2147483647 (b (w 2684352511 (b (w 4159700983 l) (w 4159700983 l))) (w 2684352511 l)))))) (w 1039917313 (b (w
1224734431 (b (w 2147483647 l) (w 2147483647 l))) (w 1224734431 (b (w 2147483647 l) (w 2147483647 l))))))))))))))) (w 37067647 (b (w 67108351 (b (w 74135293 (b u (d (d (w 536866807
(b (d (d (w 2147483647 (b (w 2684352511 (b (d l) (d l))) (w 2684352511 l))))) (d (d l)))))))) (w 74135293 (b (d (d (d (d (w 2147483647 l))))) (d (d (d (d l)))))))) (w 38273023 (b
(w 67108351 (b (d (d (w 519962623 (b (w 536866807 (b (d (d (w 2147483647 (b (w 2684352511 (b (w 4159700983 l) (w 4159700983 l))) (w 2684352511 (b (w 4159700983 l) (w 4159700983
l))))))) (d (d (w 2147483647 (b (w 2684352511 (b (w 4159700983 l) (w 4159700983 l))) (w 2684352511 l))))))) (w 536866807 (b (d (d (w 2147483647 (b (w 2684352511 (b (d l) (d l))) (w
2684352511 l))))) (d (d l)))))))) (d (d (w 519962623 (b (d l) (w 1039917313 l))))))) (w 67108351 (b (d (d (w 436701037 (b (w 519962623 l) (w 519962623 l))))) (d (d (w 436701037
l)))))))))))))))))) (w 4194271 (b (d (w 10485751 (b (w 16121887 (b u (w 16777183 (b u (w 33554167 (b (w 37067647 (b u (w 38273023 (b u (w 46350427 (b u (w 48228331 (b (w 73556113
(b u (d (d (w 303792127 (b u (w 519962623 (b u (d (w 1073733343 (b u (w 1224734431 (b u (w 2147483647 (b (w 4261412863 (b u (w 4898908381 (b u (w 4898937727 (b u (w 8522758417 (b u
(d (d (d (w 85899272191 (b (w 98771621887 (b (d (w 313532612461 (b (d l) (d l)))) (d (w 313532612461 (b l (d l)))))) (w 97978857343 (b (w 98771621887 (b (d (d l)) (d (d l)))) (w
98771621887 (b (d (w 313532612461 (b l (d l)))) (d (w 313532612461 l))))))))))))))))))) (w 4261412863 (b (w 4898908381 (b (d (d (d (d (w 85899272191 (b (w 98771621887 (b (w
156765068191 (b (d l) (d l))) (w 156765068191 (b (d l) (d l))))) (w 98771621887 (b (w 156765068191 (b (d l) (d l))) (w 156765068191 (b (d l) (d l))))))))))) (w 4898937727 (b (d (d
(d (d (w 85899272191 (b (w 98771621887 (b (d (d l)) (d l))) (w 98771621887 (b (d l) (d l))))))))) (d (d (d (d l)))))))) (w 4898908381 (b (d (d (d (d l)))) (w 4898937727 (b (w
8522758417 (b (d (d (d l))) (d (d (d l))))) (w 8522758417 (b (d (d (d l))) (d (d l))))))))))))))))))))))))) (w 73556113 (b (d (d (d (w 1073733343 (b (d (w 2147483647 (b (d l) (d
l)))) (d l)))))) (w 106569487 (b (d (d (d (w 1073733343 (b (w 2130434143 l) (w 2130434143 l)))))) (d (w 303792127 (b (w 519962623 (b (d (w 1073733343 (b (d l) (d l)))) (d l))) (w
519962623 (b (d l) (w 741606847 (b (w 1073733343 l) (w 1073733343 l)))))))))))))))))))) (w 37067647 (b (w 48228331 (b (w 74135293 (b u (d (d (d (d (w 2147483647 (b (w 4261412863 (b
(d l) (d l))) (w 4261412863 (b (d l) (d l))))))))))) (w 74135293 (b (d (d (d (d (w 2130434143 l))))) (d (d (d (d l)))))))) (w 38273023 (b (w 46350427 (b (d (d (d (d (d (w
2147483647 (b (d (d l)) (d (d l))))))))) (w 48228331 (b (d (d (d (w 519962623 (b (d (d (w 2147483647 (b (w 4159700983 (b (w 4261412863 (b (d (d l)) (d (d l)))) (w 4261412863 (b (d
(d l)) (d (d l)))))) (w 4159700983 (b (w 4261412863 (b (d (d l)) (d (d l)))) (w 4261412863 (b (d (d l)) (d l))))))))) (d (d (w 2147483647 (b (w 4261412863 (b (d l) (d l))) (w
4261412863 (b (d l) (d l)))))))))))) (d (d (d (w 519962623 (b (d l) (w 741606847 (b l (d l)))))))))))) (w 46350427 (b (d (d (d (d l)))) (w 48228331 (b (w 73556113 (b (d (d (d (d
l)))) (d (d (w 303792127 (b (w 519962623 (b (d l) (d l))) (w 519962623 (b (d l) (d l))))))))) (w 73556113 (b (d (d (d l))) (w 106569487 (b (d (d l)) (d (w 303792127 (b (w 519962623
l) (w 519962623 l)))))))))))))))))))))) (w 16121887 (b (w 16777183 (b (w 32243773 (b u (w 33554167 (b u (w 38273023 (b u (w 48228331 (b (d (d (d (d (d (w 2147483647 (b (w
2684352511 (b (d (w 8254406143 l)) (d l))) (w 2684352511 (b (d l) (d l)))))))))) (d (d (d (d l)))))))))))) (w 32243773 (b (w 33554167 (b (w 38273023 (b u (w 48228331 (b (d (d (d (d
(w 1073733343 (b (w 1224734431 (b (w 2147483647 (b (w 2684352511 (b (w 4127202943 (b (d (d (d (d (w 85899280351 (b (w 98771621887 (b (w 171798560701 (b (d (d (d (d l)))) (d (d (d
l))))) (w 171798560701 (b (d (d (d l))) (d (d l)))))) (w 98771621887 (b (d (d (d l))) (d (d (d l))))))))))) (d (d (d (d l)))))) (w 4127202943 (b (d (d (d (d l)))) (d (d (d l)))))))
(w 2684352511 (b (w 4127202943 (b (d (d (d l))) (d (d (d l))))) (w 4127202943 (b (d (d l)) (d (d l)))))))) (w 2147483647 (b (w 2684352511 (b (w 4127202943 (b (w 4898937727 (b (d (d
(d l))) (d (d (d l))))) (w 4898937727 (b (d (d l)) (d (d l)))))) (w 4127202943 (b (w 4898937727 (b (d (d l)) (d (d l)))) (w 4898937727 (b (d (d l)) (d (d l)))))))) (w 2684352511 (b
(w 4127202943 (b (w 4898937727 (b (d (d l)) (d (d l)))) (w 4898937727 (b (d (d l)) (d (d l)))))) (w 4127202943 (b (w 4898937727 (b (d l) (d l))) (w 4898937727 (b (d l) (d
l))))))))))) (w 1224734431 (b (w 2147483647 (b (w 2684352511 (b (w 4127202943 (b (d (d (d l))) (d (d l)))) (w 4127202943 (b (d (d l)) (d (d l)))))) (w 2684352511 (b (w 4127202943
(b (d (d l)) (d (d l)))) (w 4127202943 (b (d l) (d l))))))) (w 2147483647 (b (w 2684352511 (b (w 4127202943 (b (w 4898908381 (b (d (d l)) (w 4898937727 (b (d (d l)) (d (d l))))))
(w 4898908381 (b (d l) (w 4898937727 (b (d l) (d l))))))) (w 4127202943 (b (w 4898908381 (b (d l) (w 4898937727 (b (d l) (d l))))) (w 4898908381 (b (d l) (w 4898937727 (b (d l) (d
l))))))))) (w 2684352511 (b (w 4127202943 (b (w 4898908381 (b (d l) (w 4898937727 (b (d l) (d l))))) (w 4898908381 (b (d l) (w 4898937727 (b (d l) (d l))))))) (w 4127202943 (b (w
4898908381 (b (d l) (w 4898937727 (b (d l) (d l))))) (w 4898908381 (b (d l) (w 4898937727 (b (d l) (d l))))))))))))))))))) (d (d (d (d l)))))))) (w 38273023 (b (w 48228331 (b (d (d
(d (d (d (w 2147483647 (b (w 2684352511 (b (w 4127202943 l) (w 4127202943 l))) (w 2684352511 l)))))))) (d (d (d (d l)))))) (w 48228331 (b (d (d (d (d l)))) (d (d (d l))))))))) (w
33554167 (b (w 38273023 (b (w 48228331 (b (d (d (d (d (w 1073733343 (b (d (w 2147483647 (b (w 2684352511 (b (d l) (d l))) (w 2684352511 l)))) (d l))))))) (d (d (d (d l)))))) (w
48228331 (b (d (d (d (d l)))) (d (d (d l))))))) (w 38273023 (b (w 48228331 (b (d (d (d (d l)))) (d (d (d l))))) (w 48228331 (b (d (d (d l))) (d (d (d l))))))))))))) (w 16777183 (b
(w 33554167 (b (w 37067647 (b (w 48228331 (b (w 74135293 (b u (d (d (d (w 1073733343 (b (d l) (d l)))))))) (w 74135293 (b (d (d (d (w 1073733343 (b (w 2130434143 l) (w 2130434143
l)))))) (d (d (d (w 1073733343 l)))))))) (w 38273023 (b (w 46350427 (b (d (d (d (d (w 1073733343 (b (d l) (d l))))))) (w 48228331 (b (d (d (d (w 519962623 (b (d (w 1073733343 (b (d
(w 2147483647 (b (w 2684352511 (b (w 4159700983 l) (w 4159700983 l))) (w 2684352511 l)))) (d (w 2147483647 (b (w 2684352511 l) (w 2684352511 l))))))) (d (w 1073733343 (b (d l) (d
l))))))))) (d (d (d (w 519962623 (b (d l) (w 741606847 l)))))))))) (w 46350427 (b (d (d (d (d l)))) (w 48228331 (b (w 73556113 (b (d (d (d (w 1073733343 l)))) (d (d (w 303792127 (b
(w 519962623 l) (w 519962623 l))))))) (w 73556113 (b (d (d (d l))) (w 106569487 (b (d (d l)) (d (w 303792127 (b (w 519962623 l) (w 519962623 l)))))))))))))))) (w 37067647 (b (w
48228331 (b (w 74135293 (b (d (d (d (d l)))) (d (d (d l))))) (w 74135293 (b (d (d (d l))) (d (d (d l))))))) (w 38273023 (b (w 46350427 (b (d (d (d (d l)))) (w 48228331 (b (d (d (d
(w 519962623 l)))) (d (d (d l))))))) (w 46350427 (b (d (d (d l))) (w 48228331 (b (w 73556113 (b (d (d l)) (d (d l)))) (w 73556113 (b (d (d l)) (w 106569487 (b (d l) (d (w 303792127
l)))))))))))))))) (w 33554167 (b (w 37067647 (b (w 48228331 (b (w 74135293 (b (d (d l)) (d (d l)))) (w 74135293 (b (d (d l)) (d (d l)))))) (w 38273023 (b (w 46350427 (b (d (d (d
l))) (w 48228331 (b (d (d (d l))) (d (d (d l))))))) (w 46350427 (b (d (d l)) (w 48228331 (b (w 73556113 (b (d (d l)) (d (d l)))) (w 73556113 (b (d (d l)) (w 106569487 (b (d l) (d
l))))))))))))) (w 37067647 (b (w 48228331 (b (w 74135293 (b (d (d l)) (d (d l)))) (w 74135293 (b (d (d l)) (d (d l)))))) (w 38273023 (b (w 46350427 (b (d (d l)) (w 48228331 (b (d
(d l)) (d (d l)))))) (w 46350427 (b (d (d l)) (w 48228331 (b (w 73556113 (b (d l) (d l))) (w 73556113 (b (d l) (w 106569487 (b (d l) (d l)))))))))))))))))))))) (d (w 10485751 (b (w
12058531 (b (w 16121887 (b (w 16777183 (b (w 32243773 (b (w 38273023 (b (d (d (d (d l)))) (d (d (d l))))) (w 38273023 (b (d (d (d l))) (d (d (d l))))))) (w 32243773 (b (w 38273023
(b (d (d (d l))) (d (d l)))) (w 38273023 (b (d (d l)) (d (d l)))))))) (w 16777183 (b (d (w 37067647 (b (d (b (d (d l)) (d l))) (w 38273023 (b (d (d l)) (w 73556113 (b (d l) (d
l)))))))) (d (w 37067647 (b (d (b (d l) (d l))) (w 38273023 (b (d (d l)) (w 73556113 (b l (d l)))))))))))) (w 16121887 (b (w 16777183 (b (w 32243773 (b (w 38273023 (b (w 48228331
(b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (d (d l)) (d (d l)))))) (w 48228331 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (d (d l)) (d l))))))) (w 38273023
(b (w 48228331 (b (w 67108351 (b (d (d l)) (d l))) (w 67108351 (b (d (d l)) (d l))))) (w 48228331 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))))))) (w 32243773 (b
(w 38273023 (b (w 48228331 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))) (w 48228331 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))))) (w 38273023
(b (w 48228331 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))) (w 48228331 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))))))))) (w 16777183 (b (w
33292033 (b (w 37067647 (b (w 48228331 (b (w 74135293 (b (d l) (d l))) (w 74135293 (b (d l) (d l))))) (w 38273023 (b (w 48228331 (b (d (d l)) (d (d l)))) (w 48228331 (b (d l) (d
l))))))) (w 37067647 (b (w 48228331 (b (w 67108351 (b (w 74135293 (b (d l) (d l))) (w 74135293 (b (d l) (d l))))) (w 67108351 (b (w 74135293 (b (d l) (d l))) (w 74135293 (b (d l)
(d l))))))) (w 38273023 (b (w 46350427 (b (w 67108351 (b (d l) (d l))) (w 48228331 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))))) (w 46350427 (b (w 67108351 (b (d
l) (d l))) (w 48228331 (b (w 67108351 (b (w 73556113 (b (d l) (d l))) (w 73556113 (b l (d l))))) (w 67108351 (b (w 73556113 (b (d l) (w 106569487 l))) (w 73556113 (b (d l) (w
106569487 l))))))))))))))) (w 33292033 (b (w 37067647 (b (w 48228331 (b (w 74135293 l) (w 74135293 l))) (w 38273023 (b (w 48228331 (b (d l) (d l))) (w 48228331 (b (d l) (d l)))))))
(w 37067647 (b (w 48228331 (b (w 67108351 l) (w 67108351 (b (w 74135293 l) (w 74135293 l))))) (w 38273023 (b (w 46350427 (b (w 67108351 l) (w 48228331 (b (w 67108351 (b (d l) (d
l))) (w 67108351 (b (d l) (d l))))))) (w 46350427 (b (w 67108351 l) (w 48228331 (b (w 67108351 l) (w 67108351 (b (w 73556113 l) (w 73556113 l))))))))))))))))))) (w 12058531 (b (w
16121887 (b (w 16777183 (b (w 32243773 (b (w 38273023 (b (d (d l)) (d (d l)))) (w 38273023 (b (d (d l)) (d (d l)))))) (w 32243773 (b (w 38273023 (b (d (d l)) (d (d l)))) (w
38273023 (b (d l) (d l))))))) (w 16777183 (b (d (w 37067647 (b (d (b (d l) (d l))) (w 38273023 (b (d (d l)) (w 73556113 (b l (d l)))))))) (d (w 37067647 (b (d l) (w 38273023 (b (d
l) (w 73556113 l)))))))))) (w 16121887 (b (w 16777183 (b (w 32243773 (b (w 38273023 (b (w 48228331 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))) (w 48228331 (b (w
67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))))) (w 38273023 (b (w 48228331 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))) (w 48228331 (b (w 67108351 l)
(w 67108351 (b (d l) (d l))))))))) (w 32243773 (b (w 38273023 (b (w 48228331 (b (w 67108351 l) (w 67108351 (b (d l) (d l))))) (w 48228331 (b (w 67108351 l) (w 67108351 l))))) (w
38273023 (b (w 48228331 (b (w 67108351 l) (w 67108351 l))) (w 48228331 (b (w 67108351 l) (w 67108351 l))))))))) (w 16777183 (b (w 33292033 (b (w 37067647 (b (w 48228331 (b (w
74135293 l) (w 74135293 l))) (w 38273023 (b (w 48228331 (b (d l) (d l))) (w 48228331 (b (d l) (d l))))))) (w 37067647 (b (w 48228331 (b (w 67108351 l) (w 67108351 l))) (w 38273023
(b (w 46350427 (b (w 67108351 l) (w 48228331 (b (w 67108351 l) (w 67108351 l))))) (w 46350427 (b (w 67108351 l) (w 48228331 (b (w 67108351 l) (w 67108351 l))))))))))) (w 33292033
(b (w 37067647 (b (w 48228331 (b l (w 74135293 l))) (w 38273023 (b (w 48228331 (b (d l) (d l))) (w 48228331 (b l (d l))))))) (w 37067647 (b (w 48228331 (b l (w 67108351 l))) (w
38273023 (b (w 46350427 (b (w 67108351 l) (w 48228331 (b (w 67108351 l) (w 67108351 l))))) (w 46350427 (b l (w 48228331 (b (w 67108351 l) (w 67108351 l)))))))))))))))))))))))))) (w
2031103 (b (w 2991103 (b (w 4194271 (b (d (w 16248823 (b (w 16777183 (b u (w 23928823 (b u (w 33554167 (b u (w 38273023 (b u (d (d (w 167771839 (b (d (w 436701037 (b (d (b (d l) (d
l))) (d (d l))))) (w 239288239 (b (d (d l)) (w 382730239 (b (d (d l)) (w 436701037 (b (d l) (d l))))))))))))))))))) (w 16777183 (b (w 23928823 (b u (w 33554167 (b u (w 38273023 (b
u (d (d (w 239288239 (b (d (d l)) (w 382730239 (b (d (d l)) (w 436701037 (b (d l) (d l))))))))))))))) (w 23928823 (b (w 33554167 (b (w 38273023 (b u (d (d (w 167771839 (b (d (d (w
1073733343 (b (d (w 2147483647 (b (d (d l)) (d l)))) (d (w 2147483647 (b (d l) (d l)))))))) (d (w 382730239 (b (d (w 1073733343 (b (d l) (d l)))) (w 671083339 (b (w 1224734431 (b
(w 2147483647 l) (w 2147483647 l))) (w 1073733343 (b (w 1224734431 (b (w 1914305839 l) (w 1914305839 l))) (w 1224734431 (b (w 1914305839 l) (w 1914305839 l)))))))))))))))) (w
38273023 (b (d (d (w 167771839 (b (d (d (d (w 2147483647 l)))) (d (d (w 765460459 (b (d l) (d l))))))))) (d (d (w 167771839 (b (d (d l)) (d (w 382730239 (b (d l) (d l))))))))))))
(w 33554167 (b (w 38273023 (b (d (d (w 167771839 (b (d (d (w 1073733343 l))) (w 239288239 (b (d (d l)) (d (w 671083339 (b l (w 765460459 l)))))))))) (d (d (w 167771839 (b (d (w
436701037 l)) (w 239288239 (b (d l) (w 382730239 l))))))))) (w 38273023 (b (d (d (w 167771839 (b (d l) (w 239288239 (b (d l) (d l))))))) (d (d (w 167771839 (b (d l) (w 239288239
l)))))))))))))))) (d (w 16248823 (b (w 16777183 (b (w 23928823 (b (w 38273023 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (d l) (d l))))) (w 38273023 (b (w 67108351 (b
(d l) (d l))) (w 67108351 (b (d l) (d l))))))) (w 23928823 (b (w 38273023 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))) (w 38273023 (b (w 67108351 (b (d l) (d l)))
(w 67108351 (b (d l) (d l))))))))) (w 16777183 (b (w 23928823 (b (w 38273023 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))) (w 38273023 (b (w 67108351 (b (d l) (d
l))) (w 67108351 (b (d l) (d l))))))) (w 23928823 (b (w 38273023 (b (w 67108351 (b (d l) (d l))) (w 67108351 l))) (w 38273023 (b (w 67108351 l) (w 67108351 l)))))))))))) (w 4194271
(b (d (w 10403839 (b (w 16248823 (b (w 16777183 (b (w 33554167 (b (w 38273023 (b (w 48228331 (b (w 83230711 (b (d l) (d l))) (w 83230711 (b (d l) (d l))))) (w 48228331 (b (w
83230711 (b (d l) (d l))) (w 83230711 (b (d l) (d l))))))) (w 38273023 (b (w 48228331 (b (w 83230711 (b (d l) (d l))) (w 83230711 (b (d l) (d l))))) (w 48228331 (b (w 83230711 (b
(d l) (d l))) (w 83230711 (b (d l) (d l))))))))) (w 33554167 (b (w 38273023 (b (w 48228331 (b (w 83230711 (b (d l) (d l))) (w 83230711 (b (d l) (d l))))) (w 48228331 (b (w 83230711
l) (w 83230711 l))))) (w 38273023 (b (w 48228331 (b (w 83230711 l) (w 83230711 l))) (w 48228331 (b (w 83230711 l) (w 83230711 l))))))))) (w 16777183 (b (w 33554167 (b (w 38273023
(b (w 48228331 (b (w 83230711 (b (d l) (d l))) (w 83230711 (b (d l) (d l))))) (w 48228331 (b (w 83230711 l) (w 83230711 l))))) (w 38273023 (b (w 48228331 (b (w 83230711 l) (w
83230711 l))) (w 48228331 (b (w 83230711 l) (w 83230711 l))))))) (w 33554167 (b (w 38273023 (b (w 48228331 (b (w 83230711 l) (w 83230711 l))) (w 48228331 (b (w 83230711 l) (w
83230711 l))))) (w 38273023 (b (w 48228331 (b (w 83230711 l) (w 83230711 l))) (w 48228331 (b (w 83230711 l) (w 83230711 l))))))))))) (w 16248823 (b (w 16777183 (b (w 29911039 (b (w
33554167 (b (w 38273023 (b (d (d l)) (d l))) (w 38273023 (b (d l) (d l))))) (w 33554167 (b (w 38273023 (b (w 48228331 (b (d l) (w 60293119 (b (d l) (d l))))) (w 48228331 (b (d l)
(w 60293119 (b (d l) (d l))))))) (w 38273023 (b (w 48228331 (b (d l) (w 60293119 (b (d l) (d l))))) (w 48228331 (b (d l) (w 60293119 (b (d l) (d l))))))))))) (w 29911039 (b (w
33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 33554167 (b (w 38273023 (b (w 48228331 (b (d l) (w 60293119 (b (d l) (w 120586009 l))))) (w 48228331 (b
(d l) (w 60293119 (b l (w 120586009 l))))))) (w 38273023 (b (w 48228331 (b (d l) (w 60293119 (b l (w 120586009 l))))) (w 48228331 (b (d l) (w 60293119 l))))))))))) (w 16777183 (b
(w 29911039 (b (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 33554167 (b (w 38273023 (b (w 48228331 (b (d l) (w 60293119 (b (d l) (d l))))) (w
48228331 (b (d l) (w 60293119 (b l (d l))))))) (w 38273023 (b (w 48228331 (b (d l) (w 60293119 (b l (d l))))) (w 48228331 (b (d l) (w 60293119 l))))))))) (w 29911039 (b (w 33554167
(b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 33554167 (b (w 38273023 (b (w 48228331 (b (d l) (w 60293119 l))) (w 48228331 (b (d l) (w 60293119 l))))) (w
38273023 (b (w 48228331 (b (d l) (w 60293119 l))) (w 48228331 l)))))))))))))) (d (w 10403839 (b (w 12058531 (b (w 16248823 (b (w 16777183 (b (d (w 38273023 (b (d l) (d l)))) (d (w
38273023 (b (d l) (d l)))))) (w 16777183 (b (d (w 38273023 (b (d l) (d l)))) (d (w 38273023 l)))))) (w 16248823 (b (w 16777183 (b (d (w 38273023 (b (w 48228331 l) (w 48228331 l))))
(d (w 38273023 l)))) (w 16777183 (b (d (w 38273023 l)) (d l))))))) (w 12058531 (b (w 16248823 (b (w 16777183 (b (d (w 38273023 (b (d l) (d l)))) (d (w 38273023 l)))) (w 16777183 (b
(d (w 38273023 l)) (d l))))) (w 16248823 (b (w 16777183 (b (w 29911039 (b (w 38273023 l) (w 30146329 (b (w 38273023 l) (w 33292033 (b (w 38273023 l) (w 38273023 l))))))) (w
29911039 (b l (w 30146329 (b l (w 33292033 (b l (w 38273023 l))))))))) (w 16777183 (b (w 29911039 (b l (w 30146329 (b l (w 33292033 (b l (w 38273023 l))))))) (w 29911039 (b l (w
30146329 (b l (w 33292033 l)))))))))))))))))) (w 2991103 (b (w 4194271 (b (w 5077759 (b (d (b (w 16777183 (b (w 23928823 (b (w 33554167 (b (w 38273023 (b (d (d l)) (d (d l)))) (w
38273023 (b (d (d l)) (d (d l)))))) (w 33554167 (b (w 38273023 (b (d (d l)) (d (d l)))) (w 38273023 (b (d (d l)) (d l))))))) (w 23928823 (b (w 33554167 (b (w 38273023 (b (d (d l))
(d (d l)))) (w 38273023 (b (d l) (d l))))) (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))))))) (w 16777183 (b (w 23928823 (b (w 33554167 (b (w 38273023
(b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))))) (w 23928823 (b (w 33554167 (b (w 38273023 (b (d l) (d
l))) (w 38273023 (b (d l) (d l))))) (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))))))))) (d (w 16777183 (b (w 23928823 (b (w 33554167 (b (w 37067647 (b
(d l) (w 38273023 (b (d l) (d l))))) (w 37067647 (b l (w 38273023 l))))) (w 33554167 (b (w 37067647 l) (w 37067647 l))))) (w 23928823 (b (w 33554167 (b (w 37067647 l) (w 37067647
l))) (w 33554167 l)))))))) (w 5077759 (b (d (b (w 16777183 (b (w 23928823 (b (w 38273023 (b (w 67108351 l) (w 67108351 l))) (w 38273023 l))) (w 23928823 (b (w 38273023 l) (w
38273023 l))))) (w 16777183 (b (w 23928823 (b (w 38273023 l) (w 38273023 l))) (w 23928823 (b (w 38273023 l) (w 38273023 l))))))) (d (w 16777183 (b (w 23928823 l) (w 23928823
l)))))))) (w 4194271 (b (w 5077759 (b (d (b (w 16777183 (b (w 33554167 l) (w 33554167 l))) (w 16777183 (b (w 33554167 l) (w 33554167 l))))) (w 10076179 (b (w 16777183 (b (w
33554167 l) (w 33554167 l))) (w 10403839 (b (w 16777183 (b (w 33554167 l) (w 33554167 l))) (w 14598559 (b (w 16777183 (b (w 33554167 l) (w 33554167 l))) (w 16121887 (b (w 16777183
(b (w 32243773 l) (w 32243773 l))) (w 16777183 (b (w 29911039 l) (w 29911039 l))))))))))))) (w 5077759 (b (d (b (w 12058531 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (w
33292033 l) (w 33292033 l))))) (w 12058531 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (w 33292033 l) (w 33292033 l))))))) (w 10076179 (b (w 12058531 (b (w 16777183 l) (w
16777183 l))) (w 10403839 (b (w 12058531 (b (w 16777183 l) (w 16777183 (b (d l) (d l))))) (w 12058531 (b (w 16121887 (b l (w 16777183 (b (d l) (d l))))) (w 14598559 (b (w 16777183
l) (w 16121887 (b (w 16777183 l) (w 16777183 (b (w 29911039 l) (w 29911039 l))))))))))))))))))))))))))))))))) (w 741679 (b (d (b (w 2031103 (b (w 2966713 (b (w 4194271 (b u (d (w
12058531 (b (w 16248823 (b (d (d (d (d l)))) (d (d (d l))))) (w 16248823 (b (d (w 48228331 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l)))))) (d (w 48228331 (b (w
67108351 l) (w 67108351 (b (d l) (d l))))))))))))) (w 4194271 (b (d (w 16248823 (b (d (w 33554167 (b (w 48228331 (b (d l) (d l))) (w 48228331 (b (d l) (d l)))))) (d (w 33554167 (b
(w 48228331 (b l (d l))) (w 48228331 l))))))) (d (w 12058531 (b (w 16248823 (b (d l) (d l))) (w 16248823 (b (d l) (d l)))))))))) (w 2966713 (b (w 4194271 (b (d (d (d l))) (d (w
12058531 (b (d l) (d l)))))) (w 4194271 (b (d (d (d l))) (d (w 12058531 (b (d l) (d l)))))))))) (w 2031103 (b (d (w 4194271 (b (d (w 16248823 l)) (d (w 12058531 l))))) (d (w
4194271 (b (d (d l)) (d l)))))))) (w 912409 (b (d (d (w 4194271 (b (d l) (d l))))) (w 942079 (b (d (w 2031103 (b (d (w 4194271 (b (d (w 16248823 l)) (d (w 16248823 l))))) (d (w
4194271 (b (d (w 16121887 l)) (d l))))))) (w 1074559 (b (w 2031103 (b (w 2149117 (b (w 4194271 (b (w 4298233 (b (d (w 16248823 (b (d l) (d l)))) (d (w 16248823 l)))) (w 4298233 (b
(d (w 16248823 l)) (d (w 16248823 l)))))) (w 4194271 (b (d (w 16248823 l)) (d (w 16248823 l)))))) (w 2149117 (b (w 4194271 (b (w 4298233 (b (d (w 16121887 l)) (d (w 16121887 l))))
(w 4298233 (b (d (w 16121887 l)) (d l))))) (w 4194271 (b (d l) (d l))))))) (w 1310719 (b (w 2031103 (b (w 2991103 (b (w 4194271 (b (d (w 10485751 (b (w 16248823 l) (w 16248823
l)))) (d (w 10485751 (b (w 16248823 l) (w 16248823 l)))))) (w 4194271 (b (d (w 10485751 (b (w 16248823 l) (w 16248823 l)))) (d (w 10485751 l)))))) (w 2991103 (b (w 4194271 (b (d (w
10485751 l)) (d l))) (w 4194271 (b (d (w 10485751 l)) (d l))))))) (w 2031103 (b (w 2991103 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))) (w 2991103 (b (w 4194271 (b
(w 5077759 (b (d l) (d l))) (w 5077759 (b (d l) (d l))))) (w 4194271 (b (w 5077759 (b (d l) (w 10076179 l))) (w 5077759 (b (d l) (w 10076179 l))))))))))))))))))))) (w 524287 (b (w
741679 (b (w 1048573 (b (w 1483357 (b (w 2031103 (b u (w 2966713 (b u (w 4194271 (b u (d (w 12058531 (b u (d (d (w 67108351 (b (d (d l)) (d (d l))))))))))))))) (w 2031103 (b (d (w
4194271 (b (d (w 16248823 (b u (d (w 33554167 (b u (d (d (d (w 272937871 (b (d (b (d l) (d l))) (d (d l))))))))))))) (d (w 12058531 (b (w 16248823 (b (d (d (d l))) (d (d (d l)))))
(w 16248823 (b (d (d (w 67108351 (b (d l) (d l))))) (d (d l)))))))))) (d (w 4194271 (b (d (d (d l))) (d (w 12058531 (b (d l) (d l))))))))))) (w 1483357 (b (w 2031103 (b (w 2966713
(b (w 4194271 (b u (d (w 12058531 (b (w 16248823 (b (w 16777183 (b u (d (d (d (d l)))))) (w 16777183 (b (d (d (d (d l)))) (d (d (d l))))))) (w 16248823 (b (w 16777183 (b (d (w
67108351 (b (d (d l)) (d (d l))))) (d (w 67108351 (b (d l) (d l)))))) (w 16777183 (b (d (w 67108351 (b (d l) (d l)))) (d (w 67108351 (b (d l) (d l))))))))))))) (w 4194271 (b (d (w
16248823 (b (w 16777183 (b (w 33554167 (b (d (d l)) (d (d l)))) (w 33554167 (b (d (d l)) (d l))))) (w 16777183 (b (w 33554167 (b (d (d l)) (d l))) (w 33554167 (b (d l) (d l))))))))
(d (w 12058531 (b (w 16248823 (b (w 16777183 (b (d (d l)) (d (d l)))) (w 16777183 (b (d (d l)) (d l))))) (w 16248823 (b (w 16777183 (b (d (w 67108351 l)) (d l))) (w 16777183 (b (d
l) (d l)))))))))))) (w 2966713 (b (w 4194271 (b (d (d (w 16777183 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))))) (d (w 12058531 (b (w 16777183 (b (d l) (d l))) (w
16777183 (b (d l) (d l)))))))) (w 4194271 (b (d (d (w 16777183 (b (w 33554167 l) (w 33554167 l))))) (d (w 12058531 (b (w 16777183 l) (w 16777183 l)))))))))) (w 2031103 (b (d (w
4194271 (b (d (w 16248823 (b (w 16777183 (b (w 33554167 l) (w 33554167 l))) (w 16777183 l)))) (d (w 12058531 (b (w 16248823 l) (w 16248823 l))))))) (d (w 4194271 (b (d (d l)) (d (w
12058531 l))))))))))) (w 912409 (b (w 1048573 (b (d (w 4194271 (b (d (d (w 29197087 l))) (d (d l))))) (d (w 4194271 (b (d (d l)) (d l)))))) (w 942079 (b (w 1048573 (b (w 2031103 (b
(d (w 4194271 (b (d (w 16248823 (b (d (w 33554167 (b (w 38273023 (b (d (d l)) (d (d l)))) (w 38273023 (b (d (d l)) (d l)))))) (d (w 33554167 (b (w 38273023 (b (d l) (d l))) (w
38273023 (b (d l) (d l))))))))) (d (w 16248823 (b (d (w 33292033 (b (w 38273023 l) (w 38273023 l)))) (d (w 33292033 l)))))))) (d (w 4194271 (b (d (w 16121887 (b (d l) (d l)))) (d
(w 16121887 (b (d l) (d l))))))))) (w 2031103 (b (d (w 4194271 (b (d (w 16248823 l)) (d (w 16248823 l))))) (d (w 4194271 (b (d (w 16121887 l)) (d (w 16121887 l))))))))) (w 1048573
(b (w 1074559 (b (w 2031103 (b (w 2149117 (b (w 4194271 (b u (w 4298233 (b u (d (w 16248823 (b (d (w 33292033 (b (d (w 68771743 (b (d l) (d l)))) (d (w 67108351 (b (w 68771743 (b
(d l) (d l))) (w 68771743 (b (d l) (d l))))))))) (d (w 33292033 (b (d (w 68771743 (b (d l) (d l)))) (d (w 67108351 (b (w 68771743 (b (d l) (d l))) (w 68771743 (b (d l) (d
l)))))))))))))))) (w 4194271 (b (d (w 16248823 (b (d (w 33554167 (b (w 34385887 (b (d l) (d l))) (w 34385887 (b (d l) (d l)))))) (d (w 33554167 (b (w 34385887 (b (d l) (d l))) (w
34385887 (b (d l) (d l))))))))) (d (w 16248823 (b (d l) (d l)))))))) (w 2149117 (b (w 4194271 (b (w 4298233 (b (d (w 16121887 (b (d (b (w 33554167 (b (d (d l)) (d (d l)))) (w
33554167 (b (d (d l)) (d (d l)))))) (d (w 33554167 (b (d (d l)) (d (d l)))))))) (d (w 16121887 (b (d (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))) (d (w 33554167
(b (d l) (d l))))))))) (w 4298233 (b (d (w 16121887 (b (d (b (d l) (d l))) (d (w 33292033 (b l (d l))))))) (d (w 16121887 (b (d l) (d l)))))))) (w 4194271 (b (d (w 16121887 (b l (d
l)))) (d (w 16121887 l)))))))) (w 1310719 (b (w 2031103 (b (w 2991103 (b (w 4194271 (b (d (w 10485751 (b (w 16248823 (b (w 23928823 (b (w 33554167 (b (w 38273023 (b (d (d (d (d (w
1073733343 l))))) (d (d (d (w 612366631 l)))))) (w 38273023 (b (d (d (d (d l)))) (d (d (d l))))))) (w 33554167 (b (w 38273023 (b (d (d (d l))) (d (d (d l))))) (w 38273023 (b (d (d
(d l))) (d (d (d l))))))))) (w 23928823 (b (w 33554167 (b (w 38273023 (b (d (d (d l))) (d (d (d l))))) (w 38273023 (b (d (d (d l))) (d (d l)))))) (w 33554167 (b (w 38273023 (b (d
(d l)) (d (d l)))) (w 38273023 (b (d (d l)) (d (d l)))))))))) (w 16248823 (b (w 23928823 (b (w 33554167 (b (w 38273023 (b (d (d (d l))) (d (d l)))) (w 38273023 (b (d (d l)) (d (d
l)))))) (w 33554167 (b (w 38273023 (b (d (d l)) (d (d l)))) (w 38273023 (b (d (d l)) (d (d l)))))))) (w 23928823 (b (w 33554167 (b (w 38273023 (b (d (d l)) (d (d l)))) (w 38273023
(b (d (d l)) (d (d l)))))) (w 33554167 (b (w 38273023 (b (d (d l)) (d l))) (w 38273023 (b (d l) (d l)))))))))))) (d (w 10485751 (b (w 16248823 (b (w 23928823 (b (w 38273023 (b (w
67108351 l) (w 67108351 l))) (w 38273023 (b (w 67108351 l) (w 67108351 l))))) (w 23928823 (b (w 38273023 (b (w 67108351 l) (w 67108351 l))) (w 38273023 (b (w 67108351 l) (w
67108351 l))))))) (w 16248823 (b (w 23928823 (b (w 38273023 (b (w 67108351 l) (w 67108351 l))) (w 38273023 (b (w 67108351 l) (w 67108351 l))))) (w 23928823 (b (w 38273023 l) (w
38273023 l)))))))))) (w 4194271 (b (d (w 10485751 (b (w 16248823 (b (d (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l)))))) (d (w 33554167 (b (w 38273023 (b
(d l) (d l))) (w 38273023 (b (d l) (d l)))))))) (w 16248823 (b (d (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 l)))) (d (w 33554167 l))))))) (d (w 10485751 (b (w
12058531 (b (w 16248823 (b (d l) (d l))) (w 16248823 (b (d l) (d l))))) (w 12058531 (b (w 16248823 (b (d l) (d l))) (w 16248823 (b (d l) (d l)))))))))))) (w 2991103 (b (w 4194271
(b (d (w 10485751 (b (d (w 23928823 (b (w 33554167 l) (w 33554167 l)))) (d (w 23928823 l))))) (d (w 10485751 (b (d l) (d l)))))) (w 4194271 (b (d (w 10485751 (b (w 16121887 (b (d
l) (d l))) (w 16121887 (b (d l) (d l)))))) (d (w 10485751 (b (w 12058531 (b (w 16121887 l) (w 16121887 l))) (w 12058531 (b (w 16121887 l) (w 16121887 l)))))))))))) (w 2031103 (b (w
2991103 (b (w 4194271 (b (d (w 16248823 (b (w 20968879 l) (w 20968879 l)))) (d (w 16248823 l)))) (w 4194271 (b (d (w 10403839 (b (w 16248823 l) (w 16248823 l)))) (d (w 10403839 (b
(w 12058531 l) (w 12058531 (b l (w 16248823 l)))))))))) (w 2991103 (b (w 4194271 (b (w 5077759 (b (d (b (d l) (d l))) (d (d l)))) (w 5077759 (b (d (b (d l) (d l))) (d (d l)))))) (w
4194271 (b (w 5077759 (b (d (b (d l) (d l))) (w 10076179 (b l (w 10403839 (b l (w 14598559 l))))))) (w 5077759 (b (d l) (w 10076179 l))))))))))))) (w 1074559 (b (w 2031103 (b (w
2149117 (b (w 4194271 (b (w 4298233 (b (d (w 16248823 (b (w 16777183 (b (w 33554167 l) (w 33554167 l))) (w 16777183 (b (w 33554167 l) (w 33554167 l)))))) (d (w 16248823 (b (w
16777183 (b (w 33554167 l) (w 33554167 l))) (w 16777183 (b (w 33554167 l) (w 33554167 l)))))))) (w 4298233 (b (d (w 16248823 (b (w 16777183 (b (w 33292033 l) (w 33292033 l))) (w
16777183 (b (w 33292033 l) (w 33292033 l)))))) (d (w 16248823 l)))))) (w 4194271 (b (d (w 16248823 l)) (d (w 16248823 l)))))) (w 2149117 (b (w 4194271 (b (w 4298233 (b (d (w
16121887 l)) (d (w 16121887 l)))) (w 4298233 (b (d (w 16121887 l)) (d (w 16121887 l)))))) (w 4194271 (b (d (w 16121887 l)) (d l))))))) (w 1310719 (b (w 2031103 (b (w 2991103 (b (w
4194271 (b (d (w 10485751 (b (w 16248823 l) (w 16248823 l)))) (d (w 10485751 (b (w 16248823 l) (w 16248823 l)))))) (w 4194271 (b (d (w 10485751 (b (w 16248823 l) (w 16248823 l))))
(d (w 10485751 (b (w 12058531 l) (w 12058531 l)))))))) (w 2991103 (b (w 4194271 (b (d (w 10485751 l)) (d (w 10485751 l)))) (w 4194271 (b (d (w 10485751 l)) (d (w 10485751 l))))))))
(w 2031103 (b (w 2991103 (b (w 4194271 (b (d (w 16248823 l)) (d l))) (w 4194271 (b (d (w 10403839 l)) (d l))))) (w 2991103 (b (w 4194271 (b (w 5077759 (b (d l) (d l))) (w 5077759
(b (d l) (d l))))) (w 4194271 (b (w 5077759 (b (d l) (w 10076179 l))) (w 5077759 (b (d l) (w 10076179 l))))))))))))))))))))) (w 741679 (b (d (b (w 2031103 (b (w 2966713 (b (w
4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))) (w 2966713 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))))) (w 2031103 (b (d (w 4194271 (b (d l) (d l)))) (d
l))))) (w 912409 (b (d (d l)) (w 942079 (b (d (w 2031103 (b (d (w 4194271 (b (d l) (d l)))) (d (w 4194271 l))))) (w 1074559 (b (w 2031103 (b (w 2149117 (b (w 4194271 (b (w 4298233
(b (d l) (d l))) (w 4298233 (b (d l) (d l))))) (w 4194271 l))) (w 2149117 (b (w 4194271 l) (w 4194271 l))))) (w 1310719 (b (w 2031103 (b (w 2991103 (b (w 4194271 (b (d l) (d l)))
(w 4194271 (b (d l) (d l))))) (w 2991103 (b (w 4194271 l) (w 4194271 (b (d l) (d l))))))) (w 2031103 (b (w 2991103 (b (w 4194271 l) (w 4194271 l))) (w 2991103 (b (w 4194271 l) (w
4194271 l))))))))))))))))))))) (w 429823 (b (w 524287 (b (w 1048447 (b (w 1048573 (b (w 1310719 (b (w 2031103 (b (w 2096893 (b (w 3438583 (b (w 4194271 (b (d (w 10485751 (b (w
16248823 (b (d (w 33554167 (b (d (d l)) (d (d l))))) (d (w 33554167 (b (d (d l)) (d l)))))) (w 16248823 (b (d (w 33554167 (b (d l) (d l)))) (d (w 33554167 (b (d l) (d l))))))))) (d
(w 10485751 (b (w 16248823 (b (d (w 33292033 (b (d l) (d l)))) (d (w 33292033 (b l (d l)))))) (w 16248823 (b (d (w 33292033 l)) (d l)))))))) (w 4194271 (b (d (w 10485751 (b (w
16248823 (b (d (w 33554167 (b (d l) (d l)))) (d l))) (w 16248823 (b (d l) (d l)))))) (d (w 10485751 (b (w 16248823 (b (d l) (d l))) (w 16248823 (b (d l) (d l)))))))))) (w 3438583
(b (w 4194271 (b (d (w 10485751 (b (w 16248823 (b (d l) (d l))) (w 16248823 (b (d l) (d l)))))) (d (w 10485751 (b (w 16248823 (b (d l) (d l))) (w 16248823 (b (d l) (d l)))))))) (w
4194271 (b (d (w 10485751 (b (w 16248823 (b (d l) (d l))) (w 16248823 l)))) (d (w 10485751 (b (w 16248823 l) (w 16248823 l)))))))))) (w 2096893 (b (w 3438583 (b (w 4194271 (b (d (w
10485751 (b (w 16121887 (b (d l) (d l))) (w 16121887 (b (d l) (d l)))))) (d (w 10485751 (b (w 16121887 (b (d l) (d l))) (w 16121887 (b l (d l)))))))) (w 4194271 (b (d (w 10485751
(b (w 16121887 (b l (d l))) (w 16121887 l)))) (d (w 10485751 (b (w 16121887 l) (w 16121887 l)))))))) (w 3438583 (b (w 4194271 (b (d (w 10485751 (b (w 16121887 l) (w 16121887 l))))
(d (w 10485751 (b (w 16121887 l) (w 16121887 l)))))) (w 4194271 (b (d (w 10485751 (b (w 16121887 l) (w 16121887 l)))) (d (w 10485751 l)))))))))) (w 2031103 (b (w 2096893 (b (w
3438583 (b (w 4194271 (b (d (w 10403839 (b (w 16248823 l) (w 16248823 l)))) (d (w 10403839 (b (w 16248823 l) (w 16248823 l)))))) (w 4194271 (b (d (w 8596459 (b (w 16248823 l) (w
10403839 (b (w 16248823 l) (w 16248823 l)))))) (d (w 8596459 (b (w 16248823 l) (w 10403839 (b l (w 16248823 l)))))))))) (w 3438583 (b (w 4194271 (b (d (w 10403839 (b (w 16248823 l)
(w 16248823 l)))) (d (w 10403839 l)))) (w 4194271 (b (d (w 8596459 (b (w 16248823 l) (w 10403839 l)))) (d (w 8596459 l)))))))) (w 2096893 (b (w 3438583 (b (w 4194271 (b (w 5077759
(b (d (b (d l) (d l))) (w 10076179 (b l (w 10403839 (b (d l) (w 16121887 l))))))) (w 5077759 (b (d l) (w 10076179 l))))) (w 4194271 (b (w 5077759 (b (d l) (w 8596459 (b (w 16121887
l) (w 10076179 l))))) (w 5077759 (b (d l) (w 8596459 l))))))) (w 3438583 (b (w 4194271 (b (w 5077759 (b (d l) (w 10076179 l))) (w 5077759 (b (d l) (w 10076179 l))))) (w 4194271 (b
(w 5077759 (b (d l) (w 8596459 l))) (w 5077759 (b (d l) (w 8596459 l))))))))))))) (w 1310719 (b (w 2031103 (b (w 2096893 (b (w 3438583 (b (w 4194271 (b (d (w 10485751 (b (w
16248823 l) (w 16248823 l)))) (d (w 10485751 (b (w 16248823 l) (w 16248823 l)))))) (w 4194271 (b (d (w 10485751 (b (w 16248823 l) (w 16248823 l)))) (d (w 10485751 l)))))) (w
3438583 (b (w 4194271 (b (d (w 10485751 l)) (d (w 10485751 l)))) (w 4194271 (b (d (w 10485751 l)) (d l))))))) (w 2096893 (b (w 3438583 (b (w 4194271 (b (d (w 10485751 l)) (d (w
10485751 l)))) (w 4194271 (b (d (w 10485751 l)) (d l))))) (w 3438583 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))))))) (w 2031103 (b (w 2096893 (b (w 3438583 (b (w
4194271 (b (d (w 10403839 l)) (d l))) (w 4194271 (b (d l) (d l))))) (w 3438583 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))))) (w 2096893 (b (w 3438583 (b (w 4194271
(b (w 5077759 (b (d l) (w 10076179 l))) (w 5077759 (b (d l) (w 10076179 l))))) (w 4194271 (b (w 5077759 (b (d l) (w 8596459 l))) (w 5077759 (b (d l) (w 8596459 l))))))) (w 3438583
(b (w 4194271 (b (w 5077759 (b (d l) (w 10076179 l))) (w 5077759 (b (d l) (w 10076179 l))))) (w 4194271 (b (w 5077759 (b l (w 8596459 l))) (w 5077759 l))))))))))))) (w 1048573 (b
(w 1310719 (b (w 2031103 (b (w 3438583 (b (w 4194271 (b (d (w 10485751 l)) (d (w 10485751 l)))) (w 4194271 (b (d (w 10485751 l)) (d l))))) (w 3438583 (b (w 4194271 (b (d l) (d l)))
(w 4194271 (b (d l) (d l))))))) (w 2031103 (b (w 2621119 (b (w 3438583 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))) (w 3438583 (b (w 4194271 (b (d l) (d l))) (w
4194271 (b (d l) (d l))))))) (w 2621119 (b (w 3438583 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))) (w 3438583 (b (w 4194271 (b (w 5077759 (b (d l) (w 10076179 l)))
(w 5077759 (b (d l) (w 10076179 l))))) (w 4194271 (b (w 5077759 (b l (w 8596459 l))) (w 5077759 l))))))))))) (w 1310719 (b (w 2031103 (b (w 3438583 (b (w 4194271 (b (d l) (d l)))
(w 4194271 (b (d l) (d l))))) (w 3438583 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))))) (w 2031103 (b (w 2621119 (b (w 3438583 (b (w 4194271 (b (d l) (d l))) (w
4194271 (b (d l) (d l))))) (w 3438583 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))))) (w 2621119 (b (w 3438583 (b (w 4194271 l) (w 4194271 l))) (w 3438583 (b (w
4194271 (b (w 5077759 l) (w 5077759 l))) (w 4194271 l))))))))))))) (w 1048447 (b (w 1310719 (b (w 2031103 (b (w 2096893 (b (w 3438583 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b
(d l) (d l))))) (w 3438583 (b (w 4194271 l) (w 4194271 l))))) (w 2096893 (b (w 3438583 (b (w 4194271 l) (w 4194271 l))) (w 3438583 l))))) (w 2031103 (b (w 2096893 (b (w 3438583 (b
(w 4194271 l) (w 4194271 l))) (w 3438583 l))) (w 2096893 (b (w 3438583 l) (w 3438583 l))))))) (w 1310719 (b (w 2031103 (b (w 3438583 l) (w 3438583 l))) (w 2031103 (b (w 2621119 (b
l (w 3438583 l))) (w 2621119 l))))))))) (w 524287 (b (w 741679 (b (w 1048447 (b (w 1048573 (b (w 1483357 (b (w 2031103 (b (w 2096893 (b (w 2966713 (b (w 4194271 (b (d (w 16248823
l)) (d (w 12058531 l)))) (w 4194271 (b (d (w 16248823 l)) (d l))))) (w 2966713 (b (w 4194271 (b (d (w 16248823 l)) (d l))) (w 4194271 (b (d l) (d l))))))) (w 2096893 (b (w 2966713
(b (w 4194271 (b (d (d l)) (d l))) (w 4194271 (b (d l) (d l))))) (w 2966713 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))))))) (w 2031103 (b (w 2096893 (b (d (w
4194271 (b (d l) (d l)))) (d (w 4194271 (b (d l) (d l)))))) (w 2096893 (b (d (w 4194271 (b (d l) (d l)))) (d (w 4194271 (b (d l) (d l)))))))))) (w 1483357 (b (w 2031103 (b (w
2096893 (b (w 2966713 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))) (w 2966713 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))))) (w 2096893 (b (w
2966713 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))) (w 2966713 (b (w 4194271 (b (d l) (d l))) (w 4194271 l))))))) (w 2031103 (b (w 2096893 (b (d (w 4194271 (b (d
l) (d l)))) (d l))) (w 2096893 (b (d l) (d l))))))))) (w 1048573 (b (w 1483357 (b (w 2031103 (b (w 2966713 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))) (w 2966713
(b (w 4194271 (b (d l) (d l))) (w 4194271 l))))) (w 2031103 (b (d l) (d l))))) (w 1483357 (b (w 2031103 (b (w 2966713 (b (w 4194271 l) (w 4194271 l))) (w 2966713 (b (w 4194271 l)
(w 4194271 l))))) (w 2031103 (b (d l) (d l))))))))) (w 912409 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (d (w 4194271 (b (d l) (d l)))) (d l))) (w 2096893 (b (d l) (d l))))) (w
1048573 (b (d (w 4194271 l)) (d (w 4194271 l)))))) (w 942079 (b (w 1048447 (b (w 1048573 (b (w 2031103 (b (w 2096893 (b (d (w 4194271 (b (d l) (d l)))) (d (w 4194271 (b (d l) (d
l)))))) (w 2096893 (b (d (w 4194271 (b (d l) (d l)))) (d (w 4194271 (b (d l) (d l)))))))) (w 2031103 (b (w 2096893 (b (d (w 4194271 (b (d l) (d l)))) (d l))) (w 2096893 (b (d l) (d
l))))))) (w 1048573 (b (w 2031103 (b (d (w 4194271 l)) (d l))) (w 2031103 (b (d l) (d l))))))) (w 1048447 (b (w 1048573 (b (w 1074559 (b (w 2031103 (b (w 2096893 (b (w 2149117 (b
(w 4194271 (b (w 4298233 (b (d l) (d l))) (w 4298233 (b (d l) (d l))))) (w 4194271 (b (d l) (d l))))) (w 2149117 (b (w 4194271 (b (w 4298233 (b (d l) (d l))) (w 4298233 (b (d l) (d
l))))) (w 4194271 (b (d l) (d l))))))) (w 2096893 (b (w 2149117 (b (w 4194271 (b (w 4298233 (b (d l) (d l))) (w 4298233 (b (d l) (d l))))) (w 4194271 (b (d l) (d l))))) (w 2149117
(b (w 4194271 (b (w 4298233 (b (d l) (d l))) (w 4298233 (b (d l) (d l))))) (w 4194271 l))))))) (w 1310719 (b (w 2031103 (b (w 2096893 (b (w 2991103 (b (w 4194271 (b (d l) (d l)))
(w 4194271 (b (d l) (d l))))) (w 2991103 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))))) (w 2096893 (b (w 2991103 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l)
(d l))))) (w 2991103 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))))))) (w 2031103 (b (w 2096893 (b (w 2991103 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d
l))))) (w 2991103 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))))) (w 2096893 (b (w 2991103 (b (w 4194271 (b (w 5077759 l) (w 5077759 l))) (w 4194271 (b (w 5077759 l)
(w 5077759 l))))) (w 2991103 (b (w 4194271 l) (w 4194271 l))))))))))) (w 1074559 (b (w 2031103 (b (w 2096893 (b (w 2149117 (b (w 4194271 (b (w 4298233 (b (d l) (d l))) (w 4298233
(b (d l) (d l))))) (w 4194271 l))) (w 2149117 (b (w 4194271 l) (w 4194271 l))))) (w 2096893 (b (w 2149117 (b (w 4194271 l) (w 4194271 l))) (w 2149117 (b (w 4194271 l) (w 4194271
l))))))) (w 1310719 (b (w 2031103 (b (w 2096893 (b (w 2991103 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))) (w 2991103 (b (w 4194271 l) (w 4194271 (b (d l) (d
l))))))) (w 2096893 (b (w 2991103 (b (w 4194271 l) (w 4194271 (b (d l) (d l))))) (w 2991103 (b (w 4194271 l) (w 4194271 l))))))) (w 2031103 (b (w 2096893 (b (w 2991103 (b (w
4194271 l) (w 4194271 l))) (w 2991103 (b (w 4194271 l) (w 4194271 l))))) (w 2096893 (b (w 2991103 (b (w 4194271 l) (w 4194271 l))) (w 2991103 (b (w 4194271 l) (w 4194271
l))))))))))))) (w 1048573 (b (w 1074559 (b (w 2031103 (b (w 2149117 (b (w 4194271 l) (w 4194271 l))) (w 2149117 (b (w 4194271 l) (w 4194271 l))))) (w 1310719 (b (w 2031103 (b (w
2991103 (b (w 4194271 l) (w 4194271 (b (d l) (d l))))) (w 2991103 (b (w 4194271 l) (w 4194271 l))))) (w 2031103 (b (w 2621119 (b (w 2991103 (b (w 4194271 l) (w 4194271 l))) (w
2991103 (b (w 4194271 l) (w 4194271 l))))) (w 2621119 (b (w 2991103 (b (w 4194271 l) (w 4194271 l))) (w 2991103 (b (w 4194271 l) (w 4194271 l))))))))))) (w 1074559 (b (w 2031103 (b
(w 2149117 (b (w 4194271 l) (w 4194271 l))) (w 2149117 (b (w 4194271 l) (w 4194271 l))))) (w 1310719 (b (w 2031103 (b (w 2991103 (b (w 4194271 l) (w 4194271 l))) (w 2991103 (b (w
4194271 l) (w 4194271 l))))) (w 2031103 (b (w 2621119 (b (w 2991103 (b l (w 4194271 l))) (w 2991103 (b l (w 4194271 l))))) (w 2621119 (b (w 2991103 l) (w 2991103
l))))))))))))))))))) (w 741679 (b (w 1048447 (b (w 1483357 (b (w 2031103 (b (w 2096893 (b (w 2966713 l) (w 2966713 l))) (w 2096893 (b (w 2966713 l) (w 2966713 l))))) (w 2031103 (b
(w 2096893 (b (d l) (d l))) (w 2096893 (b (d l) (d l))))))) (w 1483357 (b (w 2031103 (b (w 2966713 l) (w 2966713 l))) (w 2031103 l))))) (w 912409 (b (w 1048447 (b (d l) (d l))) (w
942079 (b (w 1048447 (b (w 2031103 (b (w 2096893 (b (d l) (d l))) (w 2096893 (b (d l) (d l))))) (w 2031103 (b (d l) (d l))))) (w 1048447 (b (w 1074559 (b (w 2031103 l) (w 1310719
(b (w 2031103 (b (w 2096893 (b (w 2991103 l) (w 2991103 l))) (w 2096893 (b (w 2991103 l) (w 2991103 l))))) (w 2031103 (b (w 2096893 (b (w 2991103 l) (w 2991103 l))) (w 2096893 (b
(w 2991103 l) (w 2991103 l))))))))) (w 1074559 (b (w 2031103 l) (w 1310719 (b (w 2031103 (b (w 2991103 l) (w 2991103 l))) (w 2031103 (b (w 2621119 l) (w 2621119
l))))))))))))))))))))))))))) (w 149503 (b (w 163819 (b (d (w 524287 (b (d (b (w 2031103 (b (w 2991103 (b u (d (d (w 16248823 (b (d (d (d l))) (d (d l)))))))) (w 2991103 (b (d (d (d
(w 23928823 (b (d l) (d l)))))) (d (d (w 16121887 (b (d l) (d l))))))))) (w 2031103 (b (w 2991103 (b (d (d (w 16248823 l))) (d (d (w 16248823 l))))) (w 2991103 (b (d (d l)) (d (d
l)))))))) (d (w 2031103 (b (w 2991103 (b (d l) (d l))) (w 2991103 (b (d l) (d l))))))))) (w 235519 (b (w 262111 (b (d (b u (w 524287 (b u (d (w 2031103 (b (d (d (d l))) (d (d (w
16121887 l)))))))))) (d (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2031103 (b (w 2096893 (b (d (d (w 16248823 (b (d l) (d l))))) (d (d (w 16248823 l))))) (w 2096893 (b (d (d (w
16121887 l))) (d (d (w 16121887 l))))))) (w 2031103 (b (w 2096893 (b (d (d (w 16248823 l))) (d (d l)))) (w 2096893 (b (d (d l)) (d (d l)))))))) (w 1048573 (b (w 2031103 (b (d (d
l)) (d (d l)))) (w 2031103 (b (d (d l)) (d (d l)))))))) (w 1048447 (b (w 2031103 (b (w 2096893 (b (d l) (d l))) (w 2096893 (b (d l) (d l))))) (w 2031103 (b (d l) (d l)))))))))) (w
262111 (b (d (b (w 524287 (b (w 912409 (b (w 1048573 (b (d (d (d (d (w 29197087 (b (d (d (w 151895047 (b u (d (d (w 934306783 (b (d (w 2130434143 (b (w 2147477503 (b (w 2147483647
(b (d (d l)) (d (d l)))) (w 2147483647 (b (d (d l)) (d l))))) (w 2147477503 (b (w 2147483647 (b (w 4261412863 (b (d l) (d l))) (w 4261412863 (b (d l) (d l))))) (w 2147483647 (b (w
4261412863 (b (d l) (d l))) (w 4261412863 l)))))))) (d (w 2130434143 (b (w 2147477503 (b (w 2147483647 (b (d (d l)) (d l))) (w 2147483647 (b (d l) (d l))))) (w 2147477503 (b (w
2147483647 (b (w 4261412863 (b (d l) (d l))) (w 4261412863 l))) (w 2147483647 (b (w 4261412863 l) (w 4261412863 l)))))))))))))))) (d (d (w 151895047 (b (d (d l)) (d (d
l)))))))))))) (d (d (d (d l)))))) (w 942079 (b (w 1048573 (b (w 2031103 (b u (d (d (w 16121887 (b (d (b u (d (d (d (d (d (d l)))))))) (d (d (d (w 151895047 (b (d l) (d
l)))))))))))) (w 2031103 (b (d (d (d (w 16248823 (b (w 16777183 (b (d (d l)) (d (d l)))) (w 16777183 (b (d (d l)) (d l)))))))) (d (d (w 16121887 l))))))) (w 1048573 (b (w 1310719
(b (w 2031103 (b u (w 2991103 (b (d (w 10485751 (b u (d (w 23928823 (b u (d (d (d (d (w 519962623 l))))))))))) (d (w 10485751 (b (w 16121887 (b (d (b (w 48228331 (b (d l) (d l)))
(w 48228331 (b (d l) (d l))))) (d (w 46350427 (b (d l) (w 48228331 (b (d l) (d l)))))))) (w 16121887 (b (d (b (w 48228331 (b (d l) (d l))) (w 48228331 (b (d l) (d l))))) (d (w
46350427 (b l (w 48228331 (b l (d l))))))))))))))) (w 2031103 (b (w 2990059 (b (w 2991103 (b u (d (d (w 16248823 (b (w 23920471 (b (d (w 48228331 (b (d l) (d l)))) (d (w 48228331
(b (d l) (d l)))))) (w 23920471 (b (d (w 48228331 (b (d l) (d l)))) (d (w 48228331 (b (d l) (d l)))))))))))) (w 2991103 (b (d (w 11960239 (b (w 16248823 (b (w 23928823 (b (d (d (d
l))) (d (d l)))) (w 23928823 (b (d (d l)) (d (d l)))))) (w 16248823 (b (w 23928823 (b (d (w 83885839 l)) (d (w 83885839 l)))) (w 23928823 (b (d (w 83885839 l)) (d (w 83885839
l))))))))) (d (w 10403839 (b (w 16248823 (b (d (w 48228331 l)) (d l))) (w 11960239 (b (w 16248823 (b (d l) (d l))) (w 16248823 (b (w 29911039 (b l (w 48228331 l))) (w 29911039
l)))))))))))) (w 2990059 (b (w 2991103 (b (d (d (w 23920471 (b (w 23928823 (b (d l) (d l))) (w 23928823 (b (d l) (d l))))))) (d (d (w 16121887 (b (w 23920471 l) (w 23920471
l))))))) (w 2991103 (b (w 5077759 (b (d (b (d (w 23928823 (b (d l) (d l)))) (d (w 23928823 l)))) (d (w 11960239 (b (d l) (d l)))))) (w 5077759 (b (d (b (d l) (d l))) (w 10076179 (b
(d l) (w 10403839 (b (d l) (w 11960239 (b (w 16121887 l) (w 14598559 (b l (w 16121887 l))))))))))))))))))) (w 1310719 (b (w 2031103 (b (w 2991103 (b (d (w 10485751 (b (w 16248823
(b (w 16777183 (b (w 23928823 (b (d (d l)) (d (d l)))) (w 23928823 (b (d (d l)) (d l))))) (w 16777183 (b (w 23928823 (b (d (d l)) (d l))) (w 23928823 (b (d l) (d l))))))) (w
16248823 (b (w 16777183 (b (w 23928823 (b (d l) (d l))) (w 23928823 (b (d l) (d l))))) (w 16777183 (b (w 23928823 (b (d l) (d l))) (w 23928823 (b (d l) (d l)))))))))) (d (w
10485751 (b (w 16248823 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l))))) (w 16248823 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l)))))))))) (w 2991103 (b
(d (w 10485751 (b (w 16777183 (b (w 23928823 l) (w 23928823 l))) (w 16777183 l)))) (d (w 10485751 (b (w 16121887 l) (w 16121887 l)))))))) (w 2031103 (b (w 2990059 (b (w 2991103 (b
(d (d (w 16248823 l))) (d (d (w 16248823 l))))) (w 2991103 (b (d (w 11960239 (b l (w 16248823 l)))) (d (w 10403839 (b (w 16248823 l) (w 11960239 l)))))))) (w 2990059 (b (w 2991103
(b (d (d l)) (d (d l)))) (w 2991103 (b (w 5077759 (b (d l) (d l))) (w 5077759 (b (d l) (w 10076179 l))))))))))))))))) (w 912409 (b (d (d (d l))) (w 942079 (b (d (w 2031103 (b (d (d
l)) (d (d l))))) (w 1310719 (b (w 2031103 (b (w 2991103 (b (d l) (d l))) (w 2991103 (b (d l) (d l))))) (w 2031103 (b (w 2990059 (b (w 2991103 (b (d l) (d l))) (w 2991103 (b (d l)
(d l))))) (w 2990059 (b (w 2991103 (b (d l) (d l))) (w 2991103 (b (w 5077759 l) (w 5077759 l))))))))))))))) (w 524287 (b (w 912409 (b (w 1048573 (b (d (d (d l))) (d (d (d l))))) (w
942079 (b (w 1048573 (b (w 2031103 (b (d (d (d l))) (d (d l)))) (w 2031103 (b (d (d l)) (d (d l)))))) (w 1048573 (b (w 1310719 (b (w 2031103 (b (w 2991103 (b (d (w 10485751 (b (w
16248823 l) (w 16248823 l)))) (d (w 10485751 l)))) (w 2991103 (b (d (w 10485751 l)) (d (w 10485751 l)))))) (w 2031103 (b (w 2990059 (b (w 2991103 (b (d (d l)) (d (d l)))) (w
2991103 (b (d (w 11960239 l)) (d (w 10403839 l)))))) (w 2990059 (b (w 2991103 (b (d l) (d l))) (w 2991103 (b (w 5077759 (b (d l) (d l))) (w 5077759 (b (d l) (w 10076179
l))))))))))) (w 1310719 (b (w 2031103 (b (w 2991103 (b (d (w 10485751 l)) (d (w 10485751 l)))) (w 2991103 (b (d l) (d l))))) (w 2031103 (b (w 2990059 (b (w 2991103 (b (d l) (d l)))
(w 2991103 (b (d l) (d l))))) (w 2990059 (b (w 2991103 (b (d l) (d l))) (w 2991103 (b (w 5077759 l) (w 5077759 l))))))))))))))) (w 912409 (b (d (d l)) (w 942079 (b (d (w 2031103 (b
(d l) (d l)))) (w 1310719 (b (w 2031103 (b (w 2991103 (b (d l) (d l))) (w 2991103 (b l (d l))))) (w 2031103 (b (w 2990059 l) (w 2990059 l))))))))))))) (d (w 524287 (b (w 912409 (b
(w 1048447 (b (w 1048573 (b (w 2096893 (b (d l) (d l))) (w 2096893 (b (d l) (d l))))) (w 1048573 (b (d (d l)) (d l))))) (w 942079 (b (w 1048447 (b (w 1048573 (b (w 2031103 (b (w
2096893 (b (d l) (d l))) (w 2096893 (b (d l) (d l))))) (w 2031103 (b (w 2096893 (b (d l) (d l))) (w 2096893 (b (d l) (d l))))))) (w 1048573 (b (w 2031103 (b (d l) (d l))) (w
2031103 (b (d l) (d l))))))) (w 1048447 (b (w 1048573 (b (w 1310719 (b (w 2031103 (b (w 2096893 (b (w 2991103 (b (d l) (d l))) (w 2991103 (b (d l) (d l))))) (w 2096893 (b (w
2991103 (b (d l) (d l))) (w 2991103 (b (d l) (d l))))))) (w 2031103 (b (w 2096893 (b (w 2990059 (b (w 2991103 (b (d l) (d l))) (w 2991103 (b (d l) (d l))))) (w 2990059 (b (w
2991103 (b l (d l))) (w 2991103 (b (d l) (d l))))))) (w 2096893 (b (w 2990059 (b (w 2991103 (b l (d l))) (w 2991103 (b (w 5077759 l) (w 5077759 l))))) (w 2990059 (b l (w 2991103 (b
l (w 5077759 l))))))))))) (w 1310719 (b (w 2031103 (b (w 2096893 (b (w 2991103 (b (d l) (d l))) (w 2991103 (b (d l) (d l))))) (w 2096893 (b (w 2991103 (b (d l) (d l))) (w 2991103
l))))) (w 2031103 (b (w 2096893 (b (w 2990059 (b l (w 2991103 (b l (d l))))) (w 2990059 l))) (w 2096893 (b (w 2990059 l) (w 2990059 l))))))))) (w 1048573 (b (w 1310719 (b (w
2031103 (b (w 2991103 (b (d l) (d l))) (w 2991103 l))) (w 2031103 (b (w 2621119 (b (w 2991103 l) (w 2990059 l))) (w 2621119 (b l (w 2990059 l))))))) (w 1310719 (b (w 2031103 (b (w
2991103 l) (w 2991103 l))) (w 2031103 (b (w 2621119 l) (w 2621119 l))))))))))))) (w 912409 (b (w 1048447 (b (d l) (d l))) (w 942079 (b (w 1048447 (b (w 2031103 l) (w 2031103 l)))
(w 1048447 (b (w 1310719 (b (w 2031103 l) (w 2031103 l))) (w 1310719 (b (w 2031103 l) (w 2031103 l)))))))))))))))))) (w 163819 (b (d (w 429823 (b (w 524287 (b (d (b (w 2031103 (b
(w 3438583 l) (w 3438583 l))) (w 2031103 (b (w 3438583 l) (w 3438583 l))))) (d (w 2031103 l)))) (w 524287 (b (d (b (w 2031103 (b (w 2991103 l) (w 2991103 l))) (w 2031103 l))) (d (w
2031103 l))))))) (w 235519 (b (w 262111 (b (d (b (w 524287 (b (d (b (w 2031103 (b (d (d l)) (d (d l)))) (w 2031103 (b (d l) (d l))))) (d (w 2031103 (b (d l) (d l)))))) (w 524287 (b
(d (b (w 2031103 (b (d l) (d l))) (w 2031103 (b (d l) (d l))))) (d (w 2031103 l)))))) (d (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2031103 l) (w 2031103 l))) (w 1048573 (b (w
2031103 l) (w 2031103 l))))) (w 1048447 (b (w 2031103 l) (w 2031103 l)))))))) (w 262111 (b (w 429823 (b (w 524221 (b (w 524287 (b (d (b (w 1310719 (b (w 2031103 (b (w 3438583 (b (d
l) (d l))) (w 3438583 l))) (w 2031103 (b (w 3438583 l) (w 3438583 l))))) (w 1310719 (b (w 2031103 (b (w 3438583 l) (w 3438583 l))) (w 2031103 (b (w 3438583 l) (w 3438583 l)))))))
(d (w 1310719 (b (w 2031103 l) (w 2031103 l)))))) (w 524287 (b (d (b (w 1310719 (b (w 2031103 (b (w 3438583 l) (w 3438583 l))) (w 2031103 (b (w 3438583 l) (w 3438583 l))))) (w
1310719 (b (w 2031103 (b (w 3438583 l) (w 3438583 l))) (w 2031103 l))))) (d (w 1310719 (b (w 2031103 l) (w 2031103 l)))))))) (w 524221 (b (w 524287 (b (w 741679 (b (w 1048573 (b (w
1483357 (b (w 2031103 (b (w 2966713 l) (w 2966713 l))) (w 2031103 (b (d l) (d l))))) (w 1483357 (b (w 2031103 (b (w 2966713 l) (w 2966713 l))) (w 2031103 l))))) (w 912409 (b (w
1048573 (b (d l) (d l))) (w 942079 (b (w 1048573 (b (w 2031103 (b (d l) (d l))) (w 2031103 (b (d l) (d l))))) (w 1048573 (b (w 1074559 (b (w 2031103 l) (w 1310719 (b (w 2031103 (b
(w 2991103 l) (w 2991103 l))) (w 2031103 (b (w 2991103 l) (w 2991103 l))))))) (w 1074559 (b (w 2031103 l) (w 1310719 (b (w 2031103 (b (w 2991103 l) (w 2991103 l))) (w 2031103 (b (w
2991103 l) (w 2991103 l))))))))))))))) (w 741679 (b (d l) (w 912409 (b (d l) (w 942079 (b (d l) (w 1074559 (b (w 2031103 l) (w 1310719 (b (w 2031103 l) (w 2031103 l))))))))))))) (w
524287 (b (w 741679 (b (w 1048573 (b (w 1483357 (b (w 2031103 l) (w 2031103 l))) (w 1483357 (b (w 2031103 l) (w 2031103 l))))) (w 912409 (b (w 1048573 (b (d l) (d l))) (w 942079 (b
(w 1048573 (b (w 2031103 l) (w 2031103 l))) (w 1048573 (b (w 1074559 (b (w 2031103 l) (w 1310719 (b (w 2031103 l) (w 2031103 l))))) (w 1074559 (b (w 2031103 l) (w 1310719 (b (w
2031103 l) (w 2031103 l))))))))))))) (w 741679 (b (d l) (w 912409 (b (d l) (w 942079 (b (d l) (w 1074559 (b l (w 1310719 l))))))))))))))) (w 429823 (b (w 524287 (b (w 1048447 (b (w
1048573 (b (w 1310719 (b (w 2031103 l) (w 2031103 l))) (w 1310719 (b (w 2031103 l) (w 2031103 l))))) (w 1048573 (b (w 1310719 (b (w 2031103 l) (w 2031103 l))) (w 1310719 (b (w
2031103 l) (w 2031103 l))))))) (w 1048447 l))) (w 524287 (b (w 741679 (b (w 1048447 (b (w 1048573 (b (w 1483357 l) (w 1483357 l))) (w 1048573 (b (w 1483357 l) (w 1483357 l))))) (w
912409 (b (w 1048447 l) (w 942079 (b (w 1048447 (b (w 1048573 (b (w 2031103 l) (w 2031103 l))) (w 1048573 (b (w 2031103 l) (w 2031103 l))))) (w 1048447 (b (w 1048573 (b (w 1074559
(b (w 2031103 l) (w 1310719 (b (w 2031103 l) (w 2031103 l))))) (w 1074559 (b (w 2031103 l) (w 1310719 (b (w 2031103 l) (w 2031103 l))))))) (w 1048573 (b (w 1074559 (b (w 2031103 l)
(w 1310719 (b (w 2031103 l) (w 2031103 l))))) (w 1074559 (b l (w 1310719 l))))))))))))) (w 741679 (b (w 1048447 l) (w 912409 (b l (w 942079 (b l (w 1048447
l))))))))))))))))))))))))))))))))))))))))))))) (w 9343 (b (w 10159 (b u (d (w 20479 (b u (w 29209 (b u (w 40639 (b (d (w 94207 (b u (w 126943 (b u (w 131071 (b u (d (d (w 524287 (b
(d (b (w 2031103 (b (w 3438223 (b (d l) (d l))) (w 3438223 (b l (d l))))) (w 2031103 (b (w 3438223 l) (w 3438223 l))))) (d (w 2031103 l))))))))))))) (d (w 81919 (b (w 94207 (b (w
126943 (b (w 131071 (b u (d (d (w 524287 (b u (w 655351 (b u (d (d (d (d (w 16248703 (b (w 23928577 l) (w 23928577 l))))))))))))))) (w 131071 (b (d (d (w 524287 (b u (w 655351 (b u
(d (w 2031103 (b (d (w 4194271 (b (d (w 16248823 (b (w 23928577 (b (w 33554167 (b (w 47857153 (b (d (w 167770111 l)) (d (w 167770111 l)))) (w 47857153 (b (d l) (d l))))) (w
33554167 (b (d (d l)) (d (d l)))))) (w 23928577 (b (w 33554167 (b (w 47857153 (b (d l) (d l))) (w 47857153 (b (d l) (d l))))) (w 33554167 (b (d l) (d l)))))))) (d (w 16248823 (b (w
23928577 (b (d l) (w 33292033 (b l (d l))))) (w 23928577 (b (d l) (w 33292033 l))))))))) (d (w 4194271 (b (d (w 16121887 (b (d l) (w 23928577 l)))) (d (w 16121887 l))))))))))))))
(d (d (w 524287 (b (w 655351 (b (w 1048573 (b (w 2031103 (b (d (w 5242807 l)) (d l))) (w 2031103 (b (d l) (d l))))) (w 1048573 (b (w 2031103 (b (d l) (d l))) (w 2031103 (b (d l) (d
l))))))) (w 655351 (b (d (w 2031103 l)) (d (w 2031103 l)))))))))))) (w 126943 (b (w 131071 (b (d (d (w 524287 (b (w 655351 (b (w 1048573 (b u (d (w 2991103 (b u (w 3438223 (b (w
4194271 (b u (w 5242807 (b u (d (w 16248703 (b u (w 16777183 (b u (w 33292033 (b u (d (w 67108351 (b (d (w 259979263 (b (d (w 536866807 (b (d (w 1342158847 (b u (w 2147483647 (b u
(w 4261412863 (b u (w 7041480703 (b u (d (d (w 33277345663 (b (d (w 85898166271 (b (d (d (d l))) (d (d (d l)))))) (d (w 85898166271 (b (d (d l)) (d (d l)))))))))))))))))) (d (w
1342158847 (b (w 2147483647 (b (w 4261412863 (b (w 7041480703 (b (d (d (w 33277345663 (b (w 42949083103 (b (d l) (d l))) (w 42949083103 (b (d l) (d l))))))) (d (d (w 33277345663 (b
(w 42949083103 l) (w 42949083103 l))))))) (w 7041480703 (b (d (d (w 33277345663 l))) (d (d l)))))) (w 4261412863 (b (w 7041480703 (b (d (d l)) (d (d l)))) (w 7041480703 (b (d (d
l)) (d l))))))) (w 2147483647 (b (w 4261412863 (b (w 7041480703 (b (d (d l)) (d (d l)))) (w 7041480703 (b (d l) (d l))))) (w 4261412863 (b (w 7041480703 (b (d l) (d l))) (w
7041480703 (b (d l) (d l))))))))))))) (d (w 536866807 (b (d (w 1342158847 (b (w 2147483647 (b (w 4159668223 (b (w 4261412863 (b (w 7041480703 (b (d l) (d l))) (w 7041480703 (b (d
l) (d l))))) (w 4261412863 (b (w 7041480703 (b (d l) (d l))) (w 7041480703 l))))) (w 4159668223 (b (w 4261412863 (b (w 7041480703 l) (w 7041480703 l))) (w 4261412863 (b (w
7041480703 l) (w 7041480703 l))))))) (w 2147483647 (b (w 4159668223 (b (w 4261412863 (b (w 7041480703 l) (w 7041480703 l))) (w 4261412863 (b (w 7041480703 l) (w 7041480703 l)))))
(w 4159668223 l)))))) (d (w 1342158847 (b (w 2147483647 (b (w 4159668223 l) (w 4159668223 l))) (w 2147483647 (b (w 4159668223 l) (w 4159668223 l)))))))))))) (d (w 259979263 (b (d
(d l)) (d (d l))))))))))))))))))) (w 4194271 (b (w 5242807 (b u (d (w 16248703 (b (w 16777183 (b u (w 33554167 (b u (d (w 109163611 (b (d (d (d (w 1342158847 (b (w 2079833983 (b (w
2147483647 (b (d (d (d (d l)))) (d (d (d l))))) (w 2147483647 (b (d (d (d l))) (d (d l)))))) (w 2079833983 (b (w 2147483647 (b (d (d (d l))) (d (d l)))) (w 2147483647 (b (d (d l))
(d (d l))))))))))) (d (w 306151423 (b (d (d (w 1342158847 (b (w 2079833983 (b (w 2147483647 (b (w 4261412863 l) (w 4261412863 l))) (w 2147483647 (b (w 4127170561 l) (w 4127170561
l))))) (w 2079833983 (b (w 2147483647 (b (w 4261412863 l) (w 4261412863 l))) (w 2147483647 (b (w 4127170561 l) (w 4127170561 l))))))))) (d (w 880185343 (b (w 1342158847 (b (w
2079833983 l) (w 2079833983 l))) (w 1342158847 (b (w 2079833983 l) (w 2079833983 l)))))))))))))))) (w 16777183 (b (w 33554167 (b u (d (w 109163611 (b (d (w 259979263 (b (d (d (w
1342158847 (b u (w 2147483647 (b (d (d (d (w 33277345663 (b (w 55891768831 (b u (w 85898166271 (b u (w 137437872127 (b u (d (d (d (d (d (d (d (d (d l))))))))))))))) (w 55891768831
(b (w 85898166271 (b (w 111783537661 (b u (w 137437872127 (b u (d (d (d (d (d (d (w 10994965282687 (b (d l) (d l))))))))))))) (w 111783537661 (b (w 137437872127 (b u (d (d (d (d (d
l))))))) (w 137437872127 (b (d (d (d (d (d l))))) (d (d (d (d l)))))))))) (w 85898166271 (b (w 137437872127 (b (d (d (d (d l)))) (d (d (d l))))) (w 137437872127 (b (d (d (d l))) (d
(d l))))))))))))) (d (d (d (w 33277345663 l)))))))))) (d (d (w 1342158847 (b (w 2147483647 (b (w 4159668223 (b (d l) (d l))) (w 4159668223 l))) (w 2147483647 (b (w 4159668223 l) (w
4159668223 l)))))))))) (d (w 259979263 (b (w 306151423 (b (d (d (w 1342158847 (b (w 2147483647 (b (w 4261412863 l) (w 4261412863 l))) (w 2147483647 (b (w 4261412863 l) (w
4261412863 l))))))) (d (w 880185343 (b (w 1342158847 (b (w 2147483647 l) (w 2147483647 l))) (w 1342158847 (b (w 2147483647 l) (w 2147483647 l)))))))) (w 306151423 (b (d (w
747440383 (b (w 1342158847 (b (w 2147483647 l) (w 2147483647 l))) (w 1342158847 (b (w 2147483647 l) (w 2147483647 l)))))) (d (w 747440383 (b (w 1342158847 l) (w 880185343 (b (w
1342158847 l) (w 1342158847 l)))))))))))))))) (w 33554167 (b (d (w 109163611 (b (d (w 259979263 (b (d l) (d l)))) (d (w 259979263 (b (w 306151423 (b (d l) (d l))) (w 306151423 (b
(d l) (d l))))))))) (d (w 109163611 (b (d (w 259979263 l)) (d (w 259979263 l)))))))))))))) (w 5242807 (b (d (b (w 12058531 (b u (w 16248703 (b u (w 16777183 (b u (w 33292033 (b u
(d (w 67108351 (b (w 109163611 (b (d (w 259979263 (b u (d (w 536866807 (b u (d (d (w 2147483647 (b (w 4159668223 (b (d (d (d l))) (d (d (d l))))) (w 4159668223 (b (d (d l)) (d (d
l)))))))))))))) (d (w 259979263 (b (w 306151423 (b (w 536866807 (b (d (d (w 2147483647 (b (w 4261412863 (b (d (d (w 33277345663 l))) (d (d (w 24503077231 l))))) (w 4261412863 (b (d
(d l)) (d (d l)))))))) (d (d (w 2147483647 (b (w 4261412863 (b (d l) (d l))) (w 4261412863 (b (d l) (d l))))))))) (w 536866807 (b (w 880185343 (b (d (w 2147483647 (b (w 4261412863
(b (w 7041482743 l) (w 7041482743 l))) (w 4261412863 (b (w 7041482743 l) (w 7041482743 l)))))) (d (w 2147483647 (b (w 4261412863 (b (d l) (d l))) (w 4261412863 l)))))) (w 880185343
(b (d (w 2147483647 (b (w 4261412863 l) (w 4261412863 l)))) (d (w 2147483647 (b (w 4261412863 l) (w 4261412863 l)))))))))) (w 306151423 (b (w 536866807 (b (w 747440383 (b (d (w
2147483647 (b (w 4261412863 (b (w 5979523063 l) (w 5979523063 l))) (w 4261412863 l)))) (d (w 2147483647 (b (w 4159668223 l) (w 4159668223 l)))))) (w 747440383 (b (d (w 2147483647
(b (w 4261412863 l) (w 4261412863 l)))) (d (w 2147483647 (b (w 4159668223 l) (w 4159668223 l)))))))) (w 536866807 (b (w 747440383 (b (d (w 2147483647 (b (w 4261412863 l) (w
4261412863 l)))) (w 880185343 (b (d (w 2147483647 l)) (d (w 2147483647 l)))))) (w 747440383 (b (d (w 2147483647 l)) (w 880185343 (b (d l) (d l)))))))))))))) (w 109163611 (b (d (w
259979263 (b (d (d (d l))) (d (d l))))) (d (w 259979263 (b (w 306151423 (b (d (d l)) (d (w 880185343 l)))) (w 306151423 (b (d (w 747440383 (b (d l) (d l)))) (d (w 747440383
l)))))))))))))))))))) (w 12058531 (b (w 16248703 (b u (w 16777183 (b u (d (d (d (w 259979263 (b (w 306151423 (b (d l) (d l))) (w 306151423 (b (d l) (d l)))))))))))) (w 16248703 (b
(w 16777183 (b u (w 33292033 (b (d (d (d (w 306151423 (b (d (d l)) (d l)))))) (d (w 67108351 (b (w 109163611 (b (d (d l)) (d (w 306151423 (b (w 536866807 l) (w 536866807 l)))))) (w
109163611 (b (d (d l)) (d (w 306151423 l))))))))))) (w 16777183 (b (w 33292033 (b (d (d (w 259979263 (b (w 306151423 (b (d (d l)) (d l))) (w 306151423 (b (d l) (d l))))))) (d (w
67108351 (b (w 109163611 (b (d (w 259979263 (b (d l) (d l)))) (d (w 259979263 (b (w 306151423 (b (w 536866807 l) (w 536866807 l))) (w 306151423 (b (w 536866807 l) (w 536866807
l)))))))) (w 109163611 (b (d (w 259979263 (b (d l) (d l)))) (d (w 259979263 (b (w 306151423 (b (d l) (d l))) (w 306151423 l))))))))))) (w 33292033 (b (d (d (w 259979263 l))) (d (w
67108351 (b (w 109163611 (b (d l) (d l))) (w 109163611 (b (d l) (d l)))))))))))))))) (d (w 12058531 (b (w 16248703 (b (w 16777183 (b (d (d (d (d l)))) (d (d (d l))))) (w 16777183
(b (d (d (d l))) (d (d (d l))))))) (w 16248703 (b (w 16777183 (b (w 33292033 (b (d (d l)) (d (w 67108351 (b (w 109163611 l) (w 109163611 l)))))) (w 33292033 (b (d (d l)) (d (w
67108351 (b (w 109163611 l) (w 109163611 l)))))))) (w 16777183 (b (w 33292033 (b (d (d l)) (d (w 67108351 (b (w 109163611 l) (w 109163611 l)))))) (w 33292033 (b (d l) (d
l))))))))))))))))))))) (w 1048573 (b (d (w 2991103 (b (w 4194271 (b (d (w 16248703 (b (w 23928823 (b (w 33554167 (b (d (d l)) (d (d l)))) (w 33554167 (b (d (d l)) (d l))))) (w
23928823 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l)))))))) (d (w 16248703 (b (w 23928823 (b (d l) (d l))) (w 23928823 (b (d l) (d l)))))))) (w 3438223 (b (w 4194271
(b (d (w 16248703 (b (d (w 33554167 (b (d l) (d l)))) (d (w 33554167 (b (d l) (d l))))))) (d (w 16248703 (b (d l) (d l)))))) (w 4194271 (b (d (w 16248703 (b (w 30146191 (b l (w
33554167 l))) (w 30146191 l)))) (d (w 12058531 (b (w 16248703 (b (d l) (d l))) (w 16248703 (b (w 30146191 l) (w 30146191 l))))))))))))) (d (w 2991103 (b (w 4194271 (b (d (w
16248703 l)) (d (w 16248703 l)))) (w 3438223 (b (w 4194271 (b (d (w 16248703 l)) (d (w 16248703 l)))) (w 4194271 (b (d (w 16248703 l)) (d (w 12058531 l))))))))))))) (w 655351 (b (d
(d (w 2991103 (b (w 4194271 (b (w 5242807 (b (d l) (d l))) (w 5242807 (b (d l) (d l))))) (w 3438223 (b (w 4194271 (b (w 5242807 (b (d l) (d l))) (w 5242807 (b (d l) (d l))))) (w
4194271 (b (w 5242807 (b (d l) (d l))) (w 5242807 (b (d l) (d l))))))))))) (d (d (w 2991103 (b (w 4194271 l) (w 3438223 (b (w 4194271 l) (w 4194271 (b (d l) (d l))))))))))))))) (d
(d (w 524287 (b (w 655351 (b (w 1048573 (b (d (w 2991103 l)) (d l))) (w 1048573 (b (d l) (d l))))) (w 655351 (b (d (d l)) (d l))))))))) (w 131071 (b (d (d (w 524287 (b (w 655351 (b
(w 1048573 (b (w 2031103 (b (w 2991103 l) (w 2991103 l))) (w 2031103 (b (w 2991103 l) (w 2991103 l))))) (w 1048573 (b (w 2031103 (b (w 2991103 l) (w 2991103 l))) (w 2031103 l)))))
(w 655351 (b (d (w 2031103 l)) (d (w 2031103 l)))))))) (d (d (w 524287 (b (w 655351 (b (w 1048573 l) (w 1048573 l))) (w 655351 (b (d l) (d l))))))))))))) (w 94207 (b (w 126943 (b
(w 131071 (b (w 186859 (b u (d (w 524287 (b (d (b (w 1310719 (b (d (w 4194271 (b (d (w 10485751 (b (w 16248703 l) (w 16248703 l)))) (d (w 10485751 (b (w 16248703 l) (w 16248703
l))))))) (d (w 2989759 (b (w 4194271 (b (d (w 16248703 l)) (d l))) (w 4194271 (b (d l) (d l)))))))) (w 1310719 (b (d (w 4194271 (b (d l) (d l)))) (d (w 2989759 (b (w 4194271 (b (d
l) (d l))) (w 4194271 (b (d l) (d l)))))))))) (d (w 1310719 (b (d (w 4194271 l)) (d (w 2989759 (b l (w 4194271 l)))))))))))) (w 186859 (b (d (b (w 524287 (b (d (b (d (d (d l))) (d
(d (d l))))) (d (d (d l))))) (w 524287 (b (d (b (d (d l)) (d (d l)))) (d (d l)))))) (d (w 524287 (b (d (b (w 1310719 (b (d l) (d l))) (w 1310719 (b (d l) (d l))))) (d (w 1310719
l))))))))) (w 131071 (b (w 186859 (b (d (b (w 524287 (b (d (b (w 2031103 (b (d (w 4194271 (b (d (w 11958943 l)) (d (w 11958943 l))))) (d (w 4194271 (b (d l) (d l)))))) (w 2031103
(b (d (w 4194271 (b (d l) (d l)))) (d (w 4194271 (b (d l) (d l)))))))) (d (w 2031103 (b (d l) (d l)))))) (w 524287 (b (d (b (w 2031103 (b (d l) (d l))) (w 2031103 (b (d l) (d
l))))) (d (w 2031103 l)))))) (d (w 524287 (b (d (b (w 1310719 (b (w 2031103 l) (w 2031103 l))) (w 1310719 (b (w 2031103 l) (w 2031103 l))))) (d (w 1310719 l))))))) (w 186859 (b (d
(b (w 524287 (b (d (b (w 2031103 l) (w 2031103 l))) (d l))) (w 524287 (b (d l) (d l))))) (d (w 524287 (b (d l) (d l)))))))))) (w 126943 (b (w 131071 (b (w 186859 (b (d (b (w 524287
(b (d (b (d (w 2991103 (b l (w 4194271 l)))) (d (w 2991103 l)))) (d (d l)))) (w 524287 (b (d (b (d l) (d l))) (d (d l)))))) (w 235519 (b (d (w 524287 (b (d (b (d l) (d l))) (d (d
l))))) (d (w 524287 (b (w 942079 (b (w 1048573 (b (d l) (d l))) (w 1048573 (b (w 1310719 (b (d l) (d l))) (w 1310719 l))))) (w 942079 (b l (w 1310719 l)))))))))) (w 186859 (b (d (b
(w 524287 (b (d l) (d l))) (w 524287 (b (d l) (d l))))) (w 235519 (b (d (w 524287 (b (d l) (d l)))) (d (w 524287 (b (w 942079 l) (w 942079 l)))))))))) (w 131071 (b (w 186859 (b (d
(b (w 524287 (b (d (b (w 2031103 l) (w 2031103 l))) (d l))) (w 524287 (b (d l) (d l))))) (w 235519 (b (d (w 524287 (b (d l) (d l)))) (d (w 524287 (b (w 912409 l) (w 912409
l)))))))) (w 186859 (b (d (b (w 524287 l) (w 524287 l))) (w 235519 (b (d l) (d l))))))))))))))))))))))) (w 10159 (b (d (w 26863 (b (d (d (w 126943 (b u (w 131071 (b u (d (d (w
524287 (b (d (b u (w 2031103 (b (d (d (d (w 16248823 (b (w 16777183 (b (d (w 55015423 l)) (d l))) (w 16777183 (b (d l) (d l)))))))) (d (d (d l))))))) (d (w 2031103 (b (d (d l)) (d
l)))))))))))))) (d (w 94207 (b (w 126943 (b (w 131071 (b (w 149503 (b (d (w 524287 (b (d (b (d (w 4194271 l)) (d (w 4194271 l)))) (d (d l))))) (d (w 524287 (b (d (b (d l) (d l)))
(d l)))))) (w 149503 (b (d (w 524287 (b (d (b (d l) (d l))) (d l)))) (d (w 524287 (b (d l) (d l)))))))) (w 131071 (b (w 149503 (b (d (w 524287 (b (d (b (w 2031103 l) (w 2031103
l))) (d l)))) (d (w 524287 (b (d l) (d l)))))) (w 149503 (b (d (w 524287 (b (d l) (d l)))) (d (w 524287 l)))))))) (w 126943 (b (w 131071 (b (w 149503 (b (d (w 524287 (b (d l) (d
l)))) (d (w 429823 (b (w 524287 (b (d l) (d l))) (w 524287 (b (d l) (d l)))))))) (w 149503 (b (d (w 524287 l)) (d (w 429823 l)))))) (w 131071 (b (w 149503 (b (d (w 524287 (b (d l)
(d l)))) (d (w 429823 (b l (w 524287 l)))))) (w 149503 (b (d (w 524287 l)) (d (w 429823 l)))))))))))))) (w 18541 (b (w 20479 (b (d (d (w 94207 (b (w 126943 (b (w 131071 (b (d (d (w
524287 (b (d (b (d (w 2373247 (b (w 4194271 l) (w 4194271 l)))) (d l))) (d (d l)))))) (d (d (w 524287 (b (d l) (d l))))))) (w 131071 (b (d (d (w 524287 (b (d l) (d l))))) (d (d
l)))))) (w 126943 (b (w 131071 (b (d (d (w 524287 (b (d l) (d l))))) (d (d l)))) (w 131071 (b (d (d l)) (d (d l)))))))))) (d (d (w 81919 (b (w 94207 (b (w 126943 (b (w 131071 (b (d
(d l)) (d l))) (w 131071 (b (d l) (d l))))) (w 126943 (b (w 131071 (b (d l) (d l))) (w 131071 (b (d l) (d l))))))) (w 94207 (b (w 126943 (b (w 131071 (b (d l) (d l))) (w 131071 (b
(d l) (d l))))) (w 126943 (b (w 131071 (b (w 235519 l) (w 235519 l))) (w 131071 (b (w 235519 l) (w 235519 l))))))))))))) (w 20479 (b (w 26863 (b (d (d (w 126943 (b (w 131071 (b (d
(d l)) (d (d l)))) (w 131071 (b (d (d l)) (d l))))))) (d (w 74167 (b (w 94207 (b (w 126943 (b (w 131071 (b (d (d l)) (d l))) (w 131071 (b (d l) (d l))))) (w 126943 (b (w 131071 (b
(d l) (d l))) (w 131071 (b (d l) (d l))))))) (w 94207 (b (w 126943 (b (w 131071 (b (w 149503 (b (d l) (d l))) (w 149503 (b (d l) (d l))))) (w 131071 (b (w 149503 (b (d l) (d l)))
(w 149503 (b (d l) (d l))))))) (w 126943 (b (w 131071 (b (w 149503 (b (d l) (d l))) (w 149503 (b (d l) (d l))))) (w 131071 (b (w 149503 (b (d l) (d l))) (w 149503 (b (d l) (d
l)))))))))))))) (w 26863 (b (w 40639 (b (d (w 126943 (b (w 131071 (b (d l) (d l))) (w 131071 l)))) (d (w 81919 (b (w 126943 (b (w 131071 (b (d l) (d l))) (w 131071 (b (d l) (d
l))))) (w 126943 l)))))) (w 29209 (b (d (b (d l) (d l))) (w 40639 (b (d (w 94207 (b (w 126943 l) (w 126943 l)))) (w 74167 (b (w 81919 (b (w 94207 (b (w 126943 l) (w 126943 l))) (w
94207 (b (w 126943 l) (w 126943 l))))) (w 81919 (b (w 94207 (b (w 126943 l) (w 126943 l))) (w 94207 (b (w 126943 l) (w 126943 l))))))))))))))))))))))))))))) (w 5119 (b (w 7873 (b
(w 8191 (b u (w 9343 (b u (d (w 26863 (b (d (w 62983 (b (d (w 131071 (b (d (d (w 524287 (b (d (b (d (w 2620927 (b (w 4194271 l) (w 4194271 l)))) (d (w 2620927 l)))) (d (d l))))))
(d (d (w 524287 (b (d l) (d l)))))))) (d (w 131071 (b (d (d l)) (d (d l)))))))) (d (w 62983 (b (w 94207 (b (w 131071 (b (w 149503 (b (d (w 524287 l)) (d (w 524287 l)))) (w 149503
(b (d (w 524287 l)) (d l))))) (w 131071 (b (w 149503 (b (d (w 470947 l)) (d (w 429823 l)))) (w 149503 (b (d l) (d l))))))) (w 94207 (b (w 131071 (b (w 149503 (b (d (w 524287 l)) (d
l))) (w 149503 (b (d l) (d l))))) (w 131071 (b (w 149503 (b (d l) (d l))) (w 149503 (b (d l) (d l))))))))))))))))) (w 8191 (b (w 9343 (b u (w 16381 (b (w 18541 (b u (w 26863 (b u
(w 45631 (b u (w 63487 (b u (w 74167 (b u (w 94207 (b (w 131071 (b u (w 149503 (b u (w 253951 (b u (d (w 524287 (b u (w 574801 (b u (d (d (w 2620927 (b (d (d (w 16249951 l))) (w
5200903 (b (d (w 16249951 l)) (d (w 16249951 l))))))))))))))))))) (w 131071 (b (w 149503 (b u (w 253951 (b (w 429823 (b u (w 470947 (b u (w 507901 (b u (w 524287 (b u (d (d (w
2620927 (b (w 2991103 (b u (w 4194271 (b u (w 8126431 (b (w 12058531 (b u (w 16252861 (b u (d (w 33292033 (b u (w 33548287 (b u (w 38273023 (b u (w 65011447 (b u (w 66572383 (b u
(w 67108351 (b u (d (w 153064063 (b (w 260045791 (b u (d (d (w 1224512503 (b (w 2064113473 (b u (w 2147483647 (b u (w 3086984191 (b u (w 4261412863 (b u (w 8522760703 (b u (d (w
24502937023 (b (d (d (d (w 196023496183 (b (w 266286891007 (b u (d (d (w 1065147564031 (b (d (d (d l))) (d (d l)))))))) (w 266286891007 (b (d (d (d (d l)))) (d (d (w 1065147564031
(b (d l) (d l)))))))))))) (w 47848425727 (b (w 68718952447 (b (d (d (d (d l)))) (d (d (d l))))) (w 68718952447 (b (w 94949219803 (b (d (d (d l))) (d (w 266286891007 (b (d l) (d
l)))))) (w 94949219803 (b (d (d l)) (d (w 266286891007 (b (d l) (d l))))))))))))))))))))))) (w 2064113473 (b (w 2147483647 (b u (w 3086984191 (b (d (d (w 19592200063 (b (d (d (d (d
(d (d (d l))))))) (d (d (d (d l)))))))) (d (d (w 19592200063 (b (d (w 68718952447 l)) (d l))))))))) (w 2147483647 (b (w 3086984191 (b (w 4261412863 (b u (d (d (w 19592200063 (b (d
(d (d (w 266286891007 (b (d (d l)) (d (d l))))))) (d (d (d (w 266286891007 l)))))))))) (w 4261412863 (b (d (d (w 19592200063 (b (d (w 47848425727 (b (w 68718952447 (b (d (d l)) (d
(d l)))) (w 68718952447 (b (d (w 266286891007 l)) (d (w 266286891007 l))))))) (d (w 47848425727 (b (w 68718952447 (b (d l) (d l))) (w 68718952447 (b (d l) (d l)))))))))) (w
8522760703 (b (d (w 19592200063 (b (d (w 47848425727 (b (d l) (d l)))) (d (w 47848425727 (b (d l) (d l))))))) (d (w 19592200063 (b (w 24502937023 (b (d l) (w 47848425727 (b (w
68718952447 l) (w 68718952447 l))))) (w 24502937023 (b (d l) (w 47848425727 l)))))))))))) (w 3086984191 (b (w 4261412863 (b (d (d (w 19592200063 (b (d (d l)) (d (d l)))))) (d (d (w
19592200063 (b (d l) (d l))))))) (w 4261412863 (b (d (d (w 19592200063 (b (d l) (d l))))) (w 8522760703 (b (d (w 19592200063 l)) (d (w 19592200063 l)))))))))))))))))) (w 260045791
(b (w 303792127 (b (d (d (w 1543221247 (b u (w 2147483647 (b u (w 3086984191 (b u (w 4294148101 (b (w 8321465311 (b u (d (w 23924212771 (b u (d (d (w 133143444991 (b (w
137412739231 (b (d (b (d (d (d l))) (d (d l)))) (d (d (d l))))) (w 137412739231 (b (d (b (w 532573779967 (b (d l) (d l))) (w 532573779967 (b (d l) (d l))))) (d (w 532573779967
l))))))))))))) (w 8321465311 (b (d (b (d (d (w 68718952447 (b (d (d l)) (d (w 197530812691 l)))))) (d (d (w 66571722487 (b (w 68718952447 (b (d (d l)) (d l))) (w 68718952447 (b (d
l) (d l))))))))) (d (w 23924212771 (b (d (w 68718952447 l)) (d (w 68718952447 l))))))))))))))))) (d (d (w 1543221247 (b (w 2147483647 (b (w 3086442493 (b (w 4261412863 (b (w
6122485471 (b (w 8321465311 (b (d l) (d l))) (w 8321465311 (b (d l) (d l))))) (w 6122485471 (b (w 8321465311 l) (w 8321465311 (b (w 8522760703 (b l (w 16642930621 l))) (w
8522760703 l))))))) (w 4261412863 (b (w 6122485471 (b (w 8321465311 l) (w 8321465311 l))) (w 6122485471 (b (w 8321465311 l) (w 8321465311 l))))))) (w 3086442493 (b (w 4261412863 (b
(w 6122485471 (b (w 8321465311 l) (w 8321465311 l))) (w 6122485471 (b l (w 8321465311 l))))) (w 4261412863 (b (w 6122485471 l) (w 6122485471 l))))))) (w 1760559103 (b (w 2147483647
(b (w 4261412863 (b (w 4294148101 (b (w 8321465311 l) (w 8321465311 l))) (w 4294148101 (b (w 8321465311 l) (w 8321465311 l))))) (w 4261412863 (b (w 4294148101 (b (w 8321465311 l)
(w 8321465311 l))) (w 4294148101 (b (w 8321465311 l) (w 8321465311 l))))))) (w 2147483647 (b (w 3086984191 (b (w 4261412863 (b (w 6122485471 (b (w 8321465311 l) (w 8321465311 l)))
(w 6122485471 (b (w 8321465311 l) (w 8321465311 l))))) (w 4261412863 (b (w 4294148101 (b (w 6122485471 (b (w 8321465311 l) (w 8321465311 l))) (w 6122485471 (b (w 8321465311 l) (w
7040946943 l))))) (w 4294148101 (b (w 6122485471 (b l (w 8321465311 l))) (w 6122485471 (b (w 8321465311 l) (w 7040946943 l))))))))) (w 3086984191 (b (w 4261412863 (b (w 6122485471
l) (w 6122485471 l))) (w 4261412863 (b (w 4294148101 (b (w 6122485471 l) (w 6122485471 l))) (w 4294148101 (b (w 6122485471 l) (w 6122485471 l))))))))))))))))) (w 303792127 (b (d (d
(w 1543221247 (b (w 2147483647 (b (w 3086442493 (b (d l) (d l))) (w 3086442493 (b (d l) (d l))))) (w 2147483647 (b (w 3086984191 (b (d l) (w 4294148101 (b (d l) (d l))))) (w
3086984191 (b (d l) (w 4294148101 l))))))))) (d (d (w 1543221247 (b (w 2064113473 (b (w 2147483647 (b (w 3086442493 l) (w 3086442493 l))) (w 2147483647 (b (w 3086442493 l) (w
3086442493 l))))) (w 1760559103 (b (w 2064113473 (b (w 2147483647 (b (w 4294148101 l) (w 4294148101 l))) (w 2147483647 (b (w 4261412863 l) (w 4261412863 l))))) (w 2064113473 (b (w
2147483647 (b (w 3086984191 l) (w 3086984191 l))) (w 2147483647 (b (w 3086984191 l) (w 3086984191 l))))))))))))))))))))))))))))))))))) (w 12058531 (b (d (w 32505727 (b (w 33548287
(b u (w 38273023 (b u (w 66572383 (b (d (d (d (d (d (w 2147483647 (b (d (w 6122485471 (b (d (d l)) (d (d l))))) (d (w 6122485471 (b (d l) (d l))))))))))) (d (w 153064063 (b (d (d
(d (w 1224512503 (b (w 2147483647 l) (w 2147483647 l)))))) (w 303792127 (b (d (d l)) (d (d l))))))))))))) (w 33548287 (b (w 38273023 (b u (d (d (w 303792127 (b (d (d l)) (d (d
l)))))))) (w 38273023 (b (w 66572383 (b (d (d (d (d (d (w 2147483647 (b (d l) (d l)))))))) (d (d (d (d l)))))) (w 66572383 (b (d (d (d l))) (d (w 153064063 (b (d (d l)) (w
303792127 (b (d l) (d l))))))))))))))) (d (w 32505727 (b (w 33292033 (b (w 33548287 (b (w 38273023 (b (d (d (d (d (d l))))) (d (d (d (d l)))))) (w 38273023 (b (d (d (d (d l)))) (d
(w 153064063 (b (d l) (d l)))))))) (w 33548287 (b (w 38273023 (b (w 67108351 (b (d (d (d (w 536866807 (b (d l) (d l)))))) (d (d (d l))))) (w 67108351 (b (d (d (w 303792127 (b (w
536866807 l) (w 536866807 l))))) (d (d l)))))) (w 38273023 (b (w 66572383 (b (w 67108351 (b (d (d (d l))) (d (d (d l))))) (w 67108351 (b (d (d (d l))) (d (d l)))))) (w 66572383 (b
(w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (d (w 153064063 (b (d l) (w 303792127 l)))) (d (w 153064063 (b (d l) (w 303792127 l)))))))))))))) (w 33292033 (b (w 33548287 (b
(w 38273023 (b (d (d (d (d l)))) (d (d (d l))))) (w 38273023 (b (d (d (d l))) (d (w 153064063 (b l (d l)))))))) (w 33548287 (b (w 38273023 (b (w 67108351 (b (d (d (d l))) (d (d
l)))) (w 67108351 (b (d (d l)) (d (d l)))))) (w 38273023 (b (w 66572383 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (d (d l)) (d (d l)))))) (w 66572383 (b (w 67108351 (b
(d (d l)) (d (d l)))) (w 67108351 (b (d (w 153064063 (b l (w 303792127 l)))) (d (w 153064063 l))))))))))))))))))))))) (w 2991103 (b (w 4194271 (b u (w 8126431 (b (d (b u (w
23928823 (b (w 33548287 (b u (w 38273023 (b u (w 65011447 (b u (w 67108351 (b u (d (w 153064063 (b (w 260045791 (b (d (d (w 1224512503 (b (w 1341904897 (b (w 2147483647 (b (d (w
8321465311 (b (d (b (d (w 42940956703 (b (d l) (d l)))) (d (w 42940956703 (b (w 66571722487 l) (w 66571722487 l)))))) (d (d l))))) (d (w 8321465311 (b (d l) (d l)))))) (w
2147483647 (b (d (w 8321465311 (b (d l) (d l)))) (d (w 8321465311 (b (d l) (d l)))))))) (w 1341904897 (b (w 2147483647 (b (d (w 8321465311 (b (d l) (d l)))) (d (w 8321465311 l))))
(w 2147483647 (b (d (w 8321465311 l)) (d (w 8321465311 l)))))))))) (d (d (w 1224512503 (b (w 1341904897 (b (w 2147483647 (b (d l) (d l))) (w 2147483647 (b (d l) (d l))))) (w
1341904897 (b (w 2147483647 (b (d l) (d l))) (w 2147483647 (b (d l) (d l))))))))))) (w 260045791 (b (d (d (w 1341904897 (b (w 2147483647 l) (w 2147483647 l))))) (d (d (w 1341904897
l)))))))))))))))) (w 33548287 (b (w 38273023 (b u (w 65011447 (b (w 67108351 (b u (d (d (w 436701037 (b (d (b (w 1341904897 (b (w 2080366303 (b (w 2147483647 (b (d l) (d l))) (w
2147483647 (b (d l) (d l))))) (w 2080366303 (b (w 2147483647 (b (d l) (d l))) (w 2147483647 (b (d l) (d l))))))) (w 1341904897 (b (w 2080366303 l) (w 2080366303 l))))) (d (w
1341904897 (b (w 2080366303 l) (w 2080366303 l)))))))))) (w 67108351 (b (d (w 260045791 (b (w 436701037 (b (w 536866807 (b (w 873402073 (b (d (w 2147483647 (b (d (w 8321465311 (b
(d (b (d (d (d l))) (d (d (w 66571722487 (b (d l) (d l))))))) (d (d (d l)))))) (d (w 8321465311 (b (d (b (d l) (d l))) (d (d l)))))))) (d (w 2147483647 (b (d (w 8321465311 (b (w
13974433183 l) (w 13974433183 l)))) (d (w 8321465311 l))))))) (w 873402073 (b (d (w 2147483647 (b (d (w 8321465311 l)) (d (w 8321465311 l))))) (d (w 2147483647 (b (d (w 8321465311
l)) (d l)))))))) (w 536866807 (b (d (d (w 2147483647 (b (d (w 4898049901 l)) (d l))))) (d (d (w 2147483647 (b (d l) (d l))))))))) (w 436701037 (b (w 536866807 (b (w 873402073 (b (d
(w 2147483647 (b (d l) (d l)))) (d (w 2147483647 (b (d l) (d l)))))) (w 873402073 (b (d (w 2147483647 (b (d l) (d l)))) (d (w 2147483647 l)))))) (w 536866807 (b (d (d l)) (d (d
l))))))))) (d (w 260045791 (b (w 436701037 (b (d l) (d l))) (w 436701037 (b (d l) (d l)))))))))))) (w 38273023 (b (w 65011447 (b (w 67108351 (b u (d (d (d (d (w 1341904897 l)))))))
(w 67108351 (b (d (w 260045791 (b (d (w 536866807 (b (d (d l)) (d (d l))))) (d (w 536866807 (b (d (d l)) (d (d l)))))))) (d (w 260045791 (b (d (d l)) (d (d l))))))))) (w 65011447
(b (w 67108351 (b (d (w 153064063 (b (d (w 536866807 (b (d l) (d l)))) (d (w 436701037 (b (w 536866807 (b (w 873402073 l) (w 873402073 l))) (w 536866807 (b (d l) (d l))))))))) (d
(w 153064063 (b (d (d l)) (d (w 436701037 l))))))) (w 67108351 (b (d (w 153064063 (b (w 260045791 (b (d l) (d l))) (w 260045791 (b (w 436701037 (b l (w 536866807 l))) (w 436701037
l)))))) (d (w 153064063 (b (w 260045791 (b (d l) (d l))) (w 260045791 (b (w 436701037 l) (w 436701037 l)))))))))))))))))) (d (w 23928823 (b (w 32505727 (b (w 33548287 (b (w
38273023 (b (w 67108351 (b (d (d (d l))) (d (d (d l))))) (w 67108351 (b (d (d l)) (d (d l)))))) (w 38273023 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (d (w 153064063
(b (d l) (d l)))) (d (w 153064063 l)))))))) (w 33548287 (b (w 38273023 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (d (d l)) (d (d l)))))) (w 38273023 (b (w 67108351 (b
(d (d l)) (d (d l)))) (w 67108351 (b (d l) (d l))))))))) (w 32505727 (b (w 33548287 (b (w 38273023 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (d (d l)) (d (d l)))))) (w
38273023 (b (w 67108351 (b (d (d l)) (d l))) (w 67108351 (b (d l) (d l))))))) (w 33548287 (b (w 38273023 (b (w 67108351 (b (d (d l)) (d l))) (w 67108351 (b (d l) (d l))))) (w
38273023 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l)))))))))))))))) (w 4194271 (b (w 5200903 (b (w 8126431 (b u (d (d (w 32505727 (b (w 33548287 (b (w 33554167 (b u
(w 38273023 (b u (d (d (d (d (d l))))))))) (w 33554167 (b (w 38273023 (b u (d (w 153064063 (b (d (d (w 1073733343 l))) (d (d (w 1073733343 l)))))))) (w 38273023 (b (d (d (d (d (d
l))))) (d (w 153064063 (b (d (d l)) (d (d l))))))))))) (w 33548287 (b (w 33554167 (b (w 38273023 (b u (d (d (d (d (w 1073733343 l))))))) (w 38273023 (b (d (d (d (d (d l))))) (d (d
(d (d l)))))))) (w 33554167 (b (w 38273023 (b (d (d (d (d (w 1073733343 l))))) (d (w 153064063 (b (d (d l)) (d (d l))))))) (w 38273023 (b (d (d (d l))) (d (w 153064063 (b (d l) (d
l)))))))))))))))) (w 7535167 (b (w 8126431 (b (w 15070333 (b u (w 16252861 (b u (d (w 33548287 (b u (w 33554167 (b u (w 38273023 (b u (w 65011447 (b (w 66572383 (b u (d (w
153064063 (b u (w 303792127 (b u (d (d (w 2080366303 (b (w 2147483647 (b (w 4261412863 (b (d (d l)) (d (w 17042530303 l)))) (w 4261412863 (b (d (d l)) (d l))))) (w 2147483647 (b (w
4261412863 (b (d (d l)) (d (w 17042530303 l)))) (w 4261412863 (b (d l) (d l)))))))))))))))) (w 66572383 (b (d (w 260045791 (b u (d (d (d (w 2147483647 (b (d (d l)) (d (d
l)))))))))) (d (w 153064063 (b (w 260045791 (b (d (d (w 1224512503 (b (w 2147483647 l) (w 2147483647 l))))) (d (d (w 1224512503 (b (w 2064113473 l) (w 2064113473 l))))))) (w
260045791 (b (w 303792127 (b (d (d (w 2147483647 l))) (d (d l)))) (w 303792127 (b (d (d l)) (d (d l)))))))))))))))))))))))) (w 15070333 (b (d (w 32505727 (b (w 33548287 (b (w
33554167 (b u (w 38273023 (b u (d (d (w 303792127 (b (d (d (w 2147483647 l))) (d (d l)))))))))) (w 33554167 (b (w 38273023 (b u (w 66572383 (b u (d (w 153064063 (b (d (d (w
1073733343 (b (w 1224512503 (b (w 2147483647 (b (w 4261412863 l) (w 4261412863 l))) (w 2147483647 (b (w 4261412863 l) (w 4261412863 l))))) (w 1224512503 (b (w 2147483647 l) (w
2147483647 l))))))) (w 303792127 (b (d (w 1073733343 (b (d l) (d l)))) (d (w 1073733343 (b (d l) (d l))))))))))))) (w 38273023 (b (w 66572383 (b (d (d (d (d (d (w 2147483647 (b (d
(d l)) (d (d l))))))))) (d (d (d (d l)))))) (w 66572383 (b (d (d (d l))) (d (w 153064063 (b (d (d l)) (w 303792127 (b (d l) (d l)))))))))))))) (w 33548287 (b (w 33554167 (b (w
38273023 (b u (d (d (w 303792127 (b (d (w 1073733343 (b (d l) (d l)))) (d (w 1073733343 l)))))))) (w 38273023 (b (d (d (d (d (d l))))) (d (d (w 303792127 (b (d l) (d l))))))))) (w
33554167 (b (w 38273023 (b (w 66572383 (b (d (d (d (d (w 1073733343 (b (d (w 2147483647 (b (d (d l)) (d (d l))))) (d (w 2147483647 (b (d (d l)) (d l)))))))))) (d (d (d (d l))))))
(w 66572383 (b (d (d (d l))) (d (w 153064063 (b (d (d l)) (w 303792127 (b (d l) (d l)))))))))) (w 38273023 (b (w 66572383 (b (d (d (d l))) (d (d (d l))))) (w 66572383 (b (d (d l))
(d (w 153064063 (b (d l) (w 303792127 l))))))))))))))) (d (w 32505727 (b (w 33548287 (b (w 33554167 (b (w 38273023 (b (d (d (d (d (w 1073733343 l))))) (d (d (w 303792127 (b l (d
l))))))) (w 38273023 (b (d (d (d l))) (d (d (w 303792127 l))))))) (w 33554167 (b (w 38273023 (b (w 66572383 (b (d (d (d l))) (d (d (d l))))) (w 66572383 (b (d (d l)) (d (w
153064063 (b (d l) (w 303792127 l)))))))) (w 38273023 (b (w 66572383 (b (d (d l)) (d (d l)))) (w 66572383 (b (d (d l)) (d (w 153064063 l)))))))))) (w 33548287 (b (w 33554167 (b (w
38273023 (b (d (d (d l))) (d (d (w 303792127 l))))) (w 38273023 (b (d (d (d l))) (d (d l)))))) (w 33554167 (b (w 38273023 (b (w 66572383 (b (d (d l)) (d (d l)))) (w 66572383 (b (d
(d l)) (d (w 153064063 l)))))) (w 38273023 (b (w 66572383 (b (d (d l)) (d (d l)))) (w 66572383 (b (d l) (d l)))))))))))))))) (w 8126431 (b (d (b (d (w 33548287 (b (w 33554167 (b (w
34379203 (b (d (d (d (d (w 1073733343 (b u (d (w 2147483647 (b u (w 4261412863 (b (d (d (d (d (d (d l)))))) (w 8522758417 (b (d (d (d l))) (d (d (d l)))))))))))))))) (w 38273023 (b
(d (d (d (d (w 1073733343 (b (w 1929003007 (b (w 2147483647 (b (w 3858006013 (b (w 4261412863 (b (d (d (d l))) (d (d l)))) (w 4261412863 (b (d (d l)) (d (d l)))))) (w 3858006013 (b
(w 4261412863 (b (d (d l)) (d (d l)))) (w 4261412863 (b (d (d l)) (d (d l)))))))) (w 2147483647 (b (w 4261412863 (b (d (d l)) (d (d l)))) (w 4261412863 (b (d (d l)) (d l))))))) (w
1929003007 (b (w 2147483647 (b (w 3858006013 (b (w 4261412863 (b (d (d l)) (w 8522758417 (b l (d l))))) (w 4261412863 (b (d (d l)) (w 8522758417 l))))) (w 3858006013 (b (w
4261412863 (b (d l) (w 8522758417 l))) (w 4261412863 (b (d l) (w 8522758417 l))))))) (w 2147483647 (b (w 3086983363 (b (w 4261412863 (b (d l) (d l))) (w 4261412863 (b (d l) (w
8522758417 l))))) (w 3086983363 (b (w 4261412863 (b (d l) (d l))) (w 4261412863 (b (d l) (w 8522758417 l))))))))))))))) (d (d (w 303792127 (b (d (w 1073733343 l)) (d (w 1073733343
l)))))))))) (w 34379203 (b (d (d (d (d l)))) (w 38273023 (b (d (d (d (d l)))) (d (d (w 303792127 (b l (d l))))))))))) (w 33554167 (b (w 34379203 (b (w 66572383 (b (d (d (d (d l))))
(d (d (d l))))) (w 38273023 (b (w 66572383 (b (d (d (d (d l)))) (d (d (d (d l)))))) (w 66572383 (b (d (d (d l))) (d (w 153064063 (b (d l) (w 303792127 (b l (d l)))))))))))) (w
34379203 (b (w 66572383 (b (d (d (d l))) (d (d l)))) (w 38273023 (b (w 66572383 (b (d (d (d l))) (d (d (d l))))) (w 66572383 (b (d (d l)) (d (w 153064063 (b (d l) (w 303792127
l))))))))))))))) (d (w 33548287 (b (w 33554167 (b (w 34379203 (b (w 65011447 (b (d (d (d l))) (d (d l)))) (w 38273023 (b (w 65011447 (b (d (d (d l))) (d (d (w 260045791 (b (d l) (d
l))))))) (w 65011447 (b (d (d l)) (d (d l)))))))) (w 34379203 (b (w 65011447 (b (d (d l)) (d (d l)))) (w 38273023 (b (w 65011447 (b (d (d l)) (d (d l)))) (w 65011447 (b (d (d l))
(d (d l)))))))))) (w 33554167 (b (w 34379203 (b (w 65011447 (b (w 66572383 (b (d (d l)) (d (d l)))) (w 66572383 (b (d (w 260045791 l)) (d (w 260045791 l)))))) (w 38273023 (b (w
65011447 (b (w 66572383 (b (d (d l)) (d (d l)))) (w 66572383 (b (d (w 260045791 l)) (d (w 260045791 l)))))) (w 65011447 (b (w 66572383 (b (d (d l)) (d (w 153064063 (b (d l) (w
303792127 l)))))) (w 66572383 (b (d (w 260045791 l)) (d (w 153064063 l)))))))))) (w 34379203 (b (w 65011447 (b (w 66572383 (b (d l) (d l))) (w 66572383 (b (d l) (d l))))) (w
38273023 (b (w 65011447 (b (w 66572383 (b (d (d l)) (d (d l)))) (w 66572383 (b (d (w 260045791 l)) (d (w 260045791 l)))))) (w 65011447 (b (w 66572383 (b (d (d l)) (d (w 153064063
l)))) (w 66572383 (b (d l) (d l)))))))))))))))) (d (d (w 32505727 (b (w 33548287 (b (w 33554167 (b (w 34379203 (b (d (d l)) (w 38273023 (b (d (d l)) (d (d l)))))) (w 34379203 (b (d
(d l)) (w 38273023 (b (d (d l)) (d (d l)))))))) (w 33554167 (b (w 34379203 (b (w 66572383 (b (d l) (d l))) (w 38273023 (b (w 66572383 (b (d l) (d l))) (w 66572383 (b (d l) (d
l))))))) (w 34379203 (b (w 66572383 l) (w 38273023 (b (w 66572383 (b (d l) (d l))) (w 66572383 (b (d l) (d l))))))))))) (w 33548287 (b (w 33554167 (b (w 34379203 (b (d (d l)) (w
38273023 (b (d (d l)) (d (d l)))))) (w 34379203 (b (d l) (w 38273023 (b (d (d l)) (d l))))))) (w 33554167 (b (w 34379203 (b (w 66572383 l) (w 38273023 (b (w 66572383 (b (d l) (d
l))) (w 66572383 (b (d l) (d l))))))) (w 34379203 (b (w 66572383 l) (w 38273023 (b (w 66572383 (b (d l) (d l))) (w 66572383 l))))))))))))))))))) (w 5200903 (b (w 8126431 (b (w
12058531 (b (w 16252861 (b (d (w 33548287 (b (w 38273023 (b u (d (d (d (d (d l))))))) (w 38273023 (b (d (d (d (d l)))) (d (w 153064063 (b (d l) (d l))))))))) (d (w 33548287 (b (w
38273023 (b (w 65011447 (b (d (d (d l))) (d (d l)))) (w 65011447 (b (d (d l)) (d (d l)))))) (w 38273023 (b (w 65011447 (b (d (d l)) (d (d l)))) (w 65011447 (b (d (w 153064063 l))
(d l)))))))))) (w 16252861 (b (d (w 33548287 (b (w 38273023 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (d (d l)) (d (d l)))))) (w 38273023 (b (w 67108351 (b (d (d l))
(d (d l)))) (w 67108351 (b (d l) (d l)))))))) (d (w 33548287 (b (w 38273023 (b (w 65011447 (b (w 67108351 (b (d (d l)) (d l))) (w 67108351 (b (d l) (d l))))) (w 65011447 (b (w
67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))))) (w 38273023 (b (w 65011447 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))) (w 65011447 (b (w 67108351 (b
(d l) (d l))) (w 67108351 (b (d l) (d l)))))))))))))) (w 12058531 (b (d (w 32505727 (b (w 33548287 (b (w 38273023 (b (d (d l)) (d (d l)))) (w 38273023 (b (d (d l)) (d l))))) (w
33548287 (b (w 38273023 (b (d (d l)) (d l))) (w 38273023 (b (d l) (d l)))))))) (d (w 32505727 (b (w 33548287 (b (w 38273023 (b (w 67108351 (b (d l) (d l))) (w 67108351 l))) (w
38273023 (b (w 67108351 l) (w 67108351 l))))) (w 33548287 (b (w 38273023 (b (w 67108351 l) (w 67108351 l))) (w 38273023 (b (w 67108351 l) (w 67108351 l)))))))))))) (w 7535167 (b (w
8126431 (b (w 15070333 (b (w 16252861 (b (d (w 33292033 (b (w 33548287 (b (w 38273023 (b (d (d (d (d l)))) (d (d (d l))))) (w 38273023 (b (d (d (d l))) (d (w 153064063 l)))))) (w
33548287 (b (w 38273023 (b (w 67108351 (b (d (d (d l))) (d (d l)))) (w 67108351 (b (d (d l)) (d (d l)))))) (w 38273023 (b (w 66572383 (b (w 67108351 (b (d (d l)) (d (d l)))) (w
67108351 (b (d (d l)) (d (d l)))))) (w 66572383 (b (w 67108351 (b (d (d l)) (d l))) (w 67108351 (b (d (w 153064063 l)) (d l)))))))))))) (d (w 33292033 (b (w 33548287 (b (w 38273023
(b (w 65011447 (b (d (d l)) (d (d l)))) (w 65011447 (b (d l) (d l))))) (w 38273023 (b (w 65011447 (b (d l) (d l))) (w 65011447 (b (d l) (d l))))))) (w 33548287 (b (w 38273023 (b (w
65011447 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (d (w 260045791 l)) (d l))))) (w 65011447 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))))) (w
38273023 (b (w 65011447 (b (w 66572383 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))) (w 66572383 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l)))))))
(w 65011447 (b (w 66572383 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))) (w 66572383 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l)))))))))))))))) (w
16252861 (b (d (w 33292033 (b (w 33548287 (b (w 38273023 (b (d (d l)) (d (d l)))) (w 38273023 (b (d (d l)) (d (w 153064063 l)))))) (w 33548287 (b (w 38273023 (b (w 67108351 (b (d
l) (d l))) (w 67108351 (b (d l) (d l))))) (w 38273023 (b (w 66572383 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))) (w 66572383 (b (w 67108351 (b (d l) (d l))) (w
67108351 (b (d l) (d l)))))))))))) (d (w 33292033 (b (w 33548287 (b (w 38273023 (b (w 65011447 (b (d l) (d l))) (w 65011447 (b (d l) (d l))))) (w 38273023 (b (w 65011447 (b (d l)
(d l))) (w 65011447 l))))) (w 33548287 (b (w 38273023 (b (w 65011447 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))) (w 65011447 (b (w 67108351 (b (d l) (d l))) (w
67108351 (b (d l) (d l))))))) (w 38273023 (b (w 65011447 (b (w 66572383 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))) (w 66572383 (b l (w 67108351 (b (d l) (d
l))))))) (w 65011447 l)))))))))))) (w 15070333 (b (d (w 32505727 (b (w 33292033 (b (w 33548287 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 33548287 (b (w
38273023 (b (w 67108351 (b (d l) (d l))) (w 67108351 l))) (w 38273023 (b (w 66572383 l) (w 66572383 l))))))) (w 33292033 (b (w 33548287 (b (w 38273023 (b (d l) (d l))) (w 38273023
(b (d l) (d l))))) (w 33548287 (b (w 38273023 (b (w 67108351 l) (w 67108351 l))) (w 38273023 (b (w 66572383 l) (w 66572383 l)))))))))) (d (w 32505727 (b (w 33292033 (b (w 33548287
(b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 33548287 (b (w 38273023 (b (w 67108351 l) (w 67108351 l))) (w 38273023 (b (w 66572383 l) (w 66572383 l))))))) (w
33292033 (b (w 33548287 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 33548287 (b (w 38273023 (b (w 67108351 l) (w 67108351 l))) (w 38273023 (b (w 66572383 l)
(w 66572383 l)))))))))))))) (w 8126431 (b (w 12058531 (b (w 16252861 (b (d (w 33548287 (b (w 38273023 (b (d (d l)) (d l))) (w 38273023 (b (w 66572383 (b (d l) (d l))) (w 66572383
l)))))) (d (w 33548287 (b (w 38273023 (b (w 65011447 l) (w 65011447 l))) (w 38273023 (b (w 65011447 l) (w 65011447 l)))))))) (w 16252861 (b (d (w 33292033 (b (w 33548287 (b (w
34379203 (b (d l) (w 38273023 (b (d l) (d l))))) (w 34379203 (b (d l) (w 38273023 (b (d l) (d l))))))) (w 33548287 (b (w 34379203 (b (w 67108351 l) (w 38273023 (b (w 67108351 l) (w
67108351 l))))) (w 34379203 (b (w 66572383 l) (w 38273023 (b (w 66572383 l) (w 66572383 l)))))))))) (d (w 33292033 (b (w 33548287 (b (w 34379203 (b (w 65011447 l) (w 38273023 (b (w
65011447 l) (w 65011447 l))))) (w 34379203 (b (w 65011447 l) (w 38273023 (b (w 65011447 l) (w 65011447 l))))))) (w 33548287 (b (w 34379203 (b (w 65011447 l) (w 38273023 (b (w
65011447 l) (w 65011447 l))))) (w 34379203 (b (w 65011447 l) (w 38273023 (b (w 65011447 l) (w 65011447 l)))))))))))))) (w 12058531 (b (d (w 32505727 (b (w 33548287 (b (w 38273023
(b (d l) (d l))) (w 38273023 (b (w 66572383 l) (w 66572383 l))))) (w 33548287 (b (w 38273023 (b (d l) (d l))) (w 38273023 l)))))) (d (w 32505727 (b (w 33292033 (b (w 33548287 (b (w
34379203 (b l (w 38273023 l))) (w 34379203 (b l (w 38273023 l))))) (w 33548287 (b (w 34379203 (b l (w 38273023 (b (w 67108351 l) (w 67108351 l))))) (w 34379203 (b l (w 38273023
l))))))) (w 33292033 (b l (w 33548287 (b (w 34379203 (b l (w 38273023 l))) (w 34379203 (b l (w 38273023 l)))))))))))))))))))))))))))))))))) (w 362203 (b (w 524287 (b u (d (d (w
2620927 (b (w 4194271 (b (d (d l)) (d (d l)))) (w 4194271 (b (d (d l)) (d l))))))))) (w 429823 (b (w 524287 (b (d (b u (d (w 2620927 (b u (w 3438583 (b u (w 4194271 (b u (w 5200903
(b (w 8126401 (b u (w 16249951 (b u (w 16777183 (b u (w 32505793 (b u (w 33548287 (b u (d (w 67108351 (b (d (w 260046847 (b (d (w 536866807 (b (d (d (w 2147483647 (b (d (d l)) (d
(d l)))))) (d (d (w 2147483647 (b (d l) (d l)))))))) (d (w 536866807 (b (d (w 1289823943 (b (w 2147483647 (b (d l) (d l))) (w 2147483647 (b (d l) (d l)))))) (d (w 1289823943 (b (w
2147483647 l) (w 2147483647 l)))))))))) (d (w 260046847 (b (d (d l)) (d (d l)))))))))))))))))) (w 8126401 (b (d (b (w 16777183 (b u (w 33548287 (b (d (d (d (d (d (d (w 2147483647
(b (w 4261412863 (b (d (d (d l))) (w 6987202687 (b (d (d l)) (d (d l)))))) (w 4261412863 (b (d (d l)) (w 6987202687 (b (d l) (d l))))))))))))) (w 66572383 (b (d (d (d (d l)))) (d
(d (d l))))))))) (w 16777183 (b (w 33548287 (b (d (d (d (d (d (w 2064105853 (b (w 2147483647 (b (d (d l)) (d (d l)))) (w 2147483647 (b (w 4261412863 (b (d l) (w 6987202687 l))) (w
4261412863 (b (d l) (w 6987202687 l)))))))))))) (w 66572383 (b (d (d (d (d l)))) (d (d (d l))))))) (w 33548287 (b (d (d (d l))) (w 66572383 (b (d (d l)) (d (d l)))))))))) (w
16249951 (b (w 16777183 (b (w 33292033 (b (d (d (d l))) (d (w 67108351 (b (d (d l)) (d (d l))))))) (w 33292033 (b (d (d l)) (d (w 67108351 (b (d l) (d l)))))))) (w 16777183 (b (w
20312191 (b (w 33292033 (b (w 33548287 (b (d (d (d (d l)))) (d (d (d l))))) (w 33548287 (b (d (w 67108351 (b (d (d l)) (d (d l))))) (w 66572383 (b (w 67108351 (b (d (d l)) (d (d
l)))) (w 67108351 (b (d (d l)) (d (d l)))))))))) (w 32251903 (b (w 33548287 (b (d (w 67108351 (b (d (d l)) (d (d l))))) (d (w 67108351 (b (d (d l)) (d l)))))) (w 33292033 (b (w
33548287 (b (d (d (w 260046847 l))) (d (d l)))) (w 33548287 (b (d (w 67108351 (b (d (w 260046847 l)) (d (w 260046847 l))))) (w 66572383 (b (w 67108351 (b (d l) (d l))) (w 67108351
(b (d l) (d l))))))))))))) (w 20312191 (b (w 33292033 (b (w 33548287 (b (d (d l)) (d (d l)))) (w 33548287 (b (d (w 67108351 (b (d l) (d l)))) (w 66572383 (b (w 67108351 (b (d l) (d
l))) (w 67108351 (b (d l) (d l))))))))) (w 32251903 (b (w 33548287 (b (d (w 67108351 (b (d l) (d l)))) (d (w 67108351 (b (d l) (d l)))))) (w 32505793 (b (w 33292033 (b (w 33548287
(b (d (d l)) (d (d l)))) (w 33548287 (b (d (w 67108351 (b (d l) (d l)))) (w 66572383 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))))))) (w 33292033 (b (w 33548287
(b (d (d l)) (d (d l)))) (w 33548287 (b (d (w 67108351 (b (d l) (d l)))) (w 66572383 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l)))))))))))))))))))))))))))))))) (d (d
(w 2620927 (b (w 3438583 (b (w 4194271 (b (d (w 16249951 l)) (w 8126401 (b (d l) (w 16249951 l))))) (w 4194271 (b (d (w 16249951 l)) (w 8126401 (b (d l) (w 16249951 l))))))) (w
3438583 (b (w 4194271 (b (w 5200903 (b (d l) (d l))) (w 5200903 (b (w 8126401 (b l (w 16249951 l))) (w 8126401 (b (d l) (w 16249951 l))))))) (w 4194271 (b (w 5200903 (b (d l) (d
l))) (w 5200903 (b (w 8126401 l) (w 8126401 l))))))))))))) (w 470947 (b (w 524287 (b (w 574801 (b u (w 1048573 (b u (d (w 4194271 (b (d (w 16249951 (b (w 16777183 (b (w 33554167 (b
(w 38273023 (b (d (d (d (d (w 1073733343 (b (w 1913928607 (b (w 2147483647 (b (d (w 8319974911 (b (d l) (d l)))) (d (w 8319974911 l)))) (w 2147483647 (b (w 4261412863 (b (w
8319974911 (b (d l) (d l))) (w 8319974911 (b (d l) (d l))))) (w 4261412863 (b (w 8319974911 l) (w 8319974911 l))))))) (w 1913928607 (b (w 2147483647 (b (d (w 8319974911 l)) (d (w
8319974911 l)))) (w 2147483647 (b (w 4261412863 (b (w 8319974911 l) (w 8319974911 l))) (w 4261412863 (b (w 8319974911 l) (w 8319974911 l))))))))))))) (d (d (w 275033047 (b (d l) (w
303792127 (b (d l) (d l))))))))) (w 38273023 (b (d (d (d (d l)))) (d (d (w 275033047 l))))))) (w 33554167 (b (w 38273023 (b (d (d (d l))) (d (d (w 275033047 l))))) (w 38273023 (b
(d (d (d l))) (d (d l)))))))) (w 16777183 (b (w 29198713 (b (w 33548287 (b (w 33554167 (b (w 38273023 (b (d (d (d (d (w 1073733343 (b (d (w 2147483647 (b u (w 3737435263 (b u (w
4261412863 (b u (d (d (d (d (w 118663569631 (b (d l) (d l)))))))))))))) (d (w 2147483647 (b (w 3737435263 (b (w 4261412863 (b (d (d (d (d (d (d (d l))))))) (w 8522758417 (b (d (d
(d (d l)))) (d (d (d l))))))) (w 4261412863 (b (d (d (d (d l)))) (w 8522758417 (b (d (d (d l))) (d (d l)))))))) (w 3737435263 (b (w 4261412863 (b (d (d (d l))) (w 8522758417 (b (d
(d l)) (d (d l)))))) (w 4261412863 (b (d (d (d l))) (w 8522758417 (b (d l) (d l)))))))))))))))) (d (d (w 303792127 (b (d l) (d l))))))) (w 38273023 (b (d (d (d (d l)))) (d (d (w
303792127 l))))))) (w 33554167 (b (w 38273023 (b (w 66572383 (b (d (d (d (d l)))) (d (d (d l))))) (w 66572383 (b (d (d (d l))) (d (w 153064063 (b (d l) (w 303792127 l)))))))) (w
38273023 (b (w 66572383 (b (d (d (d l))) (d (d l)))) (w 66572383 (b (d (d l)) (d (w 153064063 (b (d l) (w 303792127 l)))))))))))) (w 32251903 (b (w 33548287 (b (w 33554167 (b (w
38273023 (b (d (d (d (d (w 1073733343 (b (d (w 2147483647 (b (d (d l)) (d (d l))))) (d (w 2147483647 (b (d (d l)) (d l)))))))))) (d (d (w 275033047 (b (d l) (d l))))))) (w 38273023
(b (d (d (d (d l)))) (d (d (w 275033047 l))))))) (w 33554167 (b (w 38273023 (b (d (d (d (d l)))) (d (w 153064063 (b (d l) (w 275033047 l)))))) (w 38273023 (b (d (d (d l))) (d (w
153064063 (b (d l) (w 275033047 l)))))))))) (w 33548287 (b (w 33554167 (b (w 38273023 (b (d (d (w 260046847 (b (d (d l)) (d l))))) (d (d (w 260046847 (b (w 275033047 (b (d l) (w
303792127 (b l (d l))))) (w 275033047 (b (d l) (w 303792127 l))))))))) (w 38273023 (b (d (d (w 260046847 (b (d l) (d l))))) (d (d (w 260046847 l))))))) (w 33554167 (b (w 38273023
(b (w 66572383 (b (d (w 260046847 (b (d l) (d l)))) (d (w 260046847 (b (d l) (d l)))))) (w 66572383 (b (d (w 260046847 l)) (d (w 153064063 (b (w 260046847 l) (w 260046847 l))))))))
(w 38273023 (b (w 66572383 (b (d (w 260046847 l)) (d (w 260046847 l)))) (w 66572383 (b (d (w 260046847 l)) (d (w 153064063 l)))))))))))))) (w 29198713 (b (w 33548287 (b (w 33554167
(b (w 38273023 (b (d (d (d l))) (d (d (w 303792127 l))))) (w 38273023 (b (d (d (d l))) (d (d l)))))) (w 33554167 (b (w 38273023 (b (w 66572383 (b (d (d l)) (d (d l)))) (w 66572383
(b (d (d l)) (d (w 153064063 l)))))) (w 38273023 (b (w 66572383 (b (d l) (d l))) (w 66572383 (b (d l) (d l))))))))) (w 32251903 (b (w 33548287 (b (w 33554167 (b (w 38273023 (b (d
(d (d l))) (d (d (w 275033047 l))))) (w 38273023 (b (d (d (d l))) (d (d l)))))) (w 33554167 (b (w 38273023 (b (d (d (d l))) (d (w 153064063 l)))) (w 38273023 (b (d (d l)) (d (w
153064063 l)))))))) (w 32505793 (b (w 33548287 (b (w 33554167 (b (w 38273023 (b (d (d (d l))) (d (d (w 275033047 l))))) (w 38273023 (b (d (d (d l))) (d (d l)))))) (w 33554167 (b (w
38273023 (b (w 66572383 (b (d (d l)) (d (d l)))) (w 66572383 (b (d (d l)) (d (w 153064063 l)))))) (w 38273023 (b (w 66572383 (b (d l) (d l))) (w 66572383 (b (d l) (d l))))))))) (w
33548287 (b (w 33554167 (b (w 38273023 (b (d (d (w 260046847 l))) (d (d l)))) (w 38273023 (b (d (d l)) (d (d l)))))) (w 33554167 (b (w 38273023 (b (w 66572383 (b (d (w 260046847
l)) (d (w 260046847 l)))) (w 66572383 (b (d l) (d l))))) (w 38273023 (b (w 66572383 (b (d l) (d l))) (w 66572383 (b (d l) (d l)))))))))))))))))))) (w 8126401 (b (d (b (w 16777183
(b (w 33548287 (b (w 38273023 (b (d (d l)) (d (d l)))) (w 38273023 (b (w 66572383 (b (d l) (d l))) (w 66572383 (b (d l) (d l))))))) (w 33548287 (b (w 38273023 (b (d (d l)) (d (d
l)))) (w 38273023 (b (w 66572383 (b (d l) (d l))) (w 66572383 (b l (d l))))))))) (w 16777183 (b (w 33548287 (b (w 38273023 (b (d (d l)) (d (d l)))) (w 38273023 (b (w 66572383 (b (d
l) (d l))) (w 66572383 (b l (d l))))))) (w 33548287 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (w 66572383 l) (w 66572383 l))))))))) (w 16249951 (b (w 16777183 (b (w 33292033
(b (w 38273023 (b (d l) (d l))) (w 38273023 (b (w 67108351 l) (w 67108351 l))))) (w 33292033 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (w 67108351 l) (w 67108351 l))))))) (w
16777183 (b (w 29198713 (b (w 33292033 (b (w 33548287 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 33548287 (b (w 38273023 (b (w 67108351 l) (w 67108351 l)))
(w 38273023 (b (w 66572383 l) (w 66572383 l))))))) (w 32251903 (b (w 33548287 (b (w 38273023 (b (w 67108351 l) (w 67108351 l))) (w 38273023 (b (w 67108351 l) (w 67108351 l))))) (w
33292033 (b (w 33548287 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 33548287 (b (w 38273023 (b (w 67108351 l) (w 67108351 l))) (w 38273023 (b (w 66572383 l)
(w 66572383 l))))))))))) (w 29198713 (b (w 33292033 (b (w 33548287 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 33548287 (b (w 38273023 (b (w 67108351 l) (w
67108351 l))) (w 38273023 (b (w 66572383 l) (w 66572383 l))))))) (w 32251903 (b (w 33548287 (b (w 38273023 (b (w 67108351 l) (w 67108351 l))) (w 38273023 (b (w 67108351 l) (w
67108351 l))))) (w 32505793 (b (w 33292033 (b (w 33548287 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 33548287 (b (w 38273023 (b (w 67108351 l) (w 67108351
l))) (w 38273023 (b (w 66572383 l) (w 66572383 l))))))) (w 33292033 (b (w 33548287 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 33548287 (b (w 38273023 (b (w
67108351 l) (w 67108351 l))) (w 38273023 (b (w 66572383 l) (w 66572383 l)))))))))))))))))))))))))) (w 574801 (b (d (b u (d (w 4194271 (b (d (d (w 33548287 (b (w 33554167 (b (d l)
(d l))) (w 33554167 (b (d l) (d l))))))) (d (d (w 33548287 l)))))))) (d (d (w 4194271 (b (d l) (w 8126401 l))))))))) (w 524287 (b (w 574801 (b (w 1048573 (b u (w 1149601 (b u (d (w
2620927 (b (w 4194271 (b (d (d (w 16777183 (b (w 33548287 (b (w 33554167 (b (d (d (d l))) (d (d (d l))))) (w 33554167 (b (d (d (d l))) (d (d l)))))) (w 33548287 (b (w 33554167 (b
(d (d l)) (d (d l)))) (w 33554167 (b (d (d l)) (d (d l)))))))))) (d (w 12058531 (b (w 16777183 (b (w 33548287 (b (d l) (d l))) (w 33548287 (b (d l) (d l))))) (w 16777183 (b (w
33548287 (b (d l) (d l))) (w 33548287 (b (d l) (d l)))))))))) (w 4194271 (b (w 7535167 (b (d (b (w 16777183 (b (w 33548287 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d
l))))) (w 33548287 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))))) (w 16777183 (b (w 33548287 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))) (w
33548287 l))))) (d (w 16777183 (b (w 33548287 l) (w 33548287 l)))))) (w 7535167 (b (d (b (w 16777183 (b (w 33548287 l) (w 33548287 l))) (w 16777183 (b (w 33548287 l) (w 33548287
l))))) (w 12058531 (b (w 16777183 (b (w 33548287 l) (w 33548287 l))) (w 16777183 (b (w 33548287 l) (w 33548287 l)))))))))))))))) (w 730111 (b (w 1048573 (b (d (w 2620927 (b u (w
4194271 (b u (w 5200903 (b (d (d (w 23363551 (b u (w 33548287 (b u (w 38273023 (b (w 67108351 (b u (d (d (w 373816831 (b u (d (d (w 2147477503 (b (w 2147483647 (b u (w 4294148101
(b u (d (d (d (d (w 68718952447 (b (d l) (d l))))))))))) (w 2147483647 (b (w 4294148101 (b u (d (d (d (d (w 68718952447 (b (d l) (d l))))))))) (w 4294148101 (b (d (d (d l))) (d (d
(d l))))))))))))))))) (w 67108351 (b (d (w 153064063 (b (d (w 373816831 (b (w 536866807 (b (d (w 1224512503 (b (w 2147477503 (b u (w 2147483647 (b u (d (d (d (d (d (d (d (d (d
l))))))))))))) (w 2147477503 (b (w 2147483647 (b u (d (d (d (w 19592200063 (b (d (d l)) (d l)))))))) (w 2147483647 (b (d (d (d (w 19592200063 (b (d (d l)) (d (d l))))))) (d (d (d
l)))))))))) (d (w 1224512503 (b (w 2147477503 (b (w 2147483647 (b (d (d (d l))) (d (d (d l))))) (w 2147483647 (b (d (d (d l))) (d (d l)))))) (w 2147477503 (b (w 2147483647 (b (d (d
(d l))) (d (d l)))) (w 2147483647 (b (d (d l)) (d (d l))))))))))) (w 536866807 (b (d (w 1224512503 (b (w 2147477503 (b (w 2147483647 (b (d (d (d l))) (d (d l)))) (w 2147483647 (b
(d (d l)) (d (d l)))))) (w 2147477503 (b (w 2147483647 (b (d (d l)) (d (d l)))) (w 2147483647 (b (d (d l)) (d l)))))))) (d (w 1224512503 (b (w 2147477503 (b (w 2147483647 (b (d (d
l)) (d l))) (w 2147483647 (b (d l) (d l))))) (w 2147477503 (b (w 2147483647 (b (d l) (d l))) (w 2147483647 (b (d l) (d l))))))))))))) (d (w 373816831 (b (w 536866807 (b (w
612366631 (b (d (w 2147483647 (b (d l) (d l)))) (d (w 2147477503 (b (w 2147483647 (b (d l) (d l))) (w 2147483647 (b (d l) (d l)))))))) (w 612366631 (b (d (w 2147483647 l)) (d (w
2147477503 l)))))) (w 426384823 (b (w 536866807 (b (d (d l)) (d (d l)))) (w 536866807 (b (w 612366631 (b (d (w 2147483647 l)) (d (w 2147477503 l)))) (w 612366631 (b (d (w
2147483647 l)) (d (w 2147477503 l)))))))))))))) (d (w 153064063 (b (d (w 373816831 (b (d (w 1224512503 l)) (d l)))) (d (w 373816831 (b (w 612366631 (b (d l) (d l))) (w 426384823 (b
(d l) (w 612366631 l))))))))))))))))))) (d (d (w 23363551 (b (w 33292033 (b (w 33548287 (b (w 38273023 (b (d (d (d l))) (d (d l)))) (w 38273023 (b (d (d l)) (d (w 153064063 l))))))
(w 33548287 (b (w 38273023 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (d (d l)) (d l))))) (w 38273023 (b (w 66572383 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d
l) (d l))))) (w 66572383 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))))))))) (w 33292033 (b (w 33548287 (b (w 38273023 (b (d (d l)) (d (d l)))) (w 38273023 (b (d
(d l)) (d (w 153064063 l)))))) (w 33548287 (b (w 38273023 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))) (w 38273023 (b (w 66572383 (b (w 67108351 (b (d l) (d l)))
(w 67108351 (b (d l) (d l))))) (w 66572383 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l)))))))))))))))))))))) (d (w 2620927 (b (w 4194271 (b (d (d (w 16777183 (b (w
23363551 (b (w 33548287 (b (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 33554167 (b (w 38273023 (b (w 66572383 l) (w 66572383 l))) (w 38273023 (b
(w 66572383 l) (w 66572383 l))))))) (w 33548287 (b (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 (b (d l) (d l))))) (w 33554167 (b (w 38273023 (b (w 66572383 l) (w
66572383 l))) (w 38273023 l))))))) (w 23363551 (b (w 33548287 (b (w 33554167 (b (w 38273023 (b (d l) (d l))) (w 38273023 l))) (w 33554167 (b (w 38273023 l) (w 38273023 l))))) (w
33548287 l))))))) (d (d (w 16777183 (b (w 23363551 (b (w 33292033 l) (w 33292033 l))) (w 23363551 l))))))) (w 4194271 (b (w 5200903 (b (d (w 16777183 (b (w 23363551 (b (w 33548287
l) (w 33548287 l))) (w 23363551 l)))) (d (w 16777183 (b (w 23363551 l) (w 23363551 l)))))) (w 5200903 (b (d (w 16777183 l)) (d (w 16777183 l))))))))))) (w 1048573 (b (d (w 2620927
(b (w 2991103 (b (w 4194271 (b (d (w 16249951 (b (w 23928823 (b (w 33554167 l) (w 33554167 l))) (w 23928823 (b (w 33548287 l) (w 33548287 l)))))) (w 8126401 (b (d (b (w 23928823 l)
(w 23928823 l))) (w 16249951 (b (w 23928823 l) (w 23928823 l))))))) (w 4194271 (b (w 5795263 (b (d (d l)) (d (w 16249951 (b (d l) (w 32251903 l)))))) (w 5795263 (b (d (d l)) (w
8126401 (b (d (b (d l) (d l))) (w 12058531 (b (w 16249951 l) (w 16249951 (b l (w 32251903 l))))))))))))) (w 2991103 (b (w 4194271 (b (d (w 16249951 (b (w 23928823 l) (w 20312191
l)))) (w 8126401 (b (d l) (w 16249951 l))))) (w 4194271 (b (w 5200903 (b (d (w 16249951 l)) (w 5795263 (b (d (d l)) (w 7535167 (b (d l) (d l))))))) (w 5200903 (b (w 8126401 (b (d
l) (w 12058531 (b (w 16249951 l) (w 16249951 l))))) (w 5795263 (b (d l) (w 7535167 (b (w 8126401 (b (w 15070333 l) (w 15070333 l))) (w 8126401 (b (d l) (w 12058531 (b l (w 16249951
l)))))))))))))))))) (d (w 2620927 (b (w 2991103 (b (w 4194271 (b (d (w 16249951 l)) (w 8126401 (b (d l) (w 16249951 l))))) (w 4194271 (b (w 5795263 (b (d l) (d l))) (w 5795263 (b
(d l) (w 8126401 (b (d l) (w 12058531 l))))))))) (w 2991103 (b (w 4194271 (b (d (w 16249951 l)) (w 8126401 (b l (w 16249951 l))))) (w 4194271 (b (w 5200903 (b (d l) (w 5795263 (b
(d l) (w 7535167 (b (d l) (d l))))))) (w 5200903 (b (w 8126401 l) (w 5795263 (b (d l) (w 7535167 (b l (w 8126401 l)))))))))))))))))))) (w 574801 (b (d (b (d (w 2620927 (b (w
4194271 (b (d (w 9196807 (b (d l) (d l)))) (d (w 9196807 (b (w 12058531 l) (w 12058531 l)))))) (w 4194271 (b (w 7535167 (b (w 9196807 l) (w 9196807 l))) (w 7535167 (b l (w 9196807
l)))))))) (d (w 2620927 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (w 7535167 l) (w 7535167 l)))))))) (w 730111 (b (d (w 2620927 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (w
5200903 (b (d l) (d l))) (w 5200903 l)))))) (d (w 2620927 (b (w 2991103 (b (w 4194271 (b (d l) (w 8126401 l))) (w 4194271 (b (w 5795263 l) (w 5795263 l))))) (w 2991103 (b (w
4194271 l) (w 4194271 l)))))))))))))))))))))) (w 149503 (b (w 253951 (b (w 470947 (b u (w 507901 (b u (w 524287 (b u (d (d (w 2620927 (b (w 2991103 (b (d (w 8126431 (b (d (b (w
23928823 (b (w 33548287 l) (w 33548287 l))) (w 23928823 l))) (d (w 23928823 l))))) (d (w 8126431 (b (d (b (d l) (d l))) (d l)))))) (w 2991103 (b (d (w 8126431 (b (d l) (d l)))) (w
5200903 (b (w 8126431 (b (d l) (d l))) (w 7535167 (b (w 8126431 (b (w 15070333 l) (w 15070333 l))) (w 8126431 (b (d l) (d l))))))))))))))))))) (w 362203 (b (w 524287 (b (d (b u (d
(w 2620927 (b (d (d (w 16777183 (b (w 33548287 (b (d l) (d l))) (w 33548287 (b (d l) (d l))))))) (d (d (w 16777183 (b (w 33548287 l) (w 33548287 l)))))))))) (d (d (w 2620927 (b (d
(d l)) (d l))))))) (w 470947 (b (w 524287 (b (d (b (d (d (d (w 16249951 (b (d (d l)) (w 29198713 (b (w 33548287 (b (d l) (w 66572383 l))) (w 32251903 (b (w 33548287 (b (d l) (d
l))) (w 33548287 (b (d l) (w 66572383 l)))))))))))) (d (d (d (w 16249951 l)))))) (d (d (d (d l)))))) (w 524287 (b (w 730111 (b (w 1048573 (b (d (w 2620927 (b (d (d (d l))) (w
5200903 (b (d (d l)) (d (d l))))))) (d (w 2620927 (b (d (d l)) (w 5200903 (b (d l) (d l)))))))) (w 1048573 (b (d (w 2620927 (b (w 2991103 (b (d (d l)) (w 5795263 (b (d l) (d l)))))
(w 2991103 (b (d (d l)) (w 5200903 (b (d l) (w 5795263 (b (d l) (w 7535167 l)))))))))) (d (w 2620927 (b (w 2991103 (b (d l) (w 5795263 (b l (d l))))) (w 2991103 (b (d l) (w 5200903
l)))))))))) (w 730111 (b (d (w 2620927 (b (d l) (w 5200903 l)))) (d (w 2620927 (b (w 2991103 (b (d l) (w 5795263 l))) (w 2991103 l)))))))))))))) (w 253951 (b (w 429823 (b (w 507901
(b (w 524287 (b (d (b (d (w 2620927 (b (w 3438583 (b (d (d (d (w 33548287 (b (d l) (w 66572383 l)))))) (d (d (d l))))) (w 3438583 (b (w 5200903 (b (d (d (w 33548287 l))) (d (d (w
33548287 l))))) (w 5200903 (b (d (d l)) (d (d l))))))))) (d (w 2620927 (b (w 3438583 (b (d (d l)) (d (d l)))) (w 3438583 (b (w 5200903 (b (d l) (d l))) (w 5200903 (b (d l) (d
l)))))))))) (d (d (w 2620927 (b (w 3438583 (b (d l) (d l))) (w 3438583 (b (w 5200903 l) (w 5200903 l))))))))) (w 524287 (b (d (b (d (w 2620927 (b (w 3438583 (b (d (w 8126431 l)) (d
l))) (w 3438583 (b (w 5200903 (b (w 8126431 l) (w 8126431 l))) (w 5200903 (b l (w 8126431 l)))))))) (d (w 2620927 (b (w 3438583 (b (d l) (d l))) (w 3438583 (b (w 5200903 l) (w
5200903 l)))))))) (d (d (w 2620927 l))))))) (w 470947 (b (w 507901 (b (w 524287 (b (d (b (d (d (d (d l)))) (d (d (d l))))) (d (d (d l))))) (w 524287 (b (d (b (d (d (w 8126431 l)))
(d (d l)))) (d (d (d l))))))) (w 507901 (b (w 524287 (b (d (b (d (w 2620927 (b (w 2991103 (b (d (d l)) (d (d l)))) (w 2991103 (b (d l) (w 5200903 (b l (w 7535167 l)))))))) (d (w
2620927 (b (w 2991103 (b (d l) (d l))) (w 2991103 (b (d l) (w 5200903 l)))))))) (d (d (w 2620927 l))))) (w 524287 (b (d (b (d (w 2620927 (b (w 2991103 (b (d l) (d l))) (w 2991103
(b (d l) (w 5200903 l)))))) (d (w 2620927 (b (w 2991103 (b l (d l))) (w 2991103 l)))))) (d (d l)))))))))) (w 362203 (b (w 524287 (b (d (b (d (w 2620927 l)) (d l))) (d (d l)))) (w
429823 (b (w 524287 (b (d (b (d (w 2620927 l)) (d l))) (d (d l)))) (w 470947 (b (w 524287 (b (w 574801 (b (w 1048573 (b (w 1149601 (b (d (d l)) (d l))) (w 1149601 (b (d l) (d
l))))) (w 1048573 (b (d (d l)) (d l))))) (w 574801 (b (d (b (d l) (d l))) (d (d l)))))) (w 524287 (b (w 574801 (b (w 1048573 (b (w 1149601 (b (d l) (d l))) (w 1149601 (b (d l) (d
l))))) (w 730111 (b (w 1048573 (b (d l) (d l))) (w 1048573 (b (d l) (d l))))))) (w 574801 (b (d (b (d l) (d l))) (w 730111 (b (d l) (d l))))))))))))))))))))))))))))))) (w 18541 (b
(d (w 45631 (b u (w 63487 (b (w 94207 (b u (w 131071 (b u (w 262111 (b u (w 470947 (b (w 524287 (b u (w 1048447 (b (d (b u (w 2373247 (b u (d (d (w 9492991 (b (d (d (d l))) (d (d
l)))))))))) (d (w 2373247 (b (d (b (d (d l)) (d (d l)))) (d (d l))))))))) (w 524287 (b (w 1048447 (b (w 1048573 (b u (w 2096893 (b (w 2373247 (b u (w 2620927 (b u (d (w 7535167 (b
u (w 9492991 (b u (w 16777183 (b (d (d (d (w 151887871 (b (d (b (d l) (d l))) (d (d l))))))) (d (d (d (w 151887871 (b (d l) (d l))))))))))))))))) (w 2373247 (b (w 2620927 (b u (w
4746493 (b u (w 7535167 (b (d (b u (w 16777183 (b u (d (d (d (d (d (d l)))))))))) (d (w 16777183 (b (d (d (d (d l)))) (d (d (d l)))))))))))) (w 2620927 (b (d (w 9492991 (b (w
16777183 (b (d (d (d (d (d l))))) (d (d (d (d l)))))) (w 16777183 (b (d (d (d l))) (d (d (d l)))))))) (d (w 7535167 (b (w 9492991 (b (w 15070333 (b (w 16777183 (b (d (d l)) (d (d
l)))) (w 16777183 (b (d (d l)) (d (d l)))))) (w 15070333 (b (w 16777183 (b (d (d l)) (d (d l)))) (w 16777183 (b (d (d l)) (d l))))))) (w 9492991 (b (w 16777183 (b (d (d l)) (d (d
l)))) (w 16777183 (b (d l) (d l)))))))))))))))) (w 1048573 (b (d (w 2373247 (b (w 2620927 (b u (w 4746493 (b u (w 7535167 (b (d (b u (d (d (d (d (d (d l)))))))) (d (d (d (d
l)))))))))) (w 2620927 (b (d (w 9492991 (b (d (d (d (d (d l))))) (d (d (d (d l))))))) (d (w 7535167 (b (w 9492991 (b (w 15070333 (b (d (d l)) (d (d l)))) (w 15070333 (b (d (d l))
(d (d l)))))) (w 9492991 (b (d (d l)) (d (d l)))))))))))) (d (w 2373247 (b (w 2620927 (b (w 4746493 (b (d (w 16777183 (b (d (d l)) (d l)))) (d (w 16777183 (b (d l) (d l)))))) (w
4746493 (b (w 7535167 (b (d (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l))))) (d (w 16777183 (b (d l) (d l)))))) (w 7535167 (b (d l) (d l))))))) (w 2620927 (b (d (w
9492991 (b (w 16777183 l) (w 16777183 l)))) (d (w 7535167 (b (w 9492991 (b (w 15070333 l) (w 15070333 l))) (w 9492991 (b (w 16777183 l) (w 16777183 l))))))))))))))) (w 1048447 (b
(d (b (w 2373247 (b (w 2620927 (b (w 4746493 (b (d (d l)) (d (d l)))) (w 4746493 (b (w 7535167 (b (d l) (d l))) (w 7535167 (b (d l) (d l))))))) (w 2620927 (b (d (w 9492991 l)) (d
(w 7535167 l)))))) (w 2373247 (b (w 2620927 (b (w 4746493 (b (d (d l)) (d l))) (w 4746493 (b (w 7535167 (b l (d l))) (w 7535167 l))))) (w 2620927 (b (d (w 9492991 l)) (d (w 7535167
l)))))))) (d (w 2373247 (b (w 2620927 (b (w 4746493 (b (d l) (d l))) (w 4746493 l))) (w 2620927 (b (d l) (d l)))))))))))))))))) (w 94207 (b (w 131071 (b (w 253951 (b u (w 262111 (b
u (d (w 524287 (b u (w 1048447 (b u (d (w 2373247 (b (w 2620927 (b (w 4194271 (b u (w 4746493 (b u (w 8126401 (b (d (b u (d (d (d (d (d (d l)))))))) (d (d (d (w 67108351 (b (d l)
(d l)))))))))))) (w 4194271 (b (w 4746493 (b (d (d (w 20312191 (b (w 33554167 (b u (d (d (d (d l)))))) (w 33554167 (b (d (d (w 260046847 (b (d l) (d l))))) (d (d (w 260046847
l))))))))) (d (d (w 20312191 (b (w 33554167 (b (d (d l)) (d l))) (w 33554167 (b (d l) (d l))))))))) (w 4746493 (b (w 8126401 (b (d (b (d (d (d l))) (d (d (d l))))) (d (w 20312191
(b (d (w 67108351 l)) (d (w 67108351 l))))))) (w 8126401 (b (d (b (d (d l)) (d (d l)))) (d (w 20312191 (b (d l) (d l)))))))))))) (w 2620927 (b (w 4194271 (b (d (w 9492991 (b (d (w
33554167 (b (d (d l)) (d (d l))))) (d (w 33554167 (b (d l) (d l))))))) (w 8126401 (b (w 9492991 (b (w 16252801 (b (d (d l)) (d (d l)))) (w 16252801 (b (d (d l)) (d l))))) (w
9492991 (b (d (d l)) (d (d l)))))))) (w 4194271 (b (d (w 9492991 (b (d (w 20312191 (b (w 33554167 l) (w 33554167 l)))) (d (w 20312191 (b (w 33554167 l) (w 33554167 l))))))) (w
8126401 (b (w 9492991 (b (w 16252801 (b (d l) (d l))) (w 16252801 (b (d l) (d l))))) (w 9492991 (b (d (w 20312191 l)) (d l))))))))))))))))))))) (w 253951 (b (w 262111 (b (w 507901
(b u (w 524221 (b u (w 524287 (b u (d (d (w 2373247 (b (w 2620927 (b (w 4746493 (b u (w 8126431 (b u (d (d (w 32505727 (b u (d (d (d (d (d l))))))))))))) (w 4746493 (b (w 8126431
(b (d (b (d (d (d (d (d (w 607551103 (b (d (w 2147483647 (b (d l) (d l)))) (d (w 2147483647 (b (d l) (d l))))))))))) (d (d (w 65011447 (b (d (d (d l))) (d (d l)))))))) (d (d (w
32505727 (b (d (d l)) (d (d l)))))))) (w 8126431 (b (d (b (d (d l)) (d (d l)))) (d (d (w 32505727 (b (d l) (d l))))))))))) (w 2620927 (b (d (w 8126431 (b (w 9492991 (b (w 16252861
(b (d (d (d l))) (d (d (w 65011447 (b (d l) (d l))))))) (w 16252861 (b (d (d l)) (d (d l)))))) (w 9492991 (b (d (w 32505727 (b (d l) (d l)))) (d (w 32505727 l))))))) (d (w 8126431
(b (w 9492991 (b (w 16252861 (b (d l) (d l))) (w 16252861 (b (d l) (d l))))) (w 9492991 (b (d (w 32505727 l)) (d l)))))))))))))))))) (w 507901 (b (w 524287 (b (w 1048447 (b u (w
1048573 (b u (d (w 2373247 (b (w 2620927 (b u (w 4746493 (b (d (w 16777183 (b (d (d (d (d l)))) (d (d (d l)))))) (d (w 16777183 (b (d (d l)) (d (d l))))))))) (w 2620927 (b (d (w
9492991 (b (w 16777183 (b (d (d (d l))) (d (d l)))) (w 16777183 (b (d (d l)) (d (d l))))))) (d (w 9492991 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l)))))))))))))))
(w 1048447 (b (d (b (w 2373247 (b (w 2620927 (b (w 4746493 (b (d (d (d (d l)))) (d (d (d l))))) (w 4746493 (b (d (d (d l))) (d (d l)))))) (w 2620927 (b (d (w 9492991 (b (d l) (d
l)))) (d (w 9492991 (b (d l) (d l)))))))) (w 2373247 (b (w 2620927 (b (w 4746493 (b (d (d (d l))) (d (d l)))) (w 4746493 (b (d (d l)) (d (d l)))))) (w 2620927 (b (d (w 9492991 (b
(d l) (d l)))) (d (w 9492991 l)))))))) (d (w 2373247 (b (w 2620927 (b (w 4746493 (b (d l) (d l))) (w 4746493 (b (d l) (d l))))) (w 2620927 (b (d (w 9492991 l)) (d (w 9492991
l))))))))))) (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (w 2373247 (b u (w 2620927 (b u (d (w 8126431 (b (w 9492991 (b (w 16252861 (b (d (d (d (d (d l))))) (d (d (w
65011447 (b (d (d l)) (d (d l)))))))) (w 16252861 (b (d (d (d l))) (d (d (w 65011447 (b (d l) (d l))))))))) (w 9492991 (b (d (w 32505727 (b (d (d l)) (d (d l))))) (d (w 32505727 (b
(d l) (d l))))))))))))) (w 2373247 (b (w 2620927 (b (w 4746493 (b u (w 8126431 (b u (d (d (w 32505727 (b u (d (d (d (d (d l))))))))))))) (w 4746493 (b (w 8126431 (b (d (b (d (d (d
(d (d (w 607551103 (b (d (w 2147477503 (b (w 2147483647 (b (d (w 8588877823 l)) (d l))) (w 2147483647 (b (d l) (d l)))))) (d (w 2147477503 (b (w 2147483647 (b (d l) (d l))) (w
2147483647 (b (d l) (d l))))))))))))) (d (d (w 65011447 (b (d (d (d l))) (d (d l)))))))) (d (d (w 32505727 (b (d (d l)) (d (d l)))))))) (w 8126431 (b (d (b (d (d (d l))) (d (d
l)))) (d (d (w 32505727 (b (d l) (d l))))))))))) (w 2620927 (b (d (w 8126431 (b (w 9492991 (b (w 16252861 (b (d (d (d l))) (d (d (w 65011447 (b (d l) (d l))))))) (w 16252861 (b (d
(d l)) (d (d l)))))) (w 9492991 (b (d (w 32505727 (b (d l) (d l)))) (d (w 32505727 (b (d l) (d l))))))))) (d (w 8126431 (b (w 9492991 (b (w 16252861 (b (d l) (d l))) (w 16252861 (b
(d l) (d l))))) (w 9492991 (b (d (w 32505727 l)) (d (w 32505727 l))))))))))))) (w 2096893 (b (w 2373247 (b (w 2620927 (b (w 4746493 (b (w 8126431 (b (d (b (w 16777183 (b (d (d (d
(d (d l))))) (d (d (d (d l)))))) (w 16777183 (b (d (w 65011447 (b (d (d l)) (d (d l))))) (d (w 65011447 (b (d l) (d l)))))))) (d (w 16777183 (b (w 32505727 (b (d (d l)) (d (d l))))
(w 32505727 (b (d l) (d l)))))))) (w 8126431 (b (d (b (w 16777183 (b (d (d l)) (d (d l)))) (w 16777183 (b (d (w 65011447 l)) (d (w 65011447 l)))))) (d (w 16777183 (b (w 32505727 (b
(d l) (d l))) (w 32505727 l)))))))) (w 4746493 (b (w 8126431 (b (d (b (w 16777183 (b (d (d l)) (d l))) (w 16777183 (b (d l) (d l))))) (d (w 16777183 (b (w 32505727 l) (w 32505727
l)))))) (w 8126431 (b (d (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l))))) (d (w 16777183 (b (w 32505727 l) (w 32505727 l)))))))))) (w 2620927 (b (d (w 8126431 (b (w
9492991 (b (w 16252861 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l))))) (w 16252861 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l))))))) (w 9492991 (b (w
16777183 (b (w 32505727 l) (w 32505727 l))) (w 16777183 (b (w 32505727 l) (w 32505727 l)))))))) (d (w 8126431 (b (w 9492991 (b (w 16252861 l) (w 16252861 l))) (w 9492991 (b (w
16777183 l) (w 16777183 l)))))))))) (w 2373247 (b (w 2620927 (b (w 4746493 (b (w 8126431 (b (d (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l))))) (d (w 16777183 (b (w
32505727 l) (w 32505727 l)))))) (w 8126431 (b (d (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l))))) (d (w 16777183 l)))))) (w 4746493 (b (w 8126431 (b (d l) (d l))) (w
8126431 (b (d l) (d l))))))) (w 2620927 (b (d (w 8126431 (b (w 9492991 (b (w 16252861 l) (w 16252861 l))) (w 9492991 (b (w 16777183 l) (w 16777183 l)))))) (d (w 8126431 (b (w
9492991 (b (w 16252861 l) (w 16252861 l))) (w 9492991 l)))))))))))) (w 1048573 (b (d (w 2373247 (b (w 2620927 (b (w 4746493 (b (w 8126431 (b (d (b (d l) (d l))) (d (d l)))) (w
8126431 (b (d (b (d l) (d l))) (d (d l)))))) (w 4746493 (b (w 8126431 (b (d l) (d l))) (w 8126431 (b (d l) (d l))))))) (w 2620927 (b (d (w 8126431 (b (w 9492991 (b (w 16252861 l)
(w 16252861 l))) (w 9492991 (b (d l) (d l)))))) (d (w 8126431 (b (w 9492991 (b (w 16252861 l) (w 16252861 l))) (w 9492991 l))))))))) (d (w 2373247 (b (w 2620927 (b (w 4746493 (b (w
8126431 (b (d l) (d l))) (w 8126431 (b (d l) (d l))))) (w 4746493 (b (w 8126431 l) (w 8126431 l))))) (w 2620927 (b (d (w 8126431 l)) (d (w 8126431 l))))))))))) (w 1048447 (b (d (b
(w 2373247 (b (w 2620927 (b (w 4746493 (b (w 8126431 l) (w 8126431 l))) (w 4746493 (b (w 8126431 l) (w 8126431 l))))) (w 2620927 (b (d l) (d l))))) (w 2373247 (b (w 2620927 (b (w
4746493 (b (w 8126431 l) (w 8126431 l))) (w 4746493 l))) (w 2620927 (b (d l) (d l))))))) (d (w 2373247 (b (w 2620927 (b (w 4746493 l) (w 4746493 l))) (w 2620927 (b (d l) (d
l)))))))))))))) (w 262111 (b (d (b (w 524287 (b (d (b u (d (w 2373247 (b (w 2620927 (b (w 4746493 (b u (d (w 16777183 (b (d (d (d (w 260046847 l)))) (w 32505793 (b (d (d l)) (d (d
l))))))))) (w 4746493 (b (d (w 16777183 (b (w 20312191 (b (d (d l)) (d (d l)))) (w 20312191 (b (d (d l)) (w 32505793 (b (d l) (d l)))))))) (d (w 16777183 (b (w 20312191 (b (d l) (d
l))) (w 20312191 (b (d l) (w 32505793 l)))))))))) (w 2620927 (b (d (w 9492991 (b (w 16777183 (b (d (d l)) (w 32505793 (b (d l) (d l))))) (w 16777183 (b (d l) (w 32505793 l)))))) (d
(w 9492991 (b (w 16777183 (b (w 20312191 (b l (d l))) (w 20312191 l))) (w 16777183 (b (w 20312191 l) (w 20312191 l))))))))))))) (d (d (w 2373247 (b (w 2620927 (b (w 4746493 (b (d
l) (d l))) (w 4746493 (b (d l) (d l))))) (w 2620927 (b (d (w 9492991 l)) (d l))))))))) (w 524287 (b (d (b (d (w 2373247 (b (w 2620927 (b (w 4746493 (b (d (d l)) (d (d l)))) (w
4746493 (b (d (d l)) (d (d l)))))) (w 2620927 (b (d (w 9492991 (b (d l) (d l)))) (d (w 9492991 l))))))) (d (w 2373247 (b (w 2620927 (b (w 4746493 (b (d l) (d l))) (w 4746493 (b (d
l) (d l))))) (w 2620927 (b (d (w 9492991 l)) (d (w 9492991 l))))))))) (d (d (w 2373247 (b (w 2620927 (b (w 4746493 l) (w 4746493 l))) (w 2620927 (b (d l) (d l))))))))))) (d (w
524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (w 2373247 (b (w 2620927 (b (w 4746493 l) (w 4746493 l))) (w 2620927 (b (d l) (d l))))) (w 2373247 (b (w 2620927 (b (w 4746493
l) (w 4746493 l))) (w 2620927 (b (d l) (d l))))))) (w 2096893 (b (w 2373247 (b (w 2620927 (b (w 4746493 l) (w 4746493 l))) (w 2620927 (b (d l) (d l))))) (w 2373247 (b (w 2620927 (b
(w 4746493 l) (w 4746493 l))) (w 2620927 (b (d l) (d l))))))))) (w 1048573 (b (d (w 2373247 (b (w 2620927 (b (w 4746493 l) (w 4746493 l))) (w 2620927 (b (d l) (d l)))))) (d (w
2373247 (b (w 2620927 l) (w 2620927 l)))))))) (w 1048447 (b (d l) (d l)))))))))))) (w 131071 (b (w 253951 (b (w 262111 (b (w 470947 (b (w 507901 (b u (w 524221 (b u (w 524287 (b u
(d (d (w 2373247 (b (w 4194271 (b (w 4746493 (b (w 8126431 (b (d (b (d l) (d l))) (d (d l)))) (w 8126431 (b (d l) (d l))))) (w 4746493 (b (w 8126431 (b (d l) (d l))) (w 8126431 (b
(d l) (d l))))))) (w 4194271 (b (w 8126431 (b (w 9492991 (b (w 16252861 l) (w 16252861 l))) (w 9492991 (b (d l) (d l))))) (w 8126431 (b (w 9492991 l) (w 9492991 l))))))))))))))) (w
507901 (b (w 524221 (b u (w 524287 (b u (d (d (w 2373247 (b (w 2620927 (b (w 4194271 (b (w 4746493 (b (d (d (w 33554167 l))) (d (d (w 33554167 l))))) (w 4746493 (b (d (w 12058531
(b (d l) (d l)))) (d (w 12058531 (b (d l) (d l)))))))) (w 4194271 (b (w 4746493 (b (w 7535167 (b (d (b (d l) (d l))) (d (d l)))) (w 7535167 (b (d l) (d l))))) (w 4746493 (b (w
7535167 (b (d l) (w 12058531 (b (d l) (d l))))) (w 7535167 (b (d l) (w 12058531 l))))))))) (w 2620927 (b (w 4194271 (b (d (w 9492991 (b (d l) (d l)))) (d (w 9492991 (b (w 12058531
l) (w 12058531 l)))))) (w 4194271 (b (w 7535167 (b (w 9492991 (b (w 15070333 l) (w 15070333 l))) (w 9492991 (b (d l) (d l))))) (w 7535167 (b (w 9492991 l) (w 9492991
l))))))))))))))) (w 524221 (b (w 524287 (b u (d (d (w 2373247 (b (w 2620927 (b (w 4194271 (b (w 4746493 (b (w 8126431 (b (d (b (d (w 33554167 (b (w 48228331 l) (w 48228331 l)))) (d
l))) (d (d l)))) (w 8126431 (b (d (b (d l) (d l))) (d (d l)))))) (w 4746493 (b (w 8126431 (b (w 12058531 (b (w 16252861 (b (d l) (d l))) (w 16252861 (b (d l) (d l))))) (w 12058531
(b (d l) (d l))))) (w 8126431 (b (w 12058531 (b (w 16252861 l) (w 16252861 (b (d l) (d l))))) (w 12058531 (b (d l) (d l))))))))) (w 4194271 (b (w 4746493 (b (w 7535167 (b (w
8126431 (b (w 15070333 (b (w 16252861 (b (d l) (d l))) (w 16252861 (b (d l) (d l))))) (w 15070333 (b (d l) (d l))))) (w 8126431 (b (d (b (d l) (d l))) (d l))))) (w 7535167 (b (w
8126431 (b (w 15070333 l) (w 15070333 l))) (w 8126431 (b (d l) (d l))))))) (w 4746493 (b (w 7535167 (b (w 8126431 (b (w 15070333 l) (w 15070333 l))) (w 8126431 (b (w 12058531 (b (w
16252861 l) (w 16252861 l))) (w 12058531 (b l (d l))))))) (w 7535167 (b (w 8126431 (b (w 15070333 l) (w 15070333 l))) (w 8126431 (b (w 12058531 l) (w 12058531 l))))))))))) (w
2620927 (b (w 4194271 (b (w 8126431 (b (w 9492991 (b (w 16252861 l) (w 16252861 l))) (w 9492991 (b (d l) (d l))))) (w 8126431 (b (w 9492991 (b (w 12058531 (b l (w 16252861 l))) (w
12058531 l))) (w 9492991 (b (w 12058531 l) (w 12058531 l))))))) (w 4194271 (b (w 7535167 (b (w 8126431 (b (w 9492991 (b (w 15070333 l) (w 15070333 l))) (w 9492991 l))) (w 8126431
(b (w 9492991 (b (w 16252861 l) (w 16252861 l))) (w 9492991 (b (d l) (d l))))))) (w 7535167 (b (w 8126431 l) (w 8126431 (b (w 9492991 l) (w 9492991 l))))))))))))))) (w 524287 (b (d
(b (d (w 2373247 (b (w 2620927 (b (w 4194271 (b u (w 4746493 (b u (w 8126431 (b (w 12058531 (b u (w 16252861 (b u (d (d (w 65011447 (b (w 67108351 (b u (d (d (d (d (w 2080366303 (b
(w 2147477503 (b (w 2147483647 (b (w 3086984191 (b (d l) (d l))) (w 3086984191 (b (d l) (d l))))) (w 2147483647 (b (w 3086984191 (b (d l) (d l))) (w 3086984191 (b (d l) (d l)))))))
(w 2147477503 (b (w 2147483647 (b (w 3086984191 (b (d l) (d l))) (w 3086984191 (b (d l) (d l))))) (w 2147483647 (b (w 3086984191 (b (d l) (d l))) (w 3086984191 l))))))))))))) (w
67108351 (b (d (w 260045791 (b (d (w 536866807 (b (d (d (w 2147477503 (b (w 2147483647 (b u (d (w 8321465311 (b (d (b u (d (d (w 66571722487 (b (d (d (d (w 549686607871 (b (w
894315413503 l) (w 894315413503 l)))))) (d (d (d l))))))))) (d (w 23924212771 (b (d (d (d l))) (d (d (w 133143444991 l))))))))))) (w 2147483647 (b (d (w 8321465311 (b (d (b u (d (d
(w 66571722487 (b (d (d (d (w 549686607871 (b (w 894315413503 l) (w 894315413503 l)))))) (d (d (d l))))))))) (d (w 23924212771 (b (d (d (d l))) (d (d (w 133143444991 l))))))))) (d
(w 8321465311 (b (d (b (d (d l)) (d (d l)))) (d (w 23924212771 (b (d l) (d l))))))))))))) (d (d (w 2147477503 (b (w 2147483647 (b (d (w 8321465311 (b (d l) (d l)))) (d (w
8321465311 (b (d l) (d l)))))) (w 2147483647 (b (d (w 8321465311 (b (d l) (d l)))) (d (w 8321465311 l))))))))))) (d (w 536866807 (b (d (d (w 2147477503 (b (w 2147483647 (b (d (d
l)) (d (d l)))) (w 2147483647 (b (d (d l)) (d l))))))) (d (d (w 2147477503 (b (w 2147483647 (b (d l) (d l))) (w 2147483647 (b (d l) (d l))))))))))))) (d (w 260045791 (b (d (d l))
(d (d l))))))))))))))) (w 12058531 (b (d (w 32505727 (b (d (d (d (d (d l))))) (d (d (d (d l))))))) (d (w 32505727 (b (d (w 67108351 (b (d (d l)) (d (d l))))) (d (w 67108351 (b (d
(d l)) (d l))))))))))))))) (w 4194271 (b (w 4746493 (b (w 7535167 (b u (w 8126431 (b u (d (d (w 32505727 (b (w 33554167 (b (d (d (d (d (w 607551103 (b (w 1073733343 (b (w
1929003007 l) (w 1929003007 l))) (w 1073733343 (b (w 1929003007 l) (w 1929003007 l))))))))) (d (d (d (d l)))))) (w 33554167 (b (d (d (d (d l)))) (d (d (d l))))))))))))) (w 7535167
(b (w 8126431 (b (w 15070333 (b u (w 16252861 (b u (d (w 33554167 (b (w 65011447 (b u (d (d (w 260045791 (b u (d (d (w 1073733343 (b (d (w 2147477503 (b (w 2147483647 (b u (d (d (d
(d (d l))))))) (w 2147483647 (b (d (d (d (d (d l))))) (d (d (d (d l))))))))) (d (w 2147477503 (b (w 2147483647 (b (d (d (d (d l)))) (d (d (d l))))) (w 2147483647 (b (d (d (d l)))
(d (d (d l)))))))))))))))))) (w 65011447 (b (d (d (d (d l)))) (d (d (w 260045791 (b (d (d l)) (d l)))))))))))))) (w 15070333 (b (d (w 32505727 (b (w 33554167 (b (d (d (d (d (d
l))))) (d (d (d (d l)))))) (w 33554167 (b (d (d (d (d l)))) (d (d (d l)))))))) (d (w 32505727 (b (w 33554167 (b (d (d (d l))) (d (d l)))) (w 33554167 (b (d (d l)) (d (d
l))))))))))) (w 8126431 (b (d (b (d (w 33554167 (b (d (d (d l))) (d (d (d l)))))) (d (w 33554167 (b (w 65011447 (b (d (d l)) (d (d l)))) (w 65011447 (b (d l) (d l)))))))) (d (d (w
32505727 (b (w 33554167 (b (d (d l)) (d (d l)))) (w 33554167 (b (d (d l)) (d l))))))))))))) (w 4746493 (b (w 7535167 (b (w 8126431 (b (w 15070333 (b u (w 16252861 (b u (d (d (w
65011447 (b (w 67108351 (b (d (d (d (w 536866807 (b (w 607551103 l) (w 607551103 l)))))) (d (d (d l))))) (w 67108351 (b (d (w 260045791 (b (d l) (d l)))) (d (w 260045791 (b (d l)
(d l)))))))))))))) (w 15070333 (b (d (w 32505727 (b (d (w 67108351 (b (d (d l)) (d (d l))))) (d (w 67108351 (b (d (d l)) (d (d l)))))))) (d (w 32505727 (b (d (w 67108351 (b (d l)
(d l)))) (d (w 67108351 (b (d l) (d l))))))))))) (w 8126431 (b (w 12058531 (b (w 16252861 (b (d (d (d (d (d l))))) (d (d (w 65011447 (b (d (d l)) (d (d l)))))))) (w 16252861 (b (d
(d (w 67108351 (b (d (d l)) (d (d l)))))) (d (d (w 65011447 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))))))))) (w 12058531 (b (d (w 32505727 (b (d (d l)) (d (d
l))))) (d (w 32505727 (b (d l) (d l)))))))))) (w 7535167 (b (w 8126431 (b (w 15070333 (b (w 16252861 (b (d (d (w 67108351 (b (d l) (d l))))) (d (d (w 65011447 (b (w 67108351 (b (d
l) (d l))) (w 67108351 (b (d l) (d l))))))))) (w 16252861 (b (d (d (w 67108351 (b (d l) (d l))))) (d (d l)))))) (w 15070333 (b (d (w 32505727 (b (d l) (d l)))) (d (w 32505727 (b (d
l) (d l)))))))) (w 8126431 (b (w 12058531 (b (w 16252861 (b (d (d l)) (d (d l)))) (w 16252861 (b (d (d l)) (d (d l)))))) (w 12058531 (b (d (w 32505727 (b (d l) (d l)))) (d (w
32505727 (b (d l) (d l)))))))))))))))) (w 2620927 (b (w 4194271 (b (w 8126431 (b (w 9492991 (b (w 16252861 (b (d (w 33554167 (b (d (d (d (d (d (w 1073733343 (b (d (w 2147477503 (b
(w 2147483647 (b (w 3493420687 (b l (d l))) (w 3493420687 l))) (w 2147483647 (b (w 3493420687 l) (w 3493420687 l)))))) (d (w 2147477503 (b (w 2147483647 (b (w 3086983363 l) (w
3086983363 l))) (w 2147483647 (b (w 3086983363 l) (w 3086983363 l))))))))))))) (d (d (d (d l))))))) (d (w 33554167 (b (w 65011447 (b (d (d (d l))) (d (d (w 260045791 (b (d l) (d
l))))))) (w 65011447 (b (d (d l)) (d (d l))))))))) (w 16252861 (b (d (w 33554167 (b (d (d (w 151887871 (b (d l) (d l))))) (d (d l))))) (d (w 33554167 (b (w 65011447 (b (d l) (d
l))) (w 65011447 (b (d l) (d l)))))))))) (w 9492991 (b (d (w 32505727 (b (w 33554167 (b (d (d l)) (d (d l)))) (w 33554167 (b (d (d l)) (d (d l))))))) (d (w 32505727 (b (w 33554167
(b (d (d l)) (d l))) (w 33554167 (b (d l) (d l)))))))))) (w 8126431 (b (w 9492991 (b (w 12058531 (b (w 16252861 (b (d (d (d l))) (d (d l)))) (w 16252861 (b (d (d (w 67108351 l)))
(d (d l)))))) (w 12058531 (b (w 16252861 (b (d (d l)) (d (d l)))) (w 16252861 (b (d (d l)) (d (d l)))))))) (w 9492991 (b (w 12058531 (b (d (w 32505727 (b (d l) (d l)))) (d (w
32505727 (b (d l) (d l)))))) (w 12058531 (b (d (w 32505727 (b (d l) (d l)))) (d (w 32505727 l)))))))))) (w 4194271 (b (w 7535167 (b (w 8126431 (b (w 9492991 (b (w 15070333 (b (w
16252861 (b (d (w 33554167 (b (d (d l)) (d (d l))))) (d (w 33554167 (b (w 65011447 l) (w 65011447 l)))))) (w 16252861 (b (d (w 33554167 (b (d l) (d l)))) (d (w 33554167 (b (w
65011447 l) (w 65011447 l)))))))) (w 15070333 (b (w 16252861 (b (d (w 33554167 (b (d l) (d l)))) (d (w 33554167 (b (w 65011447 l) (w 65011447 l)))))) (w 16252861 (b (d (w 33554167
(b (d l) (d l)))) (d (w 33554167 (b (w 65011447 l) (w 65011447 l)))))))))) (w 9492991 (b (w 15070333 (b (d (w 32505727 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d
l)))))) (d (w 32505727 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l)))))))) (w 15070333 (b (d (w 32505727 l)) (d l))))))) (w 8126431 (b (w 9492991 (b (w 16252861 (b (d
(w 33554167 (b (d l) (d l)))) (d (w 33554167 (b (w 65011447 l) (w 65011447 l)))))) (w 16252861 (b (d (w 33554167 (b (d l) (d l)))) (d l))))) (w 9492991 (b (d (w 32505727 l)) (d (w
32505727 l)))))))) (w 7535167 (b (w 8126431 (b (w 9492991 (b (w 15070333 (b (w 16252861 (b (d (d l)) (d l))) (w 16252861 (b (d l) (d l))))) (w 15070333 (b (w 16252861 (b (d l) (d
l))) (w 16252861 (b (d l) (d l))))))) (w 9492991 (b (w 15070333 (b (d l) (d l))) (w 15070333 (b (d l) (d l))))))) (w 8126431 (b (w 9492991 (b (w 12058531 (b (w 16252861 (b (d l) (d
l))) (w 16252861 (b (d l) (d l))))) (w 12058531 (b (w 16252861 (b (d l) (d l))) (w 16252861 (b (d l) (d l))))))) (w 9492991 (b (w 12058531 (b (d l) (d l))) (w 12058531 (b (d l) (d
l)))))))))))))))) (d (w 2373247 (b (w 2620927 (b (w 4194271 (b (w 4746493 (b (w 8126431 (b (d (b (w 16777183 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))) (w
16777183 (b (w 33554167 (b (w 65011447 l) (w 65011447 l))) (w 33554167 (b (w 65011447 l) (w 65011447 l))))))) (d (w 16777183 (b (w 32505727 l) (w 32505727 l)))))) (w 8126431 (b (d
(b (w 16777183 (b (w 33554167 l) (w 33554167 l))) (w 16777183 (b (w 33554167 l) (w 33554167 l))))) (d (w 16777183 (b (w 32505727 l) (w 32505727 l)))))))) (w 4746493 (b (w 8126431
(b (w 12058531 (b (w 16252861 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l))))) (w 16252861 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l))))))) (w
12058531 (b (w 16777183 (b (w 32505727 l) (w 32505727 l))) (w 16777183 (b (w 32505727 l) (w 32505727 l))))))) (w 8126431 (b (w 12058531 (b (w 16252861 (b (w 16777183 (b (d l) (d
l))) (w 16777183 (b (d l) (d l))))) (w 16252861 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l))))))) (w 12058531 (b (w 16777183 l) (w 16777183 l))))))))) (w 4194271 (b
(w 4746493 (b (w 7535167 (b (w 8126431 (b (w 15070333 (b (w 16252861 (b (w 16777183 (b (w 33554167 l) (w 33554167 l))) (w 16777183 (b (w 33554167 l) (w 33554167 l))))) (w 16252861
(b (w 16777183 (b (w 33554167 l) (w 33554167 l))) (w 16777183 (b (w 33554167 l) (w 33554167 l))))))) (w 15070333 (b (w 16777183 (b (w 32505727 l) (w 32505727 l))) (w 16777183 (b (w
32505727 l) (w 32505727 l))))))) (w 8126431 (b (d (b (w 16777183 (b (w 33554167 l) (w 33554167 l))) (w 16777183 (b (w 33554167 l) (w 33554167 l))))) (d (w 16777183 (b (w 32505727
l) (w 32505727 l)))))))) (w 7535167 (b (w 8126431 (b (w 15070333 (b (w 16252861 (b (w 16777183 (b (w 33554167 l) (w 33554167 l))) (w 16777183 (b (w 33554167 l) (w 33554167 l)))))
(w 16252861 l))) (w 15070333 l))) (w 8126431 (b (d l) (d l))))))) (w 4746493 (b (w 7535167 (b (w 8126431 (b (w 15070333 (b (w 16252861 (b (w 16777183 (b (d l) (d l))) (w 16777183
(b (d l) (d l))))) (w 16252861 l))) (w 15070333 l))) (w 8126431 (b (w 12058531 (b (w 16252861 l) (w 16252861 l))) (w 12058531 (b (w 16777183 l) (w 16777183 l))))))) (w 7535167 (b
(w 8126431 (b (w 15070333 l) (w 15070333 l))) (w 8126431 (b (w 12058531 (b (w 16252861 l) (w 16252861 l))) (w 12058531 (b l (w 16777183 l))))))))))))) (w 2620927 (b (w 4194271 (b
(w 8126431 (b (w 9492991 (b (w 16252861 (b (w 16777183 (b (w 33554167 l) (w 33554167 l))) (w 16777183 (b (w 33554167 l) (w 33554167 l))))) (w 16252861 l))) (w 9492991 (b (w
16777183 l) (w 16777183 l))))) (w 8126431 (b (w 9492991 (b (w 12058531 (b (w 16252861 l) (w 16252861 l))) (w 12058531 (b (w 16252861 l) (w 16252861 l))))) (w 9492991 (b (w 12058531
(b l (w 16777183 l))) (w 12058531 l))))))) (w 4194271 (b (w 7535167 (b (w 8126431 (b (w 9492991 (b (w 15070333 l) (w 15070333 l))) (w 9492991 (b (w 15070333 l) (w 15070333 l)))))
(w 8126431 (b (w 9492991 (b (w 16252861 l) (w 16252861 l))) (w 9492991 (b (w 16777183 l) (w 16777183 l))))))) (w 7535167 (b (w 8126431 (b (w 9492991 (b (w 15070333 l) (w 15070333
l))) (w 9492991 l))) (w 8126431 (b (w 9492991 (b (w 12058531 l) (w 12058531 l))) (w 9492991 l)))))))))))))) (d (d (w 2373247 (b (w 2620927 (b (w 4194271 (b (w 4746493 (b (w 8126431
l) (w 8126431 l))) (w 4746493 (b (w 8126431 l) (w 8126431 l))))) (w 4194271 (b (w 4746493 (b (w 7535167 l) (w 7535167 l))) (w 4746493 l))))) (w 2620927 (b (w 4194271 (b (w 8126431
l) (w 8126431 l))) (w 4194271 (b (w 7535167 l) (w 7535167 l))))))))))))))))) (w 470947 (b (w 507901 (b (w 524287 (b (w 1048447 (b (w 1048573 (b u (w 2096893 (b (w 2373247 (b u (w
4194271 (b u (d (w 9492991 (b (w 16777183 (b (d (w 67108351 (b (d (d (d (w 536866807 (b (d (d l)) (d (d l))))))) (d (d (d (d l))))))) (d (w 67108351 (b (d (d l)) (d (d l))))))) (w
16777183 (b (d (w 67108351 (b (d (w 151887871 l)) (d l)))) (d (w 67108351 (b (d l) (d l))))))))))))) (w 2373247 (b (w 4194271 (b (w 4746493 (b u (d (w 16777183 (b u (w 33554167 (b
u (d (d (d (d (d (d l))))))))))))) (w 4746493 (b (d (w 16777183 (b u (d (w 67108351 (b (d (d (d (w 536866807 (b (w 607551103 (b (d l) (d l))) (w 607551103 (b (d l) (d l)))))))) (d
(d (d l))))))))) (d (w 16777183 (b (d (w 67108351 (b (d l) (d l)))) (d (w 67108351 l))))))))) (w 4194271 (b (d (w 9492991 (b (w 16777183 (b (w 33554167 (b (d (d l)) (d l))) (w
33554167 (b (d l) (d l))))) (w 16777183 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l)))))))) (d (w 9492991 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d
l)))))))))))))) (w 1048573 (b (d (w 2373247 (b (w 4194271 (b (w 4746493 (b u (d (d (w 33554167 (b u (d (d (d (d (d (d l)))))))))))) (w 4746493 (b (d (d (d (w 67108351 (b (d (d (d
(w 536866807 (b (w 607551103 (b (d l) (d l))) (w 607551103 (b (d l) (d l)))))))) (d (d (d l)))))))) (d (d (d (w 67108351 l)))))))) (w 4194271 (b (d (w 9492991 (b (d (w 33554167 (b
(d l) (d l)))) (d (w 33554167 (b (d l) (d l))))))) (d (w 9492991 (b (d (d l)) (d (d l)))))))))) (d (w 2373247 (b (w 4194271 (b (w 4746493 (b (d (w 16777183 (b (w 33554167 l) (w
33554167 l)))) (d (w 16777183 l)))) (w 4746493 (b (d (w 16777183 l)) (d (w 16777183 l)))))) (w 4194271 (b (d (w 9492991 (b (w 16777183 l) (w 16777183 l)))) (d (w 9492991 (b (w
16777183 l) (w 16777183 l))))))))))))) (w 1048447 (b (d (b (w 2373247 (b (w 4194271 (b (w 4746493 (b (d (d l)) (d (d l)))) (w 4746493 (b (d (d l)) (d l))))) (w 4194271 (b (d l) (d
l))))) (w 2373247 (b (w 4194271 (b (w 4746493 (b (d l) (d l))) (w 4746493 (b (d l) (d l))))) (w 4194271 (b (d l) (d l))))))) (d (w 2373247 (b (w 4194271 (b (w 4746493 (b (d l) (d
l))) (w 4746493 l))) (w 4194271 l)))))))) (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (w 2373247 (b (w 4194271 (b (w 4746493 (b (w 8126431 (b (d (b (d (w 33554167 (b (d
(d l)) (d (d l))))) (d (w 33554167 (b (w 65011447 (b (d l) (d l))) (w 65011447 (b (d l) (d l)))))))) (d (d (w 32505727 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d
l))))))))) (w 8126431 (b (d (b (d (w 33554167 (b (d l) (d l)))) (d (w 33554167 (b (w 65011447 l) (w 65011447 l)))))) (d (d l)))))) (w 4746493 (b (w 8126431 (b (d (b (d (d l)) (d (d
l)))) (d (d l)))) (w 8126431 (b (d (b (d l) (d l))) (d (d l)))))))) (w 4194271 (b (w 8126431 (b (w 9492991 (b (w 16252861 (b (d l) (d l))) (w 16252861 (b (d l) (d l))))) (w 9492991
(b (d l) (d l))))) (w 8126431 (b (w 9492991 (b (w 16252861 (b (d l) (d l))) (w 16252861 l))) (w 9492991 (b (d l) (d l))))))))) (w 2373247 (b (w 4194271 (b (w 4746493 (b (w 8126431
(b (d (b (d l) (d l))) (d (d l)))) (w 8126431 (b (d (b (d l) (d l))) (d l))))) (w 4746493 (b (w 8126431 (b (d (b (d l) (d l))) (d l))) (w 8126431 (b (d l) (d l))))))) (w 4194271 (b
(w 8126431 (b (w 9492991 (b (w 16252861 l) (w 16252861 l))) (w 9492991 (b (d l) (d l))))) (w 8126431 (b (w 9492991 (b (w 16252861 l) (w 16252861 l))) (w 9492991 (b (d l) (d
l))))))))))) (w 2096893 (b (w 2373247 (b (w 4194271 (b (w 4746493 (b (w 8126431 (b (d l) (d l))) (w 8126431 (b (d l) (d l))))) (w 4746493 (b (w 8126431 (b (d l) (d l))) (w 8126431
(b (d l) (d l))))))) (w 4194271 (b (w 8126431 (b (w 9492991 l) (w 9492991 l))) (w 8126431 l))))) (w 2373247 (b (w 4194271 (b (w 4746493 (b (w 8126431 (b (d l) (d l))) (w 8126431
l))) (w 4746493 (b (w 8126431 l) (w 8126431 l))))) (w 4194271 (b (w 8126431 l) (w 8126431 l))))))))) (w 1048573 (b (d (w 2373247 (b (w 4194271 (b (w 4746493 (b (w 8126431 (b (d l)
(d l))) (w 8126431 l))) (w 4746493 (b (w 8126431 l) (w 8126431 l))))) (w 4194271 (b (w 8126431 l) (w 8126431 l)))))) (d (w 2373247 (b (w 4194271 (b (w 4746493 (b (w 8126431 l) (w
8126431 l))) (w 4746493 (b (w 8126431 l) (w 8126431 l))))) (w 4194271 (b (w 8126431 l) (w 8126431 l)))))))))) (w 1048447 (b (d (b (w 2373247 (b (w 4194271 l) (w 4194271 l))) (w
2373247 (b (w 4194271 l) (w 4194271 l))))) (d (w 2373247 (b (w 4194271 l) (w 4194271 l)))))))))) (w 507901 (b (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (w 2373247 (b
(w 2620927 (b (w 4194271 (b (w 4746493 (b (d (d (w 33554167 (b (d (d (d l))) (d (d (d l))))))) (d (d (w 33554167 (b (d l) (d l))))))) (w 4746493 (b (d (w 12058531 (b (d (d (d l)))
(d (d (w 67108351 l)))))) (d (w 12058531 (b (d (d l)) (d (d l))))))))) (w 4194271 (b (w 4746493 (b (w 7535167 (b (d (b (d (w 33554167 (b (d l) (d l)))) (d (w 33554167 (b (d l) (d
l)))))) (d (d (w 33554167 (b (d l) (d l))))))) (w 7535167 (b (d (b (d (w 33554167 l)) (d l))) (d (d l)))))) (w 4746493 (b (w 7535167 (b (d (b (d l) (d l))) (w 12058531 (b (d (d l))
(d (d l)))))) (w 7535167 (b (d (b (d l) (d l))) (w 12058531 (b (d l) (d l))))))))))) (w 2620927 (b (w 4194271 (b (d (w 9492991 (b (d (w 33554167 l)) (d (w 33554167 l))))) (d (w
9492991 (b (w 12058531 (b (d l) (d l))) (w 12058531 (b (d l) (d l)))))))) (w 4194271 (b (w 7535167 (b (w 9492991 (b (w 15070333 (b (d l) (d l))) (w 15070333 (b (d l) (d l))))) (w
9492991 (b (d l) (d l))))) (w 7535167 (b (w 9492991 (b (w 15070333 l) (w 15070333 l))) (w 9492991 (b (w 12058531 (b (d l) (d l))) (w 12058531 (b (d l) (d l))))))))))))) (w 2373247
(b (w 2620927 (b (w 4194271 (b (w 4746493 (b (d (d (w 33554167 l))) (d (d (w 33554167 l))))) (w 4746493 (b (d (w 12058531 (b (d l) (d l)))) (d (w 12058531 (b (d l) (d l)))))))) (w
4194271 (b (w 4746493 (b (w 7535167 (b (d (b (d l) (d l))) (d (d l)))) (w 7535167 (b (d (b (d l) (d l))) (d (d l)))))) (w 4746493 (b (w 7535167 (b (d l) (w 12058531 (b (d l) (d
l))))) (w 7535167 (b (d l) (w 12058531 (b l (d l))))))))))) (w 2620927 (b (w 4194271 (b (d (w 9492991 (b (d l) (d l)))) (d (w 9492991 (b (w 12058531 (b (d l) (d l))) (w 12058531 (b
l (d l)))))))) (w 4194271 (b (w 7535167 (b (w 9492991 (b (w 15070333 l) (w 15070333 l))) (w 9492991 (b (d l) (d l))))) (w 7535167 (b (w 9492991 l) (w 9492991 (b (w 12058531 l) (w
12058531 l))))))))))))) (w 2096893 (b (w 2373247 (b (w 2620927 (b (w 4194271 (b (w 4746493 (b (d (w 16777183 (b (w 33554167 l) (w 33554167 l)))) (d (w 16777183 l)))) (w 4746493 (b
(d (w 12058531 (b (w 16777183 l) (w 16777183 l)))) (d (w 12058531 l)))))) (w 4194271 (b (w 4746493 (b (w 7535167 (b (d l) (d l))) (w 7535167 (b (d l) (d l))))) (w 4746493 (b (w
7535167 (b (d l) (w 12058531 l))) (w 7535167 (b (d l) (w 12058531 l))))))))) (w 2620927 (b (w 4194271 (b (d (w 9492991 (b (w 16777183 l) (w 16777183 l)))) (d (w 9492991 l)))) (w
4194271 (b (w 7535167 (b (w 9492991 l) (w 9492991 l))) (w 7535167 (b l (w 9492991 l))))))))) (w 2373247 (b (w 2620927 (b (w 4194271 (b (w 4746493 (b (d (w 16777183 l)) (d (w
16777183 l)))) (w 4746493 (b (d (w 12058531 l)) (d l))))) (w 4194271 (b (w 4746493 (b (w 7535167 (b (d l) (d l))) (w 7535167 (b (d l) (d l))))) (w 4746493 (b (w 7535167 (b (d l) (w
12058531 l))) (w 7535167 (b l (w 12058531 l))))))))) (w 2620927 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (w 7535167 l) (w 7535167 l))))))))))) (w 1048573 (b (d (w 2373247 (b (w
2620927 (b (w 4194271 (b (w 4746493 (b (d (d l)) (d (d l)))) (w 4746493 (b (d (w 12058531 l)) (d l))))) (w 4194271 (b (w 4746493 (b (w 7535167 (b (d l) (d l))) (w 7535167 (b (d l)
(d l))))) (w 4746493 (b (w 7535167 (b (d l) (w 12058531 l))) (w 7535167 (b l (w 12058531 l))))))))) (w 2620927 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (w 7535167 l) (w 7535167
l)))))))) (d (w 2373247 (b (w 2620927 (b (w 4194271 (b (w 4746493 (b (d l) (d l))) (w 4746493 (b (d l) (d l))))) (w 4194271 (b (w 4746493 (b (w 7535167 l) (w 7535167 l))) (w
4746493 (b (w 7535167 l) (w 7535167 l))))))) (w 2620927 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (w 7535167 l) (w 7535167 l)))))))))))) (w 1048447 (b (d (b (w 2373247 (b (w
2620927 (b (w 4194271 (b (w 4746493 (b (d l) (d l))) (w 4746493 l))) (w 4194271 (b (w 4746493 l) (w 4746493 l))))) (w 2620927 (b (w 4194271 l) (w 4194271 l))))) (w 2373247 (b (w
2620927 (b (w 4194271 l) (w 4194271 l))) (w 2620927 (b (w 4194271 l) (w 4194271 l))))))) (d (w 2373247 (b (w 2620927 (b (w 4194271 l) (w 4194271 l))) (w 2620927 (b (w 4194271 l) (w
4194271 l)))))))))) (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (w 2373247 (b (w 2620927 (b (w 4194271 (b (w 4746493 (b (w 8126431 (b (d l) (d l))) (w 8126431 l))) (w
4746493 (b (w 8126431 l) (w 8126431 l))))) (w 4194271 (b (w 4746493 (b (w 7535167 l) (w 7535167 l))) (w 4746493 (b (w 7535167 l) (w 7535167 l))))))) (w 2620927 (b (w 4194271 (b (w
8126431 l) (w 8126431 l))) (w 4194271 (b (w 7535167 l) (w 7535167 l))))))) (w 2373247 (b (w 2620927 (b (w 4194271 (b (w 4746493 (b (w 8126431 l) (w 8126431 l))) (w 4746493 (b (w
8126431 l) (w 8126431 l))))) (w 4194271 (b (w 4746493 (b (w 7535167 l) (w 7535167 l))) (w 4746493 (b (w 7535167 l) (w 7535167 l))))))) (w 2620927 (b (w 4194271 (b (w 8126431 l) (w
8126431 l))) (w 4194271 (b (w 7535167 l) (w 7535167 l))))))))) (w 2096893 (b (w 2373247 (b (w 2620927 (b (w 4194271 (b (w 4746493 (b (w 8126431 l) (w 8126431 l))) (w 4746493 (b (w
8126431 l) (w 8126431 l))))) (w 4194271 (b (w 4746493 (b (w 7535167 l) (w 7535167 l))) (w 4746493 l))))) (w 2620927 (b (w 4194271 (b (w 8126431 l) (w 8126431 l))) (w 4194271 (b (w
7535167 l) (w 7535167 l))))))) (w 2373247 (b (w 2620927 (b (w 4194271 (b (w 4746493 (b (w 8126431 l) (w 8126431 l))) (w 4746493 l))) (w 4194271 l))) (w 2620927 (b (w 4194271 l) (w
4194271 l))))))))) (w 1048573 (b (d (w 2373247 (b (w 2620927 (b (w 4194271 (b (w 4746493 (b (w 8126431 l) (w 8126431 l))) (w 4746493 l))) (w 4194271 l))) (w 2620927 (b (w 4194271
l) (w 4194271 l)))))) (d (w 2373247 (b (w 2620927 (b (w 4194271 l) (w 4194271 l))) (w 2620927 (b (w 4194271 l) (w 4194271 l)))))))))) (w 1048447 (b (d (b (w 2373247 (b (w 2620927
(b (w 4194271 l) (w 4194271 l))) (w 2620927 l))) (w 2373247 (b (w 2620927 l) (w 2620927 l))))) (d (w 2373247 l)))))))))))) (w 262111 (b (w 470947 (b (w 524221 (b (w 524287 (b (d (b
(d (w 2373247 (b (w 4194271 (b (w 4746493 (b u (d (d (w 29198713 (b (w 33554167 (b (d (d l)) (d (d l)))) (w 33554167 (b (d (d l)) (d (d l)))))))))) (w 4746493 (b (w 8126401 (b (d
(b (d (d (d (d (d l))))) (d (d (d (d l)))))) (d (w 29198713 (b (d (w 67108351 (b (d l) (d l)))) (d (w 67108351 (b (d l) (d l))))))))) (w 8126401 (b (d (b (d (d l)) (d (d l)))) (d
(w 29198713 (b (d l) (d l)))))))))) (w 4194271 (b (d (w 9492991 (b (d (w 29198713 (b (w 33554167 l) (w 33554167 l)))) (d (w 29198713 l))))) (w 8126401 (b (w 9492991 (b (w 16252801
(b (d l) (d l))) (w 16252801 (b (d l) (d l))))) (w 9492991 (b (d (w 29198713 l)) (d l)))))))))) (d (w 2373247 (b (w 4194271 (b (w 4746493 (b (d (w 16777183 (b (w 29198713 l) (w
29198713 l)))) (d (w 16777183 l)))) (w 4746493 (b (w 8126401 (b (d l) (d l))) (w 8126401 (b (d l) (d l))))))) (w 4194271 (b (d (w 9492991 (b (w 16777183 l) (w 16777183 l)))) (w
8126401 (b (w 9492991 l) (w 9492991 l)))))))))) (d (d (w 2373247 (b (w 4194271 (b (w 4746493 l) (w 4746493 l))) (w 4194271 l))))))) (w 524287 (b (d (b (d (w 2373247 (b (w 4194271
(b (w 4746493 (b (d l) (d l))) (w 4746493 (b (w 8126401 l) (w 8126401 l))))) (w 4194271 (b (d l) (w 8126401 l)))))) (d (w 2373247 (b (w 4194271 (b (w 4746493 (b (d l) (d l))) (w
4746493 (b (w 8126401 l) (w 8126401 l))))) (w 4194271 (b (d l) (w 8126401 l)))))))) (d (d (w 2373247 (b (w 4194271 l) (w 4194271 l))))))))) (w 524221 (b (w 524287 (b (w 730111 (b
(w 1048573 (b (d (w 2373247 (b (w 2620927 (b (w 4194271 (b (w 4746493 (b (d (d (w 23363551 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))))) (d (d (w 23363551 (b (w
33554167 l) (w 33554167 l))))))) (w 4746493 (b (d (d (w 23363551 (b (d l) (d l))))) (d (d (w 23363551 l))))))) (w 4194271 (b (w 4746493 (b (d (d (w 23363551 l))) (d (d l)))) (w
4746493 (b (d (d l)) (d (d l)))))))) (w 2620927 (b (w 4194271 (b (d (w 9492991 (b (d l) (d l)))) (d (w 9492991 (b (d l) (d l)))))) (w 4194271 (b (d (w 9492991 (b (d l) (d l)))) (d
(w 9492991 (b (d l) (d l))))))))))) (d (w 2373247 (b (w 2620927 (b (w 4194271 (b (w 4746493 (b (d (w 16777183 l)) (d (w 16777183 l)))) (w 4746493 (b (d (w 16777183 l)) (d l))))) (w
4194271 (b (w 4746493 (b (d l) (d l))) (w 4746493 (b (d l) (d l))))))) (w 2620927 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l)))))))))) (w 1048573 (b (d (w 2373247 (b
(w 2620927 (b (w 4194271 (b (w 4746493 (b (d (d l)) (d l))) (w 4746493 (b (w 8126401 (b (d l) (w 12058531 l))) (w 8126401 (b l (w 12058531 l))))))) (w 4194271 (b (w 4746493 (b (w
7535167 (b (d l) (d l))) (w 7535167 (b l (d l))))) (w 4746493 (b (w 7535167 (b l (w 8126401 l))) (w 7535167 l))))))) (w 2620927 (b (w 4194271 (b (d l) (w 8126401 l))) (w 4194271 (b
(w 7535167 l) (w 7535167 l)))))))) (d (w 2373247 (b (w 2620927 (b (w 4194271 (b (w 4746493 (b (d l) (d l))) (w 4746493 (b (w 8126401 l) (w 8126401 l))))) (w 4194271 (b (w 4746493
(b (w 7535167 l) (w 7535167 l))) (w 4746493 (b (w 7535167 l) (w 7535167 l))))))) (w 2620927 (b (w 4194271 (b (d l) (w 8126401 l))) (w 4194271 (b (w 7535167 l) (w 7535167
l)))))))))))) (w 730111 (b (d (w 2373247 (b (w 2620927 (b (w 4194271 l) (w 4194271 l))) (w 2620927 (b (w 4194271 l) (w 4194271 l)))))) (d (w 2373247 (b (w 2620927 (b (w 4194271 l)
(w 4194271 l))) (w 2620927 (b (w 4194271 l) (w 4194271 l)))))))))) (w 524287 (b (w 730111 (b (w 1048573 (b (d (w 2373247 (b (w 2620927 (b (w 4194271 (b (w 4746493 (b (d l) (d l)))
(w 4746493 (b (d l) (d l))))) (w 4194271 (b (w 4746493 (b (d l) (d l))) (w 4746493 (b (d l) (d l))))))) (w 2620927 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l))))))))
(d (w 2373247 (b (w 2620927 (b (w 4194271 (b (w 4746493 l) (w 4746493 l))) (w 4194271 l))) (w 2620927 (b (w 4194271 l) (w 4194271 l)))))))) (w 1048573 (b (d (w 2373247 (b (w
2620927 (b (w 4194271 (b (w 4746493 l) (w 4746493 l))) (w 4194271 l))) (w 2620927 (b (w 4194271 l) (w 4194271 l)))))) (d (w 2373247 (b (w 2620927 (b (w 4194271 l) (w 4194271 l)))
(w 2620927 (b (w 4194271 l) (w 4194271 l)))))))))) (w 730111 (b (d (w 2373247 l)) (d (w 2373247 l)))))))))) (w 470947 (b (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (w
2373247 (b (w 4194271 l) (w 4194271 l))) (w 2373247 (b (w 4194271 l) (w 4194271 l))))) (w 2096893 (b (w 2373247 (b (w 4194271 l) (w 4194271 l))) (w 2373247 (b (w 4194271 l) (w
4194271 l))))))) (w 1048573 (b (d (w 2373247 (b (w 4194271 l) (w 4194271 l)))) (d (w 2373247 l)))))) (w 1048447 (b (d l) (d l))))) (w 524287 (b (w 730111 (b (w 1048447 (b (w
1048573 (b (w 2096893 (b (w 2373247 (b (w 2620927 (b (w 4194271 l) (w 4194271 l))) (w 2620927 (b (w 4194271 l) (w 4194271 l))))) (w 2373247 (b (w 2620927 (b (w 4194271 l) (w
4194271 l))) (w 2620927 l))))) (w 2096893 (b (w 2373247 l) (w 2373247 l))))) (w 1048573 (b (d (w 2373247 l)) (d l))))) (w 1048447 (b (w 1048573 (b (w 2096893 (b (w 2373247 (b (w
2620927 (b (w 4194271 l) (w 4194271 l))) (w 2620927 l))) (w 2373247 l))) (w 2096893 l))) (w 1048573 (b (d l) (d l))))))) (w 730111 (b (w 1048447 (b (d l) (d l))) (w 1048447 (b (d
l) (d l))))))))))))) (w 253951 (b (w 262111 (b (w 470947 (b (w 507901 (b (w 524221 (b (w 524287 (b (d (b (d (w 2373247 (b (d (b (d l) (d l))) (d (d l))))) (d (w 2373247 (b (d l) (d
l)))))) (d (d (w 2373247 l))))) (w 524287 (b (d (b (d (w 2373247 (b (d l) (d l)))) (d (w 2373247 (b (d l) (d l)))))) (d (d l)))))) (w 524221 (b (w 524287 (b (d (b (d (w 2373247 (b
(d l) (d l)))) (d (w 2373247 (b (d l) (d l)))))) (d (d l)))) (w 524287 (b (d (b (d (w 2373247 l)) (d l))) (d (d l)))))))) (w 507901 (b (w 524221 (b (w 524287 (b (d (b (d (w 2373247
(b (w 2620927 (b (w 4746493 l) (w 4746493 l))) (w 2620927 (b (d l) (d l)))))) (d (w 2373247 (b (w 2620927 (b (w 4746493 l) (w 4746493 l))) (w 2620927 (b (d l) (d l)))))))) (d (d
l)))) (w 524287 (b (d (b (d (w 2373247 (b (w 2620927 l) (w 2620927 l)))) (d (w 2373247 l)))) (d (d l)))))) (w 524221 (b (w 524287 (b (d (b (d (w 2373247 (b (w 2620927 l) (w 2620927
l)))) (d (w 2373247 l)))) (d (d l)))) (w 524287 (b (d (b (d l) (d l))) (d (d l)))))))))) (w 470947 (b (w 507901 (b (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 l) (w 2096893
l))) (w 1048573 (b (d l) (d l))))) (w 1048447 (b (d l) (d l))))) (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 l) (w 2096893 l))) (w 1048573 (b (d l) (d l))))) (w 1048447
l))))) (w 507901 (b (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 l) (w 2096893 l))) (w 1048573 (b (d l) (d l))))) (w 1048447 (b (d l) (d l))))) (w 524287 (b (w 1048447 (b (w
1048573 (b (w 2096893 l) (w 2096893 l))) (w 1048573 (b (d l) (d l))))) (w 1048447 l))))))))) (w 262111 (b (w 470947 (b (w 524221 (b (w 524287 (b (d (b (d l) (d l))) (d (d l)))) (w
524287 (b (d (b (d l) (d l))) (d l))))) (w 524221 (b (w 524287 (b (w 730111 (b (w 1048573 (b (d l) (d l))) (w 1048573 (b (d l) (d l))))) (w 730111 (b (d l) (d l))))) (w 524287 (b
(w 730111 (b (w 1048573 (b (d l) (d l))) (w 1048573 (b (d l) (d l))))) (w 730111 (b (d l) (d l))))))))) (w 470947 (b (w 524287 (b (w 1048447 l) (w 1048447 l))) (w 524287 (b (w
730111 (b (w 1048447 l) (w 1048447 l))) (w 730111 l)))))))))))))))))) (w 26863 (b (d (w 63487 (b (d (w 131071 (b (w 262111 (b (d (b (w 524287 (b (d (b (d (w 2620927 (b (w 4194271
(b (d l) (d l))) (w 4194271 (b (w 5200903 l) (w 5200903 l)))))) (d (w 2620927 (b (w 4194271 l) (w 4194271 l)))))) (d (d (w 2620927 l))))) (w 524287 (b (d (b (d (w 2620927 (b (w
4194271 l) (w 4194271 l)))) (d (w 2620927 (b (w 4194271 l) (w 4194271 l)))))) (d (d l)))))) (d (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 l) (w 2096893 l))) (w 1048573 (b
(d l) (d l))))) (w 1048447 (b (d l) (d l)))))))) (w 262111 (b (d (b (w 524287 (b (d (b (d l) (d l))) (d l))) (w 524287 (b (d (b (d l) (d l))) (d l))))) (d (w 524287 (b (w 1048447
l) (w 1048447 l))))))))) (d (w 131071 (b (w 253951 (b (w 262111 (b (w 507901 (b (w 524221 (b (w 524287 (b (d (b (d l) (d l))) (d l))) (w 524287 (b (d (b (d l) (d l))) (d l))))) (w
524221 (b (w 524287 (b (d (b (d l) (d l))) (d l))) (w 524287 (b (d l) (d l))))))) (w 507901 (b (w 524287 (b (w 1048447 l) (w 1048447 l))) (w 524287 (b (w 1048447 l) (w 1048447
l))))))) (w 262111 (b (d (b (w 524287 (b (d l) (d l))) (w 524287 (b (d l) (d l))))) (d (w 524287 (b (w 1048447 l) (w 1048447 l)))))))) (w 253951 (b (w 262111 (b (w 507901 l) (w
507901 l))) (w 262111 (b (d l) (d l))))))))))) (w 45631 (b (w 74167 (b (w 131071 (b (w 262111 (b (d (b (w 524287 (b (d l) (d l))) (w 524287 (b (d l) (d l))))) (d l))) (w 262111 (b
(d l) (d l))))) (w 131071 (b (w 149503 (b (w 262111 (b (d l) (d l))) (w 262111 (b (d l) (d l))))) (w 149503 (b (w 262111 (b (d l) (d l))) (w 262111 (b (d l) (d l))))))))) (w 63487
(b (w 74167 (b (w 94207 (b (w 131071 (b (w 262111 (b (d (b (w 524287 (b (d l) (d l))) (w 524287 (b (d l) (d l))))) (d (w 524287 (b (w 1048447 l) (w 1048447 l)))))) (w 262111 (b (d
l) (d l))))) (w 131071 (b (w 262111 (b (w 470947 (b l (w 524221 l))) (w 470947 l))) (w 262111 (b (w 470947 l) (w 470947 l))))))) (w 94207 (b (w 131071 (b (w 149503 (b (w 262111 (b
(d (b (w 524287 (b (d l) (d l))) (w 524287 (b (d l) (d l))))) (d (w 524287 (b (w 1048447 l) (w 1048447 l)))))) (w 262111 (b (d l) (d l))))) (w 149503 (b (w 262111 (b (d l) (d l)))
(w 262111 (b (d l) (d l))))))) (w 131071 (b (w 149503 (b (w 262111 (b (w 470947 l) (w 470947 l))) (w 262111 (b (w 429823 l) (w 429823 l))))) (w 149503 (b (w 262111 (b (w 470947 l)
(w 470947 l))) (w 262111 (b (w 429823 l) (w 429823 l))))))))))) (w 74167 (b (w 94207 (b (w 131071 (b (w 253951 (b (w 262111 (b (w 507901 l) (w 507901 l))) (w 262111 (b (d l) (d
l))))) (w 253951 (b (w 262111 (b (w 507901 l) (w 507901 l))) (w 262111 (b (d l) (d l))))))) (w 131071 (b (w 253951 (b (w 262111 (b (w 470947 l) (w 470947 l))) (w 262111 (b (w
470947 l) (w 470947 l))))) (w 253951 l))))) (w 94207 (b (w 131071 (b (w 149503 (b (w 253951 (b (w 262111 (b (w 507901 l) (w 507901 l))) (w 262111 (b (d l) (d l))))) (w 253951 (b (w
262111 (b (w 507901 l) (w 507901 l))) (w 262111 (b (d l) (d l))))))) (w 149503 (b (w 253951 (b (w 262111 (b (w 507901 l) (w 507901 l))) (w 262111 (b (d l) (d l))))) (w 253951 (b (w
262111 (b (w 507901 l) (w 507901 l))) (w 262111 l))))))) (w 131071 (b (w 149503 (b (w 253951 (b (w 262111 (b (w 470947 l) (w 470947 l))) (w 262111 (b (w 362203 l) (w 362203 l)))))
(w 253951 (b (w 262111 (b (w 429823 l) (w 429823 l))) (w 262111 (b (w 362203 l) (w 362203 l))))))) (w 149503 (b (w 253951 l) (w 253951 l))))))))))))))))))))) (w 9343 (b (d (d (w
45631 (b (d (w 131071 (b (d l) (d l)))) (w 63487 (b (w 94207 (b (w 131071 (b (d (d l)) (d l))) (w 131071 (b (d l) (d l))))) (w 94207 (b (w 131071 (b (w 253951 l) (w 253951 l))) (w
131071 (b (w 253951 l) (w 253951 l))))))))))) (w 18541 (b (d (w 45631 (b (d l) (w 63487 (b (w 94207 (b (w 131071 l) (w 131071 l))) (w 94207 l)))))) (w 26863 (b (d (w 63487 (b (d l)
(d l)))) (w 45631 (b (w 74167 l) (w 63487 (b (w 74167 (b l (w 94207 l))) (w 74167 l))))))))))))))) (w 5839 (b (w 7873 (b (w 8191 (b u (w 11677 (b (d (d (w 62983 (b u (w 94207 (b u
(w 131071 (b u (d (d (w 524287 (b (d (b (d (w 2897263 (b (d l) (d l)))) (d (w 2897263 l)))) (d (d l)))))))))))))) (d (d (w 62983 (b (w 94207 (b (w 131071 (b (d l) (d l))) (w 131071
l))) (w 94207 (b (w 131071 l) (w 131071 l))))))))))) (w 8191 (b (w 11677 (b (w 16381 (b u (d (w 45631 (b u (w 63487 (b u (w 94207 (b (w 131071 (b u (w 253951 (b u (w 262111 (b u (d
(w 524287 (b u (w 723973 (b u (w 1048447 (b (d (b u (d (d (d (w 23928577 (b u (w 32251903 (b u (d (w 65003713 (b u (w 95657983 (b u (d (w 260046847 (b (d (d (w 1530527743 (b u (w
1531428991 (b u (w 2147483647 (b u (w 4260888607 (b (d (d (d (d l)))) (w 4261412863 (b (d (w 8588877823 (b (d (d (d (d (d l))))) (d (d (d (d l))))))) (d (w 8588877823 (b (d (d (d
l))) (d (d l))))))))))))))))) (d (w 741785917 (b (d (b (w 1530527743 (b (w 2147483647 (b (d (w 8588877823 (b (w 12244221943 l) (w 12244221943 l)))) (d (w 8588877823 l)))) (w
2147483647 (b (d (w 8588877823 l)) (d (w 8588877823 l)))))) (w 1530527743 (b (w 2147483647 (b (d (w 8588877823 l)) (d (w 8588877823 l)))) (w 2147483647 (b (d (w 8588877823 l)) (d
l))))))) (d (w 1530527743 (b (w 1531428991 (b (w 2147483647 (b (w 3062857981 (b (d (w 8588877823 l)) (d l))) (w 3062857981 (b (d l) (d l))))) (w 2147483647 (b (w 4260888607 (b (d
l) (w 4261412863 (b (d l) (d l))))) (w 4260888607 l))))) (w 1531428991 (b (w 2147483647 (b (w 2965397503 (b (w 3062857981 (b (d l) (d l))) (w 3062857981 (b (d l) (d l))))) (w
2965397503 (b (w 3062857981 l) (w 3062857981 (b (d l) (d l))))))) (w 2147483647 (b (w 2965397503 (b (w 4260888607 l) (w 4260888607 l))) (w 2965397503 (b (w 4260888607 l) (w
4260888607 l)))))))))))))))))))))))))))))) (d (d (d (d l))))))))))))))))) (w 131071 (b (w 253951 (b (w 262111 (b u (w 507901 (b u (w 524287 (b u (w 1048447 (b u (d (w 2991103 (b u
(w 4194271 (b u (w 8126431 (b u (w 12058531 (b u (d (w 32505727 (b u (w 33292033 (b u (d (w 67108351 (b u (w 95657983 (b u (d (d (w 545736271 (b (d (w 2147205121 (b (w 2147483647
(b (d l) (d l))) (w 2147483647 (b (d l) (d l)))))) (d (w 1495263487 (b (w 1530527743 (b (w 2147205121 (b (w 2147483647 (b (w 4261412863 l) (w 4261412863 l))) (w 2147483647 (b (w
4261412863 l) (w 4261412863 l))))) (w 2147205121 (b (w 2147483647 (b (w 4261412863 l) (w 4261412863 l))) (w 2147483647 (b (w 4261412863 l) (w 4261412863 l))))))) (w 1530527743 (b
(w 2147205121 (b (w 2147483647 (b (w 2967163483 (b (d l) (w 4261412863 l))) (w 2967163483 (b l (w 4261412863 l))))) (w 2147483647 (b (w 2967163483 (b (d l) (w 3086984191 (b (w
4261412863 l) (w 4261412863 l))))) (w 2967163483 (b l (w 3086984191 (b l (w 4261412863 l))))))))) (w 2147205121 (b (w 2147483647 (b (w 2182945087 (b (d l) (w 2967163483 (b l (w
4261412863 l))))) (w 2182945087 (b l (w 2967163483 l))))) (w 2147483647 (b (w 2182945087 (b (d l) (w 2967163483 (b l (w 3086984191 (b (w 4261412863 l) (w 4261412863 l))))))) (w
2182945087 (b (d l) (w 2967163483 l))))))))))))))))))))))))))))))))))))))))))) (w 262111 (b (w 362203 (b u (w 524221 (b u (w 524287 (b u (w 723973 (b u (w 730111 (b u (d (d (w
2991103 (b u (w 4194271 (b u (w 5795263 (b u (w 8126401 (b (d (b u (d (d (w 95657983 (b u (d (d (w 545736271 (b (d (w 2147483647 (b (d l) (d l)))) (d (w 1530527743 (b (w 2064105853
(b (w 2147483647 (b (d l) (d l))) (w 2147483647 (b (w 3062504923 (b (d l) (w 4261412863 l))) (w 3062504923 l))))) (w 2064105853 (b (w 2147483647 (b (d l) (d l))) (w 2147483647 (b
(w 2182945087 (b (d l) (w 3062504923 (b l (w 4261412863 l))))) (w 2182945087 (b l (w 3062504923 l)))))))))))))))))))) (w 12058531 (b (d (w 32251903 (b (d (w 95657983 (b (d (d (d (d
(w 2147483647 (b (d l) (d l))))))) (d (d (d (d l))))))) (d (w 95657983 (b (d (w 260046847 (b (d l) (d l)))) (d (w 260046847 (b (d l) (d l)))))))))) (d (w 32251903 (b (d (w 67108351
(b (w 95657983 (b (d (d l)) (d l))) (w 95657983 (b (d l) (d l)))))) (w 33292033 (b (w 33302803 (b (d (d (d l))) (d (w 95657983 (b (w 186908671 l) (w 186908671 l)))))) (w 33302803
(b (d (w 67108351 (b (d (w 266422423 l)) (d l)))) (d (w 67108351 (b (w 95657983 (b (w 186908671 l) (w 186908671 l))) (w 95657983 (b (w 186908671 l) (w 186908671
l))))))))))))))))))))))))))))))))))) (w 362203 (b (w 524287 (b u (w 1048447 (b (d (b u (d (w 4194271 (b u (d (d (d (d l))))))))) (d (d (w 4194271 (b (d (d l)) (d (d l)))))))))) (w
524287 (b (w 723973 (b (w 1048447 (b u (w 1048573 (b u (d (w 2991103 (b (w 4194271 (b (d (d (w 16777183 (b (w 23928823 (b u (w 33554167 (b u (d (d (d (d (d l))))))))) (w 23928823
(b (w 33554167 (b (d (d (d (d (d (w 1073733343 (b (d l) (d l)))))))) (d (d (d (d l)))))) (w 33554167 (b (d (d (d l))) (d (d (d l))))))))))) (d (d (w 16777183 (b (w 23928823 (b (d
(w 67108351 l)) (d (w 67108351 l)))) (w 23928823 (b (d (w 67108351 l)) (d l))))))))) (w 4194271 (b (d (d (w 16777183 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d
l))))))) (d (w 12058531 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (w 33292033 l) (w 33292033 l))))))))))))))) (w 730111 (b (w 1048447 (b u (w 1048573 (b u (d (w 4194271 (b (d
(d (w 16777183 (b (w 23363551 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))) (w 23363551 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d l) (d l))))))))) (d (d (w
16777183 (b (w 23363551 (b (w 33292033 l) (w 33292033 l))) (w 23363551 (b (w 33292033 l) (w 33292033 l)))))))))))))) (w 1048447 (b (w 1048573 (b (w 2096893 (b u (w 2991103 (b u (w
4194271 (b u (w 5795263 (b u (w 8126401 (b (d (b u (d (d (w 95657983 (b u (d (d (w 545736271 (b (d (w 2147477503 (b (w 2147483647 (b (d (w 8588877823 l)) (d l))) (w 2147483647 (b
(d l) (d l)))))) (d (w 1530527743 (b (w 2064105853 (b (w 2147477503 (b (w 2147483647 (b (d (w 8588877823 l)) (d l))) (w 2147483647 (b (d l) (d l))))) (w 2147477503 (b (w 2147483647
(b (w 4260888607 (b l (w 4261412863 (b (d l) (d l))))) (w 4260888607 l))) (w 2147483647 (b (w 4260888607 l) (w 4260888607 l))))))) (w 2064105853 (b (w 2147477503 (b (w 2147483647
(b (d l) (d l))) (w 2147483647 (b (d l) (d l))))) (w 2147477503 (b (w 2147483647 (b (w 2182945087 (b (d l) (w 4260888607 l))) (w 2182945087 (b (d l) (w 4260888607 l))))) (w
2147483647 (b (w 2182945087 (b (d l) (w 4260888607 l))) (w 2182945087 (b (d l) (w 4260888607 l)))))))))))))))))))))) (w 12058531 (b (d (w 32251903 (b (d (w 95657983 (b (d (d (d (d
(w 2147477503 (b (w 2147483647 (b (d (w 8588877823 l)) (d l))) (w 2147483647 (b (d l) (d l))))))))) (d (d (d (d l))))))) (d (w 65003713 (b (w 95657983 (b (d (d (d l))) (d (d (d
l))))) (w 95657983 (b (d (w 260046847 (b (d l) (d l)))) (d (w 260046847 (b (d l) (d l)))))))))))) (d (w 32251903 (b (d (w 67108351 (b (w 95657983 (b (d (d l)) (d (d l)))) (w
95657983 (b (d l) (d l)))))) (w 33292033 (b (w 33302803 (b (d (d (d l))) (w 65003713 (b (w 95657983 (b (d (d l)) (d l))) (w 95657983 (b (w 186908671 l) (w 186908671 l))))))) (w
33302803 (b (d (w 67108351 (b (d (w 266422423 l)) (d (w 266422423 l))))) (w 65003713 (b (w 67108351 (b (w 95657983 (b (d l) (d l))) (w 95657983 (b (d l) (d l))))) (w 67108351 (b (w
95657983 (b (w 186908671 l) (w 186908671 l))) (w 95657983 (b (w 186908671 l) (w 186908671 l)))))))))))))))))))))))))) (w 2096893 (b (w 2991103 (b (w 4194271 (b (d (d (w 16777183 (b
u (w 23928823 (b u (w 32505793 (b (w 33554167 (b u (d (w 95657983 (b u (d (d (d (d (w 1530527743 (b (w 2147483647 (b (d (w 6125778943 (b (w 12244221943 (b (d (d l)) (d l))) (w
12244221943 (b (d l) (d l)))))) (d (w 6125778943 (b (w 12244221943 (b (d l) (d l))) (w 12244221943 l)))))) (w 2147483647 (b (d (w 6125778943 (b (d l) (d l)))) (d (w 6125778943 (b
(d l) (d l))))))))))))))))) (w 33554167 (b (d (w 95657983 (b u (d (w 260046847 (b u (w 520029463 (b (d (w 1073733343 (b (w 1530527743 (b u (w 2147483647 (b u (d (w 6125778943 (b u
(d (d (d (d (d (d l))))))))))))) (w 1530527743 (b (w 2147483647 (b u (d (w 6125778943 (b (w 12244221943 (b (d (d (d (d l)))) (d (d (d l))))) (w 12244221943 (b (d (d (d l))) (d (d
l))))))))) (w 2147483647 (b (d (w 6125778943 (b (d (d (d l))) (d (d (d l)))))) (d (w 6125778943 (b (d (d l)) (d (d l)))))))))))) (d (w 1073733343 (b (w 1530527743 (b (w 2147483647
(b (d (w 6125778943 (b (w 12244221943 (b (d (d l)) (d (d l)))) (w 11868696703 (b (w 12244221943 (b (d l) (d l))) (w 12244221943 (b (d l) (d l)))))))) (d (w 6125778943 (b (w
12244221943 (b (d l) (d l))) (w 11868696703 (b l (w 12244221943 l)))))))) (w 2147483647 (b (w 2965397503 (b (d (w 6125778943 (b (d (d l)) (d (d l))))) (d (w 6125778943 (b (d (d l))
(w 11868696703 (b l (d l)))))))) (w 2965397503 (b (d (w 6125778943 (b (d l) (d l)))) (d (w 6125778943 (b (d l) (w 11868696703 l)))))))))) (w 1530527743 (b (w 2147483647 (b (d (w
6125778943 (b (w 12244221943 l) (w 11868696703 l)))) (d (w 6125778943 (b (w 12244221943 l) (w 11868696703 l)))))) (w 2147483647 (b (w 2965397503 (b (d (w 6125778943 (b (d l) (d
l)))) (d (w 6125778943 (b (d l) (w 11868696703 l)))))) (w 2965397503 (b (d l) (d l)))))))))))))))))) (d (w 95657983 (b (d (w 260046847 (b (d (d l)) (w 520029463 (b (d l) (d l))))))
(d (w 260046847 (b (d (d l)) (w 520029463 l))))))))))))))))) (w 8126401 (b (d (b (w 16777183 (b (w 23928823 (b u (d (w 95657983 (b (d (d (d (d l)))) (d (d (d l)))))))) (w 23928823
(b (d (w 95657983 (b (d (d (d l))) (d (d l))))) (d (w 95657983 (b (d l) (d l)))))))) (w 16777183 (b (w 23928823 (b (d (w 95657983 (b (d (d (d l))) (d (d l))))) (d (w 95657983 (b (d
l) (d l)))))) (w 23928823 (b (d (w 95657983 (b (d l) (d l)))) (d (w 95657983 l)))))))) (d (w 16777183 (b (w 23928823 (b (d (w 67108351 (b (w 95657983 (b (d l) (d l))) (w 95657983
l)))) (d (w 67108351 (b (w 95657983 l) (w 95657983 l)))))) (w 23928823 (b (w 32505793 (b (d (w 67108351 (b (w 95657983 l) (w 95657983 l)))) (d (w 67108351 (b (w 95657983 l) (w
95657983 l)))))) (w 32505793 (b (d l) (d l)))))))))))) (w 4194271 (b (w 5795263 (b (d (w 16777183 (b (w 33554167 (b (d (w 95657983 (b (d l) (d l)))) (d (w 95657983 (b (d l) (d
l)))))) (w 33554167 (b (d (w 95657983 l)) (d (w 95657983 l))))))) (d (w 16777183 (b (w 32251903 (b (w 33554167 (b (d l) (d l))) (w 33302803 (b (w 33554167 (b (d l) (d l))) (w
33554167 (b (d l) (d l))))))) (w 32251903 (b (w 33554167 (b (d l) (d l))) (w 32505793 (b (w 33554167 (b (d l) (d l))) (w 33302803 (b (w 33554167 (b (d l) (d l))) (w 33554167 (b (d
l) (d l)))))))))))))) (w 5795263 (b (d (w 16777183 (b (d (w 67108351 l)) (d l)))) (w 8126401 (b (d (b (w 16777183 (b (d (d l)) (d (d l)))) (w 16777183 (b (d (d l)) (d l))))) (w
12058531 (b (w 16777183 (b (w 32251903 (b (d l) (d l))) (w 32251903 l))) (w 16777183 (b (w 32251903 (b l (w 33292033 l))) (w 32251903 l))))))))))))) (w 2991103 (b (w 4194271 (b (d
(d (w 16777183 (b (w 23928823 (b (w 33554167 (b (w 65003713 l) (w 65003713 l))) (w 33554167 (b (w 65003713 l) (w 65003713 l))))) (w 23928823 (b (w 32505793 (b l (w 33554167 (b (w
65003713 l) (w 65003713 l))))) (w 32505793 l))))))) (w 8126401 (b (d (b (w 16777183 (b (w 23928823 (b (d l) (d l))) (w 23928823 (b (d l) (d l))))) (w 16777183 (b (w 23928823 (b (d
l) (d l))) (w 23928823 l))))) (d (w 16777183 (b (w 23928823 l) (w 23928823 l)))))))) (w 4194271 (b (w 5795263 (b (d (w 16777183 (b (w 33554167 l) (w 33554167 l)))) (d (w 16777183
(b (w 32251903 l) (w 32251903 l)))))) (w 5795263 (b (d (w 16777183 l)) (w 8126401 (b (d (b (w 16777183 (b (d l) (d l))) (w 16777183 l))) (w 12058531 (b (w 16777183 l) (w 16777183
l))))))))))))))) (w 1048573 (b (d (w 2991103 (b (w 4194271 (b (d (d (w 23928823 (b (w 33554167 (b (d l) (d l))) (w 33554167 l))))) (w 8126401 (b (d (b (w 23928823 (b (d l) (d l)))
(w 23928823 l))) (d (w 23928823 l)))))) (w 4194271 (b (w 5795263 (b (d (d l)) (d (d l)))) (w 5795263 (b (d (d l)) (w 8126401 (b (d (b (d l) (d l))) (w 12058531 (b (d l) (w 23360731
l)))))))))))) (d (w 2991103 (b (w 4194271 (b (d (d l)) (w 8126401 (b (d l) (d l))))) (w 4194271 (b (w 5795263 (b (d l) (d l))) (w 5795263 (b (d l) (w 8126401 (b (d l) (w 12058531
l)))))))))))))))))) (w 723973 (b (w 1048447 (b (d (b (w 2991103 (b (w 4194271 (b (d (d (w 23928823 l))) (d (d l)))) (w 4194271 (b (d (d l)) (d (w 12058531 (b l (d l)))))))) (w
2991103 (b (w 4194271 (b (d (d l)) (d (d l)))) (w 4194271 (b (d (d l)) (d (w 12058531 l)))))))) (d (w 2991103 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l)))))))) (w
730111 (b (w 1048447 (b (d (b (d (w 4194271 (b (d (d l)) (d (d l))))) (d (w 4194271 (b (d (d l)) (d (d l))))))) (d (d (w 4194271 (b (d l) (d l))))))) (w 1048447 (b (d (b (w 2991103
(b (w 4194271 (b (d l) (w 8126401 l))) (w 4194271 (b (w 5795263 (b l (d l))) (w 5795263 (b l (w 8126401 l))))))) (w 2991103 (b (w 4194271 (b (d l) (w 8126401 l))) (w 4194271 (b (w
5795263 (b l (d l))) (w 5795263 l))))))) (d (w 2991103 (b (w 4194271 l) (w 4194271 l)))))))))))))))))) (w 253951 (b (w 262111 (b (w 507901 (b (w 524221 (b u (w 524287 (b u (d (d (w
2991103 (b (d (d l)) (d (d l)))))))))) (w 524221 (b (w 524287 (b (d (b u (d (w 2991103 (b u (d (w 8126431 (b u (d (w 16777183 (b u (w 32505727 (b u (w 48228331 (b u (w 95657983 (b
u (d (d (w 545736271 (b (d (w 2147483647 (b (d (d l)) (d l)))) (d (w 1495263487 (b (w 1530527743 (b (w 2130434143 (b (w 2147483647 (b (d (d l)) (d l))) (w 2147483647 (b (w
4261412863 (b (d l) (d l))) (w 4261412863 l))))) (w 2130434143 (b (w 2147483647 (b (d l) (d l))) (w 2147483647 (b (w 4261412863 l) (w 4261412863 l))))))) (w 1530527743 (b (w
2130434143 (b (w 2147483647 (b (d (d l)) (d l))) (w 2147483647 (b (w 2967163483 (b (d l) (w 4261412863 (b (d l) (w 6124998163 l))))) (w 2967163483 (b l (w 4261412863 l))))))) (w
2130434143 (b (w 2147483647 (b (d l) (d l))) (w 2147483647 (b (w 2182945087 (b (d l) (w 2967163483 (b (d l) (w 4261412863 l))))) (w 2182945087 (b (d l) (w 2967163483 (b l (w
4261412863 l))))))))))))))))))))))))))))))))))) (d (d (w 2991103 (b (d (w 8126431 l)) (d (w 8126431 l)))))))) (w 524287 (b (d (b (d (w 2991103 (b (d (w 8126431 (b (d (b (w 23928823
(b (d l) (d l))) (w 23928823 (b (d l) (d l))))) (d (w 23928823 l))))) (d (w 8126431 (b (d (b (d l) (d l))) (d (d l)))))))) (d (w 2991103 (b (d (w 8126431 (b (d l) (d l)))) (d (w
8126431 (b (d l) (d l))))))))) (d (d (w 2991103 (b (d l) (d l))))))))))) (w 507901 (b (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (w 2991103 (b (d (d (d l))) (d (d l))))
(w 2991103 (b (d (d l)) (d (d l)))))) (w 2096893 (b (w 2991103 (b (d (d l)) (d (d l)))) (w 2991103 (b (d l) (d l))))))) (w 1048573 (b (d (w 2991103 (b (d l) (d l)))) (d (w 2991103
(b (d l) (d l)))))))) (w 1048447 (b (d (b (w 2991103 (b (d l) (d l))) (w 2991103 l))) (d (w 2991103 l)))))) (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (w 2991103 (b (d
l) (d l))) (w 2991103 (b (d l) (d l))))) (w 2096893 (b (w 2991103 (b (d l) (d l))) (w 2991103 (b (d l) (d l))))))) (w 1048573 (b (d (w 2991103 (b (d l) (d l)))) (d (w 2991103
l)))))) (w 1048447 (b (d l) (d l))))))))) (w 262111 (b (w 362203 (b (w 524221 (b (w 524287 (b (d (b (d (d (d (d (d (d l)))))) (d (d (d (d l)))))) (d (d (d l))))) (w 524287 (b (d (b
(d (d (d l))) (d (d l)))) (d (d l)))))) (w 524221 (b (w 524287 (b (w 723973 (b (w 1048573 (b (d (w 2991103 (b (d (d l)) (d (d l))))) (d (w 2991103 (b (d l) (d l)))))) (w 730111 (b
(w 1048573 (b (d (d (d (d l)))) (d (d (d l))))) (w 1048573 (b (d (w 2991103 (b (d l) (w 5795263 l)))) (d (w 2991103 (b (d l) (w 5795263 l)))))))))) (w 723973 (b (d (d l)) (w 730111
(b (d (d l)) (d (d l)))))))) (w 524287 (b (w 723973 (b (w 1048573 (b (d (w 2991103 (b (d l) (d l)))) (d (w 2991103 (b l (d l)))))) (w 730111 (b (w 1048573 (b (d (d l)) (d (d l))))
(w 1048573 (b (d (w 2991103 (b (d l) (w 5795263 l)))) (d (w 2991103 l)))))))) (w 723973 (b (d (d l)) (w 730111 (b (d (d l)) (d (d l)))))))))))) (w 362203 (b (w 524287 (b (w 1048447
(b (w 1048573 (b (w 2096893 (b (d l) (d l))) (w 2096893 l))) (w 1048573 (b (d l) (d l))))) (w 1048447 (b (d l) (d l))))) (w 524287 (b (w 723973 (b (w 1048447 (b (w 1048573 (b (w
2096893 (b (w 2991103 l) (w 2991103 l))) (w 2096893 l))) (w 1048573 (b (d l) (d l))))) (w 730111 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (d l) (d l))) (w 2096893 l))) (w
1048573 (b (d l) (d l))))) (w 1048447 (b (w 1048573 (b (w 2096893 l) (w 2096893 l))) (w 1048573 (b (d l) (d l))))))))) (w 723973 (b (w 1048447 (b (d l) (d l))) (w 730111 (b (w
1048447 (b (d l) (d l))) (w 1048447 (b (d l) (d l)))))))))))))))))))))))))) (w 16381 (b (d (w 45631 (b (d (w 131071 (b (d (d (w 524287 (b (w 747391 (b (w 1048573 (b (w 1494781 (b
(d (w 4194271 (b (w 5840767 (b (d (d l)) (d l))) (w 5840767 (b (d l) (d l)))))) (d (w 4194271 (b (w 5840767 (b (d l) (d l))) (w 5840767 (b (d l) (d l)))))))) (w 1494781 (b (d (w
4194271 (b (w 5840767 (b (d l) (d l))) (w 5840767 (b (d l) (d l)))))) (d (w 4194271 (b (w 5840767 l) (w 5840767 l)))))))) (w 1048573 (b (d (w 4194271 (b (w 5840767 l) (w 5840767
l)))) (d (w 4194271 l)))))) (w 747391 (b (d (b (d (w 4194271 l)) (d l))) (d (d l)))))))) (d (d (w 524287 (b (w 747391 (b (w 1048573 (b (w 1494781 l) (w 1494781 l))) (w 1048573 (b
(d l) (d l))))) (w 747391 (b (d l) (d l)))))))))) (w 63487 (b (w 94207 (b (w 131071 (b (d (d (w 524287 (b (w 747391 (b u (w 1048573 (b u (d (w 4194271 (b (d (d (w 16777183 (b u (w
23928577 (b u (w 33548287 (b u (w 33554167 (b u (w 64502791 (b (d (w 191297317 (b (d (d (d (w 2147483647 (b (d (d (d (d l)))) (d (d (d l)))))))) (d (d (d (w 2147483647 (b (w
3060757087 l) (w 3060757087 l))))))))) (w 66572383 (b (d (d (d (d (d (w 2147483647 (b (d l) (d l)))))))) (w 94918783 (b (d (d (d (d l)))) (d (w 191297317 (b (d (d (d l))) (d (d (w
1518700543 l)))))))))))))))))))))) (d (d (w 16777183 (b (w 23928577 (b (w 33548287 (b (w 47857153 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (d (d l)) (d l))))) (w
47857153 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))))) (w 33292033 (b (w 33548287 (b (d (d l)) (d (d l)))) (w 33548287 (b (w 64502791 (b (w 67108351 (b (d l) (d
l))) (w 67108351 (b (w 94918783 (b (d l) (d l))) (w 94918783 (b (d l) (d l))))))) (w 64502791 (b (w 67108351 (b (d l) (d l))) (w 66572383 (b (w 67108351 (b (d l) (d l))) (w
67108351 (b (w 94918783 (b l (d l))) (w 94918783 l))))))))))))) (w 23928577 (b (w 33548287 (b (w 47857153 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))) (w 47857153
(b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l))))))) (w 33292033 (b (w 33548287 (b (d (d l)) (d (d l)))) (w 33548287 (b (w 64502791 (b (w 67108351 (b (d l) (d l))) (w
67108351 (b (w 94918783 l) (w 94918783 l))))) (w 64502791 (b (w 67108351 l) (w 66572383 (b l (w 67108351 (b (w 94918783 l) (w 94918783 l)))))))))))))))))))))))) (w 747391 (b (d (b
(d (w 4194271 (b u (d (d (w 23928577 (b (w 33548287 (b (w 47832991 (b (w 47857153 (b (w 67108351 (b (d (d (d l))) (d (d (d l))))) (w 67108351 (b (d (d l)) (d (d l)))))) (w 47857153
(b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (d (d l)) (d (d l)))))))) (w 47832991 (b (w 47857153 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (d (d l)) (d (d
l)))))) (w 47857153 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (d (d l)) (d l))))))))) (w 33292033 (b (w 33548287 (b (w 47832991 (b (d (d l)) (d (d l)))) (w 47832991 (b
(d (d l)) (d (d l)))))) (w 33548287 (b (w 47832991 (b (w 64502791 (b (w 67108351 (b (d (d l)) (d (d l)))) (w 67108351 (b (d (d l)) (d (d l)))))) (w 64502791 (b (w 67108351 (b (d (d
l)) (d l))) (w 67108351 (b (d (d l)) (d l))))))) (w 47832991 (b (w 64502791 (b (w 67108351 (b (d l) (d l))) (w 66572383 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d
l))))))) (w 64502791 (b (w 67108351 (b (d l) (d l))) (w 66572383 (b (w 67108351 (b (d l) (d l))) (w 67108351 (b (d l) (d l)))))))))))))))))))) (d (w 4194271 (b (d (d (w 23916511 (b
(w 23928577 (b (w 33548287 l) (w 33548287 l))) (w 23928577 (b (w 33548287 l) (w 33548287 l))))))) (d (d (w 23916511 l)))))))) (d (d (w 4194271 (b (d l) (d l))))))))))) (d (d (w
524287 (b (w 747391 (b (w 1048573 (b (w 1494781 (b (d (d l)) (d l))) (w 1494781 (b (d l) (d l))))) (w 1048573 (b (d (d l)) (d l))))) (w 747391 (b (d (b (d l) (d l))) (d l)))))))))
(w 131071 (b (d (d (w 524287 (b (w 747391 (b (w 1048573 (b (w 1494781 (b (d l) (d l))) (w 1494781 (b (d l) (d l))))) (w 1048573 (b (d l) (d l))))) (w 747391 (b (d l) (d l))))))) (d
(d (w 524287 (b (w 747391 (b (w 1048573 l) (w 1048573 l))) (w 747391 l))))))))) (w 94207 (b (w 131071 (b (w 253951 (b (d (b (w 524287 (b (w 747391 (b (w 1048573 (b (w 1494781 (b (d
l) (d l))) (w 1494781 (b (d l) (d l))))) (w 1048573 (b (d l) (d l))))) (w 747391 (b (d (b (d l) (d l))) (d l))))) (w 524287 (b (w 747391 (b (w 1048573 (b (w 1494781 (b (d l) (d
l))) (w 1494781 (b (d l) (d l))))) (w 1048573 (b (d l) (d l))))) (w 747391 (b (d l) (d l))))))) (d (w 524287 (b (w 747391 (b (w 1048573 (b (w 1494781 l) (w 1494781 l))) (w 1048573
(b (d l) (d l))))) (w 747391 (b (d l) (d l)))))))) (w 253951 (b (d (b (w 524287 (b (w 747391 (b (w 1048573 l) (w 1048573 l))) (w 747391 l))) (w 524287 (b (w 747391 (b (w 1048573 l)
(w 1048573 l))) (w 747391 l))))) (d (w 524287 (b (w 747391 l) (w 747391 l)))))))) (w 131071 (b (w 253951 (b (d (b (w 524287 (b (w 747391 (b (w 1048573 l) (w 1048573 l))) (w 747391
l))) (w 524287 (b (w 747391 (b (w 1048573 l) (w 1048573 l))) (w 747391 l))))) (w 362203 (b (w 524287 l) (w 524287 (b (w 730111 l) (w 730111 l))))))) (w 253951 (b (d l) (w 362203 (b
l (w 524287 l)))))))))))))) (d (w 45631 (b (d (w 131071 (b (w 262111 l) (w 262111 l)))) (w 63487 (b (w 94207 (b (w 131071 (b (w 262111 l) (w 262111 l))) (w 131071 (b (w 262111 l)
(w 262111 l))))) (w 94207 (b (w 131071 (b (w 253951 l) (w 253951 l))) (w 131071 (b (w 253951 l) (w 253951 l)))))))))))))) (w 11677 (b (d (w 45631 (b (d l) (w 63487 (b (w 94207 (b
(w 131071 l) (w 131071 l))) (w 94207 l)))))) (d (w 45631 (b (d l) (w 63487 l)))))))))) (w 7129 (b (w 8191 (b (w 9343 (b (w 16381 (b u (d (d (d (w 131071 (b (w 228127 (b (w 262111
(b (d (b (w 524287 (b (d (b (d (w 4194271 (b (d (d (d (w 33554167 (b (d l) (d l)))))) (d (d (w 33292033 l)))))) (d (w 4194271 (b (d (d l)) (d (d l))))))) (d (d (w 4194271 l))))) (w
524287 (b (d (b (d (w 4194271 (b (d l) (d l)))) (d (w 4194271 (b (d l) (d l)))))) (d (d (w 4194271 l))))))) (d (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (d l) (d l)))
(w 2096893 (b (d l) (d l))))) (w 1048573 (b (d (w 4194271 l)) (d (w 4194271 l)))))) (w 1048447 (b (d l) (d l)))))))) (w 262111 (b (d (b (w 524287 (b (w 912511 (b (w 1048573 (b (d
(w 4194271 l)) (d (w 4194271 l)))) (w 1048573 (b (d (w 4194271 l)) (d (w 4194271 l)))))) (w 912511 (b (d (d l)) (d l))))) (w 524287 (b (w 912511 (b (w 1048573 (b (d (w 4194271 l))
(d (w 4194271 l)))) (w 1048573 (b (d (w 4194271 l)) (d l))))) (w 912511 (b (d l) (d l))))))) (d (w 524287 (b (w 912511 (b (w 1048447 (b (w 1048573 (b (w 2096893 l) (w 2096893 l)))
(w 1048573 (b (d l) (d l))))) (w 1048447 (b (w 1048573 (b (w 2096893 l) (w 2096893 l))) (w 1048573 (b (d l) (d l))))))) (w 912511 (b (w 1048447 (b (d l) (d l))) (w 1048447
l)))))))))) (w 228127 (b (w 262111 (b (d (b (w 524287 (b (d (b (d l) (d l))) (d (d l)))) (w 524287 (b (d (b (d l) (d l))) (d l))))) (d (w 524287 (b (w 1048447 l) (w 1048447 l))))))
(w 262111 (b (d (b (w 524287 (b (w 912511 (b (w 1048573 (b (d l) (d l))) (w 1048573 l))) (w 912511 l))) (w 524287 (b (w 912511 l) (w 912511 l))))) (d (w 524287 (b (w 912511 l) (w
912511 l))))))))))))))) (w 16381 (b (w 18541 (b (d (d (w 131071 (b (w 228127 (b (d (w 524287 (b u (d (d (w 2373247 (b (w 4194271 (b (w 4746493 (b (d (d (w 33548287 (b (w 33554167
(b (d l) (d l))) (w 33554167 (b (d l) (d l))))))) (d (d (w 33548287 l))))) (w 4746493 (b (d (d (w 33548287 l))) (d (d l)))))) (w 4194271 (b (d (w 9492991 (b (d l) (d l)))) (d (w
9492991 (b (d l) (d l))))))))))))) (d (w 524287 (b (w 912511 (b (w 1048573 (b (d (w 2373247 (b (w 4194271 (b (w 4746493 (b (d (d l)) (d (d l)))) (w 4746493 (b (d (d l)) (d (d
l)))))) (w 4194271 (b (d (w 9492991 (b (d l) (d l)))) (d (w 9492991 l))))))) (d (w 2373247 (b (w 4194271 (b (w 4746493 (b (d l) (d l))) (w 4746493 (b (d l) (d l))))) (w 4194271 (b
(d l) (d l)))))))) (w 1048573 (b (d (w 2373247 (b (w 4194271 (b (w 4746493 (b (d l) (d l))) (w 4746493 (b (d l) (d l))))) (w 4194271 (b (d l) (d l)))))) (d (w 2373247 (b (w 4194271
(b (w 4746493 l) (w 4746493 l))) (w 4194271 l)))))))) (w 912511 (b (d (w 2373247 (b (w 4194271 l) (w 4194271 l)))) (d (w 2373247 l))))))))) (w 228127 (b (d (w 524287 (b (d (b (d l)
(d l))) (d (d l))))) (d (w 524287 (b (w 912511 (b (w 1048573 (b (d l) (d l))) (w 1048573 (b (d l) (d l))))) (w 912511 l)))))))))) (d (d (w 74167 (b (w 131071 (b (w 228127 (b (d l)
(d l))) (w 228127 l))) (w 131071 (b (w 149503 (b (w 228127 (b (d l) (d l))) (w 228127 (b (d l) (d l))))) (w 149503 (b (w 228127 l) (w 228127 l))))))))))) (w 18541 (b (d (d (w
131071 (b (w 228127 l) (w 228127 l))))) (d (d (w 74167 (b (w 131071 l) (w 131071 l))))))))))) (w 9343 (b (d (d (d l))) (w 18541 (b (d (d l)) (d (d l)))))))) (w 7873 (b (w 8191 (b
(w 9343 (b (w 16381 (b u (w 20479 (b u (d (w 62983 (b (w 81919 (b (w 94207 (b u (w 131071 (b u (w 262111 (b (d (b (w 524287 (b u (w 655351 (b u (d (d (w 3438223 (b (d (d (d (d
l)))) (d (d (d l))))))))))) (w 524287 (b (w 655351 (b u (w 1048573 (b u (d (w 3438223 (b (d (d (w 16777183 (b (d (d l)) (d (d l)))))) (d (d (w 16777183 (b (w 30146191 l) (w
30146191 l)))))))))))) (w 655351 (b (d (d (w 3438223 (b (w 5242807 (b (d (b (d (d l)) (d (d l)))) (d (d l)))) (w 5242807 (b (d (b (d l) (d l))) (d (d l)))))))) (d (d (w 3438223 (b
(d l) (d l))))))))))) (d (w 524287 (b (w 655351 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (w 3438223 (b (w 5242807 (b (d (b u (d (d (d (d (d (d l)))))))) (d (d (d (d l)))))) (w
5242807 (b (d (b (d (d (d l))) (d (d (d l))))) (d (d (d l))))))) (w 3438223 (b (w 5242807 (b (d (b (d (d l)) (d (d l)))) (d (d l)))) (w 5242807 (b (d (b (d (d l)) (d l))) (d (d
l)))))))) (w 2096893 (b (w 3438223 (b (w 5242807 (b (d (b (w 16777183 l) (w 16777183 l))) (d (w 16777183 l)))) (w 5242807 (b (d (b (w 16777183 l) (w 16777183 l))) (d (w 16777183
l)))))) (w 3438223 (b (w 5242807 (b (d l) (d l))) (w 5242807 (b (d l) (d l))))))))) (w 1048573 (b (d (w 3438223 (b (w 5242807 (b (d l) (d l))) (w 5242807 (b (d l) (d l)))))) (d (w
3438223 (b (w 5242807 (b (d l) (d l))) (w 5242807 (b (d l) (d l)))))))))) (w 1048447 (b (w 1048573 (b (w 2096893 (b (w 3438223 (b (d (d l)) (d (d l)))) (w 3438223 (b (d l) (d
l))))) (w 2096893 (b (w 3438223 (b (d l) (d l))) (w 3438223 (b (d l) (d l))))))) (w 1048573 (b (d (w 3438223 (b (d l) (d l)))) (d (w 3438223 (b l (d l)))))))))) (w 655351 (b (w
1048447 (b (d (b (w 3438223 (b (w 5242807 l) (w 5242807 l))) (w 3438223 (b l (w 5242807 l))))) (d (w 3438223 l)))) (w 1048447 (b (d (b (w 3438223 l) (w 3438223 l))) (d (w 3438223
l))))))))))))))) (w 94207 (b (w 131071 (b (w 163819 (b u (w 186859 (b u (w 262111 (b u (d (w 524287 (b u (w 1048447 (b u (w 1259659 (b u (w 1310719 (b u (w 2621119 (b u (w 2989759
(b u (w 4194271 (b (d (w 11959039 (b u (d (w 33554167 (b (w 41937919 (b (d (d (w 306151423 (b (d (w 1073733343 (b (d (w 2147483647 (b (d (d l)) (d (d l))))) (d (w 2147483647 (b (d
(d l)) (d l))))))) (d (w 1073733343 (b (w 1760352001 (b (w 2147483647 l) (w 2147483647 (b (d l) (d l))))) (w 1760352001 (b (w 2147483647 l) (w 2147483647 l)))))))))) (d (d (w
167751679 (b (w 306151423 (b (d (w 1073733343 l)) (d l))) (w 306151423 (b (w 482339839 (b (d l) (w 671006719 l))) (w 482339839 (b (w 612228103 l) (w 612228103 l))))))))))) (w
41937919 (b (d (d (w 306151423 (b (d l) (d l))))) (d (d (w 167751679 (b (w 306151423 l) (w 306151423 l))))))))))))) (d (w 11959039 (b (d (d (w 67108351 l))) (d (w 41937919 (b (w
67108351 l) (w 67108351 l)))))))))))))))))))))))))))) (w 163819 (b (d (w 524287 (b u (d (d (d (d l))))))) (w 186859 (b (w 262111 (b u (w 373717 (b u (w 524287 (b (w 1048447 (b u (w
1048573 (b u (d (d (d (d (w 16777183 (b (d l) (d l))))))))))) (w 1048447 (b (d (b (d (d (d l))) (d (d l)))) (d (d (d l))))))))))) (w 262111 (b (d (b (w 524287 (b (d (b u (w 1259659
(b u (w 1310719 (b u (d (w 2989759 (b u (d (d (w 11959039 (b (w 16777183 (b (d (d (d l))) (d (d l)))) (w 16777183 (b (d (d l)) (d (d l))))))))))))))))) (d (w 1259659 (b (d (d (d
l))) (w 1310719 (b (d (d (d l))) (d (w 2989759 (b (d (d l)) (d (d l)))))))))))) (w 524287 (b (d (b (w 1259659 (b (d (d (d (d (d l))))) (w 1310719 (b (d (d (d (w 10485751 (b (d (d
l)) (d (d l))))))) (d (w 2989759 (b (d (d (d l))) (d (d (w 11959039 (b (d l) (w 20968879 l)))))))))))) (w 1259659 (b (d (d (d l))) (w 1310719 (b (d (d (d (w 10485751 (b (w 16777183
l) (w 16777183 l)))))) (d (w 2989759 (b (d (d l)) (d (d l))))))))))) (d (w 1259659 (b (d (d l)) (w 1310719 (b (d (d l)) (d (w 2989759 (b (d l) (d l))))))))))))) (d (w 524287 (b (w
1048447 (b (w 1048573 (b (w 1259659 (b (w 2096893 (b (d (d l)) (d (d l)))) (w 1310719 (b (w 2096893 (b (d (d l)) (d (d l)))) (w 2096893 (b (w 2989759 (b (d l) (d l))) (w 2989759 (b
(d l) (d l))))))))) (w 1259659 (b (w 2096893 (b (d l) (d l))) (w 1310719 (b (w 2096893 (b (d l) (d l))) (w 2096893 (b (w 2989759 (b (d l) (d l))) (w 2989759 (b l (d l))))))))))) (w
1048573 (b (w 1259659 (b (d (d l)) (w 1310719 (b (d (d l)) (w 2621119 (b (d l) (w 2989759 (b l (d l))))))))) (w 1259659 (b (d (d l)) (w 1310719 (b (d (d l)) (w 2621119 (b l (w
2989759 l))))))))))) (w 1048447 (b (w 1259659 (b (w 2096893 l) (w 1310719 (b (w 2096893 (b (d l) (d l))) (w 2096893 l))))) (w 1259659 (b (d l) (w 1310719 (b (d l) (w 2621119
l)))))))))))))))))) (w 131071 (b (w 163819 (b (d (w 524287 (b (d (b (d (w 3438223 (b (w 4194271 (b (d (d l)) (d (d l)))) (w 4194271 (b (d (d l)) (d l)))))) (d (w 3438223 (b (w
4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l)))))))) (d (d (w 3438223 l)))))) (w 186859 (b (w 262111 (b (w 373717 (b u (w 524221 (b u (w 524287 (b u (d (d (w 4194271 (b (d (d
l)) (d l))))))))))) (w 373717 (b (w 524287 (b (w 1048447 (b (w 1048573 (b u (w 2096893 (b u (d (w 4194271 (b u (d (w 11958943 (b u (w 12058531 (b u (w 16777183 (b u (d (w 67108351
(b (d (d (d (w 536866807 (b (d (d l)) (d (d l))))))) (d (d (d (d l))))))))))))))))))))) (w 1048573 (b (d (w 4194271 (b u (d (w 11958943 (b u (w 12058531 (b u (d (d (w 67108351 (b
(d (d (d (w 536866807 (b (d (d l)) (d (d l))))))) (d (d (d (d l)))))))))))))))) (d (w 4194271 (b (d (w 11958943 (b (w 16777183 (b (w 33554167 l) (w 33554167 l))) (w 16777183 (b (w
33554167 l) (w 33554167 l)))))) (d (w 11958943 (b (w 12058531 (b (w 16777183 (b (d l) (d l))) (w 16777183 (b (d l) (d l))))) (w 12058531 (b (w 16777183 l) (w 16777183
l))))))))))))) (w 1048447 (b (d (b (d (w 4194271 (b (d (w 11958943 l)) (d (w 11958943 l))))) (d (w 4194271 (b (d l) (d l)))))) (d (d (w 4194271 (b (d l) (d l))))))))) (w 524287 (b
(w 1048447 (b (w 1048573 (b (w 2096893 (b (d (w 4194271 (b (d (d l)) (d (w 12058531 (b l (d l))))))) (d (w 4194271 (b (d (d l)) (d (w 12058531 l))))))) (w 2096893 (b (d (w 4194271
(b (d l) (d l)))) (d (w 4194271 (b (d l) (d l)))))))) (w 1048573 (b (d (w 4194271 (b (d l) (d l)))) (d (w 4194271 (b (d l) (d l)))))))) (w 1048447 (b (d (b (d l) (d l))) (d (d
l)))))))))) (w 235519 (b (w 262111 (b (d (b (w 524287 (b u (d (d (w 4194271 (b (d (d (d l))) (d (d l)))))))) (w 524287 (b (d (b u (d (w 4194271 (b (d (d (w 16777183 (b (w 33554167
l) (w 33554167 l))))) (d (d (w 16777183 (b (d l) (d l)))))))))) (d (d (w 4194271 (b (d l) (d l))))))))) (d (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (d (w 4194271 (b
(d l) (d l)))) (d (w 4194271 (b (d l) (d l)))))) (w 2096893 (b (d (w 4194271 (b (d l) (d l)))) (d (w 4194271 (b (d l) (d l)))))))) (w 1048573 (b (d (w 4194271 (b (d l) (d l)))) (d
(w 4194271 l)))))) (w 1048447 (b (d (b (d l) (d l))) (d (d l))))))))) (w 262111 (b (d (b (w 524287 (b (w 942079 (b (w 1048573 (b (d (w 4194271 (b (d (d l)) (d (d l))))) (d (w
4194271 (b (d l) (d l)))))) (w 1048573 (b (w 1259659 (b (d (w 3438223 (b (w 4194271 (b (d (d l)) (d (d l)))) (w 4194271 (b (d (d l)) (d (w 12058531 l))))))) (w 1310719 (b (d (w
3438223 (b (w 4194271 (b (d (w 10485751 (b (d l) (d l)))) (d (w 10485751 (b (d l) (d l)))))) (w 4194271 (b (d (w 10485751 (b (d l) (d l)))) (d (w 10485751 (b (w 12058531 (b l (d
l))) (w 12058531 l))))))))) (d (w 2989759 (b (w 4194271 (b (d (d l)) (d l))) (w 3438223 (b (w 4194271 (b (d (d l)) (d l))) (w 4194271 (b (d (w 11959039 l)) (d l)))))))))))) (w
1259659 (b (d (w 3438223 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l)))))) (w 1310719 (b (d (w 3438223 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l)))))) (d
(w 2989759 (b (w 4194271 (b (d l) (d l))) (w 3438223 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l)))))))))))))))) (w 942079 (b (d (d l)) (w 1259659 (b (d (w 3438223 l))
(w 1310719 (b (d (w 3438223 (b l (w 4194271 l)))) (d (w 2989759 (b l (w 3438223 l)))))))))))) (w 524287 (b (w 942079 (b (w 1048573 (b (d (w 4194271 (b (d l) (d l)))) (d (w 4194271
l)))) (w 1048573 (b (w 1259659 (b (d (w 3438223 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l)))))) (w 1310719 (b (d (w 3438223 (b (w 4194271 (b (d l) (d l))) (w 4194271
(b (d l) (d l)))))) (d (w 2989759 (b (w 4194271 l) (w 3438223 (b (w 4194271 l) (w 4194271 (b (d l) (d l)))))))))))) (w 1259659 (b (d (w 3438223 (b l (w 4194271 l)))) (w 1310719 (b
(d (w 3438223 (b (w 4194271 l) (w 4194271 l)))) (d (w 2989759 (b (w 4194271 l) (w 3438223 (b l (w 4194271 l)))))))))))))) (w 942079 (b (d (d l)) (w 1259659 (b (d l) (w 1310719 (b
(d l) (d l))))))))))) (d (w 524287 (b (w 942079 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (d l) (d l))) (w 2096893 (b (d l) (d l))))) (w 1048573 (b (d (w 4194271 l)) (d l)))))
(w 1048447 (b (w 1048573 (b (w 1259659 (b (w 2096893 (b (w 3438223 l) (w 3438223 l))) (w 1310719 (b (w 2096893 (b (w 3438223 l) (w 3438223 l))) (w 2096893 (b (w 2989759 l) (w
2989759 l))))))) (w 1259659 (b (w 2096893 (b (w 3438223 l) (w 3438223 l))) (w 1310719 (b (w 2096893 (b (w 3438223 l) (w 3438223 l))) (w 2096893 (b (w 2989759 l) (w 2989759
l))))))))) (w 1048573 (b (w 1259659 (b (d l) (w 1310719 (b (d l) (w 2621119 l))))) (w 1259659 (b (d l) (w 1310719 (b (d l) (w 2621119 l))))))))))) (w 942079 (b (w 1048447 (b (d l)
(d l))) (w 1048447 (b (w 1259659 (b (w 2096893 l) (w 1310719 (b (w 2096893 l) (w 2096893 l))))) (w 1259659 (b (d l) (w 1310719 (b (d l) (w 2621119 l)))))))))))))))))))) (w 163819
(b (d (w 524287 (b (d (b (d l) (d l))) (d l)))) (w 186859 (b (w 262111 (b (w 373717 (b (w 524221 (b (w 524287 (b (d (b (d (d (d l))) (d (d (d l))))) (d (d (d l))))) (w 524287 (b (d
(b (d (d l)) (d (d l)))) (d (d l)))))) (w 524221 (b (w 524287 (b (d (b (d (d l)) (d (d l)))) (d (d l)))) (w 524287 (b (d (b (d (d l)) (d l))) (d (d l)))))))) (w 373717 (b (w 524287
(b (w 1048447 (b (w 1048573 (b (w 2096893 l) (w 2096893 l))) (w 1048573 (b (d l) (d l))))) (w 1048447 (b (d l) (d l))))) (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 l) (w
2096893 l))) (w 1048573 (b (d l) (d l))))) (w 1048447 l))))))) (w 235519 (b (w 262111 (b (d (b (w 524287 (b (d (b (d (d l)) (d (d l)))) (d (d l)))) (w 524287 (b (d (b (d l) (d l)))
(d (d l)))))) (d (w 524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 l) (w 2096893 l))) (w 1048573 (b (d l) (d l))))) (w 1048447 l)))))) (w 262111 (b (d (b (w 524287 (b (w 942079
(b (w 1048573 (b (d l) (d l))) (w 1048573 (b (w 1259659 (b (d l) (w 1310719 (b (d l) (d l))))) (w 1259659 (b (d l) (w 1310719 (b (d l) (d l))))))))) (w 942079 (b (d l) (w 1259659
l))))) (w 524287 (b (w 942079 (b (w 1048573 (b (d l) (d l))) (w 1048573 (b (w 1259659 (b (d l) (w 1310719 (b (d l) (d l))))) (w 1259659 l))))) (w 942079 (b l (w 1259659 l))))))) (d
(w 524287 (b (w 942079 (b l (w 1048447 l))) (w 942079 l)))))))))))))))))) (w 81919 (b (w 94207 (b (w 131071 (b (w 262111 (b (d (b u (w 524287 (b u (w 655351 (b u (d (d (w 4194271
(b u (d (w 16123903 (b (d (d (w 67108351 (b (d (w 167770111 (b (w 306151423 l) (w 306151423 l)))) (d (w 167770111 (b (w 306151423 l) (w 306151423 l)))))))) (d (d (w 67108351 (b (d
l) (d l)))))))))))))))))) (d (w 524287 (b (w 655351 (b (w 1048447 (b u (w 1048573 (b u (d (w 4194271 (b (w 5242807 (b (d (b (w 16123903 (b u (w 16777183 (b u (w 33554167 (b u (d (d
(d (w 306151423 (b (d (d (w 2147483647 (b (d l) (d l))))) (w 612228103 (b (d (w 2147483647 l)) (d (w 1760352001 l))))))))))))))) (w 16123903 (b (w 16777183 (b u (w 33554167 (b (d
(d (d (w 306151423 (b (d (w 1073733343 (b (d l) (d l)))) (w 612228103 (b (w 1073733343 (b (d l) (d l))) (w 1073733343 (b (w 1760352001 l) (w 1760352001 l)))))))))) (d (d (d (w
306151423 (b (d l) (w 612228103 l)))))))))) (w 16777183 (b (w 33554167 (b (d (d (d (w 306151423 (b (d (w 1073733343 (b (d l) (d l)))) (w 612228103 (b (w 1073733343 l) (w 1073733343
l)))))))) (d (d (d (w 306151423 (b (d l) (w 612228103 l)))))))) (w 33554167 (b (d (d (d l))) (d (d (d l))))))))))) (d (w 16123903 (b (w 16777183 (b (w 33554167 (b (d (d l)) (d (d
l)))) (w 33554167 (b (d (d l)) (d (d l)))))) (w 16777183 (b (w 33554167 (b (d (d l)) (d (d l)))) (w 33554167 (b (d (d l)) (d l)))))))))) (w 5242807 (b (d (b (w 16123903 (b (w
16777183 (b (d (w 67108351 (b (d (d l)) (d (d l))))) (d (w 67108351 (b (d l) (d l)))))) (w 16777183 (b (d (w 67108351 (b (d l) (d l)))) (d (w 67108351 (b (d l) (d l)))))))) (w
16123903 (b (w 16777183 (b (d (w 67108351 (b (d l) (d l)))) (d (w 67108351 l)))) (w 16777183 (b (d (w 67108351 l)) (d (w 67108351 l)))))))) (d (w 16123903 (b (w 16777183 (b (d (w
67108351 l)) (d (w 67108351 l)))) (w 16777183 (b (d (w 67108351 l)) (d (w 67108351 l)))))))))))))))) (w 1048447 (b (w 1048573 (b (w 2096893 (b u (d (w 4194271 (b u (d (w 16123903
(b (d (d (w 67108351 (b (d (w 167770111 (b (w 306151423 l) (w 306151423 l)))) (d (w 167770111 (b (w 306151423 l) (w 306151423 l)))))))) (d (d (w 67108351 (b (d l) (d l)))))))))))))
(w 2096893 (b (d (w 4194271 (b (d (w 16123903 (b (w 16777183 (b (w 33554167 (b (d (d l)) (d l))) (w 33554167 (b (d l) (d l))))) (w 16777183 (b (w 33554167 (b (d l) (d l))) (w
33554167 (b (d l) (d l)))))))) (d (w 16123903 (b (w 16777183 (b (d (w 67108351 l)) (d l))) (w 16777183 (b (d l) (d l))))))))) (d (w 4194271 (b (d (w 16123903 (b (w 16777183 (b (w
33554167 l) (w 33554167 l))) (w 16777183 (b (w 33554167 l) (w 33554167 l)))))) (d (w 16123903 (b (w 16777183 (b (d l) (d l))) (w 16777183 l))))))))))) (w 1048573 (b (d (w 4194271
(b (d (w 16123903 (b (d l) (d l)))) (d (w 16123903 (b (d l) (d l))))))) (d (w 4194271 (b (d (w 16123903 l)) (d (w 16123903 l))))))))))) (w 655351 (b (w 1048447 (b (d (b (d (w
4194271 (b (w 5242807 (b (d (b (w 16123903 (b (d (w 33554167 (b (d l) (d l)))) (d (w 33554167 l)))) (w 16123903 (b (d l) (d l))))) (d (w 16123903 (b (d l) (d l)))))) (w 5242807 (b
(d (b (w 16123903 (b (d l) (d l))) (w 16123903 (b (d l) (d l))))) (d (w 16123903 l))))))) (d (w 4194271 (b (w 5242807 (b (d (b (w 16123903 (b (d l) (d l))) (w 16123903 l))) (d (w
16123903 l)))) (w 5242807 (b (d (b (w 16123903 l) (w 16123903 l))) (d (w 16123903 l))))))))) (d (d (w 4194271 (b (w 5242807 (b (d l) (d l))) (w 5242807 (b (d l) (d l))))))))) (w
1048447 (b (d (b (d (w 4194271 (b (d l) (d l)))) (d (w 4194271 (b (d l) (d l)))))) (d (d l))))))))))) (w 262111 (b (d (b (w 524287 (b (w 655351 (b (w 1048573 (b (d (d (w 5242807 (b
(d (b (w 16123903 l) (w 16123903 l))) (d (w 16123903 l)))))) (d (d (w 5242807 (b (d l) (d l))))))) (w 1048573 (b (d (d (d l))) (d (d l)))))) (w 655351 (b (d (d (d l))) (d (d
l)))))) (w 524287 (b (w 655351 (b (w 1048573 (b (d (d (w 5242807 l))) (d (d l)))) (w 1048573 (b (d (d l)) (d (d l)))))) (w 655351 (b (d (d l)) (d (d l)))))))) (d (w 524287 (b (w
655351 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (d l) (d l))) (w 2096893 (b (d l) (d l))))) (w 1048573 (b (d (d l)) (d l))))) (w 1048447 (b (w 1048573 (b (w 2096893 l) (w
2096893 l))) (w 1048573 (b (d l) (d l))))))) (w 655351 (b (w 1048447 (b (d l) (d l))) (w 1048447 (b (d l) (d l)))))))))))) (w 131071 (b (w 262111 (b (d (b (w 524287 (b (w 655351 (b
(w 1048573 (b (d (w 2897263 (b (w 4194271 l) (w 3438223 (b (w 4194271 l) (w 4194271 l)))))) (d (w 2897263 (b (w 4194271 l) (w 3438223 l)))))) (w 1048573 (b (d (w 2897263 (b l (w
3438223 l)))) (d (w 2897263 l)))))) (w 655351 (b (d (d l)) (d (d l)))))) (w 524287 (b (w 655351 (b (w 1048573 (b (d (w 2897263 l)) (d (w 2897263 l)))) (w 1048573 (b (d (w 2897263
l)) (d l))))) (w 655351 (b (d (d l)) (d (d l)))))))) (d (w 524287 (b (w 655351 (b (w 1048447 (b (w 1048573 (b (w 2096893 l) (w 2096893 l))) (w 1048573 (b (d l) (d l))))) (w 1048447
(b (w 1048573 (b (w 2096893 l) (w 2096893 l))) (w 1048573 (b (d l) (d l))))))) (w 655351 (b (w 1048447 (b (d l) (d l))) (w 1048447 (b (d l) (d l)))))))))) (w 262111 (b (d (b (w
524287 (b (w 655351 (b (w 1048573 (b (d l) (d l))) (w 1048573 (b (d l) (d l))))) (w 655351 (b (d l) (d l))))) (w 524287 (b (w 655351 (b (w 1048573 (b (d l) (d l))) (w 1048573 l)))
(w 655351 (b (d l) (d l))))))) (d (w 524287 (b (w 655351 (b (w 1048447 l) (w 1048447 l))) (w 655351 l)))))))))) (w 94207 (b (w 131071 (b (w 163819 (b (d (w 524287 (b (d (b (d (w
4194271 l)) (d l))) (d (d l))))) (w 186859 (b (w 262111 (b (w 373717 (b (w 524221 (b (w 524287 (b (d (b u (d (w 4194271 (b (d (w 11958943 (b (w 16123903 (b (w 16777183 (b (w
33554167 (b (d (d (d (d l)))) (d (d (d l))))) (w 33554167 (b (d (d (d l))) (d (d l)))))) (w 16777183 (b (w 33554167 (b (d (d (d l))) (d (d l)))) (w 33554167 (b (d (d l)) (d (d
l)))))))) (w 16123903 (b (w 16777183 (b (w 33554167 (b (d (d l)) (d (d l)))) (w 33554167 (b (d (d l)) (d (d l)))))) (w 16777183 (b (w 33554167 (b (d (d l)) (d (d l)))) (w 33554167
(b (d l) (d l)))))))))) (d (w 11958943 (b (w 16123903 (b (w 16777183 (b (d (w 67108351 l)) (d (w 67108351 l)))) (w 16777183 (b (d (w 67108351 l)) (d (w 67108351 l)))))) (w 16123903
(b (w 16777183 (b (d (w 67108351 l)) (d (w 67108351 l)))) (w 16777183 (b (d (w 67108351 l)) (d l))))))))))))) (d (d (w 4194271 (b (d l) (d l))))))) (w 524287 (b (d (b (d (w 4194271
(b (d (w 11958943 (b (w 16123903 l) (w 16123903 l)))) (d (w 11958943 l))))) (d (w 4194271 (b (d l) (d l)))))) (d (d (w 4194271 l))))))) (w 524221 (b (w 524287 (b (d (b (d (w
4194271 (b (d l) (d l)))) (d (w 4194271 (b (d l) (d l)))))) (d (d (w 4194271 l))))) (w 524287 (b (d (b (d (w 4194271 l)) (d (w 4194271 l)))) (d (d l)))))))) (w 373717 (b (w 524287
(b (w 1048447 (b (w 1048573 (b (w 2096893 (b (d l) (d l))) (w 2096893 (b (d l) (d l))))) (w 1048573 (b (d (w 4194271 l)) (d (w 4194271 l)))))) (w 1048447 (b (d l) (d l))))) (w
524287 (b (w 1048447 (b (w 1048573 (b (w 2096893 (b (d l) (d l))) (w 2096893 l))) (w 1048573 (b (d l) (d l))))) (w 1048447 (b (d l) (d l))))))))) (w 262111 (b (d (b (w 524287 (b (d
(b (w 1310719 (b (d (w 4194271 l)) (d l))) (w 1310719 (b (d l) (d l))))) (d (w 1310719 (b (d l) (d l)))))) (w 524287 (b (d (b (w 1310719 (b (d l) (d l))) (w 1310719 (b (d l) (d
l))))) (d (w 1310719 l)))))) (d (w 524287 (b (w 1048447 (b (w 1048573 (b (w 1310719 (b (w 2096893 l) (w 2096893 l))) (w 1310719 (b (w 2096893 l) (w 2096893 l))))) (w 1048573 (b (w
1310719 (b (d l) (w 2621119 l))) (w 1310719 l))))) (w 1048447 l)))))))))) (w 163819 (b (d (w 524287 (b (d l) (d l)))) (w 186859 (b (w 262111 (b (w 373717 (b (w 524221 (b (w 524287
(b (d (b (d l) (d l))) (d (d l)))) (w 524287 (b (d (b (d l) (d l))) (d l))))) (w 524221 (b (w 524287 (b (d (b (d l) (d l))) (d l))) (w 524287 (b (d (b (d l) (d l))) (d l))))))) (w
373717 (b (w 524287 (b (w 1048447 l) (w 1048447 l))) (w 524287 (b (w 1048447 l) (w 1048447 l))))))) (w 262111 (b (d (b (w 524287 (b (d l) (d l))) (w 524287 (b (d l) (d l))))) (d (w
524287 (b (w 1048447 l) (w 1048447 l)))))))))))) (w 131071 (b (w 163819 (b (d (w 524287 (b (d l) (d l)))) (w 186859 (b (w 262111 (b (w 373717 (b (w 524221 (b (w 524287 (b (d (b (d
l) (d l))) (d (d l)))) (w 524287 (b (d (b (d l) (d l))) (d l))))) (w 524221 (b (w 524287 (b (d (b (d l) (d l))) (d l))) (w 524287 (b (d l) (d l))))))) (w 373717 (b (w 524287 (b (w
1048447 l) (w 1048447 l))) (w 524287 (b (w 1048447 l) (w 1048447 l))))))) (w 235519 (b (w 262111 (b (d (b (w 524287 (b (d (b (d l) (d l))) (d l))) (w 524287 (b (d l) (d l))))) (d
(w 524287 (b (w 1048447 l) (w 1048447 l)))))) (w 262111 (b (d (b (w 524287 (b (w 942079 l) (w 942079 l))) (w 524287 (b (w 942079 l) (w 942079 l))))) (d (w 524287 (b (w 942079 l) (w
942079 l)))))))))))) (w 163819 (b (d (w 524287 l)) (w 186859 (b (w 262111 (b (w 373717 (b (w 524221 (b (w 524287 (b (d l) (d l))) (w 524287 (b (d l) (d l))))) (w 524221 l))) (w
373717 (b (w 524287 l) (w 524287 l))))) (w 235519 (b (w 262111 (b (d l) (d l))) (w 262111 (b (d l) (d l)))))))))))))))))))))) (w 16381 (b (w 20479 (b (w 26863 (b u (d (w 62983 (b
(w 94207 (b (w 131071 (b u (w 149503 (b u (d (w 524287 (b (d (b (d (d (d l))) (d (d (d l))))) (d (d (d l)))))))))) (w 131071 (b (w 149503 (b (d (w 524287 (b u (d (d (w 4194271 (b
(d (d l)) (d (w 12058531 l))))))))) (d (w 429823 (b (w 524287 (b (d (b (d (w 3438583 (b (w 4194271 (b (d l) (d l))) (w 4194271 (b (d l) (d l)))))) (d (w 3438583 (b (w 4194271 (b (d
l) (d l))) (w 4194271 l)))))) (d (d (w 3438583 l))))) (w 524287 (b (d (b (d (w 4194271 l)) (d (w 4194271 l)))) (d (d l))))))))) (w 149503 (b (d (w 524287 (b (d (b (d (d l)) (d (d
l)))) (d (d l))))) (d (w 429823 (b (w 524287 (b (d (b (d l) (d l))) (d l))) (w 524287 (b (d (b (d l) (d l))) (d l)))))))))))) (w 94207 (b (w 131071 (b (w 149503 (b (d (w 524287 (b
(d (b (d (w 4194271 (b (d l) (d l)))) (d (w 4194271 l)))) (d (d (w 4194271 l)))))) (d (w 524287 (b (d (b (w 1149457 (b (d l) (d l))) (w 1149457 (b (d l) (d l))))) (d (w 1149457 (b
l (d l))))))))) (w 149503 (b (d (w 524287 (b (d (b (d l) (d l))) (d l)))) (d (w 524287 (b (d l) (d l)))))))) (w 131071 (b (w 149503 (b (d (w 524287 (b (d (b (d l) (d l))) (d l))))
(d (w 429823 (b (w 524287 (b (d l) (d l))) (w 524287 (b (d l) (d l)))))))) (w 149503 (b (d (w 524287 (b (d l) (d l)))) (d (w 429823 (b l (w 524287 l))))))))))))))) (w 26863 (b (d
(w 62983 (b (w 81919 (b (w 131071 (b (d (d (w 524287 (b (w 655351 (b (w 1048573 (b (d (w 4194271 (b (w 5242807 (b (d l) (d l))) (w 5242807 l)))) (d (w 4194271 l)))) (w 1048573 (b
(d (w 4194271 l)) (d (w 4194271 l)))))) (w 655351 (b (d (d l)) (d (d l)))))))) (d (d (w 524287 (b (w 655351 (b (w 1048573 (b (d l) (d l))) (w 1048573 (b (d l) (d l))))) (w 655351
(b (d l) (d l))))))))) (w 131071 (b (d (w 327619 (b (w 524287 (b (d l) (d l))) (w 524287 (b (d l) (d l)))))) (d (w 327619 (b (w 524287 l) (w 524287 l)))))))) (w 81919 (b (w 131071
(b (d (d (w 524287 (b (w 655351 (b (w 1048573 l) (w 1048573 l))) (w 655351 l))))) (d (d l)))) (w 131071 (b (d (w 327619 (b (w 524287 l) (w 524287 l)))) (d (w 327619 l))))))))) (d
(w 62983 (b (w 81919 (b (w 94207 (b (w 131071 (b (w 149503 (b (d (w 524287 (b (w 655351 (b (w 1048573 l) (w 1048573 l))) (w 655351 l)))) (d (w 524287 l)))) (w 149503 (b (d (w
524287 l)) (d (w 524287 l)))))) (w 131071 (b (w 149503 (b (d (w 524287 l)) (d (w 429823 l)))) (w 149503 (b (d (w 524287 l)) (d l))))))) (w 94207 (b (w 131071 (b (w 149503 (b (d (w
327619 (b (w 524287 l) (w 524287 l)))) (d (w 327619 (b l (w 524287 l)))))) (w 149503 (b (d l) (d l))))) (w 131071 (b (w 149503 (b (w 235519 (b (d l) (w 327619 l))) (w 235519 (b (d
l) (w 327619 l))))) (w 149503 (b (w 235519 (b l (w 327619 l))) (w 235519 l))))))))) (w 81919 (b (w 94207 (b (w 131071 (b (w 149503 (b (d (w 524287 l)) (d (w 524287 l)))) (w 149503
(b (d l) (d l))))) (w 131071 (b (w 149503 (b (d l) (d l))) (w 149503 (b (d l) (d l))))))) (w 94207 (b (w 131071 (b (w 149503 (b (d l) (d l))) (w 149503 (b (d l) (d l))))) (w 131071
(b (w 149503 (b (w 235519 (b l (w 327619 l))) (w 235519 l))) (w 149503 (b (w 235519 l) (w 235519 l)))))))))))))))) (w 20479 (b (w 26863 (b (d (w 62983 (b (d (w 131071 (b (w 262111
(b (d l) (d l))) (w 262111 (b (d l) (d l)))))) (d (w 131071 (b (w 262111 (b (d l) (d l))) (w 262111 l))))))) (d (w 62983 (b (w 94207 (b (w 131071 (b (w 149503 (b (w 262111 (b (d l)
(d l))) (w 262111 (b (d l) (d l))))) (w 149503 (b (w 262111 l) (w 262111 l))))) (w 131071 (b (w 149503 (b (w 262111 l) (w 262111 l))) (w 149503 (b (w 262111 l) (w 262111 l)))))))
(w 94207 (b (w 131071 (b (w 149503 (b (w 262111 l) (w 262111 l))) (w 149503 (b (w 262111 l) (w 262111 l))))) (w 131071 (b (w 149503 (b (w 262111 l) (w 262111 l))) (w 149503 (b (w
262111 l) (w 262111 l)))))))))))) (w 26863 (b (d (w 62983 (b (w 81919 (b (w 131071 (b (w 262111 l) (w 262111 l))) (w 131071 (b (w 163819 (b l (w 262111 l))) (w 163819 l))))) (w
81919 (b (w 131071 l) (w 131071 l)))))) (d (w 62983 (b (w 81919 (b (w 94207 (b (w 131071 (b (w 149503 (b (w 262111 l) (w 262111 l))) (w 149503 l))) (w 131071 l))) (w 94207 (b (w
131071 l) (w 131071 l))))) (w 81919 (b (w 94207 (b (w 131071 l) (w 131071 l))) (w 94207 (b (w 131071 l) (w 131071 l)))))))))))))))) (w 9343 (b (d (w 20479 (b (d (w 62983 (b (w
94207 (b (w 131071 (b (d l) (d l))) (w 131071 l))) (w 94207 (b (w 131071 l) (w 131071 l)))))) (d (w 62983 (b (w 81919 (b (w 94207 l) (w 94207 l))) (w 81919 l))))))) (d (w 20479 (b
(w 26863 (b (d (w 62983 l)) (d (w 62983 l)))) (w 26863 (b (d l) (d l)))))))))) (w 8191 (b (w 9343 (b (w 10159 (b (w 16381 (b (d (w 45631 (b u (w 63487 (b u (w 94207 (b u (w 131071
(b u (w 253951 (b u (d (w 524287 (b (w 629857 (b u (w 730111 (b u (w 1048573 (b u (d (w 3438223 (b u (d (d (w 16249951 (b u (w 16777183 (b u (w 32505793 (b (w 33548287 (b u (d (d
(d (w 306151423 (b (d (d l)) (d (w 880185343 l))))))))) (w 33548287 (b (d (w 106584943 (b (d (d (d (d l)))) (w 115893871 (b (d (w 306151423 (b (d (d (w 2147483647 (b (d l) (d
l))))) (d (d (w 2147483647 l)))))) (w 161243647 (b (w 306151423 (b (d (d (w 2147483647 l))) (d (w 880185343 (b (d l) (d l)))))) (w 186908671 (b (w 306151423 (b (d (d (w 2147483647
l))) (d (d l)))) (w 260046847 (b (w 306151423 (b (d (d (w 2147483647 l))) (d (w 880185343 (b (d l) (d l)))))) (w 306151423 (b (d (w 644974591 (b (d l) (d l)))) (d (w 644974591 (b
(w 880185343 (b l (d l))) (w 880185343 (b l (w 1495266523 l))))))))))))))))))) (d (w 106584943 (b (d (d l)) (w 115893871 (b (d (w 306151423 (b (d l) (d l)))) (w 161243647 (b (w
306151423 (b (d l) (d l))) (w 186908671 (b (w 306151423 (b (d l) (d l))) (w 260046847 (b (w 306151423 (b (d l) (d l))) (w 306151423 (b (d l) (d l)))))))))))))))))))))))))))))))))
(w 629857 (b (d (d (w 3438223 (b (d (d (d (w 33548287 (b (d (d (d l))) (d (d l))))))) (d (d (d (w 33548287 l)))))))) (w 730111 (b (d (d (d (d (d l))))) (d (d (w 3438223 (b (d (d
l)) (d (d l)))))))))))))))))))))))) (d (w 45631 (b (d (w 131071 (b (w 262111 (b (d l) (d l))) (w 262111 (b (d l) (d l)))))) (w 63487 (b (w 94207 (b (w 131071 (b (w 262111 (b (d (b
(w 524287 (b (d l) (d l))) (w 524287 (b (d l) (d l))))) (d (w 524287 (b (w 1048447 l) (w 1048447 l)))))) (w 262111 (b (d l) (d l))))) (w 131071 (b (w 262111 (b (d l) (d l))) (w
262111 (b (d l) (d l))))))) (w 94207 (b (w 131071 (b (w 253951 (b (w 262111 (b (w 507901 l) (w 507901 l))) (w 262111 (b (d l) (d l))))) (w 253951 (b (w 262111 (b (w 507901 l) (w
507901 l))) (w 262111 (b (d l) (d l))))))) (w 131071 (b (w 253951 (b (w 262111 (b (w 507901 l) (w 507901 l))) (w 262111 (b (d l) (d l))))) (w 253951 l)))))))))))) (w 16381 (b (w
20479 (b (d (w 45631 (b (d (w 131071 (b (d (d (w 524287 (b (d l) (d l))))) (d (d l))))) (w 63487 (b (w 94207 (b (w 131071 (b (d (d (w 524287 (b (d (b (d l) (d l))) (d l))))) (d (d
(w 524287 (b (d l) (d l))))))) (w 131071 (b (d (d (w 524287 (b (d l) (d l))))) (d (d l)))))) (w 94207 (b (w 131071 (b (w 253951 (b (d (b (w 524287 (b (d l) (d l))) (w 524287 (b (d
l) (d l))))) (d (w 524287 (b (d l) (d l)))))) (w 253951 (b (d l) (d l))))) (w 131071 (b (w 253951 (b (d l) (w 362203 (b l (w 524287 l))))) (w 253951 (b (d l) (w 362203
l)))))))))))) (w 29209 (b (d (b (w 63487 (b (w 116833 (b (w 131071 (b (d (d (w 524287 (b (d (b (d l) (d l))) (d l))))) (d (d l)))) (w 131071 (b (d (d (w 524287 (b (d l) (d l)))))
(d (d l)))))) (w 116833 (b (w 131071 (b (w 253951 (b (d l) (d l))) (w 253951 (b (d l) (d l))))) (w 131071 (b (w 253951 (b (d l) (d l))) (w 253951 l))))))) (w 63487 (b (d (w 131071
(b (d (d l)) (d l)))) (d (w 131071 (b (w 253951 l) (w 253951 l)))))))) (w 39679 (b (d (b (w 94207 (b (w 131071 (b (d (d l)) (d (d l)))) (w 131071 (b (d (d l)) (d l))))) (w 94207 (b
(w 131071 (b (d (w 317431 l)) (d l))) (w 131071 (b (d l) (d l))))))) (w 40639 (b (w 45631 (b (d (w 131071 (b (d (d l)) (d l)))) (w 63487 (b (w 94207 (b (w 131071 (b (d (d l)) (d (d
l)))) (w 131071 (b (d (d l)) (d l))))) (w 94207 (b (w 131071 (b (w 253951 (b (d l) (d l))) (w 253951 l))) (w 131071 (b (w 253951 l) (w 253951 l))))))))) (w 45631 (b (w 81919 (b (w
131071 (b (d (d l)) (d l))) (w 131071 (b (w 186859 (b (d l) (w 327619 l))) (w 186859 l))))) (w 63487 (b (w 81919 (b (w 94207 (b (w 131071 (b (d (d l)) (d l))) (w 131071 (b (d (d
l)) (d l))))) (w 94207 (b (w 131071 (b (w 186859 (b (d l) (w 327619 l))) (w 186859 (b (d l) (w 327619 l))))) (w 131071 (b (w 186859 (b (d l) (w 235519 l))) (w 186859 (b l (w 235519
l))))))))) (w 81919 (b (w 94207 (b (w 131071 (b (w 253951 (b (d l) (d l))) (w 253951 l))) (w 131071 (b (w 253951 l) (w 253951 l))))) (w 94207 (b (w 131071 (b (w 186859 (b (w 253951
l) (w 253951 l))) (w 186859 l))) (w 131071 (b (w 186859 (b l (w 235519 l))) (w 186859 l))))))))))))))))))) (w 20479 (b (d (w 45631 (b (d (w 131071 (b (w 262111 l) (w 262111 l))))
(w 63487 (b (w 94207 (b (w 131071 (b (w 262111 l) (w 262111 l))) (w 131071 (b (w 262111 l) (w 262111 l))))) (w 94207 (b (w 131071 (b (w 253951 l) (w 253951 l))) (w 131071 (b (w
253951 l) (w 253951 l)))))))))) (w 29209 (b (d (b (w 63487 (b (w 116833 (b (w 131071 (b (w 262111 l) (w 262111 l))) (w 131071 l))) (w 116833 l))) (w 63487 (b (d l) (d l))))) (w
39679 (b (d (b (w 94207 (b (w 131071 l) (w 131071 l))) (w 94207 (b (w 131071 l) (w 131071 l))))) (w 40639 (b (w 45631 (b (d (w 131071 l)) (w 63487 (b (w 94207 (b (w 131071 l) (w
131071 l))) (w 94207 (b (w 131071 l) (w 131071 l))))))) (w 45631 (b (w 81919 (b (w 131071 l) (w 131071 l))) (w 63487 (b (w 81919 (b (w 94207 (b (w 131071 l) (w 131071 l))) (w 94207
(b (w 131071 l) (w 131071 l))))) (w 81919 (b (w 94207 (b (w 131071 l) (w 131071 l))) (w 94207 (b (w 131071 l) (w 131071 l))))))))))))))))))))) (w 10159 (b (w 16381 (b (w 26863 (b
(d (w 63487 (b (d (w 131071 (b (d (d l)) (d l)))) (d (w 131071 (b (w 253951 l) (w 253951 l))))))) (w 45631 (b (d (w 131071 (b (w 149503 (b (d l) (d l))) (w 149503 l)))) (w 63487 (b
(w 94207 (b (w 131071 (b (w 149503 (b (d l) (d l))) (w 149503 (b (d l) (d l))))) (w 131071 (b (w 149503 (b (d l) (d l))) (w 149503 (b (d l) (d l))))))) (w 94207 (b (w 131071 (b (w
149503 (b (w 253951 l) (w 253951 l))) (w 149503 l))) (w 131071 l))))))))) (w 26863 (b (d (w 63487 (b (d l) (d l)))) (w 45631 (b (d l) (w 63487 (b (w 94207 l) (w 94207 l))))))))) (w
16381 (b (w 18541 (b (w 20479 (b (d (w 45631 (b (d (w 131071 (b (d l) (d l)))) (w 63487 (b (w 94207 (b (w 131071 (b (d l) (d l))) (w 131071 (b (d l) (d l))))) (w 94207 (b (w 131071
(b (w 253951 l) (w 253951 l))) (w 131071 (b (w 253951 l) (w 253951 l)))))))))) (w 39679 (b (d (b (w 94207 (b (w 131071 l) (w 131071 l))) (w 94207 l))) (w 45631 (b (w 81919 (b (w
131071 l) (w 131071 l))) (w 63487 (b (w 81919 (b (w 94207 (b (w 131071 l) (w 131071 l))) (w 94207 (b (w 131071 l) (w 131071 l))))) (w 81919 (b (w 94207 (b (w 131071 l) (w 131071
l))) (w 94207 l))))))))))) (w 20479 (b (w 26863 (b (d (w 63487 (b (d (w 131071 (b (d l) (d l)))) (d l)))) (w 45631 (b (w 74167 (b (w 131071 l) (w 131071 l))) (w 63487 (b (w 74167
(b (w 94207 (b (w 131071 l) (w 131071 l))) (w 94207 (b (w 131071 l) (w 131071 l))))) (w 74167 (b (w 94207 (b (w 131071 l) (w 131071 l))) (w 94207 (b (w 131071 l) (w 131071
l))))))))))) (w 26863 (b (w 39679 (b (d (b (w 131071 l) (w 131071 l))) (w 40639 (b (w 63487 (b (d l) (d l))) (w 63487 (b (w 81919 (b (w 131071 l) (w 131071 l))) (w 81919 (b (w
131071 l) (w 131071 l))))))))) (w 29209 (b (d (b (w 63487 (b (w 116833 l) (w 116833 l))) (w 63487 (b (d l) (d l))))) (w 39679 (b (w 74167 (b l (w 79357 l))) (w 40639 (b (w 45631 (b
(d l) (w 63487 (b (w 94207 l) (w 94207 l))))) (w 45259 (b (d l) (w 45631 (b (w 74167 (b l (w 81919 l))) (w 63487 (b (w 74167 (b (w 81919 l) (w 81919 (b (w 94207 l) (w 94207 l)))))
(w 74167 (b l (w 81919 l))))))))))))))))))))) (w 18541 (b (w 20479 (b (d (w 45631 (b (d l) (w 63487 (b (w 94207 l) (w 94207 l)))))) (w 39679 (b (d l) (w 45631 (b (w 81919 l) (w
63487 (b (w 81919 l) (w 81919 l))))))))) (w 20479 (b (w 26863 (b (d (w 63487 (b (d l) (d l)))) (w 45631 (b (w 74167 l) (w 63487 (b (w 74167 (b l (w 94207 l))) (w 74167 l))))))) (w
26863 (b (w 39679 (b (d l) (w 40639 (b (w 63487 l) (w 63487 l))))) (w 29209 (b (d l) (w 39679 (b (w 74167 l) (w 40639 (b (w 45631 (b (d l) (w 63487 l))) (w 45259 (b (d l) (w 45631
(b (w 74167 l) (w 63487 l))))))))))))))))))))))) (w 9343 (b (w 10159 (b (d (d (w 45631 (b (d l) (w 63487 (b (w 94207 l) (w 94207 l))))))) (d (w 20479 (b (d (w 45631 (b (d l) (w
63487 l)))) (w 29209 (b (d l) (w 39679 (b (d l) (w 40639 (b (w 45631 (b l (w 63487 l))) (w 45631 (b (w 81919 l) (w 63487 l)))))))))))))) (w 10159 (b (d (w 26863 (b (d l) (w 45631
l)))) (w 18541 (b (w 20479 (b (d (w 45631 l)) (w 39679 l))) (w 20479 (b (w 26863 (b (d l) (w 45631 l))) (w 26863 (b (w 39679 l) (w 29209 (b l (w 39679
l))))))))))))))))))))))))))))))))))))))))))))) (w 229 (b (d (b (d (w 991 (b (d (d (d (w 7927 (b (w 8191 (b (w 9343 (b (w 16381 (b (d (d l)) (d (d l)))) (w 16381 (b (d l) (d l)))))
(w 9343 (b (d (d l)) (d l))))) (w 8191 (b (w 9343 (b (w 16381 (b (d l) (d l))) (w 16381 (b (d l) (d l))))) (w 9343 (b (d l) (d l)))))))))) (d (d (w 3967 (b (d l) (d l)))))))) (d (w
991 (b (w 1831 (b (d (d l)) (d l))) (w 1831 (b (d l) (d l)))))))) (w 367 (b (w 619 (b (w 733 (b (w 1237 (b (d (b (d (w 8191 l)) (d (w 8191 l)))) (d (d l)))) (w 1237 (b (d (b (d l)
(d l))) (d (d l)))))) (w 733 (b (w 991 (b (w 1279 (b (d (b (d (b (w 7927 l) (w 7927 l))) (d l))) (w 1459 (b (d (b (d l) (d l))) (d (w 5119 l)))))) (w 1279 (b (d (b (w 3967 (b (w
5113 l) (w 5113 l))) (w 3967 l))) (w 1459 (b (d l) (d l))))))) (w 991 (b (w 1279 (b (d (b (d l) (d l))) (w 1459 (b (d l) (d l))))) (w 1279 (b (d l) (w 1459 (b (d l) (d l)))))))))))
(w 619 (b (d (b (w 1471 (b (w 2473 l) (w 2473 l))) (w 1471 (b (d l) (d l))))) (w 919 (b (w 991 (b (d l) (d l))) (w 991 (b (w 1279 (b (w 1471 (b (w 2557 l) (w 2557 l))) (w 1459 (b
(w 1471 (b (w 2917 l) (w 2917 l))) (w 1471 (b (d l) (d l))))))) (w 1279 (b (w 1471 (b (w 2557 l) (w 2557 l))) (w 1459 l))))))))))))))) (w 127 (b (w 229 (b (d (b (d (w 991 (b (d l)
(d l)))) (d (w 991 (b (w 1831 l) (w 1831 l)))))) (w 367 (b (w 619 (b (w 733 (b (w 1237 (b (d l) (d l))) (w 1237 (b (d l) (d l))))) (w 733 (b (w 739 (b (w 991 (b (d l) (d l))) (w
991 (b (w 1279 (b (d l) (w 2539 l))) (w 1279 (b (w 2293 l) (w 2293 l))))))) (w 739 (b (w 991 (b (d l) (d l))) (w 991 (b (w 1279 (b (d l) (w 2539 l))) (w 1279 l))))))))) (w 619 (b
(d l) (w 739 (b (w 991 l) (w 919 (b (w 991 l) (w 991 (b (w 1279 l) (w 1279 l))))))))))))) (w 229 (b (d (b (d l) (d l))) (w 367 (b (w 619 (b l (w 733 l))) (w 619 l))))))))))) (w 61
(b (d (w 127 (b (w 151 (b (w 229 (b (d (b (w 487 (b (d (d l)) (d (d l)))) (w 487 (b (d (w 1831 l)) (d l))))) (w 367 (b (w 487 (b (w 733 (b (w 1279 l) (w 1279 l))) (w 733 (b (w 1279
l) (w 1279 l))))) (w 487 (b (w 919 l) (w 919 l))))))) (w 229 (b (d (b (w 487 (b (w 607 (b (d l) (d l))) (w 607 (b (d l) (d l))))) (w 487 (b (w 607 (b (d l) (d l))) (w 607 l))))) (w
367 (b (w 379 (b (w 487 (b (w 733 l) (w 733 l))) (w 487 (b (w 607 (b (w 733 (b (w 1213 l) (w 1213 l))) (w 733 l))) (w 607 (b (w 733 l) (w 733 l))))))) (w 379 (b (w 487 (b (w 757 l)
(w 757 l))) (w 487 (b (w 607 (b (w 919 l) (w 919 l))) (w 607 l))))))))))) (w 151 (b (w 229 (b (d (b (w 487 (b (d l) (d l))) (w 487 l))) (w 367 (b (w 487 (b (w 733 l) (w 733 l))) (w
487 l))))) (w 229 (b (d l) (w 367 (b (w 379 (b l (w 487 l))) (w 379 l)))))))))) (d (w 127 (b (w 151 (b (w 229 (b (d l) (w 367 (b (w 619 l) (w 619 l))))) (w 229 (b (d l) (w 367
l))))) (w 151 (b (w 229 (b (d l) (w 367 l))) (w 229 (b l (w 367 l)))))))))))) (w 37 (b (d (b (w 127 (b (w 229 (b (d l) (w 367 (b (d l) (d l))))) (w 229 (b l (w 367 l))))) (w 127 (b
(w 229 (b (d l) (w 367 l))) (w 229 l))))) (d (w 127 l)))))) (w 29 (b (w 31 (b (w 37 (b (w 61 (b (w 73 (b (w 127 (b u (d (w 463 (b u (w 487 (b u (d (d (w 1951 (b (d (d (w 8191 (b u
(w 8467 (b (w 15607 (b u (d (d (d (w 131071 (b u (w 249727 (b u (d (w 524287 (b u (d (d (w 3995647 (b (w 4335103 (b (d (d (d l))) (d (d l)))) (w 4335103 (b (d (d l)) (d (d
l)))))))))))))))))))) (w 9343 (b (w 15607 (b u (d (d (d (w 131071 (b (w 249727 (b (d (w 524287 (b u (d (w 1900543 (b u (d (w 4194271 (b u (w 4335151 (b u (d (d (w 17340607 (b (d (w
67108351 (b (w 127860223 l) (w 127860223 l)))) (d (w 67108351 (b (w 127860223 l) (w 127860223 l))))))))))))))))))) (d (w 524287 (b (d (b (w 1900543 (b (d (w 3995647 (b (w 4194271
(b (d (d (d (w 33554167 (b (d l) (d l)))))) (d (d (d l))))) (w 4194271 (b (d (d (d l))) (d (d (d l)))))))) (d (w 3995647 (b (w 4194271 (b (w 4335151 (b (d (b (d (w 33554167 l)) (d
(w 33554167 l)))) (d (d l)))) (w 4335151 (b (d (b (d l) (d l))) (d (d l)))))) (w 4194271 (b (w 4335151 (b (d (b (d l) (d l))) (d (d l)))) (w 4335151 (b (d (b (d l) (d l))) (d (d
l))))))))))) (w 1900543 (b (d (w 3995647 (b (w 4194271 (b (d (d l)) (d (d l)))) (w 4194271 (b (d (d l)) (d l)))))) (d (w 3995647 (b (w 4194271 (b (w 4335151 (b (d l) (d l))) (w
4335151 (b (d l) (d l))))) (w 4194271 (b (w 4335151 (b (d l) (d l))) (w 4335151 (b (d l) (d l)))))))))))) (d (w 1900543 (b (d l) (d l))))))))) (w 249727 (b (d (w 524287 (b (d (b (w
1900543 (b (d l) (d l))) (w 1900543 (b (d l) (d l))))) (d (w 1900543 l))))) (d (w 524287 (b (d (b (w 1900543 l) (w 1900543 l))) (d l))))))))))))) (w 15607 (b (d (w 33871 (b (d (b
(w 131071 (b (d (w 499423 (b (w 524287 (b u (w 541927 (b u (d (d (w 4194271 (b (d (d l)) (d (d l)))))))))) (w 524287 (b (w 541927 (b u (w 1048573 (b u (d (w 4194271 (b (d (d (w
16777183 (b (w 33554167 l) (w 33554167 l))))) (d (d l))))))))) (w 541927 (b (d (d (w 4194271 (b (d (d l)) (d (d l)))))) (d (d (w 4194271 l)))))))))) (d (w 499423 (b (w 524287 (b (w
541927 (b (w 1048573 (b (d (d l)) (d (d l)))) (w 1048573 (b (d l) (d l))))) (w 541927 (b (d (d l)) (d l))))) (w 524287 (b (w 541927 (b (w 1048573 (b (d l) (d l))) (w 1048573 (b (d
l) (d l))))) (w 541927 (b (d l) (d l)))))))))) (w 131071 (b (d (w 270967 (b (w 499423 (b (w 524287 (b (d (b (d l) (d l))) (d l))) (w 524287 (b (d l) (d l))))) (w 499423 (b (w
524287 (b (d l) (d l))) (w 524287 (b (d l) (d l)))))))) (d (w 270967 (b (w 499423 l) (w 499423 l)))))))) (d (w 131071 (b (w 149503 (b (d l) (d l))) (w 149503 (b (d l) (d l)))))))))
(d (w 33871 (b (d (b (w 131071 l) (w 131071 l))) (d (w 131071 l))))))))))))))) (d (d (w 8191 (b (w 8467 (b (w 16381 (b (w 31231 l) (w 31231 l))) (w 9343 (b (w 16381 (b (w 31231 (b
(d l) (d l))) (w 31231 l))) (w 16381 (b (w 31231 l) (w 31231 l))))))) (w 8467 (b (d l) (w 9343 (b (d (w 31231 l)) (d l)))))))))))))))))))) (w 127 (b (d (w 463 (b (w 487 (b (d (d (d
(d l)))) (d (d (w 1951 (b (d l) (d l))))))) (w 487 (b (d (d (d l))) (d (d l))))))) (d (w 463 (b (w 487 (b (d (d l)) (d l))) (w 487 (b (d l) (d l)))))))))) (w 73 (b (w 127 (b (d (w
463 (b (d (w 991 (b (d (d l)) (d l)))) (d (w 991 (b (d l) (d l))))))) (d (w 463 (b (d l) (d l)))))) (w 127 (b (d (w 463 (b (d l) (d l)))) (d (w 463 l)))))))) (w 61 (b (d (w 127 (b
(w 151 (b (d (w 463 l)) (d (w 463 l)))) (w 151 (b (d l) (d l)))))) (d (w 127 (b (w 151 (b (d l) (d l))) (w 151 (b (d l) (d l)))))))))) (w 37 (b (d (b (w 127 (b (d l) (d l))) (w 127
(b (d l) (d l))))) (d (w 127 l)))))) (w 31 (b (w 37 (b (w 47 (b (w 61 (b (w 73 (b (w 127 (b (d (w 487 (b (w 751 (b (w 1279 (b (d (b (d (b (w 6007 (b (w 8191 (b (w 9343 (b (w 15583
(b (w 16381 (b (d (w 40903 (b (d l) (d l)))) (d (w 40903 l)))) (w 16381 (b (d (w 40903 l)) (d l))))) (w 15583 (b (w 16381 (b (w 18541 (b (d l) (d l))) (w 18541 (b (d l) (d l)))))
(w 16381 (b (w 18541 (b (d l) (d l))) (w 18541 (b (d l) (d l))))))))) (w 9343 (b (w 15583 (b (d l) (d l))) (w 15583 (b (w 18541 (b (d l) (d l))) (w 18541 (b l (d l))))))))) (w 8191
(b (w 9343 (b (w 15583 (b (w 16381 (b (d l) (d l))) (w 16381 (b (d l) (d l))))) (w 15583 (b (w 16381 (b (w 18541 (b (d l) (d l))) (w 18541 (b (d l) (d l))))) (w 16381 (b (w 18541
(b (d l) (d l))) (w 18541 (b (d l) (d l))))))))) (w 9343 (b (w 15583 (b (d l) (d l))) (w 15583 (b (w 18541 l) (w 18541 l))))))))) (w 6007 (b (w 8191 (b (w 9343 (b (w 15583 (b (w
16381 (b (d l) (d l))) (w 16381 (b (d l) (d l))))) (w 15583 (b (w 16381 (b (w 18541 (b (d l) (d l))) (w 18541 (b (d l) (d l))))) (w 16381 (b (w 18541 (b (d l) (d l))) (w 18541 (b
(d l) (d l))))))))) (w 9343 (b (w 15583 (b (d l) (d l))) (w 15583 l))))) (w 8191 (b (w 9343 (b (w 15583 (b (w 16381 (b (d l) (d l))) (w 16381 (b (d l) (d l))))) (w 15583 (b (w
16381 (b (w 18541 (b l (d l))) (w 18541 l))) (w 16381 (b (w 18541 l) (w 18541 l))))))) (w 9343 (b (w 15583 l) (w 15583 l))))))))) (d (w 6007 (b (w 8191 (b (w 9343 (b (w 15583 l) (w
15583 l))) (w 9343 (b (w 15583 l) (w 15583 l))))) (w 8191 (b (w 9343 (b (w 15583 l) (w 15583 l))) (w 9343 (b (w 15583 l) (w 15583 l)))))))))) (w 1459 (b (d (b (d (w 6007 (b (w 8191
(b (w 15583 l) (w 15583 l))) (w 8191 (b (w 15583 l) (w 15583 l)))))) (d (w 6007 (b (w 8191 (b (w 15583 l) (w 15583 l))) (w 8191 l)))))) (w 2539 (b (d (b (w 6007 (b (w 8191 l) (w
8191 l))) (w 6007 (b (w 8191 l) (w 8191 l))))) (d (w 5119 (b (w 6007 (b (w 8191 l) (w 8191 l))) (w 5839 (b l (w 6007 (b (w 8191 l) (w 8191 l)))))))))))))) (w 1279 (b (d (b (d (b (w
8191 l) (w 8191 l))) (d l))) (w 1459 (b (d (b (d l) (d l))) (w 1879 (b (d (d l)) (w 2539 (b (d l) (d l))))))))))) (w 751 (b (w 1279 (b (w 1951 (b (w 2557 (b (d (b (w 6007 l) (w
6007 l))) (d l))) (w 2557 (b (d l) (d l))))) (w 1459 (b (w 1951 (b (w 2917 (b (d l) (d l))) (w 2917 (b (d l) (d l))))) (w 1951 (b (w 2539 (b (d l) (d l))) (w 2539 (b (d l) (d
l))))))))) (w 1279 (b (w 1951 (b (w 2557 (b (d l) (d l))) (w 2557 (b (d l) (d l))))) (w 1459 (b (w 1951 (b (w 2917 l) (w 2917 l))) (w 1879 (b (w 1951 (b (d l) (d l))) (w 1951 (b (w
2539 (b l (d l))) (w 2539 l)))))))))))))) (d (w 487 (b (w 751 (b (w 1279 l) (w 1279 l))) (w 751 (b (w 1279 l) (w 1279 l)))))))) (w 127 (b (d (w 487 (b (w 739 (b (w 751 (b (d l) (d
l))) (w 751 (b (w 1279 l) (w 1279 l))))) (w 739 l)))) (d (w 487 l)))))) (w 73 (b (w 127 (b (d (d (w 619 (b l (w 751 l))))) (d (d l)))) (w 127 (b (d (d l)) (d (d l)))))))) (w 59 (b
(w 61 (b (w 73 (b (w 127 (b (d (w 487 (b (d (d l)) (d (d l))))) (d (w 487 (b (d l) (d l)))))) (w 127 (b (d (w 487 (b (d l) (d l)))) (d (w 487 l)))))) (w 73 (b (w 127 (b (d (d l))
(d (d l)))) (w 127 (b (d (d l)) (d l))))))) (w 61 (b (w 73 (b (w 127 (b (w 191 (b (d (w 487 (b (d l) (d l)))) (w 239 (b (d (w 487 (b (d l) (d l)))) (w 383 (b (w 487 (b (d l) (d
l))) (w 479 (b (w 487 (b (d l) (d l))) (w 487 (b (w 761 l) (w 761 l))))))))))) (w 191 (b (d (w 487 l)) (w 239 (b (d l) (w 383 l))))))) (w 127 (b (w 191 (b (d (w 487 l)) (w 239 (b
(d l) (w 383 l))))) (w 191 (b (d l) (w 239 (b l (w 383 l))))))))) (w 73 (b (w 127 (b (w 191 (b (d l) (w 239 (b (d l) (w 383 l))))) (w 191 (b (d l) (w 239 l))))) (w 127 (b (w 191 (b
(d l) (w 239 (b l (w 383 l))))) (w 191 l))))))))))) (w 47 (b (w 61 (b (d (w 127 (b (w 151 (b (d (w 487 l)) (d (w 379 l)))) (w 151 (b (d l) (d l)))))) (d (w 127 (b (w 151 (b (d l)
(d l))) (w 151 (b (d l) (d l)))))))) (w 59 (b (w 61 (b (d (w 127 (b (w 151 (b (d l) (d l))) (w 151 (b (d l) (d l)))))) (d (w 127 (b (w 151 (b (d l) (d l))) (w 151 l)))))) (w 61 (b
(w 113 (b (w 127 (b (d l) (d l))) (w 127 (b (w 151 (b (w 191 (b (d l) (w 239 l))) (w 191 (b (w 379 l) (w 227 l))))) (w 151 (b (w 191 l) (w 191 l))))))) (w 113 (b (w 127 l) (w 127
(b (w 151 (b (w 191 l) (w 191 l))) (w 151 l))))))))))))) (w 37 (b (w 47 (b (w 73 (b (w 127 (b (d l) (d l))) (w 127 (b (d l) (d l))))) (w 59 (b (w 73 (b (w 127 l) (w 127 l))) (w 73
(b (w 127 l) (w 127 l))))))) (w 47 (b (d (w 127 l)) (w 59 (b (d l) (w 113 l))))))))))))) (w 23 (b (w 31 (b (d (b (d (w 127 (b (w 199 l) (w 199 l)))) (d l))) (d (d l)))) (w 29 (b (w
31 (b (d (b (d l) (d l))) (d l))) (w 31 (b (w 47 (b (w 61 (b (d l) (d l))) (w 59 (b (w 61 (b (d l) (d l))) (w 61 (b (d l) (d l))))))) (w 47 (b (d l) (w 59 l))))))))))))))) (d (d (d
(w 19 l)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem certificate_checked :
    chk certificate [] [5, 7, 13, 79, 157, 313] 3 = true := by decide +kernel

/-- Exhaustive finite certificate for the remaining two-factor ledger. -/
theorem forest_contradiction {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hExcluded : ∀ y ∈ ([5, 7, 13, 79, 157, 313] : List ℕ), y ∉ P) : False := by
  apply sound C certificate [] [5, 7, 13, 79, 157, 313] 3 certificate_checked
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
      exact h5 (hqeq ▸ hqQ)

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
