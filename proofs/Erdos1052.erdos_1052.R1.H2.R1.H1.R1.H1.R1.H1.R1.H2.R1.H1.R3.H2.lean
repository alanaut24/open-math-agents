/- Class5 modulo6 of the odd exponent-seven bound, for alanaut24.
@drdedge's accepted PR47471 supplies odd-exponent primality and the unchanged
180/40-node component certificates. @Dolcruz's endpoint method underlies
this search; the forest and balance lemmas credit @gregplumbly PR41247,
@aroth01, and @adammcarter. The charged actual seed is globally unconsumed;
its singleton component or internal charge reserves one ternary unit.
All17222 states use checked Nat64 prices and upward path bounds. Depth/mode
hints and prices are untrusted and explicitly checked. Full kernel pending. -/
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3
import Mathlib
namespace E7N0
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
   B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod
def upOk (X : List ℕ) : Bool := decide (2 * 243 * X.prod ≤ 256 * succProd X)
def ledgerLeft (X : List ℕ) : ℕ :=
  if (3 ^ 1 * succProd X) % 3 ^ 5 == 0 then 0
  else if (3 ^ 2 * succProd X) % 3 ^ 5 == 0 then 1
  else if (3 ^ 3 * succProd X) % 3 ^ 5 == 0 then 2
  else if (3 ^ 4 * succProd X) % 3 ^ 5 == 0 then 3 else 4
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 256 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)
  hm : 128 ≤ m
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X
theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx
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
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))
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
end E7N0
namespace E7N0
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
end E7N0
namespace E7N1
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
def supportedPrimes : List ℕ :=
  [7,31,127,8191,131071,524287,2147483647,2305843009213693951]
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
end E7N1
namespace E7N2
open scoped BigOperators
open E7N1 (supportedPrimes mersenne_alternatives)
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
end E7N2
namespace E7N3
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
end E7N3
namespace E7N4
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
        E7N3.weight (children primePass bad) farFloor depth q := by
  apply E7N3.iterated_path_bound
    far_growth (children_growth primePass bad) depth g P
    (fun p hp => (hP p hp).1.two_le) ?_ hinj
  intro p hp hg
  exact consumer_covered hprime (hP _ hg).1 (hP _ hg).2
    (hP p hp).1 (hP p hp).2 (hdiv p hp hg) (hsq p hp hg) (hbad p hp hg)
end E7N4
namespace E7N5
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
end E7N5
namespace E7N6
open E7N5 (bases powMod)
def primePass (p : ℕ) : Bool :=
  Nat.ble 2 p &&
    (if p < 256 ^ 16 then
      bases.all (fun b => Nat.beq p b || Nat.beq (Nat.gcd b p) 1) &&
      bases.all (fun b => Nat.beq p b || Nat.beq (powMod p 16 b (p - 1)) (1 % p))
    else true)
theorem primePass_eq (p : ℕ) :
    primePass p = E7N5.primePass p := by
  by_cases hbound : p < 256 ^ 16
  · apply Bool.eq_iff_iff.mpr
    simp only [primePass, E7N5.primePass, if_pos hbound,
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
  · simp only [primePass, E7N5.primePass, if_neg hbound]
theorem prime_admitted (p : ℕ) (hp : p.Prime) : primePass p = true := by
  rw [primePass_eq]
  exact E7N5.prime_admitted p hp
theorem rejected_not_prime {p : ℕ} (h : primePass p = false) : ¬ p.Prime := by
  rw [primePass_eq] at h
  exact E7N5.rejected_not_prime h
end E7N6
namespace E7N7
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
theorem endpoint_spent_source {P : Finset ℕ} {c p q : ℕ}
    (hunique : ∀ x ∈ P, ∀ y ∈ P, c ∣ x + 1 → c ∣ y + 1 → x = y)
    (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q) (hused : c ∣ p + 1) :
    ¬ c ∣ q + 1 := fun hd => hpq (hunique p hp q hq hused hd)
end E7N7
namespace E7N8
structure Endpoint where
  used : Finset ℕ
  threes : ℕ
  value : ℚ
  nonneg : 0 ≤ value
def fits (e : Endpoint) (F : Finset ℕ) (b : ℕ) : Prop := e.used ⊆ F ∧ e.threes ≤ b
instance (e : Endpoint) (F : Finset ℕ) (b : ℕ) : Decidable (fits e F b) := by
  unfold fits
  infer_instance
def valid (w tail : ℚ) : List Endpoint → Finset ℕ → ℕ → Prop
  | [], F, b => tail ≤ w^(F.card+b)
  | e::es, F, b => fits e F b ∧ valid w tail es (F \ e.used) (b-e.threes)
end E7N8
namespace E7N8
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
end E7N8
namespace E7N8
def gain (w : ℚ) (e : Endpoint) : ℚ := e.value / w ^ (e.used.card + e.threes)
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
end E7N8
namespace E7N8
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
end E7N8
namespace E7N9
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
end E7N9
namespace E7N10
open E7N0 (subProds mem_subProds dvd_of_primes)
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
end E7N10
namespace E7N11
open E7N0 (subProdsLe mem_subProdsLe)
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
    E7N10.root_factorization hF hp hp2 hknown hsq hbudget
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
      E7N5.primePass row.1 && decide (row.1 ∉ banned)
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
  exact ⟨hrow, ⟨⟨⟨hlo, hhi⟩, E7N5.prime_admitted p hp⟩, hban⟩⟩
end E7N11
namespace E7N12
open E7N8
def primes (F : List ℕ) (b lo B : ℕ) (banned : List ℕ) : List ℕ :=
  ((E7N11.options F b lo B banned).map Prod.fst).dedup
theorem primes_nodup (F banned : List ℕ) (b lo B : ℕ) :
    (primes F b lo B banned).Nodup := List.nodup_dedup _
theorem prime_mem {F banned : List ℕ} {p b lo B : ℕ}
    (hF : ∀ c ∈ F, c.Prime) (hp : p.Prime) (hp2 : p ≠ 2)
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ F)
    (hsq : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ p + 1)
    (hbudget : ¬ 3 ^ (b + 1) ∣ p + 1)
    (hlo : lo ≤ p) (hhi : p ≤ B) (hban : p ∉ banned) :
    p ∈ primes F b lo B banned := by
  obtain ⟨d, j, hj⟩ := E7N11.prime_covered
    hF hp hp2 hknown hsq hbudget hlo hhi hban
  simp only [primes, List.mem_dedup]
  exact List.mem_map.mpr ⟨(p, d, j), hj, rfl⟩
def endpoint (F : Finset ℕ) (value : ℕ → ℚ) (hv : ∀ q, 0 ≤ value q)
    (q : ℕ) : Endpoint where
  used := F.filter (fun c => c ∣ q + 1)
  threes := (q + 1).factorization 3
  value := value q
  nonneg := hv q
def endpoints (F : Finset ℕ) (value : ℕ → ℚ) (hv : ∀ q, 0 ≤ value q)
    (qs : List ℕ) : List Endpoint := qs.map (endpoint F value hv)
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
end E7N12
namespace E7N8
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
end E7N8
namespace E7N13
open E7N12
def cost (F : Finset ℕ) (q : ℕ) : ℕ :=
  (F.filter (fun c => c ∣ q + 1)).card + (q + 1).factorization 3
end E7N13
namespace E7N15
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child two_mul_le path_bound)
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
end E7N15
namespace E7N16
open scoped BigOperators
open E7N0
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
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
end E7N16
namespace E7N17
open scoped BigOperators
open E7N0
open E7N16 (ledger_next_dvd)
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
  apply E7N9.sum_charge_le
    (fun q _ => (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl)
  exact remaining_product C h hT hTX
theorem zero_budget {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N p : ℕ} (h : St P X Y N)
    (hz : ledgerLeft X = 0) (hp : p ∈ P) (hpX : p ∉ X) :
    ¬ 3 ∣ p + 1 := by
  have hh := E7N16.remaining_budget C h hp hpX
  simpa only [hz, zero_add, pow_one] using hh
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
end E7N17
namespace E7N18
open E7N0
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
end E7N18
namespace E7N19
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
    · exact E7N7.absent_source
        (hclosure v hvp hv2 hv3) (hYP v hy) hpP
    · exact E7N7.unavailable_source hXP hprefix
        (hclosure v hvp hv2 hv3) (hunique v hvp hv2 hv3)
        (hopen v) hvlo hvF hpP hpX
    · exact E7N7.endpoint_spent_source
        (hunique v hvp hv2 hv3) hrP hpP (Nat.ne_of_lt hrp) hvused
end E7N19
namespace E7N20
open E7N0 (Ctx St)
open E7N16
open E7N18 (floor raised_state known_lt)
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
end E7N20
namespace E7N21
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
end E7N21
namespace E7C13
open E7N5 (bases powMod)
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
  · have hh := E7N6.prime_admitted p hp
    simp only [E7N6.primePass, if_pos hbound,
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
end E7C13
namespace E7C27
def multipliers (test : ℕ → Bool) (bad : List ℕ) (c : ℕ) : List ℕ :=
  (List.range 30).filter fun m =>
    decide (2 ≤ m) && decide (m % 2 = 0) && decide (¬ c ∣ m) &&
      bad.all (fun v => decide (¬ v ∣ m)) &&
      test (m * c - 1)
def children (test : ℕ → Bool) (bad : List ℕ) (c : ℕ) : List ℕ :=
  (multipliers test bad c).map (fun m => m * c - 1)
theorem multipliers_eq (test : ℕ → Bool) (bad : List ℕ) (c : ℕ) :
    multipliers test bad c = E7N4.multipliers
      test bad c := by
  unfold multipliers E7N4.multipliers
  apply List.filter_congr
  intro m _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true]
  tauto
theorem children_eq (test : ℕ → Bool) (bad : List ℕ) (c : ℕ) :
    children test bad c = E7N4.children
      test bad c := by
  rw [children, multipliers_eq]
  rfl
end E7C27
class E7C25 where
  useBaseTwo : Bool
namespace E7C16
def zeroMode : E7C25 := ⟨false⟩
def oneMode : E7C25 := ⟨true⟩
variable [mode : E7C25]
include mode
def tests : List ℕ := if mode.useBaseTwo then [2] else []
def primePass (p : ℕ) : Bool :=
  E7C13.primePassUsing tests p
theorem prime_admitted (p : ℕ) (hp : p.Prime) : primePass p = true := by
  apply E7C13.prime_admitted_using tests ?_ p hp
  intro b hb
  unfold tests at hb
  split_ifs at hb <;> simp_all [E7N5.bases]
end E7C16
namespace E7C1
variable [mode : E7C25]
include mode
open scoped BigOperators
def potential (bad : List ℕ) (depth p : ℕ) : ℚ :=
  E7N3.weight
    (E7N4.children E7C16.primePass bad)
    E7N4.farFloor depth p
theorem one_add_le (bad : List ℕ) (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ potential bad depth p :=
  E7N3.A_le_weight
    E7N4.far_growth depth hp
theorem le_B (bad : List ℕ) (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    potential bad depth p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
  E7N3.weight_le_B
    E7N4.far_growth
    (E7N4.children_growth
      E7C16.primePass bad) depth hp
theorem step (bad : List ℕ) (depth : ℕ) {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hbad : ∀ v ∈ bad, ¬ v ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * potential bad depth p ≤ potential bad depth c :=
  E7N3.weight_step
    E7N4.far_growth
    (E7N4.children_growth
      E7C16.primePass bad) depth hc.two_le hp.two_le
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hc hc2 hp hp2 hd)
    (E7N4.consumer_covered
      E7C16.prime_admitted hc hc2 hp hp2 hd hsq hbad)
end E7C1
namespace E7C2
variable [mode : E7C25]
include mode
open scoped BigOperators
def potential (bad : List ℕ) (depth p : ℕ) : ℚ :=
  E7N3.weight
    (E7C27.children E7C16.primePass bad)
    E7N4.farFloor depth p
theorem potential_eq (bad : List ℕ) (depth p : ℕ) :
    potential bad depth p = E7C1.potential bad depth p := by
  have hc : E7C27.children E7C16.primePass bad =
      E7N4.children E7C16.primePass bad :=
    funext (E7C27.children_eq E7C16.primePass bad)
  unfold potential E7C1.potential
  rw [hc]
theorem one_add_le (bad : List ℕ) (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ potential bad depth p :=
  by simpa only [potential_eq] using E7C1.one_add_le bad depth hp
theorem le_B (bad : List ℕ) (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    potential bad depth p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
  by simpa only [potential_eq] using E7C1.le_B bad depth hp
theorem step (bad : List ℕ) (depth : ℕ) {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hbad : ∀ v ∈ bad, ¬ v ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * potential bad depth p ≤ potential bad depth c :=
  by simpa only [potential_eq] using
    E7C1.step bad depth hc hc2 hp hp2 hd hsq hbad
end E7C2
namespace E7C4
theorem composite_of_factor {q f : ℕ}
    (hf : 1 < f) (hfq : f < q) (hd : f ∣ q) : ¬ q.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
theorem composite49141 : ¬ (49141 : ℕ).Prime :=
  composite_of_factor (f := 157) (by decide) (by decide) ⟨313, by decide⟩
theorem composite226801 : ¬ (226801 : ℕ).Prime :=
  composite_of_factor (f := 337) (by decide) (by decide) ⟨673, by decide⟩
def primePass (p : ℕ) : Bool :=
  !(Nat.beq p 49141) && !(Nat.beq p 226801) &&
    E7C13.primePassTwoThree p
private theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases he : Nat.beq a b with
  | false => rfl
  | true => exact (h (Nat.beq_eq.mp he)).elim
theorem prime_admitted (p : ℕ) (hp : p.Prime) : primePass p = true := by
  have h1 : p ≠ 49141 := fun he => composite49141 (he ▸ hp)
  have h2 : p ≠ 226801 := fun he => composite226801 (he ▸ hp)
  simpa only [primePass, beq_false h1, beq_false h2, Bool.not_false,
    Bool.true_and] using E7C13.prime_admitted_two_three p hp
end E7C4
namespace E7N24
def options (F : List ℕ) (b lo B : ℕ) (banned : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (E7N11.rows F b B).filter fun row =>
    Nat.ble lo row.1 && Nat.ble row.1 B && decide (row.1 ∉ banned) &&
      E7C4.primePass row.1
theorem prime_covered {F banned : List ℕ} {p b lo B : ℕ}
    (hF : ∀ c ∈ F, c.Prime) (hp : p.Prime) (hp2 : p ≠ 2)
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ F)
    (hsq : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ p + 1)
    (hbudget : ¬ 3 ^ (b + 1) ∣ p + 1)
    (hlo : lo ≤ p) (hhi : p ≤ B) (hban : p ∉ banned) :
    ∃ d j, (p, d, j) ∈ options F b lo B banned := by
  obtain ⟨d,j,hrow⟩ := E7N11.row_coverage hF hp hp2 hknown hsq hbudget hhi
  refine ⟨d,j,?_⟩
  simp only [options, List.mem_filter, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq]
  exact ⟨hrow, ⟨⟨⟨hlo,hhi⟩,hban⟩,
    E7C4.prime_admitted p hp⟩⟩
end E7N24
namespace E7N25
variable [mode : E7C25]
include mode
open scoped BigOperators
open E7N15
open E7C2 (potential)
theorem product_bound {P K F : Finset ℕ} (forest : PriorityForest P K F)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hsquare : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ P, ¬ c * c ∣ p + 1)
    (bad : ℕ → List ℕ) (depth : ℕ)
    (hbad : ∀ r ∈ roots (P \ K) forest.parent,
      ∀ p ∈ P \ K, r < p → ∀ v ∈ bad r, ¬ v ∣ p + 1) :
    ∏ p ∈ P \ K, (1 + 1 / (p : ℚ)) ≤
      ∏ r ∈ roots (P \ K) forest.parent, potential (bad r) depth r := by
  apply E7N15.product_bound
    (fun r p => potential (bad r) depth p)
    (fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1.pos)
    forest.descending forest.injective
  · intro r hr p hp hroot
    exact E7C2.one_add_le (bad r) depth
      (hP p (Finset.mem_sdiff.mp hp).1).1.two_le
  · intro r hr p hp hroot hpar
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hcP := (Finset.mem_sdiff.mp hpar).1
    have hc3 := forest.ordinary_parent p hp hpar
    have hlt : r < p := component_root_lt forest.descending
      (Finset.mem_filter.mpr ⟨hp, hroot⟩) hpar
    exact E7C2.step (bad r) depth
      (hP _ hcP).1 (hP _ hcP).2 (hP p hpP).1 (hP p hpP).2
      (forest.divides p hp)
      (hsquare _ (hP _ hcP).1 (hP _ hcP).2 hc3 p hpP)
      (hbad r hr p hp hlt)
end E7N25
namespace E7N26
variable [mode : E7C25]
include mode
open scoped BigOperators
open E7N2 (survivors weight cutoff)
open E7C2 (potential)
def tail (N : ℕ) : ℚ :=
  (∏ q ∈ survivors [] [] N, weight q) *
    (((cutoff : ℚ) + 1) / ((cutoff : ℚ) - 3))
theorem product_bound (bad : ℕ → List ℕ) (depth : ℕ) (R : Finset ℕ)
    (N : ℕ) (hN : 5 ≤ N)
    (hprime : ∀ q ∈ R, q.Prime)
    (hpow : ∀ q ∈ R, ∃ k, q + 1 = 2 ^ k)
    (hRN : ∀ q ∈ R, N ≤ q) :
    ∏ q ∈ R, potential (bad q) depth q ≤ tail N := by
  apply E7N2.supported_product_bound
    (fun q => potential (bad q) depth q) R [] [] N hN hprime hpow hRN
    (fun q _ => by simp) (fun q _ => by simp)
  intro q hq
  refine ⟨?_, E7C2.le_B (bad q) depth (hprime q hq).two_le⟩
  exact (show (0 : ℚ) ≤ 1 + 1 / (q : ℚ) by positivity).trans
    (E7C2.one_add_le (bad q) depth (hprime q hq).two_le)
end E7N26
namespace E7N27
open E7N8
def primes (F : List ℕ) (b lo B : ℕ) (banned : List ℕ) : List ℕ :=
  ((E7N24.options F b lo B banned).map Prod.fst).dedup
theorem primes_nodup (F banned : List ℕ) (b lo B : ℕ) :
    (primes F b lo B banned).Nodup := List.nodup_dedup _
theorem prime_mem {F banned : List ℕ} {p b lo B : ℕ}
    (hF : ∀ c ∈ F, c.Prime) (hp : p.Prime) (hp2 : p ≠ 2)
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ F)
    (hsq : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ p + 1)
    (hbudget : ¬ 3 ^ (b + 1) ∣ p + 1)
    (hlo : lo ≤ p) (hhi : p ≤ B) (hban : p ∉ banned) :
    p ∈ primes F b lo B banned := by
  obtain ⟨d, j, hj⟩ := E7N24.prime_covered
    hF hp hp2 hknown hsq hbudget hlo hhi hban
  simp only [primes, List.mem_dedup]
  exact List.mem_map.mpr ⟨(p, d, j), hj, rfl⟩
def endpoint (F : Finset ℕ) (value : ℕ → ℚ) (hv : ∀ q, 0 ≤ value q)
    (q : ℕ) : Endpoint where
  used := F.filter (fun c => c ∣ q + 1)
  threes := (q + 1).factorization 3
  value := value q
  nonneg := hv q
def endpoints (F : Finset ℕ) (value : ℕ → ℚ) (hv : ∀ q, 0 ≤ value q)
    (qs : List ℕ) : List Endpoint := qs.map (endpoint F value hv)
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
end E7N27
namespace E7N28
variable [mode : E7C25]
include mode
open scoped BigOperators
open E7N8
open E7N13
open E7C2 (potential)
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
    (E7C2.one_add_le (bad q) depth hq)
def farWeight (B : ℕ) : ℚ := ((B : ℚ) + 1) / ((B : ℚ) - 1)
theorem farWeight_one_le {B : ℕ} (hB : 2 ≤ B) : 1 ≤ farWeight B := by
  have hBq : (2 : ℚ) ≤ B := by exact_mod_cast hB
  unfold farWeight
  rw [le_div_iff₀ (by linarith)]
  linarith
theorem pathValue_far (bad : ℕ → List ℕ) (depth : ℕ) {B q : ℕ}
    (hB : 2 ≤ B) (hBq : B ≤ q) : pathValue bad depth q ≤ farWeight B := by
  rw [pathValue_eq bad depth (hB.trans hBq)]
  exact (E7C2.le_B (bad q) depth (hB.trans hBq)).trans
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
    E7N26.tail (B + 1)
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
      E7N26.tail (B + 1) := by
    have heq : (∏ q ∈ T, pathValue bad depth q) =
        ∏ q ∈ T, potential (bad q) depth q := by
      apply Finset.prod_congr rfl
      intro q hq
      exact pathValue_eq bad depth (hTp q hq).two_le
    rw [heq]
    apply E7N26.product_bound bad depth T (B + 1)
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
end E7N28
namespace E7N29
open scoped BigOperators
open E7N0
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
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
def candidates (X Y : List ℕ) (N B last : ℕ) : List ℕ :=
  (E7N27.primes (opens X) (ledgerLeft X) N B Y).filter
    (fun q => Nat.ble q last)
theorem next_candidate {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N B last q : ℕ} (h : St P X Y N)
    (hq : Next P X q) (hqB : q ≤ B) (hqlast : q ≤ last) :
    q ∈ candidates X Y N B last := by
  have hr := E7N27.prime_mem
    (fun c hc => (C.hP c (h.1 c (List.mem_filter.mp hc).1)).1)
    (C.hP q hq.1).1 (C.hP q hq.1).2
    (fun c hc hc2 hc3 hd => next_ordinary C h hq hc hc2 hc3 hd)
    (fun c hc hc2 hc3 => C.s6 c hc hc2 hc3 q hq.1)
    (remaining_budget C h hq.1 hq.2.1) (next_ge h hq) hqB
    (fun hqY => h.2.2.1 q hqY hq.1)
  apply List.mem_filter.mpr
  refine ⟨hr, ?_⟩
  exact Nat.ble_eq.mpr hqlast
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
end E7N29
namespace E7N30
variable [mode : E7C25]
include mode
open scoped BigOperators
open E7N0
open E7N15
open E7N28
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
  E7N27.primes (opens X) (ledgerLeft X) lo B Y
def mask (X Y : List ℕ) (lo : ℕ) : ℕ → List ℕ :=
  E7N19.bad (opens X) Y lo (ledgerLeft X)
end E7N30
namespace E7N31
open scoped BigOperators
open E7N0 (Ctx)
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
end E7N31
namespace E7N32
theorem no_five_seven_seed {q a : ℕ} (hq : q.Prime)
    (hr : q % 8 = 5 ∨ q % 8 = 7) (ha : a % 2 = 1) :
    ¬ q ∣ 2 ^ a + 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  intro h
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  have he : (2 : ZMod q) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have hp2 : q ≠ 2 := by omega
  rcases hr with h5 | h7
  · have hns : ¬ IsSquare (2 : ZMod q) := fun hs => by
      have := (ZMod.exists_sq_eq_two_iff hp2).mp hs
      omega
    have hms : IsSquare (-1 : ZMod q) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    have hχ := (quadraticChar_one_iff_isSquare
      (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod q) ≠ 0))).mpr hms
    rw [← he, map_pow, quadraticChar_neg_one_iff_not_isSquare.mpr hns,
      (Nat.odd_iff.mpr ha).neg_one_pow] at hχ
    omega
  · have hs : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff hp2).mpr (by omega)
    have ht := hs.pow a
    rw [he] at ht
    have := ZMod.exists_sq_eq_neg_one_iff.mp ht
    omega
theorem seed_residue {q a : ℕ} (hq : q.Prime) (ha : a % 2 = 1)
    (hd : q ∣ 2 ^ a + 1) : q % 8 = 1 ∨ q % 8 = 3 := by
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    have hp : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega : a ≠ 0)
    have hh := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hp] at hh
    norm_num at hh
  have hodd := hq.mod_two_eq_one_iff_ne_two.mpr hq2
  have h5 : q % 8 ≠ 5 := fun h => no_five_seven_seed hq (Or.inl h) ha hd
  have h7 : q % 8 ≠ 7 := fun h => no_five_seven_seed hq (Or.inr h) ha hd
  omega
theorem prime_three_mod_eight (n : ℕ) (hn : n % 8 = 3)
    (hall : ∀ p, p.Prime → p ∣ n → p % 8 = 1 ∨ p % 8 = 3) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p % 8 = 3 := by
  revert hn hall
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hall
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    rcases hall p hp hpd with hp1 | hp3
    · obtain ⟨k, hk⟩ := hpd
      have hkmod : k % 8 = 3 := by
        rw [hk, Nat.mul_mod, hp1] at hn
        simpa using hn
      have hklt : k < n := by
        have hpge := hp.two_le
        have hkpos : 0 < k := by omega
        nlinarith
      obtain ⟨q, hq, hqk, hqm⟩ := ih k hklt hkmod
        (fun q hq hqk => hall q hq (hqk.trans ⟨p, by rw [hk]; ring⟩))
      exact ⟨q, hq, hqk.trans ⟨p, by rw [hk]; ring⟩, hqm⟩
    · exact ⟨p, hp, hpd, hp3⟩
theorem quotient_three_mod_eight {a t : ℕ} (ha : 3 ≤ a)
    (ht : 2 ^ a + 1 = 3 * t) : t % 8 = 3 := by
  have h8 : 8 ∣ 2 ^ a := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha
    refine ⟨2 ^ k, ?_⟩
    rw [hk, pow_add]
    norm_num
  have hh := congrArg (fun n : ℕ => n % 8) ht
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h8, Nat.mul_mod] at hh
  omega
theorem quotient_not_three {a t : ℕ} (ha : a % 2 = 1) (ha3 : ¬ 3 ∣ a)
    (ht : 2 ^ a + 1 = 3 * t) : ¬ 3 ∣ t := by
  have hres : a % 6 = 1 ∨ a % 6 = 5 := by
    have hmod : a % 3 ≠ 0 := fun h => ha3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hpow := E7N31.pow_mod_period a 9 6 (by decide)
  intro h3t
  obtain ⟨k, hk⟩ := h3t
  have h9 : 9 ∣ 2 ^ a + 1 := ⟨k, by rw [ht, hk]; ring⟩
  have hh := Nat.mod_eq_zero_of_dvd h9
  rw [Nat.add_mod, hpow] at hh
  rcases hres with hres | hres <;> rw [hres] at hh <;> norm_num at hh
theorem seed_witness {a : ℕ} (ha : a % 2 = 1) (ha3 : ¬ 3 ∣ a)
    (hbig : 3 ≤ a) :
    ∃ s, s.Prime ∧ s ≠ 3 ∧ s ∣ 2 ^ a + 1 ∧ s % 8 = 3 := by
  have h3seed : 3 ∣ 2 ^ a + 1 := by
    have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul
      (z := 2) (e0 := 1) ha
    norm_num at hd
    simpa [add_comm] using hd
  obtain ⟨t, ht⟩ := h3seed
  have ht3 := quotient_not_three ha ha3 ht
  obtain ⟨s, hs, hst, hs8⟩ := prime_three_mod_eight t (quotient_three_mod_eight hbig ht)
    (fun p hp hpt => seed_residue hp ha (by rw [ht]; exact hpt.mul_left 3))
  have hs3 : s ≠ 3 := by
    intro he
    subst s
    exact ht3 hst
  exact ⟨s, hs, hs3, by rw [ht]; exact hst.mul_left 3, hs8⟩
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
theorem nineteen_has_charged_source {s : ℕ} (hs : s % 24 = 19) :
    ∃ c, c.Prime ∧ c % 6 = 5 ∧ c ∣ s + 1 := by
  let t := (s + 1) / 4
  have he : s + 1 = 4 * t := by
    have hmod : (s + 1) % 4 = 0 := by omega
    have hh := Nat.mod_add_div (s + 1) 4
    simpa only [hmod, Nat.zero_add] using hh.symm
  have ht6 : t % 6 = 5 := by omega
  have ht3 : t % 3 = 2 := by omega
  obtain ⟨c, hc, hct, hc3⟩ := prime_two_mod_three t ht3
  have hc2 : c ≠ 2 := by
    intro h
    subst c
    have hh := Nat.mod_eq_zero_of_dvd hct
    omega
  have hcodd := hc.mod_two_eq_one_iff_ne_two.mpr hc2
  exact ⟨c, hc, by omega, by rw [he]; exact hct.mul_left 4⟩
open E7N0 (Ctx)
theorem context_seed {a M : ℕ} {P : Finset ℕ} (C : Ctx P a)
    (ha : a % 2 = 1) (ha3 : ¬ 3 ∣ a)
    (hfloor : ∀ q ∈ P, q ∣ 2 ^ a + 1 → M ≤ q) :
    ∃ s ∈ P, s.Prime ∧ s ∣ 2 ^ a + 1 ∧ s % 8 = 3 ∧
      (s % 24 = 11 ∨ s % 24 = 19) ∧ M ≤ s ∧
      (∀ p ∈ P, ¬ s ∣ p + 1) := by
  obtain ⟨s, hs, hs3, hd, hs8⟩ := seed_witness ha ha3 (by have := C.hm; omega)
  have hs2 : s ≠ 2 := by omega
  obtain ⟨hsP, hblocked⟩ := E7N31.seed_member_and_blocked C hs hs2 hs3 hd
  have hsmod3 : s % 3 ≠ 0 := by
    intro hh
    have hd3 : 3 ∣ s := Nat.dvd_of_mod_eq_zero hh
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hs).mp hd3
    exact hs3 he.symm
  exact ⟨s, hsP, hs, hd, hs8, by omega, hfloor s hsP hd, hblocked⟩
theorem context_nineteen_source {a s : ℕ} {P : Finset ℕ} (C : Ctx P a)
    (hsP : s ∈ P) (hs19 : s % 24 = 19) :
    ∃ c ∈ P, c.Prime ∧ c % 6 = 5 ∧ c ∣ s + 1 := by
  obtain ⟨c, hc, hc6, hd⟩ := nineteen_has_charged_source hs19
  have hc2 : c ≠ 2 := by omega
  have hc3 : c ≠ 3 := by omega
  exact ⟨c, C.s1 c hc hc2 hc3 s hsP hd, hc, hc6, hd⟩
end E7N32
namespace E7N34
variable [mode : E7C25]
include mode
open scoped BigOperators
open E7N15
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
theorem redirect_parent {P K F : Finset ℕ} {s c : ℕ}
    (forest : PriorityForest P K F)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hFK : F ⊆ K)
    (hunique : ∀ d, d.Prime → d ≠ 2 → d ≠ 3 →
      ∀ p ∈ P, ∀ q ∈ P, d ∣ p + 1 → d ∣ q + 1 → p = q)
    (hs : s ∈ P \ K) (hc : c ∈ P \ K) (hc3 : c ≠ 3) (hd : c ∣ s + 1) :
    ∃ next : PriorityForest P K F,
      next.parent s = c ∧ roots (P \ K) next.parent = roots (P \ K) forest.parent := by
  classical
  have hcP := (Finset.mem_sdiff.mp hc).1
  have hsP := (Finset.mem_sdiff.mp hs).1
  have hcp := (hP c hcP).1
  have hc2 := (hP c hcP).2
  have hclt : c < s := by
    have hh := two_mul_le hcp hc2 (hP s hsP).1 (hP s hsP).2 hd
    have := hcp.two_le
    omega
  have hold : forest.parent s ∈ P \ K := by
    by_contra hh
    have hf := forest.root_factors s hs hh c hcp hc2 hc3 hd
    exact (Finset.mem_sdiff.mp hc).2 (hFK hf)
  let g : ℕ → ℕ := fun p => if p = s then c else forest.parent p
  have hdiv : ∀ p ∈ P \ K, g p ∣ p + 1 := by
    intro p hp
    by_cases he : p = s
    · subst p
      simpa only [g, if_pos rfl] using hd
    · simpa only [g, if_neg he] using forest.divides p hp
  have hin : ∀ p ∈ P \ K, g p ≠ 1 → g p ∈ P \ K := by
    intro p hp hh
    by_cases he : p = s
    · subst p
      simpa only [g, if_pos rfl] using hc
    · have hh' : forest.parent p ≠ 1 := by simpa only [g, if_neg he] using hh
      simpa only [g, if_neg he] using forest.inside p hp hh'
  have hord : ∀ p ∈ P \ K, g p ∈ P \ K → g p ≠ 3 := by
    intro p hp hg
    by_cases he : p = s
    · subst p
      simpa only [g, if_pos rfl] using hc3
    · have hg' : forest.parent p ∈ P \ K := by simpa only [g, if_neg he] using hg
      simpa only [g, if_neg he] using forest.ordinary_parent p hp hg'
  have hone : ∀ p, g p ∈ P \ K → g p ≠ 1 := by
    intro p hp he
    have hh := (hP (g p) (Finset.mem_sdiff.mp hp).1).1
    rw [he] at hh
    exact Nat.not_prime_one hh
  let next : PriorityForest P K F := {
    parent := g
    divides := hdiv
    inside := hin
    ordinary_parent := hord
    root_iff := by
      intro p hp
      constructor
      · intro hh
        by_contra hn
        exact hh (hin p hp hn)
      · intro he hg
        exact hone p hg he
    descending := by
      intro p hp hg
      by_cases he : p = s
      · subst p
        simpa only [g, if_pos rfl] using hclt
      · have hg' : forest.parent p ∈ P \ K := by simpa only [g, if_neg he] using hg
        simpa only [g, if_neg he] using forest.descending p hp hg'
    injective := by
      intro p hp q hq hg he
      have hgp := hP (g p) (Finset.mem_sdiff.mp hg).1
      exact hunique (g p) hgp.1 hgp.2 (hord p hp hg)
        p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1
        (hdiv p hp) (by rw [he]; exact hdiv q hq)
    root_factors := by
      intro p hp hg d hdp hd2 hd3 hdd
      by_cases he : p = s
      · subst p
        exact (hg (by simpa only [g, if_pos rfl] using hc)).elim
      · exact forest.root_factors p hp (by simpa only [g, if_neg he] using hg)
          d hdp hd2 hd3 hdd }
  refine ⟨next, ?_, ?_⟩
  · simp only [next, g, if_pos rfl]
  · change roots (P \ K) g = roots (P \ K) forest.parent
    ext p
    by_cases he : p = s
    · subst p
      have hgs : g s = c := by simp only [g, if_pos rfl]
      simp only [roots, Finset.mem_filter, hgs, hc, hold,
        not_true_eq_false, and_false]
    · simp only [roots, Finset.mem_filter, g, if_neg he]
theorem seed_component_singleton {Q : Finset ℕ} {g : ℕ → ℕ} {s : ℕ}
    (hdown : ∀ p ∈ Q, g p ∈ Q → g p < p)
    (hdiv : ∀ p ∈ Q, g p ∣ p + 1)
    (hs : s ∈ roots Q g) (hblocked : ∀ p ∈ Q, ¬ s ∣ p + 1) :
    component Q g s = {s} := by
  have hsQ := (Finset.mem_filter.mp hs).1
  have hsout := (Finset.mem_filter.mp hs).2
  have only : ∀ p ∈ Q, rootMap Q g p = s → p = s := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
        intro hp hr
        by_cases hg : g p ∈ Q
        · have hlt := hdown p hp hg
          have he := ih (g p) hlt hg ((rootMap_step ⟨hg, hlt⟩).symm.trans hr)
          exact (hblocked p hp (by rw [← he]; exact hdiv p hp)).elim
        · exact (rootMap_stop hg).symm.trans hr
  ext p
  simp only [component, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hr⟩
    exact only p hp hr
  · rintro rfl
    exact ⟨hsQ, rootMap_stop hsout⟩
theorem seed_component_pair {Q : Finset ℕ} {g : ℕ → ℕ} {s c : ℕ}
    (hdown : ∀ p ∈ Q, g p ∈ Q → g p < p)
    (hinj : ∀ p ∈ Q, ∀ q ∈ Q, g p ∈ Q → g p = g q → p = q)
    (hdiv : ∀ p ∈ Q, g p ∣ p + 1)
    (hc : c ∈ roots Q g) (hs : s ∈ Q) (hgs : g s = c)
    (hblocked : ∀ p ∈ Q, ¬ s ∣ p + 1) :
    component Q g c = {c,s} := by
  have hcQ := (Finset.mem_filter.mp hc).1
  have hcout := (Finset.mem_filter.mp hc).2
  have hgsQ : g s ∈ Q := by simpa only [hgs] using hcQ
  have hsc : rootMap Q g s = c := by
    rw [rootMap_step ⟨hgsQ, hdown s hs hgsQ⟩, hgs, rootMap_stop hcout]
  have only : ∀ p ∈ Q, rootMap Q g p = c → p = c ∨ p = s := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
        intro hp hr
        by_cases hg : g p ∈ Q
        · have hlt := hdown p hp hg
          obtain hgc | hgs' := ih (g p) hlt hg ((rootMap_step ⟨hg, hlt⟩).symm.trans hr)
          · exact Or.inr (hinj p hp s hs hg (hgc.trans hgs.symm))
          · exact (hblocked p hp (by rw [← hgs']; exact hdiv p hp)).elim
        · exact Or.inl ((rootMap_stop hg).symm.trans hr)
  ext p
  simp only [component, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hr⟩
    exact only p hp hr
  · rintro (rfl | rfl)
    · exact ⟨hcQ, rootMap_stop hcout⟩
    · exact ⟨hs, hsc⟩
theorem product_bound_except {Q : Finset ℕ} {g : ℕ → ℕ} {r : ℕ}
    (hdown : ∀ p ∈ Q, g p ∈ Q → g p < p)
    (hr : r ∈ roots Q g) (w : ℕ → ℚ) (special : ℚ)
    (hother : ∀ c ∈ (roots Q g).erase r,
      ∏ p ∈ component Q g c, (1 + 1 / (p : ℚ)) ≤ w c)
    (hspecial : ∏ p ∈ component Q g r, (1 + 1 / (p : ℚ)) ≤ special)
    (hspecial0 : 0 ≤ special) :
    ∏ p ∈ Q, (1 + 1 / (p : ℚ)) ≤ special * ∏ c ∈ (roots Q g).erase r, w c := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := rootMap Q g) (t := roots Q g)
    (fun p hp => rootMap_mem_roots hdown hp)]
  change (∏ c ∈ roots Q g, ∏ p ∈ component Q g c, (1 + 1 / (p : ℚ))) ≤ _
  rw [← Finset.mul_prod_erase _ (fun c => ∏ p ∈ component Q g c, (1 + 1 / (p : ℚ))) hr]
  apply mul_le_mul hspecial
  · exact Finset.prod_le_prod
      (fun c _ => Finset.prod_nonneg (fun p _ => by positivity)) hother
  · exact Finset.prod_nonneg (fun c _ => Finset.prod_nonneg (fun p _ => by positivity))
  · exact hspecial0
theorem certified_component_bound {P K F : Finset ℕ}
    (forest : PriorityForest P K F) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hsquare : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1)
    (bad : ℕ → List ℕ) (depth : ℕ) {r : ℕ}
    (hr : r ∈ roots (P \ K) forest.parent)
    (hbad : ∀ p ∈ P \ K, r < p → ∀ v ∈ bad r, ¬ v ∣ p + 1) :
    ∏ p ∈ component (P \ K) forest.parent r, (1 + 1 / (p : ℚ)) ≤
      E7C2.potential (bad r) depth r := by
  apply component_product_bound
    (fun r p => E7C2.potential (bad r) depth p)
    (fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1.pos)
    forest.descending forest.injective hr
  · intro p hp _
    exact E7C2.one_add_le (bad r) depth
      (hP p (Finset.mem_sdiff.mp hp).1).1.two_le
  · intro p hp hroot hpar
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hcP := (Finset.mem_sdiff.mp hpar).1
    have hc3 := forest.ordinary_parent p hp hpar
    have hlt : r < p := component_root_lt forest.descending
      (Finset.mem_filter.mpr ⟨hp, hroot⟩) hpar
    exact E7C2.step (bad r) depth
      (hP _ hcP).1 (hP _ hcP).2 (hP p hpP).1 (hP p hpP).2
      (forest.divides p hp)
      (hsquare _ (hP _ hcP).1 (hP _ hcP).2 hc3 p hpP) (hbad p hp hlt)
end E7N34
namespace E7N35
variable [mode : E7C25]
include mode
open scoped BigOperators
open E7N15
open E7N34
def A (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
theorem A_one_le (p : ℕ) : (1 : ℚ) ≤ A p :=
  le_add_of_nonneg_right (by positivity)
theorem A_nonneg (p : ℕ) : (0 : ℚ) ≤ A p := zero_le_one.trans (A_one_le p)
theorem A_anti {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) : A q ≤ A p := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  simpa only [A, add_comm] using
    add_le_add_left (one_div_le_one_div_of_le hp' hpq') 1
theorem charge_positive {c : ℕ} (hc : c % 3 = 2) :
    0 < (c + 1).factorization 3 := by
  apply Nat.prime_three.factorization_pos_of_dvd (by omega)
  exact Nat.dvd_of_mod_eq_zero (by omega)
theorem reserve_outside {Q R : Finset ℕ} {c b : ℕ}
    (hRQ : R ⊆ Q) (hcQ : c ∈ Q) (hcR : c ∉ R)
    (hc : 0 < (c + 1).factorization 3)
    (hb : ∑ q ∈ Q, (q + 1).factorization 3 ≤ b) :
    0 < b ∧ ∑ q ∈ R, (q + 1).factorization 3 ≤ b - 1 := by
  have hsub : insert c R ⊆ Q := Finset.insert_subset_iff.mpr ⟨hcQ, hRQ⟩
  have hh := (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => Nat.zero_le _)).trans hb
  rw [Finset.sum_insert hcR] at hh
  omega
theorem reserve_root {Q R : Finset ℕ} {c b : ℕ}
    (hRQ : R ⊆ Q) (hcR : c ∈ R) (hc : 0 < (c + 1).factorization 3)
    (hb : ∑ q ∈ Q, (q + 1).factorization 3 ≤ b) :
    0 < b ∧ ∑ q ∈ R.erase c, (q + 1).factorization 3 ≤ b - 1 := by
  have hh := (Finset.sum_le_sum_of_subset_of_nonneg hRQ
    (fun _ _ _ => Nat.zero_le _)).trans hb
  rw [← Finset.add_sum_erase _ (fun q => (q + 1).factorization 3) hcR] at hh
  omega
def Reduction (total : ℚ) (R F : Finset ℕ) (value : ℕ → ℚ)
    (b L : ℕ) (peak : ℚ) : Prop :=
  (∃ c ∈ F, c % 3 = 2 ∧ ∃ T : Finset ℕ, T ⊆ R ∧
    (∀ q ∈ T, ¬ c ∣ q + 1) ∧ total ≤ A L * ∏ q ∈ T, value q) ∨
  (0 < b ∧ ∃ T : Finset ℕ, T ⊆ R ∧
    (∑ q ∈ T, (q + 1).factorization 3 ≤ b - 1) ∧
      total ≤ (A L * peak) * ∏ q ∈ T, value q)
theorem seed_reduction {P K F : Finset ℕ} {b L : ℕ}
    (forest : PriorityForest P K F)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hKP : K ⊆ P) (hFK : F ⊆ K)
    (hunique : ∀ d, d.Prime → d ≠ 2 → d ≠ 3 →
      ∀ p ∈ P, ∀ q ∈ P, d ∣ p + 1 → d ∣ q + 1 → p = q)
    (hsquare : ∀ d, d.Prime → d ≠ 2 → d ≠ 3 → ∀ p ∈ P, ¬ d * d ∣ p + 1)
    (hopen : ∀ c ∈ K, (∀ x ∈ K, ¬ c ∣ x + 1) → c ∈ F)
    (bad : ℕ → List ℕ) (depth : ℕ)
    (hbad : ∀ r ∈ roots (P \ K) forest.parent,
      ∀ p ∈ P \ K, r < p → ∀ v ∈ bad r, ¬ v ∣ p + 1)
    (hbudget : ∑ q ∈ P \ K, (q + 1).factorization 3 ≤ b)
    (hL : 0 < L) (hsmall : ∀ c ∈ F, c < L)
    (hseed : ∃ s ∈ P, (s % 24 = 11 ∨ s % 24 = 19) ∧ L ≤ s ∧
      (∀ p ∈ P, ¬ s ∣ p + 1))
    (hsource : ∀ s ∈ P, s % 24 = 19 →
      ∃ c ∈ P, c.Prime ∧ c % 6 = 5 ∧ c ∣ s + 1)
    (peak : ℚ) (hpeak : 1 ≤ peak)
    (hpeak_roots : ∀ c ∈ roots (P \ K) forest.parent,
      c % 3 = 2 → A c ≤ peak) :
    Reduction (∏ p ∈ P \ K, A p) (roots (P \ K) forest.parent) F
      (fun q => E7C2.potential (bad q) depth q) b L peak := by
  classical
  let Q := P \ K
  let R := roots Q forest.parent
  let value := fun q => E7C2.potential (bad q) depth q
  have hRQ : R ⊆ Q := Finset.filter_subset _ _
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => (Finset.mem_sdiff.mp (hRQ hq)).1
  have hv : ∀ q ∈ R, (0 : ℚ) ≤ value q := by
    intro q hq
    exact (A_nonneg q).trans (E7C2.one_add_le
      (bad q) depth (hP q (hRP q hq)).1.two_le)
  have hprod0 : ∀ T : Finset ℕ, T ⊆ R → (0 : ℚ) ≤ ∏ q ∈ T, value q := by
    intro T hT
    exact Finset.prod_nonneg (fun q hq => hv q (hT hq))
  have hfull : (∏ p ∈ Q, A p) ≤ ∏ q ∈ R, value q := by
    exact E7N25.product_bound forest hP hsquare bad depth hbad
  have hfac : (1 : ℚ) ≤ A L * peak :=
    (A_one_le L).trans (le_mul_of_one_le_right (A_nonneg L) hpeak)
  have lift_full : (∏ p ∈ Q, A p) ≤ (A L * peak) * ∏ q ∈ R, value q := by
    calc
      (∏ p ∈ Q, A p) ≤ ∏ q ∈ R, value q := hfull
      _ = 1 * ∏ q ∈ R, value q := by ring
      _ ≤ (A L * peak) * ∏ q ∈ R, value q :=
        mul_le_mul_of_nonneg_right hfac (hprod0 R (by intro q hq; exact hq))
  obtain ⟨s, hsP, hsmod, hsL, blocked⟩ := hseed
  have hsK : s ∉ K := by
    intro hsK
    have hsF := hopen s hsK (fun x hx => blocked x (hKP hx))
    have hh := hsmall s hsF
    omega
  have hsQ : s ∈ Q := Finset.mem_sdiff.mpr ⟨hsP, hsK⟩
  have hAs : A s ≤ A L := A_anti hL hsL
  have hsingle : s ∈ R → (∏ p ∈ Q, A p) ≤ A s * ∏ q ∈ R.erase s, value q := by
    intro hsR
    apply product_bound_except forest.descending hsR value (A s)
    · intro r hr
      exact certified_component_bound forest hP hsquare bad depth
        (Finset.mem_of_mem_erase hr) (hbad r (Finset.mem_of_mem_erase hr))
    · rw [seed_component_singleton forest.descending forest.divides hsR
        (fun p hp => blocked p (Finset.mem_sdiff.mp hp).1)]
      simp only [Finset.prod_singleton]
      exact le_rfl
    · exact A_nonneg s
  rcases hsmod with hs11 | hs19
  · have hs3 : s % 3 = 2 := by omega
    have hscharge := charge_positive hs3
    by_cases hsR : s ∈ R
    · obtain ⟨hbpos, hb⟩ := reserve_root hRQ hsR hscharge hbudget
      refine Or.inr ⟨hbpos, R.erase s, Finset.erase_subset _ _, hb, ?_⟩
      have hh : A s ≤ A L * peak := hAs.trans
        (le_mul_of_one_le_right (A_nonneg L) hpeak)
      exact (hsingle hsR).trans
        (mul_le_mul_of_nonneg_right hh (hprod0 _ (Finset.erase_subset _ _)))
    · obtain ⟨hbpos, hb⟩ := reserve_outside hRQ hsQ hsR hscharge hbudget
      exact Or.inr ⟨hbpos, R, by intro q hq; exact hq, hb, lift_full⟩
  · obtain ⟨c, hcP, hcp, hc6, hcs⟩ := hsource s hsP hs19
    have hc3 : c ≠ 3 := by omega
    have hc2 : c ≠ 2 := by omega
    have hcmod : c % 3 = 2 := by omega
    have hccharge := charge_positive hcmod
    by_cases hcK : c ∈ K
    · have hcF : c ∈ F := by
        apply hopen c hcK
        intro x hx hcx
        have he := hunique c hcp hc2 hc3 s hsP x (hKP hx) hcs hcx
        exact hsK (he.symm ▸ hx)
      by_cases hsR : s ∈ R
      · refine Or.inl ⟨c, hcF, hcmod, R.erase s, Finset.erase_subset _ _, ?_, ?_⟩
        · intro q hq hd
          have he := hunique c hcp hc2 hc3 s hsP q
            (hRP q (Finset.mem_of_mem_erase hq)) hcs hd
          exact (Finset.mem_erase.mp hq).1 he.symm
        · exact (hsingle hsR).trans
            (mul_le_mul_of_nonneg_right hAs (hprod0 _ (Finset.erase_subset _ _)))
      · refine Or.inl ⟨c, hcF, hcmod, R, by intro q hq; exact hq, ?_, ?_⟩
        · intro q hq hd
          have he := hunique c hcp hc2 hc3 s hsP q (hRP q hq) hcs hd
          exact hsR (he.symm ▸ hq)
        · calc
            (∏ p ∈ Q, A p) ≤ ∏ q ∈ R, value q := hfull
            _ = 1 * ∏ q ∈ R, value q := by ring
            _ ≤ A L * ∏ q ∈ R, value q :=
              mul_le_mul_of_nonneg_right (A_one_le L) (hprod0 R (by intro q hq; exact hq))
    · have hcQ : c ∈ Q := Finset.mem_sdiff.mpr ⟨hcP, hcK⟩
      by_cases hcR : c ∈ R
      · obtain ⟨next, hnext, hroots⟩ := redirect_parent forest hP hFK hunique hsQ hcQ hc3 hcs
        have hcRn : c ∈ roots Q next.parent := by rw [hroots]; exact hcR
        have hbadn : ∀ r ∈ roots Q next.parent,
            ∀ p ∈ Q, r < p → ∀ v ∈ bad r, ¬ v ∣ p + 1 := by
          intro r hr
          rw [hroots] at hr
          exact hbad r hr
        have hclt : c < s := by
          have hh := next.descending s hsQ (by simpa only [hnext] using hcQ)
          simpa only [hnext] using hh
        have hpair : (∏ p ∈ Q, A p) ≤ (A c * A s) * ∏ q ∈ R.erase c, value q := by
          have hh := product_bound_except next.descending hcRn value (A c * A s)
            (fun r hr => certified_component_bound next hP hsquare bad depth
              (Finset.mem_of_mem_erase hr) (hbadn r (Finset.mem_of_mem_erase hr)))
            (by
              rw [seed_component_pair next.descending next.injective next.divides
                hcRn hsQ hnext (fun p hp => blocked p (Finset.mem_sdiff.mp hp).1)]
              simp [A, Nat.ne_of_lt hclt])
            (mul_nonneg (A_nonneg c) (A_nonneg s))
          simpa only [A, Q, R, hroots] using hh
        obtain ⟨hbpos, hb⟩ := reserve_root hRQ hcR hccharge hbudget
        refine Or.inr ⟨hbpos, R.erase c, Finset.erase_subset _ _, hb, ?_⟩
        have hcoeff : A c * A s ≤ A L * peak := by
          calc
            A c * A s ≤ peak * A L :=
              mul_le_mul (hpeak_roots c hcR hcmod) hAs (A_nonneg s) (zero_le_one.trans hpeak)
            _ = A L * peak := mul_comm _ _
        exact hpair.trans
          (mul_le_mul_of_nonneg_right hcoeff (hprod0 _ (Finset.erase_subset _ _)))
      · obtain ⟨hbpos, hb⟩ := reserve_outside hRQ hcQ hcR hccharge hbudget
        exact Or.inr ⟨hbpos, R, by intro q hq; exact hq, hb, lift_full⟩
end E7N35
namespace E7N37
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
end E7N37
namespace E7N38
variable [mode : E7C25]
include mode
open scoped BigOperators
open E7N0
open E7N15
open E7N30 (qs mask prefixRatio lower prefixRatio_nonneg prefix_lower)
open E7N35 (A A_anti Reduction)
theorem context_bound {P : Finset ℕ} {m L : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {lo B depth : ℕ} (h : St P X Y lo)
    (h3 : 3 ∉ P) (hB : 4 ≤ B) (ha : m % 2 = 1) (ha3 : ¬ 3 ∣ m)
    (hL : 0 < L) (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → L ≤ q)
    (hsmall : ∀ c ∈ opens X, c < L)
    (peak bound : ℚ) (hpeak : 1 ≤ peak)
    (hpeak_near : ∀ q ∈ qs X Y lo B, q % 3 = 2 → A q ≤ peak)
    (hpeak_far : A (B + 1) ≤ peak)
    (hfinish : ∀ R : Finset ℕ,
      (∀ q ∈ R, q.Prime) →
      (∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ (opens X).toFinset) →
      (∀ q ∈ R, q ≤ B → q ∈ qs X Y lo B) →
      (∀ c ∈ (opens X).toFinset, ∀ p ∈ R, ∀ q ∈ R,
        c ∣ p + 1 → c ∣ q + 1 → p = q) →
      (∑ q ∈ R, (q + 1).factorization 3 ≤ ledgerLeft X) →
      Reduction (∏ p ∈ P \ X.toFinset, A p) R (opens X).toFinset
        (fun q => E7C2.potential (mask X Y lo q) depth q)
        (ledgerLeft X) L peak →
      (∏ p ∈ P \ X.toFinset, A p) ≤ bound) :
    (∏ p ∈ P \ X.toFinset, A p) ≤ bound := by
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
    apply E7N27.prime_mem
      (fun c hc => (C.hP c (h.1 c (List.mem_filter.mp hc).1)).1)
      (C.hP q (hRP q hq)).1 (C.hP q (hRP q hq)).2
      (fun c hc hc2 hc3 hd => List.mem_toFinset.mp (hknown q hq c hc hc2 hc3 hd))
      (fun c hc hc2 hc3 => C.s6 c hc hc2 hc3 q (hRP q hq))
      (E7N29.remaining_budget C h (hRP q hq) (hRX q hq))
      (by by_contra hh; exact hRX q hq (h.2.2.2 q (hRP q hq) (by omega)))
      hqB (fun hqY => h.2.2.1 q hqY (hRP q hq))
  have hbad : ∀ r ∈ R, ∀ p ∈ P \ K, r < p →
      ∀ v ∈ mask X Y lo r, ¬ v ∣ p + 1 := by
    intro r hr p hp hrp
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hpX : p ∉ X := fun hpx => (Finset.mem_sdiff.mp hp).2 (List.mem_toFinset.mpr hpx)
    apply E7N19.bad_sound h.1 h.2.2.2 h.2.2.1 C.s1 C.s3
      (fun c hc hh => mem_opens hc hh)
    · intro hb q hq hqX
      have hh := E7N29.remaining_budget C h hq hqX
      simpa only [hb, zero_add, pow_one] using hh
    · intro q hq hqX hqj p hp hpX hqp
      exact E7N17.exhausted_endpoint C h hq hqX hp hpX
        (Nat.ne_of_lt hqp) (le_of_eq hqj.symm)
    · exact hRP r hr
    · exact hRX r hr
    · exact hpP
    · exact hpX
    · exact hrp
  have hFK : F ⊆ K := by
    intro c hc
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hc)).1
  have hbudget : ∑ q ∈ P \ K, (q + 1).factorization 3 ≤ ledgerLeft X := by
    apply E7N17.remaining_charge C h
    · intro q hq
      exact (Finset.mem_sdiff.mp hq).1
    · intro q hq hqX
      exact (Finset.mem_sdiff.mp hq).2 (List.mem_toFinset.mpr hqX)
  obtain ⟨s, hsP, _, _, _, hsmod, hsL, hblocked⟩ :=
    E7N32.context_seed C ha ha3 hfloor
  have hred := E7N35.seed_reduction forest
    C.hP hKP hFK C.s3 C.s6 hopen (mask X Y lo) depth hbad hbudget
    hL (fun c hc => hsmall c (List.mem_toFinset.mp hc))
    ⟨s, hsP, hsmod, hsL, hblocked⟩
    (fun s hs hs19 => E7N32.context_nineteen_source C hs hs19)
    peak hpeak (by
      intro c hc hcmod
      by_cases hcB : c ≤ B
      · exact hpeak_near c (hcover c hc hcB) hcmod
      · exact (A_anti (by omega : 0 < B + 1) (by omega : B + 1 ≤ c)).trans hpeak_far)
  apply hfinish R (fun q hq => (C.hP q (hRP q hq)).1) hknown hcover
  · intro c hc p hp q hq hcp hcq
    have hcX : c ∈ X := (List.mem_filter.mp (List.mem_toFinset.mp hc)).1
    have hcP := h.1 c hcX
    exact C.s3 c (C.hP c hcP).1 (C.hP c hcP).2
      (fun he => h3 (he ▸ hcP)) p (hRP p hp) q (hRP q hq) hcp hcq
  · exact E7N17.remaining_charge C h hRP hRX
  · exact hred
theorem prime_seed_hypotheses {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (h3 : 3 ∉ P) (ha : m.Prime) (hao : m % 2 = 1) (hbig : 2 ^ 80 ≤ m) :
    ¬ 3 ∣ m ∧ (∀ q ∈ P, q ∣ 2 ^ m + 1 → 2 ^ 81 ≤ q) := by
  constructor
  · intro hd
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ha).mp hd
    have hh : 3 < (2 : ℕ) ^ 80 := by decide
    omega
  · intro q hq hd
    have hq3 : q ≠ 3 := by
      intro he
      subst q
      exact h3 hq
    have hh := E7N37.floor ha hao (C.hP q hq).1 hq3 hd
    have he : (2 : ℕ) ^ 81 = 2 * 2 ^ 80 := by norm_num
    rw [he]
    omega
end E7N38
namespace E7C26
open E7N8
def budgetValue (label : ℕ → ℚ) (mu : ℚ) (F : Finset ℕ) (b : ℕ) : ℚ :=
  (∏ c ∈ F, label c) * mu ^ b
theorem budgetValue_one_le (label : ℕ → ℚ) (mu : ℚ)
    (hl : ∀ c, 1 ≤ label c) (hm : 1 ≤ mu) (F : Finset ℕ) (b : ℕ) :
    1 ≤ budgetValue label mu F b := by
  have hp : 1 ≤ ∏ c ∈ F, label c := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert c F hc ih =>
        rw [Finset.prod_insert hc]
        exact one_le_mul_of_one_le_of_one_le (hl c) ih
  exact one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ hm)
theorem budgetValue_split (label : ℕ → ℚ) (mu : ℚ)
    {U F : Finset ℕ} {j b : ℕ} (hu : U ⊆ F) (hj : j ≤ b) :
    budgetValue label mu U j * budgetValue label mu (F \ U) (b - j) =
      budgetValue label mu F b := by
  have hp := Finset.prod_sdiff hu (f := label)
  have he : mu ^ b = mu ^ j * mu ^ (b - j) := by
    have he : j + (b - j) = b := by omega
    rw [← pow_add, he]
  simp only [budgetValue]
  rw [← hp, he]
  ring
theorem gain_selection_le {w tail : ℚ} (hw : 0 < w)
    (label : ℕ → ℚ) (mu : ℚ) (hl : ∀ c, 1 ≤ label c) (hm : 1 ≤ mu)
    (sel : List Endpoint) :
    ∀ {F : Finset ℕ} {b : ℕ}, valid w tail sel F b →
      (∀ e ∈ sel, gain w e ≤ budgetValue label mu e.used e.threes) →
      (sel.map (gain w)).prod ≤ budgetValue label mu F b := by
  induction sel with
  | nil =>
      intro F b _ _
      simpa only [List.map_nil, List.prod_nil] using budgetValue_one_le label mu hl hm F b
  | cons e es ih =>
      intro F b hv hg
      obtain ⟨hf, hr⟩ := hv
      have hi := ih hr (fun a ha => hg a (List.mem_cons_of_mem e ha))
      have hg0 : 0 ≤ (es.map (gain w)).prod := by
        apply List.prod_nonneg
        intro x hx
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        exact div_nonneg a.nonneg (pow_nonneg hw.le _)
      have hb0 : 0 ≤ budgetValue label mu e.used e.threes :=
        (by norm_num : (0 : ℚ) ≤ 1).trans (budgetValue_one_le label mu hl hm _ _)
      calc
        ((e :: es).map (gain w)).prod = gain w e * (es.map (gain w)).prod := by rfl
        _ ≤ budgetValue label mu e.used e.threes *
            budgetValue label mu (F \ e.used) (b - e.threes) :=
          mul_le_mul (hg e List.mem_cons_self) hi hg0 hb0
        _ = budgetValue label mu F b := budgetValue_split label mu hf.1 hf.2
theorem selection_covers {w tail : ℚ} (hw : 0 < w)
    (label : ℕ → ℚ) (mu : ℚ) (hl : ∀ c, 1 ≤ label c) (hm : 1 ≤ mu)
    {sel all : List Endpoint} (hsub : sel.Sublist all)
    {F : Finset ℕ} {b : ℕ} (hv : valid w tail sel F b)
    (hgain : ∀ e ∈ all, gain w e ≤ budgetValue label mu e.used e.threes) :
    (sel.map Endpoint.value).prod * tail ≤
      w ^ (F.card + b) * budgetValue label mu F b := by
  have hg := gain_selection_le hw label mu hl hm sel hv
    (fun e he => hgain e (hsub.subset he))
  exact (selection_normalized hw sel F b hv).trans
    (mul_le_mul_of_nonneg_left hg (pow_nonneg hw.le _))
theorem rows_covers {α : Type*} (row : α → Endpoint)
    {w tail : ℚ} (hw : 0 < w)
    (label : ℕ → ℚ) (mu : ℚ) (hl : ∀ c, 1 ≤ label c) (hm : 1 ≤ mu)
    {sel all : List α} (hsub : sel.Sublist all)
    {F : Finset ℕ} {b : ℕ} (hv : valid w tail (sel.map row) F b)
    (hgain : ∀ q ∈ all, gain w (row q) ≤
      budgetValue label mu (row q).used (row q).threes) :
    ((sel.map row).map Endpoint.value).prod * tail ≤
      w ^ (F.card + b) * budgetValue label mu F b := by
  apply selection_covers hw label mu hl hm (hsub.map row) hv
  intro e he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  exact hgain q hq
theorem valid_member_fits {w tail : ℚ} {sel : List Endpoint} {F : Finset ℕ} {b : ℕ}
    (hv : valid w tail sel F b) : ∀ e ∈ sel, fits e F b := by
  induction sel generalizing F b with
  | nil => simp
  | cons a as ih =>
      obtain ⟨ha, hr⟩ := hv
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ha
      · have ht := ih hr e he
        exact ⟨ht.1.trans Finset.sdiff_subset, ht.2.trans (Nat.sub_le _ _)⟩
theorem selection_covers_fits {w tail : ℚ} (hw : 0 < w)
    (label : ℕ → ℚ) (mu : ℚ) (hl : ∀ c, 1 ≤ label c) (hm : 1 ≤ mu)
    {sel all : List Endpoint} (hsub : sel.Sublist all)
    {F : Finset ℕ} {b : ℕ} (hv : valid w tail sel F b)
    (hgain : ∀ e ∈ all, fits e F b →
      gain w e ≤ budgetValue label mu e.used e.threes) :
    (sel.map Endpoint.value).prod * tail ≤
      w ^ (F.card + b) * budgetValue label mu F b := by
  have hg := gain_selection_le hw label mu hl hm sel hv
    (fun e he => hgain e (hsub.subset he) (valid_member_fits hv e he))
  exact (selection_normalized hw sel F b hv).trans
    (mul_le_mul_of_nonneg_left hg (pow_nonneg hw.le _))
end E7C26
namespace E7C12
open scoped BigOperators
open E7N8 E7N12 E7N13
theorem finite_nonpure_dual {R F G : Finset ℕ} {qs : List ℕ}
    {B b : ℕ} {w : ℚ} {value : ℕ → ℚ} (hv : ∀ q, 0 ≤ value q)
    (hw : 1 ≤ w) (hqs : qs.Nodup)
    (hcover : ∀ q ∈ R, q ≤ B → q ∈ qs)
    (hunique : ∀ c ∈ F, ∀ p ∈ R, ∀ q ∈ R,
      c ∣ p + 1 → c ∣ q + 1 → p = q)
    (hbudget : ∑ q ∈ R, (q + 1).factorization 3 ≤ b)
    (hused : ∀ q ∈ R, F.filter (fun c => c ∣ q + 1) ⊆ G)
    (hcost : ∀ q ∈ R,
      1 ≤ (F.filter (fun c => c ∣ q + 1)).card + (q + 1).factorization 3)
    (hfar : ∀ q ∈ R, B < q → value q ≤ w)
    (label : ℕ → ℚ) (mu : ℚ)
    (hl : ∀ c, 1 ≤ label c) (hm : 1 ≤ mu)
    (hgain : ∀ q ∈ qs, fits (endpoint F value hv q) G b →
      gain w (endpoint F value hv q) ≤
        E7C26.budgetValue label mu
          (endpoint F value hv q).used (endpoint F value hv q).threes) :
    ∏ q ∈ R, value q ≤
      w ^ (G.card + b) * E7C26.budgetValue label mu G b := by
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
  have hsel : ns.Sublist qs := List.filter_sublist
  have hs : ∀ e ∈ near ++ far, e.used ⊆ G := by
    rw [heq]
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact hused q ((hamem q).mp hq)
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
  apply E7C26.selection_covers_fits
    (zero_lt_one.trans_le hw) label mu hl hm (hsel.map (endpoint F value hv))
    (valid_of_near_far hw hs hd hb hc hval)
  intro e he hfit
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  exact hgain q hq hfit
theorem finite_root_dual {R F G : Finset ℕ} {qs : List ℕ}
    {B b : ℕ} {w M : ℚ} {value : ℕ → ℚ} (hv : ∀ q, 0 ≤ value q)
    (hw : 1 ≤ w) (hqs : qs.Nodup)
    (hcover : ∀ q ∈ R, q ≤ B → q ∈ qs)
    (hunique : ∀ c ∈ F, ∀ p ∈ R, ∀ q ∈ R,
      c ∣ p + 1 → c ∣ q + 1 → p = q)
    (hbudget : ∑ q ∈ R, (q + 1).factorization 3 ≤ b)
    (hused : ∀ q ∈ R, F.filter (fun c => c ∣ q + 1) ⊆ G)
    (hfar : ∀ q ∈ R, B < q → value q ≤ w)
    (hpure : ∏ q ∈ R.filter (fun q => ¬ 1 ≤ cost F q), value q ≤ M)
    (hM : 0 ≤ M) (label : ℕ → ℚ) (mu : ℚ)
    (hl : ∀ c, 1 ≤ label c) (hm : 1 ≤ mu)
    (hgain : ∀ q ∈ qs, 1 ≤ cost F q → fits (endpoint F value hv q) G b →
      gain w (endpoint F value hv q) ≤
        E7C26.budgetValue label mu
          (endpoint F value hv q).used (endpoint F value hv q).threes) :
    ∏ q ∈ R, value q ≤
      (w ^ (G.card + b) * E7C26.budgetValue label mu G b) * M := by
  classical
  let S := R.filter (fun q => 1 ≤ cost F q)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hb : ∑ q ∈ S, (q + 1).factorization 3 ≤ b :=
    (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _)).trans hbudget
  have hs := finite_nonpure_dual hv hw
    (hqs.filter (fun q => 1 ≤ cost F q ∧ F.filter (fun c => c ∣ q + 1) ⊆ G))
    (fun q hq hqB => List.mem_filter.mpr
      ⟨hcover q (hS hq) hqB, by
        simpa only [decide_eq_true_eq] using
          And.intro (Finset.mem_filter.mp hq).2 (hused q (hS hq))⟩)
    (fun c hc p hp q hq => hunique c hc p (hS hp) q (hS hq)) hb
    (fun q hq => hused q (hS hq))
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq hqB => hfar q (hS hq) hqB) label mu hl hm
    (by
      intro q hq hfit
      obtain ⟨hq, hh⟩ := List.mem_filter.mp hq
      have hh' : 1 ≤ cost F q ∧ F.filter (fun c => c ∣ q + 1) ⊆ G := by
        simpa only [decide_eq_true_eq] using hh
      exact hgain q hq hh'.1 hfit)
  rw [← Finset.prod_filter_mul_prod_filter_not R (fun q => 1 ≤ cost F q) value]
  have hp0 : (0 : ℚ) ≤ ∏ q ∈ S, value q := Finset.prod_nonneg (fun q _ => hv q)
  exact (mul_le_mul_of_nonneg_left hpure hp0).trans
    (mul_le_mul_of_nonneg_right hs hM)
end E7C12
namespace E7C14
def ceilDiv (n d : ℕ) : ℕ := (n + d - 1) / d
def decode (K n : ℕ) : ℚ := (n : ℚ) / K
def ratioUp (K n d : ℕ) : ℕ := ceilDiv (n * K) d
def mulUp (K a b : ℕ) : ℕ := ceilDiv (a * b) K
theorem ceilDiv_cover {n d : ℕ} (hd : 0 < d) : n ≤ ceilDiv n d * d := by
  have hr := Nat.mod_lt (n + d - 1) hd
  have he : (n + d - 1) % d + d * ceilDiv n d = n + d - 1 := by
    exact Nat.mod_add_div _ _
  have : n ≤ d * ceilDiv n d := by omega
  simpa only [mul_comm] using this
theorem decode_nonneg (K n : ℕ) : 0 ≤ decode K n := by
  unfold decode
  positivity
theorem decode_mono {K a b : ℕ} (h : a ≤ b) : decode K a ≤ decode K b := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
theorem ratioUp_sound {K n d : ℕ} (hK : 0 < K) (hd : 0 < d) :
    (n : ℚ) / d ≤ decode K (ratioUp K n d) := by
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  apply (div_le_div_iff₀ hdq hKq).mpr
  exact_mod_cast (ceilDiv_cover (n := n * K) hd)
theorem scaledDiv_sound {K n d : ℕ} (hK : 0 < K) (hd : 0 < d) :
    ((n : ℚ) / d) / K ≤ decode K (ceilDiv n d) := by
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hh : (n : ℚ) / d ≤ (ceilDiv n d : ℚ) := by
    apply (div_le_iff₀ hdq).mpr
    exact_mod_cast (ceilDiv_cover (n := n) hd)
  exact div_le_div_of_nonneg_right hh (by positivity)
theorem mulUp_decode {K a b : ℕ} (hK : 0 < K) :
    decode K a * decode K b ≤ decode K (mulUp K a b) := by
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK
  have hc : (a : ℚ) * b ≤ (mulUp K a b : ℚ) * K := by
    exact_mod_cast (ceilDiv_cover (n := a * b) hK)
  unfold decode
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos hKq hKq) hKq).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hc hKq.le]
theorem mulUp_sound {K a b : ℕ} {x y : ℚ} (hK : 0 < K)
    (hy : 0 ≤ y) (hx : x ≤ decode K a) (hyb : y ≤ decode K b) :
    x * y ≤ decode K (mulUp K a b) :=
  (mul_le_mul hx hyb hy (decode_nonneg K a)).trans (mulUp_decode hK)
def peakUp (base : ℕ) (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => base
  | p :: ps => max (f p) (peakUp base f ps)
theorem peakUp_sound {K base : ℕ} {f : ℕ → ℕ} {baseQ : ℚ}
    {fQ : ℕ → ℚ} {xs : List ℕ}
    (hb : baseQ ≤ decode K base)
    (hf : ∀ p ∈ xs, fQ p ≤ decode K (f p)) :
    E7N3.peak baseQ fQ xs ≤ decode K (peakUp base f xs) := by
  induction xs with
  | nil => exact hb
  | cons p ps ih =>
      exact max_le
        ((hf p List.mem_cons_self).trans (decode_mono (le_max_left _ _)))
        ((ih (fun q hq => hf q (List.mem_cons_of_mem _ hq))).trans
          (decode_mono (le_max_right _ _)))
def Bup (K p : ℕ) : ℕ := ratioUp K (p + 1) (p - 1)
def Aup (K p : ℕ) : ℕ := ratioUp K (p + 1) p
theorem Bup_sound {K p : ℕ} (hK : 0 < K) (hp : 2 ≤ p) :
    E7N3.B p ≤ decode K (Bup K p) := by
  have hh := ratioUp_sound (n := p + 1) hK (by omega : 0 < p - 1)
  simpa only [Bup, E7N3.B, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub (by omega : 1 ≤ p)] using hh
theorem Aup_sound {K p : ℕ} (hK : 0 < K) (hp : 2 ≤ p) :
    E7N3.A p ≤ decode K (Aup K p) := by
  have hh := ratioUp_sound (n := p + 1) hK (by omega : 0 < p)
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have he : E7N3.A p = ((p + 1 : ℕ) : ℚ) / p := by
    unfold E7N3.A
    push_cast
    field_simp [hpq]
  rw [he]
  exact hh
def weightUp (K : ℕ) (children : ℕ → List ℕ) (floor : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, p => Bup K p
  | d + 1, p => mulUp K (Aup K p)
      (peakUp (Bup K (floor p)) (weightUp K children floor d) (children p))
theorem weightUp_sound {K : ℕ} (hK : 0 < K) (children : ℕ → List ℕ)
    (floor : ℕ → ℕ) (hfloor : ∀ p, 2 ≤ p → 2 ≤ floor p)
    (hchildren : ∀ p, 2 ≤ p → ∀ q ∈ children p, 2 ≤ q)
    (d : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    E7N3.weight children floor d p ≤ decode K (weightUp K children floor d p) := by
  induction d generalizing p with
  | zero => exact Bup_sound hK hp
  | succ d ih =>
      have hf := hfloor p hp
      have hb : (0 : ℚ) ≤ E7N3.B (floor p) := by
        unfold E7N3.B
        have : (2 : ℚ) ≤ floor p := by exact_mod_cast hf
        exact div_nonneg (by positivity) (by linarith)
      apply mulUp_sound hK
        (hb.trans (E7N3.base_le_peak _ _ _)) (Aup_sound hK hp)
      apply peakUp_sound (Bup_sound hK hf)
      intro q hq
      exact ih (hchildren p hp q hq)
def divideUp (v n d : ℕ) : ℕ := ceilDiv (v * d) n
theorem divideUp_sound {K v n d : ℕ} (hK : 0 < K) (hn : 0 < n) (hd : 0 < d) :
    decode K v / ((n : ℚ) / d) ≤ decode K (divideUp v n d) := by
  have hKq : (K : ℚ) ≠ 0 := by exact_mod_cast hK.ne'
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : decode K v / ((n : ℚ) / d) =
      (((v * d : ℕ) : ℚ) / n) / K := by
    unfold decode
    push_cast
    field_simp [hKq, hnq, hdq] <;> ring
  rw [he]
  exact scaledDiv_sound hK hn
def gainUp (B cost v : ℕ) : ℕ := divideUp v ((B + 1) ^ cost) ((B - 1) ^ cost)
theorem gainUp_sound {K B cost v : ℕ} (hK : 0 < K) (hB : 2 ≤ B) :
    decode K v / E7N3.B B ^ cost ≤ decode K (gainUp B cost v) := by
  have he : E7N3.B B ^ cost =
      (((B + 1) ^ cost : ℕ) : ℚ) / (((B - 1) ^ cost : ℕ) : ℚ) := by
    simp only [E7N3.B, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (by omega : 1 ≤ B), div_pow]
  rw [he]
  exact divideUp_sound hK (pow_pos (by omega) _) (pow_pos (by omega) _)
theorem gainUp_of_le {K B cost v : ℕ} {x : ℚ}
    (hK : 0 < K) (hB : 2 ≤ B) (hx : x ≤ decode K v) :
    x / E7N3.B B ^ cost ≤ decode K (gainUp B cost v) := by
  have hb : (0 : ℚ) ≤ E7N3.B B := by
    unfold E7N3.B
    have : (2 : ℚ) ≤ B := by exact_mod_cast hB
    exact div_nonneg (by positivity) (by linarith)
  exact (div_le_div_of_nonneg_right hx (pow_nonneg hb _)).trans
    (gainUp_sound hK hB)
variable [mode : E7C25]
def potentialUp (K : ℕ) (bad : List ℕ) (depth p : ℕ) : ℕ :=
  weightUp K
    (E7C27.children E7C16.primePass bad)
    E7N4.farFloor depth p
theorem potentialUp_sound {K : ℕ} (hK : 0 < K) (bad : List ℕ)
    (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    E7C2.potential bad depth p ≤
      decode K (potentialUp K bad depth p) := by
  apply weightUp_sound hK _ _ ?_ ?_ depth hp
  · intro q hq
    have := E7N4.far_growth q hq
    omega
  · intro c hc q hq
    have hq' : q ∈ E7N4.children E7C16.primePass bad c := by
      simpa only [E7C27.children_eq] using hq
    have := E7N4.children_growth E7C16.primePass bad c hc q hq'
    omega
end E7C14
namespace E7C15
open E7N8
open E7C14
variable [mode : E7C25]
def pathUp (K : ℕ) (bad : ℕ → List ℕ) (depth q : ℕ) : ℕ :=
  max K (potentialUp K (bad q) depth q)
theorem pathUp_sound {K : ℕ} (hK : 0 < K) (bad : ℕ → List ℕ)
    (depth : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    E7N28.pathValue bad depth q ≤ decode K (pathUp K bad depth q) := by
  unfold E7N28.pathValue pathUp
  apply max_le
  · have he : decode K K = 1 := by
      simp [decode, ne_of_gt hK]
    rw [← he]
    exact decode_mono (le_max_left _ _)
  · exact (potentialUp_sound hK (bad q) depth hq).trans
      (decode_mono (le_max_right _ _))
end E7C15
namespace E7C24
open scoped BigOperators
open E7C14
open E7C26 (budgetValue)
structure Certificate where
  weights : List (ℕ × ℕ)
  mu : ℕ
def rawPrice (c : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (q,v) :: ws => if Nat.beq c q then v else rawPrice c ws
def price (K : ℕ) (cert : Certificate) (c : ℕ) : ℕ := max K (rawPrice c cert.weights)
def chargePrice (K : ℕ) (cert : Certificate) : ℕ := max K cert.mu
def numerator (K : ℕ) (cert : Certificate) (F : Finset ℕ) (b : ℕ) : ℕ :=
  (∏ c ∈ F, price K cert c) * chargePrice K cert ^ b
theorem price_one_le {K : ℕ} (hK : 0 < K) (cert : Certificate) (c : ℕ) :
    1 ≤ decode K (price K cert c) := by
  have he : decode K K = 1 := by simp [decode, ne_of_gt hK]
  rw [← he]
  exact decode_mono (le_max_left _ _)
theorem chargePrice_one_le {K : ℕ} (hK : 0 < K) (cert : Certificate) :
    1 ≤ decode K (chargePrice K cert) := by
  have he : decode K K = 1 := by simp [decode, ne_of_gt hK]
  rw [← he]
  exact decode_mono (le_max_left _ _)
theorem budget_decode (K : ℕ) (cert : Certificate) (F : Finset ℕ) (b : ℕ) :
    budgetValue (fun c => decode K (price K cert c))
      (decode K (chargePrice K cert)) F b =
      (numerator K cert F b : ℚ) / (K : ℚ) ^ (F.card + b) := by
  simp only [budgetValue, numerator, decode, Nat.cast_mul, Nat.cast_prod,
    Nat.cast_pow, Finset.prod_div_distrib, Finset.prod_const, div_pow,
    div_mul_div_comm, pow_add]
def covers (K : ℕ) (cert : Certificate) (F : Finset ℕ) (b g : ℕ) : Bool :=
  Nat.ble (g * K ^ (F.card + b - 1)) (numerator K cert F b)
theorem covers_sound {K : ℕ} (hK : 0 < K) (cert : Certificate)
    (F : Finset ℕ) (b g : ℕ) (hcost : 1 ≤ F.card + b)
    (hc : covers K cert F b g = true) :
    decode K g ≤ budgetValue (fun c => decode K (price K cert c))
      (decode K (chargePrice K cert)) F b := by
  have hn : g * K ^ (F.card + b - 1) ≤ numerator K cert F b := by
    simpa only [covers, Nat.ble_eq] using hc
  have hp : K ^ (F.card + b - 1) * K = K ^ (F.card + b) := by
    rw [← pow_succ, Nat.sub_add_cancel hcost]
  have hmul := Nat.mul_le_mul_right K hn
  have hcross : g * K ^ (F.card + b) ≤ numerator K cert F b * K := by
    simpa only [Nat.mul_assoc, hp] using hmul
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK
  rw [budget_decode]
  unfold decode
  apply (div_le_div_iff₀ hKq (pow_pos hKq _)).mpr
  exact_mod_cast hcross
structure Row where
  used : Finset ℕ
  threes : ℕ
  gain : ℕ
def rowFits (e : Row) (F : Finset ℕ) (b : ℕ) : Prop := e.used ⊆ F ∧ e.threes ≤ b
instance (e : Row) (F : Finset ℕ) (b : ℕ) : Decidable (rowFits e F b) := by
  unfold rowFits
  infer_instance
def check (K : ℕ) (cert : Certificate) (all : List Row) (F : Finset ℕ) (b : ℕ) : Bool :=
  all.all (fun e => if rowFits e F b then
    Nat.ble 1 (e.used.card + e.threes) && covers K cert e.used e.threes e.gain else true)
def degree (all : List Row) (c : ℕ) : ℕ :=
  (all.filter (fun e => decide (c ∈ e.used))).length
def owner (all : List Row) (e : Row) : List ℕ → Option ℕ
  | [] => none
  | c :: cs =>
      let rest := owner all e cs
      if c ∈ e.used then
        match rest with
        | none => some c
        | some d => if Nat.ble (degree all d) (degree all c) then some c else rest
      else rest
def insertGain (e : Row) : List Row → List Row
  | [] => [e]
  | p :: ps => if Nat.ble p.gain e.gain then e :: p :: ps else p :: insertGain e ps
def sortGain : List Row → List Row
  | [] => []
  | e :: es => insertGain e (sortGain es)
def step (K : ℕ) (labels : List ℕ) (all : List Row) (cert : Certificate) (e : Row) : Certificate :=
  let target := e.gain * K ^ (e.used.card + e.threes - 1)
  let cover := numerator K cert e.used e.threes
  if Nat.ble target cover then cert else
    match owner all e labels with
    | some c =>
        let v := ceilDiv (price K cert c * target) cover
        ⟨cert.weights.map (fun p => if Nat.beq p.1 c then (p.1,v) else p),cert.mu⟩
    | none => ⟨cert.weights,ceilDiv (chargePrice K cert * target) cover⟩
def produce (K : ℕ) (labels : List ℕ) (b : ℕ) (all : List Row) : Certificate :=
  let active := all.filter (fun e => decide (rowFits e labels.toFinset b) && Nat.blt K e.gain)
  (sortGain active).foldl (step K labels active) ⟨labels.map (fun c => (c,K)),K⟩
variable [mode : E7C25]
def row (K : ℕ) (F : Finset ℕ) (bad : ℕ → List ℕ) (depth B q : ℕ) : Row where
  used := F.filter (fun c => c ∣ q + 1)
  threes := (q + 1).factorization 3
  gain := gainUp B (E7N13.cost F q)
    (E7C15.pathUp K bad depth q)
theorem row_gain_cover {K B : ℕ} (hK : 0 < K) (hB : 2 ≤ B)
    (F : Finset ℕ) (bad : ℕ → List ℕ) (depth : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    E7N8.gain (E7N28.farWeight B)
      (E7N12.endpoint F (E7N28.pathValue bad depth) (E7N28.pathValue_nonneg bad depth) q) ≤
      decode K (row K F bad depth B q).gain := by
  exact gainUp_of_le hK hB (E7C15.pathUp_sound hK bad depth hq)
theorem checked_gain {K B : ℕ} (hK : 0 < K) (hB : 2 ≤ B)
    (F G : Finset ℕ) (b : ℕ) (bad : ℕ → List ℕ) (depth : ℕ)
    (qs : List ℕ) (cert : Certificate)
    (hc : check K cert (qs.map (row K F bad depth B)) G b = true)
    {q : ℕ} (hq : q ∈ qs) (hq2 : 2 ≤ q)
    (hfit : E7N8.fits
      (E7N12.endpoint F (E7N28.pathValue bad depth) (E7N28.pathValue_nonneg bad depth) q) G b) :
    E7N8.gain (E7N28.farWeight B)
      (E7N12.endpoint F (E7N28.pathValue bad depth) (E7N28.pathValue_nonneg bad depth) q) ≤
      budgetValue (fun c => decode K (price K cert c))
        (decode K (chargePrice K cert))
        (F.filter (fun c => c ∣ q + 1)) ((q + 1).factorization 3) := by
  have hr : row K F bad depth B q ∈ qs.map (row K F bad depth B) := List.mem_map.mpr ⟨q,hq,rfl⟩
  have hrf : rowFits (row K F bad depth B q) G b := hfit
  have hh := List.all_eq_true.mp hc _ hr
  have hh' : 1 ≤ (row K F bad depth B q).used.card + (row K F bad depth B q).threes ∧
      covers K cert (row K F bad depth B q).used
        (row K F bad depth B q).threes (row K F bad depth B q).gain = true := by
    simpa only [check, if_pos hrf, Bool.and_eq_true, Nat.ble_eq] using hh
  exact (row_gain_cover hK hB F bad depth hq2).trans
    (covers_sound hK cert _ _ _ hh'.1 hh'.2)
end E7C24
namespace E7C23
open scoped BigOperators
open E7C14
open E7C24
variable [mode : E7C25]
def tailNum (B : ℕ) : ℕ :=
  (∏ q ∈ E7N2.survivors [] [] (B + 1), (q + 1)) * (E7N2.cutoff + 1)
def tailDen (B : ℕ) : ℕ :=
  (∏ q ∈ E7N2.survivors [] [] (B + 1), (q - 1)) * (E7N2.cutoff - 3)
theorem tailDen_pos (B : ℕ) : 0 < tailDen B := by
  apply Nat.mul_pos
  · apply Finset.prod_pos
    intro q hq
    have := E7N2.survivor_ge hq
    omega
  · decide
theorem tail_eq (B : ℕ) : E7N26.tail (B + 1) = (tailNum B : ℚ) / tailDen B := by
  have hw : (∏ q ∈ E7N2.survivors [] [] (B + 1), E7N2.weight q) =
      ∏ q ∈ E7N2.survivors [] [] (B + 1),
        (((q + 1 : ℕ) : ℚ) / ((q - 1 : ℕ) : ℚ)) := by
    apply Finset.prod_congr rfl
    intro q hq
    have hq1 : 1 ≤ q := (by decide : 1 ≤ 7).trans (E7N2.survivor_ge hq)
    simp only [E7N2.weight, Nat.cast_add, Nat.cast_one, Nat.cast_sub hq1]
  unfold E7N26.tail
  rw [hw]
  simp only [tailNum, tailDen, Nat.cast_mul, Nat.cast_prod,
    Nat.cast_add, Nat.cast_one, Nat.cast_sub (by decide : 3 ≤ E7N2.cutoff), Nat.cast_ofNat,
    Finset.prod_div_distrib, div_mul_div_comm]
def pureNum (K : ℕ) (F : Finset ℕ) (qs : List ℕ) (bad : ℕ → List ℕ)
    (depth B : ℕ) : ℕ :=
  (∏ q ∈ E7N28.pureOptions F qs, E7C15.pathUp K bad depth q) * tailNum B
def pureDen (K : ℕ) (F : Finset ℕ) (qs : List ℕ) (B : ℕ) : ℕ :=
  K ^ (E7N28.pureOptions F qs).card * tailDen B
theorem pureDen_pos {K : ℕ} (hK : 0 < K) (F : Finset ℕ) (qs : List ℕ) (B : ℕ) :
    0 < pureDen K F qs B := Nat.mul_pos (pow_pos hK _) (tailDen_pos B)
theorem pure_cover {K : ℕ} (hK : 0 < K) (F : Finset ℕ) (qs : List ℕ)
    (bad : ℕ → List ℕ) (depth B : ℕ) (hq2 : ∀ q ∈ qs, 2 ≤ q) :
    E7N28.pureBound F qs bad depth B ≤
      (pureNum K F qs bad depth B : ℚ) / pureDen K F qs B := by
  have hp : (∏ q ∈ E7N28.pureOptions F qs, E7N28.pathValue bad depth q) ≤
      ∏ q ∈ E7N28.pureOptions F qs,
        decode K (E7C15.pathUp K bad depth q) := by
    apply Finset.prod_le_prod
    · intro q _
      exact E7N28.pathValue_nonneg bad depth q
    · intro q hq
      exact E7C15.pathUp_sound hK bad depth
        (hq2 q (List.mem_toFinset.mp (Finset.mem_filter.mp hq).1))
  have ht : 0 ≤ E7N26.tail (B + 1) := by
    rw [tail_eq]
    positivity
  have hm := mul_le_mul_of_nonneg_right hp ht
  unfold E7N28.pureBound
  apply hm.trans_eq
  rw [tail_eq]
  simp only [decode, pureNum, pureDen, Nat.cast_mul, Nat.cast_prod,
    Nat.cast_pow, Finset.prod_div_distrib, Finset.prod_const, div_mul_div_comm]
def packedNum (B K : ℕ) (cert : Certificate) (F : Finset ℕ) (b : ℕ) : ℕ :=
  (B + 1) ^ (F.card + b) * numerator K cert F b
def packedDen (B K : ℕ) (F : Finset ℕ) (b : ℕ) : ℕ :=
  (B - 1) ^ (F.card + b) * K ^ (F.card + b)
theorem packedDen_pos {B K : ℕ} (hB : 2 ≤ B) (hK : 0 < K) (F : Finset ℕ) (b : ℕ) :
    0 < packedDen B K F b := by
  exact Nat.mul_pos (pow_pos (by omega : 0 < B - 1) _) (pow_pos hK _)
theorem packed_eq {B : ℕ} (hB : 2 ≤ B) (K : ℕ) (cert : Certificate) (F : Finset ℕ) (b : ℕ) :
    E7N28.farWeight B ^ (F.card + b) *
      E7C26.budgetValue (fun c => decode K (price K cert c))
        (decode K (chargePrice K cert)) F b =
      (packedNum B K cert F b : ℚ) / packedDen B K F b := by
  rw [budget_decode]
  simp only [E7N28.farWeight, packedNum, packedDen, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ B),
    div_pow, div_mul_div_comm]
def ratioCheck (n d targetNum targetDen : ℕ) : Bool :=
  Nat.blt (n * targetDen) (targetNum * d)
theorem ratioCheck_sound {n d targetNum targetDen : ℕ}
    (hd : 0 < d) (ht : 0 < targetDen)
    (hc : ratioCheck n d targetNum targetDen = true) :
    (n : ℚ) / d < (targetNum : ℚ) / targetDen := by
  have h : n * targetDen < targetNum * d := by
    simpa only [ratioCheck, Nat.blt_eq] using hc
  apply (div_lt_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast ht)).mpr
  exact_mod_cast h
def rows (K : ℕ) (F : Finset ℕ) (qs : List ℕ) (bad : ℕ → List ℕ)
    (depth B : ℕ) : List Row :=
  (qs.filter (fun q => Nat.ble 1 (E7N13.cost F q))).map (row K F bad depth B)
def caseCheck (K L S Pi : ℕ) (labels : List ℕ) (F G : Finset ℕ) (b : ℕ)
    (qs : List ℕ) (bad : ℕ → List ℕ) (depth B extraNum extraDen : ℕ) : Bool :=
  let rs := rows K F qs bad depth B
  let cert := produce K (labels.filter (fun c => c ∈ G)) b rs
  check K cert rs G b &&
    ratioCheck
      (S * (L + 1) * pureNum K F qs bad depth B * packedNum B K cert G b * extraNum)
      (Pi * L * pureDen K F qs B * packedDen B K G b * extraDen)
      (243 * 2 ^ 128) (128 * (2 ^ 128 + 1))
def chargedFloor (qs : List ℕ) (B : ℕ) : ℕ :=
  (qs.filter (fun q => Nat.beq (q % 3) 2)).foldl min (B + 1)
def seedCheck (K L S Pi : ℕ) (labels : List ℕ) (F : Finset ℕ) (b : ℕ)
    (qs : List ℕ) (bad : ℕ → List ℕ) (depth B : ℕ) : Bool :=
  (labels.filter (fun c => Nat.beq (c % 3) 2)).all
    (fun c => caseCheck K L S Pi labels F (F.erase c) b qs bad depth B 1 1) &&
  (if Nat.blt 0 b then
    let q := chargedFloor qs B
    caseCheck K L S Pi labels F F (b - 1) qs bad depth B (q + 1) q
   else true)
end E7C23
namespace E7C20
open scoped BigOperators
open E7N8 E7N12 E7N13
open E7C14
open E7C24
open E7C23 (pureNum pureDen packedNum packedDen)
variable [mode : E7C25]
include mode
def pureRatio (K : ℕ) (F : Finset ℕ) (qs : List ℕ) (bad : ℕ → List ℕ)
    (depth B : ℕ) : ℚ := (pureNum K F qs bad depth B : ℚ) / pureDen K F qs B
def packedRatio (B K : ℕ) (cert : Certificate) (F : Finset ℕ) (b : ℕ) : ℚ :=
  (packedNum B K cert F b : ℚ) / packedDen B K F b
theorem root_product_bound {K : ℕ} (hK : 0 < K)
    {R F G : Finset ℕ} {qs : List ℕ} {B k : ℕ}
    (bad : ℕ → List ℕ) (depth : ℕ) (hB : 4 ≤ B) (hqs : qs.Nodup)
    (hqs2 : ∀ q ∈ qs, 2 ≤ q)
    (hprime : ∀ q ∈ R, q.Prime)
    (hknown : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ F)
    (hcover : ∀ q ∈ R, q ≤ B → q ∈ qs)
    (hunique : ∀ c ∈ F, ∀ p ∈ R, ∀ q ∈ R,
      c ∣ p + 1 → c ∣ q + 1 → p = q)
    (hbudget : ∑ q ∈ R, (q + 1).factorization 3 ≤ k)
    (hused : ∀ q ∈ R, F.filter (fun c => c ∣ q + 1) ⊆ G)
    (cert : Certificate)
    (hc : check K cert (E7C23.rows K F qs bad depth B) G k = true) :
    ∏ q ∈ R, E7C2.potential (bad q) depth q ≤
      packedRatio B K cert G k * pureRatio K F qs bad depth B := by
  have hpure := (E7N28.pure_product_bound bad depth hB hprime hknown hcover).trans
    (E7C23.pure_cover hK F qs bad depth B hqs2)
  have hM : 0 ≤ pureRatio K F qs bad depth B := by unfold pureRatio; positivity
  have hu := E7C12.finite_root_dual
    (E7N28.pathValue_nonneg bad depth)
    (E7N28.farWeight_one_le (by omega : 2 ≤ B)) hqs hcover hunique hbudget hused
    (fun q _ hqB => E7N28.pathValue_far bad depth (by omega) (by omega)) hpure hM
    (fun c => decode K (price K cert c)) (decode K (chargePrice K cert))
    (price_one_le hK cert) (chargePrice_one_le hK cert) (by
      intro q hq hcost hfit
      apply checked_gain hK (by omega : 2 ≤ B) F G k bad depth
        (qs.filter (fun q => Nat.ble 1 (cost F q))) cert hc
      · exact List.mem_filter.mpr ⟨hq, Nat.ble_eq.mpr hcost⟩
      · exact hqs2 q hq
      · exact hfit)
  have heq : (∏ q ∈ R, E7N28.pathValue bad depth q) =
      ∏ q ∈ R, E7C2.potential (bad q) depth q := by
    apply Finset.prod_congr rfl
    intro q hq
    exact E7N28.pathValue_eq bad depth (hprime q hq).two_le
  rw [heq, E7C23.packed_eq (by omega : 2 ≤ B)] at hu
  exact hu
end E7C20
namespace E7C17
open E7C23 (chargedFloor)
open E7N35 (A A_one_le A_anti)
theorem fold_min_le_base (xs : List ℕ) (base : ℕ) : xs.foldl min base ≤ base := by
  induction xs generalizing base with
  | nil => exact le_rfl
  | cons x xs ih => exact (ih (min base x)).trans (min_le_left _ _)
theorem fold_min_le_member (xs : List ℕ) (base : ℕ) {q : ℕ} (hq : q ∈ xs) :
    xs.foldl min base ≤ q := by
  induction xs generalizing base with
  | nil => simp at hq
  | cons x xs ih =>
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (fold_min_le_base xs (min base q)).trans (min_le_right _ _)
      · exact ih (min base x) hq
theorem le_fold_min (xs : List ℕ) (base n : ℕ)
    (hb : n ≤ base) (hx : ∀ x ∈ xs, n ≤ x) : n ≤ xs.foldl min base := by
  induction xs generalizing base with
  | nil => exact hb
  | cons x xs ih =>
      exact ih (min base x) (le_min hb (hx x List.mem_cons_self))
        (fun q hq => hx q (List.mem_cons_of_mem x hq))
theorem chargedFloor_pos {qs : List ℕ} {B : ℕ} (hq2 : ∀ q ∈ qs, 2 ≤ q) :
    0 < chargedFloor qs B := by
  apply lt_of_lt_of_le (by decide : 0 < 1)
  apply le_fold_min
  · omega
  · intro q hq
    exact (by decide : 1 ≤ 2).trans (hq2 q (List.mem_filter.mp hq).1)
def chargedPeak (qs : List ℕ) (B : ℕ) : ℚ := A (chargedFloor qs B)
variable [mode : E7C25]
include mode
theorem chargedPeak_one_le (qs : List ℕ) (B : ℕ) : 1 ≤ chargedPeak qs B := A_one_le _
theorem member_le_peak {qs : List ℕ} {B q : ℕ} (hq2 : ∀ q ∈ qs, 2 ≤ q)
    (hq : q ∈ qs) (hm : q % 3 = 2) : A q ≤ chargedPeak qs B := by
  apply A_anti (chargedFloor_pos hq2)
  apply fold_min_le_member
  exact List.mem_filter.mpr ⟨hq, Nat.beq_eq.mpr hm⟩
theorem base_le_peak {qs : List ℕ} {B : ℕ} (hq2 : ∀ q ∈ qs, 2 ≤ q) :
    A (B + 1) ≤ chargedPeak qs B :=
  A_anti (chargedFloor_pos hq2) (fold_min_le_base _ _)
end E7C17
namespace E7C22
variable [mode : E7C25]
include mode
open scoped BigOperators
open E7N28 (pathValue_nonneg)
open E7N35 (A A_nonneg Reduction)
open E7N3 (peak mem_le_peak)
open E7C17 (chargedPeak chargedPeak_one_le)
open E7C24
open E7C20 (pureRatio packedRatio)
def certificate (K : ℕ) (labels : List ℕ) (F G : Finset ℕ) (k : ℕ) (qs : List ℕ)
    (bad : ℕ → List ℕ) (depth B : ℕ) : Certificate :=
  produce K (labels.filter (fun c => c ∈ G)) k
    (E7C23.rows K F qs bad depth B)
def packed (K : ℕ) (labels : List ℕ) (F G : Finset ℕ) (k : ℕ) (qs : List ℕ)
    (bad : ℕ → List ℕ) (depth B : ℕ) : ℚ :=
  packedRatio B K (certificate K labels F G k qs bad depth B) G k
def packedCheck (K : ℕ) (labels : List ℕ) (F G : Finset ℕ) (k : ℕ) (qs : List ℕ)
    (bad : ℕ → List ℕ) (depth B : ℕ) : Bool :=
  check K (certificate K labels F G k qs bad depth B)
    (E7C23.rows K F qs bad depth B) G k
def checks (K : ℕ) (labels : List ℕ) (F : Finset ℕ) (b : ℕ) (qs : List ℕ)
    (bad : ℕ → List ℕ) (depth B : ℕ) : Bool :=
  (labels.filter (fun c => c % 3 = 2)).all
    (fun c => packedCheck K labels F (F.erase c) b qs bad depth B) &&
  (if 0 < b then packedCheck K labels F F (b - 1) qs bad depth B else true)
def labelPeak (K : ℕ) (labels : List ℕ) (F : Finset ℕ) (b : ℕ) (qs : List ℕ)
    (bad : ℕ → List ℕ) (depth B : ℕ) : ℚ :=
  peak 0 (fun c => packed K labels F (F.erase c) b qs bad depth B)
    (labels.filter (fun c => c % 3 = 2))
def seedUpper (K : ℕ) (labels : List ℕ) (F : Finset ℕ) (b L : ℕ) (qs : List ℕ)
    (bad : ℕ → List ℕ) (depth B : ℕ) : ℚ :=
  A L * pureRatio K F qs bad depth B *
    max (labelPeak K labels F b qs bad depth B)
      (if 0 < b then chargedPeak qs B * packed K labels F F (b - 1) qs bad depth B else 0)
theorem label_mem_le (K : ℕ) {labels : List ℕ} {F : Finset ℕ} {b c : ℕ}
    {qs : List ℕ} (bad : ℕ → List ℕ) (depth B : ℕ)
    (hc : c ∈ labels) (hmod : c % 3 = 2) :
    packed K labels F (F.erase c) b qs bad depth B ≤ labelPeak K labels F b qs bad depth B := by
  apply mem_le_peak
  exact List.mem_filter.mpr ⟨hc, by simpa only [decide_eq_true_eq] using hmod⟩
theorem bound_from_reduction {K : ℕ} (hK : 0 < K) {R F : Finset ℕ} {labels qs : List ℕ}
    {B b L : ℕ} {total : ℚ}
    (bad : ℕ → List ℕ) (depth : ℕ)
    (hlabels : ∀ c ∈ F, c ∈ labels)
    (hB : 4 ≤ B) (hqs : qs.Nodup) (hqs2 : ∀ q ∈ qs, 2 ≤ q)
    (hprime : ∀ q ∈ R, q.Prime)
    (hknown : ∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ F)
    (hcover : ∀ q ∈ R, q ≤ B → q ∈ qs)
    (hunique : ∀ c ∈ F, ∀ p ∈ R, ∀ q ∈ R,
      c ∣ p + 1 → c ∣ q + 1 → p = q)
    (hbudget : ∑ q ∈ R, (q + 1).factorization 3 ≤ b)
    (hchecks : checks K labels F b qs bad depth B = true)
    (hred : Reduction total R F
      (fun q => E7C2.potential (bad q) depth q)
      b L (chargedPeak qs B)) :
    total ≤ seedUpper K labels F b L qs bad depth B := by
  have hchecks' :
      (labels.filter (fun c => c % 3 = 2)).all
        (fun c => packedCheck K labels F (F.erase c) b qs bad depth B) = true ∧
      (if 0 < b then packedCheck K labels F F (b - 1) qs bad depth B else true) = true := by
    simpa only [checks, Bool.and_eq_true] using hchecks
  have hM : 0 ≤ pureRatio K F qs bad depth B := by
    unfold pureRatio
    positivity
  have hcoeff : 0 ≤ A L * pureRatio K F qs bad depth B := mul_nonneg (A_nonneg L) hM
  have hpeak : 0 ≤ chargedPeak qs B := zero_le_one.trans (chargedPeak_one_le qs B)
  rcases hred with ⟨c, hcF, hcmod, T, hTR, havoid, htotal⟩ | ⟨hb, T, hTR, hTbudget, htotal⟩
  · have hTbudget : ∑ q ∈ T, (q + 1).factorization 3 ≤ b :=
      (Finset.sum_le_sum_of_subset_of_nonneg hTR (fun _ _ _ => Nat.zero_le _)).trans hbudget
    have hused : ∀ q ∈ T, F.filter (fun z => z ∣ q + 1) ⊆ F.erase c := by
      intro q hq z hz
      obtain ⟨hzF, hzd⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_erase.mpr ⟨?_, hzF⟩
      intro he
      subst z
      exact havoid q hq hzd
    have ht := E7C20.root_product_bound hK bad depth hB hqs hqs2
      (fun q hq => hprime q (hTR hq))
      (fun q hq => hknown q (hTR hq))
      (fun q hq => hcover q (hTR hq))
      (fun z hz p hp q hq => hunique z hz p (hTR hp) q (hTR hq))
      hTbudget hused (certificate K labels F (F.erase c) b qs bad depth B) (by
        apply List.all_eq_true.mp hchecks'.1 c
        exact List.mem_filter.mpr ⟨hlabels c hcF, by simpa only [decide_eq_true_eq] using hcmod⟩)
    have hmax : packed K labels F (F.erase c) b qs bad depth B ≤
        max (labelPeak K labels F b qs bad depth B)
          (if 0 < b then chargedPeak qs B * packed K labels F F (b - 1) qs bad depth B else 0) :=
      (label_mem_le K bad depth B (hlabels c hcF) hcmod).trans (le_max_left _ _)
    calc
      total ≤ A L * ∏ q ∈ T, E7C2.potential (bad q) depth q := htotal
      _ ≤ A L * (packed K labels F (F.erase c) b qs bad depth B * pureRatio K F qs bad depth B) :=
        mul_le_mul_of_nonneg_left ht (A_nonneg L)
      _ = (A L * pureRatio K F qs bad depth B) * packed K labels F (F.erase c) b qs bad depth B := by ring
      _ ≤ seedUpper K labels F b L qs bad depth B := mul_le_mul_of_nonneg_left hmax hcoeff
  · have ht := E7C20.root_product_bound hK bad depth hB hqs hqs2
      (fun q hq => hprime q (hTR hq))
      (fun q hq => hknown q (hTR hq))
      (fun q hq => hcover q (hTR hq))
      (fun z hz p hp q hq => hunique z hz p (hTR hp) q (hTR hq))
      hTbudget (fun q _ => Finset.filter_subset (fun c => c ∣ q + 1) F)
      (certificate K labels F F (b - 1) qs bad depth B)
      (by simpa only [if_pos hb, packedCheck] using hchecks'.2)
    have hmax : chargedPeak qs B * packed K labels F F (b - 1) qs bad depth B ≤
        max (labelPeak K labels F b qs bad depth B)
          (if 0 < b then chargedPeak qs B * packed K labels F F (b - 1) qs bad depth B else 0) := by
      rw [if_pos hb]
      exact le_max_right _ _
    calc
      total ≤ (A L * chargedPeak qs B) *
          ∏ q ∈ T, E7C2.potential (bad q) depth q := htotal
      _ ≤ (A L * chargedPeak qs B) *
          (packed K labels F F (b - 1) qs bad depth B * pureRatio K F qs bad depth B) :=
        mul_le_mul_of_nonneg_left ht (mul_nonneg (A_nonneg L) hpeak)
      _ = (A L * pureRatio K F qs bad depth B) *
          (chargedPeak qs B * packed K labels F F (b - 1) qs bad depth B) := by ring
      _ ≤ seedUpper K labels F b L qs bad depth B := mul_le_mul_of_nonneg_left hmax hcoeff
end E7C22
namespace E7C21
variable [mode : E7C25]
include mode
open scoped BigOperators
open E7C23
open E7C22
open E7C20 (pureRatio packedRatio)
open E7C17 (chargedPeak)
open E7N35 (A)
theorem A_ratio {p : ℕ} (hp : 0 < p) :
    A p = ((p + 1 : ℕ) : ℚ) / (p : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  simp only [A, Nat.cast_add, Nat.cast_one]
  field_simp [hp0] <;> ring
theorem lower_ratio :
    E7N30.lower = ((243 * 2 ^ 128 : ℕ) : ℚ) / ((128 * (2 ^ 128 + 1) : ℕ) : ℚ) := by
  norm_num [E7N30.lower]
theorem lower_pos : 0 < E7N30.lower := by norm_num [E7N30.lower]
theorem charged_filter (labels : List ℕ) :
    labels.filter (fun c => Nat.beq (c % 3) 2) =
      labels.filter (fun c => c % 3 = 2) := by
  apply List.filter_congr
  intro c _
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.beq_eq, decide_eq_true_eq]
theorem caseCheck_checked {K L S Pi : ℕ} {labels : List ℕ} {F G : Finset ℕ}
    {b : ℕ} {qs : List ℕ} (bad : ℕ → List ℕ) {depth B en ed : ℕ}
    (hc : caseCheck K L S Pi labels F G b qs bad depth B en ed = true) :
    packedCheck K labels F G b qs bad depth B = true := by
  simp only [caseCheck, Bool.and_eq_true] at hc
  exact hc.1
theorem caseCheck_gap {K L S Pi : ℕ} {labels : List ℕ} {F G : Finset ℕ}
    {b : ℕ} {qs : List ℕ} (bad : ℕ → List ℕ) {depth B en ed : ℕ}
    (hK : 0 < K) (hL : 0 < L) (hPi : 0 < Pi) (hB : 2 ≤ B) (hed : 0 < ed)
    (hc : caseCheck K L S Pi labels F G b qs bad depth B en ed = true) :
    (S : ℚ) / Pi * (A L * pureRatio K F qs bad depth B) *
      (packed K labels F G b qs bad depth B * ((en : ℚ) / ed)) < E7N30.lower := by
  simp only [caseCheck, Bool.and_eq_true] at hc
  have hd : 0 < Pi * L * pureDen K F qs B * packedDen B K G b * ed :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hPi hL)
      (pureDen_pos hK F qs B)) (packedDen_pos hB hK G b)) hed
  have hg := ratioCheck_sound hd (by decide : 0 < 128 * (2 ^ 128 + 1)) hc.2
  rw [← lower_ratio] at hg
  apply lt_of_eq_of_lt _ hg
  rw [A_ratio hL]
  simp only [pureRatio, packed, packedRatio, certificate, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv_rev]
  ring
theorem checks_of_seedCheck {K L S Pi : ℕ} {labels : List ℕ} {F : Finset ℕ}
    {b : ℕ} {qs : List ℕ} (bad : ℕ → List ℕ) {depth B : ℕ}
    (hc : seedCheck K L S Pi labels F b qs bad depth B = true) :
    checks K labels F b qs bad depth B = true := by
  simp only [seedCheck, charged_filter, Nat.blt_eq, Bool.and_eq_true] at hc
  simp only [checks, Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro c hmem
    exact caseCheck_checked bad (List.all_eq_true.mp hc.1 c hmem)
  · by_cases hb : 0 < b
    · simp only [if_pos hb] at hc ⊢
      exact caseCheck_checked bad hc.2
    · simp only [if_neg hb]
theorem mul_peak_lt {a base target : ℚ} {f : ℕ → ℚ} {xs : List ℕ}
    (hb : a * base < target) (hf : ∀ q ∈ xs, a * f q < target) :
    a * E7N3.peak base f xs < target := by
  induction xs with
  | nil => exact hb
  | cons q qs ih =>
      have ht := ih (fun r hr => hf r (List.mem_cons_of_mem q hr))
      simp only [E7N3.peak]
      rcases le_total (f q) (E7N3.peak base f qs) with hh | hh
      · rw [max_eq_right hh]
        exact ht
      · rw [max_eq_left hh]
        exact hf q List.mem_cons_self
theorem seedCheck_gap {K L S Pi : ℕ} {labels : List ℕ} {F : Finset ℕ}
    {b : ℕ} {qs : List ℕ} (bad : ℕ → List ℕ) {depth B : ℕ}
    (hK : 0 < K) (hL : 0 < L) (hPi : 0 < Pi) (hB : 2 ≤ B)
    (hqs : ∀ q ∈ qs, 2 ≤ q)
    (hc : seedCheck K L S Pi labels F b qs bad depth B = true) :
    (S : ℚ) / Pi * seedUpper K labels F b L qs bad depth B < E7N30.lower := by
  simp only [seedCheck, charged_filter, Nat.blt_eq, Bool.and_eq_true] at hc
  let a : ℚ := (S : ℚ) / Pi * (A L * pureRatio K F qs bad depth B)
  have hlabel : a * labelPeak K labels F b qs bad depth B < E7N30.lower := by
    apply mul_peak_lt
    · simpa only [mul_zero] using lower_pos
    · intro c hmem
      have hg := caseCheck_gap bad hK hL hPi hB (by decide : 0 < 1)
        (List.all_eq_true.mp hc.1 c hmem)
      simpa only [Nat.cast_one, div_one, mul_one] using hg
  have hcharge : a * (if 0 < b then chargedPeak qs B *
      packed K labels F F (b - 1) qs bad depth B else 0) < E7N30.lower := by
    by_cases hb : 0 < b
    · simp only [if_pos hb] at hc ⊢
      have hq : 0 < chargedFloor qs B := E7C17.chargedFloor_pos hqs
      have hg := caseCheck_gap bad hK hL hPi hB hq hc.2
      change a * (chargedPeak qs B * packed K labels F F (b - 1) qs bad depth B) < _
      unfold chargedPeak
      rw [A_ratio hq]
      simpa only [mul_comm (packed K labels F F (b - 1) qs bad depth B)] using hg
    · simpa only [if_neg hb, mul_zero] using lower_pos
  have hm : a * max (labelPeak K labels F b qs bad depth B)
      (if 0 < b then chargedPeak qs B * packed K labels F F (b - 1) qs bad depth B else 0)
      < E7N30.lower := by
    rcases le_total (labelPeak K labels F b qs bad depth B)
      (if 0 < b then chargedPeak qs B * packed K labels F F (b - 1) qs bad depth B else 0)
      with hh | hh
    · rw [max_eq_right hh]
      exact hcharge
    · rw [max_eq_left hh]
      exact hlabel
  simpa only [seedUpper, a, mul_assoc] using hm
end E7C21
namespace E7C19
open scoped BigOperators
open E7N0
open E7N30 (qs mask prefixRatio lower prefixRatio_nonneg prefix_lower)
section Mode
variable [mode : E7C25]
include mode
def upper (K L : ℕ) (X Y : List ℕ) (lo B depth : ℕ) : ℚ :=
  E7C22.seedUpper K (opens X) (opens X).toFinset
    (ledgerLeft X) L (qs X Y lo B) (mask X Y lo) depth B
theorem context_upper {P : Finset ℕ} {m K L : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {lo B depth : ℕ} (h : St P X Y lo)
    (hK : 0 < K) (h3 : 3 ∉ P) (hB : 4 ≤ B) (ha : m % 2 = 1) (ha3 : ¬ 3 ∣ m)
    (hL : 0 < L) (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → L ≤ q)
    (hsmall : ∀ c ∈ opens X, c < L)
    (hqs2 : ∀ q ∈ qs X Y lo B, 2 ≤ q)
    (hchecks : E7C22.checks K (opens X) (opens X).toFinset
      (ledgerLeft X) (qs X Y lo B) (mask X Y lo) depth B = true) :
    (∏ p ∈ P \ X.toFinset, (1 + 1 / (p : ℚ))) ≤ upper K L X Y lo B depth := by
  apply E7N38.context_bound C h h3 hB ha ha3 hL hfloor hsmall
    (E7C17.chargedPeak (qs X Y lo B) B)
    (upper K L X Y lo B depth)
    (E7C17.chargedPeak_one_le _ _)
  · intro q hq hmod
    exact E7C17.member_le_peak hqs2 hq hmod
  · exact E7C17.base_le_peak hqs2
  · intro R hprime hknown hcover hunique hbudget hred
    exact E7C22.bound_from_reduction hK (mask X Y lo) depth
      (fun c hc => List.mem_toFinset.mp hc) hB
      (E7N27.primes_nodup (opens X) Y (ledgerLeft X) lo B) hqs2
      hprime hknown hcover hunique hbudget hchecks hred
def cutoffCheck (K L depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  let lo := max N (last + 1)
  let labels := opens X
  let F := labels.toFinset
  let options := qs X Y lo B
  Nat.ble 4 B && labels.all (fun c => Nat.blt c L) &&
    options.all (fun q => Nat.ble 2 q) &&
    E7C23.seedCheck K L (succProd X) X.prod
      labels F (ledgerLeft X) options (mask X Y lo) depth B
theorem cutoff_sound {P : Finset ℕ} {m K L : ℕ} (C : Ctx P m)
    {depth : ℕ} {X Y : List ℕ} {N B last : ℕ} (h : St P X Y N)
    (hK : 0 < K) (h3 : 3 ∉ P) (ha : m % 2 = 1) (ha3 : ¬ 3 ∣ m)
    (hL : 0 < L) (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → L ≤ q)
    (hc : cutoffCheck K L depth X Y N B last = true)
    (hall : ∀ p ∈ P, p ∉ X → last < p) : False := by
  simp only [cutoffCheck, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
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
  have hchecks := E7C21.checks_of_seedCheck
    (mask X Y (max N (last + 1))) hc.2
  have hu := context_upper (depth := depth) C hlo hK h3 hc.1.1.1 ha ha3 hL hfloor
    hc.1.1.2 hc.1.2 hchecks
  have hPi : 0 < X.prod := List.prod_pos (fun p hp => (C.hP p (h.1 p hp)).1.pos)
  have hg := E7C21.seedCheck_gap
    (mask X Y (max N (last + 1))) hK hL hPi (by omega : 2 ≤ B) hc.1.2 hc.2
  have hl := prefix_lower C h
  have hprod := mul_le_mul_of_nonneg_left hu (prefixRatio_nonneg X)
  exact (not_lt_of_ge (hl.trans hprod)) hg
end Mode
def zeroCheck (K L depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  letI : E7C25 := E7C16.zeroMode
  cutoffCheck K L depth X Y N B last
def oneCheck (K L depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  letI : E7C25 := E7C16.oneMode
  cutoffCheck K L depth X Y N B last
end E7C19
namespace E7C18
open E7N0 (Ctx St)
def chosen (K choice L depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  match choice with
  | 0 => E7C19.zeroCheck K L 1 X Y N B last
  | 1 => E7C19.oneCheck K L 3 X Y N B last
  | _ => E7C19.zeroCheck K L 3 X Y N B last
theorem chosen_sound {P : Finset ℕ} {m K L : ℕ} (C : Ctx P m)
    (hK : 0 < K) (choice : ℕ) {depth : ℕ} {X Y : List ℕ} {N B last : ℕ} (h : St P X Y N)
    (h3 : 3 ∉ P) (ha : m % 2 = 1) (ha3 : ¬ 3 ∣ m)
    (hL : 0 < L) (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → L ≤ q)
    (hc : chosen K choice L depth X Y N B last = true)
    (hall : ∀ p ∈ P, p ∉ X → last < p) : False := by
  rcases choice with _ | (_ | choice)
  · letI : E7C25 := E7C16.zeroMode
    exact E7C19.cutoff_sound C h hK h3 ha ha3 hL hfloor hc hall
  · letI : E7C25 := E7C16.oneMode
    exact E7C19.cutoff_sound C h hK h3 ha ha3 hL hfloor hc hall
  · letI : E7C25 := E7C16.zeroMode
    exact E7C19.cutoff_sound C h hK h3 ha ha3 hL hfloor hc hall
end E7C18
namespace E7C11
open E7N0 (Ctx St)
open E7N29
open E7N20 (hits hits_sound)
open E7N18 (floor raised_state)
abbrev Cutoff := ℕ → ℕ → ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
inductive Code where
  | leaf (rank : ℕ)
  | node (zero one : Code)
structure Cursor where
  word : ℕ
  left : ℕ
  blocks : List ℕ
def start (blocks : List ℕ) : Cursor := ⟨0,0,blocks⟩
def bit (s : Cursor) : Bool × Cursor :=
  if s.left = 0 then
    match s.blocks with
    | [] => (false, ⟨0,0,[]⟩)
    | w :: ws => (w % 2 == 1, ⟨w / 2,4095,ws⟩)
  else (s.word % 2 == 1, ⟨s.word / 2,s.left - 1,s.blocks⟩)
def decode : Code → Cursor → ℕ × Cursor
  | .leaf rank, s => (rank,s)
  | .node zero one, s =>
      let p := bit s
      if p.1 then decode one p.2 else decode zero p.2
def insertNat (q : ℕ) : List ℕ → List ℕ
  | [] => [q]
  | p :: ps => if Nat.ble q p then q :: p :: ps else p :: insertNat q ps
def sortNat : List ℕ → List ℕ
  | [] => []
  | p :: ps => insertNat p (sortNat ps)
theorem mem_insertNat {q p : ℕ} {xs : List ℕ} :
    q ∈ insertNat p xs ↔ q = p ∨ q ∈ xs := by
  induction xs with
  | nil => simp [insertNat]
  | cons r rs ih =>
      by_cases h : Nat.ble p r = true
      · simp only [insertNat, if_pos h, List.mem_cons]
      · simp only [insertNat, if_neg h, List.mem_cons, ih]
        tauto
theorem mem_sortNat {q : ℕ} {xs : List ℕ} : q ∈ sortNat xs ↔ q ∈ xs := by
  induction xs with
  | nil => simp [sortNat]
  | cons p ps ih => simp only [sortNat, mem_insertNat, ih, List.mem_cons]
def pick (fallback : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => fallback
  | 0, p :: _ => p
  | k + 1, _ :: ps => pick fallback k ps
def ordered (X Y : List ℕ) (N B last : ℕ) : List ℕ :=
  (sortNat (E7N30.qs X Y N B)).filter
    (fun q => Nat.ble q last)
theorem mem_ordered {X Y : List ℕ} {N B last q : ℕ} :
    q ∈ ordered X Y N B last ↔ q ∈ candidates X Y N B last := by
  simp only [ordered, candidates, E7N30.qs,
    List.mem_filter, mem_sortNat]
def children (f : ℕ → Cursor → Option Cursor) : List ℕ → Cursor → Option Cursor
  | [], s => some s
  | q :: qs, s =>
      match f q s with
      | none => none
      | some t => children f qs t
theorem children_sound {f : ℕ → Cursor → Option Cursor} :
    ∀ qs s t, children f qs s = some t →
      ∀ q ∈ qs, ∃ a z, f q a = some z
  | [], _, _, _, q, hq => by simp at hq
  | p :: ps, s, t, h, q, hq => by
      cases he : f p s with
      | none =>
          simp only [children, he] at h
          cases h
      | some u =>
          have hh : children f ps u = some t := by
            simpa only [children, he] using h
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨s,u,he⟩
          · exact children_sound ps u t hh q hq
def check (cutoff : Cutoff) (radix width : ℕ) (code : Code) (L depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → Cursor → List ℕ → List ℕ → ℕ → Option Cursor
  | 0, s, X, Y, N => if hits holes X Y N then some s else none
  | fuel + 1, s, X, Y, N =>
      if hits holes X Y N then some s else
      let lo := floor X N
      let B := width * lo
      let p := decode code s
      let points := sortNat (E7N30.qs X Y lo B)
      let last := pick B (p.1 / radix) ((lo - 1) :: points)
      if Nat.ble last B &&
          cutoff (p.1 % radix) L depth X Y lo B last then
        children (fun q t => check cutoff radix width code L depth holes fuel t (q :: X) Y (q + 1))
          (points.filter (fun q => Nat.ble q last)) p.2
      else none
theorem sound {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (h3 : 3 ∉ P)
    (ha : m % 2 = 1) (ha3 : ¬ 3 ∣ m) (L : ℕ) (hL : 0 < L)
    (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → L ≤ q)
    (cutoff : Cutoff) (radix width : ℕ) (code : Code) (depth : ℕ)
    (hcutoff : ∀ choice {X Y : List ℕ} {N B last : ℕ}, St P X Y N →
      cutoff choice L depth X Y N B last = true →
      (∀ p ∈ P, p ∉ X → last < p) → False)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False) :
    ∀ fuel s X Y N t, St P X Y N → (∀ x ∈ X, x < N) →
      check cutoff radix width code L depth holes fuel s X Y N = some t → False := by
  intro fuel
  induction fuel with
  | zero =>
      intro s X Y N t h hX hc
      by_cases hh : hits holes X Y N = true
      · exact hholes X Y N (hits_sound hh) h
      · simp only [check, if_neg hh] at hc
        cases hc
  | succ fuel ih =>
      intro s X Y N t h hX hc
      by_cases hh : hits holes X Y N = true
      · exact hholes X Y N (hits_sound hh) h
      · let lo := floor X N
        let B := width * lo
        let p := decode code s
        let last := pick B (p.1 / radix)
          ((lo - 1) :: sortNat (E7N30.qs X Y lo B))
        have hl : St P X Y lo := raised_state C h
        have hc' :
            (if Nat.ble last B &&
                cutoff (p.1 % radix) L depth X Y lo B last then
              children (fun q u => check cutoff radix width code L depth holes fuel u (q :: X) Y (q + 1))
                (ordered X Y lo B last) p.2 else none) = some t := by
          simpa only [check, if_neg hh, ordered, lo, B, p, last] using hc
        by_cases hg : (Nat.ble last B &&
            cutoff (p.1 % radix) L depth X Y lo B last) = true
        · rw [if_pos hg] at hc'
          have hg' : last ≤ B ∧
              cutoff (p.1 % radix) L depth X Y lo B last = true := by
            simpa only [Bool.and_eq_true, Nat.ble_eq] using hg
          have hex : ∃ q ∈ P, q ∉ X ∧ q ≤ last := by
            by_contra hn
            apply hcutoff (p.1 % radix) hl hg'.2
            intro q hq hqX
            by_contra hqgt
            exact hn ⟨q,hq,hqX,by omega⟩
          obtain ⟨q,hq,hqX,hqlast⟩ := hex
          obtain ⟨r,hr⟩ := exists_next ⟨q,hq,hqX⟩
          have hrlast := (hr.2.2 q hq hqX).trans hqlast
          have hrc := next_candidate C hl hr (hrlast.trans hg'.1) hrlast
          obtain ⟨a,z,hz⟩ := children_sound _ _ _ hc' r (mem_ordered.mpr hrc)
          exact ih a (r :: X) Y (r + 1) z (next_incl h hr) (next_known_lt h hX hr) hz
        · rw [if_neg hg] at hc'
          cases hc'
theorem checkpoint_contradiction {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (h3 : 3 ∉ P) (ha : m % 2 = 1) (ha3 : ¬ 3 ∣ m) (L : ℕ) (hL : 0 < L)
    (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → L ≤ q)
    (cutoff : Cutoff) (radix width : ℕ) (code : Code) (depth fuel : ℕ)
    (hcutoff : ∀ choice {X Y : List ℕ} {N B last : ℕ}, St P X Y N →
      cutoff choice L depth X Y N B last = true →
      (∀ p ∈ P, p ∉ X → last < p) → False)
    (blocks : List ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    {X Y : List ℕ} {N : ℕ}
    (hc : (check cutoff radix width code L depth holes fuel (start blocks) X Y N).isSome = true)
    (h : St P X Y N) (hX : ∀ x ∈ X, x < N) : False := by
  cases he : check cutoff radix width code L depth holes fuel (start blocks) X Y N with
  | none => simp only [he, Option.isSome_none, Bool.false_eq_true] at hc
  | some t =>
      exact sound C h3 ha ha3 L hL hfloor cutoff radix width code depth hcutoff holes hholes
        fuel (start blocks) X Y N t h hX he
theorem root_contradiction {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (h3 : 3 ∉ P) (ha : m.Prime) (hao : m % 2 = 1)
    (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → 2 ^ 81 ≤ q)
    (Y : List ℕ) (hY : ∀ y ∈ Y, y ∉ P)
    (cutoff : Cutoff) (radix width : ℕ) (code : Code) (depth fuel : ℕ)
    (hcutoff : ∀ choice {X Y : List ℕ} {N B last : ℕ}, St P X Y N →
      cutoff choice (2 ^ 81) depth X Y N B last = true →
      (∀ p ∈ P, p ∉ X → last < p) → False)
    (blocks : List ℕ)
    (hc : (check cutoff radix width code (2 ^ 81) depth [] fuel (start blocks) [] Y 5).isSome = true) : False := by
  have ha3 : ¬ 3 ∣ m := by
    intro hd
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ha).mp hd
    have hh := C.hm
    omega
  have h : St P [] Y 5 := by
    refine ⟨by simp,by simp,hY,?_⟩
    intro p hp hp5
    have hpp := (C.hP p hp).1
    have hp2 := (C.hP p hp).2
    have hp3 : p ≠ 3 := fun he => h3 (he ▸ hp)
    interval_cases p <;> first | exact (hp2 rfl).elim | exact (hp3 rfl).elim | norm_num at hpp
  cases he : check cutoff radix width code (2 ^ 81) depth [] fuel (start blocks) [] Y 5 with
  | none => simp only [he, Option.isSome_none, Bool.false_eq_true] at hc
  | some t =>
      exact sound C h3 hao ha3 (2 ^ 81) (by decide) hfloor cutoff radix width code depth hcutoff [] (by simp)
        fuel (start blocks) [] Y 5 t h (by simp) he
end E7C11
namespace E7C5
open E7N0 (Ctx)
theorem quotient_mod_three {a t : ℕ} (ha : a % 6 = 5)
    (ht : 2 ^ a + 1 = 3 * t) : t % 3 = 2 := by
  have hpow := E7N31.pow_mod_period a 9 6 (by decide)
  have hmod : (2 ^ a + 1) % 9 = 6 := by
    rw [Nat.add_mod, hpow, ha]
    norm_num
  rw [ht] at hmod
  omega
theorem charged_prime {a : ℕ} (ha : a % 6 = 5) :
    ∃ s, s.Prime ∧ s ≠ 2 ∧ s ≠ 3 ∧ s % 3 = 2 ∧ s ∣ 2 ^ a + 1 := by
  have hao : a % 2 = 1 := by omega
  have hthree : 3 ∣ 2 ^ a + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, E7N31.pow_mod_period a 3 2 (by decide), hao]
    norm_num
  obtain ⟨t, ht⟩ := hthree
  obtain ⟨s, hs, hst, hsmod⟩ := E7N32.prime_two_mod_three t (quotient_mod_three ha ht)
  have hd : s ∣ 2 ^ a + 1 := by
    rw [ht]
    exact hst.mul_left 3
  have hs2 : s ≠ 2 := by
    intro he
    subst s
    have hp : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega : a ≠ 0)
    have hh := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hp] at hh
    norm_num at hh
  exact ⟨s, hs, hs2, by omega, hsmod, hd⟩
theorem context_seed {a : ℕ} {P : Finset ℕ} (C : Ctx P a)
    (ha : a % 6 = 5) :
    ∃ s ∈ P, s % 3 = 2 ∧ s ∣ 2 ^ a + 1 ∧
      (∀ p ∈ P, ¬ s ∣ p + 1) := by
  obtain ⟨s, hs, hs2, hs3, hsmod, hd⟩ := charged_prime ha
  obtain ⟨hsP, hblocked⟩ := E7N31.seed_member_and_blocked C hs hs2 hs3 hd
  exact ⟨s, hsP, hsmod, hd, hblocked⟩
theorem context_seed_with_floor {a L : ℕ} {P : Finset ℕ} (C : Ctx P a)
    (ha : a % 6 = 5) (hfloor : ∀ q ∈ P, q ∣ 2 ^ a + 1 → L ≤ q) :
    ∃ s ∈ P, s.Prime ∧ s % 3 = 2 ∧ s ∣ 2 ^ a + 1 ∧ L ≤ s ∧
      (∀ p ∈ P, ¬ s ∣ p + 1) := by
  obtain ⟨s, hsP, hsmod, hd, hblocked⟩ := context_seed C ha
  exact ⟨s, hsP, (C.hP s hsP).1, hsmod, hd, hfloor s hsP hd, hblocked⟩
end E7C5
namespace E7C9
variable [mode : E7C25]
include mode
open scoped BigOperators
open E7N15 E7N34
open E7N35 (A A_one_le A_nonneg A_anti charge_positive reserve_root reserve_outside)
def Reduction (total : ℚ) (R : Finset ℕ) (value : ℕ → ℚ) (b L : ℕ) : Prop :=
  0 < b ∧ ∃ T : Finset ℕ, T ⊆ R ∧
    (∑ q ∈ T, (q + 1).factorization 3 ≤ b - 1) ∧
      total ≤ A L * ∏ q ∈ T, value q
theorem seed_reduction {P K F : Finset ℕ} {b L : ℕ}
    (forest : PriorityForest P K F)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hKP : K ⊆ P)
    (hsquare : ∀ d, d.Prime → d ≠ 2 → d ≠ 3 → ∀ p ∈ P, ¬ d * d ∣ p + 1)
    (hopen : ∀ c ∈ K, (∀ x ∈ K, ¬ c ∣ x + 1) → c ∈ F)
    (bad : ℕ → List ℕ) (depth : ℕ)
    (hbad : ∀ r ∈ roots (P \ K) forest.parent,
      ∀ p ∈ P \ K, r < p → ∀ v ∈ bad r, ¬ v ∣ p + 1)
    (hbudget : ∑ q ∈ P \ K, (q + 1).factorization 3 ≤ b)
    (hL : 0 < L) (hsmall : ∀ c ∈ F, c < L)
    (hseed : ∃ s ∈ P, s % 3 = 2 ∧ L ≤ s ∧ (∀ p ∈ P, ¬ s ∣ p + 1)) :
    Reduction (∏ p ∈ P \ K, A p) (roots (P \ K) forest.parent)
      (fun q => E7C2.potential (bad q) depth q) b L := by
  classical
  let Q := P \ K
  let R := roots Q forest.parent
  let value := fun q => E7C2.potential (bad q) depth q
  have hRQ : R ⊆ Q := Finset.filter_subset _ _
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => (Finset.mem_sdiff.mp (hRQ hq)).1
  have hv : ∀ q ∈ R, (0 : ℚ) ≤ value q := by
    intro q hq
    exact (A_nonneg q).trans (E7C2.one_add_le
      (bad q) depth (hP q (hRP q hq)).1.two_le)
  have hprod0 : ∀ T : Finset ℕ, T ⊆ R → (0 : ℚ) ≤ ∏ q ∈ T, value q := by
    intro T hT
    exact Finset.prod_nonneg (fun q hq => hv q (hT hq))
  obtain ⟨s, hsP, hsmod, hsL, blocked⟩ := hseed
  have hsK : s ∉ K := by
    intro hsK
    have hsF := hopen s hsK (fun x hx => blocked x (hKP hx))
    have hh := hsmall s hsF
    omega
  have hsQ : s ∈ Q := Finset.mem_sdiff.mpr ⟨hsP, hsK⟩
  have hAs : A s ≤ A L := A_anti hL hsL
  have hscharge := charge_positive hsmod
  by_cases hsR : s ∈ R
  · obtain ⟨hbpos, hb⟩ := reserve_root hRQ hsR hscharge hbudget
    refine ⟨hbpos, R.erase s, Finset.erase_subset _ _, hb, ?_⟩
    have hsingle : (∏ p ∈ Q, A p) ≤ A s * ∏ q ∈ R.erase s, value q := by
      apply product_bound_except forest.descending hsR value (A s)
      · intro r hr
        exact certified_component_bound forest hP hsquare bad depth
          (Finset.mem_of_mem_erase hr) (hbad r (Finset.mem_of_mem_erase hr))
      · rw [seed_component_singleton forest.descending forest.divides hsR
          (fun p hp => blocked p (Finset.mem_sdiff.mp hp).1)]
        simp only [Finset.prod_singleton]
        exact le_rfl
      · exact A_nonneg s
    exact hsingle.trans (mul_le_mul_of_nonneg_right hAs
      (hprod0 _ (Finset.erase_subset _ _)))
  · obtain ⟨hbpos, hb⟩ := reserve_outside hRQ hsQ hsR hscharge hbudget
    refine ⟨hbpos, R, by intro q hq; exact hq, hb, ?_⟩
    have hfull : (∏ p ∈ Q, A p) ≤ ∏ q ∈ R, value q := by
      exact E7N25.product_bound forest hP hsquare bad depth hbad
    exact hfull.trans (by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (A_one_le L) (hprod0 R (by intro q hq; exact hq)))
end E7C9
namespace E7C7
variable [mode : E7C25]
include mode
open scoped BigOperators
open E7N0 E7N15
open E7N30 (qs mask prefixRatio lower prefixRatio_nonneg prefix_lower)
open E7N35 (A)
open E7C9
theorem context_reduction {P : Finset ℕ} {m L : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {lo B depth : ℕ} (h : St P X Y lo)
    (h3 : 3 ∉ P) (hB : 4 ≤ B)
    (hL : 0 < L)
    (hseed : ∃ s ∈ P, s % 3 = 2 ∧ L ≤ s ∧ (∀ p ∈ P, ¬ s ∣ p + 1))
    (hsmall : ∀ c ∈ opens X, c < L)
    (bound : ℚ)
    (hfinish : ∀ R : Finset ℕ,
      (∀ q ∈ R, q.Prime) →
      (∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ (opens X).toFinset) →
      (∀ q ∈ R, q ≤ B → q ∈ qs X Y lo B) →
      (∀ c ∈ (opens X).toFinset, ∀ p ∈ R, ∀ q ∈ R,
        c ∣ p + 1 → c ∣ q + 1 → p = q) →
      (∑ q ∈ R, (q + 1).factorization 3 ≤ ledgerLeft X) →
      Reduction (∏ p ∈ P \ X.toFinset, A p) R
        (fun q => E7C2.potential (mask X Y lo q) depth q)
        (ledgerLeft X) L →
      (∏ p ∈ P \ X.toFinset, A p) ≤ bound) :
    (∏ p ∈ P \ X.toFinset, A p) ≤ bound := by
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
    apply E7N27.prime_mem
      (fun c hc => (C.hP c (h.1 c (List.mem_filter.mp hc).1)).1)
      (C.hP q (hRP q hq)).1 (C.hP q (hRP q hq)).2
      (fun c hc hc2 hc3 hd => List.mem_toFinset.mp (hknown q hq c hc hc2 hc3 hd))
      (fun c hc hc2 hc3 => C.s6 c hc hc2 hc3 q (hRP q hq))
      (E7N29.remaining_budget C h (hRP q hq) (hRX q hq))
      (by by_contra hh; exact hRX q hq (h.2.2.2 q (hRP q hq) (by omega)))
      hqB (fun hqY => h.2.2.1 q hqY (hRP q hq))
  have hbad : ∀ r ∈ R, ∀ p ∈ P \ K, r < p →
      ∀ v ∈ mask X Y lo r, ¬ v ∣ p + 1 := by
    intro r hr p hp hrp
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hpX : p ∉ X := fun hpx => (Finset.mem_sdiff.mp hp).2 (List.mem_toFinset.mpr hpx)
    apply E7N19.bad_sound h.1 h.2.2.2 h.2.2.1 C.s1 C.s3
      (fun c hc hh => mem_opens hc hh)
    · intro hb q hq hqX
      have hh := E7N29.remaining_budget C h hq hqX
      simpa only [hb, zero_add, pow_one] using hh
    · intro q hq hqX hqj p hp hpX hqp
      exact E7N17.exhausted_endpoint C h hq hqX hp hpX
        (Nat.ne_of_lt hqp) (le_of_eq hqj.symm)
    · exact hRP r hr
    · exact hRX r hr
    · exact hpP
    · exact hpX
    · exact hrp
  have hFK : F ⊆ K := by
    intro c hc
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hc)).1
  have hbudget : ∑ q ∈ P \ K, (q + 1).factorization 3 ≤ ledgerLeft X := by
    apply E7N17.remaining_charge C h
    · intro q hq
      exact (Finset.mem_sdiff.mp hq).1
    · intro q hq hqX
      exact (Finset.mem_sdiff.mp hq).2 (List.mem_toFinset.mpr hqX)
  have hred := seed_reduction forest C.hP hKP C.s6 hopen
    (mask X Y lo) depth hbad hbudget hL
    (fun c hc => hsmall c (List.mem_toFinset.mp hc)) hseed
  apply hfinish R (fun q hq => (C.hP q (hRP q hq)).1) hknown hcover
  · intro c hc p hp q hq hcp hcq
    have hcX : c ∈ X := (List.mem_filter.mp (List.mem_toFinset.mp hc)).1
    have hcP := h.1 c hcX
    exact C.s3 c (C.hP c hcP).1 (C.hP c hcP).2
      (fun he => h3 (he ▸ hcP)) p (hRP p hp) q (hRP q hq) hcp hcq
  · exact E7N17.remaining_charge C h hRP hRX
  · exact hred
end E7C7
namespace E7C7
variable [mode : E7C25]
include mode
open scoped BigOperators
open E7N0 E7N15
open E7N30 (qs mask prefixRatio lower prefixRatio_nonneg prefix_lower)
open E7N35 (A)
open E7C9
theorem context_exclusion {P : Finset ℕ} {m L : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {lo B depth : ℕ} (h : St P X Y lo)
    (h3 : 3 ∉ P) (hB : 4 ≤ B) (hL : 0 < L)
    (hseed : ∃ s ∈ P, s % 3 = 2 ∧ L ≤ s ∧ (∀ p ∈ P, ¬ s ∣ p + 1))
    (hsmall : ∀ c ∈ opens X, c < L)
    (hfinish : ∀ R : Finset ℕ,
      (∀ q ∈ R, q.Prime) →
      (∀ q ∈ R, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c ∈ (opens X).toFinset) →
      (∀ q ∈ R, q ≤ B → q ∈ qs X Y lo B) →
      (∀ c ∈ (opens X).toFinset, ∀ p ∈ R, ∀ q ∈ R,
        c ∣ p + 1 → c ∣ q + 1 → p = q) →
      (∑ q ∈ R, (q + 1).factorization 3 ≤ ledgerLeft X) →
      Reduction (∏ p ∈ P \ X.toFinset, A p) R
        (fun q => E7C2.potential (mask X Y lo q) depth q)
        (ledgerLeft X) L → False) : False := by
  have hh := context_reduction (depth := depth) C h h3 hB hL hseed hsmall (-1)
    (fun R hp hk hc hu hb hr => (hfinish R hp hk hc hu hb hr).elim)
  have hn : (0 : ℚ) ≤ ∏ p ∈ P \ X.toFinset, A p :=
    Finset.prod_nonneg (fun p _ => E7N35.A_nonneg p)
  linarith
end E7C7
namespace E7C8
variable [mode : E7C25]
include mode
open scoped BigOperators
open E7N0
open E7N30 (qs mask prefixRatio lower prefixRatio_nonneg prefix_lower)
open E7N35 (A)
open E7C23 (caseCheck)
open E7C22 (certificate packed packedCheck)
open E7C20 (pureRatio)
def cutoffCheck (K L depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  let lo := max N (last + 1)
  let labels := opens X
  let F := labels.toFinset
  let options := qs X Y lo B
  let b := ledgerLeft X
  Nat.ble 4 B && labels.all (fun c => Nat.blt c L) &&
    options.all (fun q => Nat.ble 2 q) &&
    (if 0 < b then
      caseCheck K L (succProd X) X.prod labels F F (b - 1)
        options (mask X Y lo) depth B 1 1 else true)
theorem cutoff_sound {P : Finset ℕ} {m K L : ℕ} (C : Ctx P m)
    {depth : ℕ} {X Y : List ℕ} {N B last : ℕ} (h : St P X Y N)
    (hK : 0 < K) (h3 : 3 ∉ P) (hL : 0 < L)
    (hseed : ∃ s ∈ P, s % 3 = 2 ∧ L ≤ s ∧ (∀ p ∈ P, ¬ s ∣ p + 1))
    (hc : cutoffCheck K L depth X Y N B last = true)
    (hall : ∀ p ∈ P, p ∉ X → last < p) : False := by
  simp only [cutoffCheck, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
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
  apply E7C7.context_exclusion
    (depth := depth) C hlo h3 hc.1.1.1 hL hseed hc.1.1.2
  intro R hprime hknown hcover hunique hbudget hred
  obtain ⟨hb, T, hTR, htb, htotal⟩ := hred
  have hcase := hc.2
  rw [if_pos hb] at hcase
  have hchecked := E7C21.caseCheck_checked
    (mask X Y (max N (last + 1))) hcase
  have hr := E7C20.root_product_bound hK
    (mask X Y (max N (last + 1))) depth hc.1.1.1
    (E7N27.primes_nodup (opens X) Y (ledgerLeft X) (max N (last + 1)) B)
    hc.1.2 (fun q hq => hprime q (hTR hq))
    (fun q hq => hknown q (hTR hq))
    (fun q hq => hcover q (hTR hq))
    (fun c hc p hp q hq => hunique c hc p (hTR hp) q (hTR hq)) htb
    (fun q _ => Finset.filter_subset _ _)
    (certificate K (opens X) (opens X).toFinset (opens X).toFinset
      (ledgerLeft X - 1) (qs X Y (max N (last + 1)) B)
      (mask X Y (max N (last + 1))) depth B)
    hchecked
  have hu : (∏ p ∈ P \ X.toFinset, A p) ≤
      A L * (packed K (opens X) (opens X).toFinset (opens X).toFinset
        (ledgerLeft X - 1) (qs X Y (max N (last + 1)) B)
        (mask X Y (max N (last + 1))) depth B *
        pureRatio K (opens X).toFinset (qs X Y (max N (last + 1)) B)
          (mask X Y (max N (last + 1))) depth B) := by
    exact htotal.trans (mul_le_mul_of_nonneg_left hr (E7N35.A_nonneg L))
  have hPi : 0 < X.prod := List.prod_pos (fun p hp => (C.hP p (h.1 p hp)).1.pos)
  have hg := E7C21.caseCheck_gap
    (mask X Y (max N (last + 1))) hK hL hPi (by omega : 2 ≤ B)
    (by decide : 0 < (1 : ℕ)) hcase
  have hl := prefix_lower C h
  have hprod := mul_le_mul_of_nonneg_left hu (prefixRatio_nonneg X)
  apply (not_lt_of_ge (hl.trans hprod))
  simpa only [prefixRatio, Nat.cast_one, div_one, mul_one,
    mul_assoc, mul_comm, mul_left_comm] using hg
end E7C8
namespace E7C6
open E7N0 (Ctx St)
def zeroCheck (K L depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  letI : E7C25 := E7C16.zeroMode
  E7C8.cutoffCheck K L depth X Y N B last
def oneCheck (K L depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  letI : E7C25 := E7C16.oneMode
  E7C8.cutoffCheck K L depth X Y N B last
def chosen (K choice L depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  if choice = 0 then zeroCheck K L depth X Y N B last
  else oneCheck K L depth X Y N B last
theorem chosen_sound {P : Finset ℕ} {m K L : ℕ} (C : Ctx P m)
    (hK : 0 < K) (choice : ℕ) {depth : ℕ} {X Y : List ℕ} {N B last : ℕ} (h : St P X Y N)
    (ha : m % 6 = 5) (h3 : 3 ∉ P) (hL : 0 < L)
    (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → L ≤ q)
    (hc : chosen K choice L depth X Y N B last = true)
    (hall : ∀ p ∈ P, p ∉ X → last < p) : False := by
  obtain ⟨s, hsP, hsmod, hd, hblocked⟩ := E7C5.context_seed C ha
  have hseed : ∃ s ∈ P, s % 3 = 2 ∧ L ≤ s ∧ (∀ p ∈ P, ¬ s ∣ p + 1) :=
    ⟨s, hsP, hsmod, hfloor s hsP hd, hblocked⟩
  by_cases hz : choice = 0
  · simp only [chosen, if_pos hz] at hc
    letI : E7C25 := E7C16.zeroMode
    exact E7C8.cutoff_sound C h hK h3 hL hseed hc hall
  · simp only [chosen, if_neg hz] at hc
    letI : E7C25 := E7C16.oneMode
    exact E7C8.cutoff_sound C h hK h3 hL hseed hc hall
end E7C6
namespace E7C10
open E7N0 (Ctx St)
def chosen (K choice L depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  match choice with
  | 0 => E7C6.zeroCheck K L 0 X Y N B last
  | 1 => E7C6.zeroCheck K L 1 X Y N B last
  | 2 => E7C6.oneCheck K L 1 X Y N B last
  | 3 => E7C6.zeroCheck K L 3 X Y N B last
  | _ => E7C6.oneCheck K L 3 X Y N B last
theorem chosen_sound {P : Finset ℕ} {m K L : ℕ} (C : Ctx P m)
    (hK : 0 < K) (choice : ℕ) {depth : ℕ} {X Y : List ℕ} {N B last : ℕ} (h : St P X Y N)
    (ha : m % 6 = 5) (h3 : 3 ∉ P) (hL : 0 < L)
    (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → L ≤ q)
    (hc : chosen K choice L depth X Y N B last = true)
    (hall : ∀ p ∈ P, p ∉ X → last < p) : False := by
  rcases choice with _ | (_ | (_ | (_ | choice)))
  · exact E7C6.chosen_sound (depth := 0)
      C hK 0 h ha h3 hL hfloor hc hall
  · exact E7C6.chosen_sound (depth := 1)
      C hK 0 h ha h3 hL hfloor hc hall
  · exact E7C6.chosen_sound (depth := 1)
      C hK 1 h ha h3 hL hfloor hc hall
  · exact E7C6.chosen_sound (depth := 3)
      C hK 0 h ha h3 hL hfloor hc hall
  · exact E7C6.chosen_sound (depth := 3)
      C hK 1 h ha h3 hL hfloor hc hall
end E7C10
namespace E7C0
namespace SevenFrontier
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
theorem step_shape {y b : ℕ} {X : Finset ℕ}
    (px : ∀ x∈X, x.Prime) (n2 : 2∉X) (n3 : 3∉X) (even : 2∣y+1)
    (oddD : (y+1) / 2^((y+1).factorization 2) ∣ 3^b * ∏ x∈X,x) :
    ∃ k j : ℕ, 1≤k ∧ j≤b ∧
      y+1 = 2^k * 3^j * ∏ x∈X.filter (fun x => x∣y+1),x := by
  classical
  let k := (y+1).factorization 2
  let t := (y+1)/2^k
  have split : y+1 = 2^k*t := (Nat.ordProj_mul_ordCompl_eq_self (y+1) 2).symm
  have kp : 1≤k := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp even
  obtain ⟨d,e,hd,he,ht⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show t ∣ 3^b * ∏x∈X,x from oddD)
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  have eqy : y+1 = 2^k*3^j*e := by rw [split,ht,mul_assoc]
  have sq : Squarefree (∏x∈X,x) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
      (fun p hp => (px p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (px p hp) (px q hq)).mpr ne)
  have free : Squarefree e := sq.squarefree_of_dvd he
  have nx : (∏x∈X,x)≠0 := Finset.prod_ne_zero_iff.mpr (fun x hx => (px x hx).ne_zero)
  have sub := Nat.primeFactors_mono he nx
  rw [Nat.primeFactors_prod px] at sub
  have filt : X.filter (fun x => x∣y+1) = e.primeFactors := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,dy⟩ := mem_filter.mp hx
      have c2 := (Nat.coprime_primes (px x hx) Nat.prime_two).mpr (fun h => n2 (h ▸ hx))
      have c3 := (Nat.coprime_primes (px x hx) Nat.prime_three).mpr (fun h => n3 (h ▸ hx))
      rw [eqy] at dy
      exact Nat.mem_primeFactors.mpr ⟨px x hx,
        ((c2.pow_right k).mul_right (c3.pow_right j)).dvd_of_dvd_mul_left dy,free.ne_zero⟩
    · intro hx
      refine mem_filter.mpr ⟨sub hx,?_⟩
      rw [eqy]
      exact (Nat.dvd_of_mem_primeFactors hx).trans (dvd_mul_left _ _)
  refine ⟨k,j,kp,hj,?_⟩
  rw [filt,Nat.prod_primeFactors_of_squarefree free]
  exact eqy
end SevenFrontier
namespace SevenFrontier
open Finset
def oddShift (y : ℕ) := (y+1)/2^((y+1).factorization 2)
theorem least_has_no_child {P : Finset ℕ} {y : ℕ} (pr : ∀q∈P,q.Prime ∧ 3<q)
    (hy : y∈P) (least : ∀q∈P,y≤q) : ∀q∈P,¬q∣y+1 := by
  intro q hq d
  have y2 : y≠2 := by have := (pr y hy).2; omega
  have q2 : q≠2 := by have := (pr q hq).2; omega
  have t := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
    (pr q hq).1 q2 (pr y hy).1 y2 d
  have := least q hq
  have := (pr q hq).2
  omega
end SevenFrontier
namespace SevenFrontier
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
end SevenFrontier
namespace SevenFrontier
open Finset
theorem price_bound {S X : Finset ℕ} {c : ℕ} {rate : ℚ}
    {charge : ℕ → ℕ} {uses : ℕ → Finset ℕ} {weight price : ℕ → ℚ}
    (rate0 : 0≤rate) (price0 : ∀f∈X,0≤price f)
    (within : ∀y∈S,uses y⊆X)
    (unique : ∀f∈X,∀y∈S,∀z∈S,f∈uses y → f∈uses z → y=z)
    (total : (∑y∈S,charge y) ≤ c)
    (localBound : ∀y∈S,weight y ≤ (charge y:ℚ)*rate+∑f∈uses y,price f) :
    (∑y∈S,weight y) ≤ (c:ℚ)*rate+∑f∈X,price f := by
  classical
  have rows (y) (hy:y∈S) : (∑f∈uses y,price f) =
      ∑f∈X,if f∈uses y then price f else 0 := by
    rw [←Finset.sum_filter]
    congr 1
    ext f
    simp only [mem_filter]
    exact ⟨fun h => ⟨within y hy h,h⟩,fun h => h.2⟩
  have cols (f) (hf:f∈X) : (∑y∈S,if f∈uses y then price f else 0) ≤ price f := by
    rw [←Finset.sum_filter]
    have card : (S.filter (fun y => f∈uses y)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun y hy z hz =>
        unique f hf y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
          (mem_filter.mp hy).2 (mem_filter.mp hz).2)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card) (price0 f hf)).trans_eq (one_mul _)
  have endpoints : (∑y∈S,∑f∈uses y,price f) ≤ ∑f∈X,price f := by
    simp_rw [Finset.sum_congr rfl rows, Finset.sum_comm (s:=S) (t:=X)]
    exact Finset.sum_le_sum cols
  have numeric : (∑y∈S,(charge y:ℚ)) ≤ (c:ℚ) := by exact_mod_cast total
  calc
    (∑y∈S,weight y) ≤ ∑y∈S,((charge y:ℚ)*rate+∑f∈uses y,price f) :=
      Finset.sum_le_sum localBound
    _ ≤ (c:ℚ)*rate+∑f∈X,price f := by
      rw [Finset.sum_add_distrib,←Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right numeric rate0) endpoints
end SevenFrontier
namespace SevenFrontier
open Finset
theorem allocation {S X : Finset ℕ} {c : ℕ} {u : ℕ → ℕ}
    (nonzero : ∀q∈S,u q≠0)
    (prime : ∀f∈X,f.Prime) (no3 : 3∉X)
    (mass : (∏q∈S,u q) ∣ 3^c*(∏f∈X,f)) :
    (∑q∈S,(u q).factorization 3) ≤ c ∧
    ∀f∈X,∀q∈S,∀r∈S,f∣u q → f∣u r → q=r := by
  classical
  have xNZ : (∏f∈X,f) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun f hf => (prime f hf).ne_zero)
  have uNZ : (∏q∈S,u q) ≠ 0 := Finset.prod_ne_zero_iff.mpr nonzero
  have cNZ : (3:ℕ)^c ≠ 0 := by positivity
  have bounded := (Nat.factorization_le_iff_dvd uNZ (Nat.mul_ne_zero cNZ xNZ)).mpr mass
  have cop3 : ¬3∣∏f∈X,f := by
    intro d
    obtain ⟨f,hf,df⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp d
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime f hf)).mp df
    exact no3 (eq ▸ hf)
  constructor
  · have b := bounded 3
    rw [Nat.factorization_prod_apply nonzero,Nat.factorization_mul cNZ xNZ,
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd cop3] at b
    simpa [Nat.factorization_pow, Nat.prime_three.factorization_self] using b
  · have sq : Squarefree (∏f∈X,f) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
        (fun p hp => (prime p hp).squarefree)
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr ne)
    intro f hf q hq r hr dq dr
    by_contra diff
    have sub : ({q,r}:Finset ℕ)⊆S := by simp [insert_subset_iff,hq,hr]
    have both : f*f ∣ ∏y∈S,u y := by
      have d := Finset.prod_dvd_prod_of_subset _ _ u sub
      rw [Finset.prod_pair diff] at d
      exact (Nat.mul_dvd_mul dq dr).trans d
    have c3 := ((Nat.coprime_primes (prime f hf) Nat.prime_three).mpr (fun e=>no3 (e ▸ hf))).pow_right c
    have repeatD := (c3.mul_left c3).dvd_of_dvd_mul_left (both.trans mass)
    exact (Nat.squarefree_iff_prime_squarefree.mp sq f (prime f hf)) repeatD
end SevenFrontier
namespace SevenSearch
def powMod (b e m : Nat) : Nat :=
  if e = 0 then 1%m else
    let h := powMod b (e/2) m
    let t := (h*h)%m
    if e%2 == 1 then (t*b)%m else t
termination_by e
def possiblePrime (p : Nat) : Bool := Id.run do
  if p ≤ 1 then return false
  for t in [2,3,5,7,11,13,17,19,23,29,31] do
    if p%t == 0 then return p == t
  return [2,3,5,7,11].all (fun t => powMod t p p == t%p)
theorem powMod_correct (b e m : ℕ) : powMod b e m = b^e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powMod]
    split
    · rename_i h
      simp [h]
    · rename_i ne
      have small : e/2<e := by omega
      rw [ih _ small]
      by_cases parity : e%2=1
      · simp only [parity,beq_self_eq_true,ite_true]
        have ex : e = e/2+e/2+1 := by omega
        conv_rhs => rw [ex,pow_succ,pow_add]
        simp only [Nat.mul_mod_mod,Nat.mod_mul_mod]
      · have ex : e=e/2+e/2 := by omega
        have eq : (e%2==1)=false := by simpa using parity
        simp only [eq,Bool.false_eq_true,ite_false]
        conv_rhs => rw [ex,pow_add]
        simp only [Nat.mul_mod_mod,Nat.mod_mul_mod]
theorem fermat_necessary {p : ℕ} (hp : p.Prime) (b : ℕ) :
    powMod b p p = b % p := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [powMod_correct]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact ZMod.pow_card _
set_option maxHeartbeats 1000000 in
theorem prime_passes {p : ℕ} (hp : p.Prime) : possiblePrime p = true := by
  have big : ¬p≤1 := by have := hp.two_le; omega
  have test (b : ℕ) : (powMod b p p == b%p)=true := by simp [fermat_necessary hp]
  have trial (t : ℕ) (ht:t.Prime) (d : p%t=0) : (p==t)=true := by
    have h := (Nat.prime_dvd_prime_iff_eq ht hp).mp (Nat.dvd_of_mod_eq_zero d)
    simp [h]
  by_cases tiny : p≤31
  · interval_cases p <;> first | decide +kernel | norm_num at hp
  have nd (t : ℕ) (ht : t.Prime) (lt : t≤31) : p%t≠0 := by
    intro dv
    have e := (Nat.prime_dvd_prime_iff_eq ht hp).mp (Nat.dvd_of_mod_eq_zero dv)
    omega
  have v2 := nd 2 (by norm_num) (by decide)
  have v3 := nd 3 (by norm_num) (by decide)
  have v5 := nd 5 (by norm_num) (by decide)
  have v7 := nd 7 (by norm_num) (by decide)
  have v11 := nd 11 (by norm_num) (by decide)
  have v13 := nd 13 (by norm_num) (by decide)
  have v17 := nd 17 (by norm_num) (by decide)
  have v19 := nd 19 (by norm_num) (by decide)
  have v23 := nd 23 (by norm_num) (by decide)
  have v29 := nd 29 (by norm_num) (by decide)
  have v31 := nd 31 (by norm_num) (by decide)
  simp [possiblePrime,big,List.forIn_cons,List.forIn_nil,test,v2,v3,v5,v7,v11,v13,v17,v19,v23,v29,v31]
end SevenSearch
namespace SevenFrontier
open Finset
theorem terminal_spends {y c : ℕ} {X : Finset ℕ}
    (px : ∀f∈X,f.Prime) (nonM : ¬∃ k : ℕ,y+1=2^k)
    (ledger : oddShift y ∣ 3^c*(∏f∈X,f)) :
    1≤(oddShift y).factorization 3 ∨ ∃f∈X,f∣oddShift y := by
  have nz : oddShift y≠0 := fun eq => (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))
    (by change 2∣oddShift y; rw [eq]; exact dvd_zero _)
  have ne : oddShift y≠1 := by
    intro eq
    apply nonM
    refine ⟨(y+1).factorization 2,?_⟩
    have h := Nat.ordProj_mul_ordCompl_eq_self (y+1) 2
    change 2^((y+1).factorization 2)*oddShift y = y+1 at h
    simpa [eq] using h.symm
  let f := (oddShift y).minFac
  have pf := Nat.minFac_prime ne
  have fd : f∣oddShift y := Nat.minFac_dvd _
  rcases pf.dvd_mul.mp (fd.trans ledger) with d|d
  · have eq : f=3 := (Nat.prime_dvd_prime_iff_eq pf Nat.prime_three).mp (pf.dvd_of_dvd_pow d)
    exact Or.inl (Nat.prime_three.factorization_pos_of_dvd nz (eq ▸ fd))
  · obtain ⟨g,hg,dg⟩ := (pf.prime.dvd_finsetProd_iff _).mp d
    have eq : f=g := (Nat.prime_dvd_prime_iff_eq pf (px g hg)).mp dg
    exact Or.inr ⟨f,eq ▸ hg,fd⟩
end SevenFrontier
namespace SevenComponents
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
set_option maxHeartbeats 2000000 in
theorem stripped {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven:n.factorization 3=7) :
    let a:=padicValNat 2 n
    ∃P : Finset ℕ,(∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) ∧
      (2^a+1)*256*(∏p∈P,(p+1))=2^(a+1)*243*(∏p∈P,p) := by
  classical
  dsimp only
  rw [←Nat.factorization_def n Nat.prime_two]
  let a:=n.factorization 2
  have nn := perfect.2.ne'
  have simple : ∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr r2 r3
    have p := Nat.prime_of_mem_primeFactors hr
    have positive := p.factorization_pos_of_dvd nn (Nat.dvd_of_mem_primeFactors hr)
    have less : ¬2≤n.factorization r := fun g => r3 ((kernel r).mp
      ⟨p,r2,(p.pow_dvd_iff_le_factorization nn).mpr g⟩)
    omega
  have h3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos (p:=3) (n:=n) (by omega),nn⟩
  let Q := (n.primeFactors.erase 2).filter (fun r => ¬r∈({3}:Finset ℕ))
  obtain ⟨hp,E⟩ := kernel_balance_one perfect h3 (by decide) simple
  rw [seven] at E
  change (2^a+1)*(1+3^7)*(∏p∈Q,(p+1))=2^(a+1)*3^7*∏p∈Q,p at E
  have F := facts hp (prime_dvd_three_pow (e:=7)) E
  have down {p q : ℕ} (pP:p∈Q) (pq:q.Prime) (n2:q≠2) (n3:q≠3) (d:q∣p+1) : q∈Q :=
    F.1 q pq n2 (by simpa using n3) p pP d
  have p547 : 547∈Q := F.2.2.2.2.2.2.1 547 (by norm_num) (by decide) (by decide) (by decide)
  have p137 := down (q:=137) p547 (by norm_num) (by decide) (by decide) (by decide)
  have p23 := down (q:=23) p137 (by norm_num) (by decide) (by decide) (by decide)
  let I : Finset ℕ := {23,137,547}
  let P := Q \ I
  have sub : I ⊆ Q := by simp [I,insert_subset_iff,p547,p137,p23]
  have balance : (2^a+1)*256*(∏q∈P,(q+1)) = 2^(a+1)*243*∏q∈P,q := by
    rw [←prod_sdiff (f:=fun p : ℕ => p+1) sub,←prod_sdiff (f:=fun p : ℕ => p) sub] at E
    change (2^a+1)*(1+3^7)*((∏q∈P,(q+1))*(∏q∈I,(q+1))) =
      2^(a+1)*3^7*((∏q∈P,q)*(∏q∈I,q)) at E
    have va : (∏q∈I,(q+1))=1814976 := by decide +kernel
    have vb : (∏q∈I,q)=1723597 := by decide +kernel
    rw [va,vb] at E
    apply Nat.eq_of_mul_eq_mul_left (n:=15512373) (by decide)
    linear_combination E
  refine ⟨P,?_,balance⟩
  intro p h
  obtain ⟨hQ,hI⟩ := mem_sdiff.mp h
  have pr := hp p hQ
  have pg := pr.1.two_le
  have p3 : p≠3 := by simpa using (mem_filter.mp hQ).2
  exact ⟨pr.1,by omega,hI⟩
end SevenComponents
namespace SevenComponents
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
end SevenComponents
namespace SevenComponents
open Finset SevenFrontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
theorem comp_budget {F m c D : ℕ} {P X T : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q)
    (E : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (sub : T⊆P) (term : ∀y∈T,∀q∈P,¬q∣y+1) : (∏y∈T,oddShift y)∣3^c*(∏f∈X,f) := by
  let v := ∏y∈T,oddShift y
  have divshift (y : ℕ) : oddShift y ∣ y+1 := Nat.ordCompl_dvd _ _
  have h : v ∣ ∏q∈P,(q+1) :=
    (Finset.prod_dvd_prod_of_dvd oddShift (fun q => q+1) (fun i _ => divshift i)).trans
      (Finset.prod_dvd_prod_of_subset _ _ (fun q => q+1) sub)
  have d := h.trans (dvd_mul_left (∏q∈P,(q+1)) (F*D))
  rw [E] at d
  have cop2 : v.Coprime 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro y _
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))).symm
  have copq (q) (hq:q∈P) : v.Coprime q := by
    apply Nat.coprime_prod_left_iff.mpr
    intro y hy
    exact (((pr q hq).1.coprime_iff_not_dvd).mpr
      (fun d=>term y hy q hq (d.trans (divshift y)))).symm
  exact (cop2.pow_right m).dvd_of_dvd_mul_left ((Nat.coprime_prod_right_iff.mpr copq).dvd_of_dvd_mul_right d)
theorem component_step {F m c D p k j : ℕ} {P X U : Finset ℕ}
    (hp : p∈P) (newp : p∉X) (sub : U⊆X) (budget : j≤c)
    (pos : ∀q∈X,0<q) (shape : p+1=2^k*3^j*(∏q∈U,q))
    (E : F*D*(∏q∈P,(q+1)) = 2^m*(3^c*(∏f∈X,f))*(∏q∈P,q)) :
    let X' := insert p (X \ U)
    F*(D*2^k)*(∏q∈P.erase p,(q+1)) =
      2^m*(3^(c-j)*(∏f∈X',f))*(∏q∈P.erase p,q) := by
  classical
  intro X'
  have fresh : p∉X \ U := fun h => newp (Finset.mem_sdiff.mp h).1
  have prodX : (∏f∈X',f)=p*∏f∈X \ U,f := Finset.prod_insert fresh
  have expo : 3^c = 3^j*3^(c-j) := by
    rw [←pow_add]; congr 1; omega
  rw [←Finset.mul_prod_erase P (fun q=>q+1) hp,←Finset.mul_prod_erase P (fun q=>q) hp,
      shape,expo,←Finset.prod_sdiff (f:=fun q=>q) sub] at E
  have denpos : 0 < 3^j * (∏q∈U,q) := Nat.mul_pos (by positivity)
    (Finset.prod_pos (fun q h => pos q (sub h)))
  rw [prodX]
  apply Nat.eq_of_mul_eq_mul_left denpos
  linear_combination E
theorem component_coordinates {F m c D y H : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (balance : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (hy : y∈P) (terminal : ∀q∈P,¬q∣y+1) (small : y≤H) :
    let j := (oddShift y).factorization 3
    let U := X.filter (fun f=>f∣oddShift y)
    ∃ k : ℕ,1≤k ∧ k≤(H+1).log2 ∧ j≤c ∧ U∈X.powerset ∧
      y+1=2^k*3^j*(∏f∈U,f) := by
  classical
  dsimp only
  have sub : ({y}:Finset ℕ)⊆P := singleton_subset_iff.mpr hy
  have mass := comp_budget pr balance sub (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have rd : oddShift y ∣ 3^c*(∏f∈X,f) := by simpa using mass
  have op := (pr y hy).1.odd_of_ne_two (by have := (pr y hy).2; omega)
  have even : 2∣y+1 := by obtain ⟨t,ht⟩ := op; omega
  obtain ⟨k,j,kpos,jbound,shape⟩ := step_shape px x2 x3 even rd
  let U := X.filter (fun f=>f∣y+1)
  have form : y+1=2^k*(3^j*(∏f∈U,f)) := by simpa [U,mul_assoc] using shape
  have noPower (t) (ht:t.Prime) (missing:t∉X) : ¬t∣∏f∈U,f := by
    intro d
    obtain ⟨f,hf,df⟩ := (ht.prime.dvd_finsetProd_iff _).mp d
    have fx := (mem_filter.mp hf).1
    exact missing (((Nat.prime_dvd_prime_iff_eq ht (px f fx)).mp df) ▸ fx)
  have odd : ¬2∣3^j*(∏f∈U,f) := fun d => (Nat.prime_two.dvd_mul.mp d).elim
    (fun h => (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow h)) (noPower 2 Nat.prime_two x2)
  have om : oddShift y = 3^j*(∏f∈U,f) := by
    unfold oddShift
    rw [form]
    exact Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two odd
  have unz : (∏f∈U,f)≠0 := prod_ne_zero_iff.mpr (fun f hf => (px f (mem_filter.mp hf).1).ne_zero)
  have jm : (oddShift y).factorization 3=j := by
    rw [om,Nat.factorization_mul (by positivity) unz,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (noPower 3 Nat.prime_three x3)]
    simp [Nat.factorization_pow,Nat.prime_three.factorization_self]
  have um : X.filter (fun f=>f∣oddShift y) = U := by
    ext f
    simp only [U,mem_filter]
    constructor
    · rintro ⟨fx,fd⟩
      exact ⟨fx,fd.trans (Nat.ordCompl_dvd _ _)⟩
    · rintro ⟨fx,fd⟩
      have cp : f.Coprime 2 := (Nat.coprime_primes (px f fx) Nat.prime_two).mpr (fun e=>x2 (e ▸ fx))
      rw [form] at fd
      exact ⟨fx,om ▸ (cp.pow_right k).dvd_of_dvd_mul_left fd⟩
  have posR : 0<3^j*(∏f∈U,f) := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero unz)
  have l : 2^k≤H+1 := (Nat.le_mul_of_pos_right _ posR).trans (form ▸ (by omega : y+1≤H+1))
  rw [jm,um]
  exact ⟨k,kpos,(Nat.le_log2 (by omega)).mpr l,jbound,mem_powerset.mpr (filter_subset _ _),
    by simpa [mul_assoc] using form⟩
theorem component_price {F m c D lo H y : ℕ} {P X : Finset ℕ}
    {rate cut : ℚ} {price : ℕ→ℚ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (balance : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (cut0 : 0≤cut) (cr : cut≤rate) (cp : ∀f∈X,cut≤price f)
    (tail : ∀q:ℕ,H<q → 2/((q:ℚ)-1)≤cut)
    (finite : ∀ k : Fin ((H+1).log2+1),∀j : Fin (c+1),∀U∈X.powerset,
      let q := 2^(k:ℕ)*3^(j:ℕ)*(∏f∈U,f)-1
      1≤(k:ℕ) → lo≤q → q≤H → q.Prime → (j:ℕ)≠0 ∨ U.Nonempty →
        2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate + ∑f∈U,price f)
    (hy : y∈P) (terminal : ∀q∈P,¬q∣y+1)
    (nonM : ¬∃k:ℕ,y+1=2^k) (floorY : lo≤y) :
    2/((y:ℚ)-1) ≤ ((oddShift y).factorization 3:ℚ)*rate +
      ∑f∈X.filter (fun f=>f∣oddShift y),price f := by
  classical
  let U := X.filter (fun f=>f∣oddShift y)
  let j := (oddShift y).factorization 3
  have st : ({y}:Finset ℕ)⊆P := singleton_subset_iff.mpr hy
  have ledger := comp_budget pr balance st (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have used := terminal_spends px nonM (by simpa using ledger)
  by_cases small : y≤H
  · obtain ⟨k,kg,kH,jc,us,sh⟩ := component_coordinates pr px x2 x3 balance hy terminal small
    have z : 2^k*3^j*(∏f∈U,f)-1=y := by change y+1=2^k*3^j*(∏f∈U,f) at sh; omega
    have check := finite ⟨k,by omega⟩ ⟨j,Nat.lt_succ_of_le jc⟩ U us
    dsimp only at check
    rw [z] at check
    apply check kg floorY small (pr y hy).1
    rcases used with h|⟨f,hf,d⟩
    · exact Or.inl (Nat.ne_of_gt h)
    · exact Or.inr ⟨f,mem_filter.mpr ⟨hf,d⟩⟩
  · have r0 := cut0.trans cr
    have prices (f) (hf:f∈U) : 0≤price f := cut0.trans (cp f (mem_filter.mp hf).1)
    have sum0 : 0≤∑f∈U,price f := sum_nonneg prices
    apply (tail y (by omega)).trans
    rcases used with h|⟨f,hf,df⟩
    · have hj : (1:ℚ)≤(j:ℚ) := by exact_mod_cast h
      have large := mul_le_mul_of_nonneg_right hj r0
      change cut ≤ (j:ℚ)*rate+∑f∈U,price f
      linarith
    · have hfU : f∈U := mem_filter.mpr ⟨hf,df⟩
      have large := Finset.single_le_sum prices hfU
      have jpos : 0≤(j:ℚ)*rate := mul_nonneg (by positivity) r0
      change cut ≤ (j:ℚ)*rate+∑f∈U,price f
      linarith [cp f hf]
theorem component_gap {F m D c : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime)
    (apart : ∀q∈P,q∉X)
    (E : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (closeF : (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m)
    (below : (D:ℚ)/(3^c*(∏f∈X,f):ℕ) ≤ 1) :
    ∃ L : Finset ℕ, L⊆P ∧ (∀q∈L,∀r∈P,¬r∣q+1) ∧
      1-(D:ℚ)/(3^c*(∏f∈X,f):ℕ)-2/(2:ℚ)^100 ≤ ∑q∈L,2/((q:ℚ)-1) := by
  let K := 3^c*(∏f∈X,f)
  let N := insert 2 (insert 3 X)
  have kn : 0<K := Nat.mul_pos (by positivity) (prod_pos fun f hf=>(px f hf).pos)
  have kq : (0:ℚ)<K := by exact_mod_cast kn
  have pw : (0:ℚ)<(2:ℚ)^m := by positivity
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1,by have := (pr q hq).2; omega⟩
  have kpr (p : ℕ) (hp:p.Prime) (dvd:p∣2^m*K) : p∈N := by
    rcases hp.dvd_mul.mp dvd with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow d)))
    apply mem_insert_of_mem
    rcases hp.dvd_mul.mp d with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow d)))
    · obtain ⟨f,hf,df⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
      exact mem_insert_of_mem (((Nat.prime_dvd_prime_iff_eq hp (px f hf)).mp df) ▸ hf)
  have doubling : (2^0+1)*(F*D)*(∏q∈P,(q+1))=2^(0+1)*(2^m*K)*(∏q∈P,q) := by
    change F*D*(∏q∈P,(q+1))=2^m*K*(∏q∈P,q) at E
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) E
  let weight := fun q:ℕ=>((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨L,lp,leaf,lower⟩ := master_gen (m:=0) pp kpr (Nat.mul_pos (by positivity) kn) doubling weight
    (fun q hq=>⟨one_add_le_B (pr q hq).1.two_le, le_rfl⟩) (fun _ _ _ _ _ _ bad=> (bad rfl).elim)
  refine ⟨L,lp,?_,?_⟩
  · intro q hq r hr d
    have rh := leaf q hq r (pp r hr).1 (pp r hr).2 d
    rcases mem_insert.mp rh with e|h
    · exact (pp r hr).2 e
    · rcases mem_insert.mp h with e|h
      · have := (pr r hr).2; omega
      · exact apart r hr h
  have hw q (hq:q∈L) : 1 ≤ weight q := by
    have v := one_add_le_B (pr q (lp hq)).1.two_le
    dsimp [weight]; linarith [show 0≤1/(q:ℚ) by positivity]
  let x := ((F:ℚ)*D)/((2:ℚ)^m*K)
  have xx : 0≤x := by dsimp [x]; positivity
  have chain : 1 ≤ x*(∏q∈L,weight q) := by
    push_cast at lower
    norm_num at lower
    dsimp [x]; linarith only [lower]
  have sumB := gap_of_prod hw xx chain
  have rate : x ≤ (D:ℚ)/K+2/(2:ℚ)^100 := by
    change (D:ℚ)/K ≤ 1 at below
    have err := mul_le_mul_of_nonneg_left below (by norm_num : 0≤2/(2:ℚ)^100)
    have fbound := (div_le_iff₀ pw).mpr closeF
    calc x = ((F:ℚ)/(2:ℚ)^m)*((D:ℚ)/K) := by dsimp [x]; ring
         _ ≤ (1+2/(2:ℚ)^100)*((D:ℚ)/K) := mul_le_mul_of_nonneg_right fbound (by positivity)
         _ ≤ _ := by linarith only [err]
  have sumEq : (∑q∈L,(weight q-1)) = ∑q∈L,2/((q:ℚ)-1) := by
    apply sum_congr rfl
    intro q hq
    have gt : (3:ℚ)<q := by exact_mod_cast (pr q (lp hq)).2
    dsimp [weight]; field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  rw [sumEq] at sumB
  change 1-(D:ℚ)/K-2/(2:ℚ)^100≤_
  linarith
end SevenComponents
namespace SevenComponents
open Finset SevenFrontier
structure Key where
  b : ℕ
  c : ℕ
  D : ℕ
  X : Finset ℕ
  deriving DecidableEq
structure Realizes (t : Key) where
  F : ℕ
  m : ℕ
  P : Finset ℕ
  source_pos : 0<F
  lo : (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F
  hi : (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m
  pr : ∀q∈P,q.Prime ∧ 3<q ∧ t.b<q ∧ q∉({23,137,547}:Finset ℕ)
  ends : ∀f∈t.X,f.Prime ∧ 3<f ∧ f≤t.b
  balance : F*t.D*(∏q∈P,(q+1))=2^m*(3^t.c*(∏f∈t.X,f))*(∏q∈P,q)
abbrev Impossible (t : Key) := Realizes t → False
def shape (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
def child (t : Key) (k j : ℕ) (U : Finset ℕ) : Key :=
  let y:=shape k j U
  ⟨y,t.c-j,t.D*2^k,insert y (t.X \ U)⟩
def sameKey (s t : Key) : Bool :=
  s.b == t.b && s.c == t.c && s.D == t.D && decide (s.X=t.X)
theorem sameKey_iff {s t : Key} : sameKey s t=true ↔ s=t := by
  cases s; cases t
  simp [sameKey,and_assoc]
theorem abundant (t : Key) (num : (1+1/(2:ℚ)^100)*(3^t.c*(∏f∈t.X,f):ℕ)<t.D) : Impossible t := by
  intro r
  let K:=3^t.c*(∏f∈t.X,f)
  have pp : 0<∏q∈r.P,q := prod_pos (fun q h=>(r.pr q h).1.pos)
  have lifts : (∏q∈r.P,q)≤∏q∈r.P,(q+1) := prod_le_prod' (fun _ _ => Nat.le_succ _)
  have h : r.F*t.D≤2^r.m*K := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ lifts).trans_eq r.balance) pp
  have hq : (r.F:ℚ)*t.D≤(2:ℚ)^r.m*K := by exact_mod_cast h
  have upper := mul_le_mul_of_nonneg_right r.lo (show (0:ℚ)≤K by positivity)
  have pos : (0:ℚ)<r.F := by exact_mod_cast r.source_pos
  change (1+1/(2:ℚ)^100)*(K:ℚ)<t.D at num
  nlinarith only [hq,upper,mul_pos pos (sub_pos.mpr num)]
structure Data where
  z : ℕ
  H : ℕ
  e : ℕ
  rate : ℚ
  cost : ℕ→ℚ
def PriceOK (t : Key) (h : Data) : Prop :=
  2≤h.H ∧ 2≤h.e ∧ (t.D:ℚ)/(3^t.c*(∏f∈t.X,f):ℕ)≤1 ∧
  2/((h.H:ℚ)-1)≤h.rate ∧ (∀f∈t.X,2/((h.H:ℚ)-1)≤h.cost f) ∧
  (∀k : Fin h.e,let q:=2^k.val-1; q<h.z ∨ q∈({23,137,547}:Finset ℕ) ∨ SevenSearch.possiblePrime q=false) ∧
  8/(3*((2:ℚ)^h.e-2))+((t.c:ℚ)*h.rate+∑f∈t.X,h.cost f)<
   1-(t.D:ℚ)/(3^t.c*(∏f∈t.X,f):ℕ)-2/(2:ℚ)^100
def Table (t : Key) (h : Data) : Prop :=
  ∀k : Fin ((h.H+1).log2+1), ∀j : Fin (t.c+1), ∀U∈t.X.powerset,
    let q:=shape k j U
    1≤k.val → h.z≤q → q≤h.H → j.val≠0 ∨ U.Nonempty →
    (2/((q:ℚ)-1) ≤ (j.val:ℚ)*h.rate+∑f∈U,h.cost f) ∨ SevenSearch.possiblePrime q=false
def Edges (t : Key) (z : ℕ) (kids : List Key) : Prop :=
  ∀k : Fin ((z+1).log2+1),∀j : Fin (t.c+1),∀U∈t.X.powerset,
    let y:=shape k j U
    1≤k.val → t.b<y → y<z → y∉({23,137,547}:Finset ℕ) →
    kids.any (sameKey (child t k j U))=true ∨ SevenSearch.possiblePrime y=false
set_option synthInstance.maxSize 1024 in
instance (t : Key) (h : Data) : Decidable (PriceOK t h) := by unfold PriceOK; infer_instance
instance (t : Key) (h : Data) : Decidable (Table t h) := by unfold Table; infer_instance
instance (t : Key) (z : ℕ) (xs : List Key) : Decidable (Edges t z xs) := by unfold Edges; infer_instance
theorem price_cut {t : Key} {h : Data} (ok : PriceOK t h) (table : Table t h)
    (r : Realizes t) (allBig : ∀q∈r.P,h.z≤q) : False := by
  classical
  obtain ⟨Hmin,he,below,cr,cp,mt,close⟩:=ok
  have pr (q) (hq:q∈r.P) := And.intro (r.pr q hq).1 (r.pr q hq).2.1
  have px (f) (hf:f∈t.X) := (r.ends f hf).1
  have x2 : 2∉t.X := fun h=> (by decide : ¬3<2) (r.ends 2 h).2.1
  have x3 : 3∉t.X := fun h=> (lt_irrefl _) (r.ends 3 h).2.1
  have apart (q) (hq:q∈r.P) (xin:q∈t.X) := (Nat.not_le_of_lt (r.pr q hq).2.2.1) (r.ends q xin).2.2
  obtain ⟨L,sub,term,gap⟩ := component_gap pr px apart r.balance r.hi below
  have pos : 0<(h.H:ℚ)-1 := by
    have : (2:ℚ)≤h.H := by exact_mod_cast Hmin
    linarith
  have cb : 0≤2/((h.H:ℚ)-1) := by positivity
  have cover (y) (hy:y∈r.P) (trm:∀q∈r.P,¬q∣y+1) (nm : ¬∃k:ℕ,y+1=2^k) :
      2/((y:ℚ)-1) ≤ ((oddShift y).factorization 3:ℚ)*h.rate+∑f∈t.X.filter (fun f=>f∣oddShift y),h.cost f := by
    apply component_price (H:=h.H) pr px x2 x3 r.balance cb cr cp _ _ hy trm nm (allBig y hy)
    · intro q hq
      have qt : (h.H:ℚ)<q := by exact_mod_cast hq
      rw [div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) pos]; linarith
    · intro k j U hu
      dsimp only
      intro kp lo hi prime used
      rcases table k j U hu kp lo hi used with good|bad
      · exact good
      · exact False.elim (Bool.noConfusion (bad.symm.trans (SevenSearch.prime_passes prime)))
  have expFloor (q) (hq:q∈r.P) (k:ℕ) (eq:q+1=2^k) : h.e≤k := by
    by_contra! less
    have test := mt ⟨k,less⟩
    dsimp only at test
    rw [show 2^k-1=q by omega] at test
    rcases test with a|a|a
    · exact (Nat.not_lt_of_ge (allBig q hq)) a
    · exact (r.pr q hq).2.2.2 a
    · exact Bool.noConfusion (a.symm.trans (SevenSearch.prime_passes (pr q hq).1))
  let M := L.filter (fun q=>∃k:ℕ,q+1=2^k)
  let T := L.filter (fun q=>¬∃k:ℕ,q+1=2^k)
  have ot (q) (hq:q∈T) := (mem_filter.mp hq : q∈L ∧ ¬∃ k:ℕ,q+1=2^k)
  have tsub : T⊆r.P := fun q hq=>sub (ot q hq).1
  have nz (q) (_:q∈T) : oddShift q≠0 := fun z =>
    (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q)) (by change 2∣oddShift q; rw [z]; exact dvd_zero _)
  obtain ⟨charge,one⟩ := allocation nz px x3 (comp_budget pr r.balance tsub (fun y hy=>term y (ot y hy).1))
  let W := fun q : ℕ=>2/((q:ℚ)-1)
  have tB : (∑q∈T,W q) ≤ (t.c:ℚ)*h.rate+∑f∈t.X,h.cost f := by
    apply price_bound (cb.trans cr) (fun f hf=>cb.trans (cp f hf)) (fun q _=>filter_subset _ t.X)
      (fun f hf q hq s hs dq ds=>one f hf q hq s hs (mem_filter.mp dq).2 (mem_filter.mp ds).2) charge
    intro q hq
    exact cover q (tsub hq) (term q (ot q hq).1) (ot q hq).2
  have mB : (∑q∈M,W q) ≤ 8/(3*((2:ℚ)^h.e-2)) := by
    apply mersenne_excess_sum he
    intro q hq
    obtain ⟨qo,k,eq⟩ := mem_filter.mp hq
    have qP := sub qo
    have qp := (pr q qP).1
    have big := (pr q qP).2
    have primeK := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by rintro rfl; norm_num at eq; omega) (by convert qp using 1; omega)).2
    have nk2 : k≠2 := by rintro rfl; norm_num at eq; omega
    exact ⟨k,expFloor q qP k eq,primeK.mod_two_eq_one_iff_ne_two.mpr nk2,eq⟩
  have split : (∑q∈M,W q)+(∑q∈T,W q) = ∑q∈L,W q := sum_filter_add_sum_filter_not _ _ _
  change _ ≤ ∑q∈L,W q at gap
  linarith only [gap,close,split,tB,mB]
theorem certify {t : Key} {h : Data} {kids : List Key}
    (ok : PriceOK t h) (tab : Table t h) (edges : Edges t h.z kids)
    (children : ∀k∈kids, Impossible k) : Impossible t := by
  intro r
  by_cases big : ∀q∈r.P,h.z≤q
  · exact price_cut ok tab r big
  push_neg at big
  obtain ⟨q,hq,smallq⟩:=big
  let p:=r.P.min' ⟨q,hq⟩
  have pm : p∈r.P := r.P.min'_mem _
  have least (v) (hv:v∈r.P) : p≤v := r.P.min'_le v hv
  have small := (least q hq).trans_lt smallq
  have pr (v) (hv:v∈r.P) := And.intro (r.pr v hv).1 (r.pr v hv).2.1
  have px (f) (hf:f∈t.X) := (r.ends f hf).1
  have x2 : 2∉t.X := fun h=> (by decide : ¬3<2) (r.ends 2 h).2.1
  have x3 : 3∉t.X := fun h=> (lt_irrefl _) (r.ends 3 h).2.1
  obtain ⟨k,kp,kz,jc,us,sh⟩ := component_coordinates pr px x2 x3 r.balance pm
    (least_has_no_child pr pm least) (Nat.le_of_lt small)
  let U:=t.X.filter (fun f=>f∣oddShift p)
  let j:=(oddShift p).factorization 3
  have y : shape k j U=p := by unfold shape; change p+1=2^k*3^j*(∏f∈U,f) at sh; rw [←sh]; omega
  obtain good|bad := edges ⟨k,Nat.lt_succ_of_le kz⟩ ⟨j,Nat.lt_succ_of_le jc⟩ U us kp
    (y ▸ (r.pr p pm).2.2.1) (y ▸ small) (y ▸ (r.pr p pm).2.2.2)
  · obtain ⟨v,hv,qv⟩:=List.any_eq_true.mp good
    have member : child t k j U∈kids := (sameKey_iff.mp qv) ▸ hv
    apply children _ member
    change Realizes ⟨shape k j U,t.c-j,t.D*2^k,insert (shape k j U) (t.X \ U)⟩
    rw [y]
    have gt := (r.pr p pm).2.2.1
    have fresh : p∉t.X := fun h => (Nat.not_le_of_lt gt) (r.ends p h).2.2
    refine ⟨r.F,r.m,r.P.erase p,r.source_pos,r.lo,r.hi,?_,?_,?_⟩
    · intro f hf
      have hh := r.pr f (mem_of_mem_erase hf)
      exact ⟨hh.1,hh.2.1,lt_of_le_of_ne (least f (mem_of_mem_erase hf)) (ne_of_mem_erase hf).symm,hh.2.2.2⟩
    · intro f hf
      rcases mem_insert.mp hf with rfl|h
      · exact ⟨(pr p pm).1,(pr p pm).2,le_rfl⟩
      · have hh:=r.ends f (mem_sdiff.mp h).1
        exact ⟨hh.1,hh.2.1,hh.2.2.trans gt.le⟩
    · exact component_step pm fresh (mem_powerset.mp us) jc (fun f hf=>(px f hf).pos) sh r.balance
  · exact Bool.noConfusion (bad.symm.trans (SevenSearch.prime_passes (y ▸ (pr p pm).1)))
end SevenComponents
namespace SevenComponents
open Finset SevenFrontier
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
end SevenComponents
namespace SevenComponents
open Finset
def level (h : ℕ) := (3^h).log2
theorem levels {h : ℕ} (hh:h≤5) :
    2^(level h)≤3^h ∧ 3^h<2^(level h+1) ∧ level h + level (5-h)=7 := by
  interval_cases h <;> decide +kernel
theorem dyadic_split {C D a : ℕ} (eq : C*D=2^(a-7)*3^5) :
    ∃ u h : ℕ,u≤a-7 ∧ h≤5 ∧ C=2^u*3^h ∧ D=2^(a-7-u)*3^(5-h) := by
  have cd : C∣2^(a-7)*3^5 := eq ▸ dvd_mul_right C D
  obtain ⟨f,g,df,dg,fg⟩ := exists_dvd_and_dvd_of_dvd_mul cd
  obtain ⟨u,hu,fu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp df
  obtain ⟨h,hh,gh⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dg
  rw [fu,gh] at fg
  refine ⟨u,h,hu,hh,fg,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (n:=2^u*3^h) (by positivity)
  conv_lhs => rw [←fg,eq]
  have x : 2^(a-7)=2^u*2^(a-7-u) := by rw [←pow_add]; congr 1; omega
  have y : 3^5=3^h*3^(5-h) := by rw [←pow_add]; congr 1; omega
  rw [x,y]; ring
theorem source_le {F C : ℕ} {P : Finset ℕ} (pr : ∀p∈P,0<p)
    (eq : F*(∏q∈P,(q+1))=C*(∏q∈P,q)) : F≤C := by
  have inc : (∏q∈P,q)≤∏q∈P,(q+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left F inc).trans_eq eq) (prod_pos pr)
theorem normalized {T a G u h : ℕ} (hh:h≤5) (tbig : 100≤T) (ta:T≤a)
    (factor : (2^T+1)*G=2^a+1) (lo : 2^T+1≤2^u*3^h)
    (hi : (2^u*3^h)*G≤2^(a-7)*3^5) : u+level h=T := by
  obtain ⟨low,high,_⟩:=levels hh
  have ga : 0<G := by
    by_contra! e
    have z:G=0 := by omega
    simp [z] at factor
  have pa : (128:ℕ)*2^(a-7)=2^a := by
    calc 128*2^(a-7) = 2^(7+(a-7)) := by rw [pow_add]; norm_num
         _ = 2^a := by congr 1; omega
  have up : 128*(2^u*3^h)<243*(2^T+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=G)
    have high' := Nat.mul_le_mul_left 128 hi
    calc 128*(2^u*3^h)*G ≤ 2^a*243 := by
           calc _ = 128*((2^u*3^h)*G) := by ring
                _ ≤ 128*(2^(a-7)*3^5) := high'
                _ = 2^a*243 := by rw [←pa]; ring
         _ < 243*(2^T+1)*G := by nlinarith only [factor]
  apply Nat.le_antisymm
  · by_contra! more
    have lead : 2^(T+1)≤2^(u+level h) := Nat.pow_le_pow_right (by decide) more
    have cmp := Nat.mul_le_mul_left (2^u) low
    rw [pow_add 2 u (level h)] at lead
    have zz : 32≤(2:ℕ)^T := (by decide : 32≤2^5).trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ] at lead
    omega
  · by_contra! less
    have lead : 2^(u+(level h+1))≤2^T := Nat.pow_le_pow_right (by decide) (by omega)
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
end SevenComponents
namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem charge1_impossible : Impossible ⟨3,1,2,∅⟩ := by
  have node_1_0 : Impossible ⟨19,0,256,{13,19}⟩ := abundant _ (by decide +kernel)
  have node_1_1 : Impossible ⟨31,0,2048,{5,13,31}⟩ := abundant _ (by decide +kernel)
  have node_1_2 : Impossible ⟨103,0,8192,{79,103}⟩ := abundant _ (by decide +kernel)
  have node_1_3 : Impossible ⟨127,0,131072,{13,79,127}⟩ := abundant _ (by decide +kernel)
  have node_1_4 : Impossible ⟨157,0,2048,{13,157}⟩ := abundant _ (by decide +kernel)
  have node_1_5 : Impossible ⟨1663,0,1048576,{631,1663}⟩ := by
    apply certify (h:=⟨8191,81032,13,2/81031,fun f=>if f=631 then 2/81031 else if f=1663 then 2/81031 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_6 : Impossible ⟨631,0,8192,{13,631}⟩ := by
    apply certify (h:=⟨8191,44744,13,2/44743,fun f=>if f=13 then 2/44743 else if f=631 then 2/44743 else 0⟩) (kids:=[⟨1663,0,1048576,{631,1663}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_5
  have node_1_7 : Impossible ⟨1663,0,131072,{79,1663}⟩ := by
    apply certify (h:=⟨8191,25845,13,2/25844,fun f=>if f=79 then 2/10110 else if f=1663 then 2/25844 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_8 : Impossible ⟨79,0,1024,{13,79}⟩ := by
    apply certify (h:=⟨2053,20541,13,2/20540,fun f=>if f=13 then 2/2052 else if f=79 then 2/2052 else 0⟩) (kids:=[⟨103,0,8192,{79,103}⟩,⟨127,0,131072,{13,79,127}⟩,⟨157,0,2048,{13,157}⟩,⟨631,0,8192,{13,631}⟩,⟨1663,0,131072,{79,1663}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact node_1_2
    · exact node_1_3
    · exact node_1_4
    · exact node_1_6
    · exact node_1_7
  have node_1_9 : Impossible ⟨127,0,65536,{5,103,127}⟩ := abundant _ (by decide +kernel)
  have node_1_10 : Impossible ⟨103,0,512,{5,103}⟩ := by
    apply certify (h:=⟨823,10301,11,2/10300,fun f=>if f=5 then 2/1278 else if f=103 then 2/822 else 0⟩) (kids:=[⟨127,0,65536,{5,103,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_9
  have node_1_11 : Impossible ⟨127,0,8192,{5,13,127}⟩ := by
    apply certify (h:=⟨1039,9173,11,2/9172,fun f=>if f=5 then 2/1038 else if f=13 then 2/1038 else if f=127 then 2/2538 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_12 : Impossible ⟨13,0,64,{5,13}⟩ := by
    apply certify (h:=⟨1039,3901,11,2/3900,fun f=>if f=5 then 2/1038 else if f=13 then 2/1038 else 0⟩) (kids:=[⟨19,0,256,{13,19}⟩,⟨31,0,2048,{5,13,31}⟩,⟨79,0,1024,{13,79}⟩,⟨103,0,512,{5,103}⟩,⟨127,0,8192,{5,13,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact node_1_0
    · exact node_1_1
    · exact node_1_8
    · exact node_1_10
    · exact node_1_11
  have node_1_13 : Impossible ⟨37,0,8192,{7,31,37}⟩ := abundant _ (by decide +kernel)
  have node_1_14 : Impossible ⟨61,0,8192,{7,19,61}⟩ := abundant _ (by decide +kernel)
  have node_1_15 : Impossible ⟨127,0,524288,{7,19,31,127}⟩ := abundant _ (by decide +kernel)
  have node_1_16 : Impossible ⟨151,0,32768,{7,31,151}⟩ := abundant _ (by decide +kernel)
  have node_1_17 : Impossible ⟨991,0,134217728,{223,607,991}⟩ := abundant _ (by decide +kernel)
  have node_1_18 : Impossible ⟨1213,0,8388608,{31,223,1213}⟩ := abundant _ (by decide +kernel)
  have node_1_19 : Impossible ⟨1783,0,33554432,{31,607,1783}⟩ := abundant _ (by decide +kernel)
  have node_1_20 : Impossible ⟨8191,0,8796093022208,{223,607,7933,8191}⟩ := abundant _ (by decide +kernel)
  have node_1_21 : Impossible ⟨131071,0,36028797018963968,{223,19423,63463,131071}⟩ := abundant _ (by decide +kernel)
  have node_1_22 : Impossible ⟨155383,0,2199023255552,{223,63463,155383}⟩ := abundant _ (by decide +kernel)
  have node_1_23 : Impossible ⟨1048573,0,288230376151711744,{223,19423,63463,1048573}⟩ := by
    apply certify (h:=⟨8662657,50097718,25,2/50097717,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=63463 then 2/50097717 else if f=1048573 then 2/50097717 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_24 : Impossible ⟨524287,0,144115188075855872,{223,19423,63463,524287}⟩ := by
    apply certify (h:=⟨8662657,31365738,25,2/31365737,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=63463 then 2/31365737 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,288230376151711744,{223,19423,63463,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_23
  have node_1_25 : Impossible ⟨63463,0,274877906944,{223,19423,63463}⟩ := by
    apply certify (h:=⟨8662657,15702470,25,2/15702469,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=63463 then 2/15702469 else 0⟩) (kids:=[⟨131071,0,36028797018963968,{223,19423,63463,131071}⟩,⟨155383,0,2199023255552,{223,63463,155383}⟩,⟨524287,0,144115188075855872,{223,19423,63463,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact node_1_21
    · exact node_1_22
    · exact node_1_24
  have node_1_26 : Impossible ⟨1048573,0,4835703278458516698824704,{223,131071,155383,1015423,1048573}⟩ := by
    apply certify (h:=⟨4194271,39061783,23,2/39061782,fun f=>if f=223 then 2/39061782 else if f=131071 then 2/4194270 else if f=155383 then 2/39061782 else if f=1015423 then 2/8123382 else if f=1048573 then 2/39061782 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_27 : Impossible ⟨1015423,0,2417851639229258349412352,{223,131071,155383,524287,1015423}⟩ := by
    apply certify (h:=⟨4194271,27626716,23,2/27626715,fun f=>if f=223 then 2/27626715 else if f=131071 then 2/4194270 else if f=155383 then 2/27626715 else if f=524287 then 2/16777182 else if f=1015423 then 2/8123382 else 0⟩) (kids:=[⟨1048573,0,4835703278458516698824704,{223,131071,155383,1015423,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_26
  have node_1_28 : Impossible ⟨524287,0,18889465931478580854784,{223,7933,131071,155383,524287}⟩ := by
    apply certify (h:=⟨1048573,21213791,21,2/21213790,fun f=>if f=223 then 2/21213790 else if f=7933 then 2/21213790 else if f=131071 then 2/4194270 else if f=155383 then 2/21213790 else if f=524287 then 2/1048572 else 0⟩) (kids:=[⟨1015423,0,2417851639229258349412352,{223,131071,155383,524287,1015423}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_27
  have node_1_29 : Impossible ⟨155383,0,36028797018963968,{223,7933,131071,155383}⟩ := by
    apply certify (h:=⟨1015423,13008419,21,2/13008418,fun f=>if f=223 then 2/13008418 else if f=7933 then 2/1015422 else if f=131071 then 2/4194270 else if f=155383 then 2/13008418 else 0⟩) (kids:=[⟨524287,0,18889465931478580854784,{223,7933,131071,155383,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_28
  have node_1_30 : Impossible ⟨131071,0,4503599627370496,{223,7933,19423,131071}⟩ := by
    apply certify (h:=⟨524287,6356525,19,2/6356524,fun f=>if f=223 then 2/6356524 else if f=7933 then 2/1015422 else if f=19423 then 2/6356524 else if f=131071 then 2/4194270 else 0⟩) (kids:=[⟨155383,0,36028797018963968,{223,7933,131071,155383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_29
  have node_1_31 : Impossible ⟨155383,0,274877906944,{223,7933,155383}⟩ := by
    apply certify (h:=⟨524287,5080117,19,2/5080116,fun f=>if f=223 then 2/5080116 else if f=7933 then 2/1015422 else if f=155383 then 2/5080116 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_32 : Impossible ⟨19423,0,34359738368,{223,7933,19423}⟩ := by
    apply certify (h:=⟨524287,3462811,19,2/3462810,fun f=>if f=223 then 2/3462810 else if f=7933 then 2/1015422 else if f=19423 then 2/3462810 else 0⟩) (kids:=[⟨63463,0,274877906944,{223,19423,63463}⟩,⟨131071,0,4503599627370496,{223,7933,19423,131071}⟩,⟨155383,0,274877906944,{223,7933,155383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact node_1_25
    · exact node_1_30
    · exact node_1_31
  have node_1_33 : Impossible ⟨7933,0,1073741824,{223,607,7933}⟩ := by
    apply certify (h:=⟨63463,976339,17,2/976338,fun f=>if f=223 then 2/976338 else if f=607 then 2/976338 else if f=7933 then 2/63462 else 0⟩) (kids:=[⟨8191,0,8796093022208,{223,607,7933,8191}⟩,⟨19423,0,34359738368,{223,7933,19423}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_20
    · exact node_1_32
  have node_1_34 : Impossible ⟨19423,0,281474976710656,{223,3967,16381,19423}⟩ := abundant _ (by decide +kernel)
  have node_1_35 : Impossible ⟨131071,0,36893488147419103232,{223,607,16381,126943,131071}⟩ := abundant _ (by decide +kernel)
  have node_1_36 : Impossible ⟨126943,0,281474976710656,{223,607,16381,126943}⟩ := by
    apply certify (h:=⟨524287,11857091,19,2/11857090,fun f=>if f=223 then 2/11857090 else if f=607 then 2/11857090 else if f=16381 then 2/11857090 else if f=126943 then 2/11857090 else 0⟩) (kids:=[⟨131071,0,36893488147419103232,{223,607,16381,126943,131071}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_35
  have node_1_37 : Impossible ⟨1769281,0,2417851639229258349412352,{607,16381,131071,1048573,1769281}⟩ := by
    apply certify (h:=⟨4194271,25217836,23,2/25217835,fun f=>if f=607 then 2/19886532 else if f=16381 then 2/19886532 else if f=131071 then 2/4194270 else if f=1048573 then 2/25217835 else if f=1769281 then 2/14154246 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_38 : Impossible ⟨1048573,0,1208925819614629174706176,{223,607,3967,16381,131071,1048573}⟩ := by
    apply certify (h:=⟨2031103,24189052,21,2/24189051,fun f=>if f=223 then 2/7077126 else if f=607 then 2/17326206 else if f=3967 then 2/2031102 else if f=16381 then 2/19886532 else if f=131071 then 2/4194270 else if f=1048573 then 2/24189051 else 0⟩) (kids:=[⟨1769281,0,2417851639229258349412352,{607,16381,131071,1048573,1769281}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_37
  have node_1_39 : Impossible ⟨524287,0,604462909807314587353088,{223,607,3967,16381,131071,524287}⟩ := by
    apply certify (h:=⟨1769281,19654962,21,2/19654961,fun f=>if f=223 then 2/1769280 else if f=607 then 2/17326206 else if f=3967 then 2/1769280 else if f=16381 then 2/19654961 else if f=131071 then 2/4194270 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,1208925819614629174706176,{223,607,3967,16381,131071,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_38
  have node_1_40 : Impossible ⟨131071,0,1152921504606846976,{223,607,3967,16381,131071}⟩ := by
    apply certify (h:=⟨1769281,12866126,21,2/12866125,fun f=>if f=223 then 2/1769280 else if f=607 then 2/12866125 else if f=3967 then 2/1769280 else if f=16381 then 2/12866125 else if f=131071 then 2/4194270 else 0⟩) (kids:=[⟨524287,0,604462909807314587353088,{223,607,3967,16381,131071,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_39
  have node_1_41 : Impossible ⟨16381,0,8796093022208,{223,607,3967,16381}⟩ := by
    apply certify (h:=⟨524287,5470290,19,2/5470289,fun f=>if f=223 then 2/1769280 else if f=607 then 2/5470289 else if f=3967 then 2/1769280 else if f=16381 then 2/5470289 else 0⟩) (kids:=[⟨19423,0,281474976710656,{223,3967,16381,19423}⟩,⟨126943,0,281474976710656,{223,607,16381,126943}⟩,⟨131071,0,1152921504606846976,{223,607,3967,16381,131071}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact node_1_34
    · exact node_1_36
    · exact node_1_40
  have node_1_42 : Impossible ⟨262111,0,151115727451828646838272,{223,126943,131071,155383,262111}⟩ := abundant _ (by decide +kernel)
  have node_1_43 : Impossible ⟨1048447,0,316912650057057350374175801344,{223,126943,131071,155383,524287,1048447}⟩ := abundant _ (by decide +kernel)
  have node_1_44 : Impossible ⟨1048573,0,4951760157141521099596496896,{223,8191,126943,131071,155383,1048573}⟩ := abundant _ (by decide +kernel)
  have node_1_45 : Impossible ⟨16777183,0,324518553658426726783156020576256,{223,8191,155383,4194271,16248703,16777183}⟩ := abundant _ (by decide +kernel)
  have node_1_46 : Impossible ⟨116916223,0,42535295865117307932921825928971026432,{8191,155383,524287,16248703,33554167,116916223}⟩ := abundant _ (by decide +kernel)
  have node_1_47 : Impossible ⟨2079833983,0,42535295865117307932921825928971026432,{155383,524287,233803903,1073733343,2079833983}⟩ := abundant _ (by decide +kernel)
  have node_1_48 : Impossible ⟨2147483647,0,713623846352979940529142984724747568191373312,{155383,524287,16248703,233803903,1073733343,2147483647}⟩ := abundant _ (by decide +kernel)
  have node_1_49 : Impossible ⟨5091590143,0,10889035741470030830827987437816582766592,{524287,16248703,233803903,1073733343,5091590143}⟩ := abundant _ (by decide +kernel)
  have node_1_50 : Impossible ⟨1073733343,0,332306998946228968225951765070086144,{155383,524287,16248703,233803903,1073733343}⟩ := by
    apply certify (h:=⟨478830393343,1964303603412,39,2/1964303603411,fun f=>if f=155383 then 2/1964303603411 else if f=524287 then 2/1964303603411 else if f=16248703 then 2/1964303603411 else if f=233803903 then 2/478830393342 else if f=1073733343 then 2/1964303603411 else 0⟩) (kids:=[⟨2079833983,0,42535295865117307932921825928971026432,{155383,524287,233803903,1073733343,2079833983}⟩,⟨2147483647,0,713623846352979940529142984724747568191373312,{155383,524287,16248703,233803903,1073733343,2147483647}⟩,⟨5091590143,0,10889035741470030830827987437816582766592,{524287,16248703,233803903,1073733343,5091590143}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact node_1_47
    · exact node_1_48
    · exact node_1_49
  have node_1_51 : Impossible ⟨5091590143,0,93536104789177786765035829293842113257979682750464,{524287,33554167,233803903,2079833983,2147483647,5091590143}⟩ := abundant _ (by decide +kernel)
  have node_1_52 : Impossible ⟨2147483647,0,2854495385411919762116571938898990272765493248,{155383,524287,33554167,233803903,2079833983,2147483647}⟩ := by
    apply certify (h:=⟨478830393343,3259579826996,39,2/3259579826995,fun f=>if f=155383 then 2/3259579826995 else if f=524287 then 2/3259579826995 else if f=33554167 then 2/3259579826995 else if f=233803903 then 2/478830393342 else if f=2079833983 then 2/3259579826995 else if f=2147483647 then 2/3259579826995 else 0⟩) (kids:=[⟨5091590143,0,93536104789177786765035829293842113257979682750464,{524287,33554167,233803903,2079833983,2147483647,5091590143}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_51
  have node_1_53 : Impossible ⟨5091590143,0,43556142965880123323311949751266331066368,{524287,33554167,233803903,2079833983,5091590143}⟩ := by
    apply certify (h:=⟨300062221880,300062221879,39,2/300062221878,fun f=>if f=524287 then 2/300062221878 else if f=33554167 then 2/300062221878 else if f=233803903 then 2/300062221878 else if f=2079833983 then 2/300062221878 else if f=5091590143 then 2/300062221878 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_54 : Impossible ⟨2079833983,0,1329227995784915872903807060280344576,{155383,524287,33554167,233803903,2079833983}⟩ := by
    apply certify (h:=⟨181327283794,181327283793,39,2/181327283792,fun f=>if f=155383 then 2/181327283792 else if f=524287 then 2/181327283792 else if f=33554167 then 2/181327283792 else if f=233803903 then 2/181327283792 else if f=2079833983 then 2/181327283792 else 0⟩) (kids:=[⟨2147483647,0,2854495385411919762116571938898990272765493248,{155383,524287,33554167,233803903,2079833983,2147483647}⟩,⟨5091590143,0,43556142965880123323311949751266331066368,{524287,33554167,233803903,2079833983,5091590143}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_52
    · exact node_1_53
  have node_1_55 : Impossible ⟨5091590143,0,730750818665451459101842416358141509827966271488,{524287,16248703,33554167,233803903,2147483647,5091590143}⟩ := by
    apply certify (h:=⟨317375572812,317375572811,39,2/317375572810,fun f=>if f=524287 then 2/317375572810 else if f=16248703 then 2/317375572810 else if f=33554167 then 2/317375572810 else if f=233803903 then 2/317375572810 else if f=2147483647 then 2/317375572810 else if f=5091590143 then 2/317375572810 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_56 : Impossible ⟨2147483647,0,22300745198530623141535718272648361505980416,{155383,524287,16248703,33554167,233803903,2147483647}⟩ := by
    apply certify (h:=⟨195508616781,195508616780,39,2/195508616779,fun f=>if f=155383 then 2/195508616779 else if f=524287 then 2/195508616779 else if f=16248703 then 2/195508616779 else if f=33554167 then 2/195508616779 else if f=233803903 then 2/195508616779 else if f=2147483647 then 2/195508616779 else 0⟩) (kids:=[⟨5091590143,0,730750818665451459101842416358141509827966271488,{524287,16248703,33554167,233803903,2147483647,5091590143}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_55
  have node_1_57 : Impossible ⟨233803903,0,10384593717069655257060992658440192,{155383,524287,16248703,33554167,233803903}⟩ := by
    apply certify (h:=⟨5091590143,92104807201,33,2/92104807200,fun f=>if f=155383 then 2/5091590142 else if f=524287 then 2/92104807200 else if f=16248703 then 2/92104807200 else if f=33554167 then 2/92104807200 else if f=233803903 then 2/92104807200 else 0⟩) (kids:=[⟨1073733343,0,332306998946228968225951765070086144,{155383,524287,16248703,233803903,1073733343}⟩,⟨2079833983,0,1329227995784915872903807060280344576,{155383,524287,33554167,233803903,2079833983}⟩,⟨2147483647,0,22300745198530623141535718272648361505980416,{155383,524287,16248703,33554167,233803903,2147483647}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact node_1_50
    · exact node_1_54
    · exact node_1_56
  have node_1_58 : Impossible ⟨1108813087,0,83076749736557242056487941267521536,{8191,524287,16248703,1073733343,1108813087}⟩ := by
    apply certify (h:=⟨2079833983,26307781310,31,2/26307781309,fun f=>if f=8191 then 2/26307781309 else if f=524287 then 2/26307781309 else if f=16248703 then 2/2079833982 else if f=1073733343 then 2/26307781309 else if f=1108813087 then 2/26307781309 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_59 : Impossible ⟨1073733343,0,2596148429267413814265248164610048,{223,8191,155383,524287,16248703,1073733343}⟩ := by
    apply certify (h:=⟨2079833983,23132585535,31,2/23132585534,fun f=>if f=223 then 2/23132585534 else if f=8191 then 2/23132585534 else if f=155383 then 2/5091590142 else if f=524287 then 2/23132585534 else if f=16248703 then 2/2079833982 else if f=1073733343 then 2/23132585534 else 0⟩) (kids:=[⟨1108813087,0,83076749736557242056487941267521536,{8191,524287,16248703,1073733343,1108813087}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_58
  have node_1_60 : Impossible ⟨1108813087,0,2596148429267413814265248164610048,{8191,524287,16248703,33554167,1108813087}⟩ := by
    apply certify (h:=⟨2079833983,20678384339,31,2/20678384338,fun f=>if f=8191 then 2/20678384338 else if f=524287 then 2/20678384338 else if f=16248703 then 2/2079833982 else if f=33554167 then 2/20678384338 else if f=1108813087 then 2/20678384338 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_61 : Impossible ⟨33554167,0,81129638414606681695789005144064,{223,8191,155383,524287,16248703,33554167}⟩ := by
    apply certify (h:=⟨2079833983,19032261872,31,2/19032261871,fun f=>if f=223 then 2/19032261871 else if f=8191 then 2/19032261871 else if f=155383 then 2/5091590142 else if f=524287 then 2/19032261871 else if f=16248703 then 2/2079833982 else if f=33554167 then 2/19032261871 else 0⟩) (kids:=[⟨116916223,0,42535295865117307932921825928971026432,{8191,155383,524287,16248703,33554167,116916223}⟩,⟨233803903,0,10384593717069655257060992658440192,{155383,524287,16248703,33554167,233803903}⟩,⟨1073733343,0,2596148429267413814265248164610048,{223,8191,155383,524287,16248703,1073733343}⟩,⟨1108813087,0,2596148429267413814265248164610048,{8191,524287,16248703,33554167,1108813087}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact node_1_46
    · exact node_1_57
    · exact node_1_59
    · exact node_1_60
  have node_1_62 : Impossible ⟨116916223,0,5316911983139663491615228241121378304,{8191,155383,524287,4194271,16248703,116916223}⟩ := by
    apply certify (h:=⟨2079833983,3773063754,31,2/3773063753,fun f=>if f=8191 then 2/3773063753 else if f=155383 then 2/3773063753 else if f=524287 then 2/3773063753 else if f=4194271 then 2/3773063753 else if f=16248703 then 2/2079833982 else if f=116916223 then 2/3773063753 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_63 : Impossible ⟨16248703,0,10141204801825835211973625643008,{223,8191,155383,524287,4194271,16248703}⟩ := by
    apply certify (h:=⟨233803903,2852514209,29,2/2852514208,fun f=>if f=223 then 2/233803902 else if f=8191 then 2/233803902 else if f=155383 then 2/1108813086 else if f=524287 then 2/2852514208 else if f=4194271 then 2/2852514208 else if f=16248703 then 2/2079833982 else 0⟩) (kids:=[⟨16777183,0,324518553658426726783156020576256,{223,8191,155383,4194271,16248703,16777183}⟩,⟨33554167,0,81129638414606681695789005144064,{223,8191,155383,524287,16248703,33554167}⟩,⟨116916223,0,5316911983139663491615228241121378304,{8191,155383,524287,4194271,16248703,116916223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact node_1_45
    · exact node_1_61
    · exact node_1_62
  have node_1_64 : Impossible ⟨116916223,0,10633823966279326983230456482242756608,{8191,126943,155383,16777183,33554167,116916223}⟩ := abundant _ (by decide +kernel)
  have node_1_65 : Impossible ⟨259979263,0,5316911983139663491615228241121378304,{155383,16777183,33554167,233803903,259979263}⟩ := abundant _ (by decide +kernel)
  have node_1_66 : Impossible ⟨2147483647,0,178405961588244985132285746181186892047843328,{126943,155383,16777183,233803903,1073733343,2147483647}⟩ := by
    apply certify (h:=⟨4159668223,65842841479,33,2/65842841478,fun f=>if f=126943 then 2/4159668222 else if f=155383 then 2/5091590142 else if f=16777183 then 2/65842841478 else if f=233803903 then 2/65842841478 else if f=1073733343 then 2/65842841478 else if f=2147483647 then 2/65842841478 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_67 : Impossible ⟨1073733343,0,83076749736557242056487941267521536,{126943,155383,16777183,233803903,1073733343}⟩ := by
    apply certify (h:=⟨4159668223,45353090215,33,2/45353090214,fun f=>if f=126943 then 2/4159668222 else if f=155383 then 2/5091590142 else if f=16777183 then 2/45353090214 else if f=233803903 then 2/45353090214 else if f=1073733343 then 2/45353090214 else 0⟩) (kids:=[⟨2147483647,0,178405961588244985132285746181186892047843328,{126943,155383,16777183,233803903,1073733343,2147483647}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_66
  have node_1_68 : Impossible ⟨233803903,0,2596148429267413814265248164610048,{126943,155383,16777183,33554167,233803903}⟩ := by
    apply certify (h:=⟨2147483647,30866746425,31,2/30866746424,fun f=>if f=126943 then 2/4159668222 else if f=155383 then 2/5091590142 else if f=16777183 then 2/30866746424 else if f=33554167 then 2/30866746424 else if f=233803903 then 2/30866746424 else 0⟩) (kids:=[⟨259979263,0,5316911983139663491615228241121378304,{155383,16777183,33554167,233803903,259979263}⟩,⟨1073733343,0,83076749736557242056487941267521536,{126943,155383,16777183,233803903,1073733343}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_65
    · exact node_1_67
  have node_1_69 : Impossible ⟨1108813087,0,42535295865117307932921825928971026432,{8191,16777183,259979263,1073733343,1108813087}⟩ := by
    apply certify (h:=⟨2147483647,59476922167,31,2/59476922166,fun f=>if f=8191 then 2/59476922166 else if f=16777183 then 2/59476922166 else if f=259979263 then 2/33277345662 else if f=1073733343 then 2/59476922166 else if f=1108813087 then 2/59476922166 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_70 : Impossible ⟨1073733343,0,1329227995784915872903807060280344576,{223,8191,155383,16777183,259979263,1073733343}⟩ := by
    apply certify (h:=⟨2147483647,41406886625,31,2/41406886624,fun f=>if f=223 then 2/41406886624 else if f=8191 then 2/41406886624 else if f=155383 then 2/5091590142 else if f=16777183 then 2/41406886624 else if f=259979263 then 2/33277345662 else if f=1073733343 then 2/41406886624 else 0⟩) (kids:=[⟨1108813087,0,42535295865117307932921825928971026432,{8191,16777183,259979263,1073733343,1108813087}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_69
  have node_1_71 : Impossible ⟨1108813087,0,1329227995784915872903807060280344576,{8191,16777183,33554167,259979263,1108813087}⟩ := by
    apply certify (h:=⟨2147483647,36817015503,31,2/36817015502,fun f=>if f=8191 then 2/36817015502 else if f=16777183 then 2/36817015502 else if f=33554167 then 2/36817015502 else if f=259979263 then 2/33277345662 else if f=1108813087 then 2/36817015502 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_72 : Impossible ⟨259979263,0,41538374868278621028243970633760768,{223,8191,155383,16777183,33554167,259979263}⟩ := by
    apply certify (h:=⟨2147483647,29882974070,31,2/29882974069,fun f=>if f=223 then 2/29882974069 else if f=8191 then 2/29882974069 else if f=155383 then 2/5091590142 else if f=16777183 then 2/29882974069 else if f=33554167 then 2/29882974069 else if f=259979263 then 2/29882974069 else 0⟩) (kids:=[⟨1073733343,0,1329227995784915872903807060280344576,{223,8191,155383,16777183,259979263,1073733343}⟩,⟨1108813087,0,1329227995784915872903807060280344576,{8191,16777183,33554167,259979263,1108813087}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_70
    · exact node_1_71
  have node_1_73 : Impossible ⟨1073733343,0,649037107316853453566312041152512,{223,8191,126943,155383,16777183,1073733343}⟩ := by
    apply certify (h:=⟨1108813087,15970568632,31,2/15970568631,fun f=>if f=223 then 2/1108813086 else if f=8191 then 2/15970568631 else if f=126943 then 2/4159668222 else if f=155383 then 2/1108813086 else if f=16777183 then 2/15970568631 else if f=1073733343 then 2/15970568631 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_74 : Impossible ⟨33554167,0,20282409603651670423947251286016,{223,8191,126943,155383,16777183,33554167}⟩ := by
    apply certify (h:=⟨1108813087,13902699408,31,2/13902699407,fun f=>if f=223 then 2/1108813086 else if f=8191 then 2/13902699407 else if f=126943 then 2/4159668222 else if f=155383 then 2/1108813086 else if f=16777183 then 2/13902699407 else if f=33554167 then 2/13902699407 else 0⟩) (kids:=[⟨116916223,0,10633823966279326983230456482242756608,{8191,126943,155383,16777183,33554167,116916223}⟩,⟨233803903,0,2596148429267413814265248164610048,{126943,155383,16777183,33554167,233803903}⟩,⟨259979263,0,41538374868278621028243970633760768,{223,8191,155383,16777183,33554167,259979263}⟩,⟨1073733343,0,649037107316853453566312041152512,{223,8191,126943,155383,16777183,1073733343}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact node_1_64
    · exact node_1_68
    · exact node_1_72
    · exact node_1_73
  have node_1_75 : Impossible ⟨116916223,0,1329227995784915872903807060280344576,{8191,126943,155383,4194271,16777183,116916223}⟩ := by
    apply certify (h:=⟨259979263,3515893557,29,2/3515893556,fun f=>if f=8191 then 2/3515893556 else if f=126943 then 2/259979262 else if f=155383 then 2/3515893556 else if f=4194271 then 2/3515893556 else if f=16777183 then 2/3515893556 else if f=116916223 then 2/3515893556 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_76 : Impossible ⟨16777183,0,2535301200456458802993406410752,{223,8191,126943,155383,4194271,16777183}⟩ := by
    apply certify (h:=⟨233803903,2703038436,29,2/2703038435,fun f=>if f=223 then 2/233803902 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=155383 then 2/1108813086 else if f=4194271 then 2/2703038435 else if f=16777183 then 2/2703038435 else 0⟩) (kids:=[⟨33554167,0,20282409603651670423947251286016,{223,8191,126943,155383,16777183,33554167}⟩,⟨116916223,0,1329227995784915872903807060280344576,{8191,126943,155383,4194271,16777183,116916223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_74
    · exact node_1_75
  have node_1_77 : Impossible ⟨33554167,0,633825300114114700748351602688,{223,8191,126943,155383,524287,33554167}⟩ := by
    apply certify (h:=⟨116916223,1497059646,27,2/1497059645,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=155383 then 2/1108813086 else if f=524287 then 2/1497059645 else if f=33554167 then 2/1073733342 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_78 : Impossible ⟨4194271,0,79228162514264337593543950336,{223,8191,126943,155383,524287,4194271}⟩ := by
    apply certify (h:=⟨116916223,1035194966,27,2/1035194965,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=155383 then 2/1035194965 else if f=524287 then 2/1035194965 else if f=4194271 then 2/1035194965 else 0⟩) (kids:=[⟨16248703,0,10141204801825835211973625643008,{223,8191,155383,524287,4194271,16248703}⟩,⟨16777183,0,2535301200456458802993406410752,{223,8191,126943,155383,4194271,16777183}⟩,⟨33554167,0,633825300114114700748351602688,{223,8191,126943,155383,524287,33554167}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact node_1_63
    · exact node_1_76
    · exact node_1_77
  have node_1_79 : Impossible ⟨16248703,0,316912650057057350374175801344,{223,8191,131071,155383,524287,16248703}⟩ := by
    apply certify (h:=⟨16777183,365661220,25,2/365661219,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=131071 then 2/67108350 else if f=155383 then 2/365661219 else if f=524287 then 2/16777182 else if f=16248703 then 2/365661219 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_80 : Impossible ⟨524287,0,2475880078570760549798248448,{223,8191,126943,131071,155383,524287}⟩ := by
    apply certify (h:=⟨16777183,298489166,25,2/298489165,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=131071 then 2/67108350 else if f=155383 then 2/298489165 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048447,0,316912650057057350374175801344,{223,126943,131071,155383,524287,1048447}⟩,⟨1048573,0,4951760157141521099596496896,{223,8191,126943,131071,155383,1048573}⟩,⟨4194271,0,79228162514264337593543950336,{223,8191,126943,155383,524287,4194271}⟩,⟨16248703,0,316912650057057350374175801344,{223,8191,131071,155383,524287,16248703}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact node_1_43
    · exact node_1_44
    · exact node_1_78
    · exact node_1_79
  have node_1_81 : Impossible ⟨4194271,0,38685626227668133590597632,{223,126943,155383,2096893,4194271}⟩ := by
    apply certify (h:=⟨16248703,156995919,25,2/156995918,fun f=>if f=223 then 2/116916222 else if f=126943 then 2/16248702 else if f=155383 then 2/156995918 else if f=2096893 then 2/156995918 else if f=4194271 then 2/33554166 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_82 : Impossible ⟨2096893,0,1208925819614629174706176,{223,126943,131071,155383,2096893}⟩ := by
    apply certify (h:=⟨16248703,110880648,25,2/110880647,fun f=>if f=223 then 2/110880647 else if f=126943 then 2/16248702 else if f=131071 then 2/67108350 else if f=155383 then 2/110880647 else if f=2096893 then 2/110880647 else 0⟩) (kids:=[⟨4194271,0,38685626227668133590597632,{223,126943,155383,2096893,4194271}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_81
  have node_1_83 : Impossible ⟨1048447,0,604462909807314587353088,{223,126943,131071,155383,1048447}⟩ := by
    apply certify (h:=⟨4194271,69844379,23,2/69844378,fun f=>if f=223 then 2/69844378 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=155383 then 2/69844378 else if f=1048447 then 2/69844378 else 0⟩) (kids:=[⟨2096893,0,1208925819614629174706176,{223,126943,131071,155383,2096893}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_82
  have node_1_84 : Impossible ⟨155383,0,4722366482869645213696,{223,8191,126943,131071,155383}⟩ := by
    apply certify (h:=⟨4194271,40136133,23,2/40136132,fun f=>if f=223 then 2/40136132 else if f=8191 then 2/40136132 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=155383 then 2/40136132 else 0⟩) (kids:=[⟨262111,0,151115727451828646838272,{223,126943,131071,155383,262111}⟩,⟨524287,0,2475880078570760549798248448,{223,8191,126943,131071,155383,524287}⟩,⟨1048447,0,604462909807314587353088,{223,126943,131071,155383,1048447}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact node_1_42
    · exact node_1_80
    · exact node_1_83
  have node_1_85 : Impossible ⟨4194271,0,1267650600228229401496703205376,{223,19423,126943,524221,1048573,4194271}⟩ := abundant _ (by decide +kernel)
  have node_1_86 : Impossible ⟨8662657,0,79228162514264337593543950336,{126943,131071,524221,1048573,8662657}⟩ := abundant _ (by decide +kernel)
  have node_1_87 : Impossible ⟨536866807,0,10889035741470030830827987437816582766592,{19423,524221,1048573,16248703,116916223,536866807}⟩ := by
    apply certify (h:=⟨636452863,13490773965,31,2/13490773964,fun f=>if f=19423 then 2/636452862 else if f=524221 then 2/13490773964 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=116916223 then 2/13490773964 else if f=536866807 then 2/13490773964 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_88 : Impossible ⟨116916223,0,1361129467683753853853498429727072845824,{19423,524221,1048573,16248703,67108351,116916223}⟩ := by
    apply certify (h:=⟨636452863,10781517091,31,2/10781517090,fun f=>if f=19423 then 2/636452862 else if f=524221 then 2/10781517090 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=67108351 then 2/10781517090 else if f=116916223 then 2/10781517090 else 0⟩) (kids:=[⟨536866807,0,10889035741470030830827987437816582766592,{19423,524221,1048573,16248703,116916223,536866807}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_87
  have node_1_89 : Impossible ⟨536866807,0,20769187434139310514121985316880384,{223,19423,524221,1048573,16248703,536866807}⟩ := by
    apply certify (h:=⟨554410111,6263464105,31,2/6263464104,fun f=>if f=223 then 2/554410110 else if f=19423 then 2/554410110 else if f=524221 then 2/6263464104 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=536866807 then 2/6263464104 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_90 : Impossible ⟨67108351,0,2596148429267413814265248164610048,{223,19423,524221,1048573,16248703,67108351}⟩ := by
    apply certify (h:=⟨554410111,5609070657,31,2/5609070656,fun f=>if f=223 then 2/554410110 else if f=19423 then 2/554410110 else if f=524221 then 2/5609070656 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=67108351 then 2/5609070656 else 0⟩) (kids:=[⟨116916223,0,1361129467683753853853498429727072845824,{19423,524221,1048573,16248703,67108351,116916223}⟩,⟨536866807,0,20769187434139310514121985316880384,{223,19423,524221,1048573,16248703,536866807}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_88
    · exact node_1_89
  have node_1_91 : Impossible ⟨116916223,0,2658455991569831745807614120560689152,{19423,131071,524221,1048573,16248703,116916223}⟩ := by
    apply certify (h:=⟨636452863,4136263872,31,2/4136263871,fun f=>if f=19423 then 2/636452862 else if f=131071 then 2/4136263871 else if f=524221 then 2/4136263871 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=116916223 then 2/4136263871 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_92 : Impossible ⟨16248703,0,5070602400912917605986812821504,{223,19423,131071,524221,1048573,16248703}⟩ := by
    apply certify (h:=⟨554410111,3055343892,31,2/3055343891,fun f=>if f=223 then 2/554410110 else if f=19423 then 2/554410110 else if f=131071 then 2/3055343891 else if f=524221 then 2/3055343891 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else 0⟩) (kids:=[⟨67108351,0,2596148429267413814265248164610048,{223,19423,524221,1048573,16248703,67108351}⟩,⟨116916223,0,2658455991569831745807614120560689152,{19423,131071,524221,1048573,16248703,116916223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_90
    · exact node_1_91
  have node_1_93 : Impossible ⟨1048573,0,39614081257132168796771975168,{223,19423,126943,131071,524221,1048573}⟩ := by
    apply certify (h:=⟨67108351,1060750139,27,2/1060750138,fun f=>if f=223 then 2/116916222 else if f=19423 then 2/554410110 else if f=126943 then 2/259979262 else if f=131071 then 2/67108350 else if f=524221 then 2/1060750138 else if f=1048573 then 2/1060750138 else 0⟩) (kids:=[⟨4194271,0,1267650600228229401496703205376,{223,19423,126943,524221,1048573,4194271}⟩,⟨8662657,0,79228162514264337593543950336,{126943,131071,524221,1048573,8662657}⟩,⟨16248703,0,5070602400912917605986812821504,{223,19423,131071,524221,1048573,16248703}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact node_1_85
    · exact node_1_86
    · exact node_1_92
  have node_1_94 : Impossible ⟨8662657,0,1267650600228229401496703205376,{126943,524221,524287,4194271,8662657}⟩ := by
    apply certify (h:=⟨16248703,129666029,25,2/129666028,fun f=>if f=126943 then 2/16248702 else if f=524221 then 2/129666028 else if f=524287 then 2/16777182 else if f=4194271 then 2/33554166 else if f=8662657 then 2/17325312 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_95 : Impossible ⟨4194271,0,633825300114114700748351602688,{223,19423,126943,524221,524287,4194271}⟩ := by
    apply certify (h:=⟨16248703,123528659,25,2/123528658,fun f=>if f=223 then 2/116916222 else if f=19423 then 2/123528658 else if f=126943 then 2/16248702 else if f=524221 then 2/123528658 else if f=524287 then 2/16777182 else if f=4194271 then 2/33554166 else 0⟩) (kids:=[⟨8662657,0,1267650600228229401496703205376,{126943,524221,524287,4194271,8662657}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_94
  have node_1_96 : Impossible ⟨524287,0,19807040628566084398385987584,{223,19423,126943,131071,524221,524287}⟩ := by
    apply certify (h:=⟨8662657,95424496,25,2/95424495,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/67108350 else if f=524221 then 2/95424495 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,39614081257132168796771975168,{223,19423,126943,131071,524221,1048573}⟩,⟨4194271,0,633825300114114700748351602688,{223,19423,126943,524221,524287,4194271}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_93
    · exact node_1_95
  have node_1_97 : Impossible ⟨524221,0,37778931862957161709568,{223,19423,126943,131071,524221}⟩ := by
    apply certify (h:=⟨4194271,30453807,23,2/30453806,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=524221 then 2/30453806 else 0⟩) (kids:=[⟨524287,0,19807040628566084398385987584,{223,19423,126943,131071,524221,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_96
  have node_1_98 : Impossible ⟨1048573,0,19807040628566084398385987584,{223,19423,126943,131071,262111,1048573}⟩ := by
    apply certify (h:=⟨4194271,49953506,23,2/49953505,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=262111 then 2/49953505 else if f=1048573 then 2/49953505 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_99 : Impossible ⟨524287,0,9903520314283042199192993792,{223,19423,126943,131071,262111,524287}⟩ := by
    apply certify (h:=⟨4194271,33834814,23,2/33834813,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=262111 then 2/33834813 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,19807040628566084398385987584,{223,19423,126943,131071,262111,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_98
  have node_1_100 : Impossible ⟨262111,0,18889465931478580854784,{223,19423,126943,131071,262111}⟩ := by
    apply certify (h:=⟨4194271,18507556,23,2/18507555,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=262111 then 2/18507555 else 0⟩) (kids:=[⟨524221,0,37778931862957161709568,{223,19423,126943,131071,524221}⟩,⟨524287,0,9903520314283042199192993792,{223,19423,126943,131071,262111,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_97
    · exact node_1_99
  have node_1_101 : Impossible ⟨131071,0,590295810358705651712,{223,8191,19423,126943,131071}⟩ := by
    apply certify (h:=⟨524287,10371026,19,2/10371025,fun f=>if f=223 then 2/8662656 else if f=8191 then 2/1048446 else if f=19423 then 2/8662656 else if f=126943 then 2/10371025 else if f=131071 then 2/4194270 else 0⟩) (kids:=[⟨155383,0,4722366482869645213696,{223,8191,126943,131071,155383}⟩,⟨262111,0,18889465931478580854784,{223,19423,126943,131071,262111}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_84
    · exact node_1_100
  have node_1_102 : Impossible ⟨1048573,0,2417851639229258349412352,{223,126943,155383,524221,1048573}⟩ := by
    apply certify (h:=⟨16248703,69875454,25,2/69875453,fun f=>if f=223 then 2/69875453 else if f=126943 then 2/16248702 else if f=155383 then 2/69875453 else if f=524221 then 2/69875453 else if f=1048573 then 2/69875453 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_103 : Impossible ⟨524287,0,1208925819614629174706176,{223,126943,155383,524221,524287}⟩ := by
    apply certify (h:=⟨16248703,40148445,25,2/40148444,fun f=>if f=223 then 2/40148444 else if f=126943 then 2/16248702 else if f=155383 then 2/40148444 else if f=524221 then 2/40148444 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,2417851639229258349412352,{223,126943,155383,524221,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_102
  have node_1_104 : Impossible ⟨524221,0,2305843009213693952,{223,126943,155383,524221}⟩ := by
    apply certify (h:=⟨16248703,19281638,25,2/19281637,fun f=>if f=223 then 2/19281637 else if f=126943 then 2/16248702 else if f=155383 then 2/19281637 else if f=524221 then 2/19281637 else 0⟩) (kids:=[⟨524287,0,1208925819614629174706176,{223,126943,155383,524221,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_103
  have node_1_105 : Impossible ⟨262111,0,1152921504606846976,{223,126943,155383,262111}⟩ := by
    apply certify (h:=⟨524287,13208718,19,2/13208717,fun f=>if f=223 then 2/13208717 else if f=126943 then 2/13208717 else if f=155383 then 2/13208717 else if f=262111 then 2/13208717 else 0⟩) (kids:=[⟨524221,0,2305843009213693952,{223,126943,155383,524221}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_104
  have node_1_106 : Impossible ⟨155383,0,36028797018963968,{223,8191,126943,155383}⟩ := by
    apply certify (h:=⟨524287,8103937,19,2/8103936,fun f=>if f=223 then 2/8103936 else if f=8191 then 2/1048446 else if f=126943 then 2/8103936 else if f=155383 then 2/8103936 else 0⟩) (kids:=[⟨262111,0,1152921504606846976,{223,126943,155383,262111}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_105
  have node_1_107 : Impossible ⟨126943,0,4503599627370496,{223,8191,19423,126943}⟩ := by
    apply certify (h:=⟨262111,4905763,19,2/4905762,fun f=>if f=223 then 2/4905762 else if f=8191 then 2/262110 else if f=19423 then 2/4905762 else if f=126943 then 2/4905762 else 0⟩) (kids:=[⟨131071,0,590295810358705651712,{223,8191,19423,126943,131071}⟩,⟨155383,0,36028797018963968,{223,8191,126943,155383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_101
    · exact node_1_106
  have node_1_108 : Impossible ⟨4194271,0,633825300114114700748351602688,{155383,524221,1048573,1769281,4194271}⟩ := by
    apply certify (h:=⟨14154247,122869984,25,2/122869983,fun f=>if f=155383 then 2/122869983 else if f=524221 then 2/122869983 else if f=1048573 then 2/122869983 else if f=1769281 then 2/14154246 else if f=4194271 then 2/33554166 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_109 : Impossible ⟨1769281,0,19807040628566084398385987584,{131071,155383,524221,1048573,1769281}⟩ := by
    apply certify (h:=⟨14154247,92697325,25,2/92697324,fun f=>if f=131071 then 2/67108350 else if f=155383 then 2/92697324 else if f=524221 then 2/92697324 else if f=1048573 then 2/92697324 else if f=1769281 then 2/14154246 else 0⟩) (kids:=[⟨4194271,0,633825300114114700748351602688,{155383,524221,1048573,1769281,4194271}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_108
  have node_1_110 : Impossible ⟨2031103,0,5070602400912917605986812821504,{223,131071,155383,524221,1048573,2031103}⟩ := by
    apply certify (h:=⟨4194271,95807492,23,2/95807491,fun f=>if f=223 then 2/95807491 else if f=131071 then 2/4194270 else if f=155383 then 2/95807491 else if f=524221 then 2/95807491 else if f=1048573 then 2/95807491 else if f=2031103 then 2/16248822 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_111 : Impossible ⟨1048573,0,9903520314283042199192993792,{223,3967,131071,155383,524221,1048573}⟩ := by
    apply certify (h:=⟨4194271,65099832,23,2/65099831,fun f=>if f=223 then 2/7077126 else if f=3967 then 2/7077126 else if f=131071 then 2/4194270 else if f=155383 then 2/65099831 else if f=524221 then 2/65099831 else if f=1048573 then 2/65099831 else 0⟩) (kids:=[⟨1769281,0,19807040628566084398385987584,{131071,155383,524221,1048573,1769281}⟩,⟨2031103,0,5070602400912917605986812821504,{223,131071,155383,524221,1048573,2031103}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_109
    · exact node_1_110
  have node_1_112 : Impossible ⟨1769281,0,9903520314283042199192993792,{131071,155383,524221,524287,1769281}⟩ := by
    apply certify (h:=⟨4194271,46763523,23,2/46763522,fun f=>if f=131071 then 2/4194270 else if f=155383 then 2/46763522 else if f=524221 then 2/46763522 else if f=524287 then 2/16777182 else if f=1769281 then 2/14154246 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_113 : Impossible ⟨2031103,0,2535301200456458802993406410752,{223,131071,155383,524221,524287,2031103}⟩ := by
    apply certify (h:=⟨4194271,50064211,23,2/50064210,fun f=>if f=223 then 2/50064210 else if f=131071 then 2/4194270 else if f=155383 then 2/50064210 else if f=524221 then 2/50064210 else if f=524287 then 2/16777182 else if f=2031103 then 2/16248822 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_114 : Impossible ⟨524287,0,4951760157141521099596496896,{223,3967,131071,155383,524221,524287}⟩ := by
    apply certify (h:=⟨4194271,40164241,23,2/40164240,fun f=>if f=223 then 2/7077126 else if f=3967 then 2/7077126 else if f=131071 then 2/4194270 else if f=155383 then 2/40164240 else if f=524221 then 2/40164240 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,9903520314283042199192993792,{223,3967,131071,155383,524221,1048573}⟩,⟨1769281,0,9903520314283042199192993792,{131071,155383,524221,524287,1769281}⟩,⟨2031103,0,2535301200456458802993406410752,{223,131071,155383,524221,524287,2031103}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact node_1_111
    · exact node_1_112
    · exact node_1_113
  have node_1_115 : Impossible ⟨524221,0,9444732965739290427392,{223,3967,131071,155383,524221}⟩ := by
    apply certify (h:=⟨1769281,20467939,21,2/20467938,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=131071 then 2/4194270 else if f=155383 then 2/20467938 else if f=524221 then 2/20467938 else 0⟩) (kids:=[⟨524287,0,4951760157141521099596496896,{223,3967,131071,155383,524221,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_114
  have node_1_116 : Impossible ⟨1769281,0,9903520314283042199192993792,{131071,155383,262111,1048573,1769281}⟩ := by
    apply certify (h:=⟨4194271,31266407,23,2/31266406,fun f=>if f=131071 then 2/4194270 else if f=155383 then 2/31266406 else if f=262111 then 2/31266406 else if f=1048573 then 2/31266406 else if f=1769281 then 2/14154246 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_117 : Impossible ⟨1048573,0,4951760157141521099596496896,{223,3967,131071,155383,262111,1048573}⟩ := by
    apply certify (h:=⟨2031103,29038635,21,2/29038634,fun f=>if f=223 then 2/7077126 else if f=3967 then 2/2031102 else if f=131071 then 2/4194270 else if f=155383 then 2/29038634 else if f=262111 then 2/29038634 else if f=1048573 then 2/29038634 else 0⟩) (kids:=[⟨1769281,0,9903520314283042199192993792,{131071,155383,262111,1048573,1769281}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_116
  have node_1_118 : Impossible ⟨524287,0,2475880078570760549798248448,{223,3967,131071,155383,262111,524287}⟩ := by
    apply certify (h:=⟨1769281,22740913,21,2/22740912,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=131071 then 2/4194270 else if f=155383 then 2/22740912 else if f=262111 then 2/22740912 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,4951760157141521099596496896,{223,3967,131071,155383,262111,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_117
  have node_1_119 : Impossible ⟨262111,0,4722366482869645213696,{223,3967,131071,155383,262111}⟩ := by
    apply certify (h:=⟨1769281,14275062,21,2/14275061,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=131071 then 2/4194270 else if f=155383 then 2/14275061 else if f=262111 then 2/14275061 else 0⟩) (kids:=[⟨524221,0,9444732965739290427392,{223,3967,131071,155383,524221}⟩,⟨524287,0,2475880078570760549798248448,{223,3967,131071,155383,262111,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_115
    · exact node_1_118
  have node_1_120 : Impossible ⟨155383,0,147573952589676412928,{223,3967,8191,131071,155383}⟩ := by
    apply certify (h:=⟨524287,8893422,19,2/8893421,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/1048446 else if f=131071 then 2/4194270 else if f=155383 then 2/8893421 else 0⟩) (kids:=[⟨262111,0,4722366482869645213696,{223,3967,131071,155383,262111}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_119
  have node_1_121 : Impossible ⟨131071,0,18446744073709551616,{223,3967,8191,19423,131071}⟩ := by
    apply certify (h:=⟨262111,5436279,19,2/5436278,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/262110 else if f=19423 then 2/5436278 else if f=131071 then 2/4194270 else 0⟩) (kids:=[⟨155383,0,147573952589676412928,{223,3967,8191,131071,155383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_120
  have node_1_122 : Impossible ⟨155383,0,1125899906842624,{223,3967,8191,155383}⟩ := by
    apply certify (h:=⟨262111,4507257,19,2/4507256,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/262110 else if f=155383 then 2/4507256 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_123 : Impossible ⟨19423,0,140737488355328,{223,3967,8191,19423}⟩ := by
    apply certify (h:=⟨262111,3307875,19,2/3307874,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/262110 else if f=19423 then 2/3307874 else 0⟩) (kids:=[⟨126943,0,4503599627370496,{223,8191,19423,126943}⟩,⟨131071,0,18446744073709551616,{223,3967,8191,19423,131071}⟩,⟨155383,0,1125899906842624,{223,3967,8191,155383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact node_1_107
    · exact node_1_121
    · exact node_1_122
  have node_1_124 : Impossible ⟨8191,0,4398046511104,{223,607,3967,8191}⟩ := by
    apply certify (h:=⟨126943,1057276,17,2/1057275,fun f=>if f=223 then 2/1057275 else if f=607 then 2/1057275 else if f=3967 then 2/126942 else if f=8191 then 2/262110 else 0⟩) (kids:=[⟨16381,0,8796093022208,{223,607,3967,16381}⟩,⟨19423,0,140737488355328,{223,3967,8191,19423}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_41
    · exact node_1_123
  have node_1_125 : Impossible ⟨19423,0,17179869184,{223,3967,19423}⟩ := by
    apply certify (h:=⟨126943,478626,17,2/478625,fun f=>if f=223 then 2/478625 else if f=3967 then 2/126942 else if f=19423 then 2/155382 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_126 : Impossible ⟨3967,0,536870912,{223,607,3967}⟩ := by
    apply certify (h:=⟨126943,354024,17,2/354023,fun f=>if f=223 then 2/354023 else if f=607 then 2/354023 else if f=3967 then 2/126942 else 0⟩) (kids:=[⟨7933,0,1073741824,{223,607,7933}⟩,⟨8191,0,4398046511104,{223,607,3967,8191}⟩,⟨19423,0,17179869184,{223,3967,19423}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact node_1_33
    · exact node_1_124
    · exact node_1_125
  have node_1_127 : Impossible ⟨16381,0,68719476736,{31,223,607,16381}⟩ := by
    apply certify (h:=⟨19423,300034,15,2/300033,fun f=>if f=31 then 2/37632 else if f=223 then 2/300033 else if f=607 then 2/19422 else if f=16381 then 2/300033 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_128 : Impossible ⟨8191,0,34359738368,{31,223,607,8191}⟩ := by
    apply certify (h:=⟨19423,244154,15,2/244153,fun f=>if f=31 then 2/37632 else if f=223 then 2/244153 else if f=607 then 2/19422 else if f=8191 then 2/244153 else 0⟩) (kids:=[⟨16381,0,68719476736,{31,223,607,16381}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_127
  have node_1_129 : Impossible ⟨607,0,4194304,{31,223,607}⟩ := by
    apply certify (h:=⟨19423,155662,15,2/155661,fun f=>if f=31 then 2/37632 else if f=223 then 2/155661 else if f=607 then 2/19422 else 0⟩) (kids:=[⟨991,0,134217728,{223,607,991}⟩,⟨1213,0,8388608,{31,223,1213}⟩,⟨1783,0,33554432,{31,607,1783}⟩,⟨3967,0,536870912,{223,607,3967}⟩,⟨8191,0,34359738368,{31,223,607,8191}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact node_1_17
    · exact node_1_18
    · exact node_1_19
    · exact node_1_126
    · exact node_1_128
  have node_1_130 : Impossible ⟨7927,0,268435456,{19,1783,7927}⟩ := by
    apply certify (h:=⟨8191,174828,13,2/174827,fun f=>if f=19 then 2/174827 else if f=1783 then 2/174827 else if f=7927 then 2/174827 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_131 : Impossible ⟨1783,0,33554432,{19,991,1783}⟩ := by
    apply certify (h:=⟨8191,132959,13,2/132958,fun f=>if f=19 then 2/37656 else if f=991 then 2/37656 else if f=1783 then 2/132958 else 0⟩) (kids:=[⟨7927,0,268435456,{19,1783,7927}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_130
  have node_1_132 : Impossible ⟨991,0,4194304,{19,223,991}⟩ := by
    apply certify (h:=⟨7927,64414,13,2/64413,fun f=>if f=19 then 2/37656 else if f=223 then 2/64413 else if f=991 then 2/7926 else 0⟩) (kids:=[⟨1783,0,33554432,{19,991,1783}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_131
  have node_1_133 : Impossible ⟨1783,0,1048576,{19,31,1783}⟩ := by
    apply certify (h:=⟨3967,45632,13,2/45631,fun f=>if f=19 then 2/45631 else if f=31 then 2/3966 else if f=1783 then 2/45631 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_134 : Impossible ⟨223,0,131072,{19,31,223}⟩ := by
    apply certify (h:=⟨3967,33434,13,2/33433,fun f=>if f=19 then 2/33433 else if f=31 then 2/3966 else if f=223 then 2/33433 else 0⟩) (kids:=[⟨607,0,4194304,{31,223,607}⟩,⟨991,0,4194304,{19,223,991}⟩,⟨1783,0,1048576,{19,31,1783}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact node_1_129
    · exact node_1_132
    · exact node_1_133
  have node_1_135 : Impossible ⟨1213,0,524288,{433,1213}⟩ := by
    apply certify (h:=⟨3463,33490,13,2/33489,fun f=>if f=433 then 2/3462 else if f=1213 then 2/33489 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_136 : Impossible ⟨607,0,262144,{433,607}⟩ := by
    apply certify (h:=⟨3463,22955,13,2/22954,fun f=>if f=433 then 2/3462 else if f=607 then 2/19422 else 0⟩) (kids:=[⟨1213,0,524288,{433,1213}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_135
  have node_1_137 : Impossible ⟨433,0,8192,{19,433}⟩ := by
    apply certify (h:=⟨3463,14104,13,2/14103,fun f=>if f=19 then 2/14103 else if f=433 then 2/3462 else 0⟩) (kids:=[⟨607,0,262144,{433,607}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_136
  have node_1_138 : Impossible ⟨991,0,4194304,{7,607,991}⟩ := by
    apply certify (h:=⟨1213,17913,11,2/17912,fun f=>if f=7 then 2/3582 else if f=607 then 2/1212 else if f=991 then 2/7926 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_139 : Impossible ⟨607,0,131072,{7,31,607}⟩ := by
    apply certify (h:=⟨1213,14251,11,2/14250,fun f=>if f=7 then 2/3582 else if f=31 then 2/3966 else if f=607 then 2/1212 else 0⟩) (kids:=[⟨991,0,4194304,{7,607,991}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_138
  have node_1_140 : Impossible ⟨991,0,131072,{7,19,991}⟩ := by
    apply certify (h:=⟨1063,12622,11,2/12621,fun f=>if f=7 then 2/1062 else if f=19 then 2/1062 else if f=991 then 2/7926 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_141 : Impossible ⟨31,0,4096,{7,19,31}⟩ := by
    apply certify (h:=⟨1063,10690,11,2/10689,fun f=>if f=7 then 2/1062 else if f=19 then 2/1062 else if f=31 then 2/3966 else 0⟩) (kids:=[⟨37,0,8192,{7,31,37}⟩,⟨61,0,8192,{7,19,61}⟩,⟨127,0,524288,{7,19,31,127}⟩,⟨151,0,32768,{7,31,151}⟩,⟨223,0,131072,{19,31,223}⟩,⟨433,0,8192,{19,433}⟩,⟨607,0,131072,{7,31,607}⟩,⟨991,0,131072,{7,19,991}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact node_1_13
    · exact node_1_14
    · exact node_1_15
    · exact node_1_16
    · exact node_1_134
    · exact node_1_137
    · exact node_1_139
    · exact node_1_140
  have node_1_142 : Impossible ⟨73,0,512,{7,73}⟩ := abundant _ (by decide +kernel)
  have node_1_143 : Impossible ⟨223,0,1048576,{37,127,223}⟩ := abundant _ (by decide +kernel)
  have node_1_144 : Impossible ⟨127,0,32768,{7,37,127}⟩ := by
    apply certify (h:=⟨1777,18421,11,2/18420,fun f=>if f=7 then 2/1776 else if f=37 then 2/8286 else if f=127 then 2/1776 else 0⟩) (kids:=[⟨223,0,1048576,{37,127,223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_143
  have node_1_145 : Impossible ⟨223,0,8192,{37,223}⟩ := by
    apply certify (h:=⟨1783,8391,11,2/8390,fun f=>if f=37 then 2/8390 else if f=223 then 2/1782 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_146 : Impossible ⟨37,0,256,{7,37}⟩ := by
    apply certify (h:=⟨3583,5181,13,2/5180,fun f=>if f=7 then 2/3582 else if f=37 then 2/5180 else 0⟩) (kids:=[⟨73,0,512,{7,73}⟩,⟨127,0,32768,{7,37,127}⟩,⟨223,0,8192,{37,223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact node_1_142
    · exact node_1_144
    · exact node_1_145
  have node_1_147 : Impossible ⟨127,0,16384,{7,19,127}⟩ := by
    apply certify (h:=⟨151,2333,9,2/2332,fun f=>if f=7 then 2/222 else if f=19 then 2/150 else if f=127 then 2/1776 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_148 : Impossible ⟨19,0,128,{7,19}⟩ := by
    apply certify (h:=⟨151,1597,9,2/1596,fun f=>if f=7 then 2/222 else if f=19 then 2/150 else 0⟩) (kids:=[⟨31,0,4096,{7,19,31}⟩,⟨37,0,256,{7,37}⟩,⟨127,0,16384,{7,19,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact node_1_141
    · exact node_1_146
    · exact node_1_147
  have node_1_149 : Impossible ⟨487,0,4294967296,{127,223,313,487}⟩ := by
    apply certify (h:=⟨1783,15677,11,2/15676,fun f=>if f=127 then 2/15676 else if f=223 then 2/1782 else if f=313 then 2/2502 else if f=487 then 2/15582 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_150 : Impossible ⟨313,0,536870912,{61,127,223,313}⟩ := by
    apply certify (h:=⟨1783,11202,11,2/11201,fun f=>if f=61 then 2/1950 else if f=127 then 2/11201 else if f=223 then 2/1782 else if f=313 then 2/2502 else 0⟩) (kids:=[⟨487,0,4294967296,{127,223,313,487}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_149
  have node_1_151 : Impossible ⟨487,0,2147483648,{127,157,223,487}⟩ := by
    apply certify (h:=⟨1783,9672,11,2/9671,fun f=>if f=127 then 2/9671 else if f=157 then 2/5022 else if f=223 then 2/1782 else if f=487 then 2/9671 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_152 : Impossible ⟨223,0,268435456,{61,127,157,223}⟩ := by
    apply certify (h:=⟨1783,7764,11,2/7763,fun f=>if f=61 then 2/1950 else if f=127 then 2/7763 else if f=157 then 2/5022 else if f=223 then 2/1782 else 0⟩) (kids:=[⟨313,0,536870912,{61,127,223,313}⟩,⟨487,0,2147483648,{127,157,223,487}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_150
    · exact node_1_151
  have node_1_153 : Impossible ⟨487,0,134217728,{7,127,313,487}⟩ := by
    apply certify (h:=⟨1777,8382,11,2/8381,fun f=>if f=7 then 2/1776 else if f=127 then 2/1776 else if f=313 then 2/2502 else if f=487 then 2/8381 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_154 : Impossible ⟨313,0,16777216,{7,61,127,313}⟩ := by
    apply certify (h:=⟨853,6912,11,2/6911,fun f=>if f=7 then 2/852 else if f=61 then 2/852 else if f=127 then 2/1776 else if f=313 then 2/2502 else 0⟩) (kids:=[⟨487,0,134217728,{7,127,313,487}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_153
  have node_1_155 : Impossible ⟨157,0,8388608,{7,61,127,157}⟩ := by
    apply certify (h:=⟨487,5434,9,2/5433,fun f=>if f=7 then 2/852 else if f=61 then 2/486 else if f=127 then 2/1776 else if f=157 then 2/5022 else 0⟩) (kids:=[⟨223,0,268435456,{61,127,157,223}⟩,⟨313,0,16777216,{7,61,127,313}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_152
    · exact node_1_154
  have node_1_156 : Impossible ⟨223,0,134217728,{61,79,127,223}⟩ := by
    apply certify (h:=⟨487,4829,9,2/4828,fun f=>if f=61 then 2/486 else if f=79 then 2/630 else if f=127 then 2/4828 else if f=223 then 2/1782 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_157 : Impossible ⟨127,0,4194304,{7,61,79,127}⟩ := by
    apply certify (h:=⟨487,3818,9,2/3817,fun f=>if f=7 then 2/852 else if f=61 then 2/486 else if f=79 then 2/630 else if f=127 then 2/1776 else 0⟩) (kids:=[⟨157,0,8388608,{7,61,127,157}⟩,⟨223,0,134217728,{61,79,127,223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_155
    · exact node_1_156
  have node_1_158 : Impossible ⟨223,0,2097152,{61,157,223}⟩ := by
    apply certify (h:=⟨313,3882,9,2/3881,fun f=>if f=61 then 2/486 else if f=157 then 2/312 else if f=223 then 2/1782 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_159 : Impossible ⟨157,0,65536,{7,61,157}⟩ := by
    apply certify (h:=⟨313,3123,9,2/3122,fun f=>if f=7 then 2/852 else if f=61 then 2/486 else if f=157 then 2/312 else 0⟩) (kids:=[⟨223,0,2097152,{61,157,223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_158
  have node_1_160 : Impossible ⟨79,0,32768,{7,61,79}⟩ := by
    apply certify (h:=⟨223,2447,9,2/2446,fun f=>if f=7 then 2/222 else if f=61 then 2/486 else if f=79 then 2/630 else 0⟩) (kids:=[⟨127,0,4194304,{7,61,79,127}⟩,⟨157,0,65536,{7,61,157}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_157
    · exact node_1_159
  have node_1_161 : Impossible ⟨139,0,1048576,{61,127,139}⟩ := by
    apply certify (h:=⟨277,2668,9,2/2667,fun f=>if f=61 then 2/486 else if f=127 then 2/2667 else if f=139 then 2/276 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_162 : Impossible ⟨127,0,262144,{5,7,61,127}⟩ := by
    apply certify (h:=⟨223,2410,9,2/2409,fun f=>if f=5 then 2/1278 else if f=7 then 2/222 else if f=61 then 2/486 else if f=127 then 2/1776 else 0⟩) (kids:=[⟨139,0,1048576,{61,127,139}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_161
  have node_1_163 : Impossible ⟨61,0,2048,{5,7,61}⟩ := by
    apply certify (h:=⟨139,1718,9,2/1717,fun f=>if f=5 then 2/138 else if f=7 then 2/138 else if f=61 then 2/486 else 0⟩) (kids:=[⟨79,0,32768,{7,61,79}⟩,⟨127,0,262144,{5,7,61,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_160
    · exact node_1_162
  have node_1_164 : Impossible ⟨127,0,2097152,{7,31,79,127}⟩ := by
    apply certify (h:=⟨157,2177,9,2/2176,fun f=>if f=7 then 2/222 else if f=31 then 2/432 else if f=79 then 2/156 else if f=127 then 2/1776 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_165 : Impossible ⟨79,0,16384,{7,31,79}⟩ := by
    apply certify (h:=⟨157,1582,9,2/1581,fun f=>if f=7 then 2/222 else if f=31 then 2/432 else if f=79 then 2/156 else 0⟩) (kids:=[⟨127,0,2097152,{7,31,79,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_164
  have node_1_166 : Impossible ⟨31,0,1024,{5,7,31}⟩ := by
    apply certify (h:=⟨127,1246,7,2/1245,fun f=>if f=5 then 2/138 else if f=7 then 2/138 else if f=31 then 2/432 else 0⟩) (kids:=[⟨61,0,2048,{5,7,61}⟩,⟨79,0,16384,{7,31,79}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_163
    · exact node_1_165
  have node_1_167 : Impossible ⟨7,0,32,{5,7}⟩ := by
    apply certify (h:=⟨79,701,7,2/700,fun f=>if f=5 then 2/78 else if f=7 then 2/138 else 0⟩) (kids:=[⟨13,0,64,{5,13}⟩,⟨19,0,128,{7,19}⟩,⟨31,0,1024,{5,7,31}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact node_1_12
    · exact node_1_148
    · exact node_1_166
  have node_1_168 : Impossible ⟨19,0,16,{19}⟩ := by
    apply certify (h:=⟨31,317,5,2/316,fun f=>if f=19 then 2/36 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_169 : Impossible ⟨5,0,4,{5}⟩ := by
    apply certify (h:=⟨31,251,5,2/250,fun f=>if f=5 then 2/78 else 0⟩) (kids:=[⟨7,0,32,{5,7}⟩,⟨19,0,16,{19}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_167
    · exact node_1_168
  have node_1_170 : Impossible ⟨103,0,262144,{43,61,103}⟩ := by
    apply certify (h:=⟨127,2357,7,2/2356,fun f=>if f=43 then 2/2356 else if f=61 then 2/486 else if f=103 then 2/822 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_171 : Impossible ⟨61,0,32768,{13,43,61}⟩ := by
    apply certify (h:=⟨127,1794,7,2/1793,fun f=>if f=13 then 2/1116 else if f=43 then 2/1116 else if f=61 then 2/486 else 0⟩) (kids:=[⟨103,0,262144,{43,61,103}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_170
  have node_1_172 : Impossible ⟨43,0,16384,{13,31,43}⟩ := by
    apply certify (h:=⟨103,1284,7,2/1283,fun f=>if f=13 then 2/102 else if f=31 then 2/990 else if f=43 then 2/1116 else 0⟩) (kids:=[⟨61,0,32768,{13,43,61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_171
  have node_1_173 : Impossible ⟨61,0,8192,{11,13,61}⟩ := by
    apply certify (h:=⟨103,1150,7,2/1149,fun f=>if f=11 then 2/570 else if f=13 then 2/102 else if f=61 then 2/486 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_174 : Impossible ⟨31,0,4096,{11,13,31}⟩ := by
    apply certify (h:=⟨103,921,7,2/920,fun f=>if f=11 then 2/570 else if f=13 then 2/102 else if f=31 then 2/920 else 0⟩) (kids:=[⟨43,0,16384,{13,31,43}⟩,⟨61,0,8192,{11,13,61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_172
    · exact node_1_173
  have node_1_175 : Impossible ⟨13,0,128,{11,13}⟩ := by
    apply certify (h:=⟨43,573,7,2/572,fun f=>if f=11 then 2/42 else if f=13 then 2/102 else 0⟩) (kids:=[⟨31,0,4096,{11,13,31}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_174
  have node_1_176 : Impossible ⟨11,0,64,{7,11}⟩ := by
    apply certify (h:=⟨31,356,5,2/355,fun f=>if f=7 then 2/222 else if f=11 then 2/42 else 0⟩) (kids:=[⟨13,0,128,{11,13}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_1_175
  have node_1_177 : Impossible ⟨13,1,32,{13}⟩ := by
    apply certify (h:=⟨31,335,5,2/46,fun f=>if f=13 then 2/102 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_1_178 : Impossible ⟨7,1,16,{7}⟩ := by
    apply certify (h:=⟨23,253,5,2/22,fun f=>if f=7 then 2/40 else 0⟩) (kids:=[⟨11,0,64,{7,11}⟩,⟨13,1,32,{13}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_176
    · exact node_1_177
  have node_1_179 : Impossible ⟨3,1,2,∅⟩ := by
    apply certify (h:=⟨11,151,5,2/10,fun f=>0⟩) (kids:=[⟨5,0,4,{5}⟩,⟨7,1,16,{7}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_1_169
    · exact node_1_178
  exact node_1_179
end SevenComponents
namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem charge2_impossible : Impossible ⟨3,2,8,∅⟩ := by
  have node_2_0 : Impossible ⟨5,1,16,{5}⟩ := abundant _ (by decide +kernel)
  have node_2_1 : Impossible ⟨7,2,64,{7}⟩ := abundant _ (by decide +kernel)
  have node_2_2 : Impossible ⟨31,1,1024,{11,31}⟩ := abundant _ (by decide +kernel)
  have node_2_3 : Impossible ⟨47,0,2048,{43,47}⟩ := abundant _ (by decide +kernel)
  have node_2_4 : Impossible ⟨127,1,16384,{43,127}⟩ := abundant _ (by decide +kernel)
  have node_2_5 : Impossible ⟨191,0,8192,{43,191}⟩ := by
    apply certify (h:=⟨5503,23466,13,2/23465,fun f=>if f=43 then 2/5502 else if f=191 then 2/23465 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_2_6 : Impossible ⟨257,0,256,{257}⟩ := by
    apply certify (h:=⟨4111,12851,13,2/12850,fun f=>if f=257 then 2/4110 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_2_7 : Impossible ⟨383,0,16384,{43,383}⟩ := by
    apply certify (h:=⟨1531,11626,11,2/11625,fun f=>if f=43 then 2/5502 else if f=383 then 2/1530 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_2_8 : Impossible ⟨43,1,128,{43}⟩ := by
    apply certify (h:=⟨1031,7741,11,2/6142,fun f=>if f=43 then 2/1030 else 0⟩) (kids:=[⟨47,0,2048,{43,47}⟩,⟨127,1,16384,{43,127}⟩,⟨191,0,8192,{43,191}⟩,⟨257,0,256,{257}⟩,⟨383,0,16384,{43,383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact node_2_3
    · exact node_2_4
    · exact node_2_5
    · exact node_2_6
    · exact node_2_7
  have node_2_9 : Impossible ⟨6007,0,8388608,{11,127,6007}⟩ := by
    apply certify (h:=⟨8191,185249,13,2/185248,fun f=>if f=11 then 2/185248 else if f=127 then 2/185248 else if f=6007 then 2/185248 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_2_10 : Impossible ⟨751,0,1048576,{11,127,751}⟩ := by
    apply certify (h:=⟨8191,128617,13,2/128616,fun f=>if f=11 then 2/128616 else if f=127 then 2/128616 else if f=751 then 2/128616 else 0⟩) (kids:=[⟨6007,0,8388608,{11,127,6007}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_2_9
  have node_2_11 : Impossible ⟨1033,0,131072,{127,1033}⟩ := by
    apply certify (h:=⟨8191,66147,13,2/66146,fun f=>if f=127 then 2/66146 else if f=1033 then 2/8262 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_2_12 : Impossible ⟨127,0,65536,{11,47,127}⟩ := by
    apply certify (h:=⟨8191,37367,13,2/37366,fun f=>if f=11 then 2/37366 else if f=47 then 2/37366 else if f=127 then 2/37366 else 0⟩) (kids:=[⟨751,0,1048576,{11,127,751}⟩,⟨1033,0,131072,{127,1033}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_2_10
    · exact node_2_11
  have node_2_13 : Impossible ⟨47,0,512,{11,47}⟩ := by
    apply certify (h:=⟨751,6205,11,2/6204,fun f=>if f=11 then 2/1032 else if f=47 then 2/750 else 0⟩) (kids:=[⟨127,0,65536,{11,47,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_2_12
  have node_2_14 : Impossible ⟨131,0,16384,{127,131}⟩ := by
    apply certify (h:=⟨523,3946,11,2/3945,fun f=>if f=127 then 2/3945 else if f=131 then 2/522 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_2_15 : Impossible ⟨191,0,262144,{11,127,191}⟩ := by
    apply certify (h:=⟨3990,3989,13,2/3988,fun f=>if f=11 then 2/3988 else if f=127 then 2/3988 else if f=191 then 2/3988 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_2_16 : Impossible ⟨127,1,4096,{11,127}⟩ := by
    apply certify (h:=⟨263,3089,9,2/382,fun f=>if f=11 then 2/262 else if f=127 then 2/760 else 0⟩) (kids:=[⟨131,0,16384,{127,131}⟩,⟨191,0,262144,{11,127,191}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_2_14
    · exact node_2_15
  have node_2_17 : Impossible ⟨131,0,128,{131}⟩ := by
    apply certify (h:=⟨523,2184,11,2/2183,fun f=>if f=131 then 2/522 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_2_18 : Impossible ⟨11,1,32,{11}⟩ := by
    apply certify (h:=⟨191,1981,9,2/190,fun f=>if f=11 then 2/262 else 0⟩) (kids:=[⟨31,1,1024,{11,31}⟩,⟨43,1,128,{43}⟩,⟨47,0,512,{11,47}⟩,⟨127,1,4096,{11,127}⟩,⟨131,0,128,{131}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact node_2_2
    · exact node_2_8
    · exact node_2_13
    · exact node_2_16
    · exact node_2_17
  have node_2_19 : Impossible ⟨67,0,4096,{61,67}⟩ := abundant _ (by decide +kernel)
  have node_2_20 : Impossible ⟨487,0,16777216,{127,271,487}⟩ := abundant _ (by decide +kernel)
  have node_2_21 : Impossible ⟨541,0,4194304,{61,127,541}⟩ := abundant _ (by decide +kernel)
  have node_2_22 : Impossible ⟨1951,0,67108864,{127,271,1951}⟩ := by
    apply certify (h:=⟨8191,121447,13,2/121446,fun f=>if f=127 then 2/121446 else if f=271 then 2/34686 else if f=1951 then 2/15606 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_2_23 : Impossible ⟨271,0,2097152,{61,127,271}⟩ := by
    apply certify (h:=⟨8191,64316,13,2/64315,fun f=>if f=61 then 2/15492 else if f=127 then 2/15492 else if f=271 then 2/34686 else 0⟩) (kids:=[⟨487,0,16777216,{127,271,487}⟩,⟨541,0,4194304,{61,127,541}⟩,⟨1951,0,67108864,{127,271,1951}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact node_2_20
    · exact node_2_21
    · exact node_2_22
  have node_2_24 : Impossible ⟨1087,0,67108864,{127,487,1087}⟩ := by
    apply certify (h:=⟨8191,38894,13,2/38893,fun f=>if f=127 then 2/38893 else if f=487 then 2/15582 else if f=1087 then 2/38893 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_2_25 : Impossible ⟨487,0,1048576,{17,127,487}⟩ := by
    apply certify (h:=⟨8191,25762,13,2/25761,fun f=>if f=17 then 2/25761 else if f=127 then 2/25761 else if f=487 then 2/15582 else 0⟩) (kids:=[⟨1087,0,67108864,{127,487,1087}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_2_24
  have node_2_26 : Impossible ⟨127,0,131072,{17,61,127}⟩ := by
    apply certify (h:=⟨1087,14704,11,2/14703,fun f=>if f=17 then 2/1086 else if f=61 then 2/1950 else if f=127 then 2/14703 else 0⟩) (kids:=[⟨271,0,2097152,{61,127,271}⟩,⟨487,0,1048576,{17,127,487}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_2_23
    · exact node_2_25
  have node_2_27 : Impossible ⟨487,0,131072,{271,487}⟩ := by
    apply certify (h:=⟨541,8750,11,2/8749,fun f=>if f=271 then 2/540 else if f=487 then 2/8749 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_2_28 : Impossible ⟨271,0,16384,{61,271}⟩ := by
    apply certify (h:=⟨541,6748,11,2/6747,fun f=>if f=61 then 2/1950 else if f=271 then 2/540 else 0⟩) (kids:=[⟨487,0,131072,{271,487}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_2_27
  have node_2_29 : Impossible ⟨61,0,1024,{17,61}⟩ := by
    apply certify (h:=⟨487,4787,9,2/4786,fun f=>if f=17 then 2/1086 else if f=61 then 2/486 else 0⟩) (kids:=[⟨67,0,4096,{61,67}⟩,⟨127,0,131072,{17,61,127}⟩,⟨271,0,16384,{61,271}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact node_2_19
    · exact node_2_26
    · exact node_2_28
  have node_2_30 : Impossible ⟨127,0,262144,{31,67,127}⟩ := by
    apply certify (h:=⟨991,11294,11,2/11293,fun f=>if f=31 then 2/990 else if f=67 then 2/2142 else if f=127 then 2/7872 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_2_31 : Impossible ⟨67,0,2048,{31,67}⟩ := by
    apply certify (h:=⟨991,4298,11,2/4297,fun f=>if f=31 then 2/990 else if f=67 then 2/2142 else 0⟩) (kids:=[⟨127,0,262144,{31,67,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_2_30
  have node_2_32 : Impossible ⟨127,0,65536,{17,31,127}⟩ := by
    apply certify (h:=⟨271,3364,9,2/3363,fun f=>if f=17 then 2/270 else if f=31 then 2/990 else if f=127 then 2/3363 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_2_33 : Impossible ⟨31,0,512,{17,31}⟩ := by
    apply certify (h:=⟨271,2109,9,2/2108,fun f=>if f=17 then 2/270 else if f=31 then 2/990 else 0⟩) (kids:=[⟨61,0,1024,{17,61}⟩,⟨67,0,2048,{31,67}⟩,⟨127,0,65536,{17,31,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact node_2_29
    · exact node_2_31
    · exact node_2_32
  have node_2_34 : Impossible ⟨17,0,16,{17}⟩ := by
    apply certify (h:=⟨67,851,7,2/850,fun f=>if f=17 then 2/66 else 0⟩) (kids:=[⟨31,0,512,{17,31}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_2_33
  have node_2_35 : Impossible ⟨61,1,8192,{47,61}⟩ := by
    apply certify (h:=⟨127,1473,7,2/190,fun f=>if f=47 then 2/280 else if f=61 then 2/486 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_2_36 : Impossible ⟨47,1,4096,{31,47}⟩ := by
    apply certify (h:=⟨127,1113,7,2/190,fun f=>if f=31 then 2/742 else if f=47 then 2/280 else 0⟩) (kids:=[⟨61,1,8192,{47,61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl
    · exact node_2_35
  have node_2_37 : Impossible ⟨61,2,512,{61}⟩ := by
    apply certify (h:=⟨71,1039,7,2/140,fun f=>if f=61 then 2/486 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp
  have node_2_38 : Impossible ⟨31,2,256,{31}⟩ := by
    apply certify (h:=⟨71,850,7,2/140,fun f=>if f=31 then 2/556 else 0⟩) (kids:=[⟨47,1,4096,{31,47}⟩,⟨61,2,512,{61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact node_2_36
    · exact node_2_37
  have node_2_39 : Impossible ⟨3,2,8,∅⟩ := by
    apply certify (h:=⟨47,541,7,2/46,fun f=>0⟩) (kids:=[⟨5,1,16,{5}⟩,⟨7,2,64,{7}⟩,⟨11,1,32,{11}⟩,⟨17,0,16,{17}⟩,⟨31,2,256,{31}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact node_2_0
    · exact node_2_1
    · exact node_2_18
    · exact node_2_34
    · exact node_2_38
  exact node_2_39
end SevenComponents
namespace SevenComponents
open Finset
theorem component_input : ∀ (h m F : ℕ) (P : Finset ℕ), h=1 ∨ h=2 → 0<F →
    (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F → (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m →
    (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
    F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p) → False := by
  intro h m F P choice pos lo hi pr eq
  have real : Realizes ⟨3,h,2^((3^h).log2),∅⟩ :=
    ⟨F,m,P,pos,lo,hi,fun p hp=>⟨(pr p hp).1,(pr p hp).2.1,(pr p hp).2⟩,by simp,by simpa using eq⟩
  rcases choice with rfl|rfl
  · exact charge1_impossible real
  · exact charge2_impossible real
theorem multiplier_bound (unfeasible : ∀ (h m F : ℕ) (P : Finset ℕ), h=1 ∨ h=2 → 0<F →
    (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F → (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m →
    (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
    F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p) → False)
    {T n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven:n.factorization 3=7)
    (tbig : 100≤T) (zero : ∀ (G Y : ℕ) (P : Finset ℕ), 2^T≤Y → (2^T+1)*G=2^T*Y+1 →
    (∀p∈P,p.Prime ∧ 3<p) → (∃v:ℕ,Y=2^v) → G*(∏p∈P,(p+1))=Y*(∏p∈P,p) → False)
    (res : padicValNat 2 n%(2*T)=T) : padicValNat 2 n ≤ T := by
  classical
  let a:=padicValNat 2 n
  change a%(2*T)=T at res
  change a≤T
  by_contra! greater
  let m:=a/(2*T)
  have hm : a=T*(2*m+1) := by
    have id:=Nat.mod_add_div a (2*T)
    rw [res] at id
    change T+2*T*m=a at id
    linear_combination -id
  have posm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro m0
    simp only [m0,mul_zero,zero_add,mul_one] at hm
    exact (Nat.ne_of_gt greater) hm
  have long : 3*T≤a := by nlinarith only [hm,Nat.mul_le_mul_left T posm]
  obtain ⟨P,pr,balance⟩:=stripped perfect rep seven
  change (2^a+1)*256*(∏p∈P,(p+1))=2^(a+1)*243*(∏p∈P,p) at balance
  have raw : (2^a+1)*(∏p∈P,(p+1))=2^(a-7)*3^5*(∏p∈P,p) := by
    have pow : (2:ℕ)^(a+1)=256*2^(a-7) := by
      calc 2^(a+1)=2^(8+(a-7)) := by congr 1; omega
           _=256*2^(a-7) := by rw [pow_add]; norm_num
    rw [pow] at balance
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<256)
    linear_combination balance
  have fdiv : 2^T+1∣2^a+1 := by
    have odd : Odd (2*m+1) := ⟨m,rfl⟩
    have d:=odd.nat_add_dvd_pow_add_pow (2^T) 1
    simpa only [one_pow,←pow_mul,←hm] using d
  obtain ⟨G,fac⟩:=fdiv
  have eqFG : (2^T+1)*G*(∏p∈P,(p+1))=2^(a-7)*3^5*(∏p∈P,p) := by rw [←fac]; exact raw
  obtain ⟨L,R,_,un,C,D,cd,left,right⟩:=partition_source P (2^T+1) G _ (fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩) eqFG
  obtain ⟨u,h,hu,hh,cform,dform⟩:=dyadic_split cd
  have lp : L⊆P := un ▸ subset_union_left
  have rp : R⊆P := un ▸ subset_union_right
  have fl := source_le (fun p hp=>(pr p (lp hp)).1.pos) left
  have gr := source_le (fun p hp=>(pr p (rp hp)).1.pos) right
  rw [cform] at fl left
  rw [dform] at right
  have upper : (2^u*3^h)*G ≤ 2^(a-7)*3^5 := (Nat.mul_le_mul_left _ gr).trans_eq (by simpa [cform] using cd)
  have norm := normalized hh tbig greater.le fac.symm fl upper
  have compnorm : a-7-u + level (5-h)=a-T := by have := (levels hh).2.2; omega
  obtain ⟨gp,fl,fu,gl,gu⟩ := source_errors tbig greater.le fac.symm
  have ex (h u t F : ℕ) (S : Finset ℕ) (choice : h=1 ∨ h=2) (norm : u+level h=t)
      (pos : 0<F) (lo : (2:ℚ)^t≤(1+1/(2:ℚ)^100)*F) (hi : (F:ℚ)≤(1+2/(2:ℚ)^100)*(2:ℚ)^t)
      (sp:∀p∈S,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))
      (e:F*(∏q∈S,(q+1))=2^u*3^h*(∏q∈S,q)) : False := by
    apply unfeasible h t F S choice pos lo hi sp
    rw [←norm,pow_add]
    change F*2^(level h)*(∏q∈S,(q+1))=2^u*2^(level h)*3^h*(∏q∈S,q)
    linear_combination 2^(level h)*e
  have lf := fun ch => ex h u T (2^T+1) L ch norm (by positivity) (by exact_mod_cast fl) (by exact_mod_cast fu) (fun p hp=>pr p (lp hp)) left
  have rf := fun ch => ex (5-h) (a-7-u) (a-T) G R ch compnorm gp gl gu (fun p hp=>pr p (rp hp)) right
  have hzero (hz:h=0) : False := by
    subst h
    have ll : level 0=0 := by decide
    rw [ll,Nat.add_zero] at norm
    simp [norm] at left
    have impossible := source_le (fun p hp=>(pr p (lp hp)).1.pos) left
    omega
  have hfiv (hh5:h=5) : False := by
    subst h
    have l0 : level (5-5)=0 := by decide
    rw [l0,Nat.add_zero] at compnorm
    simp only [Nat.sub_self,pow_zero,mul_one,compnorm] at right
    have twoT : T≤a-T := by omega
    have ff : (2^T+1)*G=2^T*2^(a-T)+1 := by rw [←pow_add,show T+(a-T)=a by omega]; exact fac.symm
    exact zero G _ R (Nat.pow_le_pow_right (by decide) twoT) ff
        (fun p hp=>⟨(pr p (rp hp)).1,(pr p (rp hp)).2.1⟩) ⟨_,rfl⟩ right
  interval_cases h
  · exact hzero rfl
  · exact lf (by decide)
  · exact lf (by decide)
  · exact rf (by decide)
  · exact rf (by decide)
  · exact hfiv rfl
theorem multiple_residue {a T k : ℕ} (pos:0<T) (odd:Odd k) (fact:a=T*k) : a%(2*T)=T := by
  obtain ⟨j,hj⟩:=odd
  rw [fact,hj,show T*(2*j+1)=T+(2*T)*j by ring,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)
theorem odd_prime_of_component_tables (unfeasible : ∀ (h m F : ℕ) (P : Finset ℕ), h=1 ∨ h=2 → 0<F →
    (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F → (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m →
    (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
    F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p) → False)
    {n : ℕ} (perfect:Erdos1052.IsUnitaryPerfect n)
    (rep:∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven:n.factorization 3=7)
    (large:10000≤padicValNat 2 n) (odd:Odd (padicValNat 2 n)) : (padicValNat 2 n).Prime := by
  let a:=padicValNat 2 n
  change a.Prime
  change 10000≤a at large
  by_contra comp
  let p:=a.minFac
  let T:=a/p
  have pp : p.Prime := Nat.minFac_prime (by omega : a≠1)
  have fac : a=T*p := (Nat.div_mul_cancel (Nat.minFac_dvd a)).symm
  have pT : p≤T := by
    have small := Nat.minFac_sq_le_self (by omega : 0<a) comp
    change p^2≤a at small
    apply Nat.le_of_mul_le_mul_right _ pp.pos
    rw [←fac,←pow_two]; exact small
  have t100 : 100≤T := by
    by_contra! low
    have lim := Nat.mul_le_mul (by omega : T≤99) (pT.trans (by omega : T≤99))
    omega
  have oa := Nat.odd_iff.mp odd
  change a%2=1 at oa
  rw [fac,Nat.mul_mod] at oa
  have tmod : T%2=1 := by
    by_contra! bad
    have e : T%2=0 := by omega
    simp [e] at oa
  have pmod : p%2=1 := by rw [tmod,one_mul,Nat.mod_mod] at oa; exact oa
  have com : ¬(T+1).Prime := by
    intro hp
    have d:2∣T+1 := Nat.dvd_of_mod_eq_zero (by omega)
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d
    omega
  have upper := multiplier_bound unfeasible perfect rep seven t100
    (fun _ _ _=>no_zero_complement (by omega) com) (multiple_residue (by omega) (Nat.odd_iff.mpr pmod) fac)
  change a≤T at upper
  have bigger := Nat.mul_le_mul_left T pp.two_le
  omega
theorem odd_large_prime {n : ℕ} (perfect:Erdos1052.IsUnitaryPerfect n)
    (rep:∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven:n.factorization 3=7)
    (large:10000≤padicValNat 2 n) (odd:Odd (padicValNat 2 n)) : (padicValNat 2 n).Prime :=
  odd_prime_of_component_tables component_input perfect rep seven large odd
end SevenComponents
end E7C0
namespace E7C3
open scoped BigOperators
open E7N0 (Ctx)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
theorem context_of_stripped {a : ℕ} {P : Finset ℕ}
    (ha : a % 2 = 1) (hm : 128 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (E : (2 ^ a + 1) * 256 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 243 * ∏ p ∈ P, p) : Ctx P a := by
  have hP2 : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p hp
    exact ⟨(hP p hp).1, by have := (hP p hp).2; omega⟩
  have h3 : 3 ∉ P := by
    intro h
    have := (hP 3 h).2
    omega
  have E128 : (2 ^ a + 1) * 128 * ∏ p ∈ P, (p + 1) =
      2 ^ a * 243 * ∏ p ∈ P, p := by
    rw [pow_succ] at E
    nlinarith only [E]
  have hseed : 3 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 1) ha
    norm_num at hd
    simpa [add_comm] using hd
  obtain ⟨s1, s3, s6, led⟩ :=
    E7N21.residual_facts (k := 7) (r := 3) (b := 4)
      (by norm_num) hseed (by omega : 7 ≤ a) hP2 h3
      (by norm_num only [show (2 : ℕ) ^ 7 = 128 by norm_num,
        show (3 : ℕ) * 3 ^ 4 = 243 by norm_num]; exact E128)
  exact { hP := hP2, E := E, s1 := s1, s3 := s3, s6 := s6, led := led, hm := hm }
theorem exact_target_of_prime_context_exclusion
    (excluded : ∀ {a : ℕ} {P : Finset ℕ}, Ctx P a → a % 6 = 5 →
      3 ∉ P → (∀ y ∈ ([23,137,547] : List ℕ), y ∉ P) →
      (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → False) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H2 := by
  refine ⟨2 ^ 80, fun n ha5 h hS he hm ha _ _ _ => ?_⟩
  by_contra! hlarge
  have h10000 : 10000 ≤ padicValNat 2 n :=
    (by norm_num : 10000 ≤ (2 : ℕ) ^ 80).trans hlarge.le
  have hp := E7C0.SevenComponents.odd_large_prime
    h hS he h10000 (Nat.odd_iff.mpr ha)
  obtain ⟨P, hP, E⟩ := E7C0.SevenComponents.stripped h hS he
  have hP3 : ∀ p ∈ P, p.Prime ∧ 3 < p := fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩
  have C := context_of_stripped ha (by omega : 128 ≤ padicValNat 2 n) hP3 E
  have h3 : 3 ∉ P := by
    intro hmem
    have := (hP3 3 hmem).2
    omega
  have hY : ∀ y ∈ ([23,137,547] : List ℕ), y ∉ P := by
    intro y hy hmem
    apply (hP y hmem).2.2
    simpa only [List.mem_cons, List.mem_nil_iff, Finset.mem_insert,
      Finset.mem_singleton, or_false] using hy
  have hfloor := (E7N38.prime_seed_hypotheses
    (mode := E7C16.zeroMode) C h3 hp ha hlarge.le).2
  exact excluded C ha5 h3 hY hfloor
end E7C3
namespace E7ChargedShallowChunks
open E7C11
open E7N0 (Ctx St)
structure Hyp (P : Finset ℕ) (m : ℕ) : Prop where
  C : Ctx P m
  h3 : 3 ∉ P
  five : m % 6 = 5
  floor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → 2 ^ 81 ≤ q
theorem chunk {P : Finset ℕ} {m : ℕ} (H : Hyp P m)
    (code : Code) (blocks : List ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    {X Y : List ℕ} {N : ℕ}
    (hc : (check (E7C10.chosen (2^64))
      5 64 code (2^81) 0 holes 64 (start blocks) X Y N).isSome = true)
    (hX : ∀ x ∈ X, x < N) : St P X Y N → False := by
  intro hs
  have hao : m % 2 = 1 := by have := H.five; omega
  have ha3 : ¬ 3 ∣ m := by
    intro hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    have := H.five
    omega
  apply checkpoint_contradiction H.C H.h3 hao ha3 (2^81) (by decide) H.floor
    (E7C10.chosen (2^64)) 5 64 code 0 64 ?_
    blocks holes hholes hc hs hX
  intro choice X Y N B last h ht hall
  exact E7C10.chosen_sound H.C (by decide) choice h
    H.five H.h3 (by decide) H.floor ht hall
end E7ChargedShallowChunks
namespace E7ChargedShallowChunks
open E7N0 (St)
def Dead (P : Finset ℕ) (s : List ℕ × List ℕ × ℕ) : Prop :=
  St P s.1 s.2.1 s.2.2 → False
theorem dead_nil {P : Finset ℕ} :
    ∀ s ∈ ([] : List (List ℕ × List ℕ × ℕ)), Dead P s := by
  simp
theorem dead_cons {P : Finset ℕ} {s : List ℕ × List ℕ × ℕ}
    {ss : List (List ℕ × List ℕ × ℕ)}
    (hd : Dead P s) (ht : ∀ t ∈ ss, Dead P t) :
    ∀ t ∈ s :: ss, Dead P t := by
  intro t hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hd
  · exact ht t hm
theorem dead_holes {P : Finset ℕ} {holes : List (List ℕ × List ℕ × ℕ)}
    (hd : ∀ s ∈ holes, Dead P s) :
    ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False := by
  intro X Y N hm
  exact hd (X,Y,N) hm
end E7ChargedShallowChunks
namespace E7ChargedShallowChunks
open E7C11
open E7N0 (Ctx St)
def code : Code := (.node (.leaf 0) (.node (.node (.node (.leaf 1) (.node (.node (.leaf 21) (.node (.node (.node (.leaf 28) (.leaf 37)) (.leaf 31)) (.leaf 26))) (.leaf 7))) (.node (.leaf 6) (.node (.node (.node (.leaf 9) (.node (.leaf 19) (.node (.node (.node (.leaf 56) (.node (.leaf 43) (.leaf 48))) (.node (.node (.node (.leaf 57) (.leaf 61)) (.node (.leaf 63) (.leaf 67))) (.node (.node (.leaf 74) (.leaf 79)) (.node (.leaf 92) (.node (.leaf 50) (.leaf 55)))))) (.node (.leaf 35) (.node (.node (.node (.node (.leaf 59) (.leaf 60)) (.node (.leaf 62) (.leaf 64))) (.node (.node (.leaf 66) (.leaf 69)) (.node (.leaf 71) (.leaf 82)))) (.leaf 38)))))) (.node (.node (.leaf 18) (.leaf 27)) (.node (.leaf 25) (.node (.node (.leaf 41) (.node (.leaf 44) (.node (.node (.node (.leaf 83) (.leaf 84)) (.node (.leaf 97) (.leaf 99))) (.leaf 49)))) (.node (.leaf 34) (.node (.leaf 46) (.node (.leaf 51) (.leaf 54)))))))) (.node (.leaf 12) (.leaf 3))))) (.node (.node (.node (.leaf 11) (.node (.leaf 4) (.node (.leaf 20) (.leaf 8)))) (.node (.node (.node (.leaf 17) (.node (.leaf 14) (.node (.leaf 24) (.node (.leaf 33) (.leaf 36))))) (.leaf 15)) (.leaf 10))) (.node (.leaf 5) (.node (.node (.leaf 16) (.node (.node (.node (.leaf 23) (.node (.leaf 30) (.node (.node (.leaf 52) (.node (.leaf 40) (.leaf 58))) (.leaf 42)))) (.leaf 22)) (.node (.node (.leaf 32) (.node (.leaf 29) (.node (.node (.node (.leaf 72) (.node (.leaf 101) (.leaf 45))) (.leaf 47)) (.leaf 39)))) (.leaf 13)))) (.leaf 2))))))
def y : List ℕ := [3,23,137,547]
def x0 : List ℕ := []
def x1 : List ℕ := [31,19,13,11,7,5]
def x2 : List ℕ := [37] ++ x1
def x3 : List ℕ := [43] ++ x2
def x4 : List ℕ := [47] ++ x2
def x5 : List ℕ := [61] ++ x2
def x6 : List ℕ := [47] ++ x3
def x7 : List ℕ := [61] ++ x3
def x8 : List ℕ := [61] ++ x4
def x9 : List ℕ := [103] ++ x6
def x10 : List ℕ := [73] ++ x7
def x11 : List ℕ := [103] ++ x7
def x12 : List ℕ := [127] ++ x7
def x13 : List ℕ := [73] ++ x8
def x14 : List ℕ := [2293] ++ x9
def x15 : List ℕ := [3181] ++ x9
def x16 : List ℕ := [3967] ++ x9
def x17 : List ℕ := [751,127] ++ x6
def x18 : List ℕ := [1117] ++ x10
def x19 : List ℕ := [1663] ++ x10
def x20 : List ℕ := [191] ++ x11
def x21 : List ℕ := [383] ++ x11
def x22 : List ℕ := [257] ++ x12
def x23 : List ℕ := [127,103,73] ++ x3
def x24 : List ℕ := [487] ++ x13
def x25 : List ℕ := [571] ++ x13
def x26 : List ℕ := [127,103,73] ++ x4
def x27 : List ℕ := [127,103,73] ++ x5
def x28 : List ℕ := [127,103,61,47,43] ++ x1
def x29 : List ℕ := [6361] ++ x15
def x30 : List ℕ := [7621] ++ x16
def x31 : List ℕ := [7933] ++ x16
def x32 : List ℕ := [991] ++ x17
def x33 : List ℕ := [1117] ++ x17
def x34 : List ℕ := [1663] ++ x17
def x35 : List ℕ := [3181] ++ x17
def x36 : List ℕ := [3301] ++ x17
def x37 : List ℕ := [1951] ++ x19
def x38 : List ℕ := [487] ++ x21
def x39 : List ℕ := [4943] ++ x23
def x40 : List ℕ := [5503] ++ x23
def x41 : List ℕ := [6143] ++ x23
def x42 : List ℕ := [6277] ++ x23
def x43 : List ℕ := [7873] ++ x23
def x44 : List ℕ := [8191] ++ x23
def x45 : List ℕ := [9343] ++ x23
def x46 : List ℕ := [751] ++ x24
def x47 : List ℕ := [991] ++ x26
def x48 : List ℕ := [191] ++ x27
def x49 : List ℕ := [263] ++ x27
def x50 : List ℕ := [607] ++ x28
def x51 : List ℕ := [751] ++ x28
def x52 : List ℕ := [8191,5503] ++ x16
def x53 : List ℕ := [8191] ++ x30
def x54 : List ℕ := [8191] ++ x32
def x55 : List ℕ := [8191] ++ x33
def x56 : List ℕ := [3967] ++ x34
def x57 : List ℕ := [5503] ++ x34
def x58 : List ℕ := [6007] ++ x34
def x59 : List ℕ := [3301] ++ x35
def x60 : List ℕ := [4127] ++ x37
def x61 : List ℕ := [5503] ++ x37
def x62 : List ℕ := [6143] ++ x37
def x63 : List ℕ := [1531,823] ++ x21
def x64 : List ℕ := [1531,487,383] ++ x12
def x65 : List ℕ := [18541] ++ x40
def x66 : List ℕ := [26161] ++ x40
def x67 : List ℕ := [13183] ++ x41
def x68 : List ℕ := [18541] ++ x41
def x69 : List ℕ := [24571] ++ x41
def x70 : List ℕ := [25111] ++ x41
def x71 : List ℕ := [13183] ++ x42
def x72 : List ℕ := [13183] ++ x43
def x73 : List ℕ := [9343] ++ x44
def x74 : List ℕ := [9887] ++ x44
def x75 : List ℕ := [10663] ++ x44
def x76 : List ℕ := [11903] ++ x44
def x77 : List ℕ := [13183] ++ x44
def x78 : List ℕ := [16381] ++ x44
def x79 : List ℕ := [18541] ++ x44
def x80 : List ℕ := [26161] ++ x44
def x81 : List ℕ := [8191,1033] ++ x24
def x82 : List ℕ := [1033] ++ x47
def x83 : List ℕ := [823] ++ x48
def x84 : List ℕ := [751] ++ x50
def x85 : List ℕ := [823] ++ x50
def x86 : List ℕ := [13183] ++ x52
def x87 : List ℕ := [8191,7933] ++ x30
def x88 : List ℕ := [16381] ++ x55
def x89 : List ℕ := [6007,3181] ++ x34
def x90 : List ℕ := [6007] ++ x57
def x91 : List ℕ := [3967] ++ x59
def x92 : List ℕ := [8191] ++ x60
def x93 : List ℕ := [8191] ++ x61
def x94 : List ℕ := [8191] ++ x62
def x95 : List ℕ := [131071,13183,8191] ++ x20
def x96 : List ℕ := [3061] ++ x63
def x97 : List ℕ := [131071] ++ x65
def x98 : List ℕ := [52321] ++ x66
def x99 : List ℕ := [131071] ++ x67
def x100 : List ℕ := [210943,12553] ++ x42
def x101 : List ℕ := [63487] ++ x73
def x102 : List ℕ := [66047] ++ x73
def x103 : List ℕ := [79103] ++ x73
def x104 : List ℕ := [95231] ++ x73
def x105 : List ℕ := [131063] ++ x73
def x106 : List ℕ := [131071] ++ x73
def x107 : List ℕ := [156971] ++ x73
def x108 : List ℕ := [195071] ++ x73
def x109 : List ℕ := [63487] ++ x74
def x110 : List ℕ := [74167] ++ x74
def x111 : List ℕ := [100447] ++ x74
def x112 : List ℕ := [48767] ++ x75
def x113 : List ℕ := [63977] ++ x75
def x114 : List ℕ := [74167] ++ x75
def x115 : List ℕ := [85303] ++ x75
def x116 : List ℕ := [25111] ++ x77
def x117 : List ℕ := [28031] ++ x77
def x118 : List ℕ := [33023] ++ x77
def x119 : List ℕ := [48767] ++ x77
def x120 : List ℕ := [63487] ++ x77
def x121 : List ℕ := [18541] ++ x78
def x122 : List ℕ := [19157] ++ x78
def x123 : List ℕ := [25111] ++ x78
def x124 : List ℕ := [26161] ++ x78
def x125 : List ℕ := [26573] ++ x78
def x126 : List ℕ := [33023] ++ x78
def x127 : List ℕ := [26573] ++ x79
def x128 : List ℕ := [26161,25111] ++ x44
def x129 : List ℕ := [8191] ++ x82
def x130 : List ℕ := [1951] ++ x83
def x131 : List ℕ := [4201] ++ x83
def x132 : List ℕ := [6007] ++ x84
def x133 : List ℕ := [8191] ++ x84
def x134 : List ℕ := [1951,1213] ++ x50
def x135 : List ℕ := [131071] ++ x86
def x136 : List ℕ := [243871] ++ x87
def x137 : List ℕ := [253951,9397] ++ x55
def x138 : List ℕ := [8191,7933] ++ x56
def x139 : List ℕ := [8191] ++ x91
def x140 : List ℕ := [131071] ++ x92
def x141 : List ℕ := [242797] ++ x92
def x142 : List ℕ := [15607] ++ x93
def x143 : List ℕ := [12553,8191,6277] ++ x37
def x144 : List ℕ := [262111] ++ x95
def x145 : List ℕ := [3181,1951] ++ x63
def x146 : List ℕ := [3181] ++ x96
def x147 : List ℕ := [524287] ++ x97
def x148 : List ℕ := [524287] ++ x99
def x149 : List ℕ := [210943,131071,9343] ++ x43
def x150 : List ℕ := [524287] ++ x101
def x151 : List ℕ := [131071] ++ x105
def x152 : List ℕ := [156971] ++ x106
def x153 : List ℕ := [195071] ++ x106
def x154 : List ℕ := [196583] ++ x106
def x155 : List ℕ := [210943] ++ x106
def x156 : List ℕ := [253951] ++ x106
def x157 : List ℕ := [262111] ++ x106
def x158 : List ℕ := [131071] ++ x113
def x159 : List ℕ := [85303] ++ x114
def x160 : List ℕ := [131071] ++ x115
def x161 : List ℕ := [131071] ++ x116
def x162 : List ℕ := [253951] ++ x116
def x163 : List ℕ := [131071] ++ x117
def x164 : List ℕ := [131071] ++ x118
def x165 : List ℕ := [149503] ++ x118
def x166 : List ℕ := [63487] ++ x119
def x167 : List ℕ := [210943] ++ x121
def x168 : List ℕ := [63487] ++ x123
def x169 : List ℕ := [131071] ++ x123
def x170 : List ℕ := [52321] ++ x124
def x171 : List ℕ := [66047] ++ x124
def x172 : List ℕ := [100447] ++ x124
def x173 : List ℕ := [50221] ++ x128
def x174 : List ℕ := [13183,8263] ++ x82
def x175 : List ℕ := [67231] ++ x130
def x176 : List ℕ := [74167] ++ x130
def x177 : List ℕ := [120157] ++ x130
def x178 : List ℕ := [19423] ++ x132
def x179 : List ℕ := [13183] ++ x133
def x180 : List ℕ := [16381] ++ x133
def x181 : List ℕ := [19423] ++ x133
def x182 : List ℕ := [26161] ++ x133
def x183 : List ℕ := [524287] ++ x135
def x184 : List ℕ := [524287,131071] ++ x87
def x185 : List ℕ := [75181,37591] ++ x88
def x186 : List ℕ := [37591] ++ x138
def x187 : List ℕ := [264127] ++ x140
def x188 : List ℕ := [131071] ++ x142
def x189 : List ℕ := [242797] ++ x142
def x190 : List ℕ := [131071,16381] ++ x93
def x191 : List ℕ := [499711] ++ x144
def x192 : List ℕ := [524221] ++ x144
def x193 : List ℕ := [8191] ++ x145
def x194 : List ℕ := [6361] ++ x146
def x195 : List ℕ := [8126401] ++ x148
def x196 : List ℕ := [11184127] ++ x148
def x197 : List ℕ := [786431] ++ x150
def x198 : List ℕ := [896927] ++ x150
def x199 : List ℕ := [210943] ++ x153
def x200 : List ℕ := [262111] ++ x153
def x201 : List ℕ := [253951] ++ x154
def x202 : List ℕ := [253951] ++ x155
def x203 : List ℕ := [262111] ++ x155
def x204 : List ℕ := [338581] ++ x155
def x205 : List ℕ := [262111] ++ x156
def x206 : List ℕ := [507901] ++ x156
def x207 : List ℕ := [338581] ++ x157
def x208 : List ℕ := [408703] ++ x157
def x209 : List ℕ := [524221] ++ x157
def x210 : List ℕ := [262111,253951,210943] ++ x73
def x211 : List ℕ := [524287,131071] ++ x110
def x212 : List ℕ := [262111] ++ x158
def x213 : List ℕ := [149503] ++ x160
def x214 : List ℕ := [195071] ++ x160
def x215 : List ℕ := [240607] ++ x160
def x216 : List ℕ := [524287] ++ x161
def x217 : List ℕ := [262111] ++ x162
def x218 : List ℕ := [301331] ++ x162
def x219 : List ℕ := [253951] ++ x163
def x220 : List ℕ := [262111] ++ x163
def x221 : List ℕ := [338581] ++ x163
def x222 : List ℕ := [253951] ++ x164
def x223 : List ℕ := [524287,131071] ++ x121
def x224 : List ℕ := [131071] ++ x170
def x225 : List ℕ := [253951] ++ x170
def x226 : List ℕ := [131071,63487] ++ x124
def x227 : List ℕ := [52321] ++ x173
def x228 : List ℕ := [131071,13183] ++ x129
def x229 : List ℕ := [131071] ++ x175
def x230 : List ℕ := [131071] ++ x176
def x231 : List ℕ := [18541,8191,1051,487] ++ x49
def x232 : List ℕ := [131071] ++ x178
def x233 : List ℕ := [52321,26161] ++ x132
def x234 : List ℕ := [52201] ++ x179
def x235 : List ℕ := [31231] ++ x180
def x236 : List ℕ := [20983] ++ x181
def x237 : List ℕ := [26161] ++ x181
def x238 : List ℕ := [770047] ++ x183
def x239 : List ℕ := [1015423] ++ x184
def x240 : List ℕ := [131071,63463] ++ x138
def x241 : List ℕ := [75181,37591,8191] ++ x90
def x242 : List ℕ := [26407,8191,6361,6007] ++ x59
def x243 : List ℕ := [499423] ++ x188
def x244 : List ℕ := [249727] ++ x190
def x245 : List ℕ := [131071] ++ x193
def x246 : List ℕ := [12241,6121] ++ x146
def x247 : List ℕ := [16777183] ++ x196
def x248 : List ℕ := [2096893,1048447] ++ x150
def x249 : List ℕ := [507901] ++ x202
def x250 : List ℕ := [524287] ++ x202
def x251 : List ℕ := [699007] ++ x202
def x252 : List ℕ := [786431] ++ x202
def x253 : List ℕ := [524287] ++ x203
def x254 : List ℕ := [699007,524287] ++ x155
def x255 : List ℕ := [507901] ++ x205
def x256 : List ℕ := [524221] ++ x205
def x257 : List ℕ := [524287] ++ x205
def x258 : List ℕ := [524287,262127] ++ x156
def x259 : List ℕ := [524287] ++ x206
def x260 : List ℕ := [566911,524287] ++ x156
def x261 : List ℕ := [507901] ++ x210
def x262 : List ℕ := [262111,253951,149503,131071] ++ x74
def x263 : List ℕ := [262111] ++ x214
def x264 : List ℕ := [1048447] ++ x216
def x265 : List ℕ := [524287] ++ x219
def x266 : List ℕ := [699007] ++ x219
def x267 : List ℕ := [253951,149503] ++ x164
def x268 : List ℕ := [786431] ++ x223
def x269 : List ℕ := [1048573] ++ x223
def x270 : List ℕ := [1226111] ++ x223
def x271 : List ℕ := [524287,131071] ++ x168
def x272 : List ℕ := [4194271] ++ x224
def x273 : List ℕ := [6697087] ++ x224
def x274 : List ℕ := [524287] ++ x225
def x275 : List ℕ := [253951] ++ x227
def x276 : List ℕ := [131071,63487,52321] ++ x128
def x277 : List ℕ := [9343,8191,7933,6007,3967,751] ++ x26
def x278 : List ℕ := [8191,3061,1531,823,487,383] ++ x27
def x279 : List ℕ := [499711] ++ x232
def x280 : List ℕ := [131071,26161] ++ x180
def x281 : List ℕ := [131071] ++ x237
def x282 : List ℕ := [131071,31231] ++ x181
def x283 : List ℕ := [131071,31231,8191,5503] ++ x85
def x284 : List ℕ := [253951,131071] ++ x185
def x285 : List ℕ := [262111] ++ x240
def x286 : List ℕ := [1048447,524287] ++ x188
def x287 : List ℕ := [262111,249727,131071] ++ x143
def x288 : List ℕ := [12241,8191,6121,5503] ++ x96
def x289 : List ℕ := [15583,9397,8221,8191,4111,1663,487] ++ x22
def x290 : List ℕ := [4194271,524287,253951] ++ x153
def x291 : List ℕ := [3145327,524287] ++ x201
def x292 : List ℕ := [1048447] ++ x250
def x293 : List ℕ := [1048573] ++ x250
def x294 : List ℕ := [1265657] ++ x250
def x295 : List ℕ := [1265657] ++ x253
def x296 : List ℕ := [524221] ++ x255
def x297 : List ℕ := [524287] ++ x255
def x298 : List ℕ := [524287] ++ x256
def x299 : List ℕ := [699007] ++ x256
def x300 : List ℕ := [786431] ++ x256
def x301 : List ℕ := [566911] ++ x257
def x302 : List ℕ := [699007] ++ x257
def x303 : List ℕ := [786431] ++ x257
def x304 : List ℕ := [803497] ++ x257
def x305 : List ℕ := [896927] ++ x257
def x306 : List ℕ := [1048573] ++ x257
def x307 : List ℕ := [566911] ++ x259
def x308 : List ℕ := [699007] ++ x259
def x309 : List ℕ := [786431] ++ x259
def x310 : List ℕ := [896927] ++ x259
def x311 : List ℕ := [524287,524221] ++ x208
def x312 : List ℕ := [699007,524287] ++ x209
def x313 : List ℕ := [13393927] ++ x264
def x314 : List ℕ := [1048447] ++ x265
def x315 : List ℕ := [1048573] ++ x265
def x316 : List ℕ := [1793983] ++ x265
def x317 : List ℕ := [1048573,524287] ++ x220
def x318 : List ℕ := [67108351,566911] ++ x223
def x319 : List ℕ := [2729983] ++ x268
def x320 : List ℕ := [4194271] ++ x268
def x321 : List ℕ := [2373247] ++ x269
def x322 : List ℕ := [2729983] ++ x269
def x323 : List ℕ := [9642623] ++ x271
def x324 : List ℕ := [16777183] ++ x271
def x325 : List ℕ := [524287,507901] ++ x225
def x326 : List ℕ := [528383] ++ x274
def x327 : List ℕ := [1048447,131071] ++ x227
def x328 : List ℕ := [16381] ++ x277
def x329 : List ℕ := [262111,131071] ++ x234
def x330 : List ℕ := [524287] ++ x280
def x331 : List ℕ := [524287] ++ x284
def x332 : List ℕ := [1048573,524287] ++ x244
def x333 : List ℕ := [16381] ++ x288
def x334 : List ℕ := [4194271] ++ x291
def x335 : List ℕ := [12189647] ++ x292
def x336 : List ℕ := [12855967] ++ x292
def x337 : List ℕ := [11184127] ++ x293
def x338 : List ℕ := [12189647] ++ x293
def x339 : List ℕ := [12855967] ++ x293
def x340 : List ℕ := [2096893,1048447,896927] ++ x202
def x341 : List ℕ := [54001663] ++ x296
def x342 : List ℕ := [54001663] ++ x297
def x343 : List ℕ := [67108351] ++ x297
def x344 : List ℕ := [90166183] ++ x297
def x345 : List ℕ := [16777183] ++ x298
def x346 : List ℕ := [32505727] ++ x298
def x347 : List ℕ := [4194271] ++ x302
def x348 : List ℕ := [1048447] ++ x308
def x349 : List ℕ := [786431] ++ x311
def x350 : List ℕ := [1048573] ++ x311
def x351 : List ℕ := [4194271] ++ x314
def x352 : List ℕ := [4821331] ++ x314
def x353 : List ℕ := [8126431] ++ x314
def x354 : List ℕ := [4194271] ++ x315
def x355 : List ℕ := [4534951] ++ x315
def x356 : List ℕ := [2729983] ++ x321
def x357 : List ℕ := [4746493] ++ x321
def x358 : List ℕ := [524287,13183] ++ x277
def x359 : List ℕ := [4194271,2029567,524287] ++ x228
def x360 : List ℕ := [4194271,499711] ++ x280
def x361 : List ℕ := [4194271] ++ x330
def x362 : List ℕ := [499711,155383] ++ x281
def x363 : List ℕ := [190753,155383] ++ x282
def x364 : List ℕ := [1048447,524287] ++ x283
def x365 : List ℕ := [4194271] ++ x331
def x366 : List ℕ := [2405791,571903] ++ x284
def x367 : List ℕ := [1048573,524287] ++ x285
def x368 : List ℕ := [3405823,2096893] ++ x286
def x369 : List ℕ := [33548287] ++ x332
def x370 : List ℕ := [1048573,524287] ++ x287
def x371 : List ℕ := [8126431] ++ x334
def x372 : List ℕ := [32505727,16777183] ++ x292
def x373 : List ℕ := [306151423,67108351] ++ x296
def x374 : List ℕ := [805304831] ++ x342
def x375 : List ℕ := [1560271871] ++ x342
def x376 : List ℕ := [205695487] ++ x343
def x377 : List ℕ := [306151423] ++ x343
def x378 : List ℕ := [54001663] ++ x345
def x379 : List ℕ := [8126431] ++ x347
def x380 : List ℕ := [1048573,1048447,528383] ++ x259
def x381 : List ℕ := [2113471,524287,524221,262111] ++ x222
def x382 : List ℕ := [6539263] ++ x357
def x383 : List ℕ := [6152191,3340927] ++ x330
def x384 : List ℕ := [3405823] ++ x367
def x385 : List ℕ := [4696261] ++ x367
def x386 : List ℕ := [524221,262111,253951,131071] ++ x241
def x387 : List ℕ := [524287,253951,150343,131071,18793,16381,9397,8191] ++ x58
def x388 : List ℕ := [131071,31231,24481] ++ x288
def x389 : List ℕ := [306151423,67108351] ++ x345
def x390 : List ℕ := [4194271,1048573] ++ x348
def x391 : List ℕ := [7995391,6152191] ++ x361
def x392 : List ℕ := [6152191,4194271] ++ x367
def x393 : List ℕ := [1202743] ++ x387
def x394 : List ℕ := [36457951,4194271] ++ x368
def x395 : List ℕ := [262111] ++ x388
def x396 : List ℕ := [524287] ++ x388
def x397 : List ℕ := [260045791,33554167] ++ x371
def x398 : List ℕ := [8126431,4194271] ++ x381
def x399 : List ℕ := [8999383] ++ x391
def x400 : List ℕ := [13394431] ++ x391
def x401 : List ℕ := [18785047] ++ x392
def x402 : List ℕ := [4194271,1048573] ++ x387
def x403 : List ℕ := [3405823] ++ x393
def x404 : List ℕ := [16777183] ++ x398
def x405 : List ℕ := [33548287] ++ x399
def x406 : List ℕ := [4194271,1048573,524287] ++ x386
def x407 : List ℕ := [4194271] ++ x403
def x408 : List ℕ := [33554167,13393927] ++ x398
def x409 : List ℕ := [9621943,8126431,4194271] ++ x393
def x410 : List ℕ := [16777183] ++ x409
def x411 : List ℕ := [1048573,524287,131071,24481,16381,15583,12241,8191,6361,6121,3181,3061,1663] ++ x64
def b0 : List ℕ := [233671104458694256589521734859349910592667326925210097565]
def h0 : List (List ℕ × List ℕ × ℕ) := []
def b1 : List ℕ := [1660440982028425913652015684590733786221362857050999428310522505]
def h1 : List (List ℕ × List ℕ × ℕ) := []
def b2 : List ℕ := [771135300015729924204072757252851027938710382583630616268713]
def h2 : List (List ℕ × List ℕ × ℕ) := []
def b3 : List ℕ := [4393812421501258458088181550883617365461299159902117062270157]
def h3 : List (List ℕ × List ℕ × ℕ) := [(x364,y,1048448)]
def b4 : List ℕ := [784223025401884680221505962479309088476228195527355605453]
def h4 : List (List ℕ × List ℕ × ℕ) := [(x283,y,131072)]
def b5 : List ℕ := [19893034951491505446784567382239151441805]
def h5 : List (List ℕ × List ℕ × ℕ) := []
def b6 : List ℕ := [117484066387575372487505871821421]
def h6 : List (List ℕ × List ℕ × ℕ) := []
def b7 : List ℕ := [4603412275844891238309321361022984264331232513437638839085]
def h7 : List (List ℕ × List ℕ × ℕ) := [(x363,y,190754)]
def b8 : List ℕ := [1334510292569451634221014383620888242871]
def h8 : List (List ℕ × List ℕ × ℕ) := []
def b9 : List ℕ := [15884016879921021326397440113425646076353481]
def h9 : List (List ℕ × List ℕ × ℕ) := [(x362,y,499712)]
def b10 : List ℕ := [55667400925967062699852820656253515070830646043951]
def h10 : List (List ℕ × List ℕ × ℕ) := [(x281,y,131072)]
def b11 : List ℕ := [627190966771161261539818180500517340894091755213]
def h11 : List (List ℕ × List ℕ × ℕ) := []
def b12 : List ℕ := [331612752766532582604700058162560868811]
def h12 : List (List ℕ × List ℕ × ℕ) := []
def b13 : List ℕ := [211811808279427452420935818348049407875785]
def h13 : List (List ℕ × List ℕ × ℕ) := []
def b14 : List ℕ := [98912353333536473001430764629235323]
def h14 : List (List ℕ × List ℕ × ℕ) := []
def b15 : List ℕ := [53396623356418694383102074680786934107134664045]
def h15 : List (List ℕ × List ℕ × ℕ) := [(x405,y,33548288)]
def b16 : List ℕ := [24078972757147033295282430069172593543759737507697889961]
def h16 : List (List ℕ × List ℕ × ℕ) := [(x399,y,8999384),(x400,y,13394432)]
def b17 : List ℕ := [108717534053643435859350990210974621800723017202082549940071856116528540085555049]
def h17 : List (List ℕ × List ℕ × ℕ) := [(x391,y,7995392)]
def b18 : List ℕ := [3013683189824017339412367378412482577614462570253116125]
def h18 : List (List ℕ × List ℕ × ℕ) := []
def b19 : List ℕ := [1202090660275581074513952403333614001427347670581158731928557150787]
def h19 : List (List ℕ × List ℕ × ℕ) := []
def b20 : List ℕ := [134652393622627213032592848944488531164284912856942007884430215840939]
def h20 : List (List ℕ × List ℕ × ℕ) := [(x360,y,4194272),(x383,y,6152192),(x361,y,4194272)]
def b21 : List ℕ := [151448823914323555372458662893]
def h21 : List (List ℕ × List ℕ × ℕ) := [(x280,y,131072),(x235,y,31232)]
def b22 : List ℕ := [216997365934795721913783423333667375862788903219]
def h22 : List (List ℕ × List ℕ × ℕ) := []
def b23 : List ℕ := [848219237650542730862993599062269747642280956354732490917442664569654061]
def h23 : List (List ℕ × List ℕ × ℕ) := [(x329,y,262112)]
def b24 : List ℕ := [866362554153939246526525793319921916216561613]
def h24 : List (List ℕ × List ℕ × ℕ) := [(x234,y,52202)]
def b25 : List ℕ := [14215206484921415184139171304044968473471675812077]
def h25 : List (List ℕ × List ℕ × ℕ) := [(x179,y,13184),(x180,y,16382),(x236,y,20984),(x237,y,26162),(x282,y,131072),(x182,y,26162)]
def b26 : List ℕ := [1606629787928650069038650845893504165591173558385028642555977327]
def h26 : List (List ℕ × List ℕ × ℕ) := []
def b27 : List ℕ := [100175848298582209156759592575037005629324727975955235638909369]
def h27 : List (List ℕ × List ℕ × ℕ) := []
def b28 : List ℕ := [9415065278179604447789472155885]
def h28 : List (List ℕ × List ℕ × ℕ) := [(x279,y,499712)]
def b29 : List ℕ := [771633254702748961218812536555501]
def h29 : List (List ℕ × List ℕ × ℕ) := [(x232,y,131072)]
def b30 : List ℕ := [2123554981290697468583996428521918169440041]
def h30 : List (List ℕ × List ℕ × ℕ) := [(x178,y,19424),(x233,y,52322)]
def b31 : List ℕ := [694903219622380648349421558586950097106096456912503919]
def h31 : List (List ℕ × List ℕ × ℕ) := [(x132,y,6008),(x133,y,8192),(x85,y,824),(x134,y,1952),(x51,y,752)]
def b32 : List ℕ := [73635399054482921331871463253854322184909]
def h32 : List (List ℕ × List ℕ × ℕ) := []
def b33 : List ℕ := [1485674097859244589163234527499426442018085203510395693]
def h33 : List (List ℕ × List ℕ × ℕ) := []
def b34 : List ℕ := [1733997396326081425371024817869601330326984553]
def h34 : List (List ℕ × List ℕ × ℕ) := [(x231,y,18542)]
def b35 : List ℕ := [6575801434895744480330482147611041434140460115147374864376220431]
def h35 : List (List ℕ × List ℕ × ℕ) := []
def b36 : List ℕ := [114546780858836146247126994359]
def h36 : List (List ℕ × List ℕ × ℕ) := []
def b37 : List ℕ := [7415251545283960929009707347533386580651955]
def h37 : List (List ℕ × List ℕ × ℕ) := []
def b38 : List ℕ := [148564438182101578689173039]
def h38 : List (List ℕ × List ℕ × ℕ) := [(x230,y,131072)]
def b39 : List ℕ := [6940292837965083953529941456833878582523293860096466246667581652688682377]
def h39 : List (List ℕ × List ℕ × ℕ) := []
def b40 : List ℕ := [295067089938171415359762991]
def h40 : List (List ℕ × List ℕ × ℕ) := [(x229,y,131072)]
def b41 : List ℕ := [411626950493836651968607304598401908632496289588008933899]
def h41 : List (List ℕ × List ℕ × ℕ) := [(x175,y,67232),(x176,y,74168),(x177,y,120158),(x131,y,4202)]
def b42 : List ℕ := [5600991008505823715031981080517166775660418314639]
def h42 : List (List ℕ × List ℕ × ℕ) := [(x48,y,192),(x49,y,264),(x278,y,8192)]
def b43 : List ℕ := [60525615791323075988360709891023355]
def h43 : List (List ℕ × List ℕ × ℕ) := []
def b44 : List ℕ := [809114939896668201449676605135638440489]
def h44 : List (List ℕ × List ℕ × ℕ) := []
def b45 : List ℕ := [911987265655398918394341539532858483403227687149]
def h45 : List (List ℕ × List ℕ × ℕ) := [(x359,y,4194272)]
def b46 : List ℕ := [245824488795419988425023763862262684829926435664085467036293043]
def h46 : List (List ℕ × List ℕ × ℕ) := [(x228,y,131072)]
def b47 : List ℕ := [17953520926229904682889718388666520487476407]
def h47 : List (List ℕ × List ℕ × ℕ) := [(x129,y,8192),(x174,y,13184)]
def b48 : List ℕ := [353378608836994018740014420100288207757247187791]
def h48 : List (List ℕ × List ℕ × ℕ) := []
def b49 : List ℕ := [31679813681956029768484425943327176133717071097350619365651311]
def h49 : List (List ℕ × List ℕ × ℕ) := []
def b50 : List ℕ := [538713638484983040479552623516603757600571903290733]
def h50 : List (List ℕ × List ℕ × ℕ) := [(x358,y,524288),(x328,y,16382)]
def b51 : List ℕ := [6318829888674466591388401901249099046085584974564178455419473337]
def h51 : List (List ℕ × List ℕ × ℕ) := []
def b52 : List ℕ := [90569903568538770689925219187777767683665504640377]
def h52 : List (List ℕ × List ℕ × ℕ) := []
def b53 : List ℕ := [6616496027820710228334030089610027964653]
def h53 : List (List ℕ × List ℕ × ℕ) := []
def b54 : List ℕ := [3106481752957164350067494750095006528320232988752310255]
def h54 : List (List ℕ × List ℕ × ℕ) := [(x46,y,752),(x81,y,8192),(x25,y,572)]
def b55 : List ℕ := [178491225217786121792350267398203610783122391150243]
def h55 : List (List ℕ × List ℕ × ℕ) := [(x8,y,62),(x277,y,9344),(x47,y,992)]
def b56 : List ℕ := [42903672090150598118428270908709636219595]
def h56 : List (List ℕ × List ℕ × ℕ) := []
def b57 : List ℕ := [218365574647150751947370962946322495611952859019]
def h57 : List (List ℕ × List ℕ × ℕ) := []
def b58 : List ℕ := [102934617401195288667449821612137330003333025825306874816200454146025]
def h58 : List (List ℕ × List ℕ × ℕ) := []
def b59 : List ℕ := [34823262661289239081221273787720182477405739871561]
def h59 : List (List ℕ × List ℕ × ℕ) := []
def b60 : List ℕ := [434345048387616802825218723958965321897907876708559010172203840722525770443]
def h60 : List (List ℕ × List ℕ × ℕ) := []
def b61 : List ℕ := [424231773130680307657093386931509026847805873398884633483530888595542575]
def h61 : List (List ℕ × List ℕ × ℕ) := [(x327,y,1048448),(x275,y,253952)]
def b62 : List ℕ := [1465781853305887213715151126189497045500132614404493]
def h62 : List (List ℕ × List ℕ × ℕ) := []
def b63 : List ℕ := [81682711559413676817263]
def h63 : List (List ℕ × List ℕ × ℕ) := [(x127,y,26574)]
def b64 : List ℕ := [14289334021331144824439631913]
def h64 : List (List ℕ × List ℕ × ℕ) := []
def b65 : List ℕ := [192485050722223687034214478283]
def h65 : List (List ℕ × List ℕ × ℕ) := []
def b66 : List ℕ := [7340118272113049636796834403857067490297707787943536627]
def h66 : List (List ℕ × List ℕ × ℕ) := []
def b67 : List ℕ := [34660336678577017130575405]
def h67 : List (List ℕ × List ℕ × ℕ) := []
def b68 : List ℕ := [23240979620778848308221551315436958294048999753871017]
def h68 : List (List ℕ × List ℕ × ℕ) := []
def b69 : List ℕ := [1605914824564722746606934959559225366654469725975918566659830703]
def h69 : List (List ℕ × List ℕ × ℕ) := []
def b70 : List ℕ := [101876380248026102213667513641810859060298057299110763989951977]
def h70 : List (List ℕ × List ℕ × ℕ) := [(x326,y,528384)]
def b71 : List ℕ := [25001404101440665526640614913467114196186816718130112384202537]
def h71 : List (List ℕ × List ℕ × ℕ) := []
def b72 : List ℕ := [1491080830823488165851442350285274409]
def h72 : List (List ℕ × List ℕ × ℕ) := []
def b73 : List ℕ := [1070317001543363141807352208586252170773246157]
def h73 : List (List ℕ × List ℕ × ℕ) := []
def b74 : List ℕ := [3160310241648311076431228320554082257332755940437594040780284719]
def h74 : List (List ℕ × List ℕ × ℕ) := [(x272,y,4194272),(x273,y,6697088)]
def b75 : List ℕ := [1343384971465820939258027761876427]
def h75 : List (List ℕ × List ℕ × ℕ) := [(x224,y,131072),(x325,y,524288),(x274,y,524288)]
def b76 : List ℕ := [1029140998344830985697484735832854466317898961266981869]
def h76 : List (List ℕ × List ℕ × ℕ) := [(x170,y,52322),(x226,y,131072),(x171,y,66048),(x172,y,100448)]
def b77 : List ℕ := [2532110528818707894390024959179]
def h77 : List (List ℕ × List ℕ × ℕ) := []
def b78 : List ℕ := [28534571329780216428599972640493105684753624292092783]
def h78 : List (List ℕ × List ℕ × ℕ) := []
def b79 : List ℕ := [5187301136582628777543067347654637]
def h79 : List (List ℕ × List ℕ × ℕ) := []
def b80 : List ℕ := [965262177485102327296319400564586708577287249922403402062447]
def h80 : List (List ℕ × List ℕ × ℕ) := [(x323,y,9642624),(x324,y,16777184)]
def b81 : List ℕ := [532978664058891476754885298225233978965861751848685]
def h81 : List (List ℕ × List ℕ × ℕ) := [(x168,y,63488),(x169,y,131072)]
def b82 : List ℕ := [10959307761292366620814974386407947722939309]
def h82 : List (List ℕ × List ℕ × ℕ) := []
def b83 : List ℕ := [4593872930577665772963278345495072463662826509346451480634008655697897]
def h83 : List (List ℕ × List ℕ × ℕ) := []
def b84 : List ℕ := [85658892169117510674044814126598686475901077]
def h84 : List (List ℕ × List ℕ × ℕ) := []
def b85 : List ℕ := [238026829891095836117294564849733297912381054908998313038810074284121053]
def h85 : List (List ℕ × List ℕ × ℕ) := []
def b86 : List ℕ := [43202650630374506181177757]
def h86 : List (List ℕ × List ℕ × ℕ) := []
def b87 : List ℕ := [3125975411488660502832351214182887434037229]
def h87 : List (List ℕ × List ℕ × ℕ) := [(x382,y,6539264)]
def b88 : List ℕ := [80581604060438359654972326829551]
def h88 : List (List ℕ × List ℕ × ℕ) := []
def b89 : List ℕ := [50366385334042429391616257115859046633654901729228617064324045]
def h89 : List (List ℕ × List ℕ × ℕ) := [(x356,y,2729984),(x357,y,4746494)]
def b90 : List ℕ := [3468490161085015555145710356639150115103783112899375]
def h90 : List (List ℕ × List ℕ × ℕ) := [(x321,y,2373248),(x322,y,2729984)]
def b91 : List ℕ := [91076324572499609009097154996803415661085495552218358509]
def h91 : List (List ℕ × List ℕ × ℕ) := []
def b92 : List ℕ := [717701851849000699793785888863367688963650902313]
def h92 : List (List ℕ × List ℕ × ℕ) := []
def b93 : List ℕ := [20745355203072233392438768611066189058547819241861941205646079919]
def h93 : List (List ℕ × List ℕ × ℕ) := []
def b94 : List ℕ := [813625972687259227303533121655410136453643528035584937]
def h94 : List (List ℕ × List ℕ × ℕ) := [(x318,y,67108352),(x319,y,2729984),(x320,y,4194272),(x269,y,1048574),(x270,y,1226112)]
def b95 : List ℕ := [1997243725013462982131359949909708315320078675734470416561655089891392980712233]
def h95 : List (List ℕ × List ℕ × ℕ) := [(x223,y,524288),(x167,y,210944)]
def b96 : List ℕ := [202688755726402446523288356294866877703079368042185757551]
def h96 : List (List ℕ × List ℕ × ℕ) := [(x121,y,18542),(x122,y,19158),(x123,y,25112),(x124,y,26162),(x125,y,26574),(x126,y,33024)]
def b97 : List ℕ := [3526340759742207895726287336222694546849739]
def h97 : List (List ℕ × List ℕ × ℕ) := []
def b98 : List ℕ := [43796795475700307764797214971631072925969643]
def h98 : List (List ℕ × List ℕ × ℕ) := []
def b99 : List ℕ := [1457750159878798273431592425228485870946132728715433]
def h99 : List (List ℕ × List ℕ × ℕ) := [(x166,y,63488)]
def b100 : List ℕ := [150137078124357904399660331]
def h100 : List (List ℕ × List ℕ × ℕ) := []
def b101 : List ℕ := [11618496930162543203414114265472953367415441049185675]
def h101 : List (List ℕ × List ℕ × ℕ) := []
def b102 : List ℕ := [38585629750638693313904770247458297241644182462716003]
def h102 : List (List ℕ × List ℕ × ℕ) := []
def b103 : List ℕ := [125331305853869572266951891759520006874584464770973212585742895]
def h103 : List (List ℕ × List ℕ × ℕ) := [(x408,y,33554168),(x404,y,16777184)]
def b104 : List ℕ := [109495544569341330082112779245103490468363960218531639445207686930423248943]
def h104 : List (List ℕ × List ℕ × ℕ) := [(x398,y,8126432)]
def b105 : List ℕ := [12496103113606546936170335821906733556833579768246748848006899]
def h105 : List (List ℕ × List ℕ × ℕ) := [(x381,y,2113472)]
def b106 : List ℕ := [424604006288933415676862110062234481183761522100605331483053118240685]
def h106 : List (List ℕ × List ℕ × ℕ) := []
def b107 : List ℕ := [135885687987000747146445454995095664005898670493852919148405124245706463691]
def h107 : List (List ℕ × List ℕ × ℕ) := [(x267,y,253952),(x222,y,253952),(x165,y,149504)]
def b108 : List ℕ := [822452590513323693882812622345947902101]
def h108 : List (List ℕ × List ℕ × ℕ) := []
def b109 : List ℕ := [1065207508755347521859472437484504348877141659597]
def h109 : List (List ℕ × List ℕ × ℕ) := []
def b110 : List ℕ := [11318800402351540612644842833268306982575]
def h110 : List (List ℕ × List ℕ × ℕ) := [(x317,y,1048574)]
def b111 : List ℕ := [681183857408988243497321421951215443200866499]
def h111 : List (List ℕ × List ℕ × ℕ) := []
def b112 : List ℕ := [970837622069284421244177462901492641139308499906339022987757]
def h112 : List (List ℕ × List ℕ × ℕ) := []
def b113 : List ℕ := [151217149296501789876986508719]
def h113 : List (List ℕ × List ℕ × ℕ) := []
def b114 : List ℕ := [1179966845704477136111636392423845340391250347824077]
def h114 : List (List ℕ × List ℕ × ℕ) := []
def b115 : List ℕ := [8125016429389661724254086727243018938470767]
def h115 : List (List ℕ × List ℕ × ℕ) := []
def b116 : List ℕ := [81074630458659773428184744573505737]
def h116 : List (List ℕ × List ℕ × ℕ) := []
def b117 : List ℕ := [6616353979494432510755420857705874952173]
def h117 : List (List ℕ × List ℕ × ℕ) := []
def b118 : List ℕ := [2753147109570266937801071295190650059674959917151741119181]
def h118 : List (List ℕ × List ℕ × ℕ) := [(x351,y,4194272),(x352,y,4821332),(x353,y,8126432)]
def b119 : List ℕ := [99903672037324857769012401991395713191421029525843799772968109]
def h119 : List (List ℕ × List ℕ × ℕ) := [(x314,y,1048448),(x354,y,4194272),(x355,y,4534952),(x316,y,1793984)]
def b120 : List ℕ := [5194296915715127051733336855884140481327]
def h120 : List (List ℕ × List ℕ × ℕ) := [(x265,y,524288),(x266,y,699008),(x220,y,262112),(x221,y,338582)]
def b121 : List ℕ := [99619969581992968303293333200240001483]
def h121 : List (List ℕ × List ℕ × ℕ) := [(x163,y,131072)]
def b122 : List ℕ := [3803304283586672945829291]
def h122 : List (List ℕ × List ℕ × ℕ) := []
def b123 : List ℕ := [12514049734167001401164218315123994798323851]
def h123 : List (List ℕ × List ℕ × ℕ) := []
def b124 : List ℕ := [1714412710493612458250511972310533463944397269685664209263]
def h124 : List (List ℕ × List ℕ × ℕ) := [(x217,y,262112),(x218,y,301332)]
def b125 : List ℕ := [165733788756432191435806377168054695279]
def h125 : List (List ℕ × List ℕ × ℕ) := []
def b126 : List ℕ := [12359398151122068522948380350671137791905151212611565]
def h126 : List (List ℕ × List ℕ × ℕ) := [(x313,y,13393928)]
def b127 : List ℕ := [299949102592945694232663843146206413981340603516452824870940073]
def h127 : List (List ℕ × List ℕ × ℕ) := [(x264,y,1048448)]
def b128 : List ℕ := [2044339286298855765488307249901397595352105]
def h128 : List (List ℕ × List ℕ × ℕ) := [(x216,y,524288)]
def b129 : List ℕ := [3804863624799180424005372862662341377168121837]
def h129 : List (List ℕ × List ℕ × ℕ) := [(x161,y,131072),(x162,y,253952)]
def b130 : List ℕ := [207387539984125398836647402902035641599693]
def h130 : List (List ℕ × List ℕ × ℕ) := [(x116,y,25112),(x117,y,28032),(x118,y,33024),(x119,y,48768),(x120,y,63488)]
def b131 : List ℕ := [78759489800619717440198311408623]
def h131 : List (List ℕ × List ℕ × ℕ) := []
def b132 : List ℕ := [141268975835103190614553082410718874523164294223120761]
def h132 : List (List ℕ × List ℕ × ℕ) := []
def b133 : List ℕ := [255095312895308507535228580480132532207227]
def h133 : List (List ℕ × List ℕ × ℕ) := []
def b134 : List ℕ := [11140935508495896176770763748610333743]
def h134 : List (List ℕ × List ℕ × ℕ) := [(x263,y,262112)]
def b135 : List ℕ := [477578344529466631543349098605104658723500306701259496909]
def h135 : List (List ℕ × List ℕ × ℕ) := []
def b136 : List ℕ := [31427137582170751842495631107303130492397]
def h136 : List (List ℕ × List ℕ × ℕ) := [(x213,y,149504),(x214,y,195072),(x215,y,240608)]
def b137 : List ℕ := [45654993555234749667009628714610896509366285280456621]
def h137 : List (List ℕ × List ℕ × ℕ) := [(x160,y,131072)]
def b138 : List ℕ := [29818135827781177263187514401238279624098870218222136873]
def h138 : List (List ℕ × List ℕ × ℕ) := []
def b139 : List ℕ := [1670375646987708532102393984505085082786051528508237]
def h139 : List (List ℕ × List ℕ × ℕ) := [(x159,y,85304)]
def b140 : List ℕ := [90335223846554508578811792169971]
def h140 : List (List ℕ × List ℕ × ℕ) := []
def b141 : List ℕ := [1960152593949289356395195727830568315695]
def h141 : List (List ℕ × List ℕ × ℕ) := [(x212,y,262112)]
def b142 : List ℕ := [7985291665524664087699687005582678933485]
def h142 : List (List ℕ × List ℕ × ℕ) := [(x158,y,131072)]
def b143 : List ℕ := [2805588408879048131638727379330729903523212758989]
def h143 : List (List ℕ × List ℕ × ℕ) := []
def b144 : List ℕ := [2344308083631910323677241616032240025267263514022410664815]
def h144 : List (List ℕ × List ℕ × ℕ) := [(x112,y,48768),(x113,y,63978),(x114,y,74168),(x115,y,85304)]
def b145 : List ℕ := [5999363646533388536559217870492613308088899013116208843659]
def h145 : List (List ℕ × List ℕ × ℕ) := []
def b146 : List ℕ := [266963862021143735382477091116069475431981007200893219454707079612755309]
def h146 : List (List ℕ × List ℕ × ℕ) := []
def b147 : List ℕ := [928485682515017567305063726891306963973106902121]
def h147 : List (List ℕ × List ℕ × ℕ) := []
def b148 : List ℕ := [2788265432902558179173939483842721966171966743593]
def h148 : List (List ℕ × List ℕ × ℕ) := [(x211,y,524288)]
def b149 : List ℕ := [82710231493371557545482155215525292243870917929]
def h149 : List (List ℕ × List ℕ × ℕ) := []
def b150 : List ℕ := [730974011279749017318747791051198921276325724709064429]
def h150 : List (List ℕ × List ℕ × ℕ) := [(x109,y,63488),(x110,y,74168),(x111,y,100448),(x262,y,262112)]
def b151 : List ℕ := [11987735386185442082965618466234503062404772047167449558859]
def h151 : List (List ℕ × List ℕ × ℕ) := []
def b152 : List ℕ := [355507884398278960083658156756792323012062761022519903620251121866351]
def h152 : List (List ℕ × List ℕ × ℕ) := [(x261,y,507902)]
def b153 : List ℕ := [24103542492610092163998369088362214440059731619340288194093]
def h153 : List (List ℕ × List ℕ × ℕ) := []
def b154 : List ℕ := [307476551768726293922976884463]
def h154 : List (List ℕ × List ℕ × ℕ) := []
def b155 : List ℕ := [189432997336366324898757191519038881901885135]
def h155 : List (List ℕ × List ℕ × ℕ) := []
def b156 : List ℕ := [101205218919868742616080375739120983681666246221384393124519353]
def h156 : List (List ℕ × List ℕ × ℕ) := [(x312,y,699008)]
def b157 : List ℕ := [36922825242989363966041545]
def h157 : List (List ℕ × List ℕ × ℕ) := []
def b158 : List ℕ := [3992169831597200464623]
def h158 : List (List ℕ × List ℕ × ℕ) := []
def b159 : List ℕ := [351397236738360175127857610695233142420430211677011529782036799077174091]
def h159 : List (List ℕ × List ℕ × ℕ) := [(x349,y,786432),(x350,y,1048574)]
def b160 : List ℕ := [261402114535232501460217103559376772335183318789955195]
def h160 : List (List ℕ × List ℕ × ℕ) := []
def b161 : List ℕ := [93155475318725196879654380096581749346215608456446229551]
def h161 : List (List ℕ × List ℕ × ℕ) := []
def b162 : List ℕ := [13612157268121078679893]
def h162 : List (List ℕ × List ℕ × ℕ) := []
def b163 : List ℕ := [207745557564283983493333928566479]
def h163 : List (List ℕ × List ℕ × ℕ) := []
def b164 : List ℕ := [1336168673781503544636853234036840022790792158767]
def h164 : List (List ℕ × List ℕ × ℕ) := []
def b165 : List ℕ := [7173368549360744888894566570541415099616271117795]
def h165 : List (List ℕ × List ℕ × ℕ) := [(x390,y,4194272)]
def b166 : List ℕ := [522332053002531821851185317244264088230767311]
def h166 : List (List ℕ × List ℕ × ℕ) := [(x348,y,1048448)]
def b167 : List ℕ := [383730907712569189045615823782766930471449014313]
def h167 : List (List ℕ × List ℕ × ℕ) := []
def b168 : List ℕ := [3114127689508379937035796901081996482850731432626417743937391]
def h168 : List (List ℕ × List ℕ × ℕ) := []
def b169 : List ℕ := [51251725798933142823129417081912692475777025064383974765419508397709]
def h169 : List (List ℕ × List ℕ × ℕ) := [(x380,y,1048574),(x307,y,566912),(x308,y,699008),(x309,y,786432),(x310,y,896928)]
def b170 : List ℕ := [828228298739936676131405949970116258365310433450332107147209470801967]
def h170 : List (List ℕ × List ℕ × ℕ) := []
def b171 : List ℕ := [150515506883915179030054035879813065846339531]
def h171 : List (List ℕ × List ℕ × ℕ) := []
def b172 : List ℕ := [104332463425947807642135642230619128094761]
def h172 : List (List ℕ × List ℕ × ℕ) := []
def b173 : List ℕ := [13637380318866512740163226762182479]
def h173 : List (List ℕ × List ℕ × ℕ) := []
def b174 : List ℕ := [39358569280597489272759175913069017989579]
def h174 : List (List ℕ × List ℕ × ℕ) := []
def b175 : List ℕ := [8295612496225677403816631464462613916807948014506703]
def h175 : List (List ℕ × List ℕ × ℕ) := []
def b176 : List ℕ := [21410704057616997072643335280340817002046639]
def h176 : List (List ℕ × List ℕ × ℕ) := [(x379,y,8126432)]
def b177 : List ℕ := [2851535014890070246288145397124699336014183906219709481]
def h177 : List (List ℕ × List ℕ × ℕ) := [(x347,y,4194272)]
def b178 : List ℕ := [131985479585413536202197052114077877580972648610996235032989544175310441]
def h178 : List (List ℕ × List ℕ × ℕ) := []
def b179 : List ℕ := [1096020475590373384233]
def h179 : List (List ℕ × List ℕ × ℕ) := []
def b180 : List ℕ := [12647348184790925656147576716937]
def h180 : List (List ℕ × List ℕ × ℕ) := []
def b181 : List ℕ := [108793166228381290211777037303454121823657]
def h181 : List (List ℕ × List ℕ × ℕ) := []
def b182 : List ℕ := [435270101216699882961545431745304142554912338893]
def h182 : List (List ℕ × List ℕ × ℕ) := []
def b183 : List ℕ := [241707302443401658373482077402626208823564129757840239]
def h183 : List (List ℕ × List ℕ × ℕ) := []
def b184 : List ℕ := [48069520424873209507950034744553917553753325]
def h184 : List (List ℕ × List ℕ × ℕ) := [(x378,y,54001664),(x389,y,306151424)]
def b185 : List ℕ := [43533433118970066278361731258429822580429]
def h185 : List (List ℕ × List ℕ × ℕ) := [(x345,y,16777184),(x346,y,32505728)]
def b186 : List ℕ := [2749778269137648172397150707283869313759882752371461626061729005]
def h186 : List (List ℕ × List ℕ × ℕ) := [(x298,y,524288),(x299,y,699008),(x300,y,786432)]
def b187 : List ℕ := [30130777491496872189343941997583450583981]
def h187 : List (List ℕ × List ℕ × ℕ) := []
def b188 : List ℕ := [1617314075355322857598294281069203650810934344439982417552594669]
def h188 : List (List ℕ × List ℕ × ℕ) := []
def b189 : List ℕ := [2513968960876511546571652294361005]
def h189 : List (List ℕ × List ℕ × ℕ) := []
def b190 : List ℕ := [182249616224579772186823474307540611779999469]
def h190 : List (List ℕ × List ℕ × ℕ) := [(x376,y,205695488),(x377,y,306151424)]
def b191 : List ℕ := [9969143896632740795530203359661]
def h191 : List (List ℕ × List ℕ × ℕ) := []
def b192 : List ℕ := [25107686185121093996966426279104784369048084153321858986281]
def h192 : List (List ℕ × List ℕ × ℕ) := []
def b193 : List ℕ := [68367731278053187269981132810326155525819020213825388898029]
def h193 : List (List ℕ × List ℕ × ℕ) := [(x374,y,805304832),(x375,y,1560271872)]
def b194 : List ℕ := [39459180982643913952436375422356921582383]
def h194 : List (List ℕ × List ℕ × ℕ) := [(x342,y,54001664),(x343,y,67108352),(x344,y,90166184)]
def b195 : List ℕ := [11951011291937988059711679179167087644152368077]
def h195 : List (List ℕ × List ℕ × ℕ) := []
def b196 : List ℕ := [7041207277570524707329448355713885816426717295320796141]
def h196 : List (List ℕ × List ℕ × ℕ) := []
def b197 : List ℕ := [115096929881730479768427619654776740160795222491214959]
def h197 : List (List ℕ × List ℕ × ℕ) := [(x341,y,54001664),(x373,y,306151424)]
def b198 : List ℕ := [779864400316180531042065038146193271708514592262851044920301]
def h198 : List (List ℕ × List ℕ × ℕ) := [(x296,y,524222),(x297,y,524288)]
def b199 : List ℕ := [932916724214379139907150114232732024706093373415074541]
def h199 : List (List ℕ × List ℕ × ℕ) := [(x255,y,507902),(x256,y,524222),(x301,y,566912),(x302,y,699008),(x303,y,786432),(x304,y,803498),(x305,y,896928),(x306,y,1048574)]
def b200 : List ℕ := [1992308085716861526574685886769466602145847167341288262431661679]
def h200 : List (List ℕ × List ℕ × ℕ) := [(x205,y,262112),(x258,y,524288),(x206,y,507902),(x260,y,566912)]
def b201 : List ℕ := [168443055438153814437292454391035371915]
def h201 : List (List ℕ × List ℕ × ℕ) := []
def b202 : List ℕ := [424569534874765070270438699713576851242497664554743715059]
def h202 : List (List ℕ × List ℕ × ℕ) := []
def b203 : List ℕ := [159507101671041946111930537215213]
def h203 : List (List ℕ × List ℕ × ℕ) := []
def b204 : List ℕ := [14657368003085816957861757226364778895984845]
def h204 : List (List ℕ × List ℕ × ℕ) := [(x295,y,1265658)]
def b205 : List ℕ := [710051964864746227431780537381273121200317049037]
def h205 : List (List ℕ × List ℕ × ℕ) := [(x253,y,524288)]
def b206 : List ℕ := [67649711869620236918010118598311681573454325988211691708014581489197]
def h206 : List (List ℕ × List ℕ × ℕ) := []
def b207 : List ℕ := [2923109000316948863609743082469553899]
def h207 : List (List ℕ × List ℕ × ℕ) := []
def b208 : List ℕ := [50994741830493444206781477333042161244171820468134116061069001]
def h208 : List (List ℕ × List ℕ × ℕ) := []
def b209 : List ℕ := [3162049608911007580280691397421871601361264327134432414467065321]
def h209 : List (List ℕ × List ℕ × ℕ) := []
def b210 : List ℕ := [2974348375141814826730939910769516627736033911279939437]
def h210 : List (List ℕ × List ℕ × ℕ) := []
def b211 : List ℕ := [13082968826771951501316253835880052598074707939892515762667718351561]
def h211 : List (List ℕ × List ℕ × ℕ) := []
def b212 : List ℕ := [302083369864908726294429]
def h212 : List (List ℕ × List ℕ × ℕ) := []
def b213 : List ℕ := [10788112747971500371096403925646537551995142450560225911951557418999471]
def h213 : List (List ℕ × List ℕ × ℕ) := []
def b214 : List ℕ := [154422884638737196045177615770456303504215633321]
def h214 : List (List ℕ × List ℕ × ℕ) := []
def b215 : List ℕ := [81003743307074174463082834877836943]
def h215 : List (List ℕ × List ℕ × ℕ) := []
def b216 : List ℕ := [527709001204120848207400330838499676301643420202347858251631]
def h216 : List (List ℕ × List ℕ × ℕ) := [(x335,y,12189648),(x336,y,12855968),(x372,y,32505728)]
def b217 : List ℕ := [26341436583148338511814693263201887789408181988912641095319200673984367]
def h217 : List (List ℕ × List ℕ × ℕ) := [(x292,y,1048448),(x337,y,11184128),(x338,y,12189648),(x339,y,12855968),(x294,y,1265658)]
def b218 : List ℕ := [20932095574410900870732870442027285327]
def h218 : List (List ℕ × List ℕ × ℕ) := []
def b219 : List ℕ := [17856949348200027434966664652095893995463351865335933360777431707853]
def h219 : List (List ℕ × List ℕ × ℕ) := [(x249,y,507902),(x250,y,524288),(x251,y,699008),(x252,y,786432),(x340,y,2096894)]
def b220 : List ℕ := [1533275058292135129400330650105230332216735303078896313670381]
def h220 : List (List ℕ × List ℕ × ℕ) := [(x202,y,253952),(x203,y,262112),(x204,y,338582),(x254,y,699008)]
def b221 : List ℕ := [128388902188748449281701807692118694171971026695651183]
def h221 : List (List ℕ × List ℕ × ℕ) := []
def b222 : List ℕ := [6271623045812925988560033774779797344620867645271522110411]
def h222 : List (List ℕ × List ℕ × ℕ) := [(x397,y,260045792)]
def b223 : List ℕ := [13927775510929933213354906838841002749152123910125]
def h223 : List (List ℕ × List ℕ × ℕ) := [(x371,y,8126432)]
def b224 : List ℕ := [3443223929607783239994532237555690826628891853]
def h224 : List (List ℕ × List ℕ × ℕ) := [(x334,y,4194272)]
def b225 : List ℕ := [197412145377034842626664914793953434682791409956505738200181167]
def h225 : List (List ℕ × List ℕ × ℕ) := [(x291,y,3145328)]
def b226 : List ℕ := [19407143897109841951839585153671169238850507575447769641]
def h226 : List (List ℕ × List ℕ × ℕ) := [(x201,y,253952)]
def b227 : List ℕ := [161771774598356855940773846746135179]
def h227 : List (List ℕ × List ℕ × ℕ) := []
def b228 : List ℕ := [587397867955477709822193342387492321743251081736504454688986006693471369]
def h228 : List (List ℕ × List ℕ × ℕ) := []
def b229 : List ℕ := [3045568377388001252679177330995]
def h229 : List (List ℕ × List ℕ × ℕ) := []
def b230 : List ℕ := [46013514186510394250758902822709997191125551863978287]
def h230 : List (List ℕ × List ℕ × ℕ) := [(x199,y,210944),(x290,y,4194272),(x200,y,262112)]
def b231 : List ℕ := [430727540071739667776819373173548388951601971]
def h231 : List (List ℕ × List ℕ × ℕ) := []
def b232 : List ℕ := [49054144031430563138924658907950620609089378873168873085371341]
def h232 : List (List ℕ × List ℕ × ℕ) := [(x152,y,156972),(x153,y,195072),(x154,y,196584),(x155,y,210944),(x156,y,253952),(x207,y,338582),(x208,y,408704),(x209,y,524222)]
def b233 : List ℕ := [25112442964072333657823114623114288440166278773711824589424196275]
def h233 : List (List ℕ × List ℕ × ℕ) := []
def b234 : List ℕ := [210602623042959274525706382053465919518317]
def h234 : List (List ℕ × List ℕ × ℕ) := [(x151,y,131072)]
def b235 : List ℕ := [8498486475184418811804643884232437033]
def h235 : List (List ℕ × List ℕ × ℕ) := []
def b236 : List ℕ := [26589497771328235973730990087436426375115213]
def h236 : List (List ℕ × List ℕ × ℕ) := []
def b237 : List ℕ := [6204197187225612907955]
def h237 : List (List ℕ × List ℕ × ℕ) := []
def b238 : List ℕ := [1157501493147586052592918442576596212439485546336973]
def h238 : List (List ℕ × List ℕ × ℕ) := []
def b239 : List ℕ := [804318864642095]
def h239 : List (List ℕ × List ℕ × ℕ) := []
def b240 : List ℕ := [205292806970532811]
def h240 : List (List ℕ × List ℕ × ℕ) := []
def b241 : List ℕ := [291196091058544430996984096820112537144329959320939676483531]
def h241 : List (List ℕ × List ℕ × ℕ) := [(x197,y,786432),(x198,y,896928),(x248,y,2096894)]
def b242 : List ℕ := [9917937842148126476006805656199373]
def h242 : List (List ℕ × List ℕ × ℕ) := [(x150,y,524288)]
def b243 : List ℕ := [198541591343028050959380783969230811358618978239674599704300436129517]
def h243 : List (List ℕ × List ℕ × ℕ) := [(x101,y,63488),(x102,y,66048),(x103,y,79104),(x104,y,95232),(x105,y,131064),(x106,y,131072),(x107,y,156972),(x108,y,195072),(x210,y,262112)]
def b244 : List ℕ := [191513330830007727829189426724777529219813370888122061]
def h244 : List (List ℕ × List ℕ × ℕ) := [(x73,y,9344),(x74,y,9888),(x75,y,10664),(x76,y,11904),(x77,y,13184),(x78,y,16382),(x79,y,18542),(x173,y,50222),(x276,y,131072),(x80,y,26162)]
def b245 : List ℕ := [2689759559894429611541970039725118625093036108747]
def h245 : List (List ℕ × List ℕ × ℕ) := []
def b246 : List ℕ := [30945057147548000598344678645366521749594369077764657775]
def h246 : List (List ℕ × List ℕ × ℕ) := []
def b247 : List ℕ := [1875281954852948579751669040478822921600941277308515347181]
def h247 : List (List ℕ × List ℕ × ℕ) := [(x149,y,210944),(x72,y,13184)]
def b248 : List ℕ := [2863480576750685298300642057702027564657711026907053]
def h248 : List (List ℕ × List ℕ × ℕ) := []
def b249 : List ℕ := [83044560473253594000877107631]
def h249 : List (List ℕ × List ℕ × ℕ) := []
def b250 : List ℕ := [848636861681593496214374567705793046129459057958481735527078947701881711]
def h250 : List (List ℕ × List ℕ × ℕ) := [(x100,y,210944),(x71,y,13184)]
def b251 : List ℕ := [5284267315517884948209219503297969363689]
def h251 : List (List ℕ × List ℕ × ℕ) := []
def b252 : List ℕ := [207065539183531311222993044347409274878767]
def h252 : List (List ℕ × List ℕ × ℕ) := []
def b253 : List ℕ := [19938707865660960196980662679494825]
def h253 : List (List ℕ × List ℕ × ℕ) := []
def b254 : List ℕ := [302819925673384502853475093221613]
def h254 : List (List ℕ × List ℕ × ℕ) := []
def b255 : List ℕ := [5624466347825312741942578464092397]
def h255 : List (List ℕ × List ℕ × ℕ) := [(x247,y,16777184)]
def b256 : List ℕ := [9446695247569584718305758505]
def h256 : List (List ℕ × List ℕ × ℕ) := []
def b257 : List ℕ := [2971283911834239072357026557895615230314911127168695245]
def h257 : List (List ℕ × List ℕ × ℕ) := [(x195,y,8126402),(x196,y,11184128)]
def b258 : List ℕ := [2957148363666447418576721711]
def h258 : List (List ℕ × List ℕ × ℕ) := [(x148,y,524288)]
def b259 : List ℕ := [5432118977093761497978597463984988182503085]
def h259 : List (List ℕ × List ℕ × ℕ) := [(x99,y,131072)]
def b260 : List ℕ := [197868510828589045682495062803849453]
def h260 : List (List ℕ × List ℕ × ℕ) := [(x67,y,13184),(x68,y,18542),(x69,y,24572),(x70,y,25112)]
def b261 : List ℕ := [28504320155587210159385998701532767833752676019]
def h261 : List (List ℕ × List ℕ × ℕ) := []
def b262 : List ℕ := [717753170041637158147307765024478183373]
def h262 : List (List ℕ × List ℕ × ℕ) := [(x98,y,52322)]
def b263 : List ℕ := [2368876334628899266222108879]
def h263 : List (List ℕ × List ℕ × ℕ) := []
def b264 : List ℕ := [402505086258880497739121133956590490056906794850937914475225230797]
def h264 : List (List ℕ × List ℕ × ℕ) := [(x147,y,524288)]
def b265 : List ℕ := [1420546919517926707476593203153893614655051253195]
def h265 : List (List ℕ × List ℕ × ℕ) := [(x97,y,131072)]
def b266 : List ℕ := [195915883855022704264620216354077425833226415252962127597]
def h266 : List (List ℕ × List ℕ × ℕ) := [(x65,y,18542),(x66,y,26162)]
def b267 : List ℕ := [395542145373871205182873584937058029]
def h267 : List (List ℕ × List ℕ × ℕ) := []
def b268 : List ℕ := [30634059085541914338568149527490164521742005829910920783571661]
def h268 : List (List ℕ × List ℕ × ℕ) := [(x39,y,4944),(x40,y,5504),(x41,y,6144),(x42,y,6278),(x43,y,7874),(x44,y,8192),(x45,y,9344)]
def b269 : List ℕ := [5558174312006739982656497365250723413396740743445540770265686957]
def h269 : List (List ℕ × List ℕ × ℕ) := []
def b270 : List ℕ := [384925435466675537185117044956296121840072828230772920471759]
def h270 : List (List ℕ × List ℕ × ℕ) := [(x411,y,1048574)]
def b271 : List ℕ := [68873137154636406733675072930147679168438558014399516380987]
def h271 : List (List ℕ × List ℕ × ℕ) := []
def b272 : List ℕ := [31130211833301686384120369918172519774499804997434489390021683]
def h272 : List (List ℕ × List ℕ × ℕ) := [(x289,y,15584)]
def b273 : List ℕ := [382573713195128831669569089901419119]
def h273 : List (List ℕ × List ℕ × ℕ) := [(x22,y,258),(x64,y,1532)]
def b274 : List ℕ := [59841484099055860374571847190929297163269646954568655524043]
def h274 : List (List ℕ × List ℕ × ℕ) := []
def b275 : List ℕ := [1534478627768818321525179167838640246539621842857]
def h275 : List (List ℕ × List ℕ × ℕ) := []
def b276 : List ℕ := [125455365758445211973806385258898470522414730938327461694087804077]
def h276 : List (List ℕ × List ℕ × ℕ) := []
def b277 : List ℕ := [5349009540366523551847957732185287060341]
def h277 : List (List ℕ × List ℕ × ℕ) := []
def b278 : List ℕ := [12799012642878589900449651092152640537061616271160855382648609679]
def h278 : List (List ℕ × List ℕ × ℕ) := []
def b279 : List ℕ := [1091473201278676490630937803]
def h279 : List (List ℕ × List ℕ × ℕ) := [(x246,y,12242),(x194,y,6362)]
def b280 : List ℕ := [784955142031992979277170897578964282496028698337803607824751]
def h280 : List (List ℕ × List ℕ × ℕ) := [(x146,y,3182),(x333,y,16382),(x395,y,262112),(x396,y,524288)]
def b281 : List ℕ := [65098394950528617612451836653421445227605385689792211008663698353455]
def h281 : List (List ℕ × List ℕ × ℕ) := []
def b282 : List ℕ := [5596542784980939441189371442996315903535]
def h282 : List (List ℕ × List ℕ × ℕ) := [(x245,y,131072)]
def b283 : List ℕ := [162402199041586989632456359243695646051]
def h283 : List (List ℕ × List ℕ × ℕ) := [(x193,y,8192)]
def b284 : List ℕ := [5868710284816842864946480949217396497651803302191347057520792267]
def h284 : List (List ℕ × List ℕ × ℕ) := []
def b285 : List ℕ := [3134968455680257392787591746312823156275469355289723572514967]
def h285 : List (List ℕ × List ℕ × ℕ) := []
def b286 : List ℕ := [35003049249740718672571916777104349345134299]
def h286 : List (List ℕ × List ℕ × ℕ) := []
def b287 : List ℕ := [382970614487964192657952876902427929459398721634656937946409]
def h287 : List (List ℕ × List ℕ × ℕ) := [(x191,y,499712),(x192,y,524222)]
def b288 : List ℕ := [1868410900841987732212042348123096302384426801419251670697]
def h288 : List (List ℕ × List ℕ × ℕ) := [(x95,y,131072)]
def b289 : List ℕ := [221508928243662894603853924165349042372075127965246142879077349938664453487]
def h289 : List (List ℕ × List ℕ × ℕ) := [(x20,y,192),(x38,y,488),(x145,y,3182),(x96,y,3062)]
def b290 : List ℕ := [5858280295351425251055112007895505223415886617939117]
def h290 : List (List ℕ × List ℕ × ℕ) := []
def b291 : List ℕ := [886942998700265139108397769110280080588413222556038710593162287]
def h291 : List (List ℕ × List ℕ × ℕ) := [(x370,y,1048574)]
def b292 : List ℕ := [45984843215500382262784157389741503257688380586607026499263021]
def h292 : List (List ℕ × List ℕ × ℕ) := [(x287,y,262112)]
def b293 : List ℕ := [377475777067929787442103798653128748992511694580838057551866157]
def h293 : List (List ℕ × List ℕ × ℕ) := []
def b294 : List ℕ := [2494130741019661558470475527665453]
def h294 : List (List ℕ × List ℕ × ℕ) := [(x94,y,8192)]
def b295 : List ℕ := [5107270232317601117926085944296070779134340735461390658300096250066921]
def h295 : List (List ℕ × List ℕ × ℕ) := []
def b296 : List ℕ := [229593004931575373953123726045290800897452007917]
def h296 : List (List ℕ × List ℕ × ℕ) := [(x369,y,33548288)]
def b297 : List ℕ := [14514811961617063197643162315696321361320585158753231]
def h297 : List (List ℕ × List ℕ × ℕ) := [(x332,y,1048574)]
def b298 : List ℕ := [297355016066040146937190061]
def h298 : List (List ℕ × List ℕ × ℕ) := [(x244,y,249728)]
def b299 : List ℕ := [158374016177864329202348145130304494127]
def h299 : List (List ℕ × List ℕ × ℕ) := []
def b300 : List ℕ := [70094463801490570442152910547702383]
def h300 : List (List ℕ × List ℕ × ℕ) := []
def b301 : List ℕ := [354535819567843210661857217729642878005496797]
def h301 : List (List ℕ × List ℕ × ℕ) := [(x394,y,36457952)]
def b302 : List ℕ := [6030749883880959859667612983008284776108024800185974271405]
def h302 : List (List ℕ × List ℕ × ℕ) := [(x368,y,3405824)]
def b303 : List ℕ := [243373421684466120747815342800821198276357679369]
def h303 : List (List ℕ × List ℕ × ℕ) := []
def b304 : List ℕ := [54370334342950975108497053225]
def h304 : List (List ℕ × List ℕ × ℕ) := [(x243,y,499424),(x286,y,1048448)]
def b305 : List ℕ := [13402457701605020661794827305684230965669822090826207431599160686500811]
def h305 : List (List ℕ × List ℕ × ℕ) := [(x188,y,131072),(x189,y,242798)]
def b306 : List ℕ := [7997506110738647370222080938055988002081762912274105289543459919]
def h306 : List (List ℕ × List ℕ × ℕ) := [(x142,y,15608),(x190,y,131072)]
def b307 : List ℕ := [770576419370798734151464958699]
def h307 : List (List ℕ × List ℕ × ℕ) := []
def b308 : List ℕ := [1244285663093316660375381527287061852309]
def h308 : List (List ℕ × List ℕ × ℕ) := []
def b309 : List ℕ := [987998907180367105970325902380947837769672030970617257]
def h309 : List (List ℕ × List ℕ × ℕ) := [(x187,y,264128)]
def b310 : List ℕ := [5525406425478621595500339583236481809071523]
def h310 : List (List ℕ × List ℕ × ℕ) := [(x140,y,131072),(x141,y,242798)]
def b311 : List ℕ := [488795547658618946729621133791460695524077195647723423590733]
def h311 : List (List ℕ × List ℕ × ℕ) := [(x60,y,4128),(x61,y,5504),(x62,y,6144),(x143,y,12554)]
def b312 : List ℕ := [869858238167289709050175986020959114140698211759]
def h312 : List (List ℕ × List ℕ × ℕ) := []
def b313 : List ℕ := [3306243499682688950757450261339928201]
def h313 : List (List ℕ × List ℕ × ℕ) := [(x18,y,1118),(x19,y,1664),(x11,y,104),(x12,y,128)]
def b314 : List ℕ := [188278957498167885539309649357024608344592403745115681273]
def h314 : List (List ℕ × List ℕ × ℕ) := []
def b315 : List ℕ := [13832145259435383789077561137714016993048113615760508013879067939]
def h315 : List (List ℕ × List ℕ × ℕ) := []
def b316 : List ℕ := [753289671180309020573372202892856667960363833332968243]
def h316 : List (List ℕ × List ℕ × ℕ) := []
def b317 : List ℕ := [143797569175416137570556382234885912363785203232381280737690018049901]
def h317 : List (List ℕ × List ℕ × ℕ) := [(x139,y,8192)]
def b318 : List ℕ := [3393467840072244166906225488699003636871009406343942124998002938852171]
def h318 : List (List ℕ × List ℕ × ℕ) := [(x91,y,3968),(x242,y,26408)]
def b319 : List ℕ := [2809739343596273418491680782833495487765358057]
def h319 : List (List ℕ × List ℕ × ℕ) := []
def b320 : List ℕ := [827325543417935162327220335512371861667122424697432447518375252683]
def h320 : List (List ℕ × List ℕ × ℕ) := [(x410,y,16777184)]
def b321 : List ℕ := [145361960566424522491951444701]
def h321 : List (List ℕ × List ℕ × ℕ) := []
def b322 : List ℕ := [8140267167567545065738418959463021244025193]
def h322 : List (List ℕ × List ℕ × ℕ) := [(x407,y,4194272)]
def b323 : List ℕ := [7766911842613061462167063689171505789609314702324012799409611]
def h323 : List (List ℕ × List ℕ × ℕ) := [(x403,y,3405824),(x409,y,9621944)]
def b324 : List ℕ := [424056694285544673446561794131947912855098560359715792977059643348637]
def h324 : List (List ℕ × List ℕ × ℕ) := []
def b325 : List ℕ := [2246243315055166770358228523809929520200471349710508809]
def h325 : List (List ℕ × List ℕ × ℕ) := [(x402,y,4194272),(x393,y,1202744)]
def b326 : List ℕ := [371505312209226992709096078214538163259742867829757839]
def h326 : List (List ℕ × List ℕ × ℕ) := []
def b327 : List ℕ := [838783194825825146426148875337851748628002415369904527718889602570391]
def h327 : List (List ℕ × List ℕ × ℕ) := [(x406,y,4194272)]
def b328 : List ℕ := [5131168349168565959295114041444281622990841494573]
def h328 : List (List ℕ × List ℕ × ℕ) := [(x386,y,524222)]
def b329 : List ℕ := [87146671957666741370613302489140901029476353133]
def h329 : List (List ℕ × List ℕ × ℕ) := [(x241,y,75182)]
def b330 : List ℕ := [5839040077888096090174738672047392828222681984195693]
def h330 : List (List ℕ × List ℕ × ℕ) := [(x90,y,6008)]
def b331 : List ℕ := [160761614918142469426189698613535910655617449]
def h331 : List (List ℕ × List ℕ × ℕ) := []
def b332 : List ℕ := [209931874921998891471273992786357007688334525621151503593]
def h332 : List (List ℕ × List ℕ × ℕ) := []
def b333 : List ℕ := [956274737288982258442921697245104625747023415552255935213]
def h333 : List (List ℕ × List ℕ × ℕ) := [(x401,y,18785048)]
def b334 : List ℕ := [659657064445516361471777888782462205364369141673]
def h334 : List (List ℕ × List ℕ × ℕ) := []
def b335 : List ℕ := [23703727875178844082849841521481602861695645637667177165]
def h335 : List (List ℕ × List ℕ × ℕ) := [(x384,y,3405824),(x392,y,6152192),(x385,y,4696262)]
def b336 : List ℕ := [2875823970413637868459445008549376259214214360852591]
def h336 : List (List ℕ × List ℕ × ℕ) := [(x367,y,1048574)]
def b337 : List ℕ := [878125563673420429671993583088081693216171254733]
def h337 : List (List ℕ × List ℕ × ℕ) := [(x285,y,262112)]
def b338 : List ℕ := [12579125651046663546183714045283412519270296747521327480910925]
def h338 : List (List ℕ × List ℕ × ℕ) := []
def b339 : List ℕ := [143914229295979074376326416845]
def h339 : List (List ℕ × List ℕ × ℕ) := [(x186,y,37592),(x240,y,131072)]
def b340 : List ℕ := [2724030439421090308241064958503585329758528693]
def h340 : List (List ℕ × List ℕ × ℕ) := []
def b341 : List ℕ := [438565267194623522537155683515475823]
def h341 : List (List ℕ × List ℕ × ℕ) := [(x89,y,6008),(x56,y,3968),(x57,y,5504),(x58,y,6008)]
def b342 : List ℕ := [171271552869635340279890149535538947842624435]
def h342 : List (List ℕ × List ℕ × ℕ) := []
def b343 : List ℕ := [80467917051497724148427515433410531291658049120057578689378911358720585]
def h343 : List (List ℕ × List ℕ × ℕ) := []
def b344 : List ℕ := [275799789409870134955404201179676896788104232751418517446052938325343599]
def h344 : List (List ℕ × List ℕ × ℕ) := [(x365,y,4194272)]
def b345 : List ℕ := [34594804220165028830997030315677196494733740240430059424546454730943204399855]
def h345 : List (List ℕ × List ℕ × ℕ) := [(x331,y,524288),(x366,y,2405792)]
def b346 : List ℕ := [5612361098292790257697864585866859556976313931]
def h346 : List (List ℕ × List ℕ × ℕ) := [(x185,y,75182)]
def b347 : List ℕ := [153545671169898119484962503085079446223279]
def h347 : List (List ℕ × List ℕ × ℕ) := []
def b348 : List ℕ := [7609331383621288396159682203094516773576523211]
def h348 : List (List ℕ × List ℕ × ℕ) := [(x137,y,253952),(x88,y,16382)]
def b349 : List ℕ := [947741145704022529673592156716113362672272574345305189542861]
def h349 : List (List ℕ × List ℕ × ℕ) := []
def b350 : List ℕ := [5442682891237011596109036490961036254839168621]
def h350 : List (List ℕ × List ℕ × ℕ) := [(x54,y,8192)]
def b351 : List ℕ := [115696070595103811286512027276840996625251336171291503]
def h351 : List (List ℕ × List ℕ × ℕ) := [(x32,y,992),(x33,y,1118),(x34,y,1664),(x35,y,3182),(x36,y,3302)]
def b352 : List ℕ := [65490581744536250896838125639629767944488149]
def h352 : List (List ℕ × List ℕ × ℕ) := []
def b353 : List ℕ := [2857060314783149071990751588279647642911401868423550713]
def h353 : List (List ℕ × List ℕ × ℕ) := []
def b354 : List ℕ := [192075972378579887319640881339809366088786764214104787277]
def h354 : List (List ℕ × List ℕ × ℕ) := []
def b355 : List ℕ := [2854065244730292065052925797428469788814172515]
def h355 : List (List ℕ × List ℕ × ℕ) := []
def b356 : List ℕ := [24632490807803747209606746817331021021643700741786406801296681]
def h356 : List (List ℕ × List ℕ × ℕ) := [(x239,y,1015424)]
def b357 : List ℕ := [81736395994476801771760502416696662715]
def h357 : List (List ℕ × List ℕ × ℕ) := [(x184,y,524288),(x136,y,243872),(x53,y,8192)]
def b358 : List ℕ := [272607921676047287502670118796272582248692929179951]
def h358 : List (List ℕ × List ℕ × ℕ) := []
def b359 : List ℕ := [33685084829907672919462680284778138870516156895849]
def h359 : List (List ℕ × List ℕ × ℕ) := [(x238,y,770048)]
def b360 : List ℕ := [11726383609991695093711710947308015784078143956832931787]
def h360 : List (List ℕ × List ℕ × ℕ) := [(x183,y,524288)]
def b361 : List ℕ := [1467826077580409542977913768487755593252287223384487209]
def h361 : List (List ℕ × List ℕ × ℕ) := [(x135,y,131072)]
def b362 : List ℕ := [5125491859681301149599561590607887144831694735]
def h362 : List (List ℕ × List ℕ × ℕ) := [(x86,y,13184)]
def b363 : List ℕ := [19513109659942033613087076104033066217]
def h363 : List (List ℕ × List ℕ × ℕ) := []
def b364 : List ℕ := [48096494129925655693275548527674637846039862093648803574697]
def h364 : List (List ℕ × List ℕ × ℕ) := [(x29,y,6362)]
def b365 : List ℕ := [12364319367326225521458595975137352085825785782579]
def h365 : List (List ℕ × List ℕ × ℕ) := []
def b366 : List ℕ := [13734043748199222301849193037002134012774774639]
def h366 : List (List ℕ × List ℕ × ℕ) := [(x14,y,2294),(x15,y,3182),(x52,y,8192),(x30,y,7622),(x31,y,7934)]
def b367 : List ℕ := [7100388525489231659056260447414891753683467020845720122542081492499961082772211]
def h367 : List (List ℕ × List ℕ × ℕ) := [(x9,y,104),(x17,y,752),(x7,y,62),(x23,y,128),(x4,y,48),(x5,y,62),(x28,y,128)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem closed {P : Finset ℕ} {m : ℕ} (H : Hyp P m) : St P [] y 5 → False := by
  have k0 : St P x51 y 752 → False := by
    exact chunk H code b0 h0 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k1 : St P x134 y 1952 → False := by
    exact chunk H code b1 h1 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k2 : St P x364 y 1048448 → False := by
    exact chunk H code b2 h2 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k3 : St P x283 y 131072 → False := by
    exact chunk H code b3 h3 (dead_holes (dead_cons k2 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k4 : St P x85 y 824 → False := by
    exact chunk H code b4 h4 (dead_holes (dead_cons k3 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k5 : St P x182 y 26162 → False := by
    exact chunk H code b5 h5 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k6 : St P x363 y 190754 → False := by
    exact chunk H code b6 h6 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k7 : St P x282 y 131072 → False := by
    exact chunk H code b7 h7 (dead_holes (dead_cons k6 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k8 : St P x362 y 499712 → False := by
    exact chunk H code b8 h8 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k9 : St P x281 y 131072 → False := by
    exact chunk H code b9 h9 (dead_holes (dead_cons k8 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k10 : St P x237 y 26162 → False := by
    exact chunk H code b10 h10 (dead_holes (dead_cons k9 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k11 : St P x236 y 20984 → False := by
    exact chunk H code b11 h11 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k12 : St P x235 y 31232 → False := by
    exact chunk H code b12 h12 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k13 : St P x400 y 13394432 → False := by
    exact chunk H code b13 h13 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k14 : St P x405 y 33548288 → False := by
    exact chunk H code b14 h14 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k15 : St P x399 y 8999384 → False := by
    exact chunk H code b15 h15 (dead_holes (dead_cons k14 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k16 : St P x391 y 7995392 → False := by
    exact chunk H code b16 h16 (dead_holes (dead_cons k15 (dead_cons k13 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k17 : St P x361 y 4194272 → False := by
    exact chunk H code b17 h17 (dead_holes (dead_cons k16 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k18 : St P x383 y 6152192 → False := by
    exact chunk H code b18 h18 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k19 : St P x360 y 4194272 → False := by
    exact chunk H code b19 h19 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k20 : St P x280 y 131072 → False := by
    exact chunk H code b20 h20 (dead_holes (dead_cons k19 (dead_cons k18 (dead_cons k17 dead_nil)))) (by decide +kernel) (by decide +kernel)
  have k21 : St P x180 y 16382 → False := by
    exact chunk H code b21 h21 (dead_holes (dead_cons k20 (dead_cons k12 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k22 : St P x329 y 262112 → False := by
    exact chunk H code b22 h22 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k23 : St P x234 y 52202 → False := by
    exact chunk H code b23 h23 (dead_holes (dead_cons k22 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k24 : St P x179 y 13184 → False := by
    exact chunk H code b24 h24 (dead_holes (dead_cons k23 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k25 : St P x133 y 8192 → False := by
    exact chunk H code b25 h25 (dead_holes (dead_cons k24 (dead_cons k21 (dead_cons k11 (dead_cons k10 (dead_cons k7 (dead_cons k5 dead_nil))))))) (by decide +kernel) (by decide +kernel)
  have k26 : St P x233 y 52322 → False := by
    exact chunk H code b26 h26 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k27 : St P x279 y 499712 → False := by
    exact chunk H code b27 h27 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k28 : St P x232 y 131072 → False := by
    exact chunk H code b28 h28 (dead_holes (dead_cons k27 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k29 : St P x178 y 19424 → False := by
    exact chunk H code b29 h29 (dead_holes (dead_cons k28 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k30 : St P x132 y 6008 → False := by
    exact chunk H code b30 h30 (dead_holes (dead_cons k29 (dead_cons k26 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k31 : St P x28 y 128 → False := by
    exact chunk H code b31 h31 (dead_holes (dead_cons k30 (dead_cons k25 (dead_cons k4 (dead_cons k1 (dead_cons k0 dead_nil)))))) (by decide +kernel) (by decide +kernel)
  have k32 : St P x278 y 8192 → False := by
    exact chunk H code b32 h32 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k33 : St P x231 y 18542 → False := by
    exact chunk H code b33 h33 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k34 : St P x49 y 264 → False := by
    exact chunk H code b34 h34 (dead_holes (dead_cons k33 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k35 : St P x131 y 4202 → False := by
    exact chunk H code b35 h35 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k36 : St P x177 y 120158 → False := by
    exact chunk H code b36 h36 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k37 : St P x230 y 131072 → False := by
    exact chunk H code b37 h37 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k38 : St P x176 y 74168 → False := by
    exact chunk H code b38 h38 (dead_holes (dead_cons k37 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k39 : St P x229 y 131072 → False := by
    exact chunk H code b39 h39 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k40 : St P x175 y 67232 → False := by
    exact chunk H code b40 h40 (dead_holes (dead_cons k39 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k41 : St P x48 y 192 → False := by
    exact chunk H code b41 h41 (dead_holes (dead_cons k40 (dead_cons k38 (dead_cons k36 (dead_cons k35 dead_nil))))) (by decide +kernel) (by decide +kernel)
  have k42 : St P x5 y 62 → False := by
    exact chunk H code b42 h42 (dead_holes (dead_cons k41 (dead_cons k34 (dead_cons k32 dead_nil)))) (by decide +kernel) (by decide +kernel)
  have k43 : St P x174 y 13184 → False := by
    exact chunk H code b43 h43 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k44 : St P x359 y 4194272 → False := by
    exact chunk H code b44 h44 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k45 : St P x228 y 131072 → False := by
    exact chunk H code b45 h45 (dead_holes (dead_cons k44 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k46 : St P x129 y 8192 → False := by
    exact chunk H code b46 h46 (dead_holes (dead_cons k45 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k47 : St P x47 y 992 → False := by
    exact chunk H code b47 h47 (dead_holes (dead_cons k46 (dead_cons k43 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k48 : St P x328 y 16382 → False := by
    exact chunk H code b48 h48 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k49 : St P x358 y 524288 → False := by
    exact chunk H code b49 h49 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k50 : St P x277 y 9344 → False := by
    exact chunk H code b50 h50 (dead_holes (dead_cons k49 (dead_cons k48 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k51 : St P x25 y 572 → False := by
    exact chunk H code b51 h51 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k52 : St P x81 y 8192 → False := by
    exact chunk H code b52 h52 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k53 : St P x46 y 752 → False := by
    exact chunk H code b53 h53 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k54 : St P x8 y 62 → False := by
    exact chunk H code b54 h54 (dead_holes (dead_cons k53 (dead_cons k52 (dead_cons k51 dead_nil)))) (by decide +kernel) (by decide +kernel)
  have k55 : St P x4 y 48 → False := by
    exact chunk H code b55 h55 (dead_holes (dead_cons k54 (dead_cons k50 (dead_cons k47 dead_nil)))) (by decide +kernel) (by decide +kernel)
  have k56 : St P x45 y 9344 → False := by
    exact chunk H code b56 h56 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k57 : St P x80 y 26162 → False := by
    exact chunk H code b57 h57 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k58 : St P x276 y 131072 → False := by
    exact chunk H code b58 h58 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k59 : St P x275 y 253952 → False := by
    exact chunk H code b59 h59 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k60 : St P x327 y 1048448 → False := by
    exact chunk H code b60 h60 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k61 : St P x173 y 50222 → False := by
    exact chunk H code b61 h61 (dead_holes (dead_cons k60 (dead_cons k59 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k62 : St P x127 y 26574 → False := by
    exact chunk H code b62 h62 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k63 : St P x79 y 18542 → False := by
    exact chunk H code b63 h63 (dead_holes (dead_cons k62 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k64 : St P x126 y 33024 → False := by
    exact chunk H code b64 h64 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k65 : St P x125 y 26574 → False := by
    exact chunk H code b65 h65 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k66 : St P x172 y 100448 → False := by
    exact chunk H code b66 h66 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k67 : St P x171 y 66048 → False := by
    exact chunk H code b67 h67 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k68 : St P x226 y 131072 → False := by
    exact chunk H code b68 h68 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k69 : St P x326 y 528384 → False := by
    exact chunk H code b69 h69 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k70 : St P x274 y 524288 → False := by
    exact chunk H code b70 h70 (dead_holes (dead_cons k69 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k71 : St P x325 y 524288 → False := by
    exact chunk H code b71 h71 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k72 : St P x273 y 6697088 → False := by
    exact chunk H code b72 h72 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k73 : St P x272 y 4194272 → False := by
    exact chunk H code b73 h73 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k74 : St P x224 y 131072 → False := by
    exact chunk H code b74 h74 (dead_holes (dead_cons k73 (dead_cons k72 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k75 : St P x170 y 52322 → False := by
    exact chunk H code b75 h75 (dead_holes (dead_cons k74 (dead_cons k71 (dead_cons k70 dead_nil)))) (by decide +kernel) (by decide +kernel)
  have k76 : St P x124 y 26162 → False := by
    exact chunk H code b76 h76 (dead_holes (dead_cons k75 (dead_cons k68 (dead_cons k67 (dead_cons k66 dead_nil))))) (by decide +kernel) (by decide +kernel)
  have k77 : St P x169 y 131072 → False := by
    exact chunk H code b77 h77 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k78 : St P x324 y 16777184 → False := by
    exact chunk H code b78 h78 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k79 : St P x323 y 9642624 → False := by
    exact chunk H code b79 h79 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k80 : St P x168 y 63488 → False := by
    exact chunk H code b80 h80 (dead_holes (dead_cons k79 (dead_cons k78 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k81 : St P x123 y 25112 → False := by
    exact chunk H code b81 h81 (dead_holes (dead_cons k80 (dead_cons k77 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k82 : St P x122 y 19158 → False := by
    exact chunk H code b82 h82 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k83 : St P x167 y 210944 → False := by
    exact chunk H code b83 h83 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k84 : St P x270 y 1226112 → False := by
    exact chunk H code b84 h84 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k85 : St P x322 y 2729984 → False := by
    exact chunk H code b85 h85 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k86 : St P x382 y 6539264 → False := by
    exact chunk H code b86 h86 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k87 : St P x357 y 4746494 → False := by
    exact chunk H code b87 h87 (dead_holes (dead_cons k86 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k88 : St P x356 y 2729984 → False := by
    exact chunk H code b88 h88 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k89 : St P x321 y 2373248 → False := by
    exact chunk H code b89 h89 (dead_holes (dead_cons k88 (dead_cons k87 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k90 : St P x269 y 1048574 → False := by
    exact chunk H code b90 h90 (dead_holes (dead_cons k89 (dead_cons k85 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k91 : St P x320 y 4194272 → False := by
    exact chunk H code b91 h91 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k92 : St P x319 y 2729984 → False := by
    exact chunk H code b92 h92 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k93 : St P x318 y 67108352 → False := by
    exact chunk H code b93 h93 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k94 : St P x223 y 524288 → False := by
    exact chunk H code b94 h94 (dead_holes (dead_cons k93 (dead_cons k92 (dead_cons k91 (dead_cons k90 (dead_cons k84 dead_nil)))))) (by decide +kernel) (by decide +kernel)
  have k95 : St P x121 y 18542 → False := by
    exact chunk H code b95 h95 (dead_holes (dead_cons k94 (dead_cons k83 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k96 : St P x78 y 16382 → False := by
    exact chunk H code b96 h96 (dead_holes (dead_cons k95 (dead_cons k82 (dead_cons k81 (dead_cons k76 (dead_cons k65 (dead_cons k64 dead_nil))))))) (by decide +kernel) (by decide +kernel)
  have k97 : St P x120 y 63488 → False := by
    exact chunk H code b97 h97 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k98 : St P x166 y 63488 → False := by
    exact chunk H code b98 h98 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k99 : St P x119 y 48768 → False := by
    exact chunk H code b99 h99 (dead_holes (dead_cons k98 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k100 : St P x165 y 149504 → False := by
    exact chunk H code b100 h100 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k101 : St P x404 y 16777184 → False := by
    exact chunk H code b101 h101 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k102 : St P x408 y 33554168 → False := by
    exact chunk H code b102 h102 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k103 : St P x398 y 8126432 → False := by
    exact chunk H code b103 h103 (dead_holes (dead_cons k102 (dead_cons k101 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k104 : St P x381 y 2113472 → False := by
    exact chunk H code b104 h104 (dead_holes (dead_cons k103 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k105 : St P x222 y 253952 → False := by
    exact chunk H code b105 h105 (dead_holes (dead_cons k104 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k106 : St P x267 y 253952 → False := by
    exact chunk H code b106 h106 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k107 : St P x118 y 33024 → False := by
    exact chunk H code b107 h107 (dead_holes (dead_cons k106 (dead_cons k105 (dead_cons k100 dead_nil)))) (by decide +kernel) (by decide +kernel)
  have k108 : St P x221 y 338582 → False := by
    exact chunk H code b108 h108 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k109 : St P x317 y 1048574 → False := by
    exact chunk H code b109 h109 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k110 : St P x220 y 262112 → False := by
    exact chunk H code b110 h110 (dead_holes (dead_cons k109 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k111 : St P x266 y 699008 → False := by
    exact chunk H code b111 h111 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k112 : St P x316 y 1793984 → False := by
    exact chunk H code b112 h112 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k113 : St P x355 y 4534952 → False := by
    exact chunk H code b113 h113 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k114 : St P x354 y 4194272 → False := by
    exact chunk H code b114 h114 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k115 : St P x353 y 8126432 → False := by
    exact chunk H code b115 h115 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k116 : St P x352 y 4821332 → False := by
    exact chunk H code b116 h116 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k117 : St P x351 y 4194272 → False := by
    exact chunk H code b117 h117 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k118 : St P x314 y 1048448 → False := by
    exact chunk H code b118 h118 (dead_holes (dead_cons k117 (dead_cons k116 (dead_cons k115 dead_nil)))) (by decide +kernel) (by decide +kernel)
  have k119 : St P x265 y 524288 → False := by
    exact chunk H code b119 h119 (dead_holes (dead_cons k118 (dead_cons k114 (dead_cons k113 (dead_cons k112 dead_nil))))) (by decide +kernel) (by decide +kernel)
  have k120 : St P x163 y 131072 → False := by
    exact chunk H code b120 h120 (dead_holes (dead_cons k119 (dead_cons k111 (dead_cons k110 (dead_cons k108 dead_nil))))) (by decide +kernel) (by decide +kernel)
  have k121 : St P x117 y 28032 → False := by
    exact chunk H code b121 h121 (dead_holes (dead_cons k120 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k122 : St P x218 y 301332 → False := by
    exact chunk H code b122 h122 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k123 : St P x217 y 262112 → False := by
    exact chunk H code b123 h123 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k124 : St P x162 y 253952 → False := by
    exact chunk H code b124 h124 (dead_holes (dead_cons k123 (dead_cons k122 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k125 : St P x313 y 13393928 → False := by
    exact chunk H code b125 h125 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k126 : St P x264 y 1048448 → False := by
    exact chunk H code b126 h126 (dead_holes (dead_cons k125 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k127 : St P x216 y 524288 → False := by
    exact chunk H code b127 h127 (dead_holes (dead_cons k126 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k128 : St P x161 y 131072 → False := by
    exact chunk H code b128 h128 (dead_holes (dead_cons k127 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k129 : St P x116 y 25112 → False := by
    exact chunk H code b129 h129 (dead_holes (dead_cons k128 (dead_cons k124 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k130 : St P x77 y 13184 → False := by
    exact chunk H code b130 h130 (dead_holes (dead_cons k129 (dead_cons k121 (dead_cons k107 (dead_cons k99 (dead_cons k97 dead_nil)))))) (by decide +kernel) (by decide +kernel)
  have k131 : St P x76 y 11904 → False := by
    exact chunk H code b131 h131 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k132 : St P x215 y 240608 → False := by
    exact chunk H code b132 h132 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k133 : St P x263 y 262112 → False := by
    exact chunk H code b133 h133 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k134 : St P x214 y 195072 → False := by
    exact chunk H code b134 h134 (dead_holes (dead_cons k133 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k135 : St P x213 y 149504 → False := by
    exact chunk H code b135 h135 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k136 : St P x160 y 131072 → False := by
    exact chunk H code b136 h136 (dead_holes (dead_cons k135 (dead_cons k134 (dead_cons k132 dead_nil)))) (by decide +kernel) (by decide +kernel)
  have k137 : St P x115 y 85304 → False := by
    exact chunk H code b137 h137 (dead_holes (dead_cons k136 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k138 : St P x159 y 85304 → False := by
    exact chunk H code b138 h138 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k139 : St P x114 y 74168 → False := by
    exact chunk H code b139 h139 (dead_holes (dead_cons k138 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k140 : St P x212 y 262112 → False := by
    exact chunk H code b140 h140 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k141 : St P x158 y 131072 → False := by
    exact chunk H code b141 h141 (dead_holes (dead_cons k140 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k142 : St P x113 y 63978 → False := by
    exact chunk H code b142 h142 (dead_holes (dead_cons k141 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k143 : St P x112 y 48768 → False := by
    exact chunk H code b143 h143 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k144 : St P x75 y 10664 → False := by
    exact chunk H code b144 h144 (dead_holes (dead_cons k143 (dead_cons k142 (dead_cons k139 (dead_cons k137 dead_nil))))) (by decide +kernel) (by decide +kernel)
  have k145 : St P x262 y 262112 → False := by
    exact chunk H code b145 h145 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k146 : St P x111 y 100448 → False := by
    exact chunk H code b146 h146 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k147 : St P x211 y 524288 → False := by
    exact chunk H code b147 h147 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k148 : St P x110 y 74168 → False := by
    exact chunk H code b148 h148 (dead_holes (dead_cons k147 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k149 : St P x109 y 63488 → False := by
    exact chunk H code b149 h149 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k150 : St P x74 y 9888 → False := by
    exact chunk H code b150 h150 (dead_holes (dead_cons k149 (dead_cons k148 (dead_cons k146 (dead_cons k145 dead_nil))))) (by decide +kernel) (by decide +kernel)
  have k151 : St P x261 y 507902 → False := by
    exact chunk H code b151 h151 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k152 : St P x210 y 262112 → False := by
    exact chunk H code b152 h152 (dead_holes (dead_cons k151 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k153 : St P x108 y 195072 → False := by
    exact chunk H code b153 h153 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k154 : St P x107 y 156972 → False := by
    exact chunk H code b154 h154 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k155 : St P x312 y 699008 → False := by
    exact chunk H code b155 h155 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k156 : St P x209 y 524222 → False := by
    exact chunk H code b156 h156 (dead_holes (dead_cons k155 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k157 : St P x350 y 1048574 → False := by
    exact chunk H code b157 h157 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k158 : St P x349 y 786432 → False := by
    exact chunk H code b158 h158 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k159 : St P x208 y 408704 → False := by
    exact chunk H code b159 h159 (dead_holes (dead_cons k158 (dead_cons k157 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k160 : St P x207 y 338582 → False := by
    exact chunk H code b160 h160 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k161 : St P x260 y 566912 → False := by
    exact chunk H code b161 h161 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k162 : St P x310 y 896928 → False := by
    exact chunk H code b162 h162 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k163 : St P x309 y 786432 → False := by
    exact chunk H code b163 h163 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k164 : St P x390 y 4194272 → False := by
    exact chunk H code b164 h164 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k165 : St P x348 y 1048448 → False := by
    exact chunk H code b165 h165 (dead_holes (dead_cons k164 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k166 : St P x308 y 699008 → False := by
    exact chunk H code b166 h166 (dead_holes (dead_cons k165 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k167 : St P x307 y 566912 → False := by
    exact chunk H code b167 h167 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k168 : St P x380 y 1048574 → False := by
    exact chunk H code b168 h168 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k169 : St P x206 y 507902 → False := by
    exact chunk H code b169 h169 (dead_holes (dead_cons k168 (dead_cons k167 (dead_cons k166 (dead_cons k163 (dead_cons k162 dead_nil)))))) (by decide +kernel) (by decide +kernel)
  have k170 : St P x258 y 524288 → False := by
    exact chunk H code b170 h170 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k171 : St P x306 y 1048574 → False := by
    exact chunk H code b171 h171 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k172 : St P x305 y 896928 → False := by
    exact chunk H code b172 h172 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k173 : St P x304 y 803498 → False := by
    exact chunk H code b173 h173 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k174 : St P x303 y 786432 → False := by
    exact chunk H code b174 h174 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k175 : St P x379 y 8126432 → False := by
    exact chunk H code b175 h175 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k176 : St P x347 y 4194272 → False := by
    exact chunk H code b176 h176 (dead_holes (dead_cons k175 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k177 : St P x302 y 699008 → False := by
    exact chunk H code b177 h177 (dead_holes (dead_cons k176 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k178 : St P x301 y 566912 → False := by
    exact chunk H code b178 h178 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k179 : St P x300 y 786432 → False := by
    exact chunk H code b179 h179 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k180 : St P x299 y 699008 → False := by
    exact chunk H code b180 h180 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k181 : St P x346 y 32505728 → False := by
    exact chunk H code b181 h181 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k182 : St P x389 y 306151424 → False := by
    exact chunk H code b182 h182 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k183 : St P x378 y 54001664 → False := by
    exact chunk H code b183 h183 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k184 : St P x345 y 16777184 → False := by
    exact chunk H code b184 h184 (dead_holes (dead_cons k183 (dead_cons k182 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k185 : St P x298 y 524288 → False := by
    exact chunk H code b185 h185 (dead_holes (dead_cons k184 (dead_cons k181 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k186 : St P x256 y 524222 → False := by
    exact chunk H code b186 h186 (dead_holes (dead_cons k185 (dead_cons k180 (dead_cons k179 dead_nil)))) (by decide +kernel) (by decide +kernel)
  have k187 : St P x344 y 90166184 → False := by
    exact chunk H code b187 h187 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k188 : St P x377 y 306151424 → False := by
    exact chunk H code b188 h188 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k189 : St P x376 y 205695488 → False := by
    exact chunk H code b189 h189 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k190 : St P x343 y 67108352 → False := by
    exact chunk H code b190 h190 (dead_holes (dead_cons k189 (dead_cons k188 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k191 : St P x375 y 1560271872 → False := by
    exact chunk H code b191 h191 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k192 : St P x374 y 805304832 → False := by
    exact chunk H code b192 h192 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k193 : St P x342 y 54001664 → False := by
    exact chunk H code b193 h193 (dead_holes (dead_cons k192 (dead_cons k191 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k194 : St P x297 y 524288 → False := by
    exact chunk H code b194 h194 (dead_holes (dead_cons k193 (dead_cons k190 (dead_cons k187 dead_nil)))) (by decide +kernel) (by decide +kernel)
  have k195 : St P x373 y 306151424 → False := by
    exact chunk H code b195 h195 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k196 : St P x341 y 54001664 → False := by
    exact chunk H code b196 h196 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k197 : St P x296 y 524222 → False := by
    exact chunk H code b197 h197 (dead_holes (dead_cons k196 (dead_cons k195 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k198 : St P x255 y 507902 → False := by
    exact chunk H code b198 h198 (dead_holes (dead_cons k197 (dead_cons k194 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k199 : St P x205 y 262112 → False := by
    exact chunk H code b199 h199 (dead_holes (dead_cons k198 (dead_cons k186 (dead_cons k178 (dead_cons k177 (dead_cons k174 (dead_cons k173 (dead_cons k172 (dead_cons k171 dead_nil))))))))) (by decide +kernel) (by decide +kernel)
  have k200 : St P x156 y 253952 → False := by
    exact chunk H code b200 h200 (dead_holes (dead_cons k199 (dead_cons k170 (dead_cons k169 (dead_cons k161 dead_nil))))) (by decide +kernel) (by decide +kernel)
  have k201 : St P x254 y 699008 → False := by
    exact chunk H code b201 h201 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k202 : St P x204 y 338582 → False := by
    exact chunk H code b202 h202 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k203 : St P x295 y 1265658 → False := by
    exact chunk H code b203 h203 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k204 : St P x253 y 524288 → False := by
    exact chunk H code b204 h204 (dead_holes (dead_cons k203 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k205 : St P x203 y 262112 → False := by
    exact chunk H code b205 h205 (dead_holes (dead_cons k204 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k206 : St P x340 y 2096894 → False := by
    exact chunk H code b206 h206 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k207 : St P x252 y 786432 → False := by
    exact chunk H code b207 h207 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k208 : St P x251 y 699008 → False := by
    exact chunk H code b208 h208 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k209 : St P x294 y 1265658 → False := by
    exact chunk H code b209 h209 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k210 : St P x339 y 12855968 → False := by
    exact chunk H code b210 h210 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k211 : St P x338 y 12189648 → False := by
    exact chunk H code b211 h211 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k212 : St P x337 y 11184128 → False := by
    exact chunk H code b212 h212 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k213 : St P x372 y 32505728 → False := by
    exact chunk H code b213 h213 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k214 : St P x336 y 12855968 → False := by
    exact chunk H code b214 h214 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k215 : St P x335 y 12189648 → False := by
    exact chunk H code b215 h215 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k216 : St P x292 y 1048448 → False := by
    exact chunk H code b216 h216 (dead_holes (dead_cons k215 (dead_cons k214 (dead_cons k213 dead_nil)))) (by decide +kernel) (by decide +kernel)
  have k217 : St P x250 y 524288 → False := by
    exact chunk H code b217 h217 (dead_holes (dead_cons k216 (dead_cons k212 (dead_cons k211 (dead_cons k210 (dead_cons k209 dead_nil)))))) (by decide +kernel) (by decide +kernel)
  have k218 : St P x249 y 507902 → False := by
    exact chunk H code b218 h218 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k219 : St P x202 y 253952 → False := by
    exact chunk H code b219 h219 (dead_holes (dead_cons k218 (dead_cons k217 (dead_cons k208 (dead_cons k207 (dead_cons k206 dead_nil)))))) (by decide +kernel) (by decide +kernel)
  have k220 : St P x155 y 210944 → False := by
    exact chunk H code b220 h220 (dead_holes (dead_cons k219 (dead_cons k205 (dead_cons k202 (dead_cons k201 dead_nil))))) (by decide +kernel) (by decide +kernel)
  have k221 : St P x397 y 260045792 → False := by
    exact chunk H code b221 h221 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k222 : St P x371 y 8126432 → False := by
    exact chunk H code b222 h222 (dead_holes (dead_cons k221 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k223 : St P x334 y 4194272 → False := by
    exact chunk H code b223 h223 (dead_holes (dead_cons k222 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k224 : St P x291 y 3145328 → False := by
    exact chunk H code b224 h224 (dead_holes (dead_cons k223 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k225 : St P x201 y 253952 → False := by
    exact chunk H code b225 h225 (dead_holes (dead_cons k224 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k226 : St P x154 y 196584 → False := by
    exact chunk H code b226 h226 (dead_holes (dead_cons k225 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k227 : St P x200 y 262112 → False := by
    exact chunk H code b227 h227 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k228 : St P x290 y 4194272 → False := by
    exact chunk H code b228 h228 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k229 : St P x199 y 210944 → False := by
    exact chunk H code b229 h229 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k230 : St P x153 y 195072 → False := by
    exact chunk H code b230 h230 (dead_holes (dead_cons k229 (dead_cons k228 (dead_cons k227 dead_nil)))) (by decide +kernel) (by decide +kernel)
  have k231 : St P x152 y 156972 → False := by
    exact chunk H code b231 h231 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k232 : St P x106 y 131072 → False := by
    exact chunk H code b232 h232 (dead_holes (dead_cons k231 (dead_cons k230 (dead_cons k226 (dead_cons k220 (dead_cons k200 (dead_cons k160 (dead_cons k159 (dead_cons k156 dead_nil))))))))) (by decide +kernel) (by decide +kernel)
  have k233 : St P x151 y 131072 → False := by
    exact chunk H code b233 h233 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k234 : St P x105 y 131064 → False := by
    exact chunk H code b234 h234 (dead_holes (dead_cons k233 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k235 : St P x104 y 95232 → False := by
    exact chunk H code b235 h235 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k236 : St P x103 y 79104 → False := by
    exact chunk H code b236 h236 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k237 : St P x102 y 66048 → False := by
    exact chunk H code b237 h237 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k238 : St P x248 y 2096894 → False := by
    exact chunk H code b238 h238 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k239 : St P x198 y 896928 → False := by
    exact chunk H code b239 h239 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k240 : St P x197 y 786432 → False := by
    exact chunk H code b240 h240 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k241 : St P x150 y 524288 → False := by
    exact chunk H code b241 h241 (dead_holes (dead_cons k240 (dead_cons k239 (dead_cons k238 dead_nil)))) (by decide +kernel) (by decide +kernel)
  have k242 : St P x101 y 63488 → False := by
    exact chunk H code b242 h242 (dead_holes (dead_cons k241 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k243 : St P x73 y 9344 → False := by
    exact chunk H code b243 h243 (dead_holes (dead_cons k242 (dead_cons k237 (dead_cons k236 (dead_cons k235 (dead_cons k234 (dead_cons k232 (dead_cons k154 (dead_cons k153 (dead_cons k152 dead_nil)))))))))) (by decide +kernel) (by decide +kernel)
  have k244 : St P x44 y 8192 → False := by
    exact chunk H code b244 h244 (dead_holes (dead_cons k243 (dead_cons k150 (dead_cons k144 (dead_cons k131 (dead_cons k130 (dead_cons k96 (dead_cons k63 (dead_cons k61 (dead_cons k58 (dead_cons k57 dead_nil))))))))))) (by decide +kernel) (by decide +kernel)
  have k245 : St P x72 y 13184 → False := by
    exact chunk H code b245 h245 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k246 : St P x149 y 210944 → False := by
    exact chunk H code b246 h246 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k247 : St P x43 y 7874 → False := by
    exact chunk H code b247 h247 (dead_holes (dead_cons k246 (dead_cons k245 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k248 : St P x71 y 13184 → False := by
    exact chunk H code b248 h248 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k249 : St P x100 y 210944 → False := by
    exact chunk H code b249 h249 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k250 : St P x42 y 6278 → False := by
    exact chunk H code b250 h250 (dead_holes (dead_cons k249 (dead_cons k248 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k251 : St P x70 y 25112 → False := by
    exact chunk H code b251 h251 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k252 : St P x69 y 24572 → False := by
    exact chunk H code b252 h252 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k253 : St P x68 y 18542 → False := by
    exact chunk H code b253 h253 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k254 : St P x247 y 16777184 → False := by
    exact chunk H code b254 h254 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k255 : St P x196 y 11184128 → False := by
    exact chunk H code b255 h255 (dead_holes (dead_cons k254 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k256 : St P x195 y 8126402 → False := by
    exact chunk H code b256 h256 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k257 : St P x148 y 524288 → False := by
    exact chunk H code b257 h257 (dead_holes (dead_cons k256 (dead_cons k255 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k258 : St P x99 y 131072 → False := by
    exact chunk H code b258 h258 (dead_holes (dead_cons k257 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k259 : St P x67 y 13184 → False := by
    exact chunk H code b259 h259 (dead_holes (dead_cons k258 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k260 : St P x41 y 6144 → False := by
    exact chunk H code b260 h260 (dead_holes (dead_cons k259 (dead_cons k253 (dead_cons k252 (dead_cons k251 dead_nil))))) (by decide +kernel) (by decide +kernel)
  have k261 : St P x98 y 52322 → False := by
    exact chunk H code b261 h261 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k262 : St P x66 y 26162 → False := by
    exact chunk H code b262 h262 (dead_holes (dead_cons k261 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k263 : St P x147 y 524288 → False := by
    exact chunk H code b263 h263 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k264 : St P x97 y 131072 → False := by
    exact chunk H code b264 h264 (dead_holes (dead_cons k263 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k265 : St P x65 y 18542 → False := by
    exact chunk H code b265 h265 (dead_holes (dead_cons k264 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k266 : St P x40 y 5504 → False := by
    exact chunk H code b266 h266 (dead_holes (dead_cons k265 (dead_cons k262 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k267 : St P x39 y 4944 → False := by
    exact chunk H code b267 h267 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k268 : St P x23 y 128 → False := by
    exact chunk H code b268 h268 (dead_holes (dead_cons k267 (dead_cons k266 (dead_cons k260 (dead_cons k250 (dead_cons k247 (dead_cons k244 (dead_cons k56 dead_nil)))))))) (by decide +kernel) (by decide +kernel)
  have k269 : St P x411 y 1048574 → False := by
    exact chunk H code b269 h269 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k270 : St P x64 y 1532 → False := by
    exact chunk H code b270 h270 (dead_holes (dead_cons k269 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k271 : St P x289 y 15584 → False := by
    exact chunk H code b271 h271 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k272 : St P x22 y 258 → False := by
    exact chunk H code b272 h272 (dead_holes (dead_cons k271 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k273 : St P x12 y 128 → False := by
    exact chunk H code b273 h273 (dead_holes (dead_cons k272 (dead_cons k270 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k274 : St P x396 y 524288 → False := by
    exact chunk H code b274 h274 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k275 : St P x395 y 262112 → False := by
    exact chunk H code b275 h275 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k276 : St P x333 y 16382 → False := by
    exact chunk H code b276 h276 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k277 : St P x194 y 6362 → False := by
    exact chunk H code b277 h277 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k278 : St P x246 y 12242 → False := by
    exact chunk H code b278 h278 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k279 : St P x146 y 3182 → False := by
    exact chunk H code b279 h279 (dead_holes (dead_cons k278 (dead_cons k277 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k280 : St P x96 y 3062 → False := by
    exact chunk H code b280 h280 (dead_holes (dead_cons k279 (dead_cons k276 (dead_cons k275 (dead_cons k274 dead_nil))))) (by decide +kernel) (by decide +kernel)
  have k281 : St P x245 y 131072 → False := by
    exact chunk H code b281 h281 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k282 : St P x193 y 8192 → False := by
    exact chunk H code b282 h282 (dead_holes (dead_cons k281 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k283 : St P x145 y 3182 → False := by
    exact chunk H code b283 h283 (dead_holes (dead_cons k282 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k284 : St P x38 y 488 → False := by
    exact chunk H code b284 h284 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k285 : St P x192 y 524222 → False := by
    exact chunk H code b285 h285 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k286 : St P x191 y 499712 → False := by
    exact chunk H code b286 h286 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k287 : St P x95 y 131072 → False := by
    exact chunk H code b287 h287 (dead_holes (dead_cons k286 (dead_cons k285 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k288 : St P x20 y 192 → False := by
    exact chunk H code b288 h288 (dead_holes (dead_cons k287 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k289 : St P x11 y 104 → False := by
    exact chunk H code b289 h289 (dead_holes (dead_cons k288 (dead_cons k284 (dead_cons k283 (dead_cons k280 dead_nil))))) (by decide +kernel) (by decide +kernel)
  have k290 : St P x370 y 1048574 → False := by
    exact chunk H code b290 h290 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k291 : St P x287 y 262112 → False := by
    exact chunk H code b291 h291 (dead_holes (dead_cons k290 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k292 : St P x143 y 12554 → False := by
    exact chunk H code b292 h292 (dead_holes (dead_cons k291 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k293 : St P x94 y 8192 → False := by
    exact chunk H code b293 h293 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k294 : St P x62 y 6144 → False := by
    exact chunk H code b294 h294 (dead_holes (dead_cons k293 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k295 : St P x369 y 33548288 → False := by
    exact chunk H code b295 h295 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k296 : St P x332 y 1048574 → False := by
    exact chunk H code b296 h296 (dead_holes (dead_cons k295 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k297 : St P x244 y 249728 → False := by
    exact chunk H code b297 h297 (dead_holes (dead_cons k296 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k298 : St P x190 y 131072 → False := by
    exact chunk H code b298 h298 (dead_holes (dead_cons k297 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k299 : St P x189 y 242798 → False := by
    exact chunk H code b299 h299 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k300 : St P x394 y 36457952 → False := by
    exact chunk H code b300 h300 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k301 : St P x368 y 3405824 → False := by
    exact chunk H code b301 h301 (dead_holes (dead_cons k300 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k302 : St P x286 y 1048448 → False := by
    exact chunk H code b302 h302 (dead_holes (dead_cons k301 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k303 : St P x243 y 499424 → False := by
    exact chunk H code b303 h303 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k304 : St P x188 y 131072 → False := by
    exact chunk H code b304 h304 (dead_holes (dead_cons k303 (dead_cons k302 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k305 : St P x142 y 15608 → False := by
    exact chunk H code b305 h305 (dead_holes (dead_cons k304 (dead_cons k299 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k306 : St P x61 y 5504 → False := by
    exact chunk H code b306 h306 (dead_holes (dead_cons k305 (dead_cons k298 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k307 : St P x141 y 242798 → False := by
    exact chunk H code b307 h307 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k308 : St P x187 y 264128 → False := by
    exact chunk H code b308 h308 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k309 : St P x140 y 131072 → False := by
    exact chunk H code b309 h309 (dead_holes (dead_cons k308 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k310 : St P x60 y 4128 → False := by
    exact chunk H code b310 h310 (dead_holes (dead_cons k309 (dead_cons k307 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k311 : St P x19 y 1664 → False := by
    exact chunk H code b311 h311 (dead_holes (dead_cons k310 (dead_cons k306 (dead_cons k294 (dead_cons k292 dead_nil))))) (by decide +kernel) (by decide +kernel)
  have k312 : St P x18 y 1118 → False := by
    exact chunk H code b312 h312 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k313 : St P x7 y 62 → False := by
    exact chunk H code b313 h313 (dead_holes (dead_cons k312 (dead_cons k311 (dead_cons k289 (dead_cons k273 dead_nil))))) (by decide +kernel) (by decide +kernel)
  have k314 : St P x36 y 3302 → False := by
    exact chunk H code b314 h314 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k315 : St P x242 y 26408 → False := by
    exact chunk H code b315 h315 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k316 : St P x139 y 8192 → False := by
    exact chunk H code b316 h316 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k317 : St P x91 y 3968 → False := by
    exact chunk H code b317 h317 (dead_holes (dead_cons k316 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k318 : St P x35 y 3182 → False := by
    exact chunk H code b318 h318 (dead_holes (dead_cons k317 (dead_cons k315 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k319 : St P x410 y 16777184 → False := by
    exact chunk H code b319 h319 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k320 : St P x409 y 9621944 → False := by
    exact chunk H code b320 h320 (dead_holes (dead_cons k319 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k321 : St P x407 y 4194272 → False := by
    exact chunk H code b321 h321 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k322 : St P x403 y 3405824 → False := by
    exact chunk H code b322 h322 (dead_holes (dead_cons k321 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k323 : St P x393 y 1202744 → False := by
    exact chunk H code b323 h323 (dead_holes (dead_cons k322 (dead_cons k320 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k324 : St P x402 y 4194272 → False := by
    exact chunk H code b324 h324 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k325 : St P x58 y 6008 → False := by
    exact chunk H code b325 h325 (dead_holes (dead_cons k324 (dead_cons k323 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k326 : St P x406 y 4194272 → False := by
    exact chunk H code b326 h326 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k327 : St P x386 y 524222 → False := by
    exact chunk H code b327 h327 (dead_holes (dead_cons k326 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k328 : St P x241 y 75182 → False := by
    exact chunk H code b328 h328 (dead_holes (dead_cons k327 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k329 : St P x90 y 6008 → False := by
    exact chunk H code b329 h329 (dead_holes (dead_cons k328 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k330 : St P x57 y 5504 → False := by
    exact chunk H code b330 h330 (dead_holes (dead_cons k329 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k331 : St P x385 y 4696262 → False := by
    exact chunk H code b331 h331 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k332 : St P x401 y 18785048 → False := by
    exact chunk H code b332 h332 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k333 : St P x392 y 6152192 → False := by
    exact chunk H code b333 h333 (dead_holes (dead_cons k332 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k334 : St P x384 y 3405824 → False := by
    exact chunk H code b334 h334 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k335 : St P x367 y 1048574 → False := by
    exact chunk H code b335 h335 (dead_holes (dead_cons k334 (dead_cons k333 (dead_cons k331 dead_nil)))) (by decide +kernel) (by decide +kernel)
  have k336 : St P x285 y 262112 → False := by
    exact chunk H code b336 h336 (dead_holes (dead_cons k335 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k337 : St P x240 y 131072 → False := by
    exact chunk H code b337 h337 (dead_holes (dead_cons k336 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k338 : St P x186 y 37592 → False := by
    exact chunk H code b338 h338 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k339 : St P x56 y 3968 → False := by
    exact chunk H code b339 h339 (dead_holes (dead_cons k338 (dead_cons k337 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k340 : St P x89 y 6008 → False := by
    exact chunk H code b340 h340 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k341 : St P x34 y 1664 → False := by
    exact chunk H code b341 h341 (dead_holes (dead_cons k340 (dead_cons k339 (dead_cons k330 (dead_cons k325 dead_nil))))) (by decide +kernel) (by decide +kernel)
  have k342 : St P x366 y 2405792 → False := by
    exact chunk H code b342 h342 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k343 : St P x365 y 4194272 → False := by
    exact chunk H code b343 h343 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k344 : St P x331 y 524288 → False := by
    exact chunk H code b344 h344 (dead_holes (dead_cons k343 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k345 : St P x185 y 75182 → False := by
    exact chunk H code b345 h345 (dead_holes (dead_cons k344 (dead_cons k342 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k346 : St P x88 y 16382 → False := by
    exact chunk H code b346 h346 (dead_holes (dead_cons k345 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k347 : St P x137 y 253952 → False := by
    exact chunk H code b347 h347 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k348 : St P x33 y 1118 → False := by
    exact chunk H code b348 h348 (dead_holes (dead_cons k347 (dead_cons k346 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k349 : St P x54 y 8192 → False := by
    exact chunk H code b349 h349 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k350 : St P x32 y 992 → False := by
    exact chunk H code b350 h350 (dead_holes (dead_cons k349 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k351 : St P x17 y 752 → False := by
    exact chunk H code b351 h351 (dead_holes (dead_cons k350 (dead_cons k348 (dead_cons k341 (dead_cons k318 (dead_cons k314 dead_nil)))))) (by decide +kernel) (by decide +kernel)
  have k352 : St P x31 y 7934 → False := by
    exact chunk H code b352 h352 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k353 : St P x53 y 8192 → False := by
    exact chunk H code b353 h353 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k354 : St P x136 y 243872 → False := by
    exact chunk H code b354 h354 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k355 : St P x239 y 1015424 → False := by
    exact chunk H code b355 h355 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k356 : St P x184 y 524288 → False := by
    exact chunk H code b356 h356 (dead_holes (dead_cons k355 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k357 : St P x30 y 7622 → False := by
    exact chunk H code b357 h357 (dead_holes (dead_cons k356 (dead_cons k354 (dead_cons k353 dead_nil)))) (by decide +kernel) (by decide +kernel)
  have k358 : St P x238 y 770048 → False := by
    exact chunk H code b358 h358 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k359 : St P x183 y 524288 → False := by
    exact chunk H code b359 h359 (dead_holes (dead_cons k358 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k360 : St P x135 y 131072 → False := by
    exact chunk H code b360 h360 (dead_holes (dead_cons k359 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k361 : St P x86 y 13184 → False := by
    exact chunk H code b361 h361 (dead_holes (dead_cons k360 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k362 : St P x52 y 8192 → False := by
    exact chunk H code b362 h362 (dead_holes (dead_cons k361 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k363 : St P x29 y 6362 → False := by
    exact chunk H code b363 h363 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k364 : St P x15 y 3182 → False := by
    exact chunk H code b364 h364 (dead_holes (dead_cons k363 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k365 : St P x14 y 2294 → False := by
    exact chunk H code b365 h365 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k366 : St P x9 y 104 → False := by
    exact chunk H code b366 h366 (dead_holes (dead_cons k365 (dead_cons k364 (dead_cons k362 (dead_cons k357 (dead_cons k352 dead_nil)))))) (by decide +kernel) (by decide +kernel)
  have k367 : St P x0 y 5 → False := by
    exact chunk H code b367 h367 (dead_holes (dead_cons k366 (dead_cons k351 (dead_cons k313 (dead_cons k268 (dead_cons k55 (dead_cons k42 (dead_cons k31 dead_nil)))))))) (by decide +kernel) (by decide +kernel)
  exact k367
end E7ChargedShallowChunks
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H2 := by
  apply E7C3.exact_target_of_prime_context_exclusion
  intro a P C ha5 h3 hY hfloor
  have h : E7N0.St P [] E7ChargedShallowChunks.y 5 := by
    refine ⟨by simp, by simp, ?_, ?_⟩
    · intro y hy
      simp only [E7ChargedShallowChunks.y, List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | hy
      · exact h3
      · exact hY y (by simpa only [List.mem_cons, List.mem_nil_iff, or_false] using hy)
    · intro p hp hp5
      have hpp := (C.hP p hp).1
      have hp2 := (C.hP p hp).2
      have hp3 : p ≠ 3 := fun he => h3 (he ▸ hp)
      interval_cases p <;> first | exact (hp2 rfl).elim | exact (hp3 rfl).elim | norm_num at hpp
  exact E7ChargedShallowChunks.closed ⟨C, h3, ha5, hfloor⟩ h
