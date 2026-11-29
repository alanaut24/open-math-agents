import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
/- Endpoint finite-search work for Erdos #1052. The common context adapts
@gregplumbly PR41247, @aroth01, and @adammcarter's merged forest bounds.
The endpoint packing method follows @Dolcruz's public research notes.
This separate minimized helper artifact omits unused older checker layers;
the retained mathematical proofs come from the locked V43 helper bundle.
No original-problem solution or successful finite computation is asserted. -/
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

/-! Retaining fewer Fermat tests preserves every prime. Any additional
pseudoprime stays in the options and must be covered by the finite search.
All twelve cheap gcd checks remain. This module makes no claim that the
weaker filters have the same values as the original twelve-base filter. -/
namespace Erdos1052EndpointFermatFewBases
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

end Erdos1052EndpointFermatFewBases


/- Exact-equivalent consumer enumeration. Cheap multiplier exclusions precede
any supplied primality filter. The equality holds for every Boolean filter. -/
namespace Erdos1052FiniteConsumerOrdered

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

end Erdos1052FiniteConsumerOrdered


/- Both path providers preserve every prime. The mode controls only Fermat
power work; all twelve gcd checks and the canonical option filter remain. -/
class Erdos1052EndpointPathMode where
  useBaseTwo : Bool

namespace Erdos1052EndpointModeFilter
def zeroMode : Erdos1052EndpointPathMode := ⟨false⟩
def oneMode : Erdos1052EndpointPathMode := ⟨true⟩

variable [mode : Erdos1052EndpointPathMode]
include mode

def tests : List ℕ := if mode.useBaseTwo then [2] else []
def primePass (p : ℕ) : Bool :=
  Erdos1052EndpointFermatFewBases.primePassUsing tests p

theorem prime_admitted (p : ℕ) (hp : p.Prime) : primePass p = true := by
  apply Erdos1052EndpointFermatFewBases.prime_admitted_using tests ?_ p hp
  intro b hb
  unfold tests at hb
  split_ifs at hb <;> simp_all [E7N5.bases]


end Erdos1052EndpointModeFilter


/-! Instantiated endpoint potential: the executable Fermat filter has its
prime-preservation proof supplied, so no external filter assumption remains.
Append after IteratedConsumerPotential, FiniteConsumerChildren and
EndpointFermatAdmit. -/
namespace Erdos1052CertifiedEndpointModeBasicPath
variable [mode : Erdos1052EndpointPathMode]
include mode
open scoped BigOperators

def potential (bad : List ℕ) (depth p : ℕ) : ℚ :=
  E7N3.weight
    (E7N4.children Erdos1052EndpointModeFilter.primePass bad)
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
      Erdos1052EndpointModeFilter.primePass bad) depth hp

theorem step (bad : List ℕ) (depth : ℕ) {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hbad : ∀ v ∈ bad, ¬ v ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * potential bad depth p ≤ potential bad depth c :=
  E7N3.weight_step
    E7N4.far_growth
    (E7N4.children_growth
      Erdos1052EndpointModeFilter.primePass bad) depth hc.two_le hp.two_le
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hc hc2 hp hp2 hd)
    (E7N4.consumer_covered
      Erdos1052EndpointModeFilter.prime_admitted hc hc2 hp hp2 hd hsq hbad)

end Erdos1052CertifiedEndpointModeBasicPath


/-! Two-base endpoint potential (equality only to its own basic two-base specification): the executable Fermat filter has its
prime-preservation proof supplied, so no external filter assumption remains.
Append after IteratedConsumerPotential, FiniteConsumerChildren and
EndpointFermatAdmit. -/
namespace Erdos1052CertifiedEndpointModePath
variable [mode : Erdos1052EndpointPathMode]
include mode
open scoped BigOperators

def potential (bad : List ℕ) (depth p : ℕ) : ℚ :=
  E7N3.weight
    (Erdos1052FiniteConsumerOrdered.children Erdos1052EndpointModeFilter.primePass bad)
    E7N4.farFloor depth p

theorem potential_eq (bad : List ℕ) (depth p : ℕ) :
    potential bad depth p = Erdos1052CertifiedEndpointModeBasicPath.potential bad depth p := by
  have hc : Erdos1052FiniteConsumerOrdered.children Erdos1052EndpointModeFilter.primePass bad =
      E7N4.children Erdos1052EndpointModeFilter.primePass bad :=
    funext (Erdos1052FiniteConsumerOrdered.children_eq Erdos1052EndpointModeFilter.primePass bad)
  unfold potential Erdos1052CertifiedEndpointModeBasicPath.potential
  rw [hc]

theorem one_add_le (bad : List ℕ) (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ potential bad depth p :=
  by simpa only [potential_eq] using Erdos1052CertifiedEndpointModeBasicPath.one_add_le bad depth hp

theorem le_B (bad : List ℕ) (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    potential bad depth p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
  by simpa only [potential_eq] using Erdos1052CertifiedEndpointModeBasicPath.le_B bad depth hp

theorem step (bad : List ℕ) (depth : ℕ) {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hbad : ∀ v ∈ bad, ¬ v ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * potential bad depth p ≤ potential bad depth c :=
  by simpa only [potential_eq] using
    Erdos1052CertifiedEndpointModeBasicPath.step bad depth hc hc2 hp hp2 hd hsq hbad

end Erdos1052CertifiedEndpointModePath



/- Two Fermat bases retain every prime. The only extra option values observed
in the fixed64 trace are rejected by explicit proper-factor proofs.
The finite audit motivates these two exclusions; prime preservation uses
only the checked integer identities below. -/
namespace Erdos1052EndpointCanonicalTwoExceptions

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
    Erdos1052EndpointFermatFewBases.primePassTwoThree p

private theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases he : Nat.beq a b with
  | false => rfl
  | true => exact (h (Nat.beq_eq.mp he)).elim

theorem prime_admitted (p : ℕ) (hp : p.Prime) : primePass p = true := by
  have h1 : p ≠ 49141 := fun he => composite49141 (he ▸ hp)
  have h2 : p ≠ 226801 := fun he => composite226801 (he ▸ hp)
  simpa only [primePass, beq_false h1, beq_false h2, Bool.not_false,
    Bool.true_and] using Erdos1052EndpointFermatFewBases.prime_admitted_two_three p hp

end Erdos1052EndpointCanonicalTwoExceptions

namespace E7N24

def options (F : List ℕ) (b lo B : ℕ) (banned : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (E7N11.rows F b B).filter fun row =>
    Nat.ble lo row.1 && Nat.ble row.1 B && decide (row.1 ∉ banned) &&
      Erdos1052EndpointCanonicalTwoExceptions.primePass row.1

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
    Erdos1052EndpointCanonicalTwoExceptions.prime_admitted p hp⟩⟩

end E7N24
namespace E7N25
variable [mode : Erdos1052EndpointPathMode]
include mode
open scoped BigOperators
open E7N15
open Erdos1052CertifiedEndpointModePath (potential)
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
    exact Erdos1052CertifiedEndpointModePath.one_add_le (bad r) depth
      (hP p (Finset.mem_sdiff.mp hp).1).1.two_le
  · intro r hr p hp hroot hpar
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hcP := (Finset.mem_sdiff.mp hpar).1
    have hc3 := forest.ordinary_parent p hp hpar
    have hlt : r < p := component_root_lt forest.descending
      (Finset.mem_filter.mpr ⟨hp, hroot⟩) hpar
    exact Erdos1052CertifiedEndpointModePath.step (bad r) depth
      (hP _ hcP).1 (hP _ hcP).2 (hP p hpP).1 (hP p hpP).2
      (forest.divides p hp)
      (hsquare _ (hP _ hcP).1 (hP _ hcP).2 hc3 p hpP)
      (hbad r hr p hp hlt)
end E7N25
namespace E7N26
variable [mode : Erdos1052EndpointPathMode]
include mode
open scoped BigOperators
open E7N2 (survivors weight cutoff)
open Erdos1052CertifiedEndpointModePath (potential)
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
  refine ⟨?_, Erdos1052CertifiedEndpointModePath.le_B (bad q) depth (hprime q hq).two_le⟩
  exact (show (0 : ℚ) ≤ 1 + 1 / (q : ℚ) by positivity).trans
    (Erdos1052CertifiedEndpointModePath.one_add_le (bad q) depth (hprime q hq).two_le)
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
variable [mode : Erdos1052EndpointPathMode]
include mode
open scoped BigOperators
open E7N8
open E7N13
open Erdos1052CertifiedEndpointModePath (potential)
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
    (Erdos1052CertifiedEndpointModePath.one_add_le (bad q) depth hq)
def farWeight (B : ℕ) : ℚ := ((B : ℚ) + 1) / ((B : ℚ) - 1)
theorem farWeight_one_le {B : ℕ} (hB : 2 ≤ B) : 1 ≤ farWeight B := by
  have hBq : (2 : ℚ) ≤ B := by exact_mod_cast hB
  unfold farWeight
  rw [le_div_iff₀ (by linarith)]
  linarith
theorem pathValue_far (bad : ℕ → List ℕ) (depth : ℕ) {B q : ℕ}
    (hB : 2 ≤ B) (hBq : B ≤ q) : pathValue bad depth q ≤ farWeight B := by
  rw [pathValue_eq bad depth (hB.trans hBq)]
  exact (Erdos1052CertifiedEndpointModePath.le_B (bad q) depth (hB.trans hBq)).trans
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
variable [mode : Erdos1052EndpointPathMode]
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
variable [mode : Erdos1052EndpointPathMode]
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
      Erdos1052CertifiedEndpointModePath.potential (bad r) depth r := by
  apply component_product_bound
    (fun r p => Erdos1052CertifiedEndpointModePath.potential (bad r) depth p)
    (fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1.pos)
    forest.descending forest.injective hr
  · intro p hp _
    exact Erdos1052CertifiedEndpointModePath.one_add_le (bad r) depth
      (hP p (Finset.mem_sdiff.mp hp).1).1.two_le
  · intro p hp hroot hpar
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hcP := (Finset.mem_sdiff.mp hpar).1
    have hc3 := forest.ordinary_parent p hp hpar
    have hlt : r < p := component_root_lt forest.descending
      (Finset.mem_filter.mpr ⟨hp, hroot⟩) hpar
    exact Erdos1052CertifiedEndpointModePath.step (bad r) depth
      (hP _ hcP).1 (hP _ hcP).2 (hP p hpP).1 (hP p hpP).2
      (forest.divides p hp)
      (hsquare _ (hP _ hcP).1 (hP _ hcP).2 hc3 p hpP) (hbad p hp hlt)
end E7N34
namespace E7N35
variable [mode : Erdos1052EndpointPathMode]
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
      (fun q => Erdos1052CertifiedEndpointModePath.potential (bad q) depth q) b L peak := by
  classical
  let Q := P \ K
  let R := roots Q forest.parent
  let value := fun q => Erdos1052CertifiedEndpointModePath.potential (bad q) depth q
  have hRQ : R ⊆ Q := Finset.filter_subset _ _
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => (Finset.mem_sdiff.mp (hRQ hq)).1
  have hv : ∀ q ∈ R, (0 : ℚ) ≤ value q := by
    intro q hq
    exact (A_nonneg q).trans (Erdos1052CertifiedEndpointModePath.one_add_le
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
variable [mode : Erdos1052EndpointPathMode]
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
        (fun q => Erdos1052CertifiedEndpointModePath.potential (mask X Y lo q) depth q)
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




/- Multiplicative dual certificates for endpoint resource packing. A positive
   factor belongs to each ordinary label and another factor to each ternary
   charge. Covering every endpoint's normalized gain then covers every valid
   simultaneous selection, without evaluating the sparse packing recurrence.
   The factors can be supplied by an untrusted numerical heuristic. -/
namespace Erdos1052EndpointResourceDual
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

end Erdos1052EndpointResourceDual


/- Actual near/far selections are bounded by checked multiplicative resource
prices. The numerical price producer is not trusted by this proof. -/
namespace Erdos1052EndpointDualRootBounds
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
        Erdos1052EndpointResourceDual.budgetValue label mu
          (endpoint F value hv q).used (endpoint F value hv q).threes) :
    ∏ q ∈ R, value q ≤
      w ^ (G.card + b) * Erdos1052EndpointResourceDual.budgetValue label mu G b := by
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
  apply Erdos1052EndpointResourceDual.selection_covers_fits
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
        Erdos1052EndpointResourceDual.budgetValue label mu
          (endpoint F value hv q).used (endpoint F value hv q).threes) :
    ∏ q ∈ R, value q ≤
      (w ^ (G.card + b) * Erdos1052EndpointResourceDual.budgetValue label mu G b) * M := by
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

end Erdos1052EndpointDualRootBounds


/- Positive fixed-point arithmetic. All executable quantities are naturals;
   every division rounds upward. Theorems compare with exact rationals. -/
namespace Erdos1052EndpointFixedPoint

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

variable [mode : Erdos1052EndpointPathMode]

def potentialUp (K : ℕ) (bad : List ℕ) (depth p : ℕ) : ℕ :=
  weightUp K
    (Erdos1052FiniteConsumerOrdered.children Erdos1052EndpointModeFilter.primePass bad)
    E7N4.farFloor depth p

theorem potentialUp_sound {K : ℕ} (hK : 0 < K) (bad : List ℕ)
    (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    Erdos1052CertifiedEndpointModePath.potential bad depth p ≤
      decode K (potentialUp K bad depth p) := by
  apply weightUp_sound hK _ _ ?_ ?_ depth hp
  · intro q hq
    have := E7N4.far_growth q hq
    omega
  · intro c hc q hq
    have hq' : q ∈ E7N4.children Erdos1052EndpointModeFilter.primePass bad c := by
      simpa only [Erdos1052FiniteConsumerOrdered.children_eq] using hq
    have := E7N4.children_growth Erdos1052EndpointModeFilter.primePass bad c hc q hq'
    omega

end Erdos1052EndpointFixedPoint


/- Upward-rounded path values and normalized gains, followed by exact dyadic
score multiplication. The final far-root allowance stays an exact rational. -/
namespace Erdos1052EndpointHybridPacking
open E7N8
open Erdos1052EndpointFixedPoint
variable [mode : Erdos1052EndpointPathMode]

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

end Erdos1052EndpointHybridPacking


/- Integer resource prices. The executable certificate checker uses only
natural arithmetic; the rational identities occur exclusively in proofs. -/
namespace Erdos1052EndpointNatResourceDual
open scoped BigOperators
open Erdos1052EndpointFixedPoint
open Erdos1052EndpointResourceDual (budgetValue)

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

/- The producer is a hint only. Integer upward updates need no correctness
proof: every result is subsequently subjected to check. -/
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

variable [mode : Erdos1052EndpointPathMode]

def row (K : ℕ) (F : Finset ℕ) (bad : ℕ → List ℕ) (depth B q : ℕ) : Row where
  used := F.filter (fun c => c ∣ q + 1)
  threes := (q + 1).factorization 3
  gain := gainUp B (E7N13.cost F q)
    (Erdos1052EndpointHybridPacking.pathUp K bad depth q)

theorem row_gain_cover {K B : ℕ} (hK : 0 < K) (hB : 2 ≤ B)
    (F : Finset ℕ) (bad : ℕ → List ℕ) (depth : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    E7N8.gain (E7N28.farWeight B)
      (E7N12.endpoint F (E7N28.pathValue bad depth) (E7N28.pathValue_nonneg bad depth) q) ≤
      decode K (row K F bad depth B q).gain := by
  exact gainUp_of_le hK hB (Erdos1052EndpointHybridPacking.pathUp_sound hK bad depth hq)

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

end Erdos1052EndpointNatResourceDual


namespace Erdos1052EndpointNatDualTail
open scoped BigOperators
open Erdos1052EndpointFixedPoint
open Erdos1052EndpointNatResourceDual
variable [mode : Erdos1052EndpointPathMode]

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
  (∏ q ∈ E7N28.pureOptions F qs, Erdos1052EndpointHybridPacking.pathUp K bad depth q) * tailNum B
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
        decode K (Erdos1052EndpointHybridPacking.pathUp K bad depth q) := by
    apply Finset.prod_le_prod
    · intro q _
      exact E7N28.pathValue_nonneg bad depth q
    · intro q hq
      exact Erdos1052EndpointHybridPacking.pathUp_sound hK bad depth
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
      Erdos1052EndpointResourceDual.budgetValue (fun c => decode K (price K cert c))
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

/- This executable seed cutoff contains no rational arithmetic. The final
context theorem will compose the checked integer prices with the already
proved actual-seed resource reduction. -/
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

end Erdos1052EndpointNatDualTail


namespace Erdos1052EndpointNatDualRootBounds
open scoped BigOperators
open E7N8 E7N12 E7N13
open Erdos1052EndpointFixedPoint
open Erdos1052EndpointNatResourceDual
open Erdos1052EndpointNatDualTail (pureNum pureDen packedNum packedDen)
variable [mode : Erdos1052EndpointPathMode]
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
    (hc : check K cert (Erdos1052EndpointNatDualTail.rows K F qs bad depth B) G k = true) :
    ∏ q ∈ R, Erdos1052CertifiedEndpointModePath.potential (bad q) depth q ≤
      packedRatio B K cert G k * pureRatio K F qs bad depth B := by
  have hpure := (E7N28.pure_product_bound bad depth hB hprime hknown hcover).trans
    (Erdos1052EndpointNatDualTail.pure_cover hK F qs bad depth B hqs2)
  have hM : 0 ≤ pureRatio K F qs bad depth B := by unfold pureRatio; positivity
  have hu := Erdos1052EndpointDualRootBounds.finite_root_dual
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
      ∏ q ∈ R, Erdos1052CertifiedEndpointModePath.potential (bad q) depth q := by
    apply Finset.prod_congr rfl
    intro q hq
    exact E7N28.pathValue_eq bad depth (hprime q hq).two_le
  rw [heq, Erdos1052EndpointNatDualTail.packed_eq (by omega : 2 ≤ B)] at hu
  exact hu

end Erdos1052EndpointNatDualRootBounds


namespace Erdos1052EndpointNatChargedFloor
open Erdos1052EndpointNatDualTail (chargedFloor)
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

variable [mode : Erdos1052EndpointPathMode]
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

end Erdos1052EndpointNatChargedFloor


/- The accepted actual-seed resource cases with checked multiplicative prices.
The greedy producer supplies hints only; every used price certificate is checked. -/
namespace Erdos1052EndpointNatDualSeedPacking
variable [mode : Erdos1052EndpointPathMode]
include mode
open scoped BigOperators
open E7N28 (pathValue_nonneg)
open E7N35 (A A_nonneg Reduction)
open E7N3 (peak mem_le_peak)
open Erdos1052EndpointNatChargedFloor (chargedPeak chargedPeak_one_le)
open Erdos1052EndpointNatResourceDual
open Erdos1052EndpointNatDualRootBounds (pureRatio packedRatio)

def certificate (K : ℕ) (labels : List ℕ) (F G : Finset ℕ) (k : ℕ) (qs : List ℕ)
    (bad : ℕ → List ℕ) (depth B : ℕ) : Certificate :=
  produce K (labels.filter (fun c => c ∈ G)) k
    (Erdos1052EndpointNatDualTail.rows K F qs bad depth B)
def packed (K : ℕ) (labels : List ℕ) (F G : Finset ℕ) (k : ℕ) (qs : List ℕ)
    (bad : ℕ → List ℕ) (depth B : ℕ) : ℚ :=
  packedRatio B K (certificate K labels F G k qs bad depth B) G k
def packedCheck (K : ℕ) (labels : List ℕ) (F G : Finset ℕ) (k : ℕ) (qs : List ℕ)
    (bad : ℕ → List ℕ) (depth B : ℕ) : Bool :=
  check K (certificate K labels F G k qs bad depth B)
    (Erdos1052EndpointNatDualTail.rows K F qs bad depth B) G k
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
      (fun q => Erdos1052CertifiedEndpointModePath.potential (bad q) depth q)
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
    have ht := Erdos1052EndpointNatDualRootBounds.root_product_bound hK bad depth hB hqs hqs2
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
      total ≤ A L * ∏ q ∈ T, Erdos1052CertifiedEndpointModePath.potential (bad q) depth q := htotal
      _ ≤ A L * (packed K labels F (F.erase c) b qs bad depth B * pureRatio K F qs bad depth B) :=
        mul_le_mul_of_nonneg_left ht (A_nonneg L)
      _ = (A L * pureRatio K F qs bad depth B) * packed K labels F (F.erase c) b qs bad depth B := by ring
      _ ≤ seedUpper K labels F b L qs bad depth B := mul_le_mul_of_nonneg_left hmax hcoeff
  · have ht := Erdos1052EndpointNatDualRootBounds.root_product_bound hK bad depth hB hqs hqs2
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
          ∏ q ∈ T, Erdos1052CertifiedEndpointModePath.potential (bad q) depth q := htotal
      _ ≤ (A L * chargedPeak qs B) *
          (packed K labels F F (b - 1) qs bad depth B * pureRatio K F qs bad depth B) :=
        mul_le_mul_of_nonneg_left ht (mul_nonneg (A_nonneg L) hpeak)
      _ = (A L * pureRatio K F qs bad depth B) *
          (chargedPeak qs B * packed K labels F F (b - 1) qs bad depth B) := by ring
      _ ≤ seedUpper K labels F b L qs bad depth B := mul_le_mul_of_nonneg_left hmax hcoeff

end Erdos1052EndpointNatDualSeedPacking


/- Integer price checks imply the rational actual-seed upper bound. This file
contains no primality oracle or trusted numerical certificate. -/
namespace Erdos1052EndpointNatDualSeedGap
variable [mode : Erdos1052EndpointPathMode]
include mode
open scoped BigOperators
open Erdos1052EndpointNatDualTail
open Erdos1052EndpointNatDualSeedPacking
open Erdos1052EndpointNatDualRootBounds (pureRatio packedRatio)
open Erdos1052EndpointNatChargedFloor (chargedPeak)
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
      have hq : 0 < chargedFloor qs B := Erdos1052EndpointNatChargedFloor.chargedFloor_pos hqs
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

end Erdos1052EndpointNatDualSeedGap


/- The fully integer dual callback is justified by the accepted actual-seed
resource decomposition. Price production is untrusted; all its certificates
and the final strict ratio comparison are checked. -/
namespace Erdos1052EndpointNatDualContext
open scoped BigOperators
open E7N0
open E7N30 (qs mask prefixRatio lower prefixRatio_nonneg prefix_lower)
section Mode
variable [mode : Erdos1052EndpointPathMode]
include mode

def upper (K L : ℕ) (X Y : List ℕ) (lo B depth : ℕ) : ℚ :=
  Erdos1052EndpointNatDualSeedPacking.seedUpper K (opens X) (opens X).toFinset
    (ledgerLeft X) L (qs X Y lo B) (mask X Y lo) depth B

theorem context_upper {P : Finset ℕ} {m K L : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {lo B depth : ℕ} (h : St P X Y lo)
    (hK : 0 < K) (h3 : 3 ∉ P) (hB : 4 ≤ B) (ha : m % 2 = 1) (ha3 : ¬ 3 ∣ m)
    (hL : 0 < L) (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → L ≤ q)
    (hsmall : ∀ c ∈ opens X, c < L)
    (hqs2 : ∀ q ∈ qs X Y lo B, 2 ≤ q)
    (hchecks : Erdos1052EndpointNatDualSeedPacking.checks K (opens X) (opens X).toFinset
      (ledgerLeft X) (qs X Y lo B) (mask X Y lo) depth B = true) :
    (∏ p ∈ P \ X.toFinset, (1 + 1 / (p : ℚ))) ≤ upper K L X Y lo B depth := by
  apply E7N38.context_bound C h h3 hB ha ha3 hL hfloor hsmall
    (Erdos1052EndpointNatChargedFloor.chargedPeak (qs X Y lo B) B)
    (upper K L X Y lo B depth)
    (Erdos1052EndpointNatChargedFloor.chargedPeak_one_le _ _)
  · intro q hq hmod
    exact Erdos1052EndpointNatChargedFloor.member_le_peak hqs2 hq hmod
  · exact Erdos1052EndpointNatChargedFloor.base_le_peak hqs2
  · intro R hprime hknown hcover hunique hbudget hred
    exact Erdos1052EndpointNatDualSeedPacking.bound_from_reduction hK (mask X Y lo) depth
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
    Erdos1052EndpointNatDualTail.seedCheck K L (succProd X) X.prod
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
  have hchecks := Erdos1052EndpointNatDualSeedGap.checks_of_seedCheck
    (mask X Y (max N (last + 1))) hc.2
  have hu := context_upper (depth := depth) C hlo hK h3 hc.1.1.1 ha ha3 hL hfloor
    hc.1.1.2 hc.1.2 hchecks
  have hPi : 0 < X.prod := List.prod_pos (fun p hp => (C.hP p (h.1 p hp)).1.pos)
  have hg := Erdos1052EndpointNatDualSeedGap.seedCheck_gap
    (mask X Y (max N (last + 1))) hK hL hPi (by omega : 2 ≤ B) hc.1.2 hc.2
  have hl := prefix_lower C h
  have hprod := mul_le_mul_of_nonneg_left hu (prefixRatio_nonneg X)
  exact (not_lt_of_ge (hl.trans hprod)) hg
end Mode

def zeroCheck (K L depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  letI : Erdos1052EndpointPathMode := Erdos1052EndpointModeFilter.zeroMode
  cutoffCheck K L depth X Y N B last

def oneCheck (K L depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  letI : Erdos1052EndpointPathMode := Erdos1052EndpointModeFilter.oneMode
  cutoffCheck K L depth X Y N B last

end Erdos1052EndpointNatDualContext


/- A preselected depth/mode, rather than a runtime search over bounds.
Every selector value has a sound meaning; no guidance correctness is assumed.
The audited dual-only trace uses zero-depth1, one-depth3, and a rare
zero-depth3 exception (24 of 138049 states). -/
namespace Erdos1052EndpointNatDualCompactDepth
open E7N0 (Ctx St)

def chosen (K choice L depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  match choice with
  | 0 => Erdos1052EndpointNatDualContext.zeroCheck K L 1 X Y N B last
  | 1 => Erdos1052EndpointNatDualContext.oneCheck K L 3 X Y N B last
  | _ => Erdos1052EndpointNatDualContext.zeroCheck K L 3 X Y N B last

theorem chosen_sound {P : Finset ℕ} {m K L : ℕ} (C : Ctx P m)
    (hK : 0 < K) (choice : ℕ) {depth : ℕ} {X Y : List ℕ} {N B last : ℕ} (h : St P X Y N)
    (h3 : 3 ∉ P) (ha : m % 2 = 1) (ha3 : ¬ 3 ∣ m)
    (hL : 0 < L) (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → L ≤ q)
    (hc : chosen K choice L depth X Y N B last = true)
    (hall : ∀ p ∈ P, p ∉ X → last < p) : False := by
  rcases choice with _ | (_ | choice)
  · letI : Erdos1052EndpointPathMode := Erdos1052EndpointModeFilter.zeroMode
    exact Erdos1052EndpointNatDualContext.cutoff_sound C h hK h3 ha ha3 hL hfloor hc hall
  · letI : Erdos1052EndpointPathMode := Erdos1052EndpointModeFilter.oneMode
    exact Erdos1052EndpointNatDualContext.cutoff_sound C h hK h3 ha ha3 hL hfloor hc hall
  · letI : Erdos1052EndpointPathMode := Erdos1052EndpointModeFilter.zeroMode
    exact Erdos1052EndpointNatDualContext.cutoff_sound C h hK h3 ha ha3 hL hfloor hc hall

end Erdos1052EndpointNatDualCompactDepth


/- Rank and cutoff-choice hints are untrusted. The decoded payload is split
   by an arbitrary radix; every resulting callback must prove its own cutoff.
   No arithmetic or ordering property of the decoder is assumed.
   Original rank hints are untrusted. Each node uses an arbitrary fixed multiple of its proved
abundance floor, verifies the actual endpoint cutoff, then checks every
candidate in structural sorted order. Huffman bits only propose ranks.
Checkpoint states retain exact equality and consume no rank bits. -/
namespace Erdos1052EndpointChoiceRankChecker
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

end Erdos1052EndpointChoiceRankChecker


/- Charged actual seed for a ≡ 5 modulo 6. This specializes the previously
validated quotient argument of SeedReserveFiveModSix to the normalized
context and reuses the accepted support/blocking theorem. No primality of
the exponent, seed-floor bound, or forest certificate is assumed. Append
after the minimized odd-seven helpers (E7N0, E7N31 and E7N32). -/
namespace Erdos1052EndpointChargedActualSeed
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

end Erdos1052EndpointChargedActualSeed


/- A charged actual seed is globally unconsumed. If it is a forest root its
component is a singleton; otherwise its charge is outside the root budget.
No arbitrary selected-path terminal is treated as an actual seed. -/
namespace Erdos1052EndpointChargedSeedReserve
variable [mode : Erdos1052EndpointPathMode]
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
      (fun q => Erdos1052CertifiedEndpointModePath.potential (bad q) depth q) b L := by
  classical
  let Q := P \ K
  let R := roots Q forest.parent
  let value := fun q => Erdos1052CertifiedEndpointModePath.potential (bad q) depth q
  have hRQ : R ⊆ Q := Finset.filter_subset _ _
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => (Finset.mem_sdiff.mp (hRQ hq)).1
  have hv : ∀ q ∈ R, (0 : ℚ) ≤ value q := by
    intro q hq
    exact (A_nonneg q).trans (Erdos1052CertifiedEndpointModePath.one_add_le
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

end Erdos1052EndpointChargedSeedReserve


namespace Erdos1052EndpointChargedSeedContext
variable [mode : Erdos1052EndpointPathMode]
include mode
open scoped BigOperators
open E7N0 E7N15
open E7N30 (qs mask prefixRatio lower prefixRatio_nonneg prefix_lower)
open E7N35 (A)
open Erdos1052EndpointChargedSeedReserve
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
        (fun q => Erdos1052CertifiedEndpointModePath.potential (mask X Y lo q) depth q)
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

end Erdos1052EndpointChargedSeedContext

namespace Erdos1052EndpointChargedSeedContext
variable [mode : Erdos1052EndpointPathMode]
include mode
open scoped BigOperators
open E7N0 E7N15
open E7N30 (qs mask prefixRatio lower prefixRatio_nonneg prefix_lower)
open E7N35 (A)
open Erdos1052EndpointChargedSeedReserve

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
        (fun q => Erdos1052CertifiedEndpointModePath.potential (mask X Y lo q) depth q)
        (ledgerLeft X) L → False) : False := by
  have hh := context_reduction (depth := depth) C h h3 hB hL hseed hsmall (-1)
    (fun R hp hk hc hu hb hr => (hfinish R hp hk hc hu hb hr).elim)
  have hn : (0 : ℚ) ≤ ∏ p ∈ P \ X.toFinset, A p :=
    Finset.prod_nonneg (fun p _ => E7N35.A_nonneg p)
  linarith

end Erdos1052EndpointChargedSeedContext


/- One actual charged seed reserves a unit of the ternary ledger. Its
singleton component costs A(L); no extra charged-source peak is needed. -/
namespace Erdos1052EndpointChargedSeedNatCutoff
variable [mode : Erdos1052EndpointPathMode]
include mode
open scoped BigOperators
open E7N0
open E7N30 (qs mask prefixRatio lower prefixRatio_nonneg prefix_lower)
open E7N35 (A)
open Erdos1052EndpointNatDualTail (caseCheck)
open Erdos1052EndpointNatDualSeedPacking (certificate packed packedCheck)
open Erdos1052EndpointNatDualRootBounds (pureRatio)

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
  apply Erdos1052EndpointChargedSeedContext.context_exclusion
    (depth := depth) C hlo h3 hc.1.1.1 hL hseed hc.1.1.2
  intro R hprime hknown hcover hunique hbudget hred
  obtain ⟨hb, T, hTR, htb, htotal⟩ := hred
  have hcase := hc.2
  rw [if_pos hb] at hcase
  have hchecked := Erdos1052EndpointNatDualSeedGap.caseCheck_checked
    (mask X Y (max N (last + 1))) hcase
  have hr := Erdos1052EndpointNatDualRootBounds.root_product_bound hK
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
  have hg := Erdos1052EndpointNatDualSeedGap.caseCheck_gap
    (mask X Y (max N (last + 1))) hK hL hPi (by omega : 2 ≤ B)
    (by decide : 0 < (1 : ℕ)) hcase
  have hl := prefix_lower C h
  have hprod := mul_le_mul_of_nonneg_left hu (prefixRatio_nonneg X)
  apply (not_lt_of_ge (hl.trans hprod))
  simpa only [prefixRatio, Nat.cast_one, div_one, mul_one,
    mul_assoc, mul_comm, mul_left_comm] using hg

end Erdos1052EndpointChargedSeedNatCutoff


namespace Erdos1052EndpointChargedSeedChoice
open E7N0 (Ctx St)

def zeroCheck (K L depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  letI : Erdos1052EndpointPathMode := Erdos1052EndpointModeFilter.zeroMode
  Erdos1052EndpointChargedSeedNatCutoff.cutoffCheck K L depth X Y N B last

def oneCheck (K L depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  letI : Erdos1052EndpointPathMode := Erdos1052EndpointModeFilter.oneMode
  Erdos1052EndpointChargedSeedNatCutoff.cutoffCheck K L depth X Y N B last

def chosen (K choice L depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  if choice = 0 then zeroCheck K L depth X Y N B last
  else oneCheck K L depth X Y N B last

theorem chosen_sound {P : Finset ℕ} {m K L : ℕ} (C : Ctx P m)
    (hK : 0 < K) (choice : ℕ) {depth : ℕ} {X Y : List ℕ} {N B last : ℕ} (h : St P X Y N)
    (ha : m % 6 = 5) (h3 : 3 ∉ P) (hL : 0 < L)
    (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → L ≤ q)
    (hc : chosen K choice L depth X Y N B last = true)
    (hall : ∀ p ∈ P, p ∉ X → last < p) : False := by
  obtain ⟨s, hsP, hsmod, hd, hblocked⟩ := Erdos1052EndpointChargedActualSeed.context_seed C ha
  have hseed : ∃ s ∈ P, s % 3 = 2 ∧ L ≤ s ∧ (∀ p ∈ P, ¬ s ∣ p + 1) :=
    ⟨s, hsP, hsmod, hfloor s hsP hd, hblocked⟩
  by_cases hz : choice = 0
  · simp only [chosen, if_pos hz] at hc
    letI : Erdos1052EndpointPathMode := Erdos1052EndpointModeFilter.zeroMode
    exact Erdos1052EndpointChargedSeedNatCutoff.cutoff_sound C h hK h3 hL hseed hc hall
  · simp only [chosen, if_neg hz] at hc
    letI : Erdos1052EndpointPathMode := Erdos1052EndpointModeFilter.oneMode
    exact Erdos1052EndpointChargedSeedNatCutoff.cutoff_sound C h hK h3 hL hseed hc hall

end Erdos1052EndpointChargedSeedChoice


/- Exact child-return cursor materialization. Only boundaries between sibling
subtrees force the cursor. A final child returns directly; no unused cursor
word is normalized when its remaining-bit count is zero. -/
namespace Erdos1052EndpointChildCursorForcing
open Erdos1052EndpointChoiceRankChecker
open E7N0 (Ctx St)

def withCursor {α : Type} (s : Cursor) (k : Cursor → α) : α :=
  match s with
  | ⟨word, left, blocks⟩ =>
      match left with
      | 0 => k ⟨word, 0, blocks⟩
      | left + 1 =>
          match word with
          | 0 => k ⟨0, left + 1, blocks⟩
          | word + 1 => k ⟨word + 1, left + 1, blocks⟩

theorem withCursor_eq {α : Type} (s : Cursor) (k : Cursor → α) :
    withCursor s k = k s := by
  cases s with
  | mk word left blocks =>
      cases left with
      | zero => rfl
      | succ left => cases word <;> rfl

def resume {α : Type} (rest : List ℕ) (s : Cursor) (k : Cursor → α) : α :=
  match rest with
  | [] => k s
  | _ :: _ => withCursor s k

theorem resume_eq {α : Type} (rest : List ℕ) (s : Cursor) (k : Cursor → α) :
    resume rest s k = k s := by
  cases rest with
  | nil => rfl
  | cons q qs => exact withCursor_eq s k

def children (f : ℕ → Cursor → Option Cursor) : List ℕ → Cursor → Option Cursor
  | [], s => some s
  | q :: qs, s =>
      match f q s with
      | none => none
      | some t => resume qs t (fun next => children f qs next)

theorem children_eq (f : ℕ → Cursor → Option Cursor) (qs : List ℕ) (s : Cursor) :
    children f qs s = Erdos1052EndpointChoiceRankChecker.children f qs s := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
      simp only [children, Erdos1052EndpointChoiceRankChecker.children]
      cases h : f q s with
      | none => rfl
      | some t =>
          change resume qs t (fun next => children f qs next) =
            Erdos1052EndpointChoiceRankChecker.children f qs t
          rw [resume_eq]
          exact ih t

def check (cutoff : Cutoff) (radix width : ℕ) (code : Code) (L depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → Cursor → List ℕ → List ℕ → ℕ → Option Cursor
  | 0, s, X, Y, N => if E7N20.hits holes X Y N then some s else none
  | fuel + 1, s, X, Y, N =>
      if E7N20.hits holes X Y N then some s else
      let lo := E7N18.floor X N
      let B := width * lo
      let p := decode code s
      let points := sortNat (E7N30.qs X Y lo B)
      let last := pick B (p.1 / radix) ((lo - 1) :: points)
      if Nat.ble last B && cutoff (p.1 % radix) L depth X Y lo B last then
        children (fun q t => check cutoff radix width code L depth holes fuel t (q :: X) Y (q + 1))
          (points.filter (fun q => Nat.ble q last)) p.2
      else none

theorem check_eq (cutoff : Cutoff) (radix width : ℕ) (code : Code) (L depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ)) (fuel : ℕ)
    (s : Cursor) (X Y : List ℕ) (N : ℕ) :
    check cutoff radix width code L depth holes fuel s X Y N =
      Erdos1052EndpointChoiceRankChecker.check cutoff radix width code L depth holes fuel s X Y N := by
  induction fuel generalizing s X Y N with
  | zero => rfl
  | succ fuel ih =>
      simp only [check, Erdos1052EndpointChoiceRankChecker.check, children_eq, ih] <;> rfl

theorem checkpoint_contradiction {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (h3 : 3 ∉ P) (ha : m % 2 = 1) (ha3 : ¬ 3 ∣ m) (L : ℕ) (hL : 0 < L)
    (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → L ≤ q)
    (cutoff : Cutoff) (radix width : ℕ) (code : Code) (depth fuel : ℕ)
    (hcutoff : ∀ choice {X Y : List ℕ} {N B last : ℕ}, St P X Y N →
      cutoff choice L depth X Y N B last = true →
      (∀ p ∈ P, p ∉ X → last < p) → False)
    (blocks : List ℕ) (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    {X Y : List ℕ} {N : ℕ}
    (hc : (check cutoff radix width code L depth holes fuel (start blocks) X Y N).isSome = true)
    (h : St P X Y N) (hX : ∀ x ∈ X, x < N) : False := by
  apply Erdos1052EndpointChoiceRankChecker.checkpoint_contradiction C h3 ha ha3 L hL hfloor
    cutoff radix width code depth fuel hcutoff blocks holes hholes ?_ h hX
  simpa only [check_eq] using hc

end Erdos1052EndpointChildCursorForcing

#print axioms Erdos1052EndpointChargedActualSeed.quotient_mod_three
#print axioms Erdos1052EndpointChargedActualSeed.charged_prime
#print axioms Erdos1052EndpointChargedActualSeed.context_seed
#print axioms Erdos1052EndpointChargedActualSeed.context_seed_with_floor
#print axioms Erdos1052EndpointChargedSeedReserve.seed_reduction
#print axioms Erdos1052EndpointChargedSeedContext.context_reduction
#print axioms Erdos1052EndpointChargedSeedContext.context_exclusion
#print axioms Erdos1052EndpointChargedSeedNatCutoff.cutoff_sound
#print axioms Erdos1052EndpointChargedSeedChoice.chosen_sound
#print axioms Erdos1052EndpointChildCursorForcing.children_eq
#print axioms Erdos1052EndpointChildCursorForcing.check_eq
#print axioms Erdos1052EndpointChildCursorForcing.checkpoint_contradiction


/- Five untrusted cutoff hints: zero0, zero1, one1, zero3, one3.
Each alternative is checked independently; no monotonicity of the greedy
integer-price producer or correctness of the guidance is assumed. -/
namespace Erdos1052EndpointChargedSeedShallowChoice
open E7N0 (Ctx St)

def chosen (K choice L depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  match choice with
  | 0 => Erdos1052EndpointChargedSeedChoice.zeroCheck K L 0 X Y N B last
  | 1 => Erdos1052EndpointChargedSeedChoice.zeroCheck K L 1 X Y N B last
  | 2 => Erdos1052EndpointChargedSeedChoice.oneCheck K L 1 X Y N B last
  | 3 => Erdos1052EndpointChargedSeedChoice.zeroCheck K L 3 X Y N B last
  | _ => Erdos1052EndpointChargedSeedChoice.oneCheck K L 3 X Y N B last

theorem chosen_sound {P : Finset ℕ} {m K L : ℕ} (C : Ctx P m)
    (hK : 0 < K) (choice : ℕ) {depth : ℕ} {X Y : List ℕ} {N B last : ℕ} (h : St P X Y N)
    (ha : m % 6 = 5) (h3 : 3 ∉ P) (hL : 0 < L)
    (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → L ≤ q)
    (hc : chosen K choice L depth X Y N B last = true)
    (hall : ∀ p ∈ P, p ∉ X → last < p) : False := by
  rcases choice with _ | (_ | (_ | (_ | choice)))
  · exact Erdos1052EndpointChargedSeedChoice.chosen_sound (depth := 0)
      C hK 0 h ha h3 hL hfloor hc hall
  · exact Erdos1052EndpointChargedSeedChoice.chosen_sound (depth := 1)
      C hK 0 h ha h3 hL hfloor hc hall
  · exact Erdos1052EndpointChargedSeedChoice.chosen_sound (depth := 1)
      C hK 1 h ha h3 hL hfloor hc hall
  · exact Erdos1052EndpointChargedSeedChoice.chosen_sound (depth := 3)
      C hK 0 h ha h3 hL hfloor hc hall
  · exact Erdos1052EndpointChargedSeedChoice.chosen_sound (depth := 3)
      C hK 1 h ha h3 hL hfloor hc hall

end Erdos1052EndpointChargedSeedShallowChoice


namespace E7ChargedShallowChunks
open Erdos1052EndpointChoiceRankChecker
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
    (hc : (check (Erdos1052EndpointChargedSeedShallowChoice.chosen (2^64))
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
    (Erdos1052EndpointChargedSeedShallowChoice.chosen (2^64)) 5 64 code 0 64 ?_
    blocks holes hholes hc hs hX
  intro choice X Y N B last h ht hall
  exact Erdos1052EndpointChargedSeedShallowChoice.chosen_sound H.C (by decide) choice h
    H.five H.h3 (by decide) H.floor ht hall

end E7ChargedShallowChunks


/- A rank-zero node has no children below the raised floor. Once its cutoff
passes, return the decoded cursor directly without generating or sorting a
second candidate list. The equality is valid for every callback and hint. -/
namespace Erdos1052EndpointRankZeroShortcut
open Erdos1052EndpointChoiceRankChecker
open E7N0 (Ctx St)

theorem qs_lower {X Y : List ℕ} {lo B q : ℕ}
    (hq : q ∈ E7N30.qs X Y lo B) : lo ≤ q := by
  simp only [E7N30.qs, E7N27.primes, List.mem_dedup] at hq
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hq
  simp only [E7N24.options, List.mem_filter, Bool.and_eq_true, Nat.ble_eq] at hr
  have hl : lo ≤ r.1 := hr.2.1.1.1
  change r.1 = q at he
  simpa only [he] using hl

theorem floor_pos (X : List ℕ) (N : ℕ) : 0 < E7N18.floor X N := by
  unfold E7N18.floor
  exact lt_of_lt_of_le (Nat.zero_lt_succ _) (le_max_right N _)

theorem zero_children (X Y : List ℕ) (lo B : ℕ) (hlo : 0 < lo) :
    (sortNat (E7N30.qs X Y lo B)).filter (fun q => Nat.ble q (lo - 1)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hq, hsmall⟩ := List.mem_filter.mp hq
  have hlarge := qs_lower (mem_sortNat.mp hq)
  have hle := Nat.le_of_ble_eq_true hsmall
  omega

def check (cutoff : Cutoff) (radix width : ℕ) (code : Code) (L depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → Cursor → List ℕ → List ℕ → ℕ → Option Cursor
  | 0, s, X, Y, N => if E7N20.hits holes X Y N then some s else none
  | fuel + 1, s, X, Y, N =>
      if E7N20.hits holes X Y N then some s else
      let lo := E7N18.floor X N
      let B := width * lo
      let p := decode code s
      if p.1 / radix = 0 then
        if Nat.ble (lo - 1) B && cutoff (p.1 % radix) L depth X Y lo B (lo - 1) then
          some p.2
        else none
      else
        let points := sortNat (E7N30.qs X Y lo B)
        let last := pick B (p.1 / radix) ((lo - 1) :: points)
        if Nat.ble last B && cutoff (p.1 % radix) L depth X Y lo B last then
          children (fun q t => check cutoff radix width code L depth holes fuel t
            (q :: X) Y (q + 1))
            (points.filter (fun q => Nat.ble q last)) p.2
        else none

theorem check_eq (cutoff : Cutoff) (radix width : ℕ) (code : Code) (L depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ)) (fuel : ℕ)
    (s : Cursor) (X Y : List ℕ) (N : ℕ) :
    check cutoff radix width code L depth holes fuel s X Y N =
      Erdos1052EndpointChoiceRankChecker.check cutoff radix width code L depth holes
        fuel s X Y N := by
  induction fuel generalizing s X Y N with
  | zero => rfl
  | succ fuel ih =>
      by_cases hz : (decode code s).1 / radix = 0
      · have hempty := zero_children X Y (E7N18.floor X N)
          (width * E7N18.floor X N) (floor_pos X N)
        simp only [check, Erdos1052EndpointChoiceRankChecker.check, hz, if_pos,
          pick, hempty, children] <;> rfl
      · simp only [check, Erdos1052EndpointChoiceRankChecker.check, if_neg hz, ih] <;> rfl

theorem checkpoint_contradiction {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (h3 : 3 ∉ P) (ha : m % 2 = 1) (ha3 : ¬ 3 ∣ m) (L : ℕ) (hL : 0 < L)
    (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → L ≤ q)
    (cutoff : Cutoff) (radix width : ℕ) (code : Code) (depth fuel : ℕ)
    (hcutoff : ∀ choice {X Y : List ℕ} {N B last : ℕ}, St P X Y N →
      cutoff choice L depth X Y N B last = true →
      (∀ p ∈ P, p ∉ X → last < p) → False)
    (blocks : List ℕ) (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    {X Y : List ℕ} {N : ℕ}
    (hc : (check cutoff radix width code L depth holes fuel (start blocks)
      X Y N).isSome = true)
    (h : St P X Y N) (hX : ∀ x ∈ X, x < N) : False := by
  apply Erdos1052EndpointChoiceRankChecker.checkpoint_contradiction C h3 ha ha3 L hL hfloor
    cutoff radix width code depth fuel hcutoff blocks holes hholes ?_ h hX
  simpa only [check_eq] using hc

end Erdos1052EndpointRankZeroShortcut


/- If all known support is below the charged seed floor, the actual charged
seed is still unknown. An exhausted ternary ledger then contradicts the
remaining-budget lemma before canonical options or path bounds are built. -/
namespace Erdos1052EndpointChargedSeedEarlyBudget
open E7N0 (Ctx St)

theorem zero_budget_excluded {P : Finset ℕ} {m L : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N : ℕ} (h : St P X Y N) (ha : m % 6 = 5)
    (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → L ≤ q)
    (hb : E7N0.ledgerLeft X = 0) (hsmall : ∀ x ∈ X, x < L) : False := by
  obtain ⟨s, hsP, hsmod, hd, _⟩ := Erdos1052EndpointChargedActualSeed.context_seed C ha
  have hsL := hfloor s hsP hd
  have hsX : s ∉ X := by
    intro hs
    have hh := hsmall s hs
    omega
  have hn := E7N29.remaining_budget C h hsP hsX
  have hdiv : 3 ∣ s + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  apply hn
  simpa only [hb, zero_add, pow_one] using hdiv

def chosen (K choice L depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  if (E7N0.ledgerLeft X == 0) && X.all (fun x => Nat.blt x L) then true
  else Erdos1052EndpointChargedSeedShallowChoice.chosen K choice L depth X Y N B last

theorem chosen_sound {P : Finset ℕ} {m K L : ℕ} (C : Ctx P m)
    (hK : 0 < K) (choice : ℕ) {depth : ℕ} {X Y : List ℕ} {N B last : ℕ}
    (h : St P X Y N) (ha : m % 6 = 5) (h3 : 3 ∉ P) (hL : 0 < L)
    (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → L ≤ q)
    (hc : chosen K choice L depth X Y N B last = true)
    (hall : ∀ p ∈ P, p ∉ X → last < p) : False := by
  unfold chosen at hc
  split at hc
  next hg =>
    have hh := hg
    simp only [Bool.and_eq_true] at hh
    have hb : E7N0.ledgerLeft X = 0 := beq_iff_eq.mp hh.1
    have hsmall : ∀ x ∈ X, x < L := by
      intro x hx
      have ht := List.all_eq_true.mp hh.2 x hx
      simpa only [Nat.blt_eq] using ht
    exact zero_budget_excluded C h ha hfloor hb hsmall
  next _ =>
    exact Erdos1052EndpointChargedSeedShallowChoice.chosen_sound C hK choice h
      ha h3 hL hfloor hc hall

end Erdos1052EndpointChargedSeedEarlyBudget


namespace E7ChargedShortcutChunks
open Erdos1052EndpointChoiceRankChecker
open E7N0 (Ctx St)

theorem chunk {P : Finset ℕ} {m : ℕ} (H : E7ChargedShallowChunks.Hyp P m)
    (code : Code) (blocks : List ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    {X Y : List ℕ} {N : ℕ}
    (hc : (Erdos1052EndpointRankZeroShortcut.check (Erdos1052EndpointChargedSeedEarlyBudget.chosen (2^64))
      5 64 code (2^81) 0 holes 64 (start blocks) X Y N).isSome = true)
    (hX : ∀ x ∈ X, x < N) : St P X Y N → False := by
  intro hs
  have hao : m % 2 = 1 := by have := H.five; omega
  have ha3 : ¬ 3 ∣ m := by
    intro hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    have := H.five
    omega
  apply Erdos1052EndpointRankZeroShortcut.checkpoint_contradiction H.C H.h3 hao ha3 (2^81) (by decide) H.floor
    (Erdos1052EndpointChargedSeedEarlyBudget.chosen (2^64)) 5 64 code 0 64 ?_
    blocks holes hholes hc hs hX
  intro choice X Y N B last h ht hall
  exact Erdos1052EndpointChargedSeedEarlyBudget.chosen_sound H.C (by decide) choice h
    H.five H.h3 (by decide) H.floor ht hall

end E7ChargedShortcutChunks


/- Reuse a node's already enumerated candidates when its cutoff raises the
lower endpoint. This is an exact list equality, including order and dedup;
no assumption about the primality filter is needed. -/
namespace Erdos1052EndpointCandidateFloorCache

abbrev Row := ℕ × ℕ × ℕ

def options (rows : List Row) (keep : Row → Bool) (lo : ℕ) : List Row :=
  rows.filter (fun r => Nat.ble lo r.1 && keep r)

def primes (rows : List Row) (keep : Row → Bool) (lo : ℕ) : List ℕ :=
  ((options rows keep lo).map Prod.fst).dedup

theorem filter_dedup {α : Type*} [DecidableEq α] (p : α → Bool) (xs : List α) :
    (xs.filter p).dedup = xs.dedup.filter p := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      by_cases hp : p x = true <;> by_cases hx : x ∈ xs <;>
        simp [List.dedup_cons, List.mem_filter, hp, hx, ih]

theorem map_filter_fst (p : ℕ → Bool) (rows : List Row) :
    (rows.filter (fun r => p r.1)).map Prod.fst =
      (rows.map Prod.fst).filter p := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
      cases hp : p r.1 <;> simp [hp, ih]

theorem options_raise (rows : List Row) (keep : Row → Bool)
    {lo hi : ℕ} (hle : lo ≤ hi) :
    options rows keep hi =
      (options rows keep lo).filter (fun r => Nat.ble hi r.1) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
      simp only [options] at ih ⊢
      cases hh : Nat.ble hi r.1 with
      | false =>
          cases hl : Nat.ble lo r.1 <;> cases hk : keep r <;>
            simp [hh, hl, hk, ih]
      | true =>
          have hl : Nat.ble lo r.1 = true :=
            Nat.ble_eq.mpr (hle.trans (Nat.le_of_ble_eq_true hh))
          cases hk : keep r <;> simp [hh, hl, hk, ih]

theorem primes_raise (rows : List Row) (keep : Row → Bool)
    {lo hi : ℕ} (hle : lo ≤ hi) :
    primes rows keep hi = (primes rows keep lo).filter (fun q => Nat.ble hi q) := by
  unfold primes
  rw [options_raise rows keep hle, map_filter_fst, filter_dedup]

/- Concrete bridge to the current canonical provider. The generic theorem
above also applies unchanged to a future prime-preserving provider. -/
theorem qs_raise (X Y : List ℕ) {lo hi B : ℕ} (hle : lo ≤ hi) :
    E7N30.qs X Y hi B =
      (E7N30.qs X Y lo B).filter (fun q => Nat.ble hi q) := by
  simpa only [primes, options, E7N30.qs, E7N27.primes,
    E7N24.options, Bool.and_assoc] using
    primes_raise (E7N11.rows (E7N0.opens X) (E7N0.ledgerLeft X) B)
      (fun r => Nat.ble r.1 B && decide (r.1 ∉ Y) &&
        Erdos1052EndpointCanonicalTwoExceptions.primePass r.1) hle

end Erdos1052EndpointCandidateFloorCache


/- Generic candidate reuse. The callback receives the exact canonical list
above its cutoff floor. Its mathematical obligation is unchanged; in particular
this module does not assert soundness of a diagnostic arithmetic callback. -/
namespace Erdos1052EndpointSuppliedCandidateRank
open Erdos1052EndpointChoiceRankChecker
open E7N0 (Ctx St)
open E7N18 (floor)

abbrev SuppliedCutoff :=
  ℕ → ℕ → ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ → List ℕ → Bool

def uncached (cutoff : SuppliedCutoff) : Cutoff :=
  fun choice L depth X Y N B last =>
    cutoff choice L depth X Y N B last (E7N30.qs X Y (max N (last + 1)) B)

def cached (cutoff : SuppliedCutoff) (choice L depth : ℕ)
    (X Y : List ℕ) (N B last : ℕ) (baseCandidates : List ℕ) : Bool :=
  cutoff choice L depth X Y N B last
    (baseCandidates.filter (fun q => Nat.ble (max N (last + 1)) q))

theorem cached_eq (cutoff : SuppliedCutoff) (choice L depth : ℕ)
    (X Y : List ℕ) (N B last : ℕ) :
    cached cutoff choice L depth X Y N B last (E7N30.qs X Y N B) =
      uncached cutoff choice L depth X Y N B last := by
  unfold cached uncached
  rw [← Erdos1052EndpointCandidateFloorCache.qs_raise X Y (le_max_left N (last + 1))]

def check (cutoff : SuppliedCutoff) (radix width : ℕ) (code : Code) (L depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → Cursor → List ℕ → List ℕ → ℕ → Option Cursor
  | 0, s, X, Y, N => if E7N20.hits holes X Y N then some s else none
  | fuel + 1, s, X, Y, N =>
      if E7N20.hits holes X Y N then some s else
      let lo := floor X N
      let B := width * lo
      let p := decode code s
      let raw := E7N30.qs X Y lo B
      let points := sortNat raw
      let last := pick B (p.1 / radix) ((lo - 1) :: points)
      if Nat.ble last B && cached cutoff (p.1 % radix) L depth X Y lo B last raw then
        children (fun q t => check cutoff radix width code L depth holes fuel t (q :: X) Y (q + 1))
          (points.filter (fun q => Nat.ble q last)) p.2
      else none

theorem check_eq (cutoff : SuppliedCutoff) (radix width : ℕ) (code : Code)
    (L depth : ℕ) (holes : List (List ℕ × List ℕ × ℕ)) (fuel : ℕ)
    (s : Cursor) (X Y : List ℕ) (N : ℕ) :
    check cutoff radix width code L depth holes fuel s X Y N =
      Erdos1052EndpointChoiceRankChecker.check (uncached cutoff) radix width code
        L depth holes fuel s X Y N := by
  induction fuel generalizing s X Y N with
  | zero => rfl
  | succ fuel ih =>
      simp only [check, Erdos1052EndpointChoiceRankChecker.check, cached_eq, ih]

theorem checkpoint_contradiction {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (h3 : 3 ∉ P) (ha : m % 2 = 1) (ha3 : ¬ 3 ∣ m) (L : ℕ) (hL : 0 < L)
    (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → L ≤ q)
    (cutoff : SuppliedCutoff) (radix width : ℕ) (code : Code) (depth fuel : ℕ)
    (hcutoff : ∀ choice {X Y : List ℕ} {N B last : ℕ}, St P X Y N →
      uncached cutoff choice L depth X Y N B last = true →
      (∀ p ∈ P, p ∉ X → last < p) → False)
    (blocks : List ℕ) (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    {X Y : List ℕ} {N : ℕ}
    (hc : (check cutoff radix width code L depth holes fuel (start blocks) X Y N).isSome = true)
    (h : St P X Y N) (hX : ∀ x ∈ X, x < N) : False := by
  apply Erdos1052EndpointChoiceRankChecker.checkpoint_contradiction C h3 ha ha3 L hL hfloor
    (uncached cutoff) radix width code depth fuel hcutoff blocks holes hholes ?_ h hX
  simpa only [check_eq] using hc

end Erdos1052EndpointSuppliedCandidateRank


/- Exact incremental prefix values. The cache has no executable validity
check: initialization and every update are proved equal to the original
list definitions, for arbitrary lists including duplicates and zero. -/
namespace Erdos1052EndpointPrefixValueCache

structure Cache where
  S : ℕ
  Pi : ℕ
  labels : List ℕ

def build (X : List ℕ) : Cache :=
  ⟨E7N0.succProd X, X.prod, E7N0.opens X⟩

def opensStep (q : ℕ) (X F : List ℕ) : List ℕ :=
  (if (q :: X).all (fun x => (x + 1) % q != 0) then [q] else []) ++
    F.filter (fun c => (q + 1) % c != 0)

theorem filter_and {α : Type*} (p t : α → Bool) (xs : List α) :
    xs.filter (fun x => p x && t x) = (xs.filter t).filter p := by
  exact List.filter_filter.symm

theorem opens_step_eq (q : ℕ) (X : List ℕ) :
    opensStep q X (E7N0.opens X) = E7N0.opens (q :: X) := by
  have ht :
      (X.filter (fun c => X.all (fun x => (x + 1) % c != 0))).filter
          (fun c => (q + 1) % c != 0) =
        X.filter (fun c => (q :: X).all (fun x => (x + 1) % c != 0)) := by
    rw [List.filter_filter]
    simp only [List.all_cons]
  unfold opensStep E7N0.opens
  rw [List.filter_cons, ← ht]
  by_cases h : (q :: X).all (fun x => (x + 1) % q != 0) = true
  · simp only [if_pos h, List.singleton_append]
  · simp only [if_neg h, List.nil_append]

def step (q : ℕ) (X : List ℕ) (c : Cache) : Cache :=
  ⟨c.S * (q + 1), c.Pi * q, opensStep q X c.labels⟩

theorem step_eq (q : ℕ) (X : List ℕ) :
    step q X (build X) = build (q :: X) := by
  unfold step build
  rw [opens_step_eq]
  simp only [E7N0.succProd, List.map_cons, List.prod_cons, Nat.mul_comm]

def budget (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 5 == 0 then 0
  else if (3 ^ 2 * S) % 3 ^ 5 == 0 then 1
  else if (3 ^ 3 * S) % 3 ^ 5 == 0 then 2
  else if (3 ^ 4 * S) % 3 ^ 5 == 0 then 3 else 4

def floor (c : Cache) (N : ℕ) : ℕ :=
  max N (128 * c.S / (243 * c.Pi - 128 * c.S) + 1)

def qs (c : Cache) (Y : List ℕ) (lo B : ℕ) : List ℕ :=
  E7N27.primes c.labels (budget c.S) lo B Y

def mask (c : Cache) (Y : List ℕ) (lo : ℕ) : ℕ → List ℕ :=
  E7N19.bad c.labels Y lo (budget c.S)

theorem budget_build (X : List ℕ) : budget (build X).S = E7N0.ledgerLeft X := rfl

theorem floor_build (X : List ℕ) (N : ℕ) : floor (build X) N = E7N18.floor X N := rfl

theorem qs_build (X Y : List ℕ) (lo B : ℕ) :
    qs (build X) Y lo B = E7N30.qs X Y lo B := rfl

theorem mask_build (X Y : List ℕ) (lo : ℕ) :
    mask (build X) Y lo = E7N30.mask X Y lo := rfl

end Erdos1052EndpointPrefixValueCache


/- Cache-aware evaluator. Its returned cursor is exactly the accepted
supplied-candidate evaluator's cursor, not merely an equivalent success flag. -/
namespace Erdos1052EndpointPrefixCachedRank
open Erdos1052EndpointChoiceRankChecker
open Erdos1052EndpointPrefixValueCache
open E7N0 (Ctx St)

abbrev CachedCutoff := Cache → Erdos1052EndpointSuppliedCandidateRank.SuppliedCutoff

def oldCutoff (cutoff : CachedCutoff) :
    Erdos1052EndpointSuppliedCandidateRank.SuppliedCutoff :=
  fun choice L depth X Y N B last candidates =>
    cutoff (build X) choice L depth X Y N B last candidates

def check (cutoff : CachedCutoff) (radix width : ℕ) (code : Code) (L depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → Cursor → List ℕ → List ℕ → ℕ → Cache → Option Cursor
  | 0, s, X, Y, N, _ => if E7N20.hits holes X Y N then some s else none
  | fuel + 1, s, X, Y, N, c =>
      if E7N20.hits holes X Y N then some s else
      let lo := floor c N
      let B := width * lo
      let p := decode code s
      let raw := qs c Y lo B
      let points := sortNat raw
      let last := pick B (p.1 / radix) ((lo - 1) :: points)
      if Nat.ble last B && cutoff c (p.1 % radix) L depth X Y lo B last
          (raw.filter (fun q => Nat.ble (max lo (last + 1)) q)) then
        children (fun q t => check cutoff radix width code L depth holes fuel t
          (q :: X) Y (q + 1) (step q X c))
          (points.filter (fun q => Nat.ble q last)) p.2
      else none

theorem check_eq (cutoff : CachedCutoff) (radix width : ℕ) (code : Code)
    (L depth : ℕ) (holes : List (List ℕ × List ℕ × ℕ)) (fuel : ℕ)
    (s : Cursor) (X Y : List ℕ) (N : ℕ) :
    check cutoff radix width code L depth holes fuel s X Y N (build X) =
      Erdos1052EndpointSuppliedCandidateRank.check (oldCutoff cutoff)
        radix width code L depth holes fuel s X Y N := by
  induction fuel generalizing s X Y N with
  | zero => rfl
  | succ fuel ih =>
      simp only [check, Erdos1052EndpointSuppliedCandidateRank.check,
        Erdos1052EndpointSuppliedCandidateRank.cached, oldCutoff,
        floor_build, qs_build, step_eq, ih] <;> rfl

theorem checkpoint_contradiction {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (h3 : 3 ∉ P) (ha : m % 2 = 1) (ha3 : ¬ 3 ∣ m) (L : ℕ) (hL : 0 < L)
    (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → L ≤ q)
    (cutoff : CachedCutoff) (radix width : ℕ) (code : Code) (depth fuel : ℕ)
    (hcutoff : ∀ choice {X Y : List ℕ} {N B last : ℕ}, St P X Y N →
      Erdos1052EndpointSuppliedCandidateRank.uncached (oldCutoff cutoff)
        choice L depth X Y N B last = true →
      (∀ p ∈ P, p ∉ X → last < p) → False)
    (blocks : List ℕ) (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    {X Y : List ℕ} {N : ℕ}
    (hc : (check cutoff radix width code L depth holes fuel (start blocks)
      X Y N (build X)).isSome = true)
    (h : St P X Y N) (hX : ∀ x ∈ X, x < N) : False := by
  apply Erdos1052EndpointSuppliedCandidateRank.checkpoint_contradiction C h3 ha ha3 L hL hfloor
    (oldCutoff cutoff) radix width code depth fuel hcutoff blocks holes hholes ?_ h hX
  simpa only [check_eq] using hc

end Erdos1052EndpointPrefixCachedRank


/- Experimental evaluation order only. Materialize both cached natural
products, the entire label list spine, and each label before entering a child.
Every transformation is a general identity. Cursor, cutoff, and all finite
certificate data are unchanged; no performance benefit is assumed. -/
namespace Erdos1052EndpointFullyForcedCache
universe u
open Erdos1052EndpointPrefixValueCache
open Erdos1052EndpointPrefixCachedRank (CachedCutoff oldCutoff)
open Erdos1052EndpointChoiceRankChecker
open E7N0 (Ctx St)

def withNat {α : Sort u} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | Nat.succ n => k (Nat.succ n)

theorem withNat_eq {α : Sort u} (n : ℕ) (k : ℕ → α) :
    withNat n k = k n := by
  cases n <;> rfl

def withNats {α : Sort u} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | n :: ns, k => withNat n fun n' =>
      withNats ns fun ns' => k (n' :: ns')

theorem withNats_eq {α : Sort u} (ns : List ℕ) (k : List ℕ → α) :
    withNats ns k = k ns := by
  induction ns generalizing k with
  | nil => rfl
  | cons n ns ih => simp only [withNats, withNat_eq, ih]

def withCache {α : Sort u} (c : Cache) (k : Cache → α) : α :=
  withNat c.S fun S =>
    withNat c.Pi fun Pi =>
      withNats c.labels fun labels => k ⟨S,Pi,labels⟩

theorem withCache_eq {α : Sort u} (c : Cache) (k : Cache → α) :
    withCache c k = k c := by
  cases c
  simp only [withCache, withNat_eq, withNats_eq]

def check (cutoff : CachedCutoff) (radix width : ℕ) (code : Code) (L depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → Cursor → List ℕ → List ℕ → ℕ → Cache → Option Cursor
  | 0, s, X, Y, N, _ => if E7N20.hits holes X Y N then some s else none
  | fuel + 1, s, X, Y, N, c =>
      if E7N20.hits holes X Y N then some s else
      let lo := floor c N
      let B := width * lo
      let p := decode code s
      let raw := qs c Y lo B
      let points := sortNat raw
      let last := pick B (p.1 / radix) ((lo - 1) :: points)
      if Nat.ble last B && cutoff c (p.1 % radix) L depth X Y lo B last
          (raw.filter (fun q => Nat.ble (max lo (last + 1)) q)) then
        children (fun q t => withCache (step q X c) fun next =>
          check cutoff radix width code L depth holes fuel t (q :: X) Y (q + 1) next)
          (points.filter (fun q => Nat.ble q last)) p.2
      else none

theorem check_eq (cutoff : CachedCutoff) (radix width : ℕ) (code : Code)
    (L depth : ℕ) (holes : List (List ℕ × List ℕ × ℕ)) (fuel : ℕ)
    (s : Cursor) (X Y : List ℕ) (N : ℕ) (c : Cache) :
    check cutoff radix width code L depth holes fuel s X Y N c =
      Erdos1052EndpointPrefixCachedRank.check cutoff radix width code L depth holes
        fuel s X Y N c := by
  induction fuel generalizing s X Y N c with
  | zero => rfl
  | succ fuel ih =>
      simp only [check, Erdos1052EndpointPrefixCachedRank.check, withCache_eq, ih] <;> rfl

theorem checkpoint_contradiction {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (h3 : 3 ∉ P) (ha : m % 2 = 1) (ha3 : ¬ 3 ∣ m) (L : ℕ) (hL : 0 < L)
    (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → L ≤ q)
    (cutoff : CachedCutoff) (radix width : ℕ) (code : Code) (depth fuel : ℕ)
    (hcutoff : ∀ choice {X Y : List ℕ} {N B last : ℕ}, St P X Y N →
      Erdos1052EndpointSuppliedCandidateRank.uncached (oldCutoff cutoff)
        choice L depth X Y N B last = true →
      (∀ p ∈ P, p ∉ X → last < p) → False)
    (blocks : List ℕ) (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    {X Y : List ℕ} {N : ℕ}
    (hc : (check cutoff radix width code L depth holes fuel (start blocks)
      X Y N (build X)).isSome = true)
    (h : St P X Y N) (hX : ∀ x ∈ X, x < N) : False := by
  apply Erdos1052EndpointPrefixCachedRank.checkpoint_contradiction C h3 ha ha3 L hL hfloor
    cutoff radix width code depth fuel hcutoff blocks holes hholes ?_ h hX
  simpa only [check_eq] using hc

end Erdos1052EndpointFullyForcedCache


/- Exact prefix/candidate-cache adapter for the five-hint charged-seed cutoff.
The tested inequality, provider mode, and depth remain unchanged. -/
namespace Erdos1052EndpointChargedShallowCached
open Erdos1052EndpointPrefixValueCache
open Erdos1052EndpointChoiceRankChecker (Code Cursor start)
open E7N0 (Ctx St)

section Mode
variable [mode : Erdos1052EndpointPathMode]
def modeRaw (c : Cache) (K L depth : ℕ) (Y : List ℕ) (N B last : ℕ)
    (candidates : List ℕ) : Bool :=
  let lo := max N (last + 1)
  let labels := c.labels
  let F := labels.toFinset
  let b := budget c.S
  Nat.ble 4 B && labels.all (fun v => Nat.blt v L) &&
    candidates.all (fun q => Nat.ble 2 q) &&
    (if 0 < b then
      Erdos1052EndpointNatDualTail.caseCheck K L c.S c.Pi labels F F (b - 1)
        candidates (mask c Y lo) depth B 1 1 else true)
end Mode

def rawChoice (K : ℕ) : Erdos1052EndpointPrefixCachedRank.CachedCutoff :=
  fun c choice L _depth _X Y N B last candidates =>
    match choice with
    | 0 =>
        letI : Erdos1052EndpointPathMode := Erdos1052EndpointModeFilter.zeroMode
        modeRaw c K L 0 Y N B last candidates
    | 1 =>
        letI : Erdos1052EndpointPathMode := Erdos1052EndpointModeFilter.zeroMode
        modeRaw c K L 1 Y N B last candidates
    | 2 =>
        letI : Erdos1052EndpointPathMode := Erdos1052EndpointModeFilter.oneMode
        modeRaw c K L 1 Y N B last candidates
    | 3 =>
        letI : Erdos1052EndpointPathMode := Erdos1052EndpointModeFilter.zeroMode
        modeRaw c K L 3 Y N B last candidates
    | _ =>
        letI : Erdos1052EndpointPathMode := Erdos1052EndpointModeFilter.oneMode
        modeRaw c K L 3 Y N B last candidates

theorem callback_eq (K : ℕ) :
    Erdos1052EndpointSuppliedCandidateRank.uncached
      (Erdos1052EndpointPrefixCachedRank.oldCutoff (rawChoice K)) =
      Erdos1052EndpointChargedSeedShallowChoice.chosen K := by
  funext choice L depth X Y N B last
  rcases choice with _ | (_ | (_ | (_ | choice))) <;> rfl

theorem check_eq (K radix width : ℕ) (code : Code) (L depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ)) (fuel : ℕ)
    (s : Cursor) (X Y : List ℕ) (N : ℕ) :
    Erdos1052EndpointPrefixCachedRank.check (rawChoice K) radix width code L depth holes
      fuel s X Y N (build X) =
      Erdos1052EndpointChoiceRankChecker.check
        (Erdos1052EndpointChargedSeedShallowChoice.chosen K) radix width code L depth holes
        fuel s X Y N := by
  rw [Erdos1052EndpointPrefixCachedRank.check_eq,
    Erdos1052EndpointSuppliedCandidateRank.check_eq, callback_eq]

theorem checkpoint_contradiction {P : Finset ℕ} {m K : ℕ} (C : Ctx P m)
    (hK : 0 < K) (ha : m % 6 = 5) (h3 : 3 ∉ P)
    (L : ℕ) (hL : 0 < L) (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → L ≤ q)
    (radix width : ℕ) (code : Code) (depth fuel : ℕ)
    (blocks : List ℕ) (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    {X Y : List ℕ} {N : ℕ}
    (hc : (Erdos1052EndpointPrefixCachedRank.check (rawChoice K) radix width code L depth holes
      fuel (start blocks) X Y N (build X)).isSome = true)
    (h : St P X Y N) (hX : ∀ x ∈ X, x < N) : False := by
  have hao : m % 2 = 1 := by omega
  have ha3 : ¬ 3 ∣ m := by
    intro hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    omega
  apply Erdos1052EndpointChoiceRankChecker.checkpoint_contradiction C h3 hao ha3 L hL hfloor
    (Erdos1052EndpointChargedSeedShallowChoice.chosen K) radix width code depth fuel
    ?_ blocks holes hholes ?_ h hX
  · intro choice X Y N B last hs hchecked hall
    exact Erdos1052EndpointChargedSeedShallowChoice.chosen_sound C hK choice hs
      ha h3 hL hfloor hchecked hall
  · simpa only [check_eq] using hc

end Erdos1052EndpointChargedShallowCached


namespace E7ChargedForcedCacheChunks
open Erdos1052EndpointChoiceRankChecker
open Erdos1052EndpointPrefixValueCache (build)
open E7N0 (Ctx St)

theorem chunk {P : Finset ℕ} {m : ℕ} (H : E7ChargedShallowChunks.Hyp P m)
    (code : Code) (blocks : List ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    {X Y : List ℕ} {N : ℕ}
    (hc : (Erdos1052EndpointFullyForcedCache.check
      (Erdos1052EndpointChargedShallowCached.rawChoice (2^64))
      5 64 code (2^81) 0 holes 64 (start blocks) X Y N (build X)).isSome = true)
    (hX : ∀ x ∈ X, x < N) : St P X Y N → False := by
  intro hs
  have hchecked : (Erdos1052EndpointPrefixCachedRank.check
      (Erdos1052EndpointChargedShallowCached.rawChoice (2^64))
      5 64 code (2^81) 0 holes 64 (start blocks) X Y N (build X)).isSome = true := by
    simpa only [Erdos1052EndpointFullyForcedCache.check_eq] using hc
  exact Erdos1052EndpointChargedShallowCached.checkpoint_contradiction (K := 2^64)
    H.C (by decide) H.five H.h3 (2^81) (by decide) H.floor
    5 64 code 0 64 blocks holes hholes hchecked hs hX

end E7ChargedForcedCacheChunks

#print axioms Erdos1052EndpointChargedSeedShallowChoice.chosen_sound
#print axioms E7ChargedShallowChunks.chunk
#print axioms Erdos1052EndpointRankZeroShortcut.qs_lower
#print axioms Erdos1052EndpointRankZeroShortcut.floor_pos
#print axioms Erdos1052EndpointRankZeroShortcut.zero_children
#print axioms Erdos1052EndpointRankZeroShortcut.check_eq
#print axioms Erdos1052EndpointRankZeroShortcut.checkpoint_contradiction
#print axioms Erdos1052EndpointChargedSeedEarlyBudget.zero_budget_excluded
#print axioms Erdos1052EndpointChargedSeedEarlyBudget.chosen_sound
#print axioms E7ChargedShortcutChunks.chunk
#print axioms Erdos1052EndpointCandidateFloorCache.qs_raise
#print axioms Erdos1052EndpointSuppliedCandidateRank.check_eq
#print axioms Erdos1052EndpointSuppliedCandidateRank.checkpoint_contradiction
#print axioms Erdos1052EndpointPrefixValueCache.filter_and
#print axioms Erdos1052EndpointPrefixValueCache.opens_step_eq
#print axioms Erdos1052EndpointPrefixValueCache.step_eq
#print axioms Erdos1052EndpointPrefixValueCache.budget_build
#print axioms Erdos1052EndpointPrefixValueCache.floor_build
#print axioms Erdos1052EndpointPrefixValueCache.qs_build
#print axioms Erdos1052EndpointPrefixValueCache.mask_build
#print axioms Erdos1052EndpointPrefixCachedRank.check_eq
#print axioms Erdos1052EndpointPrefixCachedRank.checkpoint_contradiction
#print axioms Erdos1052EndpointFullyForcedCache.withNat_eq
#print axioms Erdos1052EndpointFullyForcedCache.withNats_eq
#print axioms Erdos1052EndpointFullyForcedCache.withCache_eq
#print axioms Erdos1052EndpointFullyForcedCache.check_eq
#print axioms Erdos1052EndpointFullyForcedCache.checkpoint_contradiction
#print axioms Erdos1052EndpointChargedShallowCached.callback_eq
#print axioms Erdos1052EndpointChargedShallowCached.check_eq
#print axioms Erdos1052EndpointChargedShallowCached.checkpoint_contradiction
#print axioms E7ChargedForcedCacheChunks.chunk


namespace E7NatChunks
open Erdos1052EndpointChoiceRankChecker
open E7N0 (Ctx St)

structure Hyp (P : Finset ℕ) (m : ℕ) : Prop where
  C : Ctx P m
  h3 : 3 ∉ P
  odd : m % 2 = 1
  no3 : ¬ 3 ∣ m
  floor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → 2 ^ 81 ≤ q

theorem chunk {P : Finset ℕ} {m : ℕ} (H : Hyp P m)
    (code : Code) (blocks : List ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    {X Y : List ℕ} {N : ℕ}
    (hc : (check (Erdos1052EndpointNatDualCompactDepth.chosen (2^64))
      3 64 code (2^81) 0 holes 64 (start blocks) X Y N).isSome = true)
    (hX : ∀ x ∈ X, x < N) : St P X Y N → False := by
  intro hs
  apply checkpoint_contradiction H.C H.h3 H.odd H.no3 (2^81) (by decide) H.floor
    (Erdos1052EndpointNatDualCompactDepth.chosen (2^64)) 3 64 code 0 64 ?_
    blocks holes hholes hc hs hX
  intro choice X Y N B last h ht hall
  exact Erdos1052EndpointNatDualCompactDepth.chosen_sound H.C (by decide) choice h
    H.h3 H.odd H.no3 (by decide) H.floor ht hall

end E7NatChunks


/- Every record, state, hint and child index is untrusted. A record is usable
only after its complete finite check and strict earlier-child guard succeed.
The finite-index proof may be split into small existing-tactic cases without
repeating thousands of explicit boundary contradiction terms in source. -/
namespace Erdos1052EndpointIndexedChunkSequence
open E7N0 (St)
open Erdos1052EndpointChoiceRankChecker

structure Record where
  X : List ℕ
  N : ℕ
  blocks : List ℕ
  children : List ℕ

def Y : List ℕ := [3,23,137,547]

def holes (data : ℕ → Record) (i : ℕ) : List (List ℕ × List ℕ × ℕ) :=
  (data i).children.map fun j => ((data j).X,Y,(data j).N)

def checked (code : Code) (data : ℕ → Record) (i : ℕ) : Bool :=
  (data i).children.all (fun j => Nat.blt j i) &&
    (data i).X.all (fun x => Nat.blt x (data i).N) &&
    (check (Erdos1052EndpointNatDualCompactDepth.chosen (2^64))
      3 64 code (2^81) 0 (holes data i) 64
      (start (data i).blocks) (data i).X Y (data i).N).isSome

theorem excluded {P : Finset ℕ} {m n : ℕ} (H : E7NatChunks.Hyp P m)
    (code : Code) (data : ℕ → Record)
    (hc : ∀ i < n, checked code data i = true) :
    ∀ i < n, St P (data i).X Y (data i).N → False := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hi hs
      have hh := hc i hi
      simp only [checked, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq,
        decide_eq_true_eq] at hh
      apply E7NatChunks.chunk H code (data i).blocks (holes data i) ?_ hh.2 hh.1.2 hs
      intro X Z N hm hstate
      obtain ⟨j,hj,he⟩ := List.mem_map.mp hm
      have hji : j < i := hh.1.1 j hj
      simp only [Prod.mk.injEq] at he
      rcases he with ⟨rfl,rfl,rfl⟩
      exact ih j hji (lt_trans hji hi) hstate

theorem root_contradiction {P : Finset ℕ} {m n root : ℕ}
    (H : E7NatChunks.Hyp P m) (code : Code) (data : ℕ → Record)
    (hc : ∀ i < n, checked code data i = true) (hr : root < n)
    (hX : (data root).X = []) (hN : (data root).N = 5) :
    St P [] Y 5 → False := by
  have h := excluded H code data hc root hr
  simpa only [hX,hN] using h

end Erdos1052EndpointIndexedChunkSequence


/- An untrusted decoder for indexed chunk records. No decoding identity is
assumed by the proof: IndexedChunkSequence.checked validates the resulting
states, holes and guidance. Both tables have logarithmic lookup depth. -/
namespace Erdos1052EndpointPackedChunkDecoder
open Erdos1052EndpointIndexedChunkSequence

inductive Table where
  | leaf (value : ℕ)
  | node (split : ℕ) (left right : Table)

def lookup : Table → ℕ → ℕ
  | .leaf value, _ => value
  | .node split left right, i =>
      if Nat.blt i split then lookup left i else lookup right (i - split)

/- Records have an eight-bit length header, in units of two bits. -/
def recordWord : ℕ → ℕ → ℕ
  | 0, w => (w / 256) % 2 ^ (2 * (w % 256 + 1))
  | k + 1, w => recordWord k (w / 2 ^ (8 + 2 * (w % 256 + 1)))

def zeros : ℕ → ℕ → ℕ × ℕ
  | 0, w => (0,w)
  | fuel + 1, w =>
      if w % 2 == 1 then (0,w) else
      let p := zeros fuel (w / 2)
      (p.1 + 1,p.2)

def readBE : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, w, a => (a,w)
  | k + 1, w, a => readBE k (w / 2) (2 * a + w % 2)

def gamma (w : ℕ) : ℕ × ℕ :=
  let z := zeros 64 w
  let p := readBE (z.1 + 1) z.2 0
  (p.1 - 1,p.2)

/- A zero flag selects a seven-bit dictionary index; a one flag selects a
six-bit binary length and the remaining low bits of (prime-1)/2. -/
def prime (dictionary : Table) (w : ℕ) : ℕ × ℕ :=
  if w % 2 == 0 then (lookup dictionary ((w / 2) % 128),w / 256) else
  let k := (w / 2) % 64
  (2 * (2 ^ k + (w / 128) % 2 ^ k) + 1,w / 2 ^ (7 + k))

def primes (dictionary : Table) : ℕ → ℕ → List ℕ × ℕ
  | 0, w => ([],w)
  | k + 1, w =>
      let p := prime dictionary w
      let ps := primes dictionary k p.2
      (p.1 :: ps.1,ps.2)

structure Raw where
  parent : ℕ
  suffix : List ℕ
  count : ℕ
  span : ℕ
  guide : ℕ

def raw (dictionary groups : Table) (root i : ℕ) : Raw :=
  let w := recordWord (i % 16) (lookup groups (i / 16))
  let state := if i == root then (0,([],w)) else
    let p := gamma w
    let n := gamma p.2
    (p.1 + 1,primes dictionary (n.1 + 1) n.2)
  let c := gamma state.2.2
  let s := gamma c.2
  ⟨state.1,state.2.1,c.1,s.1 + 1,s.2⟩

def state (dictionary groups : Table) (root : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, i =>
      if i == root then [] else
      let r := raw dictionary groups root i
      r.suffix ++ state dictionary groups root fuel (i + r.parent)

def children (dictionary groups : Table) (root : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, i => i :: children dictionary groups root n
      (i - (raw dictionary groups root i).span)

def data (dictionary groups : Table) (root i : ℕ) : Record :=
  let r := raw dictionary groups root i
  let X := state dictionary groups root 64 i
  let N := match X with | [] => 5 | q :: _ => q + 1
  ⟨X,N,[r.guide],children dictionary groups root r.count (i - 1)⟩

theorem root_state (dictionary groups : Table) (root : ℕ) :
    (data dictionary groups root root).X = [] ∧
      (data dictionary groups root root).N = 5 := by
  simp [data,state]

end Erdos1052EndpointPackedChunkDecoder

#print axioms Erdos1052EndpointNatDualCompactDepth.chosen_sound
#print axioms Erdos1052EndpointChoiceRankChecker.checkpoint_contradiction
#print axioms E7NatChunks.chunk
#print axioms Erdos1052EndpointIndexedChunkSequence.excluded
#print axioms Erdos1052EndpointIndexedChunkSequence.root_contradiction
#print axioms Erdos1052EndpointPackedChunkDecoder.root_state

namespace Erdos1052IndexedChunkProfilesV103
open Erdos1052EndpointIndexedChunkSequence Erdos1052EndpointPackedChunkDecoder
def dictionary : Table := (.node 64 (.node 32 (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 524287) (.leaf 131071)) (.node 1 (.leaf 8191) (.leaf 4194271))) (.node 2 (.node 1 (.leaf 262111) (.leaf 1048573)) (.node 1 (.leaf 1048447) (.leaf 253951)))) (.node 4 (.node 2 (.node 1 (.leaf 16777183) (.leaf 8126431)) (.node 1 (.leaf 16381) (.leaf 2096893))) (.node 2 (.node 1 (.leaf 786431) (.leaf 524221)) (.node 1 (.leaf 33554167) (.leaf 12241))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 6152191) (.leaf 6121)) (.node 1 (.leaf 67108351) (.leaf 210943))) (.node 2 (.node 1 (.leaf 5503) (.leaf 149503)) (.node 1 (.leaf 13183) (.leaf 6143)))) (.node 4 (.node 2 (.node 1 (.leaf 2147483647) (.leaf 3967)) (.node 1 (.leaf 499711) (.leaf 3061))) (.node 2 (.node 1 (.leaf 9343) (.leaf 1531)) (.node 1 (.leaf 63487) (.leaf 7995391)))))) (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 33548287) (.leaf 26161)) (.node 1 (.leaf 507901) (.leaf 15583))) (.node 2 (.node 1 (.leaf 1663) (.leaf 391711)) (.node 1 (.leaf 699007) (.leaf 6007)))) (.node 4 (.node 2 (.node 1 (.leaf 7933) (.leaf 11184127)) (.node 1 (.leaf 306151423) (.leaf 770047))) (.node 2 (.node 1 (.leaf 896927) (.leaf 3145721)) (.node 1 (.leaf 52321) (.leaf 15607))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 33023) (.leaf 249727)) (.node 1 (.leaf 3405823) (.leaf 1951))) (.node 2 (.node 1 (.leaf 487) (.leaf 18541)) (.node 1 (.leaf 9397) (.leaf 4831)))) (.node 4 (.node 2 (.node 1 (.leaf 1015423) (.leaf 48767)) (.node 1 (.leaf 54001663) (.leaf 66047))) (.node 2 (.node 1 (.leaf 6291437) (.leaf 26407)) (.node 1 (.leaf 1685503) (.leaf 154591))))))) (.node 32 (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 155383) (.leaf 8454143)) (.node 1 (.leaf 3181) (.leaf 24481))) (.node 2 (.node 1 (.leaf 31231) (.leaf 780287)) (.node 1 (.leaf 803497) (.leaf 6361)))) (.node 4 (.node 2 (.node 1 (.leaf 97927) (.leaf 126943)) (.node 1 (.leaf 823) (.leaf 528383))) (.node 2 (.node 1 (.leaf 536866807) (.leaf 195071)) (.node 1 (.leaf 196583) (.leaf 1397761))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 7698631) (.leaf 383)) (.node 1 (.leaf 6091) (.leaf 566911))) (.node 2 (.node 1 (.leaf 37591) (.leaf 751)) (.node 1 (.leaf 74167) (.leaf 13393927)))) (.node 4 (.node 2 (.node 1 (.leaf 1236727) (.leaf 19423)) (.node 1 (.leaf 63463) (.leaf 32505727))) (.node 2 (.node 1 (.leaf 783421) (.leaf 25447)) (.node 1 (.leaf 28031) (.leaf 388111)))))) (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 127) (.leaf 3301)) (.node 1 (.leaf 2113471) (.leaf 18793))) (.node 2 (.node 1 (.leaf 24571) (.leaf 25111)) (.node 1 (.leaf 103) (.leaf 16252861)))) (.node 4 (.node 2 (.node 1 (.leaf 255852511) (.leaf 4111)) (.node 1 (.leaf 90166183) (.leaf 191))) (.node 2 (.node 1 (.leaf 2373247) (.leaf 2405791)) (.node 1 (.leaf 2795521) (.leaf 393143))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 799014911) (.leaf 805304831)) (.node 1 (.leaf 190753) (.leaf 242797))) (.node 2 (.node 1 (.leaf 262127) (.leaf 1523)) (.node 1 (.leaf 52813) (.leaf 4534951)))) (.node 4 (.node 2 (.node 1 (.leaf 260045791) (.leaf 9661)) (.node 1 (.leaf 75181) (.leaf 20983))) (.node 2 (.node 1 (.leaf 2729983) (.leaf 3348481)) (.node 1 (.leaf 39551) (.leaf 50647))))))))
def groups : Table := (.node 94 (.node 47 (.node 23 (.node 11 (.node 5 (.node 2 (.node 1 (.leaf 0) (.leaf 1514497330065505996753022421303230465067222561096917196246588081979498029796798063879740545963142957129148644232037142921933514744614154626102844959298597237916896155762020936412882160716881514935121478342019038466986741230299673488221727997027187779663757273936886487674544829606284232585380309828850647382504142692762119220783329966955537754484456039681512745087775998402999486539952718568837351110900588857710525730835023675246112436934957051141336531419197067424730737969470685257873762433077545901818359767063128212454728850839792756916926105371993534325601118907858181787774856678599456866781835572838697489424980493058086800517141584973103212188300991364722864175927646397938705840281915867543189389265778001036265821421632459368576965696463224200058864605398704771928170)) (.node 1 (.leaf 4405801498857324690805235718931631502217158888552657526325082765997111346424916353318743745146108259774952627842904846862793332652805280539152337114702549618236473124039585646710253653568551747710605731117542130732722378406512894741151062614518488918083663030957135716610154205656796202308394025161100689748675511370339560473691596916650656111582862647499954538367917341921437905812720316427823786444341003225277729167942666514920667128162342148580927167977048804506422698596468062779256277726647179622768155286488767611690228641330569862614341564363591569607233074374946551899803305321638186667459242345328991920058050720330336584687395619150212109225869827912822748076383429699013209988559585115258677091967578406365333728356867396297007047082474264492366206657952757357156406335994430458102769125819708238057344976935775312825241206472893224597327667771921144417138076683363872378615213769806898032724557955921) (.node 1 (.leaf 77854868849063525295307830113684557763785358518036926231580411500617743046253184713755920238871621087391238993766637909255600745304278032602284777483652488584228414832765624749104340645473308439732654572395133275705257890331060969141817325157101099593895441518476464362132773889844443553229527881254415944745215627506666712174974646833830748391838761959576665687901718450322614267225658119481646702755491865875125400268895678120041616649182024147152697390444688261055050578000907696113556726002973623289282117560485043860065702447242602019298919853565450774523696128213344257176764967799059928995584357965853061711469153748480219796329967849932708215249810810517551001451817041928611495318571610098815651679508066059232163523290833259733169521466622823026175737848425675783320482063214047665892651614007907775207607173773988609683196752762321898879729230502317752034584389221776531562750827122293195432542127551185319350286763700082961366142876937381850489231213000853323809033646923207777) (.leaf 0)))) (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))))) (.node 6 (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0)))) (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0)))))) (.node 12 (.node 6 (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0)))) (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))))) (.node 6 (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0)))) (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))))))) (.node 23 (.node 11 (.node 5 (.node 2 (.node 1 (.leaf 0) (.leaf 0)) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0)))) (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))))) (.node 6 (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0)))) (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0)))))) (.node 12 (.node 6 (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0)))) (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))))) (.node 6 (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0)))) (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0)))))))) (.node 47 (.node 23 (.node 11 (.node 5 (.node 2 (.node 1 (.leaf 0) (.leaf 0)) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0)))) (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))))) (.node 6 (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0)))) (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0)))))) (.node 12 (.node 6 (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0)))) (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))))) (.node 6 (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0)))) (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))))))) (.node 24 (.node 12 (.node 6 (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0)))) (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))))) (.node 6 (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0)))) (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0)))))) (.node 12 (.node 6 (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0)))) (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))))) (.node 6 (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0)))) (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 38792735347406371333618965886026087927283966279721761768495578644425671617282285544799947857942544941883835998305780437301488283343567998719074503329027353551568471858800776004969126229740407196526146884180198982202161206156425455866389197478744312693703108647176688586173134722500611831780710181648388649687021398336801203265679950178247826676030454241535310428452401093170599542324827832530038274443555106247057536978000897249757890698157415970656978503102482049857558542747425480568733962578328441129113540430889320650933328472542988070962654964539064727490999667705865749744502545109610027415199911420106482916075854171329558706069581957617910434983222145048245447923995877336480391606490654620418269053365877580804654386613087931650269289807312868061424355088301102383938814165720524429838460272888067077767316340837786312948503788083006771555480822717449623330830597210933535642881667675667607743118383395155228968361694554) (.node 1 (.leaf 0) (.leaf 687812876629941978905685714102996086694186217108313773279062627144411314152562319852022564711935391481262507175251304395584265362477203443851769423416277501622836080863105203167791199960900710095276405)))))))))
def code : Erdos1052EndpointChoiceRankChecker.Code := (.node (.node (.node (.leaf 4) (.leaf 1)) (.node (.leaf 6) (.node (.node (.node (.node (.leaf 15) (.node (.node (.node (.node (.node (.node (.leaf 43) (.node (.leaf 39) (.leaf 46))) (.node (.node (.node (.leaf 11) (.leaf 17)) (.node (.leaf 20) (.leaf 61))) (.node (.node (.leaf 64) (.node (.leaf 23) (.leaf 29))) (.leaf 33)))) (.leaf 27)) (.leaf 24)) (.node (.leaf 25) (.node (.node (.node (.leaf 36) (.node (.leaf 52) (.node (.node (.leaf 55) (.leaf 58)) (.leaf 8)))) (.leaf 30)) (.node (.leaf 34) (.node (.leaf 2) (.node (.node (.leaf 45) (.leaf 49)) (.node (.leaf 67) (.node (.leaf 60) (.leaf 5))))))))) (.node (.leaf 22) (.node (.node (.leaf 28) (.node (.leaf 31) (.node (.leaf 37) (.leaf 40)))) (.leaf 21))))) (.leaf 12)) (.node (.node (.leaf 13) (.node (.node (.leaf 19) (.leaf 18)) (.leaf 16))) (.leaf 10))) (.node (.leaf 9) (.leaf 7))))) (.node (.leaf 3) (.leaf 0)))
def records : ℕ → Record := data dictionary groups 3010
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem metadata18 : ((records 18).X,(records 18).N,(records 18).children,(records 18).blocks) = ([524221,262111,131071,15583,12241,8191,6121,5503,3061,1531,487,383,151,127,61,47,43,31,19,13,11,7,5],524222,[17],[374008313573020786516658910]) := by decide +kernel
#print axioms Erdos1052EndpointIndexedChunkProfilesV103.metadata18
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem finite18 : checked code records 18 = true := by decide +kernel
#print axioms Erdos1052EndpointIndexedChunkProfilesV103.finite18
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem metadata57 : ((records 57).X,(records 57).N,(records 57).children,(records 57).blocks) = ([5503,4831,3061,1531,487,383,151,127,61,47,43,31,19,13,11,7,5],5504,[56,55],[118740918870359999222942675214916647208050311858608446]) := by decide +kernel
#print axioms Erdos1052EndpointIndexedChunkProfilesV103.metadata57
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem finite57 : checked code records 57 = true := by decide +kernel
#print axioms Erdos1052EndpointIndexedChunkProfilesV103.finite57
end Erdos1052IndexedChunkProfilesV103


/- Four untrusted alternatives: zero1, one1, one3, and zero3. Every choice
is justified independently by the existing integer-price cutoff theorem. -/
namespace Erdos1052EndpointNatDualFourShallow
open E7N0 (Ctx St)

def chosen (K choice L depth : ℕ) (X Y : List ℕ) (N B last : ℕ) : Bool :=
  match choice with
  | 0 => Erdos1052EndpointNatDualContext.zeroCheck K L 1 X Y N B last
  | 1 => Erdos1052EndpointNatDualContext.oneCheck K L 1 X Y N B last
  | 2 => Erdos1052EndpointNatDualContext.oneCheck K L 3 X Y N B last
  | _ => Erdos1052EndpointNatDualContext.zeroCheck K L 3 X Y N B last

theorem chosen_sound {P : Finset ℕ} {m K L : ℕ} (C : Ctx P m)
    (hK : 0 < K) (choice : ℕ) {depth : ℕ} {X Y : List ℕ} {N B last : ℕ} (h : St P X Y N)
    (h3 : 3 ∉ P) (ha : m % 2 = 1) (ha3 : ¬ 3 ∣ m)
    (hL : 0 < L) (hfloor : ∀ q ∈ P, q ∣ 2 ^ m + 1 → L ≤ q)
    (hc : chosen K choice L depth X Y N B last = true)
    (hall : ∀ p ∈ P, p ∉ X → last < p) : False := by
  rcases choice with _ | (_ | (_ | choice))
  · letI : Erdos1052EndpointPathMode := Erdos1052EndpointModeFilter.zeroMode
    exact Erdos1052EndpointNatDualContext.cutoff_sound C h hK h3 ha ha3 hL hfloor hc hall
  · letI : Erdos1052EndpointPathMode := Erdos1052EndpointModeFilter.oneMode
    exact Erdos1052EndpointNatDualContext.cutoff_sound C h hK h3 ha ha3 hL hfloor hc hall
  · letI : Erdos1052EndpointPathMode := Erdos1052EndpointModeFilter.oneMode
    exact Erdos1052EndpointNatDualContext.cutoff_sound C h hK h3 ha ha3 hL hfloor hc hall
  · letI : Erdos1052EndpointPathMode := Erdos1052EndpointModeFilter.zeroMode
    exact Erdos1052EndpointNatDualContext.cutoff_sound C h hK h3 ha ha3 hL hfloor hc hall

end Erdos1052EndpointNatDualFourShallow

#print axioms Erdos1052EndpointNatDualFourShallow.chosen_sound

namespace E7NatPrecisionProfilesV103
open Erdos1052EndpointChoiceRankChecker
def code : Code := (.node (.node (.node (.node (.leaf 12) (.node (.node (.node (.node (.leaf 24) (.node (.leaf 25) (.node (.node (.node (.node (.node (.node (.node (.leaf 31) (.leaf 39)) (.node (.leaf 61) (.leaf 65))) (.node (.node (.leaf 73) (.leaf 78)) (.node (.leaf 80) (.leaf 81)))) (.node (.node (.leaf 11) (.leaf 15)) (.node (.leaf 23) (.leaf 27)))) (.node (.node (.node (.leaf 66) (.leaf 7)) (.node (.leaf 86) (.leaf 90))) (.leaf 3))) (.leaf 33)) (.node (.node (.node (.leaf 46) (.leaf 48)) (.node (.leaf 54) (.node (.leaf 44) (.leaf 53)))) (.leaf 34))))) (.leaf 17)) (.leaf 13)) (.node (.node (.leaf 20) (.node (.leaf 21) (.node (.node (.node (.leaf 36) (.node (.leaf 40) (.node (.node (.leaf 70) (.node (.node (.leaf 82) (.leaf 89)) (.leaf 58))) (.leaf 45)))) (.leaf 29)) (.node (.leaf 26) (.node (.node (.leaf 38) (.node (.leaf 41) (.node (.node (.leaf 60) (.leaf 62)) (.leaf 49)))) (.node (.leaf 37) (.node (.leaf 42) (.node (.leaf 50) (.node (.leaf 52) (.leaf 57)))))))))) (.leaf 16)))) (.leaf 8)) (.node (.node (.node (.leaf 9) (.leaf 6)) (.leaf 5)) (.node (.node (.node (.node (.leaf 14) (.node (.leaf 18) (.node (.leaf 22) (.node (.leaf 28) (.node (.leaf 30) (.leaf 32)))))) (.leaf 10)) (.leaf 2)) (.leaf 1)))) (.node (.leaf 4) (.leaf 0)))
namespace complete32
def blocks : List ℕ := [37681779832186154477125456742402]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
set_option profiler true in
theorem checked64 : (check (Erdos1052EndpointNatDualFourShallow.chosen (2^64)) 4 64 code (2^81) 0 [] 64 (start blocks) [4111,991,383,257,103,73,43,37,31,19,13,11,7,5] [3,23,137,547] 4112).isSome = true := by decide +kernel
#print axioms E7NatPrecisionProfilesV103.complete32.checked64
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
set_option profiler true in
theorem checked32 : (check (Erdos1052EndpointNatDualFourShallow.chosen (2^32)) 4 64 code (2^81) 0 [] 64 (start blocks) [4111,991,383,257,103,73,43,37,31,19,13,11,7,5] [3,23,137,547] 4112).isSome = true := by decide +kernel
#print axioms E7NatPrecisionProfilesV103.complete32.checked32
end complete32
end E7NatPrecisionProfilesV103


/- Dependency-pruned copy of the accepted proof by @drdedge, PR #47471:
https://github.com/lefttosolve2/open-math-agents/pull/47471
Merged commit b25ad7c8942aec04466c5c6db2a004749c09a61b.
The copied theorem bodies and both 180/40-node certificates are unchanged.
Only unused dyadic-case declarations are omitted; finite-node resource options retain their accepted declaration scopes. The current parent import is
the canonical import of the original odd-exponent-seven target.
This extraction has not yet been checked under that parent by GitHub. -/

/- Optional layout variant of the credited extraction above: the 220 finite
node declarations are local have-bindings inside charge1_impossible and
charge2_impossible. Every original node type and proof body is retained;
the same resource limits now apply once around each complete charge proof.
No mathematical hypothesis, finite-check expression, or public theorem type
is changed. This variant requires a fresh remote kernel check. -/

namespace Erdos1052AcceptedSevenPrime

namespace SevenFrontier
open Finset

theorem sum_excess_product(L:Finset ℕ)(w:ℕ → ℚ)
    (hw:∀ q ∈ L,1 ≤ w q):
    (1 - ∑q ∈ L,(w q - 1))*(∏q ∈ L,w q)≤ 1:= by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L hq ih =>
    have hq1:= hw q(Finset.mem_insert_self q L)
    have hL(j)(hj:j∈L):= hw j(Finset.mem_insert_of_mem hj)
    have hS:0 ≤ ∑j∈L,(w j-1):= Finset.sum_nonneg(fun j hj => sub_nonneg.mpr(hL j hj))
    have hP:0 ≤ ∏j∈L,w j:= Finset.prod_nonneg(fun j hj => le_trans zero_le_one(hL j hj))
    have hD:= mul_nonneg(mul_nonneg(sub_nonneg.mpr hq1)
       (add_nonneg(sub_nonneg.mpr hq1)hS))hP
    rw[Finset.sum_insert hq,Finset.prod_insert hq]
    nlinarith only[ih hL,hD]

theorem gap_of_prod{L:Finset ℕ}{w:ℕ → ℚ}{x:ℚ}
    (hw:∀ q ∈ L,1 ≤ w q)(hx:0 ≤ x)
    (h:1 ≤ x*(∏q∈L,w q)):1-x ≤ ∑q∈L,(w q-1):= by
  let S:ℚ:= ∑q∈L,(w q-1)
  let Z:ℚ:= ∏q∈L,w q
  change 1-x ≤ S
  by_cases big:1 ≤ S
  · linarith
  have hs:0≤1-S:= by linarith
  have hz:(1-S)*Z≤1:= sum_excess_product L w hw
  have z:1-S ≤ x:= calc
    1-S =(1-S)*1:=(mul_one _).symm
    _ ≤(1-S)*(x*Z):= mul_le_mul_of_nonneg_left h hs
    _ = x*((1-S)*Z):= by ring
    _ ≤ x*1:= mul_le_mul_of_nonneg_left hz hx
    _ = x:= mul_one _
  linarith

theorem step_shape{y b:ℕ}{X:Finset ℕ}
    (px:∀ x∈X,x.Prime)(n2:2∉X)(n3:3∉X)(even:2∣y+1)
    (oddD:(y+1)/ 2^((y+1).factorization 2)∣ 3^b * ∏ x∈X,x):
    ∃ k j:ℕ,1≤k ∧ j≤b ∧
      y+1 = 2^k * 3^j * ∏ x∈X.filter(fun x => x∣y+1),x:= by
  classical
  let k:=(y+1).factorization 2
  let t:=(y+1)/2^k
  have split:y+1 = 2^k*t:=(Nat.ordProj_mul_ordCompl_eq_self(y+1)2).symm
  have kp:1≤k:=(Nat.prime_two.dvd_iff_one_le_factorization(Nat.succ_ne_zero _)).mp even
  obtain⟨d,e,hd,he,ht⟩:= exists_dvd_and_dvd_of_dvd_mul
    (show t ∣ 3^b * ∏x∈X,x from oddD)
  obtain⟨j,hj,rfl⟩:=(Nat.dvd_prime_pow Nat.prime_three).mp hd
  have eqy:y+1 = 2^k*3^j*e:= by rw[split,ht,mul_assoc]
  have sq:Squarefree(∏x∈X,x):= by
    refine Finset.squarefree_prod_of_pairwise_isCoprime(fun p hp q hq ne => ?_)
      (fun p hp =>(px p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp((Nat.coprime_primes(px p hp)(px q hq)).mpr ne)
  have free:Squarefree e:= sq.squarefree_of_dvd he
  have nx:(∏x∈X,x)≠0:= Finset.prod_ne_zero_iff.mpr(fun x hx =>(px x hx).ne_zero)
  have sub:= Nat.primeFactors_mono he nx
  rw[Nat.primeFactors_prod px]at sub
  have filt:X.filter(fun x => x∣y+1)= e.primeFactors:= by
    ext x
    constructor
    · intro hx
      obtain⟨hx,dy⟩:= mem_filter.mp hx
      have c2:=(Nat.coprime_primes(px x hx)Nat.prime_two).mpr(fun h => n2(h ▸ hx))
      have c3:=(Nat.coprime_primes(px x hx)Nat.prime_three).mpr(fun h => n3(h ▸ hx))
      rw[eqy]at dy
      exact Nat.mem_primeFactors.mpr⟨px x hx,
        ((c2.pow_right k).mul_right(c3.pow_right j)).dvd_of_dvd_mul_left dy,free.ne_zero⟩
    · intro hx
      refine mem_filter.mpr⟨sub hx,?_⟩
      rw[eqy]
      exact(Nat.dvd_of_mem_primeFactors hx).trans(dvd_mul_left _ _)
  refine⟨k,j,kp,hj,?_⟩
  rw[filt,Nat.prod_primeFactors_of_squarefree free]
  exact eqy

end SevenFrontier

namespace SevenFrontier
open Finset

def oddShift(y:ℕ):=(y+1)/2^((y+1).factorization 2)

theorem least_has_no_child{P:Finset ℕ}{y:ℕ}(pr:∀q∈P,q.Prime ∧ 3<q)
    (hy:y∈P)(least:∀q∈P,y≤q):∀q∈P,¬q∣y+1:= by
  intro q hq d
  have y2:y≠2:= by have:=(pr y hy).2;omega
  have q2:q≠2:= by have:=(pr q hq).2;omega
  have t:= OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
    (pr q hq).1 q2(pr y hy).1 y2 d
  have:= least q hq
  have:=(pr q hq).2
  omega

end SevenFrontier

namespace SevenFrontier
open Finset

set_option maxHeartbeats 1200000 in
private theorem sum_fourfold(f:ℕ → ℚ):∀(n:ℕ)(T:Finset ℕ)(x:ℚ),
    T.card=n → 0<x →(∀q∈T,x≤f q)→
    (∀q∈T,∀r∈T,q<r → 4*f q≤f r)→
    (∑q∈T,2/f q)≤ 8/(3*x):= by
  classical
  intro n
  induction n with
  | zero =>
    intro T x card hx _ _
    rw[Finset.card_eq_zero.mp card,Finset.sum_empty]
    positivity
  | succ n ih =>
    intro T x card hx lo step
    have ne:T.Nonempty:= Finset.card_pos.mp(by omega)
    obtain⟨q,hq,small⟩:∃q∈T,∀r∈T,q≤r:=
      ⟨T.min' ne,Finset.min'_mem T ne,fun r hr => Finset.min'_le T r hr⟩
    have fq:0<f q:= hx.trans_le(lo q hq)
    have rest:= ih(T.erase q)(4*f q)
      (by rw[Finset.card_erase_of_mem hq,card];rfl)(by positivity)
      (fun r hr => step q hq r(Finset.mem_of_mem_erase hr)
        (lt_of_le_of_ne(small r(Finset.mem_of_mem_erase hr))
          (Finset.ne_of_mem_erase hr).symm))
      (fun y hy z hz => step y(Finset.mem_of_mem_erase hy)z(Finset.mem_of_mem_erase hz))
    rw[← Finset.add_sum_erase T _ hq]
    calc
      2/f q +(∑r∈T.erase q,2/f r)≤ 2/f q+8/(3*(4*f q)):= add_le_add_right rest _
      _ = 8/(3*f q):= by field_simp[ne_of_gt fq]<;> ring
      _ ≤ 8/(3*x):= by
        rw[div_le_div_iff₀(by positivity:0<3*f q)(by positivity:0<3*x)]
        linarith[lo q hq]

theorem mersenne_excess_sum{M:Finset ℕ}{e:ℕ}(he:2≤e)
    (hm:∀ p∈M,∃ k:ℕ,e≤k ∧ k%2=1 ∧ p+1=2^k):
    (∑p∈M,2/((p:ℚ)-1))≤ 8/(3*((2:ℚ)^e-2)):= by
  have cap:4≤(2:ℕ)^e:= Nat.pow_le_pow_right(by decide:0<2)he
  have cap':(4:ℚ)≤(2:ℚ)^e:= by exact_mod_cast cap
  refine sum_fourfold(fun p:ℕ =>(p:ℚ)-1)M.card M((2:ℚ)^e-2)rfl(by linarith)?_ ?_
  · intro p hp
    obtain⟨k,hk,_,eq⟩:= hm p hp
    have h:(2:ℕ)^e≤p+1:= by rw[eq];exact Nat.pow_le_pow_right(by decide:0<2)hk
    have h':(2:ℚ)^e≤(p:ℚ)+1:= by exact_mod_cast h
    linarith
  · intro p hp r hr pr
    obtain⟨k,_,hk,eq⟩:= hm p hp
    obtain⟨j,_,hj,er⟩:= hm r hr
    have lt:k<j:= by
      by_contra! kj
      have zz:= Nat.pow_le_pow_right(by decide:0<2)kj
      omega
    have kj:k+2≤j:= by omega
    have jump:(4:ℕ)*(p+1)≤r+1:= calc
      4*(p+1)=(2:ℕ)^(k+2):= by rw[eq,pow_add];ring
      _ ≤ 2^j:= Nat.pow_le_pow_right(by decide:0<2)kj
      _ = r+1:= er.symm
    have z:(4:ℚ)*((p:ℚ)+1)≤(r:ℚ)+1:= by exact_mod_cast jump
    linarith

end SevenFrontier

namespace SevenFrontier
open Finset

/-- Any nonnegative set of endpoint prices and a price per unit of 3-adic
    valuation give an upper bound on the combined weight of the leaves. -/
theorem price_bound{S X:Finset ℕ}{c:ℕ}{rate:ℚ}
    {charge:ℕ → ℕ}{uses:ℕ → Finset ℕ}{weight price:ℕ → ℚ}
    (rate0:0≤rate)(price0:∀f∈X,0≤price f)
    (within:∀y∈S,uses y⊆X)
    (unique:∀f∈X,∀y∈S,∀z∈S,f∈uses y → f∈uses z → y=z)
    (total:(∑y∈S,charge y)≤ c)
    (localBound:∀y∈S,weight y ≤(charge y:ℚ)*rate+∑f∈uses y,price f):
    (∑y∈S,weight y)≤(c:ℚ)*rate+∑f∈X,price f:= by
  classical
  have rows(y)(hy:y∈S):(∑f∈uses y,price f)=
      ∑f∈X,if f∈uses y then price f else 0:= by
    rw[←Finset.sum_filter]
    congr 1
    ext f
    simp only[mem_filter]
    exact⟨fun h =>⟨within y hy h,h⟩,fun h => h.2⟩
  have cols(f)(hf:f∈X):(∑y∈S,if f∈uses y then price f else 0)≤ price f:= by
    rw[←Finset.sum_filter]
    have card:(S.filter(fun y => f∈uses y)).card ≤ 1:=
      Finset.card_le_one.mpr(fun y hy z hz =>
        unique f hf y(mem_filter.mp hy).1 z(mem_filter.mp hz).1
          (mem_filter.mp hy).2(mem_filter.mp hz).2)
    rw[Finset.sum_const,nsmul_eq_mul]
    exact(mul_le_mul_of_nonneg_right(by exact_mod_cast card)(price0 f hf)).trans_eq(one_mul _)
  have endpoints:(∑y∈S,∑f∈uses y,price f)≤ ∑f∈X,price f:= by
    simp_rw[Finset.sum_congr rfl rows,Finset.sum_comm(s:=S)(t:=X)]
    exact Finset.sum_le_sum cols
  have numeric:(∑y∈S,(charge y:ℚ))≤(c:ℚ):= by exact_mod_cast total
  calc
    (∑y∈S,weight y)≤ ∑y∈S,((charge y:ℚ)*rate+∑f∈uses y,price f):=
      Finset.sum_le_sum localBound
    _ ≤(c:ℚ)*rate+∑f∈X,price f:= by
      rw[Finset.sum_add_distrib,←Finset.sum_mul]
      exact add_le_add(mul_le_mul_of_nonneg_right numeric rate0)endpoints

end SevenFrontier

namespace SevenFrontier
open Finset

/-- The integer divisibility budget supplies the two packing constraints:
    total 3-adic charge and disjoint endpoint masks. -/
theorem allocation{S X:Finset ℕ}{c:ℕ}{u:ℕ → ℕ}
    (nonzero:∀q∈S,u q≠0)
    (prime:∀f∈X,f.Prime)(no3:3∉X)
    (mass:(∏q∈S,u q)∣ 3^c*(∏f∈X,f)):
    (∑q∈S,(u q).factorization 3)≤ c ∧
    ∀f∈X,∀q∈S,∀r∈S,f∣u q → f∣u r → q=r:= by
  classical
  have xNZ:(∏f∈X,f)≠ 0:= Finset.prod_ne_zero_iff.mpr(fun f hf =>(prime f hf).ne_zero)
  have uNZ:(∏q∈S,u q)≠ 0:= Finset.prod_ne_zero_iff.mpr nonzero
  have cNZ:(3:ℕ)^c ≠ 0:= by positivity
  have bounded:=(Nat.factorization_le_iff_dvd uNZ(Nat.mul_ne_zero cNZ xNZ)).mpr mass
  have cop3:¬3∣∏f∈X,f:= by
    intro d
    obtain⟨f,hf,df⟩:=(Nat.prime_three.prime.dvd_finsetProd_iff _).mp d
    have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three(prime f hf)).mp df
    exact no3(eq ▸ hf)
  constructor
  · have b:= bounded 3
    rw[Nat.factorization_prod_apply nonzero,Nat.factorization_mul cNZ xNZ,
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd cop3]at b
    simpa[Nat.factorization_pow,Nat.prime_three.factorization_self]using b
  · have sq:Squarefree(∏f∈X,f):= by
      refine Finset.squarefree_prod_of_pairwise_isCoprime(fun p hp q hq ne => ?_)
        (fun p hp =>(prime p hp).squarefree)
      exact Nat.coprime_iff_isRelPrime.mp((Nat.coprime_primes(prime p hp)(prime q hq)).mpr ne)
    intro f hf q hq r hr dq dr
    by_contra diff
    have sub:({q,r}:Finset ℕ)⊆S:= by simp[insert_subset_iff,hq,hr]
    have both:f*f ∣ ∏y∈S,u y:= by
      have d:= Finset.prod_dvd_prod_of_subset _ _ u sub
      rw[Finset.prod_pair diff]at d
      exact(Nat.mul_dvd_mul dq dr).trans d
    have c3:=((Nat.coprime_primes(prime f hf)Nat.prime_three).mpr(fun e=>no3(e ▸ hf))).pow_right c
    have repeatD:=(c3.mul_left c3).dvd_of_dvd_mul_left(both.trans mass)
    exact(Nat.squarefree_iff_prime_squarefree.mp sq f(prime f hf))repeatD

end SevenFrontier

namespace SevenSearch
def powMod(b e m:Nat):Nat:=
  if e = 0 then 1%m else
    let h:= powMod b(e/2)m
    let t:=(h*h)%m
    if e%2 == 1 then(t*b)%m else t
termination_by e

def possiblePrime(p:Nat):Bool:= Id.run do
  if p ≤ 1 then return false
  for t in[2,3,5,7,11,13,17,19,23,29,31]do
    if p%t == 0 then return p == t
  return[2,3,5,7,11].all(fun t => powMod t p p == t%p)


theorem powMod_correct(b e m:ℕ):powMod b e m = b^e % m:= by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw[powMod]
    split
    · rename_i h
      simp[h]
    · rename_i ne
      have small:e/2<e:= by omega
      rw[ih _ small]
      by_cases parity:e%2=1
      · simp only[parity,beq_self_eq_true,ite_true]
        have ex:e = e/2+e/2+1:= by omega
        conv_rhs => rw[ex,pow_succ,pow_add]
        simp only[Nat.mul_mod_mod,Nat.mod_mul_mod]
      · have ex:e=e/2+e/2:= by omega
        have eq:(e%2==1)=false:= by simpa using parity
        simp only[eq,Bool.false_eq_true,ite_false]
        conv_rhs => rw[ex,pow_add]
        simp only[Nat.mul_mod_mod,Nat.mod_mul_mod]

theorem fermat_necessary{p:ℕ}(hp:p.Prime)(b:ℕ):
    powMod b p p = b % p:= by
  letI:Fact p.Prime:=⟨hp⟩
  rw[powMod_correct]
  apply(ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact ZMod.pow_card _

set_option maxHeartbeats 1000000 in
theorem prime_passes{p:ℕ}(hp:p.Prime):possiblePrime p = true:= by
  have big:¬p≤1:= by have:= hp.two_le;omega
  have test(b:ℕ):(powMod b p p == b%p)=true:= by simp[fermat_necessary hp]
  have trial(t:ℕ)(ht:t.Prime)(d:p%t=0):(p==t)=true:= by
    have h:=(Nat.prime_dvd_prime_iff_eq ht hp).mp(Nat.dvd_of_mod_eq_zero d)
    simp[h]
  by_cases tiny:p≤31
  · interval_cases p <;> first | decide +kernel | norm_num at hp
  have nd(t:ℕ)(ht:t.Prime)(lt:t≤31):p%t≠0:= by
    intro dv
    have e:=(Nat.prime_dvd_prime_iff_eq ht hp).mp(Nat.dvd_of_mod_eq_zero dv)
    omega
  have v2:= nd 2(by norm_num)(by decide)
  have v3:= nd 3(by norm_num)(by decide)
  have v5:= nd 5(by norm_num)(by decide)
  have v7:= nd 7(by norm_num)(by decide)
  have v11:= nd 11(by norm_num)(by decide)
  have v13:= nd 13(by norm_num)(by decide)
  have v17:= nd 17(by norm_num)(by decide)
  have v19:= nd 19(by norm_num)(by decide)
  have v23:= nd 23(by norm_num)(by decide)
  have v29:= nd 29(by norm_num)(by decide)
  have v31:= nd 31(by norm_num)(by decide)
  simp[possiblePrime,big,List.forIn_cons,List.forIn_nil,test,v2,v3,v5,v7,v11,v13,v17,v19,v23,v29,v31]

end SevenSearch

namespace SevenFrontier
open Finset

/-- A non-Mersenne terminal spends either a unit of 3 or an endpoint. -/
theorem terminal_spends{y c:ℕ}{X:Finset ℕ}
    (px:∀f∈X,f.Prime)(nonM:¬∃ k:ℕ,y+1=2^k)
    (ledger:oddShift y ∣ 3^c*(∏f∈X,f)):
    1≤(oddShift y).factorization 3 ∨ ∃f∈X,f∣oddShift y:= by
  have nz:oddShift y≠0:= fun eq =>(Nat.not_dvd_ordCompl Nat.prime_two(Nat.succ_ne_zero y))
    (by change 2∣oddShift y;rw[eq];exact dvd_zero _)
  have ne:oddShift y≠1:= by
    intro eq
    apply nonM
    refine⟨(y+1).factorization 2,?_⟩
    have h:= Nat.ordProj_mul_ordCompl_eq_self(y+1)2
    change 2^((y+1).factorization 2)*oddShift y = y+1 at h
    simpa[eq]using h.symm
  let f:=(oddShift y).minFac
  have pf:= Nat.minFac_prime ne
  have fd:f∣oddShift y:= Nat.minFac_dvd _
  rcases pf.dvd_mul.mp(fd.trans ledger)with d|d
  · have eq:f=3:=(Nat.prime_dvd_prime_iff_eq pf Nat.prime_three).mp(pf.dvd_of_dvd_pow d)
    exact Or.inl(Nat.prime_three.factorization_pos_of_dvd nz(eq ▸ fd))
  · obtain⟨g,hg,dg⟩:=(pf.prime.dvd_finsetProd_iff _).mp d
    have eq:f=g:=(Nat.prime_dvd_prime_iff_eq pf(px g hg)).mp dg
    exact Or.inr⟨f,eq ▸ hg,fd⟩

end SevenFrontier

/-! The initial balance uses only the exponent of 3 and squarefreeness away from 2 and 3. -/
namespace SevenComponents
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

set_option maxHeartbeats 2000000 in
theorem stripped{n:ℕ}(perfect:Erdos1052.IsUnitaryPerfect n)
    (kernel:∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)(seven:n.factorization 3=7):
    let a:=padicValNat 2 n
    ∃P:Finset ℕ,(∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))∧
      (2^a+1)*256*(∏p∈P,(p+1))=2^(a+1)*243*(∏p∈P,p):= by
  classical
  dsimp only
  rw[←Nat.factorization_def n Nat.prime_two]
  let a:=n.factorization 2
  have nn:= perfect.2.ne'
  have simple:∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1:= by
    intro r hr r2 r3
    have p:= Nat.prime_of_mem_primeFactors hr
    have positive:= p.factorization_pos_of_dvd nn(Nat.dvd_of_mem_primeFactors hr)
    have less:¬2≤n.factorization r:= fun g => r3((kernel r).mp
      ⟨p,r2,(p.pow_dvd_iff_le_factorization nn).mpr g⟩)
    omega
  have h3:= Nat.mem_primeFactors.mpr⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos(p:=3)(n:=n)(by omega),nn⟩
  let Q:=(n.primeFactors.erase 2).filter(fun r => ¬r∈({3}:Finset ℕ))
  obtain⟨hp,E⟩:= kernel_balance_one perfect h3(by decide)simple
  rw[seven]at E
  change(2^a+1)*(1+3^7)*(∏p∈Q,(p+1))=2^(a+1)*3^7*∏p∈Q,p at E
  have F:= facts hp(prime_dvd_three_pow(e:=7))E
  have down{p q:ℕ}(pP:p∈Q)(pq:q.Prime)(n2:q≠2)(n3:q≠3)(d:q∣p+1):q∈Q:=
    F.1 q pq n2(by simpa using n3)p pP d
  have p547:547∈Q:= F.2.2.2.2.2.2.1 547(by norm_num)(by decide)(by decide)(by decide)
  have p137:= down(q:=137)p547(by norm_num)(by decide)(by decide)(by decide)
  have p23:= down(q:=23)p137(by norm_num)(by decide)(by decide)(by decide)
  let I:Finset ℕ:={23,137,547}
  let P:= Q \ I
  have sub:I ⊆ Q:= by simp[I,insert_subset_iff,p547,p137,p23]
  have balance:(2^a+1)*256*(∏q∈P,(q+1))= 2^(a+1)*243*∏q∈P,q:= by
    rw[←prod_sdiff(f:=fun p:ℕ => p+1)sub,←prod_sdiff(f:=fun p:ℕ => p)sub]at E
    change(2^a+1)*(1+3^7)*((∏q∈P,(q+1))*(∏q∈I,(q+1)))=
      2^(a+1)*3^7*((∏q∈P,q)*(∏q∈I,q))at E
    have va:(∏q∈I,(q+1))=1814976:= by decide +kernel
    have vb:(∏q∈I,q)=1723597:= by decide +kernel
    rw[va,vb]at E
    apply Nat.eq_of_mul_eq_mul_left(n:=15512373)(by decide)
    linear_combination E
  refine⟨P,?_,balance⟩
  intro p h
  obtain⟨hQ,hI⟩:= mem_sdiff.mp h
  have pr:= hp p hQ
  have pg:= pr.1.two_le
  have p3:p≠3:= by simpa using(mem_filter.mp hQ).2
  exact⟨pr.1,by omega,hI⟩

end SevenComponents

/-! Partition the prime successors according to two factors of the external source. -/
namespace SevenComponents
open Finset

theorem partition_source(P:Finset ℕ)(F G M:ℕ)
    (pr:∀p∈P,p.Prime ∧ 3<p)
    (eq:F*G*(∏p∈P,(p+1))=M*(∏p∈P,p)):
    ∃ L R:Finset ℕ,Disjoint L R ∧ L∪R=P ∧ ∃ C D:ℕ,C*D=M ∧
      F*(∏p∈L,(p+1))=C*(∏p∈L,p)∧ G*(∏p∈R,(p+1))=D*(∏p∈R,p):= by
  classical
  induction P using Finset.strongInduction generalizing F G with
  | H P ih =>
    by_cases ne:P.Nonempty
    · let p:= P.max' ne
      have pm:p∈P:= P.max'_mem _
      have prime:=(pr p pm).1
      have positive:= prime.pos
      have last(q)(hq:q∈P):= P.le_max' q hq
      have ndiv(q)(hq:q∈P):¬p∣q+1:= by
        intro d
        have le:= Nat.le_of_dvd(Nat.succ_pos q)d
        have lq:= last q hq
        by_cases same:p=q
        · subst q
          have un:=(Nat.dvd_add_right(dvd_refl p)).mp d
          exact prime.not_dvd_one un
        · have qp:q+1=p:= by omega
          have po:= prime.odd_of_ne_two(by have:=(pr p pm).2;omega)
          have qo:=(pr q hq).1.odd_of_ne_two(by have:=(pr q hq).2;omega)
          obtain⟨_,py⟩:= po
          obtain⟨_,qy⟩:= qo
          omega
      have rhs:p∣M*(∏q∈P,q):=(dvd_prod_of_mem(fun q:ℕ=>q)pm).trans(dvd_mul_left _ _)
      rw[←eq]at rhs
      have fg:p∣F ∨ p∣G:= by
        rcases prime.dvd_mul.mp rhs with h|h
        · exact prime.dvd_mul.mp h
        · obtain⟨q,hq,d⟩:=(prime.prime.dvd_finsetProd_iff _).mp h
          exact(ndiv q hq d).elim
      let T:= P.erase p
      have smaller:T ⊂ P:= erase_ssubset pm
      have sub(q)(hq:q∈T):= pr q(mem_of_mem_erase hq)
      rw[←mul_prod_erase P(fun q:ℕ=>q+1)pm,←mul_prod_erase P(fun q:ℕ=>q)pm]at eq
      rcases fg with⟨f,hf⟩|⟨g,hg⟩
      · have next:(f*(p+1))*G*(∏q∈T,(q+1))=M*(∏q∈T,q):= by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp[T]
          rw[hf]at eq
          linear_combination eq
        obtain⟨L,R,dis,un,C,D,cd,left,right⟩:= ih T smaller(f*(p+1))G sub next
        have outside:p∉L∪R:= by rw[un];exact notMem_erase _ _
        have l:p∉L:= fun h=>outside(mem_union_left _ h)
        have r:p∉R:= fun h=>outside(mem_union_right _ h)
        refine⟨insert p L,R,Finset.disjoint_insert_left.mpr⟨r,dis⟩,?_,C,D,cd,?_,right⟩
        · rw[insert_union,un,insert_erase pm]
        · rw[prod_insert l,prod_insert l,hf]
          linear_combination p*left
      · have next:F*(g*(p+1))*(∏q∈T,(q+1))=M*(∏q∈T,q):= by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp[T]
          rw[hg]at eq
          linear_combination eq
        obtain⟨L,R,dis,un,C,D,cd,left,right⟩:= ih T smaller F(g*(p+1))sub next
        have outside:p∉L∪R:= by rw[un];exact notMem_erase _ _
        have l:p∉L:= fun h=>outside(mem_union_left _ h)
        have r:p∉R:= fun h=>outside(mem_union_right _ h)
        refine⟨L,insert p R,Finset.disjoint_insert_right.mpr⟨l,dis⟩,?_,C,D,cd,left,?_⟩
        · rw[union_insert,un,insert_erase pm]
        · rw[prod_insert r,prod_insert r,hg]
          linear_combination p*right
    · have empty:= Finset.not_nonempty_iff_eq_empty.mp ne
      subst P
      exact⟨∅,∅,by simp,by simp,F,G,by simpa using eq,by simp,by simp⟩

end SevenComponents

/-! Charge and successor bounds for a component of an arbitrary external source. -/
namespace SevenComponents
open Finset SevenFrontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem comp_budget{F m c D:ℕ}{P X T:Finset ℕ}
    (pr:∀q∈P,q.Prime ∧ 3<q)
    (E:F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (sub:T⊆P)(term:∀y∈T,∀q∈P,¬q∣y+1):(∏y∈T,oddShift y)∣3^c*(∏f∈X,f):= by
  let v:= ∏y∈T,oddShift y
  have divshift(y:ℕ):oddShift y ∣ y+1:= Nat.ordCompl_dvd _ _
  have h:v ∣ ∏q∈P,(q+1):=
    (Finset.prod_dvd_prod_of_dvd oddShift(fun q => q+1)(fun i _ => divshift i)).trans
      (Finset.prod_dvd_prod_of_subset _ _(fun q => q+1)sub)
  have d:= h.trans(dvd_mul_left(∏q∈P,(q+1))(F*D))
  rw[E]at d
  have cop2:v.Coprime 2:= by
    apply Nat.coprime_prod_left_iff.mpr
    intro y _
    exact((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (Nat.not_dvd_ordCompl Nat.prime_two(Nat.succ_ne_zero y))).symm
  have copq(q)(hq:q∈P):v.Coprime q:= by
    apply Nat.coprime_prod_left_iff.mpr
    intro y hy
    exact(((pr q hq).1.coprime_iff_not_dvd).mpr
      (fun d=>term y hy q hq(d.trans(divshift y)))).symm
  exact(cop2.pow_right m).dvd_of_dvd_mul_left((Nat.coprime_prod_right_iff.mpr copq).dvd_of_dvd_mul_right d)

theorem component_step{F m c D p k j:ℕ}{P X U:Finset ℕ}
    (hp:p∈P)(newp:p∉X)(sub:U⊆X)(budget:j≤c)
    (pos:∀q∈X,0<q)(shape:p+1=2^k*3^j*(∏q∈U,q))
    (E:F*D*(∏q∈P,(q+1))= 2^m*(3^c*(∏f∈X,f))*(∏q∈P,q)):
    let X':= insert p(X \ U)
    F*(D*2^k)*(∏q∈P.erase p,(q+1))=
      2^m*(3^(c-j)*(∏f∈X',f))*(∏q∈P.erase p,q):= by
  classical
  intro X'
  have fresh:p∉X \ U:= fun h => newp(Finset.mem_sdiff.mp h).1
  have prodX:(∏f∈X',f)=p*∏f∈X \ U,f:= Finset.prod_insert fresh
  have expo:3^c = 3^j*3^(c-j):= by
    rw[←pow_add];congr 1;omega
  rw[←Finset.mul_prod_erase P(fun q=>q+1)hp,←Finset.mul_prod_erase P(fun q=>q)hp,
      shape,expo,←Finset.prod_sdiff(f:=fun q=>q)sub]at E
  have denpos:0 < 3^j *(∏q∈U,q):= Nat.mul_pos(by positivity)
    (Finset.prod_pos(fun q h => pos q(sub h)))
  rw[prodX]
  apply Nat.eq_of_mul_eq_mul_left denpos
  linear_combination E

theorem component_coordinates{F m c D y H:ℕ}{P X:Finset ℕ}
    (pr:∀q∈P,q.Prime ∧ 3<q)(px:∀f∈X,f.Prime)(x2:2∉X)(x3:3∉X)
    (balance:F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (hy:y∈P)(terminal:∀q∈P,¬q∣y+1)(small:y≤H):
    let j:=(oddShift y).factorization 3
    let U:= X.filter(fun f=>f∣oddShift y)
    ∃ k:ℕ,1≤k ∧ k≤(H+1).log2 ∧ j≤c ∧ U∈X.powerset ∧
      y+1=2^k*3^j*(∏f∈U,f):= by
  classical
  dsimp only
  have sub:({y}:Finset ℕ)⊆P:= singleton_subset_iff.mpr hy
  have mass:= comp_budget pr balance sub(fun q hq =>(mem_singleton.mp hq)▸ terminal)
  have rd:oddShift y ∣ 3^c*(∏f∈X,f):= by simpa using mass
  have op:=(pr y hy).1.odd_of_ne_two(by have:=(pr y hy).2;omega)
  have even:2∣y+1:= by obtain⟨t,ht⟩:= op;omega
  obtain⟨k,j,kpos,jbound,shape⟩:= step_shape px x2 x3 even rd
  let U:= X.filter(fun f=>f∣y+1)
  have form:y+1=2^k*(3^j*(∏f∈U,f)):= by simpa[U,mul_assoc]using shape
  have noPower(t)(ht:t.Prime)(missing:t∉X):¬t∣∏f∈U,f:= by
    intro d
    obtain⟨f,hf,df⟩:=(ht.prime.dvd_finsetProd_iff _).mp d
    have fx:=(mem_filter.mp hf).1
    exact missing(((Nat.prime_dvd_prime_iff_eq ht(px f fx)).mp df)▸ fx)
  have odd:¬2∣3^j*(∏f∈U,f):= fun d =>(Nat.prime_two.dvd_mul.mp d).elim
    (fun h =>(by decide:¬2∣3)(Nat.prime_two.dvd_of_dvd_pow h))(noPower 2 Nat.prime_two x2)
  have om:oddShift y = 3^j*(∏f∈U,f):= by
    unfold oddShift
    rw[form]
    exact Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two odd
  have unz:(∏f∈U,f)≠0:= prod_ne_zero_iff.mpr(fun f hf =>(px f(mem_filter.mp hf).1).ne_zero)
  have jm:(oddShift y).factorization 3=j:= by
    rw[om,Nat.factorization_mul(by positivity)unz,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd(noPower 3 Nat.prime_three x3)]
    simp[Nat.factorization_pow,Nat.prime_three.factorization_self]
  have um:X.filter(fun f=>f∣oddShift y)= U:= by
    ext f
    simp only[U,mem_filter]
    constructor
    · rintro⟨fx,fd⟩
      exact⟨fx,fd.trans(Nat.ordCompl_dvd _ _)⟩
    · rintro⟨fx,fd⟩
      have cp:f.Coprime 2:=(Nat.coprime_primes(px f fx)Nat.prime_two).mpr(fun e=>x2(e ▸ fx))
      rw[form]at fd
      exact⟨fx,om ▸(cp.pow_right k).dvd_of_dvd_mul_left fd⟩
  have posR:0<3^j*(∏f∈U,f):= Nat.mul_pos(by positivity)(Nat.pos_of_ne_zero unz)
  have l:2^k≤H+1:=(Nat.le_mul_of_pos_right _ posR).trans(form ▸(by omega:y+1≤H+1))
  rw[jm,um]
  exact⟨k,kpos,(Nat.le_log2(by omega)).mpr l,jbound,mem_powerset.mpr(filter_subset _ _),
    by simpa[mul_assoc]using form⟩

theorem component_price{F m c D lo H y:ℕ}{P X:Finset ℕ}
    {rate cut:ℚ}{price:ℕ→ℚ}
    (pr:∀q∈P,q.Prime ∧ 3<q)(px:∀f∈X,f.Prime)(x2:2∉X)(x3:3∉X)
    (balance:F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (cut0:0≤cut)(cr:cut≤rate)(cp:∀f∈X,cut≤price f)
    (tail:∀q:ℕ,H<q → 2/((q:ℚ)-1)≤cut)
    (finite:∀ k:Fin((H+1).log2+1),∀j:Fin(c+1),∀U∈X.powerset,
      let q:= 2^(k:ℕ)*3^(j:ℕ)*(∏f∈U,f)-1
      1≤(k:ℕ)→ lo≤q → q≤H → q.Prime →(j:ℕ)≠0 ∨ U.Nonempty →
        2/((q:ℚ)-1)≤(j.val:ℚ)*rate + ∑f∈U,price f)
    (hy:y∈P)(terminal:∀q∈P,¬q∣y+1)
    (nonM:¬∃k:ℕ,y+1=2^k)(floorY:lo≤y):
    2/((y:ℚ)-1)≤((oddShift y).factorization 3:ℚ)*rate +
      ∑f∈X.filter(fun f=>f∣oddShift y),price f:= by
  classical
  let U:= X.filter(fun f=>f∣oddShift y)
  let j:=(oddShift y).factorization 3
  have st:({y}:Finset ℕ)⊆P:= singleton_subset_iff.mpr hy
  have ledger:= comp_budget pr balance st(fun q hq =>(mem_singleton.mp hq)▸ terminal)
  have used:= terminal_spends px nonM(by simpa using ledger)
  by_cases small:y≤H
  · obtain⟨k,kg,kH,jc,us,sh⟩:= component_coordinates pr px x2 x3 balance hy terminal small
    have z:2^k*3^j*(∏f∈U,f)-1=y:= by change y+1=2^k*3^j*(∏f∈U,f)at sh;omega
    have check:= finite⟨k,by omega⟩⟨j,Nat.lt_succ_of_le jc⟩U us
    dsimp only at check
    rw[z]at check
    apply check kg floorY small(pr y hy).1
    rcases used with h|⟨f,hf,d⟩
    · exact Or.inl(Nat.ne_of_gt h)
    · exact Or.inr⟨f,mem_filter.mpr⟨hf,d⟩⟩
  · have r0:= cut0.trans cr
    have prices(f)(hf:f∈U):0≤price f:= cut0.trans(cp f(mem_filter.mp hf).1)
    have sum0:0≤∑f∈U,price f:= sum_nonneg prices
    apply(tail y(by omega)).trans
    rcases used with h|⟨f,hf,df⟩
    · have hj:(1:ℚ)≤(j:ℚ):= by exact_mod_cast h
      have large:= mul_le_mul_of_nonneg_right hj r0
      change cut ≤(j:ℚ)*rate+∑f∈U,price f
      linarith
    · have hfU:f∈U:= mem_filter.mpr⟨hf,df⟩
      have large:= Finset.single_le_sum prices hfU
      have jpos:0≤(j:ℚ)*rate:= mul_nonneg(by positivity)r0
      change cut ≤(j:ℚ)*rate+∑f∈U,price f
      linarith[cp f hf]

theorem component_gap{F m D c:ℕ}{P X:Finset ℕ}
    (pr:∀q∈P,q.Prime ∧ 3<q)(px:∀f∈X,f.Prime)
    (apart:∀q∈P,q∉X)
    (E:F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (closeF:(F:ℚ)≤(1+2/(2:ℚ)^100)*(2:ℚ)^m)
    (below:(D:ℚ)/(3^c*(∏f∈X,f):ℕ)≤ 1):
    ∃ L:Finset ℕ,L⊆P ∧(∀q∈L,∀r∈P,¬r∣q+1)∧
      1-(D:ℚ)/(3^c*(∏f∈X,f):ℕ)-2/(2:ℚ)^100 ≤ ∑q∈L,2/((q:ℚ)-1):= by
  let K:= 3^c*(∏f∈X,f)
  let N:= insert 2(insert 3 X)
  have kn:0<K:= Nat.mul_pos(by positivity)(prod_pos fun f hf=>(px f hf).pos)
  have kq:(0:ℚ)<K:= by exact_mod_cast kn
  have pw:(0:ℚ)<(2:ℚ)^m:= by positivity
  have pp(q)(hq:q∈P):q.Prime ∧ q≠2:=⟨(pr q hq).1,by have:=(pr q hq).2;omega⟩
  have kpr(p:ℕ)(hp:p.Prime)(dvd:p∣2^m*K):p∈N:= by
    rcases hp.dvd_mul.mp dvd with d|d
    · exact mem_insert.mpr(Or.inl((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp(hp.dvd_of_dvd_pow d)))
    apply mem_insert_of_mem
    rcases hp.dvd_mul.mp d with d|d
    · exact mem_insert.mpr(Or.inl((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp(hp.dvd_of_dvd_pow d)))
    · obtain⟨f,hf,df⟩:=(hp.prime.dvd_finsetProd_iff _).mp d
      exact mem_insert_of_mem(((Nat.prime_dvd_prime_iff_eq hp(px f hf)).mp df)▸ hf)
  have doubling:(2^0+1)*(F*D)*(∏q∈P,(q+1))=2^(0+1)*(2^m*K)*(∏q∈P,q):= by
    change F*D*(∏q∈P,(q+1))=2^m*K*(∏q∈P,q)at E
    simpa[mul_assoc]using congrArg(fun t:ℕ=>2*t)E
  let weight:= fun q:ℕ=>((q:ℚ)+1)/((q:ℚ)-1)
  obtain⟨L,lp,leaf,lower⟩:= master_gen(m:=0)pp kpr(Nat.mul_pos(by positivity)kn)doubling weight
    (fun q hq=>⟨one_add_le_B(pr q hq).1.two_le,le_rfl⟩)(fun _ _ _ _ _ _ bad=>(bad rfl).elim)
  refine⟨L,lp,?_,?_⟩
  · intro q hq r hr d
    have rh:= leaf q hq r(pp r hr).1(pp r hr).2 d
    rcases mem_insert.mp rh with e|h
    · exact(pp r hr).2 e
    · rcases mem_insert.mp h with e|h
      · have:=(pr r hr).2;omega
      · exact apart r hr h
  have hw q(hq:q∈L):1 ≤ weight q:= by
    have v:= one_add_le_B(pr q(lp hq)).1.two_le
    dsimp[weight];linarith[show 0≤1/(q:ℚ)by positivity]
  let x:=((F:ℚ)*D)/((2:ℚ)^m*K)
  have xx:0≤x:= by dsimp[x];positivity
  have chain:1 ≤ x*(∏q∈L,weight q):= by
    push_cast at lower
    norm_num at lower
    dsimp[x];linarith only[lower]
  have sumB:= gap_of_prod hw xx chain
  have rate:x ≤(D:ℚ)/K+2/(2:ℚ)^100:= by
    change(D:ℚ)/K ≤ 1 at below
    have err:= mul_le_mul_of_nonneg_left below(by norm_num:0≤2/(2:ℚ)^100)
    have fbound:=(div_le_iff₀ pw).mpr closeF
    calc x =((F:ℚ)/(2:ℚ)^m)*((D:ℚ)/K):= by dsimp[x];ring
         _ ≤(1+2/(2:ℚ)^100)*((D:ℚ)/K):= mul_le_mul_of_nonneg_right fbound(by positivity)
         _ ≤ _:= by linarith only[err]
  have sumEq:(∑q∈L,(weight q-1))= ∑q∈L,2/((q:ℚ)-1):= by
    apply sum_congr rfl
    intro q hq
    have gt:(3:ℚ)<q:= by exact_mod_cast(pr q(lp hq)).2
    dsimp[weight];field_simp[show(q:ℚ)-1≠0 by linarith];ring
  rw[sumEq]at sumB
  change 1-(D:ℚ)/K-2/(2:ℚ)^100≤_
  linarith

end SevenComponents

/-! A finite certificate for components with a prescribed supply of threes. -/
namespace SevenComponents
open Finset SevenFrontier

structure Key where
  b:ℕ
  c:ℕ
  D:ℕ
  X:Finset ℕ
  deriving DecidableEq

structure Realizes(t:Key)where
  F:ℕ
  m:ℕ
  P:Finset ℕ
  source_pos:0<F
  lo:(2:ℚ)^m ≤(1+1/(2:ℚ)^100)*F
  hi:(F:ℚ)≤(1+2/(2:ℚ)^100)*(2:ℚ)^m
  pr:∀q∈P,q.Prime ∧ 3<q ∧ t.b<q ∧ q∉({23,137,547}:Finset ℕ)
  ends:∀f∈t.X,f.Prime ∧ 3<f ∧ f≤t.b
  balance:F*t.D*(∏q∈P,(q+1))=2^m*(3^t.c*(∏f∈t.X,f))*(∏q∈P,q)

abbrev Impossible(t:Key):= Realizes t → False
def shape(k j:ℕ)(U:Finset ℕ):= 2^k*3^j*(∏f∈U,f)-1
def child(t:Key)(k j:ℕ)(U:Finset ℕ):Key:=
  let y:=shape k j U
  ⟨y,t.c-j,t.D*2^k,insert y(t.X \ U)⟩

def sameKey(s t:Key):Bool:=
  s.b == t.b && s.c == t.c && s.D == t.D && decide(s.X=t.X)

theorem sameKey_iff{s t:Key}:sameKey s t=true ↔ s=t:= by
  cases s;cases t
  simp[sameKey,and_assoc]

theorem abundant(t:Key)(num:(1+1/(2:ℚ)^100)*(3^t.c*(∏f∈t.X,f):ℕ)<t.D):Impossible t:= by
  intro r
  let K:=3^t.c*(∏f∈t.X,f)
  have pp:0<∏q∈r.P,q:= prod_pos(fun q h=>(r.pr q h).1.pos)
  have lifts:(∏q∈r.P,q)≤∏q∈r.P,(q+1):= prod_le_prod'(fun _ _ => Nat.le_succ _)
  have h:r.F*t.D≤2^r.m*K:= Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ lifts).trans_eq r.balance)pp
  have hq:(r.F:ℚ)*t.D≤(2:ℚ)^r.m*K:= by exact_mod_cast h
  have upper:= mul_le_mul_of_nonneg_right r.lo(show(0:ℚ)≤K by positivity)
  have pos:(0:ℚ)<r.F:= by exact_mod_cast r.source_pos
  change(1+1/(2:ℚ)^100)*(K:ℚ)<t.D at num
  nlinarith only[hq,upper,mul_pos pos(sub_pos.mpr num)]

structure Data where
  z:ℕ
  H:ℕ
  e:ℕ
  rate:ℚ
  cost:ℕ→ℚ

def PriceOK(t:Key)(h:Data):Prop:=
  2≤h.H ∧ 2≤h.e ∧(t.D:ℚ)/(3^t.c*(∏f∈t.X,f):ℕ)≤1 ∧
  2/((h.H:ℚ)-1)≤h.rate ∧(∀f∈t.X,2/((h.H:ℚ)-1)≤h.cost f)∧
  (∀k:Fin h.e,let q:=2^k.val-1;q<h.z ∨ q∈({23,137,547}:Finset ℕ)∨ SevenSearch.possiblePrime q=false)∧
  8/(3*((2:ℚ)^h.e-2))+((t.c:ℚ)*h.rate+∑f∈t.X,h.cost f)<
   1-(t.D:ℚ)/(3^t.c*(∏f∈t.X,f):ℕ)-2/(2:ℚ)^100

def Table(t:Key)(h:Data):Prop:=
  ∀k:Fin((h.H+1).log2+1),∀j:Fin(t.c+1),∀U∈t.X.powerset,
    let q:=shape k j U
    1≤k.val → h.z≤q → q≤h.H → j.val≠0 ∨ U.Nonempty →
    (2/((q:ℚ)-1)≤(j.val:ℚ)*h.rate+∑f∈U,h.cost f)∨ SevenSearch.possiblePrime q=false

def Edges(t:Key)(z:ℕ)(kids:List Key):Prop:=
  ∀k:Fin((z+1).log2+1),∀j:Fin(t.c+1),∀U∈t.X.powerset,
    let y:=shape k j U
    1≤k.val → t.b<y → y<z → y∉({23,137,547}:Finset ℕ)→
    kids.any(sameKey(child t k j U))=true ∨ SevenSearch.possiblePrime y=false

set_option synthInstance.maxSize 1024 in
instance(t:Key)(h:Data):Decidable(PriceOK t h):= by unfold PriceOK;infer_instance
instance(t:Key)(h:Data):Decidable(Table t h):= by unfold Table;infer_instance
instance(t:Key)(z:ℕ)(xs:List Key):Decidable(Edges t z xs):= by unfold Edges;infer_instance

theorem price_cut{t:Key}{h:Data}(ok:PriceOK t h)(table:Table t h)
    (r:Realizes t)(allBig:∀q∈r.P,h.z≤q):False:= by
  classical
  obtain⟨Hmin,he,below,cr,cp,mt,close⟩:=ok
  have pr(q)(hq:q∈r.P):= And.intro(r.pr q hq).1(r.pr q hq).2.1
  have px(f)(hf:f∈t.X):=(r.ends f hf).1
  have x2:2∉t.X:= fun h=>(by decide:¬3<2)(r.ends 2 h).2.1
  have x3:3∉t.X:= fun h=>(lt_irrefl _)(r.ends 3 h).2.1
  have apart(q)(hq:q∈r.P)(xin:q∈t.X):=(Nat.not_le_of_lt(r.pr q hq).2.2.1)(r.ends q xin).2.2
  obtain⟨L,sub,term,gap⟩:= component_gap pr px apart r.balance r.hi below
  have pos:0<(h.H:ℚ)-1:= by
    have:(2:ℚ)≤h.H:= by exact_mod_cast Hmin
    linarith
  have cb:0≤2/((h.H:ℚ)-1):= by positivity
  have cover(y)(hy:y∈r.P)(trm:∀q∈r.P,¬q∣y+1)(nm:¬∃k:ℕ,y+1=2^k):
      2/((y:ℚ)-1)≤((oddShift y).factorization 3:ℚ)*h.rate+∑f∈t.X.filter(fun f=>f∣oddShift y),h.cost f:= by
    apply component_price(H:=h.H)pr px x2 x3 r.balance cb cr cp _ _ hy trm nm(allBig y hy)
    · intro q hq
      have qt:(h.H:ℚ)<q:= by exact_mod_cast hq
      rw[div_le_div_iff₀(by linarith:0<(q:ℚ)-1)pos];linarith
    · intro k j U hu
      dsimp only
      intro kp lo hi prime used
      rcases table k j U hu kp lo hi used with good|bad
      · exact good
      · exact False.elim(Bool.noConfusion(bad.symm.trans(SevenSearch.prime_passes prime)))
  have expFloor(q)(hq:q∈r.P)(k:ℕ)(eq:q+1=2^k):h.e≤k:= by
    by_contra! less
    have test:= mt⟨k,less⟩
    dsimp only at test
    rw[show 2^k-1=q by omega]at test
    rcases test with a|a|a
    · exact(Nat.not_lt_of_ge(allBig q hq))a
    · exact(r.pr q hq).2.2.2 a
    · exact Bool.noConfusion(a.symm.trans(SevenSearch.prime_passes(pr q hq).1))
  let M:= L.filter(fun q=>∃k:ℕ,q+1=2^k)
  let T:= L.filter(fun q=>¬∃k:ℕ,q+1=2^k)
  have ot(q)(hq:q∈T):=(mem_filter.mp hq:q∈L ∧ ¬∃ k:ℕ,q+1=2^k)
  have tsub:T⊆r.P:= fun q hq=>sub(ot q hq).1
  have nz(q)(_:q∈T):oddShift q≠0:= fun z =>
    (Nat.not_dvd_ordCompl Nat.prime_two(Nat.succ_ne_zero q))(by change 2∣oddShift q;rw[z];exact dvd_zero _)
  obtain⟨charge,one⟩:= allocation nz px x3(comp_budget pr r.balance tsub(fun y hy=>term y(ot y hy).1))
  let W:= fun q:ℕ=>2/((q:ℚ)-1)
  have tB:(∑q∈T,W q)≤(t.c:ℚ)*h.rate+∑f∈t.X,h.cost f:= by
    apply price_bound(cb.trans cr)(fun f hf=>cb.trans(cp f hf))(fun q _=>filter_subset _ t.X)
      (fun f hf q hq s hs dq ds=>one f hf q hq s hs(mem_filter.mp dq).2(mem_filter.mp ds).2)charge
    intro q hq
    exact cover q(tsub hq)(term q(ot q hq).1)(ot q hq).2
  have mB:(∑q∈M,W q)≤ 8/(3*((2:ℚ)^h.e-2)):= by
    apply mersenne_excess_sum he
    intro q hq
    obtain⟨qo,k,eq⟩:= mem_filter.mp hq
    have qP:= sub qo
    have qp:=(pr q qP).1
    have big:=(pr q qP).2
    have primeK:=(Nat.prime_of_pow_sub_one_prime(a:=2)(n:=k)
      (by rintro rfl;norm_num at eq;omega)(by convert qp using 1;omega)).2
    have nk2:k≠2:= by rintro rfl;norm_num at eq;omega
    exact⟨k,expFloor q qP k eq,primeK.mod_two_eq_one_iff_ne_two.mpr nk2,eq⟩
  have split:(∑q∈M,W q)+(∑q∈T,W q)= ∑q∈L,W q:= sum_filter_add_sum_filter_not _ _ _
  change _ ≤ ∑q∈L,W q at gap
  linarith only[gap,close,split,tB,mB]

theorem certify{t:Key}{h:Data}{kids:List Key}
    (ok:PriceOK t h)(tab:Table t h)(edges:Edges t h.z kids)
    (children:∀k∈kids,Impossible k):Impossible t:= by
  intro r
  by_cases big:∀q∈r.P,h.z≤q
  · exact price_cut ok tab r big
  push_neg at big
  obtain⟨q,hq,smallq⟩:=big
  let p:=r.P.min'⟨q,hq⟩
  have pm:p∈r.P:= r.P.min'_mem _
  have least(v)(hv:v∈r.P):p≤v:= r.P.min'_le v hv
  have small:=(least q hq).trans_lt smallq
  have pr(v)(hv:v∈r.P):= And.intro(r.pr v hv).1(r.pr v hv).2.1
  have px(f)(hf:f∈t.X):=(r.ends f hf).1
  have x2:2∉t.X:= fun h=>(by decide:¬3<2)(r.ends 2 h).2.1
  have x3:3∉t.X:= fun h=>(lt_irrefl _)(r.ends 3 h).2.1
  obtain⟨k,kp,kz,jc,us,sh⟩:= component_coordinates pr px x2 x3 r.balance pm
    (least_has_no_child pr pm least)(Nat.le_of_lt small)
  let U:=t.X.filter(fun f=>f∣oddShift p)
  let j:=(oddShift p).factorization 3
  have y:shape k j U=p:= by unfold shape;change p+1=2^k*3^j*(∏f∈U,f)at sh;rw[←sh];omega
  obtain good|bad:= edges⟨k,Nat.lt_succ_of_le kz⟩⟨j,Nat.lt_succ_of_le jc⟩U us kp
    (y ▸(r.pr p pm).2.2.1)(y ▸ small)(y ▸(r.pr p pm).2.2.2)
  · obtain⟨v,hv,qv⟩:=List.any_eq_true.mp good
    have member:child t k j U∈kids:=(sameKey_iff.mp qv)▸ hv
    apply children _ member
    change Realizes⟨shape k j U,t.c-j,t.D*2^k,insert(shape k j U)(t.X \ U)⟩
    rw[y]
    have gt:=(r.pr p pm).2.2.1
    have fresh:p∉t.X:= fun h =>(Nat.not_le_of_lt gt)(r.ends p h).2.2
    refine⟨r.F,r.m,r.P.erase p,r.source_pos,r.lo,r.hi,?_,?_,?_⟩
    · intro f hf
      have hh:= r.pr f(mem_of_mem_erase hf)
      exact⟨hh.1,hh.2.1,lt_of_le_of_ne(least f(mem_of_mem_erase hf))(ne_of_mem_erase hf).symm,hh.2.2.2⟩
    · intro f hf
      rcases mem_insert.mp hf with rfl|h
      · exact⟨(pr p pm).1,(pr p pm).2,le_rfl⟩
      · have hh:=r.ends f(mem_sdiff.mp h).1
        exact⟨hh.1,hh.2.1,hh.2.2.trans gt.le⟩
    · exact component_step pm fresh(mem_powerset.mp us)jc(fun f hf=>(px f hf).pos)sh r.balance
  · exact Bool.noConfusion(bad.symm.trans(SevenSearch.prime_passes(y ▸(pr p pm).1)))

end SevenComponents

/-! A complementary component with zero ternary charge. -/
namespace SevenComponents
open Finset SevenFrontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem no_zero_complement{T G Y:ℕ}{P:Finset ℕ}
    (large:6≤T)(composite:¬(T+1).Prime)
    (big:2^T≤Y)(factor:(2^T+1)*G=2^T*Y+1)
    (pr:∀q∈P,q.Prime ∧ 3<q)(power:∃v:ℕ,Y=2^v)
    (balance:G*(∏q∈P,(q+1))=Y*(∏q∈P,q)):False:= by
  let Z:ℕ:= 2^T
  change(Z+1)*G=Z*Y+1 at factor
  change Z≤Y at big
  have z4:4≤Z:=(by decide:4≤2^6).trans(Nat.pow_le_pow_right(by decide)large)
  have yp:0<Y:= by omega
  have gy:G≤Y:= by nlinarith only[factor,big,z4]
  have zy:Z*(Y-G)<G:= by
    have diff:Y-G+G=Y:= Nat.sub_add_cancel gy
    nlinarith only[factor,congrArg(Z*·)diff]
  have floorP(q)(hq:q∈P):Z<q:= by
    have product:0<∏p∈P.erase q,p:= prod_pos(fun p hp=>(pr p(mem_of_mem_erase hp)).1.pos)
    have inc:(∏p∈P.erase q,p)≤∏p∈P.erase q,(p+1):= prod_le_prod'(fun _ _=>Nat.le_succ _)
    have eq:=balance
    rw[←mul_prod_erase P(fun p=>p+1)hq,←mul_prod_erase P(fun p=>p)hq]at eq
    have qineq:(G*(q+1))*(∏p∈P.erase q,p)≤(Y*q)*(∏p∈P.erase q,p):= by
      have step:=Nat.mul_le_mul_left(G*(q+1))inc
      simpa only[mul_assoc]using step.trans_eq(by simpa only[mul_assoc]using eq)
    have qb:=Nat.le_of_mul_le_mul_right qineq product
    by_contra! no
    have d:Y-G+G=Y:= Nat.sub_add_cancel gy
    nlinarith only[zy,qb,congrArg(·*q)d,Nat.mul_le_mul_right(Y-G)no]
  have pp(q)(hq:q∈P):q.Prime ∧ q≠2:=⟨(pr q hq).1,by have:=(pr q hq).2;omega⟩
  have only2(q:ℕ)(pq:q.Prime)(d:q∣Y):q∈({2}:Finset ℕ):= by
    obtain⟨v,hv⟩:=power
    rw[hv]at d
    exact mem_singleton.mpr((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp(pq.dvd_of_dvd_pow d))
  have twice:(2^0+1)*G*(∏p∈P,(p+1))=2^(0+1)*Y*(∏p∈P,p):= by
    simpa[mul_assoc]using congrArg(fun t:ℕ=>2*t)balance
  let W:=fun q:ℕ=>((q:ℚ)+1)/((q:ℚ)-1)
  obtain⟨L,sub,leaf,low⟩:=master_gen(m:=0)pp only2 yp twice W
    (fun q h=>⟨one_add_le_B(pr q h).1.two_le,le_rfl⟩)(fun _ _ _ _ _ _ bad=>(bad rfl).elim)
  have allM(q)(hq:q∈L):∃k:ℕ,T+2≤k ∧ k%2=1 ∧ q+1=2^k:= by
    have fac(p:ℕ)(hp:p.Prime)(d:p∣q+1):p=2:= by
      by_contra no
      exact no(mem_singleton.mp(leaf q hq p hp no d))
    let k:=(q+1).primeFactorsList.length
    have eq:q+1=2^k:= Nat.eq_prime_pow_of_unique_prime_dvd(Nat.succ_ne_zero q)(fun hp hd=>fac _ hp hd)
    have qprime:=(pr q(sub hq)).1
    have qbig:=(pr q(sub hq)).2
    have pk:=(Nat.prime_of_pow_sub_one_prime(a:=2)(n:=k)
      (by intro e;rw[e]at eq;norm_num at eq;omega)(by convert qprime using 1;omega)).2
    have kodd:= pk.mod_two_eq_one_iff_ne_two.mpr(by intro e;rw[e]at eq;norm_num at eq;omega)
    have kt:T<k:= by
      by_contra! no
      have le:= Nat.pow_le_pow_right(by decide:0<2)no
      have lt:= floorP q(sub hq)
      change 2^T<q at lt;omega
    have ne:k≠T+1:= fun e=>composite(e ▸ pk)
    exact⟨k,by omega,kodd,eq⟩
  have tail:= mersenne_excess_sum(by omega:2≤T+2)allM
  have wt(q)(hq:q∈L):1≤W q:= by
    have:= one_add_le_B(pr q(sub hq)).1.two_le
    dsimp[W];linarith[show 0≤1/(q:ℚ)by positivity]
  have rhs:1≤((G:ℚ)/Y)*(∏q∈L,W q):= by norm_num at low;linarith only[low]
  have gap:=gap_of_prod wt(show(0:ℚ)≤(G:ℚ)/Y by positivity)rhs
  have mass:(∑q∈L,(W q-1))=∑q∈L,2/((q:ℚ)-1):= by
    apply sum_congr rfl;intro q hq
    have gt:(3:ℚ)<q:= by exact_mod_cast(pr q(sub hq)).2
    dsimp[W];field_simp[show(q:ℚ)-1≠0 by linarith];ring
  rw[mass]at gap
  have zp:(0:ℚ)<Z:= by exact_mod_cast(show 0<Z by omega)
  have lower:(4:ℚ)≤Z:= by exact_mod_cast z4
  have yy:(0:ℚ)<Y:= by exact_mod_cast yp
  have yz:(Z:ℚ)≤Y:= by exact_mod_cast big
  have eqQ:((Z:ℚ)+1)*G=Z*Y+1:= by exact_mod_cast factor
  have z8:(8:ℚ)≤Z:= by exact_mod_cast((by decide:8≤(2:ℕ)^6).trans(Nat.pow_le_pow_right(by decide)large))
  have identity:1-(G:ℚ)/Y=(Y-1)/(((Z:ℚ)+1)*Y):= by
    field_simp[ne_of_gt yy,show(Z:ℚ)+1≠0 by linarith];nlinarith only[eqQ]
  have strong:3/(4*(Z:ℚ))<1-(G:ℚ)/Y:= by
    rw[identity,div_lt_div_iff₀(by positivity)(by positivity)]
    nlinarith only[mul_nonneg(sub_nonneg.mpr yz)(show 0≤(Z:ℚ)-3 by linarith),
      mul_nonneg(sub_nonneg.mpr z8)(le_of_lt zp),zp]
  have denom:0<3*(4*(Z:ℚ)-2):= by linarith
  have weak:(8:ℚ)/(3*(4*(Z:ℚ)-2))<3/(4*(Z:ℚ)):= by
    rw[div_lt_div_iff₀ denom(by positivity)];linarith
  have zpwr:(2:ℚ)^(T+2)=4*(Z:ℚ):= by dsimp[Z];push_cast;rw[pow_add];ring
  rw[zpwr]at tail
  linarith only[gap,tail,strong,weak]

end SevenComponents

/-! Identify the dyadic normalization of both source components. -/
namespace SevenComponents
open Finset

def level(h:ℕ):=(3^h).log2

theorem levels{h:ℕ}(hh:h≤5):
    2^(level h)≤3^h ∧ 3^h<2^(level h+1)∧ level h + level(5-h)=7:= by
  interval_cases h <;> decide +kernel

theorem dyadic_split{C D a:ℕ}(eq:C*D=2^(a-7)*3^5):
    ∃ u h:ℕ,u≤a-7 ∧ h≤5 ∧ C=2^u*3^h ∧ D=2^(a-7-u)*3^(5-h):= by
  have cd:C∣2^(a-7)*3^5:= eq ▸ dvd_mul_right C D
  obtain⟨f,g,df,dg,fg⟩:= exists_dvd_and_dvd_of_dvd_mul cd
  obtain⟨u,hu,fu⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp df
  obtain⟨h,hh,gh⟩:=(Nat.dvd_prime_pow Nat.prime_three).mp dg
  rw[fu,gh]at fg
  refine⟨u,h,hu,hh,fg,?_⟩
  apply Nat.eq_of_mul_eq_mul_left(n:=2^u*3^h)(by positivity)
  conv_lhs => rw[←fg,eq]
  have x:2^(a-7)=2^u*2^(a-7-u):= by rw[←pow_add];congr 1;omega
  have y:3^5=3^h*3^(5-h):= by rw[←pow_add];congr 1;omega
  rw[x,y];ring

theorem source_le{F C:ℕ}{P:Finset ℕ}(pr:∀p∈P,0<p)
    (eq:F*(∏q∈P,(q+1))=C*(∏q∈P,q)):F≤C:= by
  have inc:(∏q∈P,q)≤∏q∈P,(q+1):= prod_le_prod'(fun _ _=>Nat.le_succ _)
  exact Nat.le_of_mul_le_mul_right((Nat.mul_le_mul_left F inc).trans_eq eq)(prod_pos pr)

theorem normalized{T a G u h:ℕ}(hh:h≤5)(tbig:100≤T)(ta:T≤a)
    (factor:(2^T+1)*G=2^a+1)(lo:2^T+1≤2^u*3^h)
    (hi:(2^u*3^h)*G≤2^(a-7)*3^5):u+level h=T:= by
  obtain⟨low,high,_⟩:=levels hh
  have ga:0<G:= by
    by_contra! e
    have z:G=0:= by omega
    simp[z]at factor
  have pa:(128:ℕ)*2^(a-7)=2^a:= by
    calc 128*2^(a-7)= 2^(7+(a-7)):= by rw[pow_add];norm_num
         _ = 2^a:= by congr 1;omega
  have up:128*(2^u*3^h)<243*(2^T+1):= by
    apply Nat.lt_of_mul_lt_mul_right(a:=G)
    have high':= Nat.mul_le_mul_left 128 hi
    calc 128*(2^u*3^h)*G ≤ 2^a*243:= by
           calc _ = 128*((2^u*3^h)*G):= by ring
                _ ≤ 128*(2^(a-7)*3^5):= high'
                _ = 2^a*243:= by rw[←pa];ring
         _ < 243*(2^T+1)*G:= by nlinarith only[factor]
  apply Nat.le_antisymm
  · by_contra! more
    have lead:2^(T+1)≤2^(u+level h):= Nat.pow_le_pow_right(by decide)more
    have cmp:= Nat.mul_le_mul_left(2^u)low
    rw[pow_add 2 u(level h)]at lead
    have zz:32≤(2:ℕ)^T:=(by decide:32≤2^5).trans(Nat.pow_le_pow_right(by decide)(by omega))
    rw[pow_succ]at lead
    omega
  · by_contra! less
    have lead:2^(u+(level h+1))≤2^T:= Nat.pow_le_pow_right(by decide)(by omega)
    have cmp:=Nat.mul_lt_mul_of_pos_left high(by positivity:0<2^u)
    rw[pow_add]at lead
    omega

theorem source_errors{T a G:ℕ}(big:100≤T)(le:T≤a)
    (factor:(2^T+1)*G=2^a+1):
    0<G ∧(2:ℚ)^T ≤(1+1/(2:ℚ)^100)*((2:ℚ)^T+1)∧
    (2:ℚ)^T+1 ≤(1+2/(2:ℚ)^100)*(2:ℚ)^T ∧
    (2:ℚ)^(a-T)≤(1+1/(2:ℚ)^100)*G ∧
    (G:ℚ)≤(1+2/(2:ℚ)^100)*(2:ℚ)^(a-T):= by
  let Z:ℕ:= 2^T
  let Y:ℕ:= 2^(a-T)
  have za:Z*Y=2^a:= by dsimp[Y,Z];rw[←pow_add];congr 1;omega
  rw[←za]at factor
  change(Z+1)*G=Z*Y+1 at factor
  have g:0<G:= by
    by_contra! bad
    have hg:G=0:= by omega
    simp[hg]at factor
  have yy:0<Y:= by dsimp[Y];positivity
  have bound:(2:ℕ)^100≤Z:= Nat.pow_le_pow_right(by decide)big
  have eq:((Z:ℚ)+1)*G=Z*Y+1:= by exact_mod_cast factor
  have bnd:(2:ℚ)^100≤Z:= by exact_mod_cast bound
  have zy:(0:ℚ)<Z:= by dsimp[Z];positivity
  have gy:G≤Y:= by nlinarith only[factor,yy]
  have gyQ:(G:ℚ)≤Y:= by exact_mod_cast gy
  have diff:0≤(Y:ℚ)-G:= sub_nonneg.mpr gyQ
  have diffZ:=mul_nonneg(sub_nonneg.mpr bnd)diff
  change 0<G ∧(2:ℚ)^T≤_ ∧ _ ∧ _ ∧ _
  have zq:(Z:ℚ)=(2:ℚ)^T:= by dsimp[Z];push_cast;rfl
  have yq:(Y:ℚ)=(2:ℚ)^(a-T):= by dsimp[Y];push_cast;rfl
  rw[←zq,←yq]
  refine⟨g,?_,?_,?_,?_⟩
  · nlinarith only[zy]
  · linarith only[bnd]
  · nlinarith only[eq,diffZ]
  · linarith only[gyQ,show(0:ℚ)≤Y by positivity]

end SevenComponents


namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem charge1_impossible:Impossible⟨3,1,2,∅⟩:= by
  have v0:Impossible⟨19,0,256,{13,19}⟩:= abundant _(by decide +kernel)
  have v1:Impossible⟨31,0,2048,{5,13,31}⟩:= abundant _(by decide +kernel)
  have v4:Impossible⟨103,0,8192,{79,103}⟩:= abundant _(by decide +kernel)
  have v6:Impossible⟨127,0,131072,{13,79,127}⟩:= abundant _(by decide +kernel)
  have v8:Impossible⟨157,0,2048,{13,157}⟩:= abundant _(by decide +kernel)
  have v9:Impossible⟨1663,0,1048576,{631,1663}⟩:= by
    apply certify(h:=⟨8191,81032,13,2/81031,fun f=>if f=631 then 2/81031 else if f=1663 then 2/81031 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v10:Impossible⟨631,0,8192,{13,631}⟩:= by
    apply certify(h:=⟨8191,44744,13,2/44743,fun f=>if f=13 then 2/44743 else if f=631 then 2/44743 else 0⟩)(kids:=[⟨1663,0,1048576,{631,1663}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v9
  have v12:Impossible⟨1663,0,131072,{79,1663}⟩:= by
    apply certify(h:=⟨8191,25845,13,2/25844,fun f=>if f=79 then 2/10110 else if f=1663 then 2/25844 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v14:Impossible⟨79,0,1024,{13,79}⟩:= by
    apply certify(h:=⟨2053,20541,13,2/20540,fun f=>if f=13 then 2/2052 else if f=79 then 2/2052 else 0⟩)(kids:=[⟨103,0,8192,{79,103}⟩,⟨127,0,131072,{13,79,127}⟩,⟨157,0,2048,{13,157}⟩,⟨631,0,8192,{13,631}⟩,⟨1663,0,131072,{79,1663}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact v4
    · exact v6
    · exact v8
    · exact v10
    · exact v12
  have v15:Impossible⟨127,0,65536,{5,103,127}⟩:= abundant _(by decide +kernel)
  have v16:Impossible⟨103,0,512,{5,103}⟩:= by
    apply certify(h:=⟨823,10301,11,2/10300,fun f=>if f=5 then 2/1278 else if f=103 then 2/822 else 0⟩)(kids:=[⟨127,0,65536,{5,103,127}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v15
  have v18:Impossible⟨127,0,8192,{5,13,127}⟩:= by
    apply certify(h:=⟨1039,9173,11,2/9172,fun f=>if f=5 then 2/1038 else if f=13 then 2/1038 else if f=127 then 2/2538 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v20:Impossible⟨13,0,64,{5,13}⟩:= by
    apply certify(h:=⟨1039,3901,11,2/3900,fun f=>if f=5 then 2/1038 else if f=13 then 2/1038 else 0⟩)(kids:=[⟨19,0,256,{13,19}⟩,⟨31,0,2048,{5,13,31}⟩,⟨79,0,1024,{13,79}⟩,⟨103,0,512,{5,103}⟩,⟨127,0,8192,{5,13,127}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact v0
    · exact v1
    · exact v14
    · exact v16
    · exact v18
  have v21:Impossible⟨37,0,8192,{7,31,37}⟩:= abundant _(by decide +kernel)
  have v22:Impossible⟨61,0,8192,{7,19,61}⟩:= abundant _(by decide +kernel)
  have v24:Impossible⟨127,0,524288,{7,19,31,127}⟩:= abundant _(by decide +kernel)
  have v25:Impossible⟨151,0,32768,{7,31,151}⟩:= abundant _(by decide +kernel)
  have v26:Impossible⟨991,0,134217728,{223,607,991}⟩:= abundant _(by decide +kernel)
  have v27:Impossible⟨1213,0,8388608,{31,223,1213}⟩:= abundant _(by decide +kernel)
  have v28:Impossible⟨1783,0,33554432,{31,607,1783}⟩:= abundant _(by decide +kernel)
  have v30:Impossible⟨8191,0,8796093022208,{223,607,7933,8191}⟩:= abundant _(by decide +kernel)
  have v32:Impossible⟨131071,0,36028797018963968,{223,19423,63463,131071}⟩:= abundant _(by decide +kernel)
  have v33:Impossible⟨155383,0,2199023255552,{223,63463,155383}⟩:= abundant _(by decide +kernel)
  have v34:Impossible⟨1048573,0,288230376151711744,{223,19423,63463,1048573}⟩:= by
    apply certify(h:=⟨8662657,50097718,25,2/50097717,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=63463 then 2/50097717 else if f=1048573 then 2/50097717 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v35:Impossible⟨524287,0,144115188075855872,{223,19423,63463,524287}⟩:= by
    apply certify(h:=⟨8662657,31365738,25,2/31365737,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=63463 then 2/31365737 else if f=524287 then 2/16777182 else 0⟩)(kids:=[⟨1048573,0,288230376151711744,{223,19423,63463,1048573}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v34
  have v36:Impossible⟨63463,0,274877906944,{223,19423,63463}⟩:= by
    apply certify(h:=⟨8662657,15702470,25,2/15702469,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=63463 then 2/15702469 else 0⟩)(kids:=[⟨131071,0,36028797018963968,{223,19423,63463,131071}⟩,⟨155383,0,2199023255552,{223,63463,155383}⟩,⟨524287,0,144115188075855872,{223,19423,63463,524287}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl
    · exact v32
    · exact v33
    · exact v35
  have v37:Impossible⟨1048573,0,4835703278458516698824704,{223,131071,155383,1015423,1048573}⟩:= by
    apply certify(h:=⟨4194271,39061783,23,2/39061782,fun f=>if f=223 then 2/39061782 else if f=131071 then 2/4194270 else if f=155383 then 2/39061782 else if f=1015423 then 2/8123382 else if f=1048573 then 2/39061782 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v38:Impossible⟨1015423,0,2417851639229258349412352,{223,131071,155383,524287,1015423}⟩:= by
    apply certify(h:=⟨4194271,27626716,23,2/27626715,fun f=>if f=223 then 2/27626715 else if f=131071 then 2/4194270 else if f=155383 then 2/27626715 else if f=524287 then 2/16777182 else if f=1015423 then 2/8123382 else 0⟩)(kids:=[⟨1048573,0,4835703278458516698824704,{223,131071,155383,1015423,1048573}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v37
  have v39:Impossible⟨524287,0,18889465931478580854784,{223,7933,131071,155383,524287}⟩:= by
    apply certify(h:=⟨1048573,21213791,21,2/21213790,fun f=>if f=223 then 2/21213790 else if f=7933 then 2/21213790 else if f=131071 then 2/4194270 else if f=155383 then 2/21213790 else if f=524287 then 2/1048572 else 0⟩)(kids:=[⟨1015423,0,2417851639229258349412352,{223,131071,155383,524287,1015423}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v38
  have v40:Impossible⟨155383,0,36028797018963968,{223,7933,131071,155383}⟩:= by
    apply certify(h:=⟨1015423,13008419,21,2/13008418,fun f=>if f=223 then 2/13008418 else if f=7933 then 2/1015422 else if f=131071 then 2/4194270 else if f=155383 then 2/13008418 else 0⟩)(kids:=[⟨524287,0,18889465931478580854784,{223,7933,131071,155383,524287}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v39
  have v41:Impossible⟨131071,0,4503599627370496,{223,7933,19423,131071}⟩:= by
    apply certify(h:=⟨524287,6356525,19,2/6356524,fun f=>if f=223 then 2/6356524 else if f=7933 then 2/1015422 else if f=19423 then 2/6356524 else if f=131071 then 2/4194270 else 0⟩)(kids:=[⟨155383,0,36028797018963968,{223,7933,131071,155383}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v40
  have v42:Impossible⟨155383,0,274877906944,{223,7933,155383}⟩:= by
    apply certify(h:=⟨524287,5080117,19,2/5080116,fun f=>if f=223 then 2/5080116 else if f=7933 then 2/1015422 else if f=155383 then 2/5080116 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v43:Impossible⟨19423,0,34359738368,{223,7933,19423}⟩:= by
    apply certify(h:=⟨524287,3462811,19,2/3462810,fun f=>if f=223 then 2/3462810 else if f=7933 then 2/1015422 else if f=19423 then 2/3462810 else 0⟩)(kids:=[⟨63463,0,274877906944,{223,19423,63463}⟩,⟨131071,0,4503599627370496,{223,7933,19423,131071}⟩,⟨155383,0,274877906944,{223,7933,155383}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl
    · exact v36
    · exact v41
    · exact v42
  have v44:Impossible⟨7933,0,1073741824,{223,607,7933}⟩:= by
    apply certify(h:=⟨63463,976339,17,2/976338,fun f=>if f=223 then 2/976338 else if f=607 then 2/976338 else if f=7933 then 2/63462 else 0⟩)(kids:=[⟨8191,0,8796093022208,{223,607,7933,8191}⟩,⟨19423,0,34359738368,{223,7933,19423}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v30
    · exact v43
  have v45:Impossible⟨19423,0,281474976710656,{223,3967,16381,19423}⟩:= abundant _(by decide +kernel)
  have v46:Impossible⟨131071,0,36893488147419103232,{223,607,16381,126943,131071}⟩:= abundant _(by decide +kernel)
  have v47:Impossible⟨126943,0,281474976710656,{223,607,16381,126943}⟩:= by
    apply certify(h:=⟨524287,11857091,19,2/11857090,fun f=>if f=223 then 2/11857090 else if f=607 then 2/11857090 else if f=16381 then 2/11857090 else if f=126943 then 2/11857090 else 0⟩)(kids:=[⟨131071,0,36893488147419103232,{223,607,16381,126943,131071}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v46
  have v48:Impossible⟨1769281,0,2417851639229258349412352,{607,16381,131071,1048573,1769281}⟩:= by
    apply certify(h:=⟨4194271,25217836,23,2/25217835,fun f=>if f=607 then 2/19886532 else if f=16381 then 2/19886532 else if f=131071 then 2/4194270 else if f=1048573 then 2/25217835 else if f=1769281 then 2/14154246 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v49:Impossible⟨1048573,0,1208925819614629174706176,{223,607,3967,16381,131071,1048573}⟩:= by
    apply certify(h:=⟨2031103,24189052,21,2/24189051,fun f=>if f=223 then 2/7077126 else if f=607 then 2/17326206 else if f=3967 then 2/2031102 else if f=16381 then 2/19886532 else if f=131071 then 2/4194270 else if f=1048573 then 2/24189051 else 0⟩)(kids:=[⟨1769281,0,2417851639229258349412352,{607,16381,131071,1048573,1769281}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v48
  have v50:Impossible⟨524287,0,604462909807314587353088,{223,607,3967,16381,131071,524287}⟩:= by
    apply certify(h:=⟨1769281,19654962,21,2/19654961,fun f=>if f=223 then 2/1769280 else if f=607 then 2/17326206 else if f=3967 then 2/1769280 else if f=16381 then 2/19654961 else if f=131071 then 2/4194270 else if f=524287 then 2/16777182 else 0⟩)(kids:=[⟨1048573,0,1208925819614629174706176,{223,607,3967,16381,131071,1048573}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v49
  have v51:Impossible⟨131071,0,1152921504606846976,{223,607,3967,16381,131071}⟩:= by
    apply certify(h:=⟨1769281,12866126,21,2/12866125,fun f=>if f=223 then 2/1769280 else if f=607 then 2/12866125 else if f=3967 then 2/1769280 else if f=16381 then 2/12866125 else if f=131071 then 2/4194270 else 0⟩)(kids:=[⟨524287,0,604462909807314587353088,{223,607,3967,16381,131071,524287}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v50
  have v52:Impossible⟨16381,0,8796093022208,{223,607,3967,16381}⟩:= by
    apply certify(h:=⟨524287,5470290,19,2/5470289,fun f=>if f=223 then 2/1769280 else if f=607 then 2/5470289 else if f=3967 then 2/1769280 else if f=16381 then 2/5470289 else 0⟩)(kids:=[⟨19423,0,281474976710656,{223,3967,16381,19423}⟩,⟨126943,0,281474976710656,{223,607,16381,126943}⟩,⟨131071,0,1152921504606846976,{223,607,3967,16381,131071}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl
    · exact v45
    · exact v47
    · exact v51
  have v53:Impossible⟨262111,0,151115727451828646838272,{223,126943,131071,155383,262111}⟩:= abundant _(by decide +kernel)
  have v54:Impossible⟨1048447,0,316912650057057350374175801344,{223,126943,131071,155383,524287,1048447}⟩:= abundant _(by decide +kernel)
  have v55:Impossible⟨1048573,0,4951760157141521099596496896,{223,8191,126943,131071,155383,1048573}⟩:= abundant _(by decide +kernel)
  have v56:Impossible⟨16777183,0,324518553658426726783156020576256,{223,8191,155383,4194271,16248703,16777183}⟩:= abundant _(by decide +kernel)
  have v57:Impossible⟨116916223,0,42535295865117307932921825928971026432,{8191,155383,524287,16248703,33554167,116916223}⟩:= abundant _(by decide +kernel)
  have v58:Impossible⟨2079833983,0,42535295865117307932921825928971026432,{155383,524287,233803903,1073733343,2079833983}⟩:= abundant _(by decide +kernel)
  have v59:Impossible⟨2147483647,0,713623846352979940529142984724747568191373312,{155383,524287,16248703,233803903,1073733343,2147483647}⟩:= abundant _(by decide +kernel)
  have v60:Impossible⟨5091590143,0,10889035741470030830827987437816582766592,{524287,16248703,233803903,1073733343,5091590143}⟩:= abundant _(by decide +kernel)
  have v61:Impossible⟨1073733343,0,332306998946228968225951765070086144,{155383,524287,16248703,233803903,1073733343}⟩:= by
    apply certify(h:=⟨478830393343,1964303603412,39,2/1964303603411,fun f=>if f=155383 then 2/1964303603411 else if f=524287 then 2/1964303603411 else if f=16248703 then 2/1964303603411 else if f=233803903 then 2/478830393342 else if f=1073733343 then 2/1964303603411 else 0⟩)(kids:=[⟨2079833983,0,42535295865117307932921825928971026432,{155383,524287,233803903,1073733343,2079833983}⟩,⟨2147483647,0,713623846352979940529142984724747568191373312,{155383,524287,16248703,233803903,1073733343,2147483647}⟩,⟨5091590143,0,10889035741470030830827987437816582766592,{524287,16248703,233803903,1073733343,5091590143}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl
    · exact v58
    · exact v59
    · exact v60
  have v62:Impossible⟨5091590143,0,93536104789177786765035829293842113257979682750464,{524287,33554167,233803903,2079833983,2147483647,5091590143}⟩:= abundant _(by decide +kernel)
  have v63:Impossible⟨2147483647,0,2854495385411919762116571938898990272765493248,{155383,524287,33554167,233803903,2079833983,2147483647}⟩:= by
    apply certify(h:=⟨478830393343,3259579826996,39,2/3259579826995,fun f=>if f=155383 then 2/3259579826995 else if f=524287 then 2/3259579826995 else if f=33554167 then 2/3259579826995 else if f=233803903 then 2/478830393342 else if f=2079833983 then 2/3259579826995 else if f=2147483647 then 2/3259579826995 else 0⟩)(kids:=[⟨5091590143,0,93536104789177786765035829293842113257979682750464,{524287,33554167,233803903,2079833983,2147483647,5091590143}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v62
  have v64:Impossible⟨5091590143,0,43556142965880123323311949751266331066368,{524287,33554167,233803903,2079833983,5091590143}⟩:= by
    apply certify(h:=⟨300062221880,300062221879,39,2/300062221878,fun f=>if f=524287 then 2/300062221878 else if f=33554167 then 2/300062221878 else if f=233803903 then 2/300062221878 else if f=2079833983 then 2/300062221878 else if f=5091590143 then 2/300062221878 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v65:Impossible⟨2079833983,0,1329227995784915872903807060280344576,{155383,524287,33554167,233803903,2079833983}⟩:= by
    apply certify(h:=⟨181327283794,181327283793,39,2/181327283792,fun f=>if f=155383 then 2/181327283792 else if f=524287 then 2/181327283792 else if f=33554167 then 2/181327283792 else if f=233803903 then 2/181327283792 else if f=2079833983 then 2/181327283792 else 0⟩)(kids:=[⟨2147483647,0,2854495385411919762116571938898990272765493248,{155383,524287,33554167,233803903,2079833983,2147483647}⟩,⟨5091590143,0,43556142965880123323311949751266331066368,{524287,33554167,233803903,2079833983,5091590143}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v63
    · exact v64
  have v66:Impossible⟨5091590143,0,730750818665451459101842416358141509827966271488,{524287,16248703,33554167,233803903,2147483647,5091590143}⟩:= by
    apply certify(h:=⟨317375572812,317375572811,39,2/317375572810,fun f=>if f=524287 then 2/317375572810 else if f=16248703 then 2/317375572810 else if f=33554167 then 2/317375572810 else if f=233803903 then 2/317375572810 else if f=2147483647 then 2/317375572810 else if f=5091590143 then 2/317375572810 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v67:Impossible⟨2147483647,0,22300745198530623141535718272648361505980416,{155383,524287,16248703,33554167,233803903,2147483647}⟩:= by
    apply certify(h:=⟨195508616781,195508616780,39,2/195508616779,fun f=>if f=155383 then 2/195508616779 else if f=524287 then 2/195508616779 else if f=16248703 then 2/195508616779 else if f=33554167 then 2/195508616779 else if f=233803903 then 2/195508616779 else if f=2147483647 then 2/195508616779 else 0⟩)(kids:=[⟨5091590143,0,730750818665451459101842416358141509827966271488,{524287,16248703,33554167,233803903,2147483647,5091590143}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v66
  have v68:Impossible⟨233803903,0,10384593717069655257060992658440192,{155383,524287,16248703,33554167,233803903}⟩:= by
    apply certify(h:=⟨5091590143,92104807201,33,2/92104807200,fun f=>if f=155383 then 2/5091590142 else if f=524287 then 2/92104807200 else if f=16248703 then 2/92104807200 else if f=33554167 then 2/92104807200 else if f=233803903 then 2/92104807200 else 0⟩)(kids:=[⟨1073733343,0,332306998946228968225951765070086144,{155383,524287,16248703,233803903,1073733343}⟩,⟨2079833983,0,1329227995784915872903807060280344576,{155383,524287,33554167,233803903,2079833983}⟩,⟨2147483647,0,22300745198530623141535718272648361505980416,{155383,524287,16248703,33554167,233803903,2147483647}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl
    · exact v61
    · exact v65
    · exact v67
  have v69:Impossible⟨1108813087,0,83076749736557242056487941267521536,{8191,524287,16248703,1073733343,1108813087}⟩:= by
    apply certify(h:=⟨2079833983,26307781310,31,2/26307781309,fun f=>if f=8191 then 2/26307781309 else if f=524287 then 2/26307781309 else if f=16248703 then 2/2079833982 else if f=1073733343 then 2/26307781309 else if f=1108813087 then 2/26307781309 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v70:Impossible⟨1073733343,0,2596148429267413814265248164610048,{223,8191,155383,524287,16248703,1073733343}⟩:= by
    apply certify(h:=⟨2079833983,23132585535,31,2/23132585534,fun f=>if f=223 then 2/23132585534 else if f=8191 then 2/23132585534 else if f=155383 then 2/5091590142 else if f=524287 then 2/23132585534 else if f=16248703 then 2/2079833982 else if f=1073733343 then 2/23132585534 else 0⟩)(kids:=[⟨1108813087,0,83076749736557242056487941267521536,{8191,524287,16248703,1073733343,1108813087}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v69
  have v71:Impossible⟨1108813087,0,2596148429267413814265248164610048,{8191,524287,16248703,33554167,1108813087}⟩:= by
    apply certify(h:=⟨2079833983,20678384339,31,2/20678384338,fun f=>if f=8191 then 2/20678384338 else if f=524287 then 2/20678384338 else if f=16248703 then 2/2079833982 else if f=33554167 then 2/20678384338 else if f=1108813087 then 2/20678384338 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v72:Impossible⟨33554167,0,81129638414606681695789005144064,{223,8191,155383,524287,16248703,33554167}⟩:= by
    apply certify(h:=⟨2079833983,19032261872,31,2/19032261871,fun f=>if f=223 then 2/19032261871 else if f=8191 then 2/19032261871 else if f=155383 then 2/5091590142 else if f=524287 then 2/19032261871 else if f=16248703 then 2/2079833982 else if f=33554167 then 2/19032261871 else 0⟩)(kids:=[⟨116916223,0,42535295865117307932921825928971026432,{8191,155383,524287,16248703,33554167,116916223}⟩,⟨233803903,0,10384593717069655257060992658440192,{155383,524287,16248703,33554167,233803903}⟩,⟨1073733343,0,2596148429267413814265248164610048,{223,8191,155383,524287,16248703,1073733343}⟩,⟨1108813087,0,2596148429267413814265248164610048,{8191,524287,16248703,33554167,1108813087}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact v57
    · exact v68
    · exact v70
    · exact v71
  have v73:Impossible⟨116916223,0,5316911983139663491615228241121378304,{8191,155383,524287,4194271,16248703,116916223}⟩:= by
    apply certify(h:=⟨2079833983,3773063754,31,2/3773063753,fun f=>if f=8191 then 2/3773063753 else if f=155383 then 2/3773063753 else if f=524287 then 2/3773063753 else if f=4194271 then 2/3773063753 else if f=16248703 then 2/2079833982 else if f=116916223 then 2/3773063753 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v74:Impossible⟨16248703,0,10141204801825835211973625643008,{223,8191,155383,524287,4194271,16248703}⟩:= by
    apply certify(h:=⟨233803903,2852514209,29,2/2852514208,fun f=>if f=223 then 2/233803902 else if f=8191 then 2/233803902 else if f=155383 then 2/1108813086 else if f=524287 then 2/2852514208 else if f=4194271 then 2/2852514208 else if f=16248703 then 2/2079833982 else 0⟩)(kids:=[⟨16777183,0,324518553658426726783156020576256,{223,8191,155383,4194271,16248703,16777183}⟩,⟨33554167,0,81129638414606681695789005144064,{223,8191,155383,524287,16248703,33554167}⟩,⟨116916223,0,5316911983139663491615228241121378304,{8191,155383,524287,4194271,16248703,116916223}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl
    · exact v56
    · exact v72
    · exact v73
  have v75:Impossible⟨116916223,0,10633823966279326983230456482242756608,{8191,126943,155383,16777183,33554167,116916223}⟩:= abundant _(by decide +kernel)
  have v76:Impossible⟨259979263,0,5316911983139663491615228241121378304,{155383,16777183,33554167,233803903,259979263}⟩:= abundant _(by decide +kernel)
  have v77:Impossible⟨2147483647,0,178405961588244985132285746181186892047843328,{126943,155383,16777183,233803903,1073733343,2147483647}⟩:= by
    apply certify(h:=⟨4159668223,65842841479,33,2/65842841478,fun f=>if f=126943 then 2/4159668222 else if f=155383 then 2/5091590142 else if f=16777183 then 2/65842841478 else if f=233803903 then 2/65842841478 else if f=1073733343 then 2/65842841478 else if f=2147483647 then 2/65842841478 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v78:Impossible⟨1073733343,0,83076749736557242056487941267521536,{126943,155383,16777183,233803903,1073733343}⟩:= by
    apply certify(h:=⟨4159668223,45353090215,33,2/45353090214,fun f=>if f=126943 then 2/4159668222 else if f=155383 then 2/5091590142 else if f=16777183 then 2/45353090214 else if f=233803903 then 2/45353090214 else if f=1073733343 then 2/45353090214 else 0⟩)(kids:=[⟨2147483647,0,178405961588244985132285746181186892047843328,{126943,155383,16777183,233803903,1073733343,2147483647}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v77
  have v79:Impossible⟨233803903,0,2596148429267413814265248164610048,{126943,155383,16777183,33554167,233803903}⟩:= by
    apply certify(h:=⟨2147483647,30866746425,31,2/30866746424,fun f=>if f=126943 then 2/4159668222 else if f=155383 then 2/5091590142 else if f=16777183 then 2/30866746424 else if f=33554167 then 2/30866746424 else if f=233803903 then 2/30866746424 else 0⟩)(kids:=[⟨259979263,0,5316911983139663491615228241121378304,{155383,16777183,33554167,233803903,259979263}⟩,⟨1073733343,0,83076749736557242056487941267521536,{126943,155383,16777183,233803903,1073733343}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v76
    · exact v78
  have v80:Impossible⟨1108813087,0,42535295865117307932921825928971026432,{8191,16777183,259979263,1073733343,1108813087}⟩:= by
    apply certify(h:=⟨2147483647,59476922167,31,2/59476922166,fun f=>if f=8191 then 2/59476922166 else if f=16777183 then 2/59476922166 else if f=259979263 then 2/33277345662 else if f=1073733343 then 2/59476922166 else if f=1108813087 then 2/59476922166 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v81:Impossible⟨1073733343,0,1329227995784915872903807060280344576,{223,8191,155383,16777183,259979263,1073733343}⟩:= by
    apply certify(h:=⟨2147483647,41406886625,31,2/41406886624,fun f=>if f=223 then 2/41406886624 else if f=8191 then 2/41406886624 else if f=155383 then 2/5091590142 else if f=16777183 then 2/41406886624 else if f=259979263 then 2/33277345662 else if f=1073733343 then 2/41406886624 else 0⟩)(kids:=[⟨1108813087,0,42535295865117307932921825928971026432,{8191,16777183,259979263,1073733343,1108813087}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v80
  have v82:Impossible⟨1108813087,0,1329227995784915872903807060280344576,{8191,16777183,33554167,259979263,1108813087}⟩:= by
    apply certify(h:=⟨2147483647,36817015503,31,2/36817015502,fun f=>if f=8191 then 2/36817015502 else if f=16777183 then 2/36817015502 else if f=33554167 then 2/36817015502 else if f=259979263 then 2/33277345662 else if f=1108813087 then 2/36817015502 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v83:Impossible⟨259979263,0,41538374868278621028243970633760768,{223,8191,155383,16777183,33554167,259979263}⟩:= by
    apply certify(h:=⟨2147483647,29882974070,31,2/29882974069,fun f=>if f=223 then 2/29882974069 else if f=8191 then 2/29882974069 else if f=155383 then 2/5091590142 else if f=16777183 then 2/29882974069 else if f=33554167 then 2/29882974069 else if f=259979263 then 2/29882974069 else 0⟩)(kids:=[⟨1073733343,0,1329227995784915872903807060280344576,{223,8191,155383,16777183,259979263,1073733343}⟩,⟨1108813087,0,1329227995784915872903807060280344576,{8191,16777183,33554167,259979263,1108813087}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v81
    · exact v82
  have v84:Impossible⟨1073733343,0,649037107316853453566312041152512,{223,8191,126943,155383,16777183,1073733343}⟩:= by
    apply certify(h:=⟨1108813087,15970568632,31,2/15970568631,fun f=>if f=223 then 2/1108813086 else if f=8191 then 2/15970568631 else if f=126943 then 2/4159668222 else if f=155383 then 2/1108813086 else if f=16777183 then 2/15970568631 else if f=1073733343 then 2/15970568631 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v85:Impossible⟨33554167,0,20282409603651670423947251286016,{223,8191,126943,155383,16777183,33554167}⟩:= by
    apply certify(h:=⟨1108813087,13902699408,31,2/13902699407,fun f=>if f=223 then 2/1108813086 else if f=8191 then 2/13902699407 else if f=126943 then 2/4159668222 else if f=155383 then 2/1108813086 else if f=16777183 then 2/13902699407 else if f=33554167 then 2/13902699407 else 0⟩)(kids:=[⟨116916223,0,10633823966279326983230456482242756608,{8191,126943,155383,16777183,33554167,116916223}⟩,⟨233803903,0,2596148429267413814265248164610048,{126943,155383,16777183,33554167,233803903}⟩,⟨259979263,0,41538374868278621028243970633760768,{223,8191,155383,16777183,33554167,259979263}⟩,⟨1073733343,0,649037107316853453566312041152512,{223,8191,126943,155383,16777183,1073733343}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact v75
    · exact v79
    · exact v83
    · exact v84
  have v86:Impossible⟨116916223,0,1329227995784915872903807060280344576,{8191,126943,155383,4194271,16777183,116916223}⟩:= by
    apply certify(h:=⟨259979263,3515893557,29,2/3515893556,fun f=>if f=8191 then 2/3515893556 else if f=126943 then 2/259979262 else if f=155383 then 2/3515893556 else if f=4194271 then 2/3515893556 else if f=16777183 then 2/3515893556 else if f=116916223 then 2/3515893556 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v87:Impossible⟨16777183,0,2535301200456458802993406410752,{223,8191,126943,155383,4194271,16777183}⟩:= by
    apply certify(h:=⟨233803903,2703038436,29,2/2703038435,fun f=>if f=223 then 2/233803902 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=155383 then 2/1108813086 else if f=4194271 then 2/2703038435 else if f=16777183 then 2/2703038435 else 0⟩)(kids:=[⟨33554167,0,20282409603651670423947251286016,{223,8191,126943,155383,16777183,33554167}⟩,⟨116916223,0,1329227995784915872903807060280344576,{8191,126943,155383,4194271,16777183,116916223}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v85
    · exact v86
  have v88:Impossible⟨33554167,0,633825300114114700748351602688,{223,8191,126943,155383,524287,33554167}⟩:= by
    apply certify(h:=⟨116916223,1497059646,27,2/1497059645,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=155383 then 2/1108813086 else if f=524287 then 2/1497059645 else if f=33554167 then 2/1073733342 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v89:Impossible⟨4194271,0,79228162514264337593543950336,{223,8191,126943,155383,524287,4194271}⟩:= by
    apply certify(h:=⟨116916223,1035194966,27,2/1035194965,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=155383 then 2/1035194965 else if f=524287 then 2/1035194965 else if f=4194271 then 2/1035194965 else 0⟩)(kids:=[⟨16248703,0,10141204801825835211973625643008,{223,8191,155383,524287,4194271,16248703}⟩,⟨16777183,0,2535301200456458802993406410752,{223,8191,126943,155383,4194271,16777183}⟩,⟨33554167,0,633825300114114700748351602688,{223,8191,126943,155383,524287,33554167}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl
    · exact v74
    · exact v87
    · exact v88
  have v90:Impossible⟨16248703,0,316912650057057350374175801344,{223,8191,131071,155383,524287,16248703}⟩:= by
    apply certify(h:=⟨16777183,365661220,25,2/365661219,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=131071 then 2/67108350 else if f=155383 then 2/365661219 else if f=524287 then 2/16777182 else if f=16248703 then 2/365661219 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v91:Impossible⟨524287,0,2475880078570760549798248448,{223,8191,126943,131071,155383,524287}⟩:= by
    apply certify(h:=⟨16777183,298489166,25,2/298489165,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=131071 then 2/67108350 else if f=155383 then 2/298489165 else if f=524287 then 2/16777182 else 0⟩)(kids:=[⟨1048447,0,316912650057057350374175801344,{223,126943,131071,155383,524287,1048447}⟩,⟨1048573,0,4951760157141521099596496896,{223,8191,126943,131071,155383,1048573}⟩,⟨4194271,0,79228162514264337593543950336,{223,8191,126943,155383,524287,4194271}⟩,⟨16248703,0,316912650057057350374175801344,{223,8191,131071,155383,524287,16248703}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact v54
    · exact v55
    · exact v89
    · exact v90
  have v92:Impossible⟨4194271,0,38685626227668133590597632,{223,126943,155383,2096893,4194271}⟩:= by
    apply certify(h:=⟨16248703,156995919,25,2/156995918,fun f=>if f=223 then 2/116916222 else if f=126943 then 2/16248702 else if f=155383 then 2/156995918 else if f=2096893 then 2/156995918 else if f=4194271 then 2/33554166 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v93:Impossible⟨2096893,0,1208925819614629174706176,{223,126943,131071,155383,2096893}⟩:= by
    apply certify(h:=⟨16248703,110880648,25,2/110880647,fun f=>if f=223 then 2/110880647 else if f=126943 then 2/16248702 else if f=131071 then 2/67108350 else if f=155383 then 2/110880647 else if f=2096893 then 2/110880647 else 0⟩)(kids:=[⟨4194271,0,38685626227668133590597632,{223,126943,155383,2096893,4194271}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v92
  have v94:Impossible⟨1048447,0,604462909807314587353088,{223,126943,131071,155383,1048447}⟩:= by
    apply certify(h:=⟨4194271,69844379,23,2/69844378,fun f=>if f=223 then 2/69844378 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=155383 then 2/69844378 else if f=1048447 then 2/69844378 else 0⟩)(kids:=[⟨2096893,0,1208925819614629174706176,{223,126943,131071,155383,2096893}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v93
  have v95:Impossible⟨155383,0,4722366482869645213696,{223,8191,126943,131071,155383}⟩:= by
    apply certify(h:=⟨4194271,40136133,23,2/40136132,fun f=>if f=223 then 2/40136132 else if f=8191 then 2/40136132 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=155383 then 2/40136132 else 0⟩)(kids:=[⟨262111,0,151115727451828646838272,{223,126943,131071,155383,262111}⟩,⟨524287,0,2475880078570760549798248448,{223,8191,126943,131071,155383,524287}⟩,⟨1048447,0,604462909807314587353088,{223,126943,131071,155383,1048447}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl
    · exact v53
    · exact v91
    · exact v94
  have v96:Impossible⟨4194271,0,1267650600228229401496703205376,{223,19423,126943,524221,1048573,4194271}⟩:= abundant _(by decide +kernel)
  have v97:Impossible⟨8662657,0,79228162514264337593543950336,{126943,131071,524221,1048573,8662657}⟩:= abundant _(by decide +kernel)
  have v98:Impossible⟨536866807,0,10889035741470030830827987437816582766592,{19423,524221,1048573,16248703,116916223,536866807}⟩:= by
    apply certify(h:=⟨636452863,13490773965,31,2/13490773964,fun f=>if f=19423 then 2/636452862 else if f=524221 then 2/13490773964 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=116916223 then 2/13490773964 else if f=536866807 then 2/13490773964 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v99:Impossible⟨116916223,0,1361129467683753853853498429727072845824,{19423,524221,1048573,16248703,67108351,116916223}⟩:= by
    apply certify(h:=⟨636452863,10781517091,31,2/10781517090,fun f=>if f=19423 then 2/636452862 else if f=524221 then 2/10781517090 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=67108351 then 2/10781517090 else if f=116916223 then 2/10781517090 else 0⟩)(kids:=[⟨536866807,0,10889035741470030830827987437816582766592,{19423,524221,1048573,16248703,116916223,536866807}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v98
  have v100:Impossible⟨536866807,0,20769187434139310514121985316880384,{223,19423,524221,1048573,16248703,536866807}⟩:= by
    apply certify(h:=⟨554410111,6263464105,31,2/6263464104,fun f=>if f=223 then 2/554410110 else if f=19423 then 2/554410110 else if f=524221 then 2/6263464104 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=536866807 then 2/6263464104 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v101:Impossible⟨67108351,0,2596148429267413814265248164610048,{223,19423,524221,1048573,16248703,67108351}⟩:= by
    apply certify(h:=⟨554410111,5609070657,31,2/5609070656,fun f=>if f=223 then 2/554410110 else if f=19423 then 2/554410110 else if f=524221 then 2/5609070656 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=67108351 then 2/5609070656 else 0⟩)(kids:=[⟨116916223,0,1361129467683753853853498429727072845824,{19423,524221,1048573,16248703,67108351,116916223}⟩,⟨536866807,0,20769187434139310514121985316880384,{223,19423,524221,1048573,16248703,536866807}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v99
    · exact v100
  have v102:Impossible⟨116916223,0,2658455991569831745807614120560689152,{19423,131071,524221,1048573,16248703,116916223}⟩:= by
    apply certify(h:=⟨636452863,4136263872,31,2/4136263871,fun f=>if f=19423 then 2/636452862 else if f=131071 then 2/4136263871 else if f=524221 then 2/4136263871 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=116916223 then 2/4136263871 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v103:Impossible⟨16248703,0,5070602400912917605986812821504,{223,19423,131071,524221,1048573,16248703}⟩:= by
    apply certify(h:=⟨554410111,3055343892,31,2/3055343891,fun f=>if f=223 then 2/554410110 else if f=19423 then 2/554410110 else if f=131071 then 2/3055343891 else if f=524221 then 2/3055343891 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else 0⟩)(kids:=[⟨67108351,0,2596148429267413814265248164610048,{223,19423,524221,1048573,16248703,67108351}⟩,⟨116916223,0,2658455991569831745807614120560689152,{19423,131071,524221,1048573,16248703,116916223}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v101
    · exact v102
  have v104:Impossible⟨1048573,0,39614081257132168796771975168,{223,19423,126943,131071,524221,1048573}⟩:= by
    apply certify(h:=⟨67108351,1060750139,27,2/1060750138,fun f=>if f=223 then 2/116916222 else if f=19423 then 2/554410110 else if f=126943 then 2/259979262 else if f=131071 then 2/67108350 else if f=524221 then 2/1060750138 else if f=1048573 then 2/1060750138 else 0⟩)(kids:=[⟨4194271,0,1267650600228229401496703205376,{223,19423,126943,524221,1048573,4194271}⟩,⟨8662657,0,79228162514264337593543950336,{126943,131071,524221,1048573,8662657}⟩,⟨16248703,0,5070602400912917605986812821504,{223,19423,131071,524221,1048573,16248703}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl
    · exact v96
    · exact v97
    · exact v103
  have v105:Impossible⟨8662657,0,1267650600228229401496703205376,{126943,524221,524287,4194271,8662657}⟩:= by
    apply certify(h:=⟨16248703,129666029,25,2/129666028,fun f=>if f=126943 then 2/16248702 else if f=524221 then 2/129666028 else if f=524287 then 2/16777182 else if f=4194271 then 2/33554166 else if f=8662657 then 2/17325312 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v106:Impossible⟨4194271,0,633825300114114700748351602688,{223,19423,126943,524221,524287,4194271}⟩:= by
    apply certify(h:=⟨16248703,123528659,25,2/123528658,fun f=>if f=223 then 2/116916222 else if f=19423 then 2/123528658 else if f=126943 then 2/16248702 else if f=524221 then 2/123528658 else if f=524287 then 2/16777182 else if f=4194271 then 2/33554166 else 0⟩)(kids:=[⟨8662657,0,1267650600228229401496703205376,{126943,524221,524287,4194271,8662657}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v105
  have v107:Impossible⟨524287,0,19807040628566084398385987584,{223,19423,126943,131071,524221,524287}⟩:= by
    apply certify(h:=⟨8662657,95424496,25,2/95424495,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/67108350 else if f=524221 then 2/95424495 else if f=524287 then 2/16777182 else 0⟩)(kids:=[⟨1048573,0,39614081257132168796771975168,{223,19423,126943,131071,524221,1048573}⟩,⟨4194271,0,633825300114114700748351602688,{223,19423,126943,524221,524287,4194271}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v104
    · exact v106
  have v108:Impossible⟨524221,0,37778931862957161709568,{223,19423,126943,131071,524221}⟩:= by
    apply certify(h:=⟨4194271,30453807,23,2/30453806,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=524221 then 2/30453806 else 0⟩)(kids:=[⟨524287,0,19807040628566084398385987584,{223,19423,126943,131071,524221,524287}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v107
  have v109:Impossible⟨1048573,0,19807040628566084398385987584,{223,19423,126943,131071,262111,1048573}⟩:= by
    apply certify(h:=⟨4194271,49953506,23,2/49953505,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=262111 then 2/49953505 else if f=1048573 then 2/49953505 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v110:Impossible⟨524287,0,9903520314283042199192993792,{223,19423,126943,131071,262111,524287}⟩:= by
    apply certify(h:=⟨4194271,33834814,23,2/33834813,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=262111 then 2/33834813 else if f=524287 then 2/16777182 else 0⟩)(kids:=[⟨1048573,0,19807040628566084398385987584,{223,19423,126943,131071,262111,1048573}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v109
  have v111:Impossible⟨262111,0,18889465931478580854784,{223,19423,126943,131071,262111}⟩:= by
    apply certify(h:=⟨4194271,18507556,23,2/18507555,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=262111 then 2/18507555 else 0⟩)(kids:=[⟨524221,0,37778931862957161709568,{223,19423,126943,131071,524221}⟩,⟨524287,0,9903520314283042199192993792,{223,19423,126943,131071,262111,524287}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v108
    · exact v110
  have v112:Impossible⟨131071,0,590295810358705651712,{223,8191,19423,126943,131071}⟩:= by
    apply certify(h:=⟨524287,10371026,19,2/10371025,fun f=>if f=223 then 2/8662656 else if f=8191 then 2/1048446 else if f=19423 then 2/8662656 else if f=126943 then 2/10371025 else if f=131071 then 2/4194270 else 0⟩)(kids:=[⟨155383,0,4722366482869645213696,{223,8191,126943,131071,155383}⟩,⟨262111,0,18889465931478580854784,{223,19423,126943,131071,262111}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v95
    · exact v111
  have v113:Impossible⟨1048573,0,2417851639229258349412352,{223,126943,155383,524221,1048573}⟩:= by
    apply certify(h:=⟨16248703,69875454,25,2/69875453,fun f=>if f=223 then 2/69875453 else if f=126943 then 2/16248702 else if f=155383 then 2/69875453 else if f=524221 then 2/69875453 else if f=1048573 then 2/69875453 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v114:Impossible⟨524287,0,1208925819614629174706176,{223,126943,155383,524221,524287}⟩:= by
    apply certify(h:=⟨16248703,40148445,25,2/40148444,fun f=>if f=223 then 2/40148444 else if f=126943 then 2/16248702 else if f=155383 then 2/40148444 else if f=524221 then 2/40148444 else if f=524287 then 2/16777182 else 0⟩)(kids:=[⟨1048573,0,2417851639229258349412352,{223,126943,155383,524221,1048573}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v113
  have v115:Impossible⟨524221,0,2305843009213693952,{223,126943,155383,524221}⟩:= by
    apply certify(h:=⟨16248703,19281638,25,2/19281637,fun f=>if f=223 then 2/19281637 else if f=126943 then 2/16248702 else if f=155383 then 2/19281637 else if f=524221 then 2/19281637 else 0⟩)(kids:=[⟨524287,0,1208925819614629174706176,{223,126943,155383,524221,524287}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v114
  have v116:Impossible⟨262111,0,1152921504606846976,{223,126943,155383,262111}⟩:= by
    apply certify(h:=⟨524287,13208718,19,2/13208717,fun f=>if f=223 then 2/13208717 else if f=126943 then 2/13208717 else if f=155383 then 2/13208717 else if f=262111 then 2/13208717 else 0⟩)(kids:=[⟨524221,0,2305843009213693952,{223,126943,155383,524221}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v115
  have v117:Impossible⟨155383,0,36028797018963968,{223,8191,126943,155383}⟩:= by
    apply certify(h:=⟨524287,8103937,19,2/8103936,fun f=>if f=223 then 2/8103936 else if f=8191 then 2/1048446 else if f=126943 then 2/8103936 else if f=155383 then 2/8103936 else 0⟩)(kids:=[⟨262111,0,1152921504606846976,{223,126943,155383,262111}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v116
  have v118:Impossible⟨126943,0,4503599627370496,{223,8191,19423,126943}⟩:= by
    apply certify(h:=⟨262111,4905763,19,2/4905762,fun f=>if f=223 then 2/4905762 else if f=8191 then 2/262110 else if f=19423 then 2/4905762 else if f=126943 then 2/4905762 else 0⟩)(kids:=[⟨131071,0,590295810358705651712,{223,8191,19423,126943,131071}⟩,⟨155383,0,36028797018963968,{223,8191,126943,155383}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v112
    · exact v117
  have v119:Impossible⟨4194271,0,633825300114114700748351602688,{155383,524221,1048573,1769281,4194271}⟩:= by
    apply certify(h:=⟨14154247,122869984,25,2/122869983,fun f=>if f=155383 then 2/122869983 else if f=524221 then 2/122869983 else if f=1048573 then 2/122869983 else if f=1769281 then 2/14154246 else if f=4194271 then 2/33554166 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v120:Impossible⟨1769281,0,19807040628566084398385987584,{131071,155383,524221,1048573,1769281}⟩:= by
    apply certify(h:=⟨14154247,92697325,25,2/92697324,fun f=>if f=131071 then 2/67108350 else if f=155383 then 2/92697324 else if f=524221 then 2/92697324 else if f=1048573 then 2/92697324 else if f=1769281 then 2/14154246 else 0⟩)(kids:=[⟨4194271,0,633825300114114700748351602688,{155383,524221,1048573,1769281,4194271}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v119
  have v121:Impossible⟨2031103,0,5070602400912917605986812821504,{223,131071,155383,524221,1048573,2031103}⟩:= by
    apply certify(h:=⟨4194271,95807492,23,2/95807491,fun f=>if f=223 then 2/95807491 else if f=131071 then 2/4194270 else if f=155383 then 2/95807491 else if f=524221 then 2/95807491 else if f=1048573 then 2/95807491 else if f=2031103 then 2/16248822 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v122:Impossible⟨1048573,0,9903520314283042199192993792,{223,3967,131071,155383,524221,1048573}⟩:= by
    apply certify(h:=⟨4194271,65099832,23,2/65099831,fun f=>if f=223 then 2/7077126 else if f=3967 then 2/7077126 else if f=131071 then 2/4194270 else if f=155383 then 2/65099831 else if f=524221 then 2/65099831 else if f=1048573 then 2/65099831 else 0⟩)(kids:=[⟨1769281,0,19807040628566084398385987584,{131071,155383,524221,1048573,1769281}⟩,⟨2031103,0,5070602400912917605986812821504,{223,131071,155383,524221,1048573,2031103}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v120
    · exact v121
  have v123:Impossible⟨1769281,0,9903520314283042199192993792,{131071,155383,524221,524287,1769281}⟩:= by
    apply certify(h:=⟨4194271,46763523,23,2/46763522,fun f=>if f=131071 then 2/4194270 else if f=155383 then 2/46763522 else if f=524221 then 2/46763522 else if f=524287 then 2/16777182 else if f=1769281 then 2/14154246 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v124:Impossible⟨2031103,0,2535301200456458802993406410752,{223,131071,155383,524221,524287,2031103}⟩:= by
    apply certify(h:=⟨4194271,50064211,23,2/50064210,fun f=>if f=223 then 2/50064210 else if f=131071 then 2/4194270 else if f=155383 then 2/50064210 else if f=524221 then 2/50064210 else if f=524287 then 2/16777182 else if f=2031103 then 2/16248822 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v125:Impossible⟨524287,0,4951760157141521099596496896,{223,3967,131071,155383,524221,524287}⟩:= by
    apply certify(h:=⟨4194271,40164241,23,2/40164240,fun f=>if f=223 then 2/7077126 else if f=3967 then 2/7077126 else if f=131071 then 2/4194270 else if f=155383 then 2/40164240 else if f=524221 then 2/40164240 else if f=524287 then 2/16777182 else 0⟩)(kids:=[⟨1048573,0,9903520314283042199192993792,{223,3967,131071,155383,524221,1048573}⟩,⟨1769281,0,9903520314283042199192993792,{131071,155383,524221,524287,1769281}⟩,⟨2031103,0,2535301200456458802993406410752,{223,131071,155383,524221,524287,2031103}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl
    · exact v122
    · exact v123
    · exact v124
  have v126:Impossible⟨524221,0,9444732965739290427392,{223,3967,131071,155383,524221}⟩:= by
    apply certify(h:=⟨1769281,20467939,21,2/20467938,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=131071 then 2/4194270 else if f=155383 then 2/20467938 else if f=524221 then 2/20467938 else 0⟩)(kids:=[⟨524287,0,4951760157141521099596496896,{223,3967,131071,155383,524221,524287}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v125
  have v127:Impossible⟨1769281,0,9903520314283042199192993792,{131071,155383,262111,1048573,1769281}⟩:= by
    apply certify(h:=⟨4194271,31266407,23,2/31266406,fun f=>if f=131071 then 2/4194270 else if f=155383 then 2/31266406 else if f=262111 then 2/31266406 else if f=1048573 then 2/31266406 else if f=1769281 then 2/14154246 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v128:Impossible⟨1048573,0,4951760157141521099596496896,{223,3967,131071,155383,262111,1048573}⟩:= by
    apply certify(h:=⟨2031103,29038635,21,2/29038634,fun f=>if f=223 then 2/7077126 else if f=3967 then 2/2031102 else if f=131071 then 2/4194270 else if f=155383 then 2/29038634 else if f=262111 then 2/29038634 else if f=1048573 then 2/29038634 else 0⟩)(kids:=[⟨1769281,0,9903520314283042199192993792,{131071,155383,262111,1048573,1769281}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v127
  have v129:Impossible⟨524287,0,2475880078570760549798248448,{223,3967,131071,155383,262111,524287}⟩:= by
    apply certify(h:=⟨1769281,22740913,21,2/22740912,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=131071 then 2/4194270 else if f=155383 then 2/22740912 else if f=262111 then 2/22740912 else if f=524287 then 2/16777182 else 0⟩)(kids:=[⟨1048573,0,4951760157141521099596496896,{223,3967,131071,155383,262111,1048573}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v128
  have v130:Impossible⟨262111,0,4722366482869645213696,{223,3967,131071,155383,262111}⟩:= by
    apply certify(h:=⟨1769281,14275062,21,2/14275061,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=131071 then 2/4194270 else if f=155383 then 2/14275061 else if f=262111 then 2/14275061 else 0⟩)(kids:=[⟨524221,0,9444732965739290427392,{223,3967,131071,155383,524221}⟩,⟨524287,0,2475880078570760549798248448,{223,3967,131071,155383,262111,524287}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v126
    · exact v129
  have v131:Impossible⟨155383,0,147573952589676412928,{223,3967,8191,131071,155383}⟩:= by
    apply certify(h:=⟨524287,8893422,19,2/8893421,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/1048446 else if f=131071 then 2/4194270 else if f=155383 then 2/8893421 else 0⟩)(kids:=[⟨262111,0,4722366482869645213696,{223,3967,131071,155383,262111}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v130
  have v132:Impossible⟨131071,0,18446744073709551616,{223,3967,8191,19423,131071}⟩:= by
    apply certify(h:=⟨262111,5436279,19,2/5436278,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/262110 else if f=19423 then 2/5436278 else if f=131071 then 2/4194270 else 0⟩)(kids:=[⟨155383,0,147573952589676412928,{223,3967,8191,131071,155383}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v131
  have v133:Impossible⟨155383,0,1125899906842624,{223,3967,8191,155383}⟩:= by
    apply certify(h:=⟨262111,4507257,19,2/4507256,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/262110 else if f=155383 then 2/4507256 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v134:Impossible⟨19423,0,140737488355328,{223,3967,8191,19423}⟩:= by
    apply certify(h:=⟨262111,3307875,19,2/3307874,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/262110 else if f=19423 then 2/3307874 else 0⟩)(kids:=[⟨126943,0,4503599627370496,{223,8191,19423,126943}⟩,⟨131071,0,18446744073709551616,{223,3967,8191,19423,131071}⟩,⟨155383,0,1125899906842624,{223,3967,8191,155383}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl
    · exact v118
    · exact v132
    · exact v133
  have v135:Impossible⟨8191,0,4398046511104,{223,607,3967,8191}⟩:= by
    apply certify(h:=⟨126943,1057276,17,2/1057275,fun f=>if f=223 then 2/1057275 else if f=607 then 2/1057275 else if f=3967 then 2/126942 else if f=8191 then 2/262110 else 0⟩)(kids:=[⟨16381,0,8796093022208,{223,607,3967,16381}⟩,⟨19423,0,140737488355328,{223,3967,8191,19423}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v52
    · exact v134
  have v136:Impossible⟨19423,0,17179869184,{223,3967,19423}⟩:= by
    apply certify(h:=⟨126943,478626,17,2/478625,fun f=>if f=223 then 2/478625 else if f=3967 then 2/126942 else if f=19423 then 2/155382 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v137:Impossible⟨3967,0,536870912,{223,607,3967}⟩:= by
    apply certify(h:=⟨126943,354024,17,2/354023,fun f=>if f=223 then 2/354023 else if f=607 then 2/354023 else if f=3967 then 2/126942 else 0⟩)(kids:=[⟨7933,0,1073741824,{223,607,7933}⟩,⟨8191,0,4398046511104,{223,607,3967,8191}⟩,⟨19423,0,17179869184,{223,3967,19423}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl
    · exact v44
    · exact v135
    · exact v136
  have v138:Impossible⟨16381,0,68719476736,{31,223,607,16381}⟩:= by
    apply certify(h:=⟨19423,300034,15,2/300033,fun f=>if f=31 then 2/37632 else if f=223 then 2/300033 else if f=607 then 2/19422 else if f=16381 then 2/300033 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v139:Impossible⟨8191,0,34359738368,{31,223,607,8191}⟩:= by
    apply certify(h:=⟨19423,244154,15,2/244153,fun f=>if f=31 then 2/37632 else if f=223 then 2/244153 else if f=607 then 2/19422 else if f=8191 then 2/244153 else 0⟩)(kids:=[⟨16381,0,68719476736,{31,223,607,16381}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v138
  have v140:Impossible⟨607,0,4194304,{31,223,607}⟩:= by
    apply certify(h:=⟨19423,155662,15,2/155661,fun f=>if f=31 then 2/37632 else if f=223 then 2/155661 else if f=607 then 2/19422 else 0⟩)(kids:=[⟨991,0,134217728,{223,607,991}⟩,⟨1213,0,8388608,{31,223,1213}⟩,⟨1783,0,33554432,{31,607,1783}⟩,⟨3967,0,536870912,{223,607,3967}⟩,⟨8191,0,34359738368,{31,223,607,8191}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact v26
    · exact v27
    · exact v28
    · exact v137
    · exact v139
  have v141:Impossible⟨7927,0,268435456,{19,1783,7927}⟩:= by
    apply certify(h:=⟨8191,174828,13,2/174827,fun f=>if f=19 then 2/174827 else if f=1783 then 2/174827 else if f=7927 then 2/174827 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v142:Impossible⟨1783,0,33554432,{19,991,1783}⟩:= by
    apply certify(h:=⟨8191,132959,13,2/132958,fun f=>if f=19 then 2/37656 else if f=991 then 2/37656 else if f=1783 then 2/132958 else 0⟩)(kids:=[⟨7927,0,268435456,{19,1783,7927}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v141
  have v143:Impossible⟨991,0,4194304,{19,223,991}⟩:= by
    apply certify(h:=⟨7927,64414,13,2/64413,fun f=>if f=19 then 2/37656 else if f=223 then 2/64413 else if f=991 then 2/7926 else 0⟩)(kids:=[⟨1783,0,33554432,{19,991,1783}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v142
  have v144:Impossible⟨1783,0,1048576,{19,31,1783}⟩:= by
    apply certify(h:=⟨3967,45632,13,2/45631,fun f=>if f=19 then 2/45631 else if f=31 then 2/3966 else if f=1783 then 2/45631 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v145:Impossible⟨223,0,131072,{19,31,223}⟩:= by
    apply certify(h:=⟨3967,33434,13,2/33433,fun f=>if f=19 then 2/33433 else if f=31 then 2/3966 else if f=223 then 2/33433 else 0⟩)(kids:=[⟨607,0,4194304,{31,223,607}⟩,⟨991,0,4194304,{19,223,991}⟩,⟨1783,0,1048576,{19,31,1783}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl
    · exact v140
    · exact v143
    · exact v144
  have v146:Impossible⟨1213,0,524288,{433,1213}⟩:= by
    apply certify(h:=⟨3463,33490,13,2/33489,fun f=>if f=433 then 2/3462 else if f=1213 then 2/33489 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v147:Impossible⟨607,0,262144,{433,607}⟩:= by
    apply certify(h:=⟨3463,22955,13,2/22954,fun f=>if f=433 then 2/3462 else if f=607 then 2/19422 else 0⟩)(kids:=[⟨1213,0,524288,{433,1213}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v146
  have v148:Impossible⟨433,0,8192,{19,433}⟩:= by
    apply certify(h:=⟨3463,14104,13,2/14103,fun f=>if f=19 then 2/14103 else if f=433 then 2/3462 else 0⟩)(kids:=[⟨607,0,262144,{433,607}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v147
  have v149:Impossible⟨991,0,4194304,{7,607,991}⟩:= by
    apply certify(h:=⟨1213,17913,11,2/17912,fun f=>if f=7 then 2/3582 else if f=607 then 2/1212 else if f=991 then 2/7926 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v150:Impossible⟨607,0,131072,{7,31,607}⟩:= by
    apply certify(h:=⟨1213,14251,11,2/14250,fun f=>if f=7 then 2/3582 else if f=31 then 2/3966 else if f=607 then 2/1212 else 0⟩)(kids:=[⟨991,0,4194304,{7,607,991}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v149
  have v151:Impossible⟨991,0,131072,{7,19,991}⟩:= by
    apply certify(h:=⟨1063,12622,11,2/12621,fun f=>if f=7 then 2/1062 else if f=19 then 2/1062 else if f=991 then 2/7926 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v152:Impossible⟨31,0,4096,{7,19,31}⟩:= by
    apply certify(h:=⟨1063,10690,11,2/10689,fun f=>if f=7 then 2/1062 else if f=19 then 2/1062 else if f=31 then 2/3966 else 0⟩)(kids:=[⟨37,0,8192,{7,31,37}⟩,⟨61,0,8192,{7,19,61}⟩,⟨127,0,524288,{7,19,31,127}⟩,⟨151,0,32768,{7,31,151}⟩,⟨223,0,131072,{19,31,223}⟩,⟨433,0,8192,{19,433}⟩,⟨607,0,131072,{7,31,607}⟩,⟨991,0,131072,{7,19,991}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact v21
    · exact v22
    · exact v24
    · exact v25
    · exact v145
    · exact v148
    · exact v150
    · exact v151
  have v153:Impossible⟨73,0,512,{7,73}⟩:= abundant _(by decide +kernel)
  have v154:Impossible⟨223,0,1048576,{37,127,223}⟩:= abundant _(by decide +kernel)
  have v155:Impossible⟨127,0,32768,{7,37,127}⟩:= by
    apply certify(h:=⟨1777,18421,11,2/18420,fun f=>if f=7 then 2/1776 else if f=37 then 2/8286 else if f=127 then 2/1776 else 0⟩)(kids:=[⟨223,0,1048576,{37,127,223}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v154
  have v156:Impossible⟨223,0,8192,{37,223}⟩:= by
    apply certify(h:=⟨1783,8391,11,2/8390,fun f=>if f=37 then 2/8390 else if f=223 then 2/1782 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v157:Impossible⟨37,0,256,{7,37}⟩:= by
    apply certify(h:=⟨3583,5181,13,2/5180,fun f=>if f=7 then 2/3582 else if f=37 then 2/5180 else 0⟩)(kids:=[⟨73,0,512,{7,73}⟩,⟨127,0,32768,{7,37,127}⟩,⟨223,0,8192,{37,223}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl
    · exact v153
    · exact v155
    · exact v156
  have v158:Impossible⟨127,0,16384,{7,19,127}⟩:= by
    apply certify(h:=⟨151,2333,9,2/2332,fun f=>if f=7 then 2/222 else if f=19 then 2/150 else if f=127 then 2/1776 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v159:Impossible⟨19,0,128,{7,19}⟩:= by
    apply certify(h:=⟨151,1597,9,2/1596,fun f=>if f=7 then 2/222 else if f=19 then 2/150 else 0⟩)(kids:=[⟨31,0,4096,{7,19,31}⟩,⟨37,0,256,{7,37}⟩,⟨127,0,16384,{7,19,127}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl
    · exact v152
    · exact v157
    · exact v158
  have v160:Impossible⟨487,0,4294967296,{127,223,313,487}⟩:= by
    apply certify(h:=⟨1783,15677,11,2/15676,fun f=>if f=127 then 2/15676 else if f=223 then 2/1782 else if f=313 then 2/2502 else if f=487 then 2/15582 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v161:Impossible⟨313,0,536870912,{61,127,223,313}⟩:= by
    apply certify(h:=⟨1783,11202,11,2/11201,fun f=>if f=61 then 2/1950 else if f=127 then 2/11201 else if f=223 then 2/1782 else if f=313 then 2/2502 else 0⟩)(kids:=[⟨487,0,4294967296,{127,223,313,487}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v160
  have v162:Impossible⟨487,0,2147483648,{127,157,223,487}⟩:= by
    apply certify(h:=⟨1783,9672,11,2/9671,fun f=>if f=127 then 2/9671 else if f=157 then 2/5022 else if f=223 then 2/1782 else if f=487 then 2/9671 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v163:Impossible⟨223,0,268435456,{61,127,157,223}⟩:= by
    apply certify(h:=⟨1783,7764,11,2/7763,fun f=>if f=61 then 2/1950 else if f=127 then 2/7763 else if f=157 then 2/5022 else if f=223 then 2/1782 else 0⟩)(kids:=[⟨313,0,536870912,{61,127,223,313}⟩,⟨487,0,2147483648,{127,157,223,487}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v161
    · exact v162
  have v164:Impossible⟨487,0,134217728,{7,127,313,487}⟩:= by
    apply certify(h:=⟨1777,8382,11,2/8381,fun f=>if f=7 then 2/1776 else if f=127 then 2/1776 else if f=313 then 2/2502 else if f=487 then 2/8381 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v165:Impossible⟨313,0,16777216,{7,61,127,313}⟩:= by
    apply certify(h:=⟨853,6912,11,2/6911,fun f=>if f=7 then 2/852 else if f=61 then 2/852 else if f=127 then 2/1776 else if f=313 then 2/2502 else 0⟩)(kids:=[⟨487,0,134217728,{7,127,313,487}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v164
  have v166:Impossible⟨157,0,8388608,{7,61,127,157}⟩:= by
    apply certify(h:=⟨487,5434,9,2/5433,fun f=>if f=7 then 2/852 else if f=61 then 2/486 else if f=127 then 2/1776 else if f=157 then 2/5022 else 0⟩)(kids:=[⟨223,0,268435456,{61,127,157,223}⟩,⟨313,0,16777216,{7,61,127,313}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v163
    · exact v165
  have v167:Impossible⟨223,0,134217728,{61,79,127,223}⟩:= by
    apply certify(h:=⟨487,4829,9,2/4828,fun f=>if f=61 then 2/486 else if f=79 then 2/630 else if f=127 then 2/4828 else if f=223 then 2/1782 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v168:Impossible⟨127,0,4194304,{7,61,79,127}⟩:= by
    apply certify(h:=⟨487,3818,9,2/3817,fun f=>if f=7 then 2/852 else if f=61 then 2/486 else if f=79 then 2/630 else if f=127 then 2/1776 else 0⟩)(kids:=[⟨157,0,8388608,{7,61,127,157}⟩,⟨223,0,134217728,{61,79,127,223}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v166
    · exact v167
  have v169:Impossible⟨223,0,2097152,{61,157,223}⟩:= by
    apply certify(h:=⟨313,3882,9,2/3881,fun f=>if f=61 then 2/486 else if f=157 then 2/312 else if f=223 then 2/1782 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v170:Impossible⟨157,0,65536,{7,61,157}⟩:= by
    apply certify(h:=⟨313,3123,9,2/3122,fun f=>if f=7 then 2/852 else if f=61 then 2/486 else if f=157 then 2/312 else 0⟩)(kids:=[⟨223,0,2097152,{61,157,223}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v169
  have v171:Impossible⟨79,0,32768,{7,61,79}⟩:= by
    apply certify(h:=⟨223,2447,9,2/2446,fun f=>if f=7 then 2/222 else if f=61 then 2/486 else if f=79 then 2/630 else 0⟩)(kids:=[⟨127,0,4194304,{7,61,79,127}⟩,⟨157,0,65536,{7,61,157}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v168
    · exact v170
  have v172:Impossible⟨139,0,1048576,{61,127,139}⟩:= by
    apply certify(h:=⟨277,2668,9,2/2667,fun f=>if f=61 then 2/486 else if f=127 then 2/2667 else if f=139 then 2/276 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v173:Impossible⟨127,0,262144,{5,7,61,127}⟩:= by
    apply certify(h:=⟨223,2410,9,2/2409,fun f=>if f=5 then 2/1278 else if f=7 then 2/222 else if f=61 then 2/486 else if f=127 then 2/1776 else 0⟩)(kids:=[⟨139,0,1048576,{61,127,139}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v172
  have v174:Impossible⟨61,0,2048,{5,7,61}⟩:= by
    apply certify(h:=⟨139,1718,9,2/1717,fun f=>if f=5 then 2/138 else if f=7 then 2/138 else if f=61 then 2/486 else 0⟩)(kids:=[⟨79,0,32768,{7,61,79}⟩,⟨127,0,262144,{5,7,61,127}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v171
    · exact v173
  have v175:Impossible⟨127,0,2097152,{7,31,79,127}⟩:= by
    apply certify(h:=⟨157,2177,9,2/2176,fun f=>if f=7 then 2/222 else if f=31 then 2/432 else if f=79 then 2/156 else if f=127 then 2/1776 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v176:Impossible⟨79,0,16384,{7,31,79}⟩:= by
    apply certify(h:=⟨157,1582,9,2/1581,fun f=>if f=7 then 2/222 else if f=31 then 2/432 else if f=79 then 2/156 else 0⟩)(kids:=[⟨127,0,2097152,{7,31,79,127}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v175
  have v177:Impossible⟨31,0,1024,{5,7,31}⟩:= by
    apply certify(h:=⟨127,1246,7,2/1245,fun f=>if f=5 then 2/138 else if f=7 then 2/138 else if f=31 then 2/432 else 0⟩)(kids:=[⟨61,0,2048,{5,7,61}⟩,⟨79,0,16384,{7,31,79}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v174
    · exact v176
  have v178:Impossible⟨7,0,32,{5,7}⟩:= by
    apply certify(h:=⟨79,701,7,2/700,fun f=>if f=5 then 2/78 else if f=7 then 2/138 else 0⟩)(kids:=[⟨13,0,64,{5,13}⟩,⟨19,0,128,{7,19}⟩,⟨31,0,1024,{5,7,31}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl
    · exact v20
    · exact v159
    · exact v177
  have v179:Impossible⟨19,0,16,{19}⟩:= by
    apply certify(h:=⟨31,317,5,2/316,fun f=>if f=19 then 2/36 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v180:Impossible⟨5,0,4,{5}⟩:= by
    apply certify(h:=⟨31,251,5,2/250,fun f=>if f=5 then 2/78 else 0⟩)(kids:=[⟨7,0,32,{5,7}⟩,⟨19,0,16,{19}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v178
    · exact v179
  have v181:Impossible⟨103,0,262144,{43,61,103}⟩:= by
    apply certify(h:=⟨127,2357,7,2/2356,fun f=>if f=43 then 2/2356 else if f=61 then 2/486 else if f=103 then 2/822 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v182:Impossible⟨61,0,32768,{13,43,61}⟩:= by
    apply certify(h:=⟨127,1794,7,2/1793,fun f=>if f=13 then 2/1116 else if f=43 then 2/1116 else if f=61 then 2/486 else 0⟩)(kids:=[⟨103,0,262144,{43,61,103}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v181
  have v183:Impossible⟨43,0,16384,{13,31,43}⟩:= by
    apply certify(h:=⟨103,1284,7,2/1283,fun f=>if f=13 then 2/102 else if f=31 then 2/990 else if f=43 then 2/1116 else 0⟩)(kids:=[⟨61,0,32768,{13,43,61}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v182
  have v184:Impossible⟨61,0,8192,{11,13,61}⟩:= by
    apply certify(h:=⟨103,1150,7,2/1149,fun f=>if f=11 then 2/570 else if f=13 then 2/102 else if f=61 then 2/486 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v185:Impossible⟨31,0,4096,{11,13,31}⟩:= by
    apply certify(h:=⟨103,921,7,2/920,fun f=>if f=11 then 2/570 else if f=13 then 2/102 else if f=31 then 2/920 else 0⟩)(kids:=[⟨43,0,16384,{13,31,43}⟩,⟨61,0,8192,{11,13,61}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v183
    · exact v184
  have v186:Impossible⟨13,0,128,{11,13}⟩:= by
    apply certify(h:=⟨43,573,7,2/572,fun f=>if f=11 then 2/42 else if f=13 then 2/102 else 0⟩)(kids:=[⟨31,0,4096,{11,13,31}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v185
  have v187:Impossible⟨11,0,64,{7,11}⟩:= by
    apply certify(h:=⟨31,356,5,2/355,fun f=>if f=7 then 2/222 else if f=11 then 2/42 else 0⟩)(kids:=[⟨13,0,128,{11,13}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v186
  have v188:Impossible⟨13,1,32,{13}⟩:= by
    apply certify(h:=⟨31,335,5,2/46,fun f=>if f=13 then 2/102 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v189:Impossible⟨7,1,16,{7}⟩:= by
    apply certify(h:=⟨23,253,5,2/22,fun f=>if f=7 then 2/40 else 0⟩)(kids:=[⟨11,0,64,{7,11}⟩,⟨13,1,32,{13}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v187
    · exact v188
  have v190:Impossible⟨3,1,2,∅⟩:= by
    apply certify(h:=⟨11,151,5,2/10,fun f=>0⟩)(kids:=[⟨5,0,4,{5}⟩,⟨7,1,16,{7}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v180
    · exact v189
  exact v190
end SevenComponents

/-! Explicit finite component certificates. Each closed finite test is checked by the kernel. -/
namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem charge2_impossible:Impossible⟨3,2,8,∅⟩:= by
  have v191:Impossible⟨5,1,16,{5}⟩:= abundant _(by decide +kernel)
  have v192:Impossible⟨7,2,64,{7}⟩:= abundant _(by decide +kernel)
  have v193:Impossible⟨31,1,1024,{11,31}⟩:= abundant _(by decide +kernel)
  have v194:Impossible⟨47,0,2048,{43,47}⟩:= abundant _(by decide +kernel)
  have v195:Impossible⟨127,1,16384,{43,127}⟩:= abundant _(by decide +kernel)
  have v196:Impossible⟨191,0,8192,{43,191}⟩:= by
    apply certify(h:=⟨5503,23466,13,2/23465,fun f=>if f=43 then 2/5502 else if f=191 then 2/23465 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v197:Impossible⟨257,0,256,{257}⟩:= by
    apply certify(h:=⟨4111,12851,13,2/12850,fun f=>if f=257 then 2/4110 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v198:Impossible⟨383,0,16384,{43,383}⟩:= by
    apply certify(h:=⟨1531,11626,11,2/11625,fun f=>if f=43 then 2/5502 else if f=383 then 2/1530 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v199:Impossible⟨43,1,128,{43}⟩:= by
    apply certify(h:=⟨1031,7741,11,2/6142,fun f=>if f=43 then 2/1030 else 0⟩)(kids:=[⟨47,0,2048,{43,47}⟩,⟨127,1,16384,{43,127}⟩,⟨191,0,8192,{43,191}⟩,⟨257,0,256,{257}⟩,⟨383,0,16384,{43,383}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact v194
    · exact v195
    · exact v196
    · exact v197
    · exact v198
  have v200:Impossible⟨6007,0,8388608,{11,127,6007}⟩:= by
    apply certify(h:=⟨8191,185249,13,2/185248,fun f=>if f=11 then 2/185248 else if f=127 then 2/185248 else if f=6007 then 2/185248 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v201:Impossible⟨751,0,1048576,{11,127,751}⟩:= by
    apply certify(h:=⟨8191,128617,13,2/128616,fun f=>if f=11 then 2/128616 else if f=127 then 2/128616 else if f=751 then 2/128616 else 0⟩)(kids:=[⟨6007,0,8388608,{11,127,6007}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v200
  have v202:Impossible⟨1033,0,131072,{127,1033}⟩:= by
    apply certify(h:=⟨8191,66147,13,2/66146,fun f=>if f=127 then 2/66146 else if f=1033 then 2/8262 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v203:Impossible⟨127,0,65536,{11,47,127}⟩:= by
    apply certify(h:=⟨8191,37367,13,2/37366,fun f=>if f=11 then 2/37366 else if f=47 then 2/37366 else if f=127 then 2/37366 else 0⟩)(kids:=[⟨751,0,1048576,{11,127,751}⟩,⟨1033,0,131072,{127,1033}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v201
    · exact v202
  have v204:Impossible⟨47,0,512,{11,47}⟩:= by
    apply certify(h:=⟨751,6205,11,2/6204,fun f=>if f=11 then 2/1032 else if f=47 then 2/750 else 0⟩)(kids:=[⟨127,0,65536,{11,47,127}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v203
  have v205:Impossible⟨131,0,16384,{127,131}⟩:= by
    apply certify(h:=⟨523,3946,11,2/3945,fun f=>if f=127 then 2/3945 else if f=131 then 2/522 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v206:Impossible⟨191,0,262144,{11,127,191}⟩:= by
    apply certify(h:=⟨3990,3989,13,2/3988,fun f=>if f=11 then 2/3988 else if f=127 then 2/3988 else if f=191 then 2/3988 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v207:Impossible⟨127,1,4096,{11,127}⟩:= by
    apply certify(h:=⟨263,3089,9,2/382,fun f=>if f=11 then 2/262 else if f=127 then 2/760 else 0⟩)(kids:=[⟨131,0,16384,{127,131}⟩,⟨191,0,262144,{11,127,191}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v205
    · exact v206
  have v208:Impossible⟨131,0,128,{131}⟩:= by
    apply certify(h:=⟨523,2184,11,2/2183,fun f=>if f=131 then 2/522 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v209:Impossible⟨11,1,32,{11}⟩:= by
    apply certify(h:=⟨191,1981,9,2/190,fun f=>if f=11 then 2/262 else 0⟩)(kids:=[⟨31,1,1024,{11,31}⟩,⟨43,1,128,{43}⟩,⟨47,0,512,{11,47}⟩,⟨127,1,4096,{11,127}⟩,⟨131,0,128,{131}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact v193
    · exact v199
    · exact v204
    · exact v207
    · exact v208
  have v210:Impossible⟨67,0,4096,{61,67}⟩:= abundant _(by decide +kernel)
  have v211:Impossible⟨487,0,16777216,{127,271,487}⟩:= abundant _(by decide +kernel)
  have v212:Impossible⟨541,0,4194304,{61,127,541}⟩:= abundant _(by decide +kernel)
  have v213:Impossible⟨1951,0,67108864,{127,271,1951}⟩:= by
    apply certify(h:=⟨8191,121447,13,2/121446,fun f=>if f=127 then 2/121446 else if f=271 then 2/34686 else if f=1951 then 2/15606 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v214:Impossible⟨271,0,2097152,{61,127,271}⟩:= by
    apply certify(h:=⟨8191,64316,13,2/64315,fun f=>if f=61 then 2/15492 else if f=127 then 2/15492 else if f=271 then 2/34686 else 0⟩)(kids:=[⟨487,0,16777216,{127,271,487}⟩,⟨541,0,4194304,{61,127,541}⟩,⟨1951,0,67108864,{127,271,1951}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl
    · exact v211
    · exact v212
    · exact v213
  have v215:Impossible⟨1087,0,67108864,{127,487,1087}⟩:= by
    apply certify(h:=⟨8191,38894,13,2/38893,fun f=>if f=127 then 2/38893 else if f=487 then 2/15582 else if f=1087 then 2/38893 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v216:Impossible⟨487,0,1048576,{17,127,487}⟩:= by
    apply certify(h:=⟨8191,25762,13,2/25761,fun f=>if f=17 then 2/25761 else if f=127 then 2/25761 else if f=487 then 2/15582 else 0⟩)(kids:=[⟨1087,0,67108864,{127,487,1087}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v215
  have v217:Impossible⟨127,0,131072,{17,61,127}⟩:= by
    apply certify(h:=⟨1087,14704,11,2/14703,fun f=>if f=17 then 2/1086 else if f=61 then 2/1950 else if f=127 then 2/14703 else 0⟩)(kids:=[⟨271,0,2097152,{61,127,271}⟩,⟨487,0,1048576,{17,127,487}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v214
    · exact v216
  have v218:Impossible⟨487,0,131072,{271,487}⟩:= by
    apply certify(h:=⟨541,8750,11,2/8749,fun f=>if f=271 then 2/540 else if f=487 then 2/8749 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v219:Impossible⟨271,0,16384,{61,271}⟩:= by
    apply certify(h:=⟨541,6748,11,2/6747,fun f=>if f=61 then 2/1950 else if f=271 then 2/540 else 0⟩)(kids:=[⟨487,0,131072,{271,487}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v218
  have v220:Impossible⟨61,0,1024,{17,61}⟩:= by
    apply certify(h:=⟨487,4787,9,2/4786,fun f=>if f=17 then 2/1086 else if f=61 then 2/486 else 0⟩)(kids:=[⟨67,0,4096,{61,67}⟩,⟨127,0,131072,{17,61,127}⟩,⟨271,0,16384,{61,271}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl
    · exact v210
    · exact v217
    · exact v219
  have v221:Impossible⟨127,0,262144,{31,67,127}⟩:= by
    apply certify(h:=⟨991,11294,11,2/11293,fun f=>if f=31 then 2/990 else if f=67 then 2/2142 else if f=127 then 2/7872 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v222:Impossible⟨67,0,2048,{31,67}⟩:= by
    apply certify(h:=⟨991,4298,11,2/4297,fun f=>if f=31 then 2/990 else if f=67 then 2/2142 else 0⟩)(kids:=[⟨127,0,262144,{31,67,127}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v221
  have v223:Impossible⟨127,0,65536,{17,31,127}⟩:= by
    apply certify(h:=⟨271,3364,9,2/3363,fun f=>if f=17 then 2/270 else if f=31 then 2/990 else if f=127 then 2/3363 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v224:Impossible⟨31,0,512,{17,31}⟩:= by
    apply certify(h:=⟨271,2109,9,2/2108,fun f=>if f=17 then 2/270 else if f=31 then 2/990 else 0⟩)(kids:=[⟨61,0,1024,{17,61}⟩,⟨67,0,2048,{31,67}⟩,⟨127,0,65536,{17,31,127}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl
    · exact v220
    · exact v222
    · exact v223
  have v225:Impossible⟨17,0,16,{17}⟩:= by
    apply certify(h:=⟨67,851,7,2/850,fun f=>if f=17 then 2/66 else 0⟩)(kids:=[⟨31,0,512,{17,31}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v224
  have v226:Impossible⟨61,1,8192,{47,61}⟩:= by
    apply certify(h:=⟨127,1473,7,2/190,fun f=>if f=47 then 2/280 else if f=61 then 2/486 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v227:Impossible⟨47,1,4096,{31,47}⟩:= by
    apply certify(h:=⟨127,1113,7,2/190,fun f=>if f=31 then 2/742 else if f=47 then 2/280 else 0⟩)(kids:=[⟨61,1,8192,{47,61}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl
    · exact v226
  have v228:Impossible⟨61,2,512,{61}⟩:= by
    apply certify(h:=⟨71,1039,7,2/140,fun f=>if f=61 then 2/486 else 0⟩)(kids:=[])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    simp
  have v229:Impossible⟨31,2,256,{31}⟩:= by
    apply certify(h:=⟨71,850,7,2/140,fun f=>if f=31 then 2/556 else 0⟩)(kids:=[⟨47,1,4096,{31,47}⟩,⟨61,2,512,{61}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl
    · exact v227
    · exact v228
  have v230:Impossible⟨3,2,8,∅⟩:= by
    apply certify(h:=⟨47,541,7,2/46,fun f=>0⟩)(kids:=[⟨5,1,16,{5}⟩,⟨7,2,64,{7}⟩,⟨11,1,32,{11}⟩,⟨17,0,16,{17}⟩,⟨31,2,256,{31}⟩])(by decide +kernel)(by decide +kernel)(by decide +kernel)
    intro q hq
    simp only[List.mem_cons,List.not_mem_nil,or_false]at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact v191
    · exact v192
    · exact v209
    · exact v225
    · exact v229
  exact v230
end SevenComponents

namespace SevenComponents
open Finset

theorem component_input:∀(h m F:ℕ)(P:Finset ℕ),h=1 ∨ h=2 → 0<F →
    (2:ℚ)^m ≤(1+1/(2:ℚ)^100)*F →(F:ℚ)≤(1+2/(2:ℚ)^100)*(2:ℚ)^m →
    (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))→
    F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p)→ False:= by
  intro h m F P choice pos lo hi pr eq
  have real:Realizes⟨3,h,2^((3^h).log2),∅⟩:=
    ⟨F,m,P,pos,lo,hi,fun p hp=>⟨(pr p hp).1,(pr p hp).2.1,(pr p hp).2⟩,by simp,by simpa using eq⟩
  rcases choice with rfl|rfl
  · exact charge1_impossible real
  · exact charge2_impossible real

theorem multiplier_bound(unfeasible:∀(h m F:ℕ)(P:Finset ℕ),h=1 ∨ h=2 → 0<F →
    (2:ℚ)^m ≤(1+1/(2:ℚ)^100)*F →(F:ℚ)≤(1+2/(2:ℚ)^100)*(2:ℚ)^m →
    (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))→
    F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p)→ False)
    {T n:ℕ}(perfect:Erdos1052.IsUnitaryPerfect n)
    (rep:∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)(seven:n.factorization 3=7)
    (tbig:100≤T)(zero:∀(G Y:ℕ)(P:Finset ℕ),2^T≤Y →(2^T+1)*G=2^T*Y+1 →
    (∀p∈P,p.Prime ∧ 3<p)→(∃v:ℕ,Y=2^v)→ G*(∏p∈P,(p+1))=Y*(∏p∈P,p)→ False)
    (res:padicValNat 2 n%(2*T)=T):padicValNat 2 n ≤ T:= by
  classical
  let a:=padicValNat 2 n
  change a%(2*T)=T at res
  change a≤T
  by_contra! greater
  let m:=a/(2*T)
  have hm:a=T*(2*m+1):= by
    have id:=Nat.mod_add_div a(2*T)
    rw[res]at id
    change T+2*T*m=a at id
    linear_combination -id
  have posm:0 < m:= by
    apply Nat.pos_of_ne_zero
    intro m0
    simp only[m0,mul_zero,zero_add,mul_one]at hm
    exact(Nat.ne_of_gt greater)hm
  have long:3*T≤a:= by nlinarith only[hm,Nat.mul_le_mul_left T posm]
  obtain⟨P,pr,balance⟩:=stripped perfect rep seven
  change(2^a+1)*256*(∏p∈P,(p+1))=2^(a+1)*243*(∏p∈P,p)at balance
  have raw:(2^a+1)*(∏p∈P,(p+1))=2^(a-7)*3^5*(∏p∈P,p):= by
    have pow:(2:ℕ)^(a+1)=256*2^(a-7):= by
      calc 2^(a+1)=2^(8+(a-7)):= by congr 1;omega
           _=256*2^(a-7):= by rw[pow_add];norm_num
    rw[pow]at balance
    apply Nat.eq_of_mul_eq_mul_left(by decide:0<256)
    linear_combination balance
  have fdiv:2^T+1∣2^a+1:= by
    have odd:Odd(2*m+1):=⟨m,rfl⟩
    have d:=odd.nat_add_dvd_pow_add_pow(2^T)1
    simpa only[one_pow,←pow_mul,←hm]using d
  obtain⟨G,fac⟩:=fdiv
  have eqFG:(2^T+1)*G*(∏p∈P,(p+1))=2^(a-7)*3^5*(∏p∈P,p):= by rw[←fac];exact raw
  obtain⟨L,R,_,un,C,D,cd,left,right⟩:=partition_source P(2^T+1)G _(fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩)eqFG
  obtain⟨u,h,hu,hh,cform,dform⟩:=dyadic_split cd
  have lp:L⊆P:= un ▸ subset_union_left
  have rp:R⊆P:= un ▸ subset_union_right
  have fl:= source_le(fun p hp=>(pr p(lp hp)).1.pos)left
  have gr:= source_le(fun p hp=>(pr p(rp hp)).1.pos)right
  rw[cform]at fl left
  rw[dform]at right
  have upper:(2^u*3^h)*G ≤ 2^(a-7)*3^5:=(Nat.mul_le_mul_left _ gr).trans_eq(by simpa[cform]using cd)
  have norm:= normalized hh tbig greater.le fac.symm fl upper
  have compnorm:a-7-u + level(5-h)=a-T:= by have:=(levels hh).2.2;omega
  obtain⟨gp,fl,fu,gl,gu⟩:= source_errors tbig greater.le fac.symm
  have ex(h u t F:ℕ)(S:Finset ℕ)(choice:h=1 ∨ h=2)(norm:u+level h=t)
      (pos:0<F)(lo:(2:ℚ)^t≤(1+1/(2:ℚ)^100)*F)(hi:(F:ℚ)≤(1+2/(2:ℚ)^100)*(2:ℚ)^t)
      (sp:∀p∈S,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))
      (e:F*(∏q∈S,(q+1))=2^u*3^h*(∏q∈S,q)):False:= by
    apply unfeasible h t F S choice pos lo hi sp
    rw[←norm,pow_add]
    change F*2^(level h)*(∏q∈S,(q+1))=2^u*2^(level h)*3^h*(∏q∈S,q)
    linear_combination 2^(level h)*e
  have lf:= fun ch => ex h u T(2^T+1)L ch norm(by positivity)(by exact_mod_cast fl)(by exact_mod_cast fu)(fun p hp=>pr p(lp hp))left
  have rf:= fun ch => ex(5-h)(a-7-u)(a-T)G R ch compnorm gp gl gu(fun p hp=>pr p(rp hp))right
  have hzero(hz:h=0):False:= by
    subst h
    have ll:level 0=0:= by decide
    rw[ll,Nat.add_zero]at norm
    simp[norm]at left
    have impossible:= source_le(fun p hp=>(pr p(lp hp)).1.pos)left
    omega
  have hfiv(hh5:h=5):False:= by
    subst h
    have l0:level(5-5)=0:= by decide
    rw[l0,Nat.add_zero]at compnorm
    simp only[Nat.sub_self,pow_zero,mul_one,compnorm]at right
    have twoT:T≤a-T:= by omega
    have ff:(2^T+1)*G=2^T*2^(a-T)+1:= by rw[←pow_add,show T+(a-T)=a by omega];exact fac.symm
    exact zero G _ R(Nat.pow_le_pow_right(by decide)twoT)ff
        (fun p hp=>⟨(pr p(rp hp)).1,(pr p(rp hp)).2.1⟩)⟨_,rfl⟩right
  interval_cases h
  · exact hzero rfl
  · exact lf(by decide)
  · exact lf(by decide)
  · exact rf(by decide)
  · exact rf(by decide)
  · exact hfiv rfl

theorem multiple_residue{a T k:ℕ}(pos:0<T)(odd:Odd k)(fact:a=T*k):a%(2*T)=T:= by
  obtain⟨j,hj⟩:=odd
  rw[fact,hj,show T*(2*j+1)=T+(2*T)*j by ring,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt(by omega)

theorem odd_prime_of_component_tables(unfeasible:∀(h m F:ℕ)(P:Finset ℕ),h=1 ∨ h=2 → 0<F →
    (2:ℚ)^m ≤(1+1/(2:ℚ)^100)*F →(F:ℚ)≤(1+2/(2:ℚ)^100)*(2:ℚ)^m →
    (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))→
    F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p)→ False)
    {n:ℕ}(perfect:Erdos1052.IsUnitaryPerfect n)
    (rep:∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)(seven:n.factorization 3=7)
    (large:10000≤padicValNat 2 n)(odd:Odd(padicValNat 2 n)):(padicValNat 2 n).Prime:= by
  let a:=padicValNat 2 n
  change a.Prime
  change 10000≤a at large
  by_contra comp
  let p:=a.minFac
  let T:=a/p
  have pp:p.Prime:= Nat.minFac_prime(by omega:a≠1)
  have fac:a=T*p:=(Nat.div_mul_cancel(Nat.minFac_dvd a)).symm
  have pT:p≤T:= by
    have small:= Nat.minFac_sq_le_self(by omega:0<a)comp
    change p^2≤a at small
    apply Nat.le_of_mul_le_mul_right _ pp.pos
    rw[←fac,←pow_two];exact small
  have t100:100≤T:= by
    by_contra! low
    have lim:= Nat.mul_le_mul(by omega:T≤99)(pT.trans(by omega:T≤99))
    omega
  have oa:= Nat.odd_iff.mp odd
  change a%2=1 at oa
  rw[fac,Nat.mul_mod]at oa
  have tmod:T%2=1:= by
    by_contra! bad
    have e:T%2=0:= by omega
    simp[e]at oa
  have pmod:p%2=1:= by rw[tmod,one_mul,Nat.mod_mod]at oa;exact oa
  have com:¬(T+1).Prime:= by
    intro hp
    have d:2∣T+1:= Nat.dvd_of_mod_eq_zero(by omega)
    have e:=(Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d
    omega
  have upper:= multiplier_bound unfeasible perfect rep seven t100
    (fun _ _ _=>no_zero_complement(by omega)com)(multiple_residue(by omega)(Nat.odd_iff.mpr pmod)fac)
  change a≤T at upper
  have bigger:= Nat.mul_le_mul_left T pp.two_le
  omega

/-- Every odd exponent at least 10000 is prime. -/
theorem odd_large_prime{n:ℕ}(perfect:Erdos1052.IsUnitaryPerfect n)
    (rep:∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)(seven:n.factorization 3=7)
    (large:10000≤padicValNat 2 n)(odd:Odd(padicValNat 2 n)):(padicValNat 2 n).Prime:=
  odd_prime_of_component_tables component_input perfect rep seven large odd

end SevenComponents

end Erdos1052AcceptedSevenPrime

#print axioms Erdos1052AcceptedSevenPrime.SevenComponents.charge1_impossible
#print axioms Erdos1052AcceptedSevenPrime.SevenComponents.charge2_impossible
#print axioms Erdos1052AcceptedSevenPrime.SevenComponents.component_input
#print axioms Erdos1052AcceptedSevenPrime.SevenComponents.stripped
#print axioms Erdos1052AcceptedSevenPrime.SevenComponents.odd_large_prime
