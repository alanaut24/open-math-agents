import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib

/- BEGIN EndpointIntervalGraphHelpersV2Unchecked.lean -/
/- Endpoint finite-search work for Erdos #1052. The common context adapts
@gregplumbly PR41247, @aroth01, and @adammcarter's merged forest bounds.
The endpoint packing method follows @Dolcruz's public research notes.
This separate minimized helper artifact omits unused older checker layers;
the retained mathematical proofs come from the locked V43 helper bundle.
No original-problem solution or successful finite computation is asserted. -/
/- Separate interval-context transfer. The accepted V47 baseline endpoint
proof bodies are retained through namespace30. The exact-balance Ctx fields
are replaced by the strict upper and weak lower product bounds; only
balance_q, up_kill and prefix_lower change. No new finite certificate is
claimed here. The parameter m is retained as an unused mathematical index
to keep every downstream theorem interface unchanged. -/
namespace E7Interval0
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
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)
  lower : (243 / 128 : ℚ) / (1 + 1 / (2 : ℚ) ^ 128) ≤
    ∏ p ∈ P, (1 + 1 / (p : ℚ))
  upper : (∏ p ∈ P, (1 + 1 / (p : ℚ))) < 243 / 128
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
theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (∏ p ∈ P, (1 + 1 / (p : ℚ))) =
      (∏ p ∈ P, ((p : ℚ) + 1)) / (∏ p ∈ P, (p : ℚ)) := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (C.hP p hp).1.pos
  field_simp [hp0.ne']

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : (∏ p ∈ P \ X.toFinset, p) ≤ (∏ p ∈ P \ X.toFinset, (p + 1)) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hPpos : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (C.hP p hp).1.pos
  have hu := C.upper
  rw [balance_q C] at hu
  have hrat : (∏ p ∈ P, ((p : ℚ) + 1)) * 128 <
      243 * (∏ p ∈ P, (p : ℚ)) :=
    (div_lt_div_iff₀ hPpos (by norm_num : (0 : ℚ) < 128)).mp hu
  have hnat : (∏ p ∈ P, (p + 1)) * 128 < 243 * (∏ p ∈ P, p) := by
    have hcast : (((∏ p ∈ P, (p + 1)) * 128 : ℕ) : ℚ) <
        ((243 * (∏ p ∈ P, p) : ℕ) : ℚ) := by
      simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one,
        Nat.cast_ofNat] using hrat
    exact Nat.cast_lt.mp hcast
  rw [← h1, ← h2] at hnat
  have hs : 243 * X.prod ≤ 128 * succProd X := by omega
  have hcmp : 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) ≤
      128 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := calc
    _ = (∏ p ∈ P \ X.toFinset, p) * (243 * X.prod) := by ring
    _ ≤ (∏ p ∈ P \ X.toFinset, p) * (128 * succProd X) := Nat.mul_le_mul_left _ hs
    _ ≤ (∏ p ∈ P \ X.toFinset, (p + 1)) * (128 * succProd X) := Nat.mul_le_mul_right _ hQ
    _ = _ := by ring
  nlinarith only [hnat, hcmp]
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
end E7Interval0
namespace E7Interval0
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
end E7Interval0
namespace E7Interval1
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
end E7Interval1
namespace E7Interval2
open scoped BigOperators
open E7Interval1 (supportedPrimes mersenne_alternatives)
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
end E7Interval2
namespace E7Interval3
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
end E7Interval3
namespace E7Interval4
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
        E7Interval3.weight (children primePass bad) farFloor depth q := by
  apply E7Interval3.iterated_path_bound
    far_growth (children_growth primePass bad) depth g P
    (fun p hp => (hP p hp).1.two_le) ?_ hinj
  intro p hp hg
  exact consumer_covered hprime (hP _ hg).1 (hP _ hg).2
    (hP p hp).1 (hP p hp).2 (hdiv p hp hg) (hsq p hp hg) (hbad p hp hg)
end E7Interval4
namespace E7Interval5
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
end E7Interval5
namespace E7Interval6
open E7Interval5 (bases powMod)
def primePass (p : ℕ) : Bool :=
  Nat.ble 2 p &&
    (if p < 256 ^ 16 then
      bases.all (fun b => Nat.beq p b || Nat.beq (Nat.gcd b p) 1) &&
      bases.all (fun b => Nat.beq p b || Nat.beq (powMod p 16 b (p - 1)) (1 % p))
    else true)
theorem primePass_eq (p : ℕ) :
    primePass p = E7Interval5.primePass p := by
  by_cases hbound : p < 256 ^ 16
  · apply Bool.eq_iff_iff.mpr
    simp only [primePass, E7Interval5.primePass, if_pos hbound,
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
  · simp only [primePass, E7Interval5.primePass, if_neg hbound]
theorem prime_admitted (p : ℕ) (hp : p.Prime) : primePass p = true := by
  rw [primePass_eq]
  exact E7Interval5.prime_admitted p hp
theorem rejected_not_prime {p : ℕ} (h : primePass p = false) : ¬ p.Prime := by
  rw [primePass_eq] at h
  exact E7Interval5.rejected_not_prime h
end E7Interval6
namespace E7Interval7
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
end E7Interval7
namespace E7Interval8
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
end E7Interval8
namespace E7Interval8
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
end E7Interval8
namespace E7Interval8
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
end E7Interval8
namespace E7Interval8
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
end E7Interval8
namespace E7Interval8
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
end E7Interval8
namespace E7Interval9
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
end E7Interval9
namespace E7Interval10
open E7Interval0 (subProds mem_subProds dvd_of_primes)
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
end E7Interval10
namespace E7Interval11
open E7Interval0 (subProdsLe mem_subProdsLe)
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
    E7Interval10.root_factorization hF hp hp2 hknown hsq hbudget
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
      E7Interval5.primePass row.1 && decide (row.1 ∉ banned)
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
  exact ⟨hrow, ⟨⟨⟨hlo, hhi⟩, E7Interval5.prime_admitted p hp⟩, hban⟩⟩
end E7Interval11
namespace E7Interval12
open E7Interval8
def primes (F : List ℕ) (b lo B : ℕ) (banned : List ℕ) : List ℕ :=
  ((E7Interval11.options F b lo B banned).map Prod.fst).dedup
theorem primes_nodup (F banned : List ℕ) (b lo B : ℕ) :
    (primes F b lo B banned).Nodup := List.nodup_dedup _
theorem prime_mem {F banned : List ℕ} {p b lo B : ℕ}
    (hF : ∀ c ∈ F, c.Prime) (hp : p.Prime) (hp2 : p ≠ 2)
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ F)
    (hsq : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ p + 1)
    (hbudget : ¬ 3 ^ (b + 1) ∣ p + 1)
    (hlo : lo ≤ p) (hhi : p ≤ B) (hban : p ∉ banned) :
    p ∈ primes F b lo B banned := by
  obtain ⟨d, j, hj⟩ := E7Interval11.prime_covered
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
end E7Interval12
namespace E7Interval8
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
end E7Interval8
namespace E7Interval13
open scoped BigOperators
open E7Interval8
open E7Interval12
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
end E7Interval13
namespace E7Interval14
open scoped BigOperators
def potential (bad : List ℕ) (depth p : ℕ) : ℚ :=
  E7Interval3.weight
    (E7Interval4.children E7Interval5.primePass bad)
    E7Interval4.farFloor depth p
theorem one_add_le (bad : List ℕ) (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ potential bad depth p :=
  E7Interval3.A_le_weight
    E7Interval4.far_growth depth hp
theorem le_B (bad : List ℕ) (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    potential bad depth p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
  E7Interval3.weight_le_B
    E7Interval4.far_growth
    (E7Interval4.children_growth
      E7Interval5.primePass bad) depth hp
theorem step (bad : List ℕ) (depth : ℕ) {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hbad : ∀ v ∈ bad, ¬ v ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * potential bad depth p ≤ potential bad depth c :=
  E7Interval3.weight_step
    E7Interval4.far_growth
    (E7Interval4.children_growth
      E7Interval5.primePass bad) depth hc.two_le hp.two_le
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hc hc2 hp hp2 hd)
    (E7Interval4.consumer_covered
      E7Interval5.prime_admitted hc hc2 hp hp2 hd hsq hbad)
theorem path_bound (bad : List ℕ) (depth : ℕ) (g : ℕ → ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hdiv : ∀ p ∈ P, g p ∈ P → g p ∣ p + 1)
    (hsq : ∀ p ∈ P, g p ∈ P → ¬ g p * g p ∣ p + 1)
    (hbad : ∀ p ∈ P, g p ∈ P → ∀ v ∈ bad, ¬ v ∣ p + 1)
    (hinj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') :
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      ∏ q ∈ P.filter (fun q => g q ∉ P), potential bad depth q :=
  E7Interval4.finite_path_bound
    E7Interval5.primePass bad
    E7Interval5.prime_admitted depth g P hP hdiv hsq hbad hinj
end E7Interval14
namespace E7Interval15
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
end E7Interval15
namespace E7Interval16
open scoped BigOperators
open E7Interval0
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
end E7Interval16
namespace E7Interval17
open scoped BigOperators
open E7Interval0
open E7Interval16 (ledger_next_dvd)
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
  apply E7Interval9.sum_charge_le
    (fun q _ => (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl)
  exact remaining_product C h hT hTX
theorem zero_budget {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N p : ℕ} (h : St P X Y N)
    (hz : ledgerLeft X = 0) (hp : p ∈ P) (hpX : p ∉ X) :
    ¬ 3 ∣ p + 1 := by
  have hh := E7Interval16.remaining_budget C h hp hpX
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
end E7Interval17
namespace E7Interval18
open E7Interval0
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
end E7Interval18
namespace E7Interval19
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
    · exact E7Interval7.absent_source
        (hclosure v hvp hv2 hv3) (hYP v hy) hpP
    · exact E7Interval7.unavailable_source hXP hprefix
        (hclosure v hvp hv2 hv3) (hunique v hvp hv2 hv3)
        (hopen v) hvlo hvF hpP hpX
    · exact E7Interval7.endpoint_spent_source
        (hunique v hvp hv2 hv3) hrP hpP (Nat.ne_of_lt hrp) hvused
end E7Interval19
namespace E7Interval20
open E7Interval0 (Ctx St)
open E7Interval16
open E7Interval18 (floor raised_state known_lt)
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
end E7Interval20
namespace E7Interval21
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
end E7Interval21
namespace E7Interval22
def multipliers (bad : List ℕ) (c : ℕ) : List ℕ :=
  (List.range 30).filter fun m =>
    decide (2 ≤ m) && decide (m % 2 = 0) && decide (¬ c ∣ m) &&
      bad.all (fun v => decide (¬ v ∣ m)) &&
      E7Interval6.primePass (m * c - 1)
def children (bad : List ℕ) (c : ℕ) : List ℕ :=
  (multipliers bad c).map (fun m => m * c - 1)
theorem multipliers_eq (bad : List ℕ) (c : ℕ) :
    multipliers bad c = E7Interval4.multipliers
      E7Interval5.primePass bad c := by
  unfold multipliers E7Interval4.multipliers
  apply List.filter_congr
  intro m _
  rw [E7Interval6.primePass_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true]
  tauto
theorem children_eq (bad : List ℕ) (c : ℕ) :
    children bad c = E7Interval4.children
      E7Interval5.primePass bad c := by
  rw [children, multipliers_eq]
  rfl
end E7Interval22
namespace E7Interval23
open scoped BigOperators
def potential (bad : List ℕ) (depth p : ℕ) : ℚ :=
  E7Interval3.weight
    (E7Interval22.children bad)
    E7Interval4.farFloor depth p
theorem potential_eq (bad : List ℕ) (depth p : ℕ) :
    potential bad depth p = E7Interval14.potential bad depth p := by
  have hc : E7Interval22.children bad =
      E7Interval4.children E7Interval5.primePass bad :=
    funext (E7Interval22.children_eq bad)
  unfold potential E7Interval14.potential
  rw [hc]
theorem one_add_le (bad : List ℕ) (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ potential bad depth p :=
  by simpa only [potential_eq] using E7Interval14.one_add_le bad depth hp
theorem le_B (bad : List ℕ) (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    potential bad depth p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
  by simpa only [potential_eq] using E7Interval14.le_B bad depth hp
theorem step (bad : List ℕ) (depth : ℕ) {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hbad : ∀ v ∈ bad, ¬ v ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * potential bad depth p ≤ potential bad depth c :=
  by simpa only [potential_eq] using
    E7Interval14.step bad depth hc hc2 hp hp2 hd hsq hbad
theorem path_bound (bad : List ℕ) (depth : ℕ) (g : ℕ → ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hdiv : ∀ p ∈ P, g p ∈ P → g p ∣ p + 1)
    (hsq : ∀ p ∈ P, g p ∈ P → ¬ g p * g p ∣ p + 1)
    (hbad : ∀ p ∈ P, g p ∈ P → ∀ v ∈ bad, ¬ v ∣ p + 1)
    (hinj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') :
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      ∏ q ∈ P.filter (fun q => g q ∉ P), potential bad depth q :=
  by simpa only [potential_eq] using
    E7Interval14.path_bound bad depth g P hP hdiv hsq hbad hinj
end E7Interval23
namespace E7Interval24
def options (F : List ℕ) (b lo B : ℕ) (banned : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (E7Interval11.rows F b B).filter fun row =>
    Nat.ble lo row.1 && Nat.ble row.1 B && decide (row.1 ∉ banned) &&
      E7Interval6.primePass row.1
theorem options_eq (F : List ℕ) (b lo B : ℕ) (banned : List ℕ) :
    options F b lo B banned = E7Interval11.options F b lo B banned := by
  unfold options E7Interval11.options
  apply List.filter_congr
  intro row _
  rw [E7Interval6.primePass_eq]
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
  exact E7Interval11.prime_covered
    hF hp hp2 hknown hsq hbudget hlo hhi hban
end E7Interval24
namespace E7Interval25
open scoped BigOperators
open E7Interval15
open E7Interval23 (potential)
theorem product_bound {P K F : Finset ℕ} (forest : PriorityForest P K F)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hsquare : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ P, ¬ c * c ∣ p + 1)
    (bad : ℕ → List ℕ) (depth : ℕ)
    (hbad : ∀ r ∈ roots (P \ K) forest.parent,
      ∀ p ∈ P \ K, r < p → ∀ v ∈ bad r, ¬ v ∣ p + 1) :
    ∏ p ∈ P \ K, (1 + 1 / (p : ℚ)) ≤
      ∏ r ∈ roots (P \ K) forest.parent, potential (bad r) depth r := by
  apply E7Interval15.product_bound
    (fun r p => potential (bad r) depth p)
    (fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1.pos)
    forest.descending forest.injective
  · intro r hr p hp hroot
    exact E7Interval23.one_add_le (bad r) depth
      (hP p (Finset.mem_sdiff.mp hp).1).1.two_le
  · intro r hr p hp hroot hpar
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hcP := (Finset.mem_sdiff.mp hpar).1
    have hc3 := forest.ordinary_parent p hp hpar
    have hlt : r < p := component_root_lt forest.descending
      (Finset.mem_filter.mpr ⟨hp, hroot⟩) hpar
    exact E7Interval23.step (bad r) depth
      (hP _ hcP).1 (hP _ hcP).2 (hP p hpP).1 (hP p hpP).2
      (forest.divides p hp)
      (hsquare _ (hP _ hcP).1 (hP _ hcP).2 hc3 p hpP)
      (hbad r hr p hp hlt)
end E7Interval25
namespace E7Interval26
open scoped BigOperators
open E7Interval2 (survivors weight cutoff)
open E7Interval23 (potential)
def tail (N : ℕ) : ℚ :=
  (∏ q ∈ survivors [] [] N, weight q) *
    (((cutoff : ℚ) + 1) / ((cutoff : ℚ) - 3))
theorem product_bound (bad : ℕ → List ℕ) (depth : ℕ) (R : Finset ℕ)
    (N : ℕ) (hN : 5 ≤ N)
    (hprime : ∀ q ∈ R, q.Prime)
    (hpow : ∀ q ∈ R, ∃ k, q + 1 = 2 ^ k)
    (hRN : ∀ q ∈ R, N ≤ q) :
    ∏ q ∈ R, potential (bad q) depth q ≤ tail N := by
  apply E7Interval2.supported_product_bound
    (fun q => potential (bad q) depth q) R [] [] N hN hprime hpow hRN
    (fun q _ => by simp) (fun q _ => by simp)
  intro q hq
  refine ⟨?_, E7Interval23.le_B (bad q) depth (hprime q hq).two_le⟩
  exact (show (0 : ℚ) ≤ 1 + 1 / (q : ℚ) by positivity).trans
    (E7Interval23.one_add_le (bad q) depth (hprime q hq).two_le)
end E7Interval26
namespace E7Interval27
open E7Interval8
def primes (F : List ℕ) (b lo B : ℕ) (banned : List ℕ) : List ℕ :=
  ((E7Interval24.options F b lo B banned).map Prod.fst).dedup
theorem primes_nodup (F banned : List ℕ) (b lo B : ℕ) :
    (primes F b lo B banned).Nodup := List.nodup_dedup _
theorem prime_mem {F banned : List ℕ} {p b lo B : ℕ}
    (hF : ∀ c ∈ F, c.Prime) (hp : p.Prime) (hp2 : p ≠ 2)
    (hknown : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ F)
    (hsq : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ p + 1)
    (hbudget : ¬ 3 ^ (b + 1) ∣ p + 1)
    (hlo : lo ≤ p) (hhi : p ≤ B) (hban : p ∉ banned) :
    p ∈ primes F b lo B banned := by
  obtain ⟨d, j, hj⟩ := E7Interval24.prime_covered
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
end E7Interval27
namespace E7Interval28
open scoped BigOperators
open E7Interval8
open E7Interval13
open E7Interval23 (potential)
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
    (E7Interval23.one_add_le (bad q) depth hq)
def farWeight (B : ℕ) : ℚ := ((B : ℚ) + 1) / ((B : ℚ) - 1)
theorem farWeight_one_le {B : ℕ} (hB : 2 ≤ B) : 1 ≤ farWeight B := by
  have hBq : (2 : ℚ) ≤ B := by exact_mod_cast hB
  unfold farWeight
  rw [le_div_iff₀ (by linarith)]
  linarith
theorem pathValue_far (bad : ℕ → List ℕ) (depth : ℕ) {B q : ℕ}
    (hB : 2 ≤ B) (hBq : B ≤ q) : pathValue bad depth q ≤ farWeight B := by
  rw [pathValue_eq bad depth (hB.trans hBq)]
  exact (E7Interval23.le_B (bad q) depth (hB.trans hBq)).trans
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
    E7Interval26.tail (B + 1)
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
      E7Interval26.tail (B + 1) := by
    have heq : (∏ q ∈ T, pathValue bad depth q) =
        ∏ q ∈ T, potential (bad q) depth q := by
      apply Finset.prod_congr rfl
      intro q hq
      exact pathValue_eq bad depth (hTp q hq).two_le
    rw [heq]
    apply E7Interval26.product_bound bad depth T (B + 1)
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
theorem forest_cutoff {P K F : Finset ℕ} {qs : List ℕ} {B b : ℕ}
    {prefixWeight lower : ℚ}
    (forest : E7Interval15.PriorityForest P K F)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hsquare : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1)
    (bad : ℕ → List ℕ) (depth : ℕ) (hB : 4 ≤ B) (hqs : qs.Nodup)
    (hbad : ∀ r ∈ E7Interval15.roots (P \ K) forest.parent,
      ∀ p ∈ P \ K, r < p → ∀ v ∈ bad r, ¬ v ∣ p + 1)
    (hcover : ∀ q ∈ E7Interval15.roots (P \ K) forest.parent,
      q ≤ B → q ∈ qs)
    (hunique : ∀ c ∈ F, ∀ p ∈ P \ K, ∀ q ∈ P \ K,
      c ∣ p + 1 → c ∣ q + 1 → p = q)
    (hbudget : ∑ q ∈ E7Interval15.roots (P \ K) forest.parent,
      (q + 1).factorization 3 ≤ b)
    (hprefix : 0 ≤ prefixWeight)
    (hlower : lower ≤ prefixWeight * ∏ p ∈ P \ K, (1 + 1 / (p : ℚ)))
    (hcheck : prefixWeight * rootBound F b qs bad depth B < lower) : False := by
  have hforest := E7Interval25.product_bound
    forest hP hsquare bad depth hbad
  have hroots := root_product_bound
    (R := E7Interval15.roots (P \ K) forest.parent)
    (F := F) (qs := qs) bad depth hB hqs
    (fun q hq => (hP q (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1).1)
    (fun q hq => forest.root_factors q (Finset.mem_filter.mp hq).1
      (Finset.mem_filter.mp hq).2)
    hcover
    (fun c hc p hp q hq => hunique c hc p (Finset.mem_filter.mp hp).1
      q (Finset.mem_filter.mp hq).1) hbudget
  have hu := hforest.trans hroots
  exact (not_lt_of_ge (hlower.trans (mul_le_mul_of_nonneg_left hu hprefix))) hcheck
end E7Interval28
namespace E7Interval29
open scoped BigOperators
open E7Interval0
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
  (E7Interval27.primes (opens X) (ledgerLeft X) N B Y).filter
    (fun q => Nat.ble q last)
theorem next_candidate {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N B last q : ℕ} (h : St P X Y N)
    (hq : Next P X q) (hqB : q ≤ B) (hqlast : q ≤ last) :
    q ∈ candidates X Y N B last := by
  have hr := E7Interval27.prime_mem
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
end E7Interval29
namespace E7Interval30
open scoped BigOperators
open E7Interval0
open E7Interval15
open E7Interval28
def prefixRatio (X : List ℕ) : ℚ := (succProd X : ℚ) / (X.prod : ℚ)
def lower : ℚ := (243 / 128) / (1 + 1 / (2 : ℚ) ^ 128)
theorem prefixRatio_nonneg (X : List ℕ) : 0 ≤ prefixRatio X := by
  unfold prefixRatio
  positivity
theorem prefix_lower {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N : ℕ} (h : St P X Y N) :
    lower ≤ prefixRatio X * ∏ p ∈ P \ X.toFinset, (1 + 1 / (p : ℚ)) := by
  have hlow : lower ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := C.lower
  have hKP : X.toFinset ⊆ P := fun p hp => h.1 p (List.mem_toFinset.mp hp)
  have hX : (∏ p ∈ X.toFinset, (1 + 1 / (p : ℚ))) = prefixRatio X := by
    rw [List.prod_toFinset _ h.2.1]
    exact weight_list X (fun x hx => (C.hP x (h.1 x hx)).1.pos)
  rw [← Finset.prod_sdiff (f := fun p : ℕ => 1 + 1 / (p : ℚ)) hKP, hX] at hlow
  simpa only [mul_comm] using hlow
def qs (X Y : List ℕ) (lo B : ℕ) : List ℕ :=
  E7Interval27.primes (opens X) (ledgerLeft X) lo B Y
def mask (X Y : List ℕ) (lo : ℕ) : ℕ → List ℕ :=
  E7Interval19.bad (opens X) Y lo (ledgerLeft X)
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
    apply E7Interval27.prime_mem
      (fun c hc => (C.hP c (h.1 c (List.mem_filter.mp hc).1)).1)
      (C.hP q (hRP q hq)).1 (C.hP q (hRP q hq)).2
      (fun c hc hc2 hc3 hd => List.mem_toFinset.mp (hknown q hq c hc hc2 hc3 hd))
      (fun c hc hc2 hc3 => C.s6 c hc hc2 hc3 q (hRP q hq))
      (E7Interval29.remaining_budget C h (hRP q hq) (hRX q hq))
      (by by_contra hh; exact hRX q hq (h.2.2.2 q (hRP q hq) (by omega)))
      hqB (fun hqY => h.2.2.1 q hqY (hRP q hq))
  have hbad : ∀ r ∈ R, ∀ p ∈ P \ K, r < p →
      ∀ v ∈ mask X Y lo r, ¬ v ∣ p + 1 := by
    intro r hr p hp hrp
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hpX : p ∉ X := fun hpx => (Finset.mem_sdiff.mp hp).2 (List.mem_toFinset.mpr hpx)
    apply E7Interval19.bad_sound h.1 h.2.2.2 h.2.2.1 C.s1 C.s3
      (fun c hc hh => mem_opens hc hh)
    · intro hb q hq hqX
      have hh := E7Interval29.remaining_budget C h hq hqX
      simpa only [hb, zero_add, pow_one] using hh
    · intro q hq hqX hqj p hp hpX hqp
      exact E7Interval17.exhausted_endpoint C h hq hqX hp hpX
        (Nat.ne_of_lt hqp) (le_of_eq hqj.symm)
    · exact hRP r hr
    · exact hRX r hr
    · exact hpP
    · exact hpX
    · exact hrp
  have hforest := E7Interval25.product_bound
    forest C.hP C.s6 (mask X Y lo) depth hbad
  have hroot := root_product_bound (R := R) (F := F) (qs := qs X Y lo B)
    (mask X Y lo) depth hB
    (E7Interval27.primes_nodup (opens X) Y (ledgerLeft X) lo B)
    (fun q hq => (C.hP q (hRP q hq)).1) hknown hcover
    (fun c hc p hp q hq hcp hcq => by
      have hcX : c ∈ X := (List.mem_filter.mp (List.mem_toFinset.mp hc)).1
      have hcP := h.1 c hcX
      exact C.s3 c (C.hP c hcP).1 (C.hP c hcP).2
        (fun he => h3 (he ▸ hcP)) p (hRP p hp) q (hRP q hq) hcp hcq)
    (E7Interval17.remaining_charge C h hRP hRX)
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
end E7Interval30

/- END EndpointIntervalGraphHelpersV2Unchecked.lean -/

/- BEGIN EndpointIntervalVariableRankCheckerUnchecked.lean -/

/- Rank hints are untrusted. Each node uses window64 times its proved
abundance floor, verifies the actual endpoint cutoff, then checks every
candidate in structural sorted order. Huffman bits only propose ranks.
Checkpoint states retain exact equality and consume no rank bits. -/
/- Separate variable-window decoder for existing guidance. A payload
encodes shift=payload%8 and rank=payload/8; B=2^shift times the proven floor.
All decoded values remain untrusted. The original cutoff, candidate coverage,
hole semantics and induction are unchanged. No finite computation is claimed. -/
namespace Erdos1052IntervalVariableRankChecker
open E7Interval0 (Ctx St)
open E7Interval29
open E7Interval20 (hits hits_sound)
open E7Interval18 (floor raised_state)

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
  (sortNat (E7Interval30.qs X Y N B)).filter
    (fun q => Nat.ble q last)

theorem mem_ordered {X Y : List ℕ} {N B last q : ℕ} :
    q ∈ ordered X Y N B last ↔ q ∈ candidates X Y N B last := by
  simp only [ordered, candidates, E7Interval30.qs,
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

def check (code : Code) (depth : ℕ)
    (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → Cursor → List ℕ → List ℕ → ℕ → Option Cursor
  | 0, s, X, Y, N => if hits holes X Y N then some s else none
  | fuel + 1, s, X, Y, N =>
      if hits holes X Y N then some s else
      let lo := floor X N
      let p := decode code s
      let B := 2 ^ (p.1 % 8) * lo
      let points := sortNat (E7Interval30.qs X Y lo B)
      let last := pick B (p.1 / 8) ((lo - 1) :: points)
      if Nat.ble last B &&
          E7Interval30.cutoffCheck depth X Y lo B last then
        children (fun q t => check code depth holes fuel t (q :: X) Y (q + 1))
          (points.filter (fun q => Nat.ble q last)) p.2
      else none

theorem sound {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (h3 : 3 ∉ P)
    (code : Code) (depth : ℕ) (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False) :
    ∀ fuel s X Y N t, St P X Y N → (∀ x ∈ X, x < N) →
      check code depth holes fuel s X Y N = some t → False := by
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
        let p := decode code s
        let B := 2 ^ (p.1 % 8) * lo
        let last := pick B (p.1 / 8)
          ((lo - 1) :: sortNat (E7Interval30.qs X Y lo B))
        have hl : St P X Y lo := raised_state C h
        have hc' :
            (if Nat.ble last B &&
                E7Interval30.cutoffCheck depth X Y lo B last then
              children (fun q u => check code depth holes fuel u (q :: X) Y (q + 1))
                (ordered X Y lo B last) p.2 else none) = some t := by
          simpa only [check, if_neg hh, ordered, lo, B, p, last] using hc
        by_cases hg : (Nat.ble last B &&
            E7Interval30.cutoffCheck depth X Y lo B last) = true
        · rw [if_pos hg] at hc'
          have hg' : last ≤ B ∧
              E7Interval30.cutoffCheck depth X Y lo B last = true := by
            simpa only [Bool.and_eq_true, Nat.ble_eq] using hg
          have hex : ∃ q ∈ P, q ∉ X ∧ q ≤ last := by
            by_contra hn
            apply E7Interval30.cutoff_sound C hl h3 hg'.2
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
    (h3 : 3 ∉ P)
    (code : Code) (depth fuel : ℕ) (blocks : List ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    {X Y : List ℕ} {N : ℕ}
    (hc : (check code depth holes fuel (start blocks) X Y N).isSome = true)
    (h : St P X Y N) (hX : ∀ x ∈ X, x < N) : False := by
  cases he : check code depth holes fuel (start blocks) X Y N with
  | none => simp only [he, Option.isSome_none, Bool.false_eq_true] at hc
  | some t =>
      exact sound C h3 code depth holes hholes
        fuel (start blocks) X Y N t h hX he

theorem root_contradiction {P : Finset ℕ} {m : ℕ} (C : Ctx P m)
    (h3 : 3 ∉ P)
    (Y : List ℕ) (hY : ∀ y ∈ Y, y ∉ P)
    (code : Code) (depth fuel : ℕ) (blocks : List ℕ)
    (hc : (check code depth [] fuel (start blocks) [] Y 5).isSome = true) : False := by
  have h : St P [] Y 5 := by
    refine ⟨by simp,by simp,hY,?_⟩
    intro p hp hp5
    have hpp := (C.hP p hp).1
    have hp2 := (C.hP p hp).2
    have hp3 : p ≠ 3 := fun he => h3 (he ▸ hp)
    interval_cases p <;> first | exact (hp2 rfl).elim | exact (hp3 rfl).elim | norm_num at hpp
  cases he : check code depth [] fuel (start blocks) [] Y 5 with
  | none => simp only [he, Option.isSome_none, Bool.false_eq_true] at hc
  | some t =>
      exact sound C h3 code depth [] (by simp)
        fuel (start blocks) [] Y 5 t h (by simp) he

end Erdos1052IntervalVariableRankChecker

/- END EndpointIntervalVariableRankCheckerUnchecked.lean -/

/- BEGIN HighSevenChargedSeedErasureV2Unchecked.lean -/

/- A pure high binary exponent has a large charged seed. Erasing that single
globally blocked prime leaves the unconditional budget-four forest problem,
with the same strict abundance interval as the old 811729-state baseline.
This is a structural bridge only; no finite forest certificate is asserted.
The source/uniqueness facts are credited to the accepted common reduction;
the Fermat normalization follows @ryansolves' reductions #49055/#55352. -/
namespace Erdos1052HighSevenSeedErasure
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow exists_prime_mod3)

theorem balance_q {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q)) :
    (1 + 1 / (2 : ℚ) ^ a) * (∏ q ∈ Q, (1 + 1 / (q : ℚ))) = 243 / 128 := by
  have hpos : ∀ q ∈ Q, 0 < q := fun q hq => (hQ q hq).1.pos
  have hY : (0 : ℚ) < ∏ q ∈ Q, (q : ℚ) :=
    Finset.prod_pos fun q hq => by exact_mod_cast hpos q hq
  have hcast : ((2 : ℚ) ^ a + 1) * 256 * (∏ q ∈ Q, ((q : ℚ) + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, (q : ℚ)) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e : (∏ q ∈ Q, (1 + 1 / (q : ℚ))) =
      (∏ q ∈ Q, ((q : ℚ) + 1)) / (∏ q ∈ Q, (q : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have : (0 : ℚ) < q := by exact_mod_cast hpos q hq
    field_simp [ne_of_gt this]
  have h2 : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  rw [e]
  field_simp [h2.ne', hY.ne']
  rw [pow_succ] at hcast
  linarith

set_option maxHeartbeats 2000000 in
theorem large_seed_interval {a r : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (hr : r ∈ Q)
    (ha : 130 ≤ a) (hrlarge : 2 ^ 130 ≤ r)
    (E : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q)) :
    (243 / 128 : ℚ) / (1 + 1 / (2 : ℚ) ^ 128) <
        ∏ q ∈ Q.erase r, (1 + 1 / (q : ℚ)) ∧
      (∏ q ∈ Q.erase r, (1 + 1 / (q : ℚ))) < 243 / 128 := by
  have h2 : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have hrpos : (0 : ℚ) < r := by exact_mod_cast (hQ r hr).1.pos
  have hprod : (0 : ℚ) < ∏ q ∈ Q.erase r, (1 + 1 / (q : ℚ)) := by
    apply Finset.prod_pos
    intro q hq
    have hqpos : (0 : ℚ) < q := by
      exact_mod_cast (hQ q (Finset.mem_of_mem_erase hq)).1.pos
    positivity
  have heq := balance_q hQ E
  rw [← Finset.mul_prod_erase Q (fun q : ℕ => (1 : ℚ) + 1 / (q : ℚ)) hr] at heq
  rw [← mul_assoc] at heq
  have hpowa : (2 : ℚ) ^ 130 ≤ 2 ^ a :=
    pow_le_pow_right₀ (by norm_num) ha
  have hrq : (2 : ℚ) ^ 130 ≤ r := by exact_mod_cast hrlarge
  have ha_inv : 1 / (2 : ℚ) ^ a ≤ 1 / (2 : ℚ) ^ 130 :=
    one_div_le_one_div_of_le (by positivity) hpowa
  have hr_inv : 1 / (r : ℚ) ≤ 1 / (2 : ℚ) ^ 130 :=
    one_div_le_one_div_of_le (by positivity) hrq
  have ha_one : (1 : ℚ) + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 130 := by
    simpa only [add_comm] using (add_le_add_left ha_inv (1 : ℚ))
  have hr_one : (1 : ℚ) + 1 / (r : ℚ) ≤ 1 + 1 / (2 : ℚ) ^ 130 := by
    simpa only [add_comm] using (add_le_add_left hr_inv (1 : ℚ))
  have hfactor : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (r : ℚ)) <
      1 + 1 / (2 : ℚ) ^ 128 := by
    calc
      _ ≤ (1 + 1 / (2 : ℚ) ^ 130) * (1 + 1 / (2 : ℚ) ^ 130) :=
        mul_le_mul ha_one hr_one
          (by positivity) (by positivity)
      _ < _ := by norm_num
  have hone : (1 : ℚ) < (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (r : ℚ)) := by
    have hia : (0 : ℚ) < 1 / (2 : ℚ) ^ a := by positivity
    have hir : (0 : ℚ) < 1 / (r : ℚ) := by positivity
    nlinarith
  constructor
  · apply (div_lt_iff₀ (by positivity : (0 : ℚ) < 1 + 1 / (2 : ℚ) ^ 128)).mpr
    calc
      (243 / 128 : ℚ) =
          ((1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (r : ℚ))) *
            (∏ q ∈ Q.erase r, (1 + 1 / (q : ℚ))) := heq.symm
      _ < (1 + 1 / (2 : ℚ) ^ 128) *
            (∏ q ∈ Q.erase r, (1 + 1 / (q : ℚ))) :=
        mul_lt_mul_of_pos_right hfactor hprod
      _ = _ := mul_comm _ _
  · calc
      (∏ q ∈ Q.erase r, (1 + 1 / (q : ℚ))) =
          1 * (∏ q ∈ Q.erase r, (1 + 1 / (q : ℚ))) := (one_mul _).symm
      _ < ((1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (r : ℚ))) *
            (∏ q ∈ Q.erase r, (1 + 1 / (q : ℚ))) :=
        mul_lt_mul_of_pos_right hone hprod
      _ = _ := heq

theorem erased_graph {a r : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q))
    (hr : r ∈ Q) (hseed : r ∣ 2 ^ a + 1) (hcharged : r % 3 = 2) :
    (∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ Q.erase r,
      c ∣ p + 1 → c ∈ Q.erase r) ∧
    (∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ Q.erase r, ∀ p' ∈ Q.erase r,
      c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ Q.erase r, ¬ c * c ∣ p + 1) ∧
    ¬ 3 ^ 5 ∣ ∏ p ∈ Q.erase r, (p + 1) := by
  have hQ2 : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 := fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1⟩
  have hK : ∀ c, c.Prime → c ∣ 243 → c ∈ ({3} : Finset ℕ) := by
    simpa using prime_dvd_prime_pow (z := 3) (e := 5) Nat.prime_three
  obtain ⟨closed, _, unique, blocked, _, square, _, _⟩ := facts hQ2 hK E
  have hrblock : ∀ p ∈ Q, ¬ r ∣ p + 1 :=
    blocked r (hQ r hr).1 (hQ r hr).2.1 (by simpa using (hQ r hr).2.2) hseed
  have h6 : ¬ 3 ^ 6 ∣ ∏ p ∈ Q, (p + 1) := by
    intro hd
    have hd' : 3 ^ 6 ∣ 2 ^ (a + 1) * 3 ^ 5 * ∏ p ∈ Q, p := by
      have hh := dvd_mul_of_dvd_right hd ((2 ^ a + 1) * 256)
      rw [E] at hh
      simpa only [show (243 : ℕ) = 3 ^ 5 by norm_num] using hh
    have hd'' : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ (a + 1) * ∏ p ∈ Q, p) := by
      simpa only [show (3 : ℕ) ^ 6 = 3 ^ 5 * 3 by norm_num,
        mul_assoc, mul_comm, mul_left_comm] using hd'
    have ht := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < (3 : ℕ) ^ 5) hd''
    rcases Nat.prime_three.dvd_mul.mp ht with ht | ht
    · have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow ht)
      norm_num at hh
    · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp ht
      have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ p hp).1).mp hd
      exact (hQ p hp).2.2 hh.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hc3 p hp hd
    have hpQ := Finset.mem_of_mem_erase hp
    refine Finset.mem_erase.mpr ⟨?_, closed c hc hc2 (by simpa using hc3) p hpQ hd⟩
    intro he
    subst c
    exact hrblock p hpQ hd
  · intro c hc hc2 hc3 p hp p' hp' hd hd'
    exact unique c hc hc2 (by simpa using hc3) p (Finset.mem_of_mem_erase hp)
      p' (Finset.mem_of_mem_erase hp') hd hd'
  · intro c hc hc2 hc3 p hp
    exact square c hc hc2 (by simpa using hc3) p (Finset.mem_of_mem_erase hp)
  · intro hd
    have h3 : 3 ∣ r + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hh := mul_dvd_mul h3 hd
    rw [Finset.mul_prod_erase Q (fun p : ℕ => p + 1) hr] at hh
    exact h6 (by simpa only [show (3 : ℕ) * 3 ^ 5 = 3 ^ 6 by norm_num] using hh)

theorem high_fermat_seed {t : ℕ} {Q : Finset ℕ} (ht : 128 ≤ t)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2 ^ (2 ^ t) + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (2 ^ t + 1) * 243 * (∏ q ∈ Q, q)) :
    ∃ r ∈ Q, r % 3 = 2 ∧ r ∣ 2 ^ (2 ^ t) + 1 ∧ 2 ^ 130 ≤ r := by
  have ev : Even (2 ^ t) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have hm : (2 ^ (2 ^ t) + 1) % 3 = 2 := by
    obtain ⟨k, hk⟩ := ev
    rw [hk, ← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨r, hprime, hd, hc⟩ := exists_prime_mod3 _ hm
  have h2 : r ≠ 2 := by
    intro he
    subst r
    have hh : 2 ∣ 2 ^ (2 ^ t) := dvd_pow_self 2 (by positivity)
    omega
  have h3 : r ≠ 3 := by omega
  have hK : ∀ c, c.Prime → c ∣ 243 → c ∈ ({3} : Finset ℕ) := by
    simpa using prime_dvd_prime_pow (z := 3) (e := 5) Nat.prime_three
  obtain ⟨_, seed, _⟩ := facts (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1⟩) hK E
  have hrQ := seed r hprime h2 (by simpa using h3) hd
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt t r (by omega) hprime hd
  have hdiv : 2 ^ (t + 2) ∣ r - 1 := ⟨k, by rw [hk, Nat.add_sub_cancel, Nat.mul_comm]⟩
  have hr1 : 0 < r - 1 := by have := hprime.two_le; omega
  have hpow : (2 : ℕ) ^ 130 ≤ 2 ^ (t + 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hh := hpow.trans (Nat.le_of_dvd hr1 hdiv)
  exact ⟨r, hrQ, hc, hd, by omega⟩

theorem bound_of_forest_exclusion
    (forest_exclusion : ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      23 ∉ P → 137 ∉ P → 547 ∉ P →
      (∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) →
      (∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P,
        c ∣ p + 1 → c ∣ p' + 1 → p = p') →
      (∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1) →
      (¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)) →
      (243 / 128 : ℚ) / (1 + 1 / (2 : ℚ) ^ 128) <
        (∏ p ∈ P, (1 + 1 / (p : ℚ))) →
      (∏ p ∈ P, (1 + 1 / (p : ℚ))) < 243 / 128 → False) :
    ∃ T : ℕ, ∀ t : ℕ, ∀ Q : Finset ℕ, 33 ≤ t →
      (∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      23 ∉ Q → 137 ∉ Q → 547 ∉ Q →
      (2 ^ (2 ^ t) + 1) * 256 * (∏ p ∈ Q, (p + 1)) =
        2 ^ (2 ^ t + 1) * 243 * (∏ p ∈ Q, p) → t ≤ T := by
  refine ⟨127, ?_⟩
  intro t Q ht hQ h23 h137 h547 E
  by_contra! hlarge
  have ht128 : 128 ≤ t := by omega
  obtain ⟨r, hr, hc, hseed, hrlarge⟩ := high_fermat_seed ht128 hQ E
  obtain ⟨closed, unique, square, ledger⟩ := erased_graph hQ E hr hseed hc
  have ha130 : 130 ≤ 2 ^ t := calc
    130 ≤ (2 : ℕ) ^ 8 := by decide
    _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨lower, upper⟩ := large_seed_interval
    (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1⟩) hr ha130 hrlarge E
  exact forest_exclusion (Q.erase r)
    (fun p hp => hQ p (Finset.mem_of_mem_erase hp))
    (fun hp => h23 (Finset.mem_of_mem_erase hp))
    (fun hp => h137 (Finset.mem_of_mem_erase hp))
    (fun hp => h547 (Finset.mem_of_mem_erase hp))
    closed unique square ledger lower upper

end Erdos1052HighSevenSeedErasure

/- END HighSevenChargedSeedErasureV2Unchecked.lean -/

/- BEGIN HighSevenVariableIntervalGraphAdapterUnchecked.lean -/

/- Append the interval helpers/rank checker and HighSevenChargedSeedErasure
before this file. The finite input below is a checker obligation, never an
assumed number-theoretic theorem or an unchecked search oracle. -/
namespace Erdos1052HighSevenVariableIntervalGraphAdapter
open scoped BigOperators
open Erdos1052HighSevenSeedErasure
open Erdos1052IntervalVariableRankChecker

theorem erased_context {a r : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q))
    (hr : r ∈ Q) (hseed : r ∣ 2 ^ a + 1) (hcharged : r % 3 = 2)
    (ha : 130 ≤ a) (hrlarge : 2 ^ 130 ≤ r) :
    E7Interval0.Ctx (Q.erase r) a := by
  obtain ⟨closed, unique, square, ledger⟩ := erased_graph hQ E hr hseed hcharged
  obtain ⟨lower, upper⟩ := large_seed_interval
    (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1⟩) hr ha hrlarge E
  exact ⟨fun q hq => ⟨(hQ q (Finset.mem_of_mem_erase hq)).1,
      (hQ q (Finset.mem_of_mem_erase hq)).2.1⟩,
    closed, unique, square, ledger, lower.le, upper⟩

theorem high_fermat_context {t : ℕ} {Q : Finset ℕ} (ht : 128 ≤ t)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2 ^ (2 ^ t) + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (2 ^ t + 1) * 243 * (∏ q ∈ Q, q)) :
    ∃ r ∈ Q, E7Interval0.Ctx (Q.erase r) (2 ^ t) := by
  obtain ⟨r, hr, hc, hseed, hrlarge⟩ := high_fermat_seed ht hQ E
  have ha130 : 130 ≤ 2 ^ t := calc
    130 ≤ (2 : ℕ) ^ 8 := by decide
    _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨r, hr, erased_context hQ E hr hseed hc ha130 hrlarge⟩

theorem level_bound_of_checked_forest
    (code : Code) (depth fuel : ℕ) (blocks : List ℕ)
    (hc : (check code depth [] fuel (start blocks) [] [3,23,137,547] 5).isSome = true) :
    ∃ T : ℕ, ∀ t : ℕ, ∀ Q : Finset ℕ, 33 ≤ t →
      (∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      23 ∉ Q → 137 ∉ Q → 547 ∉ Q →
      (2 ^ (2 ^ t) + 1) * 256 * (∏ p ∈ Q, (p + 1)) =
        2 ^ (2 ^ t + 1) * 243 * (∏ p ∈ Q, p) → t ≤ T := by
  refine ⟨127, ?_⟩
  intro t Q ht hQ h23 h137 h547 E
  by_contra! hlarge
  obtain ⟨r, hr, C⟩ := high_fermat_context (by omega) hQ E
  have h3 : 3 ∉ Q.erase r := fun hp =>
    (hQ 3 (Finset.mem_of_mem_erase hp)).2.2 rfl
  apply root_contradiction C h3 [3,23,137,547] ?_ code depth fuel blocks hc
  intro y hy hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact h3 hp
  · exact h23 (Finset.mem_of_mem_erase hp)
  · exact h137 (Finset.mem_of_mem_erase hp)
  · exact h547 (Finset.mem_of_mem_erase hp)

end Erdos1052HighSevenVariableIntervalGraphAdapter

/- END HighSevenVariableIntervalGraphAdapterUnchecked.lean -/

/- BEGIN HighSevenThreeSeedErasureV2Unchecked.lean -/

/- Erasing three distinct charged actual seeds preserves the ordinary graph
and leaves at most two factors of 3 in its successor ledger. For high Fermat
seeds the lost abundance is still inside the existing strict interval.
Append after HighSevenChargedSeedErasureUnchecked. No finite search or
exclusion theorem is assumed. The common source facts are credited to the
accepted root reduction used by that helper. -/
namespace Erdos1052HighSevenThreeSeedErasure
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow)

structure TwoChargeGraph (P : Finset ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3
  s1 : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ q ∈ P,
    c ∣ p + 1 → c ∣ q + 1 → p = q
  s6 : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 3 ^ 3 ∣ ∏ p ∈ P, (p + 1)
  charge : ∑ p ∈ P, (p + 1).factorization 3 ≤ 2
  lower : (243 / 128 : ℚ) / (1 + 1 / (2 : ℚ) ^ 128) <
    ∏ p ∈ P, (1 + 1 / (p : ℚ))
  upper : (∏ p ∈ P, (1 + 1 / (p : ℚ))) < 243 / 128

theorem global_ledger {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q)) :
    ¬ 3 ^ 6 ∣ ∏ q ∈ Q, (q + 1) := by
  intro hd
  have hd' : 3 ^ 6 ∣ 2 ^ (a + 1) * 3 ^ 5 * ∏ q ∈ Q, q := by
    have hh := dvd_mul_of_dvd_right hd ((2 ^ a + 1) * 256)
    rw [E] at hh
    simpa only [show (243 : ℕ) = 3 ^ 5 by norm_num] using hh
  have hd'' : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ (a + 1) * ∏ q ∈ Q, q) := by
    simpa only [show (3 : ℕ) ^ 6 = 3 ^ 5 * 3 by norm_num,
      mul_assoc, mul_comm, mul_left_comm] using hd'
  have ht := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < (3 : ℕ) ^ 5) hd''
  rcases Nat.prime_three.dvd_mul.mp ht with ht | ht
  · have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
      (Nat.prime_three.dvd_of_dvd_pow ht)
    norm_num at hh
  · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp ht
    have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ p hp).1).mp hd
    exact (hQ p hp).2.2 hh.symm

theorem erased_ledger {a : ℕ} {Q S : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q))
    (hSQ : S ⊆ Q) (hcard : S.card = 3)
    (hcharged : ∀ s ∈ S, s % 3 = 2) :
    ¬ 3 ^ 3 ∣ ∏ p ∈ Q \ S, (p + 1) := by
  have hS : 3 ^ S.card ∣ ∏ s ∈ S, (s + 1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun s hs =>
      Nat.dvd_of_mod_eq_zero (by have := hcharged s hs; omega)
  rw [hcard] at hS
  intro hd
  have hh := Nat.mul_dvd_mul hd hS
  rw [Finset.prod_sdiff hSQ] at hh
  exact global_ledger hQ E (by
    simpa only [show (3 : ℕ) ^ 3 * 3 ^ 3 = 3 ^ 6 by norm_num] using hh)

theorem charge_le_two {P : Finset ℕ}
    (hled : ¬ 3 ^ 3 ∣ ∏ p ∈ P, (p + 1)) :
    ∑ p ∈ P, (p + 1).factorization 3 ≤ 2 := by
  have hd : 3 ^ (∑ p ∈ P, (p + 1).factorization 3) ∣ ∏ p ∈ P, (p + 1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ =>
      (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : p + 1 ≠ 0)).mpr le_rfl
  by_contra hh
  have hn : 3 ≤ ∑ p ∈ P, (p + 1).factorization 3 := by omega
  obtain ⟨d, he⟩ := Nat.exists_eq_add_of_le hn
  have hp : (3 : ℕ) ^ 3 ∣ 3 ^ (∑ p ∈ P, (p + 1).factorization 3) := by
    rw [he, pow_add]
    exact ⟨3 ^ d, rfl⟩
  exact hled (hp.trans hd)

theorem large_seeds_interval {a : ℕ} {Q S : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (hSQ : S ⊆ Q)
    (hcard : S.card = 3) (ha : 132 ≤ a)
    (hfloor : ∀ s ∈ S, 2 ^ 130 ≤ s)
    (E : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q)) :
    (243 / 128 : ℚ) / (1 + 1 / (2 : ℚ) ^ 128) <
        ∏ p ∈ Q \ S, (1 + 1 / (p : ℚ)) ∧
      (∏ p ∈ Q \ S, (1 + 1 / (p : ℚ))) < 243 / 128 := by
  have hprod : (0 : ℚ) < ∏ p ∈ Q \ S, (1 + 1 / (p : ℚ)) := by
    apply Finset.prod_pos
    intro p hp
    have hpq : (0 : ℚ) < p := by
      exact_mod_cast (hQ p (Finset.mem_sdiff.mp hp).1).1.pos
    positivity
  have hS0 : (0 : ℚ) ≤ ∏ s ∈ S, (1 + 1 / (s : ℚ)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hS1 : (1 : ℚ) ≤ ∏ s ∈ S, (1 + 1 / (s : ℚ)) := by
    calc
      1 = ∏ _s ∈ S, (1 : ℚ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num)
        (fun _ _ => le_add_of_nonneg_right (by positivity))
  have hSupper : (∏ s ∈ S, (1 + 1 / (s : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 130) ^ 3 := by
    calc
      _ ≤ ∏ _s ∈ S, (1 + 1 / (2 : ℚ) ^ 130) := by
        apply Finset.prod_le_prod (fun _ _ => by positivity)
        intro s hs
        have hsq : (2 : ℚ) ^ 130 ≤ s := by exact_mod_cast hfloor s hs
        simpa only [add_comm] using
          add_le_add_left (one_div_le_one_div_of_le (by positivity) hsq) 1
      _ = _ := by rw [Finset.prod_const, hcard]
  have ha_inv : 1 / (2 : ℚ) ^ a ≤ 1 / (2 : ℚ) ^ 132 :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) ha)
  have ha_one : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 132 := by
    simpa only [add_comm] using add_le_add_left ha_inv 1
  have hfactor : (1 + 1 / (2 : ℚ) ^ a) *
      (∏ s ∈ S, (1 + 1 / (s : ℚ))) < 1 + 1 / (2 : ℚ) ^ 128 := by
    calc
      _ ≤ (1 + 1 / (2 : ℚ) ^ 132) * (1 + 1 / (2 : ℚ) ^ 130) ^ 3 :=
        mul_le_mul ha_one hSupper hS0 (by positivity)
      _ < _ := by norm_num
  have hone : (1 : ℚ) < (1 + 1 / (2 : ℚ) ^ a) *
      (∏ s ∈ S, (1 + 1 / (s : ℚ))) := by
    have hi : (0 : ℚ) < 1 / (2 : ℚ) ^ a := by positivity
    calc
      1 < 1 + 1 / (2 : ℚ) ^ a := by linarith
      _ = (1 + 1 / (2 : ℚ) ^ a) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hS1 (by positivity)
  have heq := Erdos1052HighSevenSeedErasure.balance_q hQ E
  rw [← Finset.prod_sdiff (f := fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)) hSQ] at heq
  have hnorm : ((1 + 1 / (2 : ℚ) ^ a) *
      (∏ s ∈ S, (1 + 1 / (s : ℚ)))) *
      (∏ p ∈ Q \ S, (1 + 1 / (p : ℚ))) = 243 / 128 := by
    calc
      _ = (1 + 1 / (2 : ℚ) ^ a) *
          ((∏ p ∈ Q \ S, (1 + 1 / (p : ℚ))) *
            (∏ s ∈ S, (1 + 1 / (s : ℚ)))) := by ring
      _ = _ := heq
  constructor
  · apply (div_lt_iff₀ (by positivity : (0 : ℚ) < 1 + 1 / (2 : ℚ) ^ 128)).mpr
    calc
      (243 / 128 : ℚ) = _ := hnorm.symm
      _ < (1 + 1 / (2 : ℚ) ^ 128) *
          (∏ p ∈ Q \ S, (1 + 1 / (p : ℚ))) :=
        mul_lt_mul_of_pos_right hfactor hprod
      _ = _ := mul_comm _ _
  · calc
      (∏ p ∈ Q \ S, (1 + 1 / (p : ℚ))) =
          1 * (∏ p ∈ Q \ S, (1 + 1 / (p : ℚ))) := (one_mul _).symm
      _ < ((1 + 1 / (2 : ℚ) ^ a) * (∏ s ∈ S, (1 + 1 / (s : ℚ)))) *
          (∏ p ∈ Q \ S, (1 + 1 / (p : ℚ))) :=
        mul_lt_mul_of_pos_right hone hprod
      _ = _ := hnorm

theorem erased_graph {a : ℕ} {Q S : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q))
    (hSQ : S ⊆ Q) (hcard : S.card = 3)
    (hseed : ∀ s ∈ S, s ∣ 2 ^ a + 1)
    (hcharged : ∀ s ∈ S, s % 3 = 2)
    (ha : 132 ≤ a) (hfloor : ∀ s ∈ S, 2 ^ 130 ≤ s) :
    TwoChargeGraph (Q \ S) := by
  have hQ2 : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 := fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1⟩
  have hK : ∀ c, c.Prime → c ∣ 243 → c ∈ ({3} : Finset ℕ) := by
    simpa using prime_dvd_prime_pow (z := 3) (e := 5) Nat.prime_three
  obtain ⟨closed, _, unique, blocked, _, square, _, _⟩ := facts hQ2 hK E
  have hblock : ∀ s ∈ S, ∀ p ∈ Q, ¬ s ∣ p + 1 := by
    intro s hs
    exact blocked s (hQ s (hSQ hs)).1 (hQ s (hSQ hs)).2.1
      (by simpa using (hQ s (hSQ hs)).2.2) (hseed s hs)
  have hled := erased_ledger hQ E hSQ hcard hcharged
  obtain ⟨lower, upper⟩ := large_seeds_interval hQ2 hSQ hcard ha hfloor E
  refine ⟨(fun p hp => hQ p (Finset.mem_sdiff.mp hp).1), ?_, ?_, ?_,
    hled, charge_le_two hled, lower, upper⟩
  · intro c hc hc2 hc3 p hp hd
    refine Finset.mem_sdiff.mpr ⟨closed c hc hc2 (by simpa using hc3)
      p (Finset.mem_sdiff.mp hp).1 hd, ?_⟩
    intro hcS
    exact hblock c hcS p (Finset.mem_sdiff.mp hp).1 hd
  · intro c hc hc2 hc3 p hp q hq hd hd'
    exact unique c hc hc2 (by simpa using hc3) p (Finset.mem_sdiff.mp hp).1
      q (Finset.mem_sdiff.mp hq).1 hd hd'
  · intro c hc hc2 hc3 p hp
    exact square c hc hc2 (by simpa using hc3) p (Finset.mem_sdiff.mp hp).1

theorem fermat_seed_floor {t s : ℕ} (ht : 128 ≤ t) (hs : s.Prime)
    (hd : s ∣ 2 ^ (2 ^ t) + 1) : 2 ^ 130 ≤ s := by
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt t s (by omega) hs hd
  have hdiv : 2 ^ (t + 2) ∣ s - 1 := ⟨k, by rw [hk, Nat.add_sub_cancel, Nat.mul_comm]⟩
  have hs1 : 0 < s - 1 := by have := hs.two_le; omega
  have hpow : (2 : ℕ) ^ 130 ≤ 2 ^ (t + 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hh := hpow.trans (Nat.le_of_dvd hs1 hdiv)
  omega

theorem three_fermat_seeds {t : ℕ} {Q S : Finset ℕ} (ht : 128 ≤ t)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2 ^ (2 ^ t) + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (2 ^ t + 1) * 243 * (∏ q ∈ Q, q))
    (hSQ : S ⊆ Q) (hcard : S.card = 3)
    (hseed : ∀ s ∈ S, s ∣ 2 ^ (2 ^ t) + 1)
    (hcharged : ∀ s ∈ S, s % 3 = 2) : TwoChargeGraph (Q \ S) := by
  apply erased_graph hQ E hSQ hcard hseed hcharged
  · calc
      132 ≤ (2 : ℕ) ^ 8 := by decide
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
  · intro s hs
    exact fermat_seed_floor ht (hQ s (hSQ hs)).1 (hseed s hs)

theorem at_least_three_fermat_seeds {t : ℕ} {Q : Finset ℕ} (ht : 128 ≤ t)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2 ^ (2 ^ t) + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (2 ^ t + 1) * 243 * (∏ q ∈ Q, q))
    (hthree : 3 ≤ (Q.filter (fun q => q % 3 = 2 ∧ q ∣ 2 ^ (2 ^ t) + 1)).card) :
    ∃ S : Finset ℕ, S ⊆ Q ∧ S.card = 3 ∧ TwoChargeGraph (Q \ S) := by
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hthree
  have hSQ : S ⊆ Q := fun s hs => (Finset.mem_filter.mp (hS hs)).1
  refine ⟨S, hSQ, hcard, three_fermat_seeds ht hQ E hSQ hcard ?_ ?_⟩
  · intro s hs
    exact (Finset.mem_filter.mp (hS hs)).2.2
  · intro s hs
    exact (Finset.mem_filter.mp (hS hs)).2.1

theorem two_charge_implies_four_charge {P : Finset ℕ} (C : TwoChargeGraph P) :
    ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1) := by
  intro hd
  exact C.led ((by norm_num : (3 : ℕ) ^ 3 ∣ 3 ^ 5).trans hd)

end Erdos1052HighSevenThreeSeedErasure

/- END HighSevenThreeSeedErasureV2Unchecked.lean -/

/- BEGIN HighSevenThreeSeedIntervalAdapterUnchecked.lean -/

/- Append after the abstract interval context and three-seed erasure helper.
The common context forgets the stronger budget-two bound; the original
TwoChargeGraph and its charge field remain available for a sharper checker. -/
namespace Erdos1052HighSevenThreeSeedIntervalAdapter
open Erdos1052HighSevenThreeSeedErasure

theorem interval_context {P : Finset ℕ} {m : ℕ} (C : TwoChargeGraph P) :
    E7Interval0.Ctx P m := by
  exact ⟨fun p hp => ⟨(C.hP p hp).1, (C.hP p hp).2.1⟩,
    C.s1, C.s3, C.s6, two_charge_implies_four_charge C, C.lower.le, C.upper⟩

theorem three_not_mem {P : Finset ℕ} (C : TwoChargeGraph P) : 3 ∉ P := by
  intro h3
  exact (C.hP 3 h3).2.2 rfl

end Erdos1052HighSevenThreeSeedIntervalAdapter

/- END HighSevenThreeSeedIntervalAdapterUnchecked.lean -/


#print axioms E7Interval0.balance_q
#print axioms E7Interval0.up_kill
#print axioms E7Interval18.raised_state
#print axioms E7Interval30.prefix_lower
#print axioms E7Interval30.context_upper
#print axioms E7Interval30.cutoff_sound
#print axioms Erdos1052IntervalVariableRankChecker.sound
#print axioms Erdos1052IntervalVariableRankChecker.checkpoint_contradiction
#print axioms Erdos1052IntervalVariableRankChecker.root_contradiction
#print axioms Erdos1052HighSevenSeedErasure.balance_q
#print axioms Erdos1052HighSevenSeedErasure.large_seed_interval
#print axioms Erdos1052HighSevenSeedErasure.erased_graph
#print axioms Erdos1052HighSevenSeedErasure.high_fermat_seed
#print axioms Erdos1052HighSevenSeedErasure.bound_of_forest_exclusion
#print axioms Erdos1052HighSevenVariableIntervalGraphAdapter.erased_context
#print axioms Erdos1052HighSevenVariableIntervalGraphAdapter.high_fermat_context
#print axioms Erdos1052HighSevenVariableIntervalGraphAdapter.level_bound_of_checked_forest
#print axioms Erdos1052HighSevenThreeSeedErasure.global_ledger
#print axioms Erdos1052HighSevenThreeSeedErasure.erased_ledger
#print axioms Erdos1052HighSevenThreeSeedErasure.charge_le_two
#print axioms Erdos1052HighSevenThreeSeedErasure.large_seeds_interval
#print axioms Erdos1052HighSevenThreeSeedErasure.erased_graph
#print axioms Erdos1052HighSevenThreeSeedErasure.fermat_seed_floor
#print axioms Erdos1052HighSevenThreeSeedErasure.three_fermat_seeds
#print axioms Erdos1052HighSevenThreeSeedErasure.at_least_three_fermat_seeds
#print axioms Erdos1052HighSevenThreeSeedErasure.two_charge_implies_four_charge
#print axioms Erdos1052HighSevenThreeSeedIntervalAdapter.interval_context
#print axioms Erdos1052HighSevenThreeSeedIntervalAdapter.three_not_mem
