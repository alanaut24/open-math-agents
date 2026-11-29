import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib

/- Standalone high-even interval graph sizing leaf. Saved guidance only;
no public target or successful kernel computation is asserted. Credit:
@Dolcruz endpoint packing; @gregplumbly, @aroth01, @adammcarter forest work. -/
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


/- Finite variable-window certificates for the abstract interval graph.
The guide and all boundary states are untrusted; checkpoint_contradiction
checks the cutoff, complete child list, and previously closed holes. -/
namespace E7IntervalChunks
open E7Interval0 (Ctx St)
open Erdos1052IntervalVariableRankChecker

structure Hyp (P : Finset ℕ) : Prop where
  C : Ctx P 0
  h3 : 3 ∉ P

theorem chunk {P : Finset ℕ} (H : Hyp P)
    (code : Code) (blocks : List ℕ)
    (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False)
    {X Y : List ℕ} {N : ℕ}
    (hc : (check code 3 holes 64 (start blocks) X Y N).isSome = true)
    (hX : ∀ x ∈ X, x < N) : St P X Y N → False := by
  intro hs
  exact checkpoint_contradiction H.C H.h3 code 3 64 blocks holes hholes hc hs hX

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

end E7IntervalChunks


/- Explicit graph hypotheses used by the high-even prime-prefix hierarchy.
No seed, parity, exact balance, or finite-search result is assumed here. -/
namespace Erdos1052IntervalGraphContext
open scoped BigOperators

theorem interval_hyp {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ q ∈ P,
      c ∣ p + 1 → c ∣ q + 1 → p = q)
    (s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1)
    (led : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1))
    (lower : (243 / 128 : ℚ) / (1 + 1 / (2 : ℚ) ^ 128) ≤
      ∏ p ∈ P, (1 + 1 / (p : ℚ)))
    (upper : (∏ p ∈ P, (1 + 1 / (p : ℚ))) < 243 / 128) :
    E7IntervalChunks.Hyp P := by
  refine ⟨⟨?_, s1, s3, s6, led, lower, upper⟩, ?_⟩
  · intro p hp
    exact ⟨(hP p hp).1, by have := (hP p hp).2.1; omega⟩
  · intro hp
    have := (hP 3 hp).2.1
    omega

theorem state_of_prefix {P : Finset ℕ} {X : List ℕ} {N : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (hnd : X.Nodup) (hinc : X.toFinset ⊆ P)
    (hbelow : ∀ p ∈ P, p < N → p ∈ X.toFinset) :
    E7Interval0.St P X [3,23,137,547] N := by
  refine ⟨fun p hp => hinc (List.mem_toFinset.mpr hp), hnd, ?_, ?_⟩
  · intro y hy hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · have := (hP 3 hp).2.1
      omega
    · exact (hP 23 hp).2.2 (by decide)
    · exact (hP 137 hp).2.2 (by decide)
    · exact (hP 547 hp).2.2 (by decide)
  · intro p hp hlt
    exact List.mem_toFinset.mp (hbelow p hp hlt)

theorem prefix_of_state {P : Finset ℕ} {X Y : List ℕ} {N : ℕ}
    (h : E7Interval0.St P X Y N) :
    X.toFinset ⊆ P ∧ (∀ p ∈ P, p < N → p ∈ X.toFinset) := by
  constructor
  · intro p hp
    exact h.1 p (List.mem_toFinset.mp hp)
  · intro p hp hlt
    exact List.mem_toFinset.mpr (h.2.2.2 p hp hlt)

theorem initial {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) :
    E7Interval0.St P [] [3,23,137,547] 5 := by
  apply state_of_prefix hP (by simp) (by simp)
  intro p hp hlt
  have hp4 : p = 4 := by have := (hP p hp).2.1; omega
  subst p
  exact False.elim ((by decide : ¬ Nat.Prime 4) (hP 4 hp).1)

end Erdos1052IntervalGraphContext

namespace E7HighIntervalLeafH130
open E7Interval0 (St)
open Erdos1052IntervalVariableRankChecker
open E7IntervalChunks (Hyp chunk dead_nil dead_cons dead_holes)
def code : Code := (.node (.node (.node (.node (.leaf 28) (.node (.leaf 10) (.leaf 21))) (.leaf 20)) (.node (.leaf 11) (.node (.node (.node (.leaf 29) (.leaf 27)) (.node (.node (.leaf 44) (.node (.node (.node (.node (.node (.leaf 59) (.node (.leaf 92) (.node (.leaf 67) (.node (.node (.leaf 74) (.leaf 116)) (.node (.node (.leaf 33) (.leaf 133)) (.node (.node (.leaf 148) (.leaf 164)) (.node (.leaf 141) (.leaf 140)))))))) (.leaf 51)) (.node (.node (.leaf 42) (.leaf 69)) (.leaf 61))) (.node (.leaf 34) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 165) (.leaf 99)) (.node (.node (.leaf 172) (.leaf 196)) (.node (.leaf 180) (.leaf 115)))) (.node (.node (.node (.leaf 41) (.leaf 220)) (.node (.leaf 308) (.leaf 157))) (.node (.node (.leaf 188) (.leaf 149)) (.node (.leaf 139) (.leaf 244))))) (.leaf 108)) (.leaf 100)) (.leaf 84)) (.node (.node (.leaf 50) (.node (.node (.leaf 124) (.node (.leaf 0) (.node (.node (.leaf 49) (.leaf 107)) (.leaf 125)))) (.leaf 58))) (.node (.leaf 25) (.leaf 85)))) (.leaf 17)))) (.leaf 35))) (.leaf 36))) (.leaf 2)))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 53) (.leaf 60)) (.leaf 9)) (.node (.node (.node (.leaf 68) (.node (.leaf 76) (.node (.leaf 77) (.node (.node (.node (.leaf 101) (.leaf 83)) (.node (.node (.node (.leaf 91) (.leaf 82)) (.node (.leaf 132) (.node (.leaf 90) (.leaf 156)))) (.leaf 109))) (.node (.leaf 93) (.node (.leaf 75) (.node (.leaf 117) (.leaf 66)))))))) (.leaf 43)) (.leaf 45))) (.leaf 18)) (.node (.node (.leaf 37) (.node (.leaf 52) (.leaf 26))) (.leaf 1))) (.leaf 13)) (.node (.leaf 19) (.leaf 5))) (.leaf 3)) (.node (.leaf 4) (.leaf 12))))
def y : List ℕ := [3,23,137,547]
def x0 : List ℕ := [507901,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x1 : List ℕ := [316391,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x2 : List ℕ := [792551,524287,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x3 : List ℕ := [38273023,8126431,2113471,1048573,786431,524287,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x4 : List ℕ := [274852660351,41470079491,2147483647,16907767,8126431,2113471,1048573,786431,524287,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x5 : List ℕ := [266286891007,41470079491,2147483647,16907767,8126431,2113471,1048573,786431,524287,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x6 : List ℕ := [41470079491,2147483647,16907767,8126431,2113471,1048573,786431,524287,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x7 : List ℕ := [16907767,8126431,2113471,1048573,786431,524287,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x8 : List ℕ := [8126431,2113471,1048573,786431,524287,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x9 : List ℕ := [786431,524287,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x10 : List ℕ := [65011447,8126431,2113471,1048573,780287,524287,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x11 : List ℕ := [8126431,2113471,1048573,780287,524287,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x12 : List ℕ := [13393927,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x13 : List ℕ := [13393927,12189647,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x14 : List ℕ := [65011447,33554167,30795487,16907767,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x15 : List ℕ := [16907767,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x16 : List ℕ := [260045791,67631071,38273023,33554167,16777183,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x17 : List ℕ := [33554167,16777183,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x18 : List ℕ := [61590973,30795487,16777183,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x19 : List ℕ := [67631071,33554167,30795487,16777183,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x20 : List ℕ := [33554167,30795487,16777183,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x21 : List ℕ := [16907767,16777183,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x22 : List ℕ := [16777183,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x23 : List ℕ := [33554167,16252861,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x24 : List ℕ := [541048567,67631071,16777183,16252861,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x25 : List ℕ := [16777183,16252861,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x26 : List ℕ := [780137363,67631071,65011447,33554167,13393927,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x27 : List ℕ := [541048567,67631071,65011447,33554167,13393927,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x28 : List ℕ := [2080366303,1073733343,428605663,67631071,65011447,33554167,13393927,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x29 : List ℕ := [1073733343,428605663,67631071,65011447,33554167,13393927,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x30 : List ℕ := [428605663,67631071,65011447,33554167,13393927,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x31 : List ℕ := [65011447,33554167,13393927,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x32 : List ℕ := [33554167,13393927,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x33 : List ℕ := [16907767,13393927,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x34 : List ℕ := [13393927,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x35 : List ℕ := [8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x36 : List ℕ := [4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x37 : List ℕ := [67108351,16907767,8126431,3348481,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x38 : List ℕ := [67631071,16777183,8126431,3348481,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x39 : List ℕ := [16777183,8126431,3348481,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x40 : List ℕ := [805304831,67631071,16252861,8126431,3348481,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x41 : List ℕ := [541048567,67631071,16252861,8126431,3348481,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x42 : List ℕ := [67631071,16252861,8126431,3348481,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x43 : List ℕ := [16252861,8126431,3348481,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x44 : List ℕ := [8126431,3348481,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x45 : List ℕ := [3348481,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x46 : List ℕ := [38273023,8126431,3145721,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x47 : List ℕ := [30795487,8126431,3145721,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x48 : List ℕ := [8126431,3145721,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x49 : List ℕ := [3145721,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x50 : List ℕ := [2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x51 : List ℕ := [1048573,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x52 : List ℕ := [524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x53 : List ℕ := [30795487,16907767,16777183,4194271,2113471,524287,507901,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x54 : List ℕ := [16777183,4194271,2113471,524287,507901,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x55 : List ℕ := [16777183,13393927,4194271,2113471,524287,507901,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x56 : List ℕ := [30795487,12189623,4194271,2113471,524287,507901,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x57 : List ℕ := [12189623,4194271,2113471,524287,507901,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x58 : List ℕ := [3348481,2113471,524287,507901,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x59 : List ℕ := [3145721,2113471,524287,507901,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x60 : List ℕ := [524287,507901,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x61 : List ℕ := [12189623,4194271,2113471,524221,507901,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x62 : List ℕ := [524221,507901,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x63 : List ℕ := [253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x64 : List ℕ := [2113471,524287,253951,196583,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x65 : List ℕ := [67108351,38273023,8126431,2113471,1048573,524287,253951,196583,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x66 : List ℕ := [67631071,65011447,38273023,8126431,2113471,1048573,524287,253951,196583,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x67 : List ℕ := [8126431,2113471,1048573,524287,253951,196583,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x68 : List ℕ := [2113471,1048573,524287,253951,196583,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x69 : List ℕ := [196583,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x70 : List ℕ := [12484543,8126401,2113471,1048573,524287,262111,195071,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x71 : List ℕ := [12484543,2113471,1048573,524287,253951,195071,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x72 : List ℕ := [260045791,67631071,8126431,2113471,1048573,524287,253951,195071,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x73 : List ℕ := [12484543,2113471,1048447,524287,253951,195071,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x74 : List ℕ := [66571722487,8321465311,4328388541,2164194271,2147483647,260045791,67631071,8126431,2113471,1048447,524287,253951,195071,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x75 : List ℕ := [4328388541,2164194271,2147483647,260045791,67631071,8126431,2113471,1048447,524287,253951,195071,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x76 : List ℕ := [1224734431,260045791,67631071,8126431,2113471,1048447,524287,253951,195071,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x77 : List ℕ := [8126431,2113471,1048447,524287,253951,195071,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x78 : List ℕ := [2113471,1048447,524287,253951,195071,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x79 : List ℕ := [8126431,2096893,1048447,524287,253951,195071,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x80 : List ℕ := [1048447,524287,253951,195071,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x81 : List ℕ := [524287,253951,195071,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x82 : List ℕ := [253951,195071,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x83 : List ℕ := [195071,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x84 : List ℕ := [33554167,4194271,2113471,1048573,1048447,786431,524287,149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x85 : List ℕ := [786431,524287,149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x86 : List ℕ := [2113471,1048573,1048447,780287,524287,149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x87 : List ℕ := [780287,524287,149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x88 : List ℕ := [524287,149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x89 : List ℕ := [316391,149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x90 : List ℕ := [786431,262111,149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x91 : List ℕ := [524287,262111,149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x92 : List ℕ := [262111,149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x93 : List ℕ := [428605663,260045791,67631071,33554167,13393927,8126431,4194271,2113471,1048447,253951,149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x94 : List ℕ := [260045791,67631071,33554167,13393927,8126431,4194271,2113471,1048447,253951,149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x95 : List ℕ := [67631071,33554167,13393927,8126431,4194271,2113471,1048447,253951,149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x96 : List ℕ := [13393927,8126431,4194271,2113471,1048447,253951,149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x97 : List ℕ := [8126431,4194271,2113471,1048447,253951,149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x98 : List ℕ := [3348481,2113471,1048447,253951,149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x99 : List ℕ := [2113471,1048447,253951,149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x100 : List ℕ := [4194271,2096893,1048447,253951,149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x101 : List ℕ := [1048447,253951,149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x102 : List ℕ := [786431,253951,149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x103 : List ℕ := [780287,253951,149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x104 : List ℕ := [196583,149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def x105 : List ℕ := [149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]
def b0 : List ℕ := [17932096504120690353646891253726374006153597051972262114314]
def h0 : List (List ℕ × List ℕ × ℕ) := []
def b1 : List ℕ := [551302236880060673656530923316368133434814215061609387012404]
def h1 : List (List ℕ × List ℕ × ℕ) := []
def b2 : List ℕ := [44955075506326888871587911458493516736145931918697432263]
def h2 : List (List ℕ × List ℕ × ℕ) := []
def b3 : List ℕ := [21059308675475689405018184981386778580082341090947264048496421490867151744]
def h3 : List (List ℕ × List ℕ × ℕ) := []
def b4 : List ℕ := [51895244541255392370554804]
def h4 : List (List ℕ × List ℕ × ℕ) := []
def b5 : List ℕ := [3933138613902154537120519758881015297]
def h5 : List (List ℕ × List ℕ × ℕ) := []
def b6 : List ℕ := [130453181685986989798747873332067935724137832833]
def h6 : List (List ℕ × List ℕ × ℕ) := [(x5,y,266286891008),(x4,y,274852660352)]
def b7 : List ℕ := [95570380590977166948591858145053484762480320125313330471937]
def h7 : List (List ℕ × List ℕ × ℕ) := [(x6,y,41470079492)]
def b8 : List ℕ := [4615198753289778211342715053322906626196481]
def h8 : List (List ℕ × List ℕ × ℕ) := [(x7,y,16907768),(x3,y,38273024)]
def b9 : List ℕ := [18629575822909454640146571147146200995420695462504467331433892916]
def h9 : List (List ℕ × List ℕ × ℕ) := [(x8,y,8126432)]
def b10 : List ℕ := [103292416073692603201441429785251490810904702895448550182450143103911561]
def h10 : List (List ℕ × List ℕ × ℕ) := []
def b11 : List ℕ := [282460622455302097114099990548490700845701911653766002526117208353]
def h11 : List (List ℕ × List ℕ × ℕ) := [(x10,y,65011448)]
def b12 : List ℕ := [480332142762507668795614005423371821276820682150]
def h12 : List (List ℕ × List ℕ × ℕ) := []
def b13 : List ℕ := [1758869757894094323218617830076417024]
def h13 : List (List ℕ × List ℕ × ℕ) := []
def b14 : List ℕ := [40379309240598477580646454709342668657274137954321014216643787285638874241]
def h14 : List (List ℕ × List ℕ × ℕ) := []
def b15 : List ℕ := [1916342001252888580193926864179807267119158]
def h15 : List (List ℕ × List ℕ × ℕ) := [(x14,y,65011448)]
def b16 : List ℕ := [2855510274782392578328561584639585123679872408261472385]
def h16 : List (List ℕ × List ℕ × ℕ) := []
def b17 : List ℕ := [137313131729835601518568286815897936806271996221802583661371510]
def h17 : List (List ℕ × List ℕ × ℕ) := [(x16,y,260045792)]
def b18 : List ℕ := [5998896949069698330509972294826966591893990772655254457282612]
def h18 : List (List ℕ × List ℕ × ℕ) := []
def b19 : List ℕ := [76316573716525039776976718406388459378206882492156445900680749002881]
def h19 : List (List ℕ × List ℕ × ℕ) := []
def b20 : List ℕ := [47907481001615140987340466971330647885226981632744260172661633]
def h20 : List (List ℕ × List ℕ × ℕ) := [(x19,y,67631072)]
def b21 : List ℕ := [637732590619156637326668959013186511942]
def h21 : List (List ℕ × List ℕ × ℕ) := []
def b22 : List ℕ := [899147074446325601316392704627715233]
def h22 : List (List ℕ × List ℕ × ℕ) := [(x21,y,16907768),(x20,y,33554168),(x18,y,61590974),(x17,y,33554168)]
def b23 : List ℕ := [44562482684135165419286227238684667942732250899328]
def h23 : List (List ℕ × List ℕ × ℕ) := []
def b24 : List ℕ := [39502421209088706150916195403585298260849160193]
def h24 : List (List ℕ × List ℕ × ℕ) := []
def b25 : List ℕ := [5061608754414194678609379388151017014498297434298385113158]
def h25 : List (List ℕ × List ℕ × ℕ) := [(x24,y,541048568)]
def b26 : List ℕ := [16502962296965542]
def h26 : List (List ℕ × List ℕ × ℕ) := []
def b27 : List ℕ := [33241020859672874447262158421732626106298414907905]
def h27 : List (List ℕ × List ℕ × ℕ) := []
def b28 : List ℕ := [38017022597940934150723037225007833092534]
def h28 : List (List ℕ × List ℕ × ℕ) := []
def b29 : List ℕ := [62038492123117951748535240581408803201874977174]
def h29 : List (List ℕ × List ℕ × ℕ) := [(x28,y,2080366304)]
def b30 : List ℕ := [154983356933937046152032931883118086896520942133428762375953768303745]
def h30 : List (List ℕ × List ℕ × ℕ) := [(x29,y,1073733344)]
def b31 : List ℕ := [154897992412831746864048572156797629792634947769368871838907723326816]
def h31 : List (List ℕ × List ℕ × ℕ) := [(x30,y,428605664),(x27,y,541048568),(x26,y,780137364)]
def b32 : List ℕ := [7559699892115335847559743398272]
def h32 : List (List ℕ × List ℕ × ℕ) := [(x31,y,65011448)]
def b33 : List ℕ := [86014940645473189028566216017439610351224467605574]
def h33 : List (List ℕ × List ℕ × ℕ) := []
def b34 : List ℕ := [11221782317964096500508079558526988891803518887066564797662081]
def h34 : List (List ℕ × List ℕ × ℕ) := [(x33,y,16907768),(x32,y,33554168)]
def b35 : List ℕ := [30905208740372223586157746832220626940529860936705]
def h35 : List (List ℕ × List ℕ × ℕ) := [(x34,y,13393928),(x25,y,16777184),(x23,y,33554168),(x22,y,16777184),(x15,y,16907768)]
def b36 : List ℕ := [135922567217766088207221021129678096150428619272257825]
def h36 : List (List ℕ × List ℕ × ℕ) := [(x35,y,8126432),(x13,y,13393928),(x12,y,13393928)]
def b37 : List ℕ := [50952501698381506566208612187008041837496513419752772134291152912389249]
def h37 : List (List ℕ × List ℕ × ℕ) := []
def b38 : List ℕ := [66642816926800085406541935861166249527425]
def h38 : List (List ℕ × List ℕ × ℕ) := []
def b39 : List ℕ := [12357625089405263419194625940471409475899624938090077094785]
def h39 : List (List ℕ × List ℕ × ℕ) := [(x38,y,67631072)]
def b40 : List ℕ := [529049185311515446]
def h40 : List (List ℕ × List ℕ × ℕ) := []
def b41 : List ℕ := [629219268488058422748481553601801192415016929350]
def h41 : List (List ℕ × List ℕ × ℕ) := []
def b42 : List ℕ := [63376971426630997708607180672343233921704541423190]
def h42 : List (List ℕ × List ℕ × ℕ) := [(x41,y,541048568),(x40,y,805304832)]
def b43 : List ℕ := [4948550863966890364455362621923398]
def h43 : List (List ℕ × List ℕ × ℕ) := [(x42,y,67631072)]
def b44 : List ℕ := [2532109650742579874332595743422138959731713623004485665]
def h44 : List (List ℕ × List ℕ × ℕ) := [(x43,y,16252862),(x39,y,16777184),(x37,y,67108352)]
def b45 : List ℕ := [33109986357998524413841407586733378216945362955526]
def h45 : List (List ℕ × List ℕ × ℕ) := [(x44,y,8126432)]
def b46 : List ℕ := [1028632880397248586549572105923671269557116618380726528]
def h46 : List (List ℕ × List ℕ × ℕ) := []
def b47 : List ℕ := [21956041572735613076473353063774423317366192880033814]
def h47 : List (List ℕ × List ℕ × ℕ) := []
def b48 : List ℕ := [20491946190628239549982947591014073869185]
def h48 : List (List ℕ × List ℕ × ℕ) := [(x47,y,30795488),(x46,y,38273024)]
def b49 : List ℕ := [530952437921264495121761856585596949703845008015622]
def h49 : List (List ℕ × List ℕ × ℕ) := [(x48,y,8126432)]
def b50 : List ℕ := [4141813002949983194061211721385470175676423315060649102721]
def h50 : List (List ℕ × List ℕ × ℕ) := [(x49,y,3145722),(x45,y,3348482),(x36,y,4194272)]
def b51 : List ℕ := [10923565104404483649360155886106970332703824462721372049497426281528]
def h51 : List (List ℕ × List ℕ × ℕ) := []
def b52 : List ℕ := [252620161772984161761283887880073645105084432]
def h52 : List (List ℕ × List ℕ × ℕ) := [(x51,y,1048574),(x50,y,2113472)]
def b53 : List ℕ := [5480084043905506179274861420085208376006654444730492916240]
def h53 : List (List ℕ × List ℕ × ℕ) := []
def b54 : List ℕ := [130472136107573402269287610390653282801615821441]
def h54 : List (List ℕ × List ℕ × ℕ) := [(x53,y,30795488)]
def b55 : List ℕ := [16830202642593816540124088217405925970242818842229145750]
def h55 : List (List ℕ × List ℕ × ℕ) := []
def b56 : List ℕ := [3431702139736552599583945]
def h56 : List (List ℕ × List ℕ × ℕ) := []
def b57 : List ℕ := [2280386502706913187553670675393118989108435028937789113494689]
def h57 : List (List ℕ × List ℕ × ℕ) := [(x56,y,30795488)]
def b58 : List ℕ := [35747902874798743163938642952660439810709133816485117295679701192070]
def h58 : List (List ℕ × List ℕ × ℕ) := []
def b59 : List ℕ := [2076148053370244187972805899555550977625233069999860219910]
def h59 : List (List ℕ × List ℕ × ℕ) := []
def b60 : List ℕ := [178154349500544508792145557354153331316898171248839913171826554048902]
def h60 : List (List ℕ × List ℕ × ℕ) := [(x59,y,3145722),(x58,y,3348482),(x57,y,12189624),(x55,y,16777184),(x54,y,16777184)]
def b61 : List ℕ := [259248349160470387473074037681870264525349297380063952310]
def h61 : List (List ℕ × List ℕ × ℕ) := []
def b62 : List ℕ := [597830084656006944975104246473012909525549295165722674709231829777]
def h62 : List (List ℕ × List ℕ × ℕ) := [(x61,y,12189624)]
def b63 : List ℕ := [649916072782932101941536307661930709890134]
def h63 : List (List ℕ × List ℕ × ℕ) := [(x62,y,524222),(x60,y,524288),(x52,y,524222),(x11,y,8126432),(x9,y,786432),(x2,y,792552),(x1,y,316392),(x0,y,507902)]
def b64 : List ℕ := [254599410279063581113255341674610499449338470]
def h64 : List (List ℕ × List ℕ × ℕ) := []
def b65 : List ℕ := [844313776076774150504360045405350228157883348246027328598436476363323224079]
def h65 : List (List ℕ × List ℕ × ℕ) := []
def b66 : List ℕ := [804273533590206239737998688224199686918946191911617293030465934757025]
def h66 : List (List ℕ × List ℕ × ℕ) := []
def b67 : List ℕ := [6419413498068498488930718000982177457809651794867591152989361300353]
def h67 : List (List ℕ × List ℕ × ℕ) := [(x66,y,67631072),(x65,y,67108352)]
def b68 : List ℕ := [17398247404179015775997734819615751765478609972359192838]
def h68 : List (List ℕ × List ℕ × ℕ) := [(x67,y,8126432)]
def b69 : List ℕ := [1038024282159927365629733870825777406858121685209017296164]
def h69 : List (List ℕ × List ℕ × ℕ) := [(x68,y,2113472),(x64,y,2113472)]
def b70 : List ℕ := [564728663693588042747974711276483971388210598317566005391825686]
def h70 : List (List ℕ × List ℕ × ℕ) := []
def b71 : List ℕ := [106400216029603501574706639094503932973516602488119607064150766713918855457]
def h71 : List (List ℕ × List ℕ × ℕ) := []
def b72 : List ℕ := [386017853496257803822733416495117170183018976425966499150929602081]
def h72 : List (List ℕ × List ℕ × ℕ) := []
def b73 : List ℕ := [24188228849712743025228329177191094663071207551016100677216641]
def h73 : List (List ℕ × List ℕ × ℕ) := []
def b74 : List ℕ := [134611162536900154687124647510010324817642603637174196792]
def h74 : List (List ℕ × List ℕ × ℕ) := []
def b75 : List ℕ := [265954123245917727400020059844137075773916076147078]
def h75 : List (List ℕ × List ℕ × ℕ) := [(x74,y,66571722488)]
def b76 : List ℕ := [240784608046343637496964207241661014454]
def h76 : List (List ℕ × List ℕ × ℕ) := []
def b77 : List ℕ := [69394003544213899181014143929870174620537571674031892943666706438]
def h77 : List (List ℕ × List ℕ × ℕ) := [(x76,y,1224734432),(x75,y,4328388542)]
def b78 : List ℕ := [2387948032538423855139551421940867999163821498098893532607161101697]
def h78 : List (List ℕ × List ℕ × ℕ) := [(x77,y,8126432),(x73,y,12484544)]
def b79 : List ℕ := [33677612804039750967560238635292888]
def h79 : List (List ℕ × List ℕ × ℕ) := []
def b80 : List ℕ := [2404363213782827212704138141520117487922898285478321673901441159558]
def h80 : List (List ℕ × List ℕ × ℕ) := [(x79,y,8126432),(x78,y,2113472)]
def b81 : List ℕ := [4544870217154578550078792415305776032711160325949916952]
def h81 : List (List ℕ × List ℕ × ℕ) := [(x80,y,1048448),(x72,y,260045792),(x71,y,12484544)]
def b82 : List ℕ := [1038805770123001586767378291899518700181854584896]
def h82 : List (List ℕ × List ℕ × ℕ) := [(x81,y,524288)]
def b83 : List ℕ := [118543929097679199802771849836115904]
def h83 : List (List ℕ × List ℕ × ℕ) := [(x82,y,253952),(x70,y,12484544)]
def b84 : List ℕ := [13819852754939589944167503073906654548190448948365818873701706379175606478736966]
def h84 : List (List ℕ × List ℕ × ℕ) := []
def b85 : List ℕ := [539309125035770480406136339701856279946105430216339871695620]
def h85 : List (List ℕ × List ℕ × ℕ) := [(x84,y,33554168)]
def b86 : List ℕ := [3212690673142192903077588695667934659568483615432933916590296]
def h86 : List (List ℕ × List ℕ × ℕ) := []
def b87 : List ℕ := [2180108467542005860151590]
def h87 : List (List ℕ × List ℕ × ℕ) := [(x86,y,2113472)]
def b88 : List ℕ := [132528449310255862989925644097226748415483328349334]
def h88 : List (List ℕ × List ℕ × ℕ) := [(x87,y,780288),(x85,y,786432)]
def b89 : List ℕ := [56189442273247185927400458673993868]
def h89 : List (List ℕ × List ℕ × ℕ) := []
def b90 : List ℕ := [1438263660207243273568485221320384025256259427096]
def h90 : List (List ℕ × List ℕ × ℕ) := []
def b91 : List ℕ := [1138308897502181854357310613089376126688606158080316169192993]
def h91 : List (List ℕ × List ℕ × ℕ) := []
def b92 : List ℕ := [16448966984014024612416273014637757566294017]
def h92 : List (List ℕ × List ℕ × ℕ) := [(x91,y,524288),(x90,y,786432)]
def b93 : List ℕ := [450990968200062127168286884844925792]
def h93 : List (List ℕ × List ℕ × ℕ) := []
def b94 : List ℕ := [43872695596671627124624873435035243075098695566094849]
def h94 : List (List ℕ × List ℕ × ℕ) := [(x93,y,428605664)]
def b95 : List ℕ := [151488396314769093097281183278524249343485873309169647291712001]
def h95 : List (List ℕ × List ℕ × ℕ) := [(x94,y,260045792)]
def b96 : List ℕ := [8709893482420907597645427128663365083530197220346864376787296]
def h96 : List (List ℕ × List ℕ × ℕ) := [(x95,y,67631072)]
def b97 : List ℕ := [22328335177109709745307311384466362580311446913084577]
def h97 : List (List ℕ × List ℕ × ℕ) := [(x96,y,13393928)]
def b98 : List ℕ := [2007906606892139799611871956929521676291138899766]
def h98 : List (List ℕ × List ℕ × ℕ) := []
def b99 : List ℕ := [2226805584291043708706534588806098810862855161555397018438598166]
def h99 : List (List ℕ × List ℕ × ℕ) := [(x98,y,3348482),(x97,y,8126432)]
def b100 : List ℕ := [5623325342095167550170004030860787174170439496358462230]
def h100 : List (List ℕ × List ℕ × ℕ) := []
def b101 : List ℕ := [1395504685458826651320691973023315345253437083376129]
def h101 : List (List ℕ × List ℕ × ℕ) := [(x100,y,4194272),(x99,y,2113472)]
def b102 : List ℕ := [1137692011973753299114720147379831523113305489569274293936518]
def h102 : List (List ℕ × List ℕ × ℕ) := []
def b103 : List ℕ := [2967901087731596859062037339629932396612604234684394610528690240]
def h103 : List (List ℕ × List ℕ × ℕ) := []
def b104 : List ℕ := [19885710369342698147315418153437731781235649531767588480717812657462]
def h104 : List (List ℕ × List ℕ × ℕ) := []
def b105 : List ℕ := [43295164450207322347171176509649830902606437961093121]
def h105 : List (List ℕ × List ℕ × ℕ) := [(x104,y,196584),(x103,y,780288),(x102,y,786432),(x101,y,1048448),(x92,y,262112),(x89,y,316392),(x88,y,524288)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem excluded {P : Finset ℕ} (H : Hyp P) :
    ∀ q ∈ ([149503,195071,196583,253951] : List ℕ), St P (q :: [131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]) [3,23,137,547] (q+1) → False := by
  have k0 : St P x0 y 507902 → False := by
    exact chunk H code b0 h0 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k1 : St P x1 y 316392 → False := by
    exact chunk H code b1 h1 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k2 : St P x2 y 792552 → False := by
    exact chunk H code b2 h2 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k3 : St P x3 y 38273024 → False := by
    exact chunk H code b3 h3 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k4 : St P x4 y 274852660352 → False := by
    exact chunk H code b4 h4 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k5 : St P x5 y 266286891008 → False := by
    exact chunk H code b5 h5 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k6 : St P x6 y 41470079492 → False := by
    exact chunk H code b6 h6 (dead_holes (dead_cons k5 (dead_cons k4 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k7 : St P x7 y 16907768 → False := by
    exact chunk H code b7 h7 (dead_holes (dead_cons k6 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k8 : St P x8 y 8126432 → False := by
    exact chunk H code b8 h8 (dead_holes (dead_cons k7 (dead_cons k3 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k9 : St P x9 y 786432 → False := by
    exact chunk H code b9 h9 (dead_holes (dead_cons k8 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k10 : St P x10 y 65011448 → False := by
    exact chunk H code b10 h10 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k11 : St P x11 y 8126432 → False := by
    exact chunk H code b11 h11 (dead_holes (dead_cons k10 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k12 : St P x12 y 13393928 → False := by
    exact chunk H code b12 h12 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k13 : St P x13 y 13393928 → False := by
    exact chunk H code b13 h13 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k14 : St P x14 y 65011448 → False := by
    exact chunk H code b14 h14 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k15 : St P x15 y 16907768 → False := by
    exact chunk H code b15 h15 (dead_holes (dead_cons k14 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k16 : St P x16 y 260045792 → False := by
    exact chunk H code b16 h16 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k17 : St P x17 y 33554168 → False := by
    exact chunk H code b17 h17 (dead_holes (dead_cons k16 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k18 : St P x18 y 61590974 → False := by
    exact chunk H code b18 h18 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k19 : St P x19 y 67631072 → False := by
    exact chunk H code b19 h19 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k20 : St P x20 y 33554168 → False := by
    exact chunk H code b20 h20 (dead_holes (dead_cons k19 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k21 : St P x21 y 16907768 → False := by
    exact chunk H code b21 h21 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k22 : St P x22 y 16777184 → False := by
    exact chunk H code b22 h22 (dead_holes (dead_cons k21 (dead_cons k20 (dead_cons k18 (dead_cons k17 dead_nil))))) (by decide +kernel) (by decide +kernel)
  have k23 : St P x23 y 33554168 → False := by
    exact chunk H code b23 h23 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k24 : St P x24 y 541048568 → False := by
    exact chunk H code b24 h24 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k25 : St P x25 y 16777184 → False := by
    exact chunk H code b25 h25 (dead_holes (dead_cons k24 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k26 : St P x26 y 780137364 → False := by
    exact chunk H code b26 h26 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k27 : St P x27 y 541048568 → False := by
    exact chunk H code b27 h27 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k28 : St P x28 y 2080366304 → False := by
    exact chunk H code b28 h28 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k29 : St P x29 y 1073733344 → False := by
    exact chunk H code b29 h29 (dead_holes (dead_cons k28 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k30 : St P x30 y 428605664 → False := by
    exact chunk H code b30 h30 (dead_holes (dead_cons k29 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k31 : St P x31 y 65011448 → False := by
    exact chunk H code b31 h31 (dead_holes (dead_cons k30 (dead_cons k27 (dead_cons k26 dead_nil)))) (by decide +kernel) (by decide +kernel)
  have k32 : St P x32 y 33554168 → False := by
    exact chunk H code b32 h32 (dead_holes (dead_cons k31 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k33 : St P x33 y 16907768 → False := by
    exact chunk H code b33 h33 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k34 : St P x34 y 13393928 → False := by
    exact chunk H code b34 h34 (dead_holes (dead_cons k33 (dead_cons k32 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k35 : St P x35 y 8126432 → False := by
    exact chunk H code b35 h35 (dead_holes (dead_cons k34 (dead_cons k25 (dead_cons k23 (dead_cons k22 (dead_cons k15 dead_nil)))))) (by decide +kernel) (by decide +kernel)
  have k36 : St P x36 y 4194272 → False := by
    exact chunk H code b36 h36 (dead_holes (dead_cons k35 (dead_cons k13 (dead_cons k12 dead_nil)))) (by decide +kernel) (by decide +kernel)
  have k37 : St P x37 y 67108352 → False := by
    exact chunk H code b37 h37 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k38 : St P x38 y 67631072 → False := by
    exact chunk H code b38 h38 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k39 : St P x39 y 16777184 → False := by
    exact chunk H code b39 h39 (dead_holes (dead_cons k38 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k40 : St P x40 y 805304832 → False := by
    exact chunk H code b40 h40 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k41 : St P x41 y 541048568 → False := by
    exact chunk H code b41 h41 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k42 : St P x42 y 67631072 → False := by
    exact chunk H code b42 h42 (dead_holes (dead_cons k41 (dead_cons k40 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k43 : St P x43 y 16252862 → False := by
    exact chunk H code b43 h43 (dead_holes (dead_cons k42 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k44 : St P x44 y 8126432 → False := by
    exact chunk H code b44 h44 (dead_holes (dead_cons k43 (dead_cons k39 (dead_cons k37 dead_nil)))) (by decide +kernel) (by decide +kernel)
  have k45 : St P x45 y 3348482 → False := by
    exact chunk H code b45 h45 (dead_holes (dead_cons k44 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k46 : St P x46 y 38273024 → False := by
    exact chunk H code b46 h46 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k47 : St P x47 y 30795488 → False := by
    exact chunk H code b47 h47 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k48 : St P x48 y 8126432 → False := by
    exact chunk H code b48 h48 (dead_holes (dead_cons k47 (dead_cons k46 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k49 : St P x49 y 3145722 → False := by
    exact chunk H code b49 h49 (dead_holes (dead_cons k48 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k50 : St P x50 y 2113472 → False := by
    exact chunk H code b50 h50 (dead_holes (dead_cons k49 (dead_cons k45 (dead_cons k36 dead_nil)))) (by decide +kernel) (by decide +kernel)
  have k51 : St P x51 y 1048574 → False := by
    exact chunk H code b51 h51 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k52 : St P x52 y 524222 → False := by
    exact chunk H code b52 h52 (dead_holes (dead_cons k51 (dead_cons k50 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k53 : St P x53 y 30795488 → False := by
    exact chunk H code b53 h53 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k54 : St P x54 y 16777184 → False := by
    exact chunk H code b54 h54 (dead_holes (dead_cons k53 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k55 : St P x55 y 16777184 → False := by
    exact chunk H code b55 h55 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k56 : St P x56 y 30795488 → False := by
    exact chunk H code b56 h56 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k57 : St P x57 y 12189624 → False := by
    exact chunk H code b57 h57 (dead_holes (dead_cons k56 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k58 : St P x58 y 3348482 → False := by
    exact chunk H code b58 h58 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k59 : St P x59 y 3145722 → False := by
    exact chunk H code b59 h59 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k60 : St P x60 y 524288 → False := by
    exact chunk H code b60 h60 (dead_holes (dead_cons k59 (dead_cons k58 (dead_cons k57 (dead_cons k55 (dead_cons k54 dead_nil)))))) (by decide +kernel) (by decide +kernel)
  have k61 : St P x61 y 12189624 → False := by
    exact chunk H code b61 h61 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k62 : St P x62 y 524222 → False := by
    exact chunk H code b62 h62 (dead_holes (dead_cons k61 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k63 : St P x63 y 253952 → False := by
    exact chunk H code b63 h63 (dead_holes (dead_cons k62 (dead_cons k60 (dead_cons k52 (dead_cons k11 (dead_cons k9 (dead_cons k2 (dead_cons k1 (dead_cons k0 dead_nil))))))))) (by decide +kernel) (by decide +kernel)
  have k64 : St P x64 y 2113472 → False := by
    exact chunk H code b64 h64 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k65 : St P x65 y 67108352 → False := by
    exact chunk H code b65 h65 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k66 : St P x66 y 67631072 → False := by
    exact chunk H code b66 h66 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k67 : St P x67 y 8126432 → False := by
    exact chunk H code b67 h67 (dead_holes (dead_cons k66 (dead_cons k65 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k68 : St P x68 y 2113472 → False := by
    exact chunk H code b68 h68 (dead_holes (dead_cons k67 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k69 : St P x69 y 196584 → False := by
    exact chunk H code b69 h69 (dead_holes (dead_cons k68 (dead_cons k64 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k70 : St P x70 y 12484544 → False := by
    exact chunk H code b70 h70 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k71 : St P x71 y 12484544 → False := by
    exact chunk H code b71 h71 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k72 : St P x72 y 260045792 → False := by
    exact chunk H code b72 h72 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k73 : St P x73 y 12484544 → False := by
    exact chunk H code b73 h73 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k74 : St P x74 y 66571722488 → False := by
    exact chunk H code b74 h74 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k75 : St P x75 y 4328388542 → False := by
    exact chunk H code b75 h75 (dead_holes (dead_cons k74 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k76 : St P x76 y 1224734432 → False := by
    exact chunk H code b76 h76 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k77 : St P x77 y 8126432 → False := by
    exact chunk H code b77 h77 (dead_holes (dead_cons k76 (dead_cons k75 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k78 : St P x78 y 2113472 → False := by
    exact chunk H code b78 h78 (dead_holes (dead_cons k77 (dead_cons k73 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k79 : St P x79 y 8126432 → False := by
    exact chunk H code b79 h79 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k80 : St P x80 y 1048448 → False := by
    exact chunk H code b80 h80 (dead_holes (dead_cons k79 (dead_cons k78 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k81 : St P x81 y 524288 → False := by
    exact chunk H code b81 h81 (dead_holes (dead_cons k80 (dead_cons k72 (dead_cons k71 dead_nil)))) (by decide +kernel) (by decide +kernel)
  have k82 : St P x82 y 253952 → False := by
    exact chunk H code b82 h82 (dead_holes (dead_cons k81 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k83 : St P x83 y 195072 → False := by
    exact chunk H code b83 h83 (dead_holes (dead_cons k82 (dead_cons k70 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k84 : St P x84 y 33554168 → False := by
    exact chunk H code b84 h84 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k85 : St P x85 y 786432 → False := by
    exact chunk H code b85 h85 (dead_holes (dead_cons k84 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k86 : St P x86 y 2113472 → False := by
    exact chunk H code b86 h86 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k87 : St P x87 y 780288 → False := by
    exact chunk H code b87 h87 (dead_holes (dead_cons k86 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k88 : St P x88 y 524288 → False := by
    exact chunk H code b88 h88 (dead_holes (dead_cons k87 (dead_cons k85 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k89 : St P x89 y 316392 → False := by
    exact chunk H code b89 h89 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k90 : St P x90 y 786432 → False := by
    exact chunk H code b90 h90 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k91 : St P x91 y 524288 → False := by
    exact chunk H code b91 h91 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k92 : St P x92 y 262112 → False := by
    exact chunk H code b92 h92 (dead_holes (dead_cons k91 (dead_cons k90 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k93 : St P x93 y 428605664 → False := by
    exact chunk H code b93 h93 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k94 : St P x94 y 260045792 → False := by
    exact chunk H code b94 h94 (dead_holes (dead_cons k93 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k95 : St P x95 y 67631072 → False := by
    exact chunk H code b95 h95 (dead_holes (dead_cons k94 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k96 : St P x96 y 13393928 → False := by
    exact chunk H code b96 h96 (dead_holes (dead_cons k95 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k97 : St P x97 y 8126432 → False := by
    exact chunk H code b97 h97 (dead_holes (dead_cons k96 dead_nil)) (by decide +kernel) (by decide +kernel)
  have k98 : St P x98 y 3348482 → False := by
    exact chunk H code b98 h98 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k99 : St P x99 y 2113472 → False := by
    exact chunk H code b99 h99 (dead_holes (dead_cons k98 (dead_cons k97 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k100 : St P x100 y 4194272 → False := by
    exact chunk H code b100 h100 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k101 : St P x101 y 1048448 → False := by
    exact chunk H code b101 h101 (dead_holes (dead_cons k100 (dead_cons k99 dead_nil))) (by decide +kernel) (by decide +kernel)
  have k102 : St P x102 y 786432 → False := by
    exact chunk H code b102 h102 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k103 : St P x103 y 780288 → False := by
    exact chunk H code b103 h103 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k104 : St P x104 y 196584 → False := by
    exact chunk H code b104 h104 (dead_holes dead_nil) (by decide +kernel) (by decide +kernel)
  have k105 : St P x105 y 149504 → False := by
    exact chunk H code b105 h105 (dead_holes (dead_cons k104 (dead_cons k103 (dead_cons k102 (dead_cons k101 (dead_cons k92 (dead_cons k89 (dead_cons k88 dead_nil)))))))) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact k105
  · exact k83
  · exact k69
  · exact k63
end E7HighIntervalLeafH130

namespace Erdos1052HighIntervalLargestLeaf
open scoped BigOperators
set_option maxHeartbeats 0 in
theorem explicit_graph_excluded {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ q ∈ P,
      c ∣ p + 1 → c ∣ q + 1 → p = q)
    (s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1)
    (led : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1))
    (lower : (243 / 128 : ℚ) / (1 + 1 / (2 : ℚ) ^ 128) ≤
      ∏ p ∈ P, (1 + 1 / (p : ℚ)))
    (upper : (∏ p ∈ P, (1 + 1 / (p : ℚ))) < 243 / 128)
    (q : ℕ) (hq : q ∈ ({149503,195071,196583,253951} : Finset ℕ))
    (hinc : insert q ({5,7,11,13,19,31,37,43,73,103,127,8191,13183,33023,131071} : Finset ℕ) ⊆ P)
    (hbelow : ∀ p ∈ P, p < q+1 → p ∈ insert q ({5,7,11,13,19,31,37,43,73,103,127,8191,13183,33023,131071} : Finset ℕ)) : False := by
  have H := Erdos1052IntervalGraphContext.interval_hyp hP s1 s3 s6 led lower upper
  have hqm : q ∈ ([149503,195071,196583,253951] : List ℕ) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
      List.mem_nil_iff, or_false] using hq
  have hnd : (q :: [131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]).Nodup := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl <;> decide +kernel
  have hb : ([131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] : List ℕ).toFinset = ({5,7,11,13,19,31,37,43,73,103,127,8191,13183,33023,131071} : Finset ℕ) := by decide +kernel
  have hx : (q :: [131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5]).toFinset = insert q ({5,7,11,13,19,31,37,43,73,103,127,8191,13183,33023,131071} : Finset ℕ) := by
    simp only [List.toFinset_cons, hb]
  apply E7HighIntervalLeafH130.excluded H q hqm
  apply Erdos1052IntervalGraphContext.state_of_prefix hP hnd
  · simpa only [hx] using hinc
  · simpa only [hx] using hbelow
end Erdos1052HighIntervalLargestLeaf

#print axioms Erdos1052HighIntervalLargestLeaf.explicit_graph_excluded
