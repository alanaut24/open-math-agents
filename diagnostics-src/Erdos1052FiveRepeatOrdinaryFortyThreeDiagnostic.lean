import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1
import Mathlib

/-! Generic smooth-character mass from the accepted proof of five-prime support
boundedness, PR78127 by @DPS0340 (merged 2026-11-29). The four recorded segments
are unchanged except making the declarations public in this new namespace.
New partial-support lemmas follow in a separate file. No finite computation or
classification result is claimed here. -/
namespace Erdos1052FiveRepeatCharacterMass
open Finset
open scoped BigOperators

def cM (M : ℕ) : ℚ := if M % 3 = 1 then 4 / 3 else 2 / 3

def chi (M : ℕ) : ℚ := if M % 3 = 1 then 1 else -1

theorem geom_sum_odd_pos (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (2 * m + 2), x ^ k ∧
    ∑ k ∈ Finset.range (2 * m + 2), x ^ k ≤ 1 / (1 - x) := by
  refine ⟨Finset.sum_nonneg fun k _ => pow_nonneg hx0 k, ?_⟩
  have hgs := geom_sum_mul x (2 * m + 2)
  have hpos : 0 < 1 - x := by linarith
  have hpow : 0 ≤ x ^ (2 * m + 2) := pow_nonneg hx0 _
  rw [le_div_iff₀ hpos]
  nlinarith

theorem geom_sum_odd_neg (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (2 * m + 2), (-x) ^ k ∧
    ∑ k ∈ Finset.range (2 * m + 2), (-x) ^ k ≤ 1 / (1 + x) := by
  have hgs := geom_sum_mul (-x) (2 * m + 2)
  have heven : (-x) ^ (2 * m + 2) = x ^ (2 * m + 2) := by
    rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul, neg_sq, ← pow_mul]
  rw [heven] at hgs
  have hpos : 0 < 1 + x := by linarith
  have hpow0 : 0 ≤ x ^ (2 * m + 2) := pow_nonneg hx0 _
  have hpow1 : x ^ (2 * m + 2) ≤ 1 := pow_le_one₀ hx0 hx1
  constructor
  · nlinarith
  · rw [le_div_iff₀ hpos]
    nlinarith

def smoothBox (E : ℕ) : List ℕ → Finset ℕ
  | [] => {1}
  | r :: l => ((Finset.range (E + 1)) ×ˢ smoothBox E l).image (fun p => r ^ p.1 * p.2)

theorem smoothBox_props (E : ℕ) : ∀ (l : List ℕ), (∀ r ∈ l, r.Prime ∧ 7 ≤ r) →
    ∀ M ∈ smoothBox E l, 0 < M ∧ M.primeFactors ⊆ l.toFinset ∧ M % 3 ≠ 0
  | [], _, M, hM => by
    rw [smoothBox, Finset.mem_singleton] at hM
    subst hM
    exact ⟨by decide, by simp, by decide⟩
  | r :: l, hl, M, hM => by
    simp only [smoothBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hM
    obtain ⟨⟨k, m⟩, ⟨_, hm⟩, rfl⟩ := hM
    have hr := hl r (List.mem_cons_self ..)
    have ih := smoothBox_props E l (fun x hx => hl x (List.mem_cons_of_mem _ hx)) m hm
    have hpos : 0 < r ^ k * m := Nat.mul_pos (pow_pos hr.1.pos k) ih.1
    refine ⟨hpos, fun q hq => ?_, ?_⟩
    · have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      rcases hqp.dvd_mul.mp hqd with hqr | hqm
      · have heq := (Nat.prime_dvd_prime_iff_eq hqp hr.1).mp (hqp.dvd_of_dvd_pow hqr)
        simp [heq]
      · have hmem := ih.2.1 (Nat.mem_primeFactors.mpr ⟨hqp, hqm, ih.1.ne'⟩)
        simp only [List.toFinset_cons, Finset.mem_insert]
        exact Or.inr hmem
    · intro h0
      have h3d := Nat.dvd_of_mod_eq_zero h0
      rcases Nat.prime_three.dvd_mul.mp h3d with h3r | h3m
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr.1).mp (Nat.prime_three.dvd_of_dvd_pow h3r)
        omega
      · exact ih.2.2 (Nat.mod_eq_zero_of_dvd h3m)

theorem mem_smoothBox (E : ℕ) : ∀ (l : List ℕ), l.Nodup → (∀ r ∈ l, r.Prime ∧ 7 ≤ r) →
    ∀ M : ℕ, 0 < M → M.primeFactors ⊆ l.toFinset → (∀ r ∈ l, M.factorization r ≤ E) →
      M ∈ smoothBox E l
  | [], _, _, M, hpos, hsub, _ => by
    simp only [List.toFinset_nil, Finset.subset_empty] at hsub
    have hM1 : M = 1 := by
      have := Nat.prod_primeFactors_pow_factorization hpos.ne'
      rw [hsub, Finset.prod_empty] at this
      exact this
    simp [smoothBox, hM1]
  | r :: l, hnd, hl, M, hpos, hsub, hexp => by
    obtain ⟨hrnl, hndl⟩ := List.nodup_cons.mp hnd
    have hr := hl r (List.mem_cons_self ..)
    let k := M.factorization r
    let m := ordCompl[r] M
    have hfac : r ^ k * m = M := Nat.ordProj_mul_ordCompl_eq_self M r
    have hmpos : 0 < m := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hfac; omega)
    have hndvd : ¬ r ∣ m := Nat.not_dvd_ordCompl hr.1 hpos.ne'
    have hmdvd : m ∣ M := ⟨r ^ k, by rw [mul_comm, hfac]⟩
    have hmsub : m.primeFactors ⊆ l.toFinset := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hqM : q ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd.trans hmdvd, hpos.ne'⟩
      have hqr : q ≠ r := fun he => hndvd (he ▸ hqd)
      have hmem := hsub hqM
      simp only [List.toFinset_cons, Finset.mem_insert] at hmem
      exact hmem.resolve_left hqr
    have hmexp : ∀ x ∈ l, m.factorization x ≤ E := by
      intro x hx
      have hle : m.factorization x ≤ M.factorization x :=
        (Nat.factorization_le_iff_dvd hmpos.ne' hpos.ne').mpr hmdvd x
      exact hle.trans (hexp x (List.mem_cons_of_mem _ hx))
    have hm_in := mem_smoothBox E l hndl (fun x hx => hl x (List.mem_cons_of_mem _ hx)) m hmpos hmsub hmexp
    have hk_lt : k < E + 1 := Nat.lt_succ_of_le (hexp r (List.mem_cons_self ..))
    simp only [smoothBox, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    exact ⟨(k, m), ⟨hk_lt, hm_in⟩, hfac⟩

theorem sum_smoothBox_mult (E : ℕ) (f : ℕ → ℚ) (hf1 : f 1 = 1)
    (hfmul : ∀ a b : ℕ, 0 < a → 0 < b → a % 3 ≠ 0 → b % 3 ≠ 0 → f (a * b) = f a * f b) :
    ∀ (l : List ℕ), l.Nodup → (∀ r ∈ l, r.Prime ∧ 7 ≤ r) →
      ∑ M ∈ smoothBox E l, f M =
        (l.map fun r => ∑ k ∈ Finset.range (E + 1), (f r) ^ k).prod
  | [], _, _ => by simp [smoothBox, hf1]
  | r :: l, hnd, hl => by
    obtain ⟨hrnl, hndl⟩ := List.nodup_cons.mp hnd
    have hr := hl r (List.mem_cons_self ..)
    have hl' : ∀ x ∈ l, x.Prime ∧ 7 ≤ x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hr3 : r % 3 ≠ 0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr.1).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hnotdvd : ∀ m ∈ smoothBox E l, ¬ r ∣ m := by
      intro m hm hd
      have hm_p := smoothBox_props E l hl' m hm
      have hmem := hm_p.2.1 (Nat.mem_primeFactors.mpr ⟨hr.1, hd, hm_p.1.ne'⟩)
      exact hrnl (List.mem_toFinset.mp hmem)
    have hinj : Set.InjOn (fun p : ℕ × ℕ => r ^ p.1 * p.2)
        (((Finset.range (E + 1)) ×ˢ smoothBox E l : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨k1, m1⟩ h1 ⟨k2, m2⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
      have hm1 := smoothBox_props E l hl' m1 h1.2
      have hm2 := smoothBox_props E l hl' m2 h2.2
      have hnd1 := hnotdvd m1 h1.2
      have hnd2 := hnotdvd m2 h2.2
      have hv1 : (r ^ k1 * m1).factorization r = k1 := by
        rw [Nat.factorization_mul (pow_ne_zero k1 hr.1.ne_zero) hm1.1.ne', Finsupp.add_apply,
            hr.1.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnd1, add_zero]
      have hv2 : (r ^ k2 * m2).factorization r = k2 := by
        rw [Nat.factorization_mul (pow_ne_zero k2 hr.1.ne_zero) hm2.1.ne', Finsupp.add_apply,
            hr.1.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnd2, add_zero]
      dsimp only at heq
      have hk : k1 = k2 := by rw [← hv1, heq, hv2]
      subst hk
      have hm : m1 = m2 := Nat.eq_of_mul_eq_mul_left (pow_pos hr.1.pos k1) heq
      exact Prod.ext rfl hm
    have hpowf : ∀ k : ℕ, f (r ^ k) = (f r) ^ k := by
      intro k
      induction k with
      | zero => simp [hf1]
      | succ k ih =>
        have hrk3 : r ^ k % 3 ≠ 0 := by
          intro h0
          exact hr3 (Nat.mod_eq_zero_of_dvd (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0)))
        rw [pow_succ, hfmul (r ^ k) r (pow_pos hr.1.pos k) hr.1.pos hrk3 hr3, ih, pow_succ]
    simp only [smoothBox, List.map_cons, List.prod_cons]
    rw [Finset.sum_image hinj, Finset.sum_product]
    have hinner : ∀ k ∈ Finset.range (E + 1),
        ∑ m ∈ smoothBox E l, f (r ^ k * m) = (f r) ^ k * ∑ m ∈ smoothBox E l, f m := by
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hm_p := smoothBox_props E l hl' m hm
      have hrk3 : r ^ k % 3 ≠ 0 := by
        intro h0
        exact hr3 (Nat.mod_eq_zero_of_dvd (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0)))
      rw [hfmul (r ^ k) m (pow_pos hr.1.pos k) hm_p.1 hrk3 hm_p.2.2, hpowf k]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, sum_smoothBox_mult E f hf1 hfmul l hndl hl']

theorem smooth_char_bound (l : List ℕ) (hnd : l.Nodup) (hl : ∀ r ∈ l, r.Prime ∧ 7 ≤ r)
    (F : Finset ℕ) (hF : ∀ M ∈ F, 0 < M ∧ M.primeFactors ⊆ l.toFinset) :
    ∑ M ∈ F, cM M / (M : ℚ) ≤
      (l.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod +
      (1 / 3 : ℚ) * (l.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod := by
  classical
  let K := F.sup fun M => l.toFinset.sup fun r => M.factorization r
  let E := 2 * K + 1
  have hsub : F ⊆ smoothBox E l := by
    intro M hM
    refine mem_smoothBox E l hnd hl M (hF M hM).1 (hF M hM).2 (fun r hr => ?_)
    have h1 : M.factorization r ≤ l.toFinset.sup fun x => M.factorization x :=
      Finset.le_sup (f := fun x => M.factorization x) (List.mem_toFinset.mpr hr)
    have h2 : (l.toFinset.sup fun x => M.factorization x) ≤ K :=
      Finset.le_sup (f := fun M => l.toFinset.sup fun x => M.factorization x) hM
    omega
  have hle_box : ∑ M ∈ F, cM M / (M : ℚ) ≤ ∑ M ∈ smoothBox E l, cM M / (M : ℚ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro M _ _
    dsimp only [cM]
    split_ifs <;> positivity
  have hsplit : ∑ M ∈ smoothBox E l, cM M / (M : ℚ) =
      (∑ M ∈ smoothBox E l, 1 / (M : ℚ)) + (1 / 3 : ℚ) * ∑ M ∈ smoothBox E l, chi M / (M : ℚ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro M hM
    have hM3 := (smoothBox_props E l hl M hM).2.2
    rcases (by omega : M % 3 = 1 ∨ M % 3 = 2) with h1 | h2
    · simp only [cM, chi, h1, ↓reduceIte]; ring
    · have hne : M % 3 ≠ 1 := by omega
      simp only [cM, chi, hne, ↓reduceIte]; ring
  have hsum1 : ∑ M ∈ smoothBox E l, (1 / (M : ℚ)) =
      (l.map fun (r : ℕ) => ∑ k ∈ Finset.range (E + 1), (1 / (r : ℚ)) ^ k).prod :=
    sum_smoothBox_mult E (fun M => 1 / (M : ℚ)) (by norm_num)
      (fun a b _ _ _ _ => by push_cast; ring) l hnd hl
  have hsum2 : ∑ M ∈ smoothBox E l, (chi M / (M : ℚ)) =
      (l.map fun (r : ℕ) => ∑ k ∈ Finset.range (E + 1), (chi r / (r : ℚ)) ^ k).prod := by
    apply sum_smoothBox_mult E (fun M => chi M / (M : ℚ)) (by simp [chi])
    · intro a b _ _ ha3 hb3
      have hchi : chi (a * b) = chi a * chi b := by
        rcases (by omega : a % 3 = 1 ∨ a % 3 = 2) with ha | ha <;>
          rcases (by omega : b % 3 = 1 ∨ b % 3 = 2) with hb | hb <;>
          simp [chi, Nat.mul_mod, ha, hb]
      rw [hchi]; push_cast; ring
    · exact hnd
    · exact hl
  have hlist_le : ∀ (L : List ℕ) (g h : ℕ → ℚ),
      (∀ r ∈ L, 0 ≤ g r ∧ g r ≤ h r) → (L.map g).prod ≤ (L.map h).prod := by
    intro L g h hgh
    induction L with
    | nil => simp
    | cons r t ih =>
      simp only [List.map_cons, List.prod_cons]
      have hrt := hgh r (List.mem_cons_self ..)
      have iht := ih (fun x hx => hgh x (List.mem_cons_of_mem _ hx))
      have hnn : 0 ≤ (t.map g).prod :=
        List.prod_nonneg (fun y hy => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact (hgh x (List.mem_cons_of_mem _ hx)).1)
      have hnn2 : 0 ≤ h r := hrt.1.trans hrt.2
      exact mul_le_mul hrt.2 iht hnn hnn2
  have hprod1 : (l.map fun (r : ℕ) => ∑ k ∈ Finset.range (E + 1), (1 / (r : ℚ)) ^ k).prod ≤
      (l.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod := by
    apply hlist_le
    intro r hr
    have hr7 : (7 : ℚ) ≤ r := by exact_mod_cast (hl r hr).2
    have hg := geom_sum_odd_pos (1 / (r : ℚ)) (by positivity) (by rw [div_lt_one (by linarith)]; linarith) K
    have hE : E + 1 = 2 * K + 2 := rfl
    rw [hE]
    refine ⟨hg.1, hg.2.trans (le_of_eq ?_)⟩
    field_simp [(show (0 : ℚ) < r by linarith).ne', (show (0 : ℚ) < r - 1 by linarith).ne']
  have hprod2 : (l.map fun (r : ℕ) => ∑ k ∈ Finset.range (E + 1), (chi r / (r : ℚ)) ^ k).prod ≤
      (l.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod := by
    apply hlist_le
    intro r hr
    have hr7 : (7 : ℚ) ≤ r := by exact_mod_cast (hl r hr).2
    have hr3 : r % 3 ≠ 0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hl r hr).1).mp (Nat.dvd_of_mod_eq_zero h0)
      have := (hl r hr).2; omega
    have hE : E + 1 = 2 * K + 2 := rfl
    rw [hE]
    rcases (by omega : r % 3 = 1 ∨ r % 3 = 2) with h1 | h2
    · simp only [chi, h1, ↓reduceIte]
      have hg := geom_sum_odd_pos (1 / (r : ℚ)) (by positivity) (by rw [div_lt_one (by linarith)]; linarith) K
      refine ⟨hg.1, hg.2.trans (le_of_eq ?_)⟩
      field_simp [(show (0 : ℚ) < r by linarith).ne', (show (0 : ℚ) < r - 1 by linarith).ne']
    · have hne : r % 3 ≠ 1 := by omega
      simp only [chi, hne, ↓reduceIte]
      have hneg : ∀ k : ℕ, ((-1 : ℚ) / (r : ℚ)) ^ k = (-(1 / (r : ℚ))) ^ k := fun k => by ring
      simp only [hneg]
      have hg := geom_sum_odd_neg (1 / (r : ℚ)) (by positivity) (by rw [div_le_one (by linarith)]; linarith) K
      refine ⟨hg.1, hg.2.trans (le_of_eq ?_)⟩
      field_simp [(show (0 : ℚ) < r by linarith).ne', (show (0 : ℚ) < r + 1 by linarith).ne']
  linarith

theorem list_prod_le_pow {l : List ℕ} {f : ℕ → ℚ} {B : ℚ}
    (hf0 : ∀ r ∈ l, 0 ≤ f r) (hfB : ∀ r ∈ l, f r ≤ B) (hB : 0 ≤ B) :
    (l.map f).prod ≤ B ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have ha0 := hf0 a (List.mem_cons_self ..)
    have haB := hfB a (List.mem_cons_self ..)
    have iht := ih (fun x hx => hf0 x (List.mem_cons_of_mem _ hx))
      (fun x hx => hfB x (List.mem_cons_of_mem _ hx))
    have hnn : 0 ≤ (t.map f).prod := List.prod_nonneg (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hf0 x (List.mem_cons_of_mem _ hx))
    exact mul_le_mul haB iht hnn hB

end Erdos1052FiveRepeatCharacterMass

#print axioms Erdos1052FiveRepeatCharacterMass.smooth_char_bound

/-! General partial-support bounds for the still-open five-repeat classification.
Append after FiveRepeatCharacterMass. Unlike PR78127, no prime is set aside as
being at least one million: all remaining primes are charged to the same bound.
The arguments apply to any finite number of remaining primes. -/
namespace Erdos1052FiveRepeatPartialSupport
open scoped BigOperators
open Erdos1052FiveRepeatCharacterMass

theorem correction_bound {S rest : Finset ℕ} {fixed : List ℕ} {lo k : ℕ}
    (e emin : ℕ → ℕ) (hlo2 : 2 ≤ lo)
    (hnd : fixed.Nodup) (hdisj : Disjoint fixed.toFinset rest)
    (hunion : fixed.toFinset ∪ rest = S) (hcard : rest.card = k)
    (hfix : ∀ r ∈ fixed, 1 ≤ r ∧ emin r ≤ e r)
    (hrest : ∀ r ∈ rest, lo ≤ r ∧ 2 ≤ e r) :
    (∏ r ∈ S, (1+1/(r : ℚ)^e r)) ≤
      (fixed.map fun r : ℕ => 1+1/(r : ℚ)^emin r).prod * (1+1/(lo : ℚ)^2)^k := by
  classical
  rw [← hunion, Finset.prod_union hdisj]
  have h1 : (∏ r ∈ fixed.toFinset, (1+1/(r : ℚ)^e r)) ≤
      (fixed.map fun r : ℕ => 1+1/(r : ℚ)^emin r).prod := by
    rw [← List.prod_toFinset _ hnd]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro r hr
    obtain ⟨hr1, he⟩ := hfix r (List.mem_toFinset.mp hr)
    have hrq : (1 : ℚ) ≤ r := by exact_mod_cast hr1
    gcongr
  have h2 : (∏ r ∈ rest, (1+1/(r : ℚ)^e r)) ≤ (1+1/(lo : ℚ)^2)^k := by
    rw [← hcard, ← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro r hr
    obtain ⟨hlr, he⟩ := hrest r hr
    have hlq : (2 : ℚ) ≤ lo := by exact_mod_cast hlo2
    have hrq : (lo : ℚ) ≤ r := by exact_mod_cast hlr
    have hp1 : (lo : ℚ)^2 ≤ (r : ℚ)^2 := by gcongr
    have hp2 : (r : ℚ)^2 ≤ (r : ℚ)^e r := pow_le_pow_right₀ (by linarith) he
    have hi := one_div_le_one_div_of_le (by positivity : (0 : ℚ)<(lo : ℚ)^2) (hp1.trans hp2)
    linarith
  exact mul_le_mul h1 h2 (Finset.prod_nonneg (fun _ _ => by positivity))
    (List.prod_nonneg (fun y hy => by obtain ⟨r,_,rfl⟩ := List.mem_map.mp hy; positivity))

/-- Character mass for unlisted odd parts after subtracting any finite, distinct
list of already evaluated smooth odd parts. The remainder support may have any
cardinality k; no distinguished large prime is assumed. -/
theorem remaining_character_bound {S rest Ms : Finset ℕ} {fixed em : List ℕ}
    {lo k : ℕ} (hS : ∀ r ∈ S, r.Prime ∧ 7 ≤ r)
    (hnd : fixed.Nodup) (hem : em.Nodup)
    (hdisj : Disjoint fixed.toFinset rest) (hunion : fixed.toFinset ∪ rest = S)
    (hlo : ∀ r ∈ rest, lo ≤ r) (hlo7 : 7 ≤ lo) (hcard : rest.card = k)
    (hparts : Disjoint Ms em.toFinset)
    (hsmooth : ∀ M ∈ Ms ∪ em.toFinset, 0 < M ∧ M.primeFactors ⊆ S) :
    (∑ M ∈ Ms, cM M/(M : ℚ)) ≤
      ((fixed.map fun r : ℕ => (r : ℚ)/((r : ℚ)-1)).prod +
        (1/3 : ℚ)*(fixed.map fun r : ℕ => (r : ℚ)/(if r%3=1 then (r : ℚ)-1 else (r : ℚ)+1)).prod) *
        ((lo : ℚ)/((lo : ℚ)-1))^k - (em.map fun M => cM M/(M : ℚ)).sum := by
  classical
  have hfixsub : fixed.toFinset ⊆ S := hunion ▸ Finset.subset_union_left
  have hrestsub : rest ⊆ S := hunion ▸ Finset.subset_union_right
  have hfixp : ∀ r ∈ fixed, r.Prime ∧ 7 ≤ r :=
    fun r hr => hS r (hfixsub (List.mem_toFinset.mpr hr))
  have hrestp : ∀ r ∈ rest, r.Prime ∧ 7 ≤ r := fun r hr => hS r (hrestsub hr)
  let rList := rest.toList
  let allL := fixed ++ rList
  have hrlen : rList.length = k := by rw [Finset.length_toList, hcard]
  have hallnd : allL.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd, Finset.nodup_toList rest, ?_⟩
    intro a ha b hb hab
    subst hab
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr ha) (Finset.mem_toList.mp hb)
  have hallp : ∀ r ∈ allL, r.Prime ∧ 7 ≤ r := by
    intro r hr
    rcases List.mem_append.mp hr with h | h
    · exact hfixp r h
    · exact hrestp r (Finset.mem_toList.mp h)
  have hallfin : allL.toFinset = S := by
    rw [List.toFinset_append, Finset.toList_toFinset, hunion]
  have hchar := smooth_char_bound allL hallnd hallp (Ms ∪ em.toFinset)
    (fun M hM => by rw [hallfin]; exact hsmooth M hM)
  rw [Finset.sum_union hparts, List.sum_toFinset _ hem] at hchar
  simp only [allL, List.map_append, List.prod_append] at hchar
  have hlq : (7 : ℚ) ≤ lo := by exact_mod_cast hlo7
  have hC : 0 ≤ (lo : ℚ)/((lo : ℚ)-1) := div_nonneg (by linarith) (by linarith)
  have hrsp : (rList.map fun r : ℕ => (r : ℚ)/((r : ℚ)-1)).prod ≤
      ((lo : ℚ)/((lo : ℚ)-1))^k := by
    rw [← hrlen]
    apply list_prod_le_pow
    · intro r hr
      have : (7 : ℚ) ≤ r := by exact_mod_cast (hrestp r (Finset.mem_toList.mp hr)).2
      exact div_nonneg (by linarith) (by linarith)
    · intro r hr
      have : (lo : ℚ) ≤ r := by exact_mod_cast hlo r (Finset.mem_toList.mp hr)
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · exact hC
  have hrsm : (rList.map fun r : ℕ => (r : ℚ)/(if r%3=1 then (r : ℚ)-1 else (r : ℚ)+1)).prod ≤
      ((lo : ℚ)/((lo : ℚ)-1))^k := by
    rw [← hrlen]
    apply list_prod_le_pow
    · intro r hr
      have : (7 : ℚ) ≤ r := by exact_mod_cast (hrestp r (Finset.mem_toList.mp hr)).2
      split_ifs <;> exact div_nonneg (by linarith) (by linarith)
    · intro r hr
      have : (lo : ℚ) ≤ r := by exact_mod_cast hlo r (Finset.mem_toList.mp hr)
      split_ifs <;> rw [div_le_div_iff₀ (by linarith) (by linarith)] <;> nlinarith
    · exact hC
  have hfsp : 0 ≤ (fixed.map fun r : ℕ => (r : ℚ)/((r : ℚ)-1)).prod :=
    List.prod_nonneg (fun y hy => by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
      have : (7 : ℚ) ≤ r := by exact_mod_cast (hfixp r hr).2
      exact div_nonneg (by linarith) (by linarith))
  have hfsm : 0 ≤ (fixed.map fun r : ℕ => (r : ℚ)/(if r%3=1 then (r : ℚ)-1 else (r : ℚ)+1)).prod :=
    List.prod_nonneg (fun y hy => by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
      have : (7 : ℚ) ≤ r := by exact_mod_cast (hfixp r hr).2
      split_ifs <;> exact div_nonneg (by linarith) (by linarith))
  have h1 := mul_le_mul_of_nonneg_left hrsp hfsp
  have h2 := mul_le_mul_of_nonneg_left hrsm hfsm
  nlinarith

end Erdos1052FiveRepeatPartialSupport

#print axioms Erdos1052FiveRepeatPartialSupport.correction_bound
#print axioms Erdos1052FiveRepeatPartialSupport.remaining_character_bound

/-! General all-five support bounds toward the open five-repeat
classification. Credit: @DPS0340, accepted PR78127, for the potential table,
forest transport, parity tail and unitary-perfect context. The new all-five
support estimates replace only that proof's distinguished >=1000000 prime.
No local Lean run or kernel acceptance is asserted for this draft.
Append the two recorded generic dependency files before this namespace. -/
namespace Erdos1052FiveRepeatAllCore
open Finset
open Erdos1052FiveRepeatCharacterMass
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_child path_bound kernel_balance two_dvd_of_isUnitaryPerfect two_mul_le
   one_add_le_B B_step B_anti prod_eq_two_mul one_add_pow_dvd_of_odd_mul three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos fact2_eq)

private def smallDivs : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

private def prime400Divs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

private def isPrime400 (p : ℕ) : Bool :=
  decide (7 ≤ p) && prime400Divs.all (fun d => decide (p = d ∨ p % d ≠ 0))

private theorem isPrime400_of_prime {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : isPrime400 p = true := by
  simp only [isPrime400, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨h7, fun d hd => ?_⟩
  have hd1 : 1 < d := by
    simp only [prime400Divs, List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  by_cases h : p = d
  · exact Or.inl h
  · right
    intro h0
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0)
    omega

private theorem list_contains_true {l : List ℕ} {a : ℕ} : l.contains a = true ↔ a ∈ l := by
  induction l with
  | nil => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | cons x t ih =>
    change (match a == x with | true => true | false => t.contains a) = true ↔ a ∈ x :: t
    cases h : (a == x)
    · simp only [ih, List.mem_cons, beq_eq_false_iff_ne.mp h, false_or]
    · simp [beq_iff_eq.mp h]

private theorem list_contains_false {l : List ℕ} {a : ℕ} : l.contains a = false ↔ a ∉ l := by
  rw [← Bool.not_eq_true, list_contains_true]

def pseudoElig (forbP : List ℕ) (ban7 ban13 : Bool) (p : ℕ) : Bool :=
  decide (7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4) &&
  !(forbP.contains p) &&
  (!ban7 || decide (p = 13 ∨ p % 7 ≠ 6)) &&
  (!ban13 || decide (p = 103 ∨ p % 13 ≠ 12)) &&
  smallDivs.all (fun d => decide (p = d ∨ p % d ≠ 0))

private theorem pseudoElig_of_prime {forbP : List ℕ} {ban7 ban13 : Bool} {p : ℕ}
    (hp : p.Prime) (h7 : 7 ≤ p) (h6 : p % 6 = 1) (h5 : p % 5 ≠ 4)
    (hforb : p ∉ forbP)
    (hb7 : ban7 = true → p = 13 ∨ p % 7 ≠ 6)
    (hb13 : ban13 = true → p = 103 ∨ p % 13 ≠ 12) :
    pseudoElig forbP ban7 ban13 p = true := by
  simp only [pseudoElig, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    decide_eq_true_eq, List.all_eq_true, list_contains_false]
  refine ⟨⟨⟨⟨⟨h7, h6, h5⟩, hforb⟩, ?_⟩, ?_⟩, ?_⟩
  · cases ban7 with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hb7 rfl)
  · cases ban13 with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hb13 rfl)
  · intro d hd
    have hd1 : 1 < d := by
      simp only [smallDivs, List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    by_cases h : p = d
    · exact Or.inl h
    · right
      intro h0
      have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0)
      omega

def eMin (e11 e19 : Bool) (r : ℕ) : ℕ :=
  if e11 && r == 11 then 4
  else if e19 && r == 19 then 4
  else if r % 3 = 2 ∧ (r % 5 = 2 ∨ r % 5 = 3) then 4
  else if r % 3 = 1 ∧ (r % 5 = 2 ∨ r % 5 = 3) then 3
  else 2


private def stripFactor (r : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | k + 1, m => if r ≤ 1 then m else if m % r = 0 then stripFactor r k (m / r) else m

private def isSmooth (fixed : List ℕ) (M : ℕ) : Bool :=
  decide (0 < M) && (fixed.foldl (fun m r => stripFactor r 6 m) M == 1)

private def isStrictAsc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictAsc (b :: t)

private def prodM (forbP : List ℕ) (ban7 ban13 : Bool) (w : ℕ → ℚ)
    (fixed forbL : List ℕ) (M : ℕ) : ℚ :=
  let ib := if M == 1 then 16 else 10
  ((List.range ib).map fun i =>
    let p := 2 ^ (i + 1) * M - 1
    if !(fixed.contains p) && !(forbL.contains p) && pseudoElig forbP ban7 ban13 p then w p else 1).prod

def checkLeaf (forbP : List ℕ) (ban7 ban13 : Bool) (w : ℕ → ℚ)
    (forbL : List ℕ) (e11 e19 : Bool) (fixed : List ℕ) (lo : ℕ) (em : List ℕ) : Bool :=
  decide (7 ≤ lo ∧ fixed.length ≤ 5) &&
  isStrictAsc em &&
  em.all (isSmooth fixed) &&
  let kL := 5 - fixed.length
  let base : ℚ := (4 / 3 : ℚ) * (1 + 1 / (2 : ℚ) ^ 23) *
    (fixed.map fun (r : ℕ) => 1 + 1 / (r : ℚ) ^ eMin e11 e19 r).prod *
    (1 + 1 / (lo : ℚ) ^ 2) ^ kL
  let pr : ℚ := (em.map (prodM forbP ban7 ban13 w fixed forbL)).prod
  let tIn : ℚ := (em.map fun (M : ℕ) => cM M / ((2 : ℚ) ^ (if M == 1 then 16 else 10) * (M : ℚ))).sum
  let sumEm : ℚ := (em.map fun (M : ℕ) => cM M / (M : ℚ)).sum
  let sp : ℚ := (fixed.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod
  let sm : ℚ := (fixed.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod
  let tailM : ℚ := (sp + (1 / 3 : ℚ) * sm) * ((lo : ℚ) / ((lo : ℚ) - 1)) ^ kL - sumEm
  let tail : ℚ := tailM + tIn
  decide (tail < 1 ∧ base * pr < 2 * (1 - tail))

def checkTable (forbP : List ℕ) (ban7 ban13 leaf61 : Bool) (Pmax : ℕ)
    (keys : List ℕ) (w : ℕ → ℚ) : Bool :=
  keys.all fun c =>
    if leaf61 && c == 61 then
      decide (1 + 1 / (61 : ℚ) ≤ w 61 ∧ w 61 ≤ (62 : ℚ) / 60)
    else
      decide (1 + 1 / (c : ℚ) ≤ w c ∧ w c ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) ∧
              (1 + 1 / (c : ℚ)) * (((Pmax : ℚ) + 2) / (Pmax : ℚ)) ≤ w c) &&
      (List.range (Pmax / (6 * c) + 2)).all fun t =>
        let u := 6 * t + 2
        let p := u * c - 1
        if u % c = 0 ∨ Pmax < p ∨ !pseudoElig forbP ban7 ban13 p then true
        else decide ((1 + 1 / (c : ℚ)) * w p ≤ w c)


def keys_1 : List ℕ := [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193]

def w_1 (p : ℕ) : ℚ :=
  match p with
  | 7 => 4983 / 4000
  | 13 => 109003 / 100000
  | 31 => 102058 / 96875
  | 37 => 1929811 / 1850000
  | 43 => 102667 / 100000
  | 61 => 51029 / 50000
  | 67 => 119 / 117
  | 73 => 101569 / 100000
  | 97 => 101687 / 100000
  | 103 => 101217 / 100000
  | 127 => 100901 / 100000
  | 151 => 50379 / 50000
  | 157 => 79 / 78
  | 163 => 656 / 651
  | 181 => 25173 / 25000
  | 193 => 100649 / 100000
  | q => ((q : ℚ) + 1) / ((q : ℚ) - 1)

theorem w_1_default (p : ℕ) (h : p ∉ keys_1) : w_1 p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  unfold w_1
  split <;> first | rfl | (exfalso; apply h; decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ok_tab_1 : checkTable [] false false false 3000 keys_1 w_1 = true := by
  decide +kernel

private theorem nodup_of_isStrictAsc : ∀ l : List ℕ, isStrictAsc l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [isStrictAsc, Bool.and_eq_true, decide_eq_true_eq] at h
    have iht := nodup_of_isStrictAsc (b :: t) h.2
    refine List.Pairwise.cons (fun x hx => ?_) iht
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons iht hxt)

private theorem stripFactor_spec {r : ℕ} (hr : r.Prime) : ∀ (k m : ℕ),
    ∀ q : ℕ, q.Prime → q ∣ m → q ≠ r → q ∣ stripFactor r k m
  | 0, m, q, _, hqm, _ => hqm
  | k + 1, m, q, hqp, hqm, hqr => by
    simp only [stripFactor]
    have hnot1 : ¬ r ≤ 1 := by have := hr.two_le; omega
    rw [if_neg hnot1]
    split_ifs with hdiv
    · apply stripFactor_spec hr k (m / r) q hqp _ hqr
      have hrd : r ∣ m := Nat.dvd_of_mod_eq_zero hdiv
      have hmul : m = r * (m / r) := (Nat.mul_div_cancel' hrd).symm
      rw [hmul] at hqm
      rcases hqp.dvd_mul.mp hqm with hqr' | hqdiv
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp hr).mp hqr') hqr
      · exact hqdiv
    · exact hqm

private theorem primeFactors_of_isSmooth {fixed : List ℕ} (hf : ∀ r ∈ fixed, r.Prime) {M : ℕ}
    (hs : isSmooth fixed M = true) : 0 < M ∧ M.primeFactors ⊆ fixed.toFinset := by
  simp only [isSmooth, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  refine ⟨hs.1, fun q hq => ?_⟩
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  by_contra hnot
  have hnotl : q ∉ fixed := by simpa [List.mem_toFinset] using hnot
  have hfold : ∀ (l : List ℕ) (m : ℕ), (∀ r ∈ l, r.Prime) → q ∉ l → q ∣ m →
      q ∣ l.foldl (fun x r => stripFactor r 6 x) m := by
    intro l
    induction l with
    | nil => intro m _ _ hd; exact hd
    | cons r t ih =>
      intro m hpr hqnt hd
      simp only [List.foldl_cons]
      have hqr : q ≠ r := fun h => hqnt (h ▸ List.mem_cons_self ..)
      have hqt : q ∉ t := fun h => hqnt (List.mem_cons_of_mem _ h)
      exact ih _ (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) hqt
        (stripFactor_spec (hpr r (List.mem_cons_self ..)) 6 m q hqp hd hqr)
  have hd1 := hfold fixed M hf hnotl hqd
  rw [hs.2] at hd1
  exact hqp.not_dvd_one hd1

private theorem geom_sum_quarter (n : ℕ) :
    ∀ (s : Finset ℕ) (a : ℕ), s.card = n → (∀ i ∈ s, a ≤ i) →
      ∑ i ∈ s, (1 / 4 : ℚ) ^ i ≤ (4 / 3 : ℚ) * (1 / 4 : ℚ) ^ a := by
  induction n with
  | zero =>
    intro s a hc _
    rw [Finset.card_eq_zero.mp hc]
    simp only [Finset.sum_empty]
    positivity
  | succ n ih =>
    intro s a hc ha
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.min' hne
    have hm := s.min'_mem hne
    have ham : a ≤ m := ha m hm
    have rest := ih (s.erase m) (m + 1) (by rw [Finset.card_erase_of_mem hm, hc]; rfl) (by
      intro i hi
      have hl := s.min'_le _ (Finset.mem_of_mem_erase hi)
      have hne' := Finset.ne_of_mem_erase hi
      omega)
    rw [← Finset.add_sum_erase _ _ hm]
    have hpow : (1 / 4 : ℚ) ^ m ≤ (1 / 4 : ℚ) ^ a := pow_le_pow_of_le_one (by norm_num) (by norm_num) ham
    have hsucc : (1 / 4 : ℚ) ^ (m + 1) = (1 / 4 : ℚ) ^ m * (1 / 4 : ℚ) := pow_succ _ _
    linarith

private theorem sum_parity_tail {M ib : ℕ} (hM : 0 < M) (hM3 : M % 3 ≠ 0) (hib : ib % 2 = 0)
    (I : Finset ℕ) (hI : ∀ i ∈ I, ib ≤ i ∧ (2 ^ (i + 1) * M) % 3 = 2) :
    ∑ i ∈ I, 2 / ((2 : ℚ) ^ (i + 1) * (M : ℚ)) ≤ cM M / ((2 : ℚ) ^ ib * (M : ℚ)) := by
  classical
  have hMpos : (0 : ℚ) < M := Nat.cast_pos.mpr hM
  obtain ⟨h, rfl⟩ : ∃ h, ib = 2 * h := ⟨ib / 2, by omega⟩
  have h2pow : ∀ k : ℕ, 2 ^ (2 * k) % 3 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, Nat.mul_mod, ih]; decide
  rcases (by omega : M % 3 = 1 ∨ M % 3 = 2) with h1 | h2
  · -- Only even i = 2*k work
    have heven : ∀ i ∈ I, i % 2 = 0 := by
      intro i hi
      have hm := (hI i hi).2
      by_contra hodd
      have hi1 : i = 2 * (i / 2) + 1 := by omega
      rw [hi1, show 2 * (i / 2) + 1 + 1 = 2 * (i / 2 + 1) by ring, Nat.mul_mod, h2pow, h1] at hm
      omega
    let K := I.image (· / 2)
    have hbij : ∑ i ∈ I, 2 / ((2 : ℚ) ^ (i + 1) * (M : ℚ)) =
        (1 / (M : ℚ)) * ∑ k ∈ K, (1 / 4 : ℚ) ^ k := by
      rw [Finset.mul_sum]
      dsimp only [K]
      rw [Finset.sum_image (by
        intro x hx y hy heq
        dsimp only at heq
        have ex := heven x hx
        have ey := heven y hy
        omega)]
      apply Finset.sum_congr rfl
      intro i hi
      have ex := heven i hi
      have hi2 : i = 2 * (i / 2) := by omega
      nth_rw 1 [hi2]
      rw [pow_succ, pow_mul, one_div_pow]
      norm_num
      field_simp [hMpos.ne']
    have hK := geom_sum_quarter K.card K h rfl (by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      have := (hI i hi).1
      omega)
    rw [hbij]
    have hstep := mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℚ) ≤ 1 / (M : ℚ))
    refine hstep.trans (le_of_eq ?_)
    simp only [cM, h1, ↓reduceIte]
    rw [pow_mul, one_div_pow]
    norm_num
    field_simp [hMpos.ne']
  · -- Only odd i = 2*k + 1 work
    have hodd : ∀ i ∈ I, i % 2 = 1 := by
      intro i hi
      have hm := (hI i hi).2
      by_contra hev
      have hi2 : i = 2 * (i / 2) := by omega
      rw [hi2, pow_succ, Nat.mul_mod, Nat.mul_mod (2 ^ (2 * (i / 2))), h2pow, h2] at hm
      omega
    let K := I.image (· / 2)
    have hbij : ∑ i ∈ I, 2 / ((2 : ℚ) ^ (i + 1) * (M : ℚ)) =
        (1 / (2 * (M : ℚ))) * ∑ k ∈ K, (1 / 4 : ℚ) ^ k := by
      rw [Finset.mul_sum]
      dsimp only [K]
      rw [Finset.sum_image (by
        intro x hx y hy heq
        dsimp only at heq
        have ox := hodd x hx
        have oy := hodd y hy
        omega)]
      apply Finset.sum_congr rfl
      intro i hi
      have ox := hodd i hi
      have hi2 : i = 2 * (i / 2) + 1 := by omega
      nth_rw 1 [hi2]
      rw [show 2 * (i / 2) + 1 + 1 = 2 * (i / 2) + 2 by ring, pow_add, pow_mul, one_div_pow]
      norm_num
      field_simp [hMpos.ne']
      ring
    have hK := geom_sum_quarter K.card K h rfl (by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      have := (hI i hi).1
      omega)
    rw [hbij]
    have hstep := mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℚ) ≤ 1 / (2 * (M : ℚ)))
    refine hstep.trans (le_of_eq ?_)
    have hne1 : M % 3 ≠ 1 := by omega
    simp only [cM, hne1, ↓reduceIte]
    rw [pow_mul, one_div_pow]
    norm_num
    field_simp [hMpos.ne']
    ring

private theorem loss_product_inv {ι : Type*} (T : Finset ι) (f : ι → ℚ)
    (hf0 : ∀ t ∈ T, 0 ≤ f t) (hf1 : ∀ t ∈ T, f t ≤ 1) :
    1 - ∑ t ∈ T, f t ≤ ∏ t ∈ T, (1 - f t) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self _ _)
    have ha1 := hf1 a (Finset.mem_insert_self _ _)
    have ih' := ih (fun t ht => hf0 t (Finset.mem_insert_of_mem ht))
      (fun t ht => hf1 t (Finset.mem_insert_of_mem ht))
    have hsum : 0 ≤ ∑ t ∈ s, f t := Finset.sum_nonneg fun t ht => hf0 t (Finset.mem_insert_of_mem ht)
    have hmul := mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr ha1)
    nlinarith [mul_nonneg ha0 hsum]

-- Section 4: Unitary perfect setup, path_roots4, and checkLeaf / checkTree soundness.

set_option maxHeartbeats 2000000 in
private theorem checkLeaf_refutes
    {n : ℕ} {S : Finset ℕ} {forbP forbL : List ℕ} {ban7 ban13 e11 e19 : Bool}
    {w : ℕ → ℚ} {L : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1)
    (ha23 : 23 ≤ padicValNat 2 n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r)
    (hScard : S.card = 5)
    (hexp : ∀ r ∈ S, eMin e11 e19 r ≤ n.factorization r)
    (hL_mem : ∀ p ∈ L, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ∉ S ∧ p ∉ forbL ∧
      pseudoElig forbP ban7 ban13 p = true ∧
      (ordCompl[2] (p + 1)).primeFactors ⊆ S)
    (hw_bnd : ∀ p ∈ L, 1 ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hw_elig : ∀ p : ℕ, pseudoElig forbP ban7 ban13 p = true → 1 ≤ w p)
    (hprod_lb : 2 ≤ (1 + (1 : ℚ) / 2 ^ 23) * (4 / 3) *
      (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) * (∏ p ∈ L, w p))
    (fixed : List ℕ) (rest : Finset ℕ) (lo : ℕ) (em : List ℕ)
    (hnd_fix : fixed.Nodup)
    (hdisj : Disjoint fixed.toFinset rest)
    (hunion : fixed.toFinset ∪ rest = S)
    (hlo : ∀ r ∈ rest, lo ≤ r)
    (hleaf : checkLeaf forbP ban7 ban13 w forbL e11 e19 fixed lo em = true) : False := by
  classical
  simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hleaf
  obtain ⟨⟨⟨⟨hlo7, hflen⟩, hasc⟩, hsmooth⟩, htail_lt, hstrict⟩ := hleaf
  have hfix_sub : fixed.toFinset ⊆ S := hunion ▸ Finset.subset_union_left
  have hrest_sub : rest ⊆ S := hunion ▸ Finset.subset_union_right
  have hfix_p : ∀ r ∈ fixed, r.Prime ∧ 7 ≤ r := fun r hr => hS7 r (hfix_sub (List.mem_toFinset.mpr hr))
  have hrest_p : ∀ r ∈ rest, r.Prime ∧ 7 ≤ r := fun r hr => hS7 r (hrest_sub hr)
  have hrcard : rest.card = 5 - fixed.length := by
    have hcu := Finset.card_union_of_disjoint hdisj
    rw [hunion, hScard, List.toFinset_card_of_nodup hnd_fix] at hcu
    omega
  -- 1. Bound ∏ r ∈ S, (1 + 1 / r ^ e_r)
  have hS_prod := Erdos1052FiveRepeatPartialSupport.correction_bound
    n.factorization (eMin e11 e19) (by omega : 2 ≤ lo) hnd_fix hdisj hunion hrcard
    (fun r hr => ⟨by have := (hfix_p r hr).2; omega, hexp r (hfix_sub (List.mem_toFinset.mpr hr))⟩)
    (fun r hr => ⟨hlo r hr, by
      obtain ⟨rp, _, rsq⟩ := (hS r).mp (hrest_sub hr)
      exact (rp.pow_dvd_iff_le_factorization hn.2.ne').mp rsq⟩)
  -- 2. Split L by g(p) = ((p+1).factorization 2 - 1, ordCompl[2] (p+1))
  let g : ℕ → ℕ × ℕ := fun p => ((p + 1).factorization 2 - 1, ordCompl[2] (p + 1))
  let valM : ℕ × ℕ → ℕ := fun t => 2 ^ (t.1 + 1) * t.2
  have hg_eq : ∀ p ∈ L, valM (g p) = p + 1 ∧ 0 < (g p).2 ∧ (g p).2 % 3 ≠ 0 ∧ (valM (g p)) % 3 = 2 := by
    intro p hp
    obtain ⟨hpr, hp7, hp6, _, _, _, _, hsubS⟩ := hL_mem p hp
    have heven : 2 ∣ p + 1 := by
      obtain ⟨k, hk⟩ := hpr.odd_of_ne_two (by omega)
      exact ⟨k + 1, by omega⟩
    have hv1 : 1 ≤ (p + 1).factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd (by omega) heven
    have hfac : 2 ^ ((p + 1).factorization 2) * ordCompl[2] (p + 1) = p + 1 :=
      Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    have hveq : valM (g p) = p + 1 := by
      dsimp only [valM, g]
      rw [Nat.sub_add_cancel hv1, hfac]
    have hMpos : 0 < (g p).2 := Nat.pos_of_ne_zero (fun h0 => by
      dsimp only [g] at h0; dsimp only [valM, g] at hveq; rw [h0, mul_zero] at hveq; omega)
    have hM3 : (g p).2 % 3 ≠ 0 := by
      intro h0
      have h3d : 3 ∣ p + 1 := (Nat.dvd_of_mod_eq_zero h0).trans (Nat.ordCompl_dvd (p + 1) 2)
      omega
    exact ⟨hveq, hMpos, hM3, by rw [hveq]; omega⟩
  let T := L.image g
  have hbij : ∏ p ∈ L, w p = ∏ t ∈ T, w (valM t - 1) := by
    dsimp only [T]
    rw [Finset.prod_image (by
      intro p hp q hq heq
      have ep := (hg_eq p hp).1
      have eq' := (hg_eq q hq).1
      rw [heq] at ep
      omega)]
    apply Finset.prod_congr rfl
    intro p hp
    have ep := (hg_eq p hp).1
    have : valM (g p) - 1 = p := by omega
    rw [this]
  have hem_pw := nodup_of_isStrictAsc em hasc
  have hem_nd : em.Nodup := hem_pw.imp (fun h => ne_of_lt h)
  let emFin : Finset ℕ := em.toFinset
  let ibFn : ℕ → ℕ := fun M => if M == 1 then 16 else 10
  let T_in := T.filter fun t => t.2 ∈ emFin ∧ t.1 < ibFn t.2
  let T_out := T.filter fun t => ¬ (t.2 ∈ emFin ∧ t.1 < ibFn t.2)
  -- 2a. Inside bound
  have hprod_in : ∏ t ∈ T_in, w (valM t - 1) ≤
      (em.map (prodM forbP ban7 ban13 w fixed forbL)).prod := by
    let capT : ℕ × ℕ → ℚ := fun t =>
      let p := valM t - 1
      if !(fixed.contains p) && !(forbL.contains p) && pseudoElig forbP ban7 ban13 p then w p else 1
    have hcap1 : ∀ t : ℕ × ℕ, 1 ≤ capT t := by
      intro t
      dsimp only [capT]
      split_ifs with hc
      · simp only [Bool.and_eq_true] at hc
        exact hw_elig _ hc.2
      · exact le_rfl
    have hTin_le : ∀ t ∈ T_in, w (valM t - 1) ≤ capT t := by
      intro t ht
      obtain ⟨htT, _⟩ := Finset.mem_filter.mp ht
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp htT
      have hpeq : valM (g p) - 1 = p := by have := (hg_eq p hpL).1; omega
      obtain ⟨_, _, _, _, hpS, hpFL, hpel, _⟩ := hL_mem p hpL
      have hpfix : p ∉ fixed := fun hm => hpS (hfix_sub (List.mem_toFinset.mpr hm))
      have hcond : (!(fixed.contains p) && !(forbL.contains p) && pseudoElig forbP ban7 ban13 p) = true := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', list_contains_false]
        exact ⟨⟨hpfix, hpFL⟩, hpel⟩
      dsimp only [capT]
      rw [hpeq, if_pos hcond]
    let Bbox : Finset (ℕ × ℕ) := emFin.biUnion fun M => (Finset.range (ibFn M)).image fun i => (i, M)
    have hsubB : T_in ⊆ Bbox := by
      intro t ht
      obtain ⟨_, hMem, hlt⟩ := Finset.mem_filter.mp ht
      simp only [Bbox, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
      exact ⟨t.2, hMem, t.1, hlt, Prod.eta t⟩
    have hstep1 : ∏ t ∈ T_in, w (valM t - 1) ≤ ∏ t ∈ T_in, capT t :=
      Finset.prod_le_prod (fun t ht => by
        obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
        have hpeq : valM (g p) - 1 = p := by have := (hg_eq p hpL).1; omega
        rw [hpeq]; exact zero_le_one.trans (hw_bnd p hpL).1) hTin_le
    have hstep2 : ∏ t ∈ T_in, capT t ≤ ∏ t ∈ Bbox, capT t := by
      rw [← Finset.prod_sdiff hsubB]
      have h1 : 1 ≤ ∏ t ∈ Bbox \ T_in, capT t := by
        induction (Bbox \ T_in) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have := hcap1 a
          nlinarith
      have h2 : 0 ≤ ∏ t ∈ T_in, capT t := Finset.prod_nonneg fun t _ => zero_le_one.trans (hcap1 t)
      nlinarith
    have hBbox_eq : ∏ t ∈ Bbox, capT t = (em.map (prodM forbP ban7 ban13 w fixed forbL)).prod := by
      rw [← List.prod_toFinset _ hem_nd]
      dsimp only [Bbox]
      rw [Finset.prod_biUnion (by
        intro M1 _ M2 _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
        exact hne (congrArg Prod.snd heq).symm)]
      apply Finset.prod_congr rfl
      intro M _
      rw [Finset.prod_image (by intro i _ j _ h; exact congrArg Prod.fst h)]
      dsimp only [prodM, ibFn, capT, valM]
      rw [← List.prod_toFinset _ (List.nodup_range)]
      simp only [List.toFinset_range]
    exact (hstep1.trans hstep2).trans (le_of_eq hBbox_eq)
  -- 2b. Outside bound via loss_product_inv
  have hout_term : ∀ t ∈ T_out, (0 : ℚ) < valM t ∧ 2 ≤ (valM t : ℚ) ∧
      w (valM t - 1) ≤ (1 - 2 / (valM t : ℚ))⁻¹ := by
    intro t ht
    obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
    have hpeq := (hg_eq p hpL).1
    have hp7 := (hL_mem p hpL).2.1
    have hMpos : (0 : ℚ) < (valM (g p) : ℚ) := by exact_mod_cast (by omega : 0 < valM (g p))
    have hMge : (8 : ℚ) ≤ (valM (g p) : ℚ) := by exact_mod_cast (by omega : 8 ≤ valM (g p))
    refine ⟨hMpos, by linarith, ?_⟩
    have hsub1 : valM (g p) - 1 = p := by omega
    rw [hsub1]
    have hwb := (hw_bnd p hpL).2
    refine hwb.trans ?_
    have hpc : (p : ℚ) = (valM (g p) : ℚ) - 1 := by
      have : (p : ℚ) + 1 = (valM (g p) : ℚ) := by exact_mod_cast hpeq.symm
      linarith
    rw [hpc]
    have hne : (valM (g p) : ℚ) ≠ 0 := hMpos.ne'
    have hsub2 : (1 : ℚ) - 2 / (valM (g p) : ℚ) = ((valM (g p) : ℚ) - 2) / (valM (g p) : ℚ) := by
      field_simp [hne]
    rw [hsub2, inv_div]
    apply le_of_eq
    congr 1 <;> ring
  have hprod_out_le : ∏ t ∈ T_out, w (valM t - 1) ≤ (∏ t ∈ T_out, (1 - 2 / (valM t : ℚ)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_le_prod
    · intro t ht
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
      have : valM (g p) - 1 = p := by have := (hg_eq p hpL).1; omega
      rw [this]; exact zero_le_one.trans (hw_bnd p hpL).1
    · intro t ht; exact (hout_term t ht).2.2
  -- Bound ∑ t ∈ T_out, 2 / valM t
  let T_out1 := T_out.filter fun t => t.2 ∈ emFin
  let T_out2 := T_out.filter fun t => t.2 ∉ emFin
  have hsum_out1 : ∑ t ∈ T_out1, 2 / (valM t : ℚ) ≤
      (em.map fun (M : ℕ) => cM M / ((2 : ℚ) ^ (if M == 1 then 16 else 10) * (M : ℚ))).sum := by
    rw [← List.sum_toFinset _ hem_nd]
    have hfiber : ∑ t ∈ T_out1, 2 / (valM t : ℚ) =
        ∑ M ∈ emFin, ∑ t ∈ T_out1.filter (fun t => t.2 = M), 2 / (valM t : ℚ) := by
      rw [Finset.sum_fiberwise_of_maps_to (fun t ht => (Finset.mem_filter.mp ht).2)]
    rw [hfiber]
    apply Finset.sum_le_sum
    intro M hMem
    let fm := T_out1.filter (fun t => t.2 = M)
    change ∑ t ∈ fm, 2 / (valM t : ℚ) ≤ _
    by_cases hne : fm.Nonempty
    · obtain ⟨t0, ht0⟩ := hne
      have ht0T := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht0).1).1).1
      obtain ⟨p0, hp0L, rfl⟩ := Finset.mem_image.mp ht0T
      have hM_eq : (g p0).2 = M := (Finset.mem_filter.mp ht0).2
      have hMpos : 0 < M := hM_eq ▸ (hg_eq p0 hp0L).2.1
      have hM3 : M % 3 ≠ 0 := hM_eq ▸ (hg_eq p0 hp0L).2.2.1
      let I := fm.image Prod.fst
      have hrew : ∑ t ∈ fm, 2 / (valM t : ℚ) = ∑ i ∈ I, 2 / ((2 : ℚ) ^ (i + 1) * (M : ℚ)) := by
        dsimp only [I]
        rw [Finset.sum_image (by
          intro x hx y hy heq
          have ex := (Finset.mem_filter.mp hx).2
          have ey := (Finset.mem_filter.mp hy).2
          exact Prod.ext heq (ex.trans ey.symm))]
        apply Finset.sum_congr rfl
        intro t ht
        have hM' := (Finset.mem_filter.mp ht).2
        dsimp only [valM]; rw [hM']; push_cast; rfl
      rw [hrew]
      apply sum_parity_tail hMpos hM3 (by split_ifs <;> decide) I
      intro i hi
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
      have hM' := (Finset.mem_filter.mp ht).2
      have ht_o1 := (Finset.mem_filter.mp ht).1
      have ht_o := (Finset.mem_filter.mp ht_o1).1
      have hnot_in := (Finset.mem_filter.mp ht_o).2
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht_o).1
      have hge : ibFn M ≤ (g p).1 := by
        have hMem' : (g p).2 ∈ emFin := hM'.symm ▸ hMem
        have : ¬ (g p).1 < ibFn (g p).2 := fun hlt => hnot_in ⟨hMem', hlt⟩
        rw [← hM']; omega
      have hmod := (hg_eq p hpL).2.2.2
      dsimp only [valM] at hmod
      rw [hM'] at hmod
      exact ⟨hge, hmod⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      dsimp only [cM]
      split_ifs <;> positivity
  have hsum_out2 : ∑ t ∈ T_out2, 2 / (valM t : ℚ) ≤
      ((fixed.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod +
       (1 / 3 : ℚ) * (fixed.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod) *
       ((lo : ℚ) / ((lo : ℚ) - 1)) ^ (5 - fixed.length) -
      (em.map fun (M : ℕ) => cM M / (M : ℚ)).sum := by
    let Ms := T_out2.image Prod.snd
    have hdisj_M : Disjoint Ms emFin := by
      rw [Finset.disjoint_left]
      intro M hM1 hM2
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hM1
      exact (Finset.mem_filter.mp ht).2 hM2
    have hfiber : ∑ t ∈ T_out2, 2 / (valM t : ℚ) ≤ ∑ M ∈ Ms, cM M / (M : ℚ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (fun t ht => Finset.mem_image_of_mem _ ht)]
      apply Finset.sum_le_sum
      intro M hM
      obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp hM
      have ht0T := (Finset.mem_filter.mp (Finset.mem_filter.mp ht0).1).1
      obtain ⟨p0, hp0L, rfl⟩ := Finset.mem_image.mp ht0T
      have hMpos := (hg_eq p0 hp0L).2.1
      have hM3 := (hg_eq p0 hp0L).2.2.1
      let fm := T_out2.filter fun t => t.2 = (g p0).2
      let I := fm.image Prod.fst
      have hrew : ∑ t ∈ fm, 2 / (valM t : ℚ) = ∑ i ∈ I, 2 / ((2 : ℚ) ^ (i + 1) * ((g p0).2 : ℚ)) := by
        dsimp only [I]
        rw [Finset.sum_image (by
          intro x hx y hy heq
          exact Prod.ext heq ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))]
        apply Finset.sum_congr rfl
        intro t ht
        dsimp only [valM]; rw [(Finset.mem_filter.mp ht).2]; push_cast; rfl
      rw [hrew]
      have h0 := sum_parity_tail (ib := 0) hMpos hM3 (by decide) I (by
        intro i hi
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
        have hM' := (Finset.mem_filter.mp ht).2
        obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1
        have hmod := (hg_eq p hpL).2.2.2
        dsimp only [valM] at hmod
        rw [hM'] at hmod
        exact ⟨Nat.zero_le _, hmod⟩)
      simpa using h0
    have hF_prop : ∀ M ∈ Ms ∪ em.toFinset, 0 < M ∧ M.primeFactors ⊆ S := by
      intro M hM
      rcases Finset.mem_union.mp hM with hM1 | hM2
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hM1
        obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
        exact ⟨(hg_eq p hpL).2.1, (hL_mem p hpL).2.2.2.2.2.2.2⟩
      · have hsm := primeFactors_of_isSmooth (fun r hr => (hfix_p r hr).1) (hsmooth M (List.mem_toFinset.mp hM2))
        exact ⟨hsm.1, hsm.2.trans hfix_sub⟩
    exact hfiber.trans (Erdos1052FiveRepeatPartialSupport.remaining_character_bound hS7 hnd_fix hem_nd hdisj hunion hlo hlo7 hrcard hdisj_M hF_prop)
  have hsum_out : ∑ t ∈ T_out, 2 / (valM t : ℚ) ≤
      (((fixed.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod +
        (1 / 3 : ℚ) * (fixed.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod) *
       ((lo : ℚ) / ((lo : ℚ) - 1)) ^ (5 - fixed.length) -
       (em.map fun (M : ℕ) => cM M / (M : ℚ)).sum) +
      (em.map fun (M : ℕ) => cM M / ((2 : ℚ) ^ (if M == 1 then 16 else 10) * (M : ℚ))).sum := by
    have hsp := (Finset.sum_filter_add_sum_filter_not T_out (fun t => t.2 ∈ emFin) (fun t => 2 / (valM t : ℚ))).symm
    change ∑ t ∈ T_out, 2 / (valM t : ℚ) = (∑ t ∈ T_out1, 2 / (valM t : ℚ)) + ∑ t ∈ T_out2, 2 / (valM t : ℚ) at hsp
    linarith only [hsp, hsum_out1, hsum_out2]
  set tailVal : ℚ := (((fixed.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod +
      (1 / 3 : ℚ) * (fixed.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod) *
     ((lo : ℚ) / ((lo : ℚ) - 1)) ^ (5 - fixed.length) -
     (em.map fun (M : ℕ) => cM M / (M : ℚ)).sum) +
    (em.map fun (M : ℕ) => cM M / ((2 : ℚ) ^ (if M == 1 then 16 else 10) * (M : ℚ))).sum
  have hloss := loss_product_inv T_out (fun t => 2 / (valM t : ℚ))
    (fun t ht => div_nonneg (by norm_num) (hout_term t ht).1.le)
    (fun t ht => (div_le_one (hout_term t ht).1).mpr (hout_term t ht).2.1)
  have hpos1 : 0 < 1 - tailVal := by linarith
  have hprod_out : ∏ t ∈ T_out, w (valM t - 1) ≤ (1 - tailVal)⁻¹ :=
    hprod_out_le.trans (inv_anti₀ hpos1 (by linarith))
  have hL_le : ∏ p ∈ L, w p ≤ (em.map (prodM forbP ban7 ban13 w fixed forbL)).prod * (1 - tailVal)⁻¹ := by
    rw [hbij, ← Finset.prod_filter_mul_prod_filter_not T (fun t => t.2 ∈ emFin ∧ t.1 < ibFn t.2) (fun t => w (valM t - 1))]
    have hnn1 : 0 ≤ ∏ t ∈ T_in, w (valM t - 1) := Finset.prod_nonneg fun t ht => by
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
      have : valM (g p) - 1 = p := by have := (hg_eq p hpL).1; omega
      rw [this]; exact zero_le_one.trans (hw_bnd p hpL).1
    have hnn2 : 0 ≤ ∏ t ∈ T_out, w (valM t - 1) := Finset.prod_nonneg fun t ht => by
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
      have : valM (g p) - 1 = p := by have := (hg_eq p hpL).1; omega
      rw [this]; exact zero_le_one.trans (hw_bnd p hpL).1
    exact mul_le_mul hprod_in hprod_out hnn2 (hnn1.trans hprod_in)
  -- Combine with hprod_lb!
  have hbase_nn : 0 ≤ (1 + (1 : ℚ) / 2 ^ 23) * (4 / 3) := by positivity
  have hS_nn : 0 ≤ ∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hL_nn : 0 ≤ ∏ p ∈ L, w p := Finset.prod_nonneg fun p hp => zero_le_one.trans (hw_bnd p hp).1
  have hcomb : (2 : ℚ) ≤
      ((4 / 3 : ℚ) * (1 + 1 / (2 : ℚ) ^ 23) *
        (fixed.map fun (r : ℕ) => 1 + 1 / (r : ℚ) ^ eMin e11 e19 r).prod *
        (1 + 1 / (lo : ℚ) ^ 2) ^ (5 - fixed.length)) *
      (em.map (prodM forbP ban7 ban13 w fixed forbL)).prod * (1 - tailVal)⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_left hS_prod hbase_nn
    have h2 := mul_le_mul h1 hL_le hL_nn (mul_nonneg hbase_nn (hS_nn.trans hS_prod))
    calc (2 : ℚ) ≤ _ := hprod_lb
      _ ≤ _ := h2
      _ = _ := by ring
  have hmul_pos := mul_le_mul_of_nonneg_right hcomb hpos1.le
  rw [mul_assoc, inv_mul_cancel₀ hpos1.ne', mul_one] at hmul_pos
  linarith

theorem refute_with_cert
    {n : ℕ} {S : Finset ℕ} {Pmax : ℕ} {keys forbP forbL : List ℕ}
    {ban7 ban13 leaf61 e11 e19 : Bool} {w : ℕ → ℚ}
    (hPmax : 7 ≤ Pmax)
    (hdef : ∀ p, p ∉ keys → w p = ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (htab : checkTable forbP ban7 ban13 leaf61 Pmax keys w = true)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1)
    (hn5 : ¬ 5 ∣ n)
    (ha23 : 23 ≤ padicValNat 2 n)
    (hsimp : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r)
    (hScard : S.card = 5)
    (hexp : ∀ r ∈ S, eMin e11 e19 r ≤ n.factorization r)
    (hforbP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p ∉ forbP)
    (hban7 : ban7 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p = 13 ∨ p % 7 ≠ 6)
    (hban13 : ban13 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p = 103 ∨ p % 13 ≠ 12)
    (hleaf61 : leaf61 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), ¬ 61 ∣ p + 1)
    (hforbL : ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S),
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ insert 3 S) → p ∉ forbL)
    (fixed : List ℕ) (rest : Finset ℕ) (lo : ℕ) (em : List ℕ)
    (hnd : fixed.Nodup) (hdisj : Disjoint fixed.toFinset rest) (hunion : fixed.toFinset ∪ rest = S)
    (hlo : ∀ r ∈ rest, lo ≤ r)
    (hleaf : checkLeaf forbP ban7 ban13 w forbL e11 e19 fixed lo em = true) : False := by
  classical
  let N : Finset ℕ := insert 3 S
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ N)
  have hn0 := hn.2.ne'
  have simp_exp : ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ N → n.factorization q = 1 := by
    intro q hq hq2 hout
    have hpos := fact_pos hq
    by_contra he
    have hp := Nat.prime_of_mem_primeFactors hq
    have hmem := (hS q).mpr ⟨hp, hq2, (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
    exact hout (Finset.mem_insert_of_mem hmem)
  have hP : ∀ p ∈ P, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ∉ S := by
    intro p hp
    obtain ⟨he, ho⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2, hm⟩ := Finset.mem_erase.mp he
    have ⟨pp, pn, _⟩ := Nat.mem_primeFactors.mp hm
    have pe := simp_exp p hm h2 ho
    have pm := hsimp p hm h2 pe
    have h3ne : p ≠ 3 := fun h => ho (h ▸ Finset.mem_insert_self 3 S)
    have hmod : p % 3 ≠ 0 := fun h0 =>
      h3ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hodd := Nat.odd_iff.mp (pp.odd_of_ne_two h2)
    have pbig := pp.two_le
    have h5ne : p ≠ 5 := fun h => hn5 (h ▸ pn)
    have pf : p % 5 ≠ 4 := by
      intro m
      apply hn5
      exact Erdos1052H2R3.factor_dvd_n (d := 1) hn pp pn (by decide) (by decide)
        (by simp [pe]) (by rw [pow_one, Nat.dvd_iff_mod_eq_zero]; omega)
    exact ⟨pp, by omega, by omega, pf, fun h => ho (Finset.mem_insert_of_mem h)⟩
  have hPel : ∀ p ∈ P, pseudoElig forbP ban7 ban13 p = true := fun p hp => by
    obtain ⟨pp, h7, h6, h5, _⟩ := hP p hp
    exact pseudoElig_of_prime pp h7 h6 h5 (hforbP p hp) (fun hb => hban7 hb p hp) (fun hb => hban13 hb p hp)
  have E := kernel_balance hn (two_dvd_of_isUnitaryPerfect hn) simp_exp
  have hprime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP p hp).1, by have := (hP p hp).2.1; omega⟩
  have base : ∀ c : ℕ, c.Prime →
      c ∣ (∏ v ∈ (n.primeFactors.erase 2).filter (fun v => v ∈ N), v ^ n.factorization v) → c ∈ N := by
    intro c hc hd
    obtain ⟨v, hv, hcv⟩ := (hc.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hv', hvn⟩ := Finset.mem_filter.mp hv
    have vp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hv')
    have eq := (Nat.prime_dvd_prime_iff_eq hc vp).mp (hc.dvd_of_dvd_pow hcv)
    exact eq.symm ▸ hvn
  have hf := facts hprime base E
  -- Extract table specs
  have hkey_spec : ∀ c ∈ keys,
      (1 + 1 / (c : ℚ) ≤ w c ∧ w c ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1)) ∧
      (¬ (leaf61 = true ∧ c = 61) →
        (1 + 1 / (c : ℚ)) * (((Pmax : ℚ) + 2) / (Pmax : ℚ)) ≤ w c ∧
        ∀ t < Pmax / (6 * c) + 2,
          let u := 6 * t + 2
          let p := u * c - 1
          u % c ≠ 0 → p ≤ Pmax → pseudoElig forbP ban7 ban13 p = true →
          (1 + 1 / (c : ℚ)) * w p ≤ w c) := by
    intro c hc
    have h1 := List.all_eq_true.mp htab c hc
    by_cases h61 : leaf61 = true ∧ c = 61
    · rcases h61 with ⟨hl61, rfl⟩
      have hc61 : (leaf61 && 61 == 61) = true := by simp [hl61]
      rw [if_pos hc61] at h1
      have h2 := of_decide_eq_true h1
      refine ⟨⟨h2.1, by norm_num at h2 ⊢; linarith [h2.2]⟩, fun h => (h ⟨hl61, rfl⟩).elim⟩
    · have hnc61 : ¬ (leaf61 && c == 61) = true := by simp [h61]
      rw [if_neg hnc61] at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h1
      refine ⟨⟨h1.1.1, h1.1.2.1⟩, fun _ => ⟨h1.1.2.2, fun t ht huc hple hpel => ?_⟩⟩
      have h2 := h1.2 t ht
      split_ifs at h2 with hcond
      · exfalso
        rcases hcond with h | h | h
        · exact huc h
        · omega
        · simp [hpel] at h
      · exact of_decide_eq_true h2
  have hw_elig_bnd : ∀ p : ℕ, pseudoElig forbP ban7 ban13 p = true →
      1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp7 : 7 ≤ p := by
      simp only [pseudoElig, Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hp.1.1.1.1.1
    by_cases hk : p ∈ keys
    · exact (hkey_spec p hk).1
    · rw [hdef p hk]
      exact ⟨one_add_le_B (by omega), le_rfl⟩
  have hw_elig1 : ∀ p : ℕ, pseudoElig forbP ban7 ban13 p = true → 1 ≤ w p := fun p hp => by
    have h1 := (hw_elig_bnd p hp).1
    have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith
  have hw_step : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 → (1 + 1 / (c : ℚ)) * w p ≤ w c := by
    intro p hp c hc hcd
    obtain ⟨pp, pb, pm, pf, _⟩ := hP p hp
    obtain ⟨cp, cb, cm, cf, _⟩ := hP c hc
    have hle := two_mul_le cp (by omega) pp (by omega) hcd
    by_cases hck : c ∈ keys
    · by_cases h61 : leaf61 = true ∧ c = 61
      · exfalso; exact hleaf61 h61.1 p hp (h61.2 ▸ hcd)
      · have hspec := (hkey_spec c hck).2 h61
        by_cases hbig : Pmax < p
        · have hwp := (hw_elig_bnd p (hPel p hp)).2
          have hanti : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ ((Pmax : ℚ) + 2) / (Pmax : ℚ) := by
            have h1 := B_anti (a := Pmax + 1) (b := p) (by omega) (by omega)
            have h2 : (((Pmax + 1 : ℕ) : ℚ) + 1) / (((Pmax + 1 : ℕ) : ℚ) - 1) =
                ((Pmax : ℚ) + 2) / (Pmax : ℚ) := by push_cast; ring
            rwa [h2] at h1
          exact (mul_le_mul_of_nonneg_left (hwp.trans hanti) (by positivity)).trans hspec.1
        · obtain ⟨u, hu⟩ := hcd
          have um : u % 6 = 2 := by
            have eq := congrArg (fun x : ℕ => x % 6) hu
            change (p + 1) % 6 = (c * u) % 6 at eq
            rw [Nat.add_mod, Nat.mul_mod, cm, pm] at eq
            simpa using eq.symm
          have hnsq : ¬ c * c ∣ p + 1 :=
            hf.2.2.2.2.2.1 c cp (by omega) (Finset.mem_filter.mp hc).2 p hp
          have huc : u % c ≠ 0 := by
            intro h0
            obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
            exact hnsq ⟨k, by rw [hu, hk]; ring⟩
          let t := u / 6
          have hut : 6 * t + 2 = u := by dsimp only [t]; omega
          have hpeq : (6 * t + 2) * c - 1 = p := by rw [hut, mul_comm, ← hu]; omega
          have htlt : t < Pmax / (6 * c) + 2 := by
            have hcpos : 0 < 6 * c := by omega
            have hle1 : t * (6 * c) ≤ Pmax + 1 := by nlinarith
            have hle2 : t ≤ (Pmax + 1) / (6 * c) := (Nat.le_div_iff_mul_le hcpos).mpr hle1
            have hle3 : (Pmax + 1) / (6 * c) ≤ Pmax / (6 * c) + 1 := by
              apply Nat.div_le_of_le_mul
              nlinarith [Nat.div_add_mod Pmax (6 * c), Nat.mod_lt Pmax hcpos]
            omega
          have hcall := hspec.2 t htlt (by rw [hut]; exact huc) (by omega) (hpeq.symm ▸ hPel p hp)
          rwa [hpeq] at hcall
    · rw [hdef c hck]
      have hwp := (hw_elig_bnd p (hPel p hp)).2
      exact (mul_le_mul_of_nonneg_left hwp (by positivity)).trans (B_step (by omega) hle)
  -- Apply path_bound on P
  obtain ⟨g, hg⟩ := exists_child N
  let L := P.filter fun q => g q ∉ P
  have ge : ∀ {p}, p ∈ P → g p ≠ 1 → g p ∈ P := fun hp hn1 => by
    obtain ⟨hgp, hg2, hgN⟩ := (hg _).2.2.1 hn1
    exact hf.1 _ hgp hg2 hgN _ hp (hg _).1
  have hpbound : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ L, w q :=
    path_bound g w P.card P rfl (fun p hp => by have := (hP p hp).2.1; omega)
      (fun p hp hgp => by
        have le := two_mul_le (hP _ hgp).1 (by have := (hP _ hgp).2.1; omega)
          (hP _ hp).1 (by have := (hP _ hp).2.1; omega) (hg p).1
        have := (hP _ hgp).1.two_le; omega)
      (fun p hp q hq hgp heq => by
        have cp := (hP _ hgp).1
        obtain ⟨_, h2, hN⟩ := (hg p).2.2.1 cp.ne_one
        exact hf.2.2.1 _ cp h2 hN p hp q hq (hg p).1 (heq.symm ▸ (hg q).1))
      (fun p hp => (hw_elig_bnd p (hPel p hp)).1)
      (fun p hp hgp => hw_step p hp (g p) hgp (hg p).1)
  have hL_mem : ∀ p ∈ L, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ∉ S ∧ p ∉ forbL ∧
      pseudoElig forbP ban7 ban13 p = true ∧
      (ordCompl[2] (p + 1)).primeFactors ⊆ S := by
    intro p hpL
    obtain ⟨hpP, hnot⟩ := Finset.mem_filter.mp hpL
    obtain ⟨pp, h7, h6, h5, hpS⟩ := hP p hpP
    have hg1 : g p = 1 := by by_contra hne; exact hnot (ge hpP hne)
    have hall := (hg p).2.1 hg1
    refine ⟨pp, h7, h6, h5, hpS, hforbL p hpP hall, hPel p hpP, fun q hq => ?_⟩
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h2 => Nat.not_dvd_ordCompl Nat.prime_two (by omega) (h2 ▸ hqd)
    have hqN := hall q hqp hq2 (hqd.trans (Nat.ordCompl_dvd (p + 1) 2))
    have hq3 : q ≠ 3 := by
      rintro rfl
      have : 3 ∣ p + 1 := hqd.trans (Nat.ordCompl_dvd (p + 1) 2)
      omega
    exact (Finset.mem_insert.mp hqN).resolve_left hq3
  -- Abundance inequality for S and P
  have habund : 2 ≤ (1 + (1 : ℚ) / 2 ^ 23) * (4 / 3) *
      (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) * (∏ p ∈ L, w p) := by
    let a := padicValNat 2 n
    let T := (n.primeFactors.erase 2).erase 3
    let f : ℕ → ℚ := fun p => (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p
    have hST : S ⊆ T := fun r hr => by
      obtain ⟨rp, r2, rsq⟩ := (hS r).mp hr
      have r3 : r ≠ 3 := by
        rintro rfl
        have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp rsq
        omega
      exact Finset.mem_erase.mpr ⟨r3, Finset.mem_erase.mpr ⟨r2,
        Nat.mem_primeFactors.mpr ⟨rp, (dvd_pow_self r (by decide : 2 ≠ 0)).trans rsq, hn0⟩⟩⟩
    have hTsdiff : T \ S = P := by
      ext p
      simp only [T, P, N, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_insert, not_or]
      tauto
    have hff : ∀ q : ℕ, 1 < q → f q = 1 + 1 / (q : ℚ) ^ n.factorization q := fun q hq => by
      have pq : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
      dsimp only [f]; field_simp; ring
    have hsameP : ∏ p ∈ P, f p = ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
      apply Finset.prod_congr rfl
      intro p hp
      obtain ⟨he, ho⟩ := Finset.mem_filter.mp hp
      obtain ⟨h2, hm⟩ := Finset.mem_erase.mp he
      have pe := simp_exp p hm h2 ho
      rw [hff p (Nat.prime_of_mem_primeFactors hm).one_lt, pe, pow_one]
    have hsameS : ∏ r ∈ S, f r = ∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r) :=
      Finset.prod_congr rfl fun r hr => hff r (hS7 r hr).1.one_lt
    have hsplitT : ∏ p ∈ T, f p = (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) *
        ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
      rw [← Finset.prod_sdiff hST, hTsdiff, hsameP, hsameS, mul_comm]
    have hexact : (2 : ℚ) = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) * ∏ p ∈ T, f p := by
      change 2 = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) *
        ∏ p ∈ (n.primeFactors.erase 2).erase 3,
          ((1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p)
      rw [Erdos1052H2R3.weight_R_eq hn h3]
      change 2 = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) * (3 * 2 ^ (a - 1) / (1 + 2 ^ a))
      have ha1 : a = (a - 1) + 1 := by dsimp only [a]; omega
      have hpwr : (2 : ℚ) ^ a = 2 * (2 : ℚ) ^ (a - 1) := by nth_rw 1 [ha1]; rw [pow_succ, mul_comm]
      rw [hpwr]
      have hpos : (0 : ℚ) < 2 ^ (a - 1) := by positivity
      field_simp; ring
    have h2a : 1 + (1 : ℚ) / 2 ^ a ≤ 1 + (1 : ℚ) / 2 ^ 23 := by
      have : 23 ≤ a := ha23
      gcongr <;> norm_num
    have hSnn : 0 ≤ ∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hPnn : 0 ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    calc (2 : ℚ) = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) * ∏ p ∈ T, f p := hexact
      _ = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) *
            (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) *
            (∏ p ∈ P, (1 + 1 / (p : ℚ))) := by rw [hsplitT]; ring
      _ ≤ _ := by gcongr
  have hw_L : ∀ p ∈ L, 1 ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := fun p hp =>
    ⟨hw_elig1 p (hL_mem p hp).2.2.2.2.2.2.1, (hw_elig_bnd p (hL_mem p hp).2.2.2.2.2.2.1).2⟩
  exact checkLeaf_refutes hn h3 ha23 hS hS7 hScard hexp hL_mem hw_L hw_elig1 habund
    fixed rest lo em hnd hdisj hunion hlo hleaf

/-- Original hypotheses only; no bound on the repeated primes is included. -/
structure Hyp (n : ℕ) (S : Finset ℕ) : Prop where
  hn : Erdos1052.IsUnitaryPerfect n
  h3 : n.factorization 3 = 1
  hn5 : ¬ 5 ∣ n
  haodd : padicValNat 2 n % 2 = 1
  hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n
  hcard : S.card = 5

set_option maxHeartbeats 2000000 in
theorem basic_facts {n : ℕ} {S : Finset ℕ} (H : Hyp n S) :
    (∀ r ∈ S, r.Prime ∧ 7 ≤ r) ∧ 23 ≤ padicValNat 2 n ∧
      (∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2) ∧
      (∀ r ∈ S, eMin false false r ≤ n.factorization r) := by
  classical
  rcases H with ⟨hn, h3, hn5, haodd, hS, hcard⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2n : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hprod := prod_eq_two_mul hn
  have hf2 : n.factorization 2 = padicValNat 2 n := fact2_eq n
  -- Prove 3 ∤ a
  have ha3 : padicValNat 2 n % 3 ≠ 0 := by
    intro h0
    have hmod : n.factorization 2 % (2 * 3) = 3 := by omega
    have h9 : 9 ∣ 1 + 2 ^ n.factorization 2 := by
      simpa using one_add_pow_dvd_of_odd_mul (z := 2) hmod
    have h9n : 9 ∣ 2 * n := h9.trans (hprod ▸ Finset.dvd_prod_of_mem _ h2pf)
    have h9n' : 3 ^ 2 ∣ n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left h9n
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h9n'
    omega
  -- Prove 3 ∣ 1 + 2^a and no other factor is divisible by 3
  have h3_2a : 3 ∣ 1 + 2 ^ n.factorization 2 := by
    rw [hf2, add_comm]
    exact three_dvd_two_pow_add_one haodd
  have hnot3 : ∀ p ∈ n.primeFactors, p ≠ 2 → ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro p hpf hp2 h3p
    have hp_e2 : p ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hp2, hpf⟩
    have hprod2 : (1 + 2 ^ n.factorization 2) * (1 + p ^ n.factorization p) ∣ 2 * n := by
      rw [← hprod, ← Finset.mul_prod_erase _ _ h2pf,
          ← Finset.mul_prod_erase (n.primeFactors.erase 2) _ hp_e2, ← mul_assoc]
      exact dvd_mul_right _ _
    have h9 : 9 ∣ 2 * n := (mul_dvd_mul h3_2a h3p).trans hprod2
    have h9n : 3 ^ 2 ∣ n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left h9
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h9n
    omega
  have hsimp : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2 := by
    intro q hq hq2 he hm
    apply hnot3 q hq hq2
    rw [he, pow_one, Nat.dvd_iff_mod_eq_zero]
    omega
  have ha23 : 23 ≤ padicValNat 2 n :=
    Erdos1052H2R3.a_ge_23_of_not_five hn hS (by omega) h3 haodd ha3 hsimp hn5
  have hnot5 : ∀ p ∈ n.primeFactors, ¬ 5 ∣ 1 + p ^ n.factorization p := by
    intro p hpf h5p
    have h5_2n : 5 ∣ 2 * n := h5p.trans (hprod ▸ Finset.dvd_prod_of_mem _ hpf)
    exact hn5 ((by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left h5_2n)
  have hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r := by
    intro r hr
    obtain ⟨rp, r2, rsq⟩ := (hS r).mp hr
    have r3 : r ≠ 3 := by
      rintro rfl
      have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp rsq
      omega
    have r5 : r ≠ 5 := by
      rintro rfl
      exact hn5 ((dvd_pow_self 5 (by decide : 2 ≠ 0)).trans rsq)
    refine ⟨rp, ?_⟩
    by_contra hlt
    interval_cases r <;> first | omega | norm_num at rp
  have hS_pf : ∀ r ∈ S, r ∈ n.primeFactors ∧ 2 ≤ n.factorization r := fun r hr => by
    obtain ⟨rp, _, rsq⟩ := (hS r).mp hr
    exact ⟨Nat.mem_primeFactors.mpr ⟨rp, (dvd_pow_self r (by decide : 2 ≠ 0)).trans rsq, hn0⟩,
      (rp.pow_dvd_iff_le_factorization hn0).mp rsq⟩
  have hS_even : ∀ r ∈ S, (r % 3 = 2 ∨ r % 5 = 4) → n.factorization r % 2 = 0 := by
    intro r hr hmod
    have ⟨rpf, _⟩ := hS_pf r hr
    have hr7 := (hS7 r hr).2
    by_contra hodd
    have h1 : n.factorization r % (2 * 1) = 1 := by omega
    have hd := one_add_pow_dvd_of_odd_mul (z := r) h1
    rcases hmod with hm3 | hm5
    · exact hnot3 r rpf (by omega) ((by rw [pow_one, Nat.dvd_iff_mod_eq_zero]; omega : 3 ∣ 1 + r ^ 1).trans hd)
    · exact hnot5 r rpf ((by rw [pow_one, Nat.dvd_iff_mod_eq_zero]; omega : 5 ∣ 1 + r ^ 1).trans hd)
  have hS_eMin : ∀ r ∈ S, eMin false false r ≤ n.factorization r := by
    intro r hr
    have ⟨rpf, h2le⟩ := hS_pf r hr
    have hnot5_2 : (r % 5 = 2 ∨ r % 5 = 3) → n.factorization r % 4 ≠ 2 := by
      intro h5m hmod
      have hd := one_add_pow_dvd_of_odd_mul (z := r) (e0 := 2) (by omega : n.factorization r % (2 * 2) = 2)
      have h5d : 5 ∣ 1 + r ^ 2 := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
        rcases h5m with h | h <;> rw [h] <;> decide
      exact hnot5 r rpf (h5d.trans hd)
    dsimp only [eMin]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h1 h2
    · have hev := hS_even r hr (Or.inl h1.1)
      have hn4 := hnot5_2 h1.2
      omega
    · have hn4 := hnot5_2 h2.2
      omega
    · exact h2le
  exact ⟨hS7, ha23, hsimp, hS_eMin⟩

def check (fixed : List ℕ) (lo : ℕ) (em : List ℕ) : Bool :=
  checkLeaf [] false false w_1 [] false false fixed lo em

/-- A positive finite cutoff excludes precisely the supplied support prefix. -/
theorem check_refutes {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (fixed : List ℕ) (rest : Finset ℕ) (lo : ℕ) (em : List ℕ)
    (hnd : fixed.Nodup) (hdisj : Disjoint fixed.toFinset rest)
    (hunion : fixed.toFinset ∪ rest = S) (hlo : ∀ r ∈ rest, lo ≤ r)
    (hc : check fixed lo em = true) : False := by
  obtain ⟨hS7, ha23, hsimp, hexp⟩ := basic_facts H
  exact refute_with_cert (by decide) w_1_default ok_tab_1 H.hn H.h3 H.hn5 ha23
    hsimp H.hS hS7 H.hcard hexp (fun _ _ => by simp)
    (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
    (fun h => Bool.noConfusion h) (fun _ _ _ => by simp)
    fixed rest lo em hnd hdisj hunion hlo hc

end Erdos1052FiveRepeatAllCore

#print axioms Erdos1052FiveRepeatAllCore.refute_with_cert
#print axioms Erdos1052FiveRepeatAllCore.basic_facts

/-! Finite support-prefix composition for the all-five repeated-prime bounds.
This file is independent of the numeric potential and its cutoff evaluator.
It is a draft for remote kernel checking; no local Lean run is asserted. -/
namespace Erdos1052FiveRepeatPrefix

/-- The listed primes belong to the support, and every unlisted support prime
is at least the given threshold. No upper bound on the support is imposed. -/
def Prefix (S : Finset ℕ) (fixed : List ℕ) (lo : ℕ) : Prop :=
  fixed.toFinset ⊆ S ∧ ∀ q ∈ S, q ∉ fixed → lo ≤ q

theorem initial_seven {S : Finset ℕ}
    (hS : ∀ q ∈ S, 7 ≤ q) (h7 : 7 ∈ S) : Prefix S [7] 8 := by
  refine ⟨?_, ?_⟩
  · intro q hq
    have hq7 : q = 7 := List.mem_singleton.mp (List.mem_toFinset.mp hq)
    simpa only [hq7] using h7
  · intro q hq hn
    have hq7 := hS q hq
    have hne : q ≠ 7 := by simpa only [List.mem_singleton] using hn
    omega

/-- A checked cutoff and the exclusions of all possible least remaining primes
exclude a prefix. The child list is extended on the right, matching the numeric
certificate's ascending lists. -/
theorem refute_by_next {S : Finset ℕ} {fixed : List ℕ} {lo hi : ℕ}
    (hprime : ∀ q ∈ S, q.Prime)
    (hcut : Prefix S fixed hi → False)
    (hchild : ∀ q, q.Prime → lo ≤ q → q < hi →
      Prefix S (fixed ++ [q]) (q + 1) → False)
    (hs : Prefix S fixed lo) : False := by
  classical
  apply hcut
  refine ⟨hs.1, ?_⟩
  intro r hr hrnot
  by_contra hbad
  let rest := S \ fixed.toFinset
  have hrrest : r ∈ rest := Finset.mem_sdiff.mpr
    ⟨hr, by simpa only [List.mem_toFinset] using hrnot⟩
  have hrest : rest.Nonempty := ⟨r, hrrest⟩
  let q := rest.min' hrest
  have hqrest : q ∈ rest := Finset.min'_mem rest hrest
  obtain ⟨hqS, hqnot⟩ := Finset.mem_sdiff.mp hqrest
  have hqnot' : q ∉ fixed := by simpa only [List.mem_toFinset] using hqnot
  have hqlo : lo ≤ q := hs.2 q hqS hqnot'
  have hqr : q ≤ r := Finset.min'_le rest r hrrest
  have hqhi : q < hi := by omega
  apply hchild q (hprime q hqS) hqlo hqhi
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp (List.mem_toFinset.mp hp) with hp | hp
    · exact hs.1 (List.mem_toFinset.mpr hp)
    · have hpq : p = q := List.mem_singleton.mp hp
      simpa only [hpq] using hqS
  · intro p hp hpnot
    have hpfix : p ∉ fixed := fun h => hpnot (List.mem_append.mpr (Or.inl h))
    have hpq : p ≠ q := by
      intro heq
      exact hpnot (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr heq)))
    have hqp : q ≤ p := Finset.min'_le rest p
      (Finset.mem_sdiff.mpr ⟨hp, by simpa only [List.mem_toFinset] using hpfix⟩)
    omega

/-- The concrete remainder required by the all-five analytic bound. -/
theorem remainder {S : Finset ℕ} {fixed : List ℕ} {lo : ℕ}
    (hs : Prefix S fixed lo) :
    Disjoint fixed.toFinset (S \ fixed.toFinset) ∧
      fixed.toFinset ∪ (S \ fixed.toFinset) = S ∧
      ∀ q ∈ S \ fixed.toFinset, lo ≤ q := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro q hfix hrest
    exact (Finset.mem_sdiff.mp hrest).2 hfix
  · ext q
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hfix | ⟨hS, _⟩)
      · exact hs.1 hfix
      · exact hS
    · intro hq
      by_cases hfix : q ∈ fixed.toFinset
      · exact Or.inl hfix
      · exact Or.inr ⟨hq, hfix⟩
  · intro q hq
    obtain ⟨hqS, hqnot⟩ := Finset.mem_sdiff.mp hq
    exact hs.2 q hqS (by simpa only [List.mem_toFinset] using hqnot)

end Erdos1052FiveRepeatPrefix

#print axioms Erdos1052FiveRepeatPrefix.refute_by_next
#print axioms Erdos1052FiveRepeatPrefix.remainder

/-! The accepted PR78127 table with ordinary prime 13 excluded, applied to the
all-five support core. The table is copied verbatim apart from visibility.
The exclusion of ordinary 13 is always an explicit hypothesis. -/
namespace Erdos1052FiveRepeatNoOrdinary13
open Erdos1052FiveRepeatAllCore

def keys_2 : List ℕ := [7, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193]

def w_2 (p : ℕ) : ℚ :=
  match p with
  | 7 => 128 / 111
  | 31 => 102058 / 96875
  | 37 => 1929811 / 1850000
  | 43 => 102667 / 100000
  | 61 => 51029 / 50000
  | 67 => 119 / 117
  | 73 => 101569 / 100000
  | 97 => 101687 / 100000
  | 103 => 101217 / 100000
  | 127 => 100901 / 100000
  | 151 => 50379 / 50000
  | 157 => 79 / 78
  | 163 => 656 / 651
  | 181 => 25173 / 25000
  | 193 => 100649 / 100000
  | q => ((q : ℚ) + 1) / ((q : ℚ) - 1)

theorem w_2_default (p : ℕ) (h : p ∉ keys_2) : w_2 p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  unfold w_2
  split <;> first | rfl | (exfalso; apply h; decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ok_tab_2 : checkTable [13] false false false 3000 keys_2 w_2 = true := by
  decide +kernel

def Ordinary (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S)

theorem ordinary_not_of_mem {n : ℕ} {S : Finset ℕ} (h13 : 13 ∈ S) :
    13 ∉ Ordinary n S := by
  intro h
  exact (Finset.mem_filter.mp h).2 (Finset.mem_insert_of_mem h13)

def check (fixed : List ℕ) (lo : ℕ) (em : List ℕ) : Bool :=
  checkLeaf [13] false false w_2 [] false false fixed lo em

theorem check_refutes {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S)
    (fixed : List ℕ) (rest : Finset ℕ) (lo : ℕ) (em : List ℕ)
    (hnd : fixed.Nodup) (hdisj : Disjoint fixed.toFinset rest)
    (hunion : fixed.toFinset ∪ rest = S) (hlo : ∀ r ∈ rest, lo ≤ r)
    (hc : check fixed lo em = true) : False := by
  obtain ⟨hS7, ha23, hsimp, hexp⟩ := basic_facts H
  have hforb : ∀ p ∈ Ordinary n S, p ∉ ([13] : List ℕ) := by
    intro p hp heq
    have hp13 : p = 13 := List.mem_singleton.mp heq
    exact h13 (hp13 ▸ hp)
  exact refute_with_cert (by decide) w_2_default ok_tab_2 H.hn H.h3 H.hn5 ha23
    hsimp H.hS hS7 H.hcard hexp hforb
    (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
    (fun h => Bool.noConfusion h) (fun _ _ _ => by simp)
    fixed rest lo em hnd hdisj hunion hlo hc

end Erdos1052FiveRepeatNoOrdinary13

#print axioms Erdos1052FiveRepeatNoOrdinary13.ordinary_not_of_mem

/-! Ordinary-source consequences under the all-five hypotheses. Only the
accepted unitary-product identity and elementary prime divisibility are used.
No large-prime assumption, finite search, or ordinary43 hypothesis is implicit.
Append AllCore and NoOrdinary13 before this separate module. -/
namespace Erdos1052FiveRepeatOrdinaryStructure
open Erdos1052FiveRepeatAllCore (Hyp basic_facts)
open Erdos1052FiveRepeatNoOrdinary13 (Ordinary)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)

 theorem ordinary_facts {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    {p : ℕ} (hp : p ∈ Ordinary n S) :
    p ∈ n.primeFactors ∧ p.Prime ∧ p ≠ 2 ∧ p ∉ S ∧ n.factorization p = 1 := by
  obtain ⟨he, ho⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp he
  have hprime := Nat.prime_of_mem_primeFactors hpf
  have hpS : p ∉ S := fun h => ho (Finset.mem_insert_of_mem h)
  refine ⟨hpf, hprime, hp2, hpS, ?_⟩
  have hpos := fact_pos hpf
  by_contra hne
  exact hpS ((H.hS p).mpr ⟨hprime, hp2,
    (hprime.pow_dvd_iff_le_factorization H.hn.2.ne').mpr (by omega)⟩)

 theorem pair_successors_dvd {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hpq : p ≠ q) :
    (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) ∣ 2 * n := by
  classical
  rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase _ _ hp,
    ← Finset.mul_prod_erase (n.primeFactors.erase p) _
      (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩), ← mul_assoc]
  exact dvd_mul_right _ _

 theorem ordinary_source_unique {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    {c p q : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcS : c ∉ S)
    (hp : p ∈ Ordinary n S) (hq : q ∈ Ordinary n S)
    (hcp : c ∣ p + 1) (hcq : c ∣ q + 1) : p = q := by
  by_contra hpq
  obtain ⟨hpf, _, _, _, hep⟩ := ordinary_facts H hp
  obtain ⟨hqf, _, _, _, heq⟩ := ordinary_facts H hq
  have hpair := pair_successors_dvd H.hn hpf hqf hpq
  rw [hep, heq, pow_one, pow_one] at hpair
  have hc2two : c ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (mul_dvd_mul (by simpa only [add_comm] using hcp)
      (by simpa only [add_comm] using hcq)).trans hpair
  have hcop : Nat.Coprime (c ^ 2) 2 :=
    (hc.coprime_iff_not_dvd.mpr (by
      intro h
      exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h))).pow_left 2
  exact hcS ((H.hS c).mpr ⟨hc, hc2, hcop.dvd_of_dvd_mul_left hc2two⟩)

 theorem ban_seven {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) :
    ∀ p ∈ Ordinary n S, p = 13 ∨ p % 7 ≠ 6 := by
  intro p hp
  by_cases heq : p = 13
  · exact Or.inl heq
  · right
    intro hm
    have hd : 7 ∣ p + 1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    exact heq (ordinary_source_unique H (by decide) (by decide) h7 hp h13 hd (by decide))

 theorem repeated_blocks_source {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    {c r : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcS : c ∉ S)
    (hr : r ∈ S) (hcr : c ∣ 1 + r ^ n.factorization r) :
    ∀ p ∈ Ordinary n S, ¬ c ∣ p + 1 := by
  intro p hp hcp
  obtain ⟨hpf, _, _, hpS, hep⟩ := ordinary_facts H hp
  obtain ⟨hrp, hr2, hrpow⟩ := (H.hS r).mp hr
  have hrn : r ∣ n := (dvd_pow_self r (by decide : 2 ≠ 0)).trans hrpow
  have hrf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrn, H.hn.2.ne'⟩
  have hrp' : r ≠ p := fun heq => hpS (heq ▸ hr)
  have hpair := pair_successors_dvd H.hn hrf hpf hrp'
  rw [hep, pow_one] at hpair
  have hc2two : c ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (mul_dvd_mul hcr (by simpa only [add_comm] using hcp)).trans hpair
  have hcop : Nat.Coprime (c ^ 2) 2 :=
    (hc.coprime_iff_not_dvd.mpr (by
      intro h
      exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h))).pow_left 2
  exact hcS ((H.hS c).mpr ⟨hc, hc2, hcop.dvd_of_dvd_mul_left hc2two⟩)

 theorem eleven_two_blocks_sixty_one {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h11 : 11 ∈ S) (he11 : n.factorization 11 = 2) (h61 : 61 ∉ S) :
    ∀ p ∈ Ordinary n S, ¬ 61 ∣ p + 1 := by
  apply repeated_blocks_source H (by decide) (by decide) h61 h11
  rw [he11]
  decide

 theorem ordinary_forty_three_forces_eleven {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h43 : 43 ∈ Ordinary n S) : 11 ∈ S := by
  obtain ⟨h43f, _, _, _, he43⟩ := ordinary_facts H h43
  have hd : 1 + 43 ^ n.factorization 43 ∣ 2 * n := by
    rw [← prod_eq_two_mul H.hn]
    exact Finset.dvd_prod_of_mem _ h43f
  have h11two : 11 ∣ 2 * n :=
    (by rw [he43]; decide : 11 ∣ 1 + 43 ^ n.factorization 43).trans hd
  have h11n : 11 ∣ n := (by decide : Nat.Coprime 11 2).dvd_of_dvd_mul_left h11two
  have h11f : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11n, H.hn.2.ne'⟩
  have hepos := fact_pos h11f
  have hne : n.factorization 11 ≠ 1 := by
    intro he
    have hm := (basic_facts H).2.2.1 11 h11f (by decide) he
    norm_num at hm
  exact (H.hS 11).mpr ⟨by decide, by decide,
    ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization H.hn.2.ne').mpr (by omega)⟩

end Erdos1052FiveRepeatOrdinaryStructure

#print axioms Erdos1052FiveRepeatOrdinaryStructure.ordinary_facts
#print axioms Erdos1052FiveRepeatOrdinaryStructure.pair_successors_dvd
#print axioms Erdos1052FiveRepeatOrdinaryStructure.ordinary_source_unique
#print axioms Erdos1052FiveRepeatOrdinaryStructure.ban_seven
#print axioms Erdos1052FiveRepeatOrdinaryStructure.repeated_blocks_source
#print axioms Erdos1052FiveRepeatOrdinaryStructure.eleven_two_blocks_sixty_one
#print axioms Erdos1052FiveRepeatOrdinaryStructure.ordinary_forty_three_forces_eleven

/-! Accepted PR78127 W_b table with ordinary13-implied ban7. The contrary
ordinary43 exclusion affects only the finite root product via forbL=[43].
No181, exponent19 or blocked61 premise occurs. -/
namespace Erdos1052FiveRepeatNoOrdinary43
open Erdos1052FiveRepeatAllCore
open Erdos1052FiveRepeatNoOrdinary13 (Ordinary)

def keys_b : List ℕ := [7, 13, 31, 37, 43, 61, 67, 73, 103, 127, 151, 157, 163, 193, 211, 241, 271, 277, 283, 313, 331, 367, 373, 397, 421, 487, 541, 577, 607, 631, 733, 823, 967, 1087, 1291, 1471, 2143, 2503, 3181, 4831, 6277]

def w_b (p : ℕ) : ℚ :=
  match p with
  | 7 => 3111 / 2500
  | 13 => 21777 / 20000
  | 31 => 26287 / 25000
  | 37 => 104143 / 100000
  | 43 => 102509 / 100000
  | 61 => 50931 / 50000
  | 67 => 442 / 435
  | 73 => 1591 / 1569
  | 103 => 260351 / 257500
  | 127 => 832 / 825
  | 151 => 3147 / 3125
  | 157 => 7929467 / 7850000
  | 163 => 656 / 651
  | 193 => 100649 / 100000
  | 211 => 5313303 / 5275000
  | 241 => 100437 / 100000
  | 271 => 2176 / 2163
  | 277 => 3137 / 3125
  | 283 => 1349 / 1344
  | 313 => 100373 / 100000
  | 331 => 166 / 165
  | 367 => 100423 / 100000
  | 373 => 100289 / 100000
  | 397 => 2587 / 2580
  | 421 => 100251 / 100000
  | 487 => 100219 / 100000
  | 541 => 2168 / 2163
  | 577 => 289 / 288
  | 607 => 304 / 303
  | 631 => 25043 / 25000
  | 733 => 2003 / 2000
  | 823 => 20027 / 20000
  | 967 => 484 / 483
  | 1087 => 2040272 / 2038125
  | 1291 => 100091 / 100000
  | 1471 => 2760368 / 2758125
  | 2143 => 4020536 / 4018125
  | 2503 => 4695626 / 4693125
  | 3181 => 1591 / 1590
  | 4831 => 2416 / 2415
  | 6277 => 3139 / 3138
  | q => ((q : ℚ) + 1) / ((q : ℚ) - 1)

theorem w_b_default (p : ℕ) (h : p ∉ keys_b) : w_b p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  unfold w_b
  split <;> first | rfl | (exfalso; apply h; decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ok_tab_b : checkTable [] true false false 15000 keys_b w_b = true := by
  decide +kernel

def check (fixed : List ℕ) (lo : ℕ) (em : List ℕ) : Bool :=
  checkLeaf [] true false w_b [43] false false fixed lo em

theorem check_refutes {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S)
    (fixed : List ℕ) (rest : Finset ℕ) (lo : ℕ) (em : List ℕ)
    (hnd : fixed.Nodup) (hdisj : Disjoint fixed.toFinset rest)
    (hunion : fixed.toFinset ∪ rest = S) (hlo : ∀ r ∈ rest, lo ≤ r)
    (hc : check fixed lo em = true) : False := by
  obtain ⟨hS7, ha23, hsimp, hexp⟩ := basic_facts H
  have hforb : ∀ p ∈ Ordinary n S,
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ insert 3 S) →
      p ∉ ([43] : List ℕ) := by
    intro p hp _ heq
    have hp43 : p = 43 := List.mem_singleton.mp heq
    exact h43 (hp43 ▸ hp)
  exact refute_with_cert (by decide) w_b_default ok_tab_b H.hn H.h3 H.hn5 ha23
    hsimp H.hS hS7 H.hcard hexp (fun _ _ => by simp)
    (fun _ => Erdos1052FiveRepeatOrdinaryStructure.ban_seven H h7 h13)
    (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) hforb
    fixed rest lo em hnd hdisj hunion hlo hc

end Erdos1052FiveRepeatNoOrdinary43

#print axioms Erdos1052FiveRepeatNoOrdinary43.check_refutes

/-! Conditional W_b finite support composition. Ordinary13 supplies ban7;
the repeated support excludes7. Contrary ordinary43 absence removes only
root43 from the finite product. No exponent strengthening is assumed.
Credit: @DPS0340 PR78127 for the unchanged W_b table and forest bound.
Saved460-node trace plus one root cutoff; no global prime upper bound. -/
namespace Erdos1052FiveRepeatForceOrdinary43
open Erdos1052FiveRepeatPrefix
open Erdos1052FiveRepeatAllCore (Hyp)
open Erdos1052FiveRepeatNoOrdinary43 (check)
open Erdos1052FiveRepeatNoOrdinary13 (Ordinary)

private theorem cutoff {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) {fixed em : List ℕ} {lo : ℕ}
    (hnd : fixed.Nodup) (hc : check fixed lo em = true)
    (hs : Prefix S fixed lo) : False := by
  classical
  obtain ⟨hdisj, hunion, hlo⟩ := remainder hs
  exact Erdos1052FiveRepeatNoOrdinary43.check_refutes H h7 h13 h43
    fixed (S \ fixed.toFinset) lo em hnd hdisj hunion hlo hc

private def em0 : List ℕ := [1, 11, 17, 19, 23, 29, 121, 187, 209, 253, 289, 319, 323, 361, 391, 437, 493, 529, 551, 667, 841, 1331, 2057, 2299, 2783, 3179, 3509, 3553, 3971, 4301, 4807, 4913, 5423, 5491, 5819, 6061, 6137, 6647, 6859, 7337, 7429, 8303, 8381, 8993, 9251, 9367, 10051, 10469, 11339, 12167, 12673, 14297, 14641, 15341, 15979, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked0 : check [11, 17, 19, 23, 29] 30 em0 = true := by
  decide +kernel

private theorem dead0 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 23, 29] 30 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 23, 29]) (lo := 30) (em := em0) (by decide) checked0

private def em1 : List ℕ := [1, 11, 17, 19, 23, 31, 121, 187, 209, 253, 289, 323, 341, 361, 391, 437, 527, 529, 589, 713, 961, 1331, 2057, 2299, 2783, 3179, 3553, 3751, 3971, 4301, 4807, 4913, 5491, 5797, 5819, 6137, 6479, 6647, 6859, 7429, 7843, 8303, 8959, 8993, 10013, 10051, 10571, 11191, 12121, 12167, 13547, 14641, 16337, 16399, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked1 : check [11, 17, 19, 23, 31] 32 em1 = true := by
  decide +kernel

private theorem dead1 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 23, 31] 32 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 23, 31]) (lo := 32) (em := em1) (by decide) checked1

private def em2 : List ℕ := [1, 11, 17, 19, 23, 37, 121, 187, 209, 253, 289, 323, 361, 391, 407, 437, 529, 629, 703, 851, 1331, 1369, 2057, 2299, 2783, 3179, 3553, 3971, 4301, 4477, 4807, 4913, 5491, 5819, 6137, 6647, 6859, 6919, 7429, 7733, 8303, 8993, 9361, 10051, 10693, 11951, 12167, 13357, 14467, 14641, 15059, 16169, 19573]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked2 : check [11, 17, 19, 23, 37] 38 em2 = true := by
  decide +kernel

private theorem dead2 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 23, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 23, 37]) (lo := 38) (em := em2) (by decide) checked2

private def em3 : List ℕ := [1, 11, 17, 19, 23, 41, 121, 187, 209, 253, 289, 323, 361, 391, 437, 451, 529, 697, 779, 943, 1331, 1681, 2057, 2299, 2783, 3179, 3553, 3971, 4301, 4807, 4913, 4961, 5491, 5819, 6137, 6647, 6859, 7429, 7667, 8303, 8569, 8993, 10051, 10373, 11849, 12167, 13243, 14641, 14801, 16031, 17917, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked3 : check [11, 17, 19, 23, 41] 42 em3 = true := by
  decide +kernel

private theorem dead3 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 23, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 23, 41]) (lo := 42) (em := em3) (by decide) checked3

private def em4 : List ℕ := [1, 11, 17, 19, 23, 43, 121, 187, 209, 253, 289, 323, 361, 391, 437, 473, 529, 731, 817, 989, 1331, 1849, 2057, 2299, 2783, 3179, 3553, 3971, 4301, 4807, 4913, 5203, 5491, 5819, 6137, 6647, 6859, 7429, 8041, 8303, 8987, 8993, 10051, 10879, 12167, 12427, 13889, 14641, 15523, 16813, 18791]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked4 : check [11, 17, 19, 23, 43] 44 em4 = true := by
  decide +kernel

private theorem dead4 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 23, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 23, 43]) (lo := 44) (em := em4) (by decide) checked4

private def em5 : List ℕ := [1, 11, 17, 19, 23, 47, 121, 187, 209, 253, 289, 323, 361, 391, 437, 517, 529, 799, 893, 1081, 1331, 2057, 2209, 2299, 2783, 3179, 3553, 3971, 4301, 4807, 4913, 5491, 5687, 5819, 6137, 6647, 6859, 7429, 8303, 8789, 8993, 9823, 10051, 11891, 12167, 13583, 14641, 15181, 16967, 18377]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked5 : check [11, 17, 19, 23, 47] 48 em5 = true := by
  decide +kernel

private theorem dead5 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 23, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 23, 47]) (lo := 48) (em := em5) (by decide) checked5

private def em6 : List ℕ := [1, 11, 17, 19, 23, 53, 121, 187, 209, 253, 289, 323, 361, 391, 437, 529, 583, 901, 1007, 1219, 1331, 2057, 2299, 2783, 2809, 3179, 3553, 3971, 4301, 4807, 4913, 5491, 5819, 6137, 6413, 6647, 6859, 7429, 8303, 8993, 9911, 10051, 11077, 12167, 13409, 14641, 15317, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked6 : check [11, 17, 19, 23, 53] 54 em6 = true := by
  decide +kernel

private theorem dead6 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 23, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 23, 53]) (lo := 54) (em := em6) (by decide) checked6

private def em7 : List ℕ := [1, 11, 17, 19, 23, 59, 121, 187, 209, 253, 289, 323, 361, 391, 437, 529, 649, 1003, 1121, 1331, 1357, 2057, 2299, 2783, 3179, 3481, 3553, 3971, 4301, 4807, 4913, 5491, 5819, 6137, 6647, 6859, 7139, 7429, 8303, 8993, 10051, 11033, 12167, 12331, 14641, 14927, 17051, 19057]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked7 : check [11, 17, 19, 23, 59] 60 em7 = true := by
  decide +kernel

private theorem dead7 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 23, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 23, 59]) (lo := 60) (em := em7) (by decide) checked7

private def em8 : List ℕ := [1, 11, 17, 19, 23, 61, 121, 187, 209, 253, 289, 323, 361, 391, 437, 529, 671, 1037, 1159, 1331, 1403, 2057, 2299, 2783, 3179, 3553, 3721, 3971, 4301, 4807, 4913, 5491, 5819, 6137, 6647, 6859, 7381, 7429, 8303, 8993, 10051, 11407, 12167, 12749, 14641, 15433, 17629, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked8 : check [11, 17, 19, 23, 61] 62 em8 = true := by
  decide +kernel

private theorem dead8 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 23, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 23, 61]) (lo := 62) (em := em8) (by decide) checked8

private def em9 : List ℕ := [1, 11, 17, 19, 23, 67, 121, 187, 209, 253, 289, 323, 361, 391, 437, 529, 737, 1139, 1273, 1331, 1541, 2057, 2299, 2783, 3179, 3553, 3971, 4301, 4489, 4807, 4913, 5491, 5819, 6137, 6647, 6859, 7429, 8107, 8303, 8993, 10051, 12167, 12529, 14003, 14641, 16951, 19363]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked9 : check [11, 17, 19, 23, 67] 68 em9 = true := by
  decide +kernel

private theorem dead9 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 23, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 23, 67]) (lo := 68) (em := em9) (by decide) checked9

private def em10 : List ℕ := [1, 11, 17, 19, 23, 71, 121, 187, 209, 253, 289, 323, 361, 391, 437, 529, 781, 1207, 1331, 1349, 1633, 2057, 2299, 2783, 3179, 3553, 3971, 4301, 4807, 4913, 5041, 5491, 5819, 6137, 6647, 6859, 7429, 8303, 8591, 8993, 10051, 12167, 13277, 14641, 14839, 17963]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked10 : check [11, 17, 19, 23, 71] 72 em10 = true := by
  decide +kernel

private theorem dead10 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 23, 71] 72 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 23, 71]) (lo := 72) (em := em10) (by decide) checked10

private def em11 : List ℕ := [1, 11, 17, 19, 23, 73, 121, 187, 209, 253, 289, 323, 361, 391, 437, 529, 803, 1241, 1331, 1387, 1679, 2057, 2299, 2783, 3179, 3553, 3971, 4301, 4807, 4913, 5329, 5491, 5819, 6137, 6647, 6859, 7429, 8303, 8833, 8993, 10051, 12167, 13651, 14641, 15257, 18469]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked11 : check [11, 17, 19, 23, 73] 74 em11 = true := by
  decide +kernel

private theorem dead11 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 23, 73] 74 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 23, 73]) (lo := 74) (em := em11) (by decide) checked11

private def em12 : List ℕ := [1, 11, 17, 19, 23, 79, 121, 187, 209, 253, 289, 323, 361, 391, 437, 529, 869, 1331, 1343, 1501, 1817, 2057, 2299, 2783, 3179, 3553, 3971, 4301, 4807, 4913, 5491, 5819, 6137, 6241, 6647, 6859, 7429, 8303, 8993, 9559, 10051, 12167, 14641, 14773, 16511, 19987]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked12 : check [11, 17, 19, 23, 79] 80 em12 = true := by
  decide +kernel

private theorem dead12 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 23, 79] 80 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 23, 79]) (lo := 80) (em := em12) (by decide) checked12

private def em13 : List ℕ := [1, 11, 17, 19, 23, 83, 121, 187, 209, 253, 289, 323, 361, 391, 437, 529, 913, 1331, 1411, 1577, 1909, 2057, 2299, 2783, 3179, 3553, 3971, 4301, 4807, 4913, 5491, 5819, 6137, 6647, 6859, 6889, 7429, 8303, 8993, 10043, 10051, 12167, 14641, 15521, 17347]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked13 : check [11, 17, 19, 23, 83] 84 em13 = true := by
  decide +kernel

private theorem dead13 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 23, 83] 84 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 23, 83]) (lo := 84) (em := em13) (by decide) checked13

private def em14 : List ℕ := [1, 11, 17, 19, 23, 89, 121, 187, 209, 253, 289, 323, 361, 391, 437, 529, 979, 1331, 1513, 1691, 2047, 2057, 2299, 2783, 3179, 3553, 3971, 4301, 4807, 4913, 5491, 5819, 6137, 6647, 6859, 7429, 7921, 8303, 8993, 10051, 10769, 12167, 14641, 16643, 18601]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked14 : check [11, 17, 19, 23, 89] 90 em14 = true := by
  decide +kernel

private theorem dead14 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 23, 89] 90 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 23, 89]) (lo := 90) (em := em14) (by decide) checked14

private def em15 : List ℕ := [1, 11, 17, 19, 23, 97, 121, 187, 209, 253, 289, 323, 361, 391, 437, 529, 1067, 1331, 1649, 1843, 2057, 2231, 2299, 2783, 3179, 3553, 3971, 4301, 4807, 4913, 5491, 5819, 6137, 6647, 6859, 7429, 8303, 8993, 9409, 10051, 11737, 12167, 14641, 18139]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked15 : check [11, 17, 19, 23, 97] 98 em15 = true := by
  decide +kernel

private theorem dead15 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 23, 97] 98 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 23, 97]) (lo := 98) (em := em15) (by decide) checked15

private def em16 : List ℕ := [1, 11, 17, 19, 23, 121, 187, 209, 253, 289, 323, 361, 391, 437, 529, 1331, 2057, 2299, 2783, 3179, 3553, 3971, 4301, 4807, 4913, 5491, 5819, 6137, 6647, 6859, 7429, 8303, 8993, 10051, 12167, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked16 : check [11, 17, 19, 23] 99 em16 = true := by
  decide +kernel

private theorem dead16 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 23] 24 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 17, 19, 23]) (lo := 99) (em := em16) (by decide) checked16) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7 | hcase8 | hcase9 | hcase10 | hcase11 | hcase12 | hcase13 | hcase14 | hcase15
  · subst q
    exact dead0 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead1 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead2 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead3 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead4 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead5 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead6 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead7 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead8 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead9 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead10 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead11 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead12 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead13 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead14 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead15 H h7 h13 h43 hnot13 hprime hstate

private def em17 : List ℕ := [1, 11, 17, 19, 29, 31, 121, 187, 209, 289, 319, 323, 341, 361, 493, 527, 551, 589, 841, 899, 961, 1331, 2057, 2299, 3179, 3509, 3553, 3751, 3971, 4913, 5423, 5491, 5797, 6061, 6137, 6479, 6859, 8381, 8959, 9251, 9367, 9889, 10013, 10469, 10571, 11191, 14297, 14641, 15283, 15979, 16337, 17081, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked17 : check [11, 17, 19, 29, 31] 32 em17 = true := by
  decide +kernel

private theorem dead17 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 29, 31] 32 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 29, 31]) (lo := 32) (em := em17) (by decide) checked17

private def em18 : List ℕ := [1, 11, 17, 19, 29, 37, 121, 187, 209, 289, 319, 323, 361, 407, 493, 551, 629, 703, 841, 1073, 1331, 1369, 2057, 2299, 3179, 3509, 3553, 3971, 4477, 4913, 5423, 5491, 6061, 6137, 6859, 6919, 7733, 8381, 9251, 9367, 10469, 10693, 11803, 11951, 13357, 14297, 14641, 15059, 15979, 18241]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked18 : check [11, 17, 19, 29, 37] 38 em18 = true := by
  decide +kernel

private theorem dead18 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 29, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 29, 37]) (lo := 38) (em := em18) (by decide) checked18

private def em19 : List ℕ := [1, 11, 17, 19, 29, 41, 121, 187, 209, 289, 319, 323, 361, 451, 493, 551, 697, 779, 841, 1189, 1331, 1681, 2057, 2299, 3179, 3509, 3553, 3971, 4913, 4961, 5423, 5491, 6061, 6137, 6859, 7667, 8381, 8569, 9251, 9367, 10469, 11849, 13079, 13243, 14297, 14641, 14801, 15979, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked19 : check [11, 17, 19, 29, 41] 42 em19 = true := by
  decide +kernel

private theorem dead19 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 29, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 29, 41]) (lo := 42) (em := em19) (by decide) checked19

private def em20 : List ℕ := [1, 11, 17, 19, 29, 43, 121, 187, 209, 289, 319, 323, 361, 473, 493, 551, 731, 817, 841, 1247, 1331, 1849, 2057, 2299, 3179, 3509, 3553, 3971, 4913, 5203, 5423, 5491, 6061, 6137, 6859, 8041, 8381, 8987, 9251, 9367, 10469, 12427, 13717, 13889, 14297, 14641, 15523, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked20 : check [11, 17, 19, 29, 43] 44 em20 = true := by
  decide +kernel

private theorem dead20 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 29, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 29, 43]) (lo := 44) (em := em20) (by decide) checked20

private def em21 : List ℕ := [1, 11, 17, 19, 29, 47, 121, 187, 209, 289, 319, 323, 361, 493, 517, 551, 799, 841, 893, 1331, 1363, 2057, 2209, 2299, 3179, 3509, 3553, 3971, 4913, 5423, 5491, 5687, 6061, 6137, 6859, 8381, 8789, 9251, 9367, 9823, 10469, 13583, 14297, 14641, 14993, 15181, 15979, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked21 : check [11, 17, 19, 29, 47] 48 em21 = true := by
  decide +kernel

private theorem dead21 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 29, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 29, 47]) (lo := 48) (em := em21) (by decide) checked21

private def em22 : List ℕ := [1, 11, 17, 19, 29, 53, 121, 187, 209, 289, 319, 323, 361, 493, 551, 583, 841, 901, 1007, 1331, 1537, 2057, 2299, 2809, 3179, 3509, 3553, 3971, 4913, 5423, 5491, 6061, 6137, 6413, 6859, 8381, 9251, 9367, 9911, 10469, 11077, 14297, 14641, 15317, 15979, 16907, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked22 : check [11, 17, 19, 29, 53] 54 em22 = true := by
  decide +kernel

private theorem dead22 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 29, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 29, 53]) (lo := 54) (em := em22) (by decide) checked22

private def em23 : List ℕ := [1, 11, 17, 19, 29, 59, 121, 187, 209, 289, 319, 323, 361, 493, 551, 649, 841, 1003, 1121, 1331, 1711, 2057, 2299, 3179, 3481, 3509, 3553, 3971, 4913, 5423, 5491, 6061, 6137, 6859, 7139, 8381, 9251, 9367, 10469, 11033, 12331, 14297, 14641, 15979, 17051, 18821, 19057]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked23 : check [11, 17, 19, 29, 59] 60 em23 = true := by
  decide +kernel

private theorem dead23 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 29, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 29, 59]) (lo := 60) (em := em23) (by decide) checked23

private def em24 : List ℕ := [1, 11, 17, 19, 29, 61, 121, 187, 209, 289, 319, 323, 361, 493, 551, 671, 841, 1037, 1159, 1331, 1769, 2057, 2299, 3179, 3509, 3553, 3721, 3971, 4913, 5423, 5491, 6061, 6137, 6859, 7381, 8381, 9251, 9367, 10469, 11407, 12749, 14297, 14641, 15979, 17629, 19459, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked24 : check [11, 17, 19, 29, 61] 62 em24 = true := by
  decide +kernel

private theorem dead24 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 29, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 29, 61]) (lo := 62) (em := em24) (by decide) checked24

private def em25 : List ℕ := [1, 11, 17, 19, 29, 67, 121, 187, 209, 289, 319, 323, 361, 493, 551, 737, 841, 1139, 1273, 1331, 1943, 2057, 2299, 3179, 3509, 3553, 3971, 4489, 4913, 5423, 5491, 6061, 6137, 6859, 8107, 8381, 9251, 9367, 10469, 12529, 14003, 14297, 14641, 15979, 19363]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked25 : check [11, 17, 19, 29, 67] 68 em25 = true := by
  decide +kernel

private theorem dead25 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 29, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 29, 67]) (lo := 68) (em := em25) (by decide) checked25

private def em26 : List ℕ := [1, 11, 17, 19, 29, 71, 121, 187, 209, 289, 319, 323, 361, 493, 551, 781, 841, 1207, 1331, 1349, 2057, 2059, 2299, 3179, 3509, 3553, 3971, 4913, 5041, 5423, 5491, 6061, 6137, 6859, 8381, 8591, 9251, 9367, 10469, 13277, 14297, 14641, 14839, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked26 : check [11, 17, 19, 29, 71] 72 em26 = true := by
  decide +kernel

private theorem dead26 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 29, 71] 72 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 29, 71]) (lo := 72) (em := em26) (by decide) checked26

private def em27 : List ℕ := [1, 11, 17, 19, 29, 73, 121, 187, 209, 289, 319, 323, 361, 493, 551, 803, 841, 1241, 1331, 1387, 2057, 2117, 2299, 3179, 3509, 3553, 3971, 4913, 5329, 5423, 5491, 6061, 6137, 6859, 8381, 8833, 9251, 9367, 10469, 13651, 14297, 14641, 15257, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked27 : check [11, 17, 19, 29, 73] 74 em27 = true := by
  decide +kernel

private theorem dead27 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 29, 73] 74 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 29, 73]) (lo := 74) (em := em27) (by decide) checked27

private def em28 : List ℕ := [1, 11, 17, 19, 29, 79, 121, 187, 209, 289, 319, 323, 361, 493, 551, 841, 869, 1331, 1343, 1501, 2057, 2291, 2299, 3179, 3509, 3553, 3971, 4913, 5423, 5491, 6061, 6137, 6241, 6859, 8381, 9251, 9367, 9559, 10469, 14297, 14641, 14773, 15979, 16511]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked28 : check [11, 17, 19, 29, 79] 80 em28 = true := by
  decide +kernel

private theorem dead28 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 29, 79] 80 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 29, 79]) (lo := 80) (em := em28) (by decide) checked28

private def em29 : List ℕ := [1, 11, 17, 19, 29, 83, 121, 187, 209, 289, 319, 323, 361, 493, 551, 841, 913, 1331, 1411, 1577, 2057, 2299, 2407, 3179, 3509, 3553, 3971, 4913, 5423, 5491, 6061, 6137, 6859, 6889, 8381, 9251, 9367, 10043, 10469, 14297, 14641, 15521, 15979, 17347]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked29 : check [11, 17, 19, 29, 83] 84 em29 = true := by
  decide +kernel

private theorem dead29 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 29, 83] 84 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 29, 83]) (lo := 84) (em := em29) (by decide) checked29

private def em30 : List ℕ := [1, 11, 17, 19, 29, 89, 121, 187, 209, 289, 319, 323, 361, 493, 551, 841, 979, 1331, 1513, 1691, 2057, 2299, 2581, 3179, 3509, 3553, 3971, 4913, 5423, 5491, 6061, 6137, 6859, 7921, 8381, 9251, 9367, 10469, 10769, 14297, 14641, 15979, 16643, 18601]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked30 : check [11, 17, 19, 29, 89] 90 em30 = true := by
  decide +kernel

private theorem dead30 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 29, 89] 90 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 29, 89]) (lo := 90) (em := em30) (by decide) checked30

private def em31 : List ℕ := [1, 11, 17, 19, 29, 121, 187, 209, 289, 319, 323, 361, 493, 551, 841, 1331, 2057, 2299, 3179, 3509, 3553, 3971, 4913, 5423, 5491, 6061, 6137, 6859, 8381, 9251, 9367, 10469, 14297, 14641, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked31 : check [11, 17, 19, 29] 97 em31 = true := by
  decide +kernel

private theorem dead31 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 17, 19, 29]) (lo := 97) (em := em31) (by decide) checked31) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7 | hcase8 | hcase9 | hcase10 | hcase11 | hcase12 | hcase13
  · subst q
    exact dead17 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead18 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead19 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead20 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead21 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead22 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead23 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead24 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead25 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead26 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead27 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead28 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead29 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead30 H h7 h13 h43 hnot13 hprime hstate

private def em32 : List ℕ := [1, 11, 17, 19, 31, 121, 187, 209, 289, 323, 341, 361, 527, 589, 961, 1331, 2057, 2299, 3179, 3553, 3751, 3971, 4913, 5491, 5797, 6137, 6479, 6859, 8959, 10013, 10571, 11191, 14641, 16337, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked32 : check [11, 17, 19, 31] 33 em32 = true := by
  decide +kernel

private theorem dead32 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 31] 32 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 17, 19, 31]) (lo := 33) (em := em32) (by decide) checked32) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em33 : List ℕ := [1, 11, 17, 19, 37, 121, 187, 209, 289, 323, 361, 407, 629, 703, 1331, 1369, 2057, 2299, 3179, 3553, 3971, 4477, 4913, 5491, 6137, 6859, 6919, 7733, 10693, 11951, 13357, 14641, 15059]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked33 : check [11, 17, 19, 37] 38 em33 = true := by
  decide +kernel

private theorem dead33 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 37]) (lo := 38) (em := em33) (by decide) checked33

private def em34 : List ℕ := [1, 11, 17, 19, 41, 43, 121, 187, 209, 289, 323, 361, 451, 473, 697, 731, 779, 817, 1331, 1681, 1763, 1849, 2057, 2299, 3179, 3553, 3971, 4913, 4961, 5203, 5491, 6137, 6859, 7667, 8041, 8569, 8987, 11849, 12427, 13243, 13889, 14641, 14801, 15523, 18491, 19393]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked34 : check [11, 17, 19, 41, 43] 44 em34 = true := by
  decide +kernel

private theorem dead34 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 41, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 41, 43]) (lo := 44) (em := em34) (by decide) checked34

private def em35 : List ℕ := [1, 11, 17, 19, 41, 47, 121, 187, 209, 289, 323, 361, 451, 517, 697, 779, 799, 893, 1331, 1681, 1927, 2057, 2209, 2299, 3179, 3553, 3971, 4913, 4961, 5491, 5687, 6137, 6859, 7667, 8569, 8789, 9823, 11849, 13243, 13583, 14641, 14801, 15181, 16967, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked35 : check [11, 17, 19, 41, 47] 48 em35 = true := by
  decide +kernel

private theorem dead35 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 41, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 41, 47]) (lo := 48) (em := em35) (by decide) checked35

private def em36 : List ℕ := [1, 11, 17, 19, 41, 53, 121, 187, 209, 289, 323, 361, 451, 583, 697, 779, 901, 1007, 1331, 1681, 2057, 2173, 2299, 2809, 3179, 3553, 3971, 4913, 4961, 5491, 6137, 6413, 6859, 7667, 8569, 9911, 11077, 11849, 13243, 14641, 14801, 15317, 17119, 18491, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked36 : check [11, 17, 19, 41, 53] 54 em36 = true := by
  decide +kernel

private theorem dead36 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 41, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 41, 53]) (lo := 54) (em := em36) (by decide) checked36

private def em37 : List ℕ := [1, 11, 17, 19, 41, 59, 121, 187, 209, 289, 323, 361, 451, 649, 697, 779, 1003, 1121, 1331, 1681, 2057, 2299, 2419, 3179, 3481, 3553, 3971, 4913, 4961, 5491, 6137, 6859, 7139, 7667, 8569, 11033, 11849, 12331, 13243, 14641, 14801, 17051, 18491, 19057]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked37 : check [11, 17, 19, 41, 59] 60 em37 = true := by
  decide +kernel

private theorem dead37 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 41, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 41, 59]) (lo := 60) (em := em37) (by decide) checked37

private def em38 : List ℕ := [1, 11, 17, 19, 41, 61, 121, 187, 209, 289, 323, 361, 451, 671, 697, 779, 1037, 1159, 1331, 1681, 2057, 2299, 2501, 3179, 3553, 3721, 3971, 4913, 4961, 5491, 6137, 6859, 7381, 7667, 8569, 11407, 11849, 12749, 13243, 14641, 14801, 17629, 18491, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked38 : check [11, 17, 19, 41, 61] 62 em38 = true := by
  decide +kernel

private theorem dead38 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 41, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 41, 61]) (lo := 62) (em := em38) (by decide) checked38

private def em39 : List ℕ := [1, 11, 17, 19, 41, 67, 121, 187, 209, 289, 323, 361, 451, 697, 737, 779, 1139, 1273, 1331, 1681, 2057, 2299, 2747, 3179, 3553, 3971, 4489, 4913, 4961, 5491, 6137, 6859, 7667, 8107, 8569, 11849, 12529, 13243, 14003, 14641, 14801, 18491, 19363]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked39 : check [11, 17, 19, 41, 67] 68 em39 = true := by
  decide +kernel

private theorem dead39 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 41, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 41, 67]) (lo := 68) (em := em39) (by decide) checked39

private def em40 : List ℕ := [1, 11, 17, 19, 41, 71, 121, 187, 209, 289, 323, 361, 451, 697, 779, 781, 1207, 1331, 1349, 1681, 2057, 2299, 2911, 3179, 3553, 3971, 4913, 4961, 5041, 5491, 6137, 6859, 7667, 8569, 8591, 11849, 13243, 13277, 14641, 14801, 14839, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked40 : check [11, 17, 19, 41, 71] 72 em40 = true := by
  decide +kernel

private theorem dead40 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 41, 71] 72 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 41, 71]) (lo := 72) (em := em40) (by decide) checked40

private def em41 : List ℕ := [1, 11, 17, 19, 41, 73, 121, 187, 209, 289, 323, 361, 451, 697, 779, 803, 1241, 1331, 1387, 1681, 2057, 2299, 2993, 3179, 3553, 3971, 4913, 4961, 5329, 5491, 6137, 6859, 7667, 8569, 8833, 11849, 13243, 13651, 14641, 14801, 15257, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked41 : check [11, 17, 19, 41, 73] 74 em41 = true := by
  decide +kernel

private theorem dead41 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 41, 73] 74 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 41, 73]) (lo := 74) (em := em41) (by decide) checked41

private def em42 : List ℕ := [1, 11, 17, 19, 41, 79, 121, 187, 209, 289, 323, 361, 451, 697, 779, 869, 1331, 1343, 1501, 1681, 2057, 2299, 3179, 3239, 3553, 3971, 4913, 4961, 5491, 6137, 6241, 6859, 7667, 8569, 9559, 11849, 13243, 14641, 14773, 14801, 16511, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked42 : check [11, 17, 19, 41, 79] 80 em42 = true := by
  decide +kernel

private theorem dead42 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 41, 79] 80 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 41, 79]) (lo := 80) (em := em42) (by decide) checked42

private def em43 : List ℕ := [1, 11, 17, 19, 41, 83, 121, 187, 209, 289, 323, 361, 451, 697, 779, 913, 1331, 1411, 1577, 1681, 2057, 2299, 3179, 3403, 3553, 3971, 4913, 4961, 5491, 6137, 6859, 6889, 7667, 8569, 10043, 11849, 13243, 14641, 14801, 15521, 17347, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked43 : check [11, 17, 19, 41, 83] 84 em43 = true := by
  decide +kernel

private theorem dead43 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 41, 83] 84 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 41, 83]) (lo := 84) (em := em43) (by decide) checked43

private def em44 : List ℕ := [1, 11, 17, 19, 41, 89, 121, 187, 209, 289, 323, 361, 451, 697, 779, 979, 1331, 1513, 1681, 1691, 2057, 2299, 3179, 3553, 3649, 3971, 4913, 4961, 5491, 6137, 6859, 7667, 7921, 8569, 10769, 11849, 13243, 14641, 14801, 16643, 18491, 18601]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked44 : check [11, 17, 19, 41, 89] 90 em44 = true := by
  decide +kernel

private theorem dead44 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 41, 89] 90 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 41, 89]) (lo := 90) (em := em44) (by decide) checked44

private def em45 : List ℕ := [1, 11, 17, 19, 41, 97, 121, 187, 209, 289, 323, 361, 451, 697, 779, 1067, 1331, 1649, 1681, 1843, 2057, 2299, 3179, 3553, 3971, 3977, 4913, 4961, 5491, 6137, 6859, 7667, 8569, 9409, 11737, 11849, 13243, 14641, 14801, 18139, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked45 : check [11, 17, 19, 41, 97] 98 em45 = true := by
  decide +kernel

private theorem dead45 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 41, 97] 98 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 41, 97]) (lo := 98) (em := em45) (by decide) checked45

private def em46 : List ℕ := [1, 11, 17, 19, 41, 101, 121, 187, 209, 289, 323, 361, 451, 697, 779, 1111, 1331, 1681, 1717, 1919, 2057, 2299, 3179, 3553, 3971, 4141, 4913, 4961, 5491, 6137, 6859, 7667, 8569, 10201, 11849, 12221, 13243, 14641, 14801, 18491, 18887]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked46 : check [11, 17, 19, 41, 101] 102 em46 = true := by
  decide +kernel

private theorem dead46 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 41, 101] 102 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 41, 101]) (lo := 102) (em := em46) (by decide) checked46

private def em47 : List ℕ := [1, 11, 17, 19, 41, 103, 121, 187, 209, 289, 323, 361, 451, 697, 779, 1133, 1331, 1681, 1751, 1957, 2057, 2299, 3179, 3553, 3971, 4223, 4913, 4961, 5491, 6137, 6859, 7667, 8569, 10609, 11849, 12463, 13243, 14641, 14801, 18491, 19261]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked47 : check [11, 17, 19, 41, 103] 104 em47 = true := by
  decide +kernel

private theorem dead47 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 41, 103] 104 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 41, 103]) (lo := 104) (em := em47) (by decide) checked47

private def em48 : List ℕ := [1, 11, 17, 19, 41, 107, 121, 187, 209, 289, 323, 361, 451, 697, 779, 1177, 1331, 1681, 1819, 2033, 2057, 2299, 3179, 3553, 3971, 4387, 4913, 4961, 5491, 6137, 6859, 7667, 8569, 11449, 11849, 12947, 13243, 14641, 14801, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked48 : check [11, 17, 19, 41, 107] 108 em48 = true := by
  decide +kernel

private theorem dead48 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 41, 107] 108 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 41, 107]) (lo := 108) (em := em48) (by decide) checked48

private def em49 : List ℕ := [1, 11, 17, 19, 41, 121, 187, 209, 289, 323, 361, 451, 697, 779, 1331, 1681, 2057, 2299, 3179, 3553, 3971, 4913, 4961, 5491, 6137, 6859, 7667, 8569, 11849, 13243, 14641, 14801, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked49 : check [11, 17, 19, 41] 109 em49 = true := by
  decide +kernel

private theorem dead49 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 41] 42 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 17, 19, 41]) (lo := 109) (em := em49) (by decide) checked49) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7 | hcase8 | hcase9 | hcase10 | hcase11 | hcase12 | hcase13 | hcase14
  · subst q
    exact dead34 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead35 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead36 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead37 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead38 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead39 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead40 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead41 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead42 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead43 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead44 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead45 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead46 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead47 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead48 H h7 h13 h43 hnot13 hprime hstate

private def em50 : List ℕ := [1, 11, 17, 19, 43, 47, 121, 187, 209, 289, 323, 361, 473, 517, 731, 799, 817, 893, 1331, 1849, 2021, 2057, 2209, 2299, 3179, 3553, 3971, 4913, 5203, 5491, 5687, 6137, 6859, 8041, 8789, 8987, 9823, 12427, 13583, 13889, 14641, 15181, 15523, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked50 : check [11, 17, 19, 43, 47] 48 em50 = true := by
  decide +kernel

private theorem dead50 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 43, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 43, 47]) (lo := 48) (em := em50) (by decide) checked50

private def em51 : List ℕ := [1, 11, 17, 19, 43, 53, 121, 187, 209, 289, 323, 361, 473, 583, 731, 817, 901, 1007, 1331, 1849, 2057, 2279, 2299, 2809, 3179, 3553, 3971, 4913, 5203, 5491, 6137, 6413, 6859, 8041, 8987, 9911, 11077, 12427, 13889, 14641, 15317, 15523, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked51 : check [11, 17, 19, 43, 53] 54 em51 = true := by
  decide +kernel

private theorem dead51 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 43, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 43, 53]) (lo := 54) (em := em51) (by decide) checked51

private def em52 : List ℕ := [1, 11, 17, 19, 43, 59, 121, 187, 209, 289, 323, 361, 473, 649, 731, 817, 1003, 1121, 1331, 1849, 2057, 2299, 2537, 3179, 3481, 3553, 3971, 4913, 5203, 5491, 6137, 6859, 7139, 8041, 8987, 11033, 12331, 12427, 13889, 14641, 15523, 17051, 19057]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked52 : check [11, 17, 19, 43, 59] 60 em52 = true := by
  decide +kernel

private theorem dead52 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 43, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 43, 59]) (lo := 60) (em := em52) (by decide) checked52

private def em53 : List ℕ := [1, 11, 17, 19, 43, 61, 121, 187, 209, 289, 323, 361, 473, 671, 731, 817, 1037, 1159, 1331, 1849, 2057, 2299, 2623, 3179, 3553, 3721, 3971, 4913, 5203, 5491, 6137, 6859, 7381, 8041, 8987, 11407, 12427, 12749, 13889, 14641, 15523, 17629, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked53 : check [11, 17, 19, 43, 61] 62 em53 = true := by
  decide +kernel

private theorem dead53 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 43, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 43, 61]) (lo := 62) (em := em53) (by decide) checked53

private def em54 : List ℕ := [1, 11, 17, 19, 43, 67, 121, 187, 209, 289, 323, 361, 473, 731, 737, 817, 1139, 1273, 1331, 1849, 2057, 2299, 2881, 3179, 3553, 3971, 4489, 4913, 5203, 5491, 6137, 6859, 8041, 8107, 8987, 12427, 12529, 13889, 14003, 14641, 15523, 19363]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked54 : check [11, 17, 19, 43, 67] 68 em54 = true := by
  decide +kernel

private theorem dead54 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 43, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 43, 67]) (lo := 68) (em := em54) (by decide) checked54

private def em55 : List ℕ := [1, 11, 17, 19, 43, 121, 187, 209, 289, 323, 361, 473, 731, 817, 1331, 1849, 2057, 2299, 3179, 3553, 3971, 4913, 5203, 5491, 6137, 6859, 8041, 8987, 12427, 13889, 14641, 15523]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked55 : check [11, 17, 19, 43] 70 em55 = true := by
  decide +kernel

private theorem dead55 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 43] 44 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 17, 19, 43]) (lo := 70) (em := em55) (by decide) checked55) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([47, 53, 59, 61, 67] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4
  · subst q
    exact dead50 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead51 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead52 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead53 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead54 H h7 h13 h43 hnot13 hprime hstate

private def em56 : List ℕ := [1, 11, 17, 19, 47, 53, 121, 187, 209, 289, 323, 361, 517, 583, 799, 893, 901, 1007, 1331, 2057, 2209, 2299, 2491, 2809, 3179, 3553, 3971, 4913, 5491, 5687, 6137, 6413, 6859, 8789, 9823, 9911, 11077, 13583, 14641, 15181, 15317, 16967, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked56 : check [11, 17, 19, 47, 53] 54 em56 = true := by
  decide +kernel

private theorem dead56 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 47, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 47, 53]) (lo := 54) (em := em56) (by decide) checked56

private def em57 : List ℕ := [1, 11, 17, 19, 47, 59, 121, 187, 209, 289, 323, 361, 517, 649, 799, 893, 1003, 1121, 1331, 2057, 2209, 2299, 2773, 3179, 3481, 3553, 3971, 4913, 5491, 5687, 6137, 6859, 7139, 8789, 9823, 11033, 12331, 13583, 14641, 15181, 16967, 17051, 19057]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked57 : check [11, 17, 19, 47, 59] 60 em57 = true := by
  decide +kernel

private theorem dead57 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 47, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 47, 59]) (lo := 60) (em := em57) (by decide) checked57

private def em58 : List ℕ := [1, 11, 17, 19, 47, 61, 121, 187, 209, 289, 323, 361, 517, 671, 799, 893, 1037, 1159, 1331, 2057, 2209, 2299, 2867, 3179, 3553, 3721, 3971, 4913, 5491, 5687, 6137, 6859, 7381, 8789, 9823, 11407, 12749, 13583, 14641, 15181, 16967, 17629, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked58 : check [11, 17, 19, 47, 61] 62 em58 = true := by
  decide +kernel

private theorem dead58 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 47, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 47, 61]) (lo := 62) (em := em58) (by decide) checked58

private def em59 : List ℕ := [1, 11, 17, 19, 47, 67, 121, 187, 209, 289, 323, 361, 517, 737, 799, 893, 1139, 1273, 1331, 2057, 2209, 2299, 3149, 3179, 3553, 3971, 4489, 4913, 5491, 5687, 6137, 6859, 8107, 8789, 9823, 12529, 13583, 14003, 14641, 15181, 16967, 19363]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked59 : check [11, 17, 19, 47, 67] 68 em59 = true := by
  decide +kernel

private theorem dead59 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 47, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 47, 67]) (lo := 68) (em := em59) (by decide) checked59

private def em60 : List ℕ := [1, 11, 17, 19, 47, 71, 121, 187, 209, 289, 323, 361, 517, 781, 799, 893, 1207, 1331, 1349, 2057, 2209, 2299, 3179, 3337, 3553, 3971, 4913, 5041, 5491, 5687, 6137, 6859, 8591, 8789, 9823, 13277, 13583, 14641, 14839, 15181, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked60 : check [11, 17, 19, 47, 71] 72 em60 = true := by
  decide +kernel

private theorem dead60 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 47, 71] 72 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 47, 71]) (lo := 72) (em := em60) (by decide) checked60

private def em61 : List ℕ := [1, 11, 17, 19, 47, 73, 121, 187, 209, 289, 323, 361, 517, 799, 803, 893, 1241, 1331, 1387, 2057, 2209, 2299, 3179, 3431, 3553, 3971, 4913, 5329, 5491, 5687, 6137, 6859, 8789, 8833, 9823, 13583, 13651, 14641, 15181, 15257, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked61 : check [11, 17, 19, 47, 73] 74 em61 = true := by
  decide +kernel

private theorem dead61 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 47, 73] 74 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 47, 73]) (lo := 74) (em := em61) (by decide) checked61

private def em62 : List ℕ := [1, 11, 17, 19, 47, 79, 121, 187, 209, 289, 323, 361, 517, 799, 869, 893, 1331, 1343, 1501, 2057, 2209, 2299, 3179, 3553, 3713, 3971, 4913, 5491, 5687, 6137, 6241, 6859, 8789, 9559, 9823, 13583, 14641, 14773, 15181, 16511, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked62 : check [11, 17, 19, 47, 79] 80 em62 = true := by
  decide +kernel

private theorem dead62 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 47, 79] 80 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 47, 79]) (lo := 80) (em := em62) (by decide) checked62

private def em63 : List ℕ := [1, 11, 17, 19, 47, 83, 121, 187, 209, 289, 323, 361, 517, 799, 893, 913, 1331, 1411, 1577, 2057, 2209, 2299, 3179, 3553, 3901, 3971, 4913, 5491, 5687, 6137, 6859, 6889, 8789, 9823, 10043, 13583, 14641, 15181, 15521, 16967, 17347]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked63 : check [11, 17, 19, 47, 83] 84 em63 = true := by
  decide +kernel

private theorem dead63 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 47, 83] 84 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 47, 83]) (lo := 84) (em := em63) (by decide) checked63

private def em64 : List ℕ := [1, 11, 17, 19, 47, 121, 187, 209, 289, 323, 361, 517, 799, 893, 1331, 2057, 2209, 2299, 3179, 3553, 3971, 4913, 5491, 5687, 6137, 6859, 8789, 9823, 13583, 14641, 15181, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked64 : check [11, 17, 19, 47] 89 em64 = true := by
  decide +kernel

private theorem dead64 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 47] 48 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 17, 19, 47]) (lo := 89) (em := em64) (by decide) checked64) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([53, 59, 61, 67, 71, 73, 79, 83] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7
  · subst q
    exact dead56 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead57 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead58 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead59 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead60 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead61 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead62 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead63 H h7 h13 h43 hnot13 hprime hstate

private def em65 : List ℕ := [1, 11, 17, 19, 53, 59, 121, 187, 209, 289, 323, 361, 583, 649, 901, 1003, 1007, 1121, 1331, 2057, 2299, 2809, 3127, 3179, 3481, 3553, 3971, 4913, 5491, 6137, 6413, 6859, 7139, 9911, 11033, 11077, 12331, 14641, 15317, 17051, 17119, 19057, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked65 : check [11, 17, 19, 53, 59] 60 em65 = true := by
  decide +kernel

private theorem dead65 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 53, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 53, 59]) (lo := 60) (em := em65) (by decide) checked65

private def em66 : List ℕ := [1, 11, 17, 19, 53, 61, 121, 187, 209, 289, 323, 361, 583, 671, 901, 1007, 1037, 1159, 1331, 2057, 2299, 2809, 3179, 3233, 3553, 3721, 3971, 4913, 5491, 6137, 6413, 6859, 7381, 9911, 11077, 11407, 12749, 14641, 15317, 17119, 17629, 19133, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked66 : check [11, 17, 19, 53, 61] 62 em66 = true := by
  decide +kernel

private theorem dead66 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 53, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 53, 61]) (lo := 62) (em := em66) (by decide) checked66

private def em67 : List ℕ := [1, 11, 17, 19, 53, 67, 121, 187, 209, 289, 323, 361, 583, 737, 901, 1007, 1139, 1273, 1331, 2057, 2299, 2809, 3179, 3551, 3553, 3971, 4489, 4913, 5491, 6137, 6413, 6859, 8107, 9911, 11077, 12529, 14003, 14641, 15317, 17119, 19133, 19363]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked67 : check [11, 17, 19, 53, 67] 68 em67 = true := by
  decide +kernel

private theorem dead67 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 53, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 53, 67]) (lo := 68) (em := em67) (by decide) checked67

private def em68 : List ℕ := [1, 11, 17, 19, 53, 71, 121, 187, 209, 289, 323, 361, 583, 781, 901, 1007, 1207, 1331, 1349, 2057, 2299, 2809, 3179, 3553, 3763, 3971, 4913, 5041, 5491, 6137, 6413, 6859, 8591, 9911, 11077, 13277, 14641, 14839, 15317, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked68 : check [11, 17, 19, 53, 71] 72 em68 = true := by
  decide +kernel

private theorem dead68 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 53, 71] 72 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 53, 71]) (lo := 72) (em := em68) (by decide) checked68

private def em69 : List ℕ := [1, 11, 17, 19, 53, 73, 121, 187, 209, 289, 323, 361, 583, 803, 901, 1007, 1241, 1331, 1387, 2057, 2299, 2809, 3179, 3553, 3869, 3971, 4913, 5329, 5491, 6137, 6413, 6859, 8833, 9911, 11077, 13651, 14641, 15257, 15317, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked69 : check [11, 17, 19, 53, 73] 74 em69 = true := by
  decide +kernel

private theorem dead69 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 53, 73] 74 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 53, 73]) (lo := 74) (em := em69) (by decide) checked69

private def em70 : List ℕ := [1, 11, 17, 19, 53, 79, 121, 187, 209, 289, 323, 361, 583, 869, 901, 1007, 1331, 1343, 1501, 2057, 2299, 2809, 3179, 3553, 3971, 4187, 4913, 5491, 6137, 6241, 6413, 6859, 9559, 9911, 11077, 14641, 14773, 15317, 16511, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked70 : check [11, 17, 19, 53, 79] 80 em70 = true := by
  decide +kernel

private theorem dead70 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 53, 79] 80 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 53, 79]) (lo := 80) (em := em70) (by decide) checked70

private def em71 : List ℕ := [1, 11, 17, 19, 53, 83, 121, 187, 209, 289, 323, 361, 583, 901, 913, 1007, 1331, 1411, 1577, 2057, 2299, 2809, 3179, 3553, 3971, 4399, 4913, 5491, 6137, 6413, 6859, 6889, 9911, 10043, 11077, 14641, 15317, 15521, 17119, 17347, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked71 : check [11, 17, 19, 53, 83] 84 em71 = true := by
  decide +kernel

private theorem dead71 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 53, 83] 84 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 53, 83]) (lo := 84) (em := em71) (by decide) checked71

private def em72 : List ℕ := [1, 11, 17, 19, 53, 89, 121, 187, 209, 289, 323, 361, 583, 901, 979, 1007, 1331, 1513, 1691, 2057, 2299, 2809, 3179, 3553, 3971, 4717, 4913, 5491, 6137, 6413, 6859, 7921, 9911, 10769, 11077, 14641, 15317, 16643, 17119, 18601, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked72 : check [11, 17, 19, 53, 89] 90 em72 = true := by
  decide +kernel

private theorem dead72 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 53, 89] 90 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 53, 89]) (lo := 90) (em := em72) (by decide) checked72

private def em73 : List ℕ := [1, 11, 17, 19, 53, 97, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1067, 1331, 1649, 1843, 2057, 2299, 2809, 3179, 3553, 3971, 4913, 5141, 5491, 6137, 6413, 6859, 9409, 9911, 11077, 11737, 14641, 15317, 17119, 18139, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked73 : check [11, 17, 19, 53, 97] 98 em73 = true := by
  decide +kernel

private theorem dead73 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 53, 97] 98 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 53, 97]) (lo := 98) (em := em73) (by decide) checked73

private def em74 : List ℕ := [1, 11, 17, 19, 53, 101, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1111, 1331, 1717, 1919, 2057, 2299, 2809, 3179, 3553, 3971, 4913, 5353, 5491, 6137, 6413, 6859, 9911, 10201, 11077, 12221, 14641, 15317, 17119, 18887, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked74 : check [11, 17, 19, 53, 101] 102 em74 = true := by
  decide +kernel

private theorem dead74 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 53, 101] 102 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 53, 101]) (lo := 102) (em := em74) (by decide) checked74

private def em75 : List ℕ := [1, 11, 17, 19, 53, 103, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1133, 1331, 1751, 1957, 2057, 2299, 2809, 3179, 3553, 3971, 4913, 5459, 5491, 6137, 6413, 6859, 9911, 10609, 11077, 12463, 14641, 15317, 17119, 19133, 19261]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked75 : check [11, 17, 19, 53, 103] 104 em75 = true := by
  decide +kernel

private theorem dead75 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 53, 103] 104 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 53, 103]) (lo := 104) (em := em75) (by decide) checked75

private def em76 : List ℕ := [1, 11, 17, 19, 53, 107, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1177, 1331, 1819, 2033, 2057, 2299, 2809, 3179, 3553, 3971, 4913, 5491, 5671, 6137, 6413, 6859, 9911, 11077, 11449, 12947, 14641, 15317, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked76 : check [11, 17, 19, 53, 107] 108 em76 = true := by
  decide +kernel

private theorem dead76 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 53, 107] 108 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 53, 107]) (lo := 108) (em := em76) (by decide) checked76

private def em77 : List ℕ := [1, 11, 17, 19, 53, 109, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1199, 1331, 1853, 2057, 2071, 2299, 2809, 3179, 3553, 3971, 4913, 5491, 5777, 6137, 6413, 6859, 9911, 11077, 11881, 13189, 14641, 15317, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked77 : check [11, 17, 19, 53, 109] 110 em77 = true := by
  decide +kernel

private theorem dead77 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 53, 109] 110 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 53, 109]) (lo := 110) (em := em77) (by decide) checked77

private def em78 : List ℕ := [1, 11, 17, 19, 53, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1331, 2057, 2299, 2809, 3179, 3553, 3971, 4913, 5491, 6137, 6413, 6859, 9911, 11077, 14641, 15317, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked78 : check [11, 17, 19, 53] 113 em78 = true := by
  decide +kernel

private theorem dead78 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 53] 54 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 17, 19, 53]) (lo := 113) (em := em78) (by decide) checked78) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7 | hcase8 | hcase9 | hcase10 | hcase11 | hcase12
  · subst q
    exact dead65 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead66 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead67 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead68 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead69 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead70 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead71 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead72 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead73 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead74 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead75 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead76 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead77 H h7 h13 h43 hnot13 hprime hstate

private def em79 : List ℕ := [1, 11, 17, 19, 59, 61, 121, 187, 209, 289, 323, 361, 649, 671, 1003, 1037, 1121, 1159, 1331, 2057, 2299, 3179, 3481, 3553, 3599, 3721, 3971, 4913, 5491, 6137, 6859, 7139, 7381, 11033, 11407, 12331, 12749, 14641, 17051, 17629, 19057, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked79 : check [11, 17, 19, 59, 61] 62 em79 = true := by
  decide +kernel

private theorem dead79 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 59, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 59, 61]) (lo := 62) (em := em79) (by decide) checked79

private def em80 : List ℕ := [1, 11, 17, 19, 59, 67, 121, 187, 209, 289, 323, 361, 649, 737, 1003, 1121, 1139, 1273, 1331, 2057, 2299, 3179, 3481, 3553, 3953, 3971, 4489, 4913, 5491, 6137, 6859, 7139, 8107, 11033, 12331, 12529, 14003, 14641, 17051, 19057, 19363]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked80 : check [11, 17, 19, 59, 67] 68 em80 = true := by
  decide +kernel

private theorem dead80 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 59, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 59, 67]) (lo := 68) (em := em80) (by decide) checked80

private def em81 : List ℕ := [1, 11, 17, 19, 59, 71, 121, 187, 209, 289, 323, 361, 649, 781, 1003, 1121, 1207, 1331, 1349, 2057, 2299, 3179, 3481, 3553, 3971, 4189, 4913, 5041, 5491, 6137, 6859, 7139, 8591, 11033, 12331, 13277, 14641, 14839, 17051, 19057]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked81 : check [11, 17, 19, 59, 71] 72 em81 = true := by
  decide +kernel

private theorem dead81 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 59, 71] 72 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 59, 71]) (lo := 72) (em := em81) (by decide) checked81

private def em82 : List ℕ := [1, 11, 17, 19, 59, 73, 121, 187, 209, 289, 323, 361, 649, 803, 1003, 1121, 1241, 1331, 1387, 2057, 2299, 3179, 3481, 3553, 3971, 4307, 4913, 5329, 5491, 6137, 6859, 7139, 8833, 11033, 12331, 13651, 14641, 15257, 17051, 19057]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked82 : check [11, 17, 19, 59, 73] 74 em82 = true := by
  decide +kernel

private theorem dead82 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 59, 73] 74 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 59, 73]) (lo := 74) (em := em82) (by decide) checked82

private def em83 : List ℕ := [1, 11, 17, 19, 59, 121, 187, 209, 289, 323, 361, 649, 1003, 1121, 1331, 2057, 2299, 3179, 3481, 3553, 3971, 4913, 5491, 6137, 6859, 7139, 11033, 12331, 14641, 17051, 19057]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked83 : check [11, 17, 19, 59] 74 em83 = true := by
  decide +kernel

private theorem dead83 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 59] 60 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 17, 19, 59]) (lo := 74) (em := em83) (by decide) checked83) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([61, 67, 71, 73] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3
  · subst q
    exact dead79 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead80 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead81 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead82 H h7 h13 h43 hnot13 hprime hstate

private def em84 : List ℕ := [1, 11, 17, 19, 61, 67, 121, 187, 209, 289, 323, 361, 671, 737, 1037, 1139, 1159, 1273, 1331, 2057, 2299, 3179, 3553, 3721, 3971, 4087, 4489, 4913, 5491, 6137, 6859, 7381, 8107, 11407, 12529, 12749, 14003, 14641, 17629, 19363, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked84 : check [11, 17, 19, 61, 67] 68 em84 = true := by
  decide +kernel

private theorem dead84 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 61, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 61, 67]) (lo := 68) (em := em84) (by decide) checked84

private def em85 : List ℕ := [1, 11, 17, 19, 61, 71, 121, 187, 209, 289, 323, 361, 671, 781, 1037, 1159, 1207, 1331, 1349, 2057, 2299, 3179, 3553, 3721, 3971, 4331, 4913, 5041, 5491, 6137, 6859, 7381, 8591, 11407, 12749, 13277, 14641, 14839, 17629, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked85 : check [11, 17, 19, 61, 71] 72 em85 = true := by
  decide +kernel

private theorem dead85 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 61, 71] 72 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 61, 71]) (lo := 72) (em := em85) (by decide) checked85

private def em86 : List ℕ := [1, 11, 17, 19, 61, 73, 121, 187, 209, 289, 323, 361, 671, 803, 1037, 1159, 1241, 1331, 1387, 2057, 2299, 3179, 3553, 3721, 3971, 4453, 4913, 5329, 5491, 6137, 6859, 7381, 8833, 11407, 12749, 13651, 14641, 15257, 17629, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked86 : check [11, 17, 19, 61, 73] 74 em86 = true := by
  decide +kernel

private theorem dead86 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 61, 73] 74 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 61, 73]) (lo := 74) (em := em86) (by decide) checked86

private def em87 : List ℕ := [1, 11, 17, 19, 61, 79, 121, 187, 209, 289, 323, 361, 671, 869, 1037, 1159, 1331, 1343, 1501, 2057, 2299, 3179, 3553, 3721, 3971, 4819, 4913, 5491, 6137, 6241, 6859, 7381, 9559, 11407, 12749, 14641, 14773, 16511, 17629, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked87 : check [11, 17, 19, 61, 79] 80 em87 = true := by
  decide +kernel

private theorem dead87 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 61, 79] 80 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 61, 79]) (lo := 80) (em := em87) (by decide) checked87

private def em88 : List ℕ := [1, 11, 17, 19, 61, 121, 187, 209, 289, 323, 361, 671, 1037, 1159, 1331, 2057, 2299, 3179, 3553, 3721, 3971, 4913, 5491, 6137, 6859, 7381, 11407, 12749, 14641, 17629, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked88 : check [11, 17, 19, 61] 80 em88 = true := by
  decide +kernel

private theorem dead88 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 61] 62 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 17, 19, 61]) (lo := 80) (em := em88) (by decide) checked88) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([67, 71, 73, 79] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3
  · subst q
    exact dead84 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead85 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead86 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead87 H h7 h13 h43 hnot13 hprime hstate

private def em89 : List ℕ := [1, 11, 17, 19, 67, 121, 187, 209, 289, 323, 361, 737, 1139, 1273, 1331, 2057, 2299, 3179, 3553, 3971, 4489, 4913, 5491, 6137, 6859, 8107, 12529, 14003, 14641, 19363]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked89 : check [11, 17, 19, 67] 68 em89 = true := by
  decide +kernel

private theorem dead89 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 67]) (lo := 68) (em := em89) (by decide) checked89

private def em90 : List ℕ := [1, 11, 17, 19, 71, 73, 121, 187, 209, 289, 323, 361, 781, 803, 1207, 1241, 1331, 1349, 1387, 2057, 2299, 3179, 3553, 3971, 4913, 5041, 5183, 5329, 5491, 6137, 6859, 8591, 8833, 13277, 13651, 14641, 14839, 15257]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked90 : check [11, 17, 19, 71, 73] 74 em90 = true := by
  decide +kernel

private theorem dead90 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 71, 73] 74 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 71, 73]) (lo := 74) (em := em90) (by decide) checked90

private def em91 : List ℕ := [1, 11, 17, 19, 71, 121, 187, 209, 289, 323, 361, 781, 1207, 1331, 1349, 2057, 2299, 3179, 3553, 3971, 4913, 5041, 5491, 6137, 6859, 8591, 13277, 14641, 14839]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked91 : check [11, 17, 19, 71] 79 em91 = true := by
  decide +kernel

private theorem dead91 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 71] 72 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 17, 19, 71]) (lo := 79) (em := em91) (by decide) checked91) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([73] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead90 H h7 h13 h43 hnot13 hprime hstate

private def em92 : List ℕ := [1, 11, 17, 19, 73, 121, 187, 209, 289, 323, 361, 803, 1241, 1331, 1387, 2057, 2299, 3179, 3553, 3971, 4913, 5329, 5491, 6137, 6859, 8833, 13651, 14641, 15257]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked92 : check [11, 17, 19, 73] 74 em92 = true := by
  decide +kernel

private theorem dead92 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 73] 74 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 73]) (lo := 74) (em := em92) (by decide) checked92

private def em93 : List ℕ := [1, 11, 17, 19, 79, 83, 121, 187, 209, 289, 323, 361, 869, 913, 1331, 1343, 1411, 1501, 1577, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6557, 6859, 6889, 9559, 10043, 14641, 14773, 15521, 16511, 17347]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked93 : check [11, 17, 19, 79, 83] 84 em93 = true := by
  decide +kernel

private theorem dead93 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 79, 83] 84 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 79, 83]) (lo := 84) (em := em93) (by decide) checked93

private def em94 : List ℕ := [1, 11, 17, 19, 79, 89, 121, 187, 209, 289, 323, 361, 869, 979, 1331, 1343, 1501, 1513, 1691, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 7031, 7921, 9559, 10769, 14641, 14773, 16511, 16643, 18601]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked94 : check [11, 17, 19, 79, 89] 90 em94 = true := by
  decide +kernel

private theorem dead94 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 79, 89] 90 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 79, 89]) (lo := 90) (em := em94) (by decide) checked94

private def em95 : List ℕ := [1, 11, 17, 19, 79, 97, 121, 187, 209, 289, 323, 361, 869, 1067, 1331, 1343, 1501, 1649, 1843, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 7663, 9409, 9559, 11737, 14641, 14773, 16511, 18139]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked95 : check [11, 17, 19, 79, 97] 98 em95 = true := by
  decide +kernel

private theorem dead95 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 79, 97] 98 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 79, 97]) (lo := 98) (em := em95) (by decide) checked95

private def em96 : List ℕ := [1, 11, 17, 19, 79, 101, 121, 187, 209, 289, 323, 361, 869, 1111, 1331, 1343, 1501, 1717, 1919, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 7979, 9559, 10201, 12221, 14641, 14773, 16511, 18887]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked96 : check [11, 17, 19, 79, 101] 102 em96 = true := by
  decide +kernel

private theorem dead96 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 79, 101] 102 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 79, 101]) (lo := 102) (em := em96) (by decide) checked96

private def em97 : List ℕ := [1, 11, 17, 19, 79, 103, 121, 187, 209, 289, 323, 361, 869, 1133, 1331, 1343, 1501, 1751, 1957, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 8137, 9559, 10609, 12463, 14641, 14773, 16511, 19261]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked97 : check [11, 17, 19, 79, 103] 104 em97 = true := by
  decide +kernel

private theorem dead97 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 79, 103] 104 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 79, 103]) (lo := 104) (em := em97) (by decide) checked97

private def em98 : List ℕ := [1, 11, 17, 19, 79, 107, 121, 187, 209, 289, 323, 361, 869, 1177, 1331, 1343, 1501, 1819, 2033, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 8453, 9559, 11449, 12947, 14641, 14773, 16511]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked98 : check [11, 17, 19, 79, 107] 108 em98 = true := by
  decide +kernel

private theorem dead98 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 79, 107] 108 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 79, 107]) (lo := 108) (em := em98) (by decide) checked98

private def em99 : List ℕ := [1, 11, 17, 19, 79, 109, 121, 187, 209, 289, 323, 361, 869, 1199, 1331, 1343, 1501, 1853, 2057, 2071, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 8611, 9559, 11881, 13189, 14641, 14773, 16511]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked99 : check [11, 17, 19, 79, 109] 110 em99 = true := by
  decide +kernel

private theorem dead99 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 79, 109] 110 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 79, 109]) (lo := 110) (em := em99) (by decide) checked99

private def em100 : List ℕ := [1, 11, 17, 19, 79, 113, 121, 187, 209, 289, 323, 361, 869, 1243, 1331, 1343, 1501, 1921, 2057, 2147, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 8927, 9559, 12769, 13673, 14641, 14773, 16511]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked100 : check [11, 17, 19, 79, 113] 114 em100 = true := by
  decide +kernel

private theorem dead100 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 79, 113] 114 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 79, 113]) (lo := 114) (em := em100) (by decide) checked100

private def em101 : List ℕ := [1, 11, 17, 19, 79, 121, 127, 187, 209, 289, 323, 361, 869, 1331, 1343, 1397, 1501, 2057, 2159, 2299, 2413, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 9559, 10033, 14641, 14773, 15367, 16129, 16511]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked101 : check [11, 17, 19, 79, 127] 128 em101 = true := by
  decide +kernel

private theorem dead101 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 79, 127] 128 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 79, 127]) (lo := 128) (em := em101) (by decide) checked101

private def em102 : List ℕ := [1, 11, 17, 19, 79, 121, 131, 187, 209, 289, 323, 361, 869, 1331, 1343, 1441, 1501, 2057, 2227, 2299, 2489, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 9559, 10349, 14641, 14773, 15851, 16511, 17161]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked102 : check [11, 17, 19, 79, 131] 132 em102 = true := by
  decide +kernel

private theorem dead102 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 79, 131] 132 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 79, 131]) (lo := 132) (em := em102) (by decide) checked102

private def em103 : List ℕ := [1, 11, 17, 19, 79, 121, 137, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1507, 2057, 2299, 2329, 2603, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 9559, 10823, 14641, 14773, 16511, 16577, 18769]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked103 : check [11, 17, 19, 79, 137] 138 em103 = true := by
  decide +kernel

private theorem dead103 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 79, 137] 138 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 79, 137]) (lo := 138) (em := em103) (by decide) checked103

private def em104 : List ℕ := [1, 11, 17, 19, 79, 121, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 9559, 14641, 14773, 16511]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked104 : check [11, 17, 19, 79] 139 em104 = true := by
  decide +kernel

private theorem dead104 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 79] 80 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 17, 19, 79]) (lo := 139) (em := em104) (by decide) checked104) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7 | hcase8 | hcase9 | hcase10
  · subst q
    exact dead93 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead94 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead95 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead96 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead97 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead98 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead99 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead100 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead101 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead102 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead103 H h7 h13 h43 hnot13 hprime hstate

private def em105 : List ℕ := [1, 11, 17, 19, 83, 89, 121, 187, 209, 289, 323, 361, 913, 979, 1331, 1411, 1513, 1577, 1691, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6859, 6889, 7387, 7921, 10043, 10769, 14641, 15521, 16643, 17347, 18601]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked105 : check [11, 17, 19, 83, 89] 90 em105 = true := by
  decide +kernel

private theorem dead105 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 83, 89] 90 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 83, 89]) (lo := 90) (em := em105) (by decide) checked105

private def em106 : List ℕ := [1, 11, 17, 19, 83, 121, 187, 209, 289, 323, 361, 913, 1331, 1411, 1577, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6859, 6889, 10043, 14641, 15521, 17347]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked106 : check [11, 17, 19, 83] 95 em106 = true := by
  decide +kernel

private theorem dead106 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 83] 84 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 17, 19, 83]) (lo := 95) (em := em106) (by decide) checked106) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([89] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead105 H h7 h13 h43 hnot13 hprime hstate

private def em107 : List ℕ := [1, 11, 17, 19, 89, 121, 187, 209, 289, 323, 361, 979, 1331, 1513, 1691, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6859, 7921, 10769, 14641, 16643, 18601]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked107 : check [11, 17, 19, 89] 90 em107 = true := by
  decide +kernel

private theorem dead107 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 89] 90 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 89]) (lo := 90) (em := em107) (by decide) checked107

private def em108 : List ℕ := [1, 11, 17, 19, 97, 121, 187, 209, 289, 323, 361, 1067, 1331, 1649, 1843, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6859, 9409, 11737, 14641, 18139]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked108 : check [11, 17, 19, 97] 98 em108 = true := by
  decide +kernel

private theorem dead108 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 97] 98 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 97]) (lo := 98) (em := em108) (by decide) checked108

private def em109 : List ℕ := [1, 11, 17, 19, 101, 121, 187, 209, 289, 323, 361, 1111, 1331, 1717, 1919, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6859, 10201, 12221, 14641, 18887]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked109 : check [11, 17, 19, 101] 102 em109 = true := by
  decide +kernel

private theorem dead109 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 101] 102 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 101]) (lo := 102) (em := em109) (by decide) checked109

private def em110 : List ℕ := [1, 11, 17, 19, 103, 121, 187, 209, 289, 323, 361, 1133, 1331, 1751, 1957, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6859, 10609, 12463, 14641, 19261]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked110 : check [11, 17, 19, 103] 104 em110 = true := by
  decide +kernel

private theorem dead110 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 103] 104 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 103]) (lo := 104) (em := em110) (by decide) checked110

private def em111 : List ℕ := [1, 11, 17, 19, 107, 121, 187, 209, 289, 323, 361, 1177, 1331, 1819, 2033, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6859, 11449, 12947, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked111 : check [11, 17, 19, 107] 108 em111 = true := by
  decide +kernel

private theorem dead111 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 107] 108 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 107]) (lo := 108) (em := em111) (by decide) checked111

private def em112 : List ℕ := [1, 11, 17, 19, 109, 121, 187, 209, 289, 323, 361, 1199, 1331, 1853, 2057, 2071, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6859, 11881, 13189, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked112 : check [11, 17, 19, 109] 110 em112 = true := by
  decide +kernel

private theorem dead112 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 109] 110 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 109]) (lo := 110) (em := em112) (by decide) checked112

private def em113 : List ℕ := [1, 11, 17, 19, 113, 121, 187, 209, 289, 323, 361, 1243, 1331, 1921, 2057, 2147, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6859, 12769, 13673, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked113 : check [11, 17, 19, 113] 114 em113 = true := by
  decide +kernel

private theorem dead113 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 113] 114 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 19, 113]) (lo := 114) (em := em113) (by decide) checked113

private def em114 : List ℕ := [1, 11, 17, 19, 121, 187, 209, 289, 323, 361, 1331, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6859, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked114 : check [11, 17, 19] 127 em114 = true := by
  decide +kernel

private theorem dead114 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19] 20 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 17, 19]) (lo := 127) (em := em114) (by decide) checked114) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7 | hcase8 | hcase9 | hcase10 | hcase11 | hcase12 | hcase13 | hcase14 | hcase15 | hcase16 | hcase17 | hcase18 | hcase19 | hcase20 | hcase21
  · subst q
    exact dead16 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead31 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead32 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead33 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead49 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead55 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead64 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead78 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead83 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead88 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead89 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead91 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead92 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead104 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead106 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead107 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead108 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead109 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead110 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead111 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead112 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead113 H h7 h13 h43 hnot13 hprime hstate

private def em115 : List ℕ := [1, 11, 17, 23, 29, 121, 187, 253, 289, 319, 391, 493, 529, 667, 841, 1331, 2057, 2783, 3179, 3509, 4301, 4913, 5423, 5819, 6647, 7337, 8381, 8993, 9251, 11339, 12167, 14297, 14641, 15341, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked115 : check [11, 17, 23, 29] 30 em115 = true := by
  decide +kernel

private theorem dead115 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 23, 29] 30 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 23, 29]) (lo := 30) (em := em115) (by decide) checked115

private def em116 : List ℕ := [1, 11, 17, 23, 31, 121, 187, 253, 289, 341, 391, 527, 529, 713, 961, 1331, 2057, 2783, 3179, 3751, 4301, 4913, 5797, 5819, 6647, 7843, 8959, 8993, 10571, 12121, 12167, 14641, 16337, 16399]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked116 : check [11, 17, 23, 31] 32 em116 = true := by
  decide +kernel

private theorem dead116 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 23, 31] 32 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 23, 31]) (lo := 32) (em := em116) (by decide) checked116

private def em117 : List ℕ := [1, 11, 17, 23, 37, 121, 187, 253, 289, 391, 407, 529, 629, 851, 1331, 1369, 2057, 2783, 3179, 4301, 4477, 4913, 5819, 6647, 6919, 8993, 9361, 10693, 12167, 14467, 14641, 15059, 19573]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked117 : check [11, 17, 23, 37] 38 em117 = true := by
  decide +kernel

private theorem dead117 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 23, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 23, 37]) (lo := 38) (em := em117) (by decide) checked117

private def em118 : List ℕ := [1, 11, 17, 23, 41, 121, 187, 253, 289, 391, 451, 529, 697, 943, 1331, 1681, 2057, 2783, 3179, 4301, 4913, 4961, 5819, 6647, 7667, 8993, 10373, 11849, 12167, 14641, 16031, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked118 : check [11, 17, 23, 41] 42 em118 = true := by
  decide +kernel

private theorem dead118 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 23, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 23, 41]) (lo := 42) (em := em118) (by decide) checked118

private def em119 : List ℕ := [1, 11, 17, 23, 43, 121, 187, 253, 289, 391, 473, 529, 731, 989, 1331, 1849, 2057, 2783, 3179, 4301, 4913, 5203, 5819, 6647, 8041, 8993, 10879, 12167, 12427, 14641, 16813]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked119 : check [11, 17, 23, 43] 44 em119 = true := by
  decide +kernel

private theorem dead119 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 23, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 23, 43]) (lo := 44) (em := em119) (by decide) checked119

private def em120 : List ℕ := [1, 11, 17, 23, 121, 187, 253, 289, 391, 529, 1331, 2057, 2783, 3179, 4301, 4913, 5819, 6647, 8993, 12167, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked120 : check [11, 17, 23] 44 em120 = true := by
  decide +kernel

private theorem dead120 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 23] 24 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 17, 23]) (lo := 44) (em := em120) (by decide) checked120) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([29, 31, 37, 41, 43] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4
  · subst q
    exact dead115 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead116 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead117 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead118 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead119 H h7 h13 h43 hnot13 hprime hstate

private def em121 : List ℕ := [1, 11, 17, 29, 31, 121, 187, 289, 319, 341, 493, 527, 841, 899, 961, 1331, 2057, 3179, 3509, 3751, 4913, 5423, 5797, 8381, 8959, 9251, 9889, 10571, 14297, 14641, 15283, 16337]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked121 : check [11, 17, 29, 31] 32 em121 = true := by
  decide +kernel

private theorem dead121 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 29, 31] 32 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 29, 31]) (lo := 32) (em := em121) (by decide) checked121

private def em122 : List ℕ := [1, 11, 17, 29, 37, 121, 187, 289, 319, 407, 493, 629, 841, 1073, 1331, 1369, 2057, 3179, 3509, 4477, 4913, 5423, 6919, 8381, 9251, 10693, 11803, 14297, 14641, 15059, 18241]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked122 : check [11, 17, 29, 37] 38 em122 = true := by
  decide +kernel

private theorem dead122 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 29, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 29, 37]) (lo := 38) (em := em122) (by decide) checked122

private def em123 : List ℕ := [1, 11, 17, 29, 41, 121, 187, 289, 319, 451, 493, 697, 841, 1189, 1331, 1681, 2057, 3179, 3509, 4913, 4961, 5423, 7667, 8381, 9251, 11849, 13079, 14297, 14641, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked123 : check [11, 17, 29, 41] 42 em123 = true := by
  decide +kernel

private theorem dead123 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 29, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 29, 41]) (lo := 42) (em := em123) (by decide) checked123

private def em124 : List ℕ := [1, 11, 17, 29, 43, 121, 187, 289, 319, 473, 493, 731, 841, 1247, 1331, 1849, 2057, 3179, 3509, 4913, 5203, 5423, 8041, 8381, 9251, 12427, 13717, 14297, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked124 : check [11, 17, 29, 43] 44 em124 = true := by
  decide +kernel

private theorem dead124 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 29, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 29, 43]) (lo := 44) (em := em124) (by decide) checked124

private def em125 : List ℕ := [1, 11, 17, 29, 121, 187, 289, 319, 493, 841, 1331, 2057, 3179, 3509, 4913, 5423, 8381, 9251, 14297, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked125 : check [11, 17, 29] 44 em125 = true := by
  decide +kernel

private theorem dead125 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 17, 29]) (lo := 44) (em := em125) (by decide) checked125) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([31, 37, 41, 43] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3
  · subst q
    exact dead121 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead122 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead123 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead124 H h7 h13 h43 hnot13 hprime hstate

private def em126 : List ℕ := [1, 11, 17, 31, 121, 187, 289, 341, 527, 961, 1331, 2057, 3179, 3751, 4913, 5797, 8959, 10571, 14641, 16337]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked126 : check [11, 17, 31] 32 em126 = true := by
  decide +kernel

private theorem dead126 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 31] 32 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 31]) (lo := 32) (em := em126) (by decide) checked126

private def em127 : List ℕ := [1, 11, 17, 37, 41, 121, 187, 289, 407, 451, 629, 697, 1331, 1369, 1517, 1681, 2057, 3179, 4477, 4913, 4961, 6919, 7667, 10693, 11849, 14641, 15059, 16687, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked127 : check [11, 17, 37, 41] 42 em127 = true := by
  decide +kernel

private theorem dead127 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 37, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 37, 41]) (lo := 42) (em := em127) (by decide) checked127

private def em128 : List ℕ := [1, 11, 17, 37, 43, 121, 187, 289, 407, 473, 629, 731, 1331, 1369, 1591, 1849, 2057, 3179, 4477, 4913, 5203, 6919, 8041, 10693, 12427, 14641, 15059, 17501]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked128 : check [11, 17, 37, 43] 44 em128 = true := by
  decide +kernel

private theorem dead128 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 37, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 37, 43]) (lo := 44) (em := em128) (by decide) checked128

private def em129 : List ℕ := [1, 11, 17, 37, 47, 121, 187, 289, 407, 517, 629, 799, 1331, 1369, 1739, 2057, 2209, 3179, 4477, 4913, 5687, 6919, 8789, 10693, 13583, 14641, 15059, 19129]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked129 : check [11, 17, 37, 47] 48 em129 = true := by
  decide +kernel

private theorem dead129 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 37, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 37, 47]) (lo := 48) (em := em129) (by decide) checked129

private def em130 : List ℕ := [1, 11, 17, 37, 121, 187, 289, 407, 629, 1331, 1369, 2057, 3179, 4477, 4913, 6919, 10693, 14641, 15059]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked130 : check [11, 17, 37] 49 em130 = true := by
  decide +kernel

private theorem dead130 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 37] 38 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 17, 37]) (lo := 49) (em := em130) (by decide) checked130) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([41, 43, 47] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2
  · subst q
    exact dead127 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead128 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead129 H h7 h13 h43 hnot13 hprime hstate

private def em131 : List ℕ := [1, 11, 17, 41, 43, 121, 187, 289, 451, 473, 697, 731, 1331, 1681, 1763, 1849, 2057, 3179, 4913, 4961, 5203, 7667, 8041, 11849, 12427, 14641, 18491, 19393]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked131 : check [11, 17, 41, 43] 44 em131 = true := by
  decide +kernel

private theorem dead131 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 41, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 41, 43]) (lo := 44) (em := em131) (by decide) checked131

private def em132 : List ℕ := [1, 11, 17, 41, 121, 187, 289, 451, 697, 1331, 1681, 2057, 3179, 4913, 4961, 7667, 11849, 14641, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked132 : check [11, 17, 41] 45 em132 = true := by
  decide +kernel

private theorem dead132 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 41] 42 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 17, 41]) (lo := 45) (em := em132) (by decide) checked132) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([43] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead131 H h7 h13 h43 hnot13 hprime hstate

private def em133 : List ℕ := [1, 11, 17, 43, 121, 187, 289, 473, 731, 1331, 1849, 2057, 3179, 4913, 5203, 8041, 12427, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked133 : check [11, 17, 43] 44 em133 = true := by
  decide +kernel

private theorem dead133 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 43]) (lo := 44) (em := em133) (by decide) checked133

private def em134 : List ℕ := [1, 11, 17, 47, 121, 187, 289, 517, 799, 1331, 2057, 2209, 3179, 4913, 5687, 8789, 13583, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked134 : check [11, 17, 47] 48 em134 = true := by
  decide +kernel

private theorem dead134 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 47]) (lo := 48) (em := em134) (by decide) checked134

private def em135 : List ℕ := [1, 11, 17, 53, 121, 187, 289, 583, 901, 1331, 2057, 2809, 3179, 4913, 6413, 9911, 14641, 15317]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked135 : check [11, 17, 53] 54 em135 = true := by
  decide +kernel

private theorem dead135 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 17, 53]) (lo := 54) (em := em135) (by decide) checked135

private def em136 : List ℕ := [1, 11, 17, 121, 187, 289, 1331, 2057, 3179, 4913, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked136 : check [11, 17] 58 em136 = true := by
  decide +kernel

private theorem dead136 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17] 18 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 17]) (lo := 58) (em := em136) (by decide) checked136) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([19, 23, 29, 31, 37, 41, 43, 47, 53] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7 | hcase8
  · subst q
    exact dead114 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead120 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead125 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead126 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead130 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead132 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead133 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead134 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead135 H h7 h13 h43 hnot13 hprime hstate

private def em137 : List ℕ := [1, 11, 19, 23, 29, 31, 121, 209, 253, 319, 341, 361, 437, 529, 551, 589, 667, 713, 841, 899, 961, 1331, 2299, 2783, 3509, 3751, 3971, 4807, 5819, 6061, 6479, 6859, 7337, 7843, 8303, 9251, 9889, 10051, 10469, 10571, 11191, 12167, 12673, 13547, 14641, 15341, 15979, 16399, 17081, 18259, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked137 : check [11, 19, 23, 29, 31] 32 em137 = true := by
  decide +kernel

private theorem dead137 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 23, 29, 31] 32 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 23, 29, 31]) (lo := 32) (em := em137) (by decide) checked137

private def em138 : List ℕ := [1, 11, 19, 23, 29, 37, 121, 209, 253, 319, 361, 407, 437, 529, 551, 667, 703, 841, 851, 1073, 1331, 1369, 2299, 2783, 3509, 3971, 4477, 4807, 5819, 6061, 6859, 7337, 7733, 8303, 9251, 9361, 10051, 10469, 11803, 12167, 12673, 13357, 14641, 15059, 15341, 15979, 16169, 19343, 19573]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked138 : check [11, 19, 23, 29, 37] 38 em138 = true := by
  decide +kernel

private theorem dead138 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 23, 29, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 23, 29, 37]) (lo := 38) (em := em138) (by decide) checked138

private def em139 : List ℕ := [1, 11, 19, 23, 29, 121, 209, 253, 319, 361, 437, 529, 551, 667, 841, 1331, 2299, 2783, 3509, 3971, 4807, 5819, 6061, 6859, 7337, 8303, 9251, 10051, 10469, 12167, 12673, 14641, 15341, 15979, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked139 : check [11, 19, 23, 29] 41 em139 = true := by
  decide +kernel

private theorem dead139 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 23, 29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 19, 23, 29]) (lo := 41) (em := em139) (by decide) checked139) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([31, 37] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1
  · subst q
    exact dead137 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead138 H h7 h13 h43 hnot13 hprime hstate

private def em140 : List ℕ := [1, 11, 19, 23, 31, 121, 209, 253, 341, 361, 437, 529, 589, 713, 961, 1331, 2299, 2783, 3751, 3971, 4807, 5819, 6479, 6859, 7843, 8303, 10051, 10571, 11191, 12167, 13547, 14641, 16399, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked140 : check [11, 19, 23, 31] 32 em140 = true := by
  decide +kernel

private theorem dead140 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 23, 31] 32 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 23, 31]) (lo := 32) (em := em140) (by decide) checked140

private def em141 : List ℕ := [1, 11, 19, 23, 37, 121, 209, 253, 361, 407, 437, 529, 703, 851, 1331, 1369, 2299, 2783, 3971, 4477, 4807, 5819, 6859, 7733, 8303, 9361, 10051, 12167, 13357, 14641, 15059, 16169, 19573]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked141 : check [11, 19, 23, 37] 38 em141 = true := by
  decide +kernel

private theorem dead141 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 23, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 23, 37]) (lo := 38) (em := em141) (by decide) checked141

private def em142 : List ℕ := [1, 11, 19, 23, 41, 121, 209, 253, 361, 437, 451, 529, 779, 943, 1331, 1681, 2299, 2783, 3971, 4807, 4961, 5819, 6859, 8303, 8569, 10051, 10373, 12167, 14641, 14801, 17917, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked142 : check [11, 19, 23, 41] 43 em142 = true := by
  decide +kernel

private theorem dead142 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 23, 41] 42 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 19, 23, 41]) (lo := 43) (em := em142) (by decide) checked142) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em143 : List ℕ := [1, 11, 19, 23, 43, 121, 209, 253, 361, 437, 473, 529, 817, 989, 1331, 1849, 2299, 2783, 3971, 4807, 5203, 5819, 6859, 8303, 8987, 10051, 10879, 12167, 14641, 15523, 18791]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked143 : check [11, 19, 23, 43] 44 em143 = true := by
  decide +kernel

private theorem dead143 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 23, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 23, 43]) (lo := 44) (em := em143) (by decide) checked143

private def em144 : List ℕ := [1, 11, 19, 23, 47, 121, 209, 253, 361, 437, 517, 529, 893, 1081, 1331, 2209, 2299, 2783, 3971, 4807, 5687, 5819, 6859, 8303, 9823, 10051, 11891, 12167, 14641, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked144 : check [11, 19, 23, 47] 48 em144 = true := by
  decide +kernel

private theorem dead144 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 23, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 23, 47]) (lo := 48) (em := em144) (by decide) checked144

private def em145 : List ℕ := [1, 11, 19, 23, 53, 121, 209, 253, 361, 437, 529, 583, 1007, 1219, 1331, 2299, 2783, 2809, 3971, 4807, 5819, 6413, 6859, 8303, 10051, 11077, 12167, 13409, 14641, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked145 : check [11, 19, 23, 53] 54 em145 = true := by
  decide +kernel

private theorem dead145 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 23, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 23, 53]) (lo := 54) (em := em145) (by decide) checked145

private def em146 : List ℕ := [1, 11, 19, 23, 59, 121, 209, 253, 361, 437, 529, 649, 1121, 1331, 1357, 2299, 2783, 3481, 3971, 4807, 5819, 6859, 7139, 8303, 10051, 12167, 12331, 14641, 14927]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked146 : check [11, 19, 23, 59] 60 em146 = true := by
  decide +kernel

private theorem dead146 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 23, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 23, 59]) (lo := 60) (em := em146) (by decide) checked146

private def em147 : List ℕ := [1, 11, 19, 23, 61, 121, 209, 253, 361, 437, 529, 671, 1159, 1331, 1403, 2299, 2783, 3721, 3971, 4807, 5819, 6859, 7381, 8303, 10051, 12167, 12749, 14641, 15433]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked147 : check [11, 19, 23, 61] 62 em147 = true := by
  decide +kernel

private theorem dead147 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 23, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 23, 61]) (lo := 62) (em := em147) (by decide) checked147

private def em148 : List ℕ := [1, 11, 19, 23, 121, 209, 253, 361, 437, 529, 1331, 2299, 2783, 3971, 4807, 5819, 6859, 8303, 10051, 12167, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked148 : check [11, 19, 23] 66 em148 = true := by
  decide +kernel

private theorem dead148 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 23] 24 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 19, 23]) (lo := 66) (em := em148) (by decide) checked148) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([29, 31, 37, 41, 43, 47, 53, 59, 61] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7 | hcase8
  · subst q
    exact dead139 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead140 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead141 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead142 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead143 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead144 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead145 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead146 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead147 H h7 h13 h43 hnot13 hprime hstate

private def em149 : List ℕ := [1, 11, 19, 29, 31, 121, 209, 319, 341, 361, 551, 589, 841, 899, 961, 1331, 2299, 3509, 3751, 3971, 6061, 6479, 6859, 9251, 9889, 10469, 10571, 11191, 14641, 15979, 17081, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked149 : check [11, 19, 29, 31] 32 em149 = true := by
  decide +kernel

private theorem dead149 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 29, 31] 32 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 29, 31]) (lo := 32) (em := em149) (by decide) checked149

private def em150 : List ℕ := [1, 11, 19, 29, 37, 121, 209, 319, 361, 407, 551, 703, 841, 1073, 1331, 1369, 2299, 3509, 3971, 4477, 6061, 6859, 7733, 9251, 10469, 11803, 13357, 14641, 15059, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked150 : check [11, 19, 29, 37] 38 em150 = true := by
  decide +kernel

private theorem dead150 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 29, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 29, 37]) (lo := 38) (em := em150) (by decide) checked150

private def em151 : List ℕ := [1, 11, 19, 29, 41, 121, 209, 319, 361, 451, 551, 779, 841, 1189, 1331, 1681, 2299, 3509, 3971, 4961, 6061, 6859, 8569, 9251, 10469, 13079, 14641, 14801, 15979, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked151 : check [11, 19, 29, 41] 43 em151 = true := by
  decide +kernel

private theorem dead151 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 29, 41] 42 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 19, 29, 41]) (lo := 43) (em := em151) (by decide) checked151) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em152 : List ℕ := [1, 11, 19, 29, 43, 121, 209, 319, 361, 473, 551, 817, 841, 1247, 1331, 1849, 2299, 3509, 3971, 5203, 6061, 6859, 8987, 9251, 10469, 13717, 14641, 15523, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked152 : check [11, 19, 29, 43] 44 em152 = true := by
  decide +kernel

private theorem dead152 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 29, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 29, 43]) (lo := 44) (em := em152) (by decide) checked152

private def em153 : List ℕ := [1, 11, 19, 29, 47, 121, 209, 319, 361, 517, 551, 841, 893, 1331, 1363, 2209, 2299, 3509, 3971, 5687, 6061, 6859, 9251, 9823, 10469, 14641, 14993, 15979, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked153 : check [11, 19, 29, 47] 48 em153 = true := by
  decide +kernel

private theorem dead153 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 29, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 29, 47]) (lo := 48) (em := em153) (by decide) checked153

private def em154 : List ℕ := [1, 11, 19, 29, 53, 121, 209, 319, 361, 551, 583, 841, 1007, 1331, 1537, 2299, 2809, 3509, 3971, 6061, 6413, 6859, 9251, 10469, 11077, 14641, 15979, 16907, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked154 : check [11, 19, 29, 53] 54 em154 = true := by
  decide +kernel

private theorem dead154 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 29, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 29, 53]) (lo := 54) (em := em154) (by decide) checked154

private def em155 : List ℕ := [1, 11, 19, 29, 59, 121, 209, 319, 361, 551, 649, 841, 1121, 1331, 1711, 2299, 3481, 3509, 3971, 6061, 6859, 7139, 9251, 10469, 12331, 14641, 15979, 18821]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked155 : check [11, 19, 29, 59] 60 em155 = true := by
  decide +kernel

private theorem dead155 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 29, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 29, 59]) (lo := 60) (em := em155) (by decide) checked155

private def em156 : List ℕ := [1, 11, 19, 29, 61, 121, 209, 319, 361, 551, 671, 841, 1159, 1331, 1769, 2299, 3509, 3721, 3971, 6061, 6859, 7381, 9251, 10469, 12749, 14641, 15979, 19459]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked156 : check [11, 19, 29, 61] 62 em156 = true := by
  decide +kernel

private theorem dead156 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 29, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 29, 61]) (lo := 62) (em := em156) (by decide) checked156

private def em157 : List ℕ := [1, 11, 19, 29, 121, 209, 319, 361, 551, 841, 1331, 2299, 3509, 3971, 6061, 6859, 9251, 10469, 14641, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked157 : check [11, 19, 29] 65 em157 = true := by
  decide +kernel

private theorem dead157 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 19, 29]) (lo := 65) (em := em157) (by decide) checked157) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([31, 37, 41, 43, 47, 53, 59, 61] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7
  · subst q
    exact dead149 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead150 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead151 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead152 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead153 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead154 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead155 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead156 H h7 h13 h43 hnot13 hprime hstate

private def em158 : List ℕ := [1, 11, 19, 31, 37, 121, 209, 341, 361, 407, 589, 703, 961, 1147, 1331, 1369, 2299, 3751, 3971, 4477, 6479, 6859, 7733, 10571, 11191, 12617, 13357, 14641, 15059, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked158 : check [11, 19, 31, 37] 38 em158 = true := by
  decide +kernel

private theorem dead158 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 31, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 31, 37]) (lo := 38) (em := em158) (by decide) checked158

private def em159 : List ℕ := [1, 11, 19, 31, 121, 209, 341, 361, 589, 961, 1331, 2299, 3751, 3971, 6479, 6859, 10571, 11191, 14641, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked159 : check [11, 19, 31] 40 em159 = true := by
  decide +kernel

private theorem dead159 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 31] 32 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 19, 31]) (lo := 40) (em := em159) (by decide) checked159) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([37] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead158 H h7 h13 h43 hnot13 hprime hstate

private def em160 : List ℕ := [1, 11, 19, 37, 121, 209, 361, 407, 703, 1331, 1369, 2299, 3971, 4477, 6859, 7733, 13357, 14641, 15059]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked160 : check [11, 19, 37] 41 em160 = true := by
  decide +kernel

private theorem dead160 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 37] 38 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 19, 37]) (lo := 41) (em := em160) (by decide) checked160) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em161 : List ℕ := [1, 11, 19, 41, 43, 121, 209, 361, 451, 473, 779, 817, 1331, 1681, 1763, 1849, 2299, 3971, 4961, 5203, 6859, 8569, 8987, 14641, 14801, 15523, 18491, 19393]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked161 : check [11, 19, 41, 43] 44 em161 = true := by
  decide +kernel

private theorem dead161 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 41, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 41, 43]) (lo := 44) (em := em161) (by decide) checked161

private def em162 : List ℕ := [1, 11, 19, 41, 47, 121, 209, 361, 451, 517, 779, 893, 1331, 1681, 1927, 2209, 2299, 3971, 4961, 5687, 6859, 8569, 9823, 14641, 14801, 16967, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked162 : check [11, 19, 41, 47] 48 em162 = true := by
  decide +kernel

private theorem dead162 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 41, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 41, 47]) (lo := 48) (em := em162) (by decide) checked162

private def em163 : List ℕ := [1, 11, 19, 41, 53, 121, 209, 361, 451, 583, 779, 1007, 1331, 1681, 2173, 2299, 2809, 3971, 4961, 6413, 6859, 8569, 11077, 14641, 14801, 18491, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked163 : check [11, 19, 41, 53] 54 em163 = true := by
  decide +kernel

private theorem dead163 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 41, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 41, 53]) (lo := 54) (em := em163) (by decide) checked163

private def em164 : List ℕ := [1, 11, 19, 41, 59, 121, 209, 361, 451, 649, 779, 1121, 1331, 1681, 2299, 2419, 3481, 3971, 4961, 6859, 7139, 8569, 12331, 14641, 14801, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked164 : check [11, 19, 41, 59] 60 em164 = true := by
  decide +kernel

private theorem dead164 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 41, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 41, 59]) (lo := 60) (em := em164) (by decide) checked164

private def em165 : List ℕ := [1, 11, 19, 41, 61, 121, 209, 361, 451, 671, 779, 1159, 1331, 1681, 2299, 2501, 3721, 3971, 4961, 6859, 7381, 8569, 12749, 14641, 14801, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked165 : check [11, 19, 41, 61] 62 em165 = true := by
  decide +kernel

private theorem dead165 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 41, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 41, 61]) (lo := 62) (em := em165) (by decide) checked165

private def em166 : List ℕ := [1, 11, 19, 41, 67, 121, 209, 361, 451, 737, 779, 1273, 1331, 1681, 2299, 2747, 3971, 4489, 4961, 6859, 8107, 8569, 14003, 14641, 14801, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked166 : check [11, 19, 41, 67] 68 em166 = true := by
  decide +kernel

private theorem dead166 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 41, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 41, 67]) (lo := 68) (em := em166) (by decide) checked166

private def em167 : List ℕ := [1, 11, 19, 41, 121, 209, 361, 451, 779, 1331, 1681, 2299, 3971, 4961, 6859, 8569, 14641, 14801, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked167 : check [11, 19, 41] 68 em167 = true := by
  decide +kernel

private theorem dead167 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 41] 42 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 19, 41]) (lo := 68) (em := em167) (by decide) checked167) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([43, 47, 53, 59, 61, 67] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5
  · subst q
    exact dead161 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead162 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead163 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead164 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead165 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead166 H h7 h13 h43 hnot13 hprime hstate

private def em168 : List ℕ := [1, 11, 19, 43, 47, 121, 209, 361, 473, 517, 817, 893, 1331, 1849, 2021, 2209, 2299, 3971, 5203, 5687, 6859, 8987, 9823, 14641, 15523, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked168 : check [11, 19, 43, 47] 48 em168 = true := by
  decide +kernel

private theorem dead168 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 43, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 43, 47]) (lo := 48) (em := em168) (by decide) checked168

private def em169 : List ℕ := [1, 11, 19, 43, 53, 121, 209, 361, 473, 583, 817, 1007, 1331, 1849, 2279, 2299, 2809, 3971, 5203, 6413, 6859, 8987, 11077, 14641, 15523, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked169 : check [11, 19, 43, 53] 54 em169 = true := by
  decide +kernel

private theorem dead169 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 43, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 43, 53]) (lo := 54) (em := em169) (by decide) checked169

private def em170 : List ℕ := [1, 11, 19, 43, 121, 209, 361, 473, 817, 1331, 1849, 2299, 3971, 5203, 6859, 8987, 14641, 15523]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked170 : check [11, 19, 43] 59 em170 = true := by
  decide +kernel

private theorem dead170 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 43] 44 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 19, 43]) (lo := 59) (em := em170) (by decide) checked170) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([47, 53] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1
  · subst q
    exact dead168 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead169 H h7 h13 h43 hnot13 hprime hstate

private def em171 : List ℕ := [1, 11, 19, 47, 53, 121, 209, 361, 517, 583, 893, 1007, 1331, 2209, 2299, 2491, 2809, 3971, 5687, 6413, 6859, 9823, 11077, 14641, 16967, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked171 : check [11, 19, 47, 53] 54 em171 = true := by
  decide +kernel

private theorem dead171 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 47, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 47, 53]) (lo := 54) (em := em171) (by decide) checked171

private def em172 : List ℕ := [1, 11, 19, 47, 59, 121, 209, 361, 517, 649, 893, 1121, 1331, 2209, 2299, 2773, 3481, 3971, 5687, 6859, 7139, 9823, 12331, 14641, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked172 : check [11, 19, 47, 59] 60 em172 = true := by
  decide +kernel

private theorem dead172 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 47, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 47, 59]) (lo := 60) (em := em172) (by decide) checked172

private def em173 : List ℕ := [1, 11, 19, 47, 61, 121, 209, 361, 517, 671, 893, 1159, 1331, 2209, 2299, 2867, 3721, 3971, 5687, 6859, 7381, 9823, 12749, 14641, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked173 : check [11, 19, 47, 61] 62 em173 = true := by
  decide +kernel

private theorem dead173 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 47, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 47, 61]) (lo := 62) (em := em173) (by decide) checked173

private def em174 : List ℕ := [1, 11, 19, 47, 121, 209, 361, 517, 893, 1331, 2209, 2299, 3971, 5687, 6859, 9823, 14641, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked174 : check [11, 19, 47] 62 em174 = true := by
  decide +kernel

private theorem dead174 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 47] 48 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 19, 47]) (lo := 62) (em := em174) (by decide) checked174) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([53, 59, 61] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2
  · subst q
    exact dead171 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead172 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead173 H h7 h13 h43 hnot13 hprime hstate

private def em175 : List ℕ := [1, 11, 19, 53, 59, 121, 209, 361, 583, 649, 1007, 1121, 1331, 2299, 2809, 3127, 3481, 3971, 6413, 6859, 7139, 11077, 12331, 14641, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked175 : check [11, 19, 53, 59] 60 em175 = true := by
  decide +kernel

private theorem dead175 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 53, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 53, 59]) (lo := 60) (em := em175) (by decide) checked175

private def em176 : List ℕ := [1, 11, 19, 53, 61, 121, 209, 361, 583, 671, 1007, 1159, 1331, 2299, 2809, 3233, 3721, 3971, 6413, 6859, 7381, 11077, 12749, 14641, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked176 : check [11, 19, 53, 61] 62 em176 = true := by
  decide +kernel

private theorem dead176 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 53, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 53, 61]) (lo := 62) (em := em176) (by decide) checked176

private def em177 : List ℕ := [1, 11, 19, 53, 121, 209, 361, 583, 1007, 1331, 2299, 2809, 3971, 6413, 6859, 11077, 14641, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked177 : check [11, 19, 53] 67 em177 = true := by
  decide +kernel

private theorem dead177 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 53] 54 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 19, 53]) (lo := 67) (em := em177) (by decide) checked177) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([59, 61] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1
  · subst q
    exact dead175 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead176 H h7 h13 h43 hnot13 hprime hstate

private def em178 : List ℕ := [1, 11, 19, 59, 121, 209, 361, 649, 1121, 1331, 2299, 3481, 3971, 6859, 7139, 12331, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked178 : check [11, 19, 59] 60 em178 = true := by
  decide +kernel

private theorem dead178 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 59]) (lo := 60) (em := em178) (by decide) checked178

private def em179 : List ℕ := [1, 11, 19, 61, 121, 209, 361, 671, 1159, 1331, 2299, 3721, 3971, 6859, 7381, 12749, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked179 : check [11, 19, 61] 62 em179 = true := by
  decide +kernel

private theorem dead179 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 61]) (lo := 62) (em := em179) (by decide) checked179

private def em180 : List ℕ := [1, 11, 19, 67, 121, 209, 361, 737, 1273, 1331, 2299, 3971, 4489, 6859, 8107, 14003, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked180 : check [11, 19, 67] 68 em180 = true := by
  decide +kernel

private theorem dead180 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 67]) (lo := 68) (em := em180) (by decide) checked180

private def em181 : List ℕ := [1, 11, 19, 71, 121, 209, 361, 781, 1331, 1349, 2299, 3971, 5041, 6859, 8591, 14641, 14839]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked181 : check [11, 19, 71] 72 em181 = true := by
  decide +kernel

private theorem dead181 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 71] 72 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 71]) (lo := 72) (em := em181) (by decide) checked181

private def em182 : List ℕ := [1, 11, 19, 73, 121, 209, 361, 803, 1331, 1387, 2299, 3971, 5329, 6859, 8833, 14641, 15257]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked182 : check [11, 19, 73] 74 em182 = true := by
  decide +kernel

private theorem dead182 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 73] 74 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 73]) (lo := 74) (em := em182) (by decide) checked182

private def em183 : List ℕ := [1, 11, 19, 79, 121, 209, 361, 869, 1331, 1501, 2299, 3971, 6241, 6859, 9559, 14641, 16511]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked183 : check [11, 19, 79] 80 em183 = true := by
  decide +kernel

private theorem dead183 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 79] 80 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 19, 79]) (lo := 80) (em := em183) (by decide) checked183

private def em184 : List ℕ := [1, 11, 19, 121, 209, 361, 1331, 2299, 3971, 6859, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked184 : check [11, 19] 83 em184 = true := by
  decide +kernel

private theorem dead184 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19] 20 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 19]) (lo := 83) (em := em184) (by decide) checked184) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7 | hcase8 | hcase9 | hcase10 | hcase11 | hcase12 | hcase13
  · subst q
    exact dead148 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead157 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead159 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead160 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead167 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead170 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead174 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead177 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead178 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead179 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead180 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead181 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead182 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead183 H h7 h13 h43 hnot13 hprime hstate

private def em185 : List ℕ := [1, 11, 23, 29, 31, 121, 253, 319, 341, 529, 667, 713, 841, 899, 961, 1331, 2783, 3509, 3751, 5819, 7337, 7843, 9251, 9889, 10571, 12167, 14641, 15341, 16399, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked185 : check [11, 23, 29, 31] 32 em185 = true := by
  decide +kernel

private theorem dead185 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 23, 29, 31] 32 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 23, 29, 31]) (lo := 32) (em := em185) (by decide) checked185

private def em186 : List ℕ := [1, 11, 23, 29, 121, 253, 319, 529, 667, 841, 1331, 2783, 3509, 5819, 7337, 9251, 12167, 14641, 15341, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked186 : check [11, 23, 29] 33 em186 = true := by
  decide +kernel

private theorem dead186 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 23, 29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 23, 29]) (lo := 33) (em := em186) (by decide) checked186) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([31] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead185 H h7 h13 h43 hnot13 hprime hstate

private def em187 : List ℕ := [1, 11, 23, 31, 121, 253, 341, 529, 713, 961, 1331, 2783, 3751, 5819, 7843, 10571, 12167, 14641, 16399]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked187 : check [11, 23, 31] 32 em187 = true := by
  decide +kernel

private theorem dead187 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 23, 31] 32 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 23, 31]) (lo := 32) (em := em187) (by decide) checked187

private def em188 : List ℕ := [1, 11, 23, 37, 121, 253, 407, 529, 851, 1331, 1369, 2783, 4477, 5819, 9361, 12167, 14641, 15059, 19573]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked188 : check [11, 23, 37] 38 em188 = true := by
  decide +kernel

private theorem dead188 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 23, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 23, 37]) (lo := 38) (em := em188) (by decide) checked188

private def em189 : List ℕ := [1, 11, 23, 41, 121, 253, 451, 529, 943, 1331, 1681, 2783, 4961, 5819, 10373, 12167, 14641, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked189 : check [11, 23, 41] 42 em189 = true := by
  decide +kernel

private theorem dead189 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 23, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 23, 41]) (lo := 42) (em := em189) (by decide) checked189

private def em190 : List ℕ := [1, 11, 23, 43, 121, 253, 473, 529, 989, 1331, 1849, 2783, 5203, 5819, 10879, 12167, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked190 : check [11, 23, 43] 44 em190 = true := by
  decide +kernel

private theorem dead190 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 23, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 23, 43]) (lo := 44) (em := em190) (by decide) checked190

private def em191 : List ℕ := [1, 11, 23, 121, 253, 529, 1331, 2783, 5819, 12167, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked191 : check [11, 23] 46 em191 = true := by
  decide +kernel

private theorem dead191 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 23] 24 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 23]) (lo := 46) (em := em191) (by decide) checked191) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([29, 31, 37, 41, 43] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4
  · subst q
    exact dead186 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead187 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead188 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead189 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead190 H h7 h13 h43 hnot13 hprime hstate

private def em192 : List ℕ := [1, 11, 29, 31, 121, 319, 341, 841, 899, 961, 1331, 3509, 3751, 9251, 9889, 10571, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked192 : check [11, 29, 31] 32 em192 = true := by
  decide +kernel

private theorem dead192 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 29, 31] 32 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 29, 31]) (lo := 32) (em := em192) (by decide) checked192

private def em193 : List ℕ := [1, 11, 29, 37, 121, 319, 407, 841, 1073, 1331, 1369, 3509, 4477, 9251, 11803, 14641, 15059]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked193 : check [11, 29, 37] 38 em193 = true := by
  decide +kernel

private theorem dead193 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 29, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 29, 37]) (lo := 38) (em := em193) (by decide) checked193

private def em194 : List ℕ := [1, 11, 29, 41, 121, 319, 451, 841, 1189, 1331, 1681, 3509, 4961, 9251, 13079, 14641, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked194 : check [11, 29, 41] 42 em194 = true := by
  decide +kernel

private theorem dead194 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 29, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 29, 41]) (lo := 42) (em := em194) (by decide) checked194

private def em195 : List ℕ := [1, 11, 29, 43, 121, 319, 473, 841, 1247, 1331, 1849, 3509, 5203, 9251, 13717, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked195 : check [11, 29, 43] 44 em195 = true := by
  decide +kernel

private theorem dead195 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 29, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 29, 43]) (lo := 44) (em := em195) (by decide) checked195

private def em196 : List ℕ := [1, 11, 29, 121, 319, 841, 1331, 3509, 9251, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked196 : check [11, 29] 46 em196 = true := by
  decide +kernel

private theorem dead196 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 29]) (lo := 46) (em := em196) (by decide) checked196) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([31, 37, 41, 43] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3
  · subst q
    exact dead192 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead193 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead194 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead195 H h7 h13 h43 hnot13 hprime hstate

private def em197 : List ℕ := [1, 11, 31, 121, 341, 961, 1331, 3751, 10571, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked197 : check [11, 31] 36 em197 = true := by
  decide +kernel

private theorem dead197 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 31] 32 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 31]) (lo := 36) (em := em197) (by decide) checked197) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em198 : List ℕ := [1, 11, 37, 41, 121, 407, 451, 1331, 1369, 1517, 1681, 4477, 4961, 14641, 15059, 16687, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked198 : check [11, 37, 41] 42 em198 = true := by
  decide +kernel

private theorem dead198 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 37, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 37, 41]) (lo := 42) (em := em198) (by decide) checked198

private def em199 : List ℕ := [1, 11, 37, 43, 121, 407, 473, 1331, 1369, 1591, 1849, 4477, 5203, 14641, 15059, 17501]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked199 : check [11, 37, 43] 44 em199 = true := by
  decide +kernel

private theorem dead199 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 37, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 37, 43]) (lo := 44) (em := em199) (by decide) checked199

private def em200 : List ℕ := [1, 11, 37, 47, 121, 407, 517, 1331, 1369, 1739, 2209, 4477, 5687, 14641, 15059, 19129]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked200 : check [11, 37, 47] 48 em200 = true := by
  decide +kernel

private theorem dead200 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 37, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 37, 47]) (lo := 48) (em := em200) (by decide) checked200

private def em201 : List ℕ := [1, 11, 37, 121, 407, 1331, 1369, 4477, 14641, 15059]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked201 : check [11, 37] 50 em201 = true := by
  decide +kernel

private theorem dead201 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 37] 38 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 37]) (lo := 50) (em := em201) (by decide) checked201) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([41, 43, 47] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2
  · subst q
    exact dead198 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead199 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead200 H h7 h13 h43 hnot13 hprime hstate

private def em202 : List ℕ := [1, 11, 41, 43, 121, 451, 473, 1331, 1681, 1763, 1849, 4961, 5203, 14641, 18491, 19393]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked202 : check [11, 41, 43] 44 em202 = true := by
  decide +kernel

private theorem dead202 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 41, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 41, 43]) (lo := 44) (em := em202) (by decide) checked202

private def em203 : List ℕ := [1, 11, 41, 121, 451, 1331, 1681, 4961, 14641, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked203 : check [11, 41] 47 em203 = true := by
  decide +kernel

private theorem dead203 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 41] 42 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11, 41]) (lo := 47) (em := em203) (by decide) checked203) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([43] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead202 H h7 h13 h43 hnot13 hprime hstate

private def em204 : List ℕ := [1, 11, 43, 121, 473, 1331, 1849, 5203, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked204 : check [11, 43] 44 em204 = true := by
  decide +kernel

private theorem dead204 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 43]) (lo := 44) (em := em204) (by decide) checked204

private def em205 : List ℕ := [1, 11, 47, 121, 517, 1331, 2209, 5687, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked205 : check [11, 47] 48 em205 = true := by
  decide +kernel

private theorem dead205 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 47]) (lo := 48) (em := em205) (by decide) checked205

private def em206 : List ℕ := [1, 11, 53, 121, 583, 1331, 2809, 6413, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked206 : check [11, 53] 54 em206 = true := by
  decide +kernel

private theorem dead206 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [11, 53]) (lo := 54) (em := em206) (by decide) checked206

private def em207 : List ℕ := [1, 11, 121, 1331, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked207 : check [11] 56 em207 = true := by
  decide +kernel

private theorem dead207 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11] 12 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [11]) (lo := 56) (em := em207) (by decide) checked207) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([17, 19, 23, 29, 31, 37, 41, 43, 47, 53] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7 | hcase8 | hcase9
  · subst q
    exact dead136 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead184 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead191 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead196 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead197 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead201 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead203 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead204 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead205 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead206 H h7 h13 h43 hnot13 hprime hstate

private def em208 : List ℕ := [1, 17, 19, 23, 29, 31, 289, 323, 361, 391, 437, 493, 527, 529, 551, 589, 667, 713, 841, 899, 961, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8381, 8959, 8993, 9367, 10013, 10051, 10469, 11191, 11339, 12121, 12167, 12673, 13547, 14297, 15283, 15341, 15979, 16337, 16399, 17081, 18259, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked208 : check [17, 19, 23, 29, 31] 32 em208 = true := by
  decide +kernel

private theorem dead208 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 29, 31] 32 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 23, 29, 31]) (lo := 32) (em := em208) (by decide) checked208

private def em209 : List ℕ := [1, 17, 19, 23, 29, 37, 289, 323, 361, 391, 437, 493, 529, 551, 629, 667, 703, 841, 851, 1073, 1369, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8381, 8993, 9367, 10051, 10469, 10693, 11339, 11951, 12167, 12673, 13357, 14297, 14467, 15341, 15979, 16169, 18241, 19343, 19573]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked209 : check [17, 19, 23, 29, 37] 38 em209 = true := by
  decide +kernel

private theorem dead209 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 29, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 23, 29, 37]) (lo := 38) (em := em209) (by decide) checked209

private def em210 : List ℕ := [1, 17, 19, 23, 29, 41, 289, 323, 361, 391, 437, 493, 529, 551, 667, 697, 779, 841, 943, 1189, 1681, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8381, 8993, 9367, 10051, 10469, 11339, 11849, 12167, 12673, 13243, 14297, 14801, 15341, 15979, 16031, 17917, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked210 : check [17, 19, 23, 29, 41] 42 em210 = true := by
  decide +kernel

private theorem dead210 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 29, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 23, 29, 41]) (lo := 42) (em := em210) (by decide) checked210

private def em211 : List ℕ := [1, 17, 19, 23, 29, 43, 289, 323, 361, 391, 437, 493, 529, 551, 667, 731, 817, 841, 989, 1247, 1849, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8381, 8993, 9367, 10051, 10469, 11339, 12167, 12427, 12673, 13889, 14297, 15341, 15523, 15979, 16813, 18791, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked211 : check [17, 19, 23, 29, 43] 44 em211 = true := by
  decide +kernel

private theorem dead211 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 29, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 23, 29, 43]) (lo := 44) (em := em211) (by decide) checked211

private def em212 : List ℕ := [1, 17, 19, 23, 29, 47, 289, 323, 361, 391, 437, 493, 529, 551, 667, 799, 841, 893, 1081, 1363, 2209, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8381, 8993, 9367, 10051, 10469, 11339, 12167, 12673, 13583, 14297, 15181, 15341, 15979, 16967, 18377, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked212 : check [17, 19, 23, 29, 47] 48 em212 = true := by
  decide +kernel

private theorem dead212 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 29, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 23, 29, 47]) (lo := 48) (em := em212) (by decide) checked212

private def em213 : List ℕ := [1, 17, 19, 23, 29, 53, 289, 323, 361, 391, 437, 493, 529, 551, 667, 841, 901, 1007, 1219, 1537, 2809, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8381, 8993, 9367, 10051, 10469, 11339, 12167, 12673, 14297, 15317, 15341, 15979, 17119, 19133, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked213 : check [17, 19, 23, 29, 53] 54 em213 = true := by
  decide +kernel

private theorem dead213 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 29, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 23, 29, 53]) (lo := 54) (em := em213) (by decide) checked213

private def em214 : List ℕ := [1, 17, 19, 23, 29, 289, 323, 361, 391, 437, 493, 529, 551, 667, 841, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8381, 8993, 9367, 10051, 10469, 11339, 12167, 12673, 14297, 15341, 15979, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked214 : check [17, 19, 23, 29] 55 em214 = true := by
  decide +kernel

private theorem dead214 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 23, 29]) (lo := 55) (em := em214) (by decide) checked214) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([31, 37, 41, 43, 47, 53] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5
  · subst q
    exact dead208 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead209 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead210 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead211 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead212 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead213 H h7 h13 h43 hnot13 hprime hstate

private def em215 : List ℕ := [1, 17, 19, 23, 31, 289, 323, 361, 391, 437, 527, 529, 589, 713, 961, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8959, 8993, 10013, 10051, 11191, 12121, 12167, 13547, 16337, 16399, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked215 : check [17, 19, 23, 31] 32 em215 = true := by
  decide +kernel

private theorem dead215 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 31] 32 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 23, 31]) (lo := 32) (em := em215) (by decide) checked215

private def em216 : List ℕ := [1, 17, 19, 23, 37, 289, 323, 361, 391, 437, 529, 629, 703, 851, 1369, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8993, 10051, 10693, 11951, 12167, 13357, 14467, 16169, 19573]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked216 : check [17, 19, 23, 37] 38 em216 = true := by
  decide +kernel

private theorem dead216 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 23, 37]) (lo := 38) (em := em216) (by decide) checked216

private def em217 : List ℕ := [1, 17, 19, 23, 41, 43, 289, 323, 361, 391, 437, 529, 697, 731, 779, 817, 943, 989, 1681, 1763, 1849, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8993, 10051, 11849, 12167, 12427, 13243, 13889, 14801, 15523, 16031, 16813, 17917, 18791]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked217 : check [17, 19, 23, 41, 43] 44 em217 = true := by
  decide +kernel

private theorem dead217 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 41, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 23, 41, 43]) (lo := 44) (em := em217) (by decide) checked217

private def em218 : List ℕ := [1, 17, 19, 23, 41, 47, 289, 323, 361, 391, 437, 529, 697, 779, 799, 893, 943, 1081, 1681, 1927, 2209, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8993, 10051, 11849, 12167, 13243, 13583, 14801, 15181, 16031, 16967, 17917, 18377]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked218 : check [17, 19, 23, 41, 47] 48 em218 = true := by
  decide +kernel

private theorem dead218 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 41, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 23, 41, 47]) (lo := 48) (em := em218) (by decide) checked218

private def em219 : List ℕ := [1, 17, 19, 23, 41, 53, 289, 323, 361, 391, 437, 529, 697, 779, 901, 943, 1007, 1219, 1681, 2173, 2809, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8993, 10051, 11849, 12167, 13243, 14801, 15317, 16031, 17119, 17917, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked219 : check [17, 19, 23, 41, 53] 54 em219 = true := by
  decide +kernel

private theorem dead219 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 41, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 23, 41, 53]) (lo := 54) (em := em219) (by decide) checked219

private def em220 : List ℕ := [1, 17, 19, 23, 41, 289, 323, 361, 391, 437, 529, 697, 779, 943, 1681, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8993, 10051, 11849, 12167, 13243, 14801, 16031, 17917]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked220 : check [17, 19, 23, 41] 58 em220 = true := by
  decide +kernel

private theorem dead220 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 41] 42 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 23, 41]) (lo := 58) (em := em220) (by decide) checked220) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([43, 47, 53] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2
  · subst q
    exact dead217 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead218 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead219 H h7 h13 h43 hnot13 hprime hstate

private def em221 : List ℕ := [1, 17, 19, 23, 43, 289, 323, 361, 391, 437, 529, 731, 817, 989, 1849, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8993, 10051, 12167, 12427, 13889, 15523, 16813, 18791]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked221 : check [17, 19, 23, 43] 46 em221 = true := by
  decide +kernel

private theorem dead221 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 43] 44 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 23, 43]) (lo := 46) (em := em221) (by decide) checked221) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em222 : List ℕ := [1, 17, 19, 23, 47, 289, 323, 361, 391, 437, 529, 799, 893, 1081, 2209, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8993, 10051, 12167, 13583, 15181, 16967, 18377]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked222 : check [17, 19, 23, 47] 52 em222 = true := by
  decide +kernel

private theorem dead222 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 47] 48 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 23, 47]) (lo := 52) (em := em222) (by decide) checked222) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em223 : List ℕ := [1, 17, 19, 23, 53, 59, 289, 323, 361, 391, 437, 529, 901, 1003, 1007, 1121, 1219, 1357, 2809, 3127, 3481, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8993, 10051, 12167, 15317, 17051, 17119, 19057, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked223 : check [17, 19, 23, 53, 59] 60 em223 = true := by
  decide +kernel

private theorem dead223 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 53, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 23, 53, 59]) (lo := 60) (em := em223) (by decide) checked223

private def em224 : List ℕ := [1, 17, 19, 23, 53, 61, 289, 323, 361, 391, 437, 529, 901, 1007, 1037, 1159, 1219, 1403, 2809, 3233, 3721, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8993, 10051, 12167, 15317, 17119, 17629, 19133, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked224 : check [17, 19, 23, 53, 61] 62 em224 = true := by
  decide +kernel

private theorem dead224 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 53, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 23, 53, 61]) (lo := 62) (em := em224) (by decide) checked224

private def em225 : List ℕ := [1, 17, 19, 23, 53, 289, 323, 361, 391, 437, 529, 901, 1007, 1219, 2809, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8993, 10051, 12167, 15317, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked225 : check [17, 19, 23, 53] 62 em225 = true := by
  decide +kernel

private theorem dead225 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 53] 54 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 23, 53]) (lo := 62) (em := em225) (by decide) checked225) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([59, 61] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1
  · subst q
    exact dead223 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead224 H h7 h13 h43 hnot13 hprime hstate

private def em226 : List ℕ := [1, 17, 19, 23, 59, 289, 323, 361, 391, 437, 529, 1003, 1121, 1357, 3481, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8993, 10051, 12167, 17051, 19057]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked226 : check [17, 19, 23, 59] 60 em226 = true := by
  decide +kernel

private theorem dead226 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 23, 59]) (lo := 60) (em := em226) (by decide) checked226

private def em227 : List ℕ := [1, 17, 19, 23, 61, 289, 323, 361, 391, 437, 529, 1037, 1159, 1403, 3721, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8993, 10051, 12167, 17629, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked227 : check [17, 19, 23, 61] 62 em227 = true := by
  decide +kernel

private theorem dead227 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 23, 61]) (lo := 62) (em := em227) (by decide) checked227

private def em228 : List ℕ := [1, 17, 19, 23, 67, 289, 323, 361, 391, 437, 529, 1139, 1273, 1541, 4489, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8993, 10051, 12167, 19363]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked228 : check [17, 19, 23, 67] 68 em228 = true := by
  decide +kernel

private theorem dead228 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 23, 67]) (lo := 68) (em := em228) (by decide) checked228

private def em229 : List ℕ := [1, 17, 19, 23, 71, 289, 323, 361, 391, 437, 529, 1207, 1349, 1633, 4913, 5041, 5491, 6137, 6647, 6859, 7429, 8303, 8993, 10051, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked229 : check [17, 19, 23, 71] 72 em229 = true := by
  decide +kernel

private theorem dead229 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 71] 72 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 23, 71]) (lo := 72) (em := em229) (by decide) checked229

private def em230 : List ℕ := [1, 17, 19, 23, 73, 289, 323, 361, 391, 437, 529, 1241, 1387, 1679, 4913, 5329, 5491, 6137, 6647, 6859, 7429, 8303, 8993, 10051, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked230 : check [17, 19, 23, 73] 74 em230 = true := by
  decide +kernel

private theorem dead230 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 73] 74 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 23, 73]) (lo := 74) (em := em230) (by decide) checked230

private def em231 : List ℕ := [1, 17, 19, 23, 79, 289, 323, 361, 391, 437, 529, 1343, 1501, 1817, 4913, 5491, 6137, 6241, 6647, 6859, 7429, 8303, 8993, 10051, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked231 : check [17, 19, 23, 79] 80 em231 = true := by
  decide +kernel

private theorem dead231 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 79] 80 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 23, 79]) (lo := 80) (em := em231) (by decide) checked231

private def em232 : List ℕ := [1, 17, 19, 23, 83, 289, 323, 361, 391, 437, 529, 1411, 1577, 1909, 4913, 5491, 6137, 6647, 6859, 6889, 7429, 8303, 8993, 10051, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked232 : check [17, 19, 23, 83] 84 em232 = true := by
  decide +kernel

private theorem dead232 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 83] 84 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 23, 83]) (lo := 84) (em := em232) (by decide) checked232

private def em233 : List ℕ := [1, 17, 19, 23, 289, 323, 361, 391, 437, 529, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8993, 10051, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked233 : check [17, 19, 23] 85 em233 = true := by
  decide +kernel

private theorem dead233 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23] 24 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 23]) (lo := 85) (em := em233) (by decide) checked233) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7 | hcase8 | hcase9 | hcase10 | hcase11 | hcase12 | hcase13
  · subst q
    exact dead214 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead215 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead216 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead220 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead221 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead222 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead225 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead226 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead227 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead228 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead229 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead230 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead231 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead232 H h7 h13 h43 hnot13 hprime hstate

private def em234 : List ℕ := [1, 17, 19, 29, 31, 289, 323, 361, 493, 527, 551, 589, 841, 899, 961, 4913, 5491, 6137, 6859, 8381, 8959, 9367, 10013, 10469, 11191, 14297, 15283, 15979, 16337, 17081, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked234 : check [17, 19, 29, 31] 32 em234 = true := by
  decide +kernel

private theorem dead234 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 29, 31] 32 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 29, 31]) (lo := 32) (em := em234) (by decide) checked234

private def em235 : List ℕ := [1, 17, 19, 29, 37, 289, 323, 361, 493, 551, 629, 703, 841, 1073, 1369, 4913, 5491, 6137, 6859, 8381, 9367, 10469, 10693, 11951, 13357, 14297, 15979, 18241]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked235 : check [17, 19, 29, 37] 38 em235 = true := by
  decide +kernel

private theorem dead235 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 29, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 29, 37]) (lo := 38) (em := em235) (by decide) checked235

private def em236 : List ℕ := [1, 17, 19, 29, 41, 43, 289, 323, 361, 493, 551, 697, 731, 779, 817, 841, 1189, 1247, 1681, 1763, 1849, 4913, 5491, 6137, 6859, 8381, 9367, 10469, 11849, 12427, 13243, 13889, 14297, 14801, 15523, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked236 : check [17, 19, 29, 41, 43] 44 em236 = true := by
  decide +kernel

private theorem dead236 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 29, 41, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 29, 41, 43]) (lo := 44) (em := em236) (by decide) checked236

private def em237 : List ℕ := [1, 17, 19, 29, 41, 47, 289, 323, 361, 493, 551, 697, 779, 799, 841, 893, 1189, 1363, 1681, 1927, 2209, 4913, 5491, 6137, 6859, 8381, 9367, 10469, 11849, 13243, 13583, 14297, 14801, 15181, 15979, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked237 : check [17, 19, 29, 41, 47] 48 em237 = true := by
  decide +kernel

private theorem dead237 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 29, 41, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 29, 41, 47]) (lo := 48) (em := em237) (by decide) checked237

private def em238 : List ℕ := [1, 17, 19, 29, 41, 53, 289, 323, 361, 493, 551, 697, 779, 841, 901, 1007, 1189, 1537, 1681, 2173, 2809, 4913, 5491, 6137, 6859, 8381, 9367, 10469, 11849, 13243, 14297, 14801, 15317, 15979, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked238 : check [17, 19, 29, 41, 53] 54 em238 = true := by
  decide +kernel

private theorem dead238 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 29, 41, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 29, 41, 53]) (lo := 54) (em := em238) (by decide) checked238

private def em239 : List ℕ := [1, 17, 19, 29, 41, 289, 323, 361, 493, 551, 697, 779, 841, 1189, 1681, 4913, 5491, 6137, 6859, 8381, 9367, 10469, 11849, 13243, 14297, 14801, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked239 : check [17, 19, 29, 41] 59 em239 = true := by
  decide +kernel

private theorem dead239 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 29, 41] 42 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 29, 41]) (lo := 59) (em := em239) (by decide) checked239) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([43, 47, 53] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2
  · subst q
    exact dead236 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead237 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead238 H h7 h13 h43 hnot13 hprime hstate

private def em240 : List ℕ := [1, 17, 19, 29, 43, 289, 323, 361, 493, 551, 731, 817, 841, 1247, 1849, 4913, 5491, 6137, 6859, 8381, 9367, 10469, 12427, 13889, 14297, 15523, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked240 : check [17, 19, 29, 43] 46 em240 = true := by
  decide +kernel

private theorem dead240 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 29, 43] 44 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 29, 43]) (lo := 46) (em := em240) (by decide) checked240) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em241 : List ℕ := [1, 17, 19, 29, 47, 289, 323, 361, 493, 551, 799, 841, 893, 1363, 2209, 4913, 5491, 6137, 6859, 8381, 9367, 10469, 13583, 14297, 15181, 15979, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked241 : check [17, 19, 29, 47] 50 em241 = true := by
  decide +kernel

private theorem dead241 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 29, 47] 48 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 29, 47]) (lo := 50) (em := em241) (by decide) checked241) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em242 : List ℕ := [1, 17, 19, 29, 53, 289, 323, 361, 493, 551, 841, 901, 1007, 1537, 2809, 4913, 5491, 6137, 6859, 8381, 9367, 10469, 14297, 15317, 15979, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked242 : check [17, 19, 29, 53] 59 em242 = true := by
  decide +kernel

private theorem dead242 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 29, 53] 54 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 29, 53]) (lo := 59) (em := em242) (by decide) checked242) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em243 : List ℕ := [1, 17, 19, 29, 59, 289, 323, 361, 493, 551, 841, 1003, 1121, 1711, 3481, 4913, 5491, 6137, 6859, 8381, 9367, 10469, 14297, 15979, 17051, 19057]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked243 : check [17, 19, 29, 59] 60 em243 = true := by
  decide +kernel

private theorem dead243 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 29, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 29, 59]) (lo := 60) (em := em243) (by decide) checked243

private def em244 : List ℕ := [1, 17, 19, 29, 61, 289, 323, 361, 493, 551, 841, 1037, 1159, 1769, 3721, 4913, 5491, 6137, 6859, 8381, 9367, 10469, 14297, 15979, 17629, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked244 : check [17, 19, 29, 61] 62 em244 = true := by
  decide +kernel

private theorem dead244 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 29, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 29, 61]) (lo := 62) (em := em244) (by decide) checked244

private def em245 : List ℕ := [1, 17, 19, 29, 67, 289, 323, 361, 493, 551, 841, 1139, 1273, 1943, 4489, 4913, 5491, 6137, 6859, 8381, 9367, 10469, 14297, 15979, 19363]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked245 : check [17, 19, 29, 67] 68 em245 = true := by
  decide +kernel

private theorem dead245 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 29, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 29, 67]) (lo := 68) (em := em245) (by decide) checked245

private def em246 : List ℕ := [1, 17, 19, 29, 71, 289, 323, 361, 493, 551, 841, 1207, 1349, 2059, 4913, 5041, 5491, 6137, 6859, 8381, 9367, 10469, 14297, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked246 : check [17, 19, 29, 71] 72 em246 = true := by
  decide +kernel

private theorem dead246 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 29, 71] 72 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 29, 71]) (lo := 72) (em := em246) (by decide) checked246

private def em247 : List ℕ := [1, 17, 19, 29, 73, 289, 323, 361, 493, 551, 841, 1241, 1387, 2117, 4913, 5329, 5491, 6137, 6859, 8381, 9367, 10469, 14297, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked247 : check [17, 19, 29, 73] 74 em247 = true := by
  decide +kernel

private theorem dead247 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 29, 73] 74 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 29, 73]) (lo := 74) (em := em247) (by decide) checked247

private def em248 : List ℕ := [1, 17, 19, 29, 79, 289, 323, 361, 493, 551, 841, 1343, 1501, 2291, 4913, 5491, 6137, 6241, 6859, 8381, 9367, 10469, 14297, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked248 : check [17, 19, 29, 79] 80 em248 = true := by
  decide +kernel

private theorem dead248 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 29, 79] 80 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 29, 79]) (lo := 80) (em := em248) (by decide) checked248

private def em249 : List ℕ := [1, 17, 19, 29, 83, 289, 323, 361, 493, 551, 841, 1411, 1577, 2407, 4913, 5491, 6137, 6859, 6889, 8381, 9367, 10469, 14297, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked249 : check [17, 19, 29, 83] 84 em249 = true := by
  decide +kernel

private theorem dead249 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 29, 83] 84 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 29, 83]) (lo := 84) (em := em249) (by decide) checked249

private def em250 : List ℕ := [1, 17, 19, 29, 289, 323, 361, 493, 551, 841, 4913, 5491, 6137, 6859, 8381, 9367, 10469, 14297, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked250 : check [17, 19, 29] 84 em250 = true := by
  decide +kernel

private theorem dead250 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 29]) (lo := 84) (em := em250) (by decide) checked250) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7 | hcase8 | hcase9 | hcase10 | hcase11 | hcase12
  · subst q
    exact dead234 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead235 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead239 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead240 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead241 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead242 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead243 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead244 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead245 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead246 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead247 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead248 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead249 H h7 h13 h43 hnot13 hprime hstate

private def em251 : List ℕ := [1, 17, 19, 31, 37, 289, 323, 361, 527, 589, 629, 703, 961, 1147, 1369, 4913, 5491, 6137, 6859, 8959, 10013, 10693, 11191, 11951, 13357, 16337, 18259, 19499]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked251 : check [17, 19, 31, 37] 38 em251 = true := by
  decide +kernel

private theorem dead251 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 31, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 31, 37]) (lo := 38) (em := em251) (by decide) checked251

private def em252 : List ℕ := [1, 17, 19, 31, 41, 289, 323, 361, 527, 589, 697, 779, 961, 1271, 1681, 4913, 5491, 6137, 6859, 8959, 10013, 11191, 11849, 13243, 14801, 16337, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked252 : check [17, 19, 31, 41] 42 em252 = true := by
  decide +kernel

private theorem dead252 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 31, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 31, 41]) (lo := 42) (em := em252) (by decide) checked252

private def em253 : List ℕ := [1, 17, 19, 31, 43, 289, 323, 361, 527, 589, 731, 817, 961, 1333, 1849, 4913, 5491, 6137, 6859, 8959, 10013, 11191, 12427, 13889, 15523, 16337, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked253 : check [17, 19, 31, 43] 44 em253 = true := by
  decide +kernel

private theorem dead253 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 31, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 31, 43]) (lo := 44) (em := em253) (by decide) checked253

private def em254 : List ℕ := [1, 17, 19, 31, 289, 323, 361, 527, 589, 961, 4913, 5491, 6137, 6859, 8959, 10013, 11191, 16337, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked254 : check [17, 19, 31] 46 em254 = true := by
  decide +kernel

private theorem dead254 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 31] 32 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 31]) (lo := 46) (em := em254) (by decide) checked254) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([37, 41, 43] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2
  · subst q
    exact dead251 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead252 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead253 H h7 h13 h43 hnot13 hprime hstate

private def em255 : List ℕ := [1, 17, 19, 37, 41, 289, 323, 361, 629, 697, 703, 779, 1369, 1517, 1681, 4913, 5491, 6137, 6859, 10693, 11849, 11951, 13243, 13357, 14801]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked255 : check [17, 19, 37, 41] 42 em255 = true := by
  decide +kernel

private theorem dead255 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 37, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 37, 41]) (lo := 42) (em := em255) (by decide) checked255

private def em256 : List ℕ := [1, 17, 19, 37, 43, 289, 323, 361, 629, 703, 731, 817, 1369, 1591, 1849, 4913, 5491, 6137, 6859, 10693, 11951, 12427, 13357, 13889, 15523]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked256 : check [17, 19, 37, 43] 44 em256 = true := by
  decide +kernel

private theorem dead256 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 37, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 37, 43]) (lo := 44) (em := em256) (by decide) checked256

private def em257 : List ℕ := [1, 17, 19, 37, 289, 323, 361, 629, 703, 1369, 4913, 5491, 6137, 6859, 10693, 11951, 13357]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked257 : check [17, 19, 37] 47 em257 = true := by
  decide +kernel

private theorem dead257 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 37] 38 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 37]) (lo := 47) (em := em257) (by decide) checked257) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([41, 43] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1
  · subst q
    exact dead255 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead256 H h7 h13 h43 hnot13 hprime hstate

private def em258 : List ℕ := [1, 17, 19, 41, 43, 289, 323, 361, 697, 731, 779, 817, 1681, 1763, 1849, 4913, 5491, 6137, 6859, 11849, 12427, 13243, 13889, 14801, 15523]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked258 : check [17, 19, 41, 43] 47 em258 = true := by
  decide +kernel

private theorem dead258 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 41, 43] 44 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 41, 43]) (lo := 47) (em := em258) (by decide) checked258) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em259 : List ℕ := [1, 17, 19, 41, 47, 289, 323, 361, 697, 779, 799, 893, 1681, 1927, 2209, 4913, 5491, 6137, 6859, 11849, 13243, 13583, 14801, 15181, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked259 : check [17, 19, 41, 47] 53 em259 = true := by
  decide +kernel

private theorem dead259 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 41, 47] 48 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 41, 47]) (lo := 53) (em := em259) (by decide) checked259) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em260 : List ℕ := [1, 17, 19, 41, 53, 59, 289, 323, 361, 697, 779, 901, 1003, 1007, 1121, 1681, 2173, 2419, 2809, 3127, 3481, 4913, 5491, 6137, 6859, 11849, 13243, 14801, 15317, 17051, 17119, 19057, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked260 : check [17, 19, 41, 53, 59] 60 em260 = true := by
  decide +kernel

private theorem dead260 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 41, 53, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 41, 53, 59]) (lo := 60) (em := em260) (by decide) checked260

private def em261 : List ℕ := [1, 17, 19, 41, 53, 61, 289, 323, 361, 697, 779, 901, 1007, 1037, 1159, 1681, 2173, 2501, 2809, 3233, 3721, 4913, 5491, 6137, 6859, 11849, 13243, 14801, 15317, 17119, 17629, 19133, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked261 : check [17, 19, 41, 53, 61] 62 em261 = true := by
  decide +kernel

private theorem dead261 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 41, 53, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 41, 53, 61]) (lo := 62) (em := em261) (by decide) checked261

private def em262 : List ℕ := [1, 17, 19, 41, 53, 289, 323, 361, 697, 779, 901, 1007, 1681, 2173, 2809, 4913, 5491, 6137, 6859, 11849, 13243, 14801, 15317, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked262 : check [17, 19, 41, 53] 63 em262 = true := by
  decide +kernel

private theorem dead262 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 41, 53] 54 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 41, 53]) (lo := 63) (em := em262) (by decide) checked262) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([59, 61] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1
  · subst q
    exact dead260 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead261 H h7 h13 h43 hnot13 hprime hstate

private def em263 : List ℕ := [1, 17, 19, 41, 59, 289, 323, 361, 697, 779, 1003, 1121, 1681, 2419, 3481, 4913, 5491, 6137, 6859, 11849, 13243, 14801, 17051, 19057]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked263 : check [17, 19, 41, 59] 60 em263 = true := by
  decide +kernel

private theorem dead263 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 41, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 41, 59]) (lo := 60) (em := em263) (by decide) checked263

private def em264 : List ℕ := [1, 17, 19, 41, 61, 289, 323, 361, 697, 779, 1037, 1159, 1681, 2501, 3721, 4913, 5491, 6137, 6859, 11849, 13243, 14801, 17629, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked264 : check [17, 19, 41, 61] 62 em264 = true := by
  decide +kernel

private theorem dead264 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 41, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 41, 61]) (lo := 62) (em := em264) (by decide) checked264

private def em265 : List ℕ := [1, 17, 19, 41, 67, 289, 323, 361, 697, 779, 1139, 1273, 1681, 2747, 4489, 4913, 5491, 6137, 6859, 11849, 13243, 14801, 19363]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked265 : check [17, 19, 41, 67] 68 em265 = true := by
  decide +kernel

private theorem dead265 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 41, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 41, 67]) (lo := 68) (em := em265) (by decide) checked265

private def em266 : List ℕ := [1, 17, 19, 41, 71, 289, 323, 361, 697, 779, 1207, 1349, 1681, 2911, 4913, 5041, 5491, 6137, 6859, 11849, 13243, 14801]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked266 : check [17, 19, 41, 71] 72 em266 = true := by
  decide +kernel

private theorem dead266 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 41, 71] 72 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 41, 71]) (lo := 72) (em := em266) (by decide) checked266

private def em267 : List ℕ := [1, 17, 19, 41, 73, 289, 323, 361, 697, 779, 1241, 1387, 1681, 2993, 4913, 5329, 5491, 6137, 6859, 11849, 13243, 14801]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked267 : check [17, 19, 41, 73] 74 em267 = true := by
  decide +kernel

private theorem dead267 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 41, 73] 74 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 41, 73]) (lo := 74) (em := em267) (by decide) checked267

private def em268 : List ℕ := [1, 17, 19, 41, 79, 289, 323, 361, 697, 779, 1343, 1501, 1681, 3239, 4913, 5491, 6137, 6241, 6859, 11849, 13243, 14801]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked268 : check [17, 19, 41, 79] 80 em268 = true := by
  decide +kernel

private theorem dead268 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 41, 79] 80 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 41, 79]) (lo := 80) (em := em268) (by decide) checked268

private def em269 : List ℕ := [1, 17, 19, 41, 83, 289, 323, 361, 697, 779, 1411, 1577, 1681, 3403, 4913, 5491, 6137, 6859, 6889, 11849, 13243, 14801]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked269 : check [17, 19, 41, 83] 84 em269 = true := by
  decide +kernel

private theorem dead269 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 41, 83] 84 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 41, 83]) (lo := 84) (em := em269) (by decide) checked269

private def em270 : List ℕ := [1, 17, 19, 41, 289, 323, 361, 697, 779, 1681, 4913, 5491, 6137, 6859, 11849, 13243, 14801]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked270 : check [17, 19, 41] 88 em270 = true := by
  decide +kernel

private theorem dead270 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 41] 42 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 41]) (lo := 88) (em := em270) (by decide) checked270) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([43, 47, 53, 59, 61, 67, 71, 73, 79, 83] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7 | hcase8 | hcase9
  · subst q
    exact dead258 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead259 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead262 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead263 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead264 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead265 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead266 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead267 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead268 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead269 H h7 h13 h43 hnot13 hprime hstate

private def em271 : List ℕ := [1, 17, 19, 43, 47, 289, 323, 361, 731, 799, 817, 893, 1849, 2021, 2209, 4913, 5491, 6137, 6859, 12427, 13583, 13889, 15181, 15523, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked271 : check [17, 19, 43, 47] 48 em271 = true := by
  decide +kernel

private theorem dead271 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 43, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 43, 47]) (lo := 48) (em := em271) (by decide) checked271

private def em272 : List ℕ := [1, 17, 19, 43, 53, 289, 323, 361, 731, 817, 901, 1007, 1849, 2279, 2809, 4913, 5491, 6137, 6859, 12427, 13889, 15317, 15523, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked272 : check [17, 19, 43, 53] 54 em272 = true := by
  decide +kernel

private theorem dead272 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 43, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 43, 53]) (lo := 54) (em := em272) (by decide) checked272

private def em273 : List ℕ := [1, 17, 19, 43, 59, 289, 323, 361, 731, 817, 1003, 1121, 1849, 2537, 3481, 4913, 5491, 6137, 6859, 12427, 13889, 15523, 17051, 19057]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked273 : check [17, 19, 43, 59] 60 em273 = true := by
  decide +kernel

private theorem dead273 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 43, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 43, 59]) (lo := 60) (em := em273) (by decide) checked273

private def em274 : List ℕ := [1, 17, 19, 43, 61, 289, 323, 361, 731, 817, 1037, 1159, 1849, 2623, 3721, 4913, 5491, 6137, 6859, 12427, 13889, 15523, 17629, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked274 : check [17, 19, 43, 61] 62 em274 = true := by
  decide +kernel

private theorem dead274 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 43, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 43, 61]) (lo := 62) (em := em274) (by decide) checked274

private def em275 : List ℕ := [1, 17, 19, 43, 67, 289, 323, 361, 731, 817, 1139, 1273, 1849, 2881, 4489, 4913, 5491, 6137, 6859, 12427, 13889, 15523, 19363]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked275 : check [17, 19, 43, 67] 68 em275 = true := by
  decide +kernel

private theorem dead275 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 43, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 43, 67]) (lo := 68) (em := em275) (by decide) checked275

private def em276 : List ℕ := [1, 17, 19, 43, 71, 289, 323, 361, 731, 817, 1207, 1349, 1849, 3053, 4913, 5041, 5491, 6137, 6859, 12427, 13889, 15523]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked276 : check [17, 19, 43, 71] 72 em276 = true := by
  decide +kernel

private theorem dead276 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 43, 71] 72 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 43, 71]) (lo := 72) (em := em276) (by decide) checked276

private def em277 : List ℕ := [1, 17, 19, 43, 289, 323, 361, 731, 817, 1849, 4913, 5491, 6137, 6859, 12427, 13889, 15523]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked277 : check [17, 19, 43] 73 em277 = true := by
  decide +kernel

private theorem dead277 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 43] 44 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 43]) (lo := 73) (em := em277) (by decide) checked277) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([47, 53, 59, 61, 67, 71] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5
  · subst q
    exact dead271 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead272 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead273 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead274 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead275 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead276 H h7 h13 h43 hnot13 hprime hstate

private def em278 : List ℕ := [1, 17, 19, 47, 53, 289, 323, 361, 799, 893, 901, 1007, 2209, 2491, 2809, 4913, 5491, 6137, 6859, 13583, 15181, 15317, 16967, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked278 : check [17, 19, 47, 53] 54 em278 = true := by
  decide +kernel

private theorem dead278 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 47, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 47, 53]) (lo := 54) (em := em278) (by decide) checked278

private def em279 : List ℕ := [1, 17, 19, 47, 59, 289, 323, 361, 799, 893, 1003, 1121, 2209, 2773, 3481, 4913, 5491, 6137, 6859, 13583, 15181, 16967, 17051, 19057]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked279 : check [17, 19, 47, 59] 60 em279 = true := by
  decide +kernel

private theorem dead279 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 47, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 47, 59]) (lo := 60) (em := em279) (by decide) checked279

private def em280 : List ℕ := [1, 17, 19, 47, 61, 289, 323, 361, 799, 893, 1037, 1159, 2209, 2867, 3721, 4913, 5491, 6137, 6859, 13583, 15181, 16967, 17629, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked280 : check [17, 19, 47, 61] 62 em280 = true := by
  decide +kernel

private theorem dead280 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 47, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 47, 61]) (lo := 62) (em := em280) (by decide) checked280

private def em281 : List ℕ := [1, 17, 19, 47, 67, 289, 323, 361, 799, 893, 1139, 1273, 2209, 3149, 4489, 4913, 5491, 6137, 6859, 13583, 15181, 16967, 19363]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked281 : check [17, 19, 47, 67] 68 em281 = true := by
  decide +kernel

private theorem dead281 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 47, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 47, 67]) (lo := 68) (em := em281) (by decide) checked281

private def em282 : List ℕ := [1, 17, 19, 47, 71, 289, 323, 361, 799, 893, 1207, 1349, 2209, 3337, 4913, 5041, 5491, 6137, 6859, 13583, 15181, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked282 : check [17, 19, 47, 71] 72 em282 = true := by
  decide +kernel

private theorem dead282 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 47, 71] 72 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 47, 71]) (lo := 72) (em := em282) (by decide) checked282

private def em283 : List ℕ := [1, 17, 19, 47, 73, 289, 323, 361, 799, 893, 1241, 1387, 2209, 3431, 4913, 5329, 5491, 6137, 6859, 13583, 15181, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked283 : check [17, 19, 47, 73] 74 em283 = true := by
  decide +kernel

private theorem dead283 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 47, 73] 74 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 47, 73]) (lo := 74) (em := em283) (by decide) checked283

private def em284 : List ℕ := [1, 17, 19, 47, 289, 323, 361, 799, 893, 2209, 4913, 5491, 6137, 6859, 13583, 15181, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked284 : check [17, 19, 47] 78 em284 = true := by
  decide +kernel

private theorem dead284 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 47] 48 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 47]) (lo := 78) (em := em284) (by decide) checked284) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([53, 59, 61, 67, 71, 73] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5
  · subst q
    exact dead278 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead279 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead280 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead281 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead282 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead283 H h7 h13 h43 hnot13 hprime hstate

private def em285 : List ℕ := [1, 17, 19, 53, 59, 289, 323, 361, 901, 1003, 1007, 1121, 2809, 3127, 3481, 4913, 5491, 6137, 6859, 15317, 17051, 17119, 19057, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked285 : check [17, 19, 53, 59] 60 em285 = true := by
  decide +kernel

private theorem dead285 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 53, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 53, 59]) (lo := 60) (em := em285) (by decide) checked285

private def em286 : List ℕ := [1, 17, 19, 53, 61, 289, 323, 361, 901, 1007, 1037, 1159, 2809, 3233, 3721, 4913, 5491, 6137, 6859, 15317, 17119, 17629, 19133, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked286 : check [17, 19, 53, 61] 62 em286 = true := by
  decide +kernel

private theorem dead286 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 53, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 53, 61]) (lo := 62) (em := em286) (by decide) checked286

private def em287 : List ℕ := [1, 17, 19, 53, 67, 289, 323, 361, 901, 1007, 1139, 1273, 2809, 3551, 4489, 4913, 5491, 6137, 6859, 15317, 17119, 19133, 19363]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked287 : check [17, 19, 53, 67] 68 em287 = true := by
  decide +kernel

private theorem dead287 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 53, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 53, 67]) (lo := 68) (em := em287) (by decide) checked287

private def em288 : List ℕ := [1, 17, 19, 53, 71, 289, 323, 361, 901, 1007, 1207, 1349, 2809, 3763, 4913, 5041, 5491, 6137, 6859, 15317, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked288 : check [17, 19, 53, 71] 72 em288 = true := by
  decide +kernel

private theorem dead288 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 53, 71] 72 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 53, 71]) (lo := 72) (em := em288) (by decide) checked288

private def em289 : List ℕ := [1, 17, 19, 53, 73, 289, 323, 361, 901, 1007, 1241, 1387, 2809, 3869, 4913, 5329, 5491, 6137, 6859, 15317, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked289 : check [17, 19, 53, 73] 74 em289 = true := by
  decide +kernel

private theorem dead289 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 53, 73] 74 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 53, 73]) (lo := 74) (em := em289) (by decide) checked289

private def em290 : List ℕ := [1, 17, 19, 53, 79, 289, 323, 361, 901, 1007, 1343, 1501, 2809, 4187, 4913, 5491, 6137, 6241, 6859, 15317, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked290 : check [17, 19, 53, 79] 80 em290 = true := by
  decide +kernel

private theorem dead290 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 53, 79] 80 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 53, 79]) (lo := 80) (em := em290) (by decide) checked290

private def em291 : List ℕ := [1, 17, 19, 53, 83, 289, 323, 361, 901, 1007, 1411, 1577, 2809, 4399, 4913, 5491, 6137, 6859, 6889, 15317, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked291 : check [17, 19, 53, 83] 84 em291 = true := by
  decide +kernel

private theorem dead291 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 53, 83] 84 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 53, 83]) (lo := 84) (em := em291) (by decide) checked291

private def em292 : List ℕ := [1, 17, 19, 53, 89, 289, 323, 361, 901, 1007, 1513, 1691, 2809, 4717, 4913, 5491, 6137, 6859, 7921, 15317, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked292 : check [17, 19, 53, 89] 90 em292 = true := by
  decide +kernel

private theorem dead292 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 53, 89] 90 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 53, 89]) (lo := 90) (em := em292) (by decide) checked292

private def em293 : List ℕ := [1, 17, 19, 53, 289, 323, 361, 901, 1007, 2809, 4913, 5491, 6137, 6859, 15317, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked293 : check [17, 19, 53] 90 em293 = true := by
  decide +kernel

private theorem dead293 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 53] 54 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 53]) (lo := 90) (em := em293) (by decide) checked293) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([59, 61, 67, 71, 73, 79, 83, 89] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7
  · subst q
    exact dead285 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead286 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead287 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead288 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead289 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead290 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead291 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead292 H h7 h13 h43 hnot13 hprime hstate

private def em294 : List ℕ := [1, 17, 19, 59, 61, 289, 323, 361, 1003, 1037, 1121, 1159, 3481, 3599, 3721, 4913, 5491, 6137, 6859, 17051, 17629, 19057, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked294 : check [17, 19, 59, 61] 62 em294 = true := by
  decide +kernel

private theorem dead294 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 59, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 59, 61]) (lo := 62) (em := em294) (by decide) checked294

private def em295 : List ℕ := [1, 17, 19, 59, 67, 289, 323, 361, 1003, 1121, 1139, 1273, 3481, 3953, 4489, 4913, 5491, 6137, 6859, 17051, 19057, 19363]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked295 : check [17, 19, 59, 67] 68 em295 = true := by
  decide +kernel

private theorem dead295 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 59, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 59, 67]) (lo := 68) (em := em295) (by decide) checked295

private def em296 : List ℕ := [1, 17, 19, 59, 71, 289, 323, 361, 1003, 1121, 1207, 1349, 3481, 4189, 4913, 5041, 5491, 6137, 6859, 17051, 19057]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked296 : check [17, 19, 59, 71] 72 em296 = true := by
  decide +kernel

private theorem dead296 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 59, 71] 72 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 59, 71]) (lo := 72) (em := em296) (by decide) checked296

private def em297 : List ℕ := [1, 17, 19, 59, 289, 323, 361, 1003, 1121, 3481, 4913, 5491, 6137, 6859, 17051, 19057]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked297 : check [17, 19, 59] 72 em297 = true := by
  decide +kernel

private theorem dead297 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 59] 60 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 59]) (lo := 72) (em := em297) (by decide) checked297) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([61, 67, 71] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2
  · subst q
    exact dead294 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead295 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead296 H h7 h13 h43 hnot13 hprime hstate

private def em298 : List ℕ := [1, 17, 19, 61, 67, 289, 323, 361, 1037, 1139, 1159, 1273, 3721, 4087, 4489, 4913, 5491, 6137, 6859, 17629, 19363, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked298 : check [17, 19, 61, 67] 68 em298 = true := by
  decide +kernel

private theorem dead298 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 61, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 61, 67]) (lo := 68) (em := em298) (by decide) checked298

private def em299 : List ℕ := [1, 17, 19, 61, 71, 289, 323, 361, 1037, 1159, 1207, 1349, 3721, 4331, 4913, 5041, 5491, 6137, 6859, 17629, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked299 : check [17, 19, 61, 71] 72 em299 = true := by
  decide +kernel

private theorem dead299 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 61, 71] 72 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 61, 71]) (lo := 72) (em := em299) (by decide) checked299

private def em300 : List ℕ := [1, 17, 19, 61, 73, 289, 323, 361, 1037, 1159, 1241, 1387, 3721, 4453, 4913, 5329, 5491, 6137, 6859, 17629, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked300 : check [17, 19, 61, 73] 74 em300 = true := by
  decide +kernel

private theorem dead300 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 61, 73] 74 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 61, 73]) (lo := 74) (em := em300) (by decide) checked300

private def em301 : List ℕ := [1, 17, 19, 61, 289, 323, 361, 1037, 1159, 3721, 4913, 5491, 6137, 6859, 17629, 19703]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked301 : check [17, 19, 61] 77 em301 = true := by
  decide +kernel

private theorem dead301 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 61] 62 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 61]) (lo := 77) (em := em301) (by decide) checked301) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([67, 71, 73] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2
  · subst q
    exact dead298 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead299 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead300 H h7 h13 h43 hnot13 hprime hstate

private def em302 : List ℕ := [1, 17, 19, 67, 289, 323, 361, 1139, 1273, 4489, 4913, 5491, 6137, 6859, 19363]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked302 : check [17, 19, 67] 68 em302 = true := by
  decide +kernel

private theorem dead302 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 67]) (lo := 68) (em := em302) (by decide) checked302

private def em303 : List ℕ := [1, 17, 19, 71, 73, 289, 323, 361, 1207, 1241, 1349, 1387, 4913, 5041, 5183, 5329, 5491, 6137, 6859]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked303 : check [17, 19, 71, 73] 74 em303 = true := by
  decide +kernel

private theorem dead303 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 71, 73] 74 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 71, 73]) (lo := 74) (em := em303) (by decide) checked303

private def em304 : List ℕ := [1, 17, 19, 71, 289, 323, 361, 1207, 1349, 4913, 5041, 5491, 6137, 6859]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked304 : check [17, 19, 71] 77 em304 = true := by
  decide +kernel

private theorem dead304 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 71] 72 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 71]) (lo := 77) (em := em304) (by decide) checked304) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([73] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead303 H h7 h13 h43 hnot13 hprime hstate

private def em305 : List ℕ := [1, 17, 19, 73, 289, 323, 361, 1241, 1387, 4913, 5329, 5491, 6137, 6859]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked305 : check [17, 19, 73] 74 em305 = true := by
  decide +kernel

private theorem dead305 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 73] 74 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 73]) (lo := 74) (em := em305) (by decide) checked305

private def em306 : List ℕ := [1, 17, 19, 79, 83, 289, 323, 361, 1343, 1411, 1501, 1577, 4913, 5491, 6137, 6241, 6557, 6859, 6889]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked306 : check [17, 19, 79, 83] 84 em306 = true := by
  decide +kernel

private theorem dead306 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 79, 83] 84 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 79, 83]) (lo := 84) (em := em306) (by decide) checked306

private def em307 : List ℕ := [1, 17, 19, 79, 89, 289, 323, 361, 1343, 1501, 1513, 1691, 4913, 5491, 6137, 6241, 6859, 7031, 7921]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked307 : check [17, 19, 79, 89] 90 em307 = true := by
  decide +kernel

private theorem dead307 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 79, 89] 90 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 79, 89]) (lo := 90) (em := em307) (by decide) checked307

private def em308 : List ℕ := [1, 17, 19, 79, 97, 289, 323, 361, 1343, 1501, 1649, 1843, 4913, 5491, 6137, 6241, 6859, 7663, 9409]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked308 : check [17, 19, 79, 97] 98 em308 = true := by
  decide +kernel

private theorem dead308 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 79, 97] 98 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 79, 97]) (lo := 98) (em := em308) (by decide) checked308

private def em309 : List ℕ := [1, 17, 19, 79, 289, 323, 361, 1343, 1501, 4913, 5491, 6137, 6241, 6859]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked309 : check [17, 19, 79] 99 em309 = true := by
  decide +kernel

private theorem dead309 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 79] 80 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 79]) (lo := 99) (em := em309) (by decide) checked309) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([83, 89, 97] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2
  · subst q
    exact dead306 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead307 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead308 H h7 h13 h43 hnot13 hprime hstate

private def em310 : List ℕ := [1, 17, 19, 83, 289, 323, 361, 1411, 1577, 4913, 5491, 6137, 6859, 6889]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked310 : check [17, 19, 83] 85 em310 = true := by
  decide +kernel

private theorem dead310 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 83] 84 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19, 83]) (lo := 85) (em := em310) (by decide) checked310) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em311 : List ℕ := [1, 17, 19, 89, 289, 323, 361, 1513, 1691, 4913, 5491, 6137, 6859, 7921]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked311 : check [17, 19, 89] 90 em311 = true := by
  decide +kernel

private theorem dead311 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 89] 90 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 89]) (lo := 90) (em := em311) (by decide) checked311

private def em312 : List ℕ := [1, 17, 19, 97, 289, 323, 361, 1649, 1843, 4913, 5491, 6137, 6859, 9409]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked312 : check [17, 19, 97] 98 em312 = true := by
  decide +kernel

private theorem dead312 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 97] 98 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 97]) (lo := 98) (em := em312) (by decide) checked312

private def em313 : List ℕ := [1, 17, 19, 101, 289, 323, 361, 1717, 1919, 4913, 5491, 6137, 6859, 10201]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked313 : check [17, 19, 101] 102 em313 = true := by
  decide +kernel

private theorem dead313 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 101] 102 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 101]) (lo := 102) (em := em313) (by decide) checked313

private def em314 : List ℕ := [1, 17, 19, 103, 289, 323, 361, 1751, 1957, 4913, 5491, 6137, 6859, 10609]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked314 : check [17, 19, 103] 104 em314 = true := by
  decide +kernel

private theorem dead314 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 103] 104 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 19, 103]) (lo := 104) (em := em314) (by decide) checked314

private def em315 : List ℕ := [1, 17, 19, 289, 323, 361, 4913, 5491, 6137, 6859]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked315 : check [17, 19] 104 em315 = true := by
  decide +kernel

private theorem dead315 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19] 20 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 19]) (lo := 104) (em := em315) (by decide) checked315) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7 | hcase8 | hcase9 | hcase10 | hcase11 | hcase12 | hcase13 | hcase14 | hcase15 | hcase16 | hcase17 | hcase18
  · subst q
    exact dead233 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead250 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead254 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead257 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead270 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead277 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead284 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead293 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead297 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead301 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead302 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead304 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead305 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead309 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead310 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead311 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead312 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead313 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead314 H h7 h13 h43 hnot13 hprime hstate

private def em316 : List ℕ := [1, 17, 23, 29, 31, 289, 391, 493, 527, 529, 667, 713, 841, 899, 961, 4913, 6647, 8381, 8959, 8993, 11339, 12121, 12167, 14297, 15283, 15341, 16337, 16399, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked316 : check [17, 23, 29, 31] 32 em316 = true := by
  decide +kernel

private theorem dead316 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 23, 29, 31] 32 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 23, 29, 31]) (lo := 32) (em := em316) (by decide) checked316

private def em317 : List ℕ := [1, 17, 23, 29, 289, 391, 493, 529, 667, 841, 4913, 6647, 8381, 8993, 11339, 12167, 14297, 15341, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked317 : check [17, 23, 29] 37 em317 = true := by
  decide +kernel

private theorem dead317 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 23, 29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 23, 29]) (lo := 37) (em := em317) (by decide) checked317) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([31] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead316 H h7 h13 h43 hnot13 hprime hstate

private def em318 : List ℕ := [1, 17, 23, 31, 289, 391, 527, 529, 713, 961, 4913, 6647, 8959, 8993, 12121, 12167, 16337, 16399]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked318 : check [17, 23, 31] 32 em318 = true := by
  decide +kernel

private theorem dead318 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 23, 31] 32 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 23, 31]) (lo := 32) (em := em318) (by decide) checked318

private def em319 : List ℕ := [1, 17, 23, 37, 289, 391, 529, 629, 851, 1369, 4913, 6647, 8993, 10693, 12167, 14467, 19573]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked319 : check [17, 23, 37] 40 em319 = true := by
  decide +kernel

private theorem dead319 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 23, 37] 38 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 23, 37]) (lo := 40) (em := em319) (by decide) checked319) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em320 : List ℕ := [1, 17, 23, 41, 289, 391, 529, 697, 943, 1681, 4913, 6647, 8993, 11849, 12167, 16031]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked320 : check [17, 23, 41] 42 em320 = true := by
  decide +kernel

private theorem dead320 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 23, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 23, 41]) (lo := 42) (em := em320) (by decide) checked320

private def em321 : List ℕ := [1, 17, 23, 43, 289, 391, 529, 731, 989, 1849, 4913, 6647, 8993, 12167, 12427, 16813]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked321 : check [17, 23, 43] 44 em321 = true := by
  decide +kernel

private theorem dead321 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 23, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 23, 43]) (lo := 44) (em := em321) (by decide) checked321

private def em322 : List ℕ := [1, 17, 23, 47, 289, 391, 529, 799, 1081, 2209, 4913, 6647, 8993, 12167, 13583, 18377]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked322 : check [17, 23, 47] 48 em322 = true := by
  decide +kernel

private theorem dead322 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 23, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 23, 47]) (lo := 48) (em := em322) (by decide) checked322

private def em323 : List ℕ := [1, 17, 23, 289, 391, 529, 4913, 6647, 8993, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked323 : check [17, 23] 50 em323 = true := by
  decide +kernel

private theorem dead323 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 23] 24 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 23]) (lo := 50) (em := em323) (by decide) checked323) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([29, 31, 37, 41, 43, 47] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5
  · subst q
    exact dead317 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead318 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead319 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead320 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead321 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead322 H h7 h13 h43 hnot13 hprime hstate

private def em324 : List ℕ := [1, 17, 29, 31, 289, 493, 527, 841, 899, 961, 4913, 8381, 8959, 14297, 15283, 16337]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked324 : check [17, 29, 31] 32 em324 = true := by
  decide +kernel

private theorem dead324 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 29, 31] 32 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 29, 31]) (lo := 32) (em := em324) (by decide) checked324

private def em325 : List ℕ := [1, 17, 29, 37, 289, 493, 629, 841, 1073, 1369, 4913, 8381, 10693, 14297, 18241]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked325 : check [17, 29, 37] 40 em325 = true := by
  decide +kernel

private theorem dead325 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 29, 37] 38 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 29, 37]) (lo := 40) (em := em325) (by decide) checked325) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em326 : List ℕ := [1, 17, 29, 41, 289, 493, 697, 841, 1189, 1681, 4913, 8381, 11849, 14297]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked326 : check [17, 29, 41] 42 em326 = true := by
  decide +kernel

private theorem dead326 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 29, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 29, 41]) (lo := 42) (em := em326) (by decide) checked326

private def em327 : List ℕ := [1, 17, 29, 43, 289, 493, 731, 841, 1247, 1849, 4913, 8381, 12427, 14297]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked327 : check [17, 29, 43] 44 em327 = true := by
  decide +kernel

private theorem dead327 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 29, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 29, 43]) (lo := 44) (em := em327) (by decide) checked327

private def em328 : List ℕ := [1, 17, 29, 47, 289, 493, 799, 841, 1363, 2209, 4913, 8381, 13583, 14297]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked328 : check [17, 29, 47] 48 em328 = true := by
  decide +kernel

private theorem dead328 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 29, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 29, 47]) (lo := 48) (em := em328) (by decide) checked328

private def em329 : List ℕ := [1, 17, 29, 289, 493, 841, 4913, 8381, 14297]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked329 : check [17, 29] 50 em329 = true := by
  decide +kernel

private theorem dead329 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 29]) (lo := 50) (em := em329) (by decide) checked329) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([31, 37, 41, 43, 47] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4
  · subst q
    exact dead324 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead325 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead326 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead327 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead328 H h7 h13 h43 hnot13 hprime hstate

private def em330 : List ℕ := [1, 17, 31, 37, 289, 527, 629, 961, 1147, 1369, 4913, 8959, 10693, 16337, 19499]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked330 : check [17, 31, 37] 38 em330 = true := by
  decide +kernel

private theorem dead330 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 31, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 31, 37]) (lo := 38) (em := em330) (by decide) checked330

private def em331 : List ℕ := [1, 17, 31, 289, 527, 961, 4913, 8959, 16337]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked331 : check [17, 31] 39 em331 = true := by
  decide +kernel

private theorem dead331 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 31] 32 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 31]) (lo := 39) (em := em331) (by decide) checked331) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([37] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead330 H h7 h13 h43 hnot13 hprime hstate

private def em332 : List ℕ := [1, 17, 37, 41, 289, 629, 697, 1369, 1517, 1681, 4913, 10693, 11849]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked332 : check [17, 37, 41] 42 em332 = true := by
  decide +kernel

private theorem dead332 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 37, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 37, 41]) (lo := 42) (em := em332) (by decide) checked332

private def em333 : List ℕ := [1, 17, 37, 43, 289, 629, 731, 1369, 1591, 1849, 4913, 10693, 12427]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked333 : check [17, 37, 43] 44 em333 = true := by
  decide +kernel

private theorem dead333 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 37, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 37, 43]) (lo := 44) (em := em333) (by decide) checked333

private def em334 : List ℕ := [1, 17, 37, 47, 289, 629, 799, 1369, 1739, 2209, 4913, 10693, 13583]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked334 : check [17, 37, 47] 48 em334 = true := by
  decide +kernel

private theorem dead334 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 37, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 37, 47]) (lo := 48) (em := em334) (by decide) checked334

private def em335 : List ℕ := [1, 17, 37, 53, 289, 629, 901, 1369, 1961, 2809, 4913, 10693, 15317]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked335 : check [17, 37, 53] 54 em335 = true := by
  decide +kernel

private theorem dead335 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 37, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 37, 53]) (lo := 54) (em := em335) (by decide) checked335

private def em336 : List ℕ := [1, 17, 37, 289, 629, 1369, 4913, 10693]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked336 : check [17, 37] 54 em336 = true := by
  decide +kernel

private theorem dead336 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 37] 38 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 37]) (lo := 54) (em := em336) (by decide) checked336) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([41, 43, 47, 53] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3
  · subst q
    exact dead332 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead333 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead334 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead335 H h7 h13 h43 hnot13 hprime hstate

private def em337 : List ℕ := [1, 17, 41, 43, 289, 697, 731, 1681, 1763, 1849, 4913, 11849, 12427]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked337 : check [17, 41, 43] 44 em337 = true := by
  decide +kernel

private theorem dead337 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 41, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 41, 43]) (lo := 44) (em := em337) (by decide) checked337

private def em338 : List ℕ := [1, 17, 41, 47, 289, 697, 799, 1681, 1927, 2209, 4913, 11849, 13583]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked338 : check [17, 41, 47] 48 em338 = true := by
  decide +kernel

private theorem dead338 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 41, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 41, 47]) (lo := 48) (em := em338) (by decide) checked338

private def em339 : List ℕ := [1, 17, 41, 289, 697, 1681, 4913, 11849]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked339 : check [17, 41] 51 em339 = true := by
  decide +kernel

private theorem dead339 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 41] 42 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 41]) (lo := 51) (em := em339) (by decide) checked339) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([43, 47] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1
  · subst q
    exact dead337 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead338 H h7 h13 h43 hnot13 hprime hstate

private def em340 : List ℕ := [1, 17, 43, 47, 289, 731, 799, 1849, 2021, 2209, 4913, 12427, 13583]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked340 : check [17, 43, 47] 48 em340 = true := by
  decide +kernel

private theorem dead340 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 43, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 43, 47]) (lo := 48) (em := em340) (by decide) checked340

private def em341 : List ℕ := [1, 17, 43, 289, 731, 1849, 4913, 12427]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked341 : check [17, 43] 48 em341 = true := by
  decide +kernel

private theorem dead341 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 43] 44 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 43]) (lo := 48) (em := em341) (by decide) checked341) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([47] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead340 H h7 h13 h43 hnot13 hprime hstate

private def em342 : List ℕ := [1, 17, 47, 289, 799, 2209, 4913, 13583]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked342 : check [17, 47] 49 em342 = true := by
  decide +kernel

private theorem dead342 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 47] 48 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17, 47]) (lo := 49) (em := em342) (by decide) checked342) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em343 : List ℕ := [1, 17, 53, 289, 901, 2809, 4913, 15317]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked343 : check [17, 53] 54 em343 = true := by
  decide +kernel

private theorem dead343 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 53]) (lo := 54) (em := em343) (by decide) checked343

private def em344 : List ℕ := [1, 17, 59, 289, 1003, 3481, 4913, 17051]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked344 : check [17, 59] 60 em344 = true := by
  decide +kernel

private theorem dead344 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [17, 59]) (lo := 60) (em := em344) (by decide) checked344

private def em345 : List ℕ := [1, 17, 289, 4913]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked345 : check [17] 61 em345 = true := by
  decide +kernel

private theorem dead345 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17] 18 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [17]) (lo := 61) (em := em345) (by decide) checked345) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([19, 23, 29, 31, 37, 41, 43, 47, 53, 59] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7 | hcase8 | hcase9
  · subst q
    exact dead315 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead323 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead329 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead331 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead336 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead339 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead341 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead342 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead343 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead344 H h7 h13 h43 hnot13 hprime hstate

private def em346 : List ℕ := [1, 19, 23, 29, 31, 361, 437, 529, 551, 589, 667, 713, 841, 899, 961, 6859, 8303, 10051, 10469, 11191, 12167, 12673, 13547, 15341, 15979, 16399, 17081, 18259, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked346 : check [19, 23, 29, 31] 32 em346 = true := by
  decide +kernel

private theorem dead346 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 29, 31] 32 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 23, 29, 31]) (lo := 32) (em := em346) (by decide) checked346

private def em347 : List ℕ := [1, 19, 23, 29, 37, 361, 437, 529, 551, 667, 703, 841, 851, 1073, 1369, 6859, 8303, 10051, 10469, 12167, 12673, 13357, 15341, 15979, 16169, 19343, 19573]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked347 : check [19, 23, 29, 37] 38 em347 = true := by
  decide +kernel

private theorem dead347 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 29, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 23, 29, 37]) (lo := 38) (em := em347) (by decide) checked347

private def em348 : List ℕ := [1, 19, 23, 29, 41, 361, 437, 529, 551, 667, 779, 841, 943, 1189, 1681, 6859, 8303, 10051, 10469, 12167, 12673, 14801, 15341, 15979, 17917, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked348 : check [19, 23, 29, 41] 42 em348 = true := by
  decide +kernel

private theorem dead348 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 29, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 23, 29, 41]) (lo := 42) (em := em348) (by decide) checked348

private def em349 : List ℕ := [1, 19, 23, 29, 43, 361, 437, 529, 551, 667, 817, 841, 989, 1247, 1849, 6859, 8303, 10051, 10469, 12167, 12673, 15341, 15523, 15979, 18791, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked349 : check [19, 23, 29, 43] 44 em349 = true := by
  decide +kernel

private theorem dead349 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 29, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 23, 29, 43]) (lo := 44) (em := em349) (by decide) checked349

private def em350 : List ℕ := [1, 19, 23, 29, 47, 361, 437, 529, 551, 667, 841, 893, 1081, 1363, 2209, 6859, 8303, 10051, 10469, 12167, 12673, 15341, 15979, 16967, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked350 : check [19, 23, 29, 47] 48 em350 = true := by
  decide +kernel

private theorem dead350 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 29, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 23, 29, 47]) (lo := 48) (em := em350) (by decide) checked350

private def em351 : List ℕ := [1, 19, 23, 29, 53, 361, 437, 529, 551, 667, 841, 1007, 1219, 1537, 2809, 6859, 8303, 10051, 10469, 12167, 12673, 15341, 15979, 19133, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked351 : check [19, 23, 29, 53] 54 em351 = true := by
  decide +kernel

private theorem dead351 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 29, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 23, 29, 53]) (lo := 54) (em := em351) (by decide) checked351

private def em352 : List ℕ := [1, 19, 23, 29, 361, 437, 529, 551, 667, 841, 6859, 8303, 10051, 10469, 12167, 12673, 15341, 15979, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked352 : check [19, 23, 29] 54 em352 = true := by
  decide +kernel

private theorem dead352 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 23, 29]) (lo := 54) (em := em352) (by decide) checked352) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([31, 37, 41, 43, 47, 53] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5
  · subst q
    exact dead346 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead347 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead348 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead349 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead350 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead351 H h7 h13 h43 hnot13 hprime hstate

private def em353 : List ℕ := [1, 19, 23, 31, 361, 437, 529, 589, 713, 961, 6859, 8303, 10051, 11191, 12167, 13547, 16399, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked353 : check [19, 23, 31] 36 em353 = true := by
  decide +kernel

private theorem dead353 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 31] 32 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 23, 31]) (lo := 36) (em := em353) (by decide) checked353) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em354 : List ℕ := [1, 19, 23, 37, 361, 437, 529, 703, 851, 1369, 6859, 8303, 10051, 12167, 13357, 16169, 19573]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked354 : check [19, 23, 37] 38 em354 = true := by
  decide +kernel

private theorem dead354 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 23, 37]) (lo := 38) (em := em354) (by decide) checked354

private def em355 : List ℕ := [1, 19, 23, 41, 43, 361, 437, 529, 779, 817, 943, 989, 1681, 1763, 1849, 6859, 8303, 10051, 12167, 14801, 15523, 17917, 18791]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked355 : check [19, 23, 41, 43] 44 em355 = true := by
  decide +kernel

private theorem dead355 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 41, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 23, 41, 43]) (lo := 44) (em := em355) (by decide) checked355

private def em356 : List ℕ := [1, 19, 23, 41, 47, 361, 437, 529, 779, 893, 943, 1081, 1681, 1927, 2209, 6859, 8303, 10051, 12167, 14801, 16967, 17917]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked356 : check [19, 23, 41, 47] 48 em356 = true := by
  decide +kernel

private theorem dead356 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 41, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 23, 41, 47]) (lo := 48) (em := em356) (by decide) checked356

private def em357 : List ℕ := [1, 19, 23, 41, 53, 361, 437, 529, 779, 943, 1007, 1219, 1681, 2173, 2809, 6859, 8303, 10051, 12167, 14801, 17917, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked357 : check [19, 23, 41, 53] 54 em357 = true := by
  decide +kernel

private theorem dead357 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 41, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 23, 41, 53]) (lo := 54) (em := em357) (by decide) checked357

private def em358 : List ℕ := [1, 19, 23, 41, 361, 437, 529, 779, 943, 1681, 6859, 8303, 10051, 12167, 14801, 17917]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked358 : check [19, 23, 41] 56 em358 = true := by
  decide +kernel

private theorem dead358 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 41] 42 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 23, 41]) (lo := 56) (em := em358) (by decide) checked358) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([43, 47, 53] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2
  · subst q
    exact dead355 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead356 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead357 H h7 h13 h43 hnot13 hprime hstate

private def em359 : List ℕ := [1, 19, 23, 43, 47, 361, 437, 529, 817, 893, 989, 1081, 1849, 2021, 2209, 6859, 8303, 10051, 12167, 15523, 16967, 18791]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked359 : check [19, 23, 43, 47] 48 em359 = true := by
  decide +kernel

private theorem dead359 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 43, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 23, 43, 47]) (lo := 48) (em := em359) (by decide) checked359

private def em360 : List ℕ := [1, 19, 23, 43, 361, 437, 529, 817, 989, 1849, 6859, 8303, 10051, 12167, 15523, 18791]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked360 : check [19, 23, 43] 50 em360 = true := by
  decide +kernel

private theorem dead360 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 43] 44 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 23, 43]) (lo := 50) (em := em360) (by decide) checked360) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([47] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead359 H h7 h13 h43 hnot13 hprime hstate

private def em361 : List ℕ := [1, 19, 23, 47, 361, 437, 529, 893, 1081, 2209, 6859, 8303, 10051, 12167, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked361 : check [19, 23, 47] 52 em361 = true := by
  decide +kernel

private theorem dead361 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 47] 48 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 23, 47]) (lo := 52) (em := em361) (by decide) checked361) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em362 : List ℕ := [1, 19, 23, 53, 361, 437, 529, 1007, 1219, 2809, 6859, 8303, 10051, 12167, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked362 : check [19, 23, 53] 56 em362 = true := by
  decide +kernel

private theorem dead362 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 53] 54 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 23, 53]) (lo := 56) (em := em362) (by decide) checked362) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em363 : List ℕ := [1, 19, 23, 59, 361, 437, 529, 1121, 1357, 3481, 6859, 8303, 10051, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked363 : check [19, 23, 59] 60 em363 = true := by
  decide +kernel

private theorem dead363 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 23, 59]) (lo := 60) (em := em363) (by decide) checked363

private def em364 : List ℕ := [1, 19, 23, 61, 361, 437, 529, 1159, 1403, 3721, 6859, 8303, 10051, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked364 : check [19, 23, 61] 62 em364 = true := by
  decide +kernel

private theorem dead364 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 23, 61]) (lo := 62) (em := em364) (by decide) checked364

private def em365 : List ℕ := [1, 19, 23, 67, 361, 437, 529, 1273, 1541, 4489, 6859, 8303, 10051, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked365 : check [19, 23, 67] 68 em365 = true := by
  decide +kernel

private theorem dead365 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 23, 67]) (lo := 68) (em := em365) (by decide) checked365

private def em366 : List ℕ := [1, 19, 23, 361, 437, 529, 6859, 8303, 10051, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked366 : check [19, 23] 71 em366 = true := by
  decide +kernel

private theorem dead366 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23] 24 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 23]) (lo := 71) (em := em366) (by decide) checked366) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7 | hcase8 | hcase9
  · subst q
    exact dead352 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead353 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead354 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead358 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead360 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead361 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead362 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead363 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead364 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead365 H h7 h13 h43 hnot13 hprime hstate

private def em367 : List ℕ := [1, 19, 29, 31, 361, 551, 589, 841, 899, 961, 6859, 10469, 11191, 15979, 17081, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked367 : check [19, 29, 31] 36 em367 = true := by
  decide +kernel

private theorem dead367 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 29, 31] 32 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 29, 31]) (lo := 36) (em := em367) (by decide) checked367) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em368 : List ℕ := [1, 19, 29, 37, 361, 551, 703, 841, 1073, 1369, 6859, 10469, 13357, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked368 : check [19, 29, 37] 38 em368 = true := by
  decide +kernel

private theorem dead368 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 29, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 29, 37]) (lo := 38) (em := em368) (by decide) checked368

private def em369 : List ℕ := [1, 19, 29, 41, 43, 361, 551, 779, 817, 841, 1189, 1247, 1681, 1763, 1849, 6859, 10469, 14801, 15523, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked369 : check [19, 29, 41, 43] 44 em369 = true := by
  decide +kernel

private theorem dead369 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 29, 41, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 29, 41, 43]) (lo := 44) (em := em369) (by decide) checked369

private def em370 : List ℕ := [1, 19, 29, 41, 47, 361, 551, 779, 841, 893, 1189, 1363, 1681, 1927, 2209, 6859, 10469, 14801, 15979, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked370 : check [19, 29, 41, 47] 48 em370 = true := by
  decide +kernel

private theorem dead370 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 29, 41, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 29, 41, 47]) (lo := 48) (em := em370) (by decide) checked370

private def em371 : List ℕ := [1, 19, 29, 41, 53, 361, 551, 779, 841, 1007, 1189, 1537, 1681, 2173, 2809, 6859, 10469, 14801, 15979, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked371 : check [19, 29, 41, 53] 54 em371 = true := by
  decide +kernel

private theorem dead371 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 29, 41, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 29, 41, 53]) (lo := 54) (em := em371) (by decide) checked371

private def em372 : List ℕ := [1, 19, 29, 41, 361, 551, 779, 841, 1189, 1681, 6859, 10469, 14801, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked372 : check [19, 29, 41] 56 em372 = true := by
  decide +kernel

private theorem dead372 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 29, 41] 42 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 29, 41]) (lo := 56) (em := em372) (by decide) checked372) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([43, 47, 53] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2
  · subst q
    exact dead369 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead370 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead371 H h7 h13 h43 hnot13 hprime hstate

private def em373 : List ℕ := [1, 19, 29, 43, 47, 361, 551, 817, 841, 893, 1247, 1363, 1849, 2021, 2209, 6859, 10469, 15523, 15979, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked373 : check [19, 29, 43, 47] 48 em373 = true := by
  decide +kernel

private theorem dead373 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 29, 43, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 29, 43, 47]) (lo := 48) (em := em373) (by decide) checked373

private def em374 : List ℕ := [1, 19, 29, 43, 361, 551, 817, 841, 1247, 1849, 6859, 10469, 15523, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked374 : check [19, 29, 43] 49 em374 = true := by
  decide +kernel

private theorem dead374 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 29, 43] 44 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 29, 43]) (lo := 49) (em := em374) (by decide) checked374) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([47] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead373 H h7 h13 h43 hnot13 hprime hstate

private def em375 : List ℕ := [1, 19, 29, 47, 361, 551, 841, 893, 1363, 2209, 6859, 10469, 15979, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked375 : check [19, 29, 47] 50 em375 = true := by
  decide +kernel

private theorem dead375 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 29, 47] 48 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 29, 47]) (lo := 50) (em := em375) (by decide) checked375) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em376 : List ℕ := [1, 19, 29, 53, 361, 551, 841, 1007, 1537, 2809, 6859, 10469, 15979, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked376 : check [19, 29, 53] 54 em376 = true := by
  decide +kernel

private theorem dead376 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 29, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 29, 53]) (lo := 54) (em := em376) (by decide) checked376

private def em377 : List ℕ := [1, 19, 29, 59, 361, 551, 841, 1121, 1711, 3481, 6859, 10469, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked377 : check [19, 29, 59] 60 em377 = true := by
  decide +kernel

private theorem dead377 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 29, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 29, 59]) (lo := 60) (em := em377) (by decide) checked377

private def em378 : List ℕ := [1, 19, 29, 61, 361, 551, 841, 1159, 1769, 3721, 6859, 10469, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked378 : check [19, 29, 61] 62 em378 = true := by
  decide +kernel

private theorem dead378 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 29, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 29, 61]) (lo := 62) (em := em378) (by decide) checked378

private def em379 : List ℕ := [1, 19, 29, 67, 361, 551, 841, 1273, 1943, 4489, 6859, 10469, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked379 : check [19, 29, 67] 68 em379 = true := by
  decide +kernel

private theorem dead379 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 29, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 29, 67]) (lo := 68) (em := em379) (by decide) checked379

private def em380 : List ℕ := [1, 19, 29, 361, 551, 841, 6859, 10469, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked380 : check [19, 29] 70 em380 = true := by
  decide +kernel

private theorem dead380 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 29]) (lo := 70) (em := em380) (by decide) checked380) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7 | hcase8
  · subst q
    exact dead367 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead368 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead372 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead374 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead375 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead376 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead377 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead378 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead379 H h7 h13 h43 hnot13 hprime hstate

private def em381 : List ℕ := [1, 19, 31, 37, 361, 589, 703, 961, 1147, 1369, 6859, 11191, 13357, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked381 : check [19, 31, 37] 38 em381 = true := by
  decide +kernel

private theorem dead381 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 31, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 31, 37]) (lo := 38) (em := em381) (by decide) checked381

private def em382 : List ℕ := [1, 19, 31, 41, 361, 589, 779, 961, 1271, 1681, 6859, 11191, 14801, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked382 : check [19, 31, 41] 42 em382 = true := by
  decide +kernel

private theorem dead382 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 31, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 31, 41]) (lo := 42) (em := em382) (by decide) checked382

private def em383 : List ℕ := [1, 19, 31, 43, 361, 589, 817, 961, 1333, 1849, 6859, 11191, 15523, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked383 : check [19, 31, 43] 44 em383 = true := by
  decide +kernel

private theorem dead383 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 31, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 31, 43]) (lo := 44) (em := em383) (by decide) checked383

private def em384 : List ℕ := [1, 19, 31, 47, 361, 589, 893, 961, 1457, 2209, 6859, 11191, 16967, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked384 : check [19, 31, 47] 48 em384 = true := by
  decide +kernel

private theorem dead384 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 31, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 31, 47]) (lo := 48) (em := em384) (by decide) checked384

private def em385 : List ℕ := [1, 19, 31, 361, 589, 961, 6859, 11191, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked385 : check [19, 31] 49 em385 = true := by
  decide +kernel

private theorem dead385 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 31] 32 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 31]) (lo := 49) (em := em385) (by decide) checked385) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([37, 41, 43, 47] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3
  · subst q
    exact dead381 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead382 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead383 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead384 H h7 h13 h43 hnot13 hprime hstate

private def em386 : List ℕ := [1, 19, 37, 41, 361, 703, 779, 1369, 1517, 1681, 6859, 13357, 14801]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked386 : check [19, 37, 41] 42 em386 = true := by
  decide +kernel

private theorem dead386 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 37, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 37, 41]) (lo := 42) (em := em386) (by decide) checked386

private def em387 : List ℕ := [1, 19, 37, 43, 361, 703, 817, 1369, 1591, 1849, 6859, 13357, 15523]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked387 : check [19, 37, 43] 44 em387 = true := by
  decide +kernel

private theorem dead387 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 37, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 37, 43]) (lo := 44) (em := em387) (by decide) checked387

private def em388 : List ℕ := [1, 19, 37, 47, 361, 703, 893, 1369, 1739, 2209, 6859, 13357, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked388 : check [19, 37, 47] 48 em388 = true := by
  decide +kernel

private theorem dead388 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 37, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 37, 47]) (lo := 48) (em := em388) (by decide) checked388

private def em389 : List ℕ := [1, 19, 37, 361, 703, 1369, 6859, 13357]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked389 : check [19, 37] 49 em389 = true := by
  decide +kernel

private theorem dead389 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 37] 38 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 37]) (lo := 49) (em := em389) (by decide) checked389) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([41, 43, 47] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2
  · subst q
    exact dead386 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead387 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead388 H h7 h13 h43 hnot13 hprime hstate

private def em390 : List ℕ := [1, 19, 41, 43, 47, 361, 779, 817, 893, 1681, 1763, 1849, 1927, 2021, 2209, 6859, 14801, 15523, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked390 : check [19, 41, 43, 47] 48 em390 = true := by
  decide +kernel

private theorem dead390 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 41, 43, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 41, 43, 47]) (lo := 48) (em := em390) (by decide) checked390

private def em391 : List ℕ := [1, 19, 41, 43, 361, 779, 817, 1681, 1763, 1849, 6859, 14801, 15523]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked391 : check [19, 41, 43] 50 em391 = true := by
  decide +kernel

private theorem dead391 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 41, 43] 44 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 41, 43]) (lo := 50) (em := em391) (by decide) checked391) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([47] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead390 H h7 h13 h43 hnot13 hprime hstate

private def em392 : List ℕ := [1, 19, 41, 47, 361, 779, 893, 1681, 1927, 2209, 6859, 14801, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked392 : check [19, 41, 47] 52 em392 = true := by
  decide +kernel

private theorem dead392 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 41, 47] 48 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 41, 47]) (lo := 52) (em := em392) (by decide) checked392) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em393 : List ℕ := [1, 19, 41, 53, 361, 779, 1007, 1681, 2173, 2809, 6859, 14801, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked393 : check [19, 41, 53] 56 em393 = true := by
  decide +kernel

private theorem dead393 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 41, 53] 54 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 41, 53]) (lo := 56) (em := em393) (by decide) checked393) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em394 : List ℕ := [1, 19, 41, 59, 361, 779, 1121, 1681, 2419, 3481, 6859, 14801]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked394 : check [19, 41, 59] 60 em394 = true := by
  decide +kernel

private theorem dead394 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 41, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 41, 59]) (lo := 60) (em := em394) (by decide) checked394

private def em395 : List ℕ := [1, 19, 41, 61, 361, 779, 1159, 1681, 2501, 3721, 6859, 14801]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked395 : check [19, 41, 61] 62 em395 = true := by
  decide +kernel

private theorem dead395 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 41, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 41, 61]) (lo := 62) (em := em395) (by decide) checked395

private def em396 : List ℕ := [1, 19, 41, 67, 361, 779, 1273, 1681, 2747, 4489, 6859, 14801]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked396 : check [19, 41, 67] 68 em396 = true := by
  decide +kernel

private theorem dead396 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 41, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 41, 67]) (lo := 68) (em := em396) (by decide) checked396

private def em397 : List ℕ := [1, 19, 41, 71, 361, 779, 1349, 1681, 2911, 5041, 6859, 14801]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked397 : check [19, 41, 71] 72 em397 = true := by
  decide +kernel

private theorem dead397 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 41, 71] 72 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 41, 71]) (lo := 72) (em := em397) (by decide) checked397

private def em398 : List ℕ := [1, 19, 41, 361, 779, 1681, 6859, 14801]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked398 : check [19, 41] 72 em398 = true := by
  decide +kernel

private theorem dead398 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 41] 42 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 41]) (lo := 72) (em := em398) (by decide) checked398) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([43, 47, 53, 59, 61, 67, 71] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6
  · subst q
    exact dead391 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead392 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead393 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead394 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead395 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead396 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead397 H h7 h13 h43 hnot13 hprime hstate

private def em399 : List ℕ := [1, 19, 43, 47, 361, 817, 893, 1849, 2021, 2209, 6859, 15523, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked399 : check [19, 43, 47] 48 em399 = true := by
  decide +kernel

private theorem dead399 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 43, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 43, 47]) (lo := 48) (em := em399) (by decide) checked399

private def em400 : List ℕ := [1, 19, 43, 53, 361, 817, 1007, 1849, 2279, 2809, 6859, 15523, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked400 : check [19, 43, 53] 54 em400 = true := by
  decide +kernel

private theorem dead400 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 43, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 43, 53]) (lo := 54) (em := em400) (by decide) checked400

private def em401 : List ℕ := [1, 19, 43, 59, 361, 817, 1121, 1849, 2537, 3481, 6859, 15523]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked401 : check [19, 43, 59] 60 em401 = true := by
  decide +kernel

private theorem dead401 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 43, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 43, 59]) (lo := 60) (em := em401) (by decide) checked401

private def em402 : List ℕ := [1, 19, 43, 61, 361, 817, 1159, 1849, 2623, 3721, 6859, 15523]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked402 : check [19, 43, 61] 62 em402 = true := by
  decide +kernel

private theorem dead402 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 43, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 43, 61]) (lo := 62) (em := em402) (by decide) checked402

private def em403 : List ℕ := [1, 19, 43, 361, 817, 1849, 6859, 15523]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked403 : check [19, 43] 65 em403 = true := by
  decide +kernel

private theorem dead403 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 43] 44 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 43]) (lo := 65) (em := em403) (by decide) checked403) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([47, 53, 59, 61] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3
  · subst q
    exact dead399 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead400 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead401 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead402 H h7 h13 h43 hnot13 hprime hstate

private def em404 : List ℕ := [1, 19, 47, 53, 361, 893, 1007, 2209, 2491, 2809, 6859, 16967, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked404 : check [19, 47, 53] 54 em404 = true := by
  decide +kernel

private theorem dead404 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 47, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 47, 53]) (lo := 54) (em := em404) (by decide) checked404

private def em405 : List ℕ := [1, 19, 47, 59, 361, 893, 1121, 2209, 2773, 3481, 6859, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked405 : check [19, 47, 59] 60 em405 = true := by
  decide +kernel

private theorem dead405 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 47, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 47, 59]) (lo := 60) (em := em405) (by decide) checked405

private def em406 : List ℕ := [1, 19, 47, 61, 361, 893, 1159, 2209, 2867, 3721, 6859, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked406 : check [19, 47, 61] 62 em406 = true := by
  decide +kernel

private theorem dead406 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 47, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 47, 61]) (lo := 62) (em := em406) (by decide) checked406

private def em407 : List ℕ := [1, 19, 47, 361, 893, 2209, 6859, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked407 : check [19, 47] 66 em407 = true := by
  decide +kernel

private theorem dead407 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 47] 48 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 47]) (lo := 66) (em := em407) (by decide) checked407) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([53, 59, 61] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2
  · subst q
    exact dead404 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead405 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead406 H h7 h13 h43 hnot13 hprime hstate

private def em408 : List ℕ := [1, 19, 53, 59, 361, 1007, 1121, 2809, 3127, 3481, 6859, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked408 : check [19, 53, 59] 60 em408 = true := by
  decide +kernel

private theorem dead408 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 53, 59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 53, 59]) (lo := 60) (em := em408) (by decide) checked408

private def em409 : List ℕ := [1, 19, 53, 61, 361, 1007, 1159, 2809, 3233, 3721, 6859, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked409 : check [19, 53, 61] 62 em409 = true := by
  decide +kernel

private theorem dead409 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 53, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 53, 61]) (lo := 62) (em := em409) (by decide) checked409

private def em410 : List ℕ := [1, 19, 53, 67, 361, 1007, 1273, 2809, 3551, 4489, 6859, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked410 : check [19, 53, 67] 68 em410 = true := by
  decide +kernel

private theorem dead410 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 53, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 53, 67]) (lo := 68) (em := em410) (by decide) checked410

private def em411 : List ℕ := [1, 19, 53, 361, 1007, 2809, 6859, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked411 : check [19, 53] 71 em411 = true := by
  decide +kernel

private theorem dead411 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 53] 54 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 53]) (lo := 71) (em := em411) (by decide) checked411) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([59, 61, 67] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2
  · subst q
    exact dead408 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead409 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead410 H h7 h13 h43 hnot13 hprime hstate

private def em412 : List ℕ := [1, 19, 59, 61, 361, 1121, 1159, 3481, 3599, 3721, 6859]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked412 : check [19, 59, 61] 62 em412 = true := by
  decide +kernel

private theorem dead412 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 59, 61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 59, 61]) (lo := 62) (em := em412) (by decide) checked412

private def em413 : List ℕ := [1, 19, 59, 361, 1121, 3481, 6859]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked413 : check [19, 59] 64 em413 = true := by
  decide +kernel

private theorem dead413 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 59] 60 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 59]) (lo := 64) (em := em413) (by decide) checked413) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([61] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead412 H h7 h13 h43 hnot13 hprime hstate

private def em414 : List ℕ := [1, 19, 61, 361, 1159, 3721, 6859]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked414 : check [19, 61] 67 em414 = true := by
  decide +kernel

private theorem dead414 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 61] 62 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19, 61]) (lo := 67) (em := em414) (by decide) checked414) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em415 : List ℕ := [1, 19, 67, 361, 1273, 4489, 6859]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked415 : check [19, 67] 68 em415 = true := by
  decide +kernel

private theorem dead415 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 67]) (lo := 68) (em := em415) (by decide) checked415

private def em416 : List ℕ := [1, 19, 71, 361, 1349, 5041, 6859]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked416 : check [19, 71] 72 em416 = true := by
  decide +kernel

private theorem dead416 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 71] 72 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 71]) (lo := 72) (em := em416) (by decide) checked416

private def em417 : List ℕ := [1, 19, 73, 361, 1387, 5329, 6859]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked417 : check [19, 73] 74 em417 = true := by
  decide +kernel

private theorem dead417 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 73] 74 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 73]) (lo := 74) (em := em417) (by decide) checked417

private def em418 : List ℕ := [1, 19, 79, 361, 1501, 6241, 6859]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked418 : check [19, 79] 80 em418 = true := by
  decide +kernel

private theorem dead418 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 79] 80 → False := by
  exact cutoff H h7 h13 h43 (fixed := [19, 79]) (lo := 80) (em := em418) (by decide) checked418

private def em419 : List ℕ := [1, 19, 361, 6859]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked419 : check [19] 83 em419 = true := by
  decide +kernel

private theorem dead419 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19] 20 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [19]) (lo := 83) (em := em419) (by decide) checked419) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7 | hcase8 | hcase9 | hcase10 | hcase11 | hcase12 | hcase13
  · subst q
    exact dead366 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead380 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead385 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead389 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead398 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead403 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead407 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead411 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead413 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead414 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead415 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead416 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead417 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead418 H h7 h13 h43 hnot13 hprime hstate

private def em420 : List ℕ := [1, 23, 29, 31, 529, 667, 713, 841, 899, 961, 12167, 15341, 16399, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked420 : check [23, 29, 31] 32 em420 = true := by
  decide +kernel

private theorem dead420 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [23, 29, 31] 32 → False := by
  exact cutoff H h7 h13 h43 (fixed := [23, 29, 31]) (lo := 32) (em := em420) (by decide) checked420

private def em421 : List ℕ := [1, 23, 29, 37, 529, 667, 841, 851, 1073, 1369, 12167, 15341, 19343, 19573]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked421 : check [23, 29, 37] 38 em421 = true := by
  decide +kernel

private theorem dead421 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [23, 29, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [23, 29, 37]) (lo := 38) (em := em421) (by decide) checked421

private def em422 : List ℕ := [1, 23, 29, 529, 667, 841, 12167, 15341, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked422 : check [23, 29] 41 em422 = true := by
  decide +kernel

private theorem dead422 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [23, 29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [23, 29]) (lo := 41) (em := em422) (by decide) checked422) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([31, 37] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1
  · subst q
    exact dead420 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead421 H h7 h13 h43 hnot13 hprime hstate

private def em423 : List ℕ := [1, 23, 31, 529, 713, 961, 12167, 16399]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked423 : check [23, 31] 34 em423 = true := by
  decide +kernel

private theorem dead423 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [23, 31] 32 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [23, 31]) (lo := 34) (em := em423) (by decide) checked423) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em424 : List ℕ := [1, 23, 37, 41, 529, 851, 943, 1369, 1517, 1681, 12167, 19573]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked424 : check [23, 37, 41] 42 em424 = true := by
  decide +kernel

private theorem dead424 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [23, 37, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [23, 37, 41]) (lo := 42) (em := em424) (by decide) checked424

private def em425 : List ℕ := [1, 23, 37, 43, 529, 851, 989, 1369, 1591, 1849, 12167, 19573]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked425 : check [23, 37, 43] 44 em425 = true := by
  decide +kernel

private theorem dead425 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [23, 37, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [23, 37, 43]) (lo := 44) (em := em425) (by decide) checked425

private def em426 : List ℕ := [1, 23, 37, 529, 851, 1369, 12167, 19573]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked426 : check [23, 37] 44 em426 = true := by
  decide +kernel

private theorem dead426 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [23, 37] 38 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [23, 37]) (lo := 44) (em := em426) (by decide) checked426) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([41, 43] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1
  · subst q
    exact dead424 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead425 H h7 h13 h43 hnot13 hprime hstate

private def em427 : List ℕ := [1, 23, 41, 529, 943, 1681, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked427 : check [23, 41] 42 em427 = true := by
  decide +kernel

private theorem dead427 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [23, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [23, 41]) (lo := 42) (em := em427) (by decide) checked427

private def em428 : List ℕ := [1, 23, 43, 529, 989, 1849, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked428 : check [23, 43] 44 em428 = true := by
  decide +kernel

private theorem dead428 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [23, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [23, 43]) (lo := 44) (em := em428) (by decide) checked428

private def em429 : List ℕ := [1, 23, 47, 529, 1081, 2209, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked429 : check [23, 47] 48 em429 = true := by
  decide +kernel

private theorem dead429 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [23, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [23, 47]) (lo := 48) (em := em429) (by decide) checked429

private def em430 : List ℕ := [1, 23, 529, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked430 : check [23] 51 em430 = true := by
  decide +kernel

private theorem dead430 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [23] 24 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [23]) (lo := 51) (em := em430) (by decide) checked430) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([29, 31, 37, 41, 43, 47] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5
  · subst q
    exact dead422 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead423 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead426 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead427 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead428 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead429 H h7 h13 h43 hnot13 hprime hstate

private def em431 : List ℕ := [1, 29, 31, 841, 899, 961]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked431 : check [29, 31] 33 em431 = true := by
  decide +kernel

private theorem dead431 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [29, 31] 32 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [29, 31]) (lo := 33) (em := em431) (by decide) checked431) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em432 : List ℕ := [1, 29, 37, 41, 841, 1073, 1189, 1369, 1517, 1681]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked432 : check [29, 37, 41] 42 em432 = true := by
  decide +kernel

private theorem dead432 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [29, 37, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [29, 37, 41]) (lo := 42) (em := em432) (by decide) checked432

private def em433 : List ℕ := [1, 29, 37, 43, 841, 1073, 1247, 1369, 1591, 1849]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked433 : check [29, 37, 43] 44 em433 = true := by
  decide +kernel

private theorem dead433 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [29, 37, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [29, 37, 43]) (lo := 44) (em := em433) (by decide) checked433

private def em434 : List ℕ := [1, 29, 37, 841, 1073, 1369]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked434 : check [29, 37] 44 em434 = true := by
  decide +kernel

private theorem dead434 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [29, 37] 38 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [29, 37]) (lo := 44) (em := em434) (by decide) checked434) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([41, 43] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1
  · subst q
    exact dead432 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead433 H h7 h13 h43 hnot13 hprime hstate

private def em435 : List ℕ := [1, 29, 41, 841, 1189, 1681]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked435 : check [29, 41] 42 em435 = true := by
  decide +kernel

private theorem dead435 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [29, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [29, 41]) (lo := 42) (em := em435) (by decide) checked435

private def em436 : List ℕ := [1, 29, 43, 841, 1247, 1849]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked436 : check [29, 43] 44 em436 = true := by
  decide +kernel

private theorem dead436 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [29, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [29, 43]) (lo := 44) (em := em436) (by decide) checked436

private def em437 : List ℕ := [1, 29, 47, 841, 1363, 2209]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked437 : check [29, 47] 48 em437 = true := by
  decide +kernel

private theorem dead437 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [29, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [29, 47]) (lo := 48) (em := em437) (by decide) checked437

private def em438 : List ℕ := [1, 29, 841]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked438 : check [29] 51 em438 = true := by
  decide +kernel

private theorem dead438 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [29]) (lo := 51) (em := em438) (by decide) checked438) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([31, 37, 41, 43, 47] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4
  · subst q
    exact dead431 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead434 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead435 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead436 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead437 H h7 h13 h43 hnot13 hprime hstate

private def em439 : List ℕ := [1, 31, 37, 961, 1147, 1369]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked439 : check [31, 37] 38 em439 = true := by
  decide +kernel

private theorem dead439 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [31, 37] 38 → False := by
  exact cutoff H h7 h13 h43 (fixed := [31, 37]) (lo := 38) (em := em439) (by decide) checked439

private def em440 : List ℕ := [1, 31, 41, 961, 1271, 1681]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked440 : check [31, 41] 42 em440 = true := by
  decide +kernel

private theorem dead440 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [31, 41] 42 → False := by
  exact cutoff H h7 h13 h43 (fixed := [31, 41]) (lo := 42) (em := em440) (by decide) checked440

private def em441 : List ℕ := [1, 31, 961]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked441 : check [31] 42 em441 = true := by
  decide +kernel

private theorem dead441 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [31] 32 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [31]) (lo := 42) (em := em441) (by decide) checked441) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([37, 41] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1
  · subst q
    exact dead439 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead440 H h7 h13 h43 hnot13 hprime hstate

private def em442 : List ℕ := [1, 37, 41, 43, 1369, 1517, 1591, 1681, 1763, 1849]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked442 : check [37, 41, 43] 44 em442 = true := by
  decide +kernel

private theorem dead442 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [37, 41, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [37, 41, 43]) (lo := 44) (em := em442) (by decide) checked442

private def em443 : List ℕ := [1, 37, 41, 1369, 1517, 1681]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked443 : check [37, 41] 45 em443 = true := by
  decide +kernel

private theorem dead443 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [37, 41] 42 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [37, 41]) (lo := 45) (em := em443) (by decide) checked443) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([43] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead442 H h7 h13 h43 hnot13 hprime hstate

private def em444 : List ℕ := [1, 37, 43, 1369, 1591, 1849]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked444 : check [37, 43] 44 em444 = true := by
  decide +kernel

private theorem dead444 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [37, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [37, 43]) (lo := 44) (em := em444) (by decide) checked444

private def em445 : List ℕ := [1, 37, 47, 1369, 1739, 2209]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked445 : check [37, 47] 48 em445 = true := by
  decide +kernel

private theorem dead445 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [37, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [37, 47]) (lo := 48) (em := em445) (by decide) checked445

private def em446 : List ℕ := [1, 37, 53, 1369, 1961, 2809]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked446 : check [37, 53] 54 em446 = true := by
  decide +kernel

private theorem dead446 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [37, 53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [37, 53]) (lo := 54) (em := em446) (by decide) checked446

private def em447 : List ℕ := [1, 37, 1369]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked447 : check [37] 54 em447 = true := by
  decide +kernel

private theorem dead447 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [37] 38 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [37]) (lo := 54) (em := em447) (by decide) checked447) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([41, 43, 47, 53] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3
  · subst q
    exact dead443 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead444 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead445 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead446 H h7 h13 h43 hnot13 hprime hstate

private def em448 : List ℕ := [1, 41, 43, 1681, 1763, 1849]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked448 : check [41, 43] 44 em448 = true := by
  decide +kernel

private theorem dead448 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [41, 43] 44 → False := by
  exact cutoff H h7 h13 h43 (fixed := [41, 43]) (lo := 44) (em := em448) (by decide) checked448

private def em449 : List ℕ := [1, 41, 47, 1681, 1927, 2209]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked449 : check [41, 47] 48 em449 = true := by
  decide +kernel

private theorem dead449 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [41, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [41, 47]) (lo := 48) (em := em449) (by decide) checked449

private def em450 : List ℕ := [1, 41, 1681]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked450 : check [41] 52 em450 = true := by
  decide +kernel

private theorem dead450 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [41] 42 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [41]) (lo := 52) (em := em450) (by decide) checked450) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([43, 47] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1
  · subst q
    exact dead448 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead449 H h7 h13 h43 hnot13 hprime hstate

private def em451 : List ℕ := [1, 43, 47, 1849, 2021, 2209]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked451 : check [43, 47] 48 em451 = true := by
  decide +kernel

private theorem dead451 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [43, 47] 48 → False := by
  exact cutoff H h7 h13 h43 (fixed := [43, 47]) (lo := 48) (em := em451) (by decide) checked451

private def em452 : List ℕ := [1, 43, 1849]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked452 : check [43] 49 em452 = true := by
  decide +kernel

private theorem dead452 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [43] 44 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [43]) (lo := 49) (em := em452) (by decide) checked452) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([47] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead451 H h7 h13 h43 hnot13 hprime hstate

private def em453 : List ℕ := [1, 47, 2209]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked453 : check [47] 49 em453 = true := by
  decide +kernel

private theorem dead453 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [47] 48 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := [47]) (lo := 49) (em := em453) (by decide) checked453) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em454 : List ℕ := [1, 53, 2809]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked454 : check [53] 54 em454 = true := by
  decide +kernel

private theorem dead454 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [53] 54 → False := by
  exact cutoff H h7 h13 h43 (fixed := [53]) (lo := 54) (em := em454) (by decide) checked454

private def em455 : List ℕ := [1, 59, 3481]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked455 : check [59] 60 em455 = true := by
  decide +kernel

private theorem dead455 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [59] 60 → False := by
  exact cutoff H h7 h13 h43 (fixed := [59]) (lo := 60) (em := em455) (by decide) checked455

private def em456 : List ℕ := [1, 61, 3721]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked456 : check [61] 62 em456 = true := by
  decide +kernel

private theorem dead456 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [61] 62 → False := by
  exact cutoff H h7 h13 h43 (fixed := [61]) (lo := 62) (em := em456) (by decide) checked456

private def em457 : List ℕ := [1, 67, 4489]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked457 : check [67] 68 em457 = true := by
  decide +kernel

private theorem dead457 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [67] 68 → False := by
  exact cutoff H h7 h13 h43 (fixed := [67]) (lo := 68) (em := em457) (by decide) checked457

private def em458 : List ℕ := [1, 71, 5041]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked458 : check [71] 72 em458 = true := by
  decide +kernel

private theorem dead458 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [71] 72 → False := by
  exact cutoff H h7 h13 h43 (fixed := [71]) (lo := 72) (em := em458) (by decide) checked458

private def em459 : List ℕ := [1, 73, 5329]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked459 : check [73] 74 em459 = true := by
  decide +kernel

private theorem dead459 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [73] 74 → False := by
  exact cutoff H h7 h13 h43 (fixed := [73]) (lo := 74) (em := em459) (by decide) checked459

private def em460 : List ℕ := [1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked460 : check [] 79 em460 = true := by
  decide +kernel

private theorem dead460 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) (h43 : 43 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [] 11 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h7 h13 h43 (fixed := []) (lo := 79) (em := em460) (by decide) checked460) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7 | hcase8 | hcase9 | hcase10 | hcase11 | hcase12 | hcase13 | hcase14 | hcase15
  · subst q
    exact dead207 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead345 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead419 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead430 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead438 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead441 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead447 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead450 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead452 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead453 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead454 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead455 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead456 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead457 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead458 H h7 h13 h43 hnot13 hprime hstate
  · subst q
    exact dead459 H h7 h13 h43 hnot13 hprime hstate

theorem ordinary_forty_three_mem {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) : 43 ∈ Ordinary n S := by
  classical
  by_contra hn43
  have hnot13 : 13 ∉ S := fun h => (Finset.mem_filter.mp h13).2
    (Finset.mem_insert_of_mem h)
  have hS := (Erdos1052FiveRepeatAllCore.basic_facts H).1
  apply dead460 H h7 h13 hn43 hnot13 (fun q hq => (hS q hq).1)
  refine ⟨by simp, ?_⟩
  intro q hq _
  obtain ⟨hp, hge⟩ := hS q hq
  by_contra hlt
  have heq : q = 7 := by
    interval_cases q <;> norm_num at hp <;> norm_num
  exact h7 (heq ▸ hq)

theorem eleven_mem {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∈ Ordinary n S) : 11 ∈ S :=
  Erdos1052FiveRepeatOrdinaryStructure.ordinary_forty_three_forces_eleven H
    (ordinary_forty_three_mem H h7 h13)

end Erdos1052FiveRepeatForceOrdinary43

#print axioms Erdos1052FiveRepeatForceOrdinary43.ordinary_forty_three_mem
#print axioms Erdos1052FiveRepeatForceOrdinary43.eleven_mem

namespace Erdos1052FiveRepeatOrdinaryFortyThreeDiagnostic
/-- Conditional normalization: ordinary13 is an explicit prerequisite, not a
new axiom. No prime bound, exponent19 bound, or excluded repeated181 is used. -/
theorem conditional_exact :
    ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
      n.factorization 3 = 1 → ¬ 5 ∣ n → padicValNat 2 n % 2 = 1 →
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card = 5 →
      7 ∉ S → 13 ∈ Erdos1052FiveRepeatNoOrdinary13.Ordinary n S →
      43 ∈ Erdos1052FiveRepeatNoOrdinary13.Ordinary n S ∧ 11 ∈ S := by
  intro n S hn h3 hn5 haodd hS hcard h7 h13
  let H : Erdos1052FiveRepeatAllCore.Hyp n S := ⟨hn, h3, hn5, haodd, hS, hcard⟩
  exact ⟨Erdos1052FiveRepeatForceOrdinary43.ordinary_forty_three_mem H h7 h13,
    Erdos1052FiveRepeatForceOrdinary43.eleven_mem H h7 h13⟩
end Erdos1052FiveRepeatOrdinaryFortyThreeDiagnostic

#print axioms Erdos1052FiveRepeatOrdinaryFortyThreeDiagnostic.conditional_exact
