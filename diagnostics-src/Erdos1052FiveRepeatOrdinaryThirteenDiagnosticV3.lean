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
#print axioms Erdos1052FiveRepeatAllCore.check_refutes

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

#print axioms Erdos1052FiveRepeatPrefix.initial_seven
#print axioms Erdos1052FiveRepeatPrefix.refute_by_next
#print axioms Erdos1052FiveRepeatPrefix.remainder

/-! Complete finite exclusion of repeated prime seven under the all-five
hypotheses. Credit: @DPS0340 / accepted PR78127 for the weight table and forest
bound; the all-five correction is provided by the separate public core.

Append FiveRepeatPrefix and FiveRepeatAllCore before this module. The 33
literal cutoff checks and 13 least-prime partitions cover the complete seven
branch without a global upper bound on repeated primes. This source is staged
for remote kernel checking; no local Lean execution is asserted.
-/
namespace Erdos1052FiveRepeatSevenExclusion
open Erdos1052FiveRepeatPrefix
open Erdos1052FiveRepeatAllCore (Hyp check)

private theorem cutoff {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    {fixed em : List ℕ} {lo : ℕ} (hnd : fixed.Nodup)
    (hc : check fixed lo em = true) (hs : Prefix S fixed lo) : False := by
  classical
  obtain ⟨hdisj, hunion, hlo⟩ := remainder hs
  exact Erdos1052FiveRepeatAllCore.check_refutes H fixed
    (S \ fixed.toFinset) lo em hnd hdisj hunion hlo hc

private def em0 : List ℕ := [1, 7, 11, 13, 17, 49, 77, 91, 119, 121, 143, 169, 187, 221, 289, 343, 539, 637, 833, 847, 1001, 1183, 1309, 1331, 1547, 1573, 1859, 2023, 2057, 2197, 2401, 2431, 2873, 3179, 3757, 3773, 4459, 4913, 5831, 5929, 7007, 8281, 9163, 9317, 10829, 11011, 13013, 14161, 14399, 14641, 15379, 16807, 17017, 17303]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked0 : check [7, 11, 13, 17] 18 em0 = true := by
  decide +kernel

private theorem dead0 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 11, 13, 17] 18 → False := by
  exact cutoff H (fixed := [7, 11, 13, 17]) (lo := 18) (em := em0) (by decide) checked0

private def em1 : List ℕ := [1, 7, 11, 13, 19, 49, 77, 91, 121, 133, 143, 169, 209, 247, 343, 361, 539, 637, 847, 931, 1001, 1183, 1331, 1463, 1573, 1729, 1859, 2197, 2299, 2401, 2527, 2717, 3211, 3773, 3971, 4459, 4693, 5929, 6517, 6859, 7007, 8281, 9317, 10241, 11011, 12103, 13013, 14641, 15379, 16093, 16807, 17303, 17689, 19019]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked1 : check [7, 11, 13, 19] 20 em1 = true := by
  decide +kernel

private theorem dead1 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 11, 13, 19] 20 → False := by
  exact cutoff H (fixed := [7, 11, 13, 19]) (lo := 20) (em := em1) (by decide) checked1

private def em2 : List ℕ := [1, 7, 11, 13, 49, 77, 91, 121, 143, 169, 343, 539, 637, 847, 1001, 1183, 1331, 1573, 1859, 2197, 2401, 3773, 4459, 5929, 7007, 8281, 9317, 11011, 13013, 14641, 15379, 16807, 17303]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked2 : check [7, 11, 13] 20 em2 = true := by
  decide +kernel

private theorem dead2 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 11, 13] 14 → False := by
  intro hstate
  refine refute_by_next hprime (cutoff H (fixed := [7, 11, 13]) (lo := 20) (em := em2) (by decide) checked2) ?_ hstate
  intro q hq hlo hhi hs
  have hcases : q ∈ ([17, 19] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with h0 | h1
  · subst q
    exact dead0 H hprime hs
  · subst q
    exact dead1 H hprime hs

private def em3 : List ℕ := [1, 7, 11, 17, 19, 23, 49, 77, 119, 121, 133, 161, 187, 209, 253, 289, 323, 343, 361, 391, 437, 529, 539, 833, 847, 931, 1127, 1309, 1331, 1463, 1771, 2023, 2057, 2261, 2299, 2401, 2527, 2737, 2783, 3059, 3179, 3553, 3703, 3773, 3971, 4301, 4807, 4913, 5491, 5819, 5831, 5929, 6137, 6517, 6647, 6859, 7429, 7889, 8303, 8993, 9163, 9317, 10051, 10241, 12167, 12397, 14161, 14399, 14641, 15827, 16093, 16807, 17689, 19159, 19481]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked3 : check [7, 11, 17, 19, 23] 24 em3 = true := by
  decide +kernel

private theorem dead3 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 11, 17, 19, 23] 24 → False := by
  exact cutoff H (fixed := [7, 11, 17, 19, 23]) (lo := 24) (em := em3) (by decide) checked3

private def em4 : List ℕ := [1, 7, 11, 17, 19, 49, 77, 119, 121, 133, 187, 209, 289, 323, 343, 361, 539, 833, 847, 931, 1309, 1331, 1463, 2023, 2057, 2261, 2299, 2401, 2527, 3179, 3553, 3773, 3971, 4913, 5491, 5831, 5929, 6137, 6517, 6859, 9163, 9317, 10241, 14161, 14399, 14641, 15827, 16093, 16807, 17689]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked4 : check [7, 11, 17, 19] 29 em4 = true := by
  decide +kernel

private theorem dead4 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 11, 17, 19] 20 → False := by
  intro hstate
  refine refute_by_next hprime (cutoff H (fixed := [7, 11, 17, 19]) (lo := 29) (em := em4) (by decide) checked4) ?_ hstate
  intro q hq hlo hhi hs
  have hcases : q ∈ ([23] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead3 H hprime hs

private def em5 : List ℕ := [1, 7, 11, 17, 23, 49, 77, 119, 121, 161, 187, 253, 289, 343, 391, 529, 539, 833, 847, 1127, 1309, 1331, 1771, 2023, 2057, 2401, 2737, 2783, 3179, 3703, 3773, 4301, 4913, 5819, 5831, 5929, 6647, 7889, 8993, 9163, 9317, 12167, 12397, 14161, 14399, 14641, 16807, 19159, 19481]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked5 : check [7, 11, 17, 23] 24 em5 = true := by
  decide +kernel

private theorem dead5 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 11, 17, 23] 24 → False := by
  exact cutoff H (fixed := [7, 11, 17, 23]) (lo := 24) (em := em5) (by decide) checked5

private def em6 : List ℕ := [1, 7, 11, 17, 29, 49, 77, 119, 121, 187, 203, 289, 319, 343, 493, 539, 833, 841, 847, 1309, 1331, 1421, 2023, 2057, 2233, 2401, 3179, 3451, 3509, 3773, 4913, 5423, 5831, 5887, 5929, 8381, 9163, 9251, 9317, 9947, 14161, 14297, 14399, 14641, 15631, 16807]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked6 : check [7, 11, 17, 29] 30 em6 = true := by
  decide +kernel

private theorem dead6 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 11, 17, 29] 30 → False := by
  exact cutoff H (fixed := [7, 11, 17, 29]) (lo := 30) (em := em6) (by decide) checked6

private def em7 : List ℕ := [1, 7, 11, 17, 49, 77, 119, 121, 187, 289, 343, 539, 833, 847, 1309, 1331, 2023, 2057, 2401, 3179, 3773, 4913, 5831, 5929, 9163, 9317, 14161, 14399, 14641, 16807]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked7 : check [7, 11, 17] 30 em7 = true := by
  decide +kernel

private theorem dead7 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 11, 17] 18 → False := by
  intro hstate
  refine refute_by_next hprime (cutoff H (fixed := [7, 11, 17]) (lo := 30) (em := em7) (by decide) checked7) ?_ hstate
  intro q hq hlo hhi hs
  have hcases : q ∈ ([19, 23, 29] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with h0 | h1 | h2
  · subst q
    exact dead4 H hprime hs
  · subst q
    exact dead5 H hprime hs
  · subst q
    exact dead6 H hprime hs

private def em8 : List ℕ := [1, 7, 11, 19, 23, 49, 77, 121, 133, 161, 209, 253, 343, 361, 437, 529, 539, 847, 931, 1127, 1331, 1463, 1771, 2299, 2401, 2527, 2783, 3059, 3703, 3773, 3971, 4807, 5819, 5929, 6517, 6859, 7889, 8303, 9317, 10051, 10241, 12167, 12397, 14641, 16093, 16807, 17689, 19481]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked8 : check [7, 11, 19, 23] 24 em8 = true := by
  decide +kernel

private theorem dead8 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 11, 19, 23] 24 → False := by
  exact cutoff H (fixed := [7, 11, 19, 23]) (lo := 24) (em := em8) (by decide) checked8

private def em9 : List ℕ := [1, 7, 11, 19, 29, 49, 77, 121, 133, 203, 209, 319, 343, 361, 539, 551, 841, 847, 931, 1331, 1421, 1463, 2233, 2299, 2401, 2527, 3509, 3773, 3857, 3971, 5887, 5929, 6061, 6517, 6859, 9251, 9317, 9947, 10241, 10469, 14641, 15631, 15979, 16093, 16807, 17689]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked9 : check [7, 11, 19, 29] 30 em9 = true := by
  decide +kernel

private theorem dead9 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 11, 19, 29] 30 → False := by
  exact cutoff H (fixed := [7, 11, 19, 29]) (lo := 30) (em := em9) (by decide) checked9

private def em10 : List ℕ := [1, 7, 11, 19, 31, 49, 77, 121, 133, 209, 217, 341, 343, 361, 539, 589, 847, 931, 961, 1331, 1463, 1519, 2299, 2387, 2401, 2527, 3751, 3773, 3971, 4123, 5929, 6479, 6517, 6727, 6859, 9317, 10241, 10571, 10633, 11191, 14641, 16093, 16709, 16807, 17689, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked10 : check [7, 11, 19, 31] 32 em10 = true := by
  decide +kernel

private theorem dead10 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 11, 19, 31] 32 → False := by
  exact cutoff H (fixed := [7, 11, 19, 31]) (lo := 32) (em := em10) (by decide) checked10

private def em11 : List ℕ := [1, 7, 11, 19, 49, 77, 121, 133, 209, 343, 361, 539, 847, 931, 1331, 1463, 2299, 2401, 2527, 3773, 3971, 5929, 6517, 6859, 9317, 10241, 14641, 16093, 16807, 17689]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked11 : check [7, 11, 19] 36 em11 = true := by
  decide +kernel

private theorem dead11 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 11, 19] 20 → False := by
  intro hstate
  refine refute_by_next hprime (cutoff H (fixed := [7, 11, 19]) (lo := 36) (em := em11) (by decide) checked11) ?_ hstate
  intro q hq hlo hhi hs
  have hcases : q ∈ ([23, 29, 31] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with h0 | h1 | h2
  · subst q
    exact dead8 H hprime hs
  · subst q
    exact dead9 H hprime hs
  · subst q
    exact dead10 H hprime hs

private def em12 : List ℕ := [1, 7, 11, 23, 49, 77, 121, 161, 253, 343, 529, 539, 847, 1127, 1331, 1771, 2401, 2783, 3703, 3773, 5819, 5929, 7889, 9317, 12167, 12397, 14641, 16807, 19481]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked12 : check [7, 11, 23] 25 em12 = true := by
  decide +kernel

private theorem dead12 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 11, 23] 24 → False := by
  intro hstate
  refine refute_by_next hprime (cutoff H (fixed := [7, 11, 23]) (lo := 25) (em := em12) (by decide) checked12) ?_ hstate
  intro q hq hlo hhi hs
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  exact List.not_mem_nil hcases

private def em13 : List ℕ := [1, 7, 11, 29, 49, 77, 121, 203, 319, 343, 539, 841, 847, 1331, 1421, 2233, 2401, 3509, 3773, 5887, 5929, 9251, 9317, 9947, 14641, 15631, 16807]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked13 : check [7, 11, 29] 30 em13 = true := by
  decide +kernel

private theorem dead13 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 11, 29] 30 → False := by
  exact cutoff H (fixed := [7, 11, 29]) (lo := 30) (em := em13) (by decide) checked13

private def em14 : List ℕ := [1, 7, 11, 31, 49, 77, 121, 217, 341, 343, 539, 847, 961, 1331, 1519, 2387, 2401, 3751, 3773, 5929, 6727, 9317, 10571, 10633, 14641, 16709, 16807]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked14 : check [7, 11, 31] 32 em14 = true := by
  decide +kernel

private theorem dead14 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 11, 31] 32 → False := by
  exact cutoff H (fixed := [7, 11, 31]) (lo := 32) (em := em14) (by decide) checked14

private def em15 : List ℕ := [1, 7, 11, 49, 77, 121, 343, 539, 847, 1331, 2401, 3773, 5929, 9317, 14641, 16807]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked15 : check [7, 11] 34 em15 = true := by
  decide +kernel

private theorem dead15 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 11] 12 → False := by
  intro hstate
  refine refute_by_next hprime (cutoff H (fixed := [7, 11]) (lo := 34) (em := em15) (by decide) checked15) ?_ hstate
  intro q hq hlo hhi hs
  have hcases : q ∈ ([13, 17, 19, 23, 29, 31] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5
  · subst q
    exact dead2 H hprime hs
  · subst q
    exact dead7 H hprime hs
  · subst q
    exact dead11 H hprime hs
  · subst q
    exact dead12 H hprime hs
  · subst q
    exact dead13 H hprime hs
  · subst q
    exact dead14 H hprime hs

private def em16 : List ℕ := [1, 7, 13, 17, 49, 91, 119, 169, 221, 289, 343, 637, 833, 1183, 1547, 2023, 2197, 2401, 2873, 3757, 4459, 4913, 5831, 8281, 10829, 14161, 15379, 16807]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked16 : check [7, 13, 17] 18 em16 = true := by
  decide +kernel

private theorem dead16 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 13, 17] 18 → False := by
  exact cutoff H (fixed := [7, 13, 17]) (lo := 18) (em := em16) (by decide) checked16

private def em17 : List ℕ := [1, 7, 13, 19, 49, 91, 133, 169, 247, 343, 361, 637, 931, 1183, 1729, 2197, 2401, 2527, 3211, 4459, 4693, 6517, 6859, 8281, 12103, 15379, 16807, 17689]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked17 : check [7, 13, 19] 20 em17 = true := by
  decide +kernel

private theorem dead17 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 13, 19] 20 → False := by
  exact cutoff H (fixed := [7, 13, 19]) (lo := 20) (em := em17) (by decide) checked17

private def em18 : List ℕ := [1, 7, 13, 49, 91, 169, 343, 637, 1183, 2197, 2401, 4459, 8281, 15379, 16807]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked18 : check [7, 13] 23 em18 = true := by
  decide +kernel

private theorem dead18 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 13] 14 → False := by
  intro hstate
  refine refute_by_next hprime (cutoff H (fixed := [7, 13]) (lo := 23) (em := em18) (by decide) checked18) ?_ hstate
  intro q hq hlo hhi hs
  have hcases : q ∈ ([17, 19] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with h0 | h1
  · subst q
    exact dead16 H hprime hs
  · subst q
    exact dead17 H hprime hs

private def em19 : List ℕ := [1, 7, 17, 19, 23, 49, 119, 133, 161, 289, 323, 343, 361, 391, 437, 529, 833, 931, 1127, 2023, 2261, 2401, 2527, 2737, 3059, 3703, 4913, 5491, 5831, 6137, 6517, 6647, 6859, 7429, 7889, 8303, 8993, 10051, 12167, 14161, 15827, 16807, 17689, 19159]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked19 : check [7, 17, 19, 23] 24 em19 = true := by
  decide +kernel

private theorem dead19 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 17, 19, 23] 24 → False := by
  exact cutoff H (fixed := [7, 17, 19, 23]) (lo := 24) (em := em19) (by decide) checked19

private def em20 : List ℕ := [1, 7, 17, 19, 29, 49, 119, 133, 203, 289, 323, 343, 361, 493, 551, 833, 841, 931, 1421, 2023, 2261, 2401, 2527, 3451, 3857, 4913, 5491, 5831, 5887, 6137, 6517, 6859, 8381, 9367, 9947, 10469, 14161, 14297, 15827, 15979, 16807, 17689]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked20 : check [7, 17, 19, 29] 30 em20 = true := by
  decide +kernel

private theorem dead20 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 17, 19, 29] 30 → False := by
  exact cutoff H (fixed := [7, 17, 19, 29]) (lo := 30) (em := em20) (by decide) checked20

private def em21 : List ℕ := [1, 7, 17, 19, 49, 119, 133, 289, 323, 343, 361, 833, 931, 2023, 2261, 2401, 2527, 4913, 5491, 5831, 6137, 6517, 6859, 14161, 15827, 16807, 17689]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked21 : check [7, 17, 19] 30 em21 = true := by
  decide +kernel

private theorem dead21 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 17, 19] 20 → False := by
  intro hstate
  refine refute_by_next hprime (cutoff H (fixed := [7, 17, 19]) (lo := 30) (em := em21) (by decide) checked21) ?_ hstate
  intro q hq hlo hhi hs
  have hcases : q ∈ ([23, 29] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with h0 | h1
  · subst q
    exact dead19 H hprime hs
  · subst q
    exact dead20 H hprime hs

private def em22 : List ℕ := [1, 7, 17, 23, 49, 119, 161, 289, 343, 391, 529, 833, 1127, 2023, 2401, 2737, 3703, 4913, 5831, 6647, 7889, 8993, 12167, 14161, 16807, 19159]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked22 : check [7, 17, 23] 24 em22 = true := by
  decide +kernel

private theorem dead22 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 17, 23] 24 → False := by
  exact cutoff H (fixed := [7, 17, 23]) (lo := 24) (em := em22) (by decide) checked22

private def em23 : List ℕ := [1, 7, 17, 29, 49, 119, 203, 289, 343, 493, 833, 841, 1421, 2023, 2401, 3451, 4913, 5831, 5887, 8381, 9947, 14161, 14297, 16807]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked23 : check [7, 17, 29] 30 em23 = true := by
  decide +kernel

private theorem dead23 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 17, 29] 30 → False := by
  exact cutoff H (fixed := [7, 17, 29]) (lo := 30) (em := em23) (by decide) checked23

private def em24 : List ℕ := [1, 7, 17, 49, 119, 289, 343, 833, 2023, 2401, 4913, 5831, 14161, 16807]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked24 : check [7, 17] 30 em24 = true := by
  decide +kernel

private theorem dead24 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 17] 18 → False := by
  intro hstate
  refine refute_by_next hprime (cutoff H (fixed := [7, 17]) (lo := 30) (em := em24) (by decide) checked24) ?_ hstate
  intro q hq hlo hhi hs
  have hcases : q ∈ ([19, 23, 29] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with h0 | h1 | h2
  · subst q
    exact dead21 H hprime hs
  · subst q
    exact dead22 H hprime hs
  · subst q
    exact dead23 H hprime hs

private def em25 : List ℕ := [1, 7, 19, 23, 49, 133, 161, 343, 361, 437, 529, 931, 1127, 2401, 2527, 3059, 3703, 6517, 6859, 7889, 8303, 10051, 12167, 16807, 17689]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked25 : check [7, 19, 23] 26 em25 = true := by
  decide +kernel

private theorem dead25 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 19, 23] 24 → False := by
  intro hstate
  refine refute_by_next hprime (cutoff H (fixed := [7, 19, 23]) (lo := 26) (em := em25) (by decide) checked25) ?_ hstate
  intro q hq hlo hhi hs
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  exact List.not_mem_nil hcases

private def em26 : List ℕ := [1, 7, 19, 29, 49, 133, 203, 343, 361, 551, 841, 931, 1421, 2401, 2527, 3857, 5887, 6517, 6859, 9947, 10469, 15979, 16807, 17689]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked26 : check [7, 19, 29] 30 em26 = true := by
  decide +kernel

private theorem dead26 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 19, 29] 30 → False := by
  exact cutoff H (fixed := [7, 19, 29]) (lo := 30) (em := em26) (by decide) checked26

private def em27 : List ℕ := [1, 7, 19, 31, 49, 133, 217, 343, 361, 589, 931, 961, 1519, 2401, 2527, 4123, 6517, 6727, 6859, 10633, 11191, 16807, 17689, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked27 : check [7, 19, 31] 32 em27 = true := by
  decide +kernel

private theorem dead27 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 19, 31] 32 → False := by
  exact cutoff H (fixed := [7, 19, 31]) (lo := 32) (em := em27) (by decide) checked27

private def em28 : List ℕ := [1, 7, 19, 49, 133, 343, 361, 931, 2401, 2527, 6517, 6859, 16807, 17689]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked28 : check [7, 19] 35 em28 = true := by
  decide +kernel

private theorem dead28 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 19] 20 → False := by
  intro hstate
  refine refute_by_next hprime (cutoff H (fixed := [7, 19]) (lo := 35) (em := em28) (by decide) checked28) ?_ hstate
  intro q hq hlo hhi hs
  have hcases : q ∈ ([23, 29, 31] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with h0 | h1 | h2
  · subst q
    exact dead25 H hprime hs
  · subst q
    exact dead26 H hprime hs
  · subst q
    exact dead27 H hprime hs

private def em29 : List ℕ := [1, 7, 23, 49, 161, 343, 529, 1127, 2401, 3703, 7889, 12167, 16807]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked29 : check [7, 23] 28 em29 = true := by
  decide +kernel

private theorem dead29 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 23] 24 → False := by
  intro hstate
  refine refute_by_next hprime (cutoff H (fixed := [7, 23]) (lo := 28) (em := em29) (by decide) checked29) ?_ hstate
  intro q hq hlo hhi hs
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  exact List.not_mem_nil hcases

private def em30 : List ℕ := [1, 7, 29, 49, 203, 343, 841, 1421, 2401, 5887, 9947, 16807]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked30 : check [7, 29] 30 em30 = true := by
  decide +kernel

private theorem dead30 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 29] 30 → False := by
  exact cutoff H (fixed := [7, 29]) (lo := 30) (em := em30) (by decide) checked30

private def em31 : List ℕ := [1, 7, 31, 49, 217, 343, 961, 1519, 2401, 6727, 10633, 16807]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked31 : check [7, 31] 32 em31 = true := by
  decide +kernel

private theorem dead31 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7, 31] 32 → False := by
  exact cutoff H (fixed := [7, 31]) (lo := 32) (em := em31) (by decide) checked31

private def em32 : List ℕ := [1, 7, 49, 343, 2401, 16807]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked32 : check [7] 34 em32 = true := by
  decide +kernel

private theorem dead32 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [7] 8 → False := by
  intro hstate
  refine refute_by_next hprime (cutoff H (fixed := [7]) (lo := 34) (em := em32) (by decide) checked32) ?_ hstate
  intro q hq hlo hhi hs
  have hcases : q ∈ ([11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · subst q
    exact dead15 H hprime hs
  · subst q
    exact dead18 H hprime hs
  · subst q
    exact dead24 H hprime hs
  · subst q
    exact dead28 H hprime hs
  · subst q
    exact dead29 H hprime hs
  · subst q
    exact dead30 H hprime hs
  · subst q
    exact dead31 H hprime hs

/-- A direct consequence of all 33 checked cutoffs. -/
theorem seven_not_mem_of_prime_support {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (hS : ∀ q ∈ S, q.Prime ∧ 7 ≤ q) : 7 ∉ S := by
  intro h7
  exact dead32 H (fun q hq => (hS q hq).1)
    (initial_seven (fun q hq => (hS q hq).2) h7)

/-- Seven cannot be one of exactly five repeated odd primes under the original
unitary-perfect, exponent-three-one, no-five, and odd two-adic hypotheses. -/
theorem seven_not_mem {n : ℕ} {S : Finset ℕ} (H : Hyp n S) : 7 ∉ S :=
  seven_not_mem_of_prime_support H (Erdos1052FiveRepeatAllCore.basic_facts H).1

end Erdos1052FiveRepeatSevenExclusion

#print axioms Erdos1052FiveRepeatSevenExclusion.seven_not_mem_of_prime_support
#print axioms Erdos1052FiveRepeatSevenExclusion.seven_not_mem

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
#print axioms Erdos1052FiveRepeatNoOrdinary13.check_refutes

/-! Complete finite thirteen exclusion assuming seven is absent. All numeric
cutoffs use the accepted PR78127 W2 table only with ordinary 13 excluded by
13 belonging to the repeated support. No global upper prime bound is used.
Append AllCore, Prefix and NoOrdinary13 before this module. Kernel pending. -/
namespace Erdos1052FiveRepeatThirteenExclusion
open Erdos1052FiveRepeatPrefix
open Erdos1052FiveRepeatAllCore (Hyp)
open Erdos1052FiveRepeatNoOrdinary13 (check)

private theorem cutoff {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    {fixed em : List ℕ} {lo : ℕ} (hnd : fixed.Nodup)
    (hc : check fixed lo em = true) (hs : Prefix S fixed lo) : False := by
  classical
  obtain ⟨hdisj, hunion, hlo⟩ := remainder hs
  exact Erdos1052FiveRepeatNoOrdinary13.check_refutes H
    (Erdos1052FiveRepeatNoOrdinary13.ordinary_not_of_mem h13)
    fixed (S \ fixed.toFinset) lo em hnd hdisj hunion hlo hc

private def em0 : List ℕ := [1, 13, 17, 19, 23, 169, 221, 247, 289, 299, 323, 361, 391, 437, 529, 2197, 2873, 3211, 3757, 3887, 4199, 4693, 4913, 5083, 5491, 5681, 6137, 6647, 6859, 6877, 7429, 8303, 8993, 10051, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked0 : check [13, 17, 19, 23] 24 em0 = true := by
  decide +kernel

private theorem dead0 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13, 17, 19, 23] 24 → False := by
  exact cutoff H h13 (fixed := [13, 17, 19, 23]) (lo := 24) (em := em0) (by decide) checked0

private def em1 : List ℕ := [1, 13, 17, 19, 29, 169, 221, 247, 289, 323, 361, 377, 493, 551, 841, 2197, 2873, 3211, 3757, 4199, 4693, 4901, 4913, 5491, 6137, 6409, 6859, 7163, 8381, 9367, 10469, 10933, 14297, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked1 : check [13, 17, 19, 29] 30 em1 = true := by
  decide +kernel

private theorem dead1 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13, 17, 19, 29] 30 → False := by
  exact cutoff H h13 (fixed := [13, 17, 19, 29]) (lo := 30) (em := em1) (by decide) checked1

private def em2 : List ℕ := [1, 13, 17, 19, 31, 169, 221, 247, 289, 323, 361, 403, 527, 589, 961, 2197, 2873, 3211, 3757, 4199, 4693, 4913, 5239, 5491, 6137, 6851, 6859, 7657, 8959, 10013, 11191, 12493, 16337, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked2 : check [13, 17, 19, 31] 32 em2 = true := by
  decide +kernel

private theorem dead2 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13, 17, 19, 31] 32 → False := by
  exact cutoff H h13 (fixed := [13, 17, 19, 31]) (lo := 32) (em := em2) (by decide) checked2

private def em3 : List ℕ := [1, 13, 17, 19, 37, 169, 221, 247, 289, 323, 361, 481, 629, 703, 1369, 2197, 2873, 3211, 3757, 4199, 4693, 4913, 5491, 6137, 6253, 6859, 8177, 9139, 10693, 11951, 13357, 17797]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked3 : check [13, 17, 19, 37] 38 em3 = true := by
  decide +kernel

private theorem dead3 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13, 17, 19, 37] 38 → False := by
  exact cutoff H h13 (fixed := [13, 17, 19, 37]) (lo := 38) (em := em3) (by decide) checked3

private def em4 : List ℕ := [1, 13, 17, 19, 169, 221, 247, 289, 323, 361, 2197, 2873, 3211, 3757, 4199, 4693, 4913, 5491, 6137, 6859]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked4 : check [13, 17, 19] 40 em4 = true := by
  decide +kernel

private theorem dead4 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13, 17, 19] 20 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [13, 17, 19]) (lo := 40) (em := em4) (by decide) checked4) ?_ hs
  intro q hq hlo hhi hstate
  have hcases : q ∈ ([23, 29, 31, 37] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with h0 | h1 | h2 | h3
  · subst q
    exact dead0 H h13 hprime hstate
  · subst q
    exact dead1 H h13 hprime hstate
  · subst q
    exact dead2 H h13 hprime hstate
  · subst q
    exact dead3 H h13 hprime hstate

private def em5 : List ℕ := [1, 13, 17, 23, 169, 221, 289, 299, 391, 529, 2197, 2873, 3757, 3887, 4913, 5083, 6647, 6877, 8993, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked5 : check [13, 17, 23] 26 em5 = true := by
  decide +kernel

private theorem dead5 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13, 17, 23] 24 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [13, 17, 23]) (lo := 26) (em := em5) (by decide) checked5) ?_ hs
  intro q hq hlo hhi hstate
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  exact List.not_mem_nil hcases

private def em6 : List ℕ := [1, 13, 17, 29, 169, 221, 289, 377, 493, 841, 2197, 2873, 3757, 4901, 4913, 6409, 8381, 10933, 14297]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked6 : check [13, 17, 29] 30 em6 = true := by
  decide +kernel

private theorem dead6 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13, 17, 29] 30 → False := by
  exact cutoff H h13 (fixed := [13, 17, 29]) (lo := 30) (em := em6) (by decide) checked6

private def em7 : List ℕ := [1, 13, 17, 31, 169, 221, 289, 403, 527, 961, 2197, 2873, 3757, 4913, 5239, 6851, 8959, 12493, 16337]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked7 : check [13, 17, 31] 32 em7 = true := by
  decide +kernel

private theorem dead7 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13, 17, 31] 32 → False := by
  exact cutoff H h13 (fixed := [13, 17, 31]) (lo := 32) (em := em7) (by decide) checked7

private def em8 : List ℕ := [1, 13, 17, 169, 221, 289, 2197, 2873, 3757, 4913]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked8 : check [13, 17] 36 em8 = true := by
  decide +kernel

private theorem dead8 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13, 17] 18 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [13, 17]) (lo := 36) (em := em8) (by decide) checked8) ?_ hs
  intro q hq hlo hhi hstate
  have hcases : q ∈ ([19, 23, 29, 31] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with h0 | h1 | h2 | h3
  · subst q
    exact dead4 H h13 hprime hstate
  · subst q
    exact dead5 H h13 hprime hstate
  · subst q
    exact dead6 H h13 hprime hstate
  · subst q
    exact dead7 H h13 hprime hstate

private def em9 : List ℕ := [1, 13, 19, 23, 29, 169, 247, 299, 361, 377, 437, 529, 551, 667, 841, 2197, 3211, 3887, 4693, 4901, 5681, 6859, 6877, 7163, 8303, 8671, 10051, 10469, 10933, 12167, 12673, 15341, 15979, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked9 : check [13, 19, 23, 29] 30 em9 = true := by
  decide +kernel

private theorem dead9 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13, 19, 23, 29] 30 → False := by
  exact cutoff H h13 (fixed := [13, 19, 23, 29]) (lo := 30) (em := em9) (by decide) checked9

private def em10 : List ℕ := [1, 13, 19, 23, 169, 247, 299, 361, 437, 529, 2197, 3211, 3887, 4693, 5681, 6859, 6877, 8303, 10051, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked10 : check [13, 19, 23] 31 em10 = true := by
  decide +kernel

private theorem dead10 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13, 19, 23] 24 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [13, 19, 23]) (lo := 31) (em := em10) (by decide) checked10) ?_ hs
  intro q hq hlo hhi hstate
  have hcases : q ∈ ([29] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead9 H h13 hprime hstate

private def em11 : List ℕ := [1, 13, 19, 29, 169, 247, 361, 377, 551, 841, 2197, 3211, 4693, 4901, 6859, 7163, 10469, 10933, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked11 : check [13, 19, 29] 31 em11 = true := by
  decide +kernel

private theorem dead11 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13, 19, 29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [13, 19, 29]) (lo := 31) (em := em11) (by decide) checked11) ?_ hs
  intro q hq hlo hhi hstate
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  exact List.not_mem_nil hcases

private def em12 : List ℕ := [1, 13, 19, 31, 169, 247, 361, 403, 589, 961, 2197, 3211, 4693, 5239, 6859, 7657, 11191, 12493, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked12 : check [13, 19, 31] 32 em12 = true := by
  decide +kernel

private theorem dead12 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13, 19, 31] 32 → False := by
  exact cutoff H h13 (fixed := [13, 19, 31]) (lo := 32) (em := em12) (by decide) checked12

private def em13 : List ℕ := [1, 13, 19, 37, 169, 247, 361, 481, 703, 1369, 2197, 3211, 4693, 6253, 6859, 9139, 13357, 17797]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked13 : check [13, 19, 37] 38 em13 = true := by
  decide +kernel

private theorem dead13 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13, 19, 37] 38 → False := by
  exact cutoff H h13 (fixed := [13, 19, 37]) (lo := 38) (em := em13) (by decide) checked13

private def em14 : List ℕ := [1, 13, 19, 41, 169, 247, 361, 533, 779, 1681, 2197, 3211, 4693, 6859, 6929, 10127, 14801]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked14 : check [13, 19, 41] 42 em14 = true := by
  decide +kernel

private theorem dead14 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13, 19, 41] 42 → False := by
  exact cutoff H h13 (fixed := [13, 19, 41]) (lo := 42) (em := em14) (by decide) checked14

private def em15 : List ℕ := [1, 13, 19, 169, 247, 361, 2197, 3211, 4693, 6859]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked15 : check [13, 19] 42 em15 = true := by
  decide +kernel

private theorem dead15 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13, 19] 20 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [13, 19]) (lo := 42) (em := em15) (by decide) checked15) ?_ hs
  intro q hq hlo hhi hstate
  have hcases : q ∈ ([23, 29, 31, 37, 41] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · subst q
    exact dead10 H h13 hprime hstate
  · subst q
    exact dead11 H h13 hprime hstate
  · subst q
    exact dead12 H h13 hprime hstate
  · subst q
    exact dead13 H h13 hprime hstate
  · subst q
    exact dead14 H h13 hprime hstate

private def em16 : List ℕ := [1, 13, 23, 29, 169, 299, 377, 529, 667, 841, 2197, 3887, 4901, 6877, 8671, 10933, 12167, 15341, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked16 : check [13, 23, 29] 30 em16 = true := by
  decide +kernel

private theorem dead16 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13, 23, 29] 30 → False := by
  exact cutoff H h13 (fixed := [13, 23, 29]) (lo := 30) (em := em16) (by decide) checked16

private def em17 : List ℕ := [1, 13, 23, 169, 299, 529, 2197, 3887, 6877, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked17 : check [13, 23] 31 em17 = true := by
  decide +kernel

private theorem dead17 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13, 23] 24 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [13, 23]) (lo := 31) (em := em17) (by decide) checked17) ?_ hs
  intro q hq hlo hhi hstate
  have hcases : q ∈ ([29] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead16 H h13 hprime hstate

private def em18 : List ℕ := [1, 13, 29, 169, 377, 841, 2197, 4901, 10933]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked18 : check [13, 29] 30 em18 = true := by
  decide +kernel

private theorem dead18 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13, 29] 30 → False := by
  exact cutoff H h13 (fixed := [13, 29]) (lo := 30) (em := em18) (by decide) checked18

private def em19 : List ℕ := [1, 13, 31, 169, 403, 961, 2197, 5239, 12493]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked19 : check [13, 31] 32 em19 = true := by
  decide +kernel

private theorem dead19 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13, 31] 32 → False := by
  exact cutoff H h13 (fixed := [13, 31]) (lo := 32) (em := em19) (by decide) checked19

private def em20 : List ℕ := [1, 13, 37, 169, 481, 1369, 2197, 6253, 17797]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked20 : check [13, 37] 38 em20 = true := by
  decide +kernel

private theorem dead20 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13, 37] 38 → False := by
  exact cutoff H h13 (fixed := [13, 37]) (lo := 38) (em := em20) (by decide) checked20

private def em21 : List ℕ := [1, 13, 169, 2197]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked21 : check [13] 38 em21 = true := by
  decide +kernel

private theorem dead21 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [13] 14 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [13]) (lo := 38) (em := em21) (by decide) checked21) ?_ hs
  intro q hq hlo hhi hstate
  have hcases : q ∈ ([17, 19, 23, 29, 31, 37] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5
  · subst q
    exact dead8 H h13 hprime hstate
  · subst q
    exact dead15 H h13 hprime hstate
  · subst q
    exact dead17 H h13 hprime hstate
  · subst q
    exact dead18 H h13 hprime hstate
  · subst q
    exact dead19 H h13 hprime hstate
  · subst q
    exact dead20 H h13 hprime hstate

private def em22 : List ℕ := [1, 11, 13, 17, 19, 23, 121, 143, 169, 187, 209, 221, 247, 253, 289, 299, 323, 361, 391, 437, 529, 1331, 1573, 1859, 2057, 2197, 2299, 2431, 2717, 2783, 2873, 3179, 3211, 3289, 3553, 3757, 3887, 3971, 4199, 4301, 4693, 4807, 4913, 5083, 5491, 5681, 5819, 6137, 6647, 6859, 6877, 7429, 8303, 8993, 10051, 12167, 14641, 17303]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked22 : check [11, 13, 17, 19, 23] 24 em22 = true := by
  decide +kernel

private theorem dead22 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 17, 19, 23] 24 → False := by
  exact cutoff H h13 (fixed := [11, 13, 17, 19, 23]) (lo := 24) (em := em22) (by decide) checked22

private def em23 : List ℕ := [1, 11, 13, 17, 19, 29, 121, 143, 169, 187, 209, 221, 247, 289, 319, 323, 361, 377, 493, 551, 841, 1331, 1573, 1859, 2057, 2197, 2299, 2431, 2717, 2873, 3179, 3211, 3509, 3553, 3757, 3971, 4147, 4199, 4693, 4901, 4913, 5423, 5491, 6061, 6137, 6409, 6859, 7163, 8381, 9251, 9367, 10469, 10933, 14297, 14641, 15979, 17303]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked23 : check [11, 13, 17, 19, 29] 30 em23 = true := by
  decide +kernel

private theorem dead23 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 17, 19, 29] 30 → False := by
  exact cutoff H h13 (fixed := [11, 13, 17, 19, 29]) (lo := 30) (em := em23) (by decide) checked23

private def em24 : List ℕ := [1, 11, 13, 17, 19, 31, 121, 143, 169, 187, 209, 221, 247, 289, 323, 341, 361, 403, 527, 589, 961, 1331, 1573, 1859, 2057, 2197, 2299, 2431, 2717, 2873, 3179, 3211, 3553, 3751, 3757, 3971, 4199, 4433, 4693, 4913, 5239, 5491, 5797, 6137, 6479, 6851, 6859, 7657, 8959, 10013, 10571, 11191, 12493, 14641, 16337, 17303, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked24 : check [11, 13, 17, 19, 31] 32 em24 = true := by
  decide +kernel

private theorem dead24 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 17, 19, 31] 32 → False := by
  exact cutoff H h13 (fixed := [11, 13, 17, 19, 31]) (lo := 32) (em := em24) (by decide) checked24

private def em25 : List ℕ := [1, 11, 13, 17, 19, 37, 121, 143, 169, 187, 209, 221, 247, 289, 323, 361, 407, 481, 629, 703, 1331, 1369, 1573, 1859, 2057, 2197, 2299, 2431, 2717, 2873, 3179, 3211, 3553, 3757, 3971, 4199, 4477, 4693, 4913, 5291, 5491, 6137, 6253, 6859, 6919, 7733, 8177, 9139, 10693, 11951, 13357, 14641, 15059, 17303, 17797]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked25 : check [11, 13, 17, 19, 37] 38 em25 = true := by
  decide +kernel

private theorem dead25 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 17, 19, 37] 38 → False := by
  exact cutoff H h13 (fixed := [11, 13, 17, 19, 37]) (lo := 38) (em := em25) (by decide) checked25

private def em26 : List ℕ := [1, 11, 13, 17, 19, 41, 121, 143, 169, 187, 209, 221, 247, 289, 323, 361, 451, 533, 697, 779, 1331, 1573, 1681, 1859, 2057, 2197, 2299, 2431, 2717, 2873, 3179, 3211, 3553, 3757, 3971, 4199, 4693, 4913, 4961, 5491, 5863, 6137, 6859, 6929, 7667, 8569, 9061, 10127, 11849, 13243, 14641, 14801, 17303, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked26 : check [11, 13, 17, 19, 41] 42 em26 = true := by
  decide +kernel

private theorem dead26 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 17, 19, 41] 42 → False := by
  exact cutoff H h13 (fixed := [11, 13, 17, 19, 41]) (lo := 42) (em := em26) (by decide) checked26

private def em27 : List ℕ := [1, 11, 13, 17, 19, 43, 121, 143, 169, 187, 209, 221, 247, 289, 323, 361, 473, 559, 731, 817, 1331, 1573, 1849, 1859, 2057, 2197, 2299, 2431, 2717, 2873, 3179, 3211, 3553, 3757, 3971, 4199, 4693, 4913, 5203, 5491, 6137, 6149, 6859, 7267, 8041, 8987, 9503, 10621, 12427, 13889, 14641, 15523, 17303]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked27 : check [11, 13, 17, 19, 43] 44 em27 = true := by
  decide +kernel

private theorem dead27 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 17, 19, 43] 44 → False := by
  exact cutoff H h13 (fixed := [11, 13, 17, 19, 43]) (lo := 44) (em := em27) (by decide) checked27

private def em28 : List ℕ := [1, 11, 13, 17, 19, 47, 121, 143, 169, 187, 209, 221, 247, 289, 323, 361, 517, 611, 799, 893, 1331, 1573, 1859, 2057, 2197, 2209, 2299, 2431, 2717, 2873, 3179, 3211, 3553, 3757, 3971, 4199, 4693, 4913, 5491, 5687, 6137, 6721, 6859, 7943, 8789, 9823, 10387, 11609, 13583, 14641, 15181, 16967, 17303]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked28 : check [11, 13, 17, 19, 47] 48 em28 = true := by
  decide +kernel

private theorem dead28 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 17, 19, 47] 48 → False := by
  exact cutoff H h13 (fixed := [11, 13, 17, 19, 47]) (lo := 48) (em := em28) (by decide) checked28

private def em29 : List ℕ := [1, 11, 13, 17, 19, 53, 121, 143, 169, 187, 209, 221, 247, 289, 323, 361, 583, 689, 901, 1007, 1331, 1573, 1859, 2057, 2197, 2299, 2431, 2717, 2809, 2873, 3179, 3211, 3553, 3757, 3971, 4199, 4693, 4913, 5491, 6137, 6413, 6859, 7579, 8957, 9911, 11077, 11713, 13091, 14641, 15317, 17119, 17303, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked29 : check [11, 13, 17, 19, 53] 54 em29 = true := by
  decide +kernel

private theorem dead29 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 17, 19, 53] 54 → False := by
  exact cutoff H h13 (fixed := [11, 13, 17, 19, 53]) (lo := 54) (em := em29) (by decide) checked29

private def em30 : List ℕ := [1, 11, 13, 17, 19, 121, 143, 169, 187, 209, 221, 247, 289, 323, 361, 1331, 1573, 1859, 2057, 2197, 2299, 2431, 2717, 2873, 3179, 3211, 3553, 3757, 3971, 4199, 4693, 4913, 5491, 6137, 6859, 14641, 17303]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked30 : check [11, 13, 17, 19] 57 em30 = true := by
  decide +kernel

private theorem dead30 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 17, 19] 20 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [11, 13, 17, 19]) (lo := 57) (em := em30) (by decide) checked30) ?_ hs
  intro q hq hlo hhi hstate
  have hcases : q ∈ ([23, 29, 31, 37, 41, 43, 47, 53] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · subst q
    exact dead22 H h13 hprime hstate
  · subst q
    exact dead23 H h13 hprime hstate
  · subst q
    exact dead24 H h13 hprime hstate
  · subst q
    exact dead25 H h13 hprime hstate
  · subst q
    exact dead26 H h13 hprime hstate
  · subst q
    exact dead27 H h13 hprime hstate
  · subst q
    exact dead28 H h13 hprime hstate
  · subst q
    exact dead29 H h13 hprime hstate

private def em31 : List ℕ := [1, 11, 13, 17, 23, 121, 143, 169, 187, 221, 253, 289, 299, 391, 529, 1331, 1573, 1859, 2057, 2197, 2431, 2783, 2873, 3179, 3289, 3757, 3887, 4301, 4913, 5083, 5819, 6647, 6877, 8993, 12167, 14641, 17303]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked31 : check [11, 13, 17, 23] 24 em31 = true := by
  decide +kernel

private theorem dead31 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 17, 23] 24 → False := by
  exact cutoff H h13 (fixed := [11, 13, 17, 23]) (lo := 24) (em := em31) (by decide) checked31

private def em32 : List ℕ := [1, 11, 13, 17, 29, 121, 143, 169, 187, 221, 289, 319, 377, 493, 841, 1331, 1573, 1859, 2057, 2197, 2431, 2873, 3179, 3509, 3757, 4147, 4901, 4913, 5423, 6409, 8381, 9251, 10933, 14297, 14641, 17303]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked32 : check [11, 13, 17, 29] 30 em32 = true := by
  decide +kernel

private theorem dead32 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 17, 29] 30 → False := by
  exact cutoff H h13 (fixed := [11, 13, 17, 29]) (lo := 30) (em := em32) (by decide) checked32

private def em33 : List ℕ := [1, 11, 13, 17, 31, 121, 143, 169, 187, 221, 289, 341, 403, 527, 961, 1331, 1573, 1859, 2057, 2197, 2431, 2873, 3179, 3751, 3757, 4433, 4913, 5239, 5797, 6851, 8959, 10571, 12493, 14641, 16337, 17303]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked33 : check [11, 13, 17, 31] 32 em33 = true := by
  decide +kernel

private theorem dead33 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 17, 31] 32 → False := by
  exact cutoff H h13 (fixed := [11, 13, 17, 31]) (lo := 32) (em := em33) (by decide) checked33

private def em34 : List ℕ := [1, 11, 13, 17, 37, 121, 143, 169, 187, 221, 289, 407, 481, 629, 1331, 1369, 1573, 1859, 2057, 2197, 2431, 2873, 3179, 3757, 4477, 4913, 5291, 6253, 6919, 8177, 10693, 14641, 15059, 17303, 17797]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked34 : check [11, 13, 17, 37] 38 em34 = true := by
  decide +kernel

private theorem dead34 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 17, 37] 38 → False := by
  exact cutoff H h13 (fixed := [11, 13, 17, 37]) (lo := 38) (em := em34) (by decide) checked34

private def em35 : List ℕ := [1, 11, 13, 17, 121, 143, 169, 187, 221, 289, 1331, 1573, 1859, 2057, 2197, 2431, 2873, 3179, 3757, 4913, 14641, 17303]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked35 : check [11, 13, 17] 39 em35 = true := by
  decide +kernel

private theorem dead35 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 17] 18 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [11, 13, 17]) (lo := 39) (em := em35) (by decide) checked35) ?_ hs
  intro q hq hlo hhi hstate
  have hcases : q ∈ ([19, 23, 29, 31, 37] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · subst q
    exact dead30 H h13 hprime hstate
  · subst q
    exact dead31 H h13 hprime hstate
  · subst q
    exact dead32 H h13 hprime hstate
  · subst q
    exact dead33 H h13 hprime hstate
  · subst q
    exact dead34 H h13 hprime hstate

private def em36 : List ℕ := [1, 11, 13, 19, 23, 29, 121, 143, 169, 209, 247, 253, 299, 319, 361, 377, 437, 529, 551, 667, 841, 1331, 1573, 1859, 2197, 2299, 2717, 2783, 3211, 3289, 3509, 3887, 3971, 4147, 4693, 4807, 4901, 5681, 5819, 6061, 6859, 6877, 7163, 7337, 8303, 8671, 9251, 10051, 10469, 10933, 12167, 12673, 14641, 15341, 15979, 17303, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked36 : check [11, 13, 19, 23, 29] 30 em36 = true := by
  decide +kernel

private theorem dead36 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 19, 23, 29] 30 → False := by
  exact cutoff H h13 (fixed := [11, 13, 19, 23, 29]) (lo := 30) (em := em36) (by decide) checked36

private def em37 : List ℕ := [1, 11, 13, 19, 23, 121, 143, 169, 209, 247, 253, 299, 361, 437, 529, 1331, 1573, 1859, 2197, 2299, 2717, 2783, 3211, 3289, 3887, 3971, 4693, 4807, 5681, 5819, 6859, 6877, 8303, 10051, 12167, 14641, 17303]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked37 : check [11, 13, 19, 23] 30 em37 = true := by
  decide +kernel

private theorem dead37 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 19, 23] 24 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [11, 13, 19, 23]) (lo := 30) (em := em37) (by decide) checked37) ?_ hs
  intro q hq hlo hhi hstate
  have hcases : q ∈ ([29] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead36 H h13 hprime hstate

private def em38 : List ℕ := [1, 11, 13, 19, 29, 121, 143, 169, 209, 247, 319, 361, 377, 551, 841, 1331, 1573, 1859, 2197, 2299, 2717, 3211, 3509, 3971, 4147, 4693, 4901, 6061, 6859, 7163, 9251, 10469, 10933, 14641, 15979, 17303]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked38 : check [11, 13, 19, 29] 30 em38 = true := by
  decide +kernel

private theorem dead38 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 19, 29] 30 → False := by
  exact cutoff H h13 (fixed := [11, 13, 19, 29]) (lo := 30) (em := em38) (by decide) checked38

private def em39 : List ℕ := [1, 11, 13, 19, 31, 121, 143, 169, 209, 247, 341, 361, 403, 589, 961, 1331, 1573, 1859, 2197, 2299, 2717, 3211, 3751, 3971, 4433, 4693, 5239, 6479, 6859, 7657, 10571, 11191, 12493, 14641, 17303, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked39 : check [11, 13, 19, 31] 32 em39 = true := by
  decide +kernel

private theorem dead39 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 19, 31] 32 → False := by
  exact cutoff H h13 (fixed := [11, 13, 19, 31]) (lo := 32) (em := em39) (by decide) checked39

private def em40 : List ℕ := [1, 11, 13, 19, 37, 121, 143, 169, 209, 247, 361, 407, 481, 703, 1331, 1369, 1573, 1859, 2197, 2299, 2717, 3211, 3971, 4477, 4693, 5291, 6253, 6859, 7733, 9139, 13357, 14641, 15059, 17303, 17797]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked40 : check [11, 13, 19, 37] 38 em40 = true := by
  decide +kernel

private theorem dead40 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 19, 37] 38 → False := by
  exact cutoff H h13 (fixed := [11, 13, 19, 37]) (lo := 38) (em := em40) (by decide) checked40

private def em41 : List ℕ := [1, 11, 13, 19, 41, 121, 143, 169, 209, 247, 361, 451, 533, 779, 1331, 1573, 1681, 1859, 2197, 2299, 2717, 3211, 3971, 4693, 4961, 5863, 6859, 6929, 8569, 10127, 14641, 14801, 17303, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked41 : check [11, 13, 19, 41] 42 em41 = true := by
  decide +kernel

private theorem dead41 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 19, 41] 42 → False := by
  exact cutoff H h13 (fixed := [11, 13, 19, 41]) (lo := 42) (em := em41) (by decide) checked41

private def em42 : List ℕ := [1, 11, 13, 19, 43, 121, 143, 169, 209, 247, 361, 473, 559, 817, 1331, 1573, 1849, 1859, 2197, 2299, 2717, 3211, 3971, 4693, 5203, 6149, 6859, 7267, 8987, 10621, 14641, 15523, 17303]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked42 : check [11, 13, 19, 43] 44 em42 = true := by
  decide +kernel

private theorem dead42 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 19, 43] 44 → False := by
  exact cutoff H h13 (fixed := [11, 13, 19, 43]) (lo := 44) (em := em42) (by decide) checked42

private def em43 : List ℕ := [1, 11, 13, 19, 47, 121, 143, 169, 209, 247, 361, 517, 611, 893, 1331, 1573, 1859, 2197, 2209, 2299, 2717, 3211, 3971, 4693, 5687, 6721, 6859, 7943, 9823, 11609, 14641, 16967, 17303]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked43 : check [11, 13, 19, 47] 48 em43 = true := by
  decide +kernel

private theorem dead43 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 19, 47] 48 → False := by
  exact cutoff H h13 (fixed := [11, 13, 19, 47]) (lo := 48) (em := em43) (by decide) checked43

private def em44 : List ℕ := [1, 11, 13, 19, 121, 143, 169, 209, 247, 361, 1331, 1573, 1859, 2197, 2299, 2717, 3211, 3971, 4693, 6859, 14641, 17303]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked44 : check [11, 13, 19] 49 em44 = true := by
  decide +kernel

private theorem dead44 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 19] 20 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [11, 13, 19]) (lo := 49) (em := em44) (by decide) checked44) ?_ hs
  intro q hq hlo hhi hstate
  have hcases : q ∈ ([23, 29, 31, 37, 41, 43, 47] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · subst q
    exact dead37 H h13 hprime hstate
  · subst q
    exact dead38 H h13 hprime hstate
  · subst q
    exact dead39 H h13 hprime hstate
  · subst q
    exact dead40 H h13 hprime hstate
  · subst q
    exact dead41 H h13 hprime hstate
  · subst q
    exact dead42 H h13 hprime hstate
  · subst q
    exact dead43 H h13 hprime hstate

private def em45 : List ℕ := [1, 11, 13, 23, 29, 121, 143, 169, 253, 299, 319, 377, 529, 667, 841, 1331, 1573, 1859, 2197, 2783, 3289, 3509, 3887, 4147, 4901, 5819, 6877, 7337, 8671, 9251, 10933, 12167, 14641, 15341, 17303, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked45 : check [11, 13, 23, 29] 30 em45 = true := by
  decide +kernel

private theorem dead45 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 23, 29] 30 → False := by
  exact cutoff H h13 (fixed := [11, 13, 23, 29]) (lo := 30) (em := em45) (by decide) checked45

private def em46 : List ℕ := [1, 11, 13, 23, 121, 143, 169, 253, 299, 529, 1331, 1573, 1859, 2197, 2783, 3289, 3887, 5819, 6877, 12167, 14641, 17303]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked46 : check [11, 13, 23] 30 em46 = true := by
  decide +kernel

private theorem dead46 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 23] 24 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [11, 13, 23]) (lo := 30) (em := em46) (by decide) checked46) ?_ hs
  intro q hq hlo hhi hstate
  have hcases : q ∈ ([29] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead45 H h13 hprime hstate

private def em47 : List ℕ := [1, 11, 13, 29, 121, 143, 169, 319, 377, 841, 1331, 1573, 1859, 2197, 3509, 4147, 4901, 9251, 10933, 14641, 17303]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked47 : check [11, 13, 29] 30 em47 = true := by
  decide +kernel

private theorem dead47 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 29] 30 → False := by
  exact cutoff H h13 (fixed := [11, 13, 29]) (lo := 30) (em := em47) (by decide) checked47

private def em48 : List ℕ := [1, 11, 13, 31, 121, 143, 169, 341, 403, 961, 1331, 1573, 1859, 2197, 3751, 4433, 5239, 10571, 12493, 14641, 17303]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked48 : check [11, 13, 31] 32 em48 = true := by
  decide +kernel

private theorem dead48 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 31] 32 → False := by
  exact cutoff H h13 (fixed := [11, 13, 31]) (lo := 32) (em := em48) (by decide) checked48

private def em49 : List ℕ := [1, 11, 13, 37, 121, 143, 169, 407, 481, 1331, 1369, 1573, 1859, 2197, 4477, 5291, 6253, 14641, 15059, 17303, 17797]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked49 : check [11, 13, 37] 38 em49 = true := by
  decide +kernel

private theorem dead49 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13, 37] 38 → False := by
  exact cutoff H h13 (fixed := [11, 13, 37]) (lo := 38) (em := em49) (by decide) checked49

private def em50 : List ℕ := [1, 11, 13, 121, 143, 169, 1331, 1573, 1859, 2197, 14641, 17303]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked50 : check [11, 13] 40 em50 = true := by
  decide +kernel

private theorem dead50 {n : ℕ} {S : Finset ℕ} (H : Hyp n S) (h13 : 13 ∈ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 13] 14 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [11, 13]) (lo := 40) (em := em50) (by decide) checked50) ?_ hs
  intro q hq hlo hhi hstate
  have hcases : q ∈ ([17, 19, 23, 29, 31, 37] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5
  · subst q
    exact dead35 H h13 hprime hstate
  · subst q
    exact dead44 H h13 hprime hstate
  · subst q
    exact dead46 H h13 hprime hstate
  · subst q
    exact dead47 H h13 hprime hstate
  · subst q
    exact dead48 H h13 hprime hstate
  · subst q
    exact dead49 H h13 hprime hstate

theorem thirteen_not_mem {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) : 13 ∉ S := by
  classical
  intro h13
  have hS := (Erdos1052FiveRepeatAllCore.basic_facts H).1
  have hprime : ∀ q ∈ S, q.Prime := fun q hq => (hS q hq).1
  have lower : ∀ q ∈ S, q ≠ 11 → q ≠ 13 → 14 ≤ q := by
    intro q hq h11 h13'
    obtain ⟨hp, hge⟩ := hS q hq
    by_contra hlt
    have cases : q = 7 ∨ q = 11 ∨ q = 13 := by
      interval_cases q <;> norm_num at hp <;> norm_num
    rcases cases with heq | heq | heq
    · exact h7 (heq ▸ hq)
    · exact h11 heq
    · exact h13' heq
  by_cases h11 : 11 ∈ S
  · apply dead50 H h13 hprime
    refine ⟨?_, ?_⟩
    · intro q hq
      have heq : q = 11 ∨ q = 13 := by simpa using hq
      rcases heq with heq | heq
      · simpa only [heq] using h11
      · simpa only [heq] using h13
    · intro q hq hnot
      apply lower q hq
      · intro heq
        apply hnot
        simp [heq]
      · intro heq
        apply hnot
        simp [heq]
  · apply dead21 H h13 hprime
    refine ⟨?_, ?_⟩
    · intro q hq
      have heq : q = 13 := by simpa using hq
      simpa only [heq] using h13
    · intro q hq hnot
      apply lower q hq
      · intro heq
        exact h11 (heq ▸ hq)
      · intro heq
        apply hnot
        simp [heq]

end Erdos1052FiveRepeatThirteenExclusion

#print axioms Erdos1052FiveRepeatThirteenExclusion.thirteen_not_mem

/-! Conditional W2 finite support composition. After seven and thirteen are
excluded from the repeated support, ordinary thirteen must occur. The stronger
table always has the explicit contrary hypothesis ordinary13 is absent.
Credit: @DPS0340 PR78127 for the unchanged W2 table and forest bound.
Saved83-node trace plus one root cutoff; no global prime upper bound. -/
namespace Erdos1052FiveRepeatForceOrdinary13
open Erdos1052FiveRepeatPrefix
open Erdos1052FiveRepeatAllCore (Hyp)
open Erdos1052FiveRepeatNoOrdinary13 (check Ordinary)

private theorem cutoff {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) {fixed em : List ℕ} {lo : ℕ}
    (hnd : fixed.Nodup) (hc : check fixed lo em = true)
    (hs : Prefix S fixed lo) : False := by
  classical
  obtain ⟨hdisj, hunion, hlo⟩ := remainder hs
  exact Erdos1052FiveRepeatNoOrdinary13.check_refutes H h13
    fixed (S \ fixed.toFinset) lo em hnd hdisj hunion hlo hc

private def em0 : List ℕ := [1, 11, 17, 19, 23, 29, 121, 187, 209, 253, 289, 319, 323, 361, 391, 437, 493, 529, 551, 667, 841, 1331, 2057, 2299, 2783, 3179, 3509, 3553, 3971, 4301, 4807, 4913, 5423, 5491, 5819, 6061, 6137, 6647, 6859, 7337, 7429, 8303, 8381, 8993, 9251, 9367, 10051, 10469, 11339, 12167, 12673, 14297, 14641, 15341, 15979, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked0 : check [11, 17, 19, 23, 29] 30 em0 = true := by
  decide +kernel

private theorem dead0 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 23, 29] 30 → False := by
  exact cutoff H h13 (fixed := [11, 17, 19, 23, 29]) (lo := 30) (em := em0) (by decide) checked0

private def em1 : List ℕ := [1, 11, 17, 19, 23, 31, 121, 187, 209, 253, 289, 323, 341, 361, 391, 437, 527, 529, 589, 713, 961, 1331, 2057, 2299, 2783, 3179, 3553, 3751, 3971, 4301, 4807, 4913, 5491, 5797, 5819, 6137, 6479, 6647, 6859, 7429, 7843, 8303, 8959, 8993, 10013, 10051, 10571, 11191, 12121, 12167, 13547, 14641, 16337, 16399, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked1 : check [11, 17, 19, 23, 31] 32 em1 = true := by
  decide +kernel

private theorem dead1 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 23, 31] 32 → False := by
  exact cutoff H h13 (fixed := [11, 17, 19, 23, 31]) (lo := 32) (em := em1) (by decide) checked1

private def em2 : List ℕ := [1, 11, 17, 19, 23, 121, 187, 209, 253, 289, 323, 361, 391, 437, 529, 1331, 2057, 2299, 2783, 3179, 3553, 3971, 4301, 4807, 4913, 5491, 5819, 6137, 6647, 6859, 7429, 8303, 8993, 10051, 12167, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked2 : check [11, 17, 19, 23] 35 em2 = true := by
  decide +kernel

private theorem dead2 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 23] 24 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [11, 17, 19, 23]) (lo := 35) (em := em2) (by decide) checked2) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([29, 31] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1
  · subst q
    exact dead0 H h13 hnot13 hprime hstate
  · subst q
    exact dead1 H h13 hnot13 hprime hstate

private def em3 : List ℕ := [1, 11, 17, 19, 29, 31, 121, 187, 209, 289, 319, 323, 341, 361, 493, 527, 551, 589, 841, 899, 961, 1331, 2057, 2299, 3179, 3509, 3553, 3751, 3971, 4913, 5423, 5491, 5797, 6061, 6137, 6479, 6859, 8381, 8959, 9251, 9367, 9889, 10013, 10469, 10571, 11191, 14297, 14641, 15283, 15979, 16337, 17081, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked3 : check [11, 17, 19, 29, 31] 32 em3 = true := by
  decide +kernel

private theorem dead3 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 29, 31] 32 → False := by
  exact cutoff H h13 (fixed := [11, 17, 19, 29, 31]) (lo := 32) (em := em3) (by decide) checked3

private def em4 : List ℕ := [1, 11, 17, 19, 29, 121, 187, 209, 289, 319, 323, 361, 493, 551, 841, 1331, 2057, 2299, 3179, 3509, 3553, 3971, 4913, 5423, 5491, 6061, 6137, 6859, 8381, 9251, 9367, 10469, 14297, 14641, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked4 : check [11, 17, 19, 29] 33 em4 = true := by
  decide +kernel

private theorem dead4 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [11, 17, 19, 29]) (lo := 33) (em := em4) (by decide) checked4) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([31] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead3 H h13 hnot13 hprime hstate

private def em5 : List ℕ := [1, 11, 17, 19, 31, 121, 187, 209, 289, 323, 341, 361, 527, 589, 961, 1331, 2057, 2299, 3179, 3553, 3751, 3971, 4913, 5491, 5797, 6137, 6479, 6859, 8959, 10013, 10571, 11191, 14641, 16337, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked5 : check [11, 17, 19, 31] 32 em5 = true := by
  decide +kernel

private theorem dead5 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 31] 32 → False := by
  exact cutoff H h13 (fixed := [11, 17, 19, 31]) (lo := 32) (em := em5) (by decide) checked5

private def em6 : List ℕ := [1, 11, 17, 19, 37, 121, 187, 209, 289, 323, 361, 407, 629, 703, 1331, 1369, 2057, 2299, 3179, 3553, 3971, 4477, 4913, 5491, 6137, 6859, 6919, 7733, 10693, 11951, 13357, 14641, 15059]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked6 : check [11, 17, 19, 37] 38 em6 = true := by
  decide +kernel

private theorem dead6 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 37] 38 → False := by
  exact cutoff H h13 (fixed := [11, 17, 19, 37]) (lo := 38) (em := em6) (by decide) checked6

private def em7 : List ℕ := [1, 11, 17, 19, 41, 121, 187, 209, 289, 323, 361, 451, 697, 779, 1331, 1681, 2057, 2299, 3179, 3553, 3971, 4913, 4961, 5491, 6137, 6859, 7667, 8569, 11849, 13243, 14641, 14801, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked7 : check [11, 17, 19, 41] 42 em7 = true := by
  decide +kernel

private theorem dead7 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 41] 42 → False := by
  exact cutoff H h13 (fixed := [11, 17, 19, 41]) (lo := 42) (em := em7) (by decide) checked7

private def em8 : List ℕ := [1, 11, 17, 19, 43, 121, 187, 209, 289, 323, 361, 473, 731, 817, 1331, 1849, 2057, 2299, 3179, 3553, 3971, 4913, 5203, 5491, 6137, 6859, 8041, 8987, 12427, 13889, 14641, 15523]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked8 : check [11, 17, 19, 43] 44 em8 = true := by
  decide +kernel

private theorem dead8 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 43] 44 → False := by
  exact cutoff H h13 (fixed := [11, 17, 19, 43]) (lo := 44) (em := em8) (by decide) checked8

private def em9 : List ℕ := [1, 11, 17, 19, 47, 121, 187, 209, 289, 323, 361, 517, 799, 893, 1331, 2057, 2209, 2299, 3179, 3553, 3971, 4913, 5491, 5687, 6137, 6859, 8789, 9823, 13583, 14641, 15181, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked9 : check [11, 17, 19, 47] 48 em9 = true := by
  decide +kernel

private theorem dead9 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 47] 48 → False := by
  exact cutoff H h13 (fixed := [11, 17, 19, 47]) (lo := 48) (em := em9) (by decide) checked9

private def em10 : List ℕ := [1, 11, 17, 19, 53, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1331, 2057, 2299, 2809, 3179, 3553, 3971, 4913, 5491, 6137, 6413, 6859, 9911, 11077, 14641, 15317, 17119, 19133]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked10 : check [11, 17, 19, 53] 54 em10 = true := by
  decide +kernel

private theorem dead10 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19, 53] 54 → False := by
  exact cutoff H h13 (fixed := [11, 17, 19, 53]) (lo := 54) (em := em10) (by decide) checked10

private def em11 : List ℕ := [1, 11, 17, 19, 121, 187, 209, 289, 323, 361, 1331, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6859, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked11 : check [11, 17, 19] 55 em11 = true := by
  decide +kernel

private theorem dead11 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 19] 20 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [11, 17, 19]) (lo := 55) (em := em11) (by decide) checked11) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([23, 29, 31, 37, 41, 43, 47, 53] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7
  · subst q
    exact dead2 H h13 hnot13 hprime hstate
  · subst q
    exact dead4 H h13 hnot13 hprime hstate
  · subst q
    exact dead5 H h13 hnot13 hprime hstate
  · subst q
    exact dead6 H h13 hnot13 hprime hstate
  · subst q
    exact dead7 H h13 hnot13 hprime hstate
  · subst q
    exact dead8 H h13 hnot13 hprime hstate
  · subst q
    exact dead9 H h13 hnot13 hprime hstate
  · subst q
    exact dead10 H h13 hnot13 hprime hstate

private def em12 : List ℕ := [1, 11, 17, 23, 29, 121, 187, 253, 289, 319, 391, 493, 529, 667, 841, 1331, 2057, 2783, 3179, 3509, 4301, 4913, 5423, 5819, 6647, 7337, 8381, 8993, 9251, 11339, 12167, 14297, 14641, 15341, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked12 : check [11, 17, 23, 29] 30 em12 = true := by
  decide +kernel

private theorem dead12 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 23, 29] 30 → False := by
  exact cutoff H h13 (fixed := [11, 17, 23, 29]) (lo := 30) (em := em12) (by decide) checked12

private def em13 : List ℕ := [1, 11, 17, 23, 121, 187, 253, 289, 391, 529, 1331, 2057, 2783, 3179, 4301, 4913, 5819, 6647, 8993, 12167, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked13 : check [11, 17, 23] 31 em13 = true := by
  decide +kernel

private theorem dead13 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 23] 24 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [11, 17, 23]) (lo := 31) (em := em13) (by decide) checked13) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([29] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead12 H h13 hnot13 hprime hstate

private def em14 : List ℕ := [1, 11, 17, 29, 121, 187, 289, 319, 493, 841, 1331, 2057, 3179, 3509, 4913, 5423, 8381, 9251, 14297, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked14 : check [11, 17, 29] 30 em14 = true := by
  decide +kernel

private theorem dead14 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 29] 30 → False := by
  exact cutoff H h13 (fixed := [11, 17, 29]) (lo := 30) (em := em14) (by decide) checked14

private def em15 : List ℕ := [1, 11, 17, 31, 121, 187, 289, 341, 527, 961, 1331, 2057, 3179, 3751, 4913, 5797, 8959, 10571, 14641, 16337]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked15 : check [11, 17, 31] 32 em15 = true := by
  decide +kernel

private theorem dead15 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 31] 32 → False := by
  exact cutoff H h13 (fixed := [11, 17, 31]) (lo := 32) (em := em15) (by decide) checked15

private def em16 : List ℕ := [1, 11, 17, 37, 121, 187, 289, 407, 629, 1331, 1369, 2057, 3179, 4477, 4913, 6919, 10693, 14641, 15059]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked16 : check [11, 17, 37] 38 em16 = true := by
  decide +kernel

private theorem dead16 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 37] 38 → False := by
  exact cutoff H h13 (fixed := [11, 17, 37]) (lo := 38) (em := em16) (by decide) checked16

private def em17 : List ℕ := [1, 11, 17, 41, 121, 187, 289, 451, 697, 1331, 1681, 2057, 3179, 4913, 4961, 7667, 11849, 14641, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked17 : check [11, 17, 41] 42 em17 = true := by
  decide +kernel

private theorem dead17 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17, 41] 42 → False := by
  exact cutoff H h13 (fixed := [11, 17, 41]) (lo := 42) (em := em17) (by decide) checked17

private def em18 : List ℕ := [1, 11, 17, 121, 187, 289, 1331, 2057, 3179, 4913, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked18 : check [11, 17] 42 em18 = true := by
  decide +kernel

private theorem dead18 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 17] 18 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [11, 17]) (lo := 42) (em := em18) (by decide) checked18) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([19, 23, 29, 31, 37, 41] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5
  · subst q
    exact dead11 H h13 hnot13 hprime hstate
  · subst q
    exact dead13 H h13 hnot13 hprime hstate
  · subst q
    exact dead14 H h13 hnot13 hprime hstate
  · subst q
    exact dead15 H h13 hnot13 hprime hstate
  · subst q
    exact dead16 H h13 hnot13 hprime hstate
  · subst q
    exact dead17 H h13 hnot13 hprime hstate

private def em19 : List ℕ := [1, 11, 19, 23, 29, 121, 209, 253, 319, 361, 437, 529, 551, 667, 841, 1331, 2299, 2783, 3509, 3971, 4807, 5819, 6061, 6859, 7337, 8303, 9251, 10051, 10469, 12167, 12673, 14641, 15341, 15979, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked19 : check [11, 19, 23, 29] 30 em19 = true := by
  decide +kernel

private theorem dead19 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 23, 29] 30 → False := by
  exact cutoff H h13 (fixed := [11, 19, 23, 29]) (lo := 30) (em := em19) (by decide) checked19

private def em20 : List ℕ := [1, 11, 19, 23, 31, 121, 209, 253, 341, 361, 437, 529, 589, 713, 961, 1331, 2299, 2783, 3751, 3971, 4807, 5819, 6479, 6859, 7843, 8303, 10051, 10571, 11191, 12167, 13547, 14641, 16399, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked20 : check [11, 19, 23, 31] 32 em20 = true := by
  decide +kernel

private theorem dead20 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 23, 31] 32 → False := by
  exact cutoff H h13 (fixed := [11, 19, 23, 31]) (lo := 32) (em := em20) (by decide) checked20

private def em21 : List ℕ := [1, 11, 19, 23, 37, 121, 209, 253, 361, 407, 437, 529, 703, 851, 1331, 1369, 2299, 2783, 3971, 4477, 4807, 5819, 6859, 7733, 8303, 9361, 10051, 12167, 13357, 14641, 15059, 16169, 19573]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked21 : check [11, 19, 23, 37] 38 em21 = true := by
  decide +kernel

private theorem dead21 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 23, 37] 38 → False := by
  exact cutoff H h13 (fixed := [11, 19, 23, 37]) (lo := 38) (em := em21) (by decide) checked21

private def em22 : List ℕ := [1, 11, 19, 23, 121, 209, 253, 361, 437, 529, 1331, 2299, 2783, 3971, 4807, 5819, 6859, 8303, 10051, 12167, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked22 : check [11, 19, 23] 39 em22 = true := by
  decide +kernel

private theorem dead22 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 23] 24 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [11, 19, 23]) (lo := 39) (em := em22) (by decide) checked22) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([29, 31, 37] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2
  · subst q
    exact dead19 H h13 hnot13 hprime hstate
  · subst q
    exact dead20 H h13 hnot13 hprime hstate
  · subst q
    exact dead21 H h13 hnot13 hprime hstate

private def em23 : List ℕ := [1, 11, 19, 29, 31, 121, 209, 319, 341, 361, 551, 589, 841, 899, 961, 1331, 2299, 3509, 3751, 3971, 6061, 6479, 6859, 9251, 9889, 10469, 10571, 11191, 14641, 15979, 17081, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked23 : check [11, 19, 29, 31] 32 em23 = true := by
  decide +kernel

private theorem dead23 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 29, 31] 32 → False := by
  exact cutoff H h13 (fixed := [11, 19, 29, 31]) (lo := 32) (em := em23) (by decide) checked23

private def em24 : List ℕ := [1, 11, 19, 29, 37, 121, 209, 319, 361, 407, 551, 703, 841, 1073, 1331, 1369, 2299, 3509, 3971, 4477, 6061, 6859, 7733, 9251, 10469, 11803, 13357, 14641, 15059, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked24 : check [11, 19, 29, 37] 38 em24 = true := by
  decide +kernel

private theorem dead24 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 29, 37] 38 → False := by
  exact cutoff H h13 (fixed := [11, 19, 29, 37]) (lo := 38) (em := em24) (by decide) checked24

private def em25 : List ℕ := [1, 11, 19, 29, 121, 209, 319, 361, 551, 841, 1331, 2299, 3509, 3971, 6061, 6859, 9251, 10469, 14641, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked25 : check [11, 19, 29] 38 em25 = true := by
  decide +kernel

private theorem dead25 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [11, 19, 29]) (lo := 38) (em := em25) (by decide) checked25) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([31, 37] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1
  · subst q
    exact dead23 H h13 hnot13 hprime hstate
  · subst q
    exact dead24 H h13 hnot13 hprime hstate

private def em26 : List ℕ := [1, 11, 19, 31, 121, 209, 341, 361, 589, 961, 1331, 2299, 3751, 3971, 6479, 6859, 10571, 11191, 14641, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked26 : check [11, 19, 31] 32 em26 = true := by
  decide +kernel

private theorem dead26 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 31] 32 → False := by
  exact cutoff H h13 (fixed := [11, 19, 31]) (lo := 32) (em := em26) (by decide) checked26

private def em27 : List ℕ := [1, 11, 19, 37, 121, 209, 361, 407, 703, 1331, 1369, 2299, 3971, 4477, 6859, 7733, 13357, 14641, 15059]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked27 : check [11, 19, 37] 38 em27 = true := by
  decide +kernel

private theorem dead27 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 37] 38 → False := by
  exact cutoff H h13 (fixed := [11, 19, 37]) (lo := 38) (em := em27) (by decide) checked27

private def em28 : List ℕ := [1, 11, 19, 41, 121, 209, 361, 451, 779, 1331, 1681, 2299, 3971, 4961, 6859, 8569, 14641, 14801, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked28 : check [11, 19, 41] 42 em28 = true := by
  decide +kernel

private theorem dead28 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 41] 42 → False := by
  exact cutoff H h13 (fixed := [11, 19, 41]) (lo := 42) (em := em28) (by decide) checked28

private def em29 : List ℕ := [1, 11, 19, 43, 121, 209, 361, 473, 817, 1331, 1849, 2299, 3971, 5203, 6859, 8987, 14641, 15523]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked29 : check [11, 19, 43] 44 em29 = true := by
  decide +kernel

private theorem dead29 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 43] 44 → False := by
  exact cutoff H h13 (fixed := [11, 19, 43]) (lo := 44) (em := em29) (by decide) checked29

private def em30 : List ℕ := [1, 11, 19, 47, 121, 209, 361, 517, 893, 1331, 2209, 2299, 3971, 5687, 6859, 9823, 14641, 16967]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked30 : check [11, 19, 47] 48 em30 = true := by
  decide +kernel

private theorem dead30 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19, 47] 48 → False := by
  exact cutoff H h13 (fixed := [11, 19, 47]) (lo := 48) (em := em30) (by decide) checked30

private def em31 : List ℕ := [1, 11, 19, 121, 209, 361, 1331, 2299, 3971, 6859, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked31 : check [11, 19] 51 em31 = true := by
  decide +kernel

private theorem dead31 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 19] 20 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [11, 19]) (lo := 51) (em := em31) (by decide) checked31) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([23, 29, 31, 37, 41, 43, 47] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6
  · subst q
    exact dead22 H h13 hnot13 hprime hstate
  · subst q
    exact dead25 H h13 hnot13 hprime hstate
  · subst q
    exact dead26 H h13 hnot13 hprime hstate
  · subst q
    exact dead27 H h13 hnot13 hprime hstate
  · subst q
    exact dead28 H h13 hnot13 hprime hstate
  · subst q
    exact dead29 H h13 hnot13 hprime hstate
  · subst q
    exact dead30 H h13 hnot13 hprime hstate

private def em32 : List ℕ := [1, 11, 23, 29, 121, 253, 319, 529, 667, 841, 1331, 2783, 3509, 5819, 7337, 9251, 12167, 14641, 15341, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked32 : check [11, 23, 29] 30 em32 = true := by
  decide +kernel

private theorem dead32 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 23, 29] 30 → False := by
  exact cutoff H h13 (fixed := [11, 23, 29]) (lo := 30) (em := em32) (by decide) checked32

private def em33 : List ℕ := [1, 11, 23, 31, 121, 253, 341, 529, 713, 961, 1331, 2783, 3751, 5819, 7843, 10571, 12167, 14641, 16399]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked33 : check [11, 23, 31] 32 em33 = true := by
  decide +kernel

private theorem dead33 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 23, 31] 32 → False := by
  exact cutoff H h13 (fixed := [11, 23, 31]) (lo := 32) (em := em33) (by decide) checked33

private def em34 : List ℕ := [1, 11, 23, 121, 253, 529, 1331, 2783, 5819, 12167, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked34 : check [11, 23] 34 em34 = true := by
  decide +kernel

private theorem dead34 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 23] 24 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [11, 23]) (lo := 34) (em := em34) (by decide) checked34) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([29, 31] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1
  · subst q
    exact dead32 H h13 hnot13 hprime hstate
  · subst q
    exact dead33 H h13 hnot13 hprime hstate

private def em35 : List ℕ := [1, 11, 29, 31, 121, 319, 341, 841, 899, 961, 1331, 3509, 3751, 9251, 9889, 10571, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked35 : check [11, 29, 31] 32 em35 = true := by
  decide +kernel

private theorem dead35 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 29, 31] 32 → False := by
  exact cutoff H h13 (fixed := [11, 29, 31]) (lo := 32) (em := em35) (by decide) checked35

private def em36 : List ℕ := [1, 11, 29, 121, 319, 841, 1331, 3509, 9251, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked36 : check [11, 29] 34 em36 = true := by
  decide +kernel

private theorem dead36 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [11, 29]) (lo := 34) (em := em36) (by decide) checked36) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([31] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead35 H h13 hnot13 hprime hstate

private def em37 : List ℕ := [1, 11, 31, 121, 341, 961, 1331, 3751, 10571, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked37 : check [11, 31] 32 em37 = true := by
  decide +kernel

private theorem dead37 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 31] 32 → False := by
  exact cutoff H h13 (fixed := [11, 31]) (lo := 32) (em := em37) (by decide) checked37

private def em38 : List ℕ := [1, 11, 37, 121, 407, 1331, 1369, 4477, 14641, 15059]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked38 : check [11, 37] 38 em38 = true := by
  decide +kernel

private theorem dead38 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 37] 38 → False := by
  exact cutoff H h13 (fixed := [11, 37]) (lo := 38) (em := em38) (by decide) checked38

private def em39 : List ℕ := [1, 11, 41, 121, 451, 1331, 1681, 4961, 14641, 18491]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked39 : check [11, 41] 42 em39 = true := by
  decide +kernel

private theorem dead39 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11, 41] 42 → False := by
  exact cutoff H h13 (fixed := [11, 41]) (lo := 42) (em := em39) (by decide) checked39

private def em40 : List ℕ := [1, 11, 121, 1331, 14641]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked40 : check [11] 42 em40 = true := by
  decide +kernel

private theorem dead40 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [11] 12 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [11]) (lo := 42) (em := em40) (by decide) checked40) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([17, 19, 23, 29, 31, 37, 41] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6
  · subst q
    exact dead18 H h13 hnot13 hprime hstate
  · subst q
    exact dead31 H h13 hnot13 hprime hstate
  · subst q
    exact dead34 H h13 hnot13 hprime hstate
  · subst q
    exact dead36 H h13 hnot13 hprime hstate
  · subst q
    exact dead37 H h13 hnot13 hprime hstate
  · subst q
    exact dead38 H h13 hnot13 hprime hstate
  · subst q
    exact dead39 H h13 hnot13 hprime hstate

private def em41 : List ℕ := [1, 17, 19, 23, 29, 289, 323, 361, 391, 437, 493, 529, 551, 667, 841, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8381, 8993, 9367, 10051, 10469, 11339, 12167, 12673, 14297, 15341, 15979, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked41 : check [17, 19, 23, 29] 30 em41 = true := by
  decide +kernel

private theorem dead41 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 29] 30 → False := by
  exact cutoff H h13 (fixed := [17, 19, 23, 29]) (lo := 30) (em := em41) (by decide) checked41

private def em42 : List ℕ := [1, 17, 19, 23, 31, 289, 323, 361, 391, 437, 527, 529, 589, 713, 961, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8959, 8993, 10013, 10051, 11191, 12121, 12167, 13547, 16337, 16399, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked42 : check [17, 19, 23, 31] 32 em42 = true := by
  decide +kernel

private theorem dead42 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23, 31] 32 → False := by
  exact cutoff H h13 (fixed := [17, 19, 23, 31]) (lo := 32) (em := em42) (by decide) checked42

private def em43 : List ℕ := [1, 17, 19, 23, 289, 323, 361, 391, 437, 529, 4913, 5491, 6137, 6647, 6859, 7429, 8303, 8993, 10051, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked43 : check [17, 19, 23] 33 em43 = true := by
  decide +kernel

private theorem dead43 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 23] 24 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [17, 19, 23]) (lo := 33) (em := em43) (by decide) checked43) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([29, 31] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1
  · subst q
    exact dead41 H h13 hnot13 hprime hstate
  · subst q
    exact dead42 H h13 hnot13 hprime hstate

private def em44 : List ℕ := [1, 17, 19, 29, 31, 289, 323, 361, 493, 527, 551, 589, 841, 899, 961, 4913, 5491, 6137, 6859, 8381, 8959, 9367, 10013, 10469, 11191, 14297, 15283, 15979, 16337, 17081, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked44 : check [17, 19, 29, 31] 32 em44 = true := by
  decide +kernel

private theorem dead44 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 29, 31] 32 → False := by
  exact cutoff H h13 (fixed := [17, 19, 29, 31]) (lo := 32) (em := em44) (by decide) checked44

private def em45 : List ℕ := [1, 17, 19, 29, 289, 323, 361, 493, 551, 841, 4913, 5491, 6137, 6859, 8381, 9367, 10469, 14297, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked45 : check [17, 19, 29] 32 em45 = true := by
  decide +kernel

private theorem dead45 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [17, 19, 29]) (lo := 32) (em := em45) (by decide) checked45) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([31] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead44 H h13 hnot13 hprime hstate

private def em46 : List ℕ := [1, 17, 19, 31, 289, 323, 361, 527, 589, 961, 4913, 5491, 6137, 6859, 8959, 10013, 11191, 16337, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked46 : check [17, 19, 31] 32 em46 = true := by
  decide +kernel

private theorem dead46 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 31] 32 → False := by
  exact cutoff H h13 (fixed := [17, 19, 31]) (lo := 32) (em := em46) (by decide) checked46

private def em47 : List ℕ := [1, 17, 19, 37, 289, 323, 361, 629, 703, 1369, 4913, 5491, 6137, 6859, 10693, 11951, 13357]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked47 : check [17, 19, 37] 38 em47 = true := by
  decide +kernel

private theorem dead47 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 37] 38 → False := by
  exact cutoff H h13 (fixed := [17, 19, 37]) (lo := 38) (em := em47) (by decide) checked47

private def em48 : List ℕ := [1, 17, 19, 41, 289, 323, 361, 697, 779, 1681, 4913, 5491, 6137, 6859, 11849, 13243, 14801]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked48 : check [17, 19, 41] 42 em48 = true := by
  decide +kernel

private theorem dead48 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 41] 42 → False := by
  exact cutoff H h13 (fixed := [17, 19, 41]) (lo := 42) (em := em48) (by decide) checked48

private def em49 : List ℕ := [1, 17, 19, 43, 289, 323, 361, 731, 817, 1849, 4913, 5491, 6137, 6859, 12427, 13889, 15523]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked49 : check [17, 19, 43] 44 em49 = true := by
  decide +kernel

private theorem dead49 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19, 43] 44 → False := by
  exact cutoff H h13 (fixed := [17, 19, 43]) (lo := 44) (em := em49) (by decide) checked49

private def em50 : List ℕ := [1, 17, 19, 289, 323, 361, 4913, 5491, 6137, 6859]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked50 : check [17, 19] 44 em50 = true := by
  decide +kernel

private theorem dead50 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 19] 20 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [17, 19]) (lo := 44) (em := em50) (by decide) checked50) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([23, 29, 31, 37, 41, 43] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5
  · subst q
    exact dead43 H h13 hnot13 hprime hstate
  · subst q
    exact dead45 H h13 hnot13 hprime hstate
  · subst q
    exact dead46 H h13 hnot13 hprime hstate
  · subst q
    exact dead47 H h13 hnot13 hprime hstate
  · subst q
    exact dead48 H h13 hnot13 hprime hstate
  · subst q
    exact dead49 H h13 hnot13 hprime hstate

private def em51 : List ℕ := [1, 17, 23, 29, 289, 391, 493, 529, 667, 841, 4913, 6647, 8381, 8993, 11339, 12167, 14297, 15341, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked51 : check [17, 23, 29] 30 em51 = true := by
  decide +kernel

private theorem dead51 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 23, 29] 30 → False := by
  exact cutoff H h13 (fixed := [17, 23, 29]) (lo := 30) (em := em51) (by decide) checked51

private def em52 : List ℕ := [1, 17, 23, 289, 391, 529, 4913, 6647, 8993, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked52 : check [17, 23] 31 em52 = true := by
  decide +kernel

private theorem dead52 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 23] 24 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [17, 23]) (lo := 31) (em := em52) (by decide) checked52) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([29] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead51 H h13 hnot13 hprime hstate

private def em53 : List ℕ := [1, 17, 29, 289, 493, 841, 4913, 8381, 14297]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked53 : check [17, 29] 31 em53 = true := by
  decide +kernel

private theorem dead53 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [17, 29]) (lo := 31) (em := em53) (by decide) checked53) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  exact List.not_mem_nil hcases

private def em54 : List ℕ := [1, 17, 31, 289, 527, 961, 4913, 8959, 16337]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked54 : check [17, 31] 32 em54 = true := by
  decide +kernel

private theorem dead54 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 31] 32 → False := by
  exact cutoff H h13 (fixed := [17, 31]) (lo := 32) (em := em54) (by decide) checked54

private def em55 : List ℕ := [1, 17, 37, 289, 629, 1369, 4913, 10693]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked55 : check [17, 37] 38 em55 = true := by
  decide +kernel

private theorem dead55 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17, 37] 38 → False := by
  exact cutoff H h13 (fixed := [17, 37]) (lo := 38) (em := em55) (by decide) checked55

private def em56 : List ℕ := [1, 17, 289, 4913]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked56 : check [17] 39 em56 = true := by
  decide +kernel

private theorem dead56 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [17] 18 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [17]) (lo := 39) (em := em56) (by decide) checked56) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([19, 23, 29, 31, 37] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4
  · subst q
    exact dead50 H h13 hnot13 hprime hstate
  · subst q
    exact dead52 H h13 hnot13 hprime hstate
  · subst q
    exact dead53 H h13 hnot13 hprime hstate
  · subst q
    exact dead54 H h13 hnot13 hprime hstate
  · subst q
    exact dead55 H h13 hnot13 hprime hstate

private def em57 : List ℕ := [1, 19, 23, 29, 361, 437, 529, 551, 667, 841, 6859, 8303, 10051, 10469, 12167, 12673, 15341, 15979, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked57 : check [19, 23, 29] 30 em57 = true := by
  decide +kernel

private theorem dead57 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 29] 30 → False := by
  exact cutoff H h13 (fixed := [19, 23, 29]) (lo := 30) (em := em57) (by decide) checked57

private def em58 : List ℕ := [1, 19, 23, 31, 361, 437, 529, 589, 713, 961, 6859, 8303, 10051, 11191, 12167, 13547, 16399, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked58 : check [19, 23, 31] 32 em58 = true := by
  decide +kernel

private theorem dead58 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23, 31] 32 → False := by
  exact cutoff H h13 (fixed := [19, 23, 31]) (lo := 32) (em := em58) (by decide) checked58

private def em59 : List ℕ := [1, 19, 23, 361, 437, 529, 6859, 8303, 10051, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked59 : check [19, 23] 37 em59 = true := by
  decide +kernel

private theorem dead59 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 23] 24 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [19, 23]) (lo := 37) (em := em59) (by decide) checked59) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([29, 31] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1
  · subst q
    exact dead57 H h13 hnot13 hprime hstate
  · subst q
    exact dead58 H h13 hnot13 hprime hstate

private def em60 : List ℕ := [1, 19, 29, 31, 361, 551, 589, 841, 899, 961, 6859, 10469, 11191, 15979, 17081, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked60 : check [19, 29, 31] 32 em60 = true := by
  decide +kernel

private theorem dead60 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 29, 31] 32 → False := by
  exact cutoff H h13 (fixed := [19, 29, 31]) (lo := 32) (em := em60) (by decide) checked60

private def em61 : List ℕ := [1, 19, 29, 361, 551, 841, 6859, 10469, 15979]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked61 : check [19, 29] 36 em61 = true := by
  decide +kernel

private theorem dead61 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [19, 29]) (lo := 36) (em := em61) (by decide) checked61) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([31] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead60 H h13 hnot13 hprime hstate

private def em62 : List ℕ := [1, 19, 31, 361, 589, 961, 6859, 11191, 18259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked62 : check [19, 31] 32 em62 = true := by
  decide +kernel

private theorem dead62 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 31] 32 → False := by
  exact cutoff H h13 (fixed := [19, 31]) (lo := 32) (em := em62) (by decide) checked62

private def em63 : List ℕ := [1, 19, 37, 361, 703, 1369, 6859, 13357]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked63 : check [19, 37] 38 em63 = true := by
  decide +kernel

private theorem dead63 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 37] 38 → False := by
  exact cutoff H h13 (fixed := [19, 37]) (lo := 38) (em := em63) (by decide) checked63

private def em64 : List ℕ := [1, 19, 41, 361, 779, 1681, 6859, 14801]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked64 : check [19, 41] 42 em64 = true := by
  decide +kernel

private theorem dead64 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 41] 42 → False := by
  exact cutoff H h13 (fixed := [19, 41]) (lo := 42) (em := em64) (by decide) checked64

private def em65 : List ℕ := [1, 19, 43, 361, 817, 1849, 6859, 15523]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked65 : check [19, 43] 44 em65 = true := by
  decide +kernel

private theorem dead65 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19, 43] 44 → False := by
  exact cutoff H h13 (fixed := [19, 43]) (lo := 44) (em := em65) (by decide) checked65

private def em66 : List ℕ := [1, 19, 361, 6859]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked66 : check [19] 45 em66 = true := by
  decide +kernel

private theorem dead66 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [19] 20 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [19]) (lo := 45) (em := em66) (by decide) checked66) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([23, 29, 31, 37, 41, 43] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5
  · subst q
    exact dead59 H h13 hnot13 hprime hstate
  · subst q
    exact dead61 H h13 hnot13 hprime hstate
  · subst q
    exact dead62 H h13 hnot13 hprime hstate
  · subst q
    exact dead63 H h13 hnot13 hprime hstate
  · subst q
    exact dead64 H h13 hnot13 hprime hstate
  · subst q
    exact dead65 H h13 hnot13 hprime hstate

private def em67 : List ℕ := [1, 23, 29, 529, 667, 841, 12167, 15341, 19343]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked67 : check [23, 29] 30 em67 = true := by
  decide +kernel

private theorem dead67 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [23, 29] 30 → False := by
  exact cutoff H h13 (fixed := [23, 29]) (lo := 30) (em := em67) (by decide) checked67

private def em68 : List ℕ := [1, 23, 31, 529, 713, 961, 12167, 16399]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked68 : check [23, 31] 32 em68 = true := by
  decide +kernel

private theorem dead68 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [23, 31] 32 → False := by
  exact cutoff H h13 (fixed := [23, 31]) (lo := 32) (em := em68) (by decide) checked68

private def em69 : List ℕ := [1, 23, 529, 12167]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked69 : check [23] 34 em69 = true := by
  decide +kernel

private theorem dead69 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [23] 24 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [23]) (lo := 34) (em := em69) (by decide) checked69) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([29, 31] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1
  · subst q
    exact dead67 H h13 hnot13 hprime hstate
  · subst q
    exact dead68 H h13 hnot13 hprime hstate

private def em70 : List ℕ := [1, 29, 31, 841, 899, 961]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked70 : check [29, 31] 32 em70 = true := by
  decide +kernel

private theorem dead70 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [29, 31] 32 → False := by
  exact cutoff H h13 (fixed := [29, 31]) (lo := 32) (em := em70) (by decide) checked70

private def em71 : List ℕ := [1, 29, 841]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked71 : check [29] 34 em71 = true := by
  decide +kernel

private theorem dead71 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [29] 30 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := [29]) (lo := 34) (em := em71) (by decide) checked71) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([31] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  subst q
  exact dead70 H h13 hnot13 hprime hstate

private def em72 : List ℕ := [1, 31, 961]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked72 : check [31] 32 em72 = true := by
  decide +kernel

private theorem dead72 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [31] 32 → False := by
  exact cutoff H h13 (fixed := [31]) (lo := 32) (em := em72) (by decide) checked72

private def em73 : List ℕ := [1, 37, 1369]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked73 : check [37] 38 em73 = true := by
  decide +kernel

private theorem dead73 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [37] 38 → False := by
  exact cutoff H h13 (fixed := [37]) (lo := 38) (em := em73) (by decide) checked73

private def em74 : List ℕ := [1, 41, 1681]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked74 : check [41] 42 em74 = true := by
  decide +kernel

private theorem dead74 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [41] 42 → False := by
  exact cutoff H h13 (fixed := [41]) (lo := 42) (em := em74) (by decide) checked74

private def em75 : List ℕ := [1, 43, 1849]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked75 : check [43] 44 em75 = true := by
  decide +kernel

private theorem dead75 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [43] 44 → False := by
  exact cutoff H h13 (fixed := [43]) (lo := 44) (em := em75) (by decide) checked75

private def em76 : List ℕ := [1, 47, 2209]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked76 : check [47] 48 em76 = true := by
  decide +kernel

private theorem dead76 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [47] 48 → False := by
  exact cutoff H h13 (fixed := [47]) (lo := 48) (em := em76) (by decide) checked76

private def em77 : List ℕ := [1, 53, 2809]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked77 : check [53] 54 em77 = true := by
  decide +kernel

private theorem dead77 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [53] 54 → False := by
  exact cutoff H h13 (fixed := [53]) (lo := 54) (em := em77) (by decide) checked77

private def em78 : List ℕ := [1, 59, 3481]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked78 : check [59] 60 em78 = true := by
  decide +kernel

private theorem dead78 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [59] 60 → False := by
  exact cutoff H h13 (fixed := [59]) (lo := 60) (em := em78) (by decide) checked78

private def em79 : List ℕ := [1, 61, 3721]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked79 : check [61] 62 em79 = true := by
  decide +kernel

private theorem dead79 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [61] 62 → False := by
  exact cutoff H h13 (fixed := [61]) (lo := 62) (em := em79) (by decide) checked79

private def em80 : List ℕ := [1, 67, 4489]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked80 : check [67] 68 em80 = true := by
  decide +kernel

private theorem dead80 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [67] 68 → False := by
  exact cutoff H h13 (fixed := [67]) (lo := 68) (em := em80) (by decide) checked80

private def em81 : List ℕ := [1, 71, 5041]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked81 : check [71] 72 em81 = true := by
  decide +kernel

private theorem dead81 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [71] 72 → False := by
  exact cutoff H h13 (fixed := [71]) (lo := 72) (em := em81) (by decide) checked81

private def em82 : List ℕ := [1, 73, 5329]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked82 : check [73] 74 em82 = true := by
  decide +kernel

private theorem dead82 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [73] 74 → False := by
  exact cutoff H h13 (fixed := [73]) (lo := 74) (em := em82) (by decide) checked82

private def em83 : List ℕ := [1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked83 : check [] 79 em83 = true := by
  decide +kernel

private theorem dead83 {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h13 : 13 ∉ Ordinary n S) (hnot13 : 13 ∉ S)
    (hprime : ∀ q ∈ S, q.Prime) : Prefix S [] 11 → False := by
  intro hs
  refine refute_by_next hprime (cutoff H h13 (fixed := []) (lo := 79) (em := em83) (by decide) checked83) ?_ hs
  intro q hq hlo hhi hstate
  have hqS : q ∈ S := hstate.1 (List.mem_toFinset.mpr (by simp))
  have hq13 : q ≠ 13 := fun heq => hnot13 (heq ▸ hqS)
  have hcases : q ∈ ([11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73] : List ℕ) := by
    interval_cases q <;> norm_num at hq <;> norm_num at hq13 <;> norm_num
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcases
  rcases hcases with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 | hcase7 | hcase8 | hcase9 | hcase10 | hcase11 | hcase12 | hcase13 | hcase14 | hcase15
  · subst q
    exact dead40 H h13 hnot13 hprime hstate
  · subst q
    exact dead56 H h13 hnot13 hprime hstate
  · subst q
    exact dead66 H h13 hnot13 hprime hstate
  · subst q
    exact dead69 H h13 hnot13 hprime hstate
  · subst q
    exact dead71 H h13 hnot13 hprime hstate
  · subst q
    exact dead72 H h13 hnot13 hprime hstate
  · subst q
    exact dead73 H h13 hnot13 hprime hstate
  · subst q
    exact dead74 H h13 hnot13 hprime hstate
  · subst q
    exact dead75 H h13 hnot13 hprime hstate
  · subst q
    exact dead76 H h13 hnot13 hprime hstate
  · subst q
    exact dead77 H h13 hnot13 hprime hstate
  · subst q
    exact dead78 H h13 hnot13 hprime hstate
  · subst q
    exact dead79 H h13 hnot13 hprime hstate
  · subst q
    exact dead80 H h13 hnot13 hprime hstate
  · subst q
    exact dead81 H h13 hnot13 hprime hstate
  · subst q
    exact dead82 H h13 hnot13 hprime hstate

theorem ordinary_thirteen_mem {n : ℕ} {S : Finset ℕ} (H : Hyp n S)
    (h7 : 7 ∉ S) (h13 : 13 ∉ S) : 13 ∈ Ordinary n S := by
  classical
  by_contra hn13
  have hS := (Erdos1052FiveRepeatAllCore.basic_facts H).1
  apply dead83 H hn13 h13 (fun q hq => (hS q hq).1)
  refine ⟨by simp, ?_⟩
  intro q hq _
  obtain ⟨hp, hge⟩ := hS q hq
  by_contra hlt
  have heq : q = 7 := by
    interval_cases q <;> norm_num at hp <;> norm_num
  exact h7 (heq ▸ hq)

end Erdos1052FiveRepeatForceOrdinary13

#print axioms Erdos1052FiveRepeatForceOrdinary13.ordinary_thirteen_mem

/-! A general lower bound for the exponent of nineteen. The argument uses
only unitary perfection, the exclusion of five, and the stated repeated-prime
support. No bound on the support size, two-adic parity, three-adic exponent,
or distinguished large repeated prime is assumed. The product identity and
odd-multiple divisibility lemma are from the accepted common reduction.
This separate draft has not been run through Lean locally. -/
namespace Erdos1052FiveRepeatExponentNineteen
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)

private theorem simple_exp {n p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hpS : p ∉ S) :
    n.factorization p = 1 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
  have hpos := fact_pos hpf
  by_contra he
  exact hpS ((hS p).mpr ⟨hp, hp2,
    (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩)

private theorem successor_dvd {n p : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors) :
    1 + p ^ n.factorization p ∣ 2 * n := by
  rw [← prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem _ hp

set_option maxRecDepth 24000 in
/-- Two distinct simple prime factors 181 and 13 would contribute two factors
of seven to the unitary-divisor product. -/
theorem nineteen_mod_four_ne_two {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (h19 : 19 ∈ S) (h7 : 7 ∉ S) (h13 : 13 ∉ S) (h181 : 181 ∉ S) :
    n.factorization 19 % 4 ≠ 2 := by
  classical
  intro he
  have hn0 : n ≠ 0 := hn.2.ne'
  have h19n : 19 ∣ n :=
    (dvd_pow_self 19 (by decide : 2 ≠ 0)).trans ((hS 19).mp h19).2.2
  have h19pf : 19 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h19n, hn0⟩
  have hpow := one_add_pow_dvd_of_odd_mul (z := 19) (e0 := 2)
    (show n.factorization 19 % (2 * 2) = 2 from he)
  have h181two : 181 ∣ 2 * n :=
    (by decide : 181 ∣ 1 + 19 ^ 2).trans (hpow.trans (successor_dvd hn h19pf))
  have h181n : 181 ∣ n :=
    (by decide : Nat.Coprime 181 2).dvd_of_dvd_mul_left h181two
  have h181pf : 181 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h181n, hn0⟩
  have he181 : n.factorization 181 = 1 :=
    simple_exp hn hS (by decide) (by decide) h181n h181
  have h13two : 13 ∣ 2 * n :=
    (by rw [he181]; decide : 13 ∣ 1 + 181 ^ n.factorization 181).trans
      (successor_dvd hn h181pf)
  have h13n : 13 ∣ n :=
    (by decide : Nat.Coprime 13 2).dvd_of_dvd_mul_left h13two
  have h13pf : 13 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h13n, hn0⟩
  have he13 : n.factorization 13 = 1 :=
    simple_exp hn hS (by decide) (by decide) h13n h13
  have h13erase : 13 ∈ n.primeFactors.erase 181 :=
    Finset.mem_erase.mpr ⟨by decide, h13pf⟩
  have hprod := prod_eq_two_mul hn
  have hpair : (1 + 181 ^ n.factorization 181) *
      (1 + 13 ^ n.factorization 13) ∣ 2 * n := by
    rw [← hprod, ← Finset.mul_prod_erase _ _ h181pf,
      ← Finset.mul_prod_erase (n.primeFactors.erase 181) _ h13erase, ← mul_assoc]
    exact dvd_mul_right _ _
  have h49two : 7 ^ 2 ∣ 2 * n :=
    (by rw [he181, he13]; decide : 7 ^ 2 ∣
      (1 + 181 ^ n.factorization 181) * (1 + 13 ^ n.factorization 13)).trans hpair
  have h49n : 7 ^ 2 ∣ n :=
    (by decide : Nat.Coprime (7 ^ 2) 2).dvd_of_dvd_mul_left h49two
  exact h7 ((hS 7).mpr ⟨by decide, by decide, h49n⟩)

/-- Excluding five makes the exponent even; the preceding obstruction then
rules out exponent two. -/
theorem nineteen_exponent_ge_four {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hn5 : ¬ 5 ∣ n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (h19 : 19 ∈ S) (h7 : 7 ∉ S) (h13 : 13 ∉ S) (h181 : 181 ∉ S) :
    4 ≤ n.factorization 19 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsquare : 19 ^ 2 ∣ n := ((hS 19).mp h19).2.2
  have htwo : 2 ≤ n.factorization 19 :=
    ((by decide : Nat.Prime 19).pow_dvd_iff_le_factorization hn0).mp hsquare
  have h19pf : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (dvd_pow_self 19 (by decide : 2 ≠ 0)).trans hsquare, hn0⟩
  have heven : n.factorization 19 % 2 = 0 := by
    by_contra hodd
    have hmod : n.factorization 19 % (2 * 1) = 1 := by omega
    have hd := one_add_pow_dvd_of_odd_mul (z := 19) hmod
    have h5two : 5 ∣ 2 * n :=
      (by decide : 5 ∣ 1 + 19 ^ 1).trans (hd.trans (successor_dvd hn h19pf))
    exact hn5 ((by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left h5two)
  have hmod := nineteen_mod_four_ne_two hn hS h19 h7 h13 h181
  omega

end Erdos1052FiveRepeatExponentNineteen

#print axioms Erdos1052FiveRepeatExponentNineteen.nineteen_mod_four_ne_two
#print axioms Erdos1052FiveRepeatExponentNineteen.nineteen_exponent_ge_four

namespace Erdos1052FiveRepeatOrdinaryThirteenDiagnosticV3
/-- Exact six original hypotheses; no upper bound on any prime is assumed. -/
theorem seven_exact :
    ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
      n.factorization 3 = 1 → ¬ 5 ∣ n → padicValNat 2 n % 2 = 1 →
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card = 5 →
      7 ∉ S := by
  intro n S hn h3 hn5 haodd hS hcard
  exact Erdos1052FiveRepeatSevenExclusion.seven_not_mem
    ⟨hn, h3, hn5, haodd, hS, hcard⟩

/-- The seven exclusion is supplied by the checked theorem, not assumed. -/
theorem thirteen_exact :
    ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
      n.factorization 3 = 1 → ¬ 5 ∣ n → padicValNat 2 n % 2 = 1 →
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card = 5 →
      13 ∉ S := by
  intro n S hn h3 hn5 haodd hS hcard
  let H : Erdos1052FiveRepeatAllCore.Hyp n S := ⟨hn, h3, hn5, haodd, hS, hcard⟩
  exact Erdos1052FiveRepeatThirteenExclusion.thirteen_not_mem H
    (Erdos1052FiveRepeatSevenExclusion.seven_not_mem H)

/-- The remaining exclusion of repeated prime181 is explicit. No unproved
global exclusion of181 or upper bound on the other primes is used. -/
theorem nineteen_exact :
    ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
      n.factorization 3 = 1 → ¬ 5 ∣ n → padicValNat 2 n % 2 = 1 →
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card = 5 →
      19 ∈ S → 181 ∉ S → 4 ≤ n.factorization 19 := by
  intro n S hn h3 hn5 haodd hS hcard h19 h181
  exact Erdos1052FiveRepeatExponentNineteen.nineteen_exponent_ge_four hn hn5 hS h19
    (seven_exact n S hn h3 hn5 haodd hS hcard)
    (thirteen_exact n S hn h3 hn5 haodd hS hcard) h181
/-- Ordinary13 membership follows from the two checked repeated-prime
exclusions. There are exactly the original six hypotheses. -/
theorem ordinary_thirteen_exact :
    ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
      n.factorization 3 = 1 → ¬ 5 ∣ n → padicValNat 2 n % 2 = 1 →
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card = 5 →
      13 ∈ Erdos1052FiveRepeatNoOrdinary13.Ordinary n S := by
  intro n S hn h3 hn5 haodd hS hcard
  let H : Erdos1052FiveRepeatAllCore.Hyp n S := ⟨hn, h3, hn5, haodd, hS, hcard⟩
  exact Erdos1052FiveRepeatForceOrdinary13.ordinary_thirteen_mem H
    (seven_exact n S hn h3 hn5 haodd hS hcard)
    (thirteen_exact n S hn h3 hn5 haodd hS hcard)
end Erdos1052FiveRepeatOrdinaryThirteenDiagnosticV3

#print axioms Erdos1052FiveRepeatOrdinaryThirteenDiagnosticV3.seven_exact
#print axioms Erdos1052FiveRepeatOrdinaryThirteenDiagnosticV3.thirteen_exact
#print axioms Erdos1052FiveRepeatOrdinaryThirteenDiagnosticV3.nineteen_exact
#print axioms Erdos1052FiveRepeatOrdinaryThirteenDiagnosticV3.ordinary_thirteen_exact
