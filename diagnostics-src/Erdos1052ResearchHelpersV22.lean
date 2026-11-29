import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib

/- Kernel validation of exact depth-three potential cache. No solution assertion. -/
set_option maxHeartbeats 0
set_option maxRecDepth 4096


/- BEGIN IteratedConsumerPotentialUnchecked.lean -/

/-! Iterated finite consumer potentials, following Dolcruz's depth-three
weights in project notes237767 and238343–238345. The list and far floor are
parameters: a concrete checker separately certifies that every real consumer
is on the list or beyond the floor. No primality filter is trusted here. -/
namespace Erdos1052IteratedConsumerPotential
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
end Erdos1052IteratedConsumerPotential

/- BEGIN FiniteConsumerChildrenUnchecked.lean -/

/-! Concrete finite consumer coverage for Dolcruz's depth-three path weights.
Every real prime must pass `primePass`; composite rejection is certified elsewhere.
The forbidden labels are prohibited only at non-root path vertices, so labels
already consumed by the path's first endpoint may legitimately be forbidden.
Append after IteratedConsumerPotentialUnchecked.lean. -/
namespace Erdos1052FiniteConsumerChildren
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

/-- The concrete finite lists give a valid path potential at every depth.
The squarefree and forbidden-label conditions apply only to actual edges. -/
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
        Erdos1052IteratedConsumerPotential.weight (children primePass bad) farFloor depth q := by
  apply Erdos1052IteratedConsumerPotential.iterated_path_bound
    far_growth (children_growth primePass bad) depth g P
    (fun p hp => (hP p hp).1.two_le) ?_ hinj
  intro p hp hg
  exact consumer_covered hprime (hP _ hg).1 (hP _ hg).2
    (hP p hp).1 (hP p hp).2 (hdiv p hp hg) (hsq p hp hg) (hbad p hp hg)

end Erdos1052FiniteConsumerChildren

/- BEGIN EndpointFermatAdmitUnchecked.lean -/

/-! A prime-preserving Fermat filter for Dolcruz's endpoint replay.
The eight-bit modular exponentiation and its proof adapt @MechaNuggan's
PR43676, commit6785e67d58e1454cd576fadbf0040ae36d875644. The set of twelve
bases is the exact set in Dolcruz's shared Python source. Above2^128 the
filter conservatively keeps every candidate. No primality oracle is used. -/
namespace Erdos1052EndpointFermatAdmit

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

end Erdos1052EndpointFermatAdmit

/- BEGIN CertifiedEndpointPathUnchecked.lean -/

/-! Instantiated endpoint potential: the executable Fermat filter has its
prime-preservation proof supplied, so no external filter assumption remains.
Append after IteratedConsumerPotential, FiniteConsumerChildren and
EndpointFermatAdmit. -/
namespace Erdos1052CertifiedEndpointPath
open scoped BigOperators

def potential (bad : List ℕ) (depth p : ℕ) : ℚ :=
  Erdos1052IteratedConsumerPotential.weight
    (Erdos1052FiniteConsumerChildren.children Erdos1052EndpointFermatAdmit.primePass bad)
    Erdos1052FiniteConsumerChildren.farFloor depth p

theorem one_add_le (bad : List ℕ) (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ potential bad depth p :=
  Erdos1052IteratedConsumerPotential.A_le_weight
    Erdos1052FiniteConsumerChildren.far_growth depth hp

theorem le_B (bad : List ℕ) (depth : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    potential bad depth p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
  Erdos1052IteratedConsumerPotential.weight_le_B
    Erdos1052FiniteConsumerChildren.far_growth
    (Erdos1052FiniteConsumerChildren.children_growth
      Erdos1052EndpointFermatAdmit.primePass bad) depth hp

theorem step (bad : List ℕ) (depth : ℕ) {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hbad : ∀ v ∈ bad, ¬ v ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * potential bad depth p ≤ potential bad depth c :=
  Erdos1052IteratedConsumerPotential.weight_step
    Erdos1052FiniteConsumerChildren.far_growth
    (Erdos1052FiniteConsumerChildren.children_growth
      Erdos1052EndpointFermatAdmit.primePass bad) depth hc.two_le hp.two_le
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hc hc2 hp hp2 hd)
    (Erdos1052FiniteConsumerChildren.consumer_covered
      Erdos1052EndpointFermatAdmit.prime_admitted hc hc2 hp hp2 hd hsq hbad)

theorem path_bound (bad : List ℕ) (depth : ℕ) (g : ℕ → ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hdiv : ∀ p ∈ P, g p ∈ P → g p ∣ p + 1)
    (hsq : ∀ p ∈ P, g p ∈ P → ¬ g p * g p ∣ p + 1)
    (hbad : ∀ p ∈ P, g p ∈ P → ∀ v ∈ bad, ¬ v ∣ p + 1)
    (hinj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') :
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      ∏ q ∈ P.filter (fun q => g q ∉ P), potential bad depth q :=
  Erdos1052FiniteConsumerChildren.finite_path_bound
    Erdos1052EndpointFermatAdmit.primePass bad
    Erdos1052EndpointFermatAdmit.prime_admitted depth g P hP hdiv hsq hbad hinj

end Erdos1052CertifiedEndpointPath

/- BEGIN EndpointWeightCacheUnchecked.lean -/

/- Exact, proof-carrying cache for repeatedly used depth-three potentials.
Every entry has its own kernel proof; a missed key uses the original function.
The search tree needs no ordering invariant for correctness. -/
namespace Erdos1052EndpointWeightCache
open Erdos1052CertifiedEndpointPath (potential)

structure Entry where
  q : ℕ
  bad : List ℕ
  numerator : ℕ
  denominator : ℕ
  correct : potential bad 3 q = (numerator : ℚ) / denominator

def lookupList : List Entry → List ℕ → ℕ → ℚ
  | [], bad, q => potential bad 3 q
  | e :: es, bad, q =>
      if q = e.q ∧ bad = e.bad then (e.numerator : ℚ) / e.denominator
      else lookupList es bad q

theorem lookupList_eq (es : List Entry) (bad : List ℕ) (q : ℕ) :
    lookupList es bad q = potential bad 3 q := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [lookupList]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        exact e.correct.symm
      · exact ih

inductive Tree where
  | leaf : List Entry → Tree
  | branch : ℕ → Tree → Tree → Tree

def lookup : Tree → List ℕ → ℕ → ℚ
  | .leaf es, bad, q => lookupList es bad q
  | .branch pivot left right, bad, q =>
      if q < pivot then lookup left bad q else lookup right bad q

theorem lookup_eq (tree : Tree) (bad : List ℕ) (q : ℕ) :
    lookup tree bad q = potential bad 3 q := by
  induction tree with
  | leaf es => exact lookupList_eq es bad q
  | branch pivot left right hl hr => simp only [lookup, hl, hr, ite_self]

def cached (tree : Tree) (bad : List ℕ) (depth q : ℕ) : ℚ :=
  if depth = 3 then lookup tree bad q else potential bad depth q

theorem cached_eq (tree : Tree) (bad : List ℕ) (depth q : ℕ) :
    cached tree bad depth q = potential bad depth q := by
  unfold cached
  split_ifs with h
  · subst depth
    exact lookup_eq tree bad q
  · rfl

end Erdos1052EndpointWeightCache

/- BEGIN EndpointPureWeightCacheUnchecked.lean -/

namespace Erdos1052EndpointPureWeightCache
open Erdos1052EndpointWeightCache

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_0 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11,13] 3 2147483647 = (2013265920 : ℚ) / 2013265919 := by decide +kernel
def entry_0 : Entry := ⟨2147483647, [3,5,7,11,13], 2013265920, 2013265919, weight_0⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_1 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11,13] 3 524287 = (7864320 : ℚ) / 7864297 := by decide +kernel
def entry_1 : Entry := ⟨524287, [3,5,7,11,13], 7864320, 7864297, weight_1⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_2 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11,13] 3 131071 = (122880 : ℚ) / 122879 := by decide +kernel
def entry_2 : Entry := ⟨131071, [3,5,7,11,13], 122880, 122879, weight_2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_3 : Erdos1052CertifiedEndpointPath.potential [5,7,11,13] 3 2147483647 = (2013265920 : ℚ) / 2013265919 := by decide +kernel
def entry_3 : Entry := ⟨2147483647, [5,7,11,13], 2013265920, 2013265919, weight_3⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_4 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11] 3 2147483647 = (2013265920 : ℚ) / 2013265919 := by decide +kernel
def entry_4 : Entry := ⟨2147483647, [3,5,7,11], 2013265920, 2013265919, weight_4⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_5 : Erdos1052CertifiedEndpointPath.potential [5,7,11,13] 3 524287 = (47185920 : ℚ) / 47185777 := by decide +kernel
def entry_5 : Entry := ⟨524287, [5,7,11,13], 47185920, 47185777, weight_5⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_6 : Erdos1052CertifiedEndpointPath.potential [3,5,7,13] 3 2147483647 = (2013265920 : ℚ) / 2013265919 := by decide +kernel
def entry_6 : Entry := ⟨2147483647, [3,5,7,13], 2013265920, 2013265919, weight_6⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_7 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11] 3 524287 = (7864320 : ℚ) / 7864297 := by decide +kernel
def entry_7 : Entry := ⟨524287, [3,5,7,11], 7864320, 7864297, weight_7⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_8 : Erdos1052CertifiedEndpointPath.potential [3,5,7,13] 3 524287 = (7864320 : ℚ) / 7864297 := by decide +kernel
def entry_8 : Entry := ⟨524287, [3,5,7,13], 7864320, 7864297, weight_8⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_9 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11,13] 3 8191 = (122880 : ℚ) / 122857 := by decide +kernel
def entry_9 : Entry := ⟨8191, [3,5,7,11,13], 122880, 122857, weight_9⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_10 : Erdos1052CertifiedEndpointPath.potential [5,7,11,13] 3 131071 = (122880 : ℚ) / 122879 := by decide +kernel
def entry_10 : Entry := ⟨131071, [5,7,11,13], 122880, 122879, weight_10⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_11 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11] 3 131071 = (122880 : ℚ) / 122879 := by decide +kernel
def entry_11 : Entry := ⟨131071, [3,5,7,11], 122880, 122879, weight_11⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_12 : Erdos1052CertifiedEndpointPath.potential [3,5,7,13] 3 131071 = (122880 : ℚ) / 122879 := by decide +kernel
def entry_12 : Entry := ⟨131071, [3,5,7,13], 122880, 122879, weight_12⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_13 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11] 3 8191 = (122880 : ℚ) / 122857 := by decide +kernel
def entry_13 : Entry := ⟨8191, [3,5,7,11], 122880, 122857, weight_13⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_14 : Erdos1052CertifiedEndpointPath.potential [5,7,11,13] 3 8191 = (122880 : ℚ) / 122857 := by decide +kernel
def entry_14 : Entry := ⟨8191, [5,7,11,13], 122880, 122857, weight_14⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_15 : Erdos1052CertifiedEndpointPath.potential [3,5,7,13] 3 8191 = (122880 : ℚ) / 122857 := by decide +kernel
def entry_15 : Entry := ⟨8191, [3,5,7,13], 122880, 122857, weight_15⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_16 : Erdos1052CertifiedEndpointPath.potential [3,5,7] 3 524287 = (7864320 : ℚ) / 7864297 := by decide +kernel
def entry_16 : Entry := ⟨524287, [3,5,7], 7864320, 7864297, weight_16⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_17 : Erdos1052CertifiedEndpointPath.potential [5,7,13] 3 524287 = (47185920 : ℚ) / 47185777 := by decide +kernel
def entry_17 : Entry := ⟨524287, [5,7,13], 47185920, 47185777, weight_17⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_18 : Erdos1052CertifiedEndpointPath.potential [3,5,7] 3 131071 = (122880 : ℚ) / 122879 := by decide +kernel
def entry_18 : Entry := ⟨131071, [3,5,7], 122880, 122879, weight_18⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_19 : Erdos1052CertifiedEndpointPath.potential [5,7,11] 3 8191 = (122880 : ℚ) / 122857 := by decide +kernel
def entry_19 : Entry := ⟨8191, [5,7,11], 122880, 122857, weight_19⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_20 : Erdos1052CertifiedEndpointPath.potential [3,7,11,13] 3 2147483647 = (2013265920 : ℚ) / 2013265919 := by decide +kernel
def entry_20 : Entry := ⟨2147483647, [3,7,11,13], 2013265920, 2013265919, weight_20⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_21 : Erdos1052CertifiedEndpointPath.potential [5,7,13] 3 131071 = (122880 : ℚ) / 122879 := by decide +kernel
def entry_21 : Entry := ⟨131071, [5,7,13], 122880, 122879, weight_21⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_22 : Erdos1052CertifiedEndpointPath.potential [3,5,7] 3 8191 = (122880 : ℚ) / 122857 := by decide +kernel
def entry_22 : Entry := ⟨8191, [3,5,7], 122880, 122857, weight_22⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_23 : Erdos1052CertifiedEndpointPath.potential [5,7,13] 3 8191 = (122880 : ℚ) / 122857 := by decide +kernel
def entry_23 : Entry := ⟨8191, [5,7,13], 122880, 122857, weight_23⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_24 : Erdos1052CertifiedEndpointPath.potential [3,5,7] 3 2147483647 = (2013265920 : ℚ) / 2013265919 := by decide +kernel
def entry_24 : Entry := ⟨2147483647, [3,5,7], 2013265920, 2013265919, weight_24⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_25 : Erdos1052CertifiedEndpointPath.potential [5,7,11] 3 524287 = (47185920 : ℚ) / 47185777 := by decide +kernel
def entry_25 : Entry := ⟨524287, [5,7,11], 47185920, 47185777, weight_25⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_26 : Erdos1052CertifiedEndpointPath.potential [5,7,11] 3 131071 = (122880 : ℚ) / 122879 := by decide +kernel
def entry_26 : Entry := ⟨131071, [5,7,11], 122880, 122879, weight_26⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_27 : Erdos1052CertifiedEndpointPath.potential [5,7,13] 3 2147483647 = (2013265920 : ℚ) / 2013265919 := by decide +kernel
def entry_27 : Entry := ⟨2147483647, [5,7,13], 2013265920, 2013265919, weight_27⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_28 : Erdos1052CertifiedEndpointPath.potential [3,7,11,13] 3 524287 = (7864320 : ℚ) / 7864297 := by decide +kernel
def entry_28 : Entry := ⟨524287, [3,7,11,13], 7864320, 7864297, weight_28⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_29 : Erdos1052CertifiedEndpointPath.potential [5,7,11] 3 127 = (9216 : ℚ) / 9131 := by decide +kernel
def entry_29 : Entry := ⟨127, [5,7,11], 9216, 9131, weight_29⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_30 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11] 3 127 = (120 : ℚ) / 119 := by decide +kernel
def entry_30 : Entry := ⟨127, [3,5,7,11], 120, 119, weight_30⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_31 : Erdos1052CertifiedEndpointPath.potential [5,7] 3 127 = (9216 : ℚ) / 9131 := by decide +kernel
def entry_31 : Entry := ⟨127, [5,7], 9216, 9131, weight_31⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_32 : Erdos1052CertifiedEndpointPath.potential [3,5,7] 3 127 = (120 : ℚ) / 119 := by decide +kernel
def entry_32 : Entry := ⟨127, [3,5,7], 120, 119, weight_32⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_33 : Erdos1052CertifiedEndpointPath.potential [3,7,11,13] 3 131071 = (122880 : ℚ) / 122879 := by decide +kernel
def entry_33 : Entry := ⟨131071, [3,7,11,13], 122880, 122879, weight_33⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_34 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11,13] 3 2305843009213693951 = (2161727821137838080 : ℚ) / 2161727821137838079 := by decide +kernel
def entry_34 : Entry := ⟨2305843009213693951, [3,5,7,11,13], 2161727821137838080, 2161727821137838079, weight_34⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_35 : Erdos1052CertifiedEndpointPath.potential [3,5,13] 3 127 = (188160 : ℚ) / 186577 := by decide +kernel
def entry_35 : Entry := ⟨127, [3,5,13], 188160, 186577, weight_35⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_36 : Erdos1052CertifiedEndpointPath.potential [3,5,7,11,13] 3 127 = (120 : ℚ) / 119 := by decide +kernel
def entry_36 : Entry := ⟨127, [3,5,7,11,13], 120, 119, weight_36⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_37 : Erdos1052CertifiedEndpointPath.potential [3,5,11,13] 3 127 = (188160 : ℚ) / 186577 := by decide +kernel
def entry_37 : Entry := ⟨127, [3,5,11,13], 188160, 186577, weight_37⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_38 : Erdos1052CertifiedEndpointPath.potential [3,7,11] 3 127 = (832 : ℚ) / 825 := by decide +kernel
def entry_38 : Entry := ⟨127, [3,7,11], 832, 825, weight_38⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_39 : Erdos1052CertifiedEndpointPath.potential [3,7,11,13] 3 8191 = (122880 : ℚ) / 122857 := by decide +kernel
def entry_39 : Entry := ⟨8191, [3,7,11,13], 122880, 122857, weight_39⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_40 : Erdos1052CertifiedEndpointPath.potential [5,7] 3 131071 = (122880 : ℚ) / 122879 := by decide +kernel
def entry_40 : Entry := ⟨131071, [5,7], 122880, 122879, weight_40⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_41 : Erdos1052CertifiedEndpointPath.potential [3,7] 3 127 = (832 : ℚ) / 825 := by decide +kernel
def entry_41 : Entry := ⟨127, [3,7], 832, 825, weight_41⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_42 : Erdos1052CertifiedEndpointPath.potential [5,7,11] 3 2147483647 = (2013265920 : ℚ) / 2013265919 := by decide +kernel
def entry_42 : Entry := ⟨2147483647, [5,7,11], 2013265920, 2013265919, weight_42⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_43 : Erdos1052CertifiedEndpointPath.potential [5,7,11,13] 3 127 = (9216 : ℚ) / 9131 := by decide +kernel
def entry_43 : Entry := ⟨127, [5,7,11,13], 9216, 9131, weight_43⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_44 : Erdos1052CertifiedEndpointPath.potential [3,5,7,13] 3 127 = (120 : ℚ) / 119 := by decide +kernel
def entry_44 : Entry := ⟨127, [3,5,7,13], 120, 119, weight_44⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_45 : Erdos1052CertifiedEndpointPath.potential [5,7] 3 8191 = (122880 : ℚ) / 122857 := by decide +kernel
def entry_45 : Entry := ⟨8191, [5,7], 122880, 122857, weight_45⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_46 : Erdos1052CertifiedEndpointPath.potential [5,7,13] 3 127 = (9216 : ℚ) / 9131 := by decide +kernel
def entry_46 : Entry := ⟨127, [5,7,13], 9216, 9131, weight_46⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_47 : Erdos1052CertifiedEndpointPath.potential [7,11] 3 127 = (9216 : ℚ) / 9131 := by decide +kernel
def entry_47 : Entry := ⟨127, [7,11], 9216, 9131, weight_47⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_48 : Erdos1052CertifiedEndpointPath.potential [3,5,11,13] 3 8191 = (122880 : ℚ) / 122857 := by decide +kernel
def entry_48 : Entry := ⟨8191, [3,5,11,13], 122880, 122857, weight_48⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_49 : Erdos1052CertifiedEndpointPath.potential [7,11] 3 31 = (3072 : ℚ) / 2921 := by decide +kernel
def entry_49 : Entry := ⟨31, [7,11], 3072, 2921, weight_49⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_50 : Erdos1052CertifiedEndpointPath.potential [13] 3 31 = (3072 : ℚ) / 2921 := by decide +kernel
def entry_50 : Entry := ⟨31, [13], 3072, 2921, weight_50⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_51 : Erdos1052CertifiedEndpointPath.potential [7] 3 31 = (3072 : ℚ) / 2921 := by decide +kernel
def entry_51 : Entry := ⟨31, [7], 3072, 2921, weight_51⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_52 : Erdos1052CertifiedEndpointPath.potential [3,7,11,13] 3 127 = (38400 : ℚ) / 38077 := by decide +kernel
def entry_52 : Entry := ⟨127, [3,7,11,13], 38400, 38077, weight_52⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_53 : Erdos1052CertifiedEndpointPath.potential [] 3 7 = (96 : ℚ) / 77 := by decide +kernel
def entry_53 : Entry := ⟨7, [], 96, 77, weight_53⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_54 : Erdos1052CertifiedEndpointPath.potential [] 3 31 = (3072 : ℚ) / 2921 := by decide +kernel
def entry_54 : Entry := ⟨31, [], 3072, 2921, weight_54⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_55 : Erdos1052CertifiedEndpointPath.potential [3,7] 3 31 = (5120 : ℚ) / 4869 := by decide +kernel
def entry_55 : Entry := ⟨31, [3,7], 5120, 4869, weight_55⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_56 : Erdos1052CertifiedEndpointPath.potential [5,7] 3 31 = (3072 : ℚ) / 2921 := by decide +kernel
def entry_56 : Entry := ⟨31, [5,7], 3072, 2921, weight_56⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_57 : Erdos1052CertifiedEndpointPath.potential [7] 3 127 = (9216 : ℚ) / 9131 := by decide +kernel
def entry_57 : Entry := ⟨127, [7], 9216, 9131, weight_57⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_58 : Erdos1052CertifiedEndpointPath.potential [3,13] 3 31 = (5120 : ℚ) / 4869 := by decide +kernel
def entry_58 : Entry := ⟨31, [3,13], 5120, 4869, weight_58⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_59 : Erdos1052CertifiedEndpointPath.potential [5,13] 3 31 = (3072 : ℚ) / 2921 := by decide +kernel
def entry_59 : Entry := ⟨31, [5,13], 3072, 2921, weight_59⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_60 : Erdos1052CertifiedEndpointPath.potential [5,7,11] 3 31 = (3072 : ℚ) / 2921 := by decide +kernel
def entry_60 : Entry := ⟨31, [5,7,11], 3072, 2921, weight_60⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_61 : Erdos1052CertifiedEndpointPath.potential [5] 3 7 = (96 : ℚ) / 77 := by decide +kernel
def entry_61 : Entry := ⟨7, [5], 96, 77, weight_61⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_62 : Erdos1052CertifiedEndpointPath.potential [11] 3 31 = (3072 : ℚ) / 2921 := by decide +kernel
def entry_62 : Entry := ⟨31, [11], 3072, 2921, weight_62⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_63 : Erdos1052CertifiedEndpointPath.potential [11,13] 3 31 = (3072 : ℚ) / 2921 := by decide +kernel
def entry_63 : Entry := ⟨31, [11,13], 3072, 2921, weight_63⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_64 : Erdos1052CertifiedEndpointPath.potential [3,5,7] 3 31 = (960 : ℚ) / 913 := by decide +kernel
def entry_64 : Entry := ⟨31, [3,5,7], 960, 913, weight_64⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_65 : Erdos1052CertifiedEndpointPath.potential [3,7,13] 3 127 = (38400 : ℚ) / 38077 := by decide +kernel
def entry_65 : Entry := ⟨127, [3,7,13], 38400, 38077, weight_65⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_66 : Erdos1052CertifiedEndpointPath.potential [5,7] 3 524287 = (47185920 : ℚ) / 47185777 := by decide +kernel
def entry_66 : Entry := ⟨524287, [5,7], 47185920, 47185777, weight_66⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_67 : Erdos1052CertifiedEndpointPath.potential [3,5,13] 3 31 = (960 : ℚ) / 913 := by decide +kernel
def entry_67 : Entry := ⟨31, [3,5,13], 960, 913, weight_67⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_68 : Erdos1052CertifiedEndpointPath.potential [5,13] 3 127 = (9216 : ℚ) / 9131 := by decide +kernel
def entry_68 : Entry := ⟨127, [5,13], 9216, 9131, weight_68⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem weight_69 : Erdos1052CertifiedEndpointPath.potential [5] 3 31 = (3072 : ℚ) / 2921 := by decide +kernel
def entry_69 : Entry := ⟨31, [5], 3072, 2921, weight_69⟩

def table : Tree := .branch 131071 (.branch 127 (.branch 31 (.leaf [entry_53,entry_61]) (.leaf [entry_49,entry_50,entry_51,entry_54,entry_55,entry_56,entry_58,entry_59,entry_60,entry_62,entry_63,entry_64,entry_67,entry_69])) (.branch 8191 (.leaf [entry_29,entry_30,entry_31,entry_32,entry_35,entry_36,entry_37,entry_38,entry_41,entry_43,entry_44,entry_46,entry_47,entry_52,entry_57,entry_65,entry_68]) (.leaf [entry_9,entry_13,entry_14,entry_15,entry_19,entry_22,entry_23,entry_39,entry_45,entry_48]))) (.branch 2147483647 (.branch 524287 (.leaf [entry_2,entry_10,entry_11,entry_12,entry_18,entry_21,entry_26,entry_33,entry_40]) (.leaf [entry_1,entry_5,entry_7,entry_8,entry_16,entry_17,entry_25,entry_28,entry_66])) (.branch 2305843009213693951 (.leaf [entry_0,entry_3,entry_4,entry_6,entry_20,entry_24,entry_27,entry_42]) (.leaf [entry_34])))

theorem cached_eq (bad : List ℕ) (depth q : ℕ) :
  cached table bad depth q = Erdos1052CertifiedEndpointPath.potential bad depth q :=
  Erdos1052EndpointWeightCache.cached_eq table bad depth q

end Erdos1052EndpointPureWeightCache

#print axioms Erdos1052EndpointWeightCache.lookupList_eq
#print axioms Erdos1052EndpointWeightCache.lookup_eq
#print axioms Erdos1052EndpointWeightCache.cached_eq
#print axioms Erdos1052EndpointPureWeightCache.cached_eq
#print axioms Erdos1052EndpointPureWeightCache.weight_0
#print axioms Erdos1052EndpointPureWeightCache.weight_1
#print axioms Erdos1052EndpointPureWeightCache.weight_2
#print axioms Erdos1052EndpointPureWeightCache.weight_3
#print axioms Erdos1052EndpointPureWeightCache.weight_4
#print axioms Erdos1052EndpointPureWeightCache.weight_5
#print axioms Erdos1052EndpointPureWeightCache.weight_6
#print axioms Erdos1052EndpointPureWeightCache.weight_7
#print axioms Erdos1052EndpointPureWeightCache.weight_8
#print axioms Erdos1052EndpointPureWeightCache.weight_9
#print axioms Erdos1052EndpointPureWeightCache.weight_10
#print axioms Erdos1052EndpointPureWeightCache.weight_11
#print axioms Erdos1052EndpointPureWeightCache.weight_12
#print axioms Erdos1052EndpointPureWeightCache.weight_13
#print axioms Erdos1052EndpointPureWeightCache.weight_14
#print axioms Erdos1052EndpointPureWeightCache.weight_15
#print axioms Erdos1052EndpointPureWeightCache.weight_16
#print axioms Erdos1052EndpointPureWeightCache.weight_17
#print axioms Erdos1052EndpointPureWeightCache.weight_18
#print axioms Erdos1052EndpointPureWeightCache.weight_19
#print axioms Erdos1052EndpointPureWeightCache.weight_20
#print axioms Erdos1052EndpointPureWeightCache.weight_21
#print axioms Erdos1052EndpointPureWeightCache.weight_22
#print axioms Erdos1052EndpointPureWeightCache.weight_23
#print axioms Erdos1052EndpointPureWeightCache.weight_24
#print axioms Erdos1052EndpointPureWeightCache.weight_25
#print axioms Erdos1052EndpointPureWeightCache.weight_26
#print axioms Erdos1052EndpointPureWeightCache.weight_27
#print axioms Erdos1052EndpointPureWeightCache.weight_28
#print axioms Erdos1052EndpointPureWeightCache.weight_29
#print axioms Erdos1052EndpointPureWeightCache.weight_30
#print axioms Erdos1052EndpointPureWeightCache.weight_31
#print axioms Erdos1052EndpointPureWeightCache.weight_32
#print axioms Erdos1052EndpointPureWeightCache.weight_33
#print axioms Erdos1052EndpointPureWeightCache.weight_34
#print axioms Erdos1052EndpointPureWeightCache.weight_35
#print axioms Erdos1052EndpointPureWeightCache.weight_36
#print axioms Erdos1052EndpointPureWeightCache.weight_37
#print axioms Erdos1052EndpointPureWeightCache.weight_38
#print axioms Erdos1052EndpointPureWeightCache.weight_39
#print axioms Erdos1052EndpointPureWeightCache.weight_40
#print axioms Erdos1052EndpointPureWeightCache.weight_41
#print axioms Erdos1052EndpointPureWeightCache.weight_42
#print axioms Erdos1052EndpointPureWeightCache.weight_43
#print axioms Erdos1052EndpointPureWeightCache.weight_44
#print axioms Erdos1052EndpointPureWeightCache.weight_45
#print axioms Erdos1052EndpointPureWeightCache.weight_46
#print axioms Erdos1052EndpointPureWeightCache.weight_47
#print axioms Erdos1052EndpointPureWeightCache.weight_48
#print axioms Erdos1052EndpointPureWeightCache.weight_49
#print axioms Erdos1052EndpointPureWeightCache.weight_50
#print axioms Erdos1052EndpointPureWeightCache.weight_51
#print axioms Erdos1052EndpointPureWeightCache.weight_52
#print axioms Erdos1052EndpointPureWeightCache.weight_53
#print axioms Erdos1052EndpointPureWeightCache.weight_54
#print axioms Erdos1052EndpointPureWeightCache.weight_55
#print axioms Erdos1052EndpointPureWeightCache.weight_56
#print axioms Erdos1052EndpointPureWeightCache.weight_57
#print axioms Erdos1052EndpointPureWeightCache.weight_58
#print axioms Erdos1052EndpointPureWeightCache.weight_59
#print axioms Erdos1052EndpointPureWeightCache.weight_60
#print axioms Erdos1052EndpointPureWeightCache.weight_61
#print axioms Erdos1052EndpointPureWeightCache.weight_62
#print axioms Erdos1052EndpointPureWeightCache.weight_63
#print axioms Erdos1052EndpointPureWeightCache.weight_64
#print axioms Erdos1052EndpointPureWeightCache.weight_65
#print axioms Erdos1052EndpointPureWeightCache.weight_66
#print axioms Erdos1052EndpointPureWeightCache.weight_67
#print axioms Erdos1052EndpointPureWeightCache.weight_68
#print axioms Erdos1052EndpointPureWeightCache.weight_69
