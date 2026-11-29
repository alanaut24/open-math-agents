import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/- A direct arithmetic helper for the currently open sole-prime route.
It uses the accepted factorization product identity from the common
Erdos1052 reduction. No unitary-perfect hypothesis is needed here. -/
namespace Erdos1052BoundedPrimeFactorsProduct
open scoped BigOperators

theorem bound (x B : ℕ) (d : ℕ → ℕ) (hx : x ≠ 0)
    (hB : ∀ q ∈ x.primeFactors, q ≤ B)
    (hd : ∀ q ∈ x.primeFactors, x.factorization q ≤ d q) :
    x ≤ ∏ q ∈ Finset.range (B + 1), (q + 1) ^ d q := by
  have hsub : x.primeFactors ⊆ Finset.range (B + 1) := by
    intro q hq
    exact Finset.mem_range.mpr (by have := hB q hq; omega)
  calc
    x = ∏ q ∈ x.primeFactors, q ^ x.factorization q :=
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_primeFactors_pow_self hx).symm
    _ ≤ ∏ q ∈ x.primeFactors, (q + 1) ^ d q := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro q hq
      exact (Nat.pow_le_pow_left (Nat.le_succ q) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos q) (hd q hq))
    _ ≤ ∏ q ∈ Finset.range (B + 1), (q + 1) ^ d q := by
      apply Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun _ _ => Nat.zero_le _)
      intro q _ _
      exact Nat.succ_le_iff.mpr (pow_pos (Nat.succ_pos q) (d q))

end Erdos1052BoundedPrimeFactorsProduct

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
  exact Erdos1052BoundedPrimeFactorsProduct.bound
