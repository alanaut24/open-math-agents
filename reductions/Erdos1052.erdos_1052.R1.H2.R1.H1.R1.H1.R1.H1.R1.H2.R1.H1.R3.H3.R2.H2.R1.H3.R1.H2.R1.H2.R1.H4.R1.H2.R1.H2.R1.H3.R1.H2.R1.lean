import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1

-- Credit: @alanaut24. Actual residual-prime support and next-prime cases.
-- No assumption about the absence of charged seeds is used in this reduction.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
open scoped BigOperators

def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    insert 9343 ({5,7,11,13,19,31,37,43,73,103,127,8191} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 9344 → p ∈ insert 9343 ({5,7,11,13,19,31,37,43,73,103,127,8191} : Finset ℕ)) →
    ∃ q ∈ ({63487,66047,73727,76631,79103,95231,98297,131063,131071,156971,195071,196583,210943,253951} : Finset ℕ), insert q ({5,7,11,13,19,31,37,43,73,103,127,8191,9343} : Finset ℕ) ⊆ P ∧
      (∀ p ∈ P, p < q + 1 → p ∈ insert q ({5,7,11,13,19,31,37,43,73,103,127,8191,9343} : Finset ℕ))

def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    ∀ q ∈ ({63487,66047,73727,76631,79103,95231,98297,131063} : Finset ℕ), insert q ({5,7,11,13,19,31,37,43,73,103,127,8191,9343} : Finset ℕ) ⊆ P →
      (∀ p ∈ P, p < q + 1 → p ∈ insert q ({5,7,11,13,19,31,37,43,73,103,127,8191,9343} : Finset ℕ)) → False

def H3 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    insert 131071 ({5,7,11,13,19,31,37,43,73,103,127,8191,9343} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 131072 → p ∈ insert 131071 ({5,7,11,13,19,31,37,43,73,103,127,8191,9343} : Finset ℕ)) → False

def H4 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    ∀ q ∈ ({156971,195071,196583,210943,253951} : Finset ℕ), insert q ({5,7,11,13,19,31,37,43,73,103,127,8191,9343} : Finset ℕ) ⊆ P →
      (∀ p ∈ P, p < q + 1 → p ∈ insert q ({5,7,11,13,19,31,37,43,73,103,127,8191,9343} : Finset ℕ)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro hforce hc0 hc1 hc2 a P ha hbig hP E hfloor ha1 hinc hbelow
  obtain ⟨q, hq, hnext, hcomplete⟩ := hforce a P ha hbig hP E hfloor ha1 hinc hbelow
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hc0 a P ha hbig hP E hfloor ha1 63487 (by decide) hnext hcomplete
  · exact hc0 a P ha hbig hP E hfloor ha1 66047 (by decide) hnext hcomplete
  · exact hc0 a P ha hbig hP E hfloor ha1 73727 (by decide) hnext hcomplete
  · exact hc0 a P ha hbig hP E hfloor ha1 76631 (by decide) hnext hcomplete
  · exact hc0 a P ha hbig hP E hfloor ha1 79103 (by decide) hnext hcomplete
  · exact hc0 a P ha hbig hP E hfloor ha1 95231 (by decide) hnext hcomplete
  · exact hc0 a P ha hbig hP E hfloor ha1 98297 (by decide) hnext hcomplete
  · exact hc0 a P ha hbig hP E hfloor ha1 131063 (by decide) hnext hcomplete
  · exact hc1 a P ha hbig hP E hfloor ha1 hnext hcomplete
  · exact hc2 a P ha hbig hP E hfloor ha1 156971 (by decide) hnext hcomplete
  · exact hc2 a P ha hbig hP E hfloor ha1 195071 (by decide) hnext hcomplete
  · exact hc2 a P ha hbig hP E hfloor ha1 196583 (by decide) hnext hcomplete
  · exact hc2 a P ha hbig hP E hfloor ha1 210943 (by decide) hnext hcomplete
  · exact hc2 a P ha hbig hP E hfloor ha1 253951 (by decide) hnext hcomplete

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
