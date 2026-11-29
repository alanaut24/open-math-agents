import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1

-- Credit: @alanaut24. Ordinary residual-prime prefixes for the localized H17 case.
-- This reduction makes no reference to checking instructions or certificate indices.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
open scoped BigOperators

def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    insert 262111 ({5,7,11,13,19,31,37,43,73,103,127,8191,9343,131071,253951} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 262112 → p ∈ insert 262111 ({5,7,11,13,19,31,37,43,73,103,127,8191,9343,131071,253951} : Finset ℕ)) →
    ∃ q ∈ ({507901,524221,524287} : Finset ℕ), insert q ({5,7,11,13,19,31,37,43,73,103,127,8191,9343,131071,253951,262111} : Finset ℕ) ⊆ P ∧
      (∀ p ∈ P, p < q + 1 → p ∈ insert q ({5,7,11,13,19,31,37,43,73,103,127,8191,9343,131071,253951,262111} : Finset ℕ))

def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    ∀ q ∈ ({507901} : Finset ℕ), insert q ({5,7,11,13,19,31,37,43,73,103,127,8191,9343,131071,253951,262111} : Finset ℕ) ⊆ P →
      (∀ p ∈ P, p < q + 1 → p ∈ insert q ({5,7,11,13,19,31,37,43,73,103,127,8191,9343,131071,253951,262111} : Finset ℕ)) → False

def H3 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    ∀ q ∈ ({524221,524287} : Finset ℕ), insert q ({5,7,11,13,19,31,37,43,73,103,127,8191,9343,131071,253951,262111} : Finset ℕ) ⊆ P →
      (∀ p ∈ P, p < q + 1 → p ∈ insert q ({5,7,11,13,19,31,37,43,73,103,127,8191,9343,131071,253951,262111} : Finset ℕ)) → False

def H4 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    ∀ q ∈ ({262127,294911} : Finset ℕ), insert q ({5,7,11,13,19,31,37,43,73,103,127,8191,9343,131071,253951} : Finset ℕ) ⊆ P →
      (∀ p ∈ P, p < q + 1 → p ∈ insert q ({5,7,11,13,19,31,37,43,73,103,127,8191,9343,131071,253951} : Finset ℕ)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro hforce hc0 hc1 hc2 a P ha hbig hP E hfloor ha1 q hq hinc hbelow
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · obtain ⟨r, hr, hnext, hcomplete⟩ :=
      hforce a P ha hbig hP E hfloor ha1 hinc hbelow
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact hc0 a P ha hbig hP E hfloor ha1 507901 (by decide) hnext hcomplete
    · exact hc1 a P ha hbig hP E hfloor ha1 524221 (by decide) hnext hcomplete
    · exact hc1 a P ha hbig hP E hfloor ha1 524287 (by decide) hnext hcomplete
  · exact hc2 a P ha hbig hP E hfloor ha1 262127 (by decide) hinc hbelow
  · exact hc2 a P ha hbig hP E hfloor ha1 294911 (by decide) hinc hbelow

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
