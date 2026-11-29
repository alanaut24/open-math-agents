import Mathlib.Data.Nat.Prime.Basic

/-!
The primality conjecture as stated in OEIS A226014, May 22, 2013.
Source: https://oeis.org/A226014
Credit: @alanaut24
The decimal has a period dividing n - 1 exactly when 10^(n - 1) = 1 modulo n.
The cycle is the first return to 1 under the odd-part iteration in the linked discussion.
The disjunction follows the Comments text rather than the sequence heading.
-/

namespace OMA.S_oeis_a226014

def oddPartAux : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => if a = 0 ∨ a % 2 = 1 then a else oddPartAux k (a / 2)

def cycleStep (n a : Nat) : Nat := oddPartAux (n + a) (n + a)

def orbit (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => cycleStep n (orbit n k)

def isCycleLength (n c : Nat) : Prop :=
  0 < c ∧ orbit n c = 1 ∧ ∀ j, 0 < j → j < c → orbit n j ≠ 1

theorem main :
  ∀ n c : Nat, 1 < n → n % 2 = 1 → 10 ^ (n - 1) % n = 1 →
    isCycleLength n c → (c ∣ n - 1 ∨ ∃ x : Nat, 0 < x ∧ n + 1 = 2 ^ x) →
    n.Prime := by
  sorry

end OMA.S_oeis_a226014
