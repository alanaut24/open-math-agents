import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Tactic

-- Path-cover product lemmas adapted from the merged Erdős 1052 R1.H2.R1.H1.R1 reduction.

open scoped BigOperators
namespace HeldForest
theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((q : ℚ) + 1) / ((q : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩

theorem two_pow_of_no_odd_prime {M : ℕ} (h : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ M) :
    ∃ k, M = 2 ^ k := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd M with hk | ⟨p, hp, hpd, hodd⟩
  · exact hk
  · refine absurd hpd (h p hp ?_)
    rintro rfl
    exact absurd hodd (by decide)

lemma gain_bound (S : Finset ℕ) (a : ℕ) (ha : 4 ≤ a)
    (pr : ∀ q∈S, q.Prime ∧ 3<q)
    (closed : ∀ q∈S, ∀ r, r.Prime → r ≠ 2 → r ∣ q+1 → r∈S)
    (uniq : ∀ r∈S, ∀ q∈S, ∀ v∈S, r∣q+1 → r∣v+1 → q=v)
    (lower : ∀ r∈S, (∃ k, r+1=2^k) → a ≤ r) :
    ∏ r∈S, (1+1/(r:ℚ)) ≤ ((a:ℚ)+1)/((a:ℚ)-3) := by
  classical
  obtain ⟨g,hg⟩:=exists_child ∅
  have mem (q : ℕ) (hq : q∈S) (ne : g q≠1) : g q∈S := by
    obtain ⟨prime,nn,_⟩:=(hg q).2.2.1 ne
    exact closed q hq _ prime nn (hg q).1
  have edge (q : ℕ) (hq : q∈S) (hc : g q∈S) : 2*g q ≤ q+1 :=
    two_mul_le (pr _ hc).1 (by have := (pr _ hc).2; omega) (pr _ hq).1 (by have := (pr _ hq).2; omega) (hg q).1
  let L:=S.filter (fun q => g q∉S)
  have sub : L⊆S:=Finset.filter_subset _ _
  have leaf (q : ℕ) (hq : q∈L) : ∃ k,q+1=2^k := by
    obtain ⟨mq,stop⟩:=Finset.mem_filter.mp hq
    have one : g q=1 := by by_contra ne; exact stop (mem _ mq ne)
    exact two_pow_of_no_odd_prime fun r rp nr dv => Finset.notMem_empty r ((hg q).2.1 one r rp nr dv)
  apply (path_bound g (fun p => ((p:ℚ)+1)/((p:ℚ)-1)) S.card S rfl (fun q h => (pr _ h).1.pos)
    (fun q h hh => by have := edge q h hh; have := (pr _ hh).2; omega)
    (fun q h r hr hh eq => uniq _ hh _ h _ hr (hg q).1 (eq ▸ (hg r).1))
    (fun q h => one_add_le_B (pr q h).1.two_le) (fun q h hh => B_step (pr _ hh).1.two_le (edge q h hh))).trans
  apply tail_bound L.card L a rfl ha
    (fun q h => lower q (sub h) (leaf q h))
  intro q h r hr lt
  obtain ⟨i,hi⟩:=leaf q h
  obtain ⟨j,hj⟩:=leaf r hr
  have ij : i<j := by
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0<2) bad
    omega
  have := Nat.pow_le_pow_right (by decide : 0<2) ij
  rw [pow_succ] at this
  omega

lemma uniq_child {S : Finset ℕ} {Q : ℕ} (Q0 : Q ≠ 0)
    (pr : ∀ q∈S,q.Prime)
    (one : ∀ r∈S,(Q*∏q∈S,(q+1)).factorization r ≤ 1) :
    ∀ r∈S, ∀ q∈S, ∀ v∈S, r∣q+1 → r∣v+1 → q=v := by
  classical
  intro r hr q hq v hv hd hvd
  by_contra ne
  have vd : r ∣ ∏ x∈S.erase q,(x+1) :=
    hvd.trans (Finset.dvd_prod_of_mem (fun x=>x+1) (Finset.mem_erase.mpr ⟨Ne.symm ne,hv⟩))
  have hsq : r^2 ∣ ∏ x∈S,(x+1) := by
    rw [← Finset.mul_prod_erase S (fun x=>x+1) hq,pow_two]
    exact mul_dvd_mul hd vd
  have pos : Q*∏ x∈S,(x+1) ≠ 0 :=
    mul_ne_zero Q0 (Finset.prod_ne_zero_iff.mpr (fun q _=>Nat.succ_ne_zero q))
  have d := ((pr r hr).pow_dvd_iff_le_factorization pos).mp (hsq.mul_left Q)
  have c := one r hr
  omega
end HeldForest

namespace HeldTower

lemma not_eventually_prime (k p : ℕ) (hk : 0 < k) (hp : p.Prime) :
    ¬ ∃ N : ℕ, ∀ j ≥ N, (k * p^j + 1).Prime := by
  rintro ⟨N,hN⟩
  let j := N+1
  let r := k*p^j+1
  have hr : r.Prime := hN j (by dsimp [j]; omega)
  have pd : p ∣ k*p^j := by
    dsimp [j]
    rw [pow_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_left p (p^N)) k
  have nep : r ≠ p := by
    intro eq
    have dv : p ∣ k*p^j+1 := by change p ∣ r; rw [eq]
    have one : p ∣ 1 := (Nat.dvd_add_iff_right pd).2 dv
    exact hp.not_dvd_one one
  have notdv : ¬ r ∣ p := fun h => nep ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)
  letI : Fact r.Prime := ⟨hr⟩
  have zp : (p : ZMod r) ≠ 0 := fun h => notdv ((ZMod.natCast_eq_zero_iff p r).mp h)
  have fl : (p:ZMod r)^(r-1)=1 := ZMod.pow_card_sub_one_eq_one zp
  have prev : (k:ZMod r)*(p:ZMod r)^j+1=0 := by
    have h := (ZMod.natCast_eq_zero_iff r r).mpr (dvd_refl r)
    change ((k*p^j+1:ℕ):ZMod r)=0 at h
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one] using h
  have dv : r ∣ k*p^(j+(r-1))+1 := by
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one]
    rw [pow_add,fl,mul_one,prev]
  have hlt : j < j+(r-1) := by have := hr.two_le; omega
  have gt : r < k*p^(j+(r-1))+1 := by
    dsimp [r]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp.one_lt hlt) hk) 1
  have pr := hN (j+(r-1)) (by dsimp [j]; omega)
  exact (ne_of_lt gt) ((Nat.prime_dvd_prime_iff_eq hr pr).mp dv)

lemma gain_algebra {A P Q G : ℚ} (a : 4 ≤ A) (pn : A*A ≤ P)
    (equ : Q*(A+1)=A*P+1) (g1 : 1 ≤ G) (g2 : G < 2) :
    P/2 < Q ∧ Q < P ∧ 0 < Q ∧ 0 < P ∧ G < 2 := by
  have pp : 1 < P := by nlinarith
  have q1 : P/2 < Q := by
    apply (mul_lt_mul_iff_left₀ (show 0 < A+1 by linarith)).mp
    rw [equ]
    nlinarith [mul_nonneg (show 0≤A-1 by linarith) (show 0≤P by linarith)]
  have q2 : Q < P := by
    apply (mul_lt_mul_iff_left₀ (show 0<A+1 by linarith)).mp
    rw [equ]
    nlinarith
  exact ⟨q1,q2,by linarith,by linarith,g2⟩

lemma gain_strict_tail {A P Q G : ℚ} (a : 4 ≤ A) (pn : A*A ≤ P)
    (equ : Q*(A+1)=A*P+1) (q : 0 < Q) (bal : Q * G = P) :
    (2*A)/(2*A-1) < G ∧ G < 1+1/A := by
  have ppos : 0 < P := by nlinarith
  have az : 0 < A := by linarith
  have den : 0 < 2*A-1 := by linarith
  have eqG : G=P/Q := (eq_div_iff q.ne').2 (by simpa [mul_comm] using bal)
  rw [eqG]
  constructor
  · rw [div_lt_div_iff₀ den q]
    apply (mul_lt_mul_iff_left₀ (show 0<A+1 by linarith)).mp
    calc
      (2*A*Q)*(A+1) = (2*A)*(Q*(A+1)) := by ring
      _ = (2*A)*(A*P+1) := by rw [equ]
      _ < P*(2*A-1)*(A+1) := by
        have z : 0 ≤ (A-1)*(P-A*A) := mul_nonneg (by linarith) (by linarith)
        have z2 : 0 ≤ (A-4)*A := mul_nonneg (by linarith) az.le
        nlinarith [mul_nonneg (show 0 ≤ A-1 by linarith) (show 0 ≤ A*A-3*A by nlinarith)]
  · have eq : 1+1/A=(A+1)/A := by field_simp
    rw [eq,div_lt_div_iff₀ q az]
    linarith
end HeldTower

open scoped BigOperators
namespace HeldTower
open HeldForest

set_option maxHeartbeats 1800000 in
lemma force_next (e p Q u : ℕ) (he : 8 ≤ e) (even : Even e) (hp : 3 ≤ p)
    (S : Finset ℕ) (pr : ∀ r∈S,r.Prime ∧ 7<r)
    (closed : ∀ r∈S, ∀ c, c.Prime → c≠2 → c∣r+1 → c∈S)
    (uniq : ∀ r∈S, ∀ q∈S, ∀ v∈S, r∣q+1 → r∣v+1 → q=v)
    (Qdef : Q*(2^e+1)=(2^e)^p+1)
    (bal : Q*(∏ r∈S,(r+1))=2^u*(∏ r∈S,r)) : (e+1).Prime := by
  classical
  let A : ℕ := 2^e
  let P : ℚ := (A:ℚ)^(p-1)
  let G : ℚ := ∏ r∈S,(1+1/(r:ℚ))
  have pa : 4 ≤ A := by
    change (2:ℕ)^2≤2^e
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega)
  have ar : (4:ℚ) ≤ A := by exact_mod_cast pa
  have ap : (A:ℚ)*(A:ℚ) ≤ P := by
    rw [←pow_two]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have relation : (Q:ℚ)*((A:ℚ)+1)=(A:ℚ)*P+1 := by
    have c : (Q:ℚ)*((A:ℚ)+1)=(A:ℚ)^p+1 := by exact_mod_cast Qdef
    rw [show p=p-1+1 by omega,pow_succ,mul_comm ((A:ℚ)^(p-1)) (A:ℚ)] at c
    simpa only [Nat.add_sub_cancel] using c
  have one (T : Finset ℕ) : (1:ℚ) ≤ ∏ r∈T,(1+1/(r:ℚ)) :=
    Finset.one_le_prod fun r _ => le_add_of_nonneg_right (by positivity)
  have g1 : 1 ≤ G := one S
  have pr' : ∀ r∈S,r.Prime ∧ 3<r := fun r h => ⟨(pr r h).1,by have := (pr r h).2; omega⟩
  have gsmall := gain_bound S 8 (by decide) pr' closed uniq (fun r h _ => by have := (pr r h).2; omega)
  have g2 : G < 2 := by exact lt_of_le_of_lt gsmall (by norm_num)
  obtain ⟨q1,q2,qpos,ppos,_⟩ := gain_algebra ar ap relation g1 g2
  have praw : ∏ r∈S,((r:ℚ)+1)=G*(∏ r∈S,(r:ℚ)) := by
    unfold G
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro r hr
    have nr : (r:ℚ)≠0 := by exact_mod_cast (pr r hr).1.ne_zero
    field_simp
  have rad : (Q:ℚ)*G=(2:ℚ)^u := by
    have c := congrArg (fun z : ℕ => (z:ℚ)) bal
    push_cast at c
    rw [praw,←mul_assoc] at c
    exact mul_right_cancel₀ (ne_of_gt (Finset.prod_pos fun r hr => by exact_mod_cast (pr r hr).1.pos)) c
  let E := e*(p-1)
  have PE : P=(2:ℚ)^E := by simp [P,A,E,pow_mul]
  have m : P/2 < (2:ℚ)^u := by
    rw [←rad]
    nlinarith [mul_nonneg qpos.le (sub_nonneg.mpr g1)]
  have n : (2:ℚ)^u < 2*P := by
    rw [←rad]
    calc (Q:ℚ)*G < (Q:ℚ)*2 := mul_lt_mul_of_pos_left g2 qpos
         _ < 2*P := by linarith
  have eu : u=E := by
    rcases lt_trichotomy u E with lt|eq|gt
    · have pow : (2:ℚ)^(u+1) ≤ (2:ℚ)^E := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ,←PE] at pow
      linarith
    · exact eq
    · have pow : (2:ℚ)^(E+1) ≤ (2:ℚ)^u := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ,←PE] at pow
      linarith
  have eq : (Q:ℚ)*G=P := by rw [rad,eu,PE]
  obtain ⟨gt,lt⟩ := gain_strict_tail ar ap relation qpos eq
  have lower (r : ℕ) (hr : r∈S) : A < r := by
    have rpos : (0:ℚ)<r := by exact_mod_cast (pr r hr).1.pos
    have sg : 1+1/(r:ℚ)≤G := by
      unfold G
      rw [←Finset.mul_prod_erase S _ hr]
      exact le_mul_of_one_le_right (by positivity) (one _)
    by_contra! bad
    have le : (r:ℚ)≤A := by exact_mod_cast bad
    have rl : 1/(A:ℚ) ≤ 1/(r:ℚ) := one_div_le_one_div_of_le rpos le
    linarith
  by_contra np
  let a := 8*A-1
  have a4 : 4≤a := by dsimp [a]; omega
  have leleaf (r : ℕ) (hr : r∈S) (f : ∃ k,r+1=2^k) : a≤r := by
    obtain ⟨k,hk⟩:=f
    have mr : mersenne k=r := by unfold mersenne; omega
    have pk : k.Prime := (show (mersenne k).Prime from mr.symm ▸ (pr r hr).1).of_mersenne
    have ek : e<k := by
      by_contra! h
      have pow : 2^k≤A := Nat.pow_le_pow_right (by decide) h
      have := lower r hr
      omega
    have k2 : k≠2 := by omega
    have ko := Nat.odd_iff.mp (pk.odd_of_ne_two k2)
    obtain ⟨v,hv⟩ := even
    have k3 : e+3≤k := by
      by_contra! h
      have nea : k≠e+1 := fun hh => np (hh ▸ pk)
      omega
    have bound := Nat.pow_le_pow_right (by decide : 0<2) k3
    rw [pow_add] at bound
    norm_num at bound
    dsimp [a,A]
    omega
  have gcap := gain_bound S a a4 pr' closed uniq leleaf
  have ac : (a:ℚ)=8*(A:ℚ)-1 := by
    unfold a
    rw [Nat.cast_sub (by omega : 1≤8*A)]
    push_cast
    ring
  rw [ac] at gcap
  have ratio : (8*(A:ℚ)-1+1)/(8*(A:ℚ)-1-3)=(2*(A:ℚ))/(2*(A:ℚ)-1) := by
    have h1 : 8*(A:ℚ)-1-3≠0 := by linarith
    have h2 : 2*(A:ℚ)-1≠0 := by linarith
    apply (div_eq_div_iff h1 h2).2
    ring
  rw [ratio] at gcap
  exact (not_lt_of_ge gcap) gt
end HeldTower

namespace HeldTower
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1

lemma ledger {Q : ℕ} (Q0 : 0<Q) {S : Finset ℕ}
    (pr : ∀ r∈S,r.Prime ∧ 3<r)
    (root : ∀ r∈Q.primeFactors,3<r → r∈S)
    (edge : ∀ q∈S,∀ r∈(q+1).primeFactors,3<r → r∈S)
    (least : ∀ T : Finset ℕ,
       (∀ r∈Q.primeFactors,3<r → r∈T) →
       (∀ q∈T,∀ r∈(q+1).primeFactors,3<r → r∈T) → S⊆T)
    (nt : ¬3∣Q) (res : ∀ r∈S,r%3=1)
    (bound : ∀ r∈S,(Q*∏ q∈S,(q+1)).factorization r≤1) :
    ∃ u : ℕ, Q*(∏ q∈S,(q+1))=2^u*(∏ q∈S,q) := by
  classical
  let M := Q*(∏ q∈S,(q+1))
  have M0 : M≠0 := mul_ne_zero Q0.ne' (Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q))
  have no3 : ¬3∣M := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h|h
    · exact nt h
    · obtain ⟨q,hq,hd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun q : ℕ=>q+1)).mp h
      have r := res q hq
      omega
  have pr0 : (2^M.factorization 2*(∏ r∈S,r))≠0 :=
    mul_ne_zero (by positivity) (Finset.prod_ne_zero_iff.mpr (fun r m => (pr r m).1.ne_zero))
  refine ⟨M.factorization 2,Nat.eq_of_factorization_eq M0 pr0 ?_⟩
  intro r
  have form := right_depth S pr (M.factorization 2) 0 r
  simp only [pow_zero,mul_one,ite_self,add_zero] at form
  change M.factorization r = _
  rw [form]
  by_cases r2:r=2
  · subst r
    have n : 2∉S := fun h => by have := (pr 2 h).2; omega
    simp [n]
  by_cases r3:r=3
  · subst r
    have n : 3∉S := fun h => by have := (pr 3 h).2; omega
    simp [r2,n,Nat.factorization_eq_zero_of_not_dvd no3]
  by_cases h:r∈S
  · have d := valuation_mem least root edge h
    have pos := (pr r h).1.factorization_pos_of_dvd M0 d
    have one := bound r h
    change M.factorization r ≤ 1 at one
    simp only [r2,h,if_false,if_true,zero_add]
    change M.factorization r=1
    omega
  · have val0 : M.factorization r=0 := by
      by_contra! g
      have pos : 0<M.factorization r := by omega
      have prime := Nat.prime_of_mem_primeFactors ((show r∈M.primeFactors from Finsupp.mem_support_iff.mpr g))
      have dv := Nat.dvd_of_factorization_pos g
      have rge := prime.two_le
      exact h (sources_in_support root edge Q0.ne' prime (by omega) dv)
    simp [r2,h,val0]
end HeldTower

namespace HeldTower
def General : Prop :=
  ∀ t p : ℕ, p.Prime → p≠2 → (t≠0 ∨ p∉({5,23}:Finset ℕ)) →
  ¬p∣2^(8*2^t)+1 → t+3∉({4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,21,23,25,26,27,29,30,32,36,38,39,42,52,55,58}:Finset ℕ) → (t=0 → p∉({3,7,11,13,17,19,29,31,37,43,47,59,67,71,73,79,89,97,101,103,107,131,137,163,173,179,193,197,199,211,223,227,233,239,257,263,277,307,317,331,353,383,389,397,409,419,443,449,463,479,487,503,523,547,571,613,641,673,701,751,757,769,821,827,857,881,907,941,953,1013,1091,1151,1193,1223,1229,1237,1283,1289,1303,1319,1427,1471,1483,1499,1511,1553,1559,1567,1571,1583,1621,1627,1657,1667,1693,1721,1733,1777,1789,1831,1873,1879,1907,1913,1933,1951,1993,2003,2063,2089,2099,2137,2207,2243,2281,2293,2297,2309,2311,2339,2347,2371,2381,2393,2411,2417,2459,2467,2473}:Finset ℕ)) → (t=11 → p≠3) →
  let D := fun j : ℕ => 2^(8*2^t*p^j)+1
  let Q := fun j : ℕ => D (j+1)/D j
  let B : ℕ := 3^764+1
  let C := fun d : ℕ =>
    let U := (Finset.Icc 4 d).filter Nat.Prime
    U.filter (fun r => ∀ S∈U.powerset, d.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S, (q+1).primeFactors.filter (3<·) ⊆ S) → r∈S)
  let L := fun d : ℕ => d*∏q∈C d,(q+1)
  (∀ i j : ℕ, i < j → Disjoint (C (Q i)) (C (Q j))) →
  (∀ n : ℕ, ((Finset.range n).filter (fun j => 0<(L (Q j)).factorization 3)).card≤763) →
  (∀ M : ℕ, ∃ N, ∀ j≥N, (∀ r∈C (Q j), M<r ∧ r%3=1) ∧
    ∃ h : (C (Q j)).Nonempty, ∃ e : ℕ,e.Prime ∧ (C (Q j)).min' h+1=2^e) →
  ∃ j : ℕ, 0<j ∧ ¬ (Disjoint (C (D j)) (C B) ∧ (L (D j)).factorization 3+(L B).factorization 3≤764 ∧
    (∀ r∈C (D j),(L (D j)).factorization r≤1) ∧ (∀ r∈C B,(L B).factorization r≤1))
end HeldTower

set_option maxHeartbeats 2500000 in
theorem HeldTower.allCases : HeldTower.General := by
  classical
  intro t p hp h2 _guard _ram _row _t0 _t11 D Q B C L _sep _cost pure
  by_contra failed
  have good (i : ℕ) (hi : 0 < i) : ∀ r∈C (D i),(L (D i)).factorization r≤1 := by
    by_contra bad
    apply failed
    refine ⟨i,hi,?_⟩
    intro full
    exact bad full.2.2.1
  obtain ⟨N,hN⟩ := pure 7
  apply HeldTower.not_eventually_prime (8*2^t) p (by positivity) hp
  refine ⟨N,?_⟩
  intro j hj
  let e : ℕ := 8*2^t*p^j
  have e8 : 8≤e := by
    have hpos : 0<(2:ℕ)^t*p^j := Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp.pos _)
    have h : 1≤(2:ℕ)^t*p^j := hpos
    dsimp [e]
    rw [mul_assoc]
    simpa using Nat.mul_le_mul_left 8 h
  have ev : Even e := by
    refine ⟨4*2^t*p^j,?_⟩
    dsimp [e]; ring
  have p3 : 3≤p := by have := hp.two_le; omega
  have po := hp.odd_of_ne_two h2
  have d0 (i : ℕ) : 0<D i := by dsimp [D]; positivity
  have grow_data : D (j+1)=D j*Q j ∧ 1<Q j := by
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1.extension (x:=2^(8*2^t)) (by
      apply Nat.one_lt_pow (by positivity) (by decide)) hp po j
    dsimp only at h
    simpa only [D,Q,←pow_mul] using h
  have grow := grow_data.1
  have Q0 : 0<Q j := by have := grow_data.2; omega
  have qdef : Q j*(2^e+1)=((2:ℕ)^e)^p+1 := by
    have d1 : D (j+1)=((2:ℕ)^e)^p+1 := by
      have ee : 8*2^t*p^(j+1)=(8*2^t*p^j)*p := by simp only [pow_succ,mul_assoc]
      change 2^(8*2^t*p^(j+1))+1=_
      rw [ee,pow_mul]
    change Q j*D j=_
    rw [mul_comm,←grow,d1]
  have spec (d : ℕ) (d0 : 0<d) :
    (∀ q∈C d,q.Prime ∧ 3<q ∧ q≤d) ∧ (∀ r∈d.primeFactors,3<r → r∈C d) ∧
    (∀ q∈C d,∀ r∈(q+1).primeFactors,3<r → r∈C d) ∧
    ∀ S : Finset ℕ, (∀ r∈d.primeFactors,3<r → r∈S) →
      (∀ q∈S,∀ r∈(q+1).primeFactors,3<r → r∈S) → C d⊆S :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1.canonical_support d d0
  let S := C (Q j)
  obtain ⟨pr,root,edge,least⟩ := spec (Q j) Q0
  have residues (r : ℕ) (hr : r∈S) : 7<r ∧ r%3=1 :=
    (hN j (by omega)).1 r hr
  have mempr : ∀ r∈S,r.Prime ∧ 3<r :=
    fun r h => ⟨(pr r h).1,(pr r h).2.1⟩
  have qdiv : Q j ∣ D (j+1) := by
    rw [grow]
    exact dvd_mul_left _ _
  have q3 : ¬3∣Q j := fun h => (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1.seed_residue t p (j+1)).2 (h.trans qdiv)
  have sub : S⊆C (D (j+1)) :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1.support_div C spec Q0 (d0 (j+1)) qdiv
  have md : L (Q j) ∣ L (D (j+1)) := by
    dsimp only [L]
    exact mul_dvd_mul qdiv (Finset.prod_dvd_prod_of_subset _ _ (fun q=>q+1) sub)
  have L0 (d : ℕ) (pos : 0<d) : L d≠0 :=
    mul_ne_zero pos.ne' (Finset.prod_ne_zero_iff.mpr (fun q _=>Nat.succ_ne_zero q))
  have bound : ∀ r∈S,(L (Q j)).factorization r≤1 := fun r hr =>
    ((Nat.factorization_le_iff_dvd (L0 _ Q0) (L0 _ (d0 _))).mpr md r).trans
      (good (j+1) (by omega) r (sub hr))
  obtain ⟨u,bal⟩ := HeldTower.ledger Q0 mempr root edge least q3 (fun r hr => (residues r hr).2) bound
  have uniq := HeldForest.uniq_child Q0.ne' (fun r hr => (pr r hr).1) bound
  have cl (r : ℕ) (hr : r∈S) (c : ℕ) (cp : c.Prime) (c2 : c≠2) (cd : c∣r+1) : c∈S := by
    have c3 : c≠3 := by
      intro s
      subst c
      have := (residues r hr).2
      omega
    have := cp.two_le
    exact edge r hr c (Nat.mem_primeFactors.mpr ⟨cp,cd,by omega⟩) (by omega)
  simpa only [e,mul_assoc] using
    HeldTower.force_next e p (Q j) u e8 ev p3 S
      (fun r hr=>⟨(pr r hr).1,(residues r hr).1⟩) cl uniq qdef bal

-- Both hypotheses used by the upstream split are unnecessary.
theorem HeldTower.primeCase : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1.H1 := by
  intro t p hp h2 guard ram row ht0 ht11 D Q B C L separated budget pure _prime
  exact HeldTower.allCases t p hp h2 guard ram row ht0 ht11 separated budget pure

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1.H2 := by
  intro t p hp h2 guard ram row ht0 ht11 D Q B C L separated budget pure _lateComposite
  exact HeldTower.allCases t p hp h2 guard ram row ht0 ht11 separated budget pure
