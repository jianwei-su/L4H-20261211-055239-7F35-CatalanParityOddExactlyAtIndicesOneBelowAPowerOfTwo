import Mathlib
import Target

/-!
Segner's recurrence C(n+1) = Σ_{i+j=n} C(i) C(j) has symmetric summands, so modulo 2 the
pairs (i, j) and (j, i) cancel. What survives is the middle term C(n/2)^2 ≡ C(n/2) when n is even,
and nothing when n is odd. Thus C(n+1) is odd iff n is even and C(n/2) is odd, and strong
induction gives: C(m) is odd iff m + 1 is a power of two.
-/

open Finset

theorem catalan2_self_add (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

theorem catalan2_mul_self (x : ZMod 2) : x * x = x := by
  revert x
  decide

theorem catalan2_pair_sum (s : Finset (ℕ × ℕ))
    (hswap : ∀ p ∈ s, p.swap ∈ s) (hfix : ∀ p ∈ s, p.1 ≠ p.2) :
    ∑ p ∈ s, ((catalan p.1 : ℕ) : ZMod 2) * ((catalan p.2 : ℕ) : ZMod 2) = 0 := by
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · intro p _
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [mul_comm ((catalan p.2 : ℕ) : ZMod 2)]
    exact catalan2_self_add _
  · intro p hp _ h
    have h1 := congrArg Prod.fst h
    simp only [Prod.fst_swap] at h1
    exact hfix p hp h1.symm
  · intro p hp
    exact hswap p hp
  · intro p _
    exact Prod.swap_swap p

theorem catalan2_succ (n : ℕ) :
    ((catalan (n + 1) : ℕ) : ZMod 2) =
      if n % 2 = 0 then ((catalan (n / 2) : ℕ) : ZMod 2) else 0 := by
  rw [catalan_succ', Nat.cast_sum]
  simp only [Nat.cast_mul]
  split_ifs with hn
  · have hkk : (n / 2, n / 2) ∈ antidiagonal n := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    rw [← Finset.add_sum_erase _ _ hkk, catalan2_pair_sum, add_zero]
    · exact catalan2_mul_self _
    · intro p hp
      rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      obtain ⟨hp1, hp2⟩ := hp
      refine ⟨?_, by simp only [Prod.fst_swap, Prod.snd_swap]; omega⟩
      intro h
      apply hp1
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_swap, Prod.snd_swap] at h1 h2
      exact Prod.ext h2 h1
    · intro p hp h
      rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      obtain ⟨hp1, hp2⟩ := hp
      apply hp1
      exact Prod.ext (show p.1 = n / 2 by omega) (show p.2 = n / 2 by omega)
  · apply catalan2_pair_sum
    · intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      simp only [Prod.fst_swap, Prod.snd_swap]
      omega
    · intro p hp h
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      omega

theorem catalan2_main : ∀ m : ℕ, Odd (catalan m) ↔ ∃ e : ℕ, m + 1 = 2 ^ e := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by rw [catalan_zero]; exact odd_one⟩
    | succ n =>
      rw [← ZMod.natCast_eq_one_iff_odd, catalan2_succ]
      split_ifs with hn
      · rw [ZMod.natCast_eq_one_iff_odd, ih (n / 2) (by omega)]
        constructor
        · rintro ⟨e, he⟩
          exact ⟨e + 1, by rw [pow_succ]; omega⟩
        · rintro ⟨e, he⟩
          cases e with
          | zero => rw [pow_zero] at he; omega
          | succ e => exact ⟨e, by rw [pow_succ] at he; omega⟩
      · simp only [zero_ne_one, false_iff, not_exists]
        intro e he
        cases e with
        | zero => rw [pow_zero] at he; omega
        | succ e => rw [pow_succ] at he; omega

theorem wishpool_solution : wishpool_target_prop := catalan2_main
