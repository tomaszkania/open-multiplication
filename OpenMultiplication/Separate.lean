module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

/-!
# Characters separating the two sides of a double coset

Project the stabiliser onto the first copy of the integers. If the projection
is proper, its annihilator already separates the two coordinates. Otherwise
conjugation carries the generator into its own cyclic subgroup, and it
suffices to separate two distinct elements of this subgroup.
-/

open scoped Real

namespace OpenMultiplication

private theorem circle_period (k : ℤ) (hk : k ≠ 0) (m : ℤ) :
    Circle.exp (2 * π / k) ^ m = 1 ↔ k ∣ m := by
  have he (r : ℝ) : Circle.exp r = 1 ↔ ∃ n : ℤ, r = n * (2 * π) := by
    simp [Circle.ext_iff, Complex.exp_eq_one_iff, ← mul_assoc, Complex.I_ne_zero,
      ← Complex.ofReal_inj]
  have hpi : 2 * π ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
  rw [← Circle.exp_intCast_mul, he, ← mul_div_assoc]
  refine exists_congr fun n => ?_
  rw [div_eq_iff (Int.cast_ne_zero.mpr hk), mul_right_comm (n : ℝ), mul_left_inj' hpi,
    mul_comm (n : ℝ), ← Int.cast_mul, Int.cast_inj]

private theorem separate_integer (H : AddSubgroup ℤ) (d : ℤ) (hd : d ∉ H) :
    ∃ z : Circle, z ^ d ≠ 1 ∧ ∀ m ∈ H, z ^ (m : ℤ) = 1 := by
  have ht : AddSubgroup.zmultiples (1 : ℤ) = ⊤ := by
    exact top_unique fun n _ => Int.mem_zmultiples_iff.mpr (one_dvd _)
  obtain ⟨k, hk⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top ht H
  rw [zsmul_eq_mul, Int.cast_id, mul_one] at hk
  have hmem (m : ℤ) : m ∈ H ↔ k ∣ m := by rw [← hk, Int.mem_zmultiples_iff]
  obtain ⟨q, hq, hqd, hqm⟩ : ∃ q : ℤ, q ≠ 0 ∧ ¬ q ∣ d ∧ ∀ m ∈ H, q ∣ m := by
    by_cases h0 : k = 0
    · have hd0 : d ≠ 0 := fun e => hd (e ▸ H.zero_mem)
      refine ⟨d * 2, mul_ne_zero hd0 (by decide), ?_, fun m hm => ?_⟩
      · intro hh
        have hbad := (Int.mul_dvd_mul_iff_left hd0).mp
          (show d * 2 ∣ d * 1 by simpa using hh)
        exact (by decide : ¬ (2 : ℤ) ∣ 1) hbad
      · rw [hmem, h0, zero_dvd_iff] at hm
        rw [hm]
        exact dvd_zero _
    · exact ⟨k, h0, fun h => hd ((hmem d).mpr h), fun m => (hmem m).mp⟩
  exact ⟨Circle.exp (2 * π / q), fun he => hqd ((circle_period q hq d).mp he),
    fun m hm => (circle_period q hq m).mpr (hqm m hm)⟩

/-- Distinct circle coordinates defining a character trivial on the stabiliser
of the point under left and right translation by powers of the generator. -/
theorem separate_orbit {G : Type*} [Group G] (x h : G) (hne : x * h ≠ h * x) :
    ∃ z w : Circle, z ≠ w ∧ ∀ m n : ℤ, x ^ m * h * x ^ n = h → z ^ m * w ^ n = 1 := by
  let H : AddSubgroup ℤ :=
    { carrier := {m | ∃ k : ℤ, SemiconjBy h (x ^ k) (x ^ m)}
      zero_mem' := ⟨0, by simp [SemiconjBy]⟩
      add_mem' := by
        rintro a b ⟨i, hi⟩ ⟨j, hj⟩
        exact ⟨i + j, by rw [zpow_add, zpow_add]; exact hi.mul_right hj⟩
      neg_mem' := by
        rintro a ⟨i, hi⟩
        exact ⟨-i, by rw [zpow_neg, zpow_neg]; exact hi.inv_right⟩ }
  by_cases h1 : (1 : ℤ) ∈ H
  · obtain ⟨k, hk⟩ := h1
    rw [zpow_one] at hk
    let K : AddSubgroup ℤ :=
      { carrier := {m | x ^ (m : ℤ) = 1}
        zero_mem' := zpow_zero _
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [zpow_add, ha, hb, one_mul]
        neg_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq] at ha ⊢
          rw [zpow_neg, ha, inv_one] }
    have hd : k - 1 ∉ K := by
      intro hd
      change x ^ (k - 1) = 1 at hd
      rw [zpow_sub, zpow_one, mul_inv_eq_one] at hd
      exact hne (hk.eq.symm.trans (congrArg (h * ·) hd))
    obtain ⟨w, hw, hwm⟩ := separate_integer K _ hd
    refine ⟨w ^ k, w, ?_, fun m n he => ?_⟩
    · intro he
      exact hw (by rw [zpow_sub, zpow_one, he, mul_inv_cancel])
    · rw [← zpow_mul, ← zpow_add]
      apply hwm
      change x ^ (k * m + n) = 1
      apply mul_left_cancel (a := h)
      rw [zpow_add, zpow_mul, ← mul_assoc, (hk.zpow_right m).eq, he, mul_one]
  · obtain ⟨z, hz, hzm⟩ := separate_integer H _ h1
    refine ⟨z, 1, by simpa using hz, fun m n he => ?_⟩
    rw [one_zpow, mul_one]
    exact hzm m ⟨-n, by
      rw [zpow_neg]
      exact (eq_mul_inv_iff_mul_eq.mpr he).symm⟩

end OpenMultiplication
