module

public import OpenMultiplication.Torus

@[expose] public section

/-!
# Clearing denominators on a finite set

The rational coordinates define a character for each point of the torus
by choosing arguments of the two coordinates. Continuity in the torus
parameter is only needed on the given finite set. There the arguments
disappear because the exponents are integers.
-/

namespace OpenMultiplication

private theorem integral_of_den_dvd {r : ℚ} {n : ℕ} (h : r.den ∣ n) :
    ∃ k : ℤ, ((n : ℤ) : ℝ) * (r : ℝ) = (k : ℝ) := by
  obtain ⟨d, rfl⟩ := h
  refine ⟨(d : ℤ) * r.num, ?_⟩
  rw [Int.cast_natCast, Nat.cast_mul, mul_comm (r.den : ℝ), mul_assoc,
    Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_ne_zero),
    Int.cast_mul, Int.cast_natCast]

/-- A common non-zero multiplier clears both coordinates on the prescribed
set. The resulting characters send the two distinguished elements to the
same power of the first and second circle coordinates, respectively. -/
theorem torus_characters {G : Type*} [Group G] (p q : G → ℚ)
    (hp : ∀ a b, p (a * b) = p a + p b) (hq : ∀ a b, q (a * b) = q a + q b)
    (e w : G) (pe : p e = 1) (qe : q e = 0) (pw : p w = 0) (qw : q w = 1)
    (s : Finset G) :
    ∃ (m : ℤ) (χ : Circle × Circle → G →* Circle), m ≠ 0 ∧
      (∀ z, χ z e = z.1 ^ m) ∧ (∀ z, χ z w = z.2 ^ m) ∧
      ∀ g ∈ s, Continuous (fun z => (χ z g : ℂ)) := by
  let D (g : G) := (p g).den * (q g).den
  let n := ∏ g ∈ s, D g
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ =>
    mul_ne_zero (p g).den_ne_zero (q g).den_ne_zero
  have hp₁ : p 1 = 0 := left_eq_add.mp (by simpa only [one_mul] using hp 1 1)
  have hq₁ : q 1 = 0 := left_eq_add.mp (by simpa only [one_mul] using hq 1 1)
  let m : ℤ := n
  let χ (z : Circle × Circle) : G →* Circle :=
    { toFun := fun g => Circle.exp
        (m * (p g : ℝ) * Complex.arg z.1 + m * (q g : ℝ) * Complex.arg z.2)
      map_one' := by simp [hp₁, hq₁]
      map_mul' := by
        intro a b
        simp only [hp, hq, Rat.cast_add, mul_add, add_mul]
        rw [add_add_add_comm, Circle.exp_add] }
  have eval (z : Circle × Circle) (g : G) : χ z g = Circle.exp
      (m * (p g : ℝ) * Complex.arg z.1 + m * (q g : ℝ) * Complex.arg z.2) := rfl
  refine ⟨m, χ, Int.ofNat_ne_zero.mpr hn, ?_, ?_, ?_⟩
  · intro z
    rw [eval, pe, qe, Rat.cast_one, Rat.cast_zero, mul_one, mul_zero, zero_mul,
      add_zero, Circle.exp_intCast_mul, circle_exp_arg]
  · intro z
    rw [eval, pw, qw, Rat.cast_zero, Rat.cast_one, mul_zero, zero_mul, mul_one,
      zero_add, Circle.exp_intCast_mul, circle_exp_arg]
  · intro g hg
    have hd : D g ∣ n := Finset.dvd_prod_of_mem D hg
    obtain ⟨i, hi⟩ := integral_of_den_dvd (r := p g) (dvd_trans (dvd_mul_right _ _) hd)
    obtain ⟨j, hj⟩ := integral_of_den_dvd (r := q g) (dvd_trans (dvd_mul_left _ _) hd)
    have he (z : Circle × Circle) : χ z g = z.1 ^ i * z.2 ^ j := by
      rw [eval, hi, hj, Circle.exp_add, Circle.exp_intCast_mul, Circle.exp_intCast_mul,
        circle_exp_arg, circle_exp_arg]
    have hcoe : Continuous (fun ζ : Circle => (ζ : ℂ)) := continuous_subtype_val
    simp only [he]
    exact hcoe.comp ((continuous_fst.zpow i).mul (continuous_snd.zpow j))

end OpenMultiplication
