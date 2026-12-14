module

public import OpenMultiplication.TheoremC

@[expose] public section

/-!
# Uniform openness for group algebras

Only finite sums of point masses are used in the obstruction. The Rudin–Shapiro
recursion works on an arbitrary infinite group. At each stage we translate the
common support off itself. The norm of the resulting element doubles but the
sum of the squared absolute values at each character merely doubles.

For finite Abelian groups we construct the Fourier isomorphism by averaging
characters, then invoke the sharp scalar estimate in each coordinate.
-/

open WeakDual

namespace OpenMultiplication

/-- The point-mass identities for the convolution algebra of a discrete group.
The hypotheses on finite sums also make sense in any ambient Banach algebra. -/
structure PointMasses (G A : Type*) [Group G] [NormedRing A] [NormedAlgebra ℂ A] where
  δ : G →* A
  norm_sum : ∀ (s : Finset G) (f : G → ℂ),
    ‖∑ g ∈ s, f g • δ g‖ = ∑ g ∈ s, ‖f g‖

namespace PointMasses

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] (d : PointMasses G A)

theorem norm_delta (g : G) : ‖d.δ g‖ = 1 := by
  simpa using d.norm_sum {g} (fun _ => 1)

theorem injective : Function.Injective d.δ := by
  classical
  intro g h hgh
  by_contra hne
  have he := d.norm_sum {g, h} (fun x => if x = g then 1 else -1)
  simp [hne, Ne.symm hne, hgh] at he
  linarith

section Obstruction

private def Flat (s : Finset G) (p : A) : Prop :=
  ∃ f : G → ℂ, (∀ x ∈ s, ‖f x‖ = 1) ∧ (∑ x ∈ s, f x • d.δ x) = p

private theorem Flat.norm_eq {d : PointMasses G A} {s : Finset G} {p : A}
    (h : d.Flat s p) : ‖p‖ = (s.card : ℝ) := by
  obtain ⟨f, hf, rfl⟩ := h
  rw [d.norm_sum, Finset.sum_congr rfl hf]
  simp

private theorem Flat.neg {d : PointMasses G A} {s : Finset G} {p : A}
    (h : d.Flat s p) : d.Flat s (-p) := by
  obtain ⟨f, hf, rfl⟩ := h
  exact ⟨fun x => -f x, fun x hx => by rw [norm_neg, hf x hx],
    by simp only [neg_smul, Finset.sum_neg_distrib]⟩

private theorem Flat.append [DecidableEq G] {d : PointMasses G A} {s : Finset G}
    {p q : A} (hp : d.Flat s p) (hq : d.Flat s q) {g : G}
    (hdis : Disjoint s (s.image (g * ·))) :
    d.Flat (s ∪ s.image (g * ·)) (p + d.δ g * q) := by
  obtain ⟨f, hf, rfl⟩ := hp
  obtain ⟨k, hk, rfl⟩ := hq
  let w (x : G) := if x ∈ s then f x else k (g⁻¹ * x)
  have ws (x : G) (hx : x ∈ s) : w x = f x := by simp [w, hx]
  have wt (x : G) (hx : x ∈ s) : w (g * x) = k x := by
    have hgx : g * x ∉ s := fun h =>
      Finset.disjoint_left.mp hdis h (Finset.mem_image_of_mem (g * ·) hx)
    simp [w, hgx]
  refine ⟨w, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rw [ws x hx, hf x hx]
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [wt y hy, hk y hy]
  · rw [Finset.sum_union hdis, Finset.sum_image (mul_right_injective g).injOn,
      Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun x hx => by rw [ws x hx]
    · exact Finset.sum_congr rfl fun x hx => by rw [wt x hx, map_mul, mul_smul_comm]

private theorem disjoint_translate [Infinite G] [DecidableEq G] (s : Finset G) :
    ∃ g : G, Disjoint s (s.image (g * ·)) := by
  obtain ⟨g, hg⟩ := Infinite.exists_notMem_finset
    ((s ×ˢ s).image fun t => t.1 * t.2⁻¹)
  refine ⟨g, Finset.disjoint_left.mpr ?_⟩
  intro x hx hx'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
  exact hg (Finset.mem_image.mpr
    ⟨(g * y, y), Finset.mem_product.mpr ⟨hx, hy⟩, mul_inv_cancel_right _ _⟩)

variable [CompleteSpace A]

private theorem rudin_shapiro_pair [Infinite G]
    (hd : ∀ g : G, ‖gelfandTransform ℂ A (d.δ g)‖ ≤ 1) (n : ℕ) :
    ∃ (s : Finset G) (p q : A), (s.card : ℝ) = 2 ^ n ∧ d.Flat s p ∧ d.Flat s q ∧
      ∀ φ : characterSpace ℂ A,
        ‖gelfandTransform ℂ A p φ‖ ^ 2 + ‖gelfandTransform ℂ A q φ‖ ^ 2 ≤ 2 * 2 ^ n := by
  classical
  induction n with
  | zero =>
    have h1 : d.Flat {1} 1 := ⟨fun _ => 1, by simp, by simp⟩
    exact ⟨{1}, 1, 1, by simp, h1, h1, by simp; norm_num⟩
  | succ n ih =>
    obtain ⟨s, p, q, hs, hp, hq, hchar⟩ := ih
    obtain ⟨g, hg⟩ := disjoint_translate s
    refine ⟨s ∪ s.image (g * ·), p + d.δ g * q, p - d.δ g * q, ?_,
      hp.append hq hg, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hg,
        Finset.card_image_of_injective _ (mul_right_injective g), Nat.cast_add, hs, pow_succ]
      ring
    · simpa only [mul_neg, sub_eq_add_neg] using hp.append hq.neg hg
    · intro φ
      have hφ : ‖gelfandTransform ℂ A (d.δ g) φ‖ ≤ 1 :=
        (ContinuousMap.norm_coe_le_norm _ _).trans (hd g)
      have hm : ‖gelfandTransform ℂ A (d.δ g * q) φ‖ ≤ ‖gelfandTransform ℂ A q φ‖ := by
        rw [map_mul, ContinuousMap.mul_apply, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hφ
      rw [map_add, map_sub, ContinuousMap.add_apply, ContinuousMap.sub_apply,
        parallelogram_law_with_norm ℂ, pow_succ (2 : ℝ) n]
      linarith [hchar φ, pow_le_pow_left₀ (norm_nonneg _) hm 2]

include d in
/-- No common lower bound for the Gelfand transform is possible when the group
is infinite. This argument requires no duality theorem for groups. -/
theorem not_bounded_below [Infinite G] (C : ℝ)
    (h : ∀ a : A, ‖gelfandTransform ℂ A a‖ ≤ ‖a‖ ∧ ‖a‖ ≤ C * ‖gelfandTransform ℂ A a‖) :
    False := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * C ^ 2) (by norm_num : (1 : ℝ) < 2)
  have hd (g : G) : ‖gelfandTransform ℂ A (d.δ g)‖ ≤ 1 :=
    (h _).1.trans (d.norm_delta g).le
  obtain ⟨s, p, q, hs, hp, _, hchar⟩ := d.rudin_shapiro_pair hd n
  have hu : ‖gelfandTransform ℂ A p‖ ≤ Real.sqrt (2 * 2 ^ n) := by
    apply (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr
    intro φ
    exact Real.le_sqrt_of_sq_le (by linarith [hchar φ, sq_nonneg ‖gelfandTransform ℂ A q φ‖])
  have hu' := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [Real.sq_sqrt (by positivity)] at hu'
  have hl := pow_le_pow_left₀ (norm_nonneg p) (h p).2 2
  rw [hp.norm_eq, hs, mul_pow] at hl
  have hlt := mul_lt_mul_of_pos_right hn (by positivity : 0 < (2 : ℝ) ^ n)
  linarith [mul_le_mul_of_nonneg_left hu' (sq_nonneg C)]

variable [NormOneClass A]

include d in
/-- The necessity assertion in Theorem D, with just the point-mass identities. -/
theorem finite_commutative_of_uniform (h : UniformMul A) :
    Finite G ∧ Commutes G := by
  obtain ⟨ρ, hr, ho⟩ := h.scalarOpen
  obtain ⟨hc, _, _, hb⟩ := theoremC hr ho
  constructor
  · by_contra hinf
    have : Infinite G := not_finite_iff_infinite.mp hinf
    exact d.not_bounded_below _ hb
  · intro x y
    apply d.injective
    rw [map_mul, map_mul]
    exact hc _ _

end Obstruction

/-- Every element is a summable expansion in the point masses.
For the converse direction we need this only when `G` is finite. -/
def Expansions : Prop := ∀ a : A, ∃ f : G → ℂ, HasSum (fun g => f g • d.δ g) a

section Fourier
variable [Fintype G]

private theorem sums (h : d.Expansions) (a : A) :
    ∃ f : G → ℂ, (∑ g, f g • d.δ g) = a := by
  obtain ⟨f, hf⟩ := h a
  exact ⟨f, (hasSum_fintype _).unique hf⟩

private theorem commutes_of_finite (h : d.Expansions) (hc : Commutes G) :
    Commutes A := by
  intro a b
  obtain ⟨f, rfl⟩ := d.sums h a
  obtain ⟨k, rfl⟩ := d.sums h b
  apply Commute.sum_left
  intro x _
  apply Commute.sum_right
  intro y _
  have hij : Commute (d.δ x) (d.δ y) := by
    change d.δ x * d.δ y = d.δ y * d.δ x
    rw [← map_mul, hc x y, map_mul]
  exact (hij.smul_left _).smul_right _

theorem finiteDimensional (h : d.Expansions) : FiniteDimensional ℂ A := by
  let L : (G → ℂ) →ₗ[ℂ] A :=
    { toFun := fun f => ∑ g, f g • d.δ g
      map_add' := by
        intro f k
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro z f
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_assoc] }
  exact FiniteDimensional.of_surjective L (d.sums h)

/-- The Fourier idempotent belonging to a character. -/
noncomputable def peak (φ : characterSpace ℂ A) : A :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g : G, φ (d.δ g⁻¹) • d.δ g

private theorem peak_self (φ : characterSpace ℂ A) : φ (d.peak φ) = 1 := by
  have ht (g : G) : φ (d.δ g⁻¹) * φ (d.δ g) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [peak, map_smul, map_sum, smul_eq_mul, ht, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn]

private theorem mul_peak_delta (φ : characterSpace ℂ A) (g : G) :
    d.δ g * d.peak φ = φ (d.δ g) • d.peak φ := by
  unfold peak
  rw [mul_smul_comm, smul_comm (φ (d.δ g))]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft g)]
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have ht : φ (d.δ g) * φ (d.δ (g * t)⁻¹) = φ (d.δ t⁻¹) := by
    rw [mul_comm, ← map_mul, ← map_mul, mul_inv_rev, inv_mul_cancel_right]
  change d.δ g * (φ (d.δ t⁻¹) • d.δ t) = φ (d.δ g) • φ (d.δ (g * t)⁻¹) • d.δ (g * t)
  rw [mul_smul_comm, ← mul_smul, ht, map_mul d.δ g t]

theorem mul_peak (h : d.Expansions) (φ : characterSpace ℂ A) (a : A) :
    a * d.peak φ = φ a • d.peak φ := by
  obtain ⟨f, rfl⟩ := d.sums h a
  rw [Finset.sum_mul, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smul_mul_assoc, d.mul_peak_delta, map_smul, smul_assoc]

private theorem peak_other (h : d.Expansions) (φ ψ : characterSpace ℂ A) (hne : φ ≠ ψ) :
    ψ (d.peak φ) = 0 := by
  by_contra ht
  apply hne
  apply CharacterSpace.ext
  intro x
  have he := congrArg (fun y => ψ y) (d.mul_peak h φ x)
  rw [map_mul, map_smul, smul_eq_mul] at he
  exact mul_right_cancel₀ ht he.symm

private theorem finite_characters (h : d.Expansions) : Finite (characterSpace ℂ A) := by
  let _ := d.finiteDimensional h
  apply Finite.of_injective (CharacterSpace.toAlgHom : characterSpace ℂ A → (A →ₐ[ℂ] ℂ))
  intro φ ψ he
  exact CharacterSpace.ext fun x => congrArg (fun f : A →ₐ[ℂ] ℂ => f x) he

theorem peak_expansion [Fintype (characterSpace ℂ A)] (h : d.Expansions)
    (f : characterSpace ℂ A → ℂ) (ψ : characterSpace ℂ A) :
    ψ (∑ φ, f φ • d.peak φ) = f ψ := by
  classical
  rw [map_sum, Finset.sum_eq_single_of_mem ψ (Finset.mem_univ _)]
  · rw [map_smul, d.peak_self, smul_eq_mul, mul_one]
  · intro φ _ hne
    rw [map_smul, d.peak_other h φ ψ hne, smul_zero]

theorem peak_sum_unit [CompleteSpace A] [Fintype (characterSpace ℂ A)]
    (h : d.Expansions) (hc : Commutes G) :
    IsUnit (∑ φ : characterSpace ℂ A, d.peak φ) := by
  let _ : NormedCommRing A := ⟨d.commutes_of_finite h hc⟩
  apply (spectrum.zero_notMem_iff ℂ).mp
  intro hm
  obtain ⟨ψ, hψ⟩ := CharacterSpace.mem_spectrum_iff_exists.mp hm
  have he : ψ (∑ φ : characterSpace ℂ A, d.peak φ) = 1 := by
    simpa only [one_smul] using d.peak_expansion h (fun _ => 1) ψ
  exact zero_ne_one (hψ.symm.trans he)

/-- The finite Fourier isomorphism, constructed by averaging the translates
of each character. -/
noncomputable def fourierEquiv [CompleteSpace A] [Fintype (characterSpace ℂ A)]
    (h : d.Expansions) (hc : Commutes G) : A ≃A[ℂ] (characterSpace ℂ A → ℂ) := by
  let _ := d.finiteDimensional h
  let F : A →ₐ[ℂ] (characterSpace ℂ A → ℂ) :=
    AlgHom.pi CharacterSpace.toAlgHom
  have hi : Function.Injective F := by
    intro x y he
    apply (d.peak_sum_unit h hc).mul_right_cancel
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    have hφ : φ x = φ y := congrFun he φ
    rw [d.mul_peak h, d.mul_peak h, hφ]
  have hs : Function.Surjective F := by
    intro f
    exact ⟨∑ φ, f φ • d.peak φ, funext (d.peak_expansion h f)⟩
  let e := AlgEquiv.ofBijective F ⟨hi, hs⟩
  exact ⟨e, e.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional,
    e.symm.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional⟩

end Fourier

/-- Theorem D for any presentation of the convolution algebra by point masses. -/
theorem theoremD [CompleteSpace A] [NormOneClass A] (h : d.Expansions) :
    UniformMul A ↔ Finite G ∧ Commutes G := by
  refine ⟨d.finite_commutative_of_uniform, ?_⟩
  rintro ⟨hG, hc⟩
  let _ := Fintype.ofFinite G
  let _ := d.finite_characters h
  let _ := Fintype.ofFinite (characterSpace ℂ A)
  exact uniformMul_of_finite_coordinates (d.fourierEquiv h hc)

end PointMasses
end OpenMultiplication
