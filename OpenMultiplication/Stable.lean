module

public import OpenMultiplication.Shift
public import OpenMultiplication.Polar
public import OpenMultiplication.Splitting
public import OpenMultiplication.Compacts

@[expose] public section

/-!
# Sharp uniform openness in stable algebras

First prove the assertion for a dense system of rows. Apply it both to the
completion of the finite matrices over a C⋆-algebra and to compact operators.
-/

namespace OpenMultiplication

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Insert the error in a disjoint set of rows, keeping the finitely many
rows that control the two original factors fixed. -/
theorem Rows.sharpMul {ι D : Type*} [Infinite ι] (R : Rows A ι D) : SharpMul A := by
  classical
  intro a b c r s hr hs hc
  obtain ⟨x, y, hx, hy, hxy⟩ := cstar_factor (c - a * b) r s hr hs hc
  obtain ⟨S, hS⟩ := R.finite_control (star a) (r - ‖x‖) (sub_pos.mpr hx)
  obtain ⟨T, hT⟩ := R.finite_control b (s - ‖y‖) (sub_pos.mpr hy)
  obtain ⟨f, g, hf, hg, hfg, hfix⟩ := split_indices (S ∪ T)
  obtain ⟨a', ha⟩ := R.shift_exists hf (star a)
  obtain ⟨b', hb⟩ := R.shift_exists hf b
  obtain ⟨x', hX⟩ := R.shift_exists hg (star x)
  obtain ⟨y', hY⟩ := R.shift_exists hg y
  have ha' := hS f hf (fun i hi => hfix _ (Finset.mem_union_left _ hi)) _ ha
  have hb' := hT f hf (fun i hi => hfix _ (Finset.mem_union_right _ hi)) _ hb
  refine ⟨star a' + star x', b' + y', ?_, ?_, ?_⟩
  · rw [add_sub_right_comm]
    apply (norm_add_le _ _).trans_lt
    rw [norm_star x', hX.norm_eq hg, norm_star, ← norm_star (star a' - a), star_sub, star_star]
    exact lt_sub_iff_add_lt.mp ha'
  · rw [add_sub_right_comm]
    apply (norm_add_le _ _).trans_lt
    rw [hY.norm_eq hg]
    exact lt_sub_iff_add_lt.mp hb'
  · rw [add_mul, mul_add, mul_add, ha.inner hb hf, hX.inner hY hg,
        ha.orthogonal hY hfg, hX.orthogonal hb (fun i j => (hfg j i).symm),
        star_star, star_star, add_zero, zero_add, hxy, add_sub_cancel]

/-- Compact operators, without any separability hypothesis. -/
theorem sharpMul_compacts {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (h : ¬FiniteDimensional ℂ H) : SharpMul (compacts H) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  have : Infinite ι := infinite_index b h
  exact (compactRows b).sharpMul

theorem uniformMul_compacts {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (h : ¬FiniteDimensional ℂ H) : UniformMul (compacts H) :=
  (sharpMul_compacts h).uniformMul

/-- A concrete completion of the finite D-valued matrices indexed by ℕ.
The entry maps represent the elementary tensors eᵢⱼ ⊗ d. -/
structure MatrixCompletion (D A : Type*) [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra A] where
  cell : ℕ → ℕ → D →ₗᵢ[ℂ] A
  adj : ∀ i j x, star (cell i j x) = cell j i (star x)
  mul : ∀ i j l x y, cell i j x * cell j l y = cell i l (x * y)
  disjoint : ∀ i j k l, j ≠ k → ∀ x y, cell i j x * cell k l y = 0
  dense : DenseRange (fun L : List (ℕ × ℕ × D) =>
    (L.map fun t => cell t.1 t.2.1 t.2.2).sum)

/-- A stabilisation has orthogonal rows with identical pairings. -/
def MatrixCompletion.rows {D : Type*} [NonUnitalCStarAlgebra D]
    (M : MatrixCompletion D A) : Rows A ℕ (ℕ × D) where
  gen i d := M.cell i d.1 d.2
  orth := by
    intro i j hij d e
    rw [M.adj, M.disjoint _ _ _ _ hij]
  same := by
    intro i j d e
    rw [M.adj, M.adj, M.mul, M.mul]
  dense := M.dense

/-- Stability in the matrix-completion formulation: A itself is a
C⋆-completion of the finite matrices over A. -/
def MatrixStable (A : Type*) [NonUnitalCStarAlgebra A] : Prop :=
  Nonempty (MatrixCompletion A A)

theorem sharpMul_stabilisation {D : Type*} [NonUnitalCStarAlgebra D]
    (M : MatrixCompletion D A) : SharpMul A := M.rows.sharpMul

/-- No ball larger than the one in (5) works uniformly, already at (0,0). -/
theorem radius_le_product [Nontrivial A] {r s δ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : ∀ c : A, ‖c‖ < δ → Factors 0 0 c r s) : δ ≤ r * s := by
  by_contra! hδ
  obtain ⟨z, hz⟩ := exists_ne (0 : A)
  have hz' := norm_pos_iff.mpr hz
  let c : A := (↑(r * s / ‖z‖) : ℂ) • z
  have hc : ‖c‖ = r * s := by
    unfold c
    rw [norm_smul, Complex.norm_of_nonneg (div_nonneg (mul_pos hr hs).le hz'.le),
      div_mul_cancel₀ _ hz'.ne']
  obtain ⟨x, y, hx, hy, hxy⟩ := h c (hc.trans_lt hδ)
  simp only [sub_zero] at hx hy
  have ht := (norm_mul_le x y).trans_lt (mul_lt_mul' hx.le hy (norm_nonneg y) hr)
  exact (hc.symm.trans (congrArg norm hxy.symm)).not_gt ht

/-- Theorem E(iii), with the asymmetric radii and their optimality. -/
theorem theoremEiii (h : MatrixStable A) :
    SharpMul A ∧ UniformMul A ∧
    (Nontrivial A → ∀ r s δ : ℝ, 0 < r → 0 < s →
      (∀ c : A, ‖c‖ < δ → Factors 0 0 c r s) → δ ≤ r * s) := by
  obtain ⟨M⟩ := h
  have hs := sharpMul_stabilisation M
  exact ⟨hs, hs.uniformMul, fun _ _ _ _ hr hs => radius_le_product hr hs⟩

end OpenMultiplication
