module

public import OpenMultiplication.Transport
public import OpenMultiplication.Push
public import OpenMultiplication.Transverse
public import OpenMultiplication.ZeroPair

@[expose] public section

/-!
# Theorem A at the endpoint

Taking an ultralimit on a fixed circle keeps the limiting scalar non-zero.
The closed-disc obstruction then gives the full minimum of the two norms.
Choosing the threshold first in the additive group of rationals makes it
independent of the original group, its distinguished element and the phase.
-/

open Filter Topology
open scoped Classical
namespace OpenMultiplication.GroupL1

variable {G : Type*} [Group G]

/-- On a fixed circle the phase may vary along the ultrafilter. -/
theorem phase_limit (U : Ultrafilter ℕ) {c : ℕ → ℂ} {α : ℝ} (hc : ∀ n, ‖c n‖ = α) :
    ∃ c₀ : ℂ, ‖c₀‖ = α ∧ Tendsto c U.toFilter (𝓝 c₀) := by
  have he : ∀ᶠ n in U.toFilter, c n ∈ Metric.sphere (0 : ℂ) α :=
    .of_forall fun n => by rw [Metric.mem_sphere, dist_zero_right, hc]
  obtain ⟨z, hz, h⟩ := (isCompact_sphere (0 : ℂ) α).ultrafilter_le_nhds
    (Ultrafilter.map c U) (le_principal_iff.mpr he)
  rw [Metric.mem_sphere, dist_zero_right] at hz
  rw [Ultrafilter.coe_map] at h
  exact ⟨z, hz, h⟩

/-- The factorisation estimate at the closed radius, uniform in the phase.
A rational coordinate taking t to 1 is sufficient. -/
theorem fibre_estimate_uniform (t : G) (τ : G → ℚ)
    (hm : ∀ x y, τ (x*y) = τ x + τ y) (he : τ t = 1)
    (a b : GroupL1 G) {u v : ℂ} {z₁ z₂ : Circle}
    (hu : ∀ χ : G →* Circle, χ t = z₁ → fourierEval χ a = u)
    (hv : ∀ χ : G →* Circle, χ t = z₂ → fourierEval χ b = v)
    {α r : ℝ} (hα : 0 < α) (ru : r ≤ ‖u‖) (rv : r ≤ ‖v‖) :
    ∃ K : ℕ, ∀ k : ℤ, K ≤ k.natAbs → ∀ c : ℂ, ‖c‖ = α → ∀ A B : GroupL1 G,
      A * B = c • (masses G).δ (t^k) → r ≤ max ‖A-a‖ ‖B-b‖ := by
  by_contra! h
  choose k hk c hnorm A B hp hdist using h
  have ha (n : ℕ) := (max_lt_iff.mp (hdist n)).1
  have hb (n : ℕ) := (max_lt_iff.mp (hdist n)).2
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨c₀, hc₀, hc⟩ := phase_limit U hnorm
  have hn : c₀ ≠ 0 := norm_pos_iff.mp (hc₀.symm ▸ hα : 0 < ‖c₀‖)
  obtain ⟨p, q, hpm, hqm, pe, qe, pw, qw⟩ := germ_axes U hU t τ hm he k hk
  have ha' := family_near ha
  have hb' := family_near hb
  refine transverse_endpoint (diagonal U G t) (Germ.ofFun fun n => t ^ (k n))
    p q hpm hqm pe qe pw qw (atom_bound U _ ha').1 (atom_bound U _ hb').1 hn
    (atom_product_limit U ha' hb' _ hc hp) (z₁ := z₁) (z₂ := z₂) ?_ ?_ ru rv
  · intro χ hχ
    rw [← hu (χ.comp (diagonal U G)) hχ]
    exact atom_near U ha χ
  · intro χ hχ
    rw [← hv (χ.comp (diagonal U G)) hχ]
    exact atom_near U hb χ

/-- A Wiener series as a continuous function on the circle. -/
noncomputable def symbol (a : ℤ → ℂ) (ha : Summable (fun j => ‖a j‖)) : C(Circle, ℂ) :=
  ⟨fun z => ∑' j, a j * (z : ℂ)^j, continuous_wiener a ha⟩

/-- The factorisation estimate on the additive group of rationals. A single
threshold works simultaneously for the entire circle of radius α. -/
theorem rational_endpoint (a b : ℤ → ℂ)
    (ha : Summable (fun j => ‖a j‖)) (hb : Summable (fun j => ‖b j‖))
    {α : ℝ} (hα : 0 < α) :
    ∃ K : ℕ, ∀ k : ℤ, K ≤ k.natAbs → ∀ c : ℂ, ‖c‖ = α →
      ∀ A B : GroupL1 (Multiplicative ℚ),
        A * B = c • (masses (Multiplicative ℚ)).δ ((Multiplicative.ofAdd (1 : ℚ))^k) →
        min ‖symbol a ha‖ ‖symbol b hb‖ ≤
          max ‖A - wiener (Multiplicative.ofAdd (1 : ℚ)) a‖
              ‖B - wiener (Multiplicative.ofAdd (1 : ℚ)) b‖ := by
  let t := Multiplicative.ofAdd (1 : ℚ)
  have attained (f : C(Circle, ℂ)) : ∃ z, ‖f‖ ≤ ‖f z‖ := by
    obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      f.continuous.norm.continuousOn
    exact ⟨z, f.norm_le_of_nonempty.mpr fun w => hz (Set.mem_univ w)⟩
  obtain ⟨z, hz⟩ := attained (symbol a ha)
  obtain ⟨w, hw⟩ := attained (symbol b hb)
  refine fibre_estimate_uniform t Multiplicative.toAdd (fun _ _ => rfl) rfl _ _
    (z₁ := z) (z₂ := w) ?_ ?_ hα ((min_le_left _ _).trans hz) ((min_le_right _ _).trans hw)
  · intro χ hχ
    rw [fourierEval_apply, eval_wiener t a ha, hχ]
    rfl
  · intro χ hχ
    rw [fourierEval_apply, eval_wiener t b hb, hχ]
    rfl

universe u

/-- Theorem A. Choose K before the group, the distinguished element and the
phase of the scalar. The distance is bounded below by the full minimum.
The bound is automatic when either symbol is zero. -/
theorem theoremA_quantitative (a b : ℤ → ℂ)
    (ha : Summable (fun j => ‖a j‖)) (hb : Summable (fun j => ‖b j‖))
    {α : ℝ} (hα : 0 < α) :
    ∃ K : ℕ, ∀ (G : Type u) [Group G] (t : G), ¬ IsOfFinOrder (Group.Abelianization.of t) →
      ∀ k : ℤ, K ≤ k.natAbs → ∀ c : ℂ, ‖c‖ = α → ∀ A B : GroupL1 G,
        A * B = c • (masses G).δ (t^k) →
        min ‖symbol a ha‖ ‖symbol b hb‖ ≤ max ‖A - wiener t a‖ ‖B - wiener t b‖ := by
  obtain ⟨K,hK⟩ := rational_endpoint a b ha hb hα
  refine ⟨K, ?_⟩
  intro G _ t ht k hk c hc
  exact lift_rational_bound t ht a b ha hb k c _ (hK k hk c hc)

/-- The factorisation estimate with prescribed character values. -/
theorem fibre_estimate (t : G) (ht : ¬ IsOfFinOrder (Group.Abelianization.of t))
    (a b : GroupL1 G) {u v : ℂ} {z₁ z₂ : Circle}
    (hu : ∀ χ : G →* Circle, χ t = z₁ → fourierEval χ a = u)
    (hv : ∀ χ : G →* Circle, χ t = z₂ → fourierEval χ b = v)
    {c : ℂ} (hc : c ≠ 0) {r : ℝ} (ru : r ≤ ‖u‖) (rv : r ≤ ‖v‖) :
    ∃ K : ℕ, ∀ k : ℤ, K ≤ k.natAbs → ∀ A B : GroupL1 G,
      A * B = c • (masses G).δ (t^k) → r ≤ max ‖A-a‖ ‖B-b‖ := by
  obtain ⟨τ, hm, he⟩ := rational_coordinate t ht
  obtain ⟨K, hK⟩ := fibre_estimate_uniform t τ hm he a b hu hv (norm_pos_iff.mpr hc) ru rv
  exact ⟨K, fun k hk => hK k hk c rfl⟩

/-- The non-openness assertion of Theorem A, with a zero-product witness. -/
theorem obstruction (t : G) (ht : ¬ IsOfFinOrder (Group.Abelianization.of t)) :
    ∃ a b : GroupL1 G, a * b = 0 ∧ ¬ AtPair a b := by
  obtain ⟨a,b,hab,ha,hb⟩ := zero_pair t
  refine ⟨a,b,hab,?_⟩
  intro hop
  obtain ⟨η,hη,hfac⟩ := hop 1 (by norm_num)
  let c : ℂ := ↑(η/2)
  have hc : ‖c‖ = η/2 := Complex.norm_of_nonneg (by positivity)
  have hn := norm_pos_iff.mp (hc.symm ▸ half_pos hη : 0 < ‖c‖)
  obtain ⟨K,hK⟩ := fibre_estimate t ht a b ha hb hn (r := 1) (by norm_num) (by norm_num)
  obtain ⟨A,B,hA,hB,hAB⟩ := hfac (c • (masses G).δ (t^(K : ℤ))) (by
    rw [hab, sub_zero, norm_smul, (masses G).norm_delta, hc, mul_one]
    exact half_lt_self hη)
  exact (max_lt hA hB).not_ge (hK K (by simp) A B hAB)

theorem theoremA (t : G) (ht : ¬ IsOfFinOrder (Group.Abelianization.of t)) :
    ¬ OpenMul (GroupL1 G) := by
  obtain ⟨a,b,_,h⟩ := obstruction t ht
  exact fun ho => h (ho a b)

end OpenMultiplication.GroupL1
