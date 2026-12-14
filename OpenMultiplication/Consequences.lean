module

public import OpenMultiplication.TheoremA

@[expose] public section

/-!
# Consequences for torsion and for pairs of Wiener series

For the last assertion of Theorem A we prove Fourier uniqueness on a cyclic subgroup.
On any finite support, averaging two character evaluations removes one
unwanted term and preserves the coefficient we want to bound.
-/

namespace OpenMultiplication.GroupL1
open scoped lp Classical
universe v
variable {G : Type v} [Group G]

/-- Corollary 1.1. -/
theorem torsion_abelian (h : OpenMul (GroupL1 G)) :
    Commutes G ∧ ∀ t : G, IsOfFinOrder t := by
  have hc : Commutes G := by_contra fun hn => theoremB hn h
  refine ⟨hc, fun t => ?_⟩
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hc }
  have ho : IsOfFinOrder (Group.Abelianization.of t) :=
    by_contra fun hn => theoremA t hn h
  obtain ⟨n, hn, he⟩ := ho.exists_pow_eq_one
  have hp := congrArg (Group.Abelianization.lift (MonoidHom.id G)) he
  rw [map_pow, Group.Abelianization.lift_apply_of, map_one] at hp
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hp⟩

/-- In particular, ordinary convolution on the integers fails to be open. -/
theorem integers_not_open : ¬ OpenMul (GroupL1 (Multiplicative ℤ)) := by
  intro h
  obtain ⟨n, hn, he⟩ := ((torsion_abelian h).2 (Multiplicative.ofAdd 1)).exists_pow_eq_one
  have hp := congrArg Multiplicative.toAdd he
  simp at hp
  omega

private theorem separate_powers {t : G} (ht : ¬IsOfFinOrder (Group.Abelianization.of t))
    {g h : G} (hg : g ∈ Subgroup.zpowers t) (hh : h ∈ Subgroup.zpowers t) (hne : h ≠ g) :
    ∃ χ : G →* Circle, (χ h : ℂ) = -(χ g : ℂ) := by
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  have hij : j - i ≠ 0 := sub_ne_zero.mpr fun h => hne (h ▸ rfl)
  obtain ⟨z, hz⟩ := circle_power_surjective hij (-1)
  obtain ⟨p,hp,pe⟩ := rational_coordinate t ht
  have hp₁ : p 1 = 0 := left_eq_add.mp (by simpa only [one_mul] using hp 1 1)
  let χ : G →* Circle :=
    { toFun := fun g => Circle.exp ((p g : ℝ) * Complex.arg z)
      map_one' := by simp [hp₁]
      map_mul' := by
        intro a b
        simp only [hp, Rat.cast_add, add_mul, Circle.exp_add] }
  have hχ : χ t = z := by
    change Circle.exp ((p t : ℝ) * Complex.arg z) = z
    rw [pe, Rat.cast_one, one_mul, circle_exp_arg]
  change z ^ (j-i) = -1 at hz
  have hh : z ^ j = -1 * z ^ i := by
    rw [← hz, ← zpow_add, sub_add_cancel]
  exact ⟨χ, by rw [map_zpow, map_zpow, hχ, hh, neg_one_mul, Circle.coe_neg]⟩


private theorem isolate {g : G} (s : Finset G)
    (hs : ∀ j ∈ s, ∃ χ : G →* Circle, (χ j : ℂ) = -(χ g : ℂ))
    (a : ℂ) (f : G → ℂ) {r : ℝ}
    (h : ∀ χ : G →* Circle,
      ‖a * (χ g : ℂ) + ∑ j ∈ s, f j * (χ j : ℂ)‖ ≤ r) : ‖a‖ ≤ r := by
  induction s using Finset.induction_on generalizing f with
  | empty => simpa using h 1
  | @insert j s hj ih =>
    obtain ⟨ψ,hψ⟩ := hs j (Finset.mem_insert_self _ _)
    let u : ℂ := ψ g
    have hu : ‖u‖ = 1 := Circle.norm_coe _
    have hu0 : u ≠ 0 := Circle.coe_ne_zero _
    have hjp : (ψ j : ℂ) = -u := hψ
    apply ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
      (fun i => (f i + f i * (ψ i : ℂ) / u) / 2)
    intro χ
    let P (φ : G →* Circle) := a * (φ g : ℂ) + ∑ i ∈ insert j s, f i * (φ i : ℂ)
    have he : a * (χ g : ℂ) +
        ∑ i ∈ s, (f i + f i * (ψ i : ℂ) / u) / 2 * (χ i : ℂ) =
        (P χ + P (ψ * χ) / u) / 2 := by
      unfold P
      simp only [Finset.sum_insert hj, MonoidHom.mul_apply, Circle.coe_mul, hjp,
        show (ψ g : ℂ) = u from rfl, add_div, Finset.sum_div, div_mul_eq_mul_div, add_mul,
        Finset.sum_add_distrib, mul_assoc]
      field_simp
      ring
    rw [he, norm_div]
    norm_num
    have hb := norm_add_le (P χ) (P (ψ * χ) / u)
    rw [norm_div, hu, div_one] at hb
    have ha : ‖P χ‖ ≤ r := h _
    have hc : ‖P (ψ * χ)‖ ≤ r := h _
    linarith


private theorem supported {t : G} {a : ℤ → ℂ} (ha : Summable (fun j => ‖a j‖))
    {g : G} (hg : g ∉ Subgroup.zpowers t) : coeff G (wiener t a) g = 0 := by
  let ev := lp.evalCLM ℂ (fun _ : G => ℂ) 1 g
  have hh := ((wiener_hasSum t a ha).map (coeff G) (coeff G).continuous).map ev ev.continuous
  have he : HasSum (fun _ : ℤ => (0 : ℂ)) (coeff G (wiener t a) g) := by
    refine hh.congr_fun fun j => ?_
    have hn : g ≠ t ^ j := fun h => hg (h ▸ Subgroup.mem_zpowers_iff.mpr ⟨j,rfl⟩)
    rw [Function.comp_apply, Function.comp_apply, map_smul, coeff_delta, map_smul]
    symm
    change a j • (Translation.dirac (t ^ j) g) = 0
    rw [Translation.dirac, lp.single_apply_ne _ _ _ hn, smul_zero]
  exact he.unique hasSum_zero

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1000000 in
/-- Character evaluations are jointly faithful on the cyclic subgroup generated
by an element of infinite order in the abelianisation. -/
theorem cyclic_unique {t : G} (ht : ¬IsOfFinOrder (Group.Abelianization.of t))
    (x : GroupL1 G) (hs : ∀ g ∉ Subgroup.zpowers t, coeff G x g = 0)
    (hx : ∀ χ : G →* Circle, fourierEval χ x = 0) : x = 0 := by
  apply (coeff G).injective
  rw [map_zero (coeff G)]
  ext g
  change coeff G x g = 0
  by_cases hg : g ∈ Subgroup.zpowers t
  · by_contra hn
    obtain ⟨s, hd,hg'⟩ := ((Metric.tendsto_nhds.mp (hasSum_delta x)) _ (norm_pos_iff.mpr hn)
      |>.and (Filter.eventually_ge_atTop ({g} : Finset G))).exists
    rw [dist_eq_norm] at hd
    let y := ∑ j ∈ s, coeff G x j • (masses G).δ j
    let T := (s.erase g).filter (· ∈ Subgroup.zpowers t)
    have hT : ∀ j ∈ T, ∃ χ : G →* Circle, (χ j : ℂ) = -(χ g : ℂ) := by
      intro j hj
      obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
      exact separate_powers ht hg hj' (Finset.mem_erase.mp hj).1
    apply hd.not_ge
    apply isolate T hT _ (coeff G x)
    intro χ
    have he : fourierEval χ (y - x) =
        coeff G x g * (χ g : ℂ) + ∑ j ∈ T, coeff G x j * (χ j : ℂ) := by
      unfold y T
      rw [map_sub (fourierEval χ), hx, sub_zero, map_sum (fourierEval χ)]
      simp only [map_smul, smul_eq_mul, fourierEval_delta]
      rw [← Finset.add_sum_erase s _ (Finset.singleton_subset_iff.mp hg')]
      congr 1
      symm
      exact Finset.sum_filter_of_ne fun j _ hj => by
        by_contra h
        exact hj (by rw [hs j h, zero_mul])
    rw [← he]
    exact norm_fourierEval_le χ _
  · exact hs _ hg


/-- Vanishing of the pointwise product implies vanishing of the convolution. -/
theorem wiener_mul_eq_zero {t : G} (ht : ¬ IsOfFinOrder (Group.Abelianization.of t))
    {a b : ℤ → ℂ} {ha : Summable (fun j => ‖a j‖)} {hb : Summable (fun j => ‖b j‖)}
    (hab : symbol a ha * symbol b hb = 0) : wiener t a * wiener t b = 0 := by
  apply cyclic_unique ht
  · intro g hg
    rw [coeff_mul]
    refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans (by simp)
    intro k
    by_cases hk : k ∈ Subgroup.zpowers t
    · have hkg : k⁻¹ * g ∉ Subgroup.zpowers t :=
        fun h => hg (by simpa using (Subgroup.zpowers t).mul_mem hk h)
      rw [supported hb hkg, mul_zero]
    · rw [supported ha hk, zero_mul]
  · intro χ
    rw [fourierEval_mul, fourierEval_apply, fourierEval_apply, eval_wiener t a ha, eval_wiener t b hb]
    exact DFunLike.congr_fun hab (χ t)


/-- The excluded product of balls has the full radius, for all sufficiently
large exponents and all phases of the same modulus. -/
theorem endpoint_exclusion {t : G} (ht : ¬ IsOfFinOrder (Group.Abelianization.of t))
    {a b : ℤ → ℂ} (ha : Summable (fun j => ‖a j‖)) (hb : Summable (fun j => ‖b j‖))
    {α : ℝ} (hα : 0 < α) :
    let r := min ‖symbol a ha‖ ‖symbol b hb‖
    ∃ K : ℕ, ∀ k : ℤ, K ≤ k.natAbs → ∀ c : ℂ, ‖c‖ = α →
      ¬ Factors (wiener t a) (wiener t b) (c • (masses G).δ (t^k)) r r := by
  obtain ⟨K,hK⟩ := theoremA_quantitative.{v} a b ha hb hα
  refine ⟨K, ?_⟩
  rintro k hk c hc ⟨A,B,hA,hB,hAB⟩
  exact (max_lt hA hB).not_ge (hK G t ht k hk c hc A B hAB)

/-- Theorem A, non-openness at each non-trivial zero-product pair of Wiener
functions. The contradiction uses the endpoint radius itself. -/
theorem every_zero_pair {t : G} (ht : ¬ IsOfFinOrder (Group.Abelianization.of t))
    {a b : ℤ → ℂ} {ha : Summable (fun j => ‖a j‖)} {hb : Summable (fun j => ‖b j‖)}
    (hu : symbol a ha ≠ 0) (hv : symbol b hb ≠ 0) (hab : symbol a ha * symbol b hb = 0) :
    ¬AtPair (wiener t a) (wiener t b) := by
  intro hop
  have hr := lt_min (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  obtain ⟨η,hη,hfac⟩ := hop _ hr
  let c : ℂ := ↑(η/2)
  have hc : ‖c‖ = η/2 := Complex.norm_of_nonneg (by positivity)
  obtain ⟨K,hK⟩ := endpoint_exclusion ht ha hb (half_pos hη)
  apply hK (K : ℤ) (by simp) c hc
  apply hfac
  rw [wiener_mul_eq_zero ht hab, sub_zero, norm_smul, (masses G).norm_delta, hc, mul_one]
  exact half_lt_self hη

end OpenMultiplication.GroupL1
