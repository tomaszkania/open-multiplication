module

public import OpenMultiplication.Matrix
public import OpenMultiplication.Wiener
public import OpenMultiplication.RationalCoordinate

@[expose] public section

/-!
# Reduction to the additive group of rationals

A group homomorphism sends point masses to point masses. Its integrated
representation is a contraction on the full ℓ¹ algebra, even if the group
homomorphism is neither injective nor surjective. Thus a single estimate
at the element 1 in the additive group of rationals works for every
group and every element of infinite order in its abelianisation.
-/

namespace OpenMultiplication.GroupL1

noncomputable section

variable {G : Type*} {H : Type*} [Group G] [Group H] (ρ : G →* H)

/-- The push-forward along a group homomorphism, obtained by integrating
the representation by point masses in the target group algebra. -/
def push : GroupL1 G →L[ℂ] GroupL1 H :=
  MatrixObstruction.integrated ((masses H).δ.comp ρ) (fun g => (masses H).norm_delta (ρ g))

theorem push_apply (x : GroupL1 G) :
    push ρ x = ∑' g, coeff G x g • (masses H).δ (ρ g) := rfl

theorem norm_push_le (x : GroupL1 G) : ‖push ρ x‖ ≤ ‖x‖ :=
  MatrixObstruction.norm_integrated_le ((masses H).δ.comp ρ)
    (fun g => (masses H).norm_delta (ρ g)) x

theorem norm_push_sub_le (x y : GroupL1 G) :
    ‖push ρ x - push ρ y‖ ≤ ‖x - y‖ :=
  MatrixObstruction.norm_integrated_sub_le ((masses H).δ.comp ρ)
    (fun g => (masses H).norm_delta (ρ g)) x y

theorem push_delta (g : G) : push ρ ((masses G).δ g) = (masses H).δ (ρ g) :=
  MatrixObstruction.integrated_delta ((masses H).δ.comp ρ)
    (fun k => (masses H).norm_delta (ρ k)) g

theorem push_mul (x y : GroupL1 G) : push ρ (x * y) = push ρ x * push ρ y :=
  MatrixObstruction.integrated_mul ((masses H).δ.comp ρ)
    (fun g => (masses H).norm_delta (ρ g)) x y

theorem push_one : push ρ 1 = 1 := by
  simpa only [map_one ρ, map_one (masses G).δ, map_one (masses H).δ] using push_delta ρ 1

/-- The same map bundled as a continuous unital algebra homomorphism. -/
def pushHom : GroupL1 G →A[ℂ] GroupL1 H :=
  ⟨AlgHom.ofLinearMap (push ρ).toLinearMap (push_one ρ) (push_mul ρ), (push ρ).continuous⟩

/-- Evaluation gives the usual sum over the fibre of the group homomorphism. -/
theorem coeff_push (x : GroupL1 G) (h : H) :
    coeff H (push ρ x) h = ∑' g : ↥{g : G | ρ g = h}, coeff G x g := by
  classical
  let ev := lp.evalCLM ℂ (fun _ : H => ℂ) 1 h
  have hx := (hasSum_delta x).map (push ρ) (push ρ).continuous
  have hh := (hx.map (coeff H) (coeff H).continuous).map ev ev.continuous
  rw [tsum_subtype {g : G | ρ g = h} (fun g => coeff G x g)]
  symm
  apply HasSum.tsum_eq
  refine hh.congr_fun fun g => ?_
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, map_smul,
    push_delta, map_smul, coeff_delta, map_smul]
  change _ = coeff G x g • (Translation.dirac (ρ g) h)
  by_cases hg : ρ g = h
  · rw [Set.indicator_of_mem (show g ∈ {g : G | ρ g = h} from hg), hg,
      Translation.dirac, lp.single_apply_self, smul_eq_mul, mul_one]
  · rw [Set.indicator_of_notMem (show g ∉ {g : G | ρ g = h} from hg),
      Translation.dirac, lp.single_apply_ne _ _ _ (Ne.symm hg), smul_zero]

/-- Lifting each point mass individually gives a preimage of the same norm. -/
theorem push_lift (hρ : Function.Surjective ρ) (y : GroupL1 H) :
    ∃ x : GroupL1 G, push ρ x = y ∧ ‖x‖ = ‖y‖ := by
  choose s hs using hρ
  have hn : HasSum (fun h => ‖coeff H y h • (masses G).δ (s h)‖) ‖y‖ := by
    simpa only [norm_smul, (masses G).norm_delta, mul_one, (coeff H).norm_map]
      using Translation.hasSum_norm (coeff H y)
  obtain ⟨x, hx⟩ := hn.summable.of_norm
  have he : push ρ x = y := by
    refine HasSum.unique (hx.map (push ρ) (push ρ).continuous) ((hasSum_delta y).congr_fun ?_)
    intro h
    rw [Function.comp_apply, map_smul, push_delta, hs]
  refine ⟨x, he, le_antisymm (hx.norm_le_of_bounded hn fun _ => le_rfl) ?_⟩
  rw [← he]
  exact norm_push_le ρ x

theorem push_surjective (hρ : Function.Surjective ρ) : Function.Surjective (push ρ) := by
  intro y
  obtain ⟨x, he, _⟩ := push_lift ρ hρ y
  exact ⟨x, he⟩

/-- The push-forward preserves a factorisation of a scalar point mass. -/
theorem push_factor (t : G) (k : ℤ) (c : ℂ) (x y : GroupL1 G)
    (hxy : x * y = c • (masses G).δ (t^k)) :
    push ρ x * push ρ y = c • (masses H).δ (ρ t ^ k) := by
  rw [← push_mul, hxy, map_smul, push_delta, map_zpow]

/-- Absolute convergence allows powers of the generator to be transported
through the homomorphism, including negative powers. -/
theorem push_wiener (t : G) (a : ℤ → ℂ) (ha : Summable (fun j => ‖a j‖)) :
    push ρ (wiener t a) = wiener (ρ t) a := by
  have hs := (wiener_hasSum t a ha).map (push ρ) (push ρ).continuous
  refine HasSum.unique hs ((wiener_hasSum (ρ t) a ha).congr_fun fun j => ?_)
  rw [Function.comp_apply, map_smul, push_delta, map_zpow]

theorem norm_push_wiener_le (t : G) (a : ℤ → ℂ) (ha : Summable (fun j => ‖a j‖))
    (x : GroupL1 G) :
    ‖push ρ x - wiener (ρ t) a‖ ≤ ‖x - wiener t a‖ := by
  rw [← push_wiener ρ t a ha]
  exact norm_push_sub_le ρ x _

/-- The normalised rational coordinate from Theorem A, in multiplicative
notation to allow direct use of the convolution algebra interface. -/
theorem to_rationals (t : G) (ht : ¬ IsOfFinOrder (Group.Abelianization.of t)) :
    ∃ ρ : G →* Multiplicative ℚ, ρ t = Multiplicative.ofAdd 1 := by
  obtain ⟨p,hp,he⟩ := rational_coordinate t ht
  have h₁ : p 1 = 0 := left_eq_add.mp (by simpa only [one_mul] using hp 1 1)
  let ρ : G →* Multiplicative ℚ :=
    { toFun := fun g => Multiplicative.ofAdd (p g)
      map_one' := congrArg Multiplicative.ofAdd h₁
      map_mul' := fun g k => congrArg Multiplicative.ofAdd (hp g k) }
  exact ⟨ρ, congrArg Multiplicative.ofAdd he⟩

/-- Any displacement bound at 1 in the additive group of rationals
transfers with the same radius, exponent and scalar. In particular, if
the bound holds past a fixed threshold, that threshold is independent
of both the group and the chosen element. -/
theorem lift_rational_bound (t : G) (ht : ¬ IsOfFinOrder (Group.Abelianization.of t))
    (a b : ℤ → ℂ) (ha : Summable (fun j => ‖a j‖)) (hb : Summable (fun j => ‖b j‖))
    (k : ℤ) (c : ℂ) (r : ℝ)
    (h : ∀ X Y : GroupL1 (Multiplicative ℚ),
      X * Y = c • (masses (Multiplicative ℚ)).δ ((Multiplicative.ofAdd (1 : ℚ)) ^ k) →
      r ≤ max ‖X - wiener (Multiplicative.ofAdd (1 : ℚ)) a‖
        ‖Y - wiener (Multiplicative.ofAdd (1 : ℚ)) b‖) :
    ∀ x y : GroupL1 G, x * y = c • (masses G).δ (t^k) →
      r ≤ max ‖x - wiener t a‖ ‖y - wiener t b‖ := by
  obtain ⟨σ, hσ⟩ := to_rationals t ht
  intro x y hxy
  have hp := push_factor σ t k c x y hxy
  have hx := norm_push_wiener_le σ t a ha x
  have hy := norm_push_wiener_le σ t b hb y
  rw [hσ] at hp hx hy
  exact (h _ _ hp).trans (max_le_max hx hy)

end
end OpenMultiplication.GroupL1
