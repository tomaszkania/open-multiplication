module

public import OpenMultiplication.GroupUniform
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Order.Filter.Germ.Basic

@[expose] public section

/-!
# Independent directions in a group ultrapower
A rational additive coordinate suffices. The two directions are separated
in the rational vector space of germs and then pulled back to the group.
-/

open Filter
namespace OpenMultiplication

variable {G : Type*} [Group G]

theorem germ_axes (U : Ultrafilter ℕ) (hu : U.toFilter ≤ atTop)
    (t : G) (τ : G → ℚ) (hm : ∀ x y, τ (x*y) = τ x + τ y) (ht : τ t = 1)
    (k : ℕ → ℤ) (hk : ∀ n, n ≤ (k n).natAbs) :
    ∃ p q : Germ U.toFilter G → ℚ,
      (∀ a b, p (a*b) = p a + p b) ∧ (∀ a b, q (a*b) = q a + q b) ∧
      p (Germ.const t) = 1 ∧ q (Germ.const t) = 0 ∧
      p (Germ.ofFun fun n => t ^ (k n)) = 0 ∧ q (Germ.ofFun fun n => t ^ (k n)) = 1 := by
  let v : (ℚ × ℚ) →ₗ[ℚ] Germ U.toFilter ℚ :=
    { toFun := fun x => Germ.ofFun fun n => x.1 + x.2 * (k n : ℚ)
      map_add' := by
        intro x y
        apply Germ.coe_eq.mpr
        exact .of_forall fun n => by simp [add_mul]; ring
      map_smul' := by
        intro c x
        apply Germ.coe_eq.mpr
        exact .of_forall fun n => by simp [mul_add, mul_assoc] }
  have inj : v.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨a,b⟩ h
    have e : ∀ᶠ n in U.toFilter, a + b * (k n : ℚ) = 0 :=
      Germ.coe_eq.mp (show (Germ.ofFun fun n => a + b * (k n : ℚ) : Germ U.toFilter ℚ) =
        Germ.ofFun (fun _ => 0) from h)
    obtain ⟨n, hn⟩ := e.exists
    obtain ⟨m, hm', hmn⟩ := (e.and ((eventually_gt_atTop (k n).natAbs).filter_mono hu)).exists
    have hne : (k n : ℚ) ≠ k m := by
      exact_mod_cast (show k n ≠ k m by intro he; rw [he] at hmn; exact (hk m).not_gt hmn)
    have hb : b = 0 := (mul_eq_zero.mp (show b * ((k n : ℚ) - k m) = 0 by
      rw [mul_sub]; linarith)).resolve_right (sub_ne_zero.mpr hne)
    simp [hb] at hn
    simp [hn, hb]
  let T (a : Germ U.toFilter G) := v.leftInverse (Germ.map τ a)
  have tm (a b) : T (a*b) = T a + T b := by
    unfold T
    rw [← map_add]
    apply congrArg
    induction a, b using Germ.inductionOn₂ with
    | _ f g => exact Germ.coe_eq.mpr (.of_forall (fun n => hm (f n) (g n)))
  have te : T (Germ.const t) = (1,0) := by
    apply Eq.trans _ (LinearMap.leftInverse_apply_of_inj inj (1,0))
    unfold T
    apply congrArg v.leftInverse
    exact Germ.coe_eq.mpr (.of_forall fun n => by simp [ht])
  have tw : T (Germ.ofFun fun n => t ^ (k n)) = (0,1) := by
    let ψ : G →* Multiplicative ℚ := MonoidHom.mk' (fun g => Multiplicative.ofAdd (τ g))
      (fun a b => congrArg Multiplicative.ofAdd (hm a b))
    have ht' (n : ℤ) : τ (t ^ n) = n := by
      have hh := congrArg Multiplicative.toAdd (map_zpow ψ t n)
      change τ (t ^ n) = n • (τ t) at hh
      simpa [ht] using hh
    apply Eq.trans _ (LinearMap.leftInverse_apply_of_inj inj (0,1))
    unfold T
    apply congrArg v.leftInverse
    exact Germ.coe_eq.mpr (.of_forall fun n => by simp [ht'])
  refine ⟨fun a => (T a).1, fun a => (T a).2,
    fun a b => congrArg Prod.fst (tm a b), fun a b => congrArg Prod.snd (tm a b), ?_⟩
  simp [te, tw]

end OpenMultiplication
