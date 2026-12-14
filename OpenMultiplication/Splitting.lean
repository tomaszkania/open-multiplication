module

public import OpenMultiplication.Defs
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section

/-! Splitting an infinite orthonormal basis while preserving a finite set of vectors. -/

namespace OpenMultiplication

/-- Two injections with disjoint ranges, the first fixing a prescribed finite set.
This includes the case of a nonseparable Hilbert space. -/
theorem split_indices {ι : Type*} [Infinite ι] (s : Finset ι) :
    ∃ f g : ι → ι, Function.Injective f ∧ Function.Injective g ∧
      (∀ i j, f i ≠ g j) ∧ (∀ i ∈ s, f i = i) := by
  classical
  obtain ⟨e⟩ : Nonempty ((ι ⊕ ι) ≃ ↥((↑s : Set ι)ᶜ)) := by
    apply Cardinal.eq.mp
    rw [Cardinal.mk_compl_finset_of_infinite, Cardinal.mk_sum,
      Cardinal.lift_id, Cardinal.add_mk_eq_max, max_self]
  let k : ι ⊕ ι → ι := fun i => (e i).val
  have hk : Function.Injective k := Subtype.val_injective.comp e.injective
  have hout (i : ι ⊕ ι) : k i ∉ s := (e i).property
  let f : ι → ι := fun i => if i ∈ s then i else k (.inl i)
  refine ⟨f, fun i => k (.inr i), ?_, fun _ _ h => Sum.inr.inj (hk h), ?_, ?_⟩
  · intro i j h
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
      simp only [f, hi, hj, ite_true, ite_false] at h
    · exact h
    · exact (hout (.inl j) (h ▸ hi)).elim
    · exact (hout (.inl i) (h.symm ▸ hj)).elim
    · exact Sum.inl.inj (hk h)
  · intro i j h
    by_cases hi : i ∈ s <;>
      simp only [f, hi, ite_true, ite_false] at h
    · exact hout (.inr j) (h ▸ hi)
    · exact Sum.inl_ne_inr (hk h)
  · intro i hi
    simp [f, hi]

end OpenMultiplication
