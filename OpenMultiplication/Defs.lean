module

public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Normed.Algebra.Basic

@[expose] public section

/-! Local openness, uniform openness, and the two ring-theoretic properties used in the paper. -/
namespace OpenMultiplication

variable {A : Type*} [NormedRing A]

def Factors {B : Type*} [NonUnitalNormedRing B] (a b c : B) (r s : ℝ) : Prop :=
  ∃ x y : B, ‖x - a‖ < r ∧ ‖y - b‖ < s ∧ x * y = c

def AtPair {B : Type*} [NonUnitalNormedRing B] (a b : B) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ c : B, ‖c - a * b‖ < δ → Factors a b c ε ε

def OpenMul (B : Type*) [NonUnitalNormedRing B] : Prop := ∀ a b : B, AtPair a b

def UniformMul (B : Type*) [NonUnitalNormedRing B] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ a b c : B, ‖c - a * b‖ < δ → Factors a b c ε ε

def Reversible (B : Type*) [Mul B] [Zero B] : Prop :=
  ∀ a b : B, a * b = 0 → b * a = 0

def DirectlyFinite (B : Type*) [Mul B] [One B] : Prop :=
  ∀ a b : B, a * b = 1 → b * a = 1

def Commutes (B : Type*) [Mul B] : Prop := ∀ a b : B, a * b = b * a

def SharpMul (B : Type*) [NonUnitalNormedRing B] : Prop :=
  ∀ a b c : B, ∀ r s : ℝ, 0 < r → 0 < s → ‖c - a * b‖ < r * s → Factors a b c r s

theorem UniformMul.openMul {B : Type*} [NonUnitalNormedRing B] (h : UniformMul B) :
    OpenMul B := by
  intro a b ε hε
  obtain ⟨δ, hδ, ht⟩ := h ε hε
  exact ⟨δ, hδ, ht a b⟩

theorem SharpMul.uniformMul {B : Type*} [NonUnitalNormedRing B] (h : SharpMul B) :
    UniformMul B := by
  intro ε hε
  exact ⟨ε * ε, mul_pos hε hε, fun a b c => h a b c ε ε hε hε⟩

end OpenMultiplication
