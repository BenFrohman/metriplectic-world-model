/-
Copyright (c) 2027 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# MetriplecticWorldModel.PoincareGradient

Poincaré lemma for vector fields on convex subsets of a real Hilbert space, stated in terms of
`HasGradientWithinAt`, `HasGradientAt`, and `gradient`.

If `F : E → E` is differentiable on a convex subset `s` of a real Hilbert space `E` and its
Fréchet derivative is symmetric with respect to the inner product on `tangentConeAt ℝ s a`
(i.e. `⟪dF a x, y⟫_ℝ = ⟪x, dF a y⟫_ℝ`), then the line integral
`b ↦ ∫ᶜ x in Path.segment a b, innerSL ℝ (F x)` is a scalar potential for `F` on `s`.
In particular, on a convex open set `s`, `∃ φ : E → ℝ, ∀ a ∈ s, HasGradientAt φ (F a) a`.

This is a Mathlib-style corollary of
`Convex.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric` and
`Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`.
-/

open scoped RealInnerProductSpace Gradient
open InnerProductSpace MeasureTheory Set

namespace Convex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : E → E} {dF : E → E →L[ℝ] E} {s : Set E} {a b : E}

private lemma toDual_eq_innerSL (x : E) :
    InnerProductSpace.toDual ℝ E x = innerSL ℝ x := by
  ext y
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- If `F : E → E` has a symmetric Fréchet derivative `dF` on a convex set `s` in a real
Hilbert space `E`, then the segment curve integral `b ↦ ∫ᶜ x in Path.segment a b, innerSL ℝ (F x)`
has gradient `F b` within `s` at every `b ∈ s`. -/
theorem hasGradientWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    (hs : Convex ℝ s)
    (hF : ∀ x ∈ s, HasFDerivWithinAt F (dF x) s x)
    (hdF : ∀ a ∈ s, ∀ x ∈ tangentConeAt ℝ s a, ∀ y ∈ tangentConeAt ℝ s a,
      ⟪dF a x, y⟫_ℝ = ⟪x, dF a y⟫_ℝ)
    (ha : a ∈ s) (hb : b ∈ s) :
    HasGradientWithinAt (fun b ↦ ∫ᶜ x in Path.segment a b, innerSL ℝ (F x)) (F b) s b := by
  rw [hasGradientWithinAt_iff_hasFDerivWithinAt, toDual_eq_innerSL]
  refine hs.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    (ω := fun x ↦ innerSL ℝ (F x))
    (dω := fun x ↦ (innerSL ℝ : E →L[ℝ] StrongDual ℝ E).comp (dF x))
    (fun x hx ↦ (innerSL ℝ : E →L[ℝ] StrongDual ℝ E).hasFDerivAt.comp_hasFDerivWithinAt x (hF x hx))
    ?_ ha hb
  intro c hc x hx y hy
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [hdF c hc x hx y hy, real_inner_comm]

/-- If `F : E → E` has a symmetric Fréchet derivative on a convex set `s` in a real Hilbert
space `E`, then `F` admits a scalar potential on `s` (stated with `HasGradientWithinAt`). -/
theorem exists_forall_hasGradientWithinAt_of_hasFDerivWithinAt_symmetric
    (hs : Convex ℝ s)
    (hF : ∀ x ∈ s, HasFDerivWithinAt F (dF x) s x)
    (hdF : ∀ a ∈ s, ∀ x ∈ tangentConeAt ℝ s a, ∀ y ∈ tangentConeAt ℝ s a,
      ⟪dF a x, y⟫_ℝ = ⟪x, dF a y⟫_ℝ) :
    ∃ φ : E → ℝ, ∀ a ∈ s, HasGradientWithinAt φ (F a) s a := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, by simp⟩
  · exact ⟨fun b ↦ ∫ᶜ x in Path.segment a b, innerSL ℝ (F x), fun b hb ↦
      hs.hasGradientWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric hF hdF ha hb⟩

/-- If `F : E → E` is differentiable on a convex set `s` in a real Hilbert space `E` with
symmetric `fderivWithin`, then `F` admits a scalar potential on `s`. -/
theorem exists_forall_hasGradientWithinAt_of_fderivWithin_symmetric
    (hs : Convex ℝ s) (hF : DifferentiableOn ℝ F s)
    (hdF : ∀ a ∈ s, ∀ x ∈ tangentConeAt ℝ s a, ∀ y ∈ tangentConeAt ℝ s a,
      ⟪fderivWithin ℝ F s a x, y⟫_ℝ = ⟪x, fderivWithin ℝ F s a y⟫_ℝ) :
    ∃ φ : E → ℝ, ∀ a ∈ s, HasGradientWithinAt φ (F a) s a :=
  hs.exists_forall_hasGradientWithinAt_of_hasFDerivWithinAt_symmetric
    (fun a ha ↦ (hF a ha).hasFDerivWithinAt) hdF

/-- If `F : E → E` is differentiable on a convex open set `s` in a real Hilbert space `E`
with symmetric Fréchet derivative `⟪fderiv ℝ F a x, y⟫_ℝ = ⟪x, fderiv ℝ F a y⟫_ℝ`, then `F`
is the gradient of a scalar potential on `s`. -/
theorem exists_forall_hasGradientAt_of_fderiv_symmetric
    (hs : Convex ℝ s) (hso : IsOpen s) (hF : DifferentiableOn ℝ F s)
    (hdF : ∀ a ∈ s, ∀ x y, ⟪fderiv ℝ F a x, y⟫_ℝ = ⟪x, fderiv ℝ F a y⟫_ℝ) :
    ∃ φ : E → ℝ, ∀ a ∈ s, HasGradientAt φ (F a) a := by
  obtain ⟨φ, hφ⟩ := hs.exists_forall_hasGradientWithinAt_of_fderivWithin_symmetric hF fun a ha x _ y _ ↦ by
    rw [fderivWithin_eq_fderiv (hso.uniqueDiffOn a ha) (hF.differentiableAt (hso.mem_nhds ha))]
    exact hdF a ha x y
  refine ⟨φ, fun a ha ↦ ?_⟩
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hφ a ha).hasFDerivWithinAt.hasFDerivAt (hso.mem_nhds ha)

/-- Corollary of `exists_forall_hasGradientAt_of_fderiv_symmetric` stated in terms of
`gradient`. -/
theorem exists_forall_gradient_eq_of_fderiv_symmetric
    (hs : Convex ℝ s) (hso : IsOpen s) (hF : DifferentiableOn ℝ F s)
    (hdF : ∀ a ∈ s, ∀ x y, ⟪fderiv ℝ F a x, y⟫_ℝ = ⟪x, fderiv ℝ F a y⟫_ℝ) :
    ∃ φ : E → ℝ, ∀ a ∈ s, gradient φ a = F a := by
  obtain ⟨φ, hφ⟩ := hs.exists_forall_hasGradientAt_of_fderiv_symmetric hso hF hdF
  exact ⟨φ, fun a ha ↦ (hφ a ha).gradient⟩

end Convex
