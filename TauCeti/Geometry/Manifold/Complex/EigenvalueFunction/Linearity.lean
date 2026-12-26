/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction

/-!
# Subtraction for the complex Laplacian

The complex Laplacian is linear in the potential because it is the trace of the Levi form.
In particular, the difference of two potentials with the same complex Laplacian is harmonic
for that Hermitian metric.
-/

public section

open Module
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.Compatible

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {κ : SmoothTwoForm 𝓘(ℝ, E) X} {u v : X → ℝ} {x : X}

/-- The complex Laplacian respects subtraction where both potentials are twice continuously
differentiable. -/
theorem complexLaplacian_sub
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u x) (hv : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 v x) :
    complexLaplacian E κ (u - v) x = complexLaplacian E κ u x - complexLaplacian E κ v x := by
  obtain ⟨b, hb⟩ :=
    (isRelEigenvalueVector_def _ _ _).1 ((hκ.isRelEigenvalueVector_self_iff x).2 rfl)
  have ho (i j : Fin (finrank ℂ E)) :
      twoFormHermitianForm E κ.val x (b i) (b j) = if i = j then 1 else 0 := (hb i j).1
  have huv : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (u - v) x := hu.sub hv
  rw [hκ.complexLaplacian_eq_two_mul_sum huv b ho,
    hκ.complexLaplacian_eq_two_mul_sum hu b ho, hκ.complexLaplacian_eq_two_mul_sum hv b ho]
  have hn : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (-v) x := hv.neg
  rw [sub_eq_add_neg u v, manifoldLeviForm_add hu hn, manifoldLeviForm_neg]
  simp only [LinearMap.add_apply, LinearMap.neg_apply, Complex.add_re, Complex.neg_re,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

end TauCeti.SmoothTwoForm.Compatible
