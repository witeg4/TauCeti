/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction
public import TauCeti.Geometry.Manifold.Complex.FormPowIntegral
import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.Continuity
import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.Linearity
import TauCeti.Geometry.Manifold.Complex.FormPowIntegral.Laplacian
import TauCeti.Geometry.Manifold.Complex.FormPowIntegral.Volume
import TauCeti.Geometry.Manifold.Complex.Laplacian.Kahler
import TauCeti.Geometry.Manifold.Complex.Laplacian.Kernel
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Basic

/-!
# The Kähler Poisson equation

The integral of a Kähler Laplacian vanishes against the volume of its own metric. For a smooth
right-hand side of integral zero, the Riemannian Poisson theorem
`TauCeti.Manifold.SobolevH1.exists_neg_laplaceBeltrami_eq` gives a smooth solution. The kernel
consists of constants, so the solution can be normalized against any reference top power of
nonzero total integral.

The augmented equation `Δ_κ u - b = f` separates the two roles of volume: the volume `κ^n`
fixes the constant `b`, and the reference volume fixes the additive constant in `u`.
This is the smooth Poisson problem for the linearization of the complex Monge–Ampère equation.

## References

* D. H. Phong, J. Song and J. Sturm, *Complex Monge–Ampère equations*, §2.2, for the use of
  the augmented equation in the continuity method.
-/

public section

open Bundle MeasureTheory Module
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.Compatible

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {κ κ₀ : SmoothTwoForm 𝓘(ℝ, E) X} {u v f : X → ℝ}

local notation "J" => SmoothAlmostComplexStructure.ofComplexManifold E X

variable [T2Space X] [CompactSpace X]

/-- The scalar in the augmented Kähler Poisson equation is minus the mean of the forcing
with respect to the metric of the operator. -/
theorem eq_neg_mean_of_complexLaplacian_sub_eq (hκ : κ.Compatible J) (hdκ : κ.IsClosed)
    (hκvol : formPowIntegral κ 1 ≠ 0) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u)
    {b : ℝ} (hb : ∀ x, complexLaplacian E κ u x - b = f x) :
    b = -(formPowIntegral κ f / formPowIntegral κ 1) := by
  rw [← funext hb, formPowIntegral_sub κ (hκ.continuous_complexLaplacian hu) continuous_const,
    hκ.formPowIntegral_complexLaplacian_eq_zero hdκ hu]
  have hc : formPowIntegral κ (fun _ ↦ b) = b * formPowIntegral κ 1 := by
    simpa only [Pi.one_apply, mul_one] using formPowIntegral_const_mul κ b 1
  rw [hc, zero_sub, neg_div, neg_neg, mul_div_cancel_right₀ _ hκvol]

variable [PreconnectedSpace X]

omit [T2Space X] in
/-- Two twice continuously differentiable functions with the same complex Laplacian and the same
integral against a fixed reference top power of nonzero volume coincide. -/
theorem eq_of_complexLaplacian_eq_of_formPowIntegral_eq (hκ : κ.Compatible J)
    (hκ₀vol : formPowIntegral κ₀ 1 ≠ 0) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 v) (hΔ : ∀ x, complexLaplacian E κ u x =
      complexLaplacian E κ v x) (hmean : formPowIntegral κ₀ u = formPowIntegral κ₀ v) : u = v := by
  obtain ⟨c, hc⟩ := hκ.exists_eq_const_of_complexLaplacian_eq_zero (u := u - v) (hu.sub hv)
    fun x ↦ by rw [hκ.complexLaplacian_sub (hu x) (hv x), hΔ x, sub_self]
  have hi := formPowIntegral_sub κ₀ hu.continuous hv.continuous
  rw [hmean, sub_self] at hi
  have hconst : formPowIntegral κ₀ (u - v) = 0 := hi
  rw [hc] at hconst
  have hzero : c * formPowIntegral κ₀ 1 = 0 := by
    simpa only [Pi.one_apply, mul_one, hconst] using (formPowIntegral_const_mul κ₀ c 1).symm
  have hc₀ := (mul_eq_zero.mp hzero).resolve_right hκ₀vol
  exact sub_eq_zero.mp (funext fun x ↦ (congrFun hc x).trans hc₀)

/-- Smooth mean-zero data admit a smooth mean-zero solution of the Kähler Poisson equation. -/
theorem exists_complexLaplacian_eq_of_formPowIntegral_eq_zero
    (hκ : κ.Compatible J) (hdκ : κ.IsClosed) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (hf₀ : formPowIntegral κ f = 0) :
    ∃ u : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ), ℝ⟯, formPowIntegral κ u = 0 ∧
      ∀ x, complexLaplacian E κ u x = f x := by
  let _ : RiemannianBundle (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hκ.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hκ.metric
  let _ : IsContinuousRiemannianBundle E (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have hn : ((finrank ℂ E).factorial : ℝ) ≠ 0 := by positivity
  rw [hκ.formPowIntegral_eq_factorial_mul_integral hf.continuous
    (HasCompactSupport.of_compactSpace _), mul_eq_zero] at hf₀
  have hfmean := hf₀.resolve_left hn
  have hscaled : ∫ x, (-2 : ℝ) * f x ∂riemannianVolume 𝓘(ℝ, E) X = 0 := by
    rw [integral_const_mul, hfmean, mul_zero]
  obtain ⟨w, hw₀, hw⟩ := Manifold.SobolevH1.exists_neg_laplaceBeltrami_eq
    (contMDiff_const.mul hf) hscaled
  refine ⟨w, ?_, fun x ↦ ?_⟩
  · rw [hκ.formPowIntegral_eq_factorial_mul_integral w.contMDiff.continuous
      (HasCompactSupport.of_compactSpace _), hw₀, mul_zero]
  · have h := hw x
    rw [← hκ.two_mul_complexLaplacian_eq_laplaceBeltrami_of_isClosed hdκ
      ((w.contMDiff.of_le (by simp)) x)] at h
    simp only [Pi.mul_apply] at h
    linarith

/-- The augmented Kähler Poisson equation with smooth data has a unique smooth solution and
scalar when the solution is normalized to have integral zero against a reference top power
of nonzero volume. Taking the reference form to be the operator's own form gives the usual
mean-zero normalization. -/
theorem existsUnique_complexLaplacian_sub_eq (hκ : κ.Compatible J) (hdκ : κ.IsClosed)
    (hκvol : formPowIntegral κ 1 ≠ 0) (hκ₀vol : formPowIntegral κ₀ 1 ≠ 0)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) :
    ∃! p : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ), ℝ⟯ × ℝ, formPowIntegral κ₀ p.1 = 0 ∧
      ∀ x, complexLaplacian E κ p.1 x - p.2 = f x := by
  let m := formPowIntegral κ f / formPowIntegral κ 1
  have hcenter (ρ : SmoothTwoForm 𝓘(ℝ, E) X) (hρ : formPowIntegral ρ 1 ≠ 0)
      {g : X → ℝ} (hg : Continuous g) :
      formPowIntegral ρ (fun x ↦ g x - formPowIntegral ρ g / formPowIntegral ρ 1) = 0 := by
    rw [formPowIntegral_sub ρ hg continuous_const]
    have hc (a : ℝ) : formPowIntegral ρ (fun _ ↦ a) = a * formPowIntegral ρ 1 := by
      simpa only [Pi.one_apply, mul_one] using formPowIntegral_const_mul ρ a 1
    rw [hc, div_mul_cancel₀ _ hρ, sub_self]
  obtain ⟨w, -, hw⟩ := hκ.exists_complexLaplacian_eq_of_formPowIntegral_eq_zero hdκ
    (hf.sub (contMDiff_const (c := m))) (hcenter κ hκvol hf.continuous)
  let a := formPowIntegral κ₀ w / formPowIntegral κ₀ 1
  let z : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ), ℝ⟯ := ⟨fun x ↦ w x - a, w.contMDiff.sub contMDiff_const⟩
  have hw₂ := w.contMDiff.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hz₂ := z.contMDiff.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hz₀ : formPowIntegral κ₀ z = 0 := hcenter κ₀ hκ₀vol w.contMDiff.continuous
  have hz (x : X) : complexLaplacian E κ z x - (-m) = f x := by
    have hsub : complexLaplacian E κ z x =
        complexLaplacian E κ w x - complexLaplacian E κ (fun _ ↦ a) x :=
      hκ.complexLaplacian_sub (hw₂ x) contMDiffAt_const
    rw [hsub, complexLaplacian_const, sub_zero, hw x]
    ring
  refine ⟨(z, -m), ⟨hz₀, hz⟩, ?_⟩
  rintro ⟨y, b⟩ ⟨hy₀, hy⟩
  have hy₂ := y.contMDiff.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hb : b = -m := hκ.eq_neg_mean_of_complexLaplacian_sub_eq hdκ hκvol hy₂ hy
  refine Prod.ext (DFunLike.coe_injective ?_) hb
  refine hκ.eq_of_complexLaplacian_eq_of_formPowIntegral_eq hκ₀vol hy₂ hz₂ ?_ (hy₀.trans hz₀.symm)
  intro x
  have h := hy x
  rw [hb] at h
  linarith [hz x]

end TauCeti.SmoothTwoForm.Compatible
