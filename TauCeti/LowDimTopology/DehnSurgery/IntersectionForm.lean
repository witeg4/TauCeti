/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Orientation
public import TauCeti.Algebra.Category.ModuleCat.End
public import TauCeti.AlgebraicTopology.Singular.Torus.TopExterior
public import TauCeti.LowDimTopology.DehnSurgery.Distance

/-!
# The intersection form of a boundary torus

An orientation of a torus gives a generator of its integral second homology. We specify that
generator by the linear equivalence taking it to one. The intersection number of two classes in
first homology is the coefficient of their exterior product with respect to that generator.

Transport through the top exterior power identification gives an orientation of the first
homology lattice, so the existing lattice intersection form and slope distance apply. Under a
map of tori the pairing scales by the coefficient of the image of the fundamental class.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Module

namespace TauCeti.BoundaryTorus

variable (T : BoundaryTorus)

/-- The second integral singular homology of a boundary torus. -/
abbrev secondHomology : Type :=
  ((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of T.carrier)

/-- The orientation of the first homology lattice induced by the generator sent to one by
the top homology coordinate equivalence. -/
def firstHomologyOrientation (o : T.secondHomology ≃ₗ[ℤ] ℤ) :
    Orientation ℤ T.firstHomology (Fin 2) :=
  exteriorPower.volOrientation ((torusTopExteriorEquiv T.parametrization).trans o)

variable {T} in
/-- The first homology of a boundary torus has a basis indexed by two coordinates. -/
theorem nonempty_firstHomology_basis : Nonempty (Basis (Fin 2) ℤ T.firstHomology) := by
  obtain ⟨e⟩ := T.parametrization
  let F := (singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)
  exact ⟨.ofEquivFun ((F.mapIso (TopCat.isoOfHomeo e)).toLinearEquiv.trans
    (torusFirstHomologyEquiv (fun _ ↦ 1) (fun _ ↦ one_ne_zero)))⟩

/-- The intersection form on first homology for the orientation with fundamental class
given by the inverse image of one. -/
def intersectionForm (o : T.secondHomology ≃ₗ[ℤ] ℤ) :
    LinearMap.BilinForm ℤ T.firstHomology :=
  (T.firstHomologyOrientation o).intersectionForm

/-- The form is the rank-two lattice intersection form in the induced orientation. -/
theorem intersectionForm_def (o : T.secondHomology ≃ₗ[ℤ] ℤ) :
    T.intersectionForm o = (T.firstHomologyOrientation o).intersectionForm := (rfl)

/-- The intersection number is the coordinate of the wedge of the two classes in second
homology, measured against the chosen fundamental class. -/
theorem intersectionForm_apply (o : T.secondHomology ≃ₗ[ℤ] ℤ) (a b : T.firstHomology) :
    T.intersectionForm o a b =
      o (torusTopExteriorEquiv T.parametrization (exteriorPower.ιMulti ℤ 2 ![a, b])) := by
  let vol := (torusTopExteriorEquiv T.parametrization).trans o
  let f := exteriorPower.alternatingMapLinearEquiv.symm vol.toLinearMap
  obtain ⟨e, he⟩ := (T.firstHomologyOrientation o).exists_basis_orientation_eq
    T.nonempty_firstHomology_basis
  have hf : f e = vol (exteriorPower.ιMulti ℤ 2 e) :=
    exteriorPower.alternatingMapLinearEquiv_symm_apply _ _
  obtain ⟨k, hk⟩ := e.exists_smul_ιMulti_eq (vol.symm 1)
  have hk' : f e * k = 1 := by
    have h := congrArg vol hk
    rw [map_smul, LinearEquiv.apply_symm_apply] at h
    simpa only [hf, mul_comm, smul_eq_mul] using h
  have hpos : 0 < f e := by
    -- The chosen basis and the volume form represent the same ray of alternating forms.
    have hray : SameRay ℤ (e.det) f := (ray_eq_iff _ _).mp he
    rw [f.eq_smul_basis_det e,
      sameRay_smul_right_iff_of_ne e.det_ne_zero (by intro h; simp [h] at hk')] at hray
    exact hray
  have hfe : f e = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hk' with h | h <;> omega
  rw [intersectionForm_def, (T.firstHomologyOrientation o).intersectionForm_apply_eq_det he]
  have hdet : f = e.det := by simpa only [hfe, one_smul] using f.eq_smul_basis_det e
  rw [← hdet]
  exact exteriorPower.alternatingMapLinearEquiv_symm_apply _ _

/-- Reversing the orientation negates the intersection form. -/
@[simp]
theorem intersectionForm_trans_neg (o : T.secondHomology ≃ₗ[ℤ] ℤ) :
    T.intersectionForm (o.trans (.neg ℤ)) = -T.intersectionForm o := by
  ext a b
  simp [intersectionForm_apply]

/-- The intersection form is alternating. -/
theorem isAlt_intersectionForm (o : T.secondHomology ≃ₗ[ℤ] ℤ) :
    (T.intersectionForm o).IsAlt := by
  rw [intersectionForm_def]
  exact (T.firstHomologyOrientation o).isAlt_intersectionForm

/-- The intersection form gives a perfect pairing on first homology. -/
theorem bijective_intersectionForm (o : T.secondHomology ≃ₗ[ℤ] ℤ) :
    Function.Bijective (T.intersectionForm o) := by
  obtain ⟨b⟩ := T.nonempty_firstHomology_basis
  let : Module.Free ℤ T.firstHomology := .of_basis b
  rw [intersectionForm_def]
  exact (T.firstHomologyOrientation o).bijective_intersectionForm (by
    simp [Module.finrank_eq_card_basis b])

/-- In a basis with positive orientation, the intersection form is the determinant in
the coordinates of that basis. -/
theorem intersectionForm_apply_of_orientation_eq (o : T.secondHomology ≃ₗ[ℤ] ℤ)
    {e : Basis (Fin 2) ℤ T.firstHomology}
    (he : e.orientation = T.firstHomologyOrientation o)
    (a b : T.firstHomology) :
    T.intersectionForm o a b = e.repr a 0 * e.repr b 1 - e.repr a 1 * e.repr b 0 := by
  rw [intersectionForm_def, Orientation.intersectionForm_apply_of_orientation_eq _ he]

/-- The distance between slopes is the absolute intersection number of their representatives. -/
theorem distance_mk_mk (o : T.secondHomology ≃ₗ[ℤ] ℤ) {a b : T.firstHomology}
    (ha : IsPrimitive a) (hb : IsPrimitive b) :
    (Slope.mk a ha).distance (Slope.mk b hb) = (T.intersectionForm o a b).natAbs := by
  rw [intersectionForm_def, (T.firstHomologyOrientation o).slope_distance_mk_mk]

variable {U : BoundaryTorus}

open ContinuousMap (singularHomologyMap)

/-- A continuous map multiplies the intersection form by its degree, the signed coefficient
of the image of the fundamental class in the target orientation. -/
theorem intersectionForm_singularHomologyMap (o : T.secondHomology ≃ₗ[ℤ] ℤ)
    (o' : U.secondHomology ≃ₗ[ℤ] ℤ) (f : C(T.carrier, U.carrier)) (a b : T.firstHomology) :
    U.intersectionForm o' (singularHomologyMap ℤ 1 f a) (singularHomologyMap ℤ 1 f b) =
      o' (singularHomologyMap ℤ 2 f (o.symm 1)) * T.intersectionForm o a b := by
  let w := torusTopExteriorEquiv T.parametrization (exteriorPower.ιMulti ℤ 2 ![a, b])
  have hw : w = o w • o.symm 1 := o.injective (by simp)
  have h := torusTopExteriorEquiv_natural T.parametrization U.parametrization
    (TopCat.ofHom f) (exteriorPower.ιMulti ℤ 2 ![a, b])
  let f₁ := (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
    (TopCat.ofHom f)).hom
  have hv : (f₁ ∘ ![a, b]) = ![f₁ a, f₁ b] := by
    funext i
    fin_cases i <;> rfl
  rw [exteriorPower.map_apply_ιMulti, hv] at h
  calc
    _ = o' (torusTopExteriorEquiv U.parametrization (exteriorPower.ιMulti ℤ 2 ![f₁ a, f₁ b])) :=
      U.intersectionForm_apply o' _ _
    _ = o' (singularHomologyMap ℤ 2 f w) := congrArg o' h
    _ = _ := by
      let g : T.secondHomology →ₗ[ℤ] ℤ := o'.toLinearMap.comp (singularHomologyMap ℤ 2 f)
      have hg : g w = o w * g (o.symm 1) := by
        calc
          g w = g (o w • o.symm 1) := congrArg g hw
          _ = o w * g (o.symm 1) := map_zsmul g _ _
      rw [T.intersectionForm_apply]
      exact hg.trans (mul_comm _ _)

/-- The determinant of the map on first homology in positive bases is the degree, even
when the source and target are different tori. -/
theorem det_toMatrix_singularHomologyMap (o : T.secondHomology ≃ₗ[ℤ] ℤ)
    (o' : U.secondHomology ≃ₗ[ℤ] ℤ) (f : C(T.carrier, U.carrier))
    {e : Basis (Fin 2) ℤ T.firstHomology} {e' : Basis (Fin 2) ℤ U.firstHomology}
    (he : e.orientation = T.firstHomologyOrientation o)
    (he' : e'.orientation = U.firstHomologyOrientation o') :
    (LinearMap.toMatrix e e' (singularHomologyMap ℤ 1 f)).det =
      o' (singularHomologyMap ℤ 2 f (o.symm 1)) := by
  let g : T.firstHomology →ₗ[ℤ] U.firstHomology := singularHomologyMap ℤ 1 f
  have hm : LinearMap.toMatrix e e' g = e'.toMatrix ![g (e 0), g (e 1)] := by
    ext i j
    fin_cases j <;> simp [LinearMap.toMatrix_apply, Basis.toMatrix_apply]
  have h := T.intersectionForm_singularHomologyMap o o' f (e 0) (e 1)
  rw [T.intersectionForm_def, (T.firstHomologyOrientation o).intersectionForm_basis he,
    mul_one] at h
  calc
    _ = e'.det ![g (e 0), g (e 1)] :=
      (congrArg Matrix.det hm).trans (e'.det_apply _).symm
    _ = U.intersectionForm o' (g (e 0)) (g (e 1)) := by
      rw [U.intersectionForm_def, (U.firstHomologyOrientation o').intersectionForm_apply_eq_det he']
    _ = _ := h

/-- A homeomorphism of boundary tori has degree a unit of the integers, hence either one or
minus one in any chosen orientations. -/
theorem isUnit_singularHomologyMap_fundamentalClass (o : T.secondHomology ≃ₗ[ℤ] ℤ)
    (o' : U.secondHomology ≃ₗ[ℤ] ℤ) (f : T.carrier ≃ₜ U.carrier) :
    IsUnit (o' (singularHomologyMap ℤ 2 f.toContinuousMap (o.symm 1))) := by
  let F := (singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  let e : ℤ ≃ₗ[ℤ] ℤ :=
    (o.symm.trans (F.mapIso (TopCat.isoOfHomeo f)).toLinearEquiv).trans o'
  have he := ModuleCat.isUnit_apply_one_of_isIso e.toModuleIso.hom
  exact he

end TauCeti.BoundaryTorus
