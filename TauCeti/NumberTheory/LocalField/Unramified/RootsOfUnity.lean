/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Completion
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.NumberTheory.LocalField.RootsOfUnity.AlgebraicClosure
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.Topology.Algebra.Valued.RootsOfUnity

/-!
# Reduction of prime-to-residue-characteristic roots of unity

Every root of unity in the algebraic closure whose order is prime to the residue characteristic
lies in the maximal unramified extension. Reduction identifies these roots with the roots of
unity of the same order in the residue field of that extension.
-/

public section

noncomputable section

open ValuativeRel IsLocalRing

namespace TauCeti.MaxUnramifiedCompletion

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The integer ring of the maximal unramified extension is integral over the base integer ring. -/
theorem isIntegral_integerRing_unramified : Algebra.IsIntegral 𝒪[K] 𝒪[Unramified K] :=
  (integerRingEquivIntegralClosure K (Unramified K)).isIntegral_iff.mpr inferInstance

/-- The integer ring of the maximal unramified extension is Henselian. -/
instance henselianLocalRing_integerRing_unramified : HenselianLocalRing 𝒪[Unramified K] :=
  letI := isIntegral_integerRing_unramified (K := K)
  HenselianLocalRing.of_isIntegral 𝒪[K] 𝒪[Unramified K]

private theorem isUnit_natCast_unramified {m : ℕ} (hm : m.Coprime (ringChar 𝓀[K])) :
    IsUnit (m : 𝒪[Unramified K]) := by
  have hu := (isUnit_natCast_iff_not_dvd (R := 𝒪[K])).2
    ((CharP.prime_ringChar 𝓀[K]).coprime_iff_not_dvd.1 hm.symm)
  simpa only [map_natCast] using hu.map (algebraMap 𝒪[K] 𝒪[Unramified K])

private theorem primitiveRoots_nonempty_unramified {m : ℕ} [NeZero m]
    (hm : m.Coprime (ringChar 𝓀[K])) : (primitiveRoots m (Unramified K)).Nonempty := by
  have := hasEnoughRootsOfUnity_algebraicClosure_of_coprime_ringChar K hm
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) m
  have hmem := mem_maximalUnramifiedExtension_of_pow_eq_one
    (K := K) ((CharP.prime_ringChar 𝓀[K]).coprime_iff_not_dvd.1 hm.symm) hz.pow_eq_one
  let ζ : Unramified K := ⟨z, hmem⟩
  refine ⟨ζ, (mem_primitiveRoots (NeZero.pos m)).2 ?_⟩
  exact IsPrimitiveRoot.of_map_of_injective (f := algebraMap (Unramified K) (AlgebraicClosure K))
    hz (algebraMap (Unramified K) (AlgebraicClosure K)).injective

/-- The inclusion of the maximal unramified extension identifies its roots of unity of
prime-to-residue-characteristic order with those in the algebraic closure. -/
def rootsOfUnityEquivAlgebraicClosure {m : ℕ} (hm : m.Coprime (ringChar 𝓀[K])) :
    rootsOfUnity m (Unramified K) ≃* rootsOfUnity m (AlgebraicClosure K) :=
  have : NeZero m := ⟨ne_zero_of_coprime_ringChar hm⟩
  rootsOfUnityEquivOfPrimitiveRoots (algebraMap (Unramified K) (AlgebraicClosure K)).injective
    (primitiveRoots_nonempty_unramified hm)

/-- The inverse equivalence sends a root of unity to the same element in the maximal
unramified extension. -/
@[simp] theorem coe_rootsOfUnityEquivAlgebraicClosure_symm_apply {m : ℕ}
    (hm : m.Coprime (ringChar 𝓀[K])) (ζ : rootsOfUnity m (AlgebraicClosure K)) :
    ((((rootsOfUnityEquivAlgebraicClosure hm).symm ζ : (Unramified K)ˣ) :
      Unramified K) : AlgebraicClosure K) = ((ζ : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) := by
  have : NeZero m := ⟨ne_zero_of_coprime_ringChar hm⟩
  rw [← IntermediateField.algebraMap_apply]
  exact rootsOfUnityEquivOfPrimitiveRoots_symm_apply
    (algebraMap (Unramified K) (AlgebraicClosure K)).injective
    (primitiveRoots_nonempty_unramified hm) ζ

/-- The valued structure uses the valuation of the existing valuative relation, so the two
integer rings coincide. -/
local instance : Valued (Unramified K) (ValueGroupWithZero (Unramified K)) :=
  Valued.mk' (valuation (Unramified K))

local instance : HenselianLocalRing (Valued.integer (Unramified K)) :=
  henselianLocalRing_integerRing_unramified

/-- Prime-to-residue-characteristic roots of unity in the algebraic closure reduce
isomorphically to roots of unity in the residue field of the maximal unramified extension. -/
def rootsOfUnityReduction {m : ℕ} (hm : m.Coprime (ringChar 𝓀[K])) :
    rootsOfUnity m (AlgebraicClosure K) ≃* rootsOfUnity m 𝓀[Unramified K] :=
  (rootsOfUnityEquivAlgebraicClosure hm).symm.trans
    (Valued.rootsOfUnityResidueEquiv (isUnit_natCast_unramified hm))

/-- Reduction of a root of unity is the residue of any integer of the maximal unramified
extension with that image in the algebraic closure. -/
theorem coe_rootsOfUnityReduction_apply_of_algebraMap_eq {m : ℕ}
    (hm : m.Coprime (ringChar 𝓀[K])) (ζ : rootsOfUnity m (AlgebraicClosure K))
    {z : 𝒪[Unramified K]}
    (hz : algebraMap (Unramified K) (AlgebraicClosure K) (z : Unramified K) =
      ((ζ : (AlgebraicClosure K)ˣ) : AlgebraicClosure K)) :
    ((rootsOfUnityReduction hm ζ : 𝓀[Unramified K]ˣ) : 𝓀[Unramified K]) =
      residue 𝒪[Unramified K] z := by
  unfold rootsOfUnityReduction
  rw [MulEquiv.trans_apply]
  apply Valued.coe_rootsOfUnityResidueEquiv_apply_of_coe_eq
  exact (algebraMap (Unramified K) (AlgebraicClosure K)).injective
    (hz.trans (coe_rootsOfUnityEquivAlgebraicClosure_symm_apply hm ζ).symm)

/-- Reduction evaluates as the residue of the integral representative of a root of unity. -/
theorem coe_rootsOfUnityReduction_apply {m : ℕ} [NeZero m] (hm : m.Coprime (ringChar 𝓀[K]))
    (ζ : rootsOfUnity m (AlgebraicClosure K)) :
    ((rootsOfUnityReduction hm ζ : 𝓀[Unramified K]ˣ) : 𝓀[Unramified K]) =
      residue 𝒪[Unramified K]
        ((rootsOfUnityMulEquiv 𝒪[Unramified K] (Unramified K) m).symm
          ((rootsOfUnityEquivAlgebraicClosure hm).symm ζ) : 𝒪[Unramified K]ˣ) := by
  unfold rootsOfUnityReduction
  rw [MulEquiv.trans_apply, Valued.coe_rootsOfUnityResidueEquiv_apply]
  -- The local valued structure uses the valuation of the existing valuative relation.
  rfl

end TauCeti.MaxUnramifiedCompletion
