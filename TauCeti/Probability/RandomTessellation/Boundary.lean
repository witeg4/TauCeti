/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomTessellation.Basic
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Fell.Basic

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Probability.RandomClosedSet.Operations

/-!
# The boundary of a random tessellation

The union of the cell frontiers of a locally finite tessellation is closed. It can be recovered
measurably from the cell counting measure: it hits an open set exactly when a positive number
of cells have a frontier hitting that open set. Translation of the cell measure translates the
boundary, so stationarity of a random tessellation gives a stationary random closed boundary.
For a tessellation of a finite-dimensional real normed space this boundary has Haar measure zero.

The cell and face process conventions follow R. Schneider and W. Weil,
*Stochastic and Integral Geometry*, Springer, 2008, Chapter 10, pp. 446–449.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Module

namespace TauCeti

attribute [local instance] compactsMeasurableSpace fellMeasurableSpace

section ClosedBoundary

variable {E : Type*} [TopologicalSpace E]

private def closedCellFrontier (K : NonemptyCompacts E) : Closeds E :=
  ⟨frontier (K : Set E), isClosed_frontier⟩

/-- The closed boundary encoded by a measure on compact cells. Take the closure of the union
of the closed sets in the Fell support of the image measure under the frontier map. -/
def cellMeasureBoundary (μ : Measure (NonemptyCompacts E)) : Closeds E :=
  letI : TopologicalSpace (Closeds E) := fellTopology E
  Closeds.closure (⋃ F ∈ (μ.map closedCellFrontier).support, (F : Set E))

/-- The boundary encoded by a cell measure hits an open set exactly when the cells with
frontiers hitting that set have positive measure. -/
theorem cellMeasureBoundary_inter_nonempty_iff [T2Space E] [LocallyCompactSpace E]
    [SecondCountableTopology E] (μ : Measure (NonemptyCompacts E)) {U : Set E}
    (hU : IsOpen U) :
    ((cellMeasureBoundary μ : Set E) ∩ U).Nonempty ↔
      0 < μ {K | (frontier (K : Set E) ∩ U).Nonempty} := by
  let : TopologicalSpace (Closeds E) := fellTopology E
  let : SecondCountableTopology (Closeds E) := secondCountableTopology_fell
  let ν := μ.map closedCellFrontier
  let H : Set (Closeds E) := {F | ((F : Set E) ∩ U).Nonempty}
  have hH : IsOpen H := isOpen_fell_setOf_inter_nonempty hU
  have hmap : ν H = μ {K | (frontier (K : Set E) ∩ U).Nonempty} :=
    Measure.map_apply measurable_fell_nonemptyCompacts_frontier
      (measurableSet_fell_setOf_inter_nonempty hU)
  rw [← hmap, cellMeasureBoundary, Closeds.coe_closure, closure_inter_open_nonempty_iff hU]
  simp only [iUnion_inter, nonempty_iUnion]
  constructor
  · rintro ⟨F, hF, hhit⟩
    exact (Measure.mem_support_iff_forall F).1 hF H (hH.mem_nhds hhit)
  · intro h
    obtain ⟨F, hhit, hF⟩ := Measure.nonempty_inter_support_of_pos h
    exact ⟨F, hF, hhit⟩

/-- A point belongs to the boundary encoded by a cell measure if and only if every open
neighbourhood of it meets the frontiers of a positive measure of cells. -/
theorem mem_cellMeasureBoundary_iff [T2Space E] [LocallyCompactSpace E]
    [SecondCountableTopology E] (μ : Measure (NonemptyCompacts E)) {x : E} :
    x ∈ cellMeasureBoundary μ ↔
      ∀ U, IsOpen U → x ∈ U → 0 < μ {K | (frontier (K : Set E) ∩ U).Nonempty} := by
  change x ∈ (cellMeasureBoundary μ : Set E) ↔ _
  rw [← (cellMeasureBoundary μ).isClosed.closure_eq, mem_closure_iff]
  exact forall_congr' fun U ↦ forall_congr' fun hU ↦ forall_congr' fun _ ↦ by
    rw [inter_comm, cellMeasureBoundary_inter_nonempty_iff _ hU]

/-- The boundary is measurable from cell measures to closed sets with the Fell σ-algebra. -/
theorem measurable_cellMeasureBoundary [T2Space E] [LocallyCompactSpace E]
    [SecondCountableTopology E] : Measurable (cellMeasureBoundary (E := E)) := by
  refine measurable_fell_of_inter_nonempty fun U hU ↦ ?_
  simp_rw [cellMeasureBoundary_inter_nonempty_iff _ hU]
  exact measurableSet_lt measurable_const
    (Measure.measurable_coe (measurableSet_nonemptyCompacts_frontier_inter_nonempty hU))

/-- For a locally finite family of cells the boundary encoded by the cell counting measure
is the union of the cell frontiers. -/
theorem coe_cellMeasureBoundary_count_restrict [T2Space E] [LocallyCompactSpace E]
    [SecondCountableTopology E] {T : Set (NonemptyCompacts E)}
    (hT : LocallyFinite fun K : T ↦ ((K : NonemptyCompacts E) : Set E)) :
    (cellMeasureBoundary (Measure.count.restrict T) : Set E) =
      ⋃ K ∈ T, frontier (K : Set E) := by
  have hclosed : IsClosed (⋃ K ∈ T, frontier (K : Set E)) := by
    rw [← iUnion_subtype (s := fun K : T ↦ frontier ((K : NonemptyCompacts E) : Set E))]
    exact (hT.subset fun K ↦ K.val.isCompact.isClosed.frontier_subset).isClosed_iUnion
      fun _ ↦ isClosed_frontier
  have hhit (U : Set E) (hU : IsOpen U) :
      ((cellMeasureBoundary (Measure.count.restrict T) : Set E) ∩ U).Nonempty ↔
        ((⋃ K ∈ T, frontier (K : Set E)) ∩ U).Nonempty := by
    rw [cellMeasureBoundary_inter_nonempty_iff _ hU,
      Measure.restrict_apply (measurableSet_nonemptyCompacts_frontier_inter_nonempty hU),
      pos_iff_ne_zero, Measure.count_ne_zero_iff]
    simp only [iUnion_inter, Set.Nonempty, mem_inter_iff, mem_ofPred_eq]
    aesop
  exact (cellMeasureBoundary (Measure.count.restrict T)).isClosed.eq_of_inter_nonempty_iff
    hclosed hhit

end ClosedBoundary

section Translation

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

/-- Translating the cell measure translates the closed boundary by the same vector. -/
theorem cellMeasureBoundary_map_shift (μ : Measure (NonemptyCompacts E)) (x : E) :
    cellMeasureBoundary (μ.map fun K ↦ NonemptyCompacts.shift (x, K)) =
      (cellMeasureBoundary μ).preimage (Homeomorph.addRight x).symm.continuous := by
  let e : E ≃ₜ E := Homeomorph.addRight x
  have hhit (U : Set E) (hU : IsOpen U) :
      ((cellMeasureBoundary (μ.map fun K ↦ NonemptyCompacts.shift (x, K)) : Set E) ∩
        U).Nonempty ↔
        ((e '' (cellMeasureBoundary μ : Set E)) ∩ U).Nonempty := by
    rw [← image_inter_preimage, image_nonempty, cellMeasureBoundary_inter_nonempty_iff _ hU,
      cellMeasureBoundary_inter_nonempty_iff _ (hU.preimage e.continuous),
      Measure.map_apply (NonemptyCompacts.measurable_shift_left x)
        (measurableSet_nonemptyCompacts_frontier_inter_nonempty hU)]
    suffices (fun K ↦ NonemptyCompacts.shift (x, K)) ⁻¹'
        {K | (frontier (K : Set E) ∩ U).Nonempty} =
        {K : NonemptyCompacts E | (frontier (K : Set E) ∩ e ⁻¹' U).Nonempty} by rw [this]
    ext K
    have hshift : (NonemptyCompacts.shift (x, K) : Set E) = e '' (K : Set E) := by
      simp only [e, NonemptyCompacts.coe_shift, Homeomorph.coe_addRight]
    rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, hshift, ← e.image_frontier,
      ← image_inter_preimage, image_nonempty]
  apply Closeds.ext
  rw [Closeds.coe_preimage, e.preimage_symm]
  exact IsClosed.eq_of_inter_nonempty_iff
    (cellMeasureBoundary (μ.map fun K ↦ NonemptyCompacts.shift (x, K))).isClosed
    (e.isClosedMap _ (cellMeasureBoundary μ).isClosed) hhit

end Translation

section Random

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The closed boundary of a configuration, formed from its top-dimensional face measure.
On tessellations this is the union of the cell frontiers. -/
def tessellationBoundary (T : Set (NonemptyCompacts E)) : Closeds E :=
  cellMeasureBoundary (faceMeasure (finrank ℝ E) T)

/-- The boundary of a configuration is recovered from its top-dimensional face measure. -/
theorem tessellationBoundary_def (T : Set (NonemptyCompacts E)) :
    tessellationBoundary T = cellMeasureBoundary (faceMeasure (finrank ℝ E) T) :=
  (rfl)

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
  {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → Set (NonemptyCompacts E)}

/-- The closed boundary of a tessellation is the union of the frontiers of its cells. -/
theorem IsTessellation.coe_tessellationBoundary {T : Set (NonemptyCompacts E)}
    (hT : IsTessellation T) :
    (tessellationBoundary T : Set E) = ⋃ K ∈ T, frontier (K : Set E) := by
  have := hT.finiteDimensional
  have := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ E
  have : SecondCountableTopology E :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.toHomeomorph.secondCountableTopology
  rw [tessellationBoundary_def, hT.faceMeasure_finrank,
    coe_cellMeasureBoundary_count_restrict hT.locallyFinite]

/-- The random closed boundary is almost surely the union of the cell frontiers. -/
theorem IsRandomTessellation.ae_coe_tessellationBoundary (hX : IsRandomTessellation P X) :
    ∀ᵐ ω ∂P, (tessellationBoundary (X ω) : Set E) = ⋃ K ∈ X ω, frontier (K : Set E) :=
  hX.ae_isTessellation.mono fun _ hT ↦ hT.coe_tessellationBoundary

variable [FiniteDimensional ℝ E]

/-- Translating every cell of a configuration translates its closed boundary. -/
theorem tessellationBoundary_image_shift (x : E) (T : Set (NonemptyCompacts E)) :
    tessellationBoundary ((fun K ↦ NonemptyCompacts.shift (x, K)) '' T) =
      (tessellationBoundary T).preimage (Homeomorph.addRight x).symm.continuous := by
  have := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ E
  have : SecondCountableTopology E :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.toHomeomorph.secondCountableTopology
  rw [tessellationBoundary_def, faceMeasure_image_shift, cellMeasureBoundary_map_shift,
    ← tessellationBoundary_def]

/-- The boundary of a random tessellation is a random closed set. -/
theorem IsRandomTessellation.measurable_tessellationBoundary (hX : IsRandomTessellation P X) :
    Measurable fun ω ↦ tessellationBoundary (X ω) := by
  have := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ E
  have : SecondCountableTopology E :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.toHomeomorph.secondCountableTopology
  exact measurable_cellMeasureBoundary.comp (hX.measurable_faceMeasure _)

/-- The law of the boundary of a stationary random tessellation is invariant under translation. -/
theorem IsStationaryTessellation.map_shift_tessellationBoundary_eq
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (x : E) :
    (P.map fun ω ↦ tessellationBoundary (X ω)).map
        (fun F ↦ F.preimage (Homeomorph.addRight x).symm.continuous) =
      P.map fun ω ↦ tessellationBoundary (X ω) := by
  have := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ E
  have : SecondCountableTopology E :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.toHomeomorph.secondCountableTopology
  have h := congrArg (Measure.map (cellMeasureBoundary (E := E)))
    (hs.map_shift_faceMeasure_eq hX (finrank ℝ E) x)
  have hmeas : Measurable fun ω ↦ (faceMeasure (finrank ℝ E) (X ω)).map
      fun K ↦ NonemptyCompacts.shift (x, K) :=
    (Measure.measurable_map _ (NonemptyCompacts.measurable_shift_left x)).comp
      (hX.measurable_faceMeasure _)
  rw [Measure.map_map measurable_cellMeasureBoundary hmeas,
    Measure.map_map measurable_cellMeasureBoundary (hX.measurable_faceMeasure _)] at h
  rw [Measure.map_map (measurable_fell_preimage (Homeomorph.addRight x).symm.continuous)
      hX.measurable_tessellationBoundary]
  simpa only [Function.comp_def, cellMeasureBoundary_map_shift, tessellationBoundary_def] using h

end Random

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The union of the cell frontiers is Haar-null. -/
theorem IsTessellation.addHaar_tessellationBoundary [MeasurableSpace E] [BorelSpace E]
    {T : Set (NonemptyCompacts E)} (hT : IsTessellation T) (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ (tessellationBoundary T : Set E) = 0 := by
  have := hT.finiteDimensional
  rw [hT.coe_tessellationBoundary,
    ← iUnion_subtype (s := fun K : T ↦ frontier ((K : NonemptyCompacts E) : Set E))]
  have := hT.countable.to_subtype
  exact measure_iUnion_null fun K : T ↦ (hT.convex K K.property).addHaar_frontier μ

end Haar

end TauCeti
