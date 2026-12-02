module

public import Thurston.Obstruction.EntireBoundedLabels
public import Thurston.Obstruction.EntireLiftWeights
public import Thurston.Obstruction.LevyCycle
public import Thurston.Obstruction.LevySpectral
public import Thurston.Obstruction.TopologicalConnectedCriterion
public import Thurston.Topology.ParallelJordanLoop

@[expose] public section

/-! # Ordinary obstructions and Levy cycles for entire maps -/

open Set Function SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  {f : LocalMap S} {A : Finset S} {e : S}

/-- An omitted value approached by the image belongs to the singular set,
even when the definition of an evenly covered set permits empty fibres. -/
theorem omitted_value_mem_singularValues_of_mem_closure
    (he : e ∈ closure (range f.map)) (homit : e ∉ range f.map) : e ∈ f.singularValues := by
  intro hr
  exact homit (f.mem_range_of_regular_of_mem_closure hr he)

variable (he : e ∈ A) (hsource : (f.source : Set S) = {e}ᶜ)
  (J : f.source ≃ₜ ℂ) (hf : Continuous f.map) (ho : IsOpenMap f.map)
  (hinto : ∀ x : f.source, f.map x ∈ f.source)
  (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
  (hsing : f.singularValues ⊆ (A : Set S))

include he hsource J hf ho hinto hsing in
/-- For an entire map, a stable multicurve of spectral radius at least
one contains a marked Levy cycle. Both the bounded sides and the matrix
weights here are those of the actual geometric lifts. -/
theorem hasLevyCycle_of_ordinary_entire_obstruction
    (hobs : HasThurstonObstruction hA) : HasLevyCycle hA := by
  classical
  obtain ⟨ι, F, d, c, hstable, hfinite, hr⟩ := hobs
  letI : Fintype ι := F
  letI : DecidableEq ι := d
  haveI : Nonempty ι := by
    by_contra! hn
    letI : IsEmpty ι := hn
    have hz : ((thurstonMatrix hA c).map (↑) : Matrix ι ι ℂ) = 0 := by
      ext i j
      exact isEmptyElim i
    rw [hz, spectrum.spectralRadius_zero] at hr
    exact (not_le_of_gt zero_lt_one) hr
  have hcov := f.isCoveringMap_regularIterateMap A.finite_toSet hf hsing hA 1
  obtain ⟨B, hfin, hne, hm, hd⟩ :=
    exists_boundedLabels_of_entire_map he hsource J hf ho hinto hA hcov c hstable.1
  obtain ⟨V, hV, hpred⟩ :=
    exists_unit_degree_predecessors_of_entire_obstruction hA c hfinite hr B hfin hne hm hd
  apply hasLevyCycle_of_degree_one_predecessors hA c V hV hstable.1 _ hpred
  intro i j
  by_cases hij : i = j
  · subst j
    exact loopInt_self_eq_zero_of_plane_complement he hsource J (c i)
  · exact hstable.2.1 _ _ hij

include he hsource J hf ho hinto hsing in
/-- At most one geometric lift of a single target class lies in a
given essential source class for a whole-plane map. -/
theorem subsingleton_geometricLiftsInClass_of_entire_map (α β : CurveRep A) :
    Subsingleton (GeometricLiftsInClass hA 1 α β) := by
  classical
  let c : SimpleClass A → CurveRep A := Quotient.out
  have hc : Injective (fun i => (Quotient.mk _ (c i) : SimpleClass A)) := by
    intro i j hij
    have hi : (Quotient.mk _ (c i) : SimpleClass A) = i := Quotient.out_eq i
    have hj : (Quotient.mk _ (c j) : SimpleClass A) = j := Quotient.out_eq j
    exact hi.symm.trans (hij.trans hj)
  have hcov := f.isCoveringMap_regularIterateMap A.finite_toSet hf hsing hA 1
  obtain ⟨B, -, hne, -, hd⟩ := exists_boundedLabels_of_entire_map he hsource J hf ho hinto hA hcov c hc
  let i : SimpleClass A := Quotient.mk _ α
  let j : SimpleClass A := Quotient.mk _ β
  let L := GeometricLiftsInClass hA 1 (c i) (c j)
  have hsub (a b : L) : a = b := by
    by_contra hab
    have hne' : (⟨i, a⟩ : Σ k, GeometricLiftsInClass hA 1 (c k) (c j)) ≠ ⟨i, b⟩ :=
      fun heq => hab (eq_of_heq (Sigma.mk.inj_iff.1 heq).2)
    obtain ⟨x, hx⟩ := hne i
    exact disjoint_left.1 (hd j _ _ hne') hx hx
  have hα : UnorientedHomotopic α.loop (c i).loop :=
    Quotient.exact (Quotient.out_eq i).symm
  have hβ : UnorientedHomotopic β.loop (c j).loop :=
    Quotient.exact (Quotient.out_eq j).symm
  let G (a : GeometricLiftsInClass hA 1 α β) : GeometricLiftsInClass hA 1 (c i) β :=
    ⟨a.1, a.2.trans hα⟩
  have hG : Injective G := by
    intro a b hab
    exact Subtype.ext (congrArg (fun q : GeometricLiftsInClass hA 1 (c i) β => q.1) hab)
  obtain ⟨E, -⟩ :=
    exists_equiv_geometricLiftsInClass_targetHomotopy hA hf hsing 1 (c i) hβ
  exact ⟨fun a b => hG (E.injective (hsub (E (G a)) (E (G b))))⟩

variable [ConnectedSpace S] [CompactSpace S] [IsManifold 𝓘(ℂ) ω S]

include he hsource J hf ho hinto hsing in
/-- A Levy cycle for an entire map extends to a stable multicurve with
finite transition entries and spectral radius at least one. -/
theorem hasThurstonObstruction_of_entire_levyCycle {r : ℕ} (hpack : CurveClassPackingBound A r)
    (hcycle : HasLevyCycle hA) : HasThurstonObstruction hA := by
  classical
  have hfinite (α β : CurveRep A) :
      (∑' L : GeometricLiftsInClass hA 1 α β, ((L.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    letI := subsingleton_geometricLiftsInClass_of_entire_map he hsource J hf ho hinto hA hsing α β
    by_cases h : Nonempty (GeometricLiftsInClass hA 1 α β)
    · let L := Classical.choice h
      have hz (b : GeometricLiftsInClass hA 1 α β) (hb : b ≠ L) :
          ((b.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹ = 0 :=
        (hb (Subsingleton.elim b L)).elim
      rw [tsum_eq_single L hz]
      exact ENNReal.inv_ne_top.2 (by exact_mod_cast L.1.choose.degree_pos.ne')
    · letI : IsEmpty (GeometricLiftsInClass hA 1 α β) := not_nonempty_iff.mp h
      simp
  obtain ⟨n, hn, c, -, hL⟩ := hcycle
  obtain ⟨F, -, hs, hfin, hr⟩ := exists_ordinary_obstruction_of_levyFamily_of_finite_entries
    hf hsing hA hfinite hpack c cyclicPredecessor (⟨0, hn⟩ : Fin n) hL
  exact ⟨cylinderDescendantClasses hA c, F, Classical.decEq _, cylinderDescendantRep hA c, hs, hfin, hr⟩

/-- Under the marked topological existence criterion, the entire case is
equivalent to absence of a Levy cycle. The omitted point is a mark because
it is a singular value reached as a limit of the image. -/
theorem nonempty_topologicalHolomorphicRealisation_iff_no_levy_of_entire
    (hsource : (f.source : Set S) = {e}ᶜ)
    (J : f.source ≃ₜ ℂ) (hf : Continuous f.map) (ho : IsOpenMap f.map)
    (hinto : ∀ x : f.source, f.map x ∈ f.source)
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hsing : f.singularValues ⊆ (A : Set S))
    (hlimit : e ∈ closure (range f.map))
    {r : ℕ} (hpack : CurveClassPackingBound A r)
    (hcrit : Nonempty (TopologicalHolomorphicRealisation f (A : Set S)) ↔ ¬ HasThurstonObstruction hA) :
    Nonempty (TopologicalHolomorphicRealisation f (A : Set S)) ↔ ¬ HasLevyCycle hA := by
  have homit : e ∉ range f.map := by
    rintro ⟨x, hx⟩
    have hmem : f.map x ∈ (f.source : Set S) := hinto x
    rw [hx, hsource] at hmem
    exact hmem (mem_singleton e)
  have he : e ∈ A := hsing (omitted_value_mem_singularValues_of_mem_closure hlimit homit)
  exact hcrit.trans (not_congr ⟨hasLevyCycle_of_ordinary_entire_obstruction
    he hsource J hf ho hinto hA hsing, hasThurstonObstruction_of_entire_levyCycle
    he hsource J hf ho hinto hA hsing hpack⟩)

end Thurston
