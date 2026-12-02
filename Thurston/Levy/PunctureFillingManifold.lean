module

public import Thurston.Levy.PunctureFillingCharts
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

@[expose] public section

/-! # Extending the complex structure across disjoint finite ends -/

open Set Metric Topology TauCeti
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

variable {E I : Type*} [TopologicalSpace E] [ChartedSpace ℂ E]
    (φ : I → 𝔻* → E) (hφ : ∀ i, IsOpenEmbedding (φ i))

/-- The cap coordinate before adding its centre. -/
def puncturedEndChart (i : I) : OpenPartialHomeomorph E ℂ :=
  let U : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) 1 \ {0}, isOpen_ball.sdiff isClosed_singleton⟩
  let hU : Nonempty U := ⟨puncturedDiscBasepoint⟩
  (U.openPartialHomeomorphSubtypeCoe hU).lift_openEmbedding (hφ i)

@[simp]
theorem puncturedEndChart_source (i : I) :
    (puncturedEndChart φ hφ i).source = range (φ i) := by simp [puncturedEndChart]

@[simp]
theorem puncturedEndChart_target (i : I) :
    (puncturedEndChart φ hφ i).target = ball (0 : ℂ) 1 \ {0} := by simp [puncturedEndChart]

@[simp]
theorem puncturedEndChart_apply (i : I) (z : 𝔻*) :
    puncturedEndChart φ hφ i (φ i z) = (z : ℂ) :=
  OpenPartialHomeomorph.lift_openEmbedding_apply _ (hφ i)

@[simp]
theorem puncturedEndChart_symm (i : I) (z : 𝔻*) :
    (puncturedEndChart φ hφ i).symm z = φ i z := by
  have hs : φ i z ∈ (puncturedEndChart φ hφ i).source := by
    rw [puncturedEndChart_source]
    exact mem_range_self z
  simpa only [puncturedEndChart_apply] using (puncturedEndChart φ hφ i).left_inv hs

/-- Distinct disjoint punctured end charts remain disjoint after adjoining
their distinct centres. -/
theorem disjoint_ranges_fillingDiscs
    (hsep : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j))) :
    Pairwise fun i j => Disjoint (range (PunctureFilling.disc φ i))
      (range (PunctureFilling.disc φ j)) := by
  intro i j hij
  apply Set.disjoint_left.2
  refine PunctureFilling.induction ?_ ?_
  · rintro x ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨u', _, hu'⟩ := PunctureFilling.disc_eq_incl_iff.1 hu
    obtain ⟨v', _, hv'⟩ := PunctureFilling.disc_eq_incl_iff.1 hv
    exact Set.disjoint_left.1 (hsep hij) ⟨u', hu'⟩ ⟨v', hv'⟩
  · rintro k ⟨u, hu⟩ ⟨v, hv⟩
    exact hij ((PunctureFilling.disc_eq_center_iff.1 hu).2.trans
      (PunctureFilling.disc_eq_center_iff.1 hv).2.symm)

/-- Holomorphic coordinates at disjoint punctured ends extend the atlas
over their filled centres. -/
theorem isManifold_punctureFilling [IsManifold 𝓘(ℂ) ω E]
    (hsep : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    (hhol : ∀ i, puncturedEndChart φ hφ i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω E) :
    letI := punctureFillingChartedSpace φ hφ
    IsManifold 𝓘(ℂ) ω (PunctureFilling φ) := by
  letI := punctureFillingChartedSpace φ hφ
  let L := fillingInteriorChart φ hφ
  let D := fillingDiscChart φ hφ
  let C := puncturedEndChart φ hφ
  let inc := PunctureFilling.incl φ
  have htrans {a b : OpenPartialHomeomorph E ℂ}
      (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω E)
      (hb : b ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω E) :
      ContDiffOn ℂ ω (b ∘ a.symm) (a.target ∩ a.symm ⁻¹' b.source) := by
    have h := (IsManifold.compatible_of_mem_maximalAtlas ha hb).1
    simpa only [contDiffPregroupoid, mfld_simps] using h
  refine isManifold_of_contDiffOn 𝓘(ℂ) ω _ fun a b ha hb => ?_
  simp only [mfld_simps]
  change a ∈ (L '' atlas ℂ E ∪ range D) at ha
  change b ∈ (L '' atlas ℂ E ∪ range D) at hb
  rcases ha with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases hb with ⟨b, hb, rfl⟩ | ⟨j, rfl⟩
  · refine (htrans (IsManifold.subset_maximalAtlas ha) (IsManifold.subset_maximalAtlas hb)).congr_mono
      (fun z _ => by simp [L, Function.comp_def]) ?_
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hz' := hz.2
    change inc (a.symm z) ∈ inc '' b.source at hz'
    obtain ⟨x, hx, he⟩ := hz'
    change a.symm z ∈ b.source
    rwa [← PunctureFilling.incl_injective he]
  · have hw (z : ℂ) (hz : z ∈ (L a).target ∩ (L a).symm ⁻¹' (D j).source) :
        ∃ w : 𝔻*, φ j w = a.symm z := by
      have hmem := hz.2
      change inc (a.symm z) ∈ (D j).source at hmem
      rw [show (D j).source = range (PunctureFilling.disc φ j) from fillingDiscChart_source _ _ _] at hmem
      obtain ⟨v, hv⟩ := hmem
      obtain ⟨w, _, he⟩ := PunctureFilling.disc_eq_incl_iff.1 hv
      exact ⟨w, he⟩
    refine (htrans (IsManifold.subset_maximalAtlas ha) (hhol j)).congr_mono ?_ ?_
    · intro z hz
      obtain ⟨w, hw'⟩ := hw z hz
      change D j (PunctureFilling.incl φ (a.symm z)) = C j (a.symm z)
      rw [← hw', ← PunctureFilling.disc_inclusion j w]
      exact (fillingDiscChart_apply φ hφ j (inclusion sdiff_subset w)).trans
        (puncturedEndChart_apply φ hφ j w).symm
    · intro z hz
      refine ⟨hz.1, ?_⟩
      obtain ⟨w, hw'⟩ := hw z hz
      change a.symm z ∈ (C j).source
      rw [show (C j).source = range (φ j) from puncturedEndChart_source _ _ _]
      exact ⟨w, hw'⟩
  · have hw (z : ℂ) (hz : z ∈ (D i).target ∩ (D i).symm ⁻¹' (L b).source) :
        ∃ w : 𝔻*, (w : ℂ) = z ∧ φ i w ∈ b.source := by
      let v : ↥(ball (0 : ℂ) 1) := ⟨z, by simpa [D] using hz.1⟩
      have hmem := hz.2
      change (D i).symm z ∈ inc '' b.source at hmem
      rw [show (D i).symm z = PunctureFilling.disc φ i v from fillingDiscChart_symm _ _ _ v] at hmem
      obtain ⟨x, hx, he⟩ := hmem
      obtain ⟨w, hv, hφw⟩ := PunctureFilling.disc_eq_incl_iff.1 he.symm
      exact ⟨w, congrArg Subtype.val hv, hφw.symm ▸ hx⟩
    refine (htrans (hhol i) (IsManifold.subset_maximalAtlas hb)).congr_mono ?_ ?_
    · intro z hz
      obtain ⟨w, rfl, _⟩ := hw z hz
      change L b ((D i).symm (w : ℂ)) = b ((C i).symm (w : ℂ))
      rw [show (D i).symm (w : ℂ) = PunctureFilling.disc φ i (inclusion sdiff_subset w) from
        fillingDiscChart_symm φ hφ i (inclusion sdiff_subset w)]
      rw [PunctureFilling.disc_inclusion]
      simp [C, L]
    · intro z hz
      obtain ⟨w, rfl, hw'⟩ := hw z hz
      exact ⟨by simpa [C] using w.2, by simpa [C] using hw'⟩
  · by_cases h : i = j
    · subst j
      exact contDiffOn_id.congr fun z hz => (D i).right_inv hz.1
    · have he : (D i).target ∩ (D i).symm ⁻¹' (D j).source = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro z hz
        have hi := (D i).map_target hz.1
        have hj := hz.2
        simp only [D, fillingDiscChart_source] at hi hj
        exact Set.disjoint_left.1 (disjoint_ranges_fillingDiscs φ hsep h) hi hj
      rw [he]
      exact contDiffOn_empty

end Thurston
