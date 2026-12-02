module

public import Thurston.Proof.ChallengeStablePlacements
public import Thurston.Levy.StableCompactComponents
public import Thurston.Teichmuller.LZBridge

@[expose] public section

open Set Filter Function Metric Topology TopologicalSpace LiZhongQC Thurston
open scoped Manifold ContDiff

noncomputable section

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
  {P : SurfacePredicates.{u}} {X : ℕ → MarkedSurface P S} {A : Set S}

private def limitCore (K : StableComponent P A X)
    (L : Set K.limit.carrier) [T2Space K.limit.carrier] :
    Set (puncturedOpens K.ends) := Subtype.val ⁻¹' L

private theorem isCompact_limitCore (K : StableComponent P A X) [T2Space K.limit.carrier]
    {L : Set K.limit.carrier} (hL : IsCompact L) (hEnd : L ⊆ (K.ends : Set K.limit.carrier)ᶜ) :
    IsCompact (limitCore K L) := by
  let U := puncturedOpens K.ends
  let e : L → U := fun x => ⟨x.1, hEnd x.2⟩
  have hCont : Continuous e := continuous_subtype_val.subtype_mk _
  have hr : range e = limitCore K L := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact x.2
    · intro h
      exact ⟨⟨y.1, h⟩, Subtype.ext rfl⟩
  rw [← hr]
  letI : CompactSpace (↥L) := isCompact_iff_compactSpace.mp hL
  exact isCompact_range hCont

/-- The moving punctured end charts give the conformal placement data
used to derive long annuli about each limiting puncture. -/
theorem StableComponent.nativeEndGeometry (K : StableComponent P A X)
    (V : ∀ n, Opens (X n).surface.carrier)
    (hV : ∀ n z, K.place n z ∈ V n) :
    let _ : T2Space K.limit.carrier := K.hausdorff
    ∀ (b : puncturedOpens K.ends) (hb : ∀ n, (b : K.limit.carrier) ∈ K.core n),
      ∃ D : PuncturedEndAtlas (puncturedOpens K.ends),
        StableComponentEnds (K.nativePlacements V hV b hb) D := by
  dsimp only
  letI : T2Space K.limit.carrier := K.hausdorff
  intro b hb
  obtain ⟨D, label, hLabel⟩ := K.exists_nativeEndAtlas
  let E := K.nativePlacements V hV b hb
  refine ⟨D, ⟨?_⟩⟩
  intro i L hL hSmall
  have hChart (z : ℂ) (hz : z ∈ L) :
      (((puncturedEndChart D.cap D.embedding i).symm z : puncturedOpens K.ends) :
        K.limit.carrier) = K.endChart (label i) z := by
    rw [puncturedEndChart_symm D.cap D.embedding i ⟨z, hSmall hz⟩]
    exact hLabel i ⟨z, hSmall hz⟩
  filter_upwards [K.movingEndCharts (label i) L hL hSmall] with n hn
  obtain ⟨g, hCore, hHol, hEq⟩ := hn
  have hMaps : MapsTo (puncturedEndChart D.cap D.embedding i).symm L (E.core n) := by
    intro z hz
    change (((puncturedEndChart D.cap D.embedding i).symm z : puncturedOpens K.ends) :
      K.limit.carrier) ∈ K.core n
    rw [hChart z hz]
    exact hCore hz
  have hIn (z : ℂ) (hz : z ∈ L) : g z ∈ V n := by
    rw [hEq z hz]
    exact hV _ _
  let f := codRestrictOpens (V n) g (E.place n ⟨b, E.base_mem n⟩)
  refine ⟨f, hMaps, ?_, ?_⟩
  · intro z hz
    exact mdifferentiableAt_codRestrictOpens _ isOpen_interior
      (fun w hw => hIn w (interior_subset hw)) hz
      ((hHol z hz).mdifferentiableAt (isOpen_interior.mem_nhds hz))
  · intro z hz
    apply Subtype.ext
    change (f z : (X n).surface.carrier) =
      K.place n ⟨_, _⟩
    rw [val_codRestrictOpens (hIn z hz), hEq z hz]
    congr 1
    exact Subtype.ext (hChart z hz).symm

private theorem pathConnected_puncturedLimit (K : StableComponent P A X)
    [T2Space K.limit.carrier] : PathConnectedSpace (puncturedOpens K.ends) := by
  letI : CompactSpace K.limit.carrier := K.compact
  letI : ConnectedSpace K.limit.carrier := K.connected
  letI : ConnectedSpace (puncturedOpens K.ends) :=
    Thurston.LZBridge.connectedSpace_puncturedOpens K.ends
  letI : LocallyPathConnectedSpace (puncturedOpens K.ends) :=
    ChartedSpace.locallyPathConnectedSpace (H := ℂ) _
  infer_instance

/-- Compact pieces and their placements pass to the punctured marked
surfaces. The family of core pieces can be chosen after specifying the
neck and cusp cutoffs. -/
theorem StableLimit.nativeCompactComponents (G : StableLimit P A X)
    (V : ∀ n, Opens (X n).surface.carrier)
    (hV : ∀ j n z, (G.component j).place n z ∈ V n)
    (b : ∀ j, let _ : T2Space (G.component j).limit.carrier := (G.component j).hausdorff
      puncturedOpens (G.component j).ends)
    (hb : ∀ j n, (b j : (G.component j).limit.carrier) ∈ (G.component j).core n)
    (L : ∀ j, Set (G.component j).limit.carrier)
    (hL : ∀ j, IsCompact (L j) ∧ L j ⊆ ((G.component j).ends : Set (G.component j).limit.carrier)ᶜ)
    (C : ∀ n, Set (V n))
    (hC : ∀ᶠ n in atTop, ∀ y ∈ C n, ∃ (j : Fin G.componentCount) (z : (G.component j).core n),
      (z : (G.component j).limit.carrier) ∈ L j ∧ (G.component j).place n z = (y : (X n).surface.carrier)) :
    Nonempty (StableCompactComponents.{u,u} (X := fun n => V n) C) := by
  classical
  let K := G.component
  let hr (j : Fin G.componentCount) : T2Space (K j).limit.carrier := (K j).hausdorff
  letI := hr
  have hEnds (j : Fin G.componentCount) :
      ∃ D : PuncturedEndAtlas (puncturedOpens (K j).ends),
        StableComponentEnds ((K j).nativePlacements V (hV j) (b j) (hb j)) D :=
    (K j).nativeEndGeometry V (hV j) (b j) (hb j)
  choose D hD using hEnds
  refine ⟨{ count := G.componentCount
            B := fun j => puncturedOpens (K j).ends
            topo := fun _ => inferInstance
            charts := fun _ => inferInstance
            complex := fun _ => inferInstance
            hausdorff := fun _ => inferInstance
            connected := fun j => pathConnected_puncturedLimit (K j)
            secondCountable := fun j => ?_
            b := b
            places := fun j => (K j).nativePlacements V (hV j) (b j) (hb j)
            ends := D
            collarGeometry := hD
            compactPart := fun j => limitCore (K j) (L j)
            compact := fun j => isCompact_limitCore (K j) (hL j).1 (hL j).2
            covers := ?_ }⟩
  · letI : CompactSpace (K j).limit.carrier := (K j).compact
    letI : SecondCountableTopology (K j).limit.carrier :=
      ChartedSpace.secondCountable_of_sigmaCompact ℂ _
    exact inferInstance
  · filter_upwards [hC] with n hn y hy
    obtain ⟨j, z, hz, hEq⟩ := hn y hy
    apply mem_iUnion.2
    refine ⟨j, ⟨⟨⟨z, (K j).core_avoids_ends _ z.2⟩, z.2⟩, hz, ?_⟩⟩
    exact Subtype.ext hEq

end TranscendentalThurston


