module

public import Thurston.Challenge.SphereNodePlacements
public import Thurston.Challenge.StableConformalComponent
public import Thurston.Challenge.StableMarkCharts
public import Thurston.Levy.SphereCoreComplements
public import Thurston.Levy.SphereCuspLabels
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! # Stable compact parts of a degenerating marked sphere -/

open Set Filter Topology Matrix Function Metric Thurston
open scoped Manifold ContDiff Matrix MatrixGroups

noncomputable section
namespace TranscendentalThurston

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {P : SurfacePredicates.{0}} {X : ℕ → MarkedSurface P S}

local instance sphereStableLimitSphereChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

set_option maxHeartbeats 2500000 in
/-- Reciprocal sphere placements give stable compactness in the marked
plumbing sense. There is one cusp chart for each label. The complement
of the trimmed cusp discs and necks is covered by fixed compact cores. -/
theorem exists_stableLimit_of_sphere_placements
    {V : Type} [Fintype V] [Nonempty V] (A : Finset S)
    (E : ∀ n, V → Sphere ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (X n).surface.carrier)
    (w : V → A → Sphere) (a : V → V → Sphere)
    (hw : ∀ v (k : A), Tendsto (fun n => (E n v).symm ((X n).marking k)) atTop (𝓝 (w v k)))
    (hMark : ∀ i j, i ≠ j → a i j ∈ range (w i))
    (hBranch : ∀ i j, i ≠ j → (sphereAttachmentBlock w a i j)ᶜ ⊆ sphereAttachmentBlock w a j i)
    (hCompat : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → a j i ≠ a j k → a k i = a k j)
    (hThree : ∀ (v : V) (p q : Sphere), ∃ k : A, w v k ≠ p ∧ w v k ≠ q)
    (hFull : ∀ i j k : A, i ≠ j → i ≠ k → j ≠ k →
      ∃ v : V, w v i ≠ w v j ∧ w v i ≠ w v k ∧ w v j ≠ w v k)
    (G : ℕ → V → V → SL(2, ℂ))
    (hRead : ∀ n i j z, E n j ((G n i j : GL (Fin 2) ℂ) • z) = E n i z)
    (hCollapse : ∀ i j, i ≠ j → ∀ (z : ℕ → Sphere) {z₀ : Sphere},
      Tendsto z atTop (𝓝 z₀) → z₀ ≠ a i j →
      Tendsto (fun n => (G n i j : GL (Fin 2) ℂ) • z n) atTop (𝓝 (a j i))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ L : StableLimit P (A : Set S) (X ∘ σ),
      ∀ n (k : (A : Set S)), L.cusp n k '' (ball (0 : ℂ) L.cuspRadius \ {0}) ⊆
        ((X (σ n)).marking '' (A : Set S))ᶜ := by
  classical
  let Y : ConformalSurface.{0} := ⟨Sphere⟩
  let ends (i : V) : Finset Sphere := Finset.univ.image (w i)
  have hEnds (i : V) : (ends i : Set Sphere) = range (w i) := by
    simp only [ends, Finset.coe_image, Finset.coe_univ, image_univ]
  let above (i : V) (k : A) : ends i :=
    ⟨w i k, by rw [← Finset.mem_coe, hEnds]; exact mem_range_self k⟩
  have hCharts (i : V) := exists_unit_end_charts (Y := Y) (ends i)
  choose b hb hSep hPunctured using hCharts
  have hSingleton (k : A) := existsUnique_singleton_sphere_mark w a hBranch hThree hFull k
  choose v hv using fun k : A => (hSingleton k).exists
  let markChart (k : A) := b (v k) (above (v k) k)
  have hOther (k l : A) (hkl : l ≠ k) : w (v k) l ∉ (markChart k).source := by
    have hne : above (v k) l ≠ above (v k) k :=
      fun h => hkl (hv k l (congrArg Subtype.val h))
    exact fun hm => Set.disjoint_left.1 (hSep (v k) hne) (hb (v k) (above (v k) l)).1 hm
  let z (k : A) (n : ℕ) := markChart k ((E n (v k)).symm ((X n).marking k))
  have hCusp (k : A) :=
    eventually_exists_cusp_placement (fun n => E n (v k)) (w (v k)) (hw (v k)) k (markChart k)
      (hb (v k) (above (v k) k)).1 (hb (v k) (above (v k) k)).2.1
      (hb (v k) (above (v k) k)).2.2.1 (hb (v k) (above (v k) k)).2.2.2 (hOther k)
  let Edge := {p : V × V // sphereAttachmentAdjacent w a p.1 p.2}
  let left (p : Edge) := p.1.1
  let right (p : Edge) := p.1.2
  have hInv (n : ℕ) (i j : V) (z : Sphere) :
      ((G n i j)⁻¹ : GL (Fin 2) ℂ) • z = (G n j i : GL (Fin 2) ℂ) • z := by
    apply (E n i).injective
    change E n i (((G n i j)⁻¹ : GL (Fin 2) ℂ) • z) = E n i ((G n j i : GL (Fin 2) ℂ) • z)
    rw [hRead n j i z, ← hRead n i j]
    simp only [smul_inv_smul]
  have hNodes (p : Edge) : Nonempty (SphereNodePlacements
      (fun n => E n (left p)) (fun n => E n (right p)) (a (left p) (right p)) (a (right p) (left p))) := by
    have hne : left p ≠ right p := p.2.1
    refine nonempty_sphereNodePlacements_of_collapse _ _ (fun n => G n (left p) (right p))
      (fun n z => hRead n (left p) (right p) z) (hCollapse _ _ hne) ?_
    intro z z₀ hz hz₀
    simpa only [hInv] using hCollapse (right p) (left p) hne.symm z hz hz₀
  let N (p : Edge) := Classical.choice (hNodes p)
  have hCut (p : Edge) := SphereNodePlacements.exists_mark_free_sphere_cutoff
    w a p.2 (N p) (hw (left p)) (hw (right p))
  choose c hc hLate using hCut
  have hLateAll := (eventually_all.2 hLate).and (eventually_all.2 (fun k => (hCusp k).2))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hLateAll
  let σ (n : ℕ) := n + n₀
  have hσ : StrictMono σ := fun _ _ h => Nat.add_lt_add_right h n₀
  have hσ₀ (n : ℕ) : n₀ ≤ σ n := by dsimp [σ]; omega
  let X' := X ∘ σ
  have hDiscs (n : ℕ) (k : A) := (hn₀ (σ n) (hσ₀ n)).2 k
  choose d hdS hd₀ hdH hdAvoid hdRead using hDiscs
  let Kneck (p : Edge) : PlumbingNeck P X' :=
    PlumbingNeck.ofSphereCoordinates (fun n => (N p).source.trans (E (σ n) (left p)))
      ((N p).leftCentre ∘ σ) ((N p).parameter ∘ σ) ((N p).parameter_tendsto.comp hσ.tendsto_atTop)
      (hc p) (fun n => ((hn₀ (σ n) (hσ₀ n)).1 p).1) (fun n => ((hn₀ (σ n) (hσ₀ n)).1 p).2.1)
  have hAvoid (i : V) (K : Set Y.carrier) (hK : K ⊆ (ends i : Set Sphere)ᶜ) (hC : IsCompact K) :
      ∀ᶠ n in atTop, MapsTo (E (σ n) i) K ((X (σ n)).marking '' (A : Set S))ᶜ :=
    eventually_mapsTo_compl_marks (X := X') (Y := Y) (A := A) (fun n => E (σ n) i) (w i)
      (fun a => (hw i a).comp hσ.tendsto_atTop) hC
      (by rw [← hEnds]; exact disjoint_left.2 fun _ hz hx => hK hz hx)
  have hEndSource (i : V) (j : ends i) : ball (0 : ℂ) 1 ⊆ (b i j).symm.source :=
    (hb i j).2.2.1.symm ▸ Subset.rfl
  have hEndCentre (i : V) (j : ends i) : (b i j).symm 0 = j := by
    rw [← (hb i j).2.1, (b i j).left_inv (hb i j).1]
  have hEndHolo (i : V) (j : ends i) :
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (b i j).symm (ball (0 : ℂ) 1) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (hb i j).2.2.2).mdifferentiableOn (by simp)).mono
      (hEndSource i j)
  have hEndDis (i : V) : Pairwise fun j k : ends i =>
      Disjoint ((b i j).symm '' ball (0 : ℂ) 1) ((b i k).symm '' ball (0 : ℂ) 1) :=
    fun j k h => (hSep i h).mono
      (image_subset_iff.2 fun _ hq => (b i j).map_target (hEndSource i j hq))
      (image_subset_iff.2 fun _ hq => (b i k).map_target (hEndSource i k hq))
  let C (i : V) : StableComponent P (A : Set S) X' :=
    StableComponent.ofConformalPlacements Y (ends i) (fun n => E (σ n) i) (hAvoid i)
      (fun j => (b i j).symm) (hEndSource i) (hEndCentre i) (hEndHolo i) (hEndDis i) (hPunctured i)
  let vIndex := Fintype.equivFin V
  let eIndex := Fintype.equivFin Edge
  let asMark (k : (A : Set S)) : A := ⟨k.1, k.2⟩
  refine ⟨σ, hσ, {
    componentCount := Fintype.card V, component := C ∘ vIndex.symm
    neckCount := Fintype.card Edge, neck := Kneck ∘ eIndex.symm
    neck_avoids_marks := ?_
    cuspRadius := 1 / 4, cuspRadius_pos := by norm_num
    cusp := fun n k => d n (asMark k)
    cusp_source := fun n k => hdS n (asMark k)
    cusp_center := fun n k => hd₀ n (asMark k)
    cusp_holomorphic := fun n k => hdH n (asMark k)
    compact_cover := ?_ }, fun n k => hdAvoid n (asMark k)⟩
  · intro j n
    exact ((hn₀ (σ n) (hσ₀ n)).1 (eIndex.symm j)).2.2
  · intro T _ s hs hs'
    have hsBall : ball (0 : ℂ) (s / 2) ⊆ ball (0 : ℂ) 1 := ball_subset_ball (by linarith)
    let Head := A ⊕ Edge ⊕ Edge
    let i : Head → V := Sum.elim v (Sum.elim left right)
    let centre : Head → Sphere := Sum.elim (fun k => w (v k) k)
      (Sum.elim (fun p => a (left p) (right p)) (fun p => a (right p) (left p)))
    let radius (p : Edge) := c p / Real.exp T / 2
    let U : Head → Set Sphere := Sum.elim (fun k => (markChart k).symm '' ball (0 : ℂ) (s / 2))
      (Sum.elim (fun p => (N p).sourceDisc (radius p)) (fun p => (N p).targetDisc (radius p)))
    have hRadius (p : Edge) : 0 < radius p := half_pos (div_pos (hc p) (Real.exp_pos _))
    have hU : ∀ k, IsOpen (U k)
      | .inl k => (markChart k).symm.isOpen_image_of_subset_source isOpen_ball
          (hsBall.trans (hEndSource _ _))
      | .inr (.inl p) => (N p).isOpen_sourceDisc _
      | .inr (.inr p) => (N p).isOpen_targetDisc _
    have hCentre : ∀ k, centre k ∈ U k
      | .inl k => ⟨0, mem_ball_self (half_pos hs), hEndCentre (v k) (above (v k) k)⟩
      | .inr (.inl p) => (N p).mem_sourceDisc (hRadius p)
      | .inr (.inr p) => (N p).mem_targetDisc (hRadius p)
    obtain ⟨W, hW, hRef⟩ := exists_refining_sphere_core_neighbourhoods i centre U hU hCentre
    let K (i : V) : Set Sphere := (⋃ k : A, W i (w i k))ᶜ
    have hKC (i : V) : IsCompact (K i) :=
      (isOpen_iUnion fun k : A => (hW i (w i k)).1).isClosed_compl.isCompact
    have hKE (i : V) : K i ⊆ (ends i : Set Sphere)ᶜ := by
      intro p hp hEnd
      have he : p ∈ range (w i) := hEnds i ▸ hEnd
      obtain ⟨k, rfl⟩ := he
      exact hp (mem_iUnion.2 ⟨k, (hW i (w i k)).2⟩)
    have hCore := eventually_all.2 fun i => (C i).exhausts (K i) (hKE i) (hKC i)
    have hSmall : ∀ᶠ n in atTop, ∀ k : A, ‖z k (σ n)‖ < s / 2 := by
      apply eventually_all.2
      intro k
      filter_upwards [((hCusp k).1.comp hσ.tendsto_atTop).eventually
        (ball_mem_nhds 0 (half_pos hs))] with n hn
      exact mem_ball_zero_iff.1 hn
    have hOverlap := eventually_all.2 fun p : Edge =>
      hσ.tendsto_atTop.eventually ((N p).eventually_overlap_subset_trimmed (c p) (hc p) T)
    refine ⟨K ∘ vIndex.symm, fun j => ⟨hKC _, hKE _⟩, ?_⟩
    filter_upwards [hCore, hSmall, hOverlap] with n hn hSmall hOverlap x hx
    let H (i : V) := (E (σ n) i).toHomeomorph
    by_cases hK : ∃ i, x ∈ H i '' K i
    · obtain ⟨i, p, hp, hx⟩ := hK
      exact Or.inl (Or.inl (mem_iUnion.2 ⟨vIndex i, by
        change x ∈ (C (vIndex.symm (vIndex i))).place n ''
          (Subtype.val ⁻¹' K (vIndex.symm (vIndex i)))
        rw [vIndex.symm_apply_apply i]
        exact ⟨⟨p, hn i hp⟩, hp, hx⟩⟩))
    · have hNone (i : V) : x ∉ H i '' (⋃ k, W i (w i k))ᶜ := fun h => hK ⟨i, h⟩
      rcases mem_marked_end_or_node_of_outside_sphere_cores w a (Classical.arbitrary V)
        hMark hBranch hCompat hThree hFull H W hNone with h | h
      · obtain ⟨i', k, hSingle, hx⟩ := h
        have hi' : i' = v k := (hSingleton k).unique hSingle (hv k)
        subst i'
        have hsub : W (v k) (w (v k) k) ⊆ (markChart k).symm '' ball (0 : ℂ) (s / 2) := hRef (.inl k)
        obtain ⟨p, hp, he⟩ := hx
        obtain ⟨q, hq, rfl⟩ := hsub hp
        let k' : (A : Set S) := ⟨k.1, k.2⟩
        refine Or.inr (mem_iUnion.2 ⟨k', q - z k (σ n), ?_, ?_⟩)
        · exact mem_ball_zero_iff.2 ((norm_sub_le _ _).trans_lt
            (by linarith [mem_ball_zero_iff.1 hq, hSmall k]))
        · change d n k (q - z k (σ n)) = x
          rw [hdRead n k, show z k (σ n) + (q - z k (σ n)) = q by ring]
          exact he
      · obtain ⟨i', j', hAdj, hx⟩ := h
        let p : Edge := ⟨(i', j'), hAdj⟩
        have hL : W i' (a i' j') ⊆ (N p).sourceDisc (radius p) := hRef (.inr (.inl p))
        have hR : W j' (a j' i') ⊆ (N p).targetDisc (radius p) := hRef (.inr (.inr p))
        have hIn := hOverlap p ⟨image_mono hL hx.1, image_mono hR hx.2⟩
        refine Or.inl (Or.inr (mem_iUnion.2 ⟨eIndex p, ?_⟩))
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
        exact hIn

end TranscendentalThurston
