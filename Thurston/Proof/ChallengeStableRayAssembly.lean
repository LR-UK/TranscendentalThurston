module

public import Thurston.Proof.ChallengeStableRayCollars

@[expose] public section

open Set Filter Function Topology Metric LiZhongQC Thurston
open scoped Manifold ContDiff

noncomputable section

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] [ConnectedSpace S] [CompactSpace S] {A : Finset S}

private def StableLimit.choosePuncturedBasepoints {P : SurfacePredicates.{u}}
    {X : ℕ → MarkedSurface P S} (G : StableLimit P (A : Set S) X) (j : Fin G.componentCount) :
    let _ : T2Space (G.component j).limit.carrier := (G.component j).hausdorff
    puncturedOpens (G.component j).ends := by
  dsimp only
  let K := G.component j
  letI : T2Space K.limit.carrier := K.hausdorff
  letI : CompactSpace K.limit.carrier := K.compact
  letI : ConnectedSpace K.limit.carrier := K.connected
  letI : ConnectedSpace (puncturedOpens K.ends) :=
    Thurston.LZBridge.connectedSpace_puncturedOpens K.ends
  exact Classical.choice (inferInstanceAs (Nonempty (puncturedOpens K.ends)))

/-- The separated marked cusp disks of the plumbing family give the
native stable degeneration on each ray. One common finite prefix is
discarded for the compact-core basepoints and the buffered necks. -/
theorem exists_nativeStableRayCollars
    (hStable : ∀ X : ℕ → MarkedSurface surfacePredicates S, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ G : StableLimit surfacePredicates (A : Set S) (X ∘ σ),
        ∀ n (a : A), G.cusp n a '' (ball (0 : ℂ) G.cuspRadius \ {0}) ⊆
          ((X (σ n)).marking '' (A : Set S))ᶜ)
    (m₀ : MarkedStructure S) (m : ℝ → MarkedStructure S) (t : ℕ → ℝ) :
    let φ (s : ℝ) := (m₀.puncturedMarking A).symm.trans ((m s.toNNReal).puncturedMarking A)
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Nonempty (StableRayCollarGeometry φ (StableMarkedCompactParts.{u} φ) (t ∘ σ)) := by
  dsimp only
  let X (n : ℕ) := publicMarkedStructure (m (t n).toNNReal)
  obtain ⟨σ, hσ, G, hCusp⟩ := hStable X
  let b := G.choosePuncturedBasepoints
  have hBase : ∀ᶠ n in atTop, ∀ j, (b j : (G.component j).limit.carrier) ∈ (G.component j).core n := by
    apply Filter.eventually_all.2
    intro j
    let K := G.component j
    have hAvoid : ({(b j : K.limit.carrier)} : Set K.limit.carrier) ⊆ (K.ends : Set K.limit.carrier)ᶜ :=
      singleton_subset_iff.2 (b j).2
    filter_upwards [K.exhausts _ hAvoid isCompact_singleton] with n hn
    exact hn (mem_singleton _)
  have hGap : ∀ᶠ n in atTop, ∀ i, 4 * ((G.neck i).annulus n).innerRadius < ((G.neck i).annulus n).outerRadius := by
    apply Filter.eventually_all.2
    intro i
    let N := G.neck i
    have hLim := N.tendsto_bufferedLength
    filter_upwards [hLim.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    have hLo : 0 < 4 * (N.annulus n).innerRadius := mul_pos (by norm_num) (N.annulus n).inner_pos
    have hRatio : 0 < (N.annulus n).outerRadius / (4 * (N.annulus n).innerRadius) :=
      div_pos ((N.annulus n).inner_pos.trans (N.annulus n).radii_lt) hLo
    exact (one_lt_div hLo).1 ((Real.log_pos_iff hRatio.le).1 hn)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hBase.and hGap)
  let s (n : ℕ) := N + n
  have hs : StrictMono s := fun a b h => Nat.add_lt_add_left h N
  let G' := G.alongSubsequence s hs
  refine ⟨σ ∘ s, hσ.comp hs, ?_⟩
  apply G'.nativeRayCollars m₀ m (t ∘ (σ ∘ s)) b
  · intro j n
    exact (hN (s n) (Nat.le_add_right N n)).1 j
  · intro i n
    exact (hN (s n) (Nat.le_add_right N n)).2 i
  · intro n a
    exact hCusp (s n) a

end TranscendentalThurston


