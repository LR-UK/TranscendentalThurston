module

public import Thurston.Challenge.ClassicalInputs
public import Thurston.Teichmuller.CentredTargetChart
public import Thurston.Topology.DisjointClosedNeighborhoods

@[expose] public section

open Set Filter Function Metric Topology Thurston
open scoped Manifold ContDiff

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
  {P : SurfacePredicates.{u}} {X : ℕ → MarkedSurface P S}
  {A : Finset S} {Y : ConformalSurface.{u}} [T2Space Y.carrier]

/-- Compact sets off the limiting marks eventually avoid all moving marks. -/
theorem eventually_mapsTo_compl_marks
    (e : ∀ n, Y.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (X n).surface.carrier)
    (w : A → Y.carrier) (hw : ∀ a : A,
      Tendsto (fun n => (e n).symm ((X n).marking a)) atTop (𝓝 (w a)))
    {K : Set Y.carrier} (hK : IsCompact K) (hK' : Disjoint K (range w)) :
    ∀ᶠ n in atTop, MapsTo (e n) K ((X n).marking '' (A : Set S))ᶜ := by
  have h (a : A) : ∀ᶠ n in atTop, (e n).symm ((X n).marking a) ∉ K :=
    (hw a).eventually (hK.isClosed.isOpen_compl.mem_nhds
      (disjoint_left.1 hK'.symm (mem_range_self a)))
  filter_upwards [eventually_all.2 h] with n hn z hz
  rintro ⟨a, ha, ha'⟩
  apply hn ⟨a, ha⟩
  rw [ha', (e n).symm_apply_apply]
  exact hz

/-- Around a finite set of ends one can use mutually disjoint unit discs. -/
theorem exists_unit_end_charts [CompactSpace Y.carrier] (E : Finset Y.carrier) :
    ∃ b : E → OpenPartialHomeomorph Y.carrier ℂ,
      (∀ a, (a : Y.carrier) ∈ (b a).source ∧ b a a = 0 ∧ (b a).target = ball 0 1 ∧
        b a ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y.carrier) ∧
      Pairwise (fun a c => Disjoint (b a).source (b c).source) ∧
      ∀ a, MapsTo (b a).symm (ball (0 : ℂ) 1 \ {0}) (E : Set Y.carrier)ᶜ := by
  classical
  let F (a : E) : Set Y.carrier := {a.1}
  have hF : ∀ a, IsClosed (F a) := fun _ => isClosed_singleton
  have hD : ∀ a c, a ≠ c → Disjoint (F a) (F c) :=
    fun _ _ h => disjoint_singleton.2 (fun h' => h (Subtype.ext h'))
  obtain ⟨U, hU, hSub, hSep⟩ := exists_disjoint_open_neighborhoods F hF hD
  choose b hb using fun a : E =>
    exists_centred_targetDiscChart (hU a) (hSub a (mem_singleton _))
  have hDis : Pairwise fun a c => Disjoint (b a).source (b c).source :=
    fun a c h => (hSep h).mono (hb a).2.1 (hb c).2.1
  refine ⟨b, fun a => ⟨(hb a).1, (hb a).2.2.2.1, (hb a).2.2.1, (hb a).2.2.2.2⟩, hDis, ?_⟩
  intro a z hz hMark
  let c : E := ⟨(b a).symm z, hMark⟩
  have ht : z ∈ (b a).target := (hb a).2.2.1.symm ▸ hz.1
  have hs : (b a).symm z ∈ (b a).source := (b a).map_target ht
  have he : a = c := by
    by_contra hne
    exact disjoint_left.1 (hDis hne) hs (hb c).1
  have hC : (b a).symm z = a := congrArg Subtype.val he.symm
  apply hz.2
  rw [mem_singleton_iff, ← (b a).right_inv ht, hC, (hb a).2.2.2.1]


/-- Translating a fixed holomorphic unit-disc coordinate to a moving
mark gives a holomorphic disc of a common radius in the moving surface. -/
theorem exists_placed_mark_disc
    {Y Z : ConformalSurface.{u}} (E : Y.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Z.carrier)
    (b : OpenPartialHomeomorph Y.carrier ℂ) (hTarget : b.target = ball (0 : ℂ) 1)
    (hAtlas : b ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y.carrier)
    {x : Y.carrier} (hx : x ∈ b.source) (hSmall : ‖b x‖ < 1 / 4) :
    ∃ d : OpenPartialHomeomorph ℂ Z.carrier, ball (0 : ℂ) (1 / 4) ⊆ d.source ∧
      d 0 = E x ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) d (ball (0 : ℂ) (1 / 4)) ∧
      ∀ z, d z = E (b.symm (b x + z)) := by
  let shift := Homeomorph.addLeft (b x)
  let d := (shift.toOpenPartialHomeomorph.trans b.symm).trans E.toHomeomorph.toOpenPartialHomeomorph
  have hRead (z : ℂ) : d z = E (b.symm (b x + z)) := rfl
  have hIn {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / 4)) : b x + z ∈ b.target := by
    rw [hTarget, mem_ball_zero_iff]
    exact (norm_add_le _ _).trans_lt (by linarith [mem_ball_zero_iff.1 hz])
  refine ⟨d, ?_, ?_, ?_, hRead⟩
  · intro z hz
    simp only [d, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ, univ_inter, mem_preimage]
    change b x + z ∈ b.target
    exact hIn hz
  · rw [hRead, add_zero, b.left_inv hx]
  · intro z hz
    have hb : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b.symm (b x + z) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hAtlas).mdifferentiableOn
        (by simp) _ (hIn hz)).mdifferentiableAt (b.open_target.mem_nhds (hIn hz))
    have hShift : DifferentiableAt ℂ (fun z : ℂ => b x + z) z := by fun_prop
    rw [show (d : ℂ → Z.carrier) = _ from funext hRead]
    exact (((E.contMDiff.mdifferentiable (by simp)).mdifferentiableAt).comp _
      (hb.comp _ hShift.mdifferentiableAt)).mdifferentiableWithinAt


/-- If a marked label is alone in its limiting chart, the translated
chart is eventually a cusp disc avoiding every other marked point. -/
theorem eventually_exists_cusp_placement
    (e : ∀ n, Y.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (X n).surface.carrier)
    (w : A → Y.carrier)
    (hw : ∀ a : A, Tendsto (fun n => (e n).symm ((X n).marking a)) atTop (𝓝 (w a)))
    (k : A) (b : OpenPartialHomeomorph Y.carrier ℂ)
    (hSource : w k ∈ b.source) (hCentre : b (w k) = 0) (hTarget : b.target = ball (0 : ℂ) 1)
    (hAtlas : b ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y.carrier)
    (hOther : ∀ l : A, l ≠ k → w l ∉ b.source) :
    let z (n : ℕ) := b ((e n).symm ((X n).marking k))
    Tendsto z atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∃ d : OpenPartialHomeomorph ℂ (X n).surface.carrier, ball (0 : ℂ) (1 / 4) ⊆ d.source ∧
        d 0 = (X n).marking k ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) d (ball (0 : ℂ) (1 / 4)) ∧
        (d '' (ball (0 : ℂ) (1 / 4) \ {0}) ⊆ ((X n).marking '' (A : Set S))ᶜ) ∧
        ∀ q, d q = e n (b.symm (z n + q)) := by
  intro z
  have hz : Tendsto z atTop (𝓝 0) := by
    have h := (b.continuousAt hSource).tendsto.comp (hw k)
    rw [hCentre] at h
    exact h
  let K := b.symm '' closedBall (0 : ℂ) (1 / 2)
  have hKTarget : closedBall (0 : ℂ) (1 / 2) ⊆ b.target := by
    rw [hTarget]
    exact closedBall_subset_ball (by norm_num)
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).image_of_continuousOn (b.continuousOn_symm.mono hKTarget)
  have hKSource : K ⊆ b.source := image_subset_iff.2 fun _ hq => b.map_target (hKTarget hq)
  have hAvoid : ∀ᶠ n in atTop, ∀ l : A, l ≠ k → (e n).symm ((X n).marking l) ∉ K := by
    apply eventually_all.2
    intro l
    by_cases hl : l = k
    · exact Eventually.of_forall fun _ hne => (hne hl).elim
    · have h₀ : w l ∉ K := fun h => hOther l hl (hKSource h)
      filter_upwards [(hw l).eventually (hK.isClosed.isOpen_compl.mem_nhds h₀)] with n hn _
      exact hn
  have hX := (hw k).eventually (b.open_source.mem_nhds hSource)
  have hZ := hz.eventually (ball_mem_nhds 0 (by norm_num : 0 < (1 / 4 : ℝ)))
  refine ⟨hz, ?_⟩
  filter_upwards [hX, hZ, hAvoid] with n hX hZ hAvoid
  let x := (e n).symm ((X n).marking k)
  have hx : x ∈ b.source := hX
  have hz' : ‖b x‖ < 1 / 4 := mem_ball_zero_iff.1 hZ
  obtain ⟨d, hSrc, hC, hD, hRead⟩ := exists_placed_mark_disc (e n) b hTarget hAtlas hx hz'
  have hCent : d 0 = (X n).marking k := hC.trans ((e n).apply_symm_apply _)
  refine ⟨d, hSrc, hCent, hD, ?_, hRead⟩
  rintro _ ⟨q, hq, rfl⟩ ⟨l, hl, he⟩
  let lA : A := ⟨l, hl⟩
  have hEq : (e n).symm ((X n).marking l) = b.symm (z n + q) := by
    rw [he, hRead, (e n).symm_apply_apply]
  have hh : z n + q ∈ closedBall (0 : ℂ) (1 / 2) := by
    rw [mem_closedBall_zero_iff]
    exact (norm_add_le _ _).trans (by linarith [mem_ball_zero_iff.1 hq.1])
  have hlk : lA = k := by
    by_contra hn
    exact hAvoid lA hn ⟨_, hh, hEq.symm⟩
  have hdl : d 0 = (X n).marking l := hCent.trans (congrArg _ (congrArg Subtype.val hlk.symm))
  have heq := d.injOn (hSrc hq.1) (hSrc (mem_ball_self (by norm_num))) (he.symm.trans hdl.symm)
  exact hq.2 (mem_singleton_iff.2 heq)

end TranscendentalThurston
