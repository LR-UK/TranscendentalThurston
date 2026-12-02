module

public import Thurston.Challenge.SpherePlumbingNeck
public import Thurston.Levy.SphereNodeCoordinates
public import Thurston.Levy.SphereAttachmentEdges
public import TauCeti.Geometry.Manifold.Algebra.SMul

@[expose] public section

/-! # Two conformal placements of a node of a limiting sphere -/

open Set Filter Topology Matrix Function
open scoped Manifold ContDiff Matrix MatrixGroups

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
  {P : SurfacePredicates.{u}} {X : ℕ → MarkedSurface P S}

local instance sphereNodePlacementsSphereChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace

/-- A sphere node has fixed conformal coordinates sending its two limits
to zero and moving centres for which the exact transition is `z ↦ t / z`. -/
structure SphereNodePlacements
    (L R : ∀ n, OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (X n).surface.carrier)
    (a b : OnePoint ℂ) where
  source : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ
  target : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ
  source_zero : source ((0 : ℂ) : OnePoint ℂ) = a
  target_zero : target ((0 : ℂ) : OnePoint ℂ) = b
  leftCentre : ℕ → ℂ
  rightCentre : ℕ → ℂ
  parameter : ℕ → ℂ
  left_tendsto : Tendsto leftCentre atTop (𝓝 0)
  right_tendsto : Tendsto rightCentre atTop (𝓝 0)
  parameter_tendsto : Tendsto parameter atTop (𝓝 0)
  parameter_nonzero : ∀ᶠ n in atTop, parameter n ≠ 0
  coordinates : ∀ᶠ n in atTop, ∀ z : ℂ, z ≠ 0 →
    L n (source ((leftCentre n + z : ℂ) : OnePoint ℂ)) =
      R n (target ((rightCentre n + parameter n / z : ℂ) : OnePoint ℂ))
  coordinate_relation : ∀ᶠ n in atTop, ∀ z w : ℂ,
    L n (source ((leftCentre n + z : ℂ) : OnePoint ℂ)) =
      R n (target ((rightCentre n + w : ℂ) : OnePoint ℂ)) →
      z ≠ 0 ∧ w = parameter n / z

/-- The reciprocal collapse of the sphere transitions gives a local
plumbing model with actual conformal placements in the moving surface. -/
theorem nonempty_sphereNodePlacements_of_collapse
    (L R : ∀ n, OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (X n).surface.carrier)
    (G : ℕ → SL(2, ℂ)) (hG : ∀ n z, R n ((G n : GL (Fin 2) ℂ) • z) = L n z)
    {a b : OnePoint ℂ}
    (hf : ∀ (z : ℕ → OnePoint ℂ) {z₀ : OnePoint ℂ}, Tendsto z atTop (𝓝 z₀) → z₀ ≠ a →
      Tendsto (fun n => (G n : GL (Fin 2) ℂ) • z n) atTop (𝓝 b))
    (hr : ∀ (z : ℕ → OnePoint ℂ) {z₀ : OnePoint ℂ}, Tendsto z atTop (𝓝 z₀) → z₀ ≠ b →
      Tendsto (fun n => ((G n)⁻¹ : GL (Fin 2) ℂ) • z n) atTop (𝓝 a)) :
    Nonempty (SphereNodePlacements L R a b) := by
  obtain ⟨C, hC⟩ := Thurston.exists_sphere_sl_smul_eq_zero a
  obtain ⟨D, hD⟩ := Thurston.exists_sphere_sl_smul_eq_zero b
  let H (n : ℕ) := D * G n * C⁻¹
  obtain ⟨hf', hr'⟩ := Thurston.recentered_sphere_transition_collapse G C D hC hD hf hr
  obtain ⟨hc, hp, hq, ht⟩ := Thurston.tendsto_mobius_plumbing_of_collapse H hf'
    (hr' (fun _ => OnePoint.infty) tendsto_const_nhds (by simp))
  let p (n : ℕ) := -((H n : Matrix (Fin 2) (Fin 2) ℂ) 1 1 / (H n : Matrix (Fin 2) (Fin 2) ℂ) 1 0)
  let q (n : ℕ) := (H n : Matrix (Fin 2) (Fin 2) ℂ) 0 0 / (H n : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  let t (n : ℕ) := (H n : Matrix (Fin 2) (Fin 2) ℂ) 0 1 / (H n : Matrix (Fin 2) (Fin 2) ℂ) 1 0 -
    q n * ((H n : Matrix (Fin 2) (Fin 2) ℂ) 1 1 / (H n : Matrix (Fin 2) (Fin 2) ℂ) 1 0)
  let C' := (Diffeomorph.constSmul 𝓘(ℂ) ω (C : GL (Fin 2) ℂ) :
    OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ).symm
  let D' := (Diffeomorph.constSmul 𝓘(ℂ) ω (D : GL (Fin 2) ℂ) :
    OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ).symm
  have hRead (n : ℕ) (z : OnePoint ℂ) :
      R n (D' ((H n : GL (Fin 2) ℂ) • z)) = L n (C' z) := by
    simp only [D', C', Diffeomorph.constSmul_symm_apply]
    simp only [H, map_mul, map_inv, mul_smul, inv_smul_smul]
    exact hG _ _
  refine ⟨{
    source := C', target := D'
    source_zero := ?_, target_zero := ?_
    leftCentre := p, rightCentre := q, parameter := t
    left_tendsto := hp, right_tendsto := hq, parameter_tendsto := ht
    parameter_nonzero := ?_, coordinates := ?_, coordinate_relation := ?_ }⟩
  · simp only [C', Diffeomorph.constSmul_symm_apply]
    rw [← hC, inv_smul_smul]
  · simp only [D', Diffeomorph.constSmul_symm_apply]
    rw [← hD, inv_smul_smul]
  · filter_upwards [hc] with n hn
    simpa only [t, q, Matrix.SpecialLinearGroup.coe_GL_coe_matrix] using
      Thurston.mobius_plumbing_parameter_ne_zero (H n : GL (Fin 2) ℂ) hn
  · filter_upwards [hc] with n hn z hz
    have he : (H n : GL (Fin 2) ℂ) • ((p n + z : ℂ) : OnePoint ℂ) =
        ((q n + t n / z : ℂ) : OnePoint ℂ) := by
      simpa only [p, q, t, Matrix.SpecialLinearGroup.coe_GL_coe_matrix] using
        Thurston.mobius_smul_in_plumbing_coordinates (H n : GL (Fin 2) ℂ) hn hz
    exact (hRead n _).symm.trans (congrArg (R n ∘ D') he)
  · filter_upwards [hc] with n hn z w h
    have he := (D').injective ((R n).injective ((hRead n _).trans h))
    exact Thurston.mobius_plumbing_coordinates_of_eq (H n : GL (Fin 2) ℂ) hn z w he


namespace SphereNodePlacements

variable
    {L R : ∀ n, OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (X n).surface.carrier}
    {a b : OnePoint ℂ} (N : SphereNodePlacements L R a b)

/-- The fixed coordinate disc about the attachment on the left component. -/
def sourceDisc (r : ℝ) : Set (OnePoint ℂ) :=
  N.source '' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball 0 r)

/-- The fixed coordinate disc about the attachment on the right component. -/
def targetDisc (r : ℝ) : Set (OnePoint ℂ) :=
  N.target '' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball 0 r)

theorem isOpen_sourceDisc (r : ℝ) : IsOpen (N.sourceDisc r) :=
  N.source.toHomeomorph.isOpenMap _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball)

theorem isOpen_targetDisc (r : ℝ) : IsOpen (N.targetDisc r) :=
  N.target.toHomeomorph.isOpenMap _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball)

theorem mem_sourceDisc {r : ℝ} (hr : 0 < r) : a ∈ N.sourceDisc r :=
  ⟨_, ⟨0, Metric.mem_ball_self hr, rfl⟩, N.source_zero⟩

theorem mem_targetDisc {r : ℝ} (hr : 0 < r) : b ∈ N.targetDisc r :=
  ⟨_, ⟨0, Metric.mem_ball_self hr, rfl⟩, N.target_zero⟩

/-- The overlap of sufficiently small fixed discs at the two
attachments lies in the deep middle of the moving neck. -/
theorem eventually_overlap_subset_trimmed (c : ℝ) (hc : 0 < c) (T : ℝ) :
    let d := c / Real.exp T / 2
    ∀ᶠ n in atTop, L n '' N.sourceDisc d ∩ R n '' N.targetDisc d ⊆
      (fun z : ℂ => L n (N.source ((N.leftCentre n + z : ℂ) : OnePoint ℂ))) ''
        {z | Real.exp T * (‖N.parameter n‖ / c) < ‖z‖ ∧ ‖z‖ < c / Real.exp T} := by
  intro d
  have hd : 0 < d := half_pos (div_pos hc (Real.exp_pos _))
  have hp := N.left_tendsto.eventually (Metric.ball_mem_nhds 0 hd)
  have hq := N.right_tendsto.eventually (Metric.ball_mem_nhds 0 hd)
  filter_upwards [N.coordinate_relation, hp, hq] with n hn hp hq x hx
  obtain ⟨⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, hl⟩, ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, hr⟩⟩ := hx
  let z := u - N.leftCentre n
  let w := v - N.rightCentre n
  have hL : N.leftCentre n + z = u := by dsimp [z]; ring
  have hR : N.rightCentre n + w = v := by dsimp [w]; ring
  have he : L n (N.source ((N.leftCentre n + z : ℂ) : OnePoint ℂ)) =
      R n (N.target ((N.rightCentre n + w : ℂ) : OnePoint ℂ)) := by rw [hL, hR, hl, hr]
  obtain ⟨hz, hw⟩ := hn z w he
  have hNorm (f g : ℂ) (hf : f ∈ Metric.ball 0 d) (hg : g ∈ Metric.ball 0 d) :
      ‖f - g‖ < c / Real.exp T :=
    (norm_sub_le _ _).trans_lt (by dsimp [d] at hf hg; linarith [mem_ball_zero_iff.1 hf, mem_ball_zero_iff.1 hg])
  exact ⟨z, (Thurston.plumbing_trimmed_norm_iff hz hw hc).1 ⟨hNorm u _ hu hp, hNorm v _ hv hq⟩,
    by change L n (N.source ((N.leftCentre n + z : ℂ) : OnePoint ℂ)) = x; rw [hL, hl]⟩

/-- The moving neck is contained in the overlap of the two fixed
coordinate discs of twice the cutoff radius. -/
theorem eventually_annulus_subset_overlap (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n in atTop,
      (fun z : ℂ => L n (N.source ((N.leftCentre n + z : ℂ) : OnePoint ℂ))) ''
        {z | ‖N.parameter n‖ / c < ‖z‖ ∧ ‖z‖ < c} ⊆
      L n '' N.sourceDisc (2 * c) ∩ R n '' N.targetDisc (2 * c) := by
  have hp := N.left_tendsto.eventually (Metric.ball_mem_nhds 0 hc)
  have hq := N.right_tendsto.eventually (Metric.ball_mem_nhds 0 hc)
  filter_upwards [N.coordinates, hp, hq] with n hg hp hq x hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hz₀ : 0 < ‖z‖ := (div_nonneg (norm_nonneg _) hc.le).trans_lt hz.1
  have hW : ‖N.parameter n / z‖ < c := by
    rw [norm_div, div_lt_iff₀ hz₀]
    simpa only [mul_comm] using (div_lt_iff₀ hc).1 hz.1
  have hNorm (u v : ℂ) (hu : u ∈ Metric.ball 0 c) (hv : ‖v‖ < c) :
      u + v ∈ Metric.ball 0 (2 * c) := by
    rw [mem_ball_zero_iff]
    exact (norm_add_le _ _).trans_lt (by linarith [mem_ball_zero_iff.1 hu])
  exact ⟨⟨_, ⟨_, ⟨_, hNorm _ _ hp hz.2, rfl⟩, rfl⟩, rfl⟩,
    ⟨_, ⟨_, ⟨_, hNorm _ _ hq hW, rfl⟩, rfl⟩, (hg z (norm_pos_iff.1 hz₀)).symm⟩⟩


/-- Every node admits a positive cutoff for which all sufficiently late
plumbing annuli are defined and avoid the marked points. -/
theorem exists_mark_free_sphere_cutoff
    {V : Type*} {A : Finset S} (u : V → A → OnePoint ℂ) (a : V → V → OnePoint ℂ)
    {i j : V} (hAdj : Thurston.sphereAttachmentAdjacent u a i j)
    {L R : ∀ n, OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (X n).surface.carrier}
    (N : SphereNodePlacements L R (a i j) (a j i))
    (hL : ∀ k : A, Tendsto (fun n => (L n).symm ((X n).marking k)) atTop (𝓝 (u i k)))
    (hR : ∀ k : A, Tendsto (fun n => (R n).symm ((X n).marking k)) atTop (𝓝 (u j k))) :
    ∃ c > 0, ∀ᶠ n in atTop, N.parameter n ≠ 0 ∧ ‖N.parameter n‖ < c * c ∧
      (fun z : ℂ => L n (N.source ((N.leftCentre n + z : ℂ) : OnePoint ℂ))) ''
        {z | ‖N.parameter n‖ / c < ‖z‖ ∧ ‖z‖ < c} ⊆ ((X n).marking '' (A : Set S))ᶜ := by
  let F (v : V) (p : OnePoint ℂ) := range (u v) \ {p}
  have hClosed (v : V) (p : OnePoint ℂ) : IsClosed (F v p) :=
    ((Set.finite_range (u v)).subset sdiff_subset).isClosed
  let f (z : ℂ) := N.source (z : OnePoint ℂ)
  let g (z : ℂ) := N.target (z : OnePoint ℂ)
  have hf : Continuous f := N.source.continuous.comp OnePoint.continuous_coe
  have hg : Continuous g := N.target.continuous.comp OnePoint.continuous_coe
  let W := f ⁻¹' (F i (a i j))ᶜ ∩ g ⁻¹' (F j (a j i))ᶜ
  have hW : IsOpen W := (((hClosed _ _).isOpen_compl).preimage hf).inter
    (((hClosed _ _).isOpen_compl).preimage hg)
  have hZero : (0 : ℂ) ∈ W := by
    change f 0 ∉ F i (a i j) ∧ g 0 ∉ F j (a j i)
    simp [f, g, F, N.source_zero, N.target_zero]
  obtain ⟨r, hr, hWr⟩ := Metric.isOpen_iff.1 hW _ hZero
  let c := r / 4
  have hc : 0 < c := by positivity
  have hBall : Metric.closedBall (0 : ℂ) (2 * c) ⊆ W :=
    (Metric.closedBall_subset_ball (by dsimp [c]; linarith)).trans hWr
  have hSource : closure (N.sourceDisc (2 * c)) ⊆ f '' Metric.closedBall (0 : ℂ) (2 * c) := by
    rw [SphereNodePlacements.sourceDisc, image_image]
    apply closure_minimal (image_mono Metric.ball_subset_closedBall)
    exact ((isCompact_closedBall _ _).image hf).isClosed
  have hTarget : closure (N.targetDisc (2 * c)) ⊆ g '' Metric.closedBall (0 : ℂ) (2 * c) := by
    rw [SphereNodePlacements.targetDisc, image_image]
    apply closure_minimal (image_mono Metric.ball_subset_closedBall)
    exact ((isCompact_closedBall _ _).image hg).isClosed
  have hMarkL : ∀ᶠ n in atTop, ∀ k : A, (L n).symm ((X n).marking k) ∈ N.sourceDisc (2 * c) →
      u i k = a i j := by
    apply eventually_all.2
    intro k
    by_cases hk : u i k = a i j
    · exact Eventually.of_forall fun _ _ => hk
    · have hk' : u i k ∉ closure (N.sourceDisc (2 * c)) := by
        intro h
        obtain ⟨z, hz, he⟩ := hSource h
        have hAvoid := (hBall hz).1
        exact hAvoid ⟨⟨k, he.symm⟩, fun heq => hk (he.symm.trans heq)⟩
      filter_upwards [(hL k).eventually (isClosed_closure.isOpen_compl.mem_nhds hk')] with n hn h
      exact (hn (subset_closure h)).elim
  have hMarkR : ∀ᶠ n in atTop, ∀ k : A, (R n).symm ((X n).marking k) ∈ N.targetDisc (2 * c) →
      u j k = a j i := by
    apply eventually_all.2
    intro k
    by_cases hk : u j k = a j i
    · exact Eventually.of_forall fun _ _ => hk
    · have hk' : u j k ∉ closure (N.targetDisc (2 * c)) := by
        intro h
        obtain ⟨z, hz, he⟩ := hTarget h
        have hAvoid := (hBall hz).2
        exact hAvoid ⟨⟨k, he.symm⟩, fun heq => hk (he.symm.trans heq)⟩
      filter_upwards [(hR k).eventually (isClosed_closure.isOpen_compl.mem_nhds hk')] with n hn h
      exact (hn (subset_closure h)).elim
  have hT := N.parameter_tendsto.eventually (Metric.ball_mem_nhds 0 (mul_pos hc hc))
  refine ⟨c, hc, ?_⟩
  filter_upwards [N.eventually_annulus_subset_overlap c hc, N.parameter_nonzero, hT, hMarkL, hMarkR]
    with n hn ht hSize hl hr
  refine ⟨ht, mem_ball_zero_iff.1 hSize, fun x hx => ?_⟩
  rintro ⟨k, hk, rfl⟩
  obtain ⟨⟨z, hz, hz'⟩, ⟨w, hw, hw'⟩⟩ := hn hx
  have hz'' : (L n).symm ((X n).marking k) = z := by
    rw [← hz', (L n).symm_apply_apply]
  have hw'' : (R n).symm ((X n).marking k) = w := by
    rw [← hw', (R n).symm_apply_apply]
  exact disjoint_left.1 hAdj.2 (hl ⟨k, hk⟩ (hz''.symm ▸ hz)) (hr ⟨k, hk⟩ (hw''.symm ▸ hw))

end SphereNodePlacements

end TranscendentalThurston
