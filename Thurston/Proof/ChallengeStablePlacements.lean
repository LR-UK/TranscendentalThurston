module

public import Thurston.Proof.ChallengeStableEnds
public import Thurston.Proof.StableOpenWindow
public import Thurston.Levy.StableConformalPlacements

@[expose] public section

open Set Filter Function Metric Topology TopologicalSpace LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
  {P : SurfacePredicates.{u}} {X : ℕ → MarkedSurface P S} {A : Set S}

/-- Restrict the moving and reference charts to the complements of the
marks and the ends. The reference compact core and the moving chart still
agree in the same marking. The chosen basepoint lies in every core after
discarding a finite prefix. -/
def StableComponent.nativePlacements (K : StableComponent P A X) [T2Space K.limit.carrier]
    (V : ∀ n, Opens (X n).surface.carrier)
    (hV : ∀ n z, K.place n z ∈ V n)
    (b : puncturedOpens K.ends) (hb : ∀ n, (b : K.limit.carrier) ∈ K.core n) :
    Thurston.StableConformalPlacements (X := fun n => V n) b := by
  classical
  let U := puncturedOpens K.ends
  have avoid (a : U) : (a : K.limit.carrier) ∉ K.ends := by
    simpa [U, puncturedOpens] using a.2
  let core (n : ℕ) := (Subtype.val : U → K.limit.carrier) ⁻¹' K.core n
  let incl (n : ℕ) (x : core n) : K.core n := ⟨x.1.1, x.2⟩
  let place (n : ℕ) : C(core n, V n) :=
    ⟨fun z => ⟨K.place n (incl n z), hV n (incl n z)⟩,
      ((K.place n).continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _⟩
  have chartEq (a z : U) : chartAt ℂ a z = chartAt ℂ (a : K.limit.carrier) (z : K.limit.carrier) :=
    (s32w_opens_chart_facts U a).2.1 z
  have hSmall (a : U) : ∃ r > 0,
      closedBall (chartAt ℂ a a) r ⊆ (chartAt ℂ a).target ∩
        ball (chartAt ℂ (a : K.limit.carrier) (a : K.limit.carrier)) (K.radius a) := by
    have hOpen : IsOpen ((chartAt ℂ a).target ∩
        ball (chartAt ℂ (a : K.limit.carrier) (a : K.limit.carrier)) (K.radius a)) :=
      (chartAt ℂ a).open_target.inter isOpen_ball
    have hMem : chartAt ℂ a a ∈ (chartAt ℂ a).target ∩
        ball (chartAt ℂ (a : K.limit.carrier) (a : K.limit.carrier)) (K.radius a) :=
      ⟨(chartAt ℂ a).map_source (mem_chart_source ℂ a),
        (chartEq a a).symm ▸ mem_ball_self (K.radius_pos a (avoid a))⟩
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (hOpen.mem_nhds hMem)
    exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans h⟩
  choose radius radius_pos radius_small using hSmall
  let W (a : U) := ball (chartAt ℂ a a) (radius a)
  have target (a : U) : W a ⊆ (chartAt ℂ a).target :=
    ball_subset_closedBall.trans ((radius_small a).trans inter_subset_left)
  have sourceWindow (a : U) : W a ⊆
      ball (chartAt ℂ (a : K.limit.carrier) (a : K.limit.carrier)) (K.radius a) :=
    ball_subset_closedBall.trans ((radius_small a).trans inter_subset_right)
  let coord (n : ℕ) (a : U) :=
    Thurston.codRestrictOpens U (K.coordinate n a) b
  let chart (n : ℕ) (a : U) :=
    Thurston.codRestrictOpens (V n) (K.movingChart n a) (place n ⟨b, hb n⟩)
  have eventualChart (a : U) :
      ∀ᶠ n in atTop, ∀ z ∈ W a, K.movingChart n a z ∈ V n := by
    filter_upwards [K.coordinate_agreement a (avoid a)
      (closedBall (chartAt ℂ a a) (radius a)) (isCompact_closedBall _ _)
      ((radius_small a).trans inter_subset_right)] with n hn
    obtain ⟨hcore, -, -, hRead⟩ := hn
    intro z hz
    rw [← hRead z (ball_subset_closedBall hz)]
    exact hV _ _
  have agreement (a : U) (L : Set ℂ) (hL : IsCompact L) (hLW : L ⊆ W a) :
      ∀ᶠ n in atTop, ∃ hcore : MapsTo (K.coordinate n a) L (K.core n),
        (∀ z ∈ L, (coord n a z : K.limit.carrier) = K.coordinate n a z) ∧
        ContinuousOn (K.coordinate n a) L ∧
        (∀ z ∈ L, K.coordinate n a z ∈ (chartAt ℂ (a : K.limit.carrier)).source) ∧
        ∀ z (hz : z ∈ L), K.place n ⟨K.coordinate n a z, hcore hz⟩ = K.movingChart n a z := by
    filter_upwards [K.coordinate_agreement a (avoid a) L hL (hLW.trans (sourceWindow a))] with n hn
    obtain ⟨hcore, hc, hs, he⟩ := hn
    exact ⟨hcore, fun z hz => Thurston.val_codRestrictOpens (K.core_avoids_ends n (hcore hz)),
      hc, hs, he⟩
  refine
    { core := core
      exhausts := ?_
      base_mem := hb
      place := place
      injective := ?_
      radius := radius
      radius_pos := radius_pos
      radius_chart := fun a => (radius_small a).trans inter_subset_left
      chart := chart
      holomorphic := ?_
      chart_injective := ?_
      coordinate := coord
      coordinate_mem := ?_
      coordinate_eq := ?_
      coordinate_continuous := ?_
      coordinate_centre := ?_
      coordinate_limit := ?_
      transition := ?_ }
  · intro L hL
    have hSub : (Subtype.val : U → K.limit.carrier) '' L ⊆ (K.ends : Set K.limit.carrier)ᶜ :=
      fun _ ⟨x, _, he⟩ => he ▸ (avoid x)
    filter_upwards [K.exhausts _ hSub (hL.image continuous_subtype_val)] with n hn z hz
    exact hn (mem_image_of_mem _ hz)
  · filter_upwards [K.injective] with n hn z w h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : K.core n => (x : K.limit.carrier)) (hn (congrArg Subtype.val h))
  · intro a
    filter_upwards [K.movingChart_holomorphic a (avoid a), eventualChart a] with n hn hVn z hz
    have hz' := sourceWindow a hz
    exact Thurston.mdifferentiableAt_codRestrictOpens _ isOpen_ball hVn hz
      ((hn.1 z hz').mdifferentiableAt (isOpen_ball.mem_nhds hz'))
  · intro a
    filter_upwards [K.movingChart_holomorphic a (avoid a), eventualChart a] with n hn hVn z hz w hw h
    exact hn.2 (sourceWindow a hz) (sourceWindow a hw)
      ((Thurston.val_codRestrictOpens (hVn z hz)).symm.trans
        ((congrArg Subtype.val h).trans (Thurston.val_codRestrictOpens (hVn w hw))))
  · intro a L hL hLW
    filter_upwards [agreement a L hL hLW] with n hn z hz
    obtain ⟨hcore, hRead, -, hs, -⟩ := hn
    refine ⟨?_, ?_⟩
    · change (coord n a z : K.limit.carrier) ∈ K.core n
      rw [hRead z hz]
      exact hcore hz
    · rw [(s32w_opens_chart_facts U a).2.2]
      change (coord n a z : K.limit.carrier) ∈ (chartAt ℂ (a : K.limit.carrier)).source
      rw [hRead z hz]
      exact hs z hz
  · intro a L hL hLW
    filter_upwards [agreement a L hL hLW, eventualChart a] with n hn hVn
    obtain ⟨hcore, hRead, -, -, hEq⟩ := hn
    have h : MapsTo (coord n a) L (core n) := by
      intro z hz
      change (coord n a z : K.limit.carrier) ∈ K.core n
      rw [hRead z hz]
      exact hcore hz
    refine ⟨h, fun z hz => Subtype.ext ?_⟩
    have hInc : incl n ⟨coord n a z, h hz⟩ =
        (⟨K.coordinate n a z, hcore hz⟩ : K.core n) := Subtype.ext (hRead z hz)
    change K.place n (incl n ⟨coord n a z, h hz⟩) = (chart n a z : (X n).surface.carrier)
    rw [hInc, hEq z hz]
    exact (Thurston.val_codRestrictOpens (hVn z (hLW hz))).symm
  · intro a L hL hLW
    filter_upwards [agreement a L hL hLW] with n hn
    obtain ⟨-, hRead, hc, -, -⟩ := hn
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact hc.congr hRead
  · intro a
    filter_upwards [K.coordinate_center a (avoid a)] with n hn
    apply Subtype.ext
    change (coord n a (chartAt ℂ a a) : K.limit.carrier) = a.1
    have he : K.coordinate n a (chartAt ℂ a a) = a.1 := by rwa [chartEq]
    exact (Thurston.val_codRestrictOpens (he.symm ▸ (show (a : K.limit.carrier) ∈ U from a.2))).trans he
  · intro a
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2
    intro L hLW hL
    have hLim := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1
      (K.coordinate_limit a (avoid a)) L (hLW.trans (sourceWindow a)) hL
    apply hLim.congr
    filter_upwards [agreement a L hL hLW] with n hn z hz
    obtain ⟨-, hRead, -, -, -⟩ := hn
    change chartAt ℂ (a : K.limit.carrier) (K.coordinate n a z) = chartAt ℂ a (coord n a z)
    rw [chartEq, hRead z hz]
  · intro a a' x hx hx' hxW hxW'
    have hSource := (s32w_opens_chart_facts U a).2.2
    have hSource' := (s32w_opens_chart_facts U a').2.2
    rw [hSource] at hx
    rw [hSource'] at hx'
    obtain ⟨O, v, hO, hxO, hOsub, hLim, hMoving⟩ :=
      K.transition_limit a a' x (avoid a) (avoid a') hx hx'
        (by simpa only [chartEq] using sourceWindow a hxW)
        (by simpa only [chartEq] using sourceWindow a' hxW')
    let e := chartAt ℂ (a : K.limit.carrier)
    let e' := chartAt ℂ (a' : K.limit.carrier)
    let O' := O ∩ W a' ∩ e'.symm ⁻¹' e.source
    have hO't : O ∩ W a' ⊆ e'.target :=
      inter_subset_right.trans (fun z hz => (s32w_opens_chart_facts U a').1 z (target a' hz) |>.1)
    have hO' : IsOpen O' :=
      (e'.continuousOn_symm.mono hO't).isOpen_inter_preimage (hO.inter isOpen_ball) e.open_source
    have hxx : e'.symm (e' x.1) = x.1 := e'.left_inv hx'
    have hxin : chartAt ℂ a' x ∈ O' := by
      refine ⟨⟨?_, hxW'⟩, ?_⟩
      · simpa only [chartEq] using hxO
      · change e'.symm (chartAt ℂ a' x) ∈ e.source
        rwa [chartEq, hxx]
    have hFunction : ContinuousOn (e ∘ e'.symm) O' :=
      (e.continuousOn.comp (e'.continuousOn_symm.mono (inter_subset_left.trans hO't)))
        (fun z hz => hz.2)
    have hValue : (e ∘ e'.symm) (chartAt ℂ a' x) ∈ W a := by
      change e (e'.symm (chartAt ℂ a' x)) ∈ W a
      rwa [chartEq, hxx, ← chartEq a x]
    have hOO : O' ⊆ O := inter_subset_left.trans inter_subset_left
    obtain ⟨Z, hZ, hxZ, hZO', -, hMaps⟩ :=
      Thurston.exists_window_eventually_mapsTo_of_locallyUniform hO' isOpen_ball hFunction
        (hLim.mono hOO) hxin hValue
    have hZsmall : Z ⊆ W a' := hZO'.trans (inter_subset_left.trans inter_subset_right)
    refine ⟨Z, v, hZ, hxZ, hZsmall, ?_, ?_⟩
    · refine (hLim.mono (hZO'.trans hOO)).congr_right fun z hz => ?_
      change e (e'.symm z) = chartAt ℂ a ((chartAt ℂ a').symm z)
      rw [chartEq, (s32w_opens_chart_facts U a').1 z (target a' (hZsmall hz)) |>.2]
    · filter_upwards [hMoving, hMaps, eventualChart a, eventualChart a'] with n hn hm hVa hVa'
      refine ⟨hn.1.mono (hZO'.trans hOO), hm, fun z hz => Subtype.ext ?_⟩
      change (chart n a' z : (X n).surface.carrier) = (chart n a (v n z) : (X n).surface.carrier)
      rw [Thurston.val_codRestrictOpens (hVa' z (hZsmall hz)),
        Thurston.val_codRestrictOpens (hVa (v n z) (hm hz))]
      exact hn.2.2 (hZO'.trans hOO hz)

end TranscendentalThurston


