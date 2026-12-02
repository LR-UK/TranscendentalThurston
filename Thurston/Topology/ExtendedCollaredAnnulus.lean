module

public import Thurston.Topology.HolomorphicAnnulusEnds
public import Thurston.Topology.InjectiveNearCompact
public import LiZhongQC.Lemmas.Conformal

@[expose] public section

/-! # Analytic continuation across both boundary curves of an annulus -/

open Set Function Metric Filter Topology LiZhongQC

noncomputable section

namespace Thurston

private theorem round_boundary_disjoint (R : ℝ) (i : Bool) :
    Disjoint (annulus 1 R) (sphere (0 : ℂ) (if i then (1 : ℝ) else R)) := by
  rw [disjoint_left]
  intro z hz hs
  have h := mem_sphere_zero_iff_norm.1 hs
  cases i
  · exact hz.2.ne h
  · exact hz.1.ne' h

private theorem round_boundaries_disjoint {R : ℝ} (hR : 1 < R)
    {i j : Bool} (hij : i ≠ j) :
    Disjoint (sphere (0 : ℂ) (if i then (1 : ℝ) else R))
      (sphere 0 (if j then (1 : ℝ) else R)) := by
  rw [disjoint_left]
  intro z hz hw
  have h := (mem_sphere_zero_iff_norm.1 hz).symm.trans (mem_sphere_zero_iff_norm.1 hw)
  cases i <;> cases j <;> simp_all

/-- An analytic collar on each boundary of a planar annulus extends the
inverse of its uniformisation to a larger round annulus. An ambient open
set containing the closed annulus can be imposed on the extended image. -/
theorem exists_extended_collared_annulus
    {W V : Set ℂ} {C : Bool → Set ℂ} (D : ∀ i, PlanarAnnularCollar W (C i))
    (hW : IsOpen W) (hV : IsOpen V)
    (hK : IsCompact (W ∪ C false ∪ C true)) (hKV : W ∪ C false ∪ C true ⊆ V)
    (hDis : Disjoint ((D false).e '' annulus (D false).low (D false).high)
      ((D true).e '' annulus (D true).low (D true).high))
    {R : ℝ} (hR : 1 < R) {f : ℂ → ℂ}
    (hf : IsHomeomorphOnto f W (annulus 1 R)) (hfd : DifferentiableOn ℂ f W) :
    ∃ p : Bool → Bool, Function.Injective p ∧ ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ R < b ∧
      ∃ E : ℂ → ℂ, DifferentiableOn ℂ E (annulus a b) ∧ InjOn E (annulus a b) ∧
        MapsTo E (annulus a b) V ∧
        ∀ i, E '' sphere 0 (if p i then (1 : ℝ) else R) = C i := by
  classical
  obtain ⟨p, hp, he⟩ := exists_holomorphic_end_extensions D hK hR hf hfd
  choose a b ha₀ ha₁ hb₁ hAb G hGd hGi hGe hGS using he
  let A (i : Bool) := annulus (a i) (b i)
  let U (i : Bool) := (D i).e '' A i
  let I (i : Bool) := invFunOn (D i).e (A i)
  let J (i : Bool) := G i ∘ I i
  let K := W ∪ C false ∪ C true
  let K' := W ∪ U false ∪ U true
  have hAo (i : Bool) : IsOpen (A i) := isOpen_annulus _ _
  have hAC (i : Bool) : IsConformalOnto (D i).e (A i) (U i) :=
    ⟨(D i).holo.mono (hAb i), (D i).inj.mono (hAb i), rfl⟩
  have hId (i : Bool) : DifferentiableOn ℂ (I i) (U i) := ((hAC i).symm (hAo i)).1
  have hIi (i : Bool) : InjOn (I i) (U i) := ((hAC i).symm (hAo i)).2.1
  have hIm (i : Bool) : MapsTo (I i) (U i) (A i) := fun _ hx => invFunOn_mem hx
  have hUo (i : Bool) : IsOpen (U i) := (hAC i).isOpen (hAo i)
  have hJd (i : Bool) : DifferentiableOn ℂ (J i) (U i) := (hGd i).comp (hId i) (hIm i)
  have hJi (i : Bool) : InjOn (J i) (U i) := (hGi i).comp (hIi i) (hIm i)
  have hUd : Disjoint (U false) (U true) :=
    hDis.mono (image_mono (hAb false)) (image_mono (hAb true))
  have hSA (i : Bool) : sphere (0 : ℂ) 1 ⊆ A i := by
    intro z hz
    have hh := mem_sphere_zero_iff_norm.1 hz
    exact ⟨hh ▸ ha₁ i, hh ▸ hb₁ i⟩
  have hCU (i : Bool) : C i ⊆ U i := (D i).image_circle.symm.subset.trans (image_mono (hSA i))
  have hJu (i : Bool) : EqOn (J i) f (U i ∩ W) := by
    rintro x ⟨⟨z, hz, rfl⟩, hx⟩
    have hz' := ((D i).interior_iff z (hAb i hz)).1 hx
    change G i (invFunOn (D i).e (A i) ((D i).e z)) = f ((D i).e z)
    rw [(hAC i).2.1.leftInvOn_invFunOn hz]
    exact hGe i ⟨hz', hz.2⟩
  have hJC (i : Bool) : J i '' C i = sphere 0 (if p i then (1 : ℝ) else R) := by
    rw [← (D i).image_circle, image_image, ← hGS i]
    apply EqOn.image_eq
    intro z hz
    exact congrArg (G i) ((hAC i).2.1.leftInvOn_invFunOn (hSA i hz))
  let F := W.piecewise f ((U false).piecewise (J false) (J true))
  have hFW : EqOn F f W := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have hFU (i : Bool) : EqOn F (J i) (U i) := by
    intro x hx
    by_cases hxW : x ∈ W
    · exact (hFW hxW).trans (hJu i ⟨hx, hxW⟩).symm
    · simp only [F, piecewise_eq_of_notMem _ _ _ hxW]
      cases i
      · exact piecewise_eq_of_mem _ _ _ hx
      · exact piecewise_eq_of_notMem _ _ _ (fun h => disjoint_left.1 hUd h hx)
  have hFC (i : Bool) : F '' C i = sphere 0 (if p i then (1 : ℝ) else R) :=
    ((hFU i).mono (hCU i)).image_eq.trans (hJC i)
  have hFR : F '' W = annulus 1 R := hFW.image_eq.trans hf.2.2.1
  have hMapA : MapsTo F W (annulus 1 R) := hFR ▸ mapsTo_image F W
  have hMapC (i : Bool) : MapsTo F (C i) (sphere 0 (if p i then (1 : ℝ) else R)) :=
    hFC i ▸ mapsTo_image F (C i)
  have hFIW : InjOn F W := hf.2.1.congr hFW.symm
  have hFIC (i : Bool) : InjOn F (C i) := ((hJi i).congr (hFU i).symm).mono (hCU i)
  have hCross (i : Bool) (x y : ℂ) (hx : x ∈ W) (hy : y ∈ C i) (hxy : F x = F y) : False :=
    disjoint_left.1 (round_boundary_disjoint R (p i)) (hMapA hx) (hxy.symm ▸ hMapC i hy)
  have hCross' (x y : ℂ) (hx : x ∈ C false) (hy : y ∈ C true) (hxy : F x = F y) : False :=
    disjoint_left.1 (round_boundaries_disjoint hR (fun h => Bool.false_ne_true (hp h)))
      (hMapC false hx) (hxy.symm ▸ hMapC true hy)
  have hFI : InjOn F K := by
    intro x hx y hy hxy
    rcases hx with (xW | xC) | xD <;> rcases hy with (yW | yC) | yD
    · exact hFIW xW yW hxy
    · exact (hCross _ _ _ xW yC hxy).elim
    · exact (hCross _ _ _ xW yD hxy).elim
    · exact (hCross _ _ _ yW xC hxy.symm).elim
    · exact hFIC _ xC yC hxy
    · exact (hCross' _ _ xC yD hxy).elim
    · exact (hCross _ _ _ yW xD hxy.symm).elim
    · exact (hCross' _ _ yC xD hxy.symm).elim
    · exact hFIC _ xD yD hxy
  have hKK' : K ⊆ K' := union_subset_union (union_subset_union subset_rfl (hCU false)) (hCU true)
  have hK'o : IsOpen K' := (hW.union (hUo false)).union (hUo true)
  have hFd (x : ℂ) (hx : x ∈ K') : DifferentiableAt ℂ F x := by
    rcases hx with (hx | hx) | hx
    · exact ((hfd x hx).differentiableAt (hW.mem_nhds hx)).congr_of_eventuallyEq
        (Filter.mem_of_superset (hW.mem_nhds hx) fun _ hy => hFW hy)
    · exact ((hJd false x hx).differentiableAt ((hUo false).mem_nhds hx)).congr_of_eventuallyEq
        (Filter.mem_of_superset ((hUo false).mem_nhds hx) fun _ hy => hFU false hy)
    · exact ((hJd true x hx).differentiableAt ((hUo true).mem_nhds hx)).congr_of_eventuallyEq
        (Filter.mem_of_superset ((hUo true).mem_nhds hx) fun _ hy => hFU true hy)
  obtain ⟨U', hU'o, hKU', hFU'⟩ := exists_open_injOn_of_compact hK hFI
    (fun x hx => (hFd x (hKK' hx)).continuousAt) (by
      intro x hx
      rcases hx with (hx | hx) | hx
      · exact ⟨W, hW.mem_nhds hx, hFIW⟩
      · exact ⟨U false, (hUo false).mem_nhds (hCU false hx), (hJi false).congr (hFU false).symm⟩
      · exact ⟨U true, (hUo true).mem_nhds (hCU true hx), (hJi true).congr (hFU true).symm⟩)
  let V' := U' ∩ K' ∩ V
  have hV'o : IsOpen V' := (hU'o.inter hK'o).inter hV
  have hKV' : K ⊆ V' := fun _ hx => ⟨⟨hKU' hx, hKK' hx⟩, hKV hx⟩
  have hF' : IsConformalOnto F V' (F '' V') :=
    ⟨fun x hx => (hFd x hx.1.2).differentiableWithinAt, hFU'.mono (fun _ hx => hx.1.1), rfl⟩
  have hF'o : IsOpen (F '' V') := hF'.isOpen hV'o
  have hFV (i : Bool) : sphere 0 (if p i then (1 : ℝ) else R) ⊆ F '' V' := by
    rw [← hFC i]
    exact image_mono fun x hx => hKV' (by
      cases i
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx)
  have h₁ : sphere (0 : ℂ) 1 ⊆ F '' V' := by
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective hp true
    simpa [hi] using hFV i
  have h₂ : sphere (0 : ℂ) R ⊆ F '' V' := by
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective hp false
    simpa [hi] using hFV i
  have h₃ : annulus 1 R ⊆ F '' V' := by
    rw [← hFR]
    exact image_mono fun _ hx => hKV' (Or.inl (Or.inl hx))
  obtain ⟨l, u, hl₀, hl, hu, hL⟩ := exists_round_annulus_subset_open_of_sphere_subset hF'o one_pos h₁
  obtain ⟨v, w, hv₀, hv, hw, hH⟩ :=
    exists_round_annulus_subset_open_of_sphere_subset hF'o (zero_lt_one.trans hR) h₂
  have hFull : annulus l w ⊆ F '' V' := by
    intro z hz
    by_cases hlow : ‖z‖ ≤ 1
    · exact hL ⟨hz.1, hlow.trans_lt hu⟩
    by_cases hhigh : R ≤ ‖z‖
    · exact hH ⟨hv.trans_le hhigh, hz.2⟩
    exact h₃ ⟨lt_of_not_ge hlow, lt_of_not_ge hhigh⟩
  let E := invFunOn F V'
  have hE := hF'.symm hV'o
  refine ⟨p, hp, l, w, hl₀, hl, hw, E, hE.1.mono hFull, hE.2.1.mono hFull, ?_, ?_⟩
  · exact fun _ hz => (invFunOn_mem (hFull hz)).2
  · intro i
    rw [← hFC i, image_image]
    calc
      (E ∘ F) '' C i = id '' C i := by
        apply EqOn.image_eq
        intro x hx
        apply hF'.2.1.leftInvOn_invFunOn
        apply hKV'
        cases i
        · exact Or.inl (Or.inr hx)
        · exact Or.inr hx
      _ = C i := image_id _

end Thurston
