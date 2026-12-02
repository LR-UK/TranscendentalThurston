module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # Periodic marked labels and recurrent lift arrows for entire maps -/

open Set Function Relation

namespace Thurston

private theorem exists_mem_periodicPts_of_mapsTo_iterate
    {X : Type*} {f : X → X} {S : Set X} (hS : S.Finite) (hne : S.Nonempty)
    {p : ℕ} (hp : 0 < p) (h : MapsTo (f^[p]) S S) :
    (S ∩ periodicPts f).Nonempty := by
  letI : Finite S := hS
  obtain ⟨x, hx⟩ := hne
  let g := f^[p]
  let orb (n : ℕ) : S := ⟨g^[n] x, h.iterate n hx⟩
  obtain ⟨m, n, hmn, he⟩ := Finite.exists_ne_map_eq_of_infinite orb
  have hordered : ∃ a b : ℕ, a < b ∧ orb a = orb b := by
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact ⟨m, n, hlt, he⟩
    · exact ⟨n, m, hgt, he.symm⟩
  obtain ⟨a, b, hab, heq⟩ := hordered
  refine ⟨g^[a] x, (orb a).2, mk_mem_periodicPts (Nat.mul_pos hp (Nat.sub_pos_of_lt hab)) ?_⟩
  change f^[p * (b - a)] (g^[a] x) = g^[a] x
  rw [Function.iterate_mul]
  change g^[b - a] (g^[a] x) = g^[a] x
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le]
  exact congrArg Subtype.val heq.symm

variable {X ι : Type*} {f : X → X} {S : ι → Set X} {L : ι → ι → Type*}

local notation "R" => fun i j => Nonempty (L i j)

private theorem mapsTo_of_lift_path (h : ∀ i j, L i j → MapsTo f (S i) (S j))
    {i j : ι} (p : ReflTransGen R i j) : ∃ n : ℕ, MapsTo (f^[n]) (S i) (S j) := by
  induction p with
  | refl => exact ⟨0, fun _ hx => hx⟩
  | tail _ step ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨l⟩ := step
    refine ⟨n + 1, fun x hx => ?_⟩
    rw [Function.iterate_succ_apply']
    exact h _ _ l (hn hx)

private theorem mapsTo_periodicLabels_of_lift_path
    (h : ∀ i j, L i j → MapsTo f (S i) (S j)) {i j : ι} (p : ReflTransGen R i j) :
    ∃ n : ℕ, MapsTo (f^[n]) (S i ∩ periodicPts f) (S j ∩ periodicPts f) := by
  obtain ⟨n, hn⟩ := mapsTo_of_lift_path h p
  exact ⟨n, fun _ hx => ⟨hn hx.1, (bijOn_periodicPts (f := f)).1.iterate n hx.2⟩⟩

/-- A return along a nonempty path forces a periodic marked label inside
the bounded side of the curve. -/
theorem periodicLabels_nonempty_of_lift_cycle (hfin : ∀ i, (S i).Finite)
    (hne : ∀ i, (S i).Nonempty) (h : ∀ i j, L i j → MapsTo f (S i) (S j))
    {i : ι} (p : TransGen R i i) : (S i ∩ periodicPts f).Nonempty := by
  obtain ⟨j, p', ⟨l⟩⟩ := TransGen.tail'_iff.1 p
  obtain ⟨n, hn⟩ := mapsTo_of_lift_path h p'
  have hret : MapsTo (f^[n + 1]) (S i) (S i) := by
    intro x hx
    rw [iterate_succ_apply']
    exact h _ _ l (hn hx)
  exact exists_mem_periodicPts_of_mapsTo_iterate (hfin i) (hne i) (Nat.succ_pos n) hret

/-- Along a returning lift arrow the periodic labels map onto the
periodic labels inside the target disk. -/
theorem image_periodicLabels_of_returning_lift (hfin : ∀ i, (S i).Finite)
    (h : ∀ i j, L i j → MapsTo f (S i) (S j)) {i j : ι} (l : L i j)
    (p : ReflTransGen R j i) : f '' (S i ∩ periodicPts f) = S j ∩ periodicPts f := by
  let P (k : ι) := S k ∩ periodicPts f
  have hPi : (P i).Finite := (hfin i).subset inter_subset_left
  have hPj : (P j).Finite := (hfin j).subset inter_subset_left
  have hsub : f '' P i ⊆ P j := image_subset_iff.2 fun _ hx =>
    ⟨h _ _ l hx.1, (bijOn_periodicPts (f := f)).1 hx.2⟩
  obtain ⟨n, hn⟩ := mapsTo_periodicLabels_of_lift_path h p
  have hninj : InjOn (f^[n]) (P j) :=
    ((bijOn_periodicPts (f := f)).iterate n).2.1.mono inter_subset_right
  have hle : (P j).ncard ≤ (P i).ncard := by
    rw [← hninj.ncard_image]
    exact ncard_le_ncard (image_subset_iff.2 hn) hPi
  have hfinj : InjOn f (P i) := (bijOn_periodicPts (f := f)).2.1.mono inter_subset_right
  apply eq_of_subset_of_ncard_le hsub _ hPj
  rwa [hfinj.ncard_image]

/-- Two distinct returning lifts over the same target would share the
unique periodic predecessor of a periodic target label. The disjoint
bounded sides of the actual lifts rule this out. -/
theorem subsingleton_returning_lifts (hfin : ∀ i, (S i).Finite)
    (hne : ∀ i, (S i).Nonempty) (h : ∀ i j, L i j → MapsTo f (S i) (S j))
    (hdisj : ∀ j (a b : Σ i, L i j), a ≠ b → Disjoint (S a.1) (S b.1)) (j : ι) :
    Subsingleton {a : Σ i, L i j // ReflTransGen R j a.1} := by
  constructor
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  apply Subtype.ext
  by_contra hne'
  have hret : TransGen R j j := TransGen.tail'_iff.2 ⟨a.1, ha, ⟨a.2⟩⟩
  obtain ⟨y, hy⟩ := periodicLabels_nonempty_of_lift_cycle hfin hne h hret
  obtain ⟨x, hx, hxy⟩ := (image_periodicLabels_of_returning_lift hfin h a.2 ha).symm ▸ hy
  obtain ⟨z, hz, hzy⟩ := (image_periodicLabels_of_returning_lift hfin h b.2 hb).symm ▸ hy
  have he := (bijOn_periodicPts (f := f)).2.1 hx.2 hz.2 (hxy.trans hzy.symm)
  exact disjoint_left.1 (hdisj j a b hne') hx.1 (he.symm ▸ hz.1)

end Thurston
