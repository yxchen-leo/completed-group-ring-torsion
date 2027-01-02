module

public import ExteriorRows
public import FlatCut

/-!
A direct proof of exactness of the exterior Koszul complex of a weakly
regular list in every positive degree. No finiteness or separation
assumption on the coefficient ring is needed.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior.Rows
open Module
variable {R P I : Type} [CommRing R] [AddCommGroup P] [Module R P]
    (e : Basis I R P) (d : P →ₗ[R] R)
local notation "Λ" n:max => (⋀[R]^n P)

open RingTheory.Sequence DiagonalRegular

/-- Identify the image in degree zero with the concrete ideal of entries. -/
theorem at_zero (s : List I) (w : Λ 0) :
    exteriorPower.zeroEquiv R P w ∈ Ideal.ofList (s.map (d ∘ e)) ↔
      ∃ z ∈ space e s 1, boundary d 0 z = w := by
  induction s using List.reverseRecOn generalizing w with
  | nil =>
    rw [List.map_nil,Ideal.ofList_nil,Submodule.mem_bot,
      map_eq_zero_iff _ (exteriorPower.zeroEquiv R P).injective,initial]
    simp [eq_comm]
  | append_singleton s i ih =>
    let c := exteriorPower.zeroEquiv R P
    rw [List.map_append,List.map_singleton,Ideal.ofList_append,Ideal.ofList_singleton,
      Function.comp_apply,Submodule.mem_sup]
    constructor
    · rintro ⟨u,hu,v,hv,he⟩
      obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hv
      obtain ⟨z,hz,hz'⟩ := (ih (c.symm u)).mp (by rw [c.apply_symm_apply];exact hu)
      refine ⟨z + prepend 0 (e i) (c.symm r),
        Submodule.add_mem _ (previous e s i _ hz)
          (last_pre e s i 0 (by rw [all_zero];trivial)),c.injective ?_⟩
      rw [map_add,initial_rule,hz',map_add,map_smul,c.apply_symm_apply,c.apply_symm_apply]
      exact he
    rintro ⟨z,hz,rfl⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := split_last e s i 0 hz
    refine ⟨_,(ih _).mpr ⟨_,hu,rfl⟩,d (e i) * c v,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),?_⟩
    rw [map_add (boundary d 0),initial_rule,map_add,map_smul]
    rfl

theorem next_cycle {s : List I} {i : I} (hi : i ∉ s) (n : ℕ)
    {u : Λ (n+2)} {v : Λ (n+1)} (hu : u ∈ space e s (n+2)) (hv : v ∈ space e s (n+1))
    (hz : boundary d (n+1) (u + prepend (n+1) (e i) v) = 0) :
    boundary d n v = 0 := by
  classical
  have h := congrArg (boundary (e.coord i) n) hz
  have h0 (j) (hj : j ∈ s) : e.coord i (e j) = 0 := by
    rw [Basis.coord_apply,e.repr_self,Finsupp.single_eq_of_ne (show i ≠ j by rintro rfl;exact hi hj)]
  rw [map_add,prefix_rule,map_add,map_sub,
    vanishes e _ h0 _ (supported e d _ _ hu),map_smul,
    vanishes e _ h0 _ hv,read_last e hi _ (supported e d _ _ hv),smul_zero,zero_add,zero_sub,
    map_zero,neg_eq_zero] at h
  exact h

theorem positive {s : List I} (hs : s.Nodup)
    (hr : IsWeaklyRegular R (s.map (d ∘ e))) (n : ℕ)
    (w : Λ (n+1)) (hw : w ∈ space e s (n+1)) (hz : boundary d n w = 0) :
    ∃ z ∈ space e s (n+2), boundary d (n+1) z = w := by
  induction s using List.reverseRecOn generalizing n with
  | nil =>
    rw [initial,Submodule.mem_bot] at hw
    exact ⟨0,Submodule.zero_mem _,(map_zero _).trans hw.symm⟩
  | append_singleton s i ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := split_last e s i n hw
    rw [List.map_append,List.map_singleton,Function.comp_apply,cancel_iff] at hr
    have h := ih (List.nodup_append.mp hs).1 hr.1
    have hi : i ∉ s := fun he => (List.nodup_append.mp hs).2.2 i he i (by simp) rfl
    obtain ⟨v',hv',rfl⟩ : ∃ z ∈ space e s (n+1), boundary d n z = v := by
      cases n with
      | succ n => exact h n v hv (next_cycle e d hi _ hu hv hz)
      | zero =>
        apply (at_zero e d s v).mp
        apply hr.2
        rw [map_add,initial_rule] at hz
        have h' : d (e i) • v = -boundary d 0 u := eq_neg_of_add_eq_zero_right hz
        rw [← smul_eq_mul,← map_smul,h',map_neg]
        exact Submodule.neg_mem _ ((at_zero e d s _).mpr ⟨u,hu,rfl⟩)
    let r := u + d (e i) • v'
    have he : r = u + prepend n (e i) (boundary d n v') +
        boundary d (n+1) (prepend (n+1) (e i) v') := by
      rw [prefix_rule]
      unfold r
      abel
    have hr' : boundary d n r = 0 := by rw [he,map_add,hz,square_zero,zero_add]
    obtain ⟨z,hz',hzz⟩ := h n r (Submodule.add_mem _ hu (Submodule.smul_mem _ _ hv')) hr'
    refine ⟨z - prepend (n+1) (e i) v',
      Submodule.sub_mem _ (previous e s i _ hz') (last_pre e s i _ hv'),?_⟩
    rw [map_sub,hzz,he,add_sub_cancel_right]

theorem acyclic {s : List I} (hs : s.Nodup) (hall : ∀ i, i ∈ s)
    (hr : IsWeaklyRegular R (s.map (d ∘ e))) (n : ℕ) :
    Function.Exact (boundary d (n+1)) (boundary d n) := by
  intro w
  constructor
  · intro hz
    obtain ⟨z,_,hz'⟩ := positive e d hs hr n w (by rw [full e hall];trivial) hz
    exact ⟨z,hz'⟩
  rintro ⟨z,rfl⟩
  exact square_zero d n z

end KoszulExterior.Rows
end
