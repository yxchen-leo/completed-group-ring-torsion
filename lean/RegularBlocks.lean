module

public import KoszulWedges
public import Mathlib.RingTheory.Regular.RegularSequence

/-!
Koszul syzygies for a regular block followed by zero entries.
We split off a basis vector and use contraction to identify the new
cycles modulo triple boundaries. Only weak regularity is needed.
-/

@[expose] public section

noncomputable section
namespace PlaneKoszul
open Module
variable {R P : Type} [CommRing R] [AddCommGroup P] [Module R P]
local notation "L" => (⋀[R]^2 P)

open RingTheory.Sequence
variable {d : P →ₗ[R] R} {F Z : Submodule R P} {e : P}

structure ExactLow (d : P →ₗ[R] R) (F Z : Submodule R P) : Prop where
  one : ∀ u ∈ F, d u = 0 → ∃ w ∈ square F, ∃ z ∈ Z, u = differential d w + z
  two : ∀ w ∈ square F, differential d w = 0 → w ∈ third d ⊔ square Z

theorem exact_empty : ExactLow d ⊥ ⊥ := by
  constructor
  · rintro u hu _
    rw [Submodule.mem_bot] at hu
    exact ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,by rw [map_zero,zero_add,hu]⟩
  intro w hw _
  rw [square_bot,Submodule.mem_bot] at hw
  rw [hw]
  exact Submodule.zero_mem _

theorem ExactLow.enlarge (h : ExactLow d F ⊥) (Z : Submodule R P) : ExactLow d F Z := by
  constructor
  · intro u hu he
    obtain ⟨w,hw,z,hz,he'⟩ := h.one u hu he
    exact ⟨w,hw,z,(show (⊥ : Submodule R P) ≤ Z from bot_le) hz,he'⟩
  intro w hw he
  have h' := h.two w hw he
  rw [square_bot,sup_bot_eq] at h'
  exact Submodule.mem_sup_left h'

theorem ExactLow.adjoin (h : ExactLow d F Z) (sep : ∀ r : R, r • e ∈ F → r = 0)
    (alt : (Z = ⊥ ∧ ∀ t : R, d e * t ∈ F.map d → t ∈ F.map d) ∨
      (e ∈ Z ∧ d e = 0)) : ExactLow d (R ∙ e ⊔ F) Z := by
  have he : e ∈ R ∙ e ⊔ F := Submodule.mem_sup_left (Submodule.mem_span_singleton_self e)
  have hF : F ≤ R ∙ e ⊔ F := le_sup_right
  constructor
  · intro u hu hdu
    obtain ⟨r,v,hv,rfl⟩ := split_step hu
    rw [map_add,map_smul,smul_eq_mul] at hdu
    rcases alt with ⟨_,hr⟩ | ⟨hez,hde⟩
    · obtain ⟨s,hs,rfl⟩ := hr r ⟨-v,F.neg_mem hv,by
        rw [map_neg,mul_comm,← eq_neg_of_add_eq_zero_left hdu]⟩
      have hm : d (d e • s + v) = 0 := by
        rw [map_add,map_smul,smul_eq_mul,mul_comm,hdu]
      obtain ⟨w,hw,z,hz,hw'⟩ := h.one _ (F.add_mem (F.smul_mem _ hs) hv) hm
      refine ⟨w - wed R e s,Submodule.sub_mem _ (sq_mono hF hw)
        (in_sq he (hF hs)),z,hz,?_⟩
      rw [map_sub,wedge,sub_sub_eq_add_sub]
      have hx := congrArg (fun t => t + d s • e - d e • s) hw'
      convert hx using 1 <;> abel
    · rw [hde,mul_zero,zero_add] at hdu
      obtain ⟨w,hw,z,hz,ht⟩ := h.one v hv hdu
      exact ⟨w,sq_mono hF hw,_,Z.add_mem (Z.smul_mem r hez) hz,by rw [ht]; abel⟩
  intro w hw hw'
  obtain ⟨u,hu,v,hv,rfl⟩ := split_sq F e hw
  rw [map_add,wedge,sub_add_eq_add_sub,sub_eq_zero] at hw'
  have hu' := sep (d u) (hw' ▸ F.add_mem (F.smul_mem (d e) hu) (diff_mem d hv))
  rw [hu',zero_smul] at hw'
  obtain ⟨y,hy,z,hz,hu''⟩ := h.one u hu hu'
  have h₀ : d e • z = 0 ∧ wed R e z ∈ square Z := by
    rcases alt with ⟨rfl,_⟩ | ⟨hez,hde⟩
    · rw [Submodule.mem_bot] at hz
      rw [hz,wed_zero,smul_zero]
      exact ⟨rfl,Submodule.zero_mem _⟩
    exact ⟨by rw [hde,zero_smul],in_sq hez hz⟩
  rw [hu'',smul_add,h₀.1,add_zero] at hw'
  have h' := h.two _ (Submodule.add_mem _ (Submodule.smul_mem _ (d e) hy) hv)
    (by rw [map_add,map_smul,hw'])
  rw [hu'',wed_add']
  convert Submodule.add_mem _ (Submodule.sub_mem _ h'
    (Submodule.mem_sup_left (homotopy d e y))) (Submodule.mem_sup_right h₀.2) using 1
  abel

variable {ι : Type} (e : Basis ι R P)

def block (s : List ι) : Submodule R P :=
  Submodule.span R (e '' {i | i ∈ s})

theorem block_append (s : List ι) (j : ι) :
    block e (s ++ [j]) = R ∙ e j ⊔ block e s := by
  rw [block,block,← Submodule.span_insert]
  congr 1
  ext u
  simp [or_comm,eq_comm]

theorem block_sep {s : List ι} {j : ι} (hj : (s ++ [j]).Nodup)
    (r : R) (hr : r • e j ∈ block e s) : r = 0 := by
  classical
  have hk : block e s ≤ (e.coord j).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have he := (List.nodup_append.mp hj).2.2 i hi j (by simp)
    apply LinearMap.mem_ker.mpr
    rw [Basis.coord_apply,e.repr_self,Finsupp.single_eq_of_ne he.symm]
  have he := hk hr
  rwa [LinearMap.mem_ker,map_smul,Basis.coord_apply,e.repr_self,Finsupp.single_eq_same,
    smul_eq_mul,mul_one] at he

theorem block_ideal (s : List ι) :
    (block e s).map d = Ideal.ofList (s.map (d ∘ e)) := by
  rw [block,Submodule.map_span,Set.image_image,Ideal.ofList]
  apply congrArg (Submodule.span R)
  ext a
  simp [Function.comp_def]

theorem cancel_regular {r : R} {I : Ideal R}
    (h : IsSMulRegular (R ⧸ I • (⊤ : Submodule R R)) r)
    (t : R) (ht : r*t ∈ I) : t ∈ I := by
  have hi : I • (⊤ : Submodule R R) = I := (Ideal.smul_eq_mul I ⊤).trans (Ideal.mul_top I)
  rw [hi] at h
  apply (Submodule.Quotient.mk_eq_zero I).mp
  apply h
  dsimp only
  rw [smul_zero,← Submodule.Quotient.mk_smul,smul_eq_mul]
  exact (Submodule.Quotient.mk_eq_zero I).mpr ht

theorem on_regular {s : List ι} (hs : s.Nodup)
    (h : IsWeaklyRegular R (s.map (d ∘ e))) : ExactLow d (block e s) ⊥ := by
  induction s using List.reverseRecOn with
  | nil =>
    have he : block e [] = ⊥ := by simp [block]
    rw [he]
    exact exact_empty
  | append_singleton s j ih =>
    rw [List.map_append,List.map_singleton,isWeaklyRegular_append_iff,
      isWeaklyRegular_singleton_iff] at h
    rw [block_append]
    refine (ih (List.nodup_append.mp hs).1 h.1).adjoin (block_sep e hs) (Or.inl ⟨rfl,?_⟩)
    rw [block_ideal]
    exact cancel_regular h.2

theorem on_coordinates {s t : List ι} (hs : (s ++ t).Nodup)
    (h : IsWeaklyRegular R (s.map (d ∘ e)))
    (hz : ∀ j ∈ t, e j ∈ Z ∧ d (e j) = 0) :
    ExactLow d (block e (s ++ t)) Z := by
  induction t using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at hs ⊢
    exact (on_regular e hs h).enlarge Z
  | append_singleton t j ih =>
    rw [← List.append_assoc] at hs ⊢
    rw [block_append]
    exact (ih (List.nodup_append.mp hs).1 (fun k hk => hz k (List.mem_append_left _ hk))).adjoin
      (block_sep e hs) (Or.inr (hz j (by simp)))

theorem block_top {s : List ι} (hs : ∀ j, j ∈ s) : block e s = ⊤ := by
  have he : {i | i ∈ s} = Set.univ := Set.eq_univ_of_forall hs
  rw [block,he,Set.image_univ,e.span_eq]

theorem exact_regular {s : List ι} (hs : s.Nodup) (hall : ∀ j, j ∈ s)
    (h : IsWeaklyRegular R (s.map (d ∘ e))) :
    d.ker = (differential d).range ∧ (differential d).ker = third d := by
  have hh := on_regular e hs h
  rw [block_top e hall] at hh
  constructor
  · apply le_antisymm
    · intro u hu
      obtain ⟨w,_,z,hz,h'⟩ := hh.one u Submodule.mem_top hu
      rw [Submodule.mem_bot] at hz
      exact ⟨w,by rw [h',hz,add_zero]⟩
    rintro _ ⟨w,rfl⟩
    exact db d w
  apply le_antisymm
  · intro w hw
    have hw' := hh.two w (by rw [square_top]; exact Submodule.mem_top) hw
    rwa [square_bot,sup_bot_eq] at hw'
  exact fun w hw => cycle_of_third d w hw

theorem line_classes {s t : List ι} (hs : (s ++ t).Nodup)
    (hall : ∀ j, j ∈ s ++ t) (h : IsWeaklyRegular R (s.map (d ∘ e)))
    (hz : ∀ j ∈ t, e j ∈ Z ∧ d (e j) = 0) :
    (differential d).ker ≤ third d ⊔ square Z := by
  have hh := on_coordinates e hs h hz
  rw [block_top e hall] at hh
  exact fun w hw => hh.two w (by rw [square_top]; exact Submodule.mem_top) hw

end PlaneKoszul
end
