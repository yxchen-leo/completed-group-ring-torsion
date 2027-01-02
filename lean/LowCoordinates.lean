module

public import FullTest

/-!
Agreement of low-degree coordinates with the all-degree Koszul
differential. The third relation submodule is the entire image of
the third differential. The two models have exactly the same cycles
and boundary test under their canonical identifications.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior
open PlaneKoszul Support
variable {R P : Type} [CommRing R] [AddCommGroup P] [Module R P]
  (d : P →ₗ[R] R)
local notation "e" => LinearEquiv.symm (exteriorPower.oneEquiv R P)
local notation "g" => LinearEquiv.symm (exteriorPower.zeroEquiv R P)
local notation "L" n:max => (⋀[R]^n P)

theorem one_pre (v : P) : e v = prepend 0 v (g 1) := by
  change exteriorPower.ιMulti R 1 (fun _ => v) =
    prepend 0 v ((1:R) • exteriorPower.ιMulti R 0 _)
  rw [pre_multi,one_smul]
  congr 2

theorem wed_pre (u v : P) : wed R u v = prepend 1 u (e v) := by
  rw [wed,pre_multi]
  change prepend 1 u (exteriorPower.ιMulti R 1 _) =
    prepend 1 u (exteriorPower.ιMulti R 1 (fun _ => v))
  congr 2

theorem lower_one (v : P) : boundary d 0 (e v) = g (d v) := by
  rw [one_pre,initial_rule,← map_smul,smul_eq_mul,mul_one]

theorem lower_two (w : L 2) : boundary d 1 w = e (differential d w) := by
  induction w using PlaneKoszul.induction with
  | pure u v =>
    rw [wedge,wed_pre,prefix_rule,lower_one,map_sub,map_smul,map_smul]
    rw [one_pre u,← map_smul (prepend 0 u),← map_smul (g),smul_eq_mul,mul_one]
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | smul a b hb => rw [map_smul,map_smul,map_smul,hb]

theorem lower_three (u v w : P) : boundary d 2 (prepend 2 u (wed R v w)) =
    triple d u v w := by
  rw [prefix_rule,lower_two,wedge,map_sub,map_smul,map_smul,map_sub,map_smul,map_smul,
    ← wed_pre,← wed_pre,triple]
  abel

theorem third_eq : third d = (boundary d 2).range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,v,w⟩,rfl⟩
    exact ⟨_,lower_three d u v w⟩
  rintro _ ⟨w,rfl⟩
  induction w using pre_generators with
  | pre u a =>
    induction a using PlaneKoszul.induction with
    | pure v w => rw [lower_three];exact triple_mem _ _ _ _
    | zero => simp
    | add v w hv hw => rw [map_add,map_add];exact Submodule.add_mem _ hv hw
    | smul r v hv => rw [map_smul,map_smul];exact Submodule.smul_mem _ _ hv
  | zero => simp
  | add v w hv hw => rw [map_add];exact Submodule.add_mem _ hv hw
  | smul r v hv => rw [map_smul];exact Submodule.smul_mem _ _ hv

theorem compare_cycle (x y t : R) (u v : P) (w : L 2) :
    (low d).Cycle x y t u v w ↔ (window d 2).Cycle x y (g t) (e u) (e v) w := by
  change (d u = _ ∧ d v = _ ∧ differential d w = _) ↔
    (boundary d 0 (e u) = x • g t ∧ boundary d 0 (e v) = y • g t ∧
      boundary d 1 w = x • e v - y • e u)
  rw [lower_one,lower_one,lower_two,← map_smul,← map_smul,← map_smul,← map_smul,← map_sub,
    (g).injective.eq_iff,(g).injective.eq_iff,(e).injective.eq_iff]

def encode (x y : R) (z : (low d).cycles x y) : (window d 2).cycles x y :=
  ⟨(_,_,_,_),(compare_cycle d _ _ _ _ _ _).mp z.property⟩

theorem decode (x y : R) (w : (window d 2).cycles x y) :
    ∃ z : (low d).cycles x y, encode d x y z = w := by
  obtain ⟨⟨t,u,v,z⟩,h⟩ := w
  obtain ⟨t,rfl⟩ := (g).surjective t
  obtain ⟨u,rfl⟩ := (e).surjective u
  obtain ⟨v,rfl⟩ := (e).surjective v
  exact ⟨⟨(t,u,v,z),(compare_cycle d _ _ _ _ _ _).mpr h⟩,rfl⟩

theorem same_thick (x y : R) :
    (low d).thickBound x y = (window d 2).thickBound x y := by
  ext w
  constructor
  · rintro ⟨a,b,c,rfl⟩
    obtain ⟨t,ht⟩ := (show c.val ∈ (boundary d 2).range from third_eq d ▸ c.property)
    exact ⟨a,b,t,by rw [show (window d 2).c t = (low d).c c from ht]⟩
  rintro ⟨a,b,c,rfl⟩
  exact ⟨a,b,⟨boundary d 2 c,by rw [third_eq];exact ⟨_,rfl⟩⟩,rfl⟩

theorem encode_bounds [Module.Free R P] [Module.Finite R P] {x y : R}
    (hr : RingTheory.Sequence.IsWeaklyRegular R [x,y]) (z : (low d).cycles x y) :
    encode d x y z ∈ (window d 2).bounds x y ↔ z ∈ (low d).bounds x y := by
  have ha := (window d 2).boundary_iff x y (regular_module hr (beforeTwo R P 2)).1
    (regular_module hr (prior R P 2)).2 (encode d x y z).property
  have hb := (low d).boundary_iff x y (regular_iff.mp hr).1 (regular_module hr P).2 z.property
  rw [same_thick] at hb
  exact ha.trans hb.symm

end KoszulExterior
end
