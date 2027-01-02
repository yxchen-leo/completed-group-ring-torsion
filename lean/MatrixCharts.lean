module

public import OpenOne
public import EnlargeFractions

/-!
A change of two denominators acts on the two charts by the matrix,
and on the overlap by its determinant. A syzygy of the old pair supplies
an explicit boundary for the difference between two choices.
-/

@[expose] public section

noncomputable section
namespace Support.Change
open Module LinearMap
variable {R P L : Type} [CommRing R] [AddCommGroup P] [AddCommGroup L]
  [Module R P] [Module R L] {x y f h u v : R}

def charts (e : Change x y f h) : P × P × L →ₗ[R] P × P × L where
  toFun z := (e.a • z.1 + e.b • z.2.1,e.c • z.1 + e.d • z.2.1,e.det • z.2.2)
  map_add' a b := by simp [smul_add,add_add_add_comm]
  map_smul' a b := by simp [smul_add,smul_comm a]

theorem charts_comp (e : Change x y f h) (g : Change f h u v) (z : P × P × L) :
    g.charts (e.charts z) = (e.trans g).charts z := by
  simp only [charts,LinearMap.coe_mk,AddHom.coe_mk,det_trans]
  simp only [trans,add_smul,mul_smul,smul_add]
  simp only [add_add_add_comm]

theorem charts_next (x y : R) (i j : ℕ) (h : i ≤ j) (z : P × P × L) :
    (nextPair x y i j h).charts z = shift x y (j-i) z := by
  simp only [charts,nextPair_det,LinearMap.coe_mk,AddHom.coe_mk]
  simp [nextPair,shift]

theorem syzygies (hm : Middle R x y) (e g : Change x y f h) :
    ∃ r s, e.a = g.a-y*r ∧ e.b = g.b+x*r ∧ e.c = g.c-y*s ∧ e.d = g.d+x*s ∧
      e.det = g.det + (f*s-h*r) := by
  obtain ⟨r,hr,hr'⟩ := hm (e.b-g.b) (g.a-e.a) (by
    simp only [smul_eq_mul]; linear_combination e.first - g.first)
  obtain ⟨s,hs,hs'⟩ := hm (e.d-g.d) (g.c-e.c) (by
    simp only [smul_eq_mul]; linear_combination e.second - g.second)
  simp only [smul_eq_mul] at *
  refine ⟨r,s,by linear_combination -hr',by linear_combination hr,by linear_combination -hs',
    by linear_combination hs,?_⟩
  rw [det,det,sub_eq_iff_eq_add.mp hr,sub_eq_iff_eq_add.mp hs,
    show e.a = g.a-y*r by linear_combination -hr',
    show e.c = g.c-y*s by linear_combination -hs']
  simp only [g.first,g.second]
  ring

theorem difference (hm : Middle R x y) (e g : Change x y f h) (z : P × P × L) :
    ∃ r s : R, e.charts z - g.charts z =
      (r • (x • z.2.1 - y • z.1),s • (x • z.2.1 - y • z.1),
        f • s • z.2.2 - h • r • z.2.2) := by
  obtain ⟨r,s,ha,hb,hc,hd,ht⟩ := syzygies hm e g
  refine ⟨r,s,?_⟩
  simp only [charts,LinearMap.coe_mk,AddHom.coe_mk,ha,hb,hc,hd,ht,
    Prod.mk_sub_mk,Prod.mk.injEq]
  exact ⟨by module,by module,by module⟩

end Support.Change
end

noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)

variable (f h : R) (i j : ℕ) (e : Change (x^i) (y^i) (f^j) (h^j))

theorem change_diff (z : P × P × L) :
    K.diff f h j (e.charts z) = e.charts (K.diff x y i z) := by
  simp only [diff_apply,Change.charts,LinearMap.coe_mk,AddHom.coe_mk,map_add,
    map_smul,smul_sub,e.change_pair]

theorem change_open_boundary (z : P × P × L)
    (hz : z ∈ K.discarded x y 0 i) : e.charts z ∈ K.discarded f h 0 j := by
  obtain ⟨_,⟨w,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
  rw [lsmul_apply,zero_smul,add_zero,← change_diff]
  exact Submodule.mem_sup_left ⟨_,rfl⟩

theorem same_change (hm : Middle R (x^i) (y^i)) (g : Change (x^i) (y^i) (f^j) (h^j))
    (z : P × P × L) (hz : K.b z.2.2 = x^i • z.2.1 - y^i • z.1) :
    e.charts z - g.charts z ∈ (K.upper.diff f h j).range := by
  obtain ⟨r,s,he⟩ := Change.difference hm e g z
  refine ⟨(r • z.2.2,s • z.2.2,0),?_⟩
  rw [he,← hz,diff_apply,upper]
  simp only [map_smul,map_zero,sub_zero]

theorem same_supported (hm : Middle R (x^i) (y^i))
    (g : Change (x^i) (y^i) (f^j) (h^j)) (z : K.H (x^i) (y^i)) :
    K.enlarge e z = K.enlarge g z := by
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  change Submodule.Quotient.mk (K.transition e w) = Submodule.Quotient.mk (K.transition g w)
  rw [← sub_eq_zero,← Submodule.Quotient.mk_sub,Submodule.Quotient.mk_eq_zero]
  have hc : K.Cycle _ _ _ _ _ _ := w.property
  obtain ⟨a,b,he⟩ := Change.difference hm e g w.val.2
  rw [← hc.2.2] at he
  change K.Boundary _ _ (w.val.1 - w.val.1) (e.charts w.val.2 - g.charts w.val.2).1
    (e.charts w.val.2 - g.charts w.val.2).2.1 (e.charts w.val.2 - g.charts w.val.2).2.2
  rw [he,sub_self]
  refine ⟨0,a • w.val.2.2.2,b • w.val.2.2.2,0,?_⟩
  simp only [map_zero,smul_zero,map_smul,zero_add,add_zero,and_self]

end Support.Low
end
