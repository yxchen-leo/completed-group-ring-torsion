module

public import DescentOfCharts

/-!
Restriction on the punctured opens and enlargement of the supported
group. All four squares in the low-degree exact sequence commute for
every enlargement, even when the supports differ integrally.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)

variable (f h : R) (i j : ℕ) (e : Change (x^i) (y^i) (f^j) (h^j))

def actOne : K.near x y 0 i →ₗ[R] K.near f h 0 j :=
  (e.charts.comp (K.near x y 0 i).subtype).codRestrict _ (by
    intro z
    apply (K.near_zero f h j _).mpr
    exact K.change e ((K.near_zero x y i z.val).mp z.property))

def mapOne : K.HOne x y 0 i →ₗ[R] K.HOne f h 0 j :=
  (K.relations x y 0 i).mapQ (K.relations f h 0 j) (K.actOne x y f h i j e)
    (fun z hz => K.change_open_boundary x y f h i j e z.val hz)

theorem mapOne_mk (z : K.near x y 0 i) :
    K.mapOne x y f h i j e (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (K.actOne x y f h i j e z) := rfl

theorem same_one (hm : Middle R (x^i) (y^i))
    (g : Change (x^i) (y^i) (f^j) (h^j)) (z : K.HOne x y 0 i) :
    K.mapOne x y f h i j e z = K.mapOne x y f h i j g z := by
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [mapOne_mk,mapOne_mk,← sub_eq_zero,← Submodule.Quotient.mk_sub,Submodule.Quotient.mk_eq_zero]
  have hw := (K.near_zero x y i _).mp w.property
  exact Submodule.mem_sup_left (K.same_change x y f h i j e hm g w.val hw.2.2)

theorem next_one (l : i ≤ j) (z : K.HOne x y 0 i) :
    K.mapOne x y x y i j (nextPair x y i j l) z = K.pushOne x y 0 i j l z := by
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [mapOne_mk,pushOne_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (Change.charts_next x y i j l w.val))

theorem compose_one {u v : R} {k : ℕ} (g : Change (f^j) (h^j) (u^k) (v^k))
    (z : K.HOne x y 0 i) :
    K.mapOne f h u v j k g (K.mapOne x y f h i j e z) =
    K.mapOne x y u v i k (e.trans g) z := by
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [mapOne_mk,mapOne_mk,mapOne_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (e.charts_comp g w.val))

variable {x y f h}
theorem open_change (U : Enlargement x y f h) :
    ∃ t : K.OpenOne x y 0 →ₗ[R] K.OpenOne f h 0,
      ∀ (i j : ℕ) (e : Change (x^i) (y^i) (f^j) (h^j)) (z : K.HOne x y 0 i),
        t (K.oneAt x y 0 i z) = K.oneAt f h 0 j (K.mapOne x y f h i j e z) := by
  refine U.descend (K.pushOne x y 0) (K.oneAt f h 0) (K.mapOne x y f h)
    (fun i j e g z => K.same_one x y f h i j e (U.middle i) g z) ?_ ?_
  · intro i j k l e z
    rw [← compose_one,next_one]
    exact Module.DirectLimit.of_f (f:=K.pushOne f h 0) (hij:=l) (x:=K.mapOne x y f h i j e z)
  intro i j k l e z
  rw [← compose_one,next_one]

theorem natural_boundary (z : K.HOne x y 0 i) :
    K.boundaryAt f h j (K.mapOne x y f h i j e z) =
      K.enlarge e (K.boundaryAt x y i z) := by
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rfl

theorem natural_first (z : K.First) :
    K.mapOne x y f h i j e (K.firstAt x y i z) = K.firstAt f h j z := by
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  change Submodule.Quotient.mk (K.actOne x y f h i j e (K.enter x y i w)) =
    Submodule.Quotient.mk (K.enter f h j w)
  apply congrArg
  apply Subtype.ext
  change e.charts (x^i • w.val, y^i • w.val, (0:L)) =
    (f^j • w.val,h^j • w.val,(0:L))
  simp only [Change.charts,LinearMap.coe_mk,AddHom.coe_mk,smul_zero,← mul_smul,
    ← add_smul,← e.first,← e.second]

end Support.Low
end

noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)

variable (f h : R) (i j : ℕ) (e : Change (x^i) (y^i) (f^j) (h^j))

def actZero : K.ZeroCycles x y i →ₗ[R] K.ZeroCycles f h j :=
  (e.charts.comp (K.ZeroCycles x y i).subtype).codRestrict _ (by
    intro z
    have hz : K.d z.val.2.2 = x^i • z.val.2.1 - y^i • z.val.1 := z.property
    change K.d (e.det • z.val.2.2) = _
    rw [map_smul,hz]
    exact e.change_pair _ _)

def mapZero : K.HZero x y i →ₗ[R] K.HZero f h j :=
  (K.openDiff (x^i) (y^i)).range.mapQ (K.openDiff (f^j) (h^j)).range
    (K.actZero x y f h i j e) (by
      rintro _ ⟨w,rfl⟩
      exact ⟨e.charts w,Subtype.ext (K.change_diff x y f h i j e w)⟩)

theorem mapZero_mk (z : K.ZeroCycles x y i) :
    K.mapZero x y f h i j e (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (K.actZero x y f h i j e z) := rfl

theorem same_zero (hm : Middle R (x^i) (y^i))
    (g : Change (x^i) (y^i) (f^j) (h^j)) (z : K.HZero x y i) :
    K.mapZero x y f h i j e z = K.mapZero x y f h i j g z := by
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [mapZero_mk,mapZero_mk,← sub_eq_zero,← Submodule.Quotient.mk_sub,Submodule.Quotient.mk_eq_zero]
  have hw : K.d w.val.2.2 = x^i • w.val.2.1 - y^i • w.val.1 := w.property
  obtain ⟨r,s,he⟩ := Change.difference hm e g w.val
  refine ⟨(r • w.val.2.2,s • w.val.2.2,0),Subtype.ext ?_⟩
  change K.diff f h j _ = e.charts w.val - g.charts w.val
  rw [diff_apply,he,← hw,map_smul,map_smul,map_zero,sub_zero]

theorem next_zero (l : i ≤ j) (z : K.HZero x y i) :
    K.mapZero x y x y i j (nextPair x y i j l) z = K.pushZero x y i j l z := by
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [mapZero_mk,pushZero_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (Change.charts_next x y i j l w.val))

theorem compose_zero {u v : R} {k : ℕ} (g : Change (f^j) (h^j) (u^k) (v^k))
    (z : K.HZero x y i) :
    K.mapZero f h u v j k g (K.mapZero x y f h i j e z) =
    K.mapZero x y u v i k (e.trans g) z := by
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [mapZero_mk,mapZero_mk,mapZero_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (e.charts_comp g w.val))

variable {x y f h}
theorem zero_change (U : Enlargement x y f h) :
    ∃ t : K.OpenZero x y →ₗ[R] K.OpenZero f h,
      ∀ (i j : ℕ) (e : Change (x^i) (y^i) (f^j) (h^j)) (z : K.HZero x y i),
        t (K.zeroAt x y i z) = K.zeroAt f h j (K.mapZero x y f h i j e z) := by
  refine U.descend (K.pushZero x y) (K.zeroAt f h) (K.mapZero x y f h)
    (fun i j e g z => K.same_zero x y f h i j e (U.middle i) g z) ?_ ?_
  · intro i j k l e z
    rw [← compose_zero,next_zero]
    exact Module.DirectLimit.of_f (f:=K.pushZero f h) (hij:=l) (x:=K.mapZero x y f h i j e z)
  intro i j k l e z
  rw [← compose_zero,next_zero]

theorem natural_zero (z : T ⧸ K.d.range) :
    K.mapZero x y f h i j e (K.restriction (x^i) (y^i) z) = K.restriction (f^j) (h^j) z := by
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  change Submodule.Quotient.mk (K.actZero x y f h i j e (K.diag (x^i) (y^i) w)) =
    Submodule.Quotient.mk (K.diag (f^j) (h^j) w)
  apply congrArg
  apply Subtype.ext
  change e.charts (x^i • w,y^i • w,(0:P)) = (f^j • w,h^j • w,(0:P))
  simp only [Change.charts,LinearMap.coe_mk,AddHom.coe_mk,smul_zero,← mul_smul,
    ← add_smul,← e.first,← e.second]

end Support.Low
end

noncomputable section
namespace Support.Low
open Module LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
  (K : Low R T P L Q) (x y : R)

variable {x y} {f h : R}

structure RowMap (x y f h : R) where
  first : K.OpenOne x y 0 →ₗ[R] K.OpenOne f h 0
  localMap : K.LocalHomology x y →ₗ[R] K.LocalHomology f h
  last : K.OpenZero x y →ₗ[R] K.OpenZero f h
  chart : ∀ i j e z, first (K.oneAt x y 0 i z) = K.oneAt f h 0 j (K.mapOne x y f h i j e z)
  support : ∀ i j (e : Change (x^i) (y^i) (f^j) (h^j)) z,
    localMap (K.localAt x y i z) = K.localAt f h j (K.enlarge e z)
  zero : ∀ i j e z, last (K.zeroAt x y i z) = K.zeroAt f h j (K.mapZero x y f h i j e z)

def rowMap (U : Enlargement x y f h) : K.RowMap x y f h :=
  ⟨(K.open_change U).choose,(K.local_change U).choose,(K.zero_change U).choose,
    (K.open_change U).choose_spec,(K.local_change U).choose_spec,(K.zero_change U).choose_spec⟩

theorem row_natural (U : Enlargement x y f h) :
    let t := K.rowMap U
    t.first.comp (K.restrictOne x y) = K.restrictOne f h ∧
    (K.connect f h).comp t.first = t.localMap.comp (K.connect x y) ∧
    (K.bottom f h).comp t.localMap = K.bottom x y ∧
    t.last.comp (K.openRestriction x y) = K.openRestriction f h := by
  intro t
  have h0 : Change (x^0) (y^0) (f^0) (h^0) :=
    ⟨1,0,0,1,by simp,by simp⟩
  refine ⟨LinearMap.ext ?_,LinearMap.ext ?_,LinearMap.ext ?_,LinearMap.ext ?_⟩
  · intro z
    change t.first (K.oneAt x y 0 0 (K.firstAt x y 0 z)) = K.restrictOne f h z
    rw [t.chart 0 0 h0,natural_first]
    rfl
  · intro z
    obtain ⟨i,w,rfl⟩ := K.one_rep x y 0 z
    rw [comp_apply,comp_apply,t.chart i _ (U.matrix i),connect_value,
      connect_value,t.support i _ (U.matrix i),natural_boundary]
  · intro z
    obtain ⟨i,w,hw⟩ := K.representative x y R z
    change K.localAt x y i (Submodule.Quotient.mk w) = z at hw
    rw [← hw,comp_apply,t.support i _ (U.matrix i),bottom_local,bottom_local]
    rfl
  intro z
  change t.last (K.zeroAt x y 0 (K.restriction (x^0) (y^0) z)) = K.openRestriction f h z
  rw [t.zero 0 0 h0,natural_zero]
  rfl

end Support.Low
end
