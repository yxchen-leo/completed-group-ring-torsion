module

public import OpenSpecialization
public import KoszulCoefficients

/-!
The two charts and the overlap for a Koszul complex at a scalar
quotient. Cycles and boundaries are detected exactly by the numerator
conditions, including the degree-three term on the overlap.
-/

@[expose] public section

noncomputable section
namespace KoszulExterior
open Module Support PlaneKoszul
variable {R S I : Type} [CommRing R] [CommRing S] (f : R →+* S)
  (ho : Function.Surjective f) (q : R) (hk : RingHom.ker f = Ideal.span {q})
  {d : (I → R) →ₗ[R] R} {d' : (I → S) →ₗ[S] S} (hd : ∀ v, f (d v) = d' (f ∘ v))
local notation "U" => I → R
local notation "V" => I → S
local notation "L" => (⋀[R]^2 (I → R))
local notation "M" => (⋀[S]^2 (I → S))
local notation "K" => low d
local notation "K'" => low d'

def chartSend : (U × U × L) →ₛₗ[f] (V × V × M) where
  toFun z := (f ∘ z.1,f ∘ z.2.1,send f 2 z.2.2)
  map_add' _ _ := Prod.ext (funext fun _ => map_add f _ _)
    (Prod.ext (funext fun _ => map_add f _ _) (map_add _ _ _))
  map_smul' _ _ := Prod.ext (funext fun _ => map_mul f _ _)
    (Prod.ext (funext fun _ => map_mul f _ _) (map_smulₛₗ _ _ _))

include ho in
theorem chart_onto : Function.Surjective (chartSend (I:=I) f) := by
  rintro ⟨x,y,w⟩
  choose u hu using fun i => ho (x i)
  choose v hv using fun i => ho (y i)
  obtain ⟨a,ha⟩ := send_onto f ho 2 w
  exact ⟨(u,v,a),Prod.ext (funext hu) (Prod.ext (funext hv) ha)⟩

include hk in
theorem chart_zero [Fintype I] [LinearOrder I] (z : U × U × L) :
    chartSend f z = 0 ↔ ∃ w, z = q • w := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (vector_zero f q hk z.1).mp (congrArg Prod.fst h)
    obtain ⟨v,hv⟩ := (vector_zero f q hk z.2.1).mp (congrArg (fun t => t.2.1) h)
    obtain ⟨w,hw⟩ := (send_zero f q hk 2 z.2.2).mp (congrArg (fun t => t.2.2) h)
    exact ⟨(u,v,w),Prod.ext hu (Prod.ext hv hw)⟩
  rintro ⟨w,rfl⟩
  rw [map_smulₛₗ,(coefficient_zero f q hk q).mpr dvd_rfl,zero_smul]

theorem chart_shift (x y : R) (i : ℕ) (z : U × U × L) :
    chartSend f (shift x y i z) = shift (f x) (f y) i (chartSend f z) := by
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) ?_)
  · change f (x^i * z.1 j) = (f x)^i * f (z.1 j)
    rw [map_mul,map_pow]
  · change f (y^i * z.2.1 j) = (f y)^i * f (z.2.1 j)
    rw [map_mul,map_pow]
  change send f 2 ((x*y)^i • z.2.2) = (f x*f y)^i • send f 2 z.2.2
  rw [map_smulₛₗ,map_pow,map_mul]

include hd

theorem chart_diff (x y : R) (i : ℕ) (z : U × U × L) :
    (K').diff (f x) (f y) i (chartSend f z) =
      (f (((K).diff x y i z).1),f (((K).diff x y i z).2.1),f ∘ ((K).diff x y i z).2.2) := by
  refine Prod.ext (hd z.1).symm (Prod.ext (hd z.2.1).symm ?_)
  change (f x)^i • (f ∘ z.2.1) - (f y)^i • (f ∘ z.1) - differential d' (send f 2 z.2.2) =
    f ∘ (x^i • z.2.1 - y^i • z.1 - differential d z.2.2)
  rw [← send_differential f hd]
  funext j
  simp only [Pi.sub_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul,map_sub,map_mul,map_pow]

include hk in
theorem chart_near (x y : R) (i : ℕ) (z : U × U × L) :
    chartSend f z ∈ (K').near (f x) (f y) 0 i ↔ z ∈ (K).near x y q i := by
  rw [Low.near_iff,Low.near_iff,chart_diff f hd]
  let w := (K).diff x y i z
  constructor
  · rintro ⟨t,ht⟩
    rw [zero_smul] at ht
    obtain ⟨a,ha⟩ := (coefficient_zero f q hk w.1).mp (congrArg Prod.fst ht)
    obtain ⟨b,hb⟩ := (coefficient_zero f q hk w.2.1).mp (congrArg (fun s => s.2.1) ht)
    obtain ⟨c,hc⟩ := (vector_zero f q hk w.2.2).mp (congrArg (fun s => s.2.2) ht)
    exact ⟨(a,b,c),Prod.ext ha (Prod.ext hb hc)⟩
  rintro ⟨t,ht⟩
  refine ⟨0,?_⟩
  rw [zero_smul,ht]
  refine Prod.ext ((coefficient_zero f q hk _).mpr (dvd_mul_right q t.1)) ?_
  exact Prod.ext ((coefficient_zero f q hk _).mpr (dvd_mul_right q t.2.1))
    ((vector_zero f q hk _).mpr ⟨t.2.2,rfl⟩)

theorem chart_high (x y : R) (i : ℕ) (u v : L) (w : third d) :
    chartSend f ((K).upper.diff x y i (u,v,w)) =
      (K').upper.diff (f x) (f y) i (send f 2 u,send f 2 v,sendThird f hd w) := by
  refine Prod.ext (send_differential f hd u) (Prod.ext (send_differential f hd v) ?_)
  change send f 2 (x^i • v - y^i • u - w.val) =
    (f x)^i • send f 2 v - (f y)^i • send f 2 u - send f 2 w.val
  rw [map_sub,map_sub,map_smulₛₗ,map_smulₛₗ,map_pow,map_pow]

include hk ho in
theorem chart_specializes [Fintype I] [LinearOrder I] (x y : R) :
    Low.Specializes (K) (K') x y q f (chartSend f) := by
  have H := chart_near f q hk hd x y
  refine ⟨?_,chart_shift f x y,fun i z => (H i z).mpr,?_⟩
  · intro i w hw
    obtain ⟨v,rfl⟩ := chart_onto f ho w
    exact ⟨v,(H i v).mp hw,rfl⟩
  intro i z _
  constructor
  · intro hz
    obtain ⟨_,⟨⟨u,v,w⟩,rfl⟩,_,⟨b,rfl⟩,h⟩ := Submodule.mem_sup.mp hz
    rw [LinearMap.lsmul_apply,zero_smul,add_zero] at h
    obtain ⟨a,rfl⟩ := send_onto f ho 2 u
    obtain ⟨c,rfl⟩ := send_onto f ho 2 v
    obtain ⟨e,rfl⟩ := third_onto f ho hd w
    rw [← chart_high] at h
    obtain ⟨t,ht⟩ := (chart_zero f q hk (z - (K).upper.diff x y i (a,c,e))).mp
      (by rw [map_sub,h,sub_self])
    exact Submodule.mem_sup.mpr ⟨_,⟨(a,c,e),rfl⟩,_,⟨t,rfl⟩,(sub_eq_iff_eq_add'.mp ht).symm⟩
  intro hz
  obtain ⟨_,⟨⟨u,v,w⟩,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add,LinearMap.lsmul_apply,map_smulₛₗ,(coefficient_zero f q hk q).mpr dvd_rfl,
    zero_smul,add_zero,chart_high f hd]
  exact Submodule.mem_sup_left ⟨_,rfl⟩

end KoszulExterior
end
