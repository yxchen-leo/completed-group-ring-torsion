module

public import KoszulBase

/-!
Eliminating two coordinate entries. Representatives in degrees one and
two lift to the full complex. In degree two the final correction is the
syzygy of the coordinate pair. Projection respects triple boundaries.
-/

@[expose] public section

noncomputable section
namespace SeriesLocal
open PlaneKoszul Module
variable {R S P V : Type} [CommRing R] [CommRing S] [AddCommGroup P] [Module R P]
  [AddCommGroup V] [Module S V]
local notation "L" => ⋀[R]^2 P
local notation "W" => ⋀[S]^2 V

structure ComplexMap (f : R →+* S) (d : P →ₗ[R] R) (δ : V →ₗ[S] S) where
  one : Extend f P V
  two : Extend f L W
  wed_map : ∀ a b, two.map (wed R a b) = wed S (one.map a) (one.map b)
  chain : ∀ a, δ (one.map a) = f (d a)

namespace ComplexMap
variable {f : R →+* S} {d : P →ₗ[R] R} {δ : V →ₗ[S] S} (π : ComplexMap f d δ)

theorem commute (w : L) :
    differential δ (π.two.map w) = π.one.map (differential d w) := by
  induction w using PlaneKoszul.induction with
  | pure u v =>
    rw [π.wed_map,wedge,wedge,map_sub,π.one.smul,π.one.smul,π.chain,π.chain]
  | zero => simp
  | add _ _ h h' => rw [map_add,map_add,map_add,map_add,h,h']
  | smul r _ h => rw [π.two.smul,map_smul,map_smul,π.one.smul,h]

theorem preserves {w : L} (hw : w ∈ third d) : π.two.map w ∈ third δ := by
  induction hw using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨⟨u,v,z⟩,rfl⟩
    have he := triple_mem δ (π.one.map u) (π.one.map v) (π.one.map z)
    simp only [triple,map_add,map_sub,π.two.smul,π.wed_map,π.chain] at he ⊢
    exact he
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [π.two.smul]; exact Submodule.smul_mem _ _ ha

theorem onto (hf : Function.Surjective f) (h : Function.Surjective π.one.map) :
    Function.Surjective π.two.map := by
  intro w
  induction w using PlaneKoszul.induction with
  | pure u v =>
    obtain ⟨a,rfl⟩ := h u
    obtain ⟨b,rfl⟩ := h v
    exact ⟨_,π.wed_map a b⟩
  | zero => exact ⟨0,map_zero _⟩
  | add _ _ ha hb =>
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    exact ⟨_,map_add _ a b⟩
  | smul r _ ha =>
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨s,rfl⟩ := hf r
    exact ⟨_,π.two.smul s a⟩

variable {e g : P}

theorem cycle_one (h : Function.Surjective π.one.map)
    (he : π.one.map e = 0) (hg : π.one.map g = 0)
    (hk : ∀ t, f t = 0 → t ∈ Support.multiples R (d e) (d g))
    {u : V} (hu : δ u = 0) : ∃ z, d z = 0 ∧ π.one.map z = u := by
  obtain ⟨z,rfl⟩ := h u
  obtain ⟨r,s,hs⟩ := hk _ ((π.chain z).symm.trans hu)
  refine ⟨z - (r • e + s • g),?_,?_⟩
  · rw [map_sub,map_add,map_smul,map_smul,hs]
    simp only [smul_eq_mul]
    ring
  rw [map_sub,map_add,π.one.smul,π.one.smul,he,hg,smul_zero,smul_zero,add_zero,sub_zero]

theorem cycle_two (hf : Function.Surjective f) (h : Function.Surjective π.one.map)
    (he : π.one.map e = 0) (hg : π.one.map g = 0)
    (hk : ∀ u, π.one.map u = 0 → ∃ (a b : P) (r s : R),
      u = d e • a + d g • b + r • e + s • g)
    (hm : Support.Middle R (d e) (d g)) {w : W} (hw : differential δ w = 0) :
    ∃ z, differential d z = 0 ∧ π.two.map z = w := by
  obtain ⟨z,rfl⟩ := π.onto hf h w
  obtain ⟨a,b,r,s,hz⟩ := hk _ ((π.commute z).symm.trans hw)
  have ht := db d z
  rw [hz,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul] at ht
  have hu : d e • (r + d a) = d g • (-(s + d b)) := by
    rw [← sub_eq_zero]
    convert ht using 1
    simp only [smul_eq_mul]
    ring
  obtain ⟨c,hc',hc⟩ := hm _ _ hu
  refine ⟨z - wed R e a - wed R g b + c • wed R e g,?_,?_⟩
  · rw [map_add,map_sub,map_sub,map_smul,wedge,wedge,wedge,hz]
    have hr : r = d g • c - d a := eq_sub_of_add_eq hc
    have hs : s = -(d e • c) - d b := eq_sub_of_add_eq (neg_eq_iff_eq_neg.mp hc')
    rw [hr,hs]
    module
  rw [map_add,map_sub,map_sub,π.two.smul,π.wed_map,π.wed_map,π.wed_map,he,hg,
    wed_zero,wed_neg S (π.one.map a),wed_neg S (π.one.map b),wed_zero,wed_zero,
    neg_zero,sub_zero,sub_zero,smul_zero,add_zero]
end ComplexMap

namespace Axes
variable {I : Type} (f : R →+* S)
local notation "A" => Bool ⊕ I → R

def tail : (Bool ⊕ I → R) →ₗ[R] (I → R) where
  toFun v i := v (.inr i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def join (v : I → R) : A := Sum.elim 0 v
def single (I : Type) (i : Bool) : (Bool ⊕ I → R) :=
  Sum.elim (Pi.single i 1) 0

theorem split (u : A) : u = join (tail u) + u (.inl false) • single I false +
    u (.inl true) • single I true := by
  funext i
  rcases i with (_|_)|i <;> simp [join,single,tail]

def forget : Extend f A (I → S) where
  map := (vectors f).map.comp tail.toAddMonoidHom
  smul r v := funext (fun i => map_mul f r (v (.inr i)))

theorem forget_apply (v : A) (i : I) : (forget f).map v i = f (v (.inr i)) := rfl

theorem forget_zero (i : Bool) : (forget f).map (single I i) = 0 :=
  funext (fun _ => map_zero f)

theorem forget_onto (hf : Function.Surjective f) :
    Function.Surjective (forget f (I:=I)).map := by
  intro z
  choose u hu using fun i => hf (z i)
  exact ⟨join u,funext hu⟩

variable [Fintype I] (a : Bool ⊕ I → R)

theorem single_form (i : Bool) : form a (single I i) = a (.inl i) := by
  cases i <;> simp [form,Fintype.linearCombination_apply,Fintype.sum_sum_type,
    single]

def data (i : I) := f (a (.inr i))

def drop (h : ∀ i : Bool, f (a (.inl i)) = 0) : ComplexMap f (form a) (form (data f a)) where
  one := forget f
  two :=
    { map := (wedges f).map.comp (exteriorPower.map 2 tail).toAddMonoidHom
      smul r u := by
        change (wedges f).map (exteriorPower.map 2 tail _) =
          f r • (wedges f).map (exteriorPower.map 2 tail _)
        rw [map_smul,(wedges f).smul] }
  wed_map u v := by
    have he : exteriorPower.map 2 tail (wed R u v) = wed R (tail u) (tail v) := by
      rw [wed,wed,exteriorPower.map_apply_ιMulti]
      congr 1
      funext i
      fin_cases i <;> rfl
    change (wedges f).map (exteriorPower.map 2 tail _) = _
    rw [he,wedge_map]
    rfl
  chain u := by
    simp only [form,Fintype.linearCombination_apply,forget_apply,data,smul_eq_mul,
      Fintype.sum_sum_type,map_add,map_sum,map_mul,h,mul_zero,Finset.sum_const_zero,zero_add]

variable {f a}
  (h : ∀ i : Bool, f (a (.inl i)) = 0)
  (hf : Function.Surjective f)
  (hk : ∀ t, f t = 0 → t ∈ Support.multiples R (a (.inl false)) (a (.inl true)))

omit [Fintype I] in
include hk in
theorem split_kernel (u : A) (hu : (forget f).map u = 0) :
    ∃ (v w : A) (r s : R), u = a (.inl false) • v + a (.inl true) • w +
      r • single I false + s • single I true := by
  choose v w he using fun i : I => hk (u (.inr i)) (congrFun hu i)
  refine ⟨join v,join w,u (.inl false),u (.inl true),?_⟩
  have ht : join (tail u) = a (.inl false) • join v + a (.inl true) • join w := by
    ext i
    cases i with
    | inl i => simp [join]
    | inr i => exact he i
  exact (split u).trans (by rw [ht])

include hf hk h in
theorem lift_one {u : I → S} (hu : form (data f a) u = 0) :
    ∃ z, form a z = 0 ∧ (forget f).map z = u := by
  refine (drop f a h).cycle_one (forget_onto f hf)
    (forget_zero f false) (forget_zero f true) ?_ hu
  rwa [single_form,single_form]

include hf hk h in
theorem lift_two (hm : Support.Middle R (a (.inl false)) (a (.inl true)))
    {w : ⋀[S]^2 (I → S)} (hw : differential (form (data f a)) w = 0) :
    ∃ z, differential (form a) z = 0 ∧ (drop f a h).two.map z = w := by
  refine (drop f a h).cycle_two hf (forget_onto f hf)
    (forget_zero f false) (forget_zero f true) ?_ ?_ hw
  · rw [single_form,single_form]
    exact split_kernel hk
  rwa [single_form,single_form]
end Axes
end SeriesLocal
end
