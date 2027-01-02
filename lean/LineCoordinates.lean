module

public import OneVariableLifting
public import CompletedMaps

/-!
The one-variable Iwasawa chart, with the action of every group element.
The retraction to the first coordinate and polynomial approximation
identify the two inverse maps without a continuity hypothesis on ring maps.
-/

@[expose] public section
noncomputable section
namespace CyclicKoszul
open MvPowerSeries PlaneAlgebra AllOrders PlaneDiagonal OMA.S_mo_300445
variable {B : Type} [CommRing B] {p : ℕ} [Fact p.Prime]

theorem one_variable_ext (f : MvPowerSeries Unit B →ₐ[B] MvPowerSeries Unit B)
    (hx : f (X ()) = X ()) (a : MvPowerSeries Unit B) : f a = a := by
  have he := variable_balance B f.toRingHom (RingHom.id _) (by
    rintro _ (⟨b,rfl⟩ | h)
    · exact f.commutes b
    rw [Set.mem_singleton_iff.mp h,RingHom.id_apply,AlgHom.toRingHom_eq_coe]
    exact (map_add f _ _).trans (congrArg₂ (· + ·) (map_one f) hx))
  apply sub_eq_zero.mp
  apply MvPowerSeries.ext
  intro m
  rw [map_zero]
  let n := m () + 1
  obtain ⟨u,hu⟩ := all_jets a n
  have hp : f (u : MvPowerSeries Unit B) = u := he _ (Set.mem_range_self u)
  have hf := map_dvd f hu
  rw [map_pow,hx,map_sub,hp] at hf
  have hh := dvd_sub hf hu
  rw [sub_sub_sub_cancel_right] at hh
  exact X_pow_dvd_iff.mp hh m (Nat.lt_succ_self _)

theorem restrict_dvd (a : MvPowerSeries Bool B) :
    X true ∣ a - rename horizontal (killCompl horizontal a) := by
  suffices h : X true ^ 1 ∣ a - rename horizontal (killCompl horizontal a) by simpa using h
  apply X_pow_dvd_iff.mpr
  intro m hm
  let n := Finsupp.single () (m false)
  have hn : Finsupp.embDomain horizontal n = m := by
    rw [Finsupp.embDomain_single,show horizontal () = false from rfl]
    ext b
    cases b
    · exact Finsupp.single_eq_same
    · exact (Finsupp.single_eq_of_ne (by decide : true ≠ false)).trans
        (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hm)).symm
  have he : killCompl horizontal (rename horizontal (killCompl horizontal a)) =
      killCompl horizontal a := DFunLike.congr_fun killCompl_comp_rename _
  rw [map_sub,← hn,← coeff_killCompl,← coeff_killCompl,he,sub_self]

open CompletedMaps Multiplicative
local notation "D" => PadicInt p
local notation "Z" => Multiplicative (PadicInt p)
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "S" => MvPowerSeries Unit (PadicInt p)
local notation "Ω" => CompletedMaps.C (PadicInt p) (Multiplicative (PadicInt p))

def enter : Z →* Plane p where
  toFun x := ofAdd (x.toAdd,0)
  map_one' := rfl
  map_mul' _ _ := congrArg ofAdd (Prod.ext rfl (zero_add (0 : D)).symm)

def leave : Plane p →* Z where
  toFun z := ofAdd z.toAdd.1
  map_one' := rfl
  map_mul' _ _ := rfl

theorem cont_in : Continuous (enter (p:=p)) := continuous_id.prodMk (continuous_const (y := (0:D)))
theorem cont_out : Continuous (leave (p:=p)) := continuous_fst

def forward : Ω →ₐ[D] A :=
  (iwasawa p).toAlgHom.comp (push D (enter (p:=p)) cont_in)

def backward : A →ₐ[D] Ω :=
  (push D (leave (p:=p)) cont_out).comp (iwasawa p).symm.toAlgHom

theorem back_forward (a : Ω) : backward (p:=p) (forward (p:=p) a) = a := by
  change push D _ cont_out ((iwasawa p).symm (iwasawa p (push D _ cont_in a))) = _
  rw [AlgEquiv.symm_apply_apply]
  exact push_split _ cont_in _ cont_out (fun _ => rfl) a

theorem back_ax (s : Bool) :
    backward (p:=p) (X s) = groupElement D (leave (p:=p) (ax p s 1)) - 1 := by
  rw [← ax_coordinate]
  change push D _ cont_out ((iwasawa p).symm (iwasawa p _)) = _
  rw [AlgEquiv.symm_apply_apply,map_sub,map_one]
  exact congrArg (· - 1) (push_element _ cont_out _)

theorem back_rename (a : A) :
    backward (p:=p) (rename horizontal (killCompl horizontal a)) = backward (p:=p) a := by
  have hz : backward (p:=p) (X true) = 0 := by
    rw [back_ax,show leave (p:=p) (ax p true 1) = 1 from rfl]
    exact sub_eq_zero.mpr element_one
  have h := map_dvd (backward (p:=p)) (restrict_dvd a)
  rw [hz,map_sub,zero_dvd_iff] at h
  exact (sub_eq_zero.mp h).symm

theorem forward_coordinate :
    forward (p:=p) (backward (p:=p) (X false)) = X false := by
  rw [back_ax]
  change iwasawa p (push D _ cont_in _) = _
  rw [map_sub,push_element,map_one]
  exact ax_coordinate false

def toSeries : Ω →ₐ[D] S := (killCompl horizontal).comp forward
def ofSeries : S →ₐ[D] Ω := backward.comp (rename horizontal)

def lineSeries : Ω ≃ₐ[D] S :=
  AlgEquiv.ofAlgHom toSeries ofSeries
    (AlgHom.ext (one_variable_ext _ (by
      change killCompl horizontal (forward (p:=p) (backward (rename horizontal (X ())))) = _
      rw [rename_X,show horizontal () = false from rfl,forward_coordinate]
      exact killCompl_X (e:=horizontal) ())))
    (AlgHom.ext (fun a => (back_rename (forward a)).trans (back_forward a)))

theorem series_element (z : Z) : lineSeries (groupElement D z) = symbol p z := by
  change killCompl horizontal (iwasawa p (push D _ cont_in (groupElement D z))) =
    killCompl horizontal (unitSeries (z.toAdd • coordAxis p false))
  rw [push_element,show z.toAdd • coordAxis p false = (z.toAdd,0) by simp [coordAxis]]
  rfl

end CyclicKoszul
end
