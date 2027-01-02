module

public import GraphLocalization
public import LineGeometry
public import StalkSupport

/-!
The punctured primes where characters coincide. Every nonzero lattice word
determines a unique such point. Two directions at one point have zero determinant.
-/

@[expose] public section
noncomputable section
namespace PlaneDiagonal
open MvPowerSeries Module Support
variable {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p))
local notation "D" => PadicInt p
local notation "k" => ZMod p
local notation "S" => MvPowerSeries Bool (ZMod p)
local notation "A" => MvPowerSeries Bool (PadicInt p)

/-- Primes of the integral plane over punctured special-fibre points
where a nontrivial group direction becomes trivial. -/
def linePoints : Points A where
  set := {J | ∃ P : Ideal S, P.IsPrime ∧ (∃ i : Bool, X i ∉ P) ∧
    (∃ u : G, e u ≠ 0 ∧ special (e u) ∈ P) ∧ J = P.comap (residue p)}
  prime := by
    rintro _ ⟨P,hp,_,_,rfl⟩
    exact Ideal.comap_isPrime _ _
  sep := by
    rintro _ ⟨P,hp,hP,⟨u,hu,he⟩,rfl⟩ _ ⟨Q,hq,hQ,_,rfl⟩ hle
    have hs := (Ideal.comap_le_comap_iff_of_surjective _ (residue_onto p) _ _).mp hle
    obtain ⟨i,s,hg⟩ := contains_graph hu he
    rw [graph_prime hP hg,graph_prime hQ (hs hg)]

theorem line_cover (J : (linePoints e).set) : X false ∉ J.val ∨ X true ∉ J.val := by
  obtain ⟨P,_,⟨i,hi⟩,_,h⟩ := J.property
  rw [h,Ideal.mem_comap,Ideal.mem_comap,residue_X,residue_X]
  cases i <;> tauto

theorem away_injective (he : Function.Injective e)
    {P : Ideal S} [P.IsPrime] (hp : ∃ i : Bool, X i ∉ P)
    (ho : P.comap (residue p) ∉ (linePoints e).set) : Function.Injective (curveChars e P) := by
  intro u v hu
  by_contra hv
  have hh := congrArg (fun t => t * curveChars e P v⁻¹) hu
  simp only [← map_mul,mul_inv_cancel,map_one] at hh
  let x := (u*v⁻¹).toAdd
  have hx : x ≠ 0 := fun h₀ => hv (mul_inv_eq_one.mp (show u*v⁻¹ = 1 from h₀))
  refine ho ⟨P,inferInstance,hp,⟨x,fun h => hx (he (h.trans (map_zero e).symm)),?_⟩,rfl⟩
  rw [special,direction,map_sub,map_one,← Ideal.Quotient.eq_zero_iff_mem,map_sub,
    map_one,sub_eq_zero]
  exact hh

theorem same_point {J K : (linePoints e).set} {u : G} (hu : e u ≠ 0)
    (hJ : direction (e u) ∈ J.val) (hK : direction (e u) ∈ K.val) : J = K := by
  obtain ⟨P,hp,hP,_,h₁⟩ := J.property
  obtain ⟨Q,hq,hQ,_,h₂⟩ := K.property
  rw [h₁] at hJ
  rw [h₂] at hK
  obtain ⟨i,s,r,hr,he⟩ := factor_graph hu
  have h : ∀ L : Ideal S, L.IsPrime → special (e u) ∈ L → special (graph i s) ∈ L := by
    intro L hl hv
    rw [he] at hv
    obtain ⟨c,hc⟩ := special_pow_dvd (graph i s) hr
    exact hl.mem_of_pow_mem _ (hc.symm ▸ L.mul_mem_right c hv)
  apply Subtype.ext
  rw [h₁,h₂,graph_prime hP (h _ hp hJ),graph_prime hQ (h _ hq hK)]

theorem above_special (J : Ideal A) [J.IsPrime] (hp : (p:A) ∈ J) :
    ∃ P : Ideal S, P.IsPrime ∧ J = P.comap (residue p) := by
  have h : RingHom.ker (residue p) ≤ J := by
    rw [residue_kernel]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hp
  exact ⟨J.map (residue p),Ideal.map_isPrime_of_surjective (residue_onto p) h,by
    rw [Ideal.comap_map_of_surjective _ (residue_onto p)]
    exact (sup_eq_left.mpr h).symm⟩

end PlaneDiagonal
end
noncomputable section
namespace PlaneDiagonal
open MvPowerSeries Module Support
variable {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
  (e : G →ₗ[ℤ] (PadicInt p × PadicInt p))
local notation "D" => PadicInt p
local notation "k" => ZMod p
local notation "S" => MvPowerSeries Bool (ZMod p)
local notation "A" => MvPowerSeries Bool (PadicInt p)

theorem word_point {u : G} (hu : e u ≠ 0) :
    ∃! J : (linePoints e).set, direction (e u) ∈ J.val := by
  obtain ⟨i,s,r,_,he⟩ := factor_graph hu
  let P : Ideal S := Ideal.span {special (graph i s)}
  have hp : special (e u) ∈ P := by
    rw [he]
    exact Ideal.mem_span_singleton.mpr (special_dvd _ _)
  have ht : X (!i) ∉ P := fun h => graph_transverse i s (Ideal.le_radical h)
  exact ⟨⟨_,P,graph_is_prime i s,⟨!i,ht⟩,⟨u,hu,hp⟩,rfl⟩,hp,
    fun _ hj => same_point e hu hj hp⟩

theorem point_area (J : (linePoints e).set) {u v : D × D}
    (hu : direction u ∈ J.val) (hv : direction v ∈ J.val) : area u v = 0 := by
  obtain ⟨P,hp,⟨i,hi⟩,_,he⟩ := J.property
  by_contra hn
  obtain ⟨m,hm⟩ := contain_axis hn i
  have h := (Ideal.span_le.mpr (show ({direction u,direction v} : Set A) ⊆ J.val from by
    rintro _ (rfl|h)
    · exact hu
    · rw [Set.mem_singleton_iff.mp h];exact hv)) hm
  rw [he] at h
  have h' : special (((p:D)^m) • coordAxis p i) ∈ P := h
  rw [special_pow,special,axis_parameter,residue_X] at h'
  exact hi (hp.mem_of_pow_mem _ h')

end PlaneDiagonal
end
