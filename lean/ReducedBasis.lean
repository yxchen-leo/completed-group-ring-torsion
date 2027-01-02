module

public import FiniteExpansion
public import AxisProjection
public import PrecisionReduction

/-!
Reduction of a power series basis and flat substitution for the
two-variable polynomial ring.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open MvPowerSeries
variable {R S I : Type} [CommRing R] [CommRing S] [Fintype I]
local notation "A" => MvPowerSeries Bool R
local notation "B" => MvPowerSeries Bool S

theorem reduced_basis (r : R →+* S) (ho : Function.Surjective r) (m : ℕ)
    (hk : RingHom.ker (MvPowerSeries.map (σ:=Bool) r) = Ideal.span {(m:A)})
    (f : A →ₐ[R] A) (b : I → A) (h : Expansion f.toRingHom b) :
    ∃ g : B →ₐ[S] B, Expansion g.toRingHom (MvPowerSeries.map r ∘ b) ∧
      ∀ z, g (MvPowerSeries.map r z) = MvPowerSeries.map r (f z) := by
  let q := MvPowerSeries.map (σ:=Bool) r
  have hs := series_onto r ho
  have ht : q (m:A) = 0 := RingHom.mem_ker.mp (by
    rw [hk]
    exact Ideal.mem_span_singleton_self _)
  have hd : RingHom.ker q ≤ RingHom.ker (q.comp f.toRingHom) := by
    rw [hk,Ideal.span_le]
    rintro z (rfl : z = ↑m)
    rw [SetLike.mem_coe,RingHom.mem_ker,RingHom.comp_apply,map_natCast,ht]
  let F := (q.liftOfSurjective hs) ⟨_,hd⟩
  have hf (z : A) : F (q z) = q (f z) :=
    DFunLike.congr_fun (q.liftOfSurjective_comp hs ⟨_,hd⟩) z
  have hc (s : S) : F (C s) = (C s) := by
    obtain ⟨u,rfl⟩ := ho s
    have ha : f (C u) = C u := f.commutes u
    rw [← map_C r,hf,ha]
  let G : B →ₐ[S] B := { F with commutes' := hc }
  refine ⟨G, h.reduce q q hs hs ht ?_ G.toRingHom hf, hf⟩
  intro z hz
  rw [map_natCast]
  exact Ideal.mem_span_singleton.mp (show z ∈ Ideal.span {(m:A)} from
    hk ▸ (RingHom.mem_ker.mpr hz))

theorem flat_substitution [IsNoetherianRing R] {b : I → A} {f : A →ₐ[R] A}
    (h : Expansion f.toRingHom b) (v : Bool → A) (hv : ∀ i, f (X i) = v i) :
    (MvPolynomial.aeval (R:=R) v).Flat := by
  have he : MvPolynomial.aeval (R:=R) v =
      f.comp (MvPolynomial.aeval (R:=R) X) := by
    ext i
    rw [MvPolynomial.aeval_X,AlgHom.comp_apply,MvPolynomial.aeval_X,hv]
  rw [he]
  exact (flat_variables R).comp h.flat

end PlaneDiagonal
end
