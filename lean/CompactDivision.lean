module

public import PrimitiveDirections

/-!
A compactness proof of the finite polynomial description for a pair
of p-adic power series reducing to powers of distinct coordinates.
Truncate once modulo p and iterate with a fixed bound on both degrees.
-/

@[expose] public section

noncomputable section
namespace PlaneDiagonal
open Filter Topology MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => PadicInt p
local notation "A" => MvPowerSeries Bool (PadicInt p)
local notation "Idx" => (Bool →₀ ℕ)

theorem uniform_decay (y : ℕ → A) : Tendsto (fun n => (p : A)^n * y n) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  change Tendsto (fun n => coeff i ((p : A)^n * y n)) atTop (𝓝 0)
  have ht : Tendsto (fun n : ℕ => ‖(p : D)^n‖) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mp
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ ht)
  intro n
  rw [show (p : A)^n = C ((p : D)^n) by rw [map_pow,map_natCast],coeff_C_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)

def cut (p : ℕ) [Fact p.Prime] (b : Idx) :
    MvPowerSeries Bool (PadicInt p) →+ MvPowerSeries Bool (PadicInt p) where
  toFun f := (trunc' (PadicInt p) b f : MvPolynomial Bool _)
  map_zero' := by simp
  map_add' f g := by rw [map_add,MvPolynomial.coe_add]

theorem cut_cont (b : Idx) : Continuous (cut p b) := by
  change Continuous (fun f : A => (cut p b f : Idx → D))
  refine continuous_pi fun i => ?_
  change Continuous (fun f : A => coeff i (trunc' D b f : A))
  simp only [MvPolynomial.coeff_coe,coeff_trunc']
  split
  · exact WithPiTopology.continuous_coeff _ _
  exact continuous_const

theorem compact_step (T : A →+ A) (hc : Continuous T) (x y : A)
    (step : ∀ φ : A, ∃ u v w r, φ = T u + v*x + w*y + (p : A)*r) (φ : A) :
    ∃ u v w, φ = T u + v*x + w*y := by
  have hi (n : ℕ) : ∃ u v w r, φ = T u + v*x + w*y + (p : A)^n*r := by
    induction n with
    | zero => exact ⟨0,0,0,φ,by simp⟩
    | succ n ih =>
      obtain ⟨u,v,w,r,h⟩ := ih
      obtain ⟨s,t,z,c,h'⟩ := step r
      refine ⟨u+(p^n : ℕ) • s,v+(p : A)^n*t,w+(p : A)^n*z,c,?_⟩
      rw [map_add,map_nsmul,nsmul_eq_mul,Nat.cast_pow,h,h']
      ring
  choose u v w r hr using hi
  let : CompactSpace A := inferInstanceAs (CompactSpace (Idx → D))
  let f (s : A × A × A) := T s.1 + s.2.1*x + s.2.2*y
  have hf : Continuous f := by unfold f; fun_prop
  have ht : Tendsto (fun n => φ - (p : A)^n * r n) atTop (𝓝 φ) := by
    simpa using (tendsto_const_nhds (x := φ)).sub (uniform_decay r)
  obtain ⟨⟨a,b,c⟩,h⟩ := (isCompact_range hf).isClosed.mem_of_tendsto ht
    (.of_forall fun n => ⟨(u n,v n,w n),(eq_sub_iff_add_eq.mpr (hr n).symm)⟩)
  exact ⟨a,b,c,h.symm⟩

/-- Polynomial representatives modulo a pair of distinguished elements,
without a division algorithm or an assumption of polynomial membership. -/
theorem polynomial_pair (x y : A) (m n : ℕ)
    (hx : residue p x = X false ^ m) (hy : residue p y = X true ^ n)
    (φ : A) : ∃ P : MvPolynomial Bool D, φ - (P : A) ∈ Ideal.span {x,y} := by
  let b : Idx := Finsupp.single false m + Finsupp.single true n
  have h (ψ : A) : ψ - cut p b ψ ∈ box m n := by
    refine (box_iff _ _ _).mpr fun i hi hj => ?_
    have he : i ≤ b := by
      intro k
      cases k
      · simpa [b] using hi.le
      · simpa [b] using hj.le
    rw [map_sub,show cut p b ψ = (trunc' D b ψ : A) from rfl,
      MvPolynomial.coeff_coe,coeff_trunc',ite_eq_left he,sub_self]
  have hs (ψ : A) : ∃ u v w r, ψ = cut p b u + v*x + w*y + (p : A)*r := by
    obtain ⟨v,w,hvw⟩ := Ideal.mem_span_pair.mp (h ψ)
    have hr : ψ - cut p b ψ - (v*x + w*y) ∈ RingHom.ker (residue p) := by
      rw [RingHom.mem_ker,← hvw,map_sub,map_add,map_add,map_mul,map_mul,map_mul,map_mul,
        map_pow,map_pow,residue_X,residue_X,hx,hy,sub_self]
    rw [residue_kernel,Ideal.mem_span_singleton] at hr
    obtain ⟨r,hr⟩ := hr
    exact ⟨ψ,v,w,r,by rw [← hr]; ring⟩
  obtain ⟨u,v,w,hu⟩ := compact_step _ (cut_cont b) x y hs φ
  refine ⟨trunc' D b u,Ideal.mem_span_pair.mpr ⟨v,w,?_⟩⟩
  change _ = φ - cut p b u
  rw [hu]; ring

end PlaneDiagonal
end
