module

public import AxisWedges

/-!
Recover the torsion in the exterior quotient by constructing a retraction
onto the saturated relations from explicit determinant coordinates.
-/

@[expose] public section
noncomputable section
namespace AxisWedges
open Module AddCommGroup PairFactors
variable (p : ℕ) [hp : Fact p.Prime] {n : ℕ}
local notation "D" => PadicInt p
local notation "V" => ((Fin n → D) × (Fin n → D))
local notation "E" => (⋀[D]^2 V)
local notation "I" => Pairs n
local notation "C" => (I → D)

def horizontal : C →ₗ[D] E := Fintype.linearCombination D (hor p)
def vertical (a : Fin n → ℕ) : C →ₗ[D] E := Fintype.linearCombination D (vert p a)
def lift (a : Fin n → ℕ) : C →ₗ[D] E := Fintype.linearCombination D (prim p a)
def seeH : E →ₗ[D] C := LinearMap.pi (first p)
def seeV (a : Fin n → ℕ) : E →ₗ[D] C := LinearMap.pi (mixed p a)
def rel (a : Fin n → ℕ) : Submodule D E :=
  Submodule.span D (Set.range (hor p) ∪ Set.range (vert p a))

theorem h_read (x : C) : seeH p (horizontal p x) = x := by
  funext i
  simp [seeH,horizontal,Fintype.linearCombination_apply,map_sum,first_hor]

theorem h_zero (a : Fin n → ℕ) (x : C) : seeH p (lift p a x) = 0 := by
  funext i
  simp [seeH,lift,Fintype.linearCombination_apply,map_sum,first_prim]

theorem v_read (a : Fin n → ℕ) (x : C) : seeV p a (lift p a x) = x := by
  funext i
  simp [seeV,lift,Fintype.linearCombination_apply,map_sum,mixed_prim]

theorem v_zero (a : Fin n → ℕ) (x : C) : seeV p a (horizontal p x) = 0 := by
  funext i
  simp [seeV,horizontal,Fintype.linearCombination_apply,map_sum,mixed_hor]

theorem difference (a : Fin n → ℕ) (x : C) :
    vertical p a x - horizontal p x = lift p a (fun i => scale p a i * x i) := by
  simp only [vertical,horizontal,lift,Fintype.linearCombination_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_sub,normalize,mul_comm,mul_smul]

theorem span_iff (a : Fin n → ℕ) (z : E) :
    z ∈ rel p a ↔ ∃ x y : C, horizontal p x + lift p a (fun i => scale p a i * y i) = z := by
  rw [rel,Submodule.span_union,← Fintype.range_linearCombination,
    ← Fintype.range_linearCombination,Submodule.mem_sup]
  constructor
  · rintro ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
    refine ⟨x + y,y,?_⟩
    rw [map_add,← difference]
    change _ = horizontal p x + vertical p a y
    abel
  rintro ⟨x,y,rfl⟩
  refine ⟨_,⟨x-y,rfl⟩,_,⟨y,rfl⟩,?_⟩
  change horizontal p (x-y) + vertical p a y = _
  rw [map_sub,← difference]
  abel

def lo (a : Fin n → ℕ) (q : I) := a q.val.1
def hi (a : Fin n → ℕ) (q : I) := a q.val.2

theorem in_rel (a : Fin n → ℕ) (x : C) :
    lift p a x ∈ rel p a ↔ reduce p (lo a) (hi a) x = 0 := by
  rw [span_iff,← PairFactors.kernel]
  constructor
  · rintro ⟨v,y,hy⟩
    have h := congrArg (seeV p a) hy
    rw [map_add,v_zero,zero_add,v_read,v_read] at h
    refine ⟨y,?_⟩
    rw [normal]
    exact congrArg _ h
  rintro ⟨y,hy⟩
  rw [normal] at hy
  have h := congrArg (selectCoord p (lo a) (hi a)) hy
  rw [split,split] at h
  refine ⟨0,y,?_⟩
  rw [map_zero,zero_add]
  exact congrArg _ h

theorem project (a : Fin n → ℕ) (z : E) (k : ℕ) (hk : 0 < k)
    (h : k • z ∈ rel p a) :
    horizontal p (seeH p z) + lift p a (seeV p a z) = z := by
  obtain ⟨v,y,hy⟩ := (span_iff p a _).mp h
  apply smul_right_injective E (Nat.cast_ne_zero.mpr hk.ne' : (k : D) ≠ 0)
  change (k:D) • _ = (k:D) • _
  rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,smul_add,← map_nsmul,← map_nsmul,
    ← map_nsmul,← map_nsmul,← hy,map_add (seeH p),map_add (seeV p a),h_read,h_zero,v_zero,v_read,add_zero,zero_add]

/-- The torsion for the precise horizontal and vertical wedge relations of
Section 5.2. This is an additive equivalence including ties and zero exponents. -/
theorem elementary (a : Fin n → ℕ) :
    Nonempty (((q : I) → ZMod (p ^ min (a q.val.1) (a q.val.2))) ≃+
      torsion (E ⧸ rel p a)) := by
  let B := rel p a
  let ψ := (B.mkQ.comp (lift p a)).toAddMonoidHom
  have hk (x) : ψ x = 0 ↔ reduce p (lo a) (hi a) x = 0 :=
    (Submodule.Quotient.mk_eq_zero B).trans (in_rel p a x)
  have hr (z) (hz : z ∈ torsion (E ⧸ B)) : ∃ y, ψ y = z := by
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective B z
    obtain ⟨k,hk',he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ((mem_torsion _).mp hz)
    rw [← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero] at he
    have h := congrArg B.mkQ (project p a x k hk' he)
    have hu : B.mkQ (horizontal p (seeH p x)) = 0 := by
      apply (Submodule.Quotient.mk_eq_zero B).mpr
      rw [show B = rel p a from rfl,span_iff]
      exact ⟨seeH p x,0,by simp; exact map_zero _⟩
    rw [map_add,hu,zero_add] at h
    exact ⟨seeV p a x,h⟩
  obtain ⟨e⟩ := PlaneSupport.identify _ (onto p (lo a) (hi a)) ψ hk hr
  have ht : torsion ((q : I) → ZMod (p ^ min (lo a q) (hi a q))) = ⊤ :=
    top_unique fun x _ => (mem_torsion _).mpr (isOfFinAddOrder_of_finite _)
  rw [ht] at e
  exact ⟨AddSubgroup.topEquiv.symm.trans e⟩

end AxisWedges
