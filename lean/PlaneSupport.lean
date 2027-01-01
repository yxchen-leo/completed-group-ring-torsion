module

public import TorsionSpec
public import Mathlib.RingTheory.AdicCompletion.Noetherian

/-!
From supported boundary data to integral additive torsion. The inputs to recover
are explicit. The geometric computation of those inputs is a separate question.
-/

@[expose] public section

namespace PlaneSupport
open AddCommGroup Module
variable {ι F C M N : Type} [AddCommGroup F] [AddCommGroup C]
  [AddCommGroup M] [AddCommGroup N]

/-- Restrict a monomorphism with torsion-free cokernel to the torsion subgroups. -/
theorem restrict_torsion (f : C →+ M) (hin : Function.Injective f)
    (hr : ∀ x ∈ torsion M, ∃ y, f y = x) :
    Nonempty (torsion C ≃+ torsion M) := by
  have h (x : C) : f x ∈ torsion M ↔ x ∈ torsion C := by
    rw [mem_torsion,mem_torsion,isOfFinAddOrder_iff_nsmul_eq_zero,
      isOfFinAddOrder_iff_nsmul_eq_zero]
    exact exists_congr fun n => and_congr_right fun _ => by
      rw [← map_nsmul, ← map_zero f, hin.eq_iff]
  let g : torsion C →+ torsion M :=
    (f.comp (torsion C).subtype).codRestrict _ (fun x => (h _).mpr x.2)
  refine ⟨AddEquiv.ofBijective g ⟨fun x y e => Subtype.ext (hin (congrArg Subtype.val e)),?_⟩⟩
  rintro ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := hr x hx
  exact ⟨⟨y,(h y).mp hx⟩,rfl⟩

theorem direct_torsion :
    Nonempty ((ι →₀ torsion C) ≃+ torsion (ι →₀ C)) := by
  let f : (ι →₀ torsion C) →+ (ι →₀ C) := Finsupp.mapRange.addMonoidHom (torsion C).subtype
  have h (x : ι →₀ torsion C) : f x ∈ torsion (ι →₀ C) := by
    induction x using Finsupp.induction with
    | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
    | single_add i b x _ _ ih =>
      rw [map_add]
      refine AddSubgroup.add_mem _ ?_ ih
      obtain ⟨n,hn,e⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ((mem_torsion _).mp b.2)
      rw [mem_torsion,isOfFinAddOrder_iff_nsmul_eq_zero]
      refine ⟨n,hn,?_⟩
      change n • Finsupp.mapRange (torsion C).subtype (map_zero _) (Finsupp.single i b) = _
      rw [Finsupp.mapRange_single,Finsupp.smul_single]
      change Finsupp.single i (n • b.val) = 0
      rw [e,Finsupp.single_zero]
  let g := f.codRestrict (torsion (ι →₀ C)) h
  refine ⟨AddEquiv.ofBijective g ⟨?_,?_⟩⟩
  · intro x y e
    exact Finsupp.mapRange_injective (torsion C).subtype (map_zero _)
      Subtype.val_injective (congrArg Subtype.val e)
  rintro ⟨x,hx⟩
  obtain ⟨n,hn,e⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ((mem_torsion _).mp hx)
  have ht (i : ι) : x i ∈ torsion C := by
    rw [mem_torsion,isOfFinAddOrder_iff_nsmul_eq_zero]
    exact ⟨n,hn,DFunLike.congr_fun e i⟩
  let u : ι →₀ torsion C := ⟨x.support,fun i => ⟨x i,ht i⟩,fun i => by
    rw [Finsupp.mem_support_iff]
    exact not_congr ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩⟩
  exact ⟨u,Subtype.ext (Finsupp.ext (fun _ => rfl))⟩

theorem identify (q : F →+ C) (hq : Function.Surjective q)
    (ψ : F →+ M) (hker : ∀ x, ψ x = 0 ↔ q x = 0)
    (hr : ∀ x ∈ torsion M, ∃ y, ψ y = x) :
    Nonempty (torsion C ≃+ torsion M) := by
  obtain ⟨s,hs⟩ := hq.hasRightInverse
  let g : {g : F →+ M // q.ker ≤ g.ker} := ⟨ψ,fun x hx => (hker x).mpr hx⟩
  let f := q.liftOfRightInverse s hs g
  have h (x) : f (q x) = ψ x := AddMonoidHom.liftOfRightInverse_comp_apply q s hs g x
  apply restrict_torsion f
  · apply (injective_iff_map_eq_zero f).mpr
    intro x
    obtain ⟨y,rfl⟩ := hq x
    rw [h,hker]
    exact id
  · intro x hx
    obtain ⟨y,rfl⟩ := hr x hx
    exact ⟨q y,h y⟩

variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => PadicInt p

omit hp in
/-- Multiplication by p on degree zero is injective if mod-p cycles
lift. The condition allows an error by a boundary in degree one. -/
theorem lift_cycles (d : F →+ M) (π : M →+ N) (hπ : Function.Surjective π)
    (hex : ∀ x, π x = 0 ↔ ∃ y, d y = x)
    (hreg : Function.Injective (fun x : M => p • x))
    (hlift : ∀ y, (∃ x, d y = p • x) → ∃ z t, d z = 0 ∧ y = z + p • t) :
    Function.Injective (fun x : N => p • x) := by
  intro a b he
  change p • a = p • b at he
  obtain ⟨x,hx⟩ := hπ (a-b)
  have hh : π (p • x) = 0 := by rw [map_nsmul,hx,smul_sub,he,sub_self]
  obtain ⟨y,hy⟩ := (hex _).mp hh
  obtain ⟨z,t,hz,rfl⟩ := hlift y ⟨x,hy⟩
  rw [map_add,hz,zero_add,map_nsmul] at hy
  exact sub_eq_zero.mp (hx.symm.trans ((hex _).mpr ⟨t,hreg hy⟩))

theorem no_torsion [Module (PadicInt p) N] (h : Function.Injective (fun x : N => p • x))
    (x : N) (hx : x ∈ torsion N) : x = 0 := by
  obtain ⟨m,hm,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ((mem_torsion _).mp hx)
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hd : p ∣ m
    · obtain ⟨n,rfl⟩ := hd
      rw [mul_smul] at he
      have hn := Nat.pos_of_mul_pos_left hm
      exact ih n (by simpa using Nat.mul_lt_mul_of_pos_right hp.out.one_lt hn) hn
        (h (he.trans (smul_zero p).symm))
    have hu : IsUnit (m : D) :=
      PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hd))
    exact hu.smul_eq_zero.mp (by rw [Nat.cast_smul_eq_nsmul,he])

variable {V : Type} [AddCommGroup V] [Module (PadicInt p) V] [Module.Finite (PadicInt p) V]

/-- Separatedness is needed only for the finite coefficient quotient.
There is no topology or separatedness hypothesis on the target M. -/
theorem separated (x : V) (h : ∀ a : ℕ, 0 < a → ∃ y, x = (p^a : ℕ) • y) :
    x = 0 := by
  apply IsHausdorff.haus' (I := IsLocalRing.maximalIdeal D)
  intro n
  rw [SModEq.zero,PadicInt.maximalIdeal_eq_span_p,Ideal.span_singleton_pow]
  by_cases hn : n = 0
  · subst n
    simp
  obtain ⟨y,rfl⟩ := h n (Nat.pos_of_ne_zero hn)
  rw [← Nat.cast_smul_eq_nsmul D, Nat.cast_pow]
  exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top

/-- Integral recovery for a two-open computation. The inputs isolate the
geometric steps: annihilation of integral line relations, boundary containment
at every precision, exactness off the origin and lifting of cycles. -/
theorem recover [Module (PadicInt p) N] (B : Submodule D V)
    (ψ : (ι →₀ V) →+ M) (ρ : M →+ N)
    (hB : ∀ x, (∀ i, x i ∈ B) → ψ x = 0)
    (hred : ∀ x, ψ x = 0 → ∀ i, ∀ a : ℕ, 0 < a →
       ∃ y, x i - (p^a : ℕ) • y ∈ B)
    (hex : ∀ z, ρ z = 0 → ∃ y, ψ y = z)
    (hreg : Function.Injective (fun z : N => p • z)) :
    Nonempty ((ι →₀ torsion (V ⧸ B)) ≃+ torsion M) := by
  let q : (ι →₀ V) →+ (ι →₀ (V ⧸ B)) := Finsupp.mapRange.addMonoidHom B.mkQ.toAddMonoidHom
  have hq : Function.Surjective q :=
    Finsupp.mapRange_surjective _ (map_zero B.mkQ.toAddMonoidHom) (Submodule.Quotient.mk_surjective B)
  have hk (x) : ψ x = 0 ↔ q x = 0 := by
    constructor
    · intro h
      ext i
      change B.mkQ (x i) = 0
      apply separated (p := p)
      intro a ha
      obtain ⟨y,hy⟩ := hred x h i a ha
      refine ⟨B.mkQ y,?_⟩
      rw [← map_nsmul,← sub_eq_zero,← map_sub]
      exact (Submodule.Quotient.mk_eq_zero B).mpr hy
    · intro h
      exact hB x (fun i => (Submodule.Quotient.mk_eq_zero B).mp (DFunLike.congr_fun h i))
  have hr (x) (hx : x ∈ torsion M) : ∃ y, ψ y = x := by
    apply hex
    apply no_torsion hreg
    obtain ⟨n,hn,e⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ((mem_torsion _).mp hx)
    exact (mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨n,hn,by rw [← map_nsmul,e,map_zero]⟩)
  obtain ⟨a⟩ := identify q hq ψ hk hr
  obtain ⟨b⟩ := direct_torsion (ι := ι) (C := V ⧸ B)
  exact ⟨b.trans a⟩

end PlaneSupport
