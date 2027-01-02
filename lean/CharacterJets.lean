module

public import PlaneReduction
public import Mathlib.RingTheory.MvPowerSeries.PiTopology

/-!
Simultaneous finite approximations of a character and its geometric
sum. Their defining identities are closed in the coefficient topology.
The last step realizes each finite approximation in the algebraic tensor,
with an exact prescribed diagonal and no completed tensor product.
-/

@[expose] public section

noncomputable section
namespace CharacterJets
open Polynomial

variable {D A E : Type} [CommRing D] [CommRing A] [CommRing E] (ι : D →+* A)

/-- Simultaneous jets for a power and a divided difference. The last
argument is the constant term still to be subtracted in this row. -/
def Rows (f u v : A) : ℕ → A → A → A → Prop
  | 0, _, _, _ => True
  | n+1, g, h, e => ∃ (a : D) (b g' h' : A),
      g = ι a + f * g' ∧ h = b + f * h' ∧ ι a * v - e = (u - 1) * b ∧
      Rows f u v n g' h' (u*b)

theorem poly_rows (f u v : A) (n : ℕ) (P : D[X]) (Q : A[X]) (e : A)
    (he : P.map ι * C v - C e = (C u * (1 + X) - 1) * Q) :
    Rows ι f u v n (eval f (P.map ι)) (eval f Q) e := by
  induction n generalizing P Q e with
  | zero => trivial
  | succ n ih =>
    have h₀ := congrArg (eval 0) he
    simp only [eval_sub,eval_mul,eval_C,eval_add,eval_one,eval_X,add_zero,mul_one,
      ← coeff_zero_eq_eval_zero,coeff_map] at h₀
    have hp : P.map ι = X * (P.divX.map ι) + C (ι (P.coeff 0)) := by
      simpa only [Polynomial.map_add,Polynomial.map_mul,map_X,map_C] using
        congrArg (Polynomial.map ι) (X_mul_divX_add P).symm
    have hq := (X_mul_divX_add Q).symm
    refine ⟨P.coeff 0,Q.coeff 0,_,_,?_,?_,h₀,ih P.divX Q.divX (u*Q.coeff 0) ?_⟩
    · rw [hp,eval_add,eval_mul,eval_X,eval_C,add_comm]
    · rw [congrArg (eval f) hq,eval_add,eval_mul,eval_X,eval_C,add_comm]
    rw [hp,hq] at he
    have hc : C (ι (P.coeff 0)) * C v - C e = (C u - 1) * C (Q.coeff 0) := by
      rw [← map_mul,← map_sub,h₀,map_mul,map_sub,map_one]
    suffices heq : X * (P.divX.map ι * C v - C (u * Q.coeff 0)) =
        X * ((C u * (1 + X) - 1) * Q.divX) by
      ext i
      simpa only [coeff_X_mul] using congrArg (fun T : A[X] => T.coeff (i+1)) heq
    rw [map_mul]
    linear_combination he - hc

theorem nat_rows (f u : A) (hu : u * (1 + f) = 1) (n m : ℕ) :
    Rows ι f u (u^m) n ((1 + f)^m) (ι (m:D)) 1 := by
  let Q : A[X] := ∑ i ∈ Finset.range m, (C u * (1 + X))^i
  have ht := poly_rows ι f u (u^m) n ((1 + X)^m) Q 1 (by
    rw [mul_geom_sum,Polynomial.map_pow,Polynomial.map_add,map_X,Polynomial.map_one,
      map_one,map_pow,mul_pow,mul_comm])
  simpa only [Polynomial.map_pow,Polynomial.map_add,map_X,Polynomial.map_one,
    eval_pow,eval_one,eval_add,eval_X,Q,eval_finsetSum,eval_mul,eval_C,hu,one_pow,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,map_natCast] using ht

theorem realize (L R : A →+* E) (μ : E →+* A)
    (hL : ∀ a, μ (L a) = a) (hR : ∀ a, μ (R a) = a) (hi : ∀ a, L (ι a) = R (ι a))
    {f u v g h e : A} {n : ℕ} (hj : Rows ι f u v n g h e) :
    ∃ t : E, μ t = h ∧ L f ^ n ∣ L g * R v - R e - t * (R u * (1 + L f) - 1) := by
  induction n generalizing g h e with
  | zero => exact ⟨R h,hR h,by simp⟩
  | succ n ih =>
    obtain ⟨a,b,g',h',rfl,rfl,h₁,h₂⟩ := hj
    obtain ⟨t,ht,w,hw⟩ := ih h₂
    refine ⟨R b + L f * t,by rw [map_add,map_mul,ht,hR,hL],w,?_⟩
    have he := congrArg R h₁
    simp only [map_sub,map_mul,map_one] at he
    rw [map_add,map_mul,hi,pow_succ']
    rw [map_mul] at hw
    linear_combination he + L f * hw

section Topology
variable [TopologicalSpace A] [CompactSpace A] [T2Space A] [IsTopologicalRing A]
  [TopologicalSpace D] [CompactSpace D] [T2Space D]
  (hι : Continuous ι)

include hι in
theorem closed_rows (f u : A) (n : ℕ)
    {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (v g h e : T → A) (hv : Continuous v) (hg : Continuous g) (hh : Continuous h)
    (he : Continuous e) : IsClosed {x : T | Rows ι f u (v x) n (g x) (h x) (e x)} := by
  induction n generalizing T with
  | zero => simp [Rows]
  | succ n ih =>
    let W := {z : T × D × A × A × A | g z.1 = ι z.2.1 + f * z.2.2.2.1 ∧
      h z.1 = z.2.2.1 + f * z.2.2.2.2 ∧
      ι z.2.1 * v z.1 - e z.1 = (u - 1) * z.2.2.1 ∧
      Rows ι f u (v z.1) n z.2.2.2.1 z.2.2.2.2 (u * z.2.2.1)}
    have hc : IsClosed W := by
      refine IsClosed.inter (isClosed_eq (hg.comp continuous_fst) ?_) (IsClosed.inter
        (isClosed_eq (hh.comp continuous_fst) ?_) (IsClosed.inter (isClosed_eq ?_ ?_)
          (ih _ _ _ _ (hv.comp continuous_fst) ?_ ?_ ?_))) <;> fun_prop
    have hw : {x : T | Rows ι f u (v x) (n+1) (g x) (h x) (e x)} = Prod.fst '' W := by
      ext x
      constructor
      · rintro ⟨a,b,g',h',hc⟩
        exact ⟨(x,a,b,g',h'),hc,rfl⟩
      rintro ⟨⟨x,a,b,g',h'⟩,hz,rfl⟩
      exact ⟨a,b,g',h',hz⟩
    rw [hw]
    exact (hc.isCompact.image continuous_fst).isClosed
end Topology

end CharacterJets
end
