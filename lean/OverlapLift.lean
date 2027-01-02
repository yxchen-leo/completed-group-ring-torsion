module

public import ChartLift

/-!
The overlap correction and integral division.
An annihilator in the special fibre gives a leading row. Iteration moves the
residual to one chart. Only degrees zero and one are divided by p.
-/

@[expose] public section

noncomputable section
namespace Support.Low
open LinearMap
variable {R T P L Q : Type} [CommRing R] [AddCommGroup T] [AddCommGroup P]
  [AddCommGroup L] [AddCommGroup Q] [Module R T] [Module R P] [Module R L] [Module R Q]
variable (K : Low R T P L Q) (x y p : R) (J : Submodule R L)

/-- A leading term in a series annihilating each cycle on the generic fibre
of the special plane. Only the first nonzero row and its order are needed. -/
def GenericTwo : Prop := ∀ w, (∃ v, K.b w = p • v) →
  ∃ (a b : ℕ) (r : R) (q : Q) (l : L),
    (x^a*y^b) • w = (y^(b+1)*r) • w + K.c q + p • l

theorem iterate_row {w : L} {a b : ℕ} {r : R} {q : Q} {l : L}
    (h : (x^a*y^b) • w = (y^(b+1)*r) • w + K.c q + p • l)
    (n : ℕ) : ∃ (q' : Q) (l' : L),
      (x^(a*n)*y^b) • w = (y^(b+n)*r^n) • w + K.c q' + p • l' := by
  induction n with
  | zero => exact ⟨0,0,by simp⟩
  | succ n ih =>
    obtain ⟨q',l',h'⟩ := ih
    refine ⟨x^a • q' + (y^n*r^n) • q,x^a • l' + (y^n*r^n) • l,?_⟩
    calc
      _ = x^a • (x^(a*n)*y^b) • w := by rw [← mul_smul]; congr 1; ring
      _ = (y^n*r^n) • (x^a*y^b) • w + x^a • K.c q' + x^a • p • l' := by
        rw [h']; module
      _ = _ := by rw [h,map_add,map_smul,map_smul]; module

theorem overlap (hg : K.GenericTwo x y p) (n : ℕ) (w : L)
    (hw : ∃ v, K.b w = p • v) :
    ∃ (k : ℕ) (s : R) (q : Q) (l : L),
      (x*y)^k • w = y^(n+k) • s • w + K.c q + p • l := by
  obtain ⟨a,b,r,q,l,h⟩ := hg w hw
  obtain ⟨q',l',h'⟩ := K.iterate_row x y p h n
  refine ⟨a*n+b,x^b*r^n,(x^b*y^(a*n)) • q',(x^b*y^(a*n)) • l',?_⟩
  calc
    _ = (x^b*y^(a*n)) • (x^(a*n)*y^b) • w := by rw [← mul_smul]; congr 1; ring
    _ = _ := by rw [h',map_smul]; module

/-- The residual degree-two cycle is absorbed on the overlap. -/
theorem divide_overlap (hg : K.GenericTwo x y p) (hp : IsSMulRegular P p)
    (n : ℕ) {t : T} {u v : P} {w : L}
    (hu : K.d u = x^n • t) (hv : K.d v = y^n • t)
    (hw : K.b w = p • (x^n • v - y^n • u)) :
    ∃ (k : ℕ) (u' v' : P) (w' : L),
      K.Cycle (x^(n+k)) (y^(n+k)) t u' v' w' ∧
      (x*y)^k • w - p • w' ∈ K.thickBound (x^(n+k)) (y^(n+k)) := by
  obtain ⟨k,s,q,l,h⟩ := K.overlap x y p hg n w ⟨_,hw⟩
  let e := x^n • v - y^n • u
  have hd : K.d e = 0 := by
    unfold e
    rw [map_sub,map_smul,map_smul,hv,hu,smul_comm,sub_self]
  refine ⟨k,x^k • u + s • e,y^k • v,l,⟨?_,?_,?_⟩,?_⟩
  · rw [map_add,map_smul,map_smul,hu,hd,smul_zero,add_zero,pow_add,mul_comm,mul_smul]
  · rw [map_smul,hv,pow_add,mul_comm,mul_smul]
  · have he := congrArg K.b h
    rw [map_smul,map_add,map_add,map_smul,map_smul,K.bc,add_zero,map_smul,hw] at he
    apply hp
    change p • K.b l = p • _
    rw [← sub_eq_iff_eq_add'.mpr he]
    dsimp [e]
    module
  refine ⟨-(s • w),0,q,?_⟩
  rw [h,smul_zero,smul_neg,zero_sub,neg_neg,add_sub_cancel_right]

theorem strip_pair (hc : K.Charts x y p J) (hp : IsSMulRegular T p)
    (n : ℕ) {t : T} {u v : P} {w : L}
    (h : K.Cycle (x^n) (y^n) (p • t) u v w) :
    ∃ (i : ℕ) (a b : P) (z : L),
      K.d a = x^(n+i) • t ∧ K.d b = y^(n+i) • t ∧
      K.b z = p • (x^(n+i) • b - y^(n+i) • a) ∧
      (x*y)^i • w - z ∈ J ⊔ K.thickBound (x^(n+i)) (y^(n+i)) := by
  obtain ⟨i,a,b,⟨c,hc',h'⟩,⟨A,s,hA⟩,⟨B,r,hB⟩⟩ := K.open_lift x y p J hc n
    (u:=u) (v:=v) ⟨x^n • t,h.1.trans (smul_comm _ _ _)⟩
    ⟨y^n • t,h.2.1.trans (smul_comm _ _ _)⟩ (h.2.2 ▸ K.negligible_b p w)
  have ha : K.d a = 0 := h'.1.trans (smul_zero _)
  have hb : K.d b = 0 := h'.2.1.trans (smul_zero _)
  have he : K.b c = x^(n+i) • b - y^(n+i) • a := h'.2.2
  refine ⟨i,s,r,(x*y)^i • w - (c + (x^(n+i) • B - y^(n+i) • A)),?_,?_,?_,?_⟩
  · have e := congrArg K.d hA
    rw [map_sub,map_smul,map_add,K.db,ha,sub_zero,zero_add,map_smul,h.1] at e
    apply hp
    change p • K.d s = p • _
    rw [← e]
    module
  · have e := congrArg K.d hB
    rw [map_sub,map_smul,map_add,K.db,hb,sub_zero,zero_add,map_smul,h.2.1] at e
    apply hp
    change p • K.d r = p • _
    rw [← e]
    module
  · have h₁ := sub_eq_iff_eq_add.mp hA
    have h₂ := sub_eq_iff_eq_add.mp hB
    rw [map_sub,map_smul,map_add,he,map_sub,map_smul,map_smul,h.2.2]
    rw [show (x*y)^i • (x^n • v - y^n • u) =
      x^(n+i) • y^i • v - y^(n+i) • x^i • u by module,h₁,h₂]
    module
  rw [sub_sub_cancel]
  exact Submodule.mem_sup.mpr ⟨c,hc',_,⟨A,B,0,by simp⟩,rfl⟩

theorem change_thick (n k : ℕ) {w : L}
    (h : w ∈ J ⊔ K.thickBound (x^n) (y^n)) :
    (x*y)^k • w ∈ J ⊔ K.thickBound (x^(n+k)) (y^(n+k)) := by
  rcases Submodule.mem_sup.mp h with ⟨a,ha,_,⟨b,c,q,rfl⟩,rfl⟩
  rw [smul_add]
  exact Submodule.mem_sup.mpr ⟨_,J.smul_mem _ ha,_,⟨x^k • b,y^k • c,(x*y)^k • q,
    by rw [map_smul]; module⟩,rfl⟩

theorem divide (hc : K.Charts x y p J) (hg : K.GenericTwo x y p)
    (ht : IsSMulRegular T p) (hp : IsSMulRegular P p)
    (n : ℕ) {t : T} {u v : P} {w : L}
    (h : K.Cycle (x^n) (y^n) (p • t) u v w) :
    ∃ (k : ℕ) (u' v' : P) (w' : L),
      K.Cycle (x^(n+k)) (y^(n+k)) t u' v' w' ∧
      (x*y)^k • w - p • w' ∈ J ⊔ K.thickBound (x^(n+k)) (y^(n+k)) := by
  obtain ⟨i,a,b,z,ha,hb,hz,he⟩ := K.strip_pair x y p J hc ht n h
  obtain ⟨j,u',v',w',h',he'⟩ := K.divide_overlap x y p hg hp (n+i) ha hb hz
  refine ⟨i+j,u',v',w',?_⟩
  rw [← Nat.add_assoc]
  refine ⟨h',?_⟩
  have he'' := K.change_thick x y J _ j he
  rw [smul_sub,← mul_smul,mul_comm,← pow_add] at he''
  simpa only [sub_add_sub_cancel] using
    Submodule.add_mem _ he'' (Submodule.mem_sup_right he')

end Support.Low
end
