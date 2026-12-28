import AdS5CFT4.SUSY.FermionicTraceAmitsurLevitzki
import Mathlib.Data.Matrix.Basis
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Preorder.Finite
/-! Sharp physical finite-color degree: the alternating polynomial
of degree 2N−1 is not silently zero. An actual sequence of matrix
units along a directed line has one surviving ordered product. -/
noncomputable section
namespace AdS5CFT4.SUSY.FermionicTracePolarization
open Matrix Finset
open scoped Classical BigOperators

lemma adjacent_zero {A I : Type*} [Ring A] (X : I→A) (k : ℕ)
    (f : Fin (k+1)→I) (r : Fin k)
    (h : X (f r.castSucc)*X (f r.succ)=0) : ordered (k+1) X f=0 := by
  induction k with
  | zero => exact Fin.elim0 r
  | succ k IH =>
    by_cases H:r.val=0
    · have Hr:r=0:=Fin.ext H
      subst r
      rw [ordered_succ,ordered_succ,←mul_assoc]
      change (X (f 0)*X (f 1))*_=0
      have H' : X (f 0)*X (f 1)=0:=h
      rw [H',zero_mul]
    · let q : Fin k := ⟨r.val-1,by omega⟩
      have e₁:q.castSucc.succ=r.castSucc := by apply Fin.ext; dsimp [q]; omega
      have e₂:q.succ.succ=r.succ := by apply Fin.ext; dsimp [q]; omega
      have E := IH (fun i=>f i.succ) q (by rw [e₁,e₂]; exact h)
      rw [ordered_succ,E,mul_zero]

lemma path_product (N k : ℕ) (a b : Fin (k+1)→Fin N)
    (h : ∀ i : Fin k, b i.castSucc=a i.succ) :
    ordered (k+1) (fun i=>Matrix.single (a i) (b i) (1:ℂ)) id =
      Matrix.single (a 0) (b (Fin.last k)) 1 := by
  induction k with
  | zero => simp [ordered,List.ofFn_succ]
  | succ k IH =>
    rw [ordered_succ]
    have E := IH (fun i=>a i.succ) (fun i=>b i.succ)
      (fun i=>h i.succ)
    change Matrix.single (a 0) (b 0) (1:ℂ) *
      ordered (k+1) (fun i=>Matrix.single (a i.succ) (b i.succ) (1:ℂ)) id = _
    rw [E]
    have H : b 0=a (Fin.succ (0:Fin (k+1))):=h 0
    rw [H,Matrix.single_mul_single_same,one_mul]
    rfl

def row (d : ℕ) (i : Fin (2*d+1)) : Fin (d+1) := ⟨i.val/2,by omega⟩
def col (d : ℕ) (i : Fin (2*d+1)) : Fin (d+1) := ⟨(i.val+1)/2,by omega⟩
def lineMat (d : ℕ) (i : Fin (2*d+1)) : Matrix (Fin (d+1)) (Fin (d+1)) ℂ :=
  Matrix.single (row d i) (col d i) 1

lemma descent_zero (d : ℕ) (i j : Fin (2*d+1)) (h : j < i) :
  lineMat d i*lineMat d j=0 := by
  apply Matrix.single_mul_single_of_ne
  intro E
  have H := congrArg Fin.val E
  dsimp [row,col] at H
  have hh : j.val < i.val:=h
  omega

lemma only_identity (d : ℕ) (σ : Equiv.Perm (Fin (2*d+1))) (h : σ≠1) :
    ordered (2*d+1) (lineMat d) σ=0 := by
  by_contra hz
  have hm : Monotone σ := by
    apply Fin.monotone_iff_le_succ.mpr
    intro r
    by_contra! H
    exact hz (adjacent_zero (lineMat d) (2*d) σ r (descent_zero d _ _ H))
  have hs : StrictMono σ := fun a b h=>lt_of_le_of_ne (hm h.le) (fun e=>h.ne (σ.injective e))
  apply h
  apply Equiv.ext
  intro i
  exact congrFun hs.eq_id i

lemma identity_product (d : ℕ) :
    ordered (2*d+1) (lineMat d) id = Matrix.single (row d 0) (col d (Fin.last (2*d))) (1:ℂ) := by
  exact path_product (d+1) (2*d) (row d) (col d) (fun i=>Fin.ext rfl)

theorem sharp_standard (d : ℕ) :
    standardPoly (lineMat d) ≠ 0 := by
  unfold standardPoly
  rw [sum_eq_single 1]
  · simp only [map_one,Units.val_one,Int.cast_one,one_smul]
    change ordered (2*d+1) (lineMat d) id ≠ 0
    rw [identity_product]
    intro H
    have E:=congrArg (fun M : Matrix (Fin (d+1)) (Fin (d+1)) ℂ => M (row d 0) (col d (Fin.last (2*d)))) H
    simp at E
  · intro σ _ h
    rw [only_identity d σ h,smul_zero]
  · simp

#print axioms sharp_standard
end AdS5CFT4.SUSY.FermionicTracePolarization
