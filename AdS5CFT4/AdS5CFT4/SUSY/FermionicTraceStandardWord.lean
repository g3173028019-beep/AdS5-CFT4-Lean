import AdS5CFT4.SUSY.FermionicTracePolarization
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
/-! The ordered expansion of the polarized exterior matrix power.
No commuting-matrix assumption in the ordered color products. -/
noncomputable section
namespace AdS5CFT4.SUSY.FermionicTracePolarization
open Matrix Finset
open scoped Classical BigOperators

def ordered (m : ℕ) {A I : Type*} [Monoid A] (X : I→A) (f : Fin m→I) : A :=
  (List.ofFn fun i=>X (f i)).prod

lemma ordered_succ (m : ℕ) {A I : Type*} [Monoid A] (X : I→A) (f : Fin (m+1)→I) :
    ordered (m+1) X f=X (f 0)*ordered m X (fun i=>f i.succ) := by simp [ordered,List.ofFn_succ]

theorem sum_power_words {A I : Type*} [Ring A] [Fintype I] (X : I→A) (m : ℕ) :
    (∑ a:I,X a)^m=∑ f:Fin m→I,ordered m X f := by
  induction m with
  | zero => simp [ordered]
  | succ m IH =>
    rw [pow_succ',IH,sum_mul]
    simp_rw [mul_sum]
    calc
      _ = ∑ p : I×(Fin m→I), X p.1*ordered m X p.2 :=
        (Fintype.sum_prod_type (fun p : I×(Fin m→I)=>X p.1*ordered m X p.2)).symm
      _ = _ := by
        apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m+1)=>I))
        intro p
        rw [ordered_succ,Fin.consEquiv_apply,Fin.cons_zero]
        rfl

def liftM {N : ℕ} {I : Type*} (X : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) (E I) := X.map (algebraMap ℂ (E I))

def η {I : Type*} (i : I) : E I := ExteriorAlgebra.ι ℂ (Pi.single i 1)

lemma load_as_sum {N : ℕ} {I : Type*} [Fintype I] (X : I→Matrix (Fin N) (Fin N) ℂ) :
    polMat X=∑ a:I,η a • liftM (I:=I) (X a) := by
  ext i j
  simp only [polMat,Matrix.sum_apply,Matrix.smul_apply,liftM,Matrix.map_apply,smul_eq_mul]
  apply sum_congr rfl
  intro a _
  rw [Algebra.smul_def]
  exact Algebra.commutes (X a i j) (η a)

lemma lift_mul {N : ℕ} {I : Type*} (X Y : Matrix (Fin N) (Fin N) ℂ) (v w : E I) :
    (v • liftM (I:=I) X)*(w • liftM (I:=I) Y)=(v*w) • liftM (I:=I) (X*Y) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.smul_apply,liftM,Matrix.map_apply,smul_eq_mul,map_sum,map_mul,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_assoc v,←mul_assoc (algebraMap ℂ (E I) (X i k)) w,
    (Algebra.commutes (X i k) w)]
  simp only [mul_assoc]

lemma ordered_lift {N : ℕ} {I : Type*} (X : I→Matrix (Fin N) (Fin N) ℂ) (m : ℕ) (f : Fin m→I) :
    ordered m (fun a=>η a • liftM (I:=I) (X a)) f =
      ExteriorAlgebra.ιMulti ℂ m (fun i=>(Pi.single (f i) (1:ℂ):I→ℂ)) • liftM (I:=I) (ordered m X f) := by
  induction m with
  | zero => simp [ordered,liftM]
  | succ m IH =>
    rw [ordered_succ,ordered_succ,ExteriorAlgebra.ιMulti_succ_apply]
    rw [IH (fun i=>f i.succ),lift_mul]
    rfl

theorem loaded_expansion {N : ℕ} {I : Type*} [Fintype I]
    (X : I→Matrix (Fin N) (Fin N) ℂ) (m : ℕ) :
    polMat X^m=∑ f:Fin m→I,ExteriorAlgebra.ιMulti ℂ m (fun i=>(Pi.single (f i) (1:ℂ):I→ℂ)) • liftM (I:=I) (ordered m X f) := by
  rw [load_as_sum,sum_power_words]
  apply sum_congr rfl
  intro f _
  exact ordered_lift X m f

#print axioms loaded_expansion
end AdS5CFT4.SUSY.FermionicTracePolarization
