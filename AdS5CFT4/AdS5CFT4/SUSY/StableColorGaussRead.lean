import AdS5CFT4.SUSY.StableColorUnits
import AdS5CFT4.SUSY.StableColorTraceRead
import AdS5CFT4.SUSY.FullMixedSUGauss
/-! Literal finite-color Gauss generator on actual mixed SU words
is the commutator with the tensor-representation infinitesimal
generator, prior to color tensor synthesis. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open FullMixed Matrix Finset
open scoped Classical BigOperators

def marked {K L N m:ℕ} (c:Fin m→Label K L) (x y:ColorWord N m) : Fin m→MMode K L N :=
  fun i=>(c i,x i,y i)

lemma read_single {K L N m:ℕ} {W:Type*} [AddCommGroup W] [Module ℂ W]
    (F:Word K L N→W) (c:Fin (m+2)→Label K L) (x y:ColorWord N (m+2)) :
    tensorRead F c (Matrix.single x y (1:ℂ))=F (List.ofFn (marked c x y)) := by
  change (∑u:ColorWord N (m+2),∑v:ColorWord N (m+2),
      (Matrix.single x y (1:ℂ)) u v • F (List.ofFn (marked c u v)))=_
  simp [Matrix.single_apply,ite_and,ite_smul,sum_ite_eq,sum_ite_eq']

lemma marked_update_row {K L N m:ℕ} (c:Fin m→Label K L) (x y:ColorWord N m)
    (i:Fin m) (a:Fin N) :
    marked c (Function.update x i a) y=Function.update (marked c x y) i (c i,a,y i) := by
  funext j
  by_cases J:j=i <;> simp [marked,J,Function.update_of_ne]

lemma marked_update_col {K L N m:ℕ} (c:Fin m→Label K L) (x y:ColorWord N m)
    (i:Fin m) (b:Fin N) :
    marked c x (Function.update y i b)=Function.update (marked c x y) i (c i,x i,b) := by
  funext j
  by_cases J:j=i <;> simp [marked,J,Function.update_of_ne]

def suRead {K L N m:ℕ} (c:Fin (m+2)→Label K L) : ColorTensor N (m+2)→ₗ[ℂ]Mix K L N :=
  tensorRead suWordState c

lemma su_left_read {K L N m:ℕ} (a b:Fin N) (c:Fin (m+2)→Label K L)
    (x y:ColorWord N (m+2)) (i:Fin (m+2)) :
    suRead c (slotTensor i (unit a b)*Matrix.single x y 1)=
      suLeft a b (marked c x y) i := by
  rw [unit_mul_tensor_single]
  unfold suLeft suRead
  by_cases H:b=x i <;> simp [marked,H,read_single,←marked_update_row]

lemma su_right_read {K L N m:ℕ} (a b:Fin N) (c:Fin (m+2)→Label K L)
    (x y:ColorWord N (m+2)) (i:Fin (m+2)) :
    suRead c (Matrix.single x y 1*slotTensor i (unit a b))=
      suRight a b (marked c x y) i := by
  rw [tensor_single_mul_unit]
  unfold suRight suRead
  by_cases H:a=y i <;> simp [marked,H,read_single,←marked_update_col]

lemma gauss_unit_read {K L N m:ℕ} (a b:Fin N) (c:Fin (m+2)→Label K L)
    (x y:ColorWord N (m+2)) :
    G a b (suRead c (Matrix.single x y 1))=
      suRead c (totalSlot (unit a b)*Matrix.single x y 1-
        Matrix.single x y 1*totalSlot (unit a b)) := by
  have R:suRead c (Matrix.single x y 1)=suWordState (List.ofFn (marked c x y)) :=
    read_single _ _ _ _
  rw [R,actual_G_su_slots]
  simp only [totalSlot,Matrix.sum_mul,Matrix.mul_sum,map_sub,map_sum,su_left_read,su_right_read]

theorem actual_gauss_tensor_read {K L N m:ℕ} (a b:Fin N) (c:Fin (m+2)→Label K L)
    (T:ColorTensor N (m+2)) :
    G a b (suRead c T)=suRead c (totalSlot (unit a b)*T-T*totalSlot (unit a b)) := by
  have S:T=∑x:ColorWord N (m+2),∑y:ColorWord N (m+2),T x y • Matrix.single x y 1 := by
    conv_lhs=>rw [matrix_eq_sum_single T]
    simp [smul_single]
  conv_lhs=>rw [S]
  conv_rhs=>rw [S]
  simp only [map_sum,map_smul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,map_sub]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  rw [gauss_unit_read,map_sub,smul_sub]

#print axioms gauss_unit_read
#print axioms actual_gauss_tensor_read
end AdS5CFT4.SUSY.StableColor
