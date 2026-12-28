import AdS5CFT4.Perturbative.SixTraceCubic
import AdS5CFT4.Perturbative.BMNRankTwo

/-! # Low-rank physical quotient of the length-six block

The actual traceless 2×2 and 3×3 color matrices have Cayley–Hamilton
relations. They remove spurious coefficient eigenstates, including the
complex rank-two pair. No finite-N trace basis is assumed independent. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SixMix
open Matrix BMN
set_option linter.unusedSimpArgs false

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem U_at (X Z:Mat ι ℂ) :
    readAt X Z U=(X*X*Z^4).trace-(X*Z*X*Z^3).trace := by
  simp [U,A,B,eval_two,Matrix.mul_assoc]
theorem V_at (X Z:Mat ι ℂ) :
    readAt X Z V=(X*Z*X*Z^3).trace-(X*Z^2*X*Z^2).trace := by
  simp [V,B,C,eval_two,Matrix.mul_assoc]
theorem W_at (X Z:Mat ι ℂ) :
    readAt X Z W=((X*X*Z^2).trace-(X*Z*X*Z).trace)*(Z^2).trace := by
  simp [W,D,E,Z2,blockFour,alternatingFour,obs_at,valueWord,pow_two,Matrix.mul_assoc,sub_mul]

theorem U_W_cube (X Z:Mat ι ℂ) (t:ℂ)
    (h:Z^3=((Z^2).trace/2) • Z+t • (1:Mat ι ℂ)) :
    readAt X Z W=2*readAt X Z U := by
  rw [U_at,W_at,show Z^4=Z*Z^3 by rw [pow_succ'],h]
  simp [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,Matrix.mul_assoc]
  have e:(X*(Z*X)).trace=(X*(X*Z)).trace := Matrix.trace_mul_cycle' X Z X
  rw [e,pow_two]
  ring

/-- Traceless three-color identity, directly in the actual matrix entries. -/
theorem rank3_cube (Z:Mat (Fin 3) ℂ) (h:Z.trace=0) :
    Z^3=((Z^2).trace/2) • Z+Z.det • (1:Mat (Fin 3) ℂ) := by
  have d:Z 2 2= -Z 0 0-Z 1 1 := by
    have H:Z 0 0+Z 1 1+Z 2 2=0:=by simpa [Matrix.trace,Fin.sum_univ_three,add_assoc] using h
    linear_combination H
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_succ,Matrix.mul_apply,Matrix.trace,Fin.sum_univ_three,Matrix.det_fin_three,
    Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,d] <;> ring

theorem rank2_cube (Z:Mat (Fin 2) ℂ) (h:Z.trace=0) :
    Z^3=((Z^2).trace/2) • Z := by
  have e:=BMN.RankTwo.traceless_square Z h
  have t:(Z^2).trace/2= -Z.det:=by rw [e];simp [Matrix.trace_smul] <;> ring
  rw [t,show Z^3=Z^2*Z by rw [pow_succ],e,Matrix.smul_mul,one_mul]

theorem rank2_W (X Z:Mat (Fin 2) ℂ) (h:Z.trace=0) :
    readAt X Z W=2*readAt X Z U := U_W_cube X Z 0 (by simpa using rank2_cube Z h)
theorem rank3_W (X Z:Mat (Fin 3) ℂ) (h:Z.trace=0) :
    readAt X Z W=2*readAt X Z U := U_W_cube X Z Z.det (rank3_cube Z h)

theorem rank2_V (X Z:Mat (Fin 2) ℂ) (h:Z.trace=0) :
    readAt X Z V= -readAt X Z U := by
  rw [V_at,U_at]
  rw [show Z^4=(Z^2)^2 by rw [←pow_mul],BMN.RankTwo.traceless_square Z h]
  simp [pow_two,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,Matrix.trace_smul,smul_eq_mul]

theorem eval_kills {ι:Type*} [Fintype ι] [DecidableEq ι] (X Z:Mat ι ℂ)
    (hX:X.trace=0) (hZ:Z.trace=0) (f:Bool) :
    readAt X Z (obs [f])=0 := by
  cases f <;> simp [obs_at,valueWord,hX,hZ]
theorem eval_constant {ι:Type*} [Fintype ι] [DecidableEq ι] (X Z:Mat ι ℂ) (z:ℂ) :
    readAt X Z (MvPolynomial.C z)=z := by simp [readAt]

theorem rank2_true_eigen (X Z:Mat (Fin 2) ℂ) (hX:X.trace=0) (hZ:Z.trace=0) :
    readAt X Z (oneLoop U)=20*readAt X Z U := by
  obtain ⟨e,_,_⟩:=actual_closed (readAt X Z) (eval_kills X Z hX hZ)
  rw [e,rank2_V X Z hZ,rank2_W X Z hZ]
  simp <;> ring

/-- All of the three formal coefficients read as just one physical state
at rank two; non-real formal cubic roots cannot yield nonzero eigenstates. -/
theorem rank2_state (X Z:Mat (Fin 2) ℂ) (hZ:Z.trace=0) (v:Fin 3→ℂ) :
    readAt X Z (state v)=(v 0-v 1+2*v 2)*readAt X Z U := by
  simp [state,eval_constant,rank2_V X Z hZ,rank2_W X Z hZ]
  ring

theorem rank2_witness : readAt BMN.RankTwo.pauliX BMN.RankTwo.pauliZ U=4 := by
  norm_num [U,A,B,BMN.RankTwo.pauli_sector]

theorem rank3_true_action (X Z:Mat (Fin 3) ℂ) (hX:X.trace=0) (hZ:Z.trace=0) :
    readAt X Z (oneLoop U)=20*readAt X Z U-6*readAt X Z V ∧
    readAt X Z (oneLoop V)= -10*readAt X Z U+18*readAt X Z V := by
  obtain ⟨e,f,_⟩:=actual_closed (readAt X Z) (eval_kills X Z hX hZ)
  rw [e,f,rank3_W X Z hZ]
  constructor <;> norm_num <;> ring

def low3 : ℝ := 19-Real.sqrt 61
def high3 : ℝ := 19+Real.sqrt 61

/-- Both eigenstates use true polynomial combinations of the *actual* trace
operators. Their finite-rank nonvanishing will be certified independently. -/
def eigen3 (x:ℂ) : Pol (Fin 3) ℂ := MvPolynomial.C (x-18)*U-MvPolynomial.C (6:ℂ)*V

theorem rank3_eigen (X Z:Mat (Fin 3) ℂ) (hX:X.trace=0) (hZ:Z.trace=0)
    (x:ℂ) (h:x^2-38*x+300=0) :
    readAt X Z (oneLoop (eigen3 x))=x*readAt X Z (eigen3 x) := by
  obtain ⟨a,b⟩:=rank3_true_action X Z hX hZ
  rw [eigen3,oneLoop_sub,loop_scale,loop_scale]
  simp only [map_sub,map_mul,eval_constant,a,b]
  linear_combination -h*readAt X Z U

theorem rank3_roots :
    (low3:ℂ)^2-38*(low3:ℂ)+300=0 ∧ (high3:ℂ)^2-38*(high3:ℂ)+300=0 := by
  have H:=Real.sq_sqrt (show 0≤(61:ℝ) by norm_num)
  constructor
  · exact_mod_cast (show low3^2-38*low3+300=0 by unfold low3;nlinarith)
  · exact_mod_cast (show high3^2-38*high3+300=0 by unfold high3;nlinarith)

end AdS5CFT4.Perturbative.SixMix
#print axioms AdS5CFT4.Perturbative.SixMix.rank3_cube
#print axioms AdS5CFT4.Perturbative.SixMix.rank2_true_eigen
#print axioms AdS5CFT4.Perturbative.SixMix.rank3_eigen
