import AdS5CFT4.Perturbative.SU2TwoTraceRing
import AdS5CFT4.Perturbative.SU2TraceD2
import Mathlib.Algebra.Polynomial.Roots

/-! # Actual commuting restriction and discriminant at rank two

Commuting traceless complex matrix pairs have exactly the quadratic cone
A C=B² in trace coordinates, with actual diagonal representatives of all
its points. The normal-order D₂ coefficient K is precisely that discriminant
on the true traceless slice. This is the classical restriction, not by itself
a quantum chiral-ring equality. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SU2Trace
open Matrix
set_option linter.unusedSimpArgs false
abbrev P2 := Pol (Fin 2) ℂ

theorem QA_at (X Z:M) : readAt X Z QA=a X:=by simp [QA,a,obs_at,valueWord,pow_two]
theorem QB_at (X Z:M) : readAt X Z QB=b X Z:=by simp [QB,b,obs_at,valueWord]
theorem QC_at (X Z:M) : readAt X Z QC=c Z:=by simp [QC,c,obs_at,valueWord,pow_two]

def discr : P3 := A*C-B^2

theorem K_at (X Z:M) (hX:X.trace=0) (hZ:Z.trace=0) :
    readAt X Z K=a X*c Z-(b X Z)^2 := by
  have x2:X*X=(a X/2) • (1:M):=by rw [←pow_two,square_identity X hX]
  have H:(X*X*Z*Z).trace=a X*c Z/2 := by
    rw [x2,Matrix.smul_mul,one_mul,Matrix.smul_mul,trace_smul,smul_eq_mul,←pow_two]
    unfold c;ring
  have J:(X*(Z*X)*Z).trace=(b X Z)^2-a X*c Z/2 := by
    rw [mixed_identity X Z hX hZ,mul_sub,Matrix.mul_smul,mul_one,sub_mul,Matrix.smul_mul,
      Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,←Matrix.mul_assoc X X Z,H]
    unfold b
    ring
  have R:(X*Z*X*Z).trace=(X*(Z*X)*Z).trace:=by rw [Matrix.mul_assoc X Z X]
  rw [K,map_sub,blockFour,alternatingFour,obs_at,obs_at]
  simp [valueWord,mul_one,←Matrix.mul_assoc,H,R,J]
  rw [J]; ring

theorem commuting_necessary (X Z:M) (hX:X.trace=0) (hZ:Z.trace=0) (H:X*Z=Z*X) :
    a X*c Z=(b X Z)^2 := by
  have R:=K_at X Z hX hZ
  have E:readAt X Z K=0 := by
    rw [K,map_sub,blockFour,alternatingFour,obs_at,obs_at]
    simp [valueWord,mul_one,←Matrix.mul_assoc]
    have J:X*Z*X*Z=X*X*Z*Z:=by rw [Matrix.mul_assoc X Z X,←H,←Matrix.mul_assoc]
    rw [J,sub_self]
  rw [E] at R
  linear_combination -R

def diag (x:ℂ) : M := !![x,0;0,-x]
theorem diag_traceless (x:ℂ) : (diag x).trace=0:=by norm_num [diag,Matrix.trace,Fin.sum_univ_two]
theorem diag_commutes (x z:ℂ) : diag x*diag z=diag z*diag x:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [diag,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
theorem diag_values (x z:ℂ) : a (diag x)=2*x^2 ∧ b (diag x) (diag z)=2*x*z ∧ c (diag z)=2*z^2 := by
  norm_num [diag,a,b,c,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,pow_two]
  constructor
  · ring
  · constructor <;> ring

theorem cone_diagonal (u v w:ℂ) (H:u*w=v^2) :
    ∃ x z:ℂ,a (diag x)=u∧b (diag x) (diag z)=v∧c (diag z)=w := by
  by_cases h:u=0
  · have v0:v=0:=by rw [h,zero_mul,pow_two] at H;exact (mul_eq_zero.mp H.symm).elim id id
    obtain ⟨z,hz⟩:=IsAlgClosed.exists_pow_nat_eq (w/2:ℂ) zero_lt_two
    refine ⟨0,z,?_⟩
    obtain ⟨A,B,C⟩:=diag_values 0 z
    rw [A,B,C,h,v0]
    constructor
    · ring
    · constructor
      · ring
      · linear_combination 2*hz
  · obtain ⟨x,hx⟩:=IsAlgClosed.exists_pow_nat_eq (u/2:ℂ) zero_lt_two
    have X:x≠0:=by intro E;rw [E] at hx;norm_num at hx;apply h;linear_combination -2*hx
    let z:=v/(2*x)
    refine ⟨x,z,?_⟩
    obtain ⟨A,B,C⟩:=diag_values x z
    rw [A,B,C]
    refine ⟨?_,?_,?_⟩
    · linear_combination 2*hx
    · unfold z;field_simp [X]
    · unfold z
      field_simp [X]
      linear_combination -H-2*w*hx

def fmono (i j k:ℕ) : P3 := A^i*B^j*C^k
theorem eval_mono (X Z:M) (i j k:ℕ) :
    readAt X Z (mono i j k)=evalRing X Z (fmono i j k) := by
  simp [mono,fmono,QA_at,QB_at,QC_at]

theorem diagonal_mono (x z:ℂ) (i j k:ℕ) :
    evalRing (diag x) (diag z) (fmono i j k)=2^(i+j+k)*x^(2*i+j)*z^(2*k+j) := by
  obtain ⟨A,B,C⟩:=diag_values x z
  simp only [fmono,map_mul,map_pow,eA,eB,eC,A,B,C]
  simp only [mul_pow,pow_add,pow_mul]
  ring

/-- A simple univariate specialization separates the B-exponents of all
monomials of a fixed total pair of X,Z charges. -/
def specialize : P3→+*Polynomial ℂ := MvPolynomial.eval₂Hom Polynomial.C ![1,Polynomial.X,1]
theorem specialize_mono (i j k:ℕ) : specialize (fmono i j k)=Polynomial.X^j := by
  simp [specialize,fmono,A,B,C]

theorem discr_nonzero : discr≠0 := by
  intro H
  have E:=congrArg (MvPolynomial.eval (R:=ℂ) ![1,0,1]) H
  norm_num [discr,A,B,C] at E

end AdS5CFT4.Perturbative.SU2Trace
#print axioms AdS5CFT4.Perturbative.SU2Trace.K_at
#print axioms AdS5CFT4.Perturbative.SU2Trace.commuting_necessary
#print axioms AdS5CFT4.Perturbative.SU2Trace.cone_diagonal
