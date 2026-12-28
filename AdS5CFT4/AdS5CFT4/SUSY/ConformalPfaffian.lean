import AdS5CFT4.SUSY.ScalarRotation
import Mathlib.Data.Matrix.Basis

/-! # The common complex exterior two-form behind two different real groups
Both SU(4) and SU(2,2) act on the complex antisymmetric four-by-four tensors.
This file reuses the already proved arbitrary-matrix Pfaffian congruence
identity. Its polarization derives the cofactor transformation rather than
expanding the same quartic determinant again. The two real forms are not
identified: one has definite and the other indefinite scalar product. -/
noncomputable section
namespace AdS5CFT4.SUSY.ProjectiveSix
open scoped Matrix
open AdS5CFT4.SUSY.Scalar

def sharp (M : FourByFour) : FourByFour :=
  !![0,M 2 3,-M 1 3,M 1 2;
    -M 2 3,0,M 0 3,-M 0 2;
     M 1 3,-M 0 3,0,M 0 1;
    -M 1 2,M 0 2,-M 0 1,0]

def polar (M N : FourByFour) := pf (M+N)-pf M-pf N

theorem sharp_skew (M : FourByFour) : (sharp M).transpose= -sharp M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sharp,Matrix.transpose_apply]

theorem skew_reverses {M : FourByFour} (h : M.transpose= -M) (i j : Fin 4) :
    M j i= -M i j := congrFun (congrFun h i) j

theorem sharp_pair (M N : FourByFour) (hn : N.transpose= -N) :
    (sharp M*N).trace= -2*polar M N := by
  simp only [sharp,polar,pf,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Fin.sum_univ_four,Matrix.add_apply]
  simp [skew_reverses hn 0 1,skew_reverses hn 0 2,skew_reverses hn 0 3,
    skew_reverses hn 1 2,skew_reverses hn 1 3,skew_reverses hn 2 3]
  ring

theorem polar_transform (A M N : FourByFour) (hm : M.transpose= -M) (hn : N.transpose= -N) :
    polar (transform A M) (transform A N)=A.det*polar M N := by
  have hadd : transform A (M+N)=transform A M+transform A N := by
    simp [transform,Matrix.mul_add,Matrix.add_mul]
  have hs : (M+N).transpose= -(M+N) := by simp [Matrix.transpose_add,hm,hn,add_comm]
  unfold polar
  rw [← hadd,transform_pf _ _ hs,transform_pf _ _ hm,transform_pf _ _ hn]
  ring

theorem skew_trace_ext {A B : FourByFour} (ha : A.transpose= -A) (hb : B.transpose= -B)
    (h : ∀N : FourByFour, N.transpose= -N → (A*N).trace=(B*N).trace) : A=B := by
  ext i j
  let U : FourByFour := Matrix.single i j 1-Matrix.single j i 1
  have ht : U.transpose= -U := by simp [U,Matrix.transpose_sub,Matrix.transpose_single]
  have e := h U ht
  simp only [U,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_mul_single,MulOpposite.op_one,
    one_smul,skew_reverses ha i j,skew_reverses hb i j] at e
  linear_combination -e/2

/-- Hodge cofactor law under arbitrary complex congruence. It needs no
matrix inverse and therefore remains valid even for singular A. -/
theorem sharp_congruence (A M : FourByFour) (hm : M.transpose= -M) :
    A.transpose * sharp (transform A M) * A = A.det • sharp M := by
  apply skew_trace_ext
  · simp [Matrix.transpose_mul,sharp_skew,Matrix.mul_assoc]
  · simp [Matrix.transpose_smul,sharp_skew]
  intro N hn
  calc
    (A.transpose * sharp (transform A M) * A * N).trace
        = (sharp (transform A M)*transform A N).trace := by
            simp only [transform,Matrix.mul_assoc]
            rw [Matrix.trace_mul_comm A.transpose, Matrix.mul_assoc,Matrix.mul_assoc]
    _ = -2*polar (transform A M) (transform A N) := sharp_pair _ _ (transform_skew _ _ hn)
    _ = ((A.det • sharp M)*N).trace := by
          rw [polar_transform _ _ _ hm hn,Matrix.smul_mul,Matrix.trace_smul,sharp_pair _ _ hn]
          simp [smul_eq_mul]; ring

#print axioms sharp_congruence
end AdS5CFT4.SUSY.ProjectiveSix
