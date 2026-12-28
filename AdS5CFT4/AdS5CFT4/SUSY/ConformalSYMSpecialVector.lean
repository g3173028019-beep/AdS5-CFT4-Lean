import AdS5CFT4.SUSY.ConformalSYMSpecialClifford
/-! Direct spinor evaluation of the S/S velocity, giving the
actual special conformal vector plus internal gauge-parameter
part. The bilinear seed K is not an independent assumed vector. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM
open IIBSpin AdS5CFT4.Gauge
lemma bil_leftMatrix(u v:V32)(Q A:M32):bil (Q *ᵥ u) v A=bil u v (Qᵀ*A):=by
 unfold bil
 rw [dotProduct_comm,←Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec]
lemma bil_rightMatrix(u v:V32)(Q A:M32):bil u (Q *ᵥ v) A=bil u v (A*Q):=by
 simp [bil,Matrix.mulVec_mulVec]
lemma bil_negMatrix(u v:V32)(A:M32):bil u v (-A)= -bil u v A:=by
 simp [bil,Matrix.neg_mulVec,dotProduct_neg]
lemma bil_sumMatrix{I:Type*}[Fintype I](u v:V32)(A:I→M32):bil u v (∑i:I,A i)=∑i:I,bil u v (A i):=by
 unfold bil;simp [Matrix.sum_mulVec,dotProduct_sum]

def specialDot(s η:V32)(x:Space→ℂ):ℂ:=
 ∑μ:Space,x μ*sig10 (extIndex μ)*velocity s η (extIndex μ)
def specialV(s η:V32)(x:Space→ℂ)(i:I10):ℂ:=
 velocity (confParameter x s) (confParameter x η) i
lemma slash_bil(s η:V32)(x:Space→ℂ):
 -2*bil s η (chargeC*confSlash x)=specialDot s η x:=by
 unfold confSlash specialDot
 simp only [Finset.mul_sum,mul_smul_comm,bil_sumMatrix,bil_smul]
 apply Finset.sum_congr rfl;intro μ _
 unfold lowerGamma velocity vectorBil
 rw [mul_smul_comm,bil_smul]
 ring

theorem actual_special_vector(s η:V32)(x:Space→ℂ)(i:I10):
 specialV s η x i=lorSq x*velocity s η i-2*xContr x i*specialDot s η x:=by
 unfold specialV velocity vectorBil confParameter
 rw [bil_leftMatrix,bil_rightMatrix]
 have E:(confSlash x)ᵀ*(chargeC*g10 i)*confSlash x= -(chargeC*(confSlash x*g10 i*confSlash x)):=by
  rw [←mul_assoc (confSlash x)ᵀ,conf_charge]
  noncomm_ring
 rw [E,conf_sandwich,bil_negMatrix,mul_sub,mul_smul_comm,mul_smul_comm,bil_sub,bil_smul,bil_smul]
 have H:=slash_bil s η x
 unfold specialDot at H
 -- keep the actual radial contraction as its measured coefficient.
 have G:=slash_bil s η x
 linear_combination (-2*xContr x i)*G

theorem external_special(s η:V32)(x:Space→ℂ)(μ:Space):
 specialV s η x (extIndex μ)=lorSq x*velocity s η (extIndex μ)-2*x μ*specialDot s η x:=by
 rw [actual_special_vector,xContr_ext]
theorem internal_special(s η:V32)(x:Space→ℂ)(a:ScalarLabel):
 specialV s η x (intIndex a)=lorSq x*velocity s η (intIndex a):=by
 rw [actual_special_vector,xContr_int];ring
#print axioms actual_special_vector
#print axioms external_special
#print axioms internal_special
end AdS5CFT4.SUSY.ClassicalSYM
