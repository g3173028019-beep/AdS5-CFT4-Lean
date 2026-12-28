import AdS5CFT4.Protected.InternalTTHigherAngularMeasure
/-! The complex null tensor is not counted as two copies of the
physical kinetic norm. Its actual real and imaginary parts are
orthogonal at every point and each has half of the Hermitian norm.
This also fixes the genuine compact angular normalization of the
nonzero real internal metric fluctuation. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT.Cubic
open Finset Complex MeasureTheory
set_option maxHeartbeats 600000
open InternalTwo RoundFive

lemma higher_bilinear_zero(q:ℕ)(x:Chart6):
 (∑i:Axis,∑j:Axis,ambientHigher q x i j*ambientHigher q x i j)=0:=by
 have H(i j:Axis):ambientHigher q x i j*ambientHigher q x i j=
   A x^(2*q)*(V x i*V x i)*(V x j*V x j):=by
    unfold ambientHigher
    rw [pow_mul,pow_two]
    ring
 simp_rw [H,←mul_sum, null, mul_zero, sum_const_zero]

def reNorm(q:ℕ)(x:Chart6):ℝ:=∑i:Axis,∑j:Axis,(ambientHigher q x i j).re^2
def imNorm(q:ℕ)(x:Chart6):ℝ:=∑i:Axis,∑j:Axis,(ambientHigher q x i j).im^2
def reIm(q:ℕ)(x:Chart6):ℝ:=∑i:Axis,∑j:Axis,(ambientHigher q x i j).re*(ambientHigher q x i j).im

lemma real_parts_of_null{I J:Type*}[Fintype I][Fintype J](F:I→J→ℂ)
 (H0:(∑i:I,∑j:J,F i j*F i j)=0):
 (∑i:I,∑j:J,(F i j).re^2)=(∑i:I,∑j:J,normSq (F i j))/2 ∧
 (∑i:I,∑j:J,(F i j).im^2)=(∑i:I,∑j:J,normSq (F i j))/2 ∧
 (∑i:I,∑j:J,(F i j).re*(F i j).im)=0:=by
 have R: (∑i:I,∑j:J,((F i j).re*(F i j).re-(F i j).im*(F i j).im))=0:=by
   have E:=congrArg Complex.reAddGroupHom H0
   simp_rw [map_sum] at E
   change (∑i:I,∑j:J,(F i j*F i j).re)=0 at E
   simpa only [Complex.mul_re] using E
 have M: (∑i:I,∑j:J,((F i j).re*(F i j).im+(F i j).im*(F i j).re))=0:=by
   have E:=congrArg Complex.imAddGroupHom H0
   simp_rw [map_sum] at E
   change (∑i:I,∑j:J,(F i j*F i j).im)=0 at E
   simp_rw [Complex.mul_im] at E
   exact E
 have H1:(∑i:I,∑j:J,(F i j).re^2)-(∑i:I,∑j:J,(F i j).im^2)=0:=by
   simpa only [sum_sub_distrib,pow_two] using R
 have H2:2*(∑i:I,∑j:J,(F i j).re*(F i j).im)=0:=by
   simp_rw [mul_sum]
   rw [←M]
   apply sum_congr rfl;intro i _
   apply sum_congr rfl;intro j _;ring
 have H3:(∑i:I,∑j:J,normSq (F i j))=(∑i:I,∑j:J,(F i j).re^2)+(∑i:I,∑j:J,(F i j).im^2):=by
   simp_rw [←sum_add_distrib, normSq_apply,pow_two]
 refine ⟨?_,?_,?_⟩ <;> linarith
theorem physical_real_imag_norm(q:ℕ)(x:Chart6):
 reNorm q x= (∑i:Axis,∑j:Axis,normSq (ambientHigher q x i j))/2 ∧
 imNorm q x= (∑i:Axis,∑j:Axis,normSq (ambientHigher q x i j))/2 ∧
 reIm q x=0:=real_parts_of_null (ambientHigher q x) (higher_bilinear_zero q x)

theorem measured_real_higher_norm(q:ℕ):
 (∫s:RoundFive.S,reNorm q (sphereCart s) ∂angular)=
   4*Real.pi^3/(((q:ℝ)+1)*((q:ℝ)+4)):=by
 simp_rw [(physical_real_imag_norm q _).1]
 simp_rw [div_eq_mul_inv]
 rw [integral_mul_const]
 change higherNorm q*2⁻¹=_
 rw [measured_higher_norm]
 ring

#print axioms physical_real_imag_norm
#print axioms measured_real_higher_norm
end AdS5CFT4.Protected.KK.InternalTT.Cubic
