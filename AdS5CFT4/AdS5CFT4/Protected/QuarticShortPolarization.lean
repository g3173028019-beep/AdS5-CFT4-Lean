import AdS5CFT4.Protected.QuarticShortLiteralKernel
import AdS5CFT4.Protected.QuarticShortColorOperator
import AdS5CFT4.Protected.Nonextremal334Polarization

/-! Literal two-by-two polarization of the independent trace-four
and double quadratic trace short insertions, with absolutely
integrable three-matrix realization. The contiguous/alternating
terms really are 4 and 2 of the six ordered trace words. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MvPolynomial Finset MeasureTheory
open scoped Classical ComplexConjugate
variable {N:ℕ}

def mixedDoubleTrace(A B:Mat N):ℂ:=2*Matrix.trace (Aᴴ*Aᴴ)*Matrix.trace (B*B)+4*(Matrix.trace (Aᴴ*B))^2
def mixedSingleTrace(A B:Mat N):ℂ:=4*Matrix.trace (Aᴴ*Aᴴ*B*B)+2*Matrix.trace (Aᴴ*B*Aᴴ*B)

/-- All six ways to put two A† and two B into the actual trace. -/
theorem six_word_polarization(A B:Mat N):
 Matrix.trace (Aᴴ*Aᴴ*B*B)+Matrix.trace (Aᴴ*B*Aᴴ*B)+Matrix.trace (Aᴴ*B*B*Aᴴ)+
 Matrix.trace (B*Aᴴ*Aᴴ*B)+Matrix.trace (B*Aᴴ*B*Aᴴ)+Matrix.trace (B*B*Aᴴ*Aᴴ)=mixedSingleTrace A B:=by
 unfold mixedSingleTrace
 let Y:=Aᴴ
 have H1:=AdS5CFT4.Protected.Nonextremal334.rotate4 Y Y B B
 have H2:=AdS5CFT4.Protected.Nonextremal334.rotate4 Y B B Y
 have H3:=AdS5CFT4.Protected.Nonextremal334.rotate4 B B Y Y
 have H4:=AdS5CFT4.Protected.Nonextremal334.rotate4 Y B Y B
 change Matrix.trace (Y*Y*B*B)+Matrix.trace (Y*B*Y*B)+Matrix.trace (Y*B*B*Y)+
 Matrix.trace (B*Y*Y*B)+Matrix.trace (B*Y*B*Y)+Matrix.trace (B*B*Y*Y)=4*Matrix.trace (Y*Y*B*B)+2*Matrix.trace (Y*B*Y*B)
 change Matrix.trace (Y*Y*B*B)=Matrix.trace (Y*B*B*Y) at H1
 change Matrix.trace (Y*B*B*Y)=Matrix.trace (B*B*Y*Y) at H2
 change Matrix.trace (B*B*Y*Y)=Matrix.trace (B*Y*Y*B) at H3
 change Matrix.trace (Y*B*Y*B)=Matrix.trace (B*Y*B*Y) at H4
 rw [←H3,←H2,←H1,←H4]
 ring

/-- Coefficient of s²t² in the square of the literal trace of
(s A†+t B)^2: two separate traces versus four one-bridge products. -/
theorem actual_double_mixed_slots(A B:Mat N):
 Matrix.trace (Aᴴ*Aᴴ)*Matrix.trace (B*B)+Matrix.trace (B*B)*Matrix.trace (Aᴴ*Aᴴ)+
 (Matrix.trace (Aᴴ*B)+Matrix.trace (B*Aᴴ))^2=mixedDoubleTrace A B:=by
 unfold mixedDoubleTrace
 rw [Matrix.trace_mul_comm B Aᴴ]
 ring

lemma lapSlots_pair(F G:P N):pairOfLaps F G=sumQuartets lapSlots F G:=by
 unfold sumQuartets pairOfLaps;symm;rw [Fintype.sum_prod_type];rfl
lemma hessianSlots_pair(F G:P N):pairOfHessians F G=sumQuartets hessianSlots F G:=by
 unfold sumQuartets pairOfHessians;symm;rw [Fintype.sum_prod_type];rfl
lemma contiguousSlots_pair(F G:P N):contiguousShort F G=sumQuartets contiguousSlots F G:=by
 unfold sumQuartets contiguousShort;rw [Fintype.sum_prod_type];simp_rw [Fintype.sum_prod_type];rfl
lemma alternatingSlots_pair(F G:P N):alternatingShort F G=sumQuartets alternatingSlots F G:=by
 unfold sumQuartets alternatingShort;rw [Fintype.sum_prod_type];simp_rw [Fintype.sum_prod_type];rfl

theorem weighted_quartets{ι κ:Type*}[Fintype ι][Fintype κ](S:ι→FourSlots N)(T:κ→FourSlots N)(c d:ℂ)(F G:P N):
 c*sumQuartets S F G+d*sumQuartets T F G=
 ∫z:Fin 3×Edge N→ℂ,
  (c*(∑i:ι,slotKernel (triCenter z 0) (triCenter z 1) (S i))+d*(∑j:κ,slotKernel (triCenter z 0) (triCenter z 1) (T j)))*triLongL z F*triLongR z G
 ∂Gaussian.ensemble (Fin 3×Edge N):=by
 rw [sum_quartet_read,sum_quartet_read,←integral_const_mul,←integral_const_mul]
 rw [←integral_add ((sum_quartet_integrable S F G).const_mul c) ((sum_quartet_integrable T F G).const_mul d)]
 apply integral_congr_ae
 filter_upwards [] with z
 ring

theorem actual_doubleShort_integral(F G:P N):doubleShortQuartic F G=
 ∫z:Fin 3×Edge N→ℂ,mixedDoubleTrace (triCenter z 0) (triCenter z 1)*triLongL z F*triLongR z G
 ∂Gaussian.ensemble (Fin 3×Edge N):=by
 rw [doubleShortQuartic,lapSlots_pair,hessianSlots_pair,weighted_quartets]
 simp_rw [sum_lap_kernel,sum_hessian_kernel,mixedDoubleTrace]
 apply integral_congr_ae
 filter_upwards [] with z
 ring

theorem actual_singleShort_integral(F G:P N):singleShortQuartic F G=
 ∫z:Fin 3×Edge N→ℂ,mixedSingleTrace (triCenter z 0) (triCenter z 1)*triLongL z F*triLongR z G
 ∂Gaussian.ensemble (Fin 3×Edge N):=by
 rw [singleShortQuartic,contiguousSlots_pair,alternatingSlots_pair,weighted_quartets]
 simp_rw [sum_contiguous_kernel,sum_alternating_kernel,mixedSingleTrace]

#print axioms six_word_polarization
#print axioms actual_double_mixed_slots
#print axioms actual_doubleShort_integral
#print axioms actual_singleShort_integral
end AdS5CFT4.Protected.OneBridge
