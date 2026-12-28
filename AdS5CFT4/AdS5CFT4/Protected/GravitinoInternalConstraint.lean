import AdS5CFT4.Protected.GravitinoExternalReduction
/-! The true internal vector-index rows of the selected 10d
external vector-spinor ansatz. They vanish on the gamma-traceless
and covariantly transverse 5d spin-3/2 sector; no assertion that
the discarded internal spin-1/2 excitations are pure gauge in all
general IIB solutions. -/
noncomputable section
namespace AdS5CFT4.Protected.Gravitino
open AdS5CFT4.SUSY.IIBSpin Matrix Finset Complex
open scoped BigOperators
def gammaTrace(ψ:VectorSpin):V4:=∑c:I,ga c *ᵥψ c
def gammaTwoDerivative(A:VectorJet):V4:=∑b:I,∑c:I,gamma2 b c *ᵥ A b c
def covDiv(A:VectorJet):V4:=∑b:I,(η b:ℂ) • A b b
lemma trace_jet_to_two(A:VectorJet)(hT:∀b:I,gammaTrace (A b)=0)(hD:covDiv A=0):
 gammaTwoDerivative A=0:=by
 unfold gammaTwoDerivative
 simp_rw [gamma2_expand,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sum_sub_distrib,←Matrix.mulVec_mulVec]
 have E(b:I):(∑c:I,ga b *ᵥ(ga c *ᵥ A b c))=0:=by
   rw [←Matrix.mulVec_sum,show (∑c:I,ga c *ᵥ A b c)=gammaTrace (A b) from rfl,hT,Matrix.mulVec_zero]
 have F(b:I):(∑c:I,metric b c • A b c)=(η b:ℂ) • A b b:=by
   rw [sum_eq_single b]
   · simp [metric]
   · intro c hc h;simp [metric,Ne.symm h]
   · simp
 simp_rw [E,F]
 rw [Finset.sum_const_zero,show (∑b:I,(η b:ℂ) • A b b)=covDiv A from rfl,hD,sub_zero]
lemma middle_two_row(b c:I):
 gamma2 b c*gLower b=if b=c then 0 else -ga c:=by
 unfold gamma2
 by_cases h:b=c
 · simp [h]
 · rw [if_neg h,if_neg h,mul_assoc,ga_down_anti c b (Ne.symm h),mul_neg,←mul_assoc,up_down,one_mul]
lemma middle_two(c:I):(∑b:I,gamma2 b c*gLower b)=(-4:ℂ) • ga c:=by
 simp_rw [middle_two_row]
 fin_cases c <;>norm_num [Fin.sum_univ_five] <;>module
lemma gammaTwo_shift(L:ℝ)(ψ:VectorSpin)(A:VectorJet)(hT:gammaTrace ψ=0)
 (hA:gammaTwoDerivative A=0):gammaTwoDerivative (AShift L ψ A)=0:=by
 unfold gammaTwoDerivative AShift
 simp_rw [Matrix.mulVec_sub,Matrix.mulVec_smul,sum_sub_distrib,←smul_sum]
 have E:(∑b:I,∑c:I,gamma2 b c *ᵥ(gLower b *ᵥψ c))=(-4:ℂ) • gammaTrace ψ:=by
   simp_rw [Matrix.mulVec_mulVec]
   rw [sum_comm]
   simp_rw [←Matrix.sum_mulVec,middle_two,Matrix.smul_mulVec,←smul_sum]
   rfl
 rw [show (∑b:I,∑c:I,gamma2 b c *ᵥ A b c)=gammaTwoDerivative A from rfl,hA,E,hT,smul_zero,smul_zero,sub_zero]
theorem original_internal_zero{L:ℝ}(hL:0<L)(u:V4)(S:VectorSpin)(ψ:VectorSpin)(A:VectorJet)(a:I)
 (hT:gammaTrace ψ=0)(hJ:∀b:I,gammaTrace (A b)=0)(hD:covDiv A=0):
 tenInternal L u S ψ A a=0:=by
 unfold tenInternal
 simp_rw [killA_read hL,killS_read hL,triple_SAA,triple_SSA]
 change (∑b:I,∑c:I,(-Complex.I) • right (tens (τ a *ᵥu) (gamma2 b c *ᵥAShift L ψ A b c)))+
   (∑i:I,∑c:I,right (tens (tau2 a i *ᵥSShift L u S i) (ga c *ᵥψ c)))=_
 have E(b:I):(∑c:I,(-Complex.I) • right (tens (τ a *ᵥu) (gamma2 b c *ᵥAShift L ψ A b c)))=
  (-Complex.I) • right (tens (τ a *ᵥu) (∑c:I,gamma2 b c *ᵥAShift L ψ A b c)):=by rw [←smul_sum,right_tens_sum_a]
 simp_rw [E,←smul_sum,right_tens_sum_a]
 rw [show (∑b:I,∑c:I,gamma2 b c *ᵥAShift L ψ A b c)=gammaTwoDerivative (AShift L ψ A) from rfl,
  gammaTwo_shift L ψ A hT (trace_jet_to_two A hJ hD),right_tens_zero_a,smul_zero,zero_add]
 have F(i:I):(∑c:I,right (tens (tau2 a i *ᵥSShift L u S i) (ga c *ᵥψ c)))=0:=by
   rw [right_tens_sum_a,show (∑c:I,ga c *ᵥψ c)=gammaTrace ψ from rfl,hT,right_tens_zero_a]
 simp_rw [show (∑c:I,ga c *ᵥψ c)=gammaTrace ψ from rfl,hT,right_tens_zero_a];simp
end AdS5CFT4.Protected.Gravitino
#print axioms AdS5CFT4.Protected.Gravitino.trace_jet_to_two
#print axioms AdS5CFT4.Protected.Gravitino.original_internal_zero
