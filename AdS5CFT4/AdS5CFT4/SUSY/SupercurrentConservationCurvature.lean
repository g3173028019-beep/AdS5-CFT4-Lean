import AdS5CFT4.SUSY.SupercurrentConservationModule
import AdS5CFT4.SUSY.SupercurrentConservationSource
/-! The real canonical supercurrent's curvature-derivative piece
with the charge-conjugation readout. All products and traces
are literal matrices over the exterior algebra. The actual
Yang-Mills source is the Fierz-cancelled quadratic gaugino source,
with the metric lowering of its coordinate index made explicit.
The equations of motion and Bianchi identities are hypotheses on
the full jet carrier, not existence claims for general fields. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
open IIBSpin MWBianchi MWFierz MWCubic
variable {V:Type*}[AddCommGroup V][Module ℂ V]{N:ℕ}

def chargeRead(u v:S16):M32→ₗ[ℂ] ℂ where
 toFun A:=(chargeC*A) (.inl u) (.inl v)
 map_add' A B:=by simp [Matrix.mul_add]
 map_smul' c A:=by simp [Matrix.mul_smul]
lemma chargeRead_gamma(u v:S16)(i:I10):chargeRead u v (g10 i)=read i u v:=rfl

def trackedCurvature(T:Jet (Mat N V))(ψ:S16→OddColor N V)(v:S16):Jet (Grass ℂ V):=
 fun i j k=>Matrix.trace (T i j k*oddEmbed (ψ v))

def curvatureDivergence(T:Jet (Mat N V))(ψ:S16→OddColor N V)(u:S16):Grass ℂ V:=
 (1/2:ℂ) • ∑v:S16,∑i:I10,∑j:I10,∑k:I10,
 chargeRead u v (g10 j*g10 k*g10 i) • trackedCurvature T ψ v i j k
lemma current_curvature_bianchi(T:Jet (Mat N V))(ψ:S16→OddColor N V)(u:S16)
 (sk:∀i j k,T i k j= -T i j k)(diag:∀i j,T i j j=0)
 (cyc:∀i j k,T i j k+T j k i+T k i j=0):
 curvatureDivergence T ψ u= -(∑v:S16,modDiv (chargeRead u v) (trackedCurvature T ψ v)):=by
 unfold curvatureDivergence
 have H(v:S16): (∑i:I10,∑j:I10,∑k:I10,chargeRead u v (g10 j*g10 k*g10 i) •
   trackedCurvature T ψ v i j k)=(-2:ℂ) • modDiv (chargeRead u v) (trackedCurvature T ψ v):=by
  apply module_right_bianchi
  · intro i j k;unfold trackedCurvature;rw [sk i j k,neg_mul,Matrix.trace_neg]
  · intro i j;simp [trackedCurvature,diag]
  · intro i j k
    unfold trackedCurvature
    rw [←Matrix.trace_add,←Matrix.trace_add,←add_mul,←add_mul,cyc,zero_mul,Matrix.trace_zero]
 simp only [H,←Finset.smul_sum,smul_smul,show (1/2:ℂ)*(-2) = -1 by norm_num,neg_one_smul]

lemma current_curvature_source_read(T:Jet (Mat N V))(ψ:S16→OddColor N V)(u:S16)
 (ym:∀k:I10,∑i:I10,sig10 i • T i i k=sig10 k • gauginoYMSource ψ k):
 (∑v:S16,modDiv (chargeRead u v) (trackedCurvature T ψ v))=currentSource ψ u:=by
 have H(k:I10)(v:S16):
  (∑i:I10,sig10 i • trackedCurvature T ψ v i i k)=
    sig10 k • Matrix.trace (gauginoYMSource ψ k*oddEmbed (ψ v)):=by
  unfold trackedCurvature
  have E:=congrArg (fun A:Mat N V=>Matrix.trace (A*oddEmbed (ψ v))) (ym k)
  simpa only [Finset.sum_mul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul] using E
 unfold modDiv currentSource
 simp only [chargeRead_gamma]
 conv_lhs=>enter [2,v];rw [Finset.sum_comm]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro k _
 apply Finset.sum_congr rfl;intro v _
 calc
  _=read k u v • (∑i:I10,sig10 i • trackedCurvature T ψ v i i k):=by
   simp only [Finset.smul_sum,smul_smul,mul_comm (read k u v)]
  _=_:=by rw [H,smul_smul,mul_comm]

theorem actual_curvature_divergence_zero(T:Jet (Mat N V))(ψ:S16→OddColor N V)(u:S16)
 (sk:∀i j k,T i k j= -T i j k)(diag:∀i j,T i j j=0)
 (cyc:∀i j k,T i j k+T j k i+T k i j=0)
 (ym:∀k:I10,∑i:I10,sig10 i • T i i k=sig10 k • gauginoYMSource ψ k):
 curvatureDivergence T ψ u=0:=by
 rw [current_curvature_bianchi T ψ u sk diag cyc,current_curvature_source_read T ψ u ym,
     actual_current_source_zero,neg_zero]
#print axioms current_curvature_bianchi
#print axioms current_curvature_source_read
#print axioms actual_curvature_divergence_zero
end AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
