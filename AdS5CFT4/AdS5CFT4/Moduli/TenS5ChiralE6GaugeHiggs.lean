import AdS5CFT4.Moduli.TenS5ChiralE6Kinetic
import AdS5CFT4.Moduli.TenS5ChiralE6Potential
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Matrix Finset Real ChiralTTGeometry
open scoped Matrix BigOperators
/-- Actual trace of the two covariant inverse-matrix variations;
physical SO6 connection acts by commutator since Jᵀ=−J. -/
lemma actual_gauge_trace(J U L:M27)(hLU:L*U=1)(hUL:U*L=1)(sk:Jᵀ= -J): (commM J L*commM J U).trace= -2*(J*U*Jᵀ*L).trace-2*(J*J).trace:=by
 have A:((J*L)*(J*U)).trace=(J*U*J*L).trace:=by rw [Matrix.trace_mul_comm (J*L) (J*U)];simp only [Matrix.mul_assoc]
 have B:(J*L)*(U*J)=J*J:=by
   calc _=J*(L*U)*J:=by simp only [Matrix.mul_assoc]
        _=_:=by rw [hLU,mul_one]
 have C:((L*J)*(J*U)).trace=(J*J).trace:=by
   calc _=(L*(J*J)*U).trace:=by simp only [Matrix.mul_assoc]
        _=(U*L*(J*J)).trace:=Matrix.trace_mul_cycle _ _ _
        _=_:=by rw [hUL,one_mul]
 have D:((L*J)*(U*J)).trace=(J*U*J*L).trace:=by
   calc _=(L*(J*U*J)).trace:=by simp only [Matrix.mul_assoc]
        _=_:=Matrix.trace_mul_comm _ _
 unfold commM
 simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,A,B,C,D,sk,Matrix.mul_neg,Matrix.neg_mul,Matrix.trace_neg];ring
def gaugeDiffUpper(d:Vec)(χ:ℝ)(g:Pair15)(a:ℝ):M27:=a•commM (ordinaryJ g) (upper d χ)
def gaugeDiffLower(d:Vec)(χ:ℝ)(g:Pair15)(a:ℝ):M27:=a•commM (ordinaryJ g) (lower d χ)
/-- BHS 1506.01385 Eq4.11 actual scalar kinetic from A along
one orthonormal ascending gauge component a=√2 A^{ab}.
Eq4.13 gives ordinary J coefficient a. This √2 differs from the
embedding tensor factor X_[ab]=−J/√2 in the potential. -/
def originalGaugeK(d:Vec)(χ:ℝ)(g:Pair15)(a:ℝ):ℝ:=(1/24)*(gaugeDiffLower d χ g a*gaugeDiffUpper d χ g a).trace
def rawHiggs(d:Vec)(χ:ℝ)(g:Pair15):ℝ:=(if mixed g then cosh χ else 1)*((d (aOf g)/d (bOf g))^2+(d (bOf g)/d (aOf g))^2)-2
/-- Original gauge mass coefficient before true (possibly mixed)
vector/tensor kinetic normalization. NOT yet physical eigenmass. -/
theorem actual_original_gaugeK(d:Vec)(tp:∀i,0<d i)(χ:ℝ)(g:Pair15)(a:ℝ):originalGaugeK d χ g a= -rawHiggs d χ g*a^2/2:=by
 unfold originalGaugeK gaugeDiffLower gaugeDiffUpper
 simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,smul_eq_mul]
 rw [actual_gauge_trace _ _ _ (actual_upper_inverse d χ).1 (actual_upper_inverse d χ).2 (actual_Jtranspose g),actual_Jtrace,actual_trace_conjugate]
 unfold rawHiggs
 cases hg:mixed g with
 | false=>rw [actual_inside_trace d tp g hg χ,actual_Knorm d tp g];simp [hg];ring
 | true=>rw [actual_mixed_trace d g hg χ,actual_Knorm d tp g];simp [hg];ring
lemma actual_round_gaugeHiggs(χ:ℝ)(g:Pair15):rawHiggs (fun _=>1) χ g=if mixed g then 2*(cosh χ-1) else 0:=by
 unfold rawHiggs;cases h:mixed g <;>simp [h] <;>ring
#print axioms actual_gauge_trace
#print axioms actual_original_gaugeK
#print axioms actual_round_gaugeHiggs
end AdS5CFT4.Moduli.ChiralE6
