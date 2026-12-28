import AdS5CFT4.SUSY.SL2FiniteHermitianColor
import AdS5CFT4.SUSY.SU2TwoLoopPairColor
/-! The actual traceless quadratic gauge-invariant color
metric. Two coordinate derivatives of a projected trace
give Tr(PE_p PE_q). The original normal-ordered adjoint
color vertex contracts this metric to −2N times the same
projected output metric. This is exactly finite rank,
including SU center subtraction, not a planar assumption. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.GaugeScalarMixed
open SL2Finite
set_option backward.isDefEq.respectTransparency false
def metric{N:ℕ}(p q:Ix N):ℂ:=trace ((PE (1/(N:ℂ)) p:Mat N ℂ)*PE (1/(N:ℂ)) q)
lemma metric_sym{N:ℕ}(p q:Ix N):metric p q=metric q p:=Matrix.trace_mul_comm _ _
lemma metric_read{N:ℕ}(hN:0<N)(p q:Ix N):
 metric p q=trace ((E p:Mat N ℂ)*E q)-(1/(N:ℂ))*trace (E p:Mat N ℂ)*trace (E q:Mat N ℂ):=by
 unfold metric PE
 simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,Matrix.one_mul,Matrix.mul_one,
  smul_smul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one,Fintype.card_fin]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 field_simp [E]<;>ring
theorem true_pair_color{N:ℕ}(hN:0<N)(r s:Ix N):
 (∑p:Ix N,∑q:Ix N,color r s p q*metric p q)= -2*(N:ℂ)*metric r s:=by
 have H:=split_projected (1/(N:ℂ)) (E r:Mat N ℂ) (E s:Mat N ℂ) 1 1
 simp only [Matrix.mul_one,Matrix.one_mul,Matrix.trace_one,Fintype.card_fin] at H
 change (∑p:Ix N,∑q:Ix N,trace (br (E r:Mat N ℂ) (E (d p))*br (E s) (E (d q)))*metric p q)=_
 rw [show (∑ p:Ix N,∑q:Ix N,trace (br (E r:Mat N ℂ) (E (d p))*br (E s) (E (d q)))*metric p q)=
        trace (E r:Mat N ℂ)*trace (E s:Mat N ℂ)+trace (E s:Mat N ℂ)*trace (E r:Mat N ℂ)-
         trace ((E s:Mat N ℂ)*E r)*(N:ℂ)-(N:ℂ)*trace ((E r:Mat N ℂ)*E s) from H]
 rw [metric_read hN,Matrix.trace_mul_comm (E s:Mat N ℂ) (E r)]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 field_simp [E]<;>ring
#print axioms metric_read
#print axioms true_pair_color
end AdS5CFT4.SUSY.GaugeScalarMixed
