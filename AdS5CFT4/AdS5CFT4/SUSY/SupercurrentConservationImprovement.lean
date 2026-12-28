import AdS5CFT4.SUSY.SupercurrentImproveClifford
import AdS5CFT4.SUSY.SupercurrentConservationDirac
/-! The genuine −2/3 derivative improvement is separately
divergence-free because its two Lorentz labels are antisymmetric,
with commuting actual coordinate derivatives. An ordinary
coordinate coefficient chart is used here, not an assumption
that a general Grassmann-even/odd mixed field chart already exists. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
open IIBSpin AdS5CFT4.Gauge
variable {W:Type*}[AddCommGroup W][Module ℂ W]

theorem double_derivative_skew_zero(D:Space→W→+W)
 (comm:∀μ ν x,D μ (D ν x)=D ν (D μ x))
 (K:Space→Space→W)(sk:∀μ ν,K ν μ= -K μ ν):
 (∑μ:Space,D μ (∑ν:Space,D ν (K μ ν)))=0:=by
 simp only [map_sum]
 let X:W:=∑μ:Space,∑ν:Space,D μ (D ν (K μ ν))
 have E:X= -X:=by
  unfold X
  conv_lhs=>rw [Finset.sum_comm]
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro μ _
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro ν _
  rw [comm ν μ,sk μ ν,map_neg,map_neg]
 change X=0
 have H:(2:ℂ) • X=0:=by
  calc
   _=X+X:=by rw [two_smul]
   _=(-X)+X:=by rw [←E]
   _=0:=neg_add_cancel X
 exact (smul_eq_zero.mp H).resolve_left (by norm_num)

lemma twoGamma_skew(i j:I10):twoGamma j i= -twoGamma i j:=by
 unfold twoGamma
 module
lemma improvement_coeff_skew(a:ScalarLabel)(μ ν:Space):
 g10 (intIndex a)*twoGamma (extIndex ν) (extIndex μ)=
 -(g10 (intIndex a)*twoGamma (extIndex μ) (extIndex ν)):=by
 rw [twoGamma_skew,mul_neg]
def improvementPotential{R:Type*}[CommRing R][Algebra ℂ R]{N:ℕ}
 (Φ:ScalarLabel→Colour N R)(ψ:S32→Colour N R)(μ ν:Space)(s:S32):R:=
 ∑a:ScalarLabel,∑t:S32,
   ((-2/3:ℂ)*(g10 (intIndex a)*twoGamma (extIndex μ) (extIndex ν)) s t) • pair (Φ a) (ψ t)
lemma actual_improvement_potential_skew{R:Type*}[CommRing R][Algebra ℂ R]{N:ℕ}
 (Φ:ScalarLabel→Colour N R)(ψ:S32→Colour N R)(μ ν:Space)(s:S32):
 improvementPotential Φ ψ ν μ s= -improvementPotential Φ ψ μ ν s:=by
 unfold improvementPotential
 conv_lhs=>enter [2,a,2,t];rw [improvement_coeff_skew a μ ν]
 simp only [Matrix.neg_apply,mul_neg,neg_smul,Finset.sum_neg_distrib]

theorem actual_improvement_divergence_zero{R:Type*}[CommRing R][Algebra ℂ R]{N:ℕ}
 (p:Chart R)(Φ:ScalarLabel→Colour N R)(ψ:S32→Colour N R)(s:S32):
 (∑μ:Space,p.partialD μ (∑ν:Space,p.partialD ν (improvementPotential Φ ψ μ ν s)))=0:=
 double_derivative_skew_zero p.partialD p.commute' _ (fun μ ν=>actual_improvement_potential_skew Φ ψ μ ν s)
#print axioms double_derivative_skew_zero
#print axioms actual_improvement_potential_skew
#print axioms actual_improvement_divergence_zero
end AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
