import AdS5CFT4.Gauge.JPLeadingScaling
/-! Actual leading Bjorken mixed Einstein constraint before freezing.
Radial proper coframe dr=dz/z, K^i_j=H_i δ^i_j on constant-z
slices. Original time derivatives ∂τ x=−s x/τ and Milne connection
Γ^i_{iτ}=δ_i1/τ−(s/(4τ))(H_i+1). The selected diagonal Gauss-Codazzi
momentum constraint is evaluated with these real jets, not inferred
from the already frozen static radial Einstein solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.JP
open Real
open scoped BigOperators
def originalX(s z τ:ℝ):ℝ:=delta s*z^4*exp (-s*log τ)
theorem originalX_jet{s z τ:ℝ}(tp:0<τ):
    HasDerivAt (originalX s z) (-s*originalX s z τ/τ) τ:=by
  unfold originalX
  apply (((((hasDerivAt_log tp.ne').const_mul (-s)).exp).const_mul (delta s*z^4))).congr_deriv
  ring
theorem physical_H_tau {s z τ:ℝ}(tp:0<τ)(xp:0<originalX s z τ)(x1:originalX s z τ<1)(i:Fin 4):
    HasDerivAt (fun t=>H s (originalX s z t) i) (-(s/(4*τ))*DH s (originalX s z τ) i) τ:=by
  apply ((actual_H_jet xp x1 i).comp τ (originalX_jet tp)).congr_deriv
  field_simp [tp.ne',xp.ne']
  <;>ring
theorem true_profile_tau {s z τ:ℝ}(tp:0<τ)(xp:0<originalX s z τ)(x1:originalX s z τ<1)(i:Fin 4):
    HasDerivAt (fun t=>profile s (originalX s z t) i) (-(s/(2*τ))*(H s (originalX s z τ) i+1)) τ:=by
  apply ((actual_profile_jet xp x1 i).comp τ (originalX_jet tp)).congr_deriv
  unfold H
  field_simp [tp.ne',show 1-originalX s z τ^2≠0 by nlinarith]
  <;>ring
def sliceLog(s z τ:ℝ)(i:Fin 4):ℝ:=
    profile s (originalX s z τ) i+if i=1 then 2*log τ else 0
def sliceScale(s z τ:ℝ)(i:Fin 4):ℝ:=exp (sliceLog s z τ i)
def gamma(s x τ:ℝ)(i:Fin 4):ℝ:=((if i=1 then 1 else 0)-s/4*(H s x i+1))/τ
theorem actual_sliceGamma {s z τ:ℝ}(tp:0<τ)(xp:0<originalX s z τ)(x1:originalX s z τ<1)(i:Fin 4):
    deriv (fun t=>sliceScale s z t i) τ/(2*sliceScale s z τ i)=gamma s (originalX s z τ) τ i:=by
  have P:=true_profile_tau tp xp x1 i
  unfold sliceScale sliceLog gamma
  by_cases h:i=1
  · subst i
    simp only [if_true]
    have D:HasDerivAt (fun t=>exp (profile s (originalX s z t) 1+2*log t)) (exp (profile s (originalX s z τ) 1+2*log τ)*(-(s/(2*τ))*(H s (originalX s z τ) 1+1)+2*τ⁻¹)) τ:=((P.add ((hasDerivAt_log tp.ne').const_mul 2)).exp)
    rw [D.deriv]
    field_simp [tp.ne',(exp_pos _).ne']
    <;>ring
  · simp only [h,if_false,add_zero]
    rw [P.exp.deriv]
    field_simp [tp.ne',(exp_pos _).ne']
    <;>ring
def momentum(s x:ℝ):ℝ:=
  s/4*(DH s x 1+DH s x 2+DH s x 3)+
    ∑i:Fin 4,(((if i=1 then 1 else 0)-s/4*(H s x i+1))*(H s x 0-H s x i))
theorem actual_Codazzi_scalar {s x:ℝ}(xp:0<x)(x1:x<1):momentum s x=0:=by
  unfold momentum DH H w b
  norm_num [Fin.sum_univ_succ]
  have D:=delta_pos s
  field_simp [D.ne',show 1-x^2≠0 by nlinarith]
  have T:=delta_square s
  ring_nf at T ⊢
  rw [T]
  ring
theorem physical_mixed_constraint {s z τ:ℝ}(tp:0<τ)(xp:0<originalX s z τ)(x1:originalX s z τ<1):
    deriv (fun t=>H s (originalX s z t) 0) τ-
      (∑i:Fin 4,deriv (fun t=>H s (originalX s z t) i) τ)+
      (∑i:Fin 4,deriv (fun t=>sliceScale s z t i) τ/(2*sliceScale s z τ i)*
            (H s (originalX s z τ) 0-H s (originalX s z τ) i))=0:=by
  simp_rw [(physical_H_tau tp xp x1 _).deriv,actual_sliceGamma tp xp x1]
  have E:=actual_Codazzi_scalar (s:=s) xp x1
  unfold momentum at E
  unfold gamma
  norm_num [Fin.sum_univ_succ] at E ⊢
  field_simp [tp.ne']
  linear_combination 4*E
#print axioms actual_sliceGamma
#print axioms actual_Codazzi_scalar
#print axioms physical_mixed_constraint
end AdS5CFT4.Gauge.JP
