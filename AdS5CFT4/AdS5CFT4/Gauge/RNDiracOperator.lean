import AdS5CFT4.Gauge.RNDiracClifford
/-! Selected minimally coupled plus Pauli Dirac equation on the actual
charged throat: Γ^a e_a^μ(∂_μ+Ω_μ−iq A_μ)−m−ip F_abΓ^aΓ^b/2.
m,q,p are physical input coefficients. All electric and spin
connection contractions are of the actual original coframe.
Mode factors exp(−iωt+ikx3) are differentiated in the next leaf. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNDirac
open Complex Matrix AdS5CFT4.SUSY.SchurKK
def physicalF(e ell:ℝ)(a b:Ix):ℝ:=
  if a=0 ∧ b=4 then -e/ell^2 else if a=4 ∧ b=0 then e/ell^2 else 0
def pauliTerm(ell e p:ℝ):Mat:=
  (-I*(p:ℂ)/2) • (∑a:Ix,∑b:Ix,(physicalF e ell a b:ℂ) • (gamma a*gamma b))
theorem actual_pauli(ell e p:ℝ):
    pauliTerm ell e p=(I*(p:ℂ)*(e:ℂ)/(ell:ℂ)^2) • (gamma 0*gamma 4):=by
  unfold pauliTerm
  norm_num [physicalF,Fin.sum_univ_succ,smul_add,smul_smul]
  rw [gamma_anti (by decide:(4:Ix)≠0)]
  push_cast
  simp only [smul_neg,←neg_smul]
  module
def gaugeOne(e z:ℝ)(i:Ix):ℝ:=if i=4 then e/z else 0
def modeCoeff(ω k:ℝ)(i:Ix):ℂ:=if i=4 then -I*(ω:ℂ) else if i=3 then I*(k:ℂ) else 0
def derivativeTerm(ell b z e q ω k:ℝ):Mat:=
  ∑μ:Ix,(invViel ell b z μ μ:ℂ) • ((modeCoeff ω k μ-I*(q:ℂ)*(gaugeOne e z μ:ℂ)) • gamma μ)
def localMatrix(ell b z e m q p ω k:ℝ):Mat:=
  derivativeTerm ell b z e q ω k+originalConnectionTerm ell b z-(m:ℂ) • 1+pauliTerm ell e p
theorem actual_derivative_term {ell b z:ℝ}(ep:0<ell)(bp:0<b)(zp:0<z)(e q ω k:ℝ):
    derivativeTerm ell b z e q ω k=
      (-I*((ω:ℂ)*(z:ℂ)+(q:ℂ)*(e:ℂ))/(ell:ℂ)) • gamma 4+
      (I*(k:ℂ)/(b:ℂ)) • gamma 3:=by
  unfold derivativeTerm
  norm_num [modeCoeff,gaugeOne,invViel,scale,Fin.sum_univ_succ,smul_smul]
  push_cast
  have L:(ell:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ep.ne'
  have Z:(z:ℂ)≠0:=Complex.ofReal_ne_zero.mpr zp.ne'
  have B:(b:ℂ)≠0:=Complex.ofReal_ne_zero.mpr bp.ne'
  have T:((z:ℂ)/(ell:ℂ))*(-(I*(ω:ℂ))-I*(q:ℂ)*((e:ℂ)/(z:ℂ)))=
    -(I*((ω:ℂ)*(z:ℂ)+(q:ℂ)*(e:ℂ)))/(ell:ℂ):=by field_simp [L,Z];ring
  have S:((b:ℂ)⁻¹)*(I*(k:ℂ))=I*(k:ℂ)/(b:ℂ):=by field_simp [B]
  rw [T,S];abel
def rawRadial(ell b z e m q p ω k:ℝ)(u du:Spin→ℂ):Spin→ℂ:=
  ((invViel ell b z 0 0:ℂ) • gamma 0)*ᵥdu+localMatrix ell b z e m q p ω k*ᵥu
theorem actual_local_matrix {ell b z:ℝ}(ep:0<ell)(bp:0<b)(zp:0<z)(e m q p ω k:ℝ):
    localMatrix ell b z e m q p ω k=
      (-I*((ω:ℂ)*(z:ℂ)+(q:ℂ)*(e:ℂ))/(ell:ℂ)) • gamma 4+
      (I*(k:ℂ)/(b:ℂ)) • gamma 3+
      (-1/(2*(ell:ℂ))) • gamma 0-(m:ℂ) • 1+
      (I*(p:ℂ)*(e:ℂ)/(ell:ℂ)^2) • (gamma 0*gamma 4):=by
  rw [localMatrix,actual_derivative_term ep bp zp,actual_dirac_connection ep zp,actual_pauli]
#print axioms actual_pauli
#print axioms actual_local_matrix
end AdS5CFT4.Gauge.RNDirac
