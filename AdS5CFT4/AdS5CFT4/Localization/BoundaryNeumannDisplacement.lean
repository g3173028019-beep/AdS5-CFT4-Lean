import AdS5CFT4.Localization.BoundaryNeumannCumulant
/-! The measured log-coupling derivatives and boundary displacement
data for the pure Neumann half-BPS U(N) endpoint. We use the
independent physical Ward result of Waddell arXiv:2612.17536,
eqs.(3.39),(3.42),(4.3),(5.34),(6.1),(6.6)–(6.8).
The actual matrix moments, derivatives and saturation are proven
here; the full superspace crossing/Ward theorem is not rederived. -/
noncomputable section
open Real MeasureTheory
namespace AdS5CFT4.Localization.BoundaryNeumann

def central(n:ℕ):ℝ:=(n:ℝ)^2/4
def physWidth(s:ℝ):ℝ:=sqrt (exp s/(8*π^2))
def physPrec(s:ℝ):ℝ:=8*π^2/exp s
def freeEnergy(n:ℕ)(s:ℝ):ℝ:=boundaryF n (physWidth s)
def response1(n:ℕ)(s:ℝ):ℝ:= -central n-exp s*colorCas n/48
def response2(n:ℕ)(s:ℝ):ℝ:= -exp s*colorCas n/48
theorem colorCas_nonneg(n:ℕ):0≤colorCas n:=by
  cases n with
  | zero=>simp [colorCas]
  | succ n=>
    unfold colorCas
    have A:1≤((n+1:ℕ):ℝ):=by exact_mod_cast (by omega:1≤n+1)
    have B:0≤((n+1:ℕ):ℝ):=by positivity
    exact mul_nonneg B (sub_nonneg.mpr (by nlinarith))
theorem width_coupling(s:ℝ):couplingSq (physWidth s)=exp s:=by
  unfold couplingSq physWidth
  rw [sq_sqrt (by positivity)]
  field_simp [pi_ne_zero]
theorem F_exact(n:ℕ)(s:ℝ):
    freeEnergy n s= -exp s*colorCas n/48-central n*s+(n:ℝ)/4*log (2*π)-log (normProduct n)/2:=by
  unfold freeEnergy
  rw [boundary_exact n (by unfold physWidth;positivity),width_coupling,log_exp]
  unfold central colorCas;ring
theorem F_D(n:ℕ)(s:ℝ):HasDerivAt (freeEnergy n) (response1 n s) s:=by
  rw [show freeEnergy n=(fun s:ℝ↦ -exp s*colorCas n/48-central n*s+(n:ℝ)/4*log (2*π)-log (normProduct n)/2) from funext (F_exact n)]
  convert ((((((hasDerivAt_id' s).exp.neg.mul_const (colorCas n)).div_const 48).sub ((hasDerivAt_id' s).const_mul (central n))).add_const ((n:ℝ)/4*log (2*π))).sub_const (log (normProduct n)/2)) using 1
  unfold response1;ring
theorem F_DD(n:ℕ)(s:ℝ):HasDerivAt (response1 n) (response2 n s) s:=by
  unfold response1 response2
  convert ((((hasDerivAt_id' s).exp.neg.mul_const (colorCas n)).div_const 48).const_add (-central n)) using 1
  · funext u;simp only [Pi.neg_apply];ring
  · ring
theorem first_actual(n:ℕ)(s:ℝ):deriv (freeEnergy n) s=response1 n s:=(F_D n s).deriv
theorem second_actual(n:ℕ)(s:ℝ):iteratedDeriv 2 (freeEnergy n) s=response2 n s:=by
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,funext (first_actual n),(F_DD n s).deriv]
theorem actual_mom_binding(n:ℕ)(s:ℝ):
    deriv (freeEnergy n) s=central n-physPrec s*actualMean n (physPrec s) (2*π) ∧
    iteratedDeriv 2 (freeEnergy n) s=physPrec s*actualMean n (physPrec s) (2*π)-(physPrec s)^2*actualVariance n (physPrec s) (2*π):=by
  have P:0<physPrec s:=by unfold physPrec;positivity
  have T:0<2*π:=by positivity
  rw [first_actual,second_actual,mean_exact n P T,variance_exact n P T]
  unfold response1 response2 central exponentC physPrec
  constructor
  all_goals field_simp [pi_ne_zero,exp_ne_zero];ring

/-- Broken normal-translation Ward and supersymmetric crossing
identify these functions with the physical coefficients. -/
def CD(n:ℕ)(s:ℝ):ℝ:=60/π^4*(central n-iteratedDeriv 2 (freeEnergy n) s)
def CDDD(n:ℕ)(s:ℝ):ℝ:=280*central n/(3*π^6)-140/π^6*iteratedDeriv 2 (freeEnergy n) s
def b2(n:ℕ)(s:ℝ):ℝ:=8*(central n-iteratedDeriv 2 (freeEnergy n) s)
def b1(n:ℕ)(s:ℝ):ℝ:=b2 n s-8*central n/3
def rhoPlus(n:ℕ)(s:ℝ):ℝ:=2/central n*(central n-iteratedDeriv 2 (freeEnergy n) s-deriv (freeEnergy n) s)
def rhoMinus(n:ℕ)(s:ℝ):ℝ:=2/central n*(central n-iteratedDeriv 2 (freeEnergy n) s+deriv (freeEnergy n) s)
theorem exact_CD(n:ℕ)(s:ℝ):CD n s=15*(n:ℝ)^2/π^4+5*exp s*colorCas n/(4*π^4):=by
  unfold CD;rw [second_actual];unfold central response2;ring
theorem exact_CDDD(n:ℕ)(s:ℝ):CDDD n s=70*(n:ℝ)^2/(3*π^6)+35*exp s*colorCas n/(12*π^6):=by
  unfold CDDD;rw [second_actual];unfold central response2;ring
theorem exact_b2(n:ℕ)(s:ℝ):b2 n s=2*(n:ℝ)^2+exp s*colorCas n/6:=by
  unfold b2;rw [second_actual];unfold central response2;ring
theorem exact_b1(n:ℕ)(s:ℝ):b1 n s=4*(n:ℝ)^2/3+exp s*colorCas n/6:=by
  unfold b1;rw [exact_b2];unfold central;ring
theorem rho_minus_zero(n:ℕ)(s:ℝ):rhoMinus n s=0:=by
  unfold rhoMinus;rw [first_actual,second_actual];unfold response1 response2;ring
theorem saturation(n:ℕ)(s:ℝ):
    iteratedDeriv 2 (freeEnergy n) s+|deriv (freeEnergy n) s|=central n:=by
  rw [first_actual,second_actual,abs_of_nonpos]
  · unfold response1 response2;ring
  · unfold response1 central
    have A:=colorCas_nonneg n
    linarith [mul_nonneg (exp_pos s).le A,sq_nonneg (n:ℝ)]
#print axioms actual_mom_binding
#print axioms exact_CD
#print axioms exact_CDDD
#print axioms saturation
end AdS5CFT4.Localization.BoundaryNeumann
