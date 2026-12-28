import AdS5CFT4.Gauge.STUDiffusionThermo
/-! Planar single-R-charge STU thermodynamic criticality in unit L.
Use x=√κ>0, Q₁=h²x²,Q₂=Q₃=0, and the previously checked original
five-dimensional horizon, Brown–York/Gauss and physical angular
source. Unit Cartan charges are those of the earlier SO(2) source
normalization; alternative √2 source conventions shift μ_c. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCritical
open Real AdS5CFT4.Moduli.STU
open scoped BigOperators
def oneCharge(h x:ℝ):Charge:=![h^2*x^2,0,0]
def root(x:ℝ):ℝ:=sqrt (1+x^2)
def temp(h x:ℝ):ℝ:=h*(2+x^2)/(2*π*root x)
def mu(h x:ℝ):ℝ:=h*x/root x
def rho(G h x:ℝ):ℝ:=h^3*x*root x/(8*π*G)
def energy(G h x:ℝ):ℝ:=3*h^4*(1+x^2)/(16*π*G)
def entropy(G h x:ℝ):ℝ:=h^3*root x/(4*G)
def beta(x:ℝ):ℝ:=2*π*x/(2+x^2)
theorem root_pos(x:ℝ):0<root x:=by unfold root;positivity
theorem single_positive(h x:ℝ)(i:Fin 3):0≤oneCharge h x i:=by fin_cases i <;>simp [oneCharge] <;>positivity
theorem single_horizon {h x:ℝ}(hp:0<h)(xp:0<x):
    horizonM (oneCharge h x) h=h^4*(1+x^2)∧
    entropy0 (oneCharge h x) h=h^3*root x∧
    j0 (oneCharge h x) h 0=h^3*x*root x:=by
  have P:P (oneCharge h x) h=h^6*(1+x^2):=by unfold P B oneCharge;norm_num <;>ring
  have M:horizonM (oneCharge h x) h=h^4*(1+x^2):=by unfold horizonM;rw [P];field_simp [hp.ne'] <;>ring
  refine ⟨M,?_,?_⟩
  · unfold entropy0
    rw [P,show h^6=(h^3)^2 by ring,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity :0≤h^3)]
    rfl
  · unfold j0
    rw [M]
    norm_num [oneCharge]
    rw [show h^4*(1+x^2)*(h^2*x^2)=(h^3*x)^2*(1+x^2) by ring,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity :0≤h^3*x)]
    rfl
theorem physical_state {h x G:ℝ}(hp:0<h)(xp:0<x)(gp:0<G):
    Temp (oneCharge h x) 1 h=temp h x∧boundaryChem (oneCharge h x) 1 h 0=mu h x∧
    boundaryDensity (oneCharge h x) 1 G h 0=rho G h x∧
    common 1 G*stateEnergy (oneCharge h x) 1 h=energy G h x∧
    common 1 G*stateEntropy (oneCharge h x) h=entropy G h x:=by
  obtain ⟨M,S,J⟩:=single_horizon hp xp
  have B0:B (oneCharge h x) h 0=h^2*(1+x^2):=by unfold B oneCharge;norm_num;ring
  have B1:B (oneCharge h x) h 1=h^2:=by simp [B,oneCharge]
  have B2:B (oneCharge h x) h 2=h^2:=by simp [B,oneCharge]
  have P:P (oneCharge h x) h=h^6*(1+x^2):=by unfold P;rw [B0,B1,B2];ring
  have R:root x^2=1+x^2:=sq_sqrt (by positivity)
  have Rp:=root_pos x
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold Temp temp c w
    rw [P,B0,B1,B2,M,S]
    field_simp [hp.ne',Rp.ne',pi_ne_zero,show 1+x^2≠0 by positivity]
    ring
  · unfold boundaryChem chem mu
    rw [J,B0]
    field_simp [hp.ne',Rp.ne',show 1+x^2≠0 by positivity]
    rw [R] <;>ring
  · unfold boundaryDensity common stateCharge rho
    rw [J]
    ring
  · unfold common stateEnergy energy;rw [M];ring
  · unfold common stateEntropy entropy;rw [S];field_simp [gp.ne',pi_ne_zero];ring
theorem physical_beta {h x:ℝ}(hp:0<h):mu h x/temp h x=beta x:=by
  unfold mu temp beta
  field_simp [hp.ne',(root_pos x).ne',show 2+x^2≠0 by positivity,pi_ne_zero]
  <;>ring
def fixedT_h(T x:ℝ):ℝ:=2*π*T*root x/(2+x^2)
def fixedT_rho(G T x:ℝ):ℝ:=rho G (fixedT_h T x) x
def fixedT_mu(T x:ℝ):ℝ:=mu (fixedT_h T x) x
theorem actual_fixed_temperature {T:ℝ}(tp:0<T)(x:ℝ):
    0<fixedT_h T x∧temp (fixedT_h T x) x=T∧fixedT_mu T x=T*beta x:=by
  refine ⟨by unfold fixedT_h;positivity [root_pos x],?_,?_⟩
  · unfold temp fixedT_h;field_simp [(root_pos x).ne',pi_ne_zero,show 2+x^2≠0 by positivity]
  · unfold fixedT_mu mu fixedT_h beta
    field_simp [(root_pos x).ne',show 2+x^2≠0 by positivity]
    <;>ring
theorem actual_beta_derivative(x:ℝ):
    HasDerivAt beta (2*π*(2-x^2)/(2+x^2)^2) x:=by
  unfold beta
  convert (((hasDerivAt_id' x).const_mul (2*π)).div ((hasDerivAt_pow 2 x).const_add 2) (by positivity)) using 1
  <;>norm_num <;>ring
def criticalX:ℝ:=sqrt 2
def criticalBeta:ℝ:=π/sqrt 2
theorem critical_relation(x:ℝ):
    criticalBeta^2-beta x^2=π^2*(x^2-2)^2/(2*(x^2+2)^2):=by
  unfold criticalBeta beta
  rw [div_pow,sq_sqrt (by norm_num :0≤(2:ℝ))]
  field_simp [show 2+x^2≠0 by positivity,show x^2+2≠0 by positivity]
  <;>ring
theorem critical_beta_value:beta criticalX=criticalBeta:=by
  unfold criticalX beta criticalBeta
  rw [sq_sqrt (by norm_num :0≤(2:ℝ))]
  field_simp [sqrt_ne_zero'.mpr (by norm_num:0<(2:ℝ))]
  nlinarith [sq_sqrt (by norm_num:0≤(2:ℝ))]
theorem subcritical_beta {x:ℝ}(xp:0<x)(xb:x<criticalX):beta x<criticalBeta:=by
  have B:0<beta x:=by unfold beta;positivity
  have C:0<criticalBeta:=by unfold criticalBeta;positivity
  have X:0<2-x^2:=by unfold criticalX at xb;nlinarith [sq_sqrt (by norm_num:0≤(2:ℝ)),mul_pos (sub_pos.mpr xb) (show 0<x+sqrt 2 by positivity)]
  have R:0<criticalBeta^2-beta x^2:=by rw [critical_relation];positivity [show x^2-2≠0 by linarith]
  nlinarith
#print axioms physical_state
#print axioms actual_fixed_temperature
#print axioms critical_relation
end AdS5CFT4.Gauge.STUCritical
