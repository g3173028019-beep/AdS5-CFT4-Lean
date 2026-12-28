import AdS5CFT4.Moduli.SphereSTUOneThermo
/-! Actual partial derivatives of the conserved one-charge spherical
state, using x=h² as independent radial parameter. Positive q is
the regular differentiable chart (q=0 has a sqrt charge coordinate).
The first law is checked for both true independent parameter
variations, not used to identify the ADM energy. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUOne
open Real
def m0(L x q:ℝ):ℝ:=x*(1+(x+q)/L^2)
def a0(L x q:ℝ):ℝ:=sqrt (q*(x+q)*(1+x/L^2))
def e0(L x q:ℝ):ℝ:=3/2*m0 L x q+q
def s0(x q:ℝ):ℝ:=x*sqrt (x+q)
def t0(L x q:ℝ):ℝ:=(1+(2*x+q)/L^2)/sqrt (x+q)
def phi0(L x q:ℝ):ℝ:=a0 L x q/(x+q)
theorem true_a0{L h q:ℝ}(Lp:0<L)(hp:0<h)(qp:0≤q):
    aAt L q h=a0 L (h^2) q:=by
  unfold aAt a0
  rw [m_plus_charge Lp]
  congr 1
  ring
theorem actual_state_params{L h q:ℝ}(Lp:0<L)(hp:0<h)(qp:0≤q)(G:ℝ):
    excitation G L h q=normK G*e0 L (h^2) q ∧
    entropy G h q=2*Real.pi*normK G*s0 (h^2) q ∧
    temperature L h q=t0 L (h^2) q/(2*Real.pi) ∧
    charge G L h q=normK G*a0 L (h^2) q ∧
    potential L h q=phi0 L (h^2) q:=by
  refine ⟨rfl,entropy_measured_sqrt hp qp G,?_,?_,?_⟩
  · rw [temperature_sqrt Lp hp qp];unfold t0;ring
  · unfold charge normK;rw [true_a0 Lp hp qp];ring
  · unfold potential phi0;rw [true_a0 Lp hp qp]

def dxS(x q:ℝ):ℝ:=sqrt (x+q)+x/(2*sqrt (x+q))
def dqS(x q:ℝ):ℝ:=x/(2*sqrt (x+q))
def dxA(L x q:ℝ):ℝ:=q*(1+(2*x+q)/L^2)/(2*a0 L x q)
def dqA(L x q:ℝ):ℝ:=(x+2*q)*(1+x/L^2)/(2*a0 L x q)
def dxE(L x q:ℝ):ℝ:=3/2*(1+(2*x+q)/L^2)
def dqE(L x q:ℝ):ℝ:=1+3*x/(2*L^2)

theorem dx_s_jet{x q:ℝ}(xp:0<x)(qp:0<q):HasDerivAt (fun z=>s0 z q) (dxS x q) x:=by
  have P:0<x+q:=by positivity
  apply ((hasDerivAt_id' x).fun_mul (((hasDerivAt_id' x).add_const q).sqrt P.ne')).congr_deriv
  unfold dxS
  ring
theorem dq_s_jet{x q:ℝ}(xp:0<x)(qp:0<q):HasDerivAt (s0 x) (dqS x q) q:=by
  have P:0<x+q:=by positivity
  apply ((((hasDerivAt_id' q).const_add x).sqrt P.ne').const_mul x).congr_deriv
  unfold dqS;ring

theorem dx_a_jet{L x q:ℝ}(Lp:0<L)(xp:0<x)(qp:0<q):HasDerivAt (fun z=>a0 L z q) (dxA L x q) x:=by
  have P:0<q*(x+q)*(1+x/L^2):=by positivity
  have A:=((hasDerivAt_id' x).add_const q).const_mul q
  have B:=((hasDerivAt_id' x).div_const (L^2)).const_add 1
  apply ((A.fun_mul B).sqrt P.ne').congr_deriv
  unfold dxA a0
  ring
theorem dq_a_jet{L x q:ℝ}(Lp:0<L)(xp:0<x)(qp:0<q):HasDerivAt (a0 L x) (dqA L x q) q:=by
  have P:0<q*(x+q)*(1+x/L^2):=by positivity
  have A:HasDerivAt (fun z=>z*(x+z)*(1+x/L^2)) ((x+2*q)*(1+x/L^2)) q:=by
    apply (((hasDerivAt_id' q).fun_mul ((hasDerivAt_id' q).const_add x)).mul_const _).congr_deriv
    ring
  change HasDerivAt (fun z=>sqrt (z*(x+z)*(1+x/L^2))) _ q
  simpa [a0,dqA] using A.sqrt P.ne'

theorem dx_e_jet(L x q:ℝ):HasDerivAt (fun z=>e0 L z q) (dxE L x q) x:=by
  have A:=((((hasDerivAt_id' x).add_const q).div_const (L^2)).const_add 1)
  apply ((((hasDerivAt_id' x).fun_mul A).const_mul (3/2)).add_const q).congr_deriv
  unfold dxE;ring
theorem dq_e_jet(L x q:ℝ):HasDerivAt (e0 L x) (dqE L x q) q:=by
  have A:=((((hasDerivAt_id' q).const_add x).div_const (L^2)).const_add 1)
  apply ((((A.const_mul x).const_mul (3/2))).add (hasDerivAt_id' q)).congr_deriv
  unfold dqE;ring

theorem first_law_x{L x q:ℝ}(Lp:0<L)(xp:0<x)(qp:0<q):
    deriv (fun z=>e0 L z q) x =
     t0 L x q*deriv (fun z=>s0 z q) x+phi0 L x q*deriv (fun z=>a0 L z q) x:=by
  rw [(dx_e_jet L x q).deriv,(dx_s_jet xp qp).deriv,(dx_a_jet Lp xp qp).deriv]
  have P:0<x+q:=by positivity
  have A:0<a0 L x q:=by unfold a0;positivity
  have S:=sq_sqrt P.le
  unfold dxE t0 dxS phi0 dxA
  field_simp [Lp.ne',P.ne',A.ne',(sqrt_pos.mpr P).ne']
  rw [S] <;> ring

theorem first_law_q{L x q:ℝ}(Lp:0<L)(xp:0<x)(qp:0<q):
    deriv (e0 L x) q =
     t0 L x q*deriv (s0 x) q+phi0 L x q*deriv (a0 L x) q:=by
  rw [(dq_e_jet L x q).deriv,(dq_s_jet xp qp).deriv,(dq_a_jet Lp xp qp).deriv]
  have P:0<x+q:=by positivity
  have A:0<a0 L x q:=by unfold a0;positivity
  unfold dqE t0 dqS phi0 dqA
  field_simp [Lp.ne',P.ne',A.ne',(sqrt_pos.mpr P).ne']
  rw [sq_sqrt P.le] <;>ring

#print axioms actual_state_params
#print axioms first_law_x
#print axioms first_law_q
end AdS5CFT4.Moduli.SphereSTUOne
