import AdS5CFT4.Localization.SusyRenyiFlux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # Charged first-law integration for arbitrary simplex weights
The thermodynamic first law and its supersymmetric Rényi
Legendre prescription are physical inputs (Huang–Zhou eqs.4.5,
4.10). We use the actual horizon area and conserved electric
flux. Both Lorentzian potential and charge are imaginary.
This is not the ordinary neutral black hole replica.
-/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SusyRenyiThermodynamics
open SusyRenyiHyperbolic SusyRenyiFlux

def S0(L G V:ℝ):ℝ:=V*L^3/(4*G)
def T0(L:ℝ):ℝ:=1/(2*π*L)
def entropy(L G V:ℝ)(w:Weights)(q:ℝ):ℝ:=V*sqrt (areaMetric L w q).det/(4*G)
def mu(q u:ℝ):ℝ:=(1-1/q)*u
def lorMu(q u:ℝ):ℂ:=Complex.I*(mu q u:ℂ)
def lorCharge(L G V:ℝ)(w:Weights)(q u r:ℝ):ℂ:=
  Complex.I*((V*radialFlux L w q u r/(16*π*G):ℝ):ℂ)

theorem entropy_eq{L q:ℝ}(L0:0<L)(Q:0<q)(G V:ℝ)(w:Weights):
    entropy L G V w q=S0 L G V*X w q:=by
  unfold entropy S0;rw [horizon_area L0 Q w];ring

theorem x_jet{q:ℝ}(Q:0<q)(u:ℝ):HasDerivAt (fun v ↦x v u) (-u/q^2) q:=by
  unfold x
  apply ((hasDerivAt_const q u).div (hasDerivAt_id q) Q.ne' |>.const_add (1-u)).congr_deriv
  simp <;>ring
theorem mu_jet{q:ℝ}(Q:0<q)(u:ℝ):HasDerivAt (fun v ↦mu v u) (u/q^2) q:=by
  unfold mu
  apply (((hasDerivAt_const q (1:ℝ)).sub ((hasDerivAt_const q (1:ℝ)).div (hasDerivAt_id q) Q.ne')).mul_const u).congr_deriv
  simp <;>ring
theorem mu_boundary(q u:ℝ):mu q u=1-x q u:=by unfold mu x;ring

theorem actual_lorCharge{L q u r G:ℝ}(L0:0<L)(Q:0<q)(G0:0<G)(V:ℝ)(U:0<x q u)(w:Weights)(R:rh L w q<r):
    lorCharge L G V w q u r=Complex.I*((S0 L G V*T0 L*kap q u*X w q:ℝ):ℂ):=by
  unfold lorCharge;rw [actual_flux L0 Q U w R]
  congr 2
  unfold charge S0 T0;rw [rh_sq Q]
  field_simp [L0.ne',G0.ne',pi_ne_zero] <;>ring

theorem lor_work{L q u r G:ℝ}(L0:0<L)(Q:0<q)(G0:0<G)(V:ℝ)(U:0<x q u)(w:Weights)(R:rh L w q<r):
    (lorCharge L G V w q u r*(Complex.I*((deriv (fun v ↦mu v u) q:ℝ):ℂ))).re=
      -(S0 L G V*T0 L*kap q u*X w q*(u/q^2)):=by
  rw [actual_lorCharge L0 Q G0 V U w R,(mu_jet Q u).deriv]
  have H(a b:ℝ):(Complex.I*(a:ℂ)*(Complex.I*(b:ℂ))).re= -(a*b):=by
    simp [Complex.mul_re,Complex.mul_im]
  exact H _ _

def J(w:Weights)(q:ℝ):ℝ:= (w.a*x q w.b*x q w.c+x q w.a*w.b*x q w.c+x q w.a*x q w.b*w.c)/q^2
theorem X_jet{q:ℝ}(Q:0<q)(w:Weights):HasDerivAt (X w) (-J w q) q:=by
  unfold X J
  apply (((x_jet Q w.a).mul (x_jet Q w.b)).mul (x_jet Q w.c)).congr_deriv
  simp only [Pi.mul_apply]
  ring
theorem X_one(w:Weights):X w 1=1:=by unfold X x;simp <;>ring

def normalizedWork(w:Weights)(q:ℝ):ℝ:=X w q/q^2+
  (kap q w.a*X w q*w.a/q^2+kap q w.b*X w q*w.b/q^2+kap q w.c*X w q*w.c/q^2)
theorem work_eq{q:ℝ}(Q:0<q)(w:Weights):normalizedWork w q=J w q:=by
  unfold normalizedWork kap X J
  have E:w.c=1-w.a-w.b:=by linarith [w.total]
  have A:=ax Q w;have B:=bx Q w;have C:=cx Q w
  generalize x q w.a=a at A ⊢
  generalize x q w.b=b at B ⊢
  generalize x q w.c=c at C ⊢
  rw [E]
  field_simp [Q.ne',A.ne',B.ne',C.ne'] <;>ring

def work(L G V:ℝ)(w:Weights)(q u r:ℝ):ℝ:=
  (lorCharge L G V w q u r*(Complex.I*((deriv (fun v ↦mu v u) q:ℝ):ℂ))).re
theorem measured_work_density{L q r G V:ℝ}(L0:0<L)(Q:0<q)(G0:0<G)(V0:0<V)(w:Weights)(R:rh L w q<r):
    (entropy L G V w q/q^2-(work L G V w q w.a r+work L G V w q w.b r+
      work L G V w q w.c r)/T0 L)/S0 L G V=normalizedWork w q:=by
  unfold work
  rw [entropy_eq L0 Q G V w,lor_work L0 Q G0 V (ax Q w) w R,
    lor_work L0 Q G0 V (bx Q w) w R,lor_work L0 Q G0 V (cx Q w) w R]
  have S:0<S0 L G V:=by unfold S0;positivity
  have T:0<T0 L:=by unfold T0;positivity
  unfold normalizedWork
  field_simp [S.ne',T.ne',Q.ne'] <;>ring

def integrated(w:Weights)(q:ℝ):ℝ:=q/(q-1)*∫v in (1:ℝ)..q,normalizedWork w v
def ratio(w:Weights)(q:ℝ):ℝ:=q*(1-X w q)/(q-1)
theorem actual_firstLaw{q:ℝ}(Q:0<q)(w:Weights):integrated w q=ratio w q:=by
  have H:∀t∈uIcc (1:ℝ) q,0<t:=by
    intro t T;exact (lt_min (by norm_num) Q).trans_le T.1
  have CX (u:ℝ):ContinuousOn (fun v ↦x v u) (uIcc (1:ℝ) q):=
    (continuousOn_const.add (continuousOn_const.div continuousOn_id (fun t T ↦(H t T).ne')))
  have JC:ContinuousOn (J w) (uIcc (1:ℝ) q):=by
    unfold J
    exact (( (CX _ |>.const_mul _).mul (CX _) |>.add
      (((CX _).mul_const _).mul (CX _)) |>.add
      (((CX _).mul (CX _)).mul_const _))).div (continuousOn_id.pow 2) (fun t T ↦pow_ne_zero 2 (H t T).ne')
  have N:IntervalIntegrable (J w) volume 1 q:=JC.intervalIntegrable
  have E: (∫v in (1:ℝ)..q,J w v)=1-X w q:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=-X w)
      (fun t T ↦by simpa using (X_jet (H t T) w).neg) N]
    simp only [Pi.neg_apply,X_one]
    ring
  unfold integrated ratio
  rw [intervalIntegral.integral_congr (f:=normalizedWork w) (g:=J w) (fun t T ↦work_eq (H t T) w),E]
  ring
theorem normalized_limit(w:Weights):Tendsto (ratio w) (𝓝[≠] (1:ℝ)) (𝓝 1):=by
  have D:=X_jet (by norm_num:0<(1:ℝ)) w
  have J1:J w 1=1:=by unfold J x;simp;linarith [w.total]
  rw [J1] at D
  have T:=D.neg.tendsto_slope
  simp only [neg_neg] at T
  have E:=((continuous_id.continuousAt (x:=(1:ℝ))).tendsto.mono_left nhdsWithin_le_nhds).mul T
  simp only [id_eq,one_mul] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with t T
  have N:t≠1:=T
  simp only [Pi.mul_apply,slope_def_field,Pi.neg_apply,X_one,ratio]
  ring

def oneCharge:Weights:=⟨1,0,0,by norm_num,by norm_num,by norm_num,by norm_num⟩
def twoCharge:Weights:=⟨1/2,1/2,0,by norm_num,by norm_num,by norm_num,by norm_num⟩
def threeCharge:Weights:=⟨1/3,1/3,1/3,by norm_num,by norm_num,by norm_num,by norm_num⟩
theorem special_cases{q:ℝ}(Q:0<q)(N:q≠1):
    integrated oneCharge q=1 ∧
    integrated twoCharge q=(3*q+1)/(4*q) ∧
    integrated threeCharge q=(19*q^2+7*q+1)/(27*q^2):=by
  simp only [actual_firstLaw Q,ratio,X,x,oneCharge,twoCharge,threeCharge]
  have D:q-1≠0:=sub_ne_zero.mpr N
  constructor
  · field_simp [Q.ne',D] <;>ring
  constructor <;>field_simp [Q.ne',D] <;>ring

#print axioms lor_work
#print axioms measured_work_density
#print axioms actual_firstLaw
#print axioms normalized_limit
#print axioms special_cases
end AdS5CFT4.Localization.SusyRenyiThermodynamics
