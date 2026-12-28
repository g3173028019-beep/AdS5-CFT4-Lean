import AdS5CFT4.Gauge.CCLPTwoKappa
/-! Actual generic independent-spin outer-horizon branch and
thermodynamic coefficient with fixed physical Page Q and both
physical J. Source surface-gravity/Komar formula input explicit. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPTwoFixed
open Real Filter AdS5CFT4.SUSY.IndexHorizon
open scoped Topology

def physicalQ(G c d qv:ℝ):ℝ:=sqrt 3*π/(4*G)*Qnorm c d qv
def physicalJ(G c d qv mv:ℝ):ℝ:=π/(4*G)*Jnorm c d qv mv
def physicalAt(G a b c d x:ℝ):Prop:=
  0<x ∧ 0<c ∧ c<1 ∧ 0<d ∧ d<1 ∧
  radial c d (q a b c d) (m a b c d) x=0 ∧
  (∀y>x,0<radial c d (q a b c d) (m a b c d) y) ∧
  0<temperature c d (q a b c d) x ∧
  physicalQ G c d (q a b c d)=sqrt 3*π/(4*G)*qb a b ∧
  physicalJ G c d (q a b c d) (m a b c d)=π/(4*G)*ja a b ∧
  physicalJ G d c (q a b c d) (m a b c d)=π/(4*G)*jb a b ∧
  actualArea c d (q a b c d) (m a b c d) x/(4*G)=entropy G c d (q a b c d) x ∧
  ∀s∈Set.Ioo (0:ℝ) 1,temperature c d (q a b c d) x =
    sqrt (angleReduced c d (q a b c d) (m a b c d) x s/(AdS5CFT4.Gauge.CCLP.dTheta c d s*(AdS5CFT4.Gauge.CCLP.rho c d x s)^3)*
      (deriv (lapse2 c d (q a b c d) (m a b c d) s) x)^2)/(2*π)

theorem true_two_spin_thermal_branch {G a b:ℝ}(Gp:0<G)(ap:0<a)(au:a<1)(bp:0<b)(bu:b<1):
    ∃g:ℝ→W,g (x0 a b)=(a,b) ∧ HasDerivAt g (0:W) (x0 a b) ∧
      (∀ᶠ x in 𝓝[>] (x0 a b),physicalAt G a b (g x).1 (g x).2 x) ∧
      Tendsto (fun x=>(entropy G (g x).1 (g x).2 (qAlong a b g x) x-entropy G a b (q0 a b) (x0 a b))/
       temperature (g x).1 (g x).2 (qAlong a b g x) x) (𝓝[>] (x0 a b)) (𝓝 (heatSlope G a b)):=by
  obtain ⟨g,g0,gd,E⟩:=actual_two_spin_branch ap au bp bu
  have Q:=along_two_parameters ap au bp bu g0 gd
  have Qp:0<q0 a b:=by unfold q0;positivity
  have Qp':0<qAlong a b g (x0 a b):=by rw [Q.2.2.1];exact Qp
  have Pos:=outer_simple ap au bp bu g0 gd
  have J:∀ᶠ x in 𝓝 (x0 a b),0<qAlong a b g x:=Q.1.continuousAt.eventually (lt_mem_nhds Qp')
  refine ⟨g,g0,gd,?_,actual_heat_limit Gp ap au bp bu g0 gd⟩
  filter_upwards [E.filter_mono nhdsWithin_le_nhds,J.filter_mono nhdsWithin_le_nhds,Pos] with x h qp pxp
  obtain ⟨F0,xp,cp,cu,dp,du⟩:=h
  have HP:=congrArg Prod.fst F0
  have SP:=congrArg Prod.snd F0
  change P a b (x,g x)=0 at HP
  change spin a b (g x).1 (g x).2=0 at SP
  change 0<q a b (g x).1 (g x).2 at qp
  change 0<px (g x).1 (g x).2 (m a b (g x).1 (g x).2) x at pxp
  rw [show (x,g x)=(x,((g x).1,(g x).2)) by simp,actual_horizon_bind a b x (g x).2 cp] at HP
  have hor:radial (g x).1 (g x).2 (q a b (g x).1 (g x).2) (m a b (g x).1 (g x).2) x=0:=
    (mul_eq_zero.mp HP).resolve_left cp.ne'
  have T:0<temperature (g x).1 (g x).2 (q a b (g x).1 (g x).2) x:=by
    rw [temperature,temp_horizon_identity _ _ _ _ _ hor]
    have N:0<areaN (g x).1 (g x).2 (q a b (g x).1 (g x).2) x:=by unfold areaN;positivity
    positivity
  obtain ⟨Qf,Jf,Jg⟩:=actual_charge_constraint (a:=a) (b:=b) cp cu dp du
  refine ⟨xp,cp,cu,dp,du,hor,fun y hy=>actual_no_larger_root xp pxp hor hy,T,?_,?_,?_,actual_entropy Gp cp cu dp du xp qp hor,?_⟩
  · unfold physicalQ;rw [Qf]
  · unfold physicalJ;rw [Jf]
  · unfold physicalJ;rw [Jg.mpr SP]
  · intro s hs; exact (actual_temperature_normalization cp cu dp du xp qp hs.1 hs.2 hor pxp).symm

theorem agrees_equal_spin {G a:ℝ}(Gp:0<G)(ap:0<a)(au:a<1):
    heatSlope G a a=AdS5CFT4.Gauge.CCLPFixed.heatSlope G a:=by
  unfold heatSlope AdS5CFT4.Gauge.CCLPFixed.heatSlope B0 C0
  have H:1+3*x0 a a+a^2+a^2=(1+a)*(5*a+1):=by unfold x0 rad2;ring
  rw [H]
  field_simp [Gp.ne',show 1-a≠0 by linarith,show 1+a≠0 by positivity,show 5*a+1≠0 by positivity]
  ring

theorem heat_slope_pos {G a b:ℝ}(Gp:0<G)(ap:0<a)(au:a<1)(bp:0<b)(bu:b<1):0<heatSlope G a b:=by
  have H:0<C0 a b:=by have J:=base_x_pos ap bp;unfold C0;positivity
  have A:0<1-a:=by linarith
  have B:0<1-b:=by linarith
  have K:0<B0 a b:=by unfold B0;nlinarith [mul_pos ap B]
  unfold heatSlope
  positivity

#print axioms true_two_spin_thermal_branch
#print axioms agrees_equal_spin
end AdS5CFT4.Gauge.CCLPTwoFixed
