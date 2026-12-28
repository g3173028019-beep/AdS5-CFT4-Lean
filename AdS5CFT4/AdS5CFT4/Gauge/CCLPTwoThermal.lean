import AdS5CFT4.Gauge.CCLPTwoArea
import AdS5CFT4.Gauge.CCLPTwoBranchData
/-! True leading canonical heat coefficient at arbitrary two positive
BPS rotations. The surface-gravity formula in original CCLP Eq.(8)
is used as physical input for general unequal spins, in contrast to
the independently reconstructed equal-spin Killing norm. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPTwoFixed
open Real Filter Set AdS5CFT4.SUSY.IndexHorizon
open scoped Topology
def temperature(c d qv x:ℝ):ℝ:=tempNum c d qv x/(2*π*sqrt x*areaN c d qv x)
def C0(a b:ℝ):ℝ:=1+3*x0 a b+a^2+b^2
def B0(a b:ℝ):ℝ:=3+a+b-a*b
def sSlope(G a b:ℝ):ℝ:=π^2*(a+b)*B0 a b/(4*G*X a*X b*sqrt (x0 a b))
def tSlope(a b:ℝ):ℝ:=C0 a b/(π*sqrt (x0 a b)*q0 a b)
def heatSlope(G a b:ℝ):ℝ:=π^3*(a+b)^2*B0 a b/(4*G*(1-a)*(1-b)*C0 a b)

theorem base_N(a b:ℝ):areaN a b (q0 a b) (x0 a b)=q0 a b*x0 a b:=by
  simp only [areaN,q0,x0,rad2];ring

theorem along_area_jet {a b:ℝ}(ap:0<a)(au:a<1)(bp:0<b)(bu:b<1)
    {g:ℝ→W}(G0:g (x0 a b)=(a,b))(gd:HasDerivAt g (0:W) (x0 a b)):
    HasDerivAt (fun x=>areaN (g x).1 (g x).2 (qAlong a b g x) x)
      ((a+b)*(2+a+b)) (x0 a b):=by
  obtain ⟨C,D,_,_⟩:=spin_jets gd
  have Q:= (along_two_parameters ap au bp bu G0 gd).1
  have J:=hasDerivAt_id' (x0 a b)
  have A:=(J.add (C.fun_pow 2)).mul (J.add (D.fun_pow 2))
  have B:=(C.mul D).mul Q
  apply (A.add B).congr_deriv
  simp only [Pi.add_apply,Pi.mul_apply,G0]
  unfold x0 rad2
  ring

theorem actual_entropy_jet {G a b:ℝ}(Gp:0<G)(ap:0<a)(au:a<1)(bp:0<b)(bu:b<1)
    {g:ℝ→W}(G0:g (x0 a b)=(a,b))(gd:HasDerivAt g (0:W) (x0 a b)):
    HasDerivAt (fun x=>entropy G (g x).1 (g x).2 (qAlong a b g x) x)
      (sSlope G a b) (x0 a b):=by
  have xp:=base_x_pos ap bp
  have XA:=Xpos ap au
  have XB:=Xpos bp bu
  obtain ⟨_,_,XC,XD⟩:=spin_jets gd
  have Q:= (along_two_parameters ap au bp bu G0 gd).2.2.1
  have N:=along_area_jet ap au bp bu G0 gd
  have sqrtj:=hasDerivAt_sqrt xp.ne'
  have A:=N.const_mul (π^2)
  have B:=(((XC.const_mul (2*G)).mul XD).mul sqrtj)
  have Bn:2*G*xiC g (x0 a b)*xiD g (x0 a b)*sqrt (x0 a b)≠0:=by
    simp only [xiC,xiD,G0]
    positivity
  apply (A.div B Bn).congr_deriv
  simp only [Pi.mul_apply,xiC,xiD,G0,Q,base_N]
  unfold sSlope
  field_simp [Gp.ne',XA.ne',XB.ne',xp.ne',sqrt_ne_zero'.2 xp]
  rw [sq_sqrt xp.le]
  simp only [q0,x0,rad2,B0]
  ring

theorem numerator_jet {a b:ℝ}(ap:0<a)(au:a<1)(bp:0<b)(bu:b<1)
    {g:ℝ→W}(G0:g (x0 a b)=(a,b))(gd:HasDerivAt g (0:W) (x0 a b)):
    HasDerivAt (fun x=>tempNum (g x).1 (g x).2 (qAlong a b g x) x)
      (2*x0 a b*C0 a b) (x0 a b):=by
  obtain ⟨C,D,_,_⟩:=spin_jets gd
  have Q:= (along_two_parameters ap au bp bu G0 gd).1
  have J:=hasDerivAt_id' (x0 a b)
  have U:=(((J.const_mul 2).const_add 1).add (C.fun_pow 2)).add (D.fun_pow 2)
  have E:=((J.fun_pow 2).mul U).sub (((C.mul D).add Q).fun_pow 2)
  apply E.congr_deriv
  simp only [Pi.add_apply,Pi.mul_apply,G0]
  unfold C0
  ring

theorem actual_temperature_jet {a b:ℝ}(ap:0<a)(au:a<1)(bp:0<b)(bu:b<1)
    {g:ℝ→W}(G0:g (x0 a b)=(a,b))(gd:HasDerivAt g (0:W) (x0 a b)):
    HasDerivAt (fun x=>temperature (g x).1 (g x).2 (qAlong a b g x) x)
      (tSlope a b) (x0 a b):=by
  have xp:=base_x_pos ap bp
  have qp:0<q0 a b:=by unfold q0;positivity
  have Q:= (along_two_parameters ap au bp bu G0 gd).2.2.1
  have N:=along_area_jet ap au bp bu G0 gd
  have T:=numerator_jet ap au bp bu G0 gd
  have B:=((hasDerivAt_sqrt xp.ne').const_mul (2*π)).mul N
  have Bn:2*π*sqrt (x0 a b)*areaN (g (x0 a b)).1 (g (x0 a b)).2 (qAlong a b g (x0 a b)) (x0 a b)≠0:=by
    simp only [G0,Q,base_N]
    positivity
  apply (T.div B Bn).congr_deriv
  simp only [Pi.mul_apply,G0,Q,base_N,extremal,zero_mul,sub_zero]
  unfold tSlope
  field_simp [xp.ne',qp.ne',sqrt_ne_zero'.2 xp,pi_ne_zero]

theorem positive_tSlope {a b:ℝ}(ap:0<a)(bp:0<b):0<tSlope a b:=by
  have xp:=base_x_pos ap bp
  have qp:0<q0 a b:=by unfold q0;positivity
  have Cp:0<C0 a b:=by unfold C0;positivity
  unfold tSlope
  positivity

theorem ratio_identity {G a b:ℝ}(Gp:0<G)(ap:0<a)(au:a<1)(bp:0<b)(bu:b<1):
    sSlope G a b/tSlope a b=heatSlope G a b:=by
  have xp:=base_x_pos ap bp
  have qp:0<q0 a b:=by unfold q0;positivity
  have Cp:0<C0 a b:=by unfold C0;positivity
  unfold sSlope tSlope heatSlope X
  field_simp [Gp.ne',qp.ne',Cp.ne',sqrt_ne_zero'.2 xp,pi_ne_zero,
    (Xpos ap au).ne',(Xpos bp bu).ne',show 1-a≠0 by linarith,show 1-b≠0 by linarith]
  simp only [Xi,q0]
  ring

theorem actual_heat_limit {G a b:ℝ}(Gp:0<G)(ap:0<a)(au:a<1)(bp:0<b)(bu:b<1)
    {g:ℝ→W}(G0:g (x0 a b)=(a,b))(gd:HasDerivAt g (0:W) (x0 a b)):
    Tendsto (fun x=>(entropy G (g x).1 (g x).2 (qAlong a b g x) x-entropy G a b (q0 a b) (x0 a b))/
       temperature (g x).1 (g x).2 (qAlong a b g x) x) (𝓝[>] (x0 a b)) (𝓝 (heatSlope G a b)):=by
  have S:=actual_entropy_jet Gp ap au bp bu G0 gd
  have T:=actual_temperature_jet ap au bp bu G0 gd
  have Q:= (along_two_parameters ap au bp bu G0 gd).2.2.1
  have U:= (S.tendsto_slope.div T.tendsto_slope (positive_tSlope ap bp).ne').mono_left
    (nhdsWithin_mono _ (show Ioi (x0 a b)⊆({x0 a b}:Set ℝ)ᶜ from fun x h=>ne_of_gt h))
  rw [ratio_identity Gp ap au bp bu] at U
  apply U.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x0 a b<x at hx
  simp only [Pi.div_apply,slope_def_field,G0,Q,temperature,extremal,zero_div,sub_zero]
  field_simp [show x-x0 a b≠0 by linarith]

#print axioms actual_entropy_jet
#print axioms actual_temperature_jet
#print axioms actual_heat_limit
end AdS5CFT4.Gauge.CCLPTwoFixed
