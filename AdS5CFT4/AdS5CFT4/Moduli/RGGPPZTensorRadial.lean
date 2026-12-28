import AdS5CFT4.Moduli.RGGPPZTensorPolynomials
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! Pull back the polynomial modes to the true GPPZ radial coordinate.
The warp factor determines both the original differential operator
and the physical quadratic norm. The complete finite-cutoff
change of variables, source-free UV tail, and regular IR amplitude
are verified rather than assuming a Jacobi-spectrum dictionary. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.GPPZ.Tensor
open Real Set Filter MeasureTheory
open scoped Topology Interval
def ω(n:ℕ)(L:ℝ):ℝ:=2*((n:ℝ)+2)/L
def radial(n:ℕ)(L u:ℝ):ℝ:=mode n (gap L u)
def radial1(n:ℕ)(L u:ℝ):ℝ:=mode1 n (gap L u)*(2*Z L u^2/L)
def radial2(n:ℕ)(L u:ℝ):ℝ:=mode2 n (gap L u)*(2*Z L u^2/L)^2+
    mode1 n (gap L u)*(-4*Z L u^2/L^2)
theorem radial_jet(n:ℕ)(L u:ℝ):HasDerivAt (radial n L) (radial1 n L u) u:=
  (mode_jet n _).comp u (gap_jet L u)
theorem radial1_jet(n:ℕ)(L u:ℝ):HasDerivAt (radial1 n L) (radial2 n L u) u:=by
  unfold radial1
  apply (((mode1_jet n _).comp u (gap_jet L u)).fun_mul ((((z_jet L u).pow 2).const_mul 2).div_const L)).congr_deriv
  unfold radial2;simp only [Pi.pow_apply,Function.comp_apply];ring
theorem exp_warp {L u:ℝ}(lp:0<L)(up:0<u):
    exp (-2*warp L u)=Z L u^2/gap L u ∧ exp (2*warp L u)=gap L u/Z L u^2:=by
  have w:-2*warp L u= -u/L+(-u/L)-log (gap L u):=by unfold warp;ring
  rw [w,exp_sub,exp_add]
  change Z L u*Z L u/exp (log (gap L u))=_ ∧ _
  rw [exp_log (gap_pos lp up)]
  have eq:2*warp L u= -(-2*warp L u):=by ring
  constructor
  · ring
  · rw [eq,exp_neg,w,exp_sub,exp_add,exp_log (gap_pos lp up)]
    change (Z L u*Z L u/gap L u)⁻¹=_
    field_simp [(z_pos L u).ne',(gap_pos lp up).ne'] <;>ring
theorem actual_radial_equation {L u:ℝ}(lp:0<L)(up:0<u)(n:ℕ):
    radial2 n L u+4*D L u*radial1 n L u+ω n L^2*exp (-2*warp L u)*radial n L u=0:=by
  rw [(exp_warp lp up).1]
  unfold radial2 radial1 radial D ω
  have h:=genuine_mode_eq n (gap L u)
  have eq:Z L u^2=1-gap L u:=by unfold gap;ring
  rw [eq]
  field_simp [lp.ne',(gap_pos lp up).ne']
  linear_combination 4*(1-gap L u)*h
theorem true_second_deriv {L u:ℝ}(lp:0<L)(up:0<u)(n:ℕ):
    deriv (deriv (radial n L)) u+4*D L u*deriv (radial n L) u+
      ω n L^2*exp (-2*warp L u)*radial n L u=0:=by
  rw [show deriv (radial n L)=radial1 n L from funext (fun t=>(radial_jet n L t).deriv),(radial1_jet n L u).deriv]
  exact actual_radial_equation lp up n
def normDensity(n:ℕ)(L v:ℝ):ℝ:=L/2*v*(1-v)^2*(p n).eval v^2
theorem genuine_norm_density {L u:ℝ}(lp:0<L)(up:0<u)(n:ℕ):
    exp (2*warp L u)*radial n L u^2=normDensity n L (gap L u)*(2*Z L u^2/L):=by
  rw [(exp_warp lp up).2];unfold radial mode normDensity
  have e:1-gap L u=Z L u^2:=by unfold gap;ring
  rw [e];field_simp [lp.ne',(z_pos L u).ne'] <;>ring
theorem cutoff_norm {L a b:ℝ}(lp:0<L)(ap:0<a)(ab:a≤b)(n:ℕ):
    (∫u in a..b,exp (2*warp L u)*radial n L u^2)=∫v in gap L a..gap L b,normDensity n L v:=by
  have cf:Continuous (normDensity n L):=by unfold normDensity;fun_prop
  have cg:Continuous (fun u=>2*Z L u^2/L):=by unfold Z;fun_prop
  rw [←intervalIntegral.integral_comp_mul_deriv (fun u _=>gap_jet L u) cg.continuousOn cf]
  apply intervalIntegral.integral_congr;intro u hu
  rw [uIcc_of_le ab] at hu
  have au:a≤u:=hu.1
  exact genuine_norm_density lp (lt_of_lt_of_le ap au) n
theorem source_free {L:ℝ}(lp:0<L)(n:ℕ):
    Tendsto (fun u=>radial n L u/(Z L u)^4) atTop (𝓝 ((p n).eval 1)):=by
  have g:Tendsto (gap L) atTop (𝓝 1):=by unfold gap;simpa using tendsto_const_nhds.sub ((z_UV lp).pow 2)
  have c:Continuous (fun v=>(p n).eval v):=by fun_prop
  apply (c.continuousAt.tendsto.comp g).congr'
  filter_upwards with u
  unfold radial mode gap
  simp only [Function.comp_apply]
  field_simp [(z_pos L u).ne'] <;>ring
theorem bounded_IR(L:ℝ)(n:ℕ):
    Tendsto (radial n L) (𝓝[>] 0) (𝓝 1):=by
  have c:Continuous (radial n L):=by unfold radial mode gap Z;fun_prop
  have h:Tendsto (radial n L) (𝓝 0) (𝓝 (radial n L 0)):=c.continuousAt.tendsto
  have e:radial n L 0=1:=by simp [radial,gap,Z,no_IR_trivial]
  rw [e] at h
  exact h.mono_left nhdsWithin_le_nhds
#print axioms actual_radial_equation
#print axioms true_second_deriv
#print axioms cutoff_norm
#print axioms source_free
#print axioms bounded_IR
end AdS5CFT4.Moduli.RGWall.GPPZ.Tensor
