import AdS5CFT4.Moduli.RGGPPZPotential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! The actual single-active-scalar GPPZ branch on u>0, with
the singular locus at u=0, UV at +∞. Here z=exp(-u/L) is the
physical radial scale; the warp/field are explicit functions,
not an assumed first-order solution or an arbitrary c-profile. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.GPPZ
open Real Filter Set
open scoped Topology
def Z(L u:ℝ):ℝ:=exp (-u/L)
def gap(L u:ℝ):ℝ:=1-Z L u^2
def phi0(z:ℝ):ℝ:=sqrt 3*log ((1+z)/(1-z))
def phi(L u:ℝ):ℝ:=phi0 (Z L u)
def warp(L u:ℝ):ℝ:=u/L+log (gap L u)/2
def D(L u:ℝ):ℝ:=1/(L*gap L u)
def DD(L u:ℝ):ℝ:= -2*Z L u^2/(L^2*gap L u^2)
def P(L u:ℝ):ℝ:= -2*sqrt 3*Z L u/(L*gap L u)
def PP(L u:ℝ):ℝ:=2*sqrt 3*Z L u*(1+Z L u^2)/(L^2*gap L u^2)
theorem z_pos(L u:ℝ):0<Z L u:=exp_pos _
theorem z_lt {L u:ℝ}(lp:0<L)(up:0<u):Z L u<1:=by
  unfold Z;rw [←exp_zero,exp_lt_exp];exact div_neg_of_neg_of_pos (by linarith) lp
theorem gap_pos {L u:ℝ}(lp:0<L)(up:0<u):0<gap L u:=by unfold gap;nlinarith [z_pos L u,z_lt lp up]
theorem z_jet(L u:ℝ):HasDerivAt (Z L) (-Z L u/L) u:=by
  apply (((hasDerivAt_id u).neg.div_const L).exp).congr_deriv
  unfold Z;simp only [Pi.neg_apply,id_eq];ring
theorem gap_jet(L u:ℝ):HasDerivAt (gap L) (2*Z L u^2/L) u:=by
  apply (((z_jet L u).pow 2).const_sub 1).congr_deriv;ring
theorem phi0_jet {z:ℝ}(zp:-1<z)(zl:z<1):HasDerivAt phi0 (2*sqrt 3/(1-z^2)) z:=by
  have a:0<1+z:=by linarith
  have b:0<1-z:=by linarith
  have c:0<(1+z)/(1-z):=by positivity
  have Q:=((hasDerivAt_id z).const_add 1).div ((hasDerivAt_id z).const_sub 1) b.ne'
  apply ((Q.log c.ne').const_mul (sqrt 3)).congr_deriv
  have d:0<1-z^2:=by nlinarith
  simp only [Pi.div_apply,id_eq];field_simp [a.ne',b.ne',d.ne'] <;>ring
theorem phi_jet {L u:ℝ}(lp:0<L)(up:0<u):HasDerivAt (phi L) (P L u) u:=by
  apply ((phi0_jet (show -1<Z L u by linarith [z_pos L u]) (z_lt lp up)).comp u (z_jet L u)).congr_deriv
  change (2*sqrt 3/gap L u)*(-Z L u/L)=P L u
  unfold P;ring
theorem warp_jet {L u:ℝ}(lp:0<L)(up:0<u):HasDerivAt (warp L) (D L u) u:=by
  apply (((hasDerivAt_id u).div_const L).add (((gap_jet L u).log (gap_pos lp up).ne').div_const 2)).congr_deriv
  unfold D;field_simp [lp.ne',(gap_pos lp up).ne'];unfold gap;ring
theorem D_jet {L u:ℝ}(lp:0<L)(up:0<u):HasDerivAt (D L) (DD L u) u:=by
  apply ((hasDerivAt_const u (1:ℝ)).div ((gap_jet L u).const_mul L) (mul_ne_zero lp.ne' (gap_pos lp up).ne')).congr_deriv
  unfold DD;field_simp [lp.ne',(gap_pos lp up).ne'] <;>ring
theorem P_jet {L u:ℝ}(lp:0<L)(up:0<u):HasDerivAt (P L) (PP L u) u:=by
  apply (((z_jet L u).const_mul (-2*sqrt 3)).div ((gap_jet L u).const_mul L) (mul_ne_zero lp.ne' (gap_pos lp up).ne')).congr_deriv
  unfold PP;field_simp [lp.ne',(gap_pos lp up).ne'];unfold gap;ring
theorem actual_cosh_sinh {L u:ℝ}(lp:0<L)(up:0<u):
    cosh (phi L u/sqrt 3)=(1+Z L u^2)/gap L u ∧
    sinh (phi L u/sqrt 3)=2*Z L u/gap L u:=by
  have s:0<sqrt (3:ℝ):=by positivity
  have b:0<1-Z L u:=by linarith [z_lt lp up]
  have a:0<1+Z L u:=by linarith [z_pos L u]
  have c:0<(1+Z L u)/(1-Z L u):=by positivity
  have v:phi L u/sqrt 3=log ((1+Z L u)/(1-Z L u)):=by unfold phi phi0;field_simp [s.ne']
  rw [v,cosh_eq,sinh_eq,exp_neg,exp_log c]
  constructor <;>field_simp [b.ne',a.ne',(gap_pos lp up).ne'] <;>unfold gap <;>ring
theorem flow_BPS {L u:ℝ}(lp:0<L)(up:0<u):
    D L u= -U L (phi L u)/6 ∧ P L u=U1 L (phi L u) ∧ DD L u= -(P L u)^2/6 ∧
    PP L u=U2 L (phi L u)*P L u:=by
  have h:=actual_cosh_sinh lp up
  have sq:(sqrt (3:ℝ))^2=3:=by norm_num
  unfold U U1 U2;rw [h.1,h.2]
  unfold D P DD PP
  refine ⟨?_,?_,?_,?_⟩
  · field_simp [lp.ne',(gap_pos lp up).ne'];unfold gap;ring
  · ring
  · field_simp [lp.ne',(gap_pos lp up).ne'];ring_nf;rw [sq];ring
  · field_simp [lp.ne',(gap_pos lp up).ne'] <;>ring
theorem actual_flow {L u:ℝ}(lp:0<L)(up:0<u):
    satisfies (warp L) u (V L (phi L u)) (![P L u]:Fin 1→ℝ) ∧
      scalarDivergence (warp L) (P L) u=V1 L (phi L u):=by
  have h:∀ᶠ t in 𝓝 u,HasDerivAt (warp L) (D L t) t:=(eventually_gt_nhds up).mono (fun t ht=>warp_jet lp ht)
  have e:=flow_BPS lp up
  constructor
  · exact (true_reduced_equations _ h (warp_jet lp up) (D_jet lp up)).mpr (superpotential_Einstein lp _ _ _ _ e.1 e.2.1 e.2.2.1)
  · rw [measured_scalar_operator (warp_jet lp up) (P_jet lp up)]
    exact superpotential_scalar lp _ _ _ _ e.1 e.2.1 e.2.2.2
theorem actual_cfun {L u:ℝ}(lp:0<L)(up:0<u)(G:ℝ):
    cfun G (D L u)=π*L^3/(8*G)*(gap L u)^3:=by
  unfold cfun D
  simp [div_eq_mul_inv,mul_inv_rev,inv_pow];ring_nf;simp only [inv_inv] <;>ring
theorem z_UV {L:ℝ}(lp:0<L):Tendsto (Z L) atTop (𝓝 0):=by
  have h:Tendsto (fun u:ℝ=> -u/L) atTop atBot:=(tendsto_div_const_atBot_of_pos lp).mpr tendsto_neg_atTop_atBot
  exact tendsto_exp_atBot.comp h
theorem c_UV {L:ℝ}(lp:0<L)(G:ℝ):
    Tendsto (fun u=>cfun G (D L u)) atTop (𝓝 (π*L^3/(8*G))):=by
  have g:Tendsto (gap L) atTop (𝓝 1):=by
    unfold gap;simpa using tendsto_const_nhds.sub ((z_UV lp).pow 2)
  have h:=(g.pow 3).const_mul (π*L^3/(8*G))
  simp only [one_pow,mul_one] at h
  apply h.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with u up
  exact (actual_cfun lp up G).symm
theorem c_IR {L:ℝ}(lp:0<L)(G:ℝ):
    Tendsto (fun u=>cfun G (D L u)) (𝓝[>] 0) (𝓝 0):=by
  have g:Continuous (gap L):=by unfold gap Z;fun_prop
  have h:Tendsto (fun u=>π*L^3/(8*G)*(gap L u)^3) (𝓝[>] (0:ℝ)) (𝓝 (π*L^3/(8*G)*(gap L 0)^3)):=
    (((g.pow 3).const_mul (π*L^3/(8*G))).continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  simp [gap,Z] at h
  apply h.congr';filter_upwards [self_mem_nhdsWithin] with u (up:0<u)
  exact (actual_cfun lp up G).symm
theorem UV_source {L:ℝ}(lp:0<L):
    Tendsto (fun u=>phi L u/Z L u) atTop (𝓝 (2*sqrt 3)):=by
  have h:=phi0_jet (z:=(0:ℝ)) (by norm_num) (by norm_num)
  have h0:HasDerivAt phi0 (2*sqrt 3) 0:=by simpa using h
  have s:Tendsto (fun z=>phi0 z/z) (𝓝[≠] (0:ℝ)) (𝓝 (2*sqrt 3)):=by
    rw [←show slope phi0 0=fun z=>phi0 z/z from by funext z;rw [slope_def_field];simp [phi0]]
    exact h0.tendsto_slope
  have z:=tendsto_nhdsWithin_iff.mpr ⟨z_UV lp,Eventually.of_forall (fun u=>show Z L u∈({0}ᶜ:Set ℝ) from (z_pos L u).ne')⟩
  exact s.comp z
#print axioms actual_flow
#print axioms actual_cfun
#print axioms c_UV
#print axioms c_IR
#print axioms UV_source
end AdS5CFT4.Moduli.RGWall.GPPZ
