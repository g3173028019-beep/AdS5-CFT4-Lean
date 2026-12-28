import AdS5CFT4.Moduli.SO5D3ProbeJet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
namespace AdS5CFT4.Moduli.SO5Bounce
open Real Matrix Set MeasureTheory
open AdS5CFT4.Moduli.SO5D3Probe (Delta c critical_c)
open scoped Matrix BigOperators
-- Orthogonal unit S4 chart: original external warp √Δ on Euclidean AdS5.
def sphericalGram (δ l r:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=diagonal (fun _=>sqrt δ*l^2*sinh r^2)
theorem actual_area_density {δ:ℝ}(dp:0<δ)(l r:ℝ):
 sqrt (sphericalGram δ l r).det=δ*l^4*sinh r^4:=by
 unfold sphericalGram
 rw [Matrix.det_diagonal]
 simp only [Finset.prod_const,Fintype.card_fin,Finset.card_univ]
 have E:(sqrt δ*l^2*sinh r^2)^2=δ*l^4*sinh r^4:=by rw [mul_pow,mul_pow,sq_sqrt dp.le];ring
 rw [show (sqrt δ*l^2*sinh r^2)^4=((sqrt δ*l^2*sinh r^2)^2)^2 by ring,E,sqrt_sq (by positivity)]
-- Actual radial flux integral of F5=f vol_AdS5, with c=f*l/4 and
-- positive D3 orientation fixed by the historical round no-force.
def capPrim(r:ℝ):ℝ:=(sinh r*cosh r*(2*sinh r^2-3)+3*r)/8
theorem actual_cap_jet(r:ℝ):HasDerivAt capPrim (sinh r^4) r:=by
 have s:=Real.hasDerivAt_sinh r
 have c:=Real.hasDerivAt_cosh r
 have H:=((((s.mul c).mul (((s.pow 2).const_mul 2).sub_const 3)).add ((hasDerivAt_id r).const_mul 3)).div_const 8)
 apply H.congr_deriv
 have E:cosh r^2=1+sinh r^2:=by linarith [Real.cosh_sq_sub_sinh_sq r]
 simp only [Pi.pow_apply,Pi.mul_apply]
 linear_combination ((6*sinh r^2-3)/8)*E
lemma actual_cap_zero:capPrim 0=0:=by simp [capPrim]
theorem actual_cap_measured(r:ℝ):(∫s in (0:ℝ)..r,sinh s^4)=capPrim r:=by
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>actual_cap_jet s) ((Real.continuous_sinh.pow 4).intervalIntegrable ..),actual_cap_zero,sub_zero]

def physicalAction(T Ω δ charge l r:ℝ):ℝ:=T*Ω*(sqrt (sphericalGram δ l r).det-4*charge*l^4*(∫s in (0:ℝ)..r,sinh s^4))
def action(q r:ℝ):ℝ:=sinh r^4-4*q*capPrim r
def actionD(q r:ℝ):ℝ:=4*sinh r^3*(cosh r-q*sinh r)
def actionDD(q r:ℝ):ℝ:=12*sinh r^2*cosh r*(cosh r-q*sinh r)+4*sinh r^3*(sinh r-q*cosh r)
theorem actual_spherical_action {δ:ℝ}(dp:0<δ)(T Ω charge l r:ℝ):
 physicalAction T Ω δ charge l r=T*Ω*δ*l^4*action (charge/δ) r:=by
 rw [physicalAction,actual_area_density dp,actual_cap_measured]
 unfold action
 field_simp [dp.ne'] <;>ring
lemma actual_action_jet(q r:ℝ):HasDerivAt (action q) (actionD q r) r:=by
 apply (((Real.hasDerivAt_sinh r).pow 4).sub ((actual_cap_jet r).const_mul (4*q))).congr_deriv
 unfold actionD;ring
lemma actual_second_jet(q r:ℝ):HasDerivAt (actionD q) (actionDD q r) r:=by
 have s:=Real.hasDerivAt_sinh r
 have c:=Real.hasDerivAt_cosh r
 apply ((((s.pow 3).const_mul 4).mul (c.sub (s.const_mul q)))).congr_deriv
 unfold actionDD; simp only [Pi.pow_apply,Pi.sub_apply]; ring

def q0:ℝ:=sqrt (3/2)
def r0:ℝ:=log (sqrt 3+sqrt 2)
lemma q0_pos:0<q0:=by unfold q0;positivity
lemma q0_sq:q0^2=3/2:=by unfold q0;rw [sq_sqrt (by norm_num:0≤(3/2:ℝ))]
lemma q_mul:q0*sqrt 2=sqrt 3:=by unfold q0;rw [←sqrt_mul (by norm_num:0≤(3/2:ℝ))];norm_num
lemma r0_values:sinh r0=sqrt 2 ∧ cosh r0=sqrt 3:=by
 have P:0<sqrt 3+sqrt 2:=by positivity
 have I:(sqrt 3+sqrt 2)⁻¹=sqrt 3-sqrt 2:=by
  field_simp [P.ne']
  nlinarith [sq_sqrt (by norm_num:0≤(3:ℝ)),sq_sqrt (by norm_num:0≤(2:ℝ))]
 unfold r0
 rw [Real.sinh_eq,Real.cosh_eq,Real.exp_log P,Real.exp_neg,Real.exp_log P,I]
 constructor <;>ring
lemma r0_pos:0<r0:=by
 apply Real.sinh_pos_iff.mp
 rw [r0_values.1];positivity
lemma equator_q {a L l:ℝ}(ap:0<a)(Lp:0<L)(lp:0<l)(rad:l^2=2*L^2/(3*a^2)):
 c a L l/Delta a (π/2)=q0:=by
 rw [critical_c ap Lp lp rad]
 simp [Delta,Real.cos_pi_div_two,q0,ap.ne']
theorem unique_radial_stationary {r:ℝ}(rp:0<r):actionD q0 r=0↔r=r0:=by
 have S:=Real.sinh_pos_iff.mpr rp
 constructor
 · intro H
   unfold actionD at H
   have E:cosh r=q0*sinh r:=sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (by positivity))
   have B:=Real.cosh_sq_sub_sinh_sq r
   rw [E,mul_pow,q0_sq] at B
   have Q:sinh r^2=2:=by linarith
   have K:sinh r=sqrt 2:=(sq_eq_sq₀ S.le (sqrt_nonneg _)).mp (by rw [Q,sq_sqrt (by norm_num:0≤(2:ℝ))])
   exact (Real.sinh_injective (K.trans r0_values.1.symm))
 · rintro rfl
   simp [actionD,r0_values.1,r0_values.2,q_mul]
theorem radial_negative:actionDD q0 r0= -8:=by
 rw [actionDD,r0_values.1,r0_values.2,←q_mul,sub_self,mul_zero,zero_add]
 calc _=4*(sqrt 2)^4*(1-q0^2):=by ring
  _=_:=by rw [show (sqrt 2)^4=((sqrt 2)^2)^2 by ring,sq_sqrt (by norm_num:0≤(2:ℝ)),q0_sq];norm_num
lemma rising_before {r:ℝ}(rp:0<r)(rb:r<r0):0<actionD q0 r:=by
 have S:=Real.sinh_pos_iff.mpr rp
 have H:sinh r<sqrt 2:=by rw [←r0_values.1];exact Real.sinh_lt_sinh.mpr rb
 have Q:sinh r^2<2:=by rw [←sq_sqrt (by norm_num:0≤(2:ℝ))];exact (sq_lt_sq₀ S.le (sqrt_nonneg _)).mpr H
 have B:(q0*sinh r)^2<cosh r^2:=by rw [mul_pow,q0_sq];nlinarith [Real.cosh_sq_sub_sinh_sq r]
 have G:q0*sinh r<cosh r:=(sq_lt_sq₀ (mul_nonneg q0_pos.le S.le) (Real.cosh_pos _).le).mp B
 unfold actionD
 exact mul_pos (by positivity) (sub_pos.mpr G)
theorem physical_barrier_positive:0<action q0 r0:=by
 have C:Continuous (action q0):=by unfold action capPrim;fun_prop
 have H:StrictMonoOn (action q0) (Icc 0 r0):=by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) C.continuousOn
  intro r hr
  rw [interior_Icc] at hr
  rw [(actual_action_jet q0 r).deriv]
  exact rising_before hr.1 hr.2
 have E:=H (show (0:ℝ)∈Icc 0 r0 from ⟨le_rfl,r0_pos.le⟩) (show r0∈Icc 0 r0 from ⟨r0_pos.le,le_rfl⟩) r0_pos
 simpa [action,actual_cap_zero] using E

theorem actual_bounce_number:action q0 r0=5/2-3*q0*r0/2:=by
 unfold action capPrim
 rw [r0_values.1,r0_values.2,←q_mul]
 calc _=(sqrt 2)^4-(q0^2*(sqrt 2)^2*(2*(sqrt 2)^2-3)+3*q0*r0)/2:=by ring
  _=_:=by rw [show (sqrt 2)^4=((sqrt 2)^2)^2 by ring,sq_sqrt (by norm_num:0≤(2:ℝ)),q0_sq];ring
#print axioms actual_area_density
#print axioms actual_cap_measured
#print axioms actual_spherical_action
#print axioms unique_radial_stationary
#print axioms radial_negative
#print axioms physical_barrier_positive
#print axioms actual_bounce_number
end AdS5CFT4.Moduli.SO5Bounce
