import AdS5CFT4.Perturbative.FluxTubeCollisionEuler
import AdS5CFT4.Perturbative.FluxTubeScalarKernel

/-! Scalar collision separation σ₁−σ₂=(1/2)log(1−e^{−L})<0.
The true incident/reflected plane-wave phases tend to one, and
their deviations times the divergent scale L vanish. Hence using
the Euler finite remainder at the collision preserves its actual
finite part, not merely its leading coefficient. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube.Collision
open Real Filter Set
open scoped Topology

def sep(L:ℝ):ℝ:=log (1-exp (-L))/2
def phase(u L:ℝ):ℂ:=wave (2*u) (sep L)

theorem phase_one(u:ℝ):Tendsto (phase u) atTop (𝓝 1):=by
  have T:Tendsto (fun L:ℝ=>1-exp (-L)) atTop (𝓝 (1-0)):=tendsto_exp_neg_atTop_nhds_zero.const_sub 1
  have U:Tendsto sep atTop (𝓝 0):=by
    have E:=(T.log (by norm_num)).div_const 2
    unfold sep
    simpa using E
  have C:Continuous (wave (2*u)):=by unfold wave;fun_prop
  unfold phase
  simpa [wave,Function.comp_def] using (C.continuousAt (x:=(0:ℝ))).tendsto.comp U

theorem log_deficit_bound {q:ℝ}(Q:0≤q)(H:q≤1/2):|log (1-q)|≤2*q:=by
  have P:0<1-q:=by linarith
  have R:0≤q/(1-q):=div_nonneg Q P.le
  have E:1+q/(1-q)=1/(1-q):=by field_simp [P.ne'];ring
  have T:=log_one_add_le_self (x:=q/(1-q)) (by linarith)
  rw [E,one_div,log_inv] at T
  have L:log (1-q)≤0:=log_nonpos P.le (by linarith)
  rw [abs_of_nonpos L]
  apply T.trans
  rw [div_le_iff₀ P]
  nlinarith [mul_nonneg Q (show 0≤1-2*q by linarith)]

theorem phase_deficit {L:ℝ}(H:1≤L)(u:ℝ):‖phase u L-1‖≤2*|u| *exp (-L):=by
  have Q:exp (-L)≤1/2:=by
    have E:2≤exp L:=by linarith [add_one_le_exp L]
    rw [exp_neg,←one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) E
  have T:=wave_near (2*u) (sep L)
  unfold phase
  apply T.trans
  rw [show 2*u*sep L=u*log (1-exp (-L)) by unfold sep;ring,abs_mul]
  have E:=mul_le_mul_of_nonneg_left (log_deficit_bound (exp_pos _).le Q) (abs_nonneg u)
  nlinarith only [E]

theorem phase_times_log(u:ℝ):
    Tendsto (fun L:ℝ=>(phase u L-1)*(L:ℂ)) atTop (𝓝 0):=by
  have T:=Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have H:Tendsto (fun L:ℝ=>2*|u| *(L*exp (-L))) atTop (𝓝 0):=by
    simpa only [pow_one,mul_zero] using T.const_mul (2*|u|)
  apply squeeze_zero_norm' _ H
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L P
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith :0≤L)]
  nlinarith only [mul_le_mul_of_nonneg_right (phase_deficit P u) (show 0≤L by linarith)]

def wavePart(u:ℝ)(a b:ℂ)(L:ℝ):ℂ:=phase u L*gauss a b L

theorem actual_phase_remainder {a b:ℂ}(A:0<a.re)(B:0<b.re)(u:ℝ):
    Tendsto (fun L:ℝ=>wavePart u a b L-prefactor a b*(L:ℂ)) atTop
      (𝓝 (prefactor a b*finiteRemainder a b)):=by
  have T:=(phase_one u).mul (actual_gauss_remainder A B)
  have U:=(phase_times_log u).const_mul (prefactor a b)
  have E:=T.add U
  simp only [one_mul,mul_zero,add_zero] at E
  apply E.congr'
  filter_upwards with L
  unfold wavePart
  ring

#print axioms phase_times_log
#print axioms actual_phase_remainder
end AdS5CFT4.Perturbative.FluxTube.Collision
