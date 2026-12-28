import AdS5CFT4.Moduli.CoulombRSource
import AdS5CFT4.Moduli.D3ClusterGradientDictionary

/-! Independent angular kinetic normalization from the true D3 DBI+WZ
rank-six scalar gradient metric. Coupling convention of the finite
matrix kinetic trace is 1/(2g²) and g²=2π g_s; equivalently the common
fundamental-generator convention gYM²=4πg_s uses twice that matrix
trace coefficient. This is the fixed-source single-probe action
at regular position; finite-rank stack recoil and exact quantum
protection are not assumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombR
open Matrix Filter Set Finset
open scoped BigOperators Topology
open ProbeGrad
open CoulombDilaton (minkNorm sign η)

def rotateGradient (A:RGen)(v:Fin 6→ℝ)(d:V):Grad:=
  fun μ I=>d μ*(A.mulVec v I)

theorem rotate_trace (A:RGen)(v:Fin 6→ℝ)(d:V):
    (gradMixed (rotateGradient A v d)).trace=
      minkNorm d*∑I,(A.mulVec v I)^2:=by
  unfold gradMixed gradGram η
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,rotateGradient,minkNorm]
  rw [sum_mul]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro I _
  ring

theorem original_quadratic_limit {H:ℝ}(Hp:0<H)(T:ℝ)(p:Grad):
    Tendsto (fun s:ℝ=>gradLagrangian T H s p/s^2) (𝓝[≠]0)
      (𝓝 (-T*(gradMixed p).trace/2)):=by
  have Q:=arbitrary_gradient_quartic Hp T p
  have C:Continuous (fun s:ℝ=>s^2):=continuous_id.pow 2
  have P:Tendsto (fun s:ℝ=>s^2) (𝓝[≠]0) (𝓝 0):=by
    simpa using (C.continuousAt (x:=0)).continuousWithinAt.tendsto
  have L:= (Q.mul P).sub_const (T*(gradMixed p).trace/2)
  have E:T*H*quarticInvariant p/8*0-T*(gradMixed p).trace/2= -T*(gradMixed p).trace/2:=by ring
  rw [E] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have sn:s≠0:=hs
  field_simp [sn] <;>ring

theorem tension_scalar_coefficient {gs α g:ℝ}(gp:0<gs)(ap:0<α)
    (h:g^2=2*Real.pi*gs):
    Probe4.tension3 gs α*(stringScale α)^2=1/g^2:=by
  unfold Probe4.tension3 stringScale
  rw [h]
  field_simp [gp.ne',ap.ne',Real.pi_ne_zero] <;>ring

theorem single_probe_inertia (g:ℝ)(A:RGen)(v:Fin 6→ℝ):
    inertia g (fun _ : Fin 1=>v) A A=(∑I,(A.mulVec v I)^2)/g^2:=by
  unfold inertia contraction action
  simp [Fin.sum_univ_one,pow_two]

theorem angular_DBI_matches_inertia {gs α H g:ℝ}(gp:0<gs)(ap:0<α)(Hp:0<H)
    (h:g^2=2*Real.pi*gs)(A:RGen)(v:Fin 6→ℝ)(d:V):
    Tendsto (fun s:ℝ=>gradLagrangian (Probe4.tension3 gs α) H s
      (stringScale α • rotateGradient A v d)/s^2) (𝓝[≠]0)
      (𝓝 (-inertia g (fun _ : Fin 1=>v) A A*minkNorm d/2)):=by
  have L:=original_quadratic_limit Hp (Probe4.tension3 gs α)
    (stringScale α • rotateGradient A v d)
  rw [gradMixed_scale,Matrix.trace_smul,smul_eq_mul,rotate_trace] at L
  rw [single_probe_inertia]
  convert L using 2
  have c:=tension_scalar_coefficient gp ap h
  rw [show -(Probe4.tension3 gs α)*(stringScale α^2*(minkNorm d*∑I,(A.mulVec v I)^2))/2=
    -(Probe4.tension3 gs α*(stringScale α)^2)*minkNorm d*(∑I,(A.mulVec v I)^2)/2 by ring,c]
  ring

#print axioms original_quadratic_limit
#print axioms angular_DBI_matches_inertia
end AdS5CFT4.Moduli.CoulombR
