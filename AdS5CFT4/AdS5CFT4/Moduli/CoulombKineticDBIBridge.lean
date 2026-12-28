import AdS5CFT4.Moduli.CoulombKineticMinimum
import AdS5CFT4.Moduli.CoulombRProbe
/-! Independent kinetic dictionary after eliminating the actual
color connection. A single moving separated brane, arbitrary
real six-velocity and N static colors, has precisely this reduced
kinetic term in the original D3 DBI+WZ action at any regular
positive warp value. This is a probe limit, not the full action
of mutually moving backreacted sources. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombKinetic
open Matrix Filter Set Finset ProbeGrad
open CoulombDilaton (η sign)
open scoped Matrix BigOperators Topology

def timeGradient(v:RealSix):Grad:=fun μ I=>if μ=0 then v I else 0
def oneMoving(N:ℕ)(v:RealSix):Positions (N+1):=Fin.cases v (fun _=>0)

theorem time_trace(v:RealSix):(gradMixed (timeGradient v)).trace= -massSq v:=by
  unfold gradMixed gradGram η Matrix.trace
  have E(μ:Fin 4):((diagonal sign)*(timeGradient v*(timeGradient v)ᵀ)) μ μ=
      if μ=0 then -massSq v else 0:=by
    rw [Matrix.diagonal_mul,Matrix.mul_apply]
    by_cases h:μ=0
    · subst μ;simp [timeGradient,sign,massSq,pow_two]
    · simp [timeGradient,sign,h]
  simp [E]

theorem moving_numerator(N:ℕ)(v:RealSix):flatNumerator (oneMoving N v)=massSq v:=by
  simp [flatNumerator,oneMoving,Fin.sum_univ_succ,massSq]

theorem exact_probe_dictionary {gs α H g:ℝ}(gp:0<gs)(ap:0<α)(Hp:0<H)
    (coupling:g^2=2*Real.pi*gs)(N:ℕ)(v:RealSix):
    Tendsto (fun s:ℝ=>gradLagrangian (Probe4.tension3 gs α) H s (stringScale α • timeGradient v)/s^2)
      (𝓝[≠]0) (𝓝 (flatEnergy g (oneMoving N v))) :=by
  have L:=CoulombR.original_quadratic_limit Hp (Probe4.tension3 gs α)
    (stringScale α • timeGradient v)
  rw [gradMixed_scale,Matrix.trace_smul,smul_eq_mul,time_trace] at L
  have C:=CoulombR.tension_scalar_coefficient gp ap coupling
  have E:-(Probe4.tension3 gs α)*(stringScale α^2*(-massSq v))/2=
      flatEnergy g (oneMoving N v):=by
    rw [flatEnergy,moving_numerator]
    calc
      _=Probe4.tension3 gs α*stringScale α^2*massSq v/2:=by ring
      _=_:=by rw [C];ring
  rw [E] at L
  exact L

theorem probe_equals_actual_minimum {gs α H g:ℝ}(gp:0<gs)(ap:0<α)(Hp:0<H)
    (coupling:g^2=2*Real.pi*gs)(N:ℕ)(v:RealSix)(x:Positions (N+1))
    {K A:Color (N+1)}(hG:gauss x (oneMoving N v) K A=0):
    Tendsto (fun s:ℝ=>gradLagrangian (Probe4.tension3 gs α) H s (stringScale α • timeGradient v)/s^2)
      (𝓝[≠]0) (𝓝 (energy g x (oneMoving N v) K A)):=by
  have hg:g≠0:=by
    intro e
    rw [e] at coupling
    have H:0<2*Real.pi*gs:=by positivity
    norm_num at coupling
    linarith
  rw [(energy_equal_iff_gauss hg x (oneMoving N v) K A).mpr hG]
  exact exact_probe_dictionary gp ap Hp coupling N v

#print axioms exact_probe_dictionary
#print axioms probe_equals_actual_minimum
end AdS5CFT4.Moduli.CoulombKinetic
