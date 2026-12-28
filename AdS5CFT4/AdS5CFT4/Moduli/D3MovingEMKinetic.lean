import AdS5CFT4.Moduli.D3MovingEMCoeff

/-! The scalar and Maxwell derivative Hessians of the original joint
DBI do not mix at quadratic order. A D3 WZ term with constant axion
is topological and is not part of this local principal symbol. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingScalar
open Matrix Real Filter Set
open scoped Topology
open ProbeGrad (Mat Grad)

def jointLag(T H v k ε:ℝ)(Q:Grad)(F:Mat):ℝ:=
    T*(H⁻¹-sqrt (-(ProbeGrad.actualMixedMetric H 1 (perturbed v ε Q) ((k*ε) • F)).det))
def emQuad(T H v k:ℝ)(F:Mat):ℝ:=
    T*k^2/(2*sqrt (slowFactor H v))*(electricSq F-slowFactor H v*magneticSq F)

theorem original_joint_Lag {H:ℝ}(Hp:0<H)(T v k ε:ℝ)(Q:Grad)(F:Mat):
    jointLag T H v k ε Q F=T/H*(1-sqrt (-(jointNorm H v k ε Q F).det)):=by
  rw [jointLag,true_joint_det Hp,sqrt_div' _ (sq_nonneg H),sqrt_sq Hp.le]
  ring

theorem actual_joint_kinetic_coeff {H v:ℝ}(Hp:0<H)(sp:0<slowFactor H v)(T k:ℝ)
    (Q:Grad){F:Mat}(hf:isTwoForm F):
    -T/H*(jointRem H v k 0 Q F/(2*sqrt (slowFactor H v))-
     (-2*H*v*Q 0 0)^2/(8*(sqrt (slowFactor H v))^3))=
      kineticQuad T H v Q+emQuad T H v k F:=by
  rw [actual_joint_quad Hp sp k Q hf,←actual_kinetic_coeff Hp sp T Q]
  unfold emQuad
  field_simp [Hp.ne',(sqrt_pos.mpr sp).ne']
  ring

theorem true_joint_quadratic {H v:ℝ}(Hp:0<H)(sp:0<slowFactor H v)(T k:ℝ)
    (Q:Grad){F:Mat}(hf:isTwoForm F):
    Tendsto (fun ε:ℝ=>(jointLag T H v k ε Q F-jointLag T H v k 0 Q F-
      ε*velocityLinear T H v Q)/ε^2)
      (𝓝[≠]0) (𝓝 (kineticQuad T H v Q+emQuad T H v k F)):=by
  have L:=(actual_sqrt_second sp (-2*H*v*Q 0 0)
    (fun ε=>jointRem H v k ε Q F) (jointRem_cont H v k Q F).continuousAt).const_mul (-T/H)
  rw [actual_joint_kinetic_coeff Hp sp T k Q hf] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hn
  have nz:ε≠0:=hn
  rw [original_joint_Lag Hp,original_joint_Lag Hp,true_joint_expansion sp,true_joint_expansion sp,
    actual_joint_linear sp k Q hf]
  unfold velocityLinear
  simp only [zero_mul,zero_pow (by decide:2≠0),add_zero]
  field_simp [Hp.ne',(sqrt_pos.mpr sp).ne',nz]
  ring

theorem physical_gauge_prefactor {gs α H v:ℝ}(gp:0<gs)(ap:0<α)(sp:0<slowFactor H v)(F:Mat):
    emQuad (Probe4.tension3 gs α) H v (stringScale α) F=
      (electricSq F-slowFactor H v*magneticSq F)/(4*π*gs*sqrt (slowFactor H v)):=by
  unfold emQuad Probe4.tension3 stringScale
  field_simp [gp.ne',ap.ne',pi_ne_zero,(sqrt_pos.mpr sp).ne']
  ring

#print axioms true_joint_quadratic
#print axioms physical_gauge_prefactor
end AdS5CFT4.Moduli.MovingScalar
