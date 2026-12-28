import AdS5CFT4.Moduli.D3MovingScalarCone
import AdS5CFT4.Moduli.CoulombKineticDBIBridge
import AdS5CFT4.Moduli.D3ClusterProbeGeometry

/-! The local moving probe Hessian reduces in its rest limit to the
independently obtained Cartan kinetic action. Bind actual positive
multicentre warp, not an arbitrarily stipulated effective metric. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingScalar
open Matrix Filter Set Finset Real
open scoped Topology BigOperators
open ProbeGrad (Grad gradGram)

theorem rest_kinetic(T H:ℝ)(Q:Grad):
    kineticQuad T H 0 Q=T/2*(timeSq Q-spaceSq Q):=by
  unfold kineticQuad slowFactor
  norm_num
  rw [time_split,space_split]
  ring

theorem genuine_rest_limit(T H:ℝ)(Q:Grad):
    Tendsto (fun v=>kineticQuad T H v Q) (𝓝 0) (𝓝 (T/2*(timeSq Q-spaceSq Q))):=by
  have C:ContinuousAt (fun v=>sqrt (slowFactor H v)) 0:=by unfold slowFactor;fun_prop
  have C0:sqrt (slowFactor H 0)≠0:=by simp [slowFactor]
  have S:ContinuousAt (fun v=>slowFactor H v) 0:=by unfold slowFactor;fun_prop
  have K:ContinuousAt (fun v=>kineticQuad T H v Q) 0:=by
    unfold kineticQuad
    have A:ContinuousAt (fun v=>T/(2*(sqrt (slowFactor H v))^3)) 0:=
      continuousAt_const.div ((C.pow 3).const_mul 2) (mul_ne_zero (show (2:ℝ)≠0 by norm_num) (pow_ne_zero 3 C0))
    have B:ContinuousAt (fun v=>T/(2*sqrt (slowFactor H v))) 0:=
      continuousAt_const.div (C.const_mul 2) (mul_ne_zero (show (2:ℝ)≠0 by norm_num) C0)
    exact (A.mul ((S.mul_const (spaceAlong Q)).const_sub ((Q 0 0)^2))).add
      (B.mul ((S.mul_const (spaceOrth Q)).const_sub (timeOrth Q)))
  simpa only [rest_kinetic] using K.tendsto

theorem actual_rotated_gram(Q:Grad)(O:Matrix (Fin 6) (Fin 6) ℝ)(ho:O*Oᵀ=1):
    gradGram (Q*O)=gradGram Q:=by
  unfold gradGram
  rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc O Oᵀ Qᵀ,ho,Matrix.one_mul]

theorem actual_rotated_induced(H s:ℝ)(Q:Grad)(O:Matrix (Fin 6) (Fin 6) ℝ)(ho:O*Oᵀ=1):
    ProbeGrad.actualMetric H s (Q*O)=ProbeGrad.actualMetric H s Q:=by
  unfold ProbeGrad.actualMetric
  rw [actual_rotated_gram Q O ho]

theorem actual_rest_Cartan {gs α g H:ℝ}(gp:0<gs)(ap:0<α)
    (coupling:g^2=2*π*gs)(N:ℕ)(v:RealSix):
    kineticQuad (Probe4.tension3 gs α) H 0 (stringScale α • CoulombKinetic.timeGradient v)=
      CoulombKinetic.flatEnergy g (CoulombKinetic.oneMoving N v):=by
  rw [rest_kinetic,CoulombKinetic.flatEnergy,CoulombKinetic.moving_numerator]
  have J(i:Fin 4)(I:Fin 6):(stringScale α • CoulombKinetic.timeGradient v) i I=
    if i=0 then stringScale α*v I else 0:=by
    rw [Matrix.smul_apply,smul_eq_mul]
    change stringScale α*(if i=0 then v I else 0)=_
    split_ifs <;>simp
  unfold timeSq spaceSq massSq
  simp_rw [J]
  norm_num
  have C:=CoulombR.tension_scalar_coefficient gp ap coupling
  have E:∀I:Fin 6,(stringScale α*v I)^2=stringScale α^2*(v I)^2:=by intro I;ring
  simp_rw [E]
  rw [←mul_sum]
  calc
    _=Probe4.tension3 gs α*stringScale α^2*(∑I:Fin 6,(v I)^2)/2:=by ring
    _=_:=by rw [C];ring

theorem actual_multicentre_scalar_cone {K:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)
    (m:Fin K→ℕ)(X:Fin K→RealSix)(Y:RealSix)(reg:∀i,Y≠X i)
    {v:ℝ}(sp:0<slowFactor (Multi.probeH gs α m X Y) v)
    (Q:Grad)(ω:ℝ)(k:Fin 3→ℝ)(A:Fin 6→ℝ)(hn:A≠0):
    let H:=Multi.probeH gs α m X Y
    let T:=Probe4.tension3 gs α
    Tendsto (fun ε:ℝ=>(physicalLag T H v ε Q-physicalLag T H v 0 Q-ε*velocityLinear T H v Q)/ε^2)
      (𝓝[≠]0) (𝓝 (kineticQuad T H v Q)) ∧
    (kineticQuad T H v (planeGradient ω k A)=0 ↔ω^2=slowFactor H v*spatialMomentum k):=by
  exact ⟨true_scalar_quadratic (Multi.probeH_pos gp m X Y) sp _ _,
    common_actual_scalar_cone (by unfold Probe4.tension3;positivity) sp ω k A hn⟩

#print axioms genuine_rest_limit
#print axioms actual_rotated_induced
#print axioms actual_rest_Cartan
#print axioms actual_multicentre_scalar_cone
end AdS5CFT4.Moduli.MovingScalar
