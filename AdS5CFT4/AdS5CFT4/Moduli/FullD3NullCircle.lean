import AdS5CFT4.Moduli.FullD3NullPotential
/-! True affine null circular geodesic at the unique exterior
stationary point. Time and spherical angular momenta are those
of the literal original metric; the radial position variation is
not postulated from an effective potential alone. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.Null
open Real FullBlackD3 Causal

theorem F_differentiable {B C r:ℝ}(Cp:0<C)(rp:0<r):DifferentiableAt ℝ (F B C) r:=by
  have hp:=H_pos Cp rp
  unfold F blackf H
  fun_prop (disch:=first|exact rp.ne'|exact hp.ne'|exact (sqrt_pos.mpr hp).ne'|positivity)
theorem S_differentiable {C r:ℝ}(Cp:0<C)(rp:0<r):DifferentiableAt ℝ (S C) r:=by
  have hp:=H_pos Cp rp
  unfold S H
  fun_prop (disch:=first|exact rp.ne'|exact hp.ne'|positivity)

def radialForce(B C r dt dφ:ℝ):ℝ:=(-deriv (F B C) r*dt^2+deriv (S C) r*dφ^2)/2

theorem actual_circle_force_jet {B C r:ℝ}(Cp:0<C)(rp:0<r)(dt dφ:ℝ):
    HasDerivAt (fun x=>lag B C x dt 0 dφ) (radialForce B C r dt dφ) r:=by
  have A:= (F_differentiable (B:=B) Cp rp).hasDerivAt
  have D:= (S_differentiable Cp rp).hasDerivAt
  unfold lag radialForce
  simpa [zero_div] using ((A.neg.mul_const (dt^2)).fun_add (D.mul_const (dφ^2))).div_const 2

def circleE(B C r J:ℝ):ℝ:=J*sqrt (potential B C r)
def circleT(B C r J:ℝ):ℝ:=circleE B C r J/F B C r
def circleAng(C r J:ℝ):ℝ:=J/S C r

theorem circular_null {B C r:ℝ}(Cp:0<C)(hp:admissible B r)(J:ℝ):
    lag B C r (circleT B C r J) 0 (circleAng C r J)=0:=by
  have fp:=F_pos Cp hp
  have sp:=S_pos Cp hp.1
  unfold lag circleT circleE circleAng
  simp only [div_pow,mul_pow,sq_sqrt (positive_potential Cp hp).le,zero_pow (by decide:2≠0),zero_div,add_zero]
  unfold potential
  field_simp [fp.ne',sp.ne'] <;>ring

theorem circular_force_exact {B C r:ℝ}(Cp:0<C)(hp:admissible B r)(J:ℝ):
    radialForce B C r (circleT B C r J) (circleAng C r J)=
      -J^2*potentialD B C r/(2*F B C r):=by
  have fp:=F_pos Cp hp
  have sp:=S_pos Cp hp.1
  have E:potentialD B C r=(deriv (F B C) r*S C r-F B C r*deriv (S C) r)/(S C r)^2:=by
    exact (potential_deriv Cp hp.1 B).unique
      ((F_differentiable (B:=B) Cp hp.1).hasDerivAt.fun_div (S_differentiable Cp hp.1).hasDerivAt sp.ne')
  rw [E]
  unfold radialForce circleT circleE circleAng
  simp only [div_pow,mul_pow,sq_sqrt (positive_potential Cp hp).le]
  unfold potential
  field_simp [fp.ne',sp.ne'] <;>ring

theorem actual_circular_iff {B C r J:ℝ}(Bp:0≤B)(Cp:0<C)(hp:admissible B r)(Jp:0<J):
    HasDerivAt (fun x=>lag B C x (circleT B C r J) 0 (circleAng C r J)) 0 r↔r=critR B C:=by
  have D:=actual_circle_force_jet (B:=B) Cp hp.1 (circleT B C r J) (circleAng C r J)
  rw [circular_force_exact Cp hp] at D
  have E:= (derivative_sign Bp Cp hp.1).2.1
  constructor
  · intro A
    have Q:=D.unique A
    apply E.mp
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp Q).resolve_right (by positivity [F_pos Cp hp]))).resolve_left
      (neg_ne_zero.mpr (pow_ne_zero _ Jp.ne'))
  · intro H
    rw [E.mpr H] at D
    simpa using D

/-- Actual linear time coordinate and sphere great circle at the
verified stationary radius. The tangent and acceleration are the
literal ambient embedding derivatives from D3NullGreatCircle.
The radial partial Euler equation has zero force, and the cyclic
momenta are constant. -/
theorem physical_circle {B C J:ℝ}(Bp:0≤B)(Cp:0<C)(Jp:0<J)(O:OrthoPair)(t:ℝ):
    let r:=critR B C
    let ω:=circleAng C r J
    0<circleT B C r J ∧ originalPair B C r (circleT B C r J) 0 (circleV O ω t)=0 ∧
    HasDerivAt (fun x=>lag B C x (circleT B C r J) 0 ω) 0 r ∧
    angularEL (sqrt (S C r)) (greatCircle O ω t) (circleA O ω t):=by
  dsimp only
  have hp:admissible B (critR B C):=(critical_admissible Bp Cp).1
  have ωp:0<circleAng C (critR B C) J:=div_pos Jp (S_pos Cp hp.1)
  refine ⟨div_pos (mul_pos Jp (sqrt_pos.mpr (positive_potential Cp hp))) (F_pos Cp hp),?_,
    (actual_circular_iff Bp Cp hp Jp).2 rfl,circle_EL _ _ _ _⟩
  rw [actual_pair Cp hp, circle_speed O ωp,circular_null Cp hp,mul_zero]

#print axioms actual_circle_force_jet
#print axioms circular_force_exact
#print axioms actual_circular_iff
#print axioms physical_circle
end AdS5CFT4.Moduli.FullBlackD3.Null
