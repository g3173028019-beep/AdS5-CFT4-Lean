import AdS5CFT4.Moduli.D3ShellNoiseAngularPowers
/-! Exact second angular moment of the original six-dimensional
harmonic D3 unit-shell exterior kernel. The physical S5 polar
measure is sin⁴ θ; the squared Green function gives power four. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.Shell.Noise
open Real Set MeasureTheory Filter LLM
open scoped Interval Topology

def squareKernel(t θ:ℝ):ℝ:=sin θ^4/(1-2*t*cos θ+t^2)^4
def second(t:ℝ):ℝ:=(3-t^2)/(3*(1-t^2)^3)

theorem den_positive {t:ℝ}(tp:0≤t)(tl:t<1)(θ:ℝ):0<1-2*t*cos θ+t^2:=by
  nlinarith [mul_nonneg tp (sub_nonneg.mpr (cos_le_one θ)),
    sq_pos_of_pos (sub_pos.mpr tl)]

theorem square_cont {t:ℝ}(tp:0≤t)(tl:t<1):Continuous (squareKernel t):=by
  unfold squareKernel
  exact (continuous_sin.pow 4).div (by fun_prop) (fun θ=>pow_ne_zero _ (den_positive tp tl θ).ne')

theorem square_poly {a b d:ℝ}(bp:0<b)(ab:b<a)(sq:d^2=a^2-b^2)(θ:ℝ):
    b^4*(sin θ^4/(denAngle a b θ)^4)=
      1-4*a*(denAngle a b θ)⁻¹+(4*a^2+2*d^2)*(denAngle a b θ)⁻¹^2-
      4*a*d^2*(denAngle a b θ)⁻¹^3+d^4*(denAngle a b θ)⁻¹^4:=by
  let D:=denAngle a b θ
  have P:0<D:=angle_positive bp.le ab θ
  change b^4*(sin θ^4/D^4)=1-4*a*D⁻¹+(4*a^2+2*d^2)*D⁻¹^2-4*a*d^2*D⁻¹^3+d^4*D⁻¹^4
  have E:b^2*sin θ^2= -d^2+2*a*D-D^2:=by
    unfold D denAngle
    nlinarith only [sq,congrArg (fun z:ℝ=>b^2*z) (sin_sq_add_cos_sq θ)]
  have F:b^4*sin θ^4=(-d^2+2*a*D-D^2)^2:=by rw [←E];ring
  rw [show b^4*(sin θ^4/D^4)=b^4*sin θ^4/D^4 by ring,F]
  field_simp [P.ne']
  ring

private theorem symmetric_half(f:ℝ→ℝ)(C:Continuous f)(sym:∀θ,f (2*π-θ)=f θ):
    (∫θ in (0:ℝ)..2*π,f θ)=2*(∫θ in (0:ℝ)..π,f θ):=by
  have H:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=π) f (2*π)
  simp only [sym,sub_zero,show 2*π-π=π by ring] at H
  have E:=intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable (μ:=volume) 0 π) (C.intervalIntegrable (μ:=volume) π (2*π))
  linarith only [H,E]

theorem full_circle_square {t:ℝ}(tp:0≤t)(tl:t<1):
    (∫θ in (0:ℝ)..2*π,squareKernel t θ)=(3*π/4)*second t:=by
  by_cases tz:t=0
  · subst t
    have E:=symmetric_half (fun θ=>sin θ^4) (show Continuous (fun θ:ℝ=>sin θ^4) by fun_prop)
      (by intro θ;rw [sin_sub];simp;ring)
    simp [squareKernel,second,E,angular_mass]
    ring
  let a:=1+t^2
  let b:=2*t
  let d:=1-t^2
  have bp:0<b:=by unfold b;exact mul_pos zero_lt_two (lt_of_le_of_ne tp (Ne.symm tz))
  have ab:b<a:=by unfold a b;nlinarith [sq_pos_of_pos (sub_pos.mpr tl)]
  have dp:0<d:=by unfold d;nlinarith [mul_pos (sub_pos.mpr tl) (by linarith:0<1+t)]
  have sq:d^2=a^2-b^2:=by unfold a b d;ring
  let f(k:ℕ):ℝ→ℝ:=fun θ=>(denAngle a b θ)⁻¹^k
  have F(k:ℕ):Continuous (f k):=angular_cont bp.le ab k
  have E:b^4*(∫θ in (0:ℝ)..2*π,squareKernel t θ)=
      ∫θ in (0:ℝ)..2*π,1-4*a*f 1 θ+(4*a^2+2*d^2)*f 2 θ-4*a*d^2*f 3 θ+d^4*f 4 θ:=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    have H:=square_poly bp ab sq θ
    unfold f
    simp only [squareKernel]
    rw [show 1-2*t*cos θ+t^2=1+t^2-2*t*cos θ by ring]
    simpa [a,b,denAngle,d] using H
  have g₁:= (F 1).const_mul (4*a)
  have g₂:= (F 2).const_mul (4*a^2+2*d^2)
  have g₃:= (F 3).const_mul (4*a*d^2)
  have g₄:= (F 4).const_mul (d^4)
  have c:Continuous (fun _:ℝ=>(1:ℝ)):=continuous_const
  have P₁:Continuous (fun θ=>1-4*a*f 1 θ):=c.sub g₁
  have P₂:Continuous (fun θ=>1-4*a*f 1 θ+(4*a^2+2*d^2)*f 2 θ):=P₁.add g₂
  have P₃:Continuous (fun θ=>1-4*a*f 1 θ+(4*a^2+2*d^2)*f 2 θ-4*a*d^2*f 3 θ):=P₂.sub g₃
  rw [intervalIntegral.integral_add (P₃.intervalIntegrable 0 (2*π)) (g₄.intervalIntegrable ..),
    intervalIntegral.integral_sub (P₂.intervalIntegrable 0 (2*π)) (g₃.intervalIntegrable ..),
    intervalIntegral.integral_add (P₁.intervalIntegrable 0 (2*π)) (g₂.intervalIntegrable ..),
    intervalIntegral.integral_sub intervalIntegrable_const (g₁.intervalIntegrable ..),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at E
  change b^4*(∫θ in (0:ℝ)..2*π,squareKernel t θ)=
    (2*π-0)*1-4*a*circleMoment a b 1+(4*a^2+2*d^2)*circleMoment a b 2-
      4*a*d^2*circleMoment a b 3+d^4*circleMoment a b 4 at E
  rw [moment_one bp.le ab dp sq,moment_two bp.le ab dp sq,moment_three bp ab dp sq,moment_four bp ab dp sq] at E
  have En:b^4*(∫θ in (0:ℝ)..2*π,squareKernel t θ)=b^4*((3*π/4)*second t):=by
    rw [E]
    unfold second
    change _=b^4*((3*π/4)*((3-t^2)/(3*d^3)))
    field_simp [dp.ne']
    dsimp [a,b,d]
    ring
  exact mul_left_cancel₀ (pow_ne_zero _ bp.ne') En

theorem half_circle_square {t:ℝ}(tp:0≤t)(tl:t<1):
    (∫θ in (0:ℝ)..π,squareKernel t θ)=(3*π/8)*second t:=by
  have E:=symmetric_half (squareKernel t) (square_cont tp tl) (by
    intro θ;unfold squareKernel;rw [cos_sub,sin_sub];simp;ring)
  rw [full_circle_square tp tl] at E
  linarith only [E]

#print axioms square_poly
#print axioms half_circle_square
end AdS5CFT4.Moduli.Multi.Shell.Noise
