import AdS5CFT4.Localization.TorusReduction
/-! # Actual 2d compact-Wilson zero-mode canonical Hamiltonian
Use the target shape K=(a,b;b,c), ac−b²=1, y=Im τ>0,
x=Re τ; yK is positive and B=−xJ. Along the spatial 2π-circle
sector φ(t,z)=φ_0(t)+w z, the spatially integrated action is
ordinary mechanical L(yK,xJ). Canonical momentum and Legendre
energy are derived by actual velocity differentiation. -/
open Real MeasureTheory
open scoped Interval
noncomputable section
namespace AdS5CFT4.Localization.TorusReduction

def dot(u v:V2):ℝ:=u 0*v 0+u 1*v 1
def rot(v:V2):V2:=![v 1,-v 0]
def shapeMul(a b c:ℝ)(v:V2):V2:=![a*v 0+b*v 1,b*v 0+c*v 1]
def mechanicalLag(a b c x y:ℝ)(u w:V2):ℝ:=
  y/2*(quad a b c u-quad a b c w)-x*skew u w
def momentum(a b c x y:ℝ)(u w:V2):V2:=
  fun i↦y*shapeMul a b c u i-x*rot w i

theorem integrated_velocity_action(a b c x y:ℝ)(u w:V2):
    (∫_ in (0:ℝ)..(2*π),(y*(quad a b c u-quad a b c w)-2*x*skew u w)/(4*π))=
    mechanicalLag a b c x y u w:=by
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  unfold mechanicalLag
  field_simp [Real.pi_ne_zero] <;> ring

theorem actual_momentum0(a b c x y:ℝ)(u w:V2):
    HasDerivAt (fun t:ℝ↦mechanicalLag a b c x y ![t,u 1] w)
      (momentum a b c x y u w 0) (u 0):=by
  unfold mechanicalLag momentum shapeMul rot quad skew
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  have L:=(((((hasDerivAt_id' (u 0)).pow 2).const_mul a).add
    ((hasDerivAt_id' (u 0)).const_mul (2*b*u 1))).add_const (c*(u 1)^2))
  have W:=((hasDerivAt_id' (u 0)).mul_const (w 1)).sub_const (u 1*w 0)
  convert ((L.sub_const (quad a b c w)).const_mul (y/2)).sub (W.const_mul x) using 1
  · ext t;simp [quad] <;> ring <;> simp
  · ring

theorem actual_momentum1(a b c x y:ℝ)(u w:V2):
    HasDerivAt (fun t:ℝ↦mechanicalLag a b c x y ![u 0,t] w)
      (momentum a b c x y u w 1) (u 1):=by
  unfold mechanicalLag momentum shapeMul rot quad skew
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  have L:=(((((hasDerivAt_id' (u 1)).pow 2).const_mul c).add
    ((hasDerivAt_id' (u 1)).const_mul (2*b*u 0))).add_const (a*(u 0)^2))
  have W:=((hasDerivAt_id' (u 1)).mul_const (w 0)).const_sub (u 0*w 1)
  convert ((L.sub_const (quad a b c w)).const_mul (y/2)).sub (W.const_mul x) using 1
  · ext t;simp [quad] <;> ring <;> simp
  · ring

theorem shape_positive(a b c:ℝ)(A:0<a)(D:a*c-b^2=1)(v:V2):
    quad a b c v=a*(v 0+b/a*v 1)^2+(v 1)^2/a:=by
  unfold quad
  field_simp [A.ne']
  nlinarith only [congrArg (fun q:ℝ↦q*(v 1)^2) D]

theorem shape_nonnegative(a b c:ℝ)(A:0<a)(D:a*c-b^2=1)(v:V2):0≤quad a b c v:=by
  rw [shape_positive a b c A D];positivity

def solvedVelocity(a b c x y:ℝ)(m w:V2):V2:=
  fun i↦shapeMul c (-b) a (fun j↦m j+x*rot w j) i/y

theorem actual_solve(a b c x y:ℝ)(D:a*c-b^2=1)(Y:0<y)(m w:V2):
    momentum a b c x y (solvedVelocity a b c x y m w) w=m:=by
  funext i
  fin_cases i
  · simp [momentum,solvedVelocity,shapeMul,rot]
    field_simp [Y.ne']
    linear_combination (norm:=ring_nf) (m 0+x*w 1)*D
  · simp [momentum,solvedVelocity,shapeMul,rot]
    field_simp [Y.ne']
    linear_combination (norm:=ring_nf) (m 1-x*w 0)*D

theorem unique_velocity(a b c x y:ℝ)(D:a*c-b^2=1)(Y:0<y)(u m w:V2)
    (H:momentum a b c x y u w=m):u=solvedVelocity a b c x y m w:=by
  funext i
  have E0:=congrFun H 0
  have E1:=congrFun H 1
  simp [momentum,shapeMul,rot] at E0 E1
  fin_cases i
  · simp [solvedVelocity,shapeMul,rot]
    field_simp [Y.ne']
    linear_combination (norm:=ring_nf) c*E0-b*E1-(y*u 0)*D
  · simp [solvedVelocity,shapeMul,rot]
    field_simp [Y.ne']
    linear_combination (norm:=ring_nf) -b*E0+a*E1-(y*u 1)*D

/-- Actual real momenta and winding vectors, with charge quantization
added only after this classical canonical calculation. -/
def energy(a b c x y:ℝ)(m w:V2):ℝ:=
  (quad c (-b) a (fun i↦m i+x*rot w i))/(2*y)+y/2*quad a b c w

theorem actual_legendre(a b c x y:ℝ)(D:a*c-b^2=1)(Y:0<y)(m w:V2):
    dot m (solvedVelocity a b c x y m w)-
      mechanicalLag a b c x y (solvedVelocity a b c x y m w) w=energy a b c x y m w:=by
  unfold dot solvedVelocity mechanicalLag energy
  simp [shapeMul,rot,quad,skew]
  field_simp [Y.ne']
  ring_nf
  -- Rewrite ac−b²=1 in the residual polynomial.
  nlinarith only [congrArg (fun q:ℝ↦q*(c*(m 0+x*w 1)^2-2*b*(m 0+x*w 1)*(m 1-x*w 0)+a*(m 1-x*w 0)^2)) D]

#print axioms actual_momentum0
#print axioms actual_solve
#print axioms actual_legendre
end AdS5CFT4.Localization.TorusReduction
