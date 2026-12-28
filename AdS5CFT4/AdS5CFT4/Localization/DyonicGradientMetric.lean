import Mathlib
/-! Upper-half-plane marginal-coupling metric for the actual selected
charge tension factor u=π|p−qτ|²/Im τ. This calculation is independent
of the line expectation; p and q may be arbitrary real numbers here.
The physical overall normalization of the Zamolodchikov metric is
separate from the unit hyperbolic metric used in this identity. -/
noncomputable section
open Real
namespace AdS5CFT4.Localization.DyonicGradient
def source(p q x y:ℝ):ℝ:=π*((p-q*x)^2/y+q^2*y)
def dx(p q x y:ℝ):ℝ:= -2*π*q*(p-q*x)/y
def dy(p q x y:ℝ):ℝ:=π*(q^2-(p-q*x)^2/y^2)
lemma source_original(p q x:ℝ){y:ℝ}(Y:0<y):
    source p q x y=π*((p-q*x)^2+(q*y)^2)/y:=by
  unfold source
  field_simp [Y.ne']
lemma source_positive {p q:ℝ}(P:p≠0∨q≠0)(x:ℝ){y:ℝ}(Y:0<y):
    0<source p q x y:=by
  unfold source
  apply mul_pos pi_pos
  rcases eq_or_ne q 0 with rfl|Q
  · have PP:=P.resolve_right (by simp)
    simp only [zero_mul,sub_zero,zero_pow (by decide:2≠0),zero_add,add_zero]
    exact div_pos (sq_pos_of_ne_zero PP) Y
  · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (sq_pos_of_ne_zero Q) Y)
lemma actual_dx(p q x y:ℝ):
    HasDerivAt (fun x↦source p q x y) (dx p q x y) x:=by
  have H:=(((((hasDerivAt_id' x).const_mul q).const_sub p).pow 2).div_const y).add_const (q^2*y)
  convert H.const_mul π using 1
  · rfl
  · unfold dx
    ring
lemma actual_dy(p q x:ℝ){y:ℝ}(Y:0<y):
    HasDerivAt (source p q x) (dy p q x y) y:=by
  have H:=((hasDerivAt_const y ((p-q*x)^2)).div (hasDerivAt_id' y) Y.ne').fun_add
    ((hasDerivAt_id' y).const_mul (q^2))
  convert H.const_mul π using 1
  · rfl
  · unfold dy
    ring
def hyperGradientSq(f:ℝ→ℝ→ℝ)(x y:ℝ):ℝ:=
  y^2*((deriv (fun x↦f x y) x)^2+(deriv (f x) y)^2)
lemma exact_metric(p q x:ℝ){y:ℝ}(Y:0<y):
    y^2*(dx p q x y^2+dy p q x y^2)=(source p q x y)^2:=by
  unfold dx dy source
  field_simp [Y.ne']
  ring
/-- The actual source function saturates this norm identity at every
positive Im τ, before evaluating any particular quantum line. -/
theorem actual_gradient(p q x:ℝ){y:ℝ}(Y:0<y):
    hyperGradientSq (source p q) x y=(source p q x y)^2:=by
  unfold hyperGradientSq
  rw [(actual_dx p q x y).deriv,(actual_dy p q x Y).deriv]
  exact exact_metric p q x Y
/-- Exact chain rule for any genuinely differentiable real line-shape
function. Not an assumption of a general dyonic quantum observable. -/
theorem shape_gradient(p q x:ℝ){y k:ℝ}(Y:0<y){f:ℝ→ℝ}
    (F:HasDerivAt f k (source p q x y)):
    hyperGradientSq (fun a b↦f (source p q a b)) x y=k^2*(source p q x y)^2:=by
  have X:=F.comp x (actual_dx p q x y)
  have Z:=F.comp y (actual_dy p q x Y)
  unfold hyperGradientSq
  rw [show deriv (fun a↦f (source p q a y)) x=k*dx p q x y from X.deriv,
      show deriv (fun b↦f (source p q x b)) y=k*dy p q x y from Z.deriv]
  calc
    _=k^2*(y^2*(dx p q x y^2+dy p q x y^2)):=by ring
    _=_:=by rw [exact_metric p q x Y]
#print axioms actual_gradient
#print axioms shape_gradient
end AdS5CFT4.Localization.DyonicGradient
