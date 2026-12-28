import AdS5CFT4.Perturbative.GKPLameFolded
import AdS5CFT4.Perturbative.GKPWorldsheet

/-! Genuine selected normal AdS₅ worldsheet Hessian from
the original ambient hyperboloid and the normalized folded
background. The bosonic Polyakov conformal-gauge kinetic
action is the physical input. The transverse mass 2ρ′² is
derived rather than assigned. No other GS/Ghost channels. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Penrose Filter
open scoped Topology

def transverseFrame(k w t a b d e n:ℝ):Amb:=
  sixAmb (turnA (k*t) a b) (turnB (k*t) a b) ![turnA (w*t) d e,turnB (w*t) d e,n,0]

theorem transverse_pair(k w t a b d e n A B D E N:ℝ):
    amb (transverseFrame k w t a b d e n) (transverseFrame k w t A B D E N)=
      -(a*A+b*B)+d*D+e*E+n*N:=by
  simp only [transverseFrame,sixAmb_pair,d4,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,zero_mul,add_zero,zero_add]
  change -_*_-_*_+(_*_+_*_+n*N+0*0)=_
  linarith [turn_dot (k*t) a b A B,turn_dot (w*t) d e D E]

def betaScale(b:ℝ):ℝ:=sqrt (1+b^2)
theorem beta_scale_pos(b:ℝ):0<betaScale b:=sqrt_pos.mpr (by positivity)
theorem beta_scale_sq(b:ℝ):betaScale b^2=1+b^2:=sq_sqrt (by positivity)

theorem beta_scale_jet{f:ℝ→ℝ}{x b':ℝ}(F:HasDerivAt f b' x):
    HasDerivAt (fun y=>betaScale (f y)) (f x*b'/betaScale (f x)) x:=by
  have J:=((F.pow 2).const_add 1).sqrt (show 1+f x^2≠0 by positivity)
  convert J using 1
  · rfl
  · unfold betaScale
    simp only [Pi.pow_apply]
    norm_num
    ring

theorem actual_lift_coord_jet {f Y:ℝ→ℝ}{x b' y':ℝ}(F:HasDerivAt f b' x)(H:HasDerivAt Y y' x):
    HasDerivAt (fun s=>betaScale (f s)*Y s)
      ((f x*b'/betaScale (f x))*Y x+betaScale (f x)*y') x:=
  (beta_scale_jet F).mul H

theorem lifted_quadric(p:Modulus)(t σ b:ℝ):
    amb (transverseFrame (kappa p) (omega p) t (betaScale b*ch p σ) 0 (betaScale b*sh p σ) 0 b)
      (transverseFrame (kappa p) (omega p) t (betaScale b*ch p σ) 0 (betaScale b*sh p σ) 0 b)= -1:=by
  rw [transverse_pair]
  nlinarith [congrArg (fun x:ℝ=>betaScale b^2*x) (hyperbolic_square p σ),beta_scale_sq b]

/-- Actual tangent for any worldsheet direction.  a,b,d,e
are the four rotating-frame velocity components of the
original background, f is the normal displacement, v its
ordinary worldsheet derivative. -/
def liftedTangent(p:Modulus)(t σ a b d e f v:ℝ):Amb:=
  transverseFrame (kappa p) (omega p) t
    (betaScale f*a+(f*v/betaScale f)*ch p σ) (betaScale f*b)
    (betaScale f*d+(f*v/betaScale f)*sh p σ) (betaScale f*e) v

theorem exact_tangent_norm(p:Modulus)(t σ a b d e f v:ℝ)
    (H: -ch p σ*a+sh p σ*d=0):
    amb (liftedTangent p t σ a b d e f v) (liftedTangent p t σ a b d e f v)=
      (1+f^2)*(-(a^2+b^2)+d^2+e^2)+v^2/(1+f^2):=by
  unfold liftedTangent
  rw [transverse_pair]
  have C:-(ch p σ)^2+(sh p σ)^2= -1:=by linarith [hyperbolic_square p σ]
  calc _=betaScale f^2*(-(a^2+b^2)+d^2+e^2)+
      2*betaScale f*(f*v/betaScale f)*(-ch p σ*a+sh p σ*d)+
      (f*v/betaScale f)^2*(-(ch p σ)^2+(sh p σ)^2)+v^2:=by ring
       _=_:=by
         rw [H,C,mul_zero,add_zero,div_pow,beta_scale_sq]
         field_simp [show 1+f^2≠0 by positivity]
         <;> ring


def timeLift(p:Modulus)(t σ f v:ℝ):Amb:=liftedTangent p t σ 0 (kappa p*ch p σ) 0 (omega p*sh p σ) f v
def spaceLift(p:Modulus)(t σ f v:ℝ):Amb:=liftedTangent p t σ (radialVelocity p σ*sh p σ) 0
  (radialVelocity p σ*ch p σ) 0 f v

theorem time_lift_norm(p:Modulus)(t σ f v:ℝ):
    amb (timeLift p t σ f v) (timeLift p t σ f v)=-(1+f^2)*radialVelocity p σ^2+v^2/(1+f^2):=by
  unfold timeLift
  rw [exact_tangent_norm _ _ _ _ _ _ _ _ _ (by ring)]
  have J:-(0^2+(kappa p*ch p σ)^2)+0^2+(omega p*sh p σ)^2= -radialVelocity p σ^2:=by
    nlinarith [folded_virasoro p σ]
  rw [J]
  ring

theorem space_lift_norm(p:Modulus)(t σ f v:ℝ):
    amb (spaceLift p t σ f v) (spaceLift p t σ f v)=(1+f^2)*radialVelocity p σ^2+v^2/(1+f^2):=by
  unfold spaceLift
  rw [exact_tangent_norm _ _ _ _ _ _ _ _ _ (by ring)]
  have J:-((radialVelocity p σ*sh p σ)^2+0^2)+(radialVelocity p σ*ch p σ)^2+0^2=radialVelocity p σ^2:=by
    nlinarith [congrArg (fun x:ℝ=>radialVelocity p σ^2*x) (hyperbolic_square p σ)]
  rw [J]

def kineticDensity(p:Modulus)(t σ f ft fs:ℝ):ℝ:=
  (amb (timeLift p t σ f ft) (timeLift p t σ f ft)-
   amb (spaceLift p t σ f fs) (spaceLift p t σ f fs))/2

theorem exact_kinetic_density(p:Modulus)(t σ f ft fs:ℝ):
    kineticDensity p t σ f ft fs= -(1+f^2)*radialVelocity p σ^2+(ft^2-fs^2)/(2*(1+f^2)):=by
  unfold kineticDensity
  rw [time_lift_norm,space_lift_norm]
  field_simp [show 1+f^2≠0 by positivity]
  <;> ring

theorem exact_quadratic_difference(p:Modulus)(t σ b bt bs ε:ℝ)(E:ε≠0):
    (kineticDensity p t σ (ε*b) (ε*bt) (ε*bs)-kineticDensity p t σ 0 0 0)/ε^2=
      -b^2*radialVelocity p σ^2+(bt^2-bs^2)/(2*(1+(ε*b)^2)):=by
  rw [exact_kinetic_density,exact_kinetic_density]
  field_simp [E,show 1+(ε*b)^2≠0 by positivity]
  <;> ring

#print axioms lifted_quadric
#print axioms exact_tangent_norm
#print axioms exact_quadratic_difference
end AdS5CFT4.Perturbative.GKP.Lame
