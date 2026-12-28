import AdS5CFT4.Moduli.D3MagneticOpenBoundary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Actual conformal-gauge flat string quadratic variation and local
T-dual endpoint geometry. T-duality is the usual local derivative
exchange ∂τ ỹ=∂σ y, ∂σ ỹ=∂τ y; the brane slope and its
relative angle follow from the previously derived endpoint row. -/
noncomputable section
namespace AdS5CFT4.Moduli.OpenMagnetic
open Real Set

def bulkDensity(T xt yt xs ys:ℝ):ℝ:=T/2*(xt^2+yt^2-xs^2-ys^2)

theorem bulk_variation (T xt yt xs ys ut vt us vs:ℝ):
    HasDerivAt (fun ε=>bulkDensity T (xt+ε*ut) (yt+ε*vt) (xs+ε*us) (ys+ε*vs))
      (T*(xt*ut+yt*vt-xs*us-ys*vs)) 0:=by
  have D(a b:ℝ):HasDerivAt (fun ε=>a+ε*b) b 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const b).const_add a
  apply ((((((D xt ut).pow 2).add ((D yt vt).pow 2)).sub ((D xs us).pow 2)).sub
    ((D ys vs).pow 2)).const_mul (T/2)).congr_deriv
  simp only [zero_mul,add_zero]
  norm_num
  ring

theorem time_boundary_jet(T:ℝ){xt yt u v:ℝ→ℝ}{t xtt ytt ut vt:ℝ}
    (X:HasDerivAt xt xtt t)(Y:HasDerivAt yt ytt t)
    (U:HasDerivAt u ut t)(V:HasDerivAt v vt t):
    HasDerivAt (fun s=>T*(xt s*u s+yt s*v s))
      (T*(xtt*u t+xt t*ut+ytt*v t+yt t*vt)) t:=by
  apply (((X.mul U).add (Y.mul V)).const_mul T).congr_deriv
  ring

theorem spatial_boundary_jet(T:ℝ){xs ys u v:ℝ→ℝ}{s xss yss us vs:ℝ}
    (X:HasDerivAt xs xss s)(Y:HasDerivAt ys yss s)
    (U:HasDerivAt u us s)(V:HasDerivAt v vs s):
    HasDerivAt (fun s=>-T*(xs s*u s+ys s*v s))
      (-T*(xss*u s+xs s*us+yss*v s+ys s*vs)) s:=by
  apply (((X.mul U).add (Y.mul V)).const_mul (-T)).congr_deriv
  ring

theorem exact_wave_variation_read(T xt yt xs ys xtt ytt xss yss u v ut vt us vs:ℝ):
    T*(xt*ut+yt*vt-xs*us-ys*vs)=
      -T*((xtt-xss)*u+(ytt-yss)*v)+
      T*(xtt*u+xt*ut+ytt*v+yt*vt)-T*(xss*u+xs*us+yss*v+ys*vs):=by ring

theorem actual_dual_endpoint {α:ℝ}(ap:0<α)(B xs ys xt yt dualTime dualSpace:ℝ)
    (D1:dualTime=ys)(D2:dualSpace=yt):
    (∀u v,boundaryRead (stringTension α) B xs ys xt yt u v=0) ↔
      xs+stringScale α*B*dualSpace=0 ∧ dualTime-stringScale α*B*xt=0:=by
  rw [actual_string_boundary ap,D1,D2]

theorem actual_dual_line {x Y:ℝ→ℝ}{θ:ℝ}(vx vt:ℝ→ℝ){a b:ℝ}
    (X:∀t∈Ioo a b,HasDerivAt x (vx t) t)
    (YJ:∀t∈Ioo a b,HasDerivAt Y (vt t) t)
    (B:∀t∈Ioo a b,vt t=θ*vx t)
    {s t:ℝ}(hs:s∈Ioo a b)(ht:t∈Ioo a b):
    Y s-θ*x s=Y t-θ*x t:=by
  have J(u:ℝ)(hu:u∈Ioo a b):HasDerivAt (fun x0=>Y x0-θ*x x0) 0 u:=by
    apply ((YJ u hu).sub ((X u hu).const_mul θ)).congr_deriv
    rw [B u hu,sub_self]
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs=>(J s hs).differentiableAt.differentiableWithinAt)
    (fun s hs=>(J s hs).deriv) hs ht

def magneticAngle(b:ℝ):ℝ:=arctan b
def relativeAngle(b0 b1:ℝ):ℝ:=magneticAngle b0-magneticAngle b1

theorem actual_slope_angle(b:ℝ):tan (magneticAngle b)=b:=tan_arctan b

theorem relative_angle_range(b0 b1:ℝ):|relativeAngle b0 b1|<π:=by
  unfold relativeAngle magneticAngle
  rw [abs_lt]
  constructor <;>linarith [neg_pi_div_two_lt_arctan b0,arctan_lt_pi_div_two b0,
    neg_pi_div_two_lt_arctan b1,arctan_lt_pi_div_two b1]

#print axioms bulk_variation
#print axioms exact_wave_variation_read
#print axioms actual_dual_line
#print axioms relative_angle_range
end AdS5CFT4.Moduli.OpenMagnetic
