import AdS5CFT4.Moduli.StretchedString

/-! Actual Lorentzian flat open-string magnetic endpoint condition.
The two endpoint couplings have opposite orientation. Their original
minimal one-form density and the spatial boundary term of the
quadratic worldsheet action give the SAME signed Robin equation
at both ends when expressed in the two brane magnetic fields. -/
noncomputable section
namespace AdS5CFT4.Moduli.OpenMagnetic
open Real

def magneticEndpoint(B x y dx dy:ℝ):ℝ:=B/2*(x*dy-y*dx)

theorem endpoint_variation (B x y dx dy u v du dv:ℝ):
    HasDerivAt (fun ε=>magneticEndpoint B (x+ε*u) (y+ε*v) (dx+ε*du) (dy+ε*dv))
      (B*(u*dy-v*dx)+B/2*(dx*v+x*dv-dy*u-y*du)) 0:=by
  have D(a b:ℝ):HasDerivAt (fun ε=>a+ε*b) b 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const b).const_add a
  apply ((((D x u).mul (D dy dv)).sub ((D y v).mul (D dx du))).const_mul (B/2)).congr_deriv
  simp only [zero_mul,add_zero]
  ring

/-- The second term in the endpoint variation is the actual
total derivative of the oriented endpoint 1-form contraction,
which vanishes when integrating a compactly supported variation
between fixed time endpoints. -/
theorem endpoint_total_derivative (B:ℝ){x y u v:ℝ→ℝ}{t dx dy du dv:ℝ}
    (X:HasDerivAt x dx t)(Y:HasDerivAt y dy t)
    (U:HasDerivAt u du t)(V:HasDerivAt v dv t):
    HasDerivAt (fun s=>B/2*(x s*v s-y s*u s))
      (B/2*(dx*v t+x t*dv-dy*u t-y t*du)) t:=by
  apply (((X.mul V).sub (Y.mul U)).const_mul (B/2)).congr_deriv
  ring

def boundaryRead(T B xs ys xt yt u v:ℝ):ℝ:=
    -T*(xs*u+ys*v)-B*(u*yt-v*xt)

/-- Upper endpoint oriented variation: −T∂σX·δX−B(δx ẏ−δy ẋ).
The lower endpoint coefficient is the overall opposite, so both
give this same zero condition with their own magnetic B. -/
theorem actual_boundary_iff {T:ℝ}(Tp:0<T)(B xs ys xt yt:ℝ):
    (∀u v,boundaryRead T B xs ys xt yt u v=0) ↔
      xs+B/T*yt=0 ∧ ys-B/T*xt=0:=by
  constructor
  · intro H
    have A:=H 1 0
    have C:=H 0 1
    unfold boundaryRead at A C
    norm_num at A C
    constructor
    · field_simp [Tp.ne']
      linear_combination -A
    · field_simp [Tp.ne']
      linear_combination -C
  · rintro ⟨A,C⟩ u v
    field_simp [Tp.ne'] at A C
    unfold boundaryRead
    linear_combination -u*A-v*C

theorem actual_string_boundary {α:ℝ}(ap:0<α)(B xs ys xt yt:ℝ):
    (∀u v,boundaryRead (stringTension α) B xs ys xt yt u v=0) ↔
      xs+stringScale α*B*yt=0 ∧ ys-stringScale α*B*xt=0:=by
  unfold stringTension
  rw [actual_boundary_iff (inv_pos.mpr (stringScale_pos ap))]
  rw [div_inv_eq_mul,mul_comm B (stringScale α)]

#print axioms endpoint_variation
#print axioms endpoint_total_derivative
#print axioms actual_string_boundary
end AdS5CFT4.Moduli.OpenMagnetic
