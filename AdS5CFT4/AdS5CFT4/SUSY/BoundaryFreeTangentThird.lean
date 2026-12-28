import AdS5CFT4.SUSY.BoundaryFreeTangential
/-! Genuine third tangential derivative read of the projected
boundary N scalar needed for the first and second derivatives
of the boundary massless spinor kernel −Γ·∂G_N. -/
noncomputable section
namespace AdS5CFT4.SUSY.BoundaryFree
def gThird(q:Fin 3→ℝ)(i j k:Fin 3):ℝ:=
 16*c4*((if i=j then q k else 0)+(if i=k then q j else 0)+(if j=k then q i else 0))/(norm3 q)^3
 -96*c4*q i*q j*q k/(norm3 q)^4
theorem actual_gThird(q:Fin 3→ℝ)(h:norm3 q≠0)(i j k:Fin 3):
 HasDerivAt (fun t=>gHess (Function.update q k t) i j) (gThird q i j k) (q k):=by
 have D:=norm3_derivative q k
 have h0:norm3 (Function.update q k (q k))≠0:=by simpa using h
 have A:=(hasDerivAt_const (q k) (-4*c4*(if i=j then 1 else 0))).div (D.pow 2) (pow_ne_zero _ h0)
 have B:=(((actual_coord_deriv q i k).mul (actual_coord_deriv q j k)).const_mul (16*c4)).div (D.pow 3) (pow_ne_zero _ h0)
 have H:=A.add B
 convert H using 1
 · funext t
   unfold gHess
   simp only [Pi.add_apply,Pi.div_apply,Pi.pow_apply,Pi.mul_apply]
   ring
 · unfold gThird
   simp only [Function.update_eq_self,Pi.pow_apply,Pi.mul_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
   split_ifs <;>field_simp [h] <;>ring
#print axioms actual_gThird
end AdS5CFT4.SUSY.BoundaryFree
