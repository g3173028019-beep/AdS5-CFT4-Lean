import AdS5CFT4.SUSY.HooftLineSpinDirac
/-! Exact first-order charged factors of the measured Dirac row.
Both signs are handled together; s=±1. Crucially derivatives
are of the actual w-dependent spin connection and gauge coefficient. -/
noncomputable section
namespace AdS5CFT4.SUSY.HooftLine
def spinBd(u:ℝ):ℝ:=-1/(2*spinA u)-(1-2*u)^2/(8*spinA u^3)
def spinCd(p m u:ℝ):ℝ:=-p/(2*spinA u)-(m-p*u)*(1-2*u)/(4*spinA u^3)
theorem spinB_deriv {u:ℝ}(h:0<u)(k:u<1):HasDerivAt spinB (spinBd u) u:=by
 have n:HasDerivAt (fun x:ℝ=>1-2*x) (-2) u:=by
  convert (hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_id u).const_mul 2) using 1
  · rfl
  · norm_num
 have H:=n.div ((spinA_deriv h k).const_mul 4) (mul_ne_zero (by norm_num) (spinA_pos h k).ne')
 convert H using 1
 · rfl
 · unfold spinBd spinB
   field_simp [(spinA_pos h k).ne'] <;>ring
theorem spinC_deriv(p m:ℝ){u:ℝ}(h:0<u)(k:u<1):HasDerivAt (spinC p m) (spinCd p m u) u:=by
 have n:HasDerivAt (fun x:ℝ=>m-p*x) (-p) u:=by
  convert (hasDerivAt_const u m).sub ((hasDerivAt_id u).const_mul p) using 1
  · rfl
  · ring
 have H:=n.div ((spinA_deriv h k).const_mul 2) (mul_ne_zero (by norm_num) (spinA_pos h k).ne')
 convert H using 1
 · rfl
 · unfold spinCd spinB
   field_simp [(spinA_pos h k).ne'] <;>ring
def spinFirst(s p m:ℝ)(f:ℝ→ℝ)(u:ℝ):ℝ:=
 spinA u*deriv f u+(spinB u+s*spinC p m u)*f u
theorem actual_spin_first_deriv(s p m:ℝ){f:ℝ→ℝ}{u df ddf:ℝ}
 (h:0<u)(k:u<1)(D:HasDerivAt f df u)(DD:HasDerivAt (deriv f) ddf u):
 HasDerivAt (spinFirst s p m f)
 (spinA u*ddf+(3*spinB u+s*spinC p m u)*df+(spinBd u+s*spinCd p m u)*f u) u:=by
 have H:=((spinA_deriv h k).mul DD).add
   (((spinB_deriv h k).add ((spinC_deriv p m h k).const_mul s)).mul D)
 convert H using 1
 · rfl
 · rw [D.deriv]
   change _=_
   simp only [Pi.add_apply]
   ring
theorem actual_spin_compose(s p m:ℝ){f:ℝ→ℝ}{u df ddf:ℝ}
 (h:0<u)(k:u<1)(D:HasDerivAt f df u)(DD:HasDerivAt (deriv f) ddf u):
 spinFirst (-s) p m (spinFirst s p m f) u=
 w u*ddf+(1-2*u)*df+
 (spinA u*(spinBd u+s*spinCd p m u)+spinB u^2-s^2*spinC p m u^2)*f u:=by
 unfold spinFirst at ⊢
 -- First derivative uses the original, not a formal jet substitution.
 change spinA u*deriv (spinFirst s p m f) u+
   (spinB u + -s*spinC p m u)*(spinFirst s p m f u)=_
 rw [(actual_spin_first_deriv s p m h k D DD).deriv]
 unfold spinFirst
 rw [D.deriv]
 have HA:spinA u*spinA u=w u:=by nlinarith [spinA_sq h k]
 have HB:4*spinA u*spinB u=1-2*u:=by
  unfold spinB
  field_simp [(spinA_pos h k).ne']
  <;>ring
 calc
  _=(spinA u*spinA u)*ddf+(4*spinA u*spinB u)*df+
    (spinA u*(spinBd u+s*spinCd p m u)+spinB u^2-s^2*spinC p m u^2)*f u:=by ring
  _=_:=by rw [HA,HB]
#print axioms spinB_deriv
#print axioms spinC_deriv
#print axioms actual_spin_compose
end AdS5CFT4.SUSY.HooftLine
