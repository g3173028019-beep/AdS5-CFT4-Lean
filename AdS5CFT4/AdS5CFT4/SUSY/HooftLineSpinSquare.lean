import AdS5CFT4.SUSY.HooftLineSpinFactor
/-! Squaring the *actual* two first-order operators gives charged
scalar angular operators with flux shifted by the size-one canonical
bundle spin connection. This shift is essential for the index and the
correct j+1/2 mass, and is not an imposed monopole spectrum. -/
noncomputable section
namespace AdS5CFT4.SUSY.HooftLine
lemma spinPotential(s p m:ℝ){u:ℝ}(h:0<u)(k:u<1)(S:s^2=1):
 -(spinA u*(spinBd u+s*spinCd p m u)+spinB u^2-s^2*spinC p m u^2)=
 ((m+s/2)-(p+s)*u)^2/(4*w u)+s*(p+s)/2:=by
 have hs:s=1∨s= -1:=by
  have H:(s-1)*(s+1)=0:=by nlinarith
  rcases mul_eq_zero.mp H with H|H
  · left;linarith
  · right;linarith
 rcases hs with rfl|rfl <;>
  rw [←spinA_sq h k] <;>
  unfold spinBd spinB spinCd spinC <;>
  field_simp [(spinA_pos h k).ne'] <;>ring
theorem actual_spin_shift_square(s:ℝ)(p k₀:ℤ){f:ℝ→ℝ}{u df ddf:ℝ}
 (h:0<u)(k:u<1)(S:s^2=1)(D:HasDerivAt f df u)(DD:HasDerivAt (deriv f) ddf u):
 -spinFirst (-s) (p:ℝ) ((k₀:ℝ)+1/2) (spinFirst s (p:ℝ) ((k₀:ℝ)+1/2) f) u=
 -w u*ddf-(1-2*u)*df+
 ((((k₀:ℝ)+1/2+s/2)-((p:ℝ)+s)*u)^2/(4*w u)+s*((p:ℝ)+s)/2)*f u:=by
 rw [actual_spin_compose _ _ _ h k D DD]
 have P:=spinPotential s (p:ℝ) ((k₀:ℝ)+1/2) h k S
 linear_combination f u*P
theorem actual_minus_square(p k₀:ℤ){f:ℝ→ℝ}{u df ddf:ℝ}
 (h:0<u)(k:u<1)(D:HasDerivAt f df u)(DD:HasDerivAt (deriv f) ddf u):
 -spinFirst 1 p ((k₀:ℝ)+1/2) (spinFirst (-1) p ((k₀:ℝ)+1/2) f) u=
 angularJet (p-1) k₀ u (f u) df ddf-((p:ℝ)-1)/2*f u:=by
 have H:=actual_spin_shift_square (-1) p k₀ h k (by norm_num) D DD
 unfold angularJet
 push_cast
 rw [show -( -1:ℝ)=1 by norm_num] at H
 linear_combination H
theorem actual_plus_square(p k₀:ℤ){f:ℝ→ℝ}{u df ddf:ℝ}
 (h:0<u)(k:u<1)(D:HasDerivAt f df u)(DD:HasDerivAt (deriv f) ddf u):
 -spinFirst (-1) p ((k₀:ℝ)+1/2) (spinFirst 1 p ((k₀:ℝ)+1/2) f) u=
 angularJet (p+1) (k₀+1) u (f u) df ddf+((p:ℝ)+1)/2*f u:=by
 have H:=actual_spin_shift_square 1 p k₀ h k (by norm_num) D DD
 unfold angularJet
 push_cast
 linear_combination H
#print axioms spinPotential
#print axioms actual_minus_square
#print axioms actual_plus_square
end AdS5CFT4.SUSY.HooftLine
