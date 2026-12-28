import AdS5CFT4.SUSY.HooftLineSpinSquare
/-! Genuine angular squared Dirac eigenfunctions by the exact
shifted scalar Jacobi equations; these are functions on the
north spin frame, with the independent south patch rotation.
We prove selected families, not a full completeness theorem. -/
noncomputable section
namespace AdS5CFT4.SUSY.HooftLine
def spinSq(p:ℤ)(J:ℝ):ℝ:=(J+1/2)^2-(p:ℝ)^2/4
def spinMinusMode(p k:ℤ)(n:ℕ):ℝ→ℝ:=azimuthMode (p-1) k n
def spinPlusMode(p k:ℤ)(n:ℕ):ℝ→ℝ:=azimuthMode (p+1) (k+1) n
theorem actual_spin_minus_eigen(p k:ℤ)(n:ℕ){u:ℝ}(h:0<u)(q:u<1):
 -spinFirst 1 p ((k:ℝ)+1/2) (spinFirst (-1) p ((k:ℝ)+1/2) (spinMinusMode p k n)) u=
 spinSq p (j (p-1) k n)*spinMinusMode p k n u:=by
 let f:=azimuthMode (p-1) k n
 have D:HasDerivAt f (deriv f u) u:=
  (actual_mode_derivative (p-1) k n h q).congr_deriv (actual_mode_derivative (p-1) k n h q).deriv.symm
 have DD:HasDerivAt (deriv f) (deriv (deriv f) u) u:=
  (actual_mode_second (p-1) k n h q).congr_deriv (actual_mode_second (p-1) k n h q).deriv.symm
 change -spinFirst 1 p ((k:ℝ)+1/2) (spinFirst (-1) p ((k:ℝ)+1/2) f) u=_
 rw [actual_minus_square p k h q D DD,actual_angular_spectrum (p-1) k n h q]
 unfold spinSq spinMinusMode
 dsimp [f];push_cast;ring
theorem actual_spin_plus_eigen(p k:ℤ)(n:ℕ){u:ℝ}(h:0<u)(q:u<1):
 -spinFirst (-1) p ((k:ℝ)+1/2) (spinFirst 1 p ((k:ℝ)+1/2) (spinPlusMode p k n)) u=
 spinSq p (j (p+1) (k+1) n)*spinPlusMode p k n u:=by
 let f:=azimuthMode (p+1) (k+1) n
 have D:HasDerivAt f (deriv f u) u:=
  (actual_mode_derivative (p+1) (k+1) n h q).congr_deriv (actual_mode_derivative (p+1) (k+1) n h q).deriv.symm
 have DD:HasDerivAt (deriv f) (deriv (deriv f) u) u:=
  (actual_mode_second (p+1) (k+1) n h q).congr_deriv (actual_mode_second (p+1) (k+1) n h q).deriv.symm
 change -spinFirst (-1) p ((k:ℝ)+1/2) (spinFirst 1 p ((k:ℝ)+1/2) f) u=_
 rw [actual_plus_square p k h q D DD,actual_angular_spectrum (p+1) (k+1) n h q]
 unfold spinSq spinPlusMode
 dsimp [f];push_cast;ring
theorem actual_paired_minus(p k:ℤ)(n:ℕ){u:ℝ}(h:0<u)(q:u<1)(ell:ℝ)
 (H:ell^2=spinSq p (j (p-1) k n))(hp:ell≠0):
 let f:=spinMinusMode p k n
 let g:=fun x=>spinFirst (-1) p ((k:ℝ)+1/2) f x/ell
 spinFirst (-1) p ((k:ℝ)+1/2) f u=ell*g u ∧
 spinFirst 1 p ((k:ℝ)+1/2) g u= -ell*f u:=by
 dsimp only
 constructor
 · field_simp [hp]
 · have D:HasDerivAt (spinFirst (-1) p ((k:ℝ)+1/2) (spinMinusMode p k n))
    (deriv (spinFirst (-1) p ((k:ℝ)+1/2) (spinMinusMode p k n)) u) u:=by
    have F:=actual_mode_derivative (p-1) k n h q
    have FF:=actual_mode_second (p-1) k n h q
    have L:=actual_spin_first_deriv (-1) (p:ℝ) ((k:ℝ)+1/2) h q F FF
    exact L.congr_deriv L.deriv.symm
   have E:spinFirst 1 p ((k:ℝ)+1/2)
     (fun x=>spinFirst (-1) p ((k:ℝ)+1/2) (spinMinusMode p k n) x/ell) u=
      spinFirst 1 p ((k:ℝ)+1/2) (spinFirst (-1) p ((k:ℝ)+1/2) (spinMinusMode p k n)) u/ell:=by
     let F:=spinFirst (-1) (p:ℝ) ((k:ℝ)+1/2) (spinMinusMode p k n)
     change spinA u*deriv (fun x=>F x/ell) u+
       (spinB u+1*spinC p ((k:ℝ)+1/2) u)*(F u/ell)=
        (spinA u*deriv F u+(spinB u+1*spinC p ((k:ℝ)+1/2) u)*F u)/ell
     rw [(D.div_const ell).deriv]
     ring
   rw [E]
   have T:=actual_spin_minus_eigen p k n h q
   rw [←H] at T
   apply (div_eq_iff hp).2
   linarith
#print axioms actual_spin_minus_eigen
#print axioms actual_spin_plus_eigen
#print axioms actual_paired_minus
end AdS5CFT4.SUSY.HooftLine
