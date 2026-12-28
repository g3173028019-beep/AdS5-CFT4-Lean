import AdS5CFT4.SUSY.HooftLineSpinAdSMode
/-! Genuine separated local solutions of the full product Dirac
equation at zero line momentum. The original radial spin factor
and the actual angular/Yukawa eigenfunction are both present.
The larger exponent is the standard defect conformal dimension;
global quantization and gauge-invariant dressing are not assumed. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.HooftSpin
open Dyon AdS5CFT4.SUSY.HooftLine
lemma rad_coeff_read(p a b:ℝ)(v:V32):
 -(X*ᵥ((a:ℂ) • (Y*ᵥv)+yuk p ((b:ℂ) • v)))=
 (a:ℂ) • (-(X*ᵥ(Y*ᵥv)))+(b:ℂ) • (-(X*ᵥyuk p v)):=by
 unfold yuk
 simp only [Matrix.mulVec_add,Matrix.mulVec_smul,smul_add,smul_smul,smul_neg,neg_add]
 module
theorem actual_rad_data_derivative(p k:ℤ)(n:ℕ)(v:V32){u:ℝ}(h:0<u)(q:u<1):
 HasDerivAt (radData p k n v) (radDerivative p k n v u) u:=by
 let f:=spinMinusMode p k n
 let g:=spinFirst (-1) (p:ℝ) ((k:ℝ)+1/2) f
 have D:HasDerivAt f (deriv f u) u:=
   (actual_mode_derivative (p-1) k n h q).congr_deriv (actual_mode_derivative (p-1) k n h q).deriv.symm
 have DD:HasDerivAt (deriv f) (deriv (deriv f) u) u:=
   (actual_mode_second (p-1) k n h q).congr_deriv (actual_mode_second (p-1) k n h q).deriv.symm
 have G:HasDerivAt g (deriv g u) u:=by
  have E:=actual_spin_first_deriv (-1) (p:ℝ) ((k:ℝ)+1/2) h q D DD
  exact E.congr_deriv E.deriv.symm
 have E:radData p k n v=fun t=>(g t:ℂ) • (-(X*ᵥ(Y*ᵥv)))+(f t:ℂ) • (-(X*ᵥyuk p v)):=by
  funext x;exact rad_coeff_read p (g x) (f x) v
 have F:radDerivative p k n v u=
  ((deriv g u:ℝ):ℂ) • (-(X*ᵥ(Y*ᵥv)))+((deriv f u:ℝ):ℂ) • (-(X*ᵥyuk p v)):=by
  exact rad_coeff_read p (deriv g u) (deriv f u) v
 rw [E,F]
 exact (G.ofReal_comp.smul_const _).add (D.ofReal_comp.smul_const _)
theorem actual_eigen_derivative(p k:ℤ)(n:ℕ)(s:ℝ)(v:V32){u:ℝ}(h:0<u)(q:u<1):
 HasDerivAt (eigenData p k n s v) (eigenDerivative p k n s v u) u:=by
 let c:ℂ:=((s/mRad p k n:ℝ):ℂ)
 change HasDerivAt (modeData p k n v+c • radData p k n v)
   (modeDerivative p k n v u+c • radDerivative p k n v u) u
 exact (actual_mode_data_derivative p k n v h q).add ((actual_rad_data_derivative p k n v h q).const_smul c)
def spinExponent(p k:ℤ)(n:ℕ)(s:ℝ):ℝ:=1/2+s*mRad p k n
def adsWave(p k:ℤ)(n:ℕ)(s:ℝ)(v:V32)(u r:ℝ):V32:=
 ((r^spinExponent p k n s:ℝ):ℂ) • eigenData p k n s v u
theorem wave_radial_derivative(p k:ℤ)(n:ℕ)(s:ℝ)(v:V32)(u:ℝ){r:ℝ}(hr:0<r):
 HasDerivAt (adsWave p k n s v u)
 (((spinExponent p k n s*r^(spinExponent p k n s-1):ℝ):ℂ) • eigenData p k n s v u) r:=
 (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).ofReal_comp.smul_const _
theorem wave_angular_derivative(p k:ℤ)(n:ℕ)(s:ℝ)(v:V32)(r:ℝ){u:ℝ}(h:0<u)(q:u<1):
 HasDerivAt (fun x=>adsWave p k n s v x r)
 (((r^spinExponent p k n s:ℝ):ℂ) • eigenDerivative p k n s v u) u:=by
 let c:ℂ:=((r^spinExponent p k n s:ℝ):ℂ)
 change HasDerivAt (c • eigenData p k n s v) (c • eigenDerivative p k n s v u) u
 exact (actual_eigen_derivative p k n s v h q).const_smul c
theorem actual_dirac_wave(p k:ℤ)(n:ℕ)(s:ℝ)(S:s^2=1)(v:V32)
 {u r:ℝ}(h:0<u)(q:u<1)(hr:0<r)(e:spinCh*ᵥv=(-1:ℂ) • v):
 adsDirac r (adsWave p k n s v u r) 0 (deriv (adsWave p k n s v u) r)+
 ang p ((k:ℝ)+1/2) u (adsWave p k n s v u r) (deriv (fun x=>adsWave p k n s v x r) u)+
 yuk p (adsWave p k n s v u r)=0:=by
 rw [actual_radial_equation hr,(wave_radial_derivative p k n s v u hr).deriv,
  (wave_angular_derivative p k n s v r h q).deriv]
 unfold adsWave
 rw [rad_smul,actual_rad_eigen p k n v h q s S e]
 simp only [smul_smul]
 have E:r^(spinExponent p k n s-1)*r=r^spinExponent p k n s:=by
  rw [←Real.rpow_add_one hr.ne',sub_add_cancel]
 have F:(r:ℂ)*((spinExponent p k n s*r^(spinExponent p k n s-1):ℝ):ℂ)=
  (spinExponent p k n s:ℂ)*(r^spinExponent p k n s:ℝ):=by
  rw [←Complex.ofReal_mul,←Complex.ofReal_mul,show r*(spinExponent p k n s*r^(spinExponent p k n s-1))=
   spinExponent p k n s*(r^(spinExponent p k n s-1)*r) by ring,E]
 rw [F]
 unfold spinExponent
 push_cast
 module
#print axioms actual_rad_data_derivative
#print axioms actual_eigen_derivative
#print axioms actual_dirac_wave
end AdS5CFT4.SUSY.IIBSpin.HooftSpin
