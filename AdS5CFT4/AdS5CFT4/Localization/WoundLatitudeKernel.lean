import Mathlib
/-! Beccaria–Giombi–Tseytlin arXiv:1804.02179 §4: unit spacetime circle,
winding ν of the unit internal circle. ζ=1 eliminates the local scalar/
gauge coincident singularity but ν≠1 is not the supersymmetric latitude.
The continuous propagator numerator/denominator is derived from actual
circle tangents and a genuine finite Fejér identity (no UV regulator). -/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.WoundLatitude
def X(t:ℝ):Fin 2→ℝ:=![cos t,sin t]
def tangent(t:ℝ):Fin 2→ℝ:=![-sin t,cos t]
def scalar(ν:ℕ)(t:ℝ):Fin 2→ℝ:=X ((ν:ℝ)*t)
def dot (u v:Fin 2→ℝ):ℝ:=∑i,u i*v i
theorem tangent_dot (t s:ℝ):dot (tangent t) (tangent s)=cos (t-s):=by
  unfold dot tangent
  simp [Fin.sum_univ_two,cos_sub];ring
theorem scalar_dot(ν:ℕ)(t s:ℝ):dot (scalar ν t) (scalar ν s)=cos ((ν:ℝ)*(t-s)):=by
  unfold scalar dot X
  simp [Fin.sum_univ_two,cos_sub,show (ν:ℝ)*(t-s)=(ν:ℝ)*t-(ν:ℝ)*s by ring]
theorem separation(t s:ℝ):dot (X t-X s) (X t-X s)=2*(1-cos (t-s)):=by
  unfold dot X;simp [Fin.sum_univ_two,cos_sub]
  nlinarith [sin_sq_add_cos_sq t,sin_sq_add_cos_sq s]
def fejer(ν:ℕ)(x:ℝ):ℝ:=(ν:ℝ)+2*∑k∈range ν,((ν:ℝ)-(k+1:ℝ))*cos ((k+1:ℝ)*x)
theorem fejer_step(ν:ℕ)(x:ℝ):fejer (ν+1) x-fejer ν x=1+2*∑k∈range ν,cos ((k+1:ℝ)*x):=by
  unfold fejer;rw [sum_range_succ]
  push_cast
  have H:(∑k∈range ν,((ν:ℝ)+1-(k+1:ℝ))*cos ((k+1:ℝ)*x))-(∑k∈range ν,((ν:ℝ)-(k+1:ℝ))*cos ((k+1:ℝ)*x))=∑k∈range ν,cos ((k+1:ℝ)*x):=by
    rw [←sum_sub_distrib];apply sum_congr rfl;intro k _;ring
  linear_combination 2*H
theorem fejer_rec(ν:ℕ)(x:ℝ):fejer (ν+2) x-2*fejer (ν+1) x+fejer ν x=2*cos ((ν+1:ℝ)*x):=by
  have A:=fejer_step (ν+1) x
  have B:=fejer_step ν x
  rw [sum_range_succ] at A
  linear_combination A-B
theorem cos_rec(ν:ℕ)(x:ℝ):cos ((ν+2:ℝ)*x)+cos ((ν:ℝ)*x)=2*cos ((ν+1:ℝ)*x)*cos x:=by
  rw [show (ν+2:ℝ)*x=(ν+1:ℝ)*x+x by ring,show (ν:ℝ)*x=(ν+1:ℝ)*x-x by ring,cos_add,cos_sub];ring
theorem fejer_identity(ν:ℕ)(x:ℝ):(1-cos x)*fejer ν x=1-cos ((ν:ℝ)*x):=by
  induction ν using Nat.twoStepInduction with
  |zero=>simp [fejer]
  |one=>simp [fejer]
  |more ν h j=>
    have H:=fejer_rec ν x
    have Q:=cos_rec ν x
    push_cast at h j ⊢
    linear_combination (1-cos x)*H+2*j-h+Q
def K(ν:ℕ)(x:ℝ):ℝ:=(1-fejer ν x)/2
theorem K_eq_original(ν:ℕ){t s:ℝ}(H:cos (t-s)≠1):
    K ν (t-s)=(dot (scalar ν t) (scalar ν s)-dot (tangent t) (tangent s))/
      dot (X t-X s) (X t-X s):=by
  rw [tangent_dot,separation,scalar_dot]
  unfold K
  apply (eq_div_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr H.symm))).mpr
  have J:=fejer_identity ν (t-s)
  linear_combination -J
theorem K_fourier(ν:ℕ)(x:ℝ):K ν x=(1-(ν:ℝ))/2+∑k∈range ν,((k+1:ℝ)-ν)*cos ((k+1:ℝ)*x):=by
  unfold K fejer
  rw [show (∑k∈range ν,((k+1:ℝ)-ν)*cos ((k+1:ℝ)*x))=
      -(∑k∈range ν,((ν:ℝ)-(k+1:ℝ))*cos ((k+1:ℝ)*x)) by rw [←sum_neg_distrib];apply sum_congr rfl;intro k _;ring]
  ring
theorem K_cont(ν:ℕ):Continuous (K ν):=by unfold K fejer;fun_prop
theorem K_reflect(ν:ℕ)(x:ℝ):K ν (2*π-x)=K ν x:=by
  rw [K_fourier ν (2*π-x),K_fourier ν x]
  have H(k:ℕ):cos ((k+1:ℝ)*(2*π-x))=cos ((k+1:ℝ)*x):=by
    rw [show (k+1:ℝ)*(2*π-x)=-((k+1:ℝ)*x)+(↑(k+1:ℕ):ℝ)*(2*π) by push_cast;ring,cos_add_nat_mul_two_pi,cos_neg]
  simp_rw [H]
#print axioms fejer_identity
#print axioms K_eq_original
end AdS5CFT4.Localization.WoundLatitude
