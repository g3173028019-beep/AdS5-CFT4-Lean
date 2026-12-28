import Mathlib
/-! # Uncut radial evaluation of the displaced D3 primary vertex
The azimuthal Cauchy pole leaves the finite interval 0<r<a. This
primitive evaluates that interval for every charge J≥2, and is not a
finite-charge fit or an insertion of its predicted gauge-theory answer. -/
open Real MeasureTheory Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SurfaceRadial
def profile (a b r:ℝ):=(a^2-r^2)/(r^2+b)
def test (n:ℕ) (a b r:ℝ):=r*(a^2-r^2)^(n+1)/(r^2+b)^(n+3)
theorem prim {a b:ℝ} (B:0<b) (r:ℝ):
    HasDerivAt (profile a b) (-2*r*(a^2+b)/(r^2+b)^2) r := by
  have D:0<r^2+b:=by positivity
  unfold profile
  convert ((hasDerivAt_const (𝕜:=ℝ) r (a^2)).fun_sub ((hasDerivAt_id' r).fun_pow 2)).fun_div
    (((hasDerivAt_id' r).fun_pow 2).add_const b) D.ne' using 1
  norm_num;field_simp [D.ne'] <;>ring
theorem prim_pow (n:ℕ) {a b:ℝ} (B:0<b) (r:ℝ):
    HasDerivAt (fun r ↦profile a b r^(n+2)) ((-2*(n+2)*(a^2+b))*test n a b r) r := by
  convert (prim B r (a:=a)).fun_pow (n+2) using 1
  have D:0<r^2+b:=by positivity
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_ofNat,profile,test,div_pow]
  simp only [show n+2-1=n+1 by omega,show n+3=(n+1)+2 by omega,pow_add]
  field_simp [D.ne'] <;>ring
theorem integral (n:ℕ) {a b:ℝ} (A:0<a) (B:0<b):
    (∫r in 0..a,test n a b r)=(a^2/b)^(n+2)/(2*(n+2)*(a^2+b)) := by
  have C:Continuous (test n a b):=by unfold test;fun_prop (disch:=intro x;positivity)
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=a)
    (fun r _ ↦prim_pow n B r (a:=a)) ((continuous_const.mul C).intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul] at H
  simp [profile,zero_pow] at H
  have N: (0:ℝ)<n+2:=by positivity
  have X:0<a^2+b:=by positivity
  apply (eq_div_iff (by positivity : 2*((n:ℝ)+2)*(a^2+b)≠0)).mpr
  linear_combination H
#print axioms integral
end AdS5CFT4.Localization.SurfaceRadial

