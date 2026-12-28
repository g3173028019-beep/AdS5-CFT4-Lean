import AdS5CFT4.Moduli.STUAngleKK
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Finite-cutoff Euclidean Schwinger worldsheet of a Coulomb W-boson.
In pure AdS the probe sits at z=z₀>0. Use actual polar graph tangents
in the three-dimensional Euclidean subspace of AdS, retaining arbitrary
radial and angular shape velocities. The calibration is the potential
√(r²+z²)/z, not a guessed circular Wilson action. -/
noncomputable section
namespace AdS5CFT4.Moduli.SchwingerDisk
open Real Matrix
open scoped BigOperators
def tangent(r θ p q:ℝ):Matrix (Fin 2) (Fin 3) ℝ:=
  !![cos θ,sin θ,p;-r*sin θ,r*cos θ,q]
def gram(L r θ z p q:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  (L^2/z^2)•(tangent r θ p q*(tangent r θ p q)ᵀ)
def density(L r z p q:ℝ):ℝ:=L^2/z^2*sqrt (r^2*(1+p^2)+q^2)
theorem actual_gram(L r θ z p q:ℝ):
    gram L r θ z p q=(L^2/z^2)•!![1+p^2,p*q;p*q,r^2+q^2]:=by
  have H:tangent r θ p q*(tangent r θ p q)ᵀ=!![1+p^2,p*q;p*q,r^2+q^2]:=by
    ext i j
    fin_cases i <;>fin_cases j <;>norm_num [tangent,Matrix.mul_apply,Fin.sum_univ_succ]
    all_goals try ring
    · linarith [cos_sq_add_sin_sq θ]
    · linear_combination r^2*cos_sq_add_sin_sq θ
  unfold gram;rw [H]
theorem actual_area_density(L r θ z p q:ℝ):
    sqrt (gram L r θ z p q).det=density L r z p q:=by
  rw [actual_gram,Matrix.det_smul,Matrix.det_fin_two]
  norm_num
  unfold density
  have e:(1+p^2)*(r^2+q^2)-(p*q)*(p*q)=r^2*(1+p^2)+q^2:=by ring
  rw [e,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
def calibration(r z:ℝ):ℝ:=sqrt (r^2+z^2)/z
def calD(r z p:ℝ):ℝ:=r/(z*sqrt (r^2+z^2))-r^2*p/(z^2*sqrt (r^2+z^2))
theorem actual_cal_jet {Z:ℝ→ℝ}{r p:ℝ}(zp:0<Z r)(d:HasDerivAt Z p r):
    HasDerivAt (fun t=>calibration t (Z t)) (calD r (Z r) p) r:=by
  have k:0<r^2+Z r^2:=by positivity
  apply (((((hasDerivAt_pow 2 r).add (d.pow 2)).sqrt k.ne').div d zp.ne')).congr_deriv
  unfold calD
  norm_num
  have sp:=sqrt_pos.mpr k
  have e:=sq_sqrt k.le
  field_simp [sp.ne',zp.ne']
  -- The actual derivative uses the positive branch of the radial norm.
  linear_combination -p*e
theorem calibration_zero {z:ℝ}(zp:0<z):calibration 0 z=1:=by
  unfold calibration;rw [zero_pow (by decide),zero_add,sqrt_sq zp.le,div_self zp.ne']
theorem actual_pointwise_calibration {L r z p q:ℝ}(rp:0≤r)(zp:0<z):
    L^2*calD r z p≤density L r z p q:=by
  let s:=sqrt (r^2+z^2)
  let t:=sqrt (1+p^2)
  have sp:0<s:=sqrt_pos.mpr (by positivity)
  have tp:0<t:=sqrt_pos.mpr (by positivity)
  have se:s^2=r^2+z^2:=sq_sqrt (by positivity)
  have te:t^2=1+p^2:=sq_sqrt (by positivity)
  have C:(z-r*p)^2≤(s*t)^2:=by
    rw [mul_pow,se,te]
    nlinarith [sq_nonneg (r+z*p)]
  have le:z-r*p≤s*t:=by
    by_cases h:0≤z-r*p
    · exact (sq_le_sq₀ h (mul_pos sp tp).le).mp C
    · exact (lt_of_not_ge h).le.trans (mul_pos sp tp).le
  have ee:calD r z p=(r/z^2)*((z-r*p)/s):=by
    unfold calD;change r/(z*s)-r^2*p/(z^2*s)=_;field_simp [sp.ne',zp.ne']
  rw [ee]
  have q1:(z-r*p)/s≤t:=(div_le_iff₀ sp).mpr (by simpa [mul_comm] using le)
  have q2:0≤L^2*(r/z^2):=by positivity
  have l:=mul_le_mul_of_nonneg_left q1 q2
  have e:L^2*(r/z^2)*t=L^2/z^2*sqrt (r^2*(1+p^2)):=by
    rw [sqrt_mul (sq_nonneg _),sqrt_sq rp];change L^2*(r/z^2)*t=L^2/z^2*(r*t);ring
  rw [e] at l
  unfold density
  rw [←mul_assoc]
  exact l.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith [sq_nonneg q])) (by positivity))
theorem cap_root {R r z0:ℝ}(Rr:r≤R)(rp:0≤r)(zp:0<z0):0<R^2+z0^2-r^2:=by
  nlinarith [(sq_le_sq₀ rp (rp.trans Rr)).mpr Rr,sq_pos_of_pos zp]
def cap (R z0 r:ℝ):ℝ:=sqrt (R^2+z0^2-r^2)
def capD (R z0 r:ℝ):ℝ:= -r/cap R z0 r
theorem actual_cap_jet {R z0 r:ℝ}(rr:r≤R)(rp:0≤r)(zp:0<z0):
    HasDerivAt (cap R z0) (capD R z0 r) r:=by
  have pr:=cap_root rr rp zp
  apply ((((hasDerivAt_pow 2 r).const_sub (R^2+z0^2)).sqrt pr.ne')).congr_deriv
  unfold capD cap
  field_simp [(sqrt_pos.mpr pr).ne'] <;>ring
theorem measured_cap_equality {L R z0 r:ℝ}(rr:r≤R)(rp:0≤r)(zp:0<z0):
    density L r (cap R z0 r) (capD R z0 r) 0=L^2*calD r (cap R z0 r) (capD R z0 r):=by
  let z:=cap R z0 r
  have hp:0<z:=sqrt_pos.mpr (cap_root rr rp zp)
  let s:=sqrt (r^2+z^2)
  have sp:0<s:=sqrt_pos.mpr (by positivity)
  have eq:sqrt (r^2*(1+(-r/z)^2))=r*s/z:=by
    apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    simp only [div_pow,mul_pow]
    have e:s^2=r^2+z^2:=sq_sqrt (by positivity)
    rw [e];field_simp [hp.ne'];ring
  unfold density capD calD
  change L^2/z^2*sqrt (r^2*(1+(-r/z)^2)+0^2)=
    L^2*(r/(z*s)-r^2*(-r/z)/(z^2*s))
  rw [zero_pow (by decide),add_zero,eq]
  field_simp [hp.ne',sp.ne']
  have e:s^2=r^2+z^2:=sq_sqrt (by positivity)
  linear_combination r*L^2*e
#print axioms actual_area_density
#print axioms actual_cal_jet
#print axioms actual_pointwise_calibration
#print axioms actual_cap_jet
#print axioms measured_cap_equality
end AdS5CFT4.Moduli.SchwingerDisk
