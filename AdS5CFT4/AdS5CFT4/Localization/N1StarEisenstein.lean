import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
/-! # Genuine quasimodular E₂ input to the massive-vacuum superpotential
Mathlib supplies the actual symmetric Eisenstein lattice sum, convergent
divisor-sum q-expansion and the genuine anomalous S transform (obtained
there from interchange of ordered symmetric sums). We reuse those
theorems, not a function satisfying postulated modular axioms.
Recover the first nonconstant q-coefficient as a true limit of a
shifted convergent expansion, and cancel the S anomaly in the selected
scaled difference. No physical quantum superpotential theorem yet.
-/
noncomputable section
open UpperHalfPlane EisensteinSeries ModularGroup Filter
open scoped Topology Real MatrixGroups
namespace AdS5CFT4.Localization.N1StarEisenstein
open Complex

def q(z:ℍ):ℂ:=Function.Periodic.qParam 1 z
theorem q_ne(z:ℍ):q z≠0:=Function.Periodic.qParam_ne_zero _
theorem q_limit:Tendsto q atImInfty (𝓝 0):=qParam_tendsto_atImInfty one_pos

def coeff(n:ℕ):ℂ:=if n=0 then 1 else -24*(ArithmeticFunction.sigma 1 n:ℂ)
theorem actual_expansion(z:ℍ):HasSum (fun n:ℕ↦coeff n*q z^n) (E2 z):=by
  simpa [coeff,q,Function.Periodic.qParam,smul_eq_mul] using (hasSum_qExpansion_E2 (z:=z))
theorem shifted_expansion(z:ℍ):
    HasSum (fun n:ℕ↦coeff (n+1)*q z^n) ((E2 z-1)/q z):=by
  have H:= (hasSum_nat_add_iff' 1).mpr (actual_expansion z)
  simp only [Finset.sum_range_one,pow_zero,mul_one] at H
  rw [show coeff 0=1 by simp [coeff]] at H
  have G:=H.mul_left (q z)⁻¹
  convert G using 1
  · funext n
    rw [pow_succ]
    field_simp [q_ne z]
    <;> ring
  · simp [div_eq_mul_inv,mul_comm]
theorem first_q_limit:Tendsto (fun z:ℍ↦(E2 z-1)/q z) atImInfty (𝓝 (-24)):=by
  have H:=tendsto_atImInfty_of_hasSum_qExpansion (h:=1) (c:=fun n:ℕ ↦coeff (n+1)) one_pos
    (f:=fun z:ℍ↦(E2 z-1)/q z) (fun z↦by simpa [q,smul_eq_mul] using shifted_expansion z)
  simpa [coeff,ArithmeticFunction.sigma_one] using H

def affine(a b:ℝ)(A:0<a)(z:ℍ):ℍ:=
  ⟨(a:ℂ)*(z:ℂ)+b,by
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact mul_pos A z.im_pos⟩
theorem affine_im(a b:ℝ)(A:0<a)(z:ℍ):(affine a b A z).im=a*z.im:=by
  change Complex.im ((a:ℂ)*(z:ℂ)+b)=a*z.im
  simp [Complex.mul_im]
theorem affine_infty(a b:ℝ)(A:0<a):Tendsto (affine a b A) atImInfty atImInfty:=by
  rw [atImInfty,tendsto_comap_iff]
  simp only [Function.comp_def,affine_im]
  have H:Tendsto UpperHalfPlane.im atImInfty atTop:=tendsto_comap
  exact H.const_mul_atTop A

/-- True normalization of Mathlib's actual lattice-derived S transform. -/
theorem genuine_S(z:ℍ):
    E2 (S • z)=(z:ℂ)^2*E2 z-6*Complex.I*(z:ℂ)/Real.pi:=by
  have H:=G2_S_transform z
  have N:(z:ℂ)≠0:=z.ne_zero
  have P:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  unfold E2
  simp only [Pi.smul_apply,smul_eq_mul,riemannZeta_two]
  field_simp [N] at H
  field_simp [P]
  linear_combination -H

theorem dilate_S(a:ℝ)(A:0<a)(z:ℍ):
    affine a 0 A (S • z)=S • affine a⁻¹ 0 (inv_pos.mpr A) z:=by
  apply UpperHalfPlane.ext
  simp only [affine,modular_S_smul,UpperHalfPlane.coe_mk,Complex.ofReal_zero,add_zero,Complex.ofReal_inv]
  field_simp [z.ne_zero,Complex.ofReal_ne_zero.mpr A.ne']
  <;>ring

def difference(a b:ℝ)(A:0<a)(z:ℍ):ℂ:=E2 z-(a:ℂ)*E2 (affine a b A z)
theorem constant_term(a b:ℝ)(A:0<a):
    Tendsto (difference a b A) atImInfty (𝓝 (1-(a:ℂ))):=by
  have T:=tendsto_E2_atImInfty.sub ((tendsto_E2_atImInfty.comp (affine_infty a b A)).const_mul (a:ℂ))
  change Tendsto (fun z:ℍ↦E2 z-(a:ℂ)*E2 (affine a b A z)) atImInfty (𝓝 (1-(a:ℂ)))
  simpa [Function.comp_def] using T
theorem cancel_anomaly(a:ℝ)(A:0<a)(z:ℍ):
    difference a 0 A (S • z)=(z:ℂ)^2*difference a⁻¹ 0 (inv_pos.mpr A) z:=by
  unfold difference
  rw [dilate_S,genuine_S,genuine_S]
  simp only [affine,UpperHalfPlane.coe_mk,Complex.ofReal_zero,add_zero,Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr A.ne',Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  <;>ring

#print axioms shifted_expansion
#print axioms first_q_limit
#print axioms genuine_S
#print axioms cancel_anomaly
end AdS5CFT4.Localization.N1StarEisenstein
