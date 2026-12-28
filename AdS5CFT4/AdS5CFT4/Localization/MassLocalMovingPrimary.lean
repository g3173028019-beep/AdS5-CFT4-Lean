import AdS5CFT4.Localization.MassLocalGramJet
import AdS5CFT4.Localization.MassLocalLinear
/-! # The moving subtraction is the actual measured sphere-primary norm
Construct the lower-overlap coefficients with the true finite
Gram inverse, subtract their polynomial linear combination, and verify
all lower overlaps and the norm by the actual massive linear readout.
The derivative result now applies to this moving source, not simply
to a formal adjugate expression.
-/
noncomputable section
open Real MeasureTheory Filter Finset Set Matrix MvPolynomial
open scoped Topology Matrix
namespace AdS5CFT4.Localization.MassLocal
variable{ι:Type*}[Fintype ι][DecidableEq ι]

def coeffs{N:ℕ}(B:ι→Poly N)(p:Poly N)(s m:ℝ):ι→ℝ:=
  (gram B s m)⁻¹ *ᵥ cross B p s m

def primary{N:ℕ}(B:ι→Poly N)(p:Poly N)(s m:ℝ):Poly N:=
  p-∑i,coeffs B p s m i•B i

theorem coeffs_solve{N:ℕ}(B:ι→Poly N)(p:Poly N)(s m:ℝ)(D:(gram B s m).det≠0):
    gram B s m *ᵥ coeffs B p s m=cross B p s m:=by
  unfold coeffs
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr D),Matrix.one_mulVec]

theorem primary_lower{N:ℕ}(B:ι→Poly N)(p:Poly N)(s m:ℝ)
    (H:m∈Icc (-1:ℝ) 1)(D:(gram B s m).det≠0)(i:ι):
    localMoment (B i*primary B p s m) s m=0:=by
  let R:=readout (N:=N) s m H
  change R (B i*primary B p s m)=0
  unfold primary
  rw [mul_sub,map_sub,mul_sum,map_sum]
  simp_rw [mul_smul_comm,map_smul,smul_eq_mul]
  change cross B p s m i-(∑j,coeffs B p s m j*gram B s m i j)=0
  have E:=congrFun (coeffs_solve B p s m D) i
  rw [Matrix.mulVec_apply_eq_sum] at E
  simpa only [mul_comm (coeffs B p s m _),E,sub_self]

theorem correction_coeffs{N:ℕ}(B:ι→Poly N)(p:Poly N)(s m:ℝ):
    ∑i,coeffs B p s m i*cross B p s m i=correction B p s m:=by
  unfold correction numerator coeffs
  simp only [Matrix.mulVec_apply_eq_sum,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  simp only [sum_mul,div_eq_mul_inv]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem primary_actual_norm{N:ℕ}(B:ι→Poly N)(p:Poly N)(s m:ℝ)
    (H:m∈Icc (-1:ℝ) 1)(D:(gram B s m).det≠0):
    localMoment (primary B p s m*primary B p s m) s m=movingNorm B p s m:=by
  let R:=readout (N:=N) s m H
  let q:=primary B p s m
  have P(i:ι):R (B i*q)=0:=primary_lower B p s m H D i
  have E:R (q*q)=R (p*q):=by
    change R ((p-∑i,coeffs B p s m i•B i)*q)=_
    rw [sub_mul,map_sub,sum_mul,map_sum]
    simp_rw [smul_mul_assoc,map_smul,smul_eq_mul,P,mul_zero,sum_const_zero,sub_zero]
  change R (q*q)=_
  rw [E]
  change R (p*(p-∑i,coeffs B p s m i•B i))=_
  rw [mul_sub,map_sub,mul_sum,map_sum]
  simp_rw [mul_smul_comm,map_smul,smul_eq_mul,mul_comm p]
  change norm0 p s m-(∑i,coeffs B p s m i*cross B p s m i)=movingNorm B p s m
  rw [correction_coeffs,movingNorm]

/-- Genuine orthogonalized local two-point normalization, including a
mass-dependent subtraction of the lower-charge sphere mixings. -/
theorem primary_actual_second{N:ℕ}(B:ι→Poly N)(p:Poly N)(s:ℝ)
    (O:∀i,cross B p s 0 i=0)(D:(gram B s 0).det≠0):
    HasDerivAt (deriv (fun m↦localMoment (primary B p s m*primary B p s m) s m))
      (localCurvature (p*p) s) 0:=by
  have H:(0:ℝ)∈Ioo (-1:ℝ) 1:=by norm_num
  have E:(fun m↦localMoment (primary B p s m*primary B p s m) s m)=ᶠ[𝓝 (0:ℝ)]movingNorm B p s:=by
    filter_upwards [Icc_mem_nhds H.1 H.2,gram_nonzero_near B s D] with m G J
    exact primary_actual_norm B p s m G J
  exact (moving_norm_jet B p s O D).second.congr_of_eventuallyEq E.deriv

#print axioms primary_lower
#print axioms primary_actual_norm
#print axioms primary_actual_second
end AdS5CFT4.Localization.MassLocal
