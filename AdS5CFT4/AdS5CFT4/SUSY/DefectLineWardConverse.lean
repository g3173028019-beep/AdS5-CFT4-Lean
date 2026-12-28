import AdS5CFT4.SUSY.DefectLineWardSolve
/-! Converse: every twice-differentiable reduced function and
constant gives a solution. In particular the entire continuous
family of blocks is allowed by Ward alone; the OPE spectrum and
Casimir equations provide independent physical constraints. -/
noncomputable section
open Real Set
namespace AdS5CFT4.SUSY.DefectLine

theorem out0_jet(f:ℝ→ℝ){x:ℝ}(hx:x≠0)(hf:DifferentiableAt ℝ f x)
 (hdf:DifferentiableAt ℝ (deriv f) x):
 HasDerivAt (out0 f) (2*deriv f x/x-2*f x/x^2-deriv (deriv f) x) x:=by
 have R:HasDerivAt (fun t:ℝ=>t⁻¹) (-1/x^2) x:=by simpa [div_eq_mul_inv] using (hasDerivAt_inv hx)
 have H:=((hf.hasDerivAt.mul R).const_mul 2).sub hdf.hasDerivAt
 convert H using 1
 · funext t;unfold out0;simp only [Pi.mul_apply,Pi.sub_apply];ring
 · field_simp [hx];ring
theorem out1_jet(f:ℝ→ℝ){x:ℝ}(hf:DifferentiableAt ℝ f x)
 (hdf:DifferentiableAt ℝ (deriv f) x):
 HasDerivAt (out1 f) (x*deriv (deriv f) x) x:=by
 have H:=hf.hasDerivAt.neg.add ((hasDerivAt_id x).mul hdf.hasDerivAt)
 convert H using 1
 · rfl
 · simp only [id_eq,one_mul];ring
theorem out2_jet(F:ℝ)(f:ℝ→ℝ){x:ℝ}(hdf:DifferentiableAt ℝ (deriv f) x):
 HasDerivAt (out2 F f) (2*x*(F-deriv f x)-x^2*deriv (deriv f) x) x:=by
 have H:=((hasDerivAt_id x).pow 2).mul ((hasDerivAt_const x F).sub hdf.hasDerivAt)
 convert H using 1
 · rfl
 · simp only [id_eq,Pi.pow_apply,Pi.sub_apply,Nat.reduceSub,pow_one,one_mul,zero_sub];ring

theorem arbitrary_Ward(F:ℝ)(f:ℝ→ℝ){x:ℝ}(hx:x≠0)(hf:DifferentiableAt ℝ f x)
 (hdf:DifferentiableAt ℝ (deriv f) x):WardAt (out0 f) (out1 f) (out2 F f) x:=by
 have A0:=out0_jet f hx hf hdf
 have A1:=out1_jet f hf hdf
 have A2:=out2_jet F f hdf
 apply (ward_iff_coeffs _ _ _ hx A0.differentiableAt A1.differentiableAt A2.differentiableAt).mpr
 constructor
 · rw [p0,A0.deriv,A1.deriv,out1]
   field_simp [hx]
   <;>ring
 · rw [p1,A1.deriv,A2.deriv,out2]
   ring

#print axioms arbitrary_Ward
end AdS5CFT4.SUSY.DefectLine
