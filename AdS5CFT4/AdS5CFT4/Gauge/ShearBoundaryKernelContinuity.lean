import AdS5CFT4.Gauge.ShearComplexKernelParameter
/-! Close the retarded-frequency boundary at Re q=0 for the actual
Jost kernel. No uniform bounded optical radius is presumed:
parameter variation is Lipschitz with a factor proportional to the
true positive optical gap; the separate uniform bound by two permits
domination up to the horizon. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter MeasureTheory RealFrequency
open scoped Topology
theorem closed_damp_norm {q:ℂ} {u:ℝ} (hq:0≤q.re) (hu:0≤u):
    ‖dampExponent q u‖≤1:=by
  unfold dampExponent;rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact neg_nonpos.mpr (mul_nonneg hq hu)
theorem closed_half_convex:Convex ℝ {q:ℂ|0≤q.re}:=by
  intro q hq z hz a b ha hb hab
  change 0≤(a•q+b•z).re
  simp only [Complex.add_re,Complex.smul_re]
  exact add_nonneg (mul_nonneg ha hq) (mul_nonneg hb hz)
theorem damp_boundary_Lipschitz {q z:ℂ} {u:ℝ} (hq:0≤q.re) (hz:0≤z.re) (hu:0≤u):
    ‖dampExponent q u-dampExponent z u‖≤u*‖q-z‖:=by
  have D (w:ℂ):HasDerivAt (fun a:ℂ=>dampExponent a u) (-(u:ℂ)*dampExponent w u) w:=by
    unfold dampExponent
    apply ((((hasDerivAt_id w).mul_const (u:ℂ)).neg).cexp).congr_deriv
    simp only [Pi.neg_apply,id_eq]
    rw [mul_comm w (u:ℂ)]
    ring
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f':=fun w=>-(u:ℂ)*dampExponent w u) (fun w _=>(D w).hasDerivWithinAt) _ closed_half_convex hz hq
  intro w hw
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
  exact mul_le_of_le_one_right hu (closed_damp_norm hw hu)
theorem closed_kernel_bound {q:ℂ} (hq:0≤q.re) (B:Band) {t y:ℝ} (ht:t∈Icc (0:ℝ) 1) (hy:y∈Icc (0:ℝ) 1) (p:t≤y):
    ‖actualKernel q B t y‖≤1:=by
  by_cases e:y<1
  · rw [kernel_exact q B e];exact closed_damp_norm hq (gap_nonneg B ht hy p e)
  · simp [actualKernel,decayC,e]
theorem opticalGap_upper (B:Band) {t y:ℝ} (ht:t∈Icc (0:ℝ) 1) (hy:y∈Icc (0:ℝ) 1) (p:t≤y) (e:y<1):
    opticalGap B t y≤2*|T (rad B y)|:=by
  have r:=rad_interior B (p.trans_lt e)
  have n:0≤T (rad B t):=r.1.le.trans (T_ge r)
  unfold opticalGap;linarith [le_abs_self (T (rad B y))]
theorem boundary_kernel_change {q z:ℂ} (hq:0≤q.re) (hz:0≤z.re) (B:Band) {t y:ℝ}
    (ht:t∈Icc (0:ℝ) 1) (hy:y∈Icc (0:ℝ) 1) (p:t≤y):
    ‖actualKernel q B t y-actualKernel z B t y‖≤min 2 (2*|T (rad B y)| * ‖q-z‖):=by
  apply le_min
  · exact (norm_sub_le _ _).trans (by linarith [closed_kernel_bound hq B ht hy p,closed_kernel_bound hz B ht hy p])
  · by_cases e:y<1
    · rw [kernel_exact _ B e,kernel_exact _ B e]
      exact (damp_boundary_Lipschitz hq hz (gap_nonneg B ht hy p e)).trans
        (mul_le_mul_of_nonneg_right (opticalGap_upper B ht hy p e) (norm_nonneg _))
    · simp [actualKernel,decayC,e];positivity
#print axioms damp_boundary_Lipschitz
#print axioms boundary_kernel_change
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

