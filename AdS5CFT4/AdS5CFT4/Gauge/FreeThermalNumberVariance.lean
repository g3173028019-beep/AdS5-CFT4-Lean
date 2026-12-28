import AdS5CFT4.Gauge.FreeThermalPair
/-! Exact thermal fluctuation of the diagonal number-conserving part
of the free stress operator, independent of its pair continuum.
No finite collision rate is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.FreeThermal
open Real Filter
open scoped BigOperators
def varB (z:ℝ):ℝ:=(∑' n:ℕ,probB z n*(n:ℝ)^2)-occB z^2
def varF (z:ℝ):ℝ:=(∑ n:Fin 2,probF z n*(n.val:ℝ)^2)-occF z^2
theorem secondMomentB {z:ℝ} (p:0<z) (q:z<1):
    HasSum (fun n:ℕ=>probB z n*(n:ℝ)^2) (z*(1+z)/(1-z)^2):=by
  have h:‖z‖<1:=by simpa [Real.norm_eq_abs,abs_of_pos p] using q
  have A:HasSum (fun n:ℕ=>(n:ℝ)^2*z^n) (z*(1+z)/(1-z)^3):=hasSum_sq_mul_geometric_of_norm_lt_one h
  convert A.mul_left (1-z) using 1
  · funext n;unfold probB;ring
  · field_simp [(sub_pos.mpr q).ne'] <;>ring
theorem varianceB {z:ℝ} (p:0<z) (q:z<1):varB z=occB z*(1+occB z):=by
  unfold varB;rw [(secondMomentB p q).tsum_eq];unfold occB
  field_simp [(sub_pos.mpr q).ne'] <;>ring
theorem varianceF {z:ℝ} (p:0<z):varF z=occF z*(1-occF z):=by
  norm_num [varF,Fin.sum_univ_two,probF,occF]
  field_simp [show 1+z≠0 by positivity] <;>ring
def nB (k x:ℝ):ℝ:=1/(Real.exp (k*x)-1)
def nF (k x:ℝ):ℝ:=1/(Real.exp (k*x)+1)
def vB (k x:ℝ):ℝ:=nB k x*(1+nB k x)
def vF (k x:ℝ):ℝ:=nF k x*(1-nF k x)
theorem fluctuation_gibbs {T E:ℝ} (t:0<T) (e:0<E):
    varB (gibbs T E)=vB T⁻¹ E ∧ varF (gibbs T E)=vF T⁻¹ E:=by
  obtain ⟨p,q⟩:=gibbs_mem t e
  rw [varianceB p q,varianceF p,occB_physical t e,occF_physical t e]
  unfold vB vF nB nF
  rw [show T⁻¹*E=E/T by ring]
  constructor <;>rfl
theorem nB_nonneg {k x:ℝ} (hk:0<k) (hx:0<x):0≤nB k x:=one_div_nonneg.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hk hx))).le
theorem nF_range (k x:ℝ):0≤nF k x ∧ nF k x≤1:=by
  unfold nF;have p:=Real.exp_pos (k*x);exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
theorem vB_nonneg {k x:ℝ} (hk:0<k) (hx:0<x):0≤vB k x:=mul_nonneg (nB_nonneg hk hx) (by linarith [nB_nonneg hk hx])
theorem vF_nonneg (k x:ℝ):0≤vF k x:=mul_nonneg (nF_range k x).1 (sub_nonneg.mpr (nF_range k x).2)
theorem nB_d {k x:ℝ} (hk:0<k) (hx:0<x):HasDerivAt (nB k) (-k*vB k x) x:=by
  let e:=Real.exp (k*x)
  have p:0<e-1:=sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hk hx))
  have D:=(((hasDerivAt_id' x).const_mul k).exp).sub_const 1
  apply ((hasDerivAt_const x (1:ℝ)).fun_div D p.ne').congr_deriv
  unfold vB nB
  change (0*(e-1)-1*(e*(k*1)))/(e-1)^2= -k*(1/(e-1)*(1+1/(e-1)))
  field_simp [p.ne'] <;>ring
theorem nF_d (k x:ℝ):HasDerivAt (nF k) (-k*vF k x) x:=by
  let e:=Real.exp (k*x)
  have p:0<e+1:=by unfold e;positivity
  have D:=(((hasDerivAt_id' x).const_mul k).exp).add_const 1
  apply ((hasDerivAt_const x (1:ℝ)).fun_div D p.ne').congr_deriv
  unfold vF nF
  change (0*(e+1)-1*(e*(k*1)))/(e+1)^2= -k*(1/(e+1)*(1-1/(e+1)))
  field_simp [p.ne'] <;>ring
#print axioms fluctuation_gibbs
#print axioms nB_d
#print axioms nF_d
end AdS5CFT4.Gauge.FreeThermal

