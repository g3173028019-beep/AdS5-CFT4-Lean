import AdS5CFT4.Perturbative.DefectEasyGreenModes
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Verify the regular endpoint without subtracting two
divergent exponentials by formal Taylor series. The
ordinary derivative of x cosh x−sinh x is x sinh x;
actual right-sided L'Hôpital and the sinh derivative at
zero give the exact x² branch normalization 2/3. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectEasy
open Real Filter Set
open scoped Topology

def numReg(x:ℝ):ℝ:=x*cosh x-sinh x

theorem numReg_jet(x:ℝ):HasDerivAt numReg (x*sinh x) x:=by
  change HasDerivAt (fun y=>y*cosh y-sinh y) (x*sinh x) x
  convert (((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)) using 1
  · rfl
  · change x*sinh x=1*cosh x+x*sinh x-cosh x
    ring

theorem regular_hyperbolic(x:ℝ)(X:0 < x):regular x=2*numReg x/x:=by
  unfold regular mode numReg
  rw [Real.cosh_eq,Real.sinh_eq]
  norm_num
  field_simp [X.ne']
  <;>ring

theorem sinh_slope:Tendsto (fun x=>sinh x/x) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have D:HasDerivAt sinh 1 0:=by simpa using hasDerivAt_sinh 0
  simpa only [zero_add,sinh_zero,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using
    D.tendsto_slope_zero_right

theorem true_regular_ratio:Tendsto (fun x=>regular x/x^2) (𝓝[>] (0:ℝ)) (𝓝 (2/3)):=by
  have C:Continuous numReg:=by unfold numReg;fun_prop
  have D:Tendsto numReg (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [numReg] using (C.tendsto 0).mono_left nhdsWithin_le_nhds
  have B:Tendsto (fun x:ℝ=>x^3) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have C:Continuous (fun x:ℝ=>x^3):=by fun_prop
    simpa using (C.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have S:Tendsto (fun x:ℝ=>x*sinh x/(3*x^2)) (𝓝[>] (0:ℝ)) (𝓝 (1/3)):=by
    apply (sinh_slope.div_const 3).congr'
    filter_upwards [self_mem_nhdsWithin] with x X
    have P:0<x:=X
    field_simp [P.ne']
  have T:=HasDerivAt.lhopital_zero_nhdsGT
    (f:=numReg) (f':=fun x=>x*sinh x) (g:=fun x:ℝ=>x^3) (g':=fun x=>3*x^2)
    (Eventually.of_forall numReg_jet) (Eventually.of_forall (fun x=>by convert (hasDerivAt_id x).pow 3 using 1 <;> first | rfl | norm_num [id]))
    (by filter_upwards [self_mem_nhdsWithin] with x X;have P:0<x:=X;positivity) D B S
  have U:=T.const_mul 2
  rw [show (2:ℝ)*(1/3)=2/3 by ring] at U
  apply U.congr'
  filter_upwards [self_mem_nhdsWithin] with x X
  have P:0<x:=X
  rw [regular_hyperbolic x P]
  field_simp [P.ne']

theorem regular_zero:Tendsto regular (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have P:Tendsto (fun x:ℝ=>x^2) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have C:Continuous (fun x:ℝ=>x^2):=by fun_prop
    simpa using (C.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have T:=true_regular_ratio.mul P
  simp only [mul_zero] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with x X
  have p:0<x:=X
  field_simp [p.ne']

#print axioms true_regular_ratio
#print axioms regular_zero
end AdS5CFT4.Perturbative.DefectEasy
