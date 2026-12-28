import AdS5CFT4.Perturbative.SL2MellinSpin
import AdS5CFT4.Perturbative.FourCuspBasel
/-! # Small real Lorentz spin directly in the planar SYM light-ray Hamiltonian
No Bethe-resolvent or spectral-curve assumption enters this check. Sum the
actual affine dilatation integral on the even-signature two-field primary.
Positive real spin and the Basel majorant control the derivative at zero. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.Mellin
open Real Set Filter MeasureTheory
open scoped Topology
set_option linter.unusedSimpArgs false
def spinMode (s:ℝ) (n:ℕ) (x:ℝ):=x^n*(1-x^s)
def spinCoeff (s:ℝ) (n:ℕ):=1/(FourCusp.Basel.k n*(FourCusp.Basel.k n+s))
theorem spinCoeff_bound {s:ℝ} (S:0≤s) (n:ℕ):
    0≤spinCoeff s n ∧ spinCoeff s n≤1/FourCusp.Basel.k n^2:=by
  have K:=FourCusp.Basel.k_pos n
  unfold spinCoeff;constructor
  · positivity
  · apply one_div_le_one_div_of_le (by positivity);nlinarith [mul_nonneg K.le S]
theorem mode_integral {s:ℝ} (S:0<s) (n:ℕ):
    (∫x in Ioo (0:ℝ) 1,spinMode s n x)=s*spinCoeff s n:=by
  let A:ℝ:=n
  have a:0≤A:=Nat.cast_nonneg n
  have F:IntervalIntegrable (fun x:ℝ=>x^A) volume 0 1:=intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have G:IntervalIntegrable (fun x:ℝ=>x^(A+s)) volume 0 1:=intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have E:EqOn (spinMode s n) (fun x:ℝ=>x^A-x^(A+s)) (Ioo (0:ℝ) 1):=by
    intro x h;unfold spinMode;dsimp only;rw [rpow_add h.1];dsimp [A];rw [rpow_natCast];ring
  have J (v:ℝ) (v0:0≤v):(∫x in (0:ℝ)..1,x^v)=1/(v+1):=by
    rw [integral_rpow (Or.inl (by linarith)),one_rpow,zero_rpow (by linarith),sub_zero]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one E,intervalIntegral.integral_sub F G,J _ a,J _ (by linarith)]
  unfold spinCoeff FourCusp.Basel.k;change 1/(A+1)-1/(A+s+1)=_
  dsimp [A] at *;field_simp (disch:=positivity);ring

theorem harmonic_continuation {s:ℝ} (S:0<s):H s=s*∑'n,spinCoeff s n:=by
  have B:Summable (spinCoeff s):=FourCusp.Basel.basel.summable.of_nonneg_of_le (fun n=>(spinCoeff_bound S.le n).1) (fun n=>(spinCoeff_bound S.le n).2)
  have N n x (h:x∈Ioo (0:ℝ) 1):0≤spinMode s n x:=by
    exact mul_nonneg (pow_nonneg h.1.le n) (sub_nonneg.mpr (rpow_le_one h.1.le h.2.le S.le))
  have T (x:ℝ) (h:x∈Ioo (0:ℝ) 1):HasSum (fun n=>spinMode s n x) (integrand s x):=by
    simpa only [spinMode,integrand,div_eq_inv_mul] using (hasSum_geometric_of_lt_one h.1.le h.2).mul_right (1-x^s)
  have I n:IntegrableOn (spinMode s n) (Ioo (0:ℝ) 1):=by
    apply Integrable.of_integral_ne_zero;rw [mode_integral S];have:=FourCusp.Basel.k_pos n;unfold spinCoeff;positivity
  have J n:(∫x in Ioo (0:ℝ) 1,‖spinMode s n x‖)=s*spinCoeff s n:=by
    rw [←mode_integral S n];exact setIntegral_congr_fun measurableSet_Ioo (fun x h=>Real.norm_of_nonneg (N n x h))
  unfold H;rw [intervalIntegral.integral_of_le zero_le_one,setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
    setIntegral_congr_fun measurableSet_Ioo (fun x h=>(T x h).tsum_eq.symm),
    ←integral_tsum_of_summable_integral_norm I (by simpa only [J] using B.mul_left s)]
  simp only [mode_integral S,tsum_mul_left]
theorem small_spin_limit (lam:ℝ):Tendsto (fun s=>continued lam s/s) (𝓝[>] (0:ℝ)) (𝓝 (lam/12)):=by
  have D:Tendsto (fun s=>∑'n,spinCoeff s n) (𝓝[>] (0:ℝ)) (𝓝 (∑'n,1/FourCusp.Basel.k n^2)):=by
    apply tendsto_tsum_of_dominated_convergence FourCusp.Basel.basel.summable
    · intro n
      have C:ContinuousAt (fun s:ℝ=>1/(FourCusp.Basel.k n*(FourCusp.Basel.k n+s))) 0:=by fun_prop (disch:=positivity [FourCusp.Basel.k_pos n])
      simpa only [spinCoeff,add_zero,pow_two] using C.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with s hs n
      rw [Real.norm_of_nonneg (spinCoeff_bound (le_of_lt hs) n).1];exact (spinCoeff_bound (le_of_lt hs) n).2
  rw [FourCusp.Basel.basel.tsum_eq] at D
  have C:=D.const_mul (lam/(2*π^2))
  rw [show lam/(2*π^2)*(π^2/6)=lam/12 by field_simp [pi_ne_zero];ring] at C
  apply C.congr';filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with s hs
  change 0<s at hs;unfold continued;rw [harmonic_continuation hs];field_simp [hs.ne']
end AdS5CFT4.Perturbative.SL2.Mellin
#print axioms AdS5CFT4.Perturbative.SL2.Mellin.small_spin_limit
