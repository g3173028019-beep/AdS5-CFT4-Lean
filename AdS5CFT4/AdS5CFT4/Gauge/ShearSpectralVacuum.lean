import AdS4CFT3.DistantDiskFLMDiracBesselSchlafli
import AdS4CFT3.DistantDiskFLMDiracBesselRecurrence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # Independently sourced and normalized Euclidean vacuum T_xy wave
K is the genuine Schläfli integral, reused from the dimension-free old mathematics.
Its order 2, the radial energy current and the moment 2 here are 5/4 results.
-/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral
open AdS4CFT3.DistantDiskFLM.DiracBessel Real MeasureTheory Filter Set
open scoped Topology
def U (x:ℝ):=x^2*bessel 2 x/2
def V (x:ℝ):= -(x^2*bessel 1 x/2)
theorem vacuum_wave {x:ℝ} (h:0<x):HasDerivAt U (V x) x ∧ HasDerivAt V (U x+3*V x/x) x:=by
  have d:HasDerivAt (fun t:ℝ=>t^2) (2*x) x:=by simpa using hasDerivAt_pow 2 x
  constructor
  · apply ((d.mul (lower_order_derivative h 2)).div_const 2).congr_deriv
    norm_num [V];field_simp [h.ne'];ring
  · apply (((d.mul (upper_order_derivative h 1)).div_const 2).neg).congr_deriv
    norm_num [U,V];field_simp [h.ne'];ring
theorem UV_vacuum : Tendsto U (𝓝[>] 0) (𝓝 1) ∧ Tendsto V (𝓝[>] 0) (𝓝 0):=by
  have k1:=UV_coefficient (ν:=1) (by norm_num)
  have k2:=UV_coefficient (ν:=2) (by norm_num)
  have g2:Gamma 2=1:=by convert Gamma_add_one (s:=(1:ℝ)) one_ne_zero using 1 <;> norm_num [Gamma_one]
  have l1:Tendsto (fun x=>x*bessel 1 x) (𝓝[>] 0) (𝓝 1):=by simpa [Gamma_one] using k1
  have l2:Tendsto (fun x=>x^2*bessel 2 x) (𝓝[>] 0) (𝓝 (2:ℝ)):=by norm_num [g2] at k2;exact k2
  have t:Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  constructor
  · unfold U;simpa using l2.div_const 2
  · have a:=((t.mul l1).div_const 2).neg;norm_num at a;apply a.congr;intro x;unfold V;ring
private theorem K_bound {x:ℝ} (h:1≤x) (ν:ℝ):bessel ν x≤exp (-x/2)*bessel ν (1/2):=by
  unfold bessel;rw [←integral_const_mul]
  apply integral_mono_ae (kernel_integrable (zero_lt_one.trans_le h) ν) ((kernel_integrable (by norm_num) ν).const_mul _)
  filter_upwards with t
  unfold integrand;rw [←mul_assoc,←exp_add];apply mul_le_mul_of_nonneg_right (exp_le_exp.mpr _) (cosh_pos _).le
  nlinarith only [mul_nonneg (show 0≤x-1/2 by linarith) (sub_nonneg.mpr (one_le_cosh t)),h]
theorem IR_K (n:ℕ) (ν:ℝ):Tendsto (fun x:ℝ=>x^n*bessel ν x) atTop (𝓝 0):=by
  have a:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) (1/2) (by norm_num)).mul_const (bessel ν (1/2))
  rw [zero_mul] at a
  apply squeeze_zero_norm' _ a
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x h
  have p:0<x:=by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg p.le _) (bessel_positive p ν).le),Real.rpow_natCast]
  calc _ ≤ x^n*(exp (-x/2)*bessel ν (1/2)):=mul_le_mul_of_nonneg_left (K_bound h _) (pow_nonneg p.le _)
       _ = _ := by ring_nf
def energy (x:ℝ):=U x^2+V x^2
def momentCurrent (x:ℝ):=if x≤0 then -2 else x*U x*V x-2*(U x)^2
theorem moment_current {x:ℝ} (p:0<x):HasDerivAt momentCurrent (x*energy x) x:=by
  obtain ⟨a,b⟩:=vacuum_wave p
  have d:=(((hasDerivAt_id x).mul a).mul b).sub ((a.pow 2).const_mul 2)
  apply (d.congr_deriv (show _=x*energy x by dsimp [energy];field_simp [p.ne'];ring)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds p] with t h;change 0<t at h;simp [momentCurrent,not_le.mpr h]
private theorem ends : ContinuousWithinAt momentCurrent (Ici 0) 0 ∧ Tendsto momentCurrent atTop (𝓝 0):=by
  obtain ⟨a,b⟩:=UV_vacuum
  have t:Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have u:Tendsto U atTop (𝓝 0):=by unfold U;simpa using (IR_K 2 2).div_const 2
  have v:Tendsto (fun x:ℝ=>x*V x) atTop (𝓝 0):=by
    have z:=((IR_K 3 1).div_const 2).neg;norm_num at z;apply z.congr;intro x;unfold V;ring
  constructor
  · have e:Ici (0:ℝ)=insert 0 (Ioi 0):=by
      ext x
      simp only [mem_Ici,mem_insert_iff,mem_Ioi]
      constructor
      · intro h
        rcases h.eq_or_lt with hz|hz
        · exact Or.inl hz.symm
        · exact Or.inr hz
      · rintro (hz|hz) <;>linarith
    rw [e,continuousWithinAt_insert_self]
    change Tendsto _ _ (𝓝 (momentCurrent 0));simp only [momentCurrent,le_refl,ite_true]
    have z:=(((t.mul a).mul b).sub ((a.pow 2).const_mul 2));norm_num at z;apply z.congr'
    filter_upwards [self_mem_nhdsWithin] with x h;change x*U x*V x-2*U x^2=momentCurrent x;simp [momentCurrent,not_le.mpr (show 0<x from h)]
  · have z:=(u.mul v).sub ((u.pow 2).const_mul 2);norm_num at z;apply z.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x h;unfold momentCurrent;rw [if_neg (not_le.mpr h)];ring
theorem physical_moment : IntegrableOn (fun x=>x*energy x) (Ioi 0) ∧ (∫x in Ioi (0:ℝ),x*energy x)=2:=by
  have p:∀x∈Ioi (0:ℝ),0≤x*energy x:=by intro x hx;exact mul_nonneg (le_of_lt hx) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h:=integrableOn_Ioi_deriv_of_nonneg ends.1 (fun _ hx=>moment_current hx) p ends.2
  refine ⟨h,?_⟩;simpa [momentCurrent] using integral_Ioi_of_hasDerivAt_of_tendsto ends.1 (fun _ hx=>moment_current hx) h ends.2
#print axioms vacuum_wave
#print axioms physical_moment
end AdS5CFT4.Gauge.ShearSpectral
