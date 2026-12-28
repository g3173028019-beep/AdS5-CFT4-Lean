import AdS5CFT4.Localization.DiskPairKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
/-! # Actual double worldsheet integral of the selected BF scalar kernel
The disk chart measures dz dφ are finite, while the true area weights
R/z² have been included in the measured kernel. The normalizable z²r²
factor of the independently specified Green function cancels the
apparent boundary singularities. A global parameter-local bound
controls the whole product of disk charts before taking the genuine
far-separation limit d→∞. No sum over KK modes or string coupling
is identified at this stage.
-/
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DiskPairFarLimit
open DiskPairKernel
abbrev Coord:=ℝ×ℝ
abbrev Pair:=Coord×Coord
abbrev line(R:ℝ):Measure ℝ:=volume.restrict (Ioo 0 R)
abbrev coord(R:ℝ):Measure Coord:=(line R).prod (line (2*π))
abbrev pair(R T:ℝ):Measure Pair:=(coord R).prod (coord T)
def region(R:ℝ):Set Coord:=Ioo 0 R ×ˢ Ioo 0 (2*π)
theorem region_meas(R:ℝ):MeasurableSet (region R):=measurableSet_Ioo.prod measurableSet_Ioo
theorem coord_mem(R:ℝ):∀ᵐp∂coord R,p∈region R:=by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (region_meas R)).2
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z Z
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ P
  exact ⟨Z,P⟩
theorem pair_mem(R T:ℝ):∀ᵐp∂pair R T,p∈region R ×ˢ region T:=by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem ((region_meas R).prod (region_meas T))).2
  filter_upwards [coord_mem R] with p P
  filter_upwards [coord_mem T] with q Q
  exact ⟨P,Q⟩
theorem line_mass {R:ℝ}(P:0 ≤ R):(line R).real univ=R:=by
  rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,←Measure.real,Real.volume_real_Ioo_of_le P,sub_zero]
theorem coord_mass {R:ℝ}(P:0 ≤ R):(coord R).real univ=2*π*R:=by
  rw [←Set.univ_prod_univ,measureReal_prod_prod,line_mass P,line_mass (by positivity)]
  ring
theorem pair_mass {R T:ℝ}(P:0 ≤ R)(Q:0 ≤ T):(pair R T).real univ=(2*π*R)*(2*π*T):=by
  rw [←Set.univ_prod_univ,measureReal_prod_prod,coord_mass P,coord_mass Q]
def density(R T e:ℝ)(p:Pair):ℝ:=scaled R T p.1.1 p.2.1 p.1.2 p.2.2 e
theorem meas(R T e:ℝ):Measurable (density R T e):=by unfold density scaled dbar ebar bbar F planeSq x y radius;fun_prop
theorem density_bound {R T:ℝ}(R0:0 < R)(T0:0 < T){p:Pair}(P:p∈region R ×ˢ region T)(e:ℝ):
    0≤density R T e p ∧ density R T e p≤(R*T/(2*π^2))*(1+2*e^2*(R^2+T^2)):=by
  have Z:p.1.1∈Ioo (0:ℝ) R:=P.1.1
  have U:p.2.1∈Ioo (0:ℝ) T:=P.2.1
  have F0:=F_bound (φ:=p.1.2) (ψ:=p.2.2) R0 T0 Z U
  have D:=dbar_bound R T p.1.1 p.2.1 p.1.2 p.2.2 e
  have E:0≤ebar R T p.1.1 p.2.1 p.1.2 p.2.2 e:=by
    unfold ebar;exact add_nonneg (by norm_num) (mul_nonneg (sq_nonneg e) F0.1)
  have D0:0≤dbar R T p.1.1 p.2.1 p.1.2 p.2.2 e:=by linarith
  refine ⟨by unfold density scaled;positivity,?_⟩
  have H:1≤dbar R T p.1.1 p.2.1 p.1.2 p.2.2 e*sqrt (dbar R T p.1.1 p.2.1 p.1.2 p.2.2 e):=
    one_le_mul_of_one_le_of_one_le D (one_le_sqrt.2 D)
  unfold density scaled
  apply (div_le_self (by positivity) H).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold ebar
  nlinarith [mul_le_mul_of_nonneg_left F0.2 (sq_nonneg e)]
theorem density_i {R T:ℝ}(R0:0 < R)(T0:0 < T)(e:ℝ):Integrable (density R T e) (pair R T):=by
  apply (integrable_const ((R*T/(2*π^2))*(1+2*e^2*(R^2+T^2)))).mono' (meas R T e).aestronglyMeasurable
  filter_upwards [pair_mem R T] with p P
  have H:=density_bound R0 T0 P e
  rw [Real.norm_eq_abs,abs_of_nonneg H.1];exact H.2
def scaledIntegral(R T e:ℝ):ℝ:=∫p,density R T e p ∂pair R T
theorem far {R T:ℝ}(R0:0 < R)(T0:0 < T):
    Tendsto (scaledIntegral R T) (𝓝[>] (0:ℝ)) (𝓝 (2*R^2*T^2)):=by
  have H:=tendsto_integral_filter_of_dominated_convergence (μ:=pair R T) (l:=𝓝[>] (0:ℝ))
    (F:=fun e p ↦density R T e p) (f:=fun p:Pair ↦R*T/(2*π^2))
    (fun _ ↦(R*T/(2*π^2))*(1+2*(R^2+T^2)))
    (Eventually.of_forall (fun e ↦(meas R T e).aestronglyMeasurable)) ?_
    (integrable_const _) ?_
  · rw [integral_const,smul_eq_mul,pair_mass R0.le T0.le] at H
    unfold scaledIntegral
    convert H using 2
    field_simp [pi_ne_zero] <;>ring
  · filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with e E U
    filter_upwards [pair_mem R T] with p P
    have H:=density_bound R0 T0 P e
    rw [Real.norm_eq_abs,abs_of_nonneg H.1]
    apply H.2.trans
    have Q:e^2≤1:=pow_le_one₀ E.out.le U.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right Q (show 0≤R^2+T^2 by positivity)]
  · filter_upwards with p
    have H:=zero_cont R T p.1.1 p.2.1 p.1.2 p.2.2
    simpa only [density,zero_value] using H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
def rawE(R T z r φ ψ d:ℝ):ℝ:=d^2+F R T z r φ ψ
def rawD(R T z r φ ψ d:ℝ):ℝ:=(rawE R T z r φ ψ d)^2-(2*z*r)^2
def rawGreen(R T z r φ ψ d:ℝ):ℝ:=
    (z*r)^2*rawE R T z r φ ψ d/(2*π^2*rawD R T z r φ ψ d*sqrt (rawD R T z r φ ψ d))
def areaWeighted(R T d:ℝ)(p:Pair):ℝ:=
    (R/p.1.1^2)*(T/p.2.1^2)*rawGreen R T p.1.1 p.2.1 p.1.2 p.2.2 d
theorem exact_scaling {R T e:ℝ}(E:0 < e){p:Pair}(P:p∈region R ×ˢ region T):
    areaWeighted R T (1/e) p=e^4*density R T e p:=by
  let z:=p.1.1
  let r:=p.2.1
  let φ:=p.1.2
  let ψ:=p.2.2
  have Z:0 < z:=P.1.1.1
  have U:0 < r:=P.2.1.1
  have A:rawE R T z r φ ψ (1/e)=ebar R T z r φ ψ e/e^2:=by
    unfold rawE ebar;field_simp [E.ne'] <;>ring
  have D:rawD R T z r φ ψ (1/e)=dbar R T z r φ ψ e/e^4:=by
    unfold rawD;rw [A];unfold dbar ebar bbar
    field_simp [E.ne'] <;>ring
  have H:0 < dbar R T z r φ ψ e:=(by norm_num : (0:ℝ)<1).trans_le (dbar_bound R T z r φ ψ e)
  change R/z^2*(T/r^2)*rawGreen R T z r φ ψ (1/e)=e^4*scaled R T z r φ ψ e
  unfold rawGreen scaled;rw [A,D,sqrt_div H.le,show sqrt (e^4)=e^2 by rw [show e^4=(e^2)^2 by ring,sqrt_sq (sq_nonneg _)]]
  field_simp [Z.ne',U.ne',E.ne',pi_ne_zero,H.ne',(sqrt_pos.2 H).ne'] <;>ring
def exchange(R T d:ℝ):ℝ:=∫p,areaWeighted R T d p ∂pair R T
theorem exchange_exact {R T e:ℝ}(R0:0 < R)(T0:0 < T)(E:0 < e):
    exchange R T (1/e)=e^4*scaledIntegral R T e:=by
  unfold exchange scaledIntegral
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [pair_mem R T] with p P
  exact exact_scaling E P
theorem far_exchange {R T:ℝ}(R0:0 < R)(T0:0 < T):
    Tendsto (fun e ↦exchange R T (1/e)/e^4) (𝓝[>] (0:ℝ)) (𝓝 (2*R^2*T^2)):=by
  apply (far R0 T0).congr'
  filter_upwards [self_mem_nhdsWithin] with e E
  rw [exchange_exact R0 T0 E.out]
  field_simp [E.out.ne']
#print axioms density_i
#print axioms far
#print axioms exact_scaling
#print axioms far_exchange
end AdS5CFT4.Localization.DiskPairFarLimit
