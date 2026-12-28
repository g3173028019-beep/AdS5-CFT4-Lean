import AdS5CFT4.Moduli.DInstantonWilsonCore
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Moduli.DInstantonWilsonExact
open AdS5CFT4.Localization.VacuumStripMath
noncomputable section
def cut(a e:ℝ):ℝ:=(∫ t in e..1,area a t (bs a t))-1/e
theorem actual_cut{a e:ℝ}(ha:0≤a)(he:e∈Ioo (0:ℝ) 1):
 cut a e=cutBranch turnSlope e+a*(∫ t in e..1,turnSlope t):=by
 have C:IntervalIntegrable (fun t=>counterDensity t (turnSlope t)) volume e 1:=
   (intervalIntegrable_iff_integrableOn_Ioo_of_le he.2.le).mpr (slope_admissible.2.mono_set (Ioo_subset_Ioo he.1.le le_rfl))
 have Ic:ContinuousOn (fun t:ℝ=>1/t^2) (Icc e 1):=
   continuousOn_const.div (continuous_id.pow 2).continuousOn (fun t ht=>by change t^2≠0;exact pow_ne_zero 2 (he.1.trans_le ht.1).ne')
 have I:IntervalIntegrable (fun t:ℝ=>1/t^2) volume e 1:=Ic.intervalIntegrable_of_Icc he.2.le
 have U:IntervalIntegrable (fun t=>areaDensity t (turnSlope t)) volume e 1:=by
   apply (C.add I).congr_uIoo
   intro t ht;rw [uIoo_of_le he.2.le] at ht
   change counterDensity t (turnSlope t)+1/t^2=areaDensity t (turnSlope t)
   rw [induced_area (he.1.trans ht.1)];unfold counterDensity;ring
 have V:IntervalIntegrable turnSlope volume e 1:=(intervalIntegrable_iff_integrableOn_Ioo_of_le he.2.le).mpr (slope_integrable.mono_set (Ioo_subset_Ioo he.1.le le_rfl))
 have E:(∫ t in e..1,area a t (bs a t))=∫ t in e..1,areaDensity t (turnSlope t)+a*turnSlope t:=
   intervalIntegral.integral_congr_Ioo_of_le he.2.le (fun t ht=>actual_density_split ha ⟨he.1.trans ht.1,ht.2⟩)
 unfold cut cutBranch
 rw [E,intervalIntegral.integral_add U (V.const_mul a),intervalIntegral.integral_const_mul];ring
lemma tail_limit:Tendsto (fun e:ℝ=>∫ t in e..1,turnSlope t) (𝓝[>]0) (𝓝 widthConstant):=by
 have I:IntegrableOn turnSlope (uIcc (0:ℝ) 1):=by rw [uIcc_of_le zero_le_one,integrableOn_Icc_iff_integrableOn_Ioo];exact slope_integrable
 have C:=intervalIntegral.continuousOn_primitive_interval_left I
 have T:ContinuousWithinAt (fun e=>∫ t in e..1,turnSlope t) (Icc (0:ℝ) 1) 0:=by simpa [uIcc_of_le zero_le_one] using C 0 left_mem_uIcc
 have L:Tendsto (fun e:ℝ=>∫t in e..1,turnSlope t) (𝓝[>]0) (𝓝 (∫t in (0:ℝ)..1,turnSlope t)):=by
   apply T.tendsto.mono_left;apply nhdsWithin_le_iff.mpr
   filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num:(0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with t ht h1
   exact ⟨ht.le,h1.le⟩
 simpa [widthConstant,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] using L
theorem true_ren_limit{a:ℝ}(ha:0≤a):Tendsto (cut a) (𝓝[>]0) (𝓝 ((a-1)*widthConstant)):=by
 have H:=(regulated_branch_limit slope_admissible).add (tail_limit.const_mul a)
 rw [exact_branch_area,show 1-widthConstant-1+a*widthConstant=(a-1)*widthConstant by ring] at H
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num:(0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with e he h1
 exact (actual_cut ha ⟨he,h1⟩).symm
/-- Physical continuation of the radial branch and independent scale read. -/
def width(Q Z:ℝ):ℝ:=2*widthConstant*Z*f (Q*Z^4) 1
def Eren(Q Z:ℝ):ℝ:=2*widthConstant*(Q*Z^3-1/Z)
def xBranch(Q Z t:ℝ):ℝ:=Z*f (Q*Z^4) 1*(profile t-widthConstant)
theorem actual_branch{Q Z t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
 HasDerivAt (xBranch Q Z) (Z*bs (Q*Z^4) t) t:=by
 unfold xBranch bs
 apply (((profile_derivative ht).sub_const widthConstant).const_mul _).congr_deriv
 ring
theorem endpoints(Q Z:ℝ):xBranch Q Z 0= -width Q Z/2 ∧ xBranch Q Z 1=0:=by
 unfold xBranch width;rw [profile_endpoints.1,profile_endpoints.2];constructor <;>ring
theorem physical_ren{Q Z:ℝ}(Q0:0≤Q)(Zp:0<Z):
 Tendsto (fun e=>2*cut (Q*Z^4) e/Z) (𝓝[>]0) (𝓝 (Eren Q Z)):=by
 have H:=((true_ren_limit (a:=Q*Z^4) (by positivity)).const_mul 2).div_const Z
 unfold Eren
 convert H using 1 <;>field_simp [Zp.ne'] <;>ring
theorem actual_z_branch{Q Z z:ℝ}(Zp:0<Z)(hz:z∈Ioo 0 Z):
 HasDerivAt (fun z=>xBranch Q Z (z/Z)) (bs (Q*Z^4) (z/Z)) z:=by
 have ht:z/Z∈Ioo 0 1:=⟨div_pos hz.1 Zp,(div_lt_iff₀ Zp).mpr (by simpa using hz.2)⟩
 apply ((actual_branch (Q:=Q) (Z:=Z) ht).comp z ((hasDerivAt_id' z).div_const Z)).congr_deriv
 field_simp [Zp.ne']
#print axioms actual_cut
#print axioms true_ren_limit
#print axioms actual_branch
#print axioms physical_ren
#print axioms actual_z_branch
end
end AdS5CFT4.Moduli.DInstantonWilsonExact
