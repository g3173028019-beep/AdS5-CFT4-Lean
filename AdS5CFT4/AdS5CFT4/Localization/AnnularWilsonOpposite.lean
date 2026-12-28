import AdS5CFT4.Localization.AnnularWilsonSignedClosed
import AdS5CFT4.Localization.AnnularWilsonTraceless
import Mathlib.Analysis.Normed.Group.FunctionSeries
/-! The opposite-source divided expression has a genuinely removable
point. The signed summed cylinder is continuous on every bounded
source interval by the actual positive angular/Bessel majorant.
The SU(N) limit removes the same single U(1) mode for either sign. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.Annular
open JointHermite

theorem bessel_term_abs(u:ℝ)(d j:ℕ):|besselTerm u d j|=besselTerm |u| d j:=by
  unfold besselTerm
  simp only [abs_div,abs_pow,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j.factorial),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (d+j).factorial)]
theorem bessel_monotone{u v:ℝ}(U:0≤u)(H:u≤v)(d:ℕ):besselI u d≤besselI v d:=by
  unfold besselI
  apply (bessel_summable U d).tsum_le_tsum _ (bessel_summable (U.trans H) d)
  intro j;unfold besselTerm
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ U H _) (by positivity)

theorem bessel_continuousOn(d:ℕ)(R:ℝ)(H:0≤R):ContinuousOn (fun u↦besselI u d) (Icc (-R) R):=by
  unfold besselI
  apply continuousOn_tsum (fun j↦(show Continuous (fun u:ℝ↦besselTerm u d j) by unfold besselTerm;fun_prop).continuousOn)
    (bessel_summable H d)
  intro j u U
  rw [Real.norm_eq_abs,bessel_term_abs]
  unfold besselTerm
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg u) (abs_le.mpr U) _) (by positivity)

theorem bessel_continuous(d:ℕ):Continuous (fun u↦besselI u d):=by
  rw [continuous_iff_continuousAt]
  intro u
  let R:=|u|+1
  have H:0≤R:=by unfold R;positivity
  have J:u∈Ioo (-R) R:=by unfold R;constructor <;> linarith [le_abs_self u,neg_abs_le u]
  exact ((bessel_continuousOn d R H) u ⟨J.1.le,J.2.le⟩).continuousAt (Icc_mem_nhds J.1 J.2)

theorem signed_cylinder_continuousOn(u R:ℝ)(H:0≤R):ContinuousOn (besselCylinder u) (Icc (-R) R):=by
  unfold besselCylinder
  apply continuousOn_tsum
    (fun k↦((bessel_continuous (k+1)).const_mul (((k:ℝ)+1)*besselI u (k+1))).continuousOn)
    (signed_bessel_summable |u| R)
  intro k v V
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(k:ℝ)+1),bessel_abs_value,bessel_abs_value]
  exact mul_le_mul_of_nonneg_left (bessel_monotone (abs_nonneg v) (abs_le.mpr V) _)
    (mul_nonneg (by positivity) (tsum_nonneg (fun j↦by unfold besselTerm;positivity)))

theorem signed_cylinder_continuous(u:ℝ):Continuous (besselCylinder u):=by
  rw [continuous_iff_continuousAt]
  intro v
  let R:=|v|+1
  have H:0≤R:=by unfold R;positivity
  have J:v∈Ioo (-R) R:=by unfold R;constructor <;> linarith [le_abs_self v,neg_abs_le v]
  exact ((signed_cylinder_continuousOn u R H) v ⟨J.1.le,J.2.le⟩).continuousAt (Icc_mem_nhds J.1 J.2)

theorem opposite_divided_limit{u:ℝ}(U:0<u):
    Tendsto (fun v:ℝ↦u*v/(u+v)*(besselI u 0*besselI v 1+besselI v 0*besselI u 1))
      (𝓝[≠] (-u)) (𝓝 (u*besselI u 0*besselI u 1-2*u^2*(besselI u 0^2-besselI u 1^2))):=by
  have H:=((signed_cylinder_continuous u).continuousAt (x:=-u)).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=({-u}:Set ℝ)ᶜ))
  rw [opposite_closed U] at H
  apply H.congr'
  have N:∀ᶠv:ℝ in 𝓝[≠] (-u),v≠0:=
    nhdsWithin_le_nhds (eventually_ne_nhds (neg_ne_zero.mpr U.ne'))
  filter_upwards [N,self_mem_nhdsWithin] with v V W
  exact signed_closed U.ne' V (by have J:v≠ -u:=W;intro E;apply J;linarith)

private theorem signed_one_lim(u:ℝ):
    Tendsto (fun n:ℕ↦wilson (n+2) (u*scale (n+2))) atTop (𝓝 (besselRatio (u^2))):=by
  have H:=(wilson_planar_limit (u^2) (sq_nonneg u)).comp (tendsto_add_atTop_nat 2)
  apply H.congr
  intro n
  change wilson (n+2) (sqrt (u^2/((n+2:ℕ):ℝ)))=_
  rw [wilson_associated,wilson_associated,mul_pow,sq_sqrt (by positivity)]
  unfold scale
  rw [inv_pow,sq_sqrt (by positivity)]
  simp only [div_eq_mul_inv]

theorem actual_signed_SU(u v:ℝ):
    Tendsto (fun n:ℕ↦wilsonConnectedSU n u v) atTop
      (𝓝 (besselCylinder u v-besselI u 1*besselI v 1)):=by
  have T:Tendsto (fun n:ℕ↦1/(n+2:ℝ)^2) atTop (𝓝 0):=by
    simpa [Function.comp_def,div_pow] using
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 2)).pow 2
  have A:Tendsto (fun n:ℕ↦exp (-(u+v)^2/(2*(n+2:ℝ)^2))) atTop (𝓝 1):=by
    have H:=(T.const_mul (-(u+v)^2/2)).rexp
    simp only [mul_zero,exp_zero] at H
    exact H.congr (fun n↦congrArg exp (by
      have P:(n+2:ℝ)≠0:=by positivity
      field_simp [P] <;> ring))
  have B:=(center_diff_limit u v).comp (tendsto_add_atTop_nat 2)
  have H:=(A.mul (actual_signed_bessel_series u v)).add ((B.mul (signed_one_lim u)).mul (signed_one_lim v))
  have J:1*besselCylinder u v+(-u*v)*besselRatio (u^2)*besselRatio (v^2)=
      besselCylinder u v-besselI u 1*besselI v 1:=by rw [bessel_first,bessel_first];ring
  rw [J] at H
  apply H.congr
  intro n
  simp only [Function.comp_def,Nat.cast_add,Nat.cast_ofNat]
  exact (exact_scaled n u v).symm

theorem actual_SU_opposite{u:ℝ}(U:0<u):
    Tendsto (fun n:ℕ↦wilsonConnectedSU n u (-u)) atTop
      (𝓝 (u*besselI u 0*besselI u 1-2*u^2*(besselI u 0^2-besselI u 1^2)+besselI u 1^2)):=by
  have H:=actual_signed_SU u (-u)
  rw [opposite_closed U,bessel_negative] at H
  norm_num at H
  convert H using 1 <;> ring

#print axioms opposite_divided_limit
#print axioms actual_signed_SU
#print axioms actual_SU_opposite
end AdS5CFT4.Localization.Annular
