import AdS5CFT4.Moduli.CoulombThresholdPhase
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! The actual positive massive scalar-pair spectral density has a
finite second inverse invariant-mass moment. Compute it by a genuine
improper integral, not by assigning the D3 harmonic power. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open Real Filter Set MeasureTheory
open scoped Topology
def inverseT(a s:ℝ):ℝ:=sqrt (1-a/s)
def invPrim(a s:ℝ):ℝ:=2/a^2*((inverseT a s)^3/3-(inverseT a s)^5/5)
lemma invT_jet{a s:ℝ}(ap:0<a)(H:a<s):
 HasDerivAt (inverseT a) (a/(2*s^2*inverseT a s)) s:=by
 have sp:0<s:=ap.trans H
 have P:0<1-a/s:=sub_pos.mpr ((div_lt_one sp).mpr H)
 have F:=((hasDerivAt_const s a).div (hasDerivAt_id s) sp.ne').const_sub 1
 apply (F.sqrt P.ne').congr_deriv
 unfold inverseT
 simp
 field_simp [sp.ne',(sqrt_pos.mpr P).ne']
 <;>ring
theorem actual_inverse_primitive{a s:ℝ}(ap:0<a)(H:a<s):
 HasDerivAt (invPrim a) (inverseT a s/s^3) s:=by
 let t:=inverseT a s
 have sp:0<s:=ap.trans H
 have P:0<1-a/s:=sub_pos.mpr ((div_lt_one sp).mpr H)
 have tp:0<t:=sqrt_pos.mpr P
 have Q:t^2=1-a/s:=sq_sqrt P.le
 have D:=invT_jet ap H
 have R:=(((D.pow 3).div_const 3).sub ((D.pow 5).div_const 5)).const_mul (2/a^2)
 apply R.congr_deriv
 change 2/a^2*((3*t^(3-1)*(a/(2*s^2*t)))/3-(5*t^(5-1)*(a/(2*s^2*t)))/5)=t/s^3
 calc
  _=t*(1-t^2)/(a*s^2):=by field_simp [ap.ne',sp.ne',tp.ne'];ring
  _=_:=by rw [Q];field_simp [ap.ne',sp.ne'];ring
lemma inverse_prim_cont{a:ℝ}(ap:0<a):ContinuousAt (invPrim a) a:=by
 have A:ContinuousAt (fun s:ℝ=>1-a/s) a:=
  continuousAt_const.sub (continuousAt_const.div continuousAt_id ap.ne')
 have E:ContinuousAt (inverseT a) a:=Real.continuous_sqrt.continuousAt.comp A
 exact (((E.pow 3).div_const 3).sub ((E.pow 5).div_const 5)).const_mul _
lemma inverse_prim_boundary{a:ℝ}(ap:0<a):invPrim a a=0:=by
 simp [invPrim,inverseT,ap.ne']
lemma inverse_prim_top(a:ℝ):Tendsto (invPrim a) atTop (𝓝 (4/(15*a^2))):=by
 have I:Tendsto (fun s:ℝ=>a/s) atTop (𝓝 0):=by
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero:Tendsto (fun s:ℝ=>s⁻¹) atTop (𝓝 0)).const_mul a
 have A:Tendsto (fun s:ℝ=>1-a/s) atTop (𝓝 1):=by simpa using I.const_sub 1
 have E:Tendsto (inverseT a) atTop (𝓝 1):=by
  have T:Tendsto Real.sqrt (𝓝 (1:ℝ)) (𝓝 1):=by simpa using (Real.continuous_sqrt.continuousAt (x:=(1:ℝ))).tendsto
  exact T.comp A
 have R:=(((E.pow 3).div_const 3).sub ((E.pow 5).div_const 5)).const_mul (2/a^2)
 have J:2/a^2*((1:ℝ)^3/3-1^5/5)=4/(15*a^2):=by ring
 rw [J] at R
 exact R
theorem actual_inverse_radial_integral{a:ℝ}(ap:0<a):
 IntegrableOn (fun s:ℝ=>inverseT a s/s^3) (Ioi a) ∧
 (∫s in Ioi a,inverseT a s/s^3)=4/(15*a^2):=by
 have C:ContinuousWithinAt (invPrim a) (Ici a) a:=(inverse_prim_cont ap).continuousWithinAt
 have D(s:ℝ)(hs:s∈Ioi a):HasDerivAt (invPrim a) (inverseT a s/s^3) s:=
  actual_inverse_primitive ap hs
 have P(s:ℝ)(hs:s∈Ioi a):0 ≤ inverseT a s/s^3:=by
  have sp:0<s:=ap.trans (show a<s from hs)
  unfold inverseT
  positivity
 have I:=integrableOn_Ioi_deriv_of_nonneg C D P (inverse_prim_top a)
 have E:=integral_Ioi_of_hasDerivAt_of_nonneg C D P (inverse_prim_top a)
 rw [inverse_prim_boundary ap,sub_zero] at E
 exact ⟨I,E⟩
def inverseSpectralIntegrand(m s:ℝ):ℝ:=threshold m s/s^3
lemma inverse_integrand_support(m:ℝ):
 inverseSpectralIntegrand m=(Ioi (4*m^2)).indicator
   (fun s:ℝ=>(inverseT (4*m^2) s/s^3)/(16*π^2)):=by
 funext s
 unfold inverseSpectralIntegrand threshold indicator inverseT
 by_cases H:4*m^2<s <;>simp [H] <;>ring
theorem actual_inverse_spectral_moment{m:ℝ}(mp:0<m):
 Integrable (inverseSpectralIntegrand m) ∧
 (∫s:ℝ,inverseSpectralIntegrand m s)=1/(960*π^2*m^4):=by
 rw [inverse_integrand_support]
 have H:0<4*m^2:=by positivity
 obtain ⟨I,E⟩:=actual_inverse_radial_integral H
 refine ⟨(integrable_indicator_iff measurableSet_Ioi).mpr (I.div_const _),?_⟩
 rw [integral_indicator measurableSet_Ioi,integral_div,E]
 ring
#print axioms actual_inverse_primitive
#print axioms actual_inverse_spectral_moment
end AdS5CFT4.Moduli.CoulombThreshold
