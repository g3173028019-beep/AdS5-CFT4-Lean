import AdS5CFT4.Moduli.CoulombShearScalarThreshold
import AdS5CFT4.Moduli.CoulombThresholdInverseMoment
/-! Actual weighted stress-pair inverse invariant-mass moment.
The un-subtracted shear spectral response is divergent, but this
higher inverse moment genuinely converges on the full real line. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombShear
open CoulombThreshold Real Filter Set MeasureTheory
open scoped Topology

def shearInvPrim(a s:ℝ):ℝ:=2/a^2*((inverseT a s)^7/7-(inverseT a s)^9/9)

theorem shear_inverse_jet {a s:ℝ}(ap:0<a)(H:a<s):
 HasDerivAt (shearInvPrim a) ((inverseT a s)^5/s^3) s:=by
 let t:=inverseT a s
 have sp:0<s:=ap.trans H
 have P:0<1-a/s:=sub_pos.mpr ((div_lt_one sp).mpr H)
 have tp:0<t:=sqrt_pos.mpr P
 have Q:t^2=1-a/s:=sq_sqrt P.le
 have D:=invT_jet ap H
 have R:=(((D.pow 7).div_const 7).sub ((D.pow 9).div_const 9)).const_mul (2/a^2)
 apply R.congr_deriv
 change 2/a^2*((7*t^(7-1)*(a/(2*s^2*t)))/7-(9*t^(9-1)*(a/(2*s^2*t)))/9)=t^5/s^3
 calc
  _=t^5*(1-t^2)/(a*s^2):=by field_simp [ap.ne',sp.ne',tp.ne'];ring
  _=_:=by rw [Q];field_simp [ap.ne',sp.ne'];ring

theorem shear_inverse_radial {a:ℝ}(ap:0<a):
 IntegrableOn (fun s:ℝ=>(inverseT a s)^5/s^3) (Ioi a) ∧
 (∫s in Ioi a,(inverseT a s)^5/s^3)=4/(63*a^2):=by
 have A:ContinuousAt (fun s:ℝ=>1-a/s) a:=
  continuousAt_const.sub (continuousAt_const.div continuousAt_id ap.ne')
 have E:ContinuousAt (inverseT a) a:=Real.continuous_sqrt.continuousAt.comp A
 have C:ContinuousWithinAt (shearInvPrim a) (Ici a) a:=
  ((((E.pow 7).div_const 7).sub ((E.pow 9).div_const 9)).const_mul _).continuousWithinAt
 have I:Tendsto (fun s:ℝ=>a/s) atTop (𝓝 0):=by
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero:Tendsto (fun s:ℝ=>s⁻¹) atTop (𝓝 0)).const_mul a
 have T:Tendsto (inverseT a) atTop (𝓝 1):=by
  have A:Tendsto (fun s:ℝ=>1-a/s) atTop (𝓝 1):=by simpa using I.const_sub 1
  have Q:Tendsto Real.sqrt (𝓝 (1:ℝ)) (𝓝 1):=by simpa using (Real.continuous_sqrt.continuousAt (x:=(1:ℝ))).tendsto
  exact Q.comp A
 have R:=(((T.pow 7).div_const 7).sub ((T.pow 9).div_const 9)).const_mul (2/a^2)
 have Top:Tendsto (shearInvPrim a) atTop (𝓝 (4/(63*a^2))):=by
  have J:2/a^2*((1:ℝ)^7/7-1^9/9)=4/(63*a^2):=by ring
  rw [J] at R;exact R
 have D(s:ℝ)(hs:s∈Ioi a):HasDerivAt (shearInvPrim a) ((inverseT a s)^5/s^3) s:=
  shear_inverse_jet ap hs
 have P(s:ℝ)(hs:s∈Ioi a):0≤(inverseT a s)^5/s^3:=by
  have sp:0<s:=ap.trans (show a<s from hs)
  unfold inverseT;positivity
 have Z:shearInvPrim a a=0:=by simp [shearInvPrim,inverseT,ap.ne']
 have II:=integrableOn_Ioi_deriv_of_nonneg C D P Top
 have J:=integral_Ioi_of_hasDerivAt_of_nonneg C D P Top
 rw [Z,sub_zero] at J
 exact ⟨II,J⟩

def shearInverse(m s:ℝ):ℝ:=stressThreshold m s/s^5

theorem actual_shear_inverse_support(m:ℝ):
 shearInverse m=(Ioi (4*m^2)).indicator
  (fun s:ℝ=>((inverseT (4*m^2) s)^5/s^3)/(960*π^2)):=by
 funext s
 unfold shearInverse
 by_cases H:4*m^2<s
 · rw [indicator_of_mem H,actual_stress_above H,inverseT]
   have sp:0<s:=by nlinarith
   field_simp [sp.ne',pi_ne_zero] <;>ring
 · rw [indicator_of_notMem H,stress_below (le_of_not_gt H),zero_div]

def shearFourth(m:ℝ):ℝ:=1/(241920*π^2*m^4)

theorem actual_shear_inverse_moment{m:ℝ}(mp:0<m):
 Integrable (shearInverse m) ∧ (∫s:ℝ,shearInverse m s)=shearFourth m:=by
 rw [actual_shear_inverse_support]
 obtain ⟨I,E⟩:=shear_inverse_radial (show 0<4*m^2 by positivity)
 refine ⟨(integrable_indicator_iff measurableSet_Ioi).mpr (I.div_const _),?_⟩
 rw [integral_indicator measurableSet_Ioi,integral_div,E]
 unfold shearFourth
 ring

#print axioms actual_shear_inverse_moment
end AdS5CFT4.Moduli.CoulombShear
