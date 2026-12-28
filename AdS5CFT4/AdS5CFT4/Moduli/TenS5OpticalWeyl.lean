import AdS5CFT4.Moduli.TenS5GlobalFluxEnergy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
namespace AdS5CFT4.Moduli.OpticalWeyl
open Real Matrix MeasureTheory Set
open AdS5CFT4.Moduli.GlobalFluxEnergy
open scoped BigOperators
local instance : IsFiniteMeasure sphereMeasure:=inferInstanceAs (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))
-- K is actual T^-1 restricted to the tangent orthonormal frame.
-- Historical cofactor det K=Δ and actual scalar principal inverse
-- (Δ/L²)K^-1 give this *covariant* phase-space metric.
def opticalCov (K:Matrix (Fin 5) (Fin 5) ℝ)(L d:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=(L^2/d)•K
theorem actual_optical_density (K:Matrix (Fin 5) (Fin 5) ℝ){L d:ℝ}(lp:0<L)(dp:0<d)(hK:K.det=d):
 sqrt ((opticalCov K L d).det)=L^5/d^2:=by
 unfold opticalCov
 rw [Matrix.det_smul,hK,Fintype.card_fin]
 rw [show (L^2/d)^5*d=(L^5/d^2)^2 by field_simp [dp.ne'] <;>ring,sqrt_sq (by positivity)]
-- ν=Δ^-1, normalized by the true determinant-one angular Gaussian mass.
theorem actual_spectral_deficit(f:FiveSphere→ℝ)(cf:Continuous f)(nn:∀ω,0≤f ω)
 (mass:(∫ω,f ω^3 ∂sphereMeasure)=π^3):
 (1/3)*(∫ω,(f ω-1)^2 ∂sphereMeasure)≤π^3-(∫ω,f ω^2 ∂sphereMeasure):=by
 have A:Continuous (fun ω=>(f ω-1)^2):=by fun_prop
 have B:Continuous (fun ω=>2*f ω^3-3*f ω^2):=by fun_prop
 have C:Continuous (fun ω=>2*f ω^3-3*f ω^2+1):=by fun_prop
 have H:=integral_mono (I A) (I C) (fun ω=>show (f ω-1)^2≤2*f ω^3-3*f ω^2+1 by nlinarith [mul_nonneg (nn ω) (sq_nonneg (f ω-1))])
 rw [integral_add (I B) (integrable_const 1),integral_sub (I (by fun_prop:Continuous (fun ω=>2*f ω^3))) (I (by fun_prop:Continuous (fun ω=>3*f ω^2))),integral_const_mul,integral_const_mul,integral_const,smul_eq_mul,fiveSphere_area,mass] at H
 linarith
lemma inverse_cont(T:M)(dp:∀ω,0<D T ω):Continuous (fun ω=>(D T ω)⁻¹):=(Dcont T).inv₀ (fun ω=>(dp ω).ne')
-- ω_5/(2π)^5 = 1/(60π³), where ω_5 is volume of the Euclidean five-ball.
def coeff(L:ℝ)(T:M):ℝ:=L^5/(60*π^3)*(∫ω,((D T ω)⁻¹)^2 ∂sphereMeasure)
theorem actual_Weyl_factor {L:ℝ}(lp:0<L)(T:M)(dp:∀ω,0<D T ω)
 (mass:(∫ω,((D T ω)⁻¹)^3 ∂sphereMeasure)=π^3):
 L^5/(180*π^3)*(∫ω,((D T ω)⁻¹-1)^2 ∂sphereMeasure)≤L^5/60-coeff L T:=by
 have A:=actual_spectral_deficit (fun ω=>(D T ω)⁻¹) (inverse_cont T dp) (fun ω=>(inv_pos.mpr (dp ω)).le) mass
 have B:=mul_le_mul_of_nonneg_left A (show 0≤L^5/(60*π^3) by positivity)
 calc _ = (L^5/(60*π^3))*((1/3)*(∫ω,((D T ω)⁻¹-1)^2 ∂sphereMeasure)) := by ring
      _ ≤ _ := B
      _ = _ := by unfold coeff; field_simp [pi_ne_zero] <;>ring

theorem actual_Weyl_strict {L:ℝ}(lp:0<L)(T:M)(dp:∀ω,0<D T ω)
 (mass:(∫ω,((D T ω)⁻¹)^3 ∂sphereMeasure)=π^3)(neq:∃ω,(D T ω)⁻¹≠1):coeff L T<L^5/60:=by
 have H:=actual_Weyl_factor lp T dp mass
 have Q:0<(∫ω,((D T ω)⁻¹-1)^2 ∂sphereMeasure):=by
  apply positive_integral (((inverse_cont T dp).sub continuous_const).pow 2) (fun _=>sq_nonneg _)
  obtain ⟨ω,h⟩:=neq
  exact ⟨ω,sq_pos_of_ne_zero (sub_ne_zero.mpr h)⟩
 exact sub_pos.mp (lt_of_lt_of_le (mul_pos (by positivity) Q) H)
-- Actual SO(5) axial polar optical density, no singular cot substitution.
def den(θ:ℝ):ℝ:=1+2*cos θ^2
def polarPrim(θ:ℝ):ℝ:=θ/4-(3/4)*(sin θ*cos θ)/den θ
lemma den_pos(θ:ℝ):0<den θ:=by unfold den;positivity
theorem actual_polar_jet(θ:ℝ):HasDerivAt polarPrim (sin θ^4/den θ^2) θ:=by
 have s:=Real.hasDerivAt_sin θ
 have c:=Real.hasDerivAt_cos θ
 have d:=(((c.pow 2).const_mul 2).const_add 1)
 have H:=((hasDerivAt_id θ).div_const 4).sub ((((s.mul c).const_mul (3/4:ℝ)).div d (den_pos θ).ne') )
 apply H.congr_deriv
 have Q:den θ≠0:=(den_pos θ).ne'
 dsimp [den] at Q ⊢
 have E:(1+2*cos θ^2)^2-3*((cos θ^2-sin θ^2)*(1+2*cos θ^2)+4*sin θ^2*cos θ^2)=4*sin θ^4:=by
  linear_combination (norm:=ring_nf) -(1+2*cos θ^2+4*sin θ^2)*(Real.sin_sq_add_cos_sq θ)
 field_simp [Q] <;>nlinarith [E]
theorem actual_polar_integral:(∫θ in (0:ℝ)..π,sin θ^4/den θ^2)=π/4:=by
 have H:Continuous (fun θ=>sin θ^4/den θ^2):=by exact (continuous_sin.pow 4).div₀ ((show Continuous den by unfold den;fun_prop).pow 2) (fun θ=>pow_ne_zero 2 (den_pos θ).ne')
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>actual_polar_jet θ) (H.intervalIntegrable ..)]
 simp [polarPrim,Real.sin_pi,Real.sin_zero]
-- Independent leading phase integral of old exact separated SO(5) spectrum:
-- at mass W, k∼W/a and ell∼W/a; 0≤ell≤k, 3k²−2ell²≤(W/a)².
-- S4 harmonic d_ell~ell³/3. Weighted lattice-to-integral limit is external.
def u(v:ℝ):ℝ:=sqrt (1+2*v^2)
def spectralPrim(v:ℝ):ℝ:=u v^5/(60*sqrt 3)-u v^3/(36*sqrt 3)-v^5/15
lemma u_pos(v:ℝ):0<u v:=sqrt_pos.mpr (by positivity)
lemma u_sq(v:ℝ):u v^2=1+2*v^2:=sq_sqrt (by positivity)
lemma u_jet(v:ℝ):HasDerivAt u (2*v/u v) v:=by
 apply ((((hasDerivAt_pow 2 v).const_mul 2).const_add 1).sqrt (by positivity:1+2*v^2≠0)).congr_deriv
 unfold u
 field_simp [(u_pos v).ne'] <;>ring

theorem actual_spectral_jet(v:ℝ):HasDerivAt spectralPrim (v^3/3*(u v/sqrt 3-v)) v:=by
 have H:=((((u_jet v).pow 5).div_const (60*sqrt 3)).sub (((u_jet v).pow 3).div_const (36*sqrt 3))).sub ((hasDerivAt_pow 5 v).div_const 15)
 apply H.congr_deriv
 calc _=v*u v*(u v^2-1)/(6*sqrt 3)-v^4/3:=by field_simp [(u_pos v).ne',show sqrt 3≠0 by positivity] <;>ring
      _=_:=by rw [u_sq];ring
theorem actual_spectral_integral:(∫v in (0:ℝ)..1,v^3/3*(u v/sqrt 3-v))=1/(90*sqrt 3):=by
 have C:Continuous (fun v=>v^3/3*(u v/sqrt 3-v)):=by unfold u;fun_prop
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _=>actual_spectral_jet v) (C.intervalIntegrable ..)]
 unfold spectralPrim u
 norm_num
 rw [show (sqrt 3)^5=((sqrt 3)^2)^2*sqrt 3 by ring,show (sqrt 3)^3=(sqrt 3)^2*sqrt 3 by ring,sq_sqrt (by norm_num:0≤(3:ℝ))]
 field_simp [show sqrt 3≠0 by positivity] <;>ring
-- phase space optical S4 volume=8π²/3; scaling a^-2, mass radius L.
-- independent scaled integer spectrum yields L⁵/a⁵ times exact phase integral.
theorem actual_SO5_coefficient_match {a L:ℝ}(ap:0<a)(det:3*a^6=1):
 L^5/(60*π^3)*(8*π^2/3)*(π/4)/a^2=L^5/a^5*(1/(90*sqrt 3)):=by
 have E:sqrt 3*a^3=1:=by
  apply (sq_eq_sq₀ (by positivity) (by norm_num:0≤(1:ℝ))).mp
  rw [mul_pow,sq_sqrt (by norm_num:0≤(3:ℝ)),show (a^3)^2=a^6 by ring,det];norm_num
 have D:sqrt 3*a^5=a^2:=by
  calc _=(sqrt 3*a^3)*a^2:=by ring
       _=_:=by rw [E,one_mul]
 calc _=L^5/(90*a^2):=by field_simp [ap.ne',pi_ne_zero] <;>ring
      _=L^5/(90*(sqrt 3*a^5)):=by rw [D]
      _=_:=by ring
#print axioms actual_optical_density
#print axioms actual_spectral_deficit
#print axioms actual_Weyl_strict
#print axioms actual_polar_integral
#print axioms actual_spectral_integral
#print axioms actual_SO5_coefficient_match
end AdS5CFT4.Moduli.OpticalWeyl
